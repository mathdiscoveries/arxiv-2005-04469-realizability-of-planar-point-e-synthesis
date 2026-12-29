/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Class-Wide Planar Angle Realizability (`4 ≤ N ≤ 6`)

Exact geometric and combinatorial definitions for the
class-wide formulations of Dümbgen, El Helou, and Scholefield's Conjectures 1 and 2
(`arXiv:2005.04469v1`, ICASSP 2020, §4.4).
-/

@[expose] public section

namespace PlanarAngleClass

/-- Planar point in `ℝ²`. -/
abbrev Pt2 := ℝ × ℝ

/-- Spatial point in `ℝ³`. -/
abbrev Pt3 := ℝ × ℝ × ℝ

/-- Signed area determinant `det(q - p, r - p)` of three planar points. -/
def orientDet (p q r : Pt2) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Sign of a real number in `{-1, 0, 1}`. -/
noncomputable def signR (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Euclidean distance in `ℝ²`. -/
noncomputable def dist2 (p q : Pt2) : ℝ :=
  Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)

/-- Euclidean distance in `ℝ³`. -/
noncomputable def dist3 (p q : Pt3) : ℝ :=
  Real.sqrt ((q.1 - p.1) ^ 2 + (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2)

/-- Euclidean distance in `ℝᵈ`. -/
noncomputable def distEuclid {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ c : Fin d, (q c - p c) ^ 2)

/-- Law-of-cosines angle opposite side `c` in a triangle with sides `a, b, c`. -/
noncomputable def lawOfCosinesAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))

/-- Unsigned angle `∠(q - p, r - p) ∈ [0, π]` in `ℝ²`. -/
noncomputable def angle2 (p q r : Pt2) : ℝ :=
  lawOfCosinesAngle (dist2 p q) (dist2 p r) (dist2 q r)

/-- Unsigned angle `∠(q - p, r - p) ∈ [0, π]` in `ℝ³`. -/
noncomputable def angle3 (p q r : Pt3) : ℝ :=
  lawOfCosinesAngle (dist3 p q) (dist3 p r) (dist3 q r)

/-- Canonical angle slot `(node; {p1, p2})` with `p1 < p2` and `node ∉ {p1, p2}`. -/
structure Slot (N : ℕ) where
  node : Fin N
  p1 : Fin N
  p2 : Fin N
  hp1_lt_p2 : p1 < p2
  hnode_ne_p1 : node ≠ p1
  hnode_ne_p2 : node ≠ p2
  deriving DecidableEq

instance instFintypeSlot (N : ℕ) : Fintype (Slot N) :=
  Fintype.ofEquiv
    { t : Fin N × Fin N × Fin N // t.2.1 < t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 }
    { toFun := fun ⟨⟨i, j, k⟩, h1, h2, h3⟩ => ⟨i, j, k, h1, h2, h3⟩
      invFun := fun s => ⟨⟨s.node, s.p1, s.p2⟩, s.hp1_lt_p2, s.hnode_ne_p1, s.hnode_ne_p2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- An angle vector `θ ∈ ℝ^M` indexed by canonical unordered-pair slots. -/
abbrev AngleVec (N : ℕ) := Slot N → ℝ

/-- Evaluate an angle vector `θ` at `(i; {j, k})`, symmetric in `j` and `k` (0 if degenerate). -/
def slotVal {N : ℕ} (θ : AngleVec N) (i j k : Fin N) : ℝ :=
  if hij : i ≠ j then
    if hik : i ≠ k then
      if hjk : j < k then
        θ ⟨i, j, k, hjk, hij, hik⟩
      else if hkj : k < j then
        θ ⟨i, k, j, hkj, hik, hij⟩
      else 0
    else 0
  else 0

/-- Standard unit basis vector `e_{i;jk}` in `ℝ^M` (0 if indices are not distinct). -/
def slotBasis {N : ℕ} (i j k : Fin N) : AngleVec N :=
  fun s =>
    if s.node = i ∧ ((s.p1 = j ∧ s.p2 = k) ∨ (s.p1 = k ∧ s.p2 = j)) then 1 else 0

/-- Non-degenerate planar configuration: pairwise distinct points with no three collinear. -/
def IsConfig {N : ℕ} (P : Fin N → Pt2) : Prop :=
  Function.Injective P ∧
  ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → orientDet (P i) (P j) (P k) ≠ 0

/-- Non-degenerate spatial witness in `ℝ³`: pairwise distinct, no three collinear, not coplanar. -/
def IsSpatialWitness {N : ℕ} (X : Fin N → Pt3) : Prop :=
  Function.Injective X ∧
  (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
    let ux := (X j).1 - (X i).1
    let uy := (X j).2.1 - (X i).2.1
    let uz := (X j).2.2 - (X i).2.2
    let vx := (X k).1 - (X i).1
    let vy := (X k).2.1 - (X i).2.1
    let vz := (X k).2.2 - (X i).2.2
    (uy * vz - uz * vy) ^ 2 + (uz * vx - ux * vz) ^ 2 + (ux * vy - uy * vx) ^ 2 ≠ 0) ∧
  ¬ ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    ∀ i : Fin N, a * (X i).1 + b * (X i).2.1 + c * (X i).2.2 = d

/-- Angle vector `θ(P) ∈ ℝ^M` of a planar configuration `P`. -/
noncomputable def angleVec {N : ℕ} (P : Fin N → Pt2) : AngleVec N :=
  fun s => angle2 (P s.node) (P s.p1) (P s.p2)

/-- Angle vector `θ(X) ∈ ℝ^M` of a spatial tuple `X` in `ℝ³`. -/
noncomputable def angleVec3 {N : ℕ} (X : Fin N → Pt3) : AngleVec N :=
  fun s => angle3 (X s.node) (X s.p1) (X s.p2)

/-- Chirotope `χ_P(i, j, k) = sgn det(p_j - p_i, p_k - p_i) ∈ {-1, 0, 1}`. -/
noncomputable def chirotopeOf {N : ℕ} (P : Fin N → Pt2) : Fin N → Fin N → Fin N → ℤ :=
  fun i j k => signR (orientDet (P i) (P j) (P k))

/-- Alternating sign function `χ` taking values in `{+1, -1}` on distinct triples and alternating. -/
def IsAltSign {N : ℕ} (χ : Fin N → Fin N → Fin N → ℤ) : Prop :=
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → χ i j k = 1 ∨ χ i j k = -1) ∧
  (∀ i j k, χ j i k = -χ i j k) ∧
  (∀ i j k, χ i k j = -χ i j k)

/-- Geometric ray direction angle in `(-π, π]` from `p` to `q`. -/
noncomputable def rayAngle (p q : Pt2) : ℝ :=
  Complex.arg ⟨q.1 - p.1, q.2 - p.2⟩

/-- Strict cyclic order `(a, b, c)` on `ℝ` (corresponding to counterclockwise ray order). -/
def CycOrder (a b c : ℝ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- Geometric radial-system equivalence: at every node `i`, the cyclic clockwise (equivalently
counterclockwise) order of all triples of outgoing rays agrees between `P` and `Q`. -/
def SameRadialSystem {N : ℕ} (P Q : Fin N → Pt2) : Prop :=
  ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (CycOrder (rayAngle (P i) (P j)) (rayAngle (P i) (P k)) (rayAngle (P i) (P l)) ↔
     CycOrder (rayAngle (Q i) (Q j)) (rayAngle (Q i) (Q k)) (rayAngle (Q i) (Q l)))

/-- The equivalency class of a configuration `P`. -/
def equivClassOf {N : ℕ} (P : Fin N → Pt2) : Set (Fin N → Pt2) :=
  { Q | IsConfig Q ∧ SameRadialSystem P Q }

/-- Equal to `equivClassOf P` for some configuration `P` (the full equivalency class of `P`). -/
def IsEquivClass {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ∃ P, IsConfig P ∧ E = equivClassOf P

/-- Set of all realizable chirotopes on `Fin N`. -/
def RealizableChirotopes (N : ℕ) : Set (Fin N → Fin N → Fin N → ℤ) :=
  { χ | ∃ P : Fin N → Pt2, IsConfig P ∧ chirotopeOf P = χ }

/-- Set of all equivalency classes on `Fin N`. -/
def EquivClasses (N : ℕ) : Set (Set (Fin N → Pt2)) :=
  { E | IsEquivClass E }

/-- The set of chirotopes occurring among members of a class `E`. -/
def classChirotopes {N : ℕ} (E : Set (Fin N → Pt2)) : Set (Fin N → Fin N → Fin N → ℤ) :=
  chirotopeOf '' E

/-- Single-chirotope class: every ordered triple has constant orientation on `E`. -/
def IsSingleChirotope {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ∀ P ∈ E, ∀ Q ∈ E, chirotopeOf P = chirotopeOf Q

/-- Angle image `R(E) = { θ(P) : P ∈ E }`. -/
def angleImage {N : ℕ} (E : Set (Fin N → Pt2)) : Set (AngleVec N) :=
  angleVec '' E

/-- Class-wide affine hull `Λ(E) = aff R(E)`. -/
noncomputable def classAffineHull {N : ℕ} (E : Set (Fin N → Pt2)) :
    AffineSubspace ℝ (AngleVec N) :=
  affineSpan ℝ (angleImage E)

/-- Translation space `T(E)` of `Λ(E)`. -/
noncomputable def classTransSpace {N : ℕ} (E : Set (Fin N → Pt2)) :
    Submodule ℝ (AngleVec N) :=
  vectorSpan ℝ (angleImage E)

/-- Open angle cube `(0, π)^M`. -/
def InOpenCube {N : ℕ} (θ : AngleVec N) : Prop :=
  ∀ s : Slot N, 0 < θ s ∧ θ s < Real.pi

/-- Ordered four-point sine test `f(θ) = 0` of eq. (5) for distinct `(a, b, c, d)`. -/
def SatisfiesOrderedSine {N : ℕ} (θ : AngleVec N) (a b c d : Fin N) : Prop :=
  (Real.sin (slotVal θ b a c) * Real.sin (slotVal θ c a d) * Real.sin (slotVal θ d a b)) /
    (Real.sin (slotVal θ b a d) * Real.sin (slotVal θ c a b) * Real.sin (slotVal θ d a c)) - 1 = 0

/-- The set `Σ` of vectors in `(0, π)^M` satisfying all ordered four-point sine tests. -/
def SineSet (N : ℕ) : Set (AngleVec N) :=
  { θ | InOpenCube θ ∧
    ∀ a b c d : Fin N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      SatisfiesOrderedSine θ a b c d }

/-- Hub sine constraints `H_{jk}` (`2 ≤ j < k`, 0-based for `3 ≤ j < k ≤ N`) with hub `(0, 1)`. -/
def SatisfiesHubSine {N : ℕ} (hN : 4 ≤ N) (θ : AngleVec N) : Prop :=
  ∀ j k : Fin N, 2 ≤ j.val → j < k →
    SatisfiesOrderedSine θ
      ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hN⟩
      ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hN⟩ j k

/-- Global planar realizability (Definition 1). -/
def IsRealizable {N : ℕ} (θ : AngleVec N) : Prop :=
  ∃ Q : Fin N → Pt2, IsConfig Q ∧ angleVec Q = θ

/-- Class-wide Conjecture 1 for `E`: every `θ ∈ Λ(E) ∩ Σ` is globally realizable. -/
def ClassConj1 {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ∀ θ : AngleVec N, θ ∈ (classAffineHull E : Set (AngleVec N)) → θ ∈ SineSet N → IsRealizable θ

/-- Class-wide Conjecture 2 for `E`: `Λ(E) ∩ Σ = R(E)`. -/
def ClassConj2 {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ((classAffineHull E : Set (AngleVec N)) ∩ SineSet N) = angleImage E

/-- Triangle angle-sum relations `(T)`. -/
def SatisfiesT {N : ℕ} (θ : AngleVec N) : Prop :=
  ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
    slotVal θ i j k + slotVal θ j i k + slotVal θ k i j = Real.pi

/-- Right-hand side `2π ε` of relation `(S_χ)` for three signs `(s₁, s₂, s₃)`. -/
noncomputable def sRhs (s1 s2 s3 : ℤ) : ℝ :=
  if s1 = 1 ∧ s2 = 1 ∧ s3 = 1 then 2 * Real.pi
  else if s1 = -1 ∧ s2 = -1 ∧ s3 = -1 then -(2 * Real.pi)
  else 0

/-- Signed sector relations `(S_χ)` for an alternating sign function `χ`. -/
def SatisfiesS {N : ℕ} (χ : Fin N → Fin N → Fin N → ℤ) (θ : AngleVec N) : Prop :=
  ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (χ i j k : ℝ) * slotVal θ i j k +
    (χ i k l : ℝ) * slotVal θ i k l +
    (χ i l j : ℝ) * slotVal θ i l j = sRhs (χ i j k) (χ i k l) (χ i l j)

/-- Orientation-preserving similarity `p ↦ λ R_φ p + t` (`λ > 0`) on `ℝ²`. -/
def IsOrientPresSim {N : ℕ} (P Q : Fin N → Pt2) : Prop :=
  ∃ (lam : ℝ) (c s tx ty : ℝ), 0 < lam ∧ c ^ 2 + s ^ 2 = 1 ∧
    ∀ i : Fin N,
      Q i = (lam * (c * (P i).1 - s * (P i).2) + tx,
             lam * (s * (P i).1 + c * (P i).2) + ty)

/-- Orientation-reversing similarity on `ℝ²`. -/
def IsOrientRevSim {N : ℕ} (P Q : Fin N → Pt2) : Prop :=
  ∃ (lam : ℝ) (c s tx ty : ℝ), 0 < lam ∧ c ^ 2 + s ^ 2 = 1 ∧
    ∀ i : Fin N,
      Q i = (lam * (c * (P i).1 + s * (P i).2) + tx,
             lam * (s * (P i).1 - c * (P i).2) + ty)

/-- Similarity of planar configurations (orientation-preserving or orientation-reversing). -/
def IsSimilar {N : ℕ} (P Q : Fin N → Pt2) : Prop :=
  IsOrientPresSim P Q ∨ IsOrientRevSim P Q

/-- Reflection `(x, y) ↦ (-x, y)` of a planar configuration. -/
def reflectConfig {N : ℕ} (P : Fin N → Pt2) : Fin N → Pt2 :=
  fun i => (-(P i).1, (P i).2)

/-- Relabelled configuration `(π P)_{π(a)} = P_a`, i.e., `(π P)_b = P_{π⁻¹(b)}`. -/
def relabelConfig {N : ℕ} (π : Equiv.Perm (Fin N)) (P : Fin N → Pt2) : Fin N → Pt2 :=
  fun b => P (π.symm b)

/-- Relabelled equivalency class `π E`. -/
def relabelClass {N : ℕ} (π : Equiv.Perm (Fin N)) (E : Set (Fin N → Pt2)) : Set (Fin N → Pt2) :=
  relabelConfig π '' E

/-- Reflected (mirror) equivalency class. -/
def reflectClass {N : ℕ} (E : Set (Fin N → Pt2)) : Set (Fin N → Pt2) :=
  reflectConfig '' E

/-- Orbit of an equivalency class under relabelling and reflection (`S_N × ℤ₂`). -/
def symmOrbitClass {N : ℕ} (E : Set (Fin N → Pt2)) : Set (Set (Fin N → Pt2)) :=
  { E' | ∃ (π : Equiv.Perm (Fin N)) (refl : Bool),
    E' = if refl then reflectClass (relabelClass π E) else relabelClass π E }

/-- Convex-hull vertex: `P i` does not lie in the convex hull of the remaining points. -/
def IsHullVertex {N : ℕ} (P : Fin N → Pt2) (i : Fin N) : Prop :=
  P i ∉ convexHull ℝ (P '' { j : Fin N | j ≠ i })

/-- Number of labels satisfying `IsHullVertex`: the number of convex-hull vertices when `P` is injective. -/
noncomputable def hullSize {N : ℕ} (P : Fin N → Pt2) : ℕ :=
  @Finset.card (Fin N) (@Finset.filter (Fin N) (fun i => IsHullVertex P i)
    (Classical.decPred _) Finset.univ)

/-- Edge-rotation vector `δ^{ab}(χ) ∈ ℝ^M`. -/
def edgeRotVec {N : ℕ} (χ : Fin N → Fin N → Fin N → ℤ) (a b : Fin N) : AngleVec N :=
  fun s =>
    if a = b then 0
    else if s.node = a ∧ s.p1 = b then (χ a s.p2 b : ℝ)
    else if s.node = a ∧ s.p2 = b then (χ a s.p1 b : ℝ)
    else if s.node = b ∧ s.p1 = a then (χ b s.p2 a : ℝ)
    else if s.node = b ∧ s.p2 = a then (χ b s.p1 a : ℝ)
    else 0

/-- Two chirotopes differ by a one-edge flip of `{u, v}`. -/
def DiffersByEdgeFlip {N : ℕ} (χ χ' : Fin N → Fin N → Fin N → ℤ) (u v : Fin N) : Prop :=
  u ≠ v ∧
  ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z →
    if (u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z) then
      χ' x y z = -χ x y z
    else
      χ' x y z = χ x y z

/-- Whether an equivalency class contains two members differing by a one-edge flip. -/
def HasOneEdgeFlip {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ∃ P ∈ E, ∃ P' ∈ E, ∃ u v : Fin N, DiffersByEdgeFlip (chirotopeOf P) (chirotopeOf P') u v

/-- Face plane `F_{uvw} ⊆ ℝ^M`: vectors supported on the three slots of `{u, v, w}` summing to `0`. -/
def facePlane {N : ℕ} (u v w : Fin N) : Submodule ℝ (AngleVec N) :=
  let slotLin (i j k : Fin N) : AngleVec N →ₗ[ℝ] ℝ :=
    if hij : i ≠ j then
      if hik : i ≠ k then
        if hjk : j < k then LinearMap.proj (R := ℝ) (φ := fun _ : Slot N => ℝ) ⟨i, j, k, hjk, hij, hik⟩
        else if hkj : k < j then LinearMap.proj (R := ℝ) (φ := fun _ : Slot N => ℝ) ⟨i, k, j, hkj, hik, hij⟩
        else 0
      else 0
    else 0
  (⨅ (s : Slot N) (_ : ¬ ({s.node, s.p1, s.p2} : Finset (Fin N)) = {u, v, w}),
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Slot N => ℝ) s)) ⊓
  LinearMap.ker (slotLin u v w + slotLin v u w + slotLin w u v)

/-- Length array `d`: symmetric, zero on the diagonal, strictly positive off it, and with strict
triangle inequalities on distinct triples. -/
def IsLengthArray {N : ℕ} (d : Fin N → Fin N → ℝ) : Prop :=
  (∀ x : Fin N, d x x = 0) ∧
  (∀ x y : Fin N, d x y = d y x) ∧
  (∀ x y : Fin N, x ≠ y → 0 < d x y) ∧
  (∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z → d x y < d x z + d y z)

/-- Angle vector `θ(d) ∈ ℝ^M` of a length array `d` via the law of cosines. -/
noncomputable def angleVecOfLengths {N : ℕ} (d : Fin N → Fin N → ℝ) : AngleVec N :=
  fun s => lawOfCosinesAngle (d s.node s.p1) (d s.node s.p2) (d s.p1 s.p2)

/-- Length array realized in `ℝ²` up to a positive scale factor `λ > 0`. -/
def IsPlanarUpToScale {N : ℕ} (d : Fin N → Fin N → ℝ) : Prop :=
  ∃ (lam : ℝ) (Q : Fin N → Pt2), 0 < lam ∧ IsConfig Q ∧
    ∀ x y : Fin N, x ≠ y → dist2 (Q x) (Q y) = lam * d x y

/-- Length array realized in `ℝ^k` (for some dimension `k`) up to a positive scale factor. -/
def IsEuclideanUpToScale {N : ℕ} (d : Fin N → Fin N → ℝ) : Prop :=
  ∃ (k : ℕ) (lam : ℝ) (X : Fin N → Fin k → ℝ), 0 < lam ∧
    ∀ x y : Fin N, x ≠ y → distEuclid (X x) (X y) = lam * d x y

/-- Bordered `5 × 5` Cayley–Menger determinant `CM_{wxyz}(d)`. -/
def cayleyMenger4 {N : ℕ} (d : Fin N → Fin N → ℝ) (w x y z : Fin N) : ℝ :=
  let pts : Fin 4 → Fin N := ![w, x, y, z]
  Matrix.det (Matrix.of fun r c : Fin 5 =>
    if hr : r.val = 0 then
      if c.val = 0 then 0 else 1
    else if hc : c.val = 0 then
      1
    else
      (d (pts ⟨r.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hr) r.isLt⟩)
         (pts ⟨c.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hc) c.isLt⟩)) ^ 2)

/-- Kawasaki relation at node `x` with respect to pairs `{y0, y1}` and `{z0, z1}`. -/
def SatisfiesKawasaki {N : ℕ} (θ : AngleVec N) (x y0 y1 z0 z1 : Fin N) : Prop :=
  slotVal θ x y0 z0 - slotVal θ x y0 z1 + slotVal θ x y1 z1 - slotVal θ x y1 z0 = 0

/-- Array `d^ε`: the distances between the points of `R`, with `ε` added at the entries `(u, v)` and `(v, u)`. -/
noncomputable def perturbedLengths {N : ℕ} (R : Fin N → Pt2) (u v : Fin N) (ε : ℝ) :
    Fin N → Fin N → ℝ :=
  fun x y =>
    if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then dist2 (R u) (R v) + ε else dist2 (R x) (R y)

/-- Reflection of point `p` across the line through distinct points `a, b ∈ ℝ²`. -/
noncomputable def reflectAcrossLine (a b p : Pt2) : Pt2 :=
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  let d2 := dx ^ 2 + dy ^ 2
  let t := ((p.1 - a.1) * dx + (p.2 - a.2) * dy) / d2
  (2 * (a.1 + t * dx) - p.1, 2 * (a.2 + t * dy) - p.2)

/-! ### Explicit Named Witnesses -/

/-- Representative configuration of `C⁺` at `N = 4` (Theorem 8). -/
noncomputable def P4_plus : Fin 4 → Pt2 :=
  ![(0, 0), (0, 1), (Real.sqrt 3 / 2, -(1 / 2)), (-(Real.sqrt 3 / 2), -(1 / 2))]

/-- Regular tetrahedron spatial witness at `N = 4` (Theorem 8). -/
def regTet : Fin 4 → Pt3 :=
  ![(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

/-- Representative configuration `P₀` of the four-chirotope class `E₀` at `N = 5` (Theorem 9). -/
def P5_rep : Fin 5 → Pt2 :=
  ![(0, 0), (4, 0), (3, 1), (1, 1), (2, 3)]

/-- Unit-edge square pyramid spatial witness for `E₀` at `N = 5` (Theorem 9). -/
noncomputable def squarePyramid5 : Fin 5 → Pt3 :=
  ![(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0), (1 / 2, 1 / 2, 1 / Real.sqrt 2)]

/-- Triangular single-chirotope configuration `P₆` at `N = 6` (Proposition 12). -/
def P6_witness : Fin 6 → Pt2 :=
  ![(-8, 11), (-12, 21), (10, -3), (24, -7), (3, -28), (7, 6)]

/-- Triangular single-chirotope configuration `P₇` (`P₆` plus `(5, -1)`) at `N = 7` (Proposition 13). -/
def P7_witness : Fin 7 → Pt2 :=
  ![(-8, 11), (-12, 21), (10, -3), (24, -7), (3, -28), (7, 6), (5, -1)]

/-- Parabola-chain configuration `Q^(c)` on `N = m + 1` points (`m ≥ 3`, Proposition 7). -/
def parabolaChain (m : ℕ) (c : Fin m) : Fin (m + 1) → Pt2 :=
  fun i =>
    if i.val < m then
      let s : ℕ := if c.val ≤ i.val then i.val - c.val else i.val + m - c.val
      ((2 * (s : ℝ)), (4 * (s : ℝ) ^ 2))
    else
      (1, -(10 * (m : ℝ) ^ 2))

/-- Pinwheel class representative `P₊` at `N = 6` (Theorem 15). -/
def P_pin_plus : Fin 6 → Pt2 :=
  ![(3, 1), (-2, 4), (-3, 5), (-6, -5), (-4, -1), (6, 1)]

/-- Pinwheel class representative `P₋` at `N = 6` (Theorem 15). -/
def P_pin_minus : Fin 6 → Pt2 :=
  ![(-1, -5), (-6, 1), (-1, 0), (5, 4), (6, 5), (1, -1)]

/-- The flip-free two-chirotope class `E_pin` at `N = 6`. -/
def E_pin : Set (Fin 6 → Pt2) :=
  equivClassOf P_pin_plus

/-- The separating linear form `ℓ(θ)` on `E_pin` (Theorem 15, 0-based indices). -/
def ellPin (θ : AngleVec 6) : ℝ :=
  slotVal θ 3 0 4 + slotVal θ 3 1 4 - slotVal θ 0 1 5 -
  slotVal θ 0 3 5 - slotVal θ 1 0 2 - slotVal θ 1 2 3

/-- Reference configuration `Δ` for the interval certificate of Theorem 15. -/
def Delta_pin : Fin 6 → Pt2 :=
  ![(3, 1), (-5, 4), (-11, 5), (-14, -9), (-6, 2), (6, 0)]

/-- Explicit polynomial family `U(t)` for `t > 2` (Theorem 15). -/
def U_pin (t : ℝ) : Fin 6 → Pt2 :=
  ![(-3, -3), (0, t), (0, -1), (2, -2), (3, -3), (-2, -2)]

/-- Modified length array `d(t)` of Theorem 15: distances of `U(t)` except `d_{12}(t) = √(t²+1)` (0-based). -/
noncomputable def d_pin (t : ℝ) : Fin 6 → Fin 6 → ℝ :=
  fun x y =>
    if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then Real.sqrt (t ^ 2 + 1)
    else dist2 (U_pin t x) (U_pin t y)

/-- Configuration `D'` whose globally realizable angle vector `θ(D')` lies outside `R(E_pin)` (Theorem 15). -/
def D'_pin : Fin 6 → Pt2 :=
  ![(3, 1), (-1, -2), (-4, -3), (1, -4), (4, -2), (-2, 1)]

/-- `W_E` affine subspace for a four-chirotope class `E` at `N = 5` with excluded label `m`
and convex base chirotope `χ_B` (Theorem 9). -/
def W_class5 (m : Fin 5) (χ_B : Fin 5 → Fin 5 → Fin 5 → ℤ) : Set (AngleVec 5) :=
  { θ | SatisfiesT θ ∧
    ∀ a j k l : Fin 5, a ≠ m → j ≠ m → k ≠ m → l ≠ m →
      a ≠ j → a ≠ k → a ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (χ_B a j k : ℝ) * slotVal θ a j k +
      (χ_B a k l : ℝ) * slotVal θ a k l +
      (χ_B a l j : ℝ) * slotVal θ a l j = sRhs (χ_B a j k) (χ_B a k l) (χ_B a l j) }

/-- Explicit `14 × 30` coefficient matrix of the `10` `(T)` and `4` `(S_{χ_B})` equations for `W_E`. -/
def eqMatrix5 (m : Fin 5) (χ_B : Fin 5 → Fin 5 → Fin 5 → ℤ) :
    Matrix (Fin 14) (Slot 5) ℝ :=
  let triples : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
    ![(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4),
      (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]
  let base : Fin 4 → Fin 5 :=
    fun r => if r.val < m.val then ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ else ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
  Matrix.of fun r s =>
    if hr : r.val < 10 then
      let (i, j, k) := triples ⟨r.val, hr⟩
      slotBasis i j k s + slotBasis j i k s + slotBasis k i j s
    else
      let idx : Fin 4 := ⟨r.val - 10, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr) r.isLt⟩
      let a := base idx
      let o0 := base (if 0 < idx.val then (0 : Fin 4) else 1)
      let o1 := base (if 1 < idx.val then (1 : Fin 4) else 2)
      let o2 := base (if 2 < idx.val then (2 : Fin 4) else 3)
      (χ_B a o0 o1 : ℝ) * slotBasis a o0 o1 s +
      (χ_B a o1 o2 : ℝ) * slotBasis a o1 o2 s +
      (χ_B a o2 o0 : ℝ) * slotBasis a o2 o0 s

/-- Explicit `38 × 60` coefficient matrix of the `20` `(T)`, `12` block `(S_{χ_E})`, and `6` Kawasaki
equations defining `Λ(E_pin)` (Theorem 15). -/
noncomputable def eqMatrixPin : Matrix (Fin 38) (Slot 6) ℝ :=
  let χE := chirotopeOf P_pin_plus
  let triples : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
    ![(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3),
      (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
      (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
      (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5)]
  let blockNodes : Fin 12 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
    ![(0,1,2,5), (1,0,2,5), (2,0,1,5), (5,0,1,2),
      (1,2,3,4), (2,1,3,4), (3,1,2,4), (4,1,2,3),
      (0,3,4,5), (3,0,4,5), (4,0,3,5), (5,0,3,4)]
  let kawNodes : Fin 6 → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
    ![(0,1,2,3,4), (1,0,5,3,4), (2,0,5,3,4),
      (3,0,5,1,2), (4,0,5,1,2), (5,1,2,3,4)]
  Matrix.of fun r s =>
    if hr : r.val < 20 then
      let (i, j, k) := triples ⟨r.val, hr⟩
      slotBasis i j k s + slotBasis j i k s + slotBasis k i j s
    else if hr2 : r.val < 32 then
      let (a, j, k, l) := blockNodes ⟨r.val - 20, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr) hr2⟩
      (χE a j k : ℝ) * slotBasis a j k s +
      (χE a k l : ℝ) * slotBasis a k l s +
      (χE a l j : ℝ) * slotBasis a l j s
    else
      let (x, y0, y1, z0, z1) := kawNodes ⟨r.val - 32, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr2) r.isLt⟩
      slotBasis x y0 z0 s - slotBasis x y0 z1 s +
      slotBasis x y1 z1 s - slotBasis x y1 z0 s

/-- Explicit right-hand side vector of the `38` equations defining `Λ(E_pin)`. -/
noncomputable def eqRhsPin : Fin 38 → ℝ :=
  let χE := chirotopeOf P_pin_plus
  let blockNodes : Fin 12 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
    ![(0,1,2,5), (1,0,2,5), (2,0,1,5), (5,0,1,2),
      (1,2,3,4), (2,1,3,4), (3,1,2,4), (4,1,2,3),
      (0,3,4,5), (3,0,4,5), (4,0,3,5), (5,0,3,4)]
  fun r =>
    if hr : r.val < 20 then Real.pi
    else if hr2 : r.val < 32 then
      let (a, j, k, l) := blockNodes ⟨r.val - 20, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr) hr2⟩
      sRhs (χE a j k) (χE a k l) (χE a l j)
    else 0

end PlanarAngleClass
