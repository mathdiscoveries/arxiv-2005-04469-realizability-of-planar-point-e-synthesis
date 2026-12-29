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
# When Clockwise Orders Determine Planar Angle Realizability for `4 ≤ N ≤ 6`

Formal specification and all 18 compared theorems (`C1`–`C18`) for the class-wide
formulations of Dümbgen, El Helou, and Scholefield's Conjectures 1 and 2
(`arXiv:2005.04469v1`, ICASSP 2020, §4.4). Theorem numbers in parentheses are those of the preprint.
-/

@[expose] public section

namespace PlanarAngleClass

/-- Planar point in `ℝ²`. -/
abbrev Pt2 := ℝ × ℝ
/-- Spatial point in `ℝ³`. -/
abbrev Pt3 := ℝ × ℝ × ℝ
/-- Signed area determinant `det(q - p, r - p)` of three planar points. -/
def orientDet (p q r : Pt2) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
/-- Sign of a real number in `{-1, 0, 1}`. -/
noncomputable def signR (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0
/-- Euclidean distance in `ℝ²`. -/
noncomputable def dist2 (p q : Pt2) : ℝ := Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)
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
noncomputable def angle2 (p q r : Pt2) : ℝ := lawOfCosinesAngle (dist2 p q) (dist2 p r) (dist2 q r)
/-- Unsigned angle `∠(q - p, r - p) ∈ [0, π]` in `ℝ³`. -/
noncomputable def angle3 (p q r : Pt3) : ℝ := lawOfCosinesAngle (dist3 p q) (dist3 p r) (dist3 q r)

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
  (∀ i j k, χ j i k = -χ i j k) ∧ (∀ i j k, χ i k j = -χ i j k)
/-- Geometric ray direction angle in `(-π, π]` from `p` to `q`. -/
noncomputable def rayAngle (p q : Pt2) : ℝ := Complex.arg ⟨q.1 - p.1, q.2 - p.2⟩
/-- Strict cyclic order `(a, b, c)` on `ℝ` (corresponding to counterclockwise ray order). -/
def CycOrder (a b c : ℝ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)
/-- Geometric radial-system equivalence: cyclic ray orders agree at every node `i`. -/
def SameRadialSystem {N : ℕ} (P Q : Fin N → Pt2) : Prop :=
  ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (CycOrder (rayAngle (P i) (P j)) (rayAngle (P i) (P k)) (rayAngle (P i) (P l)) ↔
     CycOrder (rayAngle (Q i) (Q j)) (rayAngle (Q i) (Q k)) (rayAngle (Q i) (Q l)))
/-- The equivalency class of a configuration `P`. -/
def equivClassOf {N : ℕ} (P : Fin N → Pt2) : Set (Fin N → Pt2) :=
  { Q | IsConfig Q ∧ SameRadialSystem P Q }
/-- Equal to `equivClassOf P` for some configuration `P` (the full equivalency class of `P`). -/
def IsEquivClass {N : ℕ} (E : Set (Fin N → Pt2)) : Prop := ∃ P, IsConfig P ∧ E = equivClassOf P
/-- Set of all realizable chirotopes on `Fin N`. -/
def RealizableChirotopes (N : ℕ) : Set (Fin N → Fin N → Fin N → ℤ) :=
  { χ | ∃ P : Fin N → Pt2, IsConfig P ∧ chirotopeOf P = χ }
/-- Set of all equivalency classes on `Fin N`. -/
def EquivClasses (N : ℕ) : Set (Set (Fin N → Pt2)) := { E | IsEquivClass E }
/-- The set of chirotopes occurring among members of a class `E`. -/
def classChirotopes {N : ℕ} (E : Set (Fin N → Pt2)) : Set (Fin N → Fin N → Fin N → ℤ) :=
  chirotopeOf '' E
/-- Single-chirotope class: every ordered triple has constant orientation on `E`. -/
def IsSingleChirotope {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ∀ P ∈ E, ∀ Q ∈ E, chirotopeOf P = chirotopeOf Q
/-- Angle image `R(E) = { θ(P) : P ∈ E }`. -/
def angleImage {N : ℕ} (E : Set (Fin N → Pt2)) : Set (AngleVec N) := angleVec '' E
/-- Class-wide affine hull `Λ(E) = aff R(E)`. -/
noncomputable def classAffineHull {N : ℕ} (E : Set (Fin N → Pt2)) :
    AffineSubspace ℝ (AngleVec N) := affineSpan ℝ (angleImage E)
/-- Translation space `T(E)` of `Λ(E)`. -/
noncomputable def classTransSpace {N : ℕ} (E : Set (Fin N → Pt2)) :
    Submodule ℝ (AngleVec N) := vectorSpan ℝ (angleImage E)
/-- Open angle cube `(0, π)^M`. -/
def InOpenCube {N : ℕ} (θ : AngleVec N) : Prop := ∀ s : Slot N, 0 < θ s ∧ θ s < Real.pi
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
def IsRealizable {N : ℕ} (θ : AngleVec N) : Prop := ∃ Q : Fin N → Pt2, IsConfig Q ∧ angleVec Q = θ
/-- Class-wide Conjecture 1 for `E`: every `θ ∈ Λ(E) ∩ Σ` is globally realizable. -/
def ClassConj1 {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ∀ θ : AngleVec N, θ ∈ (classAffineHull E : Set (AngleVec N)) → θ ∈ SineSet N → IsRealizable θ
/-- Class-wide Conjecture 2 for `E`: `Λ(E) ∩ Σ = R(E)`. -/
def ClassConj2 {N : ℕ} (E : Set (Fin N → Pt2)) : Prop :=
  ((classAffineHull E : Set (AngleVec N)) ∩ SineSet N) = angleImage E
/-- Triangle angle-sum relations `(T)`. -/
def SatisfiesT {N : ℕ} (θ : AngleVec N) : Prop :=
  ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → slotVal θ i j k + slotVal θ j i k + slotVal θ k i j = Real.pi
/-- Right-hand side `2π ε` of relation `(S_χ)` for three signs `(s₁, s₂, s₃)`. -/
noncomputable def sRhs (s1 s2 s3 : ℤ) : ℝ :=
  if s1 = 1 ∧ s2 = 1 ∧ s3 = 1 then 2 * Real.pi
  else if s1 = -1 ∧ s2 = -1 ∧ s3 = -1 then -(2 * Real.pi)
  else 0
/-- Signed sector relations `(S_χ)` for an alternating sign function `χ`. -/
def SatisfiesS {N : ℕ} (χ : Fin N → Fin N → Fin N → ℤ) (θ : AngleVec N) : Prop :=
  ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (χ i j k : ℝ) * slotVal θ i j k + (χ i k l : ℝ) * slotVal θ i k l +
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
def IsSimilar {N : ℕ} (P Q : Fin N → Pt2) : Prop := IsOrientPresSim P Q ∨ IsOrientRevSim P Q
/-- Reflection `(x, y) ↦ (-x, y)` of a planar configuration. -/
def reflectConfig {N : ℕ} (P : Fin N → Pt2) : Fin N → Pt2 := fun i => (-(P i).1, (P i).2)
/-- Relabelled configuration `(π P)_{π(a)} = P_a`, i.e., `(π P)_b = P_{π⁻¹(b)}`. -/
def relabelConfig {N : ℕ} (π : Equiv.Perm (Fin N)) (P : Fin N → Pt2) : Fin N → Pt2 :=
  fun b => P (π.symm b)
/-- Relabelled equivalency class `π E`. -/
def relabelClass {N : ℕ} (π : Equiv.Perm (Fin N)) (E : Set (Fin N → Pt2)) : Set (Fin N → Pt2) :=
  relabelConfig π '' E
/-- Reflected (mirror) equivalency class. -/
def reflectClass {N : ℕ} (E : Set (Fin N → Pt2)) : Set (Fin N → Pt2) := reflectConfig '' E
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
def regTet : Fin 4 → Pt3 := ![(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
/-- Representative configuration `P₀` of the four-chirotope class `E₀` at `N = 5` (Theorem 9). -/
def P5_rep : Fin 5 → Pt2 := ![(0, 0), (4, 0), (3, 1), (1, 1), (2, 3)]
/-- Unit-edge square pyramid spatial witness for `E₀` at `N = 5` (Theorem 9). -/
noncomputable def squarePyramid5 : Fin 5 → Pt3 :=
  ![(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0), (1 / 2, 1 / 2, 1 / Real.sqrt 2)]
/-- Triangular single-chirotope configuration `P₆` at `N = 6` (Proposition 12). -/
def P6_witness : Fin 6 → Pt2 := ![(-8, 11), (-12, 21), (10, -3), (24, -7), (3, -28), (7, 6)]
/-- Triangular single-chirotope configuration `P₇` (`P₆` plus `(5, -1)`) at `N = 7` (Proposition 13). -/
def P7_witness : Fin 7 → Pt2 := ![(-8, 11), (-12, 21), (10, -3), (24, -7), (3, -28), (7, 6), (5, -1)]
/-- Parabola-chain configuration `Q^(c)` on `N = m + 1` points (`m ≥ 3`, Proposition 7). -/
def parabolaChain (m : ℕ) (c : Fin m) : Fin (m + 1) → Pt2 :=
  fun i =>
    if i.val < m then
      let s : ℕ := if c.val ≤ i.val then i.val - c.val else i.val + m - c.val
      ((2 * (s : ℝ)), (4 * (s : ℝ) ^ 2))
    else (1, -(10 * (m : ℝ) ^ 2))
/-- Pinwheel class representative `P₊` at `N = 6` (Theorem 15). -/
def P_pin_plus : Fin 6 → Pt2 := ![(3, 1), (-2, 4), (-3, 5), (-6, -5), (-4, -1), (6, 1)]
/-- Pinwheel class representative `P₋` at `N = 6` (Theorem 15). -/
def P_pin_minus : Fin 6 → Pt2 := ![(-1, -5), (-6, 1), (-1, 0), (5, 4), (6, 5), (1, -1)]
/-- The flip-free two-chirotope class `E_pin` at `N = 6`. -/
def E_pin : Set (Fin 6 → Pt2) := equivClassOf P_pin_plus
/-- The separating linear form `ℓ(θ)` on `E_pin` (Theorem 15, 0-based indices). -/
def ellPin (θ : AngleVec 6) : ℝ :=
  slotVal θ 3 0 4 + slotVal θ 3 1 4 - slotVal θ 0 1 5 -
  slotVal θ 0 3 5 - slotVal θ 1 0 2 - slotVal θ 1 2 3
/-- Reference configuration `Δ` for the interval certificate of Theorem 15. -/
def Delta_pin : Fin 6 → Pt2 := ![(3, 1), (-5, 4), (-11, 5), (-14, -9), (-6, 2), (6, 0)]
/-- Explicit polynomial family `U(t)` for `t > 2` (Theorem 15). -/
def U_pin (t : ℝ) : Fin 6 → Pt2 := ![(-3, -3), (0, t), (0, -1), (2, -2), (3, -3), (-2, -2)]
/-- Modified length array `d(t)` of Theorem 15: distances of `U(t)` except `d_{12}(t) = √(t²+1)` (0-based). -/
noncomputable def d_pin (t : ℝ) : Fin 6 → Fin 6 → ℝ :=
  fun x y => if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then Real.sqrt (t ^ 2 + 1) else dist2 (U_pin t x) (U_pin t y)
/-- Witness configuration `D'` whose angle vector `θ(D')` lies in `(Λ(E_pin) ∩ Σ) \ R(E_pin)` (Theorem 15). -/
def D'_pin : Fin 6 → Pt2 := ![(3, 1), (-1, -2), (-4, -3), (1, -4), (4, -2), (-2, 1)]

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

/-! ### Compared Theorems (`C1`–`C18`) -/

/-- **C1 (Theorem 17, Main Classification, `4 ≤ N ≤ 6`):** Conjecture 1 ⇔ Conjecture 2 ⇔ single-chirotope. -/
theorem main_classification_4_to_6 (N : ℕ) (hN : 4 ≤ N ∧ N ≤ 6)
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E) :
    (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) := by sorry

/-- **C2 (Theorem 0, `N = 3`):** One class `E₃` with `2` chirotopes; both conjectures hold for it. -/
theorem theorem0_three_points :
    (EquivClasses 3).ncard = 1 ∧
    ∀ E : Set (Fin 3 → Pt2), IsEquivClass E →
      (∀ P : Fin 3 → Pt2, IsConfig P → P ∈ E) ∧
      (classChirotopes E).ncard = 2 ∧
      (classAffineHull E : Set (AngleVec 3)) = { θ | SatisfiesT θ } ∧
      SineSet 3 = { θ | InOpenCube θ } ∧
      ((classAffineHull E : Set (AngleVec 3)) ∩ SineSet 3) = angleImage E ∧
      angleImage E = { θ | InOpenCube θ ∧ SatisfiesT θ } ∧
      ClassConj1 E ∧ ClassConj2 E := by sorry

/-- **C3 (Theorem 1, `N ≥ 4`):** For a single-chirotope class `E` with chirotope `χ`: both
conjectures hold; every `θ ∈ (0, π)^M` satisfying `(S_χ)`, `(T)` and the hub sine constraints is
`θ(P)` for some `P ∈ E`; and `θ(Q) = θ(P)` with `P ∈ E` exactly for similarity images `Q` of `P`,
which lie in `E` exactly when the similarity preserves orientation. -/
theorem theorem1_single_chirotope {N : ℕ} (hN : 4 ≤ N)
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E) (hsingle : IsSingleChirotope E)
    (χ : Fin N → Fin N → Fin N → ℤ) (hχ : ∀ P ∈ E, chirotopeOf P = χ) :
    (ClassConj2 E ∧ ClassConj1 E) ∧
    (∀ θ : AngleVec N, θ ∈ (classAffineHull E : Set (AngleVec N)) →
      SatisfiesS χ θ ∧ SatisfiesT θ) ∧
    (∀ θ : AngleVec N, InOpenCube θ → SatisfiesS χ θ → SatisfiesT θ →
      SatisfiesHubSine hN θ → ∃ P ∈ E, chirotopeOf P = χ ∧ angleVec P = θ) ∧
    (∀ P ∈ E, ∀ Q : Fin N → Pt2,
      (IsConfig Q ∧ angleVec Q = angleVec P ↔ IsSimilar P Q) ∧
      (Q ∈ E ∧ angleVec Q = angleVec P ↔ IsOrientPresSim P Q)) := by sorry

/-- **C4 (Theorem 2, `N ≥ 4`):** For any alternating sign function `χ`: every `θ ∈ (0, π)^M`
satisfying `(S_χ)`, `(T)` and the hub sine constraints is `θ(P)` for a configuration `P` with
chirotope `χ`, unique up to similarity. If a multi-chirotope class `E` has a member with chirotope
`χ`, then `θ(P')` violates `(S_χ)` for every `P' ∈ E` whose chirotope is not `χ`. -/
theorem theorem1_prime_fixed_sign {N : ℕ} (hN : 4 ≤ N)
    (χ : Fin N → Fin N → Fin N → ℤ) (hχ : IsAltSign χ) :
    (∀ θ : AngleVec N, InOpenCube θ → SatisfiesS χ θ → SatisfiesT θ →
      SatisfiesHubSine hN θ →
      ∃ P : Fin N → Pt2, IsConfig P ∧ chirotopeOf P = χ ∧ angleVec P = θ) ∧
    (∀ P : Fin N → Pt2, IsConfig P → chirotopeOf P = χ →
      (∀ Q : Fin N → Pt2, (IsConfig Q ∧ angleVec Q = angleVec P) ↔ IsSimilar P Q) ∧
      (∀ Q : Fin N → Pt2, IsOrientPresSim P Q →
        chirotopeOf Q = χ ∧ Q ∈ equivClassOf P) ∧
      (∀ Q : Fin N → Pt2, IsOrientRevSim P Q →
        (∀ i j k, chirotopeOf Q i j k = -(χ i j k)) ∧ Q ∉ equivClassOf P)) ∧
    (∀ E : Set (Fin N → Pt2), IsEquivClass E → ¬ IsSingleChirotope E →
      ∀ P ∈ E, ∀ P' ∈ E, chirotopeOf P = χ → chirotopeOf P' ≠ χ →
        ¬ SatisfiesS χ (angleVec P')) := by sorry

/-- **C5 (Proposition 5, `N ≥ 4`):** For `P ∈ E` with chirotope `χ`, `δ^{ab}(χ) ∈ T(E)` for all
`a ≠ b`. For a hub pair `2 ≤ j < k` (0-based) and `δ = δ^{jk}(χ)`, if `t ≠ 0` and
`|t| < min(θ_s(P), π - θ_s(P))` on every slot `s` with `δ_s ≠ 0`, then `θ(P) + t δ` lies in
`Λ(E) ∩ (0, π)^M`, satisfies `(S_χ)`, `(T)` and every hub sine constraint except the one for
`(j, k)`, which it violates, and is not realizable. -/
theorem prop2_edge_rotations {N : ℕ} (hN : 4 ≤ N)
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E) (P : Fin N → Pt2) (hP : P ∈ E) :
    let χ := chirotopeOf P
    (∀ a b : Fin N, a ≠ b →
      edgeRotVec χ a b ∈ classTransSpace E ∧
      ∀ t : ℝ, angleVec P + t • edgeRotVec χ a b ∈ (classAffineHull E : Set (AngleVec N))) ∧
    (∀ j k : Fin N, 2 ≤ j.val → j < k →
      let δ := edgeRotVec χ j k
      ∀ t : ℝ, 0 < |t| →
        (∀ s : Slot N, δ s ≠ 0 → |t| < min (angleVec P s) (Real.pi - angleVec P s)) →
        let θ' := angleVec P + t • δ
        θ' ∈ (classAffineHull E : Set (AngleVec N)) ∧
        InOpenCube θ' ∧
        SatisfiesS χ θ' ∧
        SatisfiesT θ' ∧
        (∀ j' k' : Fin N, 2 ≤ j'.val → j' < k' → (j', k') ≠ (j, k) →
          SatisfiesOrderedSine θ'
            ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hN⟩
            ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hN⟩ j' k') ∧
        ¬ SatisfiesOrderedSine θ'
            ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hN⟩
            ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hN⟩ j k ∧
        ¬ IsRealizable θ') := by sorry

/-- **C6 (Proposition 4):** If `X` is a spatial witness (points of `ℝ³` pairwise distinct, no three
collinear, not all coplanar) with `θ(X) ∈ Λ(E)`, then `θ(X) ∈ Λ(E) ∩ Σ`, `θ(X)` is not realizable
in the plane, and both conjectures fail for `E`. -/
theorem prop3_spatial_witness {N : ℕ}
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E)
    (X : Fin N → Pt3) (hX : IsSpatialWitness X)
    (hmem : angleVec3 X ∈ (classAffineHull E : Set (AngleVec N))) :
    angleVec3 X ∈ (classAffineHull E : Set (AngleVec N)) ∩ SineSet N ∧
    ¬ IsRealizable (angleVec3 X) ∧
    ¬ ClassConj1 E ∧ ¬ ClassConj2 E := by sorry

/-- **C7 (Theorem 8, `N = 4`):** `14` chirotopes, `8` classes (`6` convex, `2` triangular `C⁺, C⁻`). -/
theorem theorem4_classification_N4 :
    let Cplus := equivClassOf P4_plus
    let Cminus := reflectClass Cplus
    (RealizableChirotopes 4).ncard = 14 ∧
    (EquivClasses 4).ncard = 8 ∧
    IsConfig P4_plus ∧ Cplus ∈ EquivClasses 4 ∧ Cminus ∈ EquivClasses 4 ∧ Cplus ≠ Cminus ∧
    (∀ E ∈ EquivClasses 4, (E ≠ Cplus ∧ E ≠ Cminus) ↔
      (IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4)) ∧
    (EquivClasses 4 \ {Cplus, Cminus}).ncard = 6 ∧
    (∀ E ∈ EquivClasses 4, E ≠ Cplus → E ≠ Cminus → ClassConj1 E ∧ ClassConj2 E) ∧
    IsSpatialWitness regTet ∧
    angleVec3 regTet = (fun _ : Slot 4 => Real.pi / 3) ∧
    ∀ E ∈ ({Cplus, Cminus} : Set (Set (Fin 4 → Pt2))),
      (classChirotopes E).ncard = 4 ∧
      (∀ P ∈ E, hullSize P = 3) ∧
      (classAffineHull E : Set (AngleVec 4)) = { θ | SatisfiesT θ } ∧
      Module.finrank ℝ (classTransSpace E) = 8 ∧
      classTransSpace E = Submodule.span ℝ
        { v | ∃ χ ∈ classChirotopes E, ∃ a b : Fin 4, a ≠ b ∧ v = edgeRotVec χ a b } ∧
      (∀ X : Fin 4 → Pt3, IsSpatialWitness X →
        angleVec3 X ∈ (classAffineHull E : Set (AngleVec 4)) ∩ SineSet 4 ∧
        ¬ IsRealizable (angleVec3 X)) ∧
      (∃ Q1 Q2 Q3 Q4 : Fin 4 → Pt2, Q1 ∈ E ∧ Q2 ∈ E ∧ Q3 ∈ E ∧ Q4 ∈ E ∧
        (fun _ : Slot 4 => Real.pi / 3) =
          (1 / 4 : ℝ) • (angleVec Q1 + angleVec Q2 + angleVec Q3 + angleVec Q4)) ∧
      ¬ ClassConj1 E ∧ ¬ ClassConj2 E := by sorry

/-- **C8 (Theorem 9, `N = 5`):** `264` chirotopes, `174` classes (`144` single, `30` four-chirotope). -/
theorem theorem5_classification_N5 :
    (RealizableChirotopes 5).ncard = 264 ∧
    (EquivClasses 5).ncard = 174 ∧
    { E ∈ EquivClasses 5 | IsSingleChirotope E }.ncard = 144 ∧
    { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4 }.ncard = 120 ∧
    { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 5 }.ncard = 24 ∧
    { E ∈ EquivClasses 5 | ¬ IsSingleChirotope E }.ncard = 30 ∧
    IsConfig P5_rep ∧
    ({ E ∈ EquivClasses 5 | ¬ IsSingleChirotope E } =
      { E | ∃ π : Equiv.Perm (Fin 5), E = relabelClass π (equivClassOf P5_rep) }) ∧
    (∀ E ∈ EquivClasses 5, ¬ IsSingleChirotope E →
      (classChirotopes E).ncard = 4 ∧
      (∀ P ∈ E, hullSize P = 3) ∧
      (∃! m : Fin 5, ∃ χ_B : Fin 5 → Fin 5 → Fin 5 → ℤ,
        (∃ P ∈ E, ∀ i j k : Fin 5, i ≠ m → j ≠ m → k ≠ m → χ_B i j k = chirotopeOf P i j k) ∧
        (∀ P ∈ E, ∀ i j k : Fin 5, i ≠ m → j ≠ m → k ≠ m → chirotopeOf P i j k = χ_B i j k) ∧
        (∀ i j : Fin 5, i ≠ m → j ≠ m → i ≠ j →
          (∃ P ∈ E, chirotopeOf P m i j = 1) ∧ (∃ Q ∈ E, chirotopeOf Q m i j = -1)) ∧
        (∀ P ∈ E, hullSize (fun r : Fin 4 =>
          P (if r.val < m.val then ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ else ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)) = 4) ∧
        (classAffineHull E : Set (AngleVec 5)) = W_class5 m χ_B ∧
        Matrix.rank (eqMatrix5 m χ_B) = 13 ∧
        Module.finrank ℝ (classTransSpace E) = 17 ∧
        classTransSpace E = Submodule.span ℝ
          { v | ∃ χ ∈ classChirotopes E, ∃ a b : Fin 5, a ≠ b ∧ v = edgeRotVec χ a b }) ∧
      (∃ π : Equiv.Perm (Fin 5), E = relabelClass π (equivClassOf P5_rep) ∧
        let X : Fin 5 → Pt3 := fun i => squarePyramid5 (π.symm i)
        IsSpatialWitness X ∧
        angleVec3 X ∈ (classAffineHull E : Set (AngleVec 5)) ∩ SineSet 5 ∧
        ¬ IsRealizable (angleVec3 X) ∧
        (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 2)
          (Classical.decPred _) Finset.univ).card = 6 ∧
        (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 4)
          (Classical.decPred _) Finset.univ).card = 12 ∧
        (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 3)
          (Classical.decPred _) Finset.univ).card = 12) ∧
      (fun _ : Slot 5 => Real.pi / 3) ∉ (classAffineHull E : Set (AngleVec 5))) ∧
    (∀ m : Fin 5, ∀ χ_B : Fin 4 → Fin 4 → Fin 4 → ℤ,
      (∃ Q : Fin 4 → Pt2, IsConfig Q ∧ hullSize Q = 4 ∧ chirotopeOf Q = χ_B) →
      ∃! E : Set (Fin 5 → Pt2), E ∈ EquivClasses 5 ∧ ¬ IsSingleChirotope E ∧
        ∀ P ∈ E, ∀ i j k : Fin 4,
          let emb : Fin 4 → Fin 5 :=
            fun r => if r.val < m.val then ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ else ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
          chirotopeOf P (emb i) (emb j) (emb k) = χ_B i j k) ∧
    (∀ E ∈ EquivClasses 5,
      (ClassConj1 E ↔ ClassConj2 E) ∧
      (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P)) := by sorry

/-- **C9 (Lemma 10, extreme vertex):** Let configurations `P, Q` share a radial system and let
`A, B, C` be distinct. Then `χ_Q = χ_P` if (a) `χ_Q(A, x, y) = χ_P(A, x, y)` for all `x, y ≠ A`, or
if (b) every other point of `P` lies in the open sector at `P_A` between the rays to `P_B` and
`P_C`, and `χ_Q(A, B, C) = χ_P(A, B, C)`. -/
theorem lemmaX_extreme_vertex {N : ℕ}
    (P Q : Fin N → Pt2) (hP : IsConfig P) (hQ : IsConfig Q)
    (hrad : SameRadialSystem P Q) (A B C : Fin N) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ((∀ x y : Fin N, x ≠ A → y ≠ A → chirotopeOf Q A x y = chirotopeOf P A x y) →
      chirotopeOf Q = chirotopeOf P) ∧
    ((∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
        angle2 (P A) (P B) (P x) + angle2 (P A) (P x) (P C) = angle2 (P A) (P B) (P C)) →
      chirotopeOf Q A B C = chirotopeOf P A B C →
      chirotopeOf Q = chirotopeOf P) := by sorry

/-- **C10 (Theorem 11, `N ≥ 4`):** A class with a member of hull size `≥ 4` is single-chirotope, has
constant hull size and satisfies both conjectures; every `θ ∈ (0, π)^M` satisfying `(S_χ)`, `(T)`
and the hub sine constraints is realized in it. A class failing Conjecture 1 has only members of
hull size `3`. -/
theorem theorem6_hull_ge_four {N : ℕ} (hN : 4 ≤ N)
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E) :
    ((∃ P ∈ E, 4 ≤ hullSize P) →
      IsSingleChirotope E ∧
      (∀ P ∈ E, ∀ Q ∈ E, hullSize P = hullSize Q) ∧
      ClassConj1 E ∧ ClassConj2 E ∧
      (∀ P ∈ E, ∀ θ : AngleVec N, InOpenCube θ →
        SatisfiesS (chirotopeOf P) θ → SatisfiesT θ → SatisfiesHubSine hN θ →
        ∃ Q ∈ E, chirotopeOf Q = chirotopeOf P ∧ angleVec Q = θ)) ∧
    (¬ ClassConj1 E → ∀ P ∈ E, hullSize P = 3) := by sorry

/-- **C11 (Proposition 12, `N = 6`):** `P₆` is triangular (hull vertices `1, 3, 4`, 0-based), and its
class is single-chirotope and satisfies both conjectures. -/
theorem prop7_N6_triangular_single :
    IsConfig P6_witness ∧
    hullSize P6_witness = 3 ∧
    (∀ i : Fin 6, IsHullVertex P6_witness i ↔ (i = 1 ∨ i = 3 ∨ i = 4)) ∧
    IsSingleChirotope (equivClassOf P6_witness) ∧
    ClassConj1 (equivClassOf P6_witness) ∧
    ClassConj2 (equivClassOf P6_witness) := by sorry

/-- **C12 (Proposition 13, `N ≥ 6`):** If a configuration (points pairwise distinct, no three
collinear) extends `P₆` by `N - 6` points strictly inside the hull triangle of `P₆`, then it is
triangular and its class is single-chirotope and satisfies both conjectures. Such configurations
exist for every `N ≥ 6`, and the conclusions hold for the explicit `P₇` at `N = 7`. -/
theorem prop8_insertion_all_N_ge_6 :
    (∀ (N : ℕ) (hN : 6 ≤ N) (P : Fin N → Pt2),
      IsConfig P →
      (∀ i : Fin 6, P ⟨i.val, Nat.lt_of_lt_of_le i.isLt hN⟩ = P6_witness i) →
      (∀ j : Fin N, 6 ≤ j.val →
        ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
          P j = (a * (P6_witness 1).1 + b * (P6_witness 3).1 + c * (P6_witness 4).1,
                 a * (P6_witness 1).2 + b * (P6_witness 3).2 + c * (P6_witness 4).2)) →
      hullSize P = 3 ∧
      IsSingleChirotope (equivClassOf P) ∧
      ClassConj1 (equivClassOf P) ∧
      ClassConj2 (equivClassOf P)) ∧
    (∀ (N : ℕ) (hN : 6 ≤ N), ∃ P : Fin N → Pt2,
      IsConfig P ∧
      (∀ i : Fin 6, P ⟨i.val, Nat.lt_of_lt_of_le i.isLt hN⟩ = P6_witness i) ∧
      (∀ j : Fin N, 6 ≤ j.val →
        ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
          P j = (a * (P6_witness 1).1 + b * (P6_witness 3).1 + c * (P6_witness 4).1,
                 a * (P6_witness 1).2 + b * (P6_witness 3).2 + c * (P6_witness 4).2)) ∧
      hullSize P = 3 ∧
      IsSingleChirotope (equivClassOf P) ∧
      ClassConj1 (equivClassOf P) ∧
      ClassConj2 (equivClassOf P)) ∧
    (IsConfig P7_witness ∧ hullSize P7_witness = 3 ∧
      IsSingleChirotope (equivClassOf P7_witness) ∧
      ClassConj1 (equivClassOf P7_witness) ∧
      ClassConj2 (equivClassOf P7_witness)) := by sorry

/-- **C13 (Theorem 6, `N ≥ 4`):** If two members of `E` differ by a one-edge flip on `{u, v}`, then
`F_{uvw} ⊆ T(E)` for all `w ∉ {u, v}` and both conjectures fail for `E`. For every `R ∈ E`, changing
`d_{uv}` by `ε` with `|ε|` below the strict triangle-inequality bounds gives a vector of
`Λ(E) ∩ Σ` tending to `θ(R)` as `ε → 0`; it is not realizable if `ε ≠ 0` and, when `N = 4`, also
`ε ≠ ε*`, where `ε* ≠ 0` is the change made by reflecting `R_v` in the line of the other two. -/
theorem theorem9_one_edge_flip {N : ℕ} (hN : 4 ≤ N)
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E)
    (P P' : Fin N → Pt2) (hP : P ∈ E) (hP' : P' ∈ E)
    (u v : Fin N) (hflip : DiffersByEdgeFlip (chirotopeOf P) (chirotopeOf P') u v) :
    let χ := chirotopeOf P
    let χ' := chirotopeOf P'
    (∀ w : Fin N, w ≠ u → w ≠ v →
      edgeRotVec χ u w - edgeRotVec χ' u w =
        (2 * (χ u v w : ℝ)) • (slotBasis u v w - slotBasis w u v) ∧
      edgeRotVec χ v w - edgeRotVec χ' v w =
        (2 * (χ v u w : ℝ)) • (slotBasis v u w - slotBasis w u v) ∧
      facePlane u v w ≤ classTransSpace E) ∧
    (∀ R ∈ E,
      (∃ ε0 : ℝ, 0 < ε0 ∧ ∀ w : Fin N, w ≠ u → w ≠ v →
        ε0 ≤ min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                 (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) ∧
      (∀ ε : ℝ,
        (∀ w : Fin N, w ≠ u → w ≠ v →
          |ε| < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                    (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) →
        IsLengthArray (perturbedLengths R u v ε) ∧
        angleVecOfLengths (perturbedLengths R u v ε) ∈
          (classAffineHull E : Set (AngleVec N)) ∩ SineSet N) ∧
      Filter.Tendsto (fun ε => angleVecOfLengths (perturbedLengths R u v ε))
        (nhds 0) (nhds (angleVec R)) ∧
      (5 ≤ N → ∀ ε : ℝ, 0 < |ε| →
        (∀ w : Fin N, w ≠ u → w ≠ v →
          |ε| < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                    (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) →
        ¬ IsRealizable (angleVecOfLengths (perturbedLengths R u v ε))) ∧
      (∀ x y : Fin N, N = 4 → x ≠ u → x ≠ v → y ≠ u → y ≠ v → x ≠ y →
        let εstar := dist2 (R u) (reflectAcrossLine (R x) (R y) (R v)) - dist2 (R u) (R v)
        εstar ≠ 0 ∧
        ∀ ε : ℝ, 0 < |ε| → ε ≠ εstar →
          (∀ w : Fin N, w ≠ u → w ≠ v →
            |ε| < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                      (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) →
          ¬ IsRealizable (angleVecOfLengths (perturbedLengths R u v ε)))) ∧
    ¬ ClassConj1 E ∧ ¬ ClassConj2 E := by sorry

/-- **C14 (Proposition 7, `N = m + 1 ≥ 4`):** The `m` parabola chains are triangular (hull vertices
`a, b₀, b_{m-1}`), lie in one class `E_N` and have pairwise distinct chirotopes; consecutive ones
differ by a one-edge flip, and both conjectures fail for `E_N`. Also `E_4 ∈ {C⁺, C⁻}`, and `E_5` has
exactly `4` chirotopes. -/
theorem prop10_parabola_chains :
    (∀ (m : ℕ) (hm : 3 ≤ m),
      let E_N := equivClassOf (parabolaChain m ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm⟩)
      (∀ c : Fin m, IsConfig (parabolaChain m c) ∧
        hullSize (parabolaChain m c) = 3 ∧
        (∀ j : Fin (m + 1), IsHullVertex (parabolaChain m c) j ↔
          parabolaChain m c j = (1, -(10 * (m : ℝ) ^ 2)) ∨
          parabolaChain m c j = (0, 0) ∨
          parabolaChain m c j = (2 * ((m : ℝ) - 1), 4 * ((m : ℝ) - 1) ^ 2)) ∧
        parabolaChain m c ∈ E_N) ∧
      Function.Injective (fun c : Fin m => chirotopeOf (parabolaChain m c)) ∧
      (∀ (c : ℕ) (hc : c + 1 < m),
        DiffersByEdgeFlip
          (chirotopeOf (parabolaChain m ⟨c, Nat.lt_of_succ_lt hc⟩))
          (chirotopeOf (parabolaChain m ⟨c + 1, hc⟩))
          ⟨c, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hc)⟩ (Fin.last m)) ∧
      ¬ ClassConj1 E_N ∧ ¬ ClassConj2 E_N) ∧
    (equivClassOf (parabolaChain 3 ⟨0, Nat.zero_lt_succ 2⟩) = equivClassOf P4_plus ∨
     equivClassOf (parabolaChain 3 ⟨0, Nat.zero_lt_succ 2⟩) = reflectClass (equivClassOf P4_plus)) ∧
    (equivClassOf (parabolaChain 4 ⟨0, Nat.zero_lt_succ 3⟩) ∈ EquivClasses 5 ∧
     ¬ IsSingleChirotope (equivClassOf (parabolaChain 4 ⟨0, Nat.zero_lt_succ 3⟩)) ∧
     (classChirotopes (equivClassOf (parabolaChain 4 ⟨0, Nat.zero_lt_succ 3⟩))).ncard = 4) := by sorry

/-- **C15 (Theorem 14, `N = 6`):** `11,904` chirotopes, `9,048` classes (`7,344` single + `1,704` multi: `1,584` flip + `120` pinwheel). -/
theorem theorem12_classification_N6 :
    (RealizableChirotopes 6).ncard = 11904 ∧
    (EquivClasses 6).ncard = 9048 ∧
    { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 1 }.ncard = 7344 ∧
    { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 2 }.ncard = 840 ∧
    { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 3 }.ncard = 720 ∧
    { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 5 }.ncard = 144 ∧
    { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ HasOneEdgeFlip E }.ncard = 1584 ∧
    { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ ¬ HasOneEdgeFlip E }.ncard = 120 ∧
    { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ ¬ HasOneEdgeFlip E } =
      symmOrbitClass E_pin ∧
    (∀ E ∈ symmOrbitClass E_pin, (classChirotopes E).ncard = 2 ∧ ¬ HasOneEdgeFlip E) ∧
    (∀ E ∈ EquivClasses 6,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E)) := by sorry

/-- **C16 (Theorem 15, `N = 6`):** The flip-free class `E_pin` has the two chirotopes `χ₊, χ₋`; parts
`(o), (a), (b), (b'), (c)` describe it. Part `(d)`: both conjectures fail for each class `E'` in its
orbit (`120` classes by C15), and for every relabelling `π` and optional reflection taking `E_pin` to
`E'` the transported data hold: signs, hull vertices `π{2,3,5}` and `π{0,1,4}` (0-based), equations,
dimensions, coincident rotations exactly at the images of `{0,5}, {1,2}, {3,4}`, functional, `D'`,
arrays `d(t)` for `t > 2`, and the array `d` of `(b)`, as `d'(π x, π y) = d(x, y)`, with one choice of
`a*, b*, c*` for all `E'`, all `π` and both values of `refl`. -/
theorem theorem13_pinwheel_class :
    let χP := chirotopeOf P_pin_plus
    let χM := chirotopeOf P_pin_minus
    let A : Finset (Fin 6) := {0, 5}
    let B : Finset (Fin 6) := {1, 2}
    let C : Finset (Fin 6) := {3, 4}
    -- (o)
    IsConfig P_pin_plus ∧ IsConfig P_pin_minus ∧
    P_pin_minus ∈ E_pin ∧
    classChirotopes E_pin = {χP, χM} ∧
    χP ≠ χM ∧
    (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, χP a b c = 1 ∧ χM a b c = -1) ∧
    (∀ i j k : Fin 6, i < j → j < k →
      (χP i j k ≠ χM i j k ↔
        (i ∈ A ∧ j ∈ B ∧ k ∈ C) ∨ (i ∈ A ∧ j ∈ C ∧ k ∈ B) ∨
        (i ∈ B ∧ j ∈ A ∧ k ∈ C) ∨ (i ∈ B ∧ j ∈ C ∧ k ∈ A) ∨
        (i ∈ C ∧ j ∈ A ∧ k ∈ B) ∨ (i ∈ C ∧ j ∈ B ∧ k ∈ A))) ∧
    ¬ HasOneEdgeFlip E_pin ∧
    hullSize P_pin_plus = 3 ∧
    (∀ i : Fin 6, IsHullVertex P_pin_plus i ↔ (i = 2 ∨ i = 3 ∨ i = 5)) ∧
    hullSize P_pin_minus = 3 ∧
    (∀ i : Fin 6, IsHullVertex P_pin_minus i ↔ (i = 0 ∨ i = 1 ∨ i = 4)) ∧
    -- (a)
    (classAffineHull E_pin : Set (AngleVec 6)) =
      { θ | eqMatrixPin.mulVec θ = eqRhsPin } ∧
    Matrix.rank eqMatrixPin = 34 ∧
    Module.finrank ℝ (classTransSpace E_pin) = 26 ∧
    (let rotSet : Set (AngleVec 6) :=
        { v | ∃ χ ∈ ({χP, χM} : Set _), ∃ a b : Fin 6, a < b ∧ v = edgeRotVec χ a b };
      rotSet.ncard = 27 ∧
      (∀ a b : Fin 6, a < b →
        (edgeRotVec χP a b = edgeRotVec χM a b ↔
          (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4))) ∧
      Module.finrank ℝ (Submodule.span ℝ rotSet) = 25 ∧
      (∀ v ∈ rotSet, ellPin v = 0)) ∧
    (∀ P : Fin 6 → Pt2, IsConfig P → chirotopeOf P = χP → ellPin (angleVec P) = -(3 * Real.pi)) ∧
    (∀ P : Fin 6 → Pt2, IsConfig P → chirotopeOf P = χM → ellPin (angleVec P) = Real.pi) ∧
    -- (b)
    (∃ astar bstar cstar : ℝ,
      0 < astar ∧ 0 < bstar ∧ 0 < cstar ∧
      (15807105787 / 5000000000 : ℝ) ≤ astar ∧ astar ≤ (1264568463 / 400000000 : ℝ) ∧
      (let d : Fin 6 → Fin 6 → ℝ := fun x y =>
        if (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) then astar
        else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then bstar
        else if (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) then cstar
        else dist2 (Delta_pin x) (Delta_pin y);
      IsLengthArray d ∧
      (∀ blk : Fin 4 → Fin 6,
        (blk = ![0, 1, 2, 5] ∨ blk = ![1, 2, 3, 4] ∨ blk = ![0, 3, 4, 5]) →
        ∃ Q : Fin 4 → Pt2, IsConfig Q ∧
          (∀ i j k : Fin 4, chirotopeOf Q i j k = χP (blk i) (blk j) (blk k)) ∧
          (∀ i j : Fin 4, dist2 (Q i) (Q j) = d (blk i) (blk j))) ∧
      angleVecOfLengths d ∈ (classAffineHull E_pin : Set (AngleVec 6)) ∩ SineSet 6 ∧
      cayleyMenger4 d 1 2 3 5 < 0 ∧
      cayleyMenger4 d 0 1 2 3 < 0 ∧
      ¬ IsRealizable (angleVecOfLengths d))) ∧
    -- (b')
    (∀ t : ℝ, 2 < t →
      IsLengthArray (d_pin t) ∧
      angleVecOfLengths (d_pin t) ∈ (classAffineHull E_pin : Set (AngleVec 6)) ∩ SineSet 6 ∧
      ¬ IsEuclideanUpToScale (d_pin t) ∧
      ¬ IsRealizable (angleVecOfLengths (d_pin t))) ∧
    (∀ t1 t2 : ℝ, 2 < t1 → 2 < t2 →
      angleVecOfLengths (d_pin t1) = angleVecOfLengths (d_pin t2) → t1 = t2) ∧
    -- (c)
    IsConfig D'_pin ∧
    chirotopeOf D'_pin ≠ χP ∧ chirotopeOf D'_pin ≠ χM ∧
    (∃ i j k, chirotopeOf D'_pin i j k ≠ -(χP i j k)) ∧
    (∃ i j k, chirotopeOf D'_pin i j k ≠ -(χM i j k)) ∧
    angleVec D'_pin ∈ (classAffineHull E_pin : Set (AngleVec 6)) ∩ SineSet 6 ∧
    IsRealizable (angleVec D'_pin) ∧
    angleVec D'_pin ∉ angleImage E_pin ∧
    -- (d) transfer to the 120 orbit classes, for every presentation, with one array `d` for all
    (∃ astar bstar cstar : ℝ, 0 < astar ∧ 0 < bstar ∧ 0 < cstar ∧
      (15807105787 / 5000000000 : ℝ) ≤ astar ∧ astar ≤ (1264568463 / 400000000 : ℝ) ∧
      let d : Fin 6 → Fin 6 → ℝ := fun x y =>
        if (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) then astar
        else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then bstar
        else if (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) then cstar
        else dist2 (Delta_pin x) (Delta_pin y);
      ∀ E' ∈ symmOrbitClass E_pin,
      ¬ ClassConj1 E' ∧ ¬ ClassConj2 E' ∧
      ∀ (π : Equiv.Perm (Fin 6)) (refl : Bool),
        E' = (if refl then reflectClass (relabelClass π E_pin) else relabelClass π E_pin) →
        let T : (Fin 6 → Pt2) → (Fin 6 → Pt2) :=
          fun Q => if refl then reflectConfig (relabelConfig π Q) else relabelConfig π Q
        let P'P := T P_pin_plus; let P'M := T P_pin_minus
        let χ'P := chirotopeOf P'P
        let χ'M := chirotopeOf P'M
        let permInvΘ : AngleVec 6 → AngleVec 6 :=
          fun θ s => slotVal θ (π s.node) (π s.p1) (π s.p2)
        let permD : (Fin 6 → Fin 6 → ℝ) → (Fin 6 → Fin 6 → ℝ) :=
          fun d x y => d (π.symm x) (π.symm y)
        E' = equivClassOf P'P ∧ IsConfig P'P ∧ IsConfig P'M ∧ P'M ∈ E' ∧
        classChirotopes E' = {χ'P, χ'M} ∧ χ'P ≠ χ'M ∧
        (∀ i j k : Fin 6, χ'P (π i) (π j) (π k) = (if refl then -(χP i j k) else χP i j k) ∧
          χ'M (π i) (π j) (π k) = (if refl then -(χM i j k) else χM i j k)) ∧
        (∀ i j k : Fin 6, χ'P (π i) (π j) (π k) ≠ χ'M (π i) (π j) (π k) ↔ χP i j k ≠ χM i j k) ∧
        ¬ HasOneEdgeFlip E' ∧
        hullSize P'P = 3 ∧ (∀ i : Fin 6, IsHullVertex P'P (π i) ↔ (i = 2 ∨ i = 3 ∨ i = 5)) ∧
        hullSize P'M = 3 ∧ (∀ i : Fin 6, IsHullVertex P'M (π i) ↔ (i = 0 ∨ i = 1 ∨ i = 4)) ∧
        (classAffineHull E' : Set (AngleVec 6)) =
          { θ | eqMatrixPin.mulVec (permInvΘ θ) = eqRhsPin } ∧
        Module.finrank ℝ (classTransSpace E') = 26 ∧
        (let rotSet' : Set (AngleVec 6) :=
            { v | ∃ χ ∈ ({χ'P, χ'M} : Set _), ∃ a b : Fin 6, a < b ∧ v = edgeRotVec χ a b };
          rotSet'.ncard = 27 ∧
          (∀ a b : Fin 6, a < b → (edgeRotVec χ'P (π a) (π b) = edgeRotVec χ'M (π a) (π b) ↔
            (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4))) ∧
          Module.finrank ℝ (Submodule.span ℝ rotSet') = 25 ∧
          (∀ v ∈ rotSet', ellPin (permInvΘ v) = 0)) ∧
        (∀ P : Fin 6 → Pt2, IsConfig P → chirotopeOf P = χ'P →
          ellPin (permInvΘ (angleVec P)) = -(3 * Real.pi)) ∧
        (∀ P : Fin 6 → Pt2, IsConfig P → chirotopeOf P = χ'M →
          ellPin (permInvΘ (angleVec P)) = Real.pi) ∧
        (IsLengthArray (permD d) ∧
          (∀ blk : Fin 4 → Fin 6,
            (blk = ![0, 1, 2, 5] ∨ blk = ![1, 2, 3, 4] ∨ blk = ![0, 3, 4, 5]) →
            ∃ Q : Fin 4 → Pt2, IsConfig Q ∧
              (∀ i j k : Fin 4, chirotopeOf Q i j k = χ'P (π (blk i)) (π (blk j)) (π (blk k))) ∧
              (∀ i j : Fin 4, dist2 (Q i) (Q j) = permD d (π (blk i)) (π (blk j)))) ∧
          angleVecOfLengths (permD d) ∈ (classAffineHull E' : Set (AngleVec 6)) ∩ SineSet 6 ∧
          cayleyMenger4 (permD d) (π 1) (π 2) (π 3) (π 5) < 0 ∧
          cayleyMenger4 (permD d) (π 0) (π 1) (π 2) (π 3) < 0 ∧
          ¬ IsRealizable (angleVecOfLengths (permD d))) ∧
        (∀ t : ℝ, 2 < t →
          IsLengthArray (permD (d_pin t)) ∧
          angleVecOfLengths (permD (d_pin t)) ∈ (classAffineHull E' : Set (AngleVec 6)) ∩ SineSet 6 ∧
          ¬ IsEuclideanUpToScale (permD (d_pin t)) ∧
          ¬ IsRealizable (angleVecOfLengths (permD (d_pin t)))) ∧
        (∀ t1 t2 : ℝ, 2 < t1 → 2 < t2 →
          angleVecOfLengths (permD (d_pin t1)) = angleVecOfLengths (permD (d_pin t2)) → t1 = t2) ∧
        IsConfig (T D'_pin) ∧
        chirotopeOf (T D'_pin) ≠ χ'P ∧ chirotopeOf (T D'_pin) ≠ χ'M ∧
        (∃ i j k, chirotopeOf (T D'_pin) i j k ≠ -(χ'P i j k)) ∧
        (∃ i j k, chirotopeOf (T D'_pin) i j k ≠ -(χ'M i j k)) ∧
        angleVec (T D'_pin) ∈ (classAffineHull E' : Set (AngleVec 6)) ∩ SineSet 6 ∧
        IsRealizable (angleVec (T D'_pin)) ∧ angleVec (T D'_pin) ∉ angleImage E') := by sorry

/-- **C17 (Theorem 3, `N ≥ 3`):** A vector `θ ∈ (0, π)^M` satisfies `(T)` and lies in `Σ` iff
`θ = θ(d)` for a length array `d`, unique up to positive scale; `θ(d)` is realizable iff `d` is
planar up to scale; `Λ(E) ∩ Σ` is the set of `θ(d) ∈ Λ(E)`. If the chirotope is constant over `E` on
a set of at least `4` labels, every length array `d` with `θ(d) ∈ Λ(E)` restricts there to the
distances of a planar configuration with that chirotope. -/
theorem theorem14_length_form {N : ℕ} (hN : 3 ≤ N) :
    (∀ θ : AngleVec N, InOpenCube θ →
      ((SatisfiesT θ ∧ θ ∈ SineSet N) ↔
        ∃ d : Fin N → Fin N → ℝ, IsLengthArray d ∧ angleVecOfLengths d = θ)) ∧
    (∀ θ : AngleVec N, InOpenCube θ → SatisfiesT θ → θ ∈ SineSet N →
      let r : Fin N → Fin N → Fin N → ℝ :=
        fun i j k => Real.sin (slotVal θ k i j) / Real.sin (slotVal θ j i k)
      let i0 : Fin N := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN⟩
      let i1 : Fin N := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hN⟩
      let d0 : Fin N → Fin N → ℝ := fun j k =>
        if j = k then 0
        else if j = i0 then (if k = i1 then 1 else r i0 k i1)
        else if k = i0 then (if j = i1 then 1 else r i0 j i1)
        else (if j = i1 then 1 else r i0 j i1) * r j k i0
      IsLengthArray d0 ∧ angleVecOfLengths d0 = θ) ∧
    (∀ d1 d2 : Fin N → Fin N → ℝ, IsLengthArray d1 → IsLengthArray d2 →
      angleVecOfLengths d1 = angleVecOfLengths d2 →
      ∃ lam : ℝ, 0 < lam ∧ ∀ x y : Fin N, d2 x y = lam * d1 x y) ∧
    (∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
      (IsRealizable (angleVecOfLengths d) ↔ IsPlanarUpToScale d)) ∧
    (∀ E : Set (Fin N → Pt2), IsEquivClass E →
      ((classAffineHull E : Set (AngleVec N)) ∩ SineSet N =
        { θ | ∃ d : Fin N → Fin N → ℝ, IsLengthArray d ∧ angleVecOfLengths d = θ ∧
              θ ∈ (classAffineHull E : Set (AngleVec N)) }) ∧
      (ClassConj1 E ↔ ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
        angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) → IsPlanarUpToScale d)) ∧
    (∀ E : Set (Fin N → Pt2), IsEquivClass E →
      ∀ (k : ℕ) (hk : 4 ≤ k) (emb : Fin k → Fin N), Function.Injective emb →
      ∀ χ_S : Fin k → Fin k → Fin k → ℤ,
      (∀ P ∈ E, ∀ a b c : Fin k, chirotopeOf P (emb a) (emb b) (emb c) = χ_S a b c) →
      ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
      angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) →
      ∃ Q : Fin k → Pt2, IsConfig Q ∧ chirotopeOf Q = χ_S ∧
        ∀ a b : Fin k, dist2 (Q a) (Q b) = d (emb a) (emb b)) := by sorry

/-- **C18 (Corollary 16):** Summary for `N = 3`, `N = 4, 5`, all `N ≥ 4`, all `N ≥ 6`, `N = 6`, and the
length-array forms of both conjectures for all `N ≥ 3`; clauses (a)-(f) give each range. -/
theorem corollary11_summary :
    -- (a) N = 3
    (∀ E ∈ EquivClasses 3, ClassConj1 E ∧ ClassConj2 E) ∧
    -- (b) N = 4, 5: single-chirotope iff every member has hull size >= 4; otherwise E has a flip pair
    (∀ E ∈ EquivClasses 4,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P) ∧
      (¬ IsSingleChirotope E → HasOneEdgeFlip E)) ∧
    (∀ E ∈ EquivClasses 5,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P) ∧
      (¬ IsSingleChirotope E → HasOneEdgeFlip E)) ∧
    -- (c) General N >= 4
    (∀ (N : ℕ) (hN : 4 ≤ N) (E : Set (Fin N → Pt2)), IsEquivClass E →
      ((∃ P ∈ E, 4 ≤ hullSize P) → IsSingleChirotope E) ∧
      (IsSingleChirotope E → ClassConj1 E ∧ ClassConj2 E) ∧
      (HasOneEdgeFlip E → ¬ ClassConj1 E ∧ ¬ ClassConj2 E)) ∧
    (∀ (N : ℕ) (hN : 4 ≤ N), ∃ E ∈ EquivClasses N,
      (∀ P ∈ E, hullSize P = 3) ∧ ¬ ClassConj1 E ∧ ¬ ClassConj2 E) ∧
    -- (d) General N >= 6: triangular single-chirotope classes exist
    (∀ (N : ℕ) (hN : 6 ≤ N), ∃ E ∈ EquivClasses N,
      (∀ P ∈ E, hullSize P = 3) ∧ IsSingleChirotope E ∧ ClassConj1 E ∧ ClassConj2 E) ∧
    -- (e) N = 6 classification
    (∀ E ∈ EquivClasses 6,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (¬ IsSingleChirotope E → HasOneEdgeFlip E ∨ E ∈ symmOrbitClass E_pin)) ∧
    -- (f) General N >= 3 length-array characterizations of both conjectures
    (∀ (N : ℕ) (hN : 3 ≤ N) (E : Set (Fin N → Pt2)), IsEquivClass E →
      (ClassConj1 E ↔ ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
        angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) → IsPlanarUpToScale d) ∧
      (ClassConj2 E ↔ ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
        angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) →
        ∃ (lam : ℝ) (Q : Fin N → Pt2), 0 < lam ∧ Q ∈ E ∧
          ∀ x y : Fin N, x ≠ y → dist2 (Q x) (Q y) = lam * d x y)) := by sorry

end PlanarAngleClass
