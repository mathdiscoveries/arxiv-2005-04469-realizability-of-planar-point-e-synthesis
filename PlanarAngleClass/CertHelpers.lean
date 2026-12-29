/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Reusable Pure-Kernel Certificate Helpers

Shared linear-algebra rank/subspace certification (via exact sparse integer minor
inverses `S * B = D • I`, with zero floating point and zero `native_decide`) and
compact `Fin N` chirotope/radial-signature helpers used by `ClassN4`, `ClassN5`,
`Pinwheel`, and `ClassN6`.
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. Exact Integer-Inverse Rank & Affine-Hull Certification -/

/-- If `v : Fin k → V` admits linear functionals `f : Fin k → (V →ₗ[ℝ] ℝ)` and an
integer matrix `B` with nonzero `D : ℤ` such that `∑ m, B i m * f m (v j) = D δ_{ij}`,
then `v` is linearly independent over `ℝ`. -/
theorem linearIndependent_of_left_inv_int {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (v : Fin k → V) (f : Fin k → (V →ₗ[ℝ] ℝ))
    (B : Fin k → Fin k → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hinv : ∀ i j : Fin k,
      (∑ m : Fin k, (B i m : ℝ) * f m (v j)) = if i = j then (D : ℝ) else 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hfm : ∀ m : Fin k, (∑ j : Fin k, c j * f m (v j)) = 0 := by
    intro m
    have h0 := congrArg (f m) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    exact h0
  have hsum : (∑ m : Fin k, (B i m : ℝ) * (∑ j : Fin k, c j * f m (v j))) = 0 := by
    simp [hfm]
  have hswap : (∑ m : Fin k, (B i m : ℝ) * (∑ j : Fin k, c j * f m (v j))) =
      ∑ j : Fin k, c j * (∑ m : Fin k, (B i m : ℝ) * f m (v j)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hswap] at hsum
  simp_rw [hinv] at hsum
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  have hD' : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD
  exact (mul_eq_zero.mp hsum).resolve_right hD'

/-- Specialization of `linearIndependent_of_left_inv_int` to families in `AngleVec N`,
yielding `k ≤ finrank (span (Set.range v))`. -/
theorem finrank_span_ge_of_left_inv_int {N k : ℕ}
    (v : Fin k → AngleVec N) (r : Fin k → Slot N)
    (B : Fin k → Fin k → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hinv : ∀ i j : Fin k,
      (∑ m : Fin k, (B i m : ℝ) * v j (r m)) = if i = j then (D : ℝ) else 0) :
    k ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  let f : Fin k → (AngleVec N →ₗ[ℝ] ℝ) := fun m => LinearMap.proj (r m)
  have hli : LinearIndependent ℝ v :=
    linearIndependent_of_left_inv_int v f B D hD (fun i j => by simpa [f] using hinv i j)
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card (Fin k) :=
    finrank_span_eq_card hli
  rw [hfr, Fintype.card_fin]

/-- Right-inverse integer minor certificate for `k ≤ Matrix.rank M`:
if `r : Fin k → R`, `c : Fin k → C` (injective), `B : Fin k → Fin k → ℤ`, `D ≠ 0` satisfy
`∑ m, M (r i) (c m) * B m j = D δ_{ij}`, then `k ≤ Matrix.rank M`. -/
theorem matrix_rank_ge_of_right_inv_int {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] {k : ℕ}
    (M : Matrix R C ℝ) (r : Fin k → R) (c : Fin k → C) (hc : Function.Injective c)
    (B : Fin k → Fin k → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hinv : ∀ i j : Fin k,
      (∑ m : Fin k, M (r i) (c m) * (B m j : ℝ)) = if i = j then (D : ℝ) else 0) :
    k ≤ Matrix.rank M := by
  let proj : LinearMap.range M.mulVecLin →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w i => w.1 (r i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := by
    intro y
    let x : C → ℝ := fun col =>
      ∑ m : Fin k, if c m = col then ∑ j : Fin k, (B m j : ℝ) * (y j / (D : ℝ)) else 0
    refine ⟨⟨M.mulVec x, ⟨x, rfl⟩⟩, ?_⟩
    funext i
    change (M.mulVec x) (r i) = y i
    unfold Matrix.mulVec dotProduct
    simp_rw [x, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ m : Fin k,
        (∑ col : C, M (r i) col *
          if c m = col then ∑ j : Fin k, (B m j : ℝ) * (y j / (D : ℝ)) else 0) =
        M (r i) (c m) * ∑ j : Fin k, (B m j : ℝ) * (y j / (D : ℝ)) := by
      intro m
      rw [Finset.sum_eq_single (c m)]
      · simp
      · intro col _ hne
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ (c m)) h
    simp_rw [hstep]
    have hswap : (∑ m : Fin k, M (r i) (c m) * ∑ j : Fin k, (B m j : ℝ) * (y j / (D : ℝ))) =
        ∑ j : Fin k, (y j / (D : ℝ)) * (∑ m : Fin k, M (r i) (c m) * (B m j : ℝ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hswap]
    simp_rw [hinv]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hD' : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD
    exact div_mul_cancel₀ (y i) hD'
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Matrix.rank, Module.finrank_pi] using hle

/-- Master rank-nullity + affine-hull closure theorem:
given `E` containing `P0`, a linear system `M θ = rhs` holding on `E`, a subspace
`V ≤ classTransSpace E`, and complementary lower bounds `k_eq ≤ rank M`, `k_tr ≤ finrank V`
with `k_eq + k_tr = Fintype.card (Slot N)`, all inequalities become equalities and
`Λ(E) = {θ | M θ = rhs}`, `T(E) = V = ker M`. -/
theorem affineHull_eq_of_rank_bounds {N : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {E : Set (Fin N → Pt2)} {P0 : Fin N → Pt2} (hP0 : P0 ∈ E)
    (M : Matrix R (Slot N) ℝ) (rhs : R → ℝ)
    (heq_E : ∀ P ∈ E, M.mulVec (angleVec P) = rhs)
    (V : Submodule ℝ (AngleVec N)) (hV : V ≤ classTransSpace E)
    {k_eq k_tr : ℕ}
    (hrank_ge : k_eq ≤ Matrix.rank M)
    (hV_ge : k_tr ≤ Module.finrank ℝ V)
    (hsum : k_eq + k_tr = Fintype.card (Slot N)) :
    (classAffineHull E : Set (AngleVec N)) = { θ | M.mulVec θ = rhs } ∧
    Matrix.rank M = k_eq ∧
    Module.finrank ℝ (classTransSpace E) = k_tr ∧
    classTransSpace E = V ∧
    classTransSpace E = LinearMap.ker M.mulVecLin := by
  -- 1. Build the affine subspace S = { θ | M θ = rhs }
  let S : AffineSubspace ℝ (AngleVec N) :=
    { carrier := { θ | M.mulVec θ = rhs }
      smul_vsub_vadd_mem' := fun c p1 p2 p3 hp1 hp2 hp3 => by
        show M.mulVec (c • (p1 - p2) + p3) = rhs
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, hp1, hp2, hp3,
          sub_self, smul_zero, zero_add] }
  have hP0_mem : angleVec P0 ∈ S := heq_E P0 hP0
  have hdir_S : S.direction = LinearMap.ker M.mulVecLin := by
    ext v
    constructor
    · intro hv
      have h1 : v + angleVec P0 ∈ S := AffineSubspace.vadd_mem_of_mem_direction hv hP0_mem
      show M.mulVec v = 0
      have hsub : v = (v + angleVec P0) - angleVec P0 := by abel
      rw [hsub, Matrix.mulVec_sub, h1, hP0_mem, sub_self]
    · intro hv
      change M.mulVec v = 0 at hv
      have h1 : v + angleVec P0 ∈ S := by
        show M.mulVec (v + angleVec P0) = rhs
        rw [Matrix.mulVec_add, hv, hP0_mem, zero_add]
      simpa using AffineSubspace.vsub_mem_direction h1 hP0_mem
  -- 2. classAffineHull E ≤ S, hence classTransSpace E ≤ ker M
  have hsub_aff : classAffineHull E ≤ S := by
    unfold classAffineHull
    rw [affineSpan_le]
    rintro _ ⟨P, hP, rfl⟩
    exact heq_E P hP
  have hdir_aff : (classAffineHull E).direction = classTransSpace E :=
    direction_affineSpan ℝ (angleImage E)
  have hsub_dir : classTransSpace E ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    rw [← hdir_aff] at hv
    have hv' : v ∈ S.direction := AffineSubspace.direction_le hsub_aff hv
    rwa [hdir_S] at hv'
  -- 3. Rank-nullity on M.mulVecLin
  have hrn : Module.finrank ℝ (LinearMap.range M.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card (Slot N) := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rwa [Module.finrank_fintype_fun_eq_card] at h
  have hrank_def : Matrix.rank M = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  have hV_le_tr : Module.finrank ℝ V ≤ Module.finrank ℝ (classTransSpace E) :=
    Submodule.finrank_mono hV
  have htr_le_ker : Module.finrank ℝ (classTransSpace E) ≤
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_mono hsub_dir
  have hrank_eq : Matrix.rank M = k_eq := by omega
  have hker_eq : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = k_tr := by omega
  have htr_eq : Module.finrank ℝ (classTransSpace E) = k_tr := by omega
  have hV_eq_dim : Module.finrank ℝ V = Module.finrank ℝ (classTransSpace E) := by omega
  have hV_eq : classTransSpace E = V :=
    (Submodule.eq_of_le_of_finrank_eq hV hV_eq_dim).symm
  have htr_eq_ker : classTransSpace E = LinearMap.ker M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hsub_dir (htr_eq.trans hker_eq.symm)
  -- 4. Equal directions + shared point angleVec P0 ⇒ classAffineHull E = S
  have haff_eq : classAffineHull E = S := by
    have hP0_aff : angleVec P0 ∈ classAffineHull E :=
      subset_affineSpan ℝ (angleImage E) ⟨P0, hP0, rfl⟩
    have hdir_eq : (classAffineHull E).direction = S.direction := by
      rw [hdir_aff, hdir_S]; exact htr_eq_ker
    ext θ
    constructor
    · intro hθ; exact hsub_aff hθ
    · intro hθ
      have hv : θ -ᵥ angleVec P0 ∈ (classAffineHull E).direction := by
        rw [hdir_eq]
        exact AffineSubspace.vsub_mem_direction hθ hP0_mem
      have hadd := AffineSubspace.vadd_mem_of_mem_direction hv hP0_aff
      simpa using hadd
  exact ⟨congrArg SetLike.coe haff_eq, hrank_eq, htr_eq, hV_eq, htr_eq_ker⟩

/-- Helper for `Fintype.card (Slot N) = N * (N - 1) * (N - 2) / 2` (and concrete `N = 4, 5, 6`). -/
theorem card_slot_4 : Fintype.card (Slot 4) = 12 := by decide
theorem card_slot_5 : Fintype.card (Slot 5) = 30 := by decide
theorem card_slot_6 : Fintype.card (Slot 6) = 60 := by decide

/-- Helper: integer matrix-dot check cast to `ℝ` equals real sum. -/
theorem int_sum_eq_real {k : ℕ} (f g : Fin k → ℤ) (D : ℤ)
    (h : (∑ m : Fin k, f m * g m) = D) :
    (∑ m : Fin k, (f m : ℝ) * (g m : ℝ)) = (D : ℝ) := by
  have := congrArg (Int.cast : ℤ → ℝ) h
  simpa using this

/-- Helper: sparse list fold over `(Fin k × ℤ)` matches `Finset.sum` when a function
vanishes outside the deduplicated support list. -/
theorem sum_eq_list_foldl {k : ℕ} (l : List (Fin k × ℤ)) (f g : Fin k → ℤ)
    (hnodup : (l.map Prod.fst).Nodup)
    (hmatch : ∀ p ∈ l, f p.1 = p.2)
    (hzero : ∀ m : Fin k, m ∉ l.map Prod.fst → f m = 0) :
    (∑ m : Fin k, f m * g m) = l.foldl (fun acc p => acc + p.2 * g p.1) 0 := by
  have hfold : ∀ (xs : List (Fin k × ℤ)) (a : ℤ),
      xs.foldl (fun acc p => acc + p.2 * g p.1) a =
      a + (xs.map fun p => p.2 * g p.1).sum := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hfold, zero_add]
  have hsub : (∑ m : Fin k, f m * g m) = ∑ m ∈ (l.map Prod.fst).toFinset, f m * g m := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    rw [List.mem_toFinset] at hm
    rw [hzero m hm, zero_mul]
  rw [hsub]
  clear hzero hsub hfold
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
    have hnot : hd.1 ∉ (tl.map Prod.fst).toFinset := by
      rw [List.mem_toFinset]; exact hnodup.1
    rw [Finset.sum_insert hnot, hmatch hd (by simp),
      ih hnodup.2 (fun p hp => hmatch p (List.mem_cons_of_mem hd hp))]

/-! ### 2. `edgeRotVec` Integer Value Helper -/

/-- Exact integer entry of `edgeRotVec χ a b` at slot `s`. -/
def edgeRotInt {N : ℕ} (χ : Fin N → Fin N → Fin N → ℤ) (a b : Fin N) (s : Slot N) : ℤ :=
  if a = b then 0
  else if s.node = a ∧ s.p1 = b then χ a s.p2 b
  else if s.node = a ∧ s.p2 = b then χ a s.p1 b
  else if s.node = b ∧ s.p1 = a then χ b s.p2 a
  else if s.node = b ∧ s.p2 = a then χ b s.p1 a
  else 0

theorem edgeRotVec_eq_intCast {N : ℕ} (χ : Fin N → Fin N → Fin N → ℤ) (a b : Fin N) (s : Slot N) :
    edgeRotVec χ a b s = (edgeRotInt χ a b s : ℝ) := by
  unfold edgeRotVec edgeRotInt
  split_ifs <;> simp

/-- `slotBasis` integer entry (`0` or `1`). -/
def slotBasisInt {N : ℕ} (i j k : Fin N) (s : Slot N) : ℤ :=
  if s.node = i ∧ ((s.p1 = j ∧ s.p2 = k) ∨ (s.p1 = k ∧ s.p2 = j)) then 1 else 0

theorem slotBasis_eq_intCast {N : ℕ} (i j k : Fin N) (s : Slot N) :
    slotBasis i j k s = (slotBasisInt i j k s : ℝ) := by
  unfold slotBasis slotBasisInt
  split_ifs <;> simp

/-! ### 3. General Chirotope & Radial-Class Cardinality Helpers -/

/-- Any realizable chirotope satisfies the `(P4)` Plücker sign law on distinct labels.
The alternating sign axioms are `chirotopeOf_isAltSign`. -/
theorem IsConfig.chirotope_P4 {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P)
    (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ (chirotopeOf P b c d = -chirotopeOf P a c d ∧
       chirotopeOf P b c d = chirotopeOf P a b d ∧
       chirotopeOf P b c d = -chirotopeOf P a b c) := by
  rintro ⟨h1, h2, h3⟩
  have hp4 := orientDet_P4 (P a) (P b) (P c) (P d)
  have hd1 := hP.2 b c d hbc hbd hcd
  have hd2 := hP.2 a c d hac had hcd
  have hd3 := hP.2 a b d hab had hbd
  have hd4 := hP.2 a b c hab hac hbc
  unfold chirotopeOf at h1 h2 h3
  rcases signR_ne_zero hd1 with hs | hs
  · have p1 : 0 < orientDet (P b) (P c) (P d) := signR_eq_one_iff.mp hs
    have p2 : orientDet (P a) (P c) (P d) < 0 := signR_eq_neg_one_iff.mp (by omega)
    have p3 : 0 < orientDet (P a) (P b) (P d) := signR_eq_one_iff.mp (by omega)
    have p4 : orientDet (P a) (P b) (P c) < 0 := signR_eq_neg_one_iff.mp (by omega)
    linarith
  · have n1 : orientDet (P b) (P c) (P d) < 0 := signR_eq_neg_one_iff.mp hs
    have n2 : 0 < orientDet (P a) (P c) (P d) := signR_eq_one_iff.mp (by omega)
    have n3 : orientDet (P a) (P b) (P d) < 0 := signR_eq_neg_one_iff.mp (by omega)
    have n4 : 0 < orientDet (P a) (P b) (P c) := signR_eq_one_iff.mp (by omega)
    linarith

/-- `classChirotopes (relabelClass π E)` has the same cardinality as `classChirotopes E`. -/
theorem ncard_classChirotopes_relabel {N : ℕ} (π : Equiv.Perm (Fin N)) (E : Set (Fin N → Pt2)) :
    (classChirotopes (relabelClass π E)).ncard = (classChirotopes E).ncard := by
  let f : (Fin N → Fin N → Fin N → ℤ) → (Fin N → Fin N → Fin N → ℤ) :=
    fun χ i j k => χ (π.symm i) (π.symm j) (π.symm k)
  have hf_inj : Function.Injective f := by
    intro χ₁ χ₂ h
    funext i j k
    have := congrFun (congrFun (congrFun h (π i)) (π j)) (π k)
    simpa [f] using this
  have himg : classChirotopes (relabelClass π E) = f '' classChirotopes E := by
    ext χ; constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨chirotopeOf P, ⟨P, hP, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨relabelConfig π P, ⟨P, hP, rfl⟩, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ hf_inj]

/-- `classChirotopes (reflectClass E)` has the same cardinality as `classChirotopes E`. -/
theorem ncard_classChirotopes_reflect {N : ℕ} {E : Set (Fin N → Pt2)}
    (hE : ∀ P ∈ E, IsConfig P) :
    (classChirotopes (reflectClass E)).ncard = (classChirotopes E).ncard := by
  let f : (Fin N → Fin N → Fin N → ℤ) → (Fin N → Fin N → Fin N → ℤ) :=
    fun χ i j k => -(χ i j k)
  have hf_inj : Function.Injective f := by
    intro χ₁ χ₂ h
    funext i j k
    have := congrFun (congrFun (congrFun h i) j) k
    dsimp only [f] at this
    omega
  have himg : classChirotopes (reflectClass E) = f '' classChirotopes E := by
    ext χ; constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      refine ⟨chirotopeOf P, ⟨P, hP, rfl⟩, ?_⟩
      funext i j k; exact (reflectConfig_chirotope (hE P hP) i j k).symm
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      refine ⟨reflectConfig P, ⟨P, hP, rfl⟩, ?_⟩
      funext i j k; exact reflectConfig_chirotope (hE P hP) i j k
  rw [himg, Set.ncard_image_of_injective _ hf_inj]

/-- `HasOneEdgeFlip` is invariant under `relabelClass`. -/
theorem hasOneEdgeFlip_relabel_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (E : Set (Fin N → Pt2)) :
    HasOneEdgeFlip (relabelClass π E) ↔ HasOneEdgeFlip E := by
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨P', hP', rfl⟩, u, v, huv, hfl⟩
    refine ⟨P, hP, P', hP', π.symm u, π.symm v, fun h => huv (π.symm.injective h), ?_⟩
    intro x y z hxy hxz hyz
    have h := hfl (π x) (π y) (π z)
      (fun h => hxy (π.injective h)) (fun h => hxz (π.injective h)) (fun h => hyz (π.injective h))
    simp only [relabelConfig_chirotope, Equiv.symm_apply_apply] at h
    have heq : ((π.symm u = x ∨ π.symm u = y ∨ π.symm u = z) ∧
                (π.symm v = x ∨ π.symm v = y ∨ π.symm v = z)) ↔
               ((u = π x ∨ u = π y ∨ u = π z) ∧ (v = π x ∨ v = π y ∨ v = π z)) := by
      simp [Equiv.symm_apply_eq]
    simpa [heq] using h
  · rintro ⟨P, hP, P', hP', u, v, huv, hfl⟩
    refine ⟨relabelConfig π P, ⟨P, hP, rfl⟩, relabelConfig π P', ⟨P', hP', rfl⟩,
      π u, π v, fun h => huv (π.injective h), ?_⟩
    intro x y z hxy hxz hyz
    have h := hfl (π.symm x) (π.symm y) (π.symm z)
      (fun h => hxy (π.symm.injective h)) (fun h => hxz (π.symm.injective h))
      (fun h => hyz (π.symm.injective h))
    have heq : ((π u = x ∨ π u = y ∨ π u = z) ∧ (π v = x ∨ π v = y ∨ π v = z)) ↔
               ((u = π.symm x ∨ u = π.symm y ∨ u = π.symm z) ∧
                (v = π.symm x ∨ v = π.symm y ∨ v = π.symm z)) := by
      simp [Equiv.eq_symm_apply]
    simpa [relabelConfig_chirotope, heq] using h

/-- `HasOneEdgeFlip` is invariant under `reflectClass`. -/
theorem hasOneEdgeFlip_reflect_iff {N : ℕ} {E : Set (Fin N → Pt2)}
    (hE : ∀ P ∈ E, IsConfig P) :
    HasOneEdgeFlip (reflectClass E) ↔ HasOneEdgeFlip E := by
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨P', hP', rfl⟩, u, v, huv, hfl⟩
    refine ⟨P, hP, P', hP', u, v, huv, fun x y z hxy hxz hyz => ?_⟩
    have h := hfl x y z hxy hxz hyz
    rw [reflectConfig_chirotope (hE P hP), reflectConfig_chirotope (hE P' hP')] at h
    split_ifs at h ⊢ <;> omega
  · rintro ⟨P, hP, P', hP', u, v, huv, hfl⟩
    refine ⟨reflectConfig P, ⟨P, hP, rfl⟩, reflectConfig P', ⟨P', hP', rfl⟩,
      u, v, huv, fun x y z hxy hxz hyz => ?_⟩
    have h := hfl x y z hxy hxz hyz
    rw [reflectConfig_chirotope (hE P hP), reflectConfig_chirotope (hE P' hP')]
    split_ifs at h ⊢ <;> omega

/-- `IsSingleChirotope` is invariant under `relabelClass` and `reflectClass`. -/
theorem isSingleChirotope_relabel_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (E : Set (Fin N → Pt2)) :
    IsSingleChirotope (relabelClass π E) ↔ IsSingleChirotope E := by
  unfold IsSingleChirotope
  constructor
  · intro h P hP Q hQ
    have := h (relabelConfig π P) ⟨P, hP, rfl⟩ (relabelConfig π Q) ⟨Q, hQ, rfl⟩
    funext i j k
    have h1 := congrFun (congrFun (congrFun this (π i)) (π j)) (π k)
    simpa [relabelConfig_chirotope] using h1
  · intro h R1 hR1 R2 hR2
    rcases hR1 with ⟨P, hP, rfl⟩
    rcases hR2 with ⟨Q, hQ, rfl⟩
    funext i j k
    exact congrFun (congrFun (congrFun (h P hP Q hQ) (π.symm i)) (π.symm j)) (π.symm k)

theorem isSingleChirotope_reflect_iff {N : ℕ} {E : Set (Fin N → Pt2)}
    (hE : ∀ P ∈ E, IsConfig P) :
    IsSingleChirotope (reflectClass E) ↔ IsSingleChirotope E := by
  unfold IsSingleChirotope
  constructor
  · intro h P hP Q hQ
    have := h (reflectConfig P) ⟨P, hP, rfl⟩ (reflectConfig Q) ⟨Q, hQ, rfl⟩
    funext i j k
    have h1 := congrFun (congrFun (congrFun this i) j) k
    rw [reflectConfig_chirotope (hE P hP), reflectConfig_chirotope (hE Q hQ)] at h1
    omega
  · intro h R1 hR1 R2 hR2
    rcases hR1 with ⟨P, hP, rfl⟩
    rcases hR2 with ⟨Q, hQ, rfl⟩
    funext i j k
    rw [reflectConfig_chirotope (hE P hP), reflectConfig_chirotope (hE Q hQ)]
    exact congrArg Neg.neg (congrFun (congrFun (congrFun (h P hP Q hQ) i) j) k)

end PlanarAngleClass
