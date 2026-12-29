/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.Basic

/-!
# General Results for All `N` (Theorems 0, 1, 2, 3, and Proposition 4)

Proves:
- `theorem0_three_points` (`N = 3`)
- `theorem1_prime_fixed_sign` (fixed-sign reconstruction, all `N ≥ 4`)
- `theorem1_single_chirotope` (single-chirotope sufficiency and similarity rigidity, all `N ≥ 4`)
- `prop3_spatial_witness` (points of `ℝ³`, pairwise distinct, no three collinear and not all
  coplanar, whose angle vector lies in `Λ(E)` refute both conjectures for `E`)
- `theorem14_length_form` (length-array characterization and block restriction, all `N ≥ 3`)
-/

@[expose] public section

namespace PlanarAngleClass

theorem slotVal_inOpenCube {N : ℕ} {θ : AngleVec N} (hcube : InOpenCube θ)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < slotVal θ i j k ∧ slotVal θ i j k < Real.pi := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · rw [slotVal_eq_of_lt _ hij hik hlt]; exact hcube ⟨i, j, k, hlt, hij, hik⟩
  · exact absurd heq hjk
  · rw [slotVal_eq_of_gt _ hij hik hgt]; exact hcube ⟨i, k, j, hgt, hik, hij⟩

/-! ### 1. Trigonometric Helpers & Triangle Construction -/

/-- Pure trig identity underlying monotonicity of `x ↦ sin x / sin (c - x)` on `(0, c)`
when `0 < c < π`. For all real `c, x, y`,
`sin x * sin (c - y) - sin y * sin (c - x) = sin c * sin (x - y)`. -/
theorem sin_ratio_cross_sub (c x y : ℝ) :
    Real.sin x * Real.sin (c - y) - Real.sin y * Real.sin (c - x) =
      Real.sin c * Real.sin (x - y) := by
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
  ring

/-- Injectivity of `x ↦ sin x / sin (c - x)` on `(0, c)` for `0 < c < π`. -/
theorem sin_div_sin_sub_inj {c x y : ℝ} (hc0 : 0 < c) (hcp : c < Real.pi)
    (hx0 : 0 < x) (hxc : x < c) (hy0 : 0 < y) (hyc : y < c)
    (heq : Real.sin x / Real.sin (c - x) = Real.sin y / Real.sin (c - y)) :
    x = y := by
  have hsx : 0 < Real.sin (c - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsy : 0 < Real.sin (c - y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcp
  rw [div_eq_div_iff (ne_of_gt hsx) (ne_of_gt hsy)] at heq
  have hprod : Real.sin c * Real.sin (x - y) = 0 := by
    rw [← sin_ratio_cross_sub]; linarith
  have hsin0 : Real.sin (x - y) = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hsc)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < Real.sin (y - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : Real.sin (x - y) = -Real.sin (y - x) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  · have hpos : 0 < Real.sin (x - y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith

/-- Concrete planar triangle with prescribed angles `α, β, γ > 0` (`α + β + γ = π`),
base `(0, 0)` to `(1, 0)`, and prescribed orientation sign `s ∈ {+1, -1}`. -/
theorem triangle_from_angles {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = Real.pi) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    let r := Real.sin β / Real.sin γ
    let p1 : Pt2 := (0, 0)
    let p2 : Pt2 := (1, 0)
    let p3 : Pt2 := (r * Real.cos ((s : ℝ) * α), r * Real.sin ((s : ℝ) * α))
    dist2 p1 p2 = 1 ∧
    dist2 p1 p3 = Real.sin β / Real.sin γ ∧
    dist2 p2 p3 = Real.sin α / Real.sin γ ∧
    orientDet p1 p2 p3 ≠ 0 ∧
    signR (orientDet p1 p2 p3) = s ∧
    angle2 p1 p2 p3 = α ∧
    angle2 p2 p1 p3 = β ∧
    angle2 p3 p1 p2 = γ := by
  have hαp : α < Real.pi := by linarith
  have hβp : β < Real.pi := by linarith
  have hγp : γ < Real.pi := by linarith
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα hαp
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ hβp
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ hγp
  set r := Real.sin β / Real.sin γ
  have hr : 0 < r := div_pos hsβ hsγ
  set p1 : Pt2 := (0, 0)
  set p2 : Pt2 := (1, 0)
  set p3 : Pt2 := (r * Real.cos ((s : ℝ) * α), r * Real.sin ((s : ℝ) * α))
  have hs_sq : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcos_s : Real.cos ((s : ℝ) * α) = Real.cos α := by
    rcases hs with rfl | rfl <;> simp [Real.cos_neg]
  have hsin_s : Real.sin ((s : ℝ) * α) = (s : ℝ) * Real.sin α := by
    rcases hs with rfl | rfl <;> simp [Real.sin_neg]
  have hd12 : dist2 p1 p2 = 1 := by simp [dist2, p1, p2]
  have hd13 : dist2 p1 p3 = r := by
    unfold dist2
    have hsq : (p3.1 - p1.1) ^ 2 + (p3.2 - p1.2) ^ 2 = r ^ 2 := by
      dsimp only [p1, p3]
      calc (r * Real.cos ((s : ℝ) * α) - 0) ^ 2 + (r * Real.sin ((s : ℝ) * α) - 0) ^ 2
          = r ^ 2 * (Real.sin ((s : ℝ) * α) ^ 2 + Real.cos ((s : ℝ) * α) ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
        _ = r ^ 2 := mul_one _
    rw [hsq, Real.sqrt_sq (le_of_lt hr)]
  have hcosα : Real.cos α = Real.sin β * Real.sin γ - Real.cos β * Real.cos γ := by
    have h1 : α = Real.pi - (β + γ) := by linarith
    rw [h1, Real.cos_pi_sub, Real.cos_add]; ring
  have hsinα : Real.sin α = Real.sin β * Real.cos γ + Real.cos β * Real.sin γ := by
    have h1 : α = Real.pi - (β + γ) := by linarith
    rw [h1, Real.sin_pi_sub, Real.sin_add]
  have hd23 : dist2 p2 p3 = Real.sin α / Real.sin γ := by
    unfold dist2
    have hsq : (p3.1 - p2.1) ^ 2 + (p3.2 - p2.2) ^ 2 = (Real.sin α / Real.sin γ) ^ 2 := by
      dsimp only [p2, p3]
      have hsc : Real.sin ((s : ℝ) * α) ^ 2 + Real.cos ((s : ℝ) * α) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hscβ : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
      have hscγ : Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
      have h1 : (r * Real.cos ((s : ℝ) * α) - 1) ^ 2 + (r * Real.sin ((s : ℝ) * α) - 0) ^ 2 =
          r ^ 2 - 2 * r * Real.cos α + 1 := by
        rw [← hcos_s]; linear_combination r ^ 2 * hsc
      rw [h1, hcosα, hsinα]
      dsimp only [r]
      have hsγ0 : Real.sin γ ≠ 0 := ne_of_gt hsγ
      field_simp
      linear_combination -(Real.sin β ^ 2 * hscγ + Real.sin γ ^ 2 * hscβ)
    rw [hsq, Real.sqrt_sq (le_of_lt (div_pos hsα hsγ))]
  have hdet : orientDet p1 p2 p3 = (s : ℝ) * (r * Real.sin α) := by
    unfold orientDet; dsimp only [p1, p2, p3]; rw [hsin_s]; ring
  have hdet_ne : orientDet p1 p2 p3 ≠ 0 := by
    rw [hdet]
    rcases hs with rfl | rfl <;> simp [ne_of_gt hr, ne_of_gt hsα]
  have hsgn : signR (orientDet p1 p2 p3) = s := by
    rw [hdet]
    rcases hs with rfl | rfl
    · simp [signR_eq_one_iff.mpr (mul_pos hr hsα)]
    · have hneg : -(1 : ℝ) * (r * Real.sin α) < 0 := by nlinarith [mul_pos hr hsα]
      simpa using signR_eq_neg_one_iff.mpr hneg
  have hang1 : angle2 p1 p2 p3 = α := by
    unfold angle2 lawOfCosinesAngle
    rw [hd12, hd13, hd23]
    have hval : (1 ^ 2 + r ^ 2 - (Real.sin α / Real.sin γ) ^ 2) / (2 * 1 * r) = Real.cos α := by
      have hscβ : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
      have hscγ : Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
      rw [hsinα, hcosα]; dsimp only [r]
      have hsβ0 := ne_of_gt hsβ; have hsγ0 := ne_of_gt hsγ
      field_simp
      linear_combination -(Real.sin β ^ 2 * hscγ + Real.sin γ ^ 2 * hscβ)
    rw [hval, Real.arccos_cos (le_of_lt hα) (le_of_lt hαp)]
  have hang2 : angle2 p2 p1 p3 = β := by
    unfold angle2 lawOfCosinesAngle
    rw [dist2_symm p2 p1, hd12, hd23, hd13]
    have hval : (1 ^ 2 + (Real.sin α / Real.sin γ) ^ 2 - r ^ 2) /
        (2 * 1 * (Real.sin α / Real.sin γ)) = Real.cos β := by
      have hscβ : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
      have hscγ : Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
      rw [hsinα]; dsimp only [r]
      have hsα0 : Real.sin β * Real.cos γ + Real.cos β * Real.sin γ ≠ 0 := by
        rw [← hsinα]; exact ne_of_gt hsα
      have hsγ0 := ne_of_gt hsγ
      field_simp
      linear_combination Real.sin β ^ 2 * hscγ - Real.sin γ ^ 2 * hscβ
    rw [hval, Real.arccos_cos (le_of_lt hβ) (le_of_lt hβp)]
  have hang3 : angle2 p3 p1 p2 = γ := by
    unfold angle2 lawOfCosinesAngle
    rw [dist2_symm p3 p1, dist2_symm p3 p2, hd13, hd23, hd12]
    have hval : (r ^ 2 + (Real.sin α / Real.sin γ) ^ 2 - 1 ^ 2) /
        (2 * r * (Real.sin α / Real.sin γ)) = Real.cos γ := by
      have hscβ : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
      have hscγ : Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
      rw [hsinα]; dsimp only [r]
      have hsα0 : Real.sin β * Real.cos γ + Real.cos β * Real.sin γ ≠ 0 := by
        rw [← hsinα]; exact ne_of_gt hsα
      have hsα0' : Real.sin β * Real.cos γ + Real.sin γ * Real.cos β ≠ 0 := by
        convert hsα0 using 1; ring
      have hsβ0 := ne_of_gt hsβ; have hsγ0 := ne_of_gt hsγ
      field_simp [hsα0', hsβ0, hsγ0]
      linear_combination Real.sin γ ^ 2 * hscβ - Real.sin β ^ 2 * hscγ
    rw [hval, Real.arccos_cos (le_of_lt hγ) (le_of_lt hγp)]
  exact ⟨hd12, hd13, hd23, hdet_ne, hsgn, hang1, hang2, hang3⟩

/-- Abstract triangle from angles: if `α, β, γ, c` are positive, `α + β + γ = π` and
`a : b : c = sin α : sin β : sin γ`, then `(a, b, c)` satisfy strict triangle inequalities and
`lawOfCosinesAngle` returns `α, β, γ`. -/
theorem triangle_from_sin_ratios {α β γ a b c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi)
    (hc : 0 < c)
    (ha : a / c = Real.sin α / Real.sin γ)
    (hb : b / c = Real.sin β / Real.sin γ) :
    0 < a ∧ 0 < b ∧ c < a + b ∧ a < b + c ∧ b < c + a ∧
    lawOfCosinesAngle b c a = α ∧
    lawOfCosinesAngle c a b = β ∧
    lawOfCosinesAngle a b c = γ := by
  have ht := triangle_from_angles hα hβ hγ hsum (s := 1) (Or.inl rfl)
  rcases ht with ⟨hd12, hd13, hd23, hdet, _, hang1, hang2, hang3⟩
  let r := Real.sin β / Real.sin γ
  let p1 : Pt2 := (0, 0)
  let p2 : Pt2 := (1, 0)
  let p3 : Pt2 := (r * Real.cos ((1 : ℤ) * α), r * Real.sin ((1 : ℤ) * α))
  let P : Fin 3 → Pt2 := ![p1, p2, p3]
  have hP : IsConfig P := isConfig_triple hdet
  have hla := hP.dist2_isLengthArray
  have ha_eq : a = c * dist2 p2 p3 := by
    rw [hd23, ← ha, mul_div_cancel₀ _ (ne_of_gt hc)]
  have hb_eq : b = c * dist2 p1 p3 := by
    rw [hd13, ← hb, mul_div_cancel₀ _ (ne_of_gt hc)]
  have hc_eq : c = c * dist2 p1 p2 := by rw [hd12, mul_one]
  have hp13 : 0 < dist2 p1 p3 := by rw [hd13]; exact div_pos (Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)) (Real.sin_pos_of_pos_of_lt_pi hγ (by linarith))
  have hp23 : 0 < dist2 p2 p3 := by rw [hd23]; exact div_pos (Real.sin_pos_of_pos_of_lt_pi hα (by linarith)) (Real.sin_pos_of_pos_of_lt_pi hγ (by linarith))
  have ht1 := hla.2.2.2 0 1 2 (by decide) (by decide) (by decide)
  have ht2 := hla.2.2.2 1 2 0 (by decide) (by decide) (by decide)
  have ht3 := hla.2.2.2 0 2 1 (by decide) (by decide) (by decide)
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at ht1 ht2 ht3
  rw [dist2_symm p3 p2] at ht3
  rw [dist2_symm p2 p1, dist2_symm p3 p1] at ht2
  refine ⟨by rw [ha_eq]; positivity, by rw [hb_eq]; positivity,
    by rw [ha_eq, hb_eq, hc_eq]; nlinarith,
    by rw [ha_eq, hb_eq, hc_eq]; nlinarith,
    by rw [ha_eq, hb_eq, hc_eq]; nlinarith, ?_, ?_, ?_⟩
  · have hrew : lawOfCosinesAngle b c a =
        lawOfCosinesAngle (c * dist2 p1 p3) (c * dist2 p1 p2) (c * dist2 p2 p3) := by
      congr 1
    rw [hrew, lawOfCosinesAngle_scale hc]
    have hsw : lawOfCosinesAngle (dist2 p1 p3) (dist2 p1 p2) (dist2 p2 p3) = angle2 p1 p2 p3 := by
      unfold angle2 lawOfCosinesAngle; congr 1; ring
    rw [hsw, hang1]
  · have hrew : lawOfCosinesAngle c a b =
        lawOfCosinesAngle (c * dist2 p1 p2) (c * dist2 p2 p3) (c * dist2 p1 p3) := by
      congr 1
    rw [hrew, lawOfCosinesAngle_scale hc]
    have hsw : lawOfCosinesAngle (dist2 p1 p2) (dist2 p2 p3) (dist2 p1 p3) = angle2 p2 p1 p3 := by
      unfold angle2 lawOfCosinesAngle; rw [dist2_symm p2 p1]
    rw [hsw, hang2]
  · have hrew : lawOfCosinesAngle a b c =
        lawOfCosinesAngle (c * dist2 p2 p3) (c * dist2 p1 p3) (c * dist2 p1 p2) := by
      congr 1
    rw [hrew, lawOfCosinesAngle_scale hc]
    have hsw : lawOfCosinesAngle (dist2 p2 p3) (dist2 p1 p3) (dist2 p1 p2) = angle2 p3 p1 p2 := by
      unfold angle2 lawOfCosinesAngle; rw [dist2_symm p3 p1, dist2_symm p3 p2]; congr 1; ring
    rw [hsw, hang3]

/-! ### 2. Affine Closure Helper for `(T)` and `(S_χ)` -/

theorem satisfiesT_of_mem_affineSpan {N : ℕ} {S : Set (AngleVec N)}
    (hS : ∀ θ ∈ S, SatisfiesT θ) {θ : AngleVec N} (hθ : θ ∈ (affineSpan ℝ S : Set (AngleVec N))) :
    SatisfiesT θ := by
  intro i j k hij hik hjk
  let f : AngleVec N →ₗ[ℝ] ℝ :=
    { toFun := fun φ => slotVal φ i j k + slotVal φ j i k + slotVal φ k i j
      map_add' := fun a b => by simp only [slotVal_add]; ring
      map_smul' := fun c a => by simp only [slotVal_smul, RingHom.id_apply]; ring }
  let A : AffineSubspace ℝ (AngleVec N) :=
    { carrier := { φ | f φ = Real.pi }
      smul_vsub_vadd_mem' := fun c p1 p2 p3 h1 h2 h3 => by
        show f (c • (p1 - p2) + p3) = Real.pi
        simp only [map_add, map_smul, map_sub, smul_eq_mul]
        rw [h1, h2, h3]; ring }
  have hle : affineSpan ℝ S ≤ A := affineSpan_le.mpr (fun φ hφ => hS φ hφ i j k hij hik hjk)
  exact hle hθ

theorem satisfiesS_of_mem_affineSpan {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} {S : Set (AngleVec N)}
    (hS : ∀ θ ∈ S, SatisfiesS χ θ) {θ : AngleVec N} (hθ : θ ∈ (affineSpan ℝ S : Set (AngleVec N))) :
    SatisfiesS χ θ := by
  intro i j k l hij hik hil hjk hjl hkl
  let f : AngleVec N →ₗ[ℝ] ℝ :=
    { toFun := fun φ =>
        (χ i j k : ℝ) * slotVal φ i j k +
        (χ i k l : ℝ) * slotVal φ i k l +
        (χ i l j : ℝ) * slotVal φ i l j
      map_add' := fun a b => by simp only [slotVal_add]; ring
      map_smul' := fun c a => by simp only [slotVal_smul, RingHom.id_apply]; ring }
  let A : AffineSubspace ℝ (AngleVec N) :=
    { carrier := { φ | f φ = sRhs (χ i j k) (χ i k l) (χ i l j) }
      smul_vsub_vadd_mem' := fun c p1 p2 p3 h1 h2 h3 => by
        show f (c • (p1 - p2) + p3) = sRhs (χ i j k) (χ i k l) (χ i l j)
        simp only [map_add, map_smul, map_sub, smul_eq_mul]
        rw [h1, h2, h3]; ring }
  have hle : affineSpan ℝ S ≤ A :=
    affineSpan_le.mpr (fun φ hφ => hS φ hφ i j k l hij hik hil hjk hjl hkl)
  exact hle hθ

/-! ### 3. Theorem 0 (`N = 3`) -/

/-- **C2 (Theorem 0, `N = 3`).** -/
theorem theorem0_three_points :
    (EquivClasses 3).ncard = 1 ∧
    ∀ E : Set (Fin 3 → Pt2), IsEquivClass E →
      (∀ P : Fin 3 → Pt2, IsConfig P → P ∈ E) ∧
      (classChirotopes E).ncard = 2 ∧
      (classAffineHull E : Set (AngleVec 3)) = { θ | SatisfiesT θ } ∧
      SineSet 3 = { θ | InOpenCube θ } ∧
      ((classAffineHull E : Set (AngleVec 3)) ∩ SineSet 3) = angleImage E ∧
      angleImage E = { θ | InOpenCube θ ∧ SatisfiesT θ } ∧
      ClassConj1 E ∧ ClassConj2 E := by
  have hrad3 : ∀ P Q : Fin 3 → Pt2, SameRadialSystem P Q := by
    intro P Q i j k l hij hik hil hjk hjl hkl
    exfalso
    have : ({i, j, k, l} : Finset (Fin 3)).card = 4 := by
      simp [hij, hik, hil, hjk, hjl, hkl]
    have hle := Finset.card_le_univ ({i, j, k, l} : Finset (Fin 3))
    simp at hle; omega
  let P0 : Fin 3 → Pt2 := ![(0, 0), (1, 0), (0, 1)]
  have hP0 : IsConfig P0 := by
    refine ⟨?_, ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [P0] at hab ⊢
    · intro a b c hab hac hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [P0, orientDet] at hab hac hbc ⊢ <;> norm_num
  have hEq3_set : EquivClasses 3 = {equivClassOf P0} := by
    ext E
    simp only [EquivClasses, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact (equivClassOf_eq_iff hP hP0).mpr (hrad3 P P0)
    · rintro rfl; exact ⟨P0, hP0, rfl⟩
  have hcard1 : (EquivClasses 3).ncard = 1 := by rw [hEq3_set, Set.ncard_singleton]
  refine ⟨hcard1, fun E hE => ?_⟩
  rcases hE with ⟨P_rep, hP_rep, rfl⟩
  have hall : ∀ P : Fin 3 → Pt2, IsConfig P → P ∈ equivClassOf P_rep :=
    fun P hP => ⟨hP, hrad3 P_rep P⟩
  -- Chirotope count = 2
  have hchiro_set : classChirotopes (equivClassOf P_rep) =
      {chirotopeOf P0, chirotopeOf (reflectConfig P0)} := by
    have hchiro3_eq : ∀ {Q1 Q2 : Fin 3 → Pt2}, IsConfig Q1 → IsConfig Q2 →
        chirotopeOf Q1 0 1 2 = chirotopeOf Q2 0 1 2 → chirotopeOf Q1 = chirotopeOf Q2 := by
      intro Q1 Q2 hQ1 hQ2 heq
      have h1 := chirotopeOf_isAltSign hQ1
      have h2 := chirotopeOf_isAltSign hQ2
      have h021 : chirotopeOf Q1 0 2 1 = chirotopeOf Q2 0 2 1 := by
        rw [h1.2.2 0 1 2, h2.2.2 0 1 2, heq]
      have h102 : chirotopeOf Q1 1 0 2 = chirotopeOf Q2 1 0 2 := by
        rw [h1.2.1 0 1 2, h2.2.1 0 1 2, heq]
      have h120 : chirotopeOf Q1 1 2 0 = chirotopeOf Q2 1 2 0 := by
        rw [h1.cyc 0 1 2, h2.cyc 0 1 2, heq]
      have h201 : chirotopeOf Q1 2 0 1 = chirotopeOf Q2 2 0 1 := by
        rw [h1.cyc 1 2 0, h2.cyc 1 2 0, h120]
      have h210 : chirotopeOf Q1 2 1 0 = chirotopeOf Q2 2 1 0 := by
        rw [h1.2.1 1 2 0, h2.2.1 1 2 0, h120]
      funext a b c
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      all_goals first
        | (rw [h1.eq_zero_of_eq12, h2.eq_zero_of_eq12])
        | (rw [h1.eq_zero_of_eq13, h2.eq_zero_of_eq13])
        | (rw [h1.eq_zero_of_eq23, h2.eq_zero_of_eq23])
        | exact heq | exact h021 | exact h102 | exact h120 | exact h201 | exact h210
    ext χ
    constructor
    · rintro ⟨P, ⟨hP, _⟩, rfl⟩
      have hs0 : chirotopeOf P0 0 1 2 = 1 := by
        unfold chirotopeOf; simp [P0, orientDet, signR]
      rcases signR_ne_zero (hP.2 0 1 2 (by decide) (by decide) (by decide)) with hpos | hneg
      · left; exact hchiro3_eq hP hP0 (by change signR _ = _; rw [hpos, hs0])
      · right; exact hchiro3_eq hP (reflectConfig_isConfig hP0)
          (by rw [reflectConfig_chirotope hP0, hs0]; exact hneg)
    · rintro (rfl | rfl)
      · exact ⟨P0, hall P0 hP0, rfl⟩
      · exact ⟨reflectConfig P0, hall _ (reflectConfig_isConfig hP0), rfl⟩
  have hchiro_ne : chirotopeOf P0 ≠ chirotopeOf (reflectConfig P0) := by
    intro h
    have h1 := congrFun (congrFun (congrFun h 0) 1) 2
    rw [reflectConfig_chirotope hP0] at h1
    have hdet0 : chirotopeOf P0 0 1 2 = 1 := by
      unfold chirotopeOf; simp [P0, orientDet, signR]
    omega
  have hchiro_card : (classChirotopes (equivClassOf P_rep)).ncard = 2 := by
    rw [hchiro_set, Set.ncard_pair hchiro_ne]
  -- SineSet 3 = InOpenCube
  have hSine3 : SineSet 3 = { θ | InOpenCube θ } := by
    ext θ; simp only [SineSet, Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro _ a b c d hab hac had hbc hbd hcd
    exfalso
    have : ({a, b, c, d} : Finset (Fin 3)).card = 4 := by
      simp [hab, hac, had, hbc, hbd, hcd]
    have hle := Finset.card_le_univ ({a, b, c, d} : Finset (Fin 3))
    simp at hle; omega
  -- angleImage E = { θ | InOpenCube θ ∧ SatisfiesT θ }
  have himg3 : angleImage (equivClassOf P_rep) = { θ | InOpenCube θ ∧ SatisfiesT θ } := by
    ext θ
    constructor
    · rintro ⟨P, ⟨hP, _⟩, rfl⟩
      exact ⟨hP.inOpenCube, hP.satisfiesT⟩
    · rintro ⟨hcube, hT⟩
      let s0 : Slot 3 := ⟨0, 1, 2, by decide, by decide, by decide⟩
      let s1 : Slot 3 := ⟨1, 0, 2, by decide, by decide, by decide⟩
      let s2 : Slot 3 := ⟨2, 0, 1, by decide, by decide, by decide⟩
      have hα := hcube s0
      have hβ := hcube s1
      have hγ := hcube s2
      have hsum : θ s0 + θ s1 + θ s2 = Real.pi := by
        have h := hT 0 1 2 (by decide) (by decide) (by decide)
        simpa [slotVal, s0, s1, s2] using h
      have ht := triangle_from_angles hα.1 hβ.1 hγ.1 hsum (s := 1) (Or.inl rfl)
      rcases ht with ⟨_, _, _, hdet, _, hang1, hang2, hang3⟩
      let r := Real.sin (θ s1) / Real.sin (θ s2)
      let Q : Fin 3 → Pt2 := ![(0, 0), (1, 0), (r * Real.cos (θ s0), r * Real.sin (θ s0))]
      have hQ : IsConfig Q := isConfig_triple (by simpa [Q, r] using hdet)
      refine ⟨Q, hall Q hQ, ?_⟩
      funext s
      rcases s with ⟨node, p1, p2, hlt, h1, h2⟩
      fin_cases node <;> fin_cases p1 <;> fin_cases p2 <;>
        first | contradiction | (exfalso; omega) | (
          simp only [angleVec, Q, r, s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          first
          | (simpa [Int.cast_one, one_mul] using hang1)
          | (simpa [Int.cast_one, one_mul] using hang2)
          | (simpa [Int.cast_one, one_mul] using hang3))
  -- classAffineHull E = { θ | SatisfiesT θ }
  have haff3 : (classAffineHull (equivClassOf P_rep) : Set (AngleVec 3)) = { θ | SatisfiesT θ } := by
    ext θ
    constructor
    · intro hθ
      exact satisfiesT_of_mem_affineSpan (by rintro φ ⟨P, ⟨hP, _⟩, rfl⟩; exact hP.satisfiesT) hθ
    · intro hT
      let s0 : Slot 3 := ⟨0, 1, 2, by decide, by decide, by decide⟩
      let s1 : Slot 3 := ⟨1, 0, 2, by decide, by decide, by decide⟩
      let s2 : Slot 3 := ⟨2, 0, 1, by decide, by decide, by decide⟩
      have hslot_cases : ∀ s : Slot 3, s = s0 ∨ s = s1 ∨ s = s2 := by
        rintro ⟨node, p1, p2, hlt, h1, h2⟩
        fin_cases node <;> fin_cases p1 <;> fin_cases p2 <;>
          first | contradiction | (exfalso; omega)
                | (left; rfl) | (right; left; rfl) | (right; right; rfl)
      have hT3_of_sum : ∀ φ : AngleVec 3, φ s0 + φ s1 + φ s2 = Real.pi → SatisfiesT φ := by
        intro φ hsum i j k hij hik hjk
        have hslot3 : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
            slotVal φ x y z = if x = 0 then φ s0 else if x = 1 then φ s1 else φ s2 := by
          intro x y z hxy hxz hyz
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
          interval_cases x <;> interval_cases y <;> interval_cases z <;>
            first | contradiction | (
              first | (rw [slotVal_eq_of_lt φ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.lt_def])]; rfl)
                    | (rw [slotVal_eq_of_gt φ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.lt_def])]; rfl))
        rw [hslot3 i j k hij hik hjk, hslot3 j i k hij.symm hjk hik, hslot3 k i j hik.symm hjk.symm hij]
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
        interval_cases i <;> interval_cases j <;> interval_cases k <;>
          first | contradiction | (simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]; linarith)
      -- Three affinely independent points in R(E): (π/3,π/3,π/3), (π/2,π/4,π/4), (π/4,π/2,π/4)
      let θ0 : AngleVec 3 := fun _ => Real.pi / 3
      let θ1 : AngleVec 3 := fun s => if s = s0 then Real.pi / 2 else Real.pi / 4
      let θ2 : AngleVec 3 := fun s => if s = s1 then Real.pi / 2 else Real.pi / 4
      have hpi : 0 < Real.pi := Real.pi_pos
      have hs01 : s0 ≠ s1 := by decide
      have hs02 : s0 ≠ s2 := by decide
      have hs12 : s1 ≠ s2 := by decide
      have hmem0 : θ0 ∈ angleImage (equivClassOf P_rep) := by
        rw [himg3]
        exact ⟨fun _ => by dsimp only [θ0]; exact ⟨by linarith, by linarith⟩,
          hT3_of_sum θ0 (by dsimp only [θ0]; ring)⟩
      have hmem1 : θ1 ∈ angleImage (equivClassOf P_rep) := by
        rw [himg3]
        refine ⟨fun s => ?_, hT3_of_sum θ1 (by simp only [θ1, hs01.symm, hs02.symm, ↓reduceIte]; ring)⟩
        rcases hslot_cases s with rfl | rfl | rfl <;>
          (simp only [θ1, hs01.symm, hs02.symm, ↓reduceIte]; exact ⟨by linarith, by linarith⟩)
      have hmem2 : θ2 ∈ angleImage (equivClassOf P_rep) := by
        rw [himg3]
        refine ⟨fun s => ?_, hT3_of_sum θ2 (by simp only [θ2, hs01, hs12.symm, ↓reduceIte]; ring)⟩
        rcases hslot_cases s with rfl | rfl | rfl <;>
          (simp only [θ2, hs01, hs12.symm, ↓reduceIte]; exact ⟨by linarith, by linarith⟩)
      -- Express θ as θ0 + c1 • (θ1 - θ0) + c2 • (θ2 - θ0)
      have hθsum : θ s0 + θ s1 + θ s2 = Real.pi := by
        have h := hT 0 1 2 (by decide) (by decide) (by decide)
        simpa [slotVal, s0, s1, s2] using h
      set c1 := 4 / Real.pi * (2 * (θ s0 - Real.pi / 3) + (θ s1 - Real.pi / 3))
      set c2 := 4 / Real.pi * ((θ s0 - Real.pi / 3) + 2 * (θ s1 - Real.pi / 3))
      have hcomb : θ = c1 • (θ1 - θ0) +ᵥ (c2 • (θ2 - θ0) +ᵥ θ0) := by
        funext s
        have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
        rcases hslot_cases s with rfl | rfl | rfl
        · simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            θ0, θ1, θ2, hs01, ↓reduceIte]
          dsimp only [c1, c2]; field_simp; ring
        · simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            θ0, θ1, θ2, hs01.symm, ↓reduceIte]
          dsimp only [c1, c2]; field_simp; ring
        · simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            θ0, θ1, θ2, hs02.symm, hs12.symm, ↓reduceIte]
          dsimp only [c1, c2]; field_simp; linarith
      rw [hcomb]
      have ha0 : θ0 ∈ classAffineHull (equivClassOf P_rep) := subset_affineSpan ℝ _ hmem0
      have ha1 : θ1 ∈ classAffineHull (equivClassOf P_rep) := subset_affineSpan ℝ _ hmem1
      have ha2 : θ2 ∈ classAffineHull (equivClassOf P_rep) := subset_affineSpan ℝ _ hmem2
      exact AffineSubspace.smul_vsub_vadd_mem _ c1 ha1 ha0
        (AffineSubspace.smul_vsub_vadd_mem _ c2 ha2 ha0 ha0)
  have hinter : ((classAffineHull (equivClassOf P_rep) : Set (AngleVec 3)) ∩ SineSet 3) =
      angleImage (equivClassOf P_rep) := by
    rw [haff3, hSine3, himg3]; ext θ; simp [and_comm]
  refine ⟨hall, hchiro_card, haff3, hSine3, hinter, himg3, ?_, hinter⟩
  intro θ hθ hS
  have hmem : θ ∈ angleImage (equivClassOf P_rep) := by rw [← hinter]; exact ⟨hθ, hS⟩
  rcases hmem with ⟨Q, ⟨hQ, _⟩, rfl⟩
  exact ⟨Q, hQ, rfl⟩

/-! ### 4. Theorem 2 (Fixed-Sign Reconstruction) & Theorem 1 (Single Chirotope) -/

/-- Helper: `(S_χ)` implies congruence `α(i;j,k) + α(i;k,l) + α(i;l,j) ≡ 0 (mod 2π)`. -/
theorem satisfiesS_mod_two_pi {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} {θ : AngleVec N}
    (hS : SatisfiesS χ θ) {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ m : ℤ,
      (χ i j k : ℝ) * slotVal θ i j k +
      (χ i k l : ℝ) * slotVal θ i k l +
      (χ i l j : ℝ) * slotVal θ i l j = (m : ℝ) * (2 * Real.pi) := by
  have h := hS i j k l hij hik hil hjk hjl hkl
  rw [h]; unfold sRhs
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by push_cast; ring⟩
  · exact ⟨0, by norm_num⟩

/-- **C4 (Theorem 2, fixed-sign reconstruction, all `N ≥ 4`).** -/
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
        ¬ SatisfiesS χ (angleVec P')) := by
  -- Part (a): Reconstruction
  have hpart_a : ∀ θ : AngleVec N, InOpenCube θ → SatisfiesS χ θ → SatisfiesT θ →
      SatisfiesHubSine hN θ →
      ∃ P : Fin N → Pt2, IsConfig P ∧ chirotopeOf P = χ ∧ angleVec P = θ := by
    intro θ hcube hS hT hHub
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let α : Fin N → Fin N → Fin N → ℝ := fun i j k => (χ i j k : ℝ) * slotVal θ i j k
    have hα_swap : ∀ i j k, α i k j = -α i j k := by
      intro i j k; dsimp only [α]; rw [hχ.2.2, slotVal_symm]; push_cast; ring
    have hα_bounds : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        -Real.pi < α i j k ∧ α i j k < Real.pi ∧ α i j k ≠ 0 := by
      intro i j k hij hik hjk
      have hth := slotVal_inOpenCube hcube hij hik hjk
      rcases hχ.1 i j k hij hik hjk with hs | hs <;>
        (dsimp only [α]; rw [hs]; push_cast; refine ⟨by linarith, by linarith, by linarith⟩)
    -- Step 1: Construction of P
    let r : Fin N → ℝ := fun j =>
      if j = i0 then 0 else if j = i1 then 1
      else Real.sin (slotVal θ i1 i0 j) / Real.sin (slotVal θ j i0 i1)
    let P : Fin N → Pt2 := fun j =>
      if j = i0 then (0, 0)
      else if j = i1 then (1, 0)
      else (r j * Real.cos (α i0 i1 j), r j * Real.sin (α i0 i1 j))
    have hP0 : P i0 = (0, 0) := by simp [P]
    have hP1 : P i1 = (1, 0) := by simp [P, h01.symm]
    -- Properties of triangle (0, 1, j) for j ≥ 2
    have htri01 : ∀ j : Fin N, j ≠ i0 → j ≠ i1 →
        dist2 (P i0) (P j) = r j ∧
        orientDet (P i0) (P i1) (P j) ≠ 0 ∧
        signR (orientDet (P i0) (P i1) (P j)) = χ i0 i1 j ∧
        angle2 (P i0) (P i1) (P j) = slotVal θ i0 i1 j ∧
        angle2 (P i1) (P i0) (P j) = slotVal θ i1 i0 j ∧
        angle2 (P j) (P i0) (P i1) = slotVal θ j i0 i1 ∧
        0 < r j := by
      intro j hj0 hj1
      have hth0 := slotVal_inOpenCube hcube h01 hj0.symm hj1.symm
      have hth1 := slotVal_inOpenCube hcube h01.symm hj1.symm hj0.symm
      have hthj := slotVal_inOpenCube hcube hj0 hj1 h01
      have hsum := hT i0 i1 j h01 hj0.symm hj1.symm
      have hs := hχ.1 i0 i1 j h01 hj0.symm hj1.symm
      have ht := triangle_from_angles hth0.1 hth1.1 hthj.1 hsum hs
      have hPj : P j = (r j * Real.cos (α i0 i1 j), r j * Real.sin (α i0 i1 j)) := by
        simp [P, hj0, hj1]
      have hrj : r j = Real.sin (slotVal θ i1 i0 j) / Real.sin (slotVal θ j i0 i1) := by
        simp [r, hj0, hj1]
      have hrpos : 0 < r j := by
        rw [hrj]; exact div_pos (Real.sin_pos_of_pos_of_lt_pi hth1.1 hth1.2)
          (Real.sin_pos_of_pos_of_lt_pi hthj.1 hthj.2)
      rw [hP0, hP1, hPj]
      dsimp only [α]
      rw [hrj]
      exact ⟨ht.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
             ht.2.2.2.2.2.2.2, by rwa [← hrj]⟩
    -- Helper: signed angle for distinct points
    have harg_ray0 : ∀ j : Fin N, j ≠ i0 → j ≠ i1 →
        Complex.arg (toC (P j) - toC (P i0)) = α i0 i1 j := by
      intro j hj0 hj1
      have h := htri01 j hj0 hj1
      have hu : toC (P i1) - toC (P i0) = 1 := by
        rw [hP0, hP1]; apply Complex.ext <;> simp [toC]
      have ha := arg_div_eq_signed_angle h.2.1
      rw [hu, div_one, h.2.2.1, h.2.2.2.1] at ha
      exact ha
    -- Step 2: Pairwise distinctness and vertex 0
    have harg01_eq : ∀ j : Fin N, j ≠ i0 → j ≠ i1 →
        Complex.arg ((toC (P j) - toC (P i0)) / (toC (P i1) - toC (P i0))) = α i0 i1 j ∧
        Complex.arg ((toC (P j) - toC (P i1)) / (toC (P i0) - toC (P i1))) = α i1 i0 j ∧
        Complex.arg ((toC (P i1) - toC (P j)) / (toC (P i0) - toC (P j))) = α j i0 i1 := by
      intro j hj0 hj1
      have h := htri01 j hj0 hj1
      have h1 := arg_div_eq_signed_angle h.2.1
      rw [h.2.2.1, h.2.2.2.1] at h1
      have hd2 : orientDet (P i1) (P i0) (P j) ≠ 0 := by
        rw [orientDet_swap12]; exact neg_ne_zero.mpr h.2.1
      have h2 := arg_div_eq_signed_angle hd2
      have hs2 : signR (orientDet (P i1) (P i0) (P j)) = χ i1 i0 j := by
        rw [orientDet_swap12, signR_neg, h.2.2.1, ← hχ.2.1]
      rw [hs2, h.2.2.2.2.1] at h2
      have hd3 : orientDet (P j) (P i0) (P i1) ≠ 0 := by
        rw [← orientDet_cyc (P j) (P i0) (P i1)]; exact h.2.1
      have h3 := arg_div_eq_signed_angle hd3
      have hs3 : signR (orientDet (P j) (P i0) (P i1)) = χ j i0 i1 := by
        rw [← orientDet_cyc (P j) (P i0) (P i1), h.2.2.1, hχ.cyc j i0 i1]
      rw [hs3, h.2.2.2.2.2.1] at h3
      exact ⟨h1, h2, h3⟩
    have hP_inj : Function.Injective P := by
      intro a b hab
      by_contra hne
      by_cases ha0 : a = i0
      · subst ha0
        by_cases hb1 : b = i1
        · subst hb1; rw [hP0, hP1] at hab; exact absurd (congrArg Prod.fst hab) (by norm_num)
        · have h := (htri01 b (Ne.symm hne) hb1)
          have hd0 : dist2 (P i0) (P b) = 0 := by rw [hab, dist2_self]
          linarith [h.1, h.2.2.2.2.2.2]
      · by_cases hb0 : b = i0
        · subst hb0
          by_cases ha1 : a = i1
          · subst ha1; rw [hP0, hP1] at hab; exact absurd (congrArg Prod.fst hab) (by norm_num)
          · have h := (htri01 a ha0 ha1)
            have hd0 : dist2 (P i0) (P a) = 0 := by rw [hab, dist2_self]
            linarith [h.1, h.2.2.2.2.2.2]
        · by_cases ha1 : a = i1
          · subst ha1
            have h := (htri01 b hb0 (Ne.symm hne)).2.1
            rw [← hab, orientDet_self23] at h; exact h rfl
          · by_cases hb1 : b = i1
            · subst hb1
              have h := (htri01 a ha0 ha1).2.1
              rw [hab, orientDet_self23] at h; exact h rfl
            · -- Both a, b ∉ {i0, i1}: their ray angles from i0 differ by α(0; a, b) ≢ 0 (mod 2π)
              have harg_eq : α i0 i1 a = α i0 i1 b := by
                rw [← harg_ray0 a ha0 ha1, ← harg_ray0 b hb0 hb1, hab]
              rcases satisfiesS_mod_two_pi hS h01 (Ne.symm ha0) (Ne.symm hb0)
                (Ne.symm ha1) (Ne.symm hb1) hne with ⟨m, hm⟩
              have h0 : α i0 a b = (m : ℝ) * (2 * Real.pi) := by
                have hsw := hα_swap i0 b i1
                dsimp only [α] at harg_eq hsw ⊢
                linarith
              have hbnd := hα_bounds i0 a b (Ne.symm ha0) (Ne.symm hb0) hne
              have hm0 : m = 0 := by
                have h1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith [Real.pi_pos])
                have h2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
                omega
              rw [hm0, Int.cast_zero, zero_mul] at h0
              exact hbnd.2.2 h0
    -- Helper: given α^P at vertex `v` matches `α` from reference ray `ref` to both `x` and `y`,
    -- then `orientDet (P v) (P x) (P y) ≠ 0`, `chirotopeOf P v x y = χ v x y`, and `angle2 = θ`!
    have hstep_from_ref : ∀ v ref x y : Fin N,
        v ≠ ref → v ≠ x → v ≠ y → ref ≠ x → ref ≠ y → x ≠ y →
        Complex.arg ((toC (P x) - toC (P v)) / (toC (P ref) - toC (P v))) = α v ref x →
        Complex.arg ((toC (P y) - toC (P v)) / (toC (P ref) - toC (P v))) = α v ref y →
        orientDet (P v) (P x) (P y) ≠ 0 ∧
        chirotopeOf P v x y = χ v x y ∧
        angle2 (P v) (P x) (P y) = slotVal θ v x y ∧
        Complex.arg ((toC (P y) - toC (P v)) / (toC (P x) - toC (P v))) = α v x y := by
      intro v ref x y hvr hvx hvy hrx hry hxy hax hay
      have hru : toC (P ref) - toC (P v) ≠ 0 := toC_sub_ne_zero (fun h => hvr (hP_inj h))
      have hxu : toC (P x) - toC (P v) ≠ 0 := toC_sub_ne_zero (fun h => hvx (hP_inj h))
      have hyu : toC (P y) - toC (P v) ≠ 0 := toC_sub_ne_zero (fun h => hvy (hP_inj h))
      rcases arg_div_mod_two_pi hru hxu with ⟨m1, hm1⟩
      rcases arg_div_mod_two_pi hru hyu with ⟨m2, hm2⟩
      rcases arg_div_mod_two_pi hxu hyu with ⟨m3, hm3⟩
      rcases satisfiesS_mod_two_pi hS hvr hvx hvy hrx hry hxy with ⟨ms, hms⟩
      have harg_mod : ∃ k : ℤ,
          Complex.arg ((toC (P y) - toC (P v)) / (toC (P x) - toC (P v))) - α v x y =
          (k : ℝ) * (2 * Real.pi) := by
        refine ⟨m3 - m2 + m1 - ms, ?_⟩
        have hsw := hα_swap v y ref
        push_cast
        dsimp only [α] at hax hay hsw ⊢
        linear_combination hm3 - hm2 + hm1 - hms + hay - hax + hsw
      have hbnd := hα_bounds v x y hvx hvy hxy
      have harg_eq : Complex.arg ((toC (P y) - toC (P v)) / (toC (P x) - toC (P v))) = α v x y :=
        (lemma0_mod_two_pi hbnd.1 hbnd.2.1 (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) harg_mod).symm
      -- Show orientDet ≠ 0 from arg ∉ {0, π}
      have hdet_ne : orientDet (P v) (P x) (P y) ≠ 0 := by
        intro hdet0
        set z := (toC (P y) - toC (P v)) / (toC (P x) - toC (P v))
        have hz_ne : z ≠ 0 := div_ne_zero hyu hxu
        have him0 : z.im = 0 := by
          rw [show z = (toC (P y) - toC (P v)) / (toC (P x) - toC (P v)) from rfl, Complex.div_im, ← sub_div]
          have hnum : (toC (P y) - toC (P v)).im * (toC (P x) - toC (P v)).re -
              (toC (P y) - toC (P v)).re * (toC (P x) - toC (P v)).im =
              orientDet (P v) (P x) (P y) := by
            simp only [toC, Complex.sub_re, Complex.sub_im, orientDet]; ring
          rw [hnum, hdet0, zero_div]
        have harg0orpi : Complex.arg z = 0 ∨ Complex.arg z = Real.pi := by
          rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun hre0 =>
              hz_ne (Complex.ext hre0 him0)) with hre_neg | hre_pos
          · right; exact Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0⟩
          · left; exact Complex.arg_eq_zero_iff.mpr ⟨le_of_lt hre_pos, him0⟩
        rw [harg_eq] at harg0orpi
        rcases harg0orpi with h0 | hpi
        · exact hbnd.2.2 h0
        · linarith [hbnd.2.1]
      have hsgn_ang := arg_div_eq_signed_angle hdet_ne
      rw [harg_eq] at hsgn_ang
      have hth_pos : 0 < slotVal θ v x y := (slotVal_inOpenCube hcube hvx hvy hxy).1
      have hang_pos : 0 < angle2 (P v) (P x) (P y) :=
        ((isConfig_triple hdet_ne).inOpenCube ⟨0, 1, 2, by decide, by decide, by decide⟩).1
      have hch_eq : chirotopeOf P v x y = χ v x y := by
        unfold chirotopeOf
        rcases signR_ne_zero hdet_ne with hs1 | hs1 <;>
        rcases hχ.1 v x y hvx hvy hxy with hs2 | hs2 <;>
        (dsimp only [α] at hsgn_ang; rw [hs1, hs2] at hsgn_ang ⊢) <;>
        (push_cast at hsgn_ang; linarith)
      have hang_eq : angle2 (P v) (P x) (P y) = slotVal θ v x y := by
        unfold chirotopeOf at hch_eq
        dsimp only [α] at hsgn_ang
        rw [hch_eq] at hsgn_ang
        rcases hχ.1 v x y hvx hvy hxy with hs | hs <;> (rw [hs] at hsgn_ang; push_cast at hsgn_ang; linarith)
      exact ⟨hdet_ne, hch_eq, hang_eq, harg_eq⟩
    -- Vertex 0 for all x, y
    have hV0 : ∀ x y : Fin N, x ≠ i0 → y ≠ i0 → x ≠ y →
        orientDet (P i0) (P x) (P y) ≠ 0 ∧
        chirotopeOf P i0 x y = χ i0 x y ∧
        angle2 (P i0) (P x) (P y) = slotVal θ i0 x y := by
      intro x y hx0 hy0 hxy
      by_cases hx1 : x = i1
      · subst hx1; have h := htri01 y hy0 hxy.symm
        exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
      · by_cases hy1 : y = i1
        · subst hy1; have h := htri01 x hx0 hxy
          refine ⟨by rw [orientDet_swap23]; exact neg_ne_zero.mpr h.2.1,
            by rw [chirotopeOf_swap23, hχ.2.2]; exact congrArg Neg.neg h.2.2.1, ?_⟩
          have hsym : angle2 (P i0) (P x) (P i1) = angle2 (P i0) (P i1) (P x) := by
            unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P x) (P i1)]; congr 1; ring
          rw [hsym, h.2.2.2.1, slotVal_symm]
        · have h := hstep_from_ref i0 i1 x y h01 hx0.symm hy0.symm (Ne.symm hx1) (Ne.symm hy1) hxy
            (harg01_eq x hx0 hx1).1 (harg01_eq y hy0 hy1).1
          exact ⟨h.1, h.2.1, h.2.2.1⟩
    -- Vertex 1 for all x, y
    have hV1 : ∀ x y : Fin N, x ≠ i1 → y ≠ i1 → x ≠ y →
        orientDet (P i1) (P x) (P y) ≠ 0 ∧
        chirotopeOf P i1 x y = χ i1 x y ∧
        angle2 (P i1) (P x) (P y) = slotVal θ i1 x y := by
      intro x y hx1 hy1 hxy
      by_cases hx0 : x = i0
      · subst hx0; have h := htri01 y hxy.symm hy1
        refine ⟨by rw [orientDet_swap12]; exact neg_ne_zero.mpr h.2.1,
          by rw [chirotopeOf_swap12, hχ.2.1]; exact congrArg Neg.neg h.2.2.1, h.2.2.2.2.1⟩
      · by_cases hy0 : y = i0
        · subst hy0; have h := htri01 x hxy hx1
          refine ⟨by rw [orientDet_swap23, orientDet_swap12, neg_neg]; exact h.2.1,
            by rw [chirotopeOf_swap23, chirotopeOf_swap12, neg_neg, hχ.2.2, hχ.2.1, neg_neg]; exact h.2.2.1, ?_⟩
          have hsym : angle2 (P i1) (P x) (P i0) = angle2 (P i1) (P i0) (P x) := by
            unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P x) (P i0)]; congr 1; ring
          rw [hsym, h.2.2.2.2.1, slotVal_symm]
        · have h := hstep_from_ref i1 i0 x y h01.symm hx1.symm hy1.symm (Ne.symm hx0) (Ne.symm hy0) hxy
            (harg01_eq x hx0 hx1).2.1 (harg01_eq y hy0 hy1).2.1
          exact ⟨h.1, h.2.1, h.2.2.1⟩
    -- Step 4: Hub angles α^P_j(0, k) = α(j; 0, k) for distinct j, k ≥ 2
    have hStep4 : ∀ j k : Fin N, j ≠ i0 → j ≠ i1 → k ≠ i0 → k ≠ i1 → j ≠ k →
        Complex.arg ((toC (P k) - toC (P j)) / (toC (P i0) - toC (P j))) = α j i0 k ∧
        angle2 (P j) (P i0) (P k) = slotVal θ j i0 k := by
      intro j k hj0 hj1 hk0 hk1 hjk
      have hv0 := hV0 j k hj0 hk0 hjk
      set c := Real.pi - slotVal θ i0 j k
      have hth0 := slotVal_inOpenCube hcube hj0.symm hk0.symm hjk
      have hthj := slotVal_inOpenCube hcube hj0 hjk hk0.symm
      have hthk := slotVal_inOpenCube hcube hk0 hjk.symm hj0.symm
      have hsum_θ : slotVal θ j i0 k + slotVal θ k i0 j = c := by
        have h := hT i0 j k hj0.symm hk0.symm hjk
        dsimp only [c]; linarith
      -- Triangle (P i0, P j, P k) is non-degenerate
      let T : Fin 3 → Pt2 := ![P i0, P j, P k]
      have hT_cfg : IsConfig T := isConfig_triple hv0.1
      have hTsum := hT_cfg.satisfiesT 0 1 2 (by decide) (by decide) (by decide)
      rw [slotVal_angleVec T (by decide) (by decide) (by decide),
          slotVal_angleVec T (by decide) (by decide) (by decide),
          slotVal_angleVec T (by decide) (by decide) (by decide)] at hTsum
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hTsum
      rw [hv0.2.2] at hTsum
      have hang_j_pos : 0 < angle2 (P j) (P i0) (P k) :=
        (hT_cfg.inOpenCube ⟨1, 0, 2, by decide, by decide, by decide⟩).1
      have hang_k_pos : 0 < angle2 (P k) (P i0) (P j) :=
        (hT_cfg.inOpenCube ⟨2, 0, 1, by decide, by decide, by decide⟩).1
      -- Law of sines in triangle (P i0, P j, P k): sin θ^P_j(0,k) / sin θ^P_k(0,j) = r k / r j
      have hlosP : Real.sin (angle2 (P j) (P i0) (P k)) / Real.sin (angle2 (P k) (P i0) (P j)) =
          r k / r j := by
        have hla := hT_cfg.dist2_isLengthArray
        have hd1 := hla.2.2.1 0 1 (by decide)
        have hd2 := hla.2.2.1 0 2 (by decide)
        have hd3 := hla.2.2.1 1 2 (by decide)
        have ht1 := hla.2.2.2 1 2 0 (by decide) (by decide) (by decide)
        have ht2 := hla.2.2.2 0 1 2 (by decide) (by decide) (by decide)
        have ht3 := hla.2.2.2 0 2 1 (by decide) (by decide) (by decide)
        simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hd1 hd2 hd3 ht1 ht2 ht3
        rw [dist2_symm (P j) (P i0), dist2_symm (P k) (P i0)] at ht1
        rw [dist2_symm (P k) (P j)] at ht3
        have hr := law_of_sines_ratio hd1 hd3 hd2 (by linarith) (by linarith) (by linarith)
        have h1 : lawOfCosinesAngle (dist2 (P i0) (P j)) (dist2 (P j) (P k)) (dist2 (P i0) (P k)) =
            angle2 (P j) (P i0) (P k) := by
          unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P j) (P i0)]
        have h2 : lawOfCosinesAngle (dist2 (P j) (P k)) (dist2 (P i0) (P k)) (dist2 (P i0) (P j)) =
            angle2 (P k) (P i0) (P j) := by
          unfold angle2 lawOfCosinesAngle
          rw [dist2_symm (P k) (P i0), dist2_symm (P k) (P j)]; congr 1; ring
        rw [h1, h2, (htri01 j hj0 hj1).1, (htri01 k hk0 hk1).1] at hr
        exact hr
      -- Hub sine constraint gives sin θ_j(0,k) / sin θ_k(0,j) = r k / r j
      have hlosθ : Real.sin (slotVal θ j i0 k) / Real.sin (slotVal θ k i0 j) = r k / r j := by
        have hj_ge2 : 2 ≤ j.val := by
          have h1 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have h2 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
          omega
        have hk_ge2 : 2 ≤ k.val := by
          have h1 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          have h2 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
          omega
        have hhub_eq :
            Real.sin (slotVal θ i1 i0 j) * Real.sin (slotVal θ j i0 k) * Real.sin (slotVal θ k i0 i1) =
            Real.sin (slotVal θ i1 i0 k) * Real.sin (slotVal θ j i0 i1) * Real.sin (slotVal θ k i0 j) := by
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hh := hHub j k hj_ge2 hlt
            unfold SatisfiesOrderedSine at hh
            have hden : Real.sin (slotVal θ i1 i0 k) * Real.sin (slotVal θ j i0 i1) *
                Real.sin (slotVal θ k i0 j) ≠ 0 := by
              have h1 := slotVal_inOpenCube hcube h01.symm hk1.symm hk0.symm
              have h2 := slotVal_inOpenCube hcube hj0 hj1 h01
              have hs1 : 0 < Real.sin (slotVal θ i1 i0 k) := Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2
              have hs2 : 0 < Real.sin (slotVal θ j i0 i1) := Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2
              have hs3 : 0 < Real.sin (slotVal θ k i0 j) := Real.sin_pos_of_pos_of_lt_pi hthk.1 hthk.2
              exact mul_ne_zero (mul_ne_zero (ne_of_gt hs1) (ne_of_gt hs2)) (ne_of_gt hs3)
            have hdiv1 : (Real.sin (slotVal θ i1 i0 j) * Real.sin (slotVal θ j i0 k) *
                Real.sin (slotVal θ k i0 i1)) /
                (Real.sin (slotVal θ i1 i0 k) * Real.sin (slotVal θ j i0 i1) *
                Real.sin (slotVal θ k i0 j)) = 1 := by linarith
            exact (div_eq_one_iff_eq hden).mp hdiv1
          · have hh := hHub k j hk_ge2 hgt
            unfold SatisfiesOrderedSine at hh
            have hden : Real.sin (slotVal θ i1 i0 j) * Real.sin (slotVal θ k i0 i1) *
                Real.sin (slotVal θ j i0 k) ≠ 0 := by
              have h1 := slotVal_inOpenCube hcube h01.symm hj1.symm hj0.symm
              have h2 := slotVal_inOpenCube hcube hk0 hk1 h01
              have hs1 : 0 < Real.sin (slotVal θ i1 i0 j) := Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2
              have hs2 : 0 < Real.sin (slotVal θ k i0 i1) := Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2
              have hs3 : 0 < Real.sin (slotVal θ j i0 k) := Real.sin_pos_of_pos_of_lt_pi hthj.1 hthj.2
              exact mul_ne_zero (mul_ne_zero (ne_of_gt hs1) (ne_of_gt hs2)) (ne_of_gt hs3)
            have hdiv1 : (Real.sin (slotVal θ i1 i0 k) * Real.sin (slotVal θ k i0 j) *
                Real.sin (slotVal θ j i0 i1)) /
                (Real.sin (slotVal θ i1 i0 j) * Real.sin (slotVal θ k i0 i1) *
                Real.sin (slotVal θ j i0 k)) = 1 := by linarith
            have heq := (div_eq_one_iff_eq hden).mp hdiv1
            linarith
        have hrj_eq : r j = Real.sin (slotVal θ i1 i0 j) / Real.sin (slotVal θ j i0 i1) := by
          simp [r, hj0, hj1]
        have hrk_eq : r k = Real.sin (slotVal θ i1 i0 k) / Real.sin (slotVal θ k i0 i1) := by
          simp [r, hk0, hk1]
        rw [hrj_eq, hrk_eq]
        have hs1 : Real.sin (slotVal θ k i0 j) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hthk.1 hthk.2)
        have h1j := slotVal_inOpenCube hcube h01.symm hj1.symm hj0.symm
        have hj01 := slotVal_inOpenCube hcube hj0 hj1 h01
        have hk01 := slotVal_inOpenCube hcube hk0 hk1 h01
        have hs2 : Real.sin (slotVal θ i1 i0 j) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1j.1 h1j.2)
        have hs3 : Real.sin (slotVal θ j i0 i1) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hj01.1 hj01.2)
        have hs4 : Real.sin (slotVal θ k i0 i1) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hk01.1 hk01.2)
        field_simp
        linarith
      have harg_eq_ang : angle2 (P j) (P i0) (P k) = slotVal θ j i0 k := by
        apply sin_div_sin_sub_inj (c := c) (by dsimp only [c]; linarith) (by dsimp only [c]; linarith)
          hang_j_pos (by dsimp only [c]; linarith) hthj.1 (by dsimp only [c]; linarith)
        have h1 : c - angle2 (P j) (P i0) (P k) = angle2 (P k) (P i0) (P j) := by dsimp only [c]; linarith
        have h2 : c - slotVal θ j i0 k = slotVal θ k i0 j := by linarith
        rw [h1, h2, hlosP, hlosθ]
      have hd_j0k : orientDet (P j) (P i0) (P k) ≠ 0 := by
        rw [orientDet_swap12]; exact neg_ne_zero.mpr hv0.1
      have ha_j0k := arg_div_eq_signed_angle hd_j0k
      have hs_j0k : signR (orientDet (P j) (P i0) (P k)) = χ j i0 k := by
        have hv0_ch : signR (orientDet (P i0) (P j) (P k)) = χ i0 j k := hv0.2.1
        rw [orientDet_swap12, signR_neg, hv0_ch, ← hχ.2.1]
      rw [hs_j0k, harg_eq_ang] at ha_j0k
      exact ⟨ha_j0k, harg_eq_ang⟩
    -- Step 5: All vertices j ≥ 2
    have hVj : ∀ j x y : Fin N, j ≠ i0 → j ≠ i1 → x ≠ j → y ≠ j → x ≠ y →
        orientDet (P j) (P x) (P y) ≠ 0 ∧
        chirotopeOf P j x y = χ j x y ∧
        angle2 (P j) (P x) (P y) = slotVal θ j x y := by
      intro j x y hj0 hj1 hxj hyj hxy
      by_cases hx0 : x = i0
      · subst hx0
        by_cases hy1 : y = i1
        · subst hy1; have h := htri01 j hj0 hj1
          exact ⟨by rw [← orientDet_cyc]; exact h.2.1,
            by rw [← chirotopeOf_cyc, ← hχ.cyc]; exact h.2.2.1, h.2.2.2.2.2.1⟩
        · have hv0 := hV0 j y hj0 hxy.symm hyj.symm
          have h4 := hStep4 j y hj0 hj1 hxy.symm hy1 hyj.symm
          refine ⟨by rw [orientDet_swap12]; exact neg_ne_zero.mpr hv0.1,
            by rw [chirotopeOf_swap12, hχ.2.1]; exact congrArg Neg.neg hv0.2.1, h4.2⟩
      · by_cases hy0 : y = i0
        · subst hy0
          by_cases hx1 : x = i1
          · subst hx1; have h := htri01 j hj0 hj1
            refine ⟨by rw [orientDet_swap23, ← orientDet_cyc]; exact neg_ne_zero.mpr h.2.1,
              by rw [chirotopeOf_swap23, ← chirotopeOf_cyc, hχ.2.2, ← hχ.cyc]; exact congrArg Neg.neg h.2.2.1, ?_⟩
            have hsym : angle2 (P j) (P i1) (P i0) = angle2 (P j) (P i0) (P i1) := by
              unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P i1) (P i0)]; congr 1; ring
            rw [hsym, h.2.2.2.2.2.1, slotVal_symm]
          · have hv0 := hV0 j x hj0 hxy hxj.symm
            have h4 := hStep4 j x hj0 hj1 hxy hx1 hxj.symm
            refine ⟨by rw [orientDet_swap23, orientDet_swap12, neg_neg]; exact hv0.1,
              by rw [chirotopeOf_swap23, chirotopeOf_swap12, neg_neg, hχ.2.2, hχ.2.1, neg_neg]; exact hv0.2.1, ?_⟩
            have hsym : angle2 (P j) (P x) (P i0) = angle2 (P j) (P i0) (P x) := by
              unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P x) (P i0)]; congr 1; ring
            rw [hsym, h4.2, slotVal_symm]
        · have hax : Complex.arg ((toC (P x) - toC (P j)) / (toC (P i0) - toC (P j))) = α j i0 x := by
            by_cases hx1 : x = i1
            · subst hx1; exact (harg01_eq j hj0 hj1).2.2
            · exact (hStep4 j x hj0 hj1 hx0 hx1 hxj.symm).1
          have hay : Complex.arg ((toC (P y) - toC (P j)) / (toC (P i0) - toC (P j))) = α j i0 y := by
            by_cases hy1 : y = i1
            · subst hy1; exact (harg01_eq j hj0 hj1).2.2
            · exact (hStep4 j y hj0 hj1 hy0 hy1 hyj.symm).1
          have h := hstep_from_ref j i0 x y hj0 hxj.symm hyj.symm (Ne.symm hx0) (Ne.symm hy0) hxy hax hay
          exact ⟨h.1, h.2.1, h.2.2.1⟩
    -- Assemble P
    have hVall : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        orientDet (P i) (P j) (P k) ≠ 0 ∧
        chirotopeOf P i j k = χ i j k ∧
        angle2 (P i) (P j) (P k) = slotVal θ i j k := by
      intro i j k hij hik hjk
      by_cases hi0 : i = i0
      · subst hi0; exact hV0 j k hij.symm hik.symm hjk
      · by_cases hi1 : i = i1
        · subst hi1; exact hV1 j k hij.symm hik.symm hjk
        · exact hVj i j k hi0 hi1 hij.symm hik.symm hjk
    refine ⟨P, ⟨hP_inj, fun i j k hij hik hjk => (hVall i j k hij hik hjk).1⟩, ?_, ?_⟩
    · funext i j k
      by_cases hij : i = j
      · subst hij; simp [chirotopeOf, orientDet_self12, signR_zero, hχ.eq_zero_of_eq12]
      · by_cases hik : i = k
        · subst hik; simp [chirotopeOf, orientDet_self13, signR_zero, hχ.eq_zero_of_eq13]
        · by_cases hjk : j = k
          · subst hjk; simp [chirotopeOf, orientDet_self23, signR_zero, hχ.eq_zero_of_eq23]
          · exact (hVall i j k hij hik hjk).2.1
    · funext s
      change angle2 (P s.node) (P s.p1) (P s.p2) = θ s
      rw [(hVall s.node s.p1 s.p2 s.hnode_ne_p1 s.hnode_ne_p2 (ne_of_lt s.hp1_lt_p2)).2.2,
          slotVal_slot]
  -- Part (b): Similarity classification
  have hpart_b : ∀ P : Fin N → Pt2, IsConfig P → chirotopeOf P = χ →
      (∀ Q : Fin N → Pt2, (IsConfig Q ∧ angleVec Q = angleVec P) ↔ IsSimilar P Q) ∧
      (∀ Q : Fin N → Pt2, IsOrientPresSim P Q →
        chirotopeOf Q = χ ∧ Q ∈ equivClassOf P) ∧
      (∀ Q : Fin N → Pt2, IsOrientRevSim P Q →
        (∀ i j k, chirotopeOf Q i j k = -(χ i j k)) ∧ Q ∉ equivClassOf P) := by
    intro P hP hPχ
    refine ⟨fun Q => ⟨?_, fun hsim => hsim.isConfig_and_angleVec hP⟩, fun Q hpos => ?_, fun Q hrev => ?_⟩
    · rintro ⟨hQ, hang⟩
      rw [angleVec_eq_angleVecOfLengths, angleVec_eq_angleVecOfLengths] at hang
      rcases law_of_sines_chain (by omega) hP.dist2_isLengthArray hQ.dist2_isLengthArray hang.symm with
        ⟨lam, hlam, hdist⟩
      exact planar_rigidity (by omega) hP hQ hlam hdist
    · have h := hpos.isConfig_and_chirotope hP
      refine ⟨h.2.1.trans hPχ, h.1, sameRadialSystem_of_chirotope_eq hP h.1 h.2.1.symm⟩
    · have h := hrev.isConfig_and_chirotope hP
      refine ⟨fun i j k => by rw [h.2.1, hPχ], ?_⟩
      intro hmem
      exact lemma2_prime_reversal hN hP h.1 h.2.1 hmem.2
  -- Part (c): Multi-chirotope violation of (S_χ)
  have hpart_c : ∀ E : Set (Fin N → Pt2), IsEquivClass E → ¬ IsSingleChirotope E →
      ∀ P ∈ E, ∀ P' ∈ E, chirotopeOf P = χ → chirotopeOf P' ≠ χ →
        ¬ SatisfiesS χ (angleVec P') := by
    intro E hE _ P hPE P' hP'E hPχ hP'ne hS
    rcases hE with ⟨R, hR, rfl⟩
    have hP : IsConfig P := hPE.1
    have hP' : IsConfig P' := hP'E.1
    have hHub : SatisfiesHubSine hN (angleVec P') := fun j k hj hjk =>
      hP'.mem_SineSet.2 ⟨0, by omega⟩ ⟨1, by omega⟩ j k
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (ne_of_lt hjk)
    rcases hpart_a (angleVec P') hP'.inOpenCube hS hP'.satisfiesT hHub with ⟨P1, hP1, hP1χ, hP1a⟩
    have hsim : IsSimilar P1 P' := ((hpart_b P1 hP1 hP1χ).1 P').mp ⟨hP', hP1a.symm⟩
    rcases hsim with hpos | hrev
    · exact hP'ne ((hpart_b P1 hP1 hP1χ).2.1 P' hpos).1
    · have hnotin := ((hpart_b P1 hP1 hP1χ).2.2 P' hrev).2
      have hradPP1 : SameRadialSystem P P1 :=
        sameRadialSystem_of_chirotope_eq hP hP1 (hPχ.trans hP1χ.symm)
      have hradP1P' : SameRadialSystem P1 P' :=
        sameRadialSystem_trans (sameRadialSystem_symm hradPP1)
          (sameRadialSystem_trans (sameRadialSystem_symm hPE.2) hP'E.2)
      exact hnotin ⟨hP', hradP1P'⟩
  exact ⟨hpart_a, hpart_b, hpart_c⟩

/-- **C3 (Theorem 1, single chirotope ⇒ both conjectures, all `N ≥ 4`).** -/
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
      (Q ∈ E ∧ angleVec Q = angleVec P ↔ IsOrientPresSim P Q)) := by
  rcases hE with ⟨P0, hP0, rfl⟩
  have hP0_mem : P0 ∈ equivClassOf P0 := mem_equivClassOf_self hP0
  have hP0χ : chirotopeOf P0 = χ := hχ P0 hP0_mem
  have hχ_alt : IsAltSign χ := hP0χ ▸ chirotopeOf_isAltSign hP0
  have h1p := theorem1_prime_fixed_sign hN χ hχ_alt
  have haff_ST : ∀ θ : AngleVec N, θ ∈ (classAffineHull (equivClassOf P0) : Set (AngleVec N)) →
      SatisfiesS χ θ ∧ SatisfiesT θ := by
    intro θ hθ
    refine ⟨satisfiesS_of_mem_affineSpan (by rintro φ ⟨P, hPE, rfl⟩; rw [← hχ P hPE]; exact hPE.1.satisfiesS) hθ,
            satisfiesT_of_mem_affineSpan (by rintro φ ⟨P, hPE, rfl⟩; exact hPE.1.satisfiesT) hθ⟩
  have hrec : ∀ θ : AngleVec N, InOpenCube θ → SatisfiesS χ θ → SatisfiesT θ →
      SatisfiesHubSine hN θ → ∃ P ∈ equivClassOf P0, chirotopeOf P = χ ∧ angleVec P = θ := by
    intro θ hcube hS hT hHub
    rcases h1p.1 θ hcube hS hT hHub with ⟨P, hP, hPχ, hPa⟩
    have hrad : SameRadialSystem P0 P := sameRadialSystem_of_chirotope_eq hP0 hP (hP0χ.trans hPχ.symm)
    exact ⟨P, ⟨hP, hrad⟩, hPχ, hPa⟩
  have hconj2 : ClassConj2 (equivClassOf P0) := by
    ext θ
    constructor
    · rintro ⟨haff, hS⟩
      have hST := haff_ST θ haff
      have hHub : SatisfiesHubSine hN θ := fun j k hj hjk =>
        hS.2 ⟨0, by omega⟩ ⟨1, by omega⟩ j k
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (ne_of_lt hjk)
      rcases hrec θ hS.1 hST.1 hST.2 hHub with ⟨P, hPE, _, hPa⟩
      exact ⟨P, hPE, hPa⟩
    · rintro ⟨P, hPE, rfl⟩
      exact ⟨subset_affineSpan ℝ _ ⟨P, hPE, rfl⟩, hPE.1.mem_SineSet⟩
  have hconj1 : ClassConj1 (equivClassOf P0) := by
    intro θ haff hS
    have hmem : θ ∈ angleImage (equivClassOf P0) := by rw [← hconj2]; exact ⟨haff, hS⟩
    rcases hmem with ⟨P, hPE, rfl⟩
    exact ⟨P, hPE.1, rfl⟩
  refine ⟨⟨hconj2, hconj1⟩, haff_ST, hrec, fun P hPE Q => ?_⟩
  have hPb := h1p.2.1 P hPE.1 (hχ P hPE)
  refine ⟨hPb.1 Q, ?_⟩
  constructor
  · rintro ⟨hQE, hang⟩
    have hsim : IsSimilar P Q := (hPb.1 Q).mp ⟨hQE.1, hang⟩
    rcases hsim with hpos | hrev
    · exact hpos
    · exfalso
      have hnotin := (hPb.2.2 Q hrev).2
      have heqE : equivClassOf P = equivClassOf P0 := (equivClassOf_eq_iff hPE.1 hP0).mpr (sameRadialSystem_symm hPE.2)
      rw [heqE] at hnotin
      exact hnotin hQE
  · intro hpos
    have h1 := hPb.2.1 Q hpos
    have heqE : equivClassOf P = equivClassOf P0 := (equivClassOf_eq_iff hPE.1 hP0).mpr (sameRadialSystem_symm hPE.2)
    rw [heqE] at h1
    exact ⟨h1.2, (hpos.isConfig_and_chirotope hPE.1).2.2⟩

/-! ### 5. Proposition 4 (Spatial Witnesses) -/

private theorem prop3_alg_kill
    (lam nx ny nz ux uy uz vx vy vz x3 y3 z3 w1x w1y w2x w2y w3x w3y c1 c2 c3 : ℝ)
    (hlam : 0 < lam) (hc3 : c3 ≠ 0) (hdet : nx * x3 + ny * y3 + nz * z3 ≠ 0)
    (hcx : c1 * w1x + c2 * w2x + c3 * w3x = 0)
    (hcy : c1 * w1y + c2 * w2y + c3 * w3y = 0)
    (h00 : w1x * w1x + w1y * w1y = lam ^ 2 * (ux * ux + uy * uy + uz * uz))
    (h01 : w1x * w2x + w1y * w2y = lam ^ 2 * (ux * vx + uy * vy + uz * vz))
    (h02 : w1x * w3x + w1y * w3y = lam ^ 2 * (ux * x3 + uy * y3 + uz * z3))
    (h11 : w2x * w2x + w2y * w2y = lam ^ 2 * (vx * vx + vy * vy + vz * vz))
    (h12 : w2x * w3x + w2y * w3y = lam ^ 2 * (vx * x3 + vy * y3 + vz * z3))
    (h22 : w3x * w3x + w3y * w3y = lam ^ 2 * (x3 * x3 + y3 * y3 + z3 * z3))
    (hp1 : nx * ux + ny * uy + nz * uz = 0)
    (hp2 : nx * vx + ny * vy + nz * vz = 0) : False := by
  have sq3 : ∀ a b d : ℝ, (c1 * a + c2 * b + c3 * d) ^ 2 =
      c1 ^ 2 * (a * a) + c2 ^ 2 * (b * b) + c3 ^ 2 * (d * d) +
      2 * c1 * c2 * (a * b) + 2 * c1 * c3 * (a * d) + 2 * c2 * c3 * (b * d) := fun a b d => by ring
  have hW0 : (c1 * w1x + c2 * w2x + c3 * w3x) ^ 2 +
      (c1 * w1y + c2 * w2y + c3 * w3y) ^ 2 = 0 := by rw [hcx, hcy]; ring
  rw [sq3 w1x w2x w3x, sq3 w1y w2y w3y] at hW0
  have hW1 : c1 ^ 2 * (w1x * w1x + w1y * w1y) + c2 ^ 2 * (w2x * w2x + w2y * w2y) +
      c3 ^ 2 * (w3x * w3x + w3y * w3y) + 2 * c1 * c2 * (w1x * w2x + w1y * w2y) +
      2 * c1 * c3 * (w1x * w3x + w1y * w3y) + 2 * c2 * c3 * (w2x * w3x + w2y * w3y) = 0 := by
    linarith
  rw [h00, h01, h02, h11, h12, h22] at hW1
  have hV : lam ^ 2 * ((c1 * ux + c2 * vx + c3 * x3) ^ 2 +
      (c1 * uy + c2 * vy + c3 * y3) ^ 2 + (c1 * uz + c2 * vz + c3 * z3) ^ 2) = 0 := by
    rw [sq3 ux vx x3, sq3 uy vy y3, sq3 uz vz z3]
    set s00 := ux * ux + uy * uy + uz * uz
    set s01 := ux * vx + uy * vy + uz * vz
    set s02 := ux * x3 + uy * y3 + uz * z3
    set s11 := vx * vx + vy * vy + vz * vz
    set s12 := vx * x3 + vy * y3 + vz * z3
    set s22 := x3 * x3 + y3 * y3 + z3 * z3
    have hV1 : (c1 ^ 2 * (ux * ux) + c2 ^ 2 * (vx * vx) + c3 ^ 2 * (x3 * x3) +
        2 * c1 * c2 * (ux * vx) + 2 * c1 * c3 * (ux * x3) + 2 * c2 * c3 * (vx * x3)) +
        (c1 ^ 2 * (uy * uy) + c2 ^ 2 * (vy * vy) + c3 ^ 2 * (y3 * y3) +
        2 * c1 * c2 * (uy * vy) + 2 * c1 * c3 * (uy * y3) + 2 * c2 * c3 * (vy * y3)) +
        (c1 ^ 2 * (uz * uz) + c2 ^ 2 * (vz * vz) + c3 ^ 2 * (z3 * z3) +
        2 * c1 * c2 * (uz * vz) + 2 * c1 * c3 * (uz * z3) + 2 * c2 * c3 * (vz * z3)) =
        c1 ^ 2 * s00 + c2 ^ 2 * s11 + c3 ^ 2 * s22 +
        2 * c1 * c2 * s01 + 2 * c1 * c3 * s02 + 2 * c2 * c3 * s12 := by
      simp only [s00, s01, s02, s11, s12, s22, mul_add]; abel
    rw [hV1]
    have hW2 : c1 ^ 2 * (lam ^ 2 * s00) + c2 ^ 2 * (lam ^ 2 * s11) +
        c3 ^ 2 * (lam ^ 2 * s22) + 2 * c1 * c2 * (lam ^ 2 * s01) +
        2 * c1 * c3 * (lam ^ 2 * s02) + 2 * c2 * c3 * (lam ^ 2 * s12) = 0 := hW1
    clear_value s00 s01 s02 s11 s12 s22
    linear_combination hW2
  have hs0 : (c1 * ux + c2 * vx + c3 * x3) ^ 2 +
      (c1 * uy + c2 * vy + c3 * y3) ^ 2 +
      (c1 * uz + c2 * vz + c3 * z3) ^ 2 = 0 :=
    (mul_eq_zero.mp hV).resolve_left (pow_ne_zero 2 (ne_of_gt hlam))
  have hnn1 : 0 ≤ (c1 * ux + c2 * vx + c3 * x3) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ (c1 * uy + c2 * vy + c3 * y3) ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ (c1 * uz + c2 * vz + c3 * z3) ^ 2 := sq_nonneg _
  have hsx1 : c1 * ux + c2 * vx + c3 * x3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hsy1 : c1 * uy + c2 * vy + c3 * y3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hsz1 : c1 * uz + c2 * vz + c3 * z3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hkill : c3 * (nx * x3 + ny * y3 + nz * z3) = 0 := by
    linear_combination nx * hsx1 + ny * hsy1 + nz * hsz1 - c1 * hp1 - c2 * hp2
  exact (mul_eq_zero.mp hkill).elim hc3 hdet

/-- **C6 (Proposition 4, spatial witnesses):** If `X` is a spatial witness (points of `ℝ³` pairwise
distinct, no three collinear, not all coplanar) with `θ(X) ∈ Λ(E)`, then `θ(X) ∈ Λ(E) ∩ Σ`, `θ(X)`
is not realizable in the plane, and both conjectures fail for `E`. -/
theorem prop3_spatial_witness {N : ℕ}
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E)
    (X : Fin N → Pt3) (hX : IsSpatialWitness X)
    (hmem : angleVec3 X ∈ (classAffineHull E : Set (AngleVec N))) :
    angleVec3 X ∈ (classAffineHull E : Set (AngleVec N)) ∩ SineSet N ∧
    ¬ IsRealizable (angleVec3 X) ∧
    ¬ ClassConj1 E ∧ ¬ ClassConj2 E := by
  have hS : angleVec3 X ∈ SineSet N := hX.mem_SineSet
  have hnot_real : ¬ IsRealizable (angleVec3 X) := by
    rintro ⟨Q, hQ, hQa⟩
    -- First show N ≥ 4 (any ≤ 3 points in ℝ³ are coplanar!)
    have hN4 : 4 ≤ N := by
      by_contra hlt
      push_neg at hlt
      apply hX.2.2
      by_cases h0 : N = 0
      · subst h0; exact ⟨1, 0, 0, 0, Or.inl one_ne_zero, fun i => Fin.elim0 i⟩
      · by_cases h1 : N = 1
        · subst h1
          exact ⟨1, 0, 0, (X 0).1, Or.inl one_ne_zero, fun i => by fin_cases i; simp⟩
        · by_cases h2 : N = 2
          · subst h2
            set dx := (X 1).1 - (X 0).1
            set dy := (X 1).2.1 - (X 0).2.1
            by_cases hxy : dx = 0 ∧ dy = 0
            · exact ⟨1, 0, 0, (X 0).1, Or.inl one_ne_zero, fun i => by
                fin_cases i
                · simp
                · simp; linarith [hxy.1]⟩
            · refine ⟨-dy, dx, 0, -dy * (X 0).1 + dx * (X 0).2.1, ?_, fun i => ?_⟩
              · by_cases hdy : dy = 0
                · right; left; intro hdx; exact hxy ⟨hdx, hdy⟩
                · left; exact neg_ne_zero.mpr hdy
              · fin_cases i
                · simp
                · simp only [Fin.mk_one, dx, dy]; ring
          · have h3 : N = 3 := by omega
            subst h3
            set ux := (X 1).1 - (X 0).1; set uy := (X 1).2.1 - (X 0).2.1; set uz := (X 1).2.2 - (X 0).2.2
            set vx := (X 2).1 - (X 0).1; set vy := (X 2).2.1 - (X 0).2.1; set vz := (X 2).2.2 - (X 0).2.2
            set a := uy * vz - uz * vy
            set b := uz * vx - ux * vz
            set c := ux * vy - uy * vx
            have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
              by_contra hall; push Not at hall
              have hcr := hX.2.1 0 1 2 (by decide) (by decide) (by decide)
              dsimp only at hcr
              have : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by simp [hall.1, hall.2.1, hall.2.2]
              exact hcr this
            refine ⟨a, b, c, a * (X 0).1 + b * (X 0).2.1 + c * (X 0).2.2, hne, fun i => ?_⟩
            fin_cases i <;>
              (try change a * (X 0).1 + b * (X 0).2.1 + c * (X 0).2.2 = _) <;>
              (try change a * (X 1).1 + b * (X 1).2.1 + c * (X 1).2.2 = _) <;>
              (try change a * (X 2).1 + b * (X 2).2.1 + c * (X 2).2.2 = _) <;>
              dsimp only [a, b, c, ux, uy, uz, vx, vy, vz] <;> ring
    -- Law-of-sines chain: dist2 (Q a) (Q b) = lam * dist3 (X a) (X b)
    rw [angleVec_eq_angleVecOfLengths, angleVec3_eq_angleVecOfLengths] at hQa
    rcases law_of_sines_chain (by omega) hX.dist3_isLengthArray hQ.dist2_isLengthArray hQa.symm with
      ⟨lam, hlam, hdist⟩
    -- Non-coplanarity gives 4 indices i0, a1, a2, a3 with X a_r - X i0 linearly independent in ℝ³
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    set ux := (X i1).1 - (X i0).1; set uy := (X i1).2.1 - (X i0).2.1; set uz := (X i1).2.2 - (X i0).2.2
    set vx := (X i2).1 - (X i0).1; set vy := (X i2).2.1 - (X i0).2.1; set vz := (X i2).2.2 - (X i0).2.2
    set nx := uy * vz - uz * vy
    set ny := uz * vx - ux * vz
    set nz := ux * vy - uy * vx
    have hn_ne : nx ≠ 0 ∨ ny ≠ 0 ∨ nz ≠ 0 := by
      by_contra hall; push_neg at hall
      have hcr := hX.2.1 i0 i1 i2 h01 h02 h12
      dsimp only at hcr
      have : nx ^ 2 + ny ^ 2 + nz ^ 2 = 0 := by simp [hall.1, hall.2.1, hall.2.2]
      exact hcr this
    -- Some i3 lies off the plane through X i0, X i1, X i2
    have hex3 : ∃ i3 : Fin N,
        nx * ((X i3).1 - (X i0).1) + ny * ((X i3).2.1 - (X i0).2.1) + nz * ((X i3).2.2 - (X i0).2.2) ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hX.2.2
      exact ⟨nx, ny, nz, nx * (X i0).1 + ny * (X i0).2.1 + nz * (X i0).2.2, hn_ne,
        fun i => by linarith [hall i]⟩
    rcases hex3 with ⟨i3, hdet3⟩
    -- The 3 planar vectors Q i_r - Q i0 (r = 1, 2, 3) are linearly dependent in ℝ²
    set w1x := (Q i1).1 - (Q i0).1; set w1y := (Q i1).2 - (Q i0).2
    set w2x := (Q i2).1 - (Q i0).1; set w2y := (Q i2).2 - (Q i0).2
    set w3x := (Q i3).1 - (Q i0).1; set w3y := (Q i3).2 - (Q i0).2
    set c1 := w2x * w3y - w2y * w3x
    set c2 := w3x * w1y - w3y * w1x
    set c3 := w1x * w2y - w1y * w2x
    have hc3_ne : c3 ≠ 0 := hQ.2 i0 i1 i2 h01 h02 h12
    have hcomb_x : c1 * w1x + c2 * w2x + c3 * w3x = 0 := by dsimp only [c1, c2, c3]; ring
    have hcomb_y : c1 * w1y + c2 * w2y + c3 * w3y = 0 := by dsimp only [c1, c2, c3]; ring
    -- Polarization: inner products of Q r - Q i0 equal λ² times inner products of X r - X i0
    have hdot_pt : ∀ r s : Fin N,
        ((Q r).1 - (Q i0).1) * ((Q s).1 - (Q i0).1) +
        ((Q r).2 - (Q i0).2) * ((Q s).2 - (Q i0).2) =
        lam ^ 2 * (((X r).1 - (X i0).1) * ((X s).1 - (X i0).1) +
          ((X r).2.1 - (X i0).2.1) * ((X s).2.1 - (X i0).2.1) +
          ((X r).2.2 - (X i0).2.2) * ((X s).2.2 - (X i0).2.2)) := by
      intro r s
      have hr : ((Q r).1 - (Q i0).1) ^ 2 + ((Q r).2 - (Q i0).2) ^ 2 =
          lam ^ 2 * (((X r).1 - (X i0).1) ^ 2 + ((X r).2.1 - (X i0).2.1) ^ 2 +
            ((X r).2.2 - (X i0).2.2) ^ 2) := by
        rw [← dist2_sq (Q i0) (Q r), ← dist3_sq (X i0) (X r), hdist]; ring
      have hs : ((Q s).1 - (Q i0).1) ^ 2 + ((Q s).2 - (Q i0).2) ^ 2 =
          lam ^ 2 * (((X s).1 - (X i0).1) ^ 2 + ((X s).2.1 - (X i0).2.1) ^ 2 +
            ((X s).2.2 - (X i0).2.2) ^ 2) := by
        rw [← dist2_sq (Q i0) (Q s), ← dist3_sq (X i0) (X s), hdist]; ring
      have hrs : (((Q r).1 - (Q i0).1) - ((Q s).1 - (Q i0).1)) ^ 2 +
          (((Q r).2 - (Q i0).2) - ((Q s).2 - (Q i0).2)) ^ 2 =
          lam ^ 2 * ((((X r).1 - (X i0).1) - ((X s).1 - (X i0).1)) ^ 2 +
            (((X r).2.1 - (X i0).2.1) - ((X s).2.1 - (X i0).2.1)) ^ 2 +
            (((X r).2.2 - (X i0).2.2) - ((X s).2.2 - (X i0).2.2)) ^ 2) := by
        have h1 : (((Q r).1 - (Q i0).1) - ((Q s).1 - (Q i0).1)) ^ 2 +
            (((Q r).2 - (Q i0).2) - ((Q s).2 - (Q i0).2)) ^ 2 =
            dist2 (Q s) (Q r) ^ 2 := by rw [dist2_sq]; ring
        have h2 : (((X r).1 - (X i0).1) - ((X s).1 - (X i0).1)) ^ 2 +
            (((X r).2.1 - (X i0).2.1) - ((X s).2.1 - (X i0).2.1)) ^ 2 +
            (((X r).2.2 - (X i0).2.2) - ((X s).2.2 - (X i0).2.2)) ^ 2 =
            dist3 (X s) (X r) ^ 2 := by rw [dist3_sq]; ring
        rw [h1, h2, hdist]; ring
      linarith
    -- Therefore ‖c1 v1 + c2 v2 + c3 v3‖² = 0!
    set x3 := (X i3).1 - (X i0).1
    set y3 := (X i3).2.1 - (X i0).2.1
    set z3 := (X i3).2.2 - (X i0).2.2
    have h00 : w1x * w1x + w1y * w1y = lam ^ 2 * (ux * ux + uy * uy + uz * uz) := hdot_pt i1 i1
    have h01' : w1x * w2x + w1y * w2y = lam ^ 2 * (ux * vx + uy * vy + uz * vz) := hdot_pt i1 i2
    have h02' : w1x * w3x + w1y * w3y = lam ^ 2 * (ux * x3 + uy * y3 + uz * z3) := hdot_pt i1 i3
    have h11 : w2x * w2x + w2y * w2y = lam ^ 2 * (vx * vx + vy * vy + vz * vz) := hdot_pt i2 i2
    have h12' : w2x * w3x + w2y * w3y = lam ^ 2 * (vx * x3 + vy * y3 + vz * z3) := hdot_pt i2 i3
    have h22 : w3x * w3x + w3y * w3y = lam ^ 2 * (x3 * x3 + y3 * y3 + z3 * z3) := hdot_pt i3 i3
    have hperp1 : nx * ux + ny * uy + nz * uz = 0 := by dsimp only [nx, ny, nz]; ring
    have hperp2 : nx * vx + ny * vy + nz * vz = 0 := by dsimp only [nx, ny, nz]; ring
    have hdet3' : nx * x3 + ny * y3 + nz * z3 ≠ 0 := hdet3
    exact prop3_alg_kill lam nx ny nz ux uy uz vx vy vz x3 y3 z3 w1x w1y w2x w2y w3x w3y c1 c2 c3
      hlam hc3_ne hdet3' hcomb_x hcomb_y h00 h01' h02' h11 h12' h22 hperp1 hperp2
  refine ⟨⟨hmem, hS⟩, hnot_real, ?_, ?_⟩
  · intro hc1; exact hnot_real (hc1 (angleVec3 X) hmem hS)
  · intro hc2
    have hmem_img : angleVec3 X ∈ angleImage E := by rw [← hc2]; exact ⟨hmem, hS⟩
    rcases hmem_img with ⟨Q, hQE, hQa⟩
    rcases hE with ⟨_, _, rfl⟩
    exact hnot_real ⟨Q, hQE.1, hQa⟩

/-! ### 6. Theorem 3 (Length Form of the Test) -/

/-- **C17 (Theorem 3, length form of the test, all `N ≥ 3`).** -/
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
        ∀ a b : Fin k, dist2 (Q a) (Q b) = d (emb a) (emb b)) := by
  -- Part (a) explicit construction
  have hpart_a_const : ∀ θ : AngleVec N, InOpenCube θ → SatisfiesT θ → θ ∈ SineSet N →
      let r : Fin N → Fin N → Fin N → ℝ :=
        fun i j k => Real.sin (slotVal θ k i j) / Real.sin (slotVal θ j i k)
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      let d0 : Fin N → Fin N → ℝ := fun j k =>
        if j = k then 0
        else if j = i0 then (if k = i1 then 1 else r i0 k i1)
        else if k = i0 then (if j = i1 then 1 else r i0 j i1)
        else (if j = i1 then 1 else r i0 j i1) * r j k i0
      IsLengthArray d0 ∧ angleVecOfLengths d0 = θ := by
    intro θ hcube hT hS
    let r : Fin N → Fin N → Fin N → ℝ :=
      fun i j k => Real.sin (slotVal θ k i j) / Real.sin (slotVal θ j i k)
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let d0 : Fin N → Fin N → ℝ := fun j k =>
      if j = k then 0
      else if j = i0 then (if k = i1 then 1 else r i0 k i1)
      else if k = i0 then (if j = i1 then 1 else r i0 j i1)
      else (if j = i1 then 1 else r i0 j i1) * r j k i0
    have hsin_pos : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → 0 < Real.sin (slotVal θ i j k) := by
      intro i j k hij hik hjk
      have hth := slotVal_inOpenCube hcube hij hik hjk
      exact Real.sin_pos_of_pos_of_lt_pi hth.1 hth.2
    have hr_pos : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → 0 < r i j k := fun i j k hij hik hjk =>
      div_pos (hsin_pos k i j hik.symm hjk.symm hij) (hsin_pos j i k hij.symm hjk hik)
    have hr_inv : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → r i k j = (r i j k)⁻¹ := by
      intro i j k hij hik hjk; dsimp only [r]
      rw [slotVal_symm θ j i k, slotVal_symm θ k i j, inv_div]
    -- Fact (C): Cocycle from ordered sine test
    have hC : ∀ a b c e : Fin N, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
        r a b c * r a c e * r a e b = 1 := by
      intro a b c e hab hac hae hbc hbe hce
      have hh := hS.2 a b c e hab hac hae hbc hbe hce
      unfold SatisfiesOrderedSine at hh
      have hden0 : Real.sin (slotVal θ b a e) * Real.sin (slotVal θ c a b) *
          Real.sin (slotVal θ e a c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt (hsin_pos b a e hab.symm hbe hae))
          (ne_of_gt (hsin_pos c a b hac.symm hbc.symm hab)))
          (ne_of_gt (hsin_pos e a c hae.symm hce.symm hac))
      have hnum0 : Real.sin (slotVal θ b a c) * Real.sin (slotVal θ c a e) *
          Real.sin (slotVal θ e a b) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt (hsin_pos b a c hab.symm hbc hac))
          (ne_of_gt (hsin_pos c a e hac.symm hce hae)))
          (ne_of_gt (hsin_pos e a b hae.symm hbe.symm hab))
      have hdiv1 : (Real.sin (slotVal θ b a c) * Real.sin (slotVal θ c a e) *
          Real.sin (slotVal θ e a b)) /
          (Real.sin (slotVal θ b a e) * Real.sin (slotVal θ c a b) *
          Real.sin (slotVal θ e a c)) = 1 := by linarith
      have heq := (div_eq_one_iff_eq hden0).mp hdiv1
      dsimp only [r]
      rw [slotVal_symm θ c a b, slotVal_symm θ e a c, slotVal_symm θ b a e] at heq
      rw [slotVal_symm θ c a b, slotVal_symm θ b a c, slotVal_symm θ e a c,
          slotVal_symm θ c a e, slotVal_symm θ b a e, slotVal_symm θ e a b]
      have h1 : Real.sin (slotVal θ b c a) ≠ 0 := by rw [slotVal_symm]; exact ne_of_gt (hsin_pos b a c hab.symm hbc hac)
      have h2 : Real.sin (slotVal θ c e a) ≠ 0 := by rw [slotVal_symm]; exact ne_of_gt (hsin_pos c a e hac.symm hce hae)
      have h3 : Real.sin (slotVal θ e b a) ≠ 0 := by rw [slotVal_symm]; exact ne_of_gt (hsin_pos e a b hae.symm hbe.symm hab)
      rw [slotVal_symm θ b a c, slotVal_symm θ c a e, slotVal_symm θ e a b] at heq
      field_simp; linarith
    -- Fact (I): Identity r(j;k,0) / r(k;j,0) = r(0;k,j)
    have hI : ∀ j k : Fin N, j ≠ i0 → k ≠ i0 → j ≠ k →
        r j k i0 / r k j i0 = r i0 k j := by
      intro j k hj0 hk0 hjk
      dsimp only [r]
      rw [slotVal_symm θ i0 j k, slotVal_symm θ k j i0, slotVal_symm θ j k i0]
      have h1 := ne_of_gt (hsin_pos i0 k j hk0.symm hj0.symm hjk.symm)
      have h2 := ne_of_gt (hsin_pos k i0 j hk0 hjk.symm hj0.symm)
      have h3 := ne_of_gt (hsin_pos j i0 k hj0 hjk hk0.symm)
      field_simp
    -- Step 1: d0 i0 j / d0 i0 k = r i0 j k
    have hStep1 : ∀ j k : Fin N, j ≠ i0 → k ≠ i0 → j ≠ k → d0 i0 j / d0 i0 k = r i0 j k := by
      intro j k hj0 hk0 hjk
      dsimp only [d0]
      simp only [hj0.symm, hk0.symm, ↓reduceIte]
      by_cases hj1 : j = i1
      · subst hj1
        simp only [↓reduceIte, hjk.symm]
        rw [one_div, ← hr_inv i0 k i1 hk0.symm h01 hjk.symm]
      · by_cases hk1 : k = i1
        · subst hk1; simp [hj1]
        · simp only [hj1, hk1, ↓reduceIte]
          have hc := hC i0 j i1 k hj0.symm h01 hk0.symm hj1 hjk (Ne.symm hk1)
          have h1 := ne_of_gt (hr_pos i0 k j hk0.symm hj0.symm hjk.symm)
          have h2 := ne_of_gt (hr_pos i0 k i1 hk0.symm h01 hk1)
          have h3 : r i0 i1 k = (r i0 k i1)⁻¹ := hr_inv i0 k i1 hk0.symm h01 hk1
          have h4 : r i0 k j = (r i0 j k)⁻¹ := hr_inv i0 j k hj0.symm hk0.symm hjk
          rw [h3, h4] at hc
          have h5 := ne_of_gt (hr_pos i0 j k hj0.symm hk0.symm hjk)
          field_simp at hc ⊢; linarith
    -- Step 2: symmetry d0 j k = d0 k j
    have hSym : ∀ j k : Fin N, d0 j k = d0 k j := by
      intro j k
      by_cases hjk : j = k
      · subst hjk; rfl
      · by_cases hj0 : j = i0
        · subst hj0; simp [d0, hjk, Ne.symm hjk]
        · by_cases hk0 : k = i0
          · subst hk0; simp [d0, hjk, Ne.symm hjk]
          · have hj0' : i0 ≠ j := Ne.symm hj0
            have hk0' : i0 ≠ k := Ne.symm hk0
            have h1 := hStep1 j k hj0 hk0 hjk
            have h2 := hI j k hj0 hk0 hjk
            have hd0j : d0 i0 j = if j = i1 then 1 else r i0 j i1 := by simp [d0, hj0']
            have hd0k : d0 i0 k = if k = i1 then 1 else r i0 k i1 := by simp [d0, hk0']
            have hjk_eq : d0 j k = d0 i0 j * r j k i0 := by simp [d0, hjk, hj0, hk0, hj0']
            have hkj_eq : d0 k j = d0 i0 k * r k j i0 := by simp [d0, Ne.symm hjk, hj0, hk0, hk0']
            rw [hjk_eq, hkj_eq]
            have h3 : r i0 k j = (r i0 j k)⁻¹ := hr_inv i0 j k hj0' hk0' hjk
            rw [h3] at h2
            have hp1 : d0 i0 k ≠ 0 := by
              rw [hd0k]; split_ifs with hk1
              · exact one_ne_zero
              · exact ne_of_gt (hr_pos i0 k i1 hk0' h01 hk1)
            have hp2 := ne_of_gt (hr_pos k j i0 (Ne.symm hjk) hk0 hj0)
            have hp3 := ne_of_gt (hr_pos i0 j k hj0' hk0' hjk)
            rw [← h1] at h2
            have h4 : d0 i0 j ≠ 0 := by
              rw [hd0j]; split_ifs with hj1
              · exact one_ne_zero
              · exact ne_of_gt (hr_pos i0 j i1 hj0' h01 hj1)
            field_simp at h2 ⊢; linarith
    -- Step 3: d0 i j / d0 i k = r i j k for all distinct i, j, k
    have hStep3 : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → d0 i j / d0 i k = r i j k := by
      intro i j k hij hik hjk
      by_cases hi0 : i = i0
      · subst hi0; exact hStep1 j k hij.symm hik.symm hjk
      · have hi0' : i0 ≠ i := Ne.symm hi0
        have hdi : d0 i0 i ≠ 0 := by
          simp only [d0, hi0', ↓reduceIte]; split_ifs with hi1
          · exact one_ne_zero
          · exact ne_of_gt (hr_pos i0 i i1 hi0' h01 hi1)
        by_cases hj0 : j = i0
        · subst hj0
          have hd_ik : d0 i k = d0 i0 i * r i k i0 := by
            simp only [d0, hik, hi0, hjk.symm, hi0', ↓reduceIte]
          have hd_i0 : d0 i i0 = d0 i0 i := hSym i i0
          rw [hd_i0, hd_ik]
          have hinv := hr_inv i k i0 hik hi0 hjk.symm
          rw [hinv, div_mul_eq_div_div, div_self hdi, one_div]
        · by_cases hk0 : k = i0
          · subst hk0
            have hd_ij : d0 i j = d0 i0 i * r i j i0 := by
              simp only [d0, hij, hi0, hj0, hi0', ↓reduceIte]
            have hd_i0 : d0 i i0 = d0 i0 i := hSym i i0
            rw [hd_i0, hd_ij]
            rw [mul_div_cancel_left₀ _ hdi]
          · have hd_ij : d0 i j = d0 i0 i * r i j i0 := by
              simp only [d0, hij, hi0, hj0, hi0', ↓reduceIte]
            have hd_ik : d0 i k = d0 i0 i * r i k i0 := by
              simp only [d0, hik, hi0, hk0, hi0', ↓reduceIte]
            rw [hd_ij, hd_ik, mul_div_mul_left _ _ hdi]
            have hc := hC i j i0 k hij hi0 hik hj0 hjk (Ne.symm hk0)
            have h1 := hr_inv i k i0 hik hi0 hk0
            have h2 := hr_inv i j k hij hik hjk
            rw [h1, h2] at hc
            have hp1 := ne_of_gt (hr_pos i k i0 hik hi0 hk0)
            have hp2 := ne_of_gt (hr_pos i j k hij hik hjk)
            field_simp at hc ⊢; linarith
    -- Positivity of d0
    have hd0_pos : ∀ j k : Fin N, j ≠ k → 0 < d0 j k := by
      intro j k hjk
      dsimp only [d0]; simp only [hjk, ↓reduceIte]
      split_ifs with hj0 hk1 hk0 hj1 hj1'
      · exact one_pos
      · exact hr_pos i0 k i1 (hj0 ▸ hjk) h01 hk1
      · exact one_pos
      · exact hr_pos i0 j i1 (hk0 ▸ hjk.symm) h01 hj1
      · rw [one_mul]; exact hr_pos j k i0 hjk hj0 hk0
      · exact mul_pos (hr_pos i0 j i1 (Ne.symm hj0) h01 hj1') (hr_pos j k i0 hjk hj0 hk0)
    -- Step 4: Strict triangle inequalities and angleVecOfLengths d0 = θ
    have htri_all : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        d0 i j < d0 i k + d0 j k ∧
        lawOfCosinesAngle (d0 i j) (d0 i k) (d0 j k) = slotVal θ i j k := by
      intro i j k hij hik hjk
      have hth_i : 0 < slotVal θ i j k := (slotVal_inOpenCube hcube hij hik hjk).1
      have hth_j : 0 < slotVal θ j i k := (slotVal_inOpenCube hcube hij.symm hjk hik).1
      have hth_k : 0 < slotVal θ k i j := (slotVal_inOpenCube hcube hik.symm hjk.symm hij).1
      have hsum := hT i j k hij hik hjk
      have ha_rat : d0 j k / d0 i j = Real.sin (slotVal θ i j k) / Real.sin (slotVal θ k i j) := by
        rw [hSym i j, hStep3 j k i hjk hij.symm hik.symm]
        dsimp only [r]; rw [slotVal_symm θ k j i]
      have hb_rat : d0 i k / d0 i j = Real.sin (slotVal θ j i k) / Real.sin (slotVal θ k i j) := by
        rw [hStep3 i k j hik hij hjk.symm]
      have ht := triangle_from_sin_ratios hth_i hth_j hth_k hsum (hd0_pos i j hij) ha_rat hb_rat
      refine ⟨by linarith [ht.2.2.1], ?_⟩
      have hsw : lawOfCosinesAngle (d0 i j) (d0 i k) (d0 j k) =
          lawOfCosinesAngle (d0 i k) (d0 i j) (d0 j k) := by
        unfold lawOfCosinesAngle; congr 1; ring
      rw [hsw]; exact ht.2.2.2.2.2.1
    refine ⟨⟨fun x => by simp [d0], hSym, hd0_pos, fun x y z hxy hxz hyz => (htri_all x y z hxy hxz hyz).1⟩, ?_⟩
    funext s
    change lawOfCosinesAngle (d0 s.node s.p1) (d0 s.node s.p2) (d0 s.p1 s.p2) = θ s
    rw [(htri_all s.node s.p1 s.p2 s.hnode_ne_p1 s.hnode_ne_p2 (ne_of_lt s.hp1_lt_p2)).2,
        slotVal_slot]
  -- Assemble all parts of Theorem 3
  have hpart_a : ∀ θ : AngleVec N, InOpenCube θ →
      ((SatisfiesT θ ∧ θ ∈ SineSet N) ↔
        ∃ d : Fin N → Fin N → ℝ, IsLengthArray d ∧ angleVecOfLengths d = θ) := by
    intro θ hcube
    constructor
    · rintro ⟨hT, hS⟩; exact ⟨_, hpart_a_const θ hcube hT hS⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨hd.satisfiesT, hd.mem_SineSet⟩
  have hpart_b : ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
      (IsRealizable (angleVecOfLengths d) ↔ IsPlanarUpToScale d) := by
    intro d hd
    constructor
    · rintro ⟨Q, hQ, hQa⟩
      rw [angleVec_eq_angleVecOfLengths] at hQa
      rcases law_of_sines_chain hN hd hQ.dist2_isLengthArray hQa.symm with ⟨lam, hlam, hdist⟩
      exact ⟨lam, Q, hlam, hQ, fun x y _ => hdist x y⟩
    · rintro ⟨lam, Q, hlam, hQ, hdist⟩
      refine ⟨Q, hQ, ?_⟩
      funext s
      change lawOfCosinesAngle (dist2 (Q s.node) (Q s.p1)) (dist2 (Q s.node) (Q s.p2))
        (dist2 (Q s.p1) (Q s.p2)) =
        lawOfCosinesAngle (d s.node s.p1) (d s.node s.p2) (d s.p1 s.p2)
      rw [hdist s.node s.p1 s.hnode_ne_p1, hdist s.node s.p2 s.hnode_ne_p2,
          hdist s.p1 s.p2 (ne_of_lt s.hp1_lt_p2), lawOfCosinesAngle_scale hlam]
  have hpart_c : ∀ E : Set (Fin N → Pt2), IsEquivClass E →
      ((classAffineHull E : Set (AngleVec N)) ∩ SineSet N =
        { θ | ∃ d : Fin N → Fin N → ℝ, IsLengthArray d ∧ angleVecOfLengths d = θ ∧
              θ ∈ (classAffineHull E : Set (AngleVec N)) }) ∧
      (ClassConj1 E ↔ ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
        angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) → IsPlanarUpToScale d) := by
    intro E hE
    rcases hE with ⟨P0, hP0, rfl⟩
    have hset : (classAffineHull (equivClassOf P0) : Set (AngleVec N)) ∩ SineSet N =
        { θ | ∃ d : Fin N → Fin N → ℝ, IsLengthArray d ∧ angleVecOfLengths d = θ ∧
              θ ∈ (classAffineHull (equivClassOf P0) : Set (AngleVec N)) } := by
      ext θ
      constructor
      · rintro ⟨haff, hS⟩
        have hT : SatisfiesT θ := satisfiesT_of_mem_affineSpan (by rintro φ ⟨P, hPE, rfl⟩; exact hPE.1.satisfiesT) haff
        rcases (hpart_a θ hS.1).mp ⟨hT, hS⟩ with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl, haff⟩
      · rintro ⟨d, hd, rfl, haff⟩
        exact ⟨haff, hd.mem_SineSet⟩
    refine ⟨hset, ?_⟩
    constructor
    · intro hc1 d hd haff
      exact (hpart_b d hd).mp (hc1 (angleVecOfLengths d) haff hd.mem_SineSet)
    · intro hlen θ haff hS
      have hmem : θ ∈ { φ | ∃ d : Fin N → Fin N → ℝ, IsLengthArray d ∧ angleVecOfLengths d = φ ∧
          φ ∈ (classAffineHull (equivClassOf P0) : Set (AngleVec N)) } := by
        rw [← hset]; exact ⟨haff, hS⟩
      rcases hmem with ⟨d, hd, rfl, haff'⟩
      exact (hpart_b d hd).mpr (hlen d hd haff')
  have hpart_d : ∀ E : Set (Fin N → Pt2), IsEquivClass E →
      ∀ (k : ℕ) (hk : 4 ≤ k) (emb : Fin k → Fin N), Function.Injective emb →
      ∀ χ_S : Fin k → Fin k → Fin k → ℤ,
      (∀ P ∈ E, ∀ a b c : Fin k, chirotopeOf P (emb a) (emb b) (emb c) = χ_S a b c) →
      ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
      angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) →
      ∃ Q : Fin k → Pt2, IsConfig Q ∧ chirotopeOf Q = χ_S ∧
        ∀ a b : Fin k, dist2 (Q a) (Q b) = d (emb a) (emb b) := by
    intro E hE k hk emb hemb χ_S hagree d hd haff
    rcases hE with ⟨P0, hP0, rfl⟩
    have hP0_mem : P0 ∈ equivClassOf P0 := mem_equivClassOf_self hP0
    have hχS_alt : IsAltSign χ_S := by
      have h1 := chirotopeOf_isAltSign (isConfig_comp hP0 hemb)
      have heq : chirotopeOf (P0 ∘ emb) = χ_S := by
        funext a b c; exact hagree P0 hP0_mem a b c
      rwa [heq] at h1
    let dS : Fin k → Fin k → ℝ := fun a b => d (emb a) (emb b)
    have hdS : IsLengthArray dS :=
      ⟨fun a => hd.1 (emb a), fun a b => hd.2.1 (emb a) (emb b),
       fun a b hab => hd.2.2.1 (emb a) (emb b) (fun h => hab (hemb h)),
       fun a b c hab hac hbc => hd.2.2.2 (emb a) (emb b) (emb c)
         (fun h => hab (hemb h)) (fun h => hac (hemb h)) (fun h => hbc (hemb h))⟩
    -- Linear restriction map AngleVec N →ₗ AngleVec k
    let res : AngleVec N →ₗ[ℝ] AngleVec k :=
      { toFun := fun φ s => slotVal φ (emb s.node) (emb s.p1) (emb s.p2)
        map_add' := fun a b => by funext s; exact slotVal_add a b _ _ _
        map_smul' := fun c a => by funext s; exact slotVal_smul c a _ _ _ }
    have hres_d : res (angleVecOfLengths d) = angleVecOfLengths dS := by
      funext s
      change slotVal (angleVecOfLengths d) (emb s.node) (emb s.p1) (emb s.p2) =
        lawOfCosinesAngle (d (emb s.node) (emb s.p1)) (d (emb s.node) (emb s.p2))
          (d (emb s.p1) (emb s.p2))
      rw [slotVal_angleVecOfLengths hd.2.1 (fun h => s.hnode_ne_p1 (hemb h))
        (fun h => s.hnode_ne_p2 (hemb h)) (fun h => (ne_of_lt s.hp1_lt_p2) (hemb h))]
    have hres_mem : angleVecOfLengths dS ∈ (affineSpan ℝ (res '' angleImage (equivClassOf P0)) : Set (AngleVec k)) := by
      rw [← hres_d]
      have hmap := AffineSubspace.map_span res.toAffineMap (angleImage (equivClassOf P0))
      have : res (angleVecOfLengths d) ∈ (AffineSubspace.map res.toAffineMap (classAffineHull (equivClassOf P0)) : Set (AngleVec k)) :=
        ⟨angleVecOfLengths d, haff, rfl⟩
      rwa [classAffineHull, hmap] at this
    have hS_dS : SatisfiesS χ_S (angleVecOfLengths dS) := by
      apply satisfiesS_of_mem_affineSpan _ hres_mem
      rintro φ ⟨_, ⟨P, hPE, rfl⟩, rfl⟩
      have hresP : res (angleVec P) = angleVec (P ∘ emb) := by
        funext s
        change slotVal (angleVec P) (emb s.node) (emb s.p1) (emb s.p2) =
          angle2 (P (emb s.node)) (P (emb s.p1)) (P (emb s.p2))
        rw [slotVal_angleVec P (fun h => s.hnode_ne_p1 (hemb h))
          (fun h => s.hnode_ne_p2 (hemb h)) (fun h => (ne_of_lt s.hp1_lt_p2) (hemb h))]
      rw [hresP]
      have hχP : chirotopeOf (P ∘ emb) = χ_S := by
        funext a b c; exact hagree P hPE a b c
      rw [← hχP]
      exact (isConfig_comp hPE.1 hemb).satisfiesS
    have hHub : SatisfiesHubSine hk (angleVecOfLengths dS) := fun j l hj hjl =>
      hdS.mem_SineSet.2 ⟨0, by omega⟩ ⟨1, by omega⟩ j l
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (ne_of_lt hjl)
    rcases (theorem1_prime_fixed_sign hk χ_S hχS_alt).1 (angleVecOfLengths dS)
      hdS.inOpenCube hS_dS hdS.satisfiesT hHub with ⟨P, hP, hPχ, hPa⟩
    rw [angleVec_eq_angleVecOfLengths] at hPa
    rcases law_of_sines_chain (by omega) hdS hP.dist2_isLengthArray hPa.symm with ⟨lam, hlam, hdist⟩
    -- Rescale P by 1 / lam
    let Q : Fin k → Pt2 := fun a => ((1 / lam) * (P a).1, (1 / lam) * (P a).2)
    have hsim : IsOrientPresSim P Q :=
      ⟨1 / lam, 1, 0, 0, 0, div_pos one_pos hlam, by norm_num, fun a => by
        apply Prod.ext <;> simp [Q]⟩
    have hQ_info := hsim.isConfig_and_chirotope hP
    refine ⟨Q, hQ_info.1, hQ_info.2.1.trans hPχ, fun a b => ?_⟩
    rcases hsim.dist2_eq with ⟨lam', hlam', hdistQ⟩
    have hQdist : dist2 (Q a) (Q b) = (1 / lam) * dist2 (P a) (P b) := by
      unfold dist2 Q
      have hsq : ((1 / lam) * (P b).1 - (1 / lam) * (P a).1) ^ 2 +
          ((1 / lam) * (P b).2 - (1 / lam) * (P a).2) ^ 2 =
          (1 / lam) ^ 2 * (((P b).1 - (P a).1) ^ 2 + ((P b).2 - (P a).2) ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (div_pos one_pos hlam))]
    rw [hQdist, hdist a b]
    have hlam0 := ne_of_gt hlam
    field_simp
    rfl
  exact ⟨hpart_a, hpart_a_const, fun d1 d2 hd1 hd2 heq => law_of_sines_chain hN hd1 hd2 heq,
         hpart_b, hpart_c, hpart_d⟩

end PlanarAngleClass
