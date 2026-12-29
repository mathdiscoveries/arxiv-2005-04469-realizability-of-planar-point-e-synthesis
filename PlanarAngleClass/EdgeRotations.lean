/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.GeneralTheory
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Formal Edge Rotations, One-Edge Flips, and Parabola Chains

Proves:
- `prop2_edge_rotations` (Proposition 5, all `N ≥ 4`) via an elementary four-corner
  `Complex.arg` + `Real.arctan` perturbation identity requiring no multivariable calculus
- `affineSpan_edge_args_eq_top` and `affineSpan_angleVec_image_eq` (used for Proposition 5): near a
  configuration the edge arguments affinely span `ℝ^𝓔`, so the angle vectors have affine hull
  `θ(P)` plus the span of the edge-rotation vectors
- `theorem9_one_edge_flip` (Theorem 6, all `N ≥ 4`)
- `prop10_parabola_chains_general` (general `m ≥ 3` core of Proposition 7)
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. Proposition 5 (Formal Edge Rotations & Hub Irredundancy) -/

/-- `edgeRotVec χ a b` vanishes on every `(T)` triangle sum. -/
theorem edgeRotVec_satisfiesT_hom {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} (hχ : IsAltSign χ)
    (a b : Fin N) (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    slotVal (edgeRotVec χ a b) i j k +
    slotVal (edgeRotVec χ a b) j i k +
    slotVal (edgeRotVec χ a b) k i j = 0 := by
  have hval : ∀ u v w : Fin N, u ≠ v → u ≠ w → v ≠ w →
      slotVal (edgeRotVec χ a b) u v w =
        if a = b then 0
        else if u = a ∧ v = b then (χ a w b : ℝ)
        else if u = a ∧ w = b then (χ a v b : ℝ)
        else if u = b ∧ v = a then (χ b w a : ℝ)
        else if u = b ∧ w = a then (χ b v a : ℝ)
        else 0 := by
    intro u v w huv huw hvw
    rcases lt_trichotomy v w with hlt | heq | hgt
    · rw [slotVal_eq_of_lt _ huv huw hlt]; rfl
    · exact absurd heq hvw
    · rw [slotVal_symm, slotVal_eq_of_lt _ huw huv hgt]
      unfold edgeRotVec
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        by_cases h1 : u = a ∧ v = b
        · rw [if_neg (fun h => hvw (h1.2.trans h.2.symm)), if_pos h1, if_pos h1]
        · by_cases h2 : u = a ∧ w = b
          · rw [if_pos h2, if_neg h1, if_pos h2]
          · by_cases h3 : u = b ∧ v = a
            · rw [if_neg h2, if_neg h1, if_neg (fun h => hvw (h3.2.trans h.2.symm)), if_pos h3,
                  if_neg h1, if_neg h2, if_pos h3]
            · by_cases h4 : u = b ∧ w = a
              · rw [if_neg h2, if_neg h1, if_pos h4, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
              · rw [if_neg h2, if_neg h1, if_neg h4, if_neg h3, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rw [hval i j k hij hik hjk, hval j i k hij.symm hjk hik, hval k i j hik.symm hjk.symm hij]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte]
    have hba : b ≠ a := Ne.symm hab
    have hsw : ∀ x : Fin N, (χ b x a : ℝ) = -(χ a x b : ℝ) := by
      intro x
      have h1 : χ b x a = -χ a x b := by
        rw [hχ.2.1 x b a, hχ.2.2 x a b, hχ.2.1 a x b]; omega
      rw [h1]; push_cast; ring
    by_cases hia : i = a
    · subst hia
      by_cases hjb : j = b
      · subst hjb; simp [hab, hba, hik, hik.symm, hjk, hjk.symm, hsw]
      · by_cases hkb : k = b
        · subst hkb; simp [hab, hba, hij, hij.symm, hjk, hjk.symm, hsw]
        · simp [hab, hba, hjb, hkb, hij.symm, hik.symm]
    · by_cases hib : i = b
      · subst hib
        by_cases hja : j = a
        · subst hja; simp [hab, hba, hik, hik.symm, hjk, hjk.symm, hsw]
        · by_cases hka : k = a
          · subst hka; simp [hab, hba, hij, hij.symm, hjk, hjk.symm, hsw]
          · simp [hab, hba, hja, hka, hij.symm, hik.symm]
      · by_cases hja : j = a
        · subst hja
          by_cases hkb : k = b
          · subst hkb; simp [hab, hba, hij, hij.symm, hik, hik.symm, hia, hib, hsw]
          · simp [hab, hba, hia, hib, hkb, hjk.symm]
        · by_cases hjb : j = b
          · subst hjb
            by_cases hka : k = a
            · subst hka; simp [hab, hba, hij, hij.symm, hik, hik.symm, hia, hib, hsw]
            · simp [hab, hba, hia, hib, hka, hjk.symm]
          · simp [hia, hib, hja, hjb]

/-- `edgeRotVec χ a b` vanishes on every homogeneous `(S_χ)` relation. -/
theorem edgeRotVec_satisfiesS_hom {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} (hχ : IsAltSign χ)
    (a b : Fin N) (i j k l : Fin N)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (χ i j k : ℝ) * slotVal (edgeRotVec χ a b) i j k +
    (χ i k l : ℝ) * slotVal (edgeRotVec χ a b) i k l +
    (χ i l j : ℝ) * slotVal (edgeRotVec χ a b) i l j = 0 := by
  have hval : ∀ v w : Fin N, i ≠ v → i ≠ w → v ≠ w →
      slotVal (edgeRotVec χ a b) i v w =
        if a = b then 0
        else if i = a ∧ v = b then (χ a w b : ℝ)
        else if i = a ∧ w = b then (χ a v b : ℝ)
        else if i = b ∧ v = a then (χ b w a : ℝ)
        else if i = b ∧ w = a then (χ b v a : ℝ)
        else 0 := by
    intro v w hiv hiw hvw
    rcases lt_trichotomy v w with hlt | heq | hgt
    · rw [slotVal_eq_of_lt _ hiv hiw hlt]; rfl
    · exact absurd heq hvw
    · rw [slotVal_symm, slotVal_eq_of_lt _ hiw hiv hgt]
      unfold edgeRotVec
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        by_cases h1 : i = a ∧ v = b
        · rw [if_neg (fun h => hvw (h1.2.trans h.2.symm)), if_pos h1, if_pos h1]
        · by_cases h2 : i = a ∧ w = b
          · rw [if_pos h2, if_neg h1, if_pos h2]
          · by_cases h3 : i = b ∧ v = a
            · rw [if_neg h2, if_neg h1, if_neg (fun h => hvw (h3.2.trans h.2.symm)), if_pos h3,
                  if_neg h1, if_neg h2, if_pos h3]
            · by_cases h4 : i = b ∧ w = a
              · rw [if_neg h2, if_neg h1, if_pos h4, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
              · rw [if_neg h2, if_neg h1, if_neg h4, if_neg h3, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rw [hval j k hij hik hjk, hval k l hik hil hkl, hval l j hil hij hjl.symm]
  have hsq : ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z → (χ x y z : ℝ) * (χ x y z : ℝ) = 1 := by
    intro x y z hxy hxz hyz
    rcases hχ.1 x y z hxy hxz hyz with h | h <;> (rw [h]; norm_num)
  have hsw : ∀ x y z : Fin N, (χ x z y : ℝ) = -(χ x y z : ℝ) := by
    intro x y z; rw [hχ.2.2]; push_cast; ring
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte]
    have hba : b ≠ a := Ne.symm hab
    by_cases hia : i = a
    · subst hia
      by_cases hjb : j = b
      · subst hjb
        simp only [hab, hba, hjk.symm, hjl.symm, true_and, false_and, and_true, and_false, ↓reduceIte,
          mul_zero, zero_add, add_zero]
        rw [hsw i j k]
        have h1 := hsq i j k hij hik hjk
        have h2 := hsq i l j hil hij hjl.symm
        linarith
      · by_cases hkb : k = b
        · subst hkb
          simp only [hab, hba, hjk, hkl.symm, true_and, false_and, and_true, and_false, ↓reduceIte,
            mul_zero, zero_add, add_zero]
          rw [hsw i k l]
          have h1 := hsq i j k hij hik hjk
          have h2 := hsq i k l hik hil hkl
          linarith
        · by_cases hlb : l = b
          · subst hlb
            simp only [hab, hba, hjl, hkl, true_and, false_and, and_true, and_false, ↓reduceIte,
              mul_zero, zero_add, add_zero]
            rw [hsw i l j]
            have h1 := hsq i k l hik hil hkl
            have h2 := hsq i l j hil hij hjl.symm
            linarith
          · simp [hab, hjb, hkb, hlb]
    · by_cases hib : i = b
      · subst hib
        by_cases hja : j = a
        · subst hja
          simp only [hab, hba, hjk.symm, hjl.symm, true_and, false_and, and_true, and_false, ↓reduceIte,
            mul_zero, zero_add, add_zero]
          rw [hsw i j k]
          have h1 := hsq i j k hij hik hjk
          have h2 := hsq i l j hil hij hjl.symm
          linarith
        · by_cases hka : k = a
          · subst hka
            simp only [hab, hba, hjk, hkl.symm, true_and, false_and, and_true, and_false, ↓reduceIte,
              mul_zero, zero_add, add_zero]
            rw [hsw i k l]
            have h1 := hsq i j k hij hik hjk
            have h2 := hsq i k l hik hil hkl
            linarith
          · by_cases hla : l = a
            · subst hla
              simp only [hab, hba, hjl, hkl, true_and, false_and, and_true, and_false, ↓reduceIte,
                mul_zero, zero_add, add_zero]
              rw [hsw i l j]
              have h1 := hsq i k l hik hil hkl
              have h2 := hsq i l j hil hij hjl.symm
              linarith
            · simp [hba, hja, hka, hla]
      · simp [hia, hib]

/-- Helper: `arg (x + y * I) = arctan (y / x)` for `0 < x`. -/
theorem arg_of_pos_re {x y : ℝ} (hx : 0 < x) :
    Complex.arg ⟨x, y⟩ = Real.arctan (y / x) := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; dsimp [z] at this; linarith
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcos_eq : Real.cos z.arg = x / ‖z‖ := by
    simpa [z] using Complex.cos_arg hz
  have hsin_eq : Real.sin z.arg = y / ‖z‖ := by
    simpa [z] using Complex.sin_arg z
  have hcos_pos : 0 < Real.cos z.arg := by rw [hcos_eq]; positivity
  have hmem := Complex.arg_mem_Ioc z
  have hlt_pi2 : z.arg < Real.pi / 2 := by
    by_contra hge; push_neg at hge
    have hle : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hmem.2, Real.pi_pos])
    linarith
  have hgt_neg_pi2 : -(Real.pi / 2) < z.arg := by
    by_contra hle; push_neg at hle
    have h1 : Real.cos (-z.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hmem.1, Real.pi_pos])
    rw [Real.cos_neg] at h1
    linarith
  have htan : Real.tan z.arg = y / x := by
    rw [Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq, div_div_div_cancel_right₀ (ne_of_gt hnorm)]
  rw [← htan, Real.arctan_tan hgt_neg_pi2 hlt_pi2]

/-- Helper: small complex number `‖z - 1‖ < 1/4` has `Re z > 0` and `|arg z| < π / 4`. -/
theorem abs_arg_lt_pi_div_four_of_norm_sub_one {z : ℂ} (h : ‖z - 1‖ < 1 / 4) :
    0 < z.re ∧ |Complex.arg z| < Real.pi / 4 := by
  have hre_abs : |z.re - 1| < 1 / 4 := by
    have hle : |z.re - 1| ≤ ‖z - 1‖ := by
      simpa using Complex.abs_re_le_norm (z - 1)
    linarith
  have him_abs : |z.im| < 1 / 4 := by
    have hle : |z.im| ≤ ‖z - 1‖ := by
      simpa using Complex.abs_im_le_norm (z - 1)
    linarith
  have hre_gt : 3 / 4 < z.re := by linarith [(abs_lt.mp hre_abs).1]
  have hre_pos : 0 < z.re := by linarith
  refine ⟨hre_pos, ?_⟩
  have harg : Complex.arg z = Real.arctan (z.im / z.re) := by
    have := arg_of_pos_re (x := z.re) (y := z.im) hre_pos
    simpa [Complex.eta] using this
  rw [harg, abs_lt]
  have hdiv_lt : z.im / z.re < 1 := by
    rw [div_lt_one hre_pos]; linarith [(abs_lt.mp him_abs).2]
  have hdiv_gt : -1 < z.im / z.re := by
    rw [lt_div_iff₀ hre_pos]; linarith [(abs_lt.mp him_abs).1]
  have h1 : Real.arctan (-1) < Real.arctan (z.im / z.re) := Real.arctan_strictMono hdiv_gt
  have h2 : Real.arctan (z.im / z.re) < Real.arctan 1 := Real.arctan_strictMono hdiv_lt
  rw [Real.arctan_neg, Real.arctan_one] at h1
  rw [Real.arctan_one] at h2
  exact ⟨h1, h2⟩

/-- Local exact lift: if `Q` is close enough to `P` that `chirotopeOf Q = chirotopeOf P` and
every edge ratio `(Q b - Q a) / (P b - P a)` lies within `1/4` of `1`, then
`θ(Q) - θ(P)` equals the linear combination `∑_{a < b} ψ_{ab}(Q) • δ^{ab}(χ_P)`. -/
theorem local_angle_lift {N : ℕ} {P Q : Fin N → Pt2} (hP : IsConfig P) (hQ : IsConfig Q)
    (hχ : chirotopeOf Q = chirotopeOf P)
    (hnear : ∀ a b : Fin N, a ≠ b →
      ‖(toC (Q b) - toC (Q a)) / (toC (P b) - toC (P a)) - 1‖ < 1 / 4) :
    let ψ : Fin N → Fin N → ℝ :=
      fun a b => Complex.arg ((toC (Q b) - toC (Q a)) / (toC (P b) - toC (P a)))
    angleVec Q - angleVec P =
      ∑ e ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
        ψ e.1 e.2 • edgeRotVec (chirotopeOf P) e.1 e.2 := by
  intro ψ
  have hψ_sym : ∀ a b : Fin N, ψ a b = ψ b a := by
    intro a b; dsimp only [ψ]
    congr 1
    have h1 : toC (Q a) - toC (Q b) = -(toC (Q b) - toC (Q a)) := by ring
    have h2 : toC (P a) - toC (P b) = -(toC (P b) - toC (P a)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  -- For each slot s = (i; {j, k}), verify coordinatewise
  funext s
  rcases s with ⟨i, j, k, hjk, hij, hik⟩
  have hψ_diff : angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k) =
      (chirotopeOf P i j k : ℝ) * (ψ i k - ψ i j) := by
    have hPdet := hP.2 i j k hij hik (ne_of_lt hjk)
    have hQdet := hQ.2 i j k hij hik (ne_of_lt hjk)
    have hargP := arg_div_eq_signed_angle hPdet
    have hargQ := arg_div_eq_signed_angle hQdet
    have huP := toC_sub_ne_zero (fun h => hij (hP.1 h))
    have hvP := toC_sub_ne_zero (fun h => hik (hP.1 h))
    have huQ := toC_sub_ne_zero (fun h => hij (hQ.1 h))
    have hvQ := toC_sub_ne_zero (fun h => hik (hQ.1 h))
    set rj := (toC (Q j) - toC (Q i)) / (toC (P j) - toC (P i))
    set rk := (toC (Q k) - toC (Q i)) / (toC (P k) - toC (P i))
    have hrj_ne : rj ≠ 0 := div_ne_zero huQ huP
    have hrk_ne : rk ≠ 0 := div_ne_zero hvQ hvP
    -- Ratio identity: (vQ/uQ) / (vP/uP) = rk / rj
    have hrat_eq : ((toC (Q k) - toC (Q i)) / (toC (Q j) - toC (Q i))) /
        ((toC (P k) - toC (P i)) / (toC (P j) - toC (P i))) = rk / rj := by
      dsimp only [rj, rk]; field_simp
    rcases arg_div_mod_two_pi (div_ne_zero hvP huP) (div_ne_zero hvQ huQ) with ⟨m1, hm1⟩
    rcases arg_div_mod_two_pi hrj_ne hrk_ne with ⟨m2, hm2⟩
    rw [hrat_eq] at hm1
    have hmod : (chirotopeOf P i j k : ℝ) * (angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k)) -
        (ψ i k - ψ i j) = ((m2 - m1 : ℤ) : ℝ) * (2 * Real.pi) := by
      have hχeq : signR (orientDet (Q i) (Q j) (Q k)) = chirotopeOf P i j k := by
        change chirotopeOf Q i j k = chirotopeOf P i j k; rw [hχ]
      have hχP : signR (orientDet (P i) (P j) (P k)) = chirotopeOf P i j k := rfl
      rw [hχeq] at hargQ; rw [hχP] at hargP
      push_cast
      dsimp only [ψ]
      linear_combination -(hm1 - hm2) - (hargQ - hargP)
    -- Bound the LHS strictly inside (-2π, 2π)
    have hPθ : 0 < angle2 (P i) (P j) (P k) ∧ angle2 (P i) (P j) (P k) < Real.pi :=
      hP.inOpenCube ⟨i, j, k, hjk, hij, hik⟩
    have hQθ : 0 < angle2 (Q i) (Q j) (Q k) ∧ angle2 (Q i) (Q j) (Q k) < Real.pi :=
      hQ.inOpenCube ⟨i, j, k, hjk, hij, hik⟩
    have hψj := (abs_arg_lt_pi_div_four_of_norm_sub_one (hnear i j hij)).2
    have hψk := (abs_arg_lt_pi_div_four_of_norm_sub_one (hnear i k hik)).2
    have hdiff_lt : |(chirotopeOf P i j k : ℝ) * (angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k)) -
        (ψ i k - ψ i j)| < 2 * Real.pi := by
      have h1 : |angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k)| < Real.pi := by
        rw [abs_lt]; constructor <;> linarith [hPθ.1, hPθ.2, hQθ.1, hQθ.2]
      have h2 : |(chirotopeOf P i j k : ℝ)| = 1 := by
        rcases signR_ne_zero hPdet with h | h <;> (change |(signR _ : ℝ)| = 1; rw [h]; norm_num)
      have h3 : |(chirotopeOf P i j k : ℝ) * (angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k))| < Real.pi := by
        rw [abs_mul, h2, one_mul]; exact h1
      have h4 : |ψ i k - ψ i j| < Real.pi / 2 := by
        have := abs_sub (ψ i k) (ψ i j)
        linarith
      calc |(chirotopeOf P i j k : ℝ) * (angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k)) - (ψ i k - ψ i j)|
          ≤ |(chirotopeOf P i j k : ℝ) * (angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k))| + |ψ i k - ψ i j| :=
            abs_sub _ _
        _ < Real.pi + Real.pi / 2 := by linarith
        _ < 2 * Real.pi := by linarith [Real.pi_pos]
    rw [hmod] at hdiff_lt
    have hm_eq : m2 - m1 = 0 := by
      have habs := abs_lt.mp hdiff_lt
      have hgt : (-1 : ℝ) < ((m2 - m1 : ℤ) : ℝ) := by nlinarith [Real.pi_pos]
      have hlt : ((m2 - m1 : ℤ) : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h1 : (-1 : ℤ) < m2 - m1 := by exact_mod_cast hgt
      have h2 : m2 - m1 < (1 : ℤ) := by exact_mod_cast hlt
      omega
    rw [hm_eq, Int.cast_zero, zero_mul] at hmod
    have hmul : (chirotopeOf P i j k : ℝ) * (angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k)) =
        ψ i k - ψ i j := by linarith
    rcases signR_ne_zero hPdet with hs | hs <;>
      (change (signR _ : ℝ) * _ = _ at hmul; change _ = (signR _ : ℝ) * _;
       rw [hs] at hmul ⊢; push_cast at hmul ⊢; linarith)
  -- Now evaluate the RHS sum at slot ⟨i, j, k, ...⟩: only edges {i, j} and {i, k} contribute!
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change angle2 (Q i) (Q j) (Q k) - angle2 (P i) (P j) (P k) =
    ∑ e ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      ψ e.1 e.2 * edgeRotVec (chirotopeOf P) e.1 e.2 ⟨i, j, k, hjk, hij, hik⟩
  let e_ij : Fin N × Fin N := if i < j then (i, j) else (j, i)
  let e_ik : Fin N × Fin N := if i < k then (i, k) else (k, i)
  have he_ij_mem : e_ij ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_ij]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hij.symm
  have he_ik_mem : e_ik ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_ik]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hik.symm
  have he_ne : e_ij ≠ e_ik := by
    intro h
    dsimp only [e_ij, e_ik] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hsum_pair :
      ∑ e ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
        ψ e.1 e.2 * edgeRotVec (chirotopeOf P) e.1 e.2 ⟨i, j, k, hjk, hij, hik⟩ =
      ψ e_ij.1 e_ij.2 * edgeRotVec (chirotopeOf P) e_ij.1 e_ij.2 ⟨i, j, k, hjk, hij, hik⟩ +
      ψ e_ik.1 e_ik.2 * edgeRotVec (chirotopeOf P) e_ik.1 e_ik.2 ⟨i, j, k, hjk, hij, hik⟩ := by
    let f : Fin N × Fin N → ℝ := fun e =>
      ψ e.1 e.2 * edgeRotVec (chirotopeOf P) e.1 e.2 ⟨i, j, k, hjk, hij, hik⟩
    change ∑ e ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), f e = f e_ij + f e_ik
    rw [← Finset.sum_pair he_ne]
    symm
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro e he hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hzero : edgeRotVec (chirotopeOf P) e.1 e.2 ⟨i, j, k, hjk, hij, hik⟩ = 0 := by
        unfold edgeRotVec
        have hne_e : e.1 ≠ e.2 := ne_of_lt he
        simp only [hne_e, ↓reduceIte]
        have h1 : ¬ (i = e.1 ∧ j = e.2) := by
          rintro ⟨rfl, rfl⟩; exact hnot.1 (by simp [e_ij, he])
        have h2 : ¬ (i = e.1 ∧ k = e.2) := by
          rintro ⟨rfl, rfl⟩; exact hnot.2 (by simp [e_ik, he])
        have h3 : ¬ (i = e.2 ∧ j = e.1) := by
          rintro ⟨rfl, rfl⟩; exact hnot.1 (by simp [e_ij, not_lt_of_gt he])
        have h4 : ¬ (i = e.2 ∧ k = e.1) := by
          rintro ⟨rfl, rfl⟩; exact hnot.2 (by simp [e_ik, not_lt_of_gt he])
        simp [h1, h2, h3, h4]
      dsimp only [f]
      rw [hzero, mul_zero]
  rw [hsum_pair, hψ_diff]
  have hv_ij : ψ e_ij.1 e_ij.2 * edgeRotVec (chirotopeOf P) e_ij.1 e_ij.2 ⟨i, j, k, hjk, hij, hik⟩ =
      -(chirotopeOf P i j k : ℝ) * ψ i j := by
    dsimp only [e_ij]
    split_ifs with hlt
    · unfold edgeRotVec
      simp only [hij, true_and, ↓reduceIte]
      rw [chirotopeOf_swap23]; push_cast; ring
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
      rw [hψ_sym j i]
      unfold edgeRotVec
      simp only [hij.symm, hij, false_and, true_and, ↓reduceIte]
      rw [chirotopeOf_swap23]; push_cast; ring
  have hv_ik : ψ e_ik.1 e_ik.2 * edgeRotVec (chirotopeOf P) e_ik.1 e_ik.2 ⟨i, j, k, hjk, hij, hik⟩ =
      (chirotopeOf P i j k : ℝ) * ψ i k := by
    dsimp only [e_ik]
    split_ifs with hlt
    · unfold edgeRotVec
      have hjne : j ≠ k := ne_of_lt hjk
      simp only [hik, hjne, and_false, true_and, ↓reduceIte]
      ring
    · have hgt : k < i := lt_of_le_of_ne (not_lt.mp hlt) hik.symm
      rw [hψ_sym k i]
      unfold edgeRotVec
      have hjne : j ≠ k := ne_of_lt hjk
      simp only [hik.symm, hik, hjne, false_and, and_false, true_and, ↓reduceIte]
      ring
  rw [hv_ij, hv_ik]; ring

/-- **Chamber radius (Proposition 5, Step 1):** around a non-degenerate configuration `P` there is
a radius `δ > 0` such that every tuple within `δ` of `P` pointwise is a configuration with the
chirotope of `P`, and every edge ratio to `P` lies within `1/4` of `1`. -/
theorem exists_chamber_radius {N : ℕ} {P : Fin N → Pt2} (hPcfg : IsConfig P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ Q : Fin N → Pt2, (∀ i : Fin N, dist2 (Q i) (P i) < δ) →
        IsConfig Q ∧ chirotopeOf Q = chirotopeOf P ∧
        (∀ x y : Fin N, x ≠ y →
          ‖(toC (Q y) - toC (Q x)) / (toC (P y) - toC (P x)) - 1‖ < 1 / 4) := by
  by_cases hex : ∃ a b : Fin N, a ≠ b
  swap
  · have hall : ∀ a b : Fin N, a = b := fun a b => by
      by_contra h; exact hex ⟨a, b, h⟩
    refine ⟨1, one_pos, fun Q _ => ⟨⟨fun x y _ => hall x y, fun i j _ hij => absurd (hall i j) hij⟩,
      ?_, fun x y hxy => absurd (hall x y) hxy⟩⟩
    funext i j k
    rw [hall j i]; simp [chirotopeOf, orientDet_self12]
  obtain ⟨a, b, hab⟩ := hex
  -- Positive lower bound on pairwise distances
  have hmin_d : ∃ md : ℝ, 0 < md ∧ ∀ x y : Fin N, x ≠ y → md ≤ dist2 (P x) (P y) := by
    let S := Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)
    have hSne : S.Nonempty := ⟨(a, b), by simp [S, hab]⟩
    refine ⟨S.inf' hSne (fun p => dist2 (P p.1) (P p.2)), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact dist2_pos_of_ne (fun h => hp (hPcfg.1 h))
    · intro x y hxy
      exact Finset.inf'_le (fun p : Fin N × Fin N => dist2 (P p.1) (P p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)
  rcases hmin_d with ⟨md, hmd, hmd_le⟩
  -- Positive lower bound on |orientDet| over distinct triples, and upper bound on |P_i - P_j|
  have hmax_d : ∃ MD : ℝ, 0 < MD ∧ ∀ x y : Fin N, dist2 (P x) (P y) ≤ MD := by
    let S := (Finset.univ : Finset (Fin N × Fin N))
    have hSne : S.Nonempty := ⟨(a, b), Finset.mem_univ _⟩
    refine ⟨S.sup' hSne (fun p => dist2 (P p.1) (P p.2)) + 1, ?_, ?_⟩
    · have h0 : 0 ≤ S.sup' hSne (fun p => dist2 (P p.1) (P p.2)) :=
        le_trans (dist2_nonneg _ _) (Finset.le_sup' (fun p : Fin N × Fin N => dist2 (P p.1) (P p.2)) (Finset.mem_univ (a, b)))
      linarith
    · intro x y
      have hle := Finset.le_sup' (fun p : Fin N × Fin N => dist2 (P p.1) (P p.2)) (Finset.mem_univ (x, y))
      linarith
  rcases hmax_d with ⟨MD, hMD, hMD_ge⟩
  have hmin_det : ∃ mdet : ℝ, 0 < mdet ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → mdet ≤ |orientDet (P i) (P j) (P k)| := by
    let T := Finset.univ.filter (fun t : Fin N × Fin N × Fin N =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    by_cases hTne : T.Nonempty
    · refine ⟨T.inf' hTne (fun t => |orientDet (P t.1) (P t.2.1) (P t.2.2)|), ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]; intro t ht
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact abs_pos.mpr (hPcfg.2 t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2)
      · intro i j k hij hik hjk
        exact Finset.inf'_le (fun t : Fin N × Fin N × Fin N => |orientDet (P t.1) (P t.2.1) (P t.2.2)|)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, k), hij, hik, hjk⟩)
    · refine ⟨1, one_pos, fun i j k hij hik hjk => ?_⟩
      exfalso; exact hTne ⟨(i, j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, k), hij, hik, hjk⟩⟩
  rcases hmin_det with ⟨mdet, hmdet, hmdet_le⟩
  -- Pick δ = min (md / 16) (mdet / (16 * (MD + 1)))
  set δ := min (md / 16) (mdet / (16 * (MD + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun Q hQ => ?_⟩
  have hδ1 : δ ≤ md / 16 := min_le_left _ _
  have hδ2 : δ ≤ mdet / (16 * (MD + 1)) := min_le_right _ _
  -- First show hnear
  have hnear : ∀ x y : Fin N, x ≠ y →
      ‖(toC (Q y) - toC (Q x)) / (toC (P y) - toC (P x)) - 1‖ < 1 / 4 := by
    intro x y hxy
    have hne : toC (P y) - toC (P x) ≠ 0 := toC_sub_ne_zero (fun h => hxy (hPcfg.1 h))
    have heq : (toC (Q y) - toC (Q x)) / (toC (P y) - toC (P x)) - 1 =
        ((toC (Q y) - toC (P y)) - (toC (Q x) - toC (P x))) / (toC (P y) - toC (P x)) := by
      field_simp; ring
    rw [heq, norm_div, norm_toC_sub]
    have hnum : ‖(toC (Q y) - toC (P y)) - (toC (Q x) - toC (P x))‖ < 2 * δ := by
      have h1 : ‖toC (Q y) - toC (P y)‖ < δ := by rw [norm_toC_sub, dist2_symm]; exact hQ y
      have h2 : ‖toC (Q x) - toC (P x)‖ < δ := by rw [norm_toC_sub, dist2_symm]; exact hQ x
      have htri := norm_sub_le (toC (Q y) - toC (P y)) (toC (Q x) - toC (P x))
      linarith
    have hden : 0 < dist2 (P x) (P y) := dist2_pos_of_ne (fun h => hxy (hPcfg.1 h))
    have hmdxy := hmd_le x y hxy
    rw [div_lt_iff₀ hden]
    linarith
  -- Next show |orientDet Q - orientDet P| < mdet for distinct i, j, k
  have hdet_near : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      |orientDet (Q i) (Q j) (Q k) - orientDet (P i) (P j) (P k)| < |orientDet (P i) (P j) (P k)| := by
    intro i j k hij hik hjk
    have hcoord : ∀ x : Fin N, |(Q x).1 - (P x).1| ≤ δ ∧ |(Q x).2 - (P x).2| ≤ δ := by
      intro x
      have hd := le_of_lt (hQ x)
      have hsq : ((Q x).1 - (P x).1) ^ 2 + ((Q x).2 - (P x).2) ^ 2 ≤ δ ^ 2 := by
        have := dist2_sq (Q x) (P x)
        have h1 : ((P x).1 - (Q x).1) ^ 2 + ((P x).2 - (Q x).2) ^ 2 =
            ((Q x).1 - (P x).1) ^ 2 + ((Q x).2 - (P x).2) ^ 2 := by ring
        rw [h1] at this; rw [← this]; nlinarith [dist2_nonneg (Q x) (P x)]
      constructor
      · have : ((Q x).1 - (P x).1) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg ((Q x).2 - (P x).2)]
        rw [← sq_abs] at this; nlinarith [abs_nonneg ((Q x).1 - (P x).1)]
      · have : ((Q x).2 - (P x).2) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg ((Q x).1 - (P x).1)]
        rw [← sq_abs] at this; nlinarith [abs_nonneg ((Q x).2 - (P x).2)]
    have hPcoord : ∀ x y : Fin N, |(P y).1 - (P x).1| ≤ MD ∧ |(P y).2 - (P x).2| ≤ MD := by
      intro x y
      have hd := hMD_ge x y
      have hsq : ((P y).1 - (P x).1) ^ 2 + ((P y).2 - (P x).2) ^ 2 ≤ MD ^ 2 := by
        rw [← dist2_sq]; nlinarith [dist2_nonneg (P x) (P y)]
      constructor
      · have : ((P y).1 - (P x).1) ^ 2 ≤ MD ^ 2 := by nlinarith [sq_nonneg ((P y).2 - (P x).2)]
        rw [← sq_abs] at this; nlinarith [abs_nonneg ((P y).1 - (P x).1)]
      · have : ((P y).2 - (P x).2) ^ 2 ≤ MD ^ 2 := by nlinarith [sq_nonneg ((P y).1 - (P x).1)]
        rw [← sq_abs] at this; nlinarith [abs_nonneg ((P y).2 - (P x).2)]
    set ux := (P j).1 - (P i).1; set uy := (P j).2 - (P i).2
    set vx := (P k).1 - (P i).1; set vy := (P k).2 - (P i).2
    set dux := ((Q j).1 - (P j).1) - ((Q i).1 - (P i).1)
    set duy := ((Q j).2 - (P j).2) - ((Q i).2 - (P i).2)
    set dvx := ((Q k).1 - (P k).1) - ((Q i).1 - (P i).1)
    set dvy := ((Q k).2 - (P k).2) - ((Q i).2 - (P i).2)
    have hdux : |dux| ≤ 2 * δ := by
      calc |dux| ≤ |(Q j).1 - (P j).1| + |(Q i).1 - (P i).1| := abs_sub _ _
        _ ≤ 2 * δ := by linarith [(hcoord j).1, (hcoord i).1]
    have hduy : |duy| ≤ 2 * δ := by
      calc |duy| ≤ |(Q j).2 - (P j).2| + |(Q i).2 - (P i).2| := abs_sub _ _
        _ ≤ 2 * δ := by linarith [(hcoord j).2, (hcoord i).2]
    have hdvx : |dvx| ≤ 2 * δ := by
      calc |dvx| ≤ |(Q k).1 - (P k).1| + |(Q i).1 - (P i).1| := abs_sub _ _
        _ ≤ 2 * δ := by linarith [(hcoord k).1, (hcoord i).1]
    have hdvy : |dvy| ≤ 2 * δ := by
      calc |dvy| ≤ |(Q k).2 - (P k).2| + |(Q i).2 - (P i).2| := abs_sub _ _
        _ ≤ 2 * δ := by linarith [(hcoord k).2, (hcoord i).2]
    have hdiff_eq : orientDet (Q i) (Q j) (Q k) - orientDet (P i) (P j) (P k) =
        ux * dvy + dux * vy + dux * dvy - (uy * dvx + duy * vx + duy * dvx) := by
      unfold orientDet; dsimp only [ux, uy, vx, vy, dux, duy, dvx, dvy]; ring
    have hδ_le_MD : δ ≤ MD := by
      have h1 := hmd_le a b hab
      have h2 := hMD_ge a b
      linarith
    have hbound : |orientDet (Q i) (Q j) (Q k) - orientDet (P i) (P j) (P k)| ≤
        8 * MD * δ + 8 * δ ^ 2 := by
      rw [hdiff_eq]
      have h1 : |ux * dvy| ≤ MD * (2 * δ) := by
        rw [abs_mul]; exact mul_le_mul (hPcoord i j).1 hdvy (abs_nonneg _) (le_of_lt hMD)
      have h2 : |dux * vy| ≤ (2 * δ) * MD := by
        rw [abs_mul]; exact mul_le_mul hdux (hPcoord i k).2 (abs_nonneg _) (by linarith)
      have h3 : |dux * dvy| ≤ (2 * δ) * (2 * δ) := by
        rw [abs_mul]; exact mul_le_mul hdux hdvy (abs_nonneg _) (by linarith)
      have h4 : |uy * dvx| ≤ MD * (2 * δ) := by
        rw [abs_mul]; exact mul_le_mul (hPcoord i j).2 hdvx (abs_nonneg _) (le_of_lt hMD)
      have h5 : |duy * vx| ≤ (2 * δ) * MD := by
        rw [abs_mul]; exact mul_le_mul hduy (hPcoord i k).1 (abs_nonneg _) (by linarith)
      have h6 : |duy * dvx| ≤ (2 * δ) * (2 * δ) := by
        rw [abs_mul]; exact mul_le_mul hduy hdvx (abs_nonneg _) (by linarith)
      have htri := abs_sub (ux * dvy + dux * vy + dux * dvy) (uy * dvx + duy * vx + duy * dvx)
      have ha1 := abs_add_le (ux * dvy + dux * vy) (dux * dvy)
      have ha2 := abs_add_le (ux * dvy) (dux * vy)
      have hb1 := abs_add_le (uy * dvx + duy * vx) (duy * dvx)
      have hb2 := abs_add_le (uy * dvx) (duy * vx)
      linarith
    have h16 : 8 * MD * δ + 8 * δ ^ 2 < mdet := by
      have hle : δ * (16 * (MD + 1)) ≤ mdet := by
        have hpos : 0 < 16 * (MD + 1) := by positivity
        exact (le_div_iff₀ hpos).mp hδ2
      have h8 : 8 * δ ^ 2 ≤ 8 * MD * δ := by nlinarith
      nlinarith
    exact lt_of_le_of_lt hbound (lt_of_lt_of_le h16 (hmdet_le i j k hij hik hjk))
  -- Deduce IsConfig Q and chirotopeOf Q = chirotopeOf P
  have hQinj : Function.Injective Q := by
    intro x y hxy
    by_contra hne
    have h1 := hnear x y hne
    rw [hxy, sub_self, zero_div, zero_sub, norm_neg, norm_one] at h1
    linarith
  have hQdet : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      orientDet (Q i) (Q j) (Q k) ≠ 0 ∧ signR (orientDet (Q i) (Q j) (Q k)) = signR (orientDet (P i) (P j) (P k)) := by
    intro i j k hij hik hjk
    have hdn := hdet_near i j k hij hik hjk
    rcases lt_or_gt_of_ne (hPcfg.2 i j k hij hik hjk) with hneg | hpos
    · rw [abs_of_neg hneg] at hdn
      have hQn : orientDet (Q i) (Q j) (Q k) < 0 := by linarith [(abs_lt.mp hdn).2]
      exact ⟨ne_of_lt hQn, by rw [signR_eq_neg_one_iff.mpr hQn, signR_eq_neg_one_iff.mpr hneg]⟩
    · rw [abs_of_pos hpos] at hdn
      have hQp : 0 < orientDet (Q i) (Q j) (Q k) := by linarith [(abs_lt.mp hdn).1]
      exact ⟨ne_of_gt hQp, by rw [signR_eq_one_iff.mpr hQp, signR_eq_one_iff.mpr hpos]⟩
  refine ⟨⟨hQinj, fun i j k hij hik hjk => (hQdet i j k hij hik hjk).1⟩, ?_, hnear⟩
  funext i j k
  by_cases hij : i = j
  · subst hij; simp [chirotopeOf, orientDet_self12]
  · by_cases hik : i = k
    · subst hik; simp [chirotopeOf, orientDet_self13]
    · by_cases hjk : j = k
      · subst hjk; simp [chirotopeOf, orientDet_self23]
      · exact (hQdet i j k hij hik hjk).2

/-- **Four-corner edge identity (Proposition 5, Step 3):** For distinct points `P`, labels `a < b`
and any radius `r > 0`, there are three tuples within `r` of `P` (move `p_a` perpendicularly to the
edge, move `p_b` along it, make both moves) whose alternating combination of edge arguments relative
to `P` vanishes on every edge except `{a, b}`, where it is a nonzero number `c`. -/
theorem exists_four_corner_edge_args {N : ℕ} {P : Fin N → Pt2} (hP : Function.Injective P)
    {a b : Fin N} (hlt : a < b) {r : ℝ} (hr : 0 < r) :
    ∃ (Q11 Q10 Q01 : Fin N → Pt2) (c : ℝ), c ≠ 0 ∧
      (∀ i, dist2 (Q11 i) (P i) < r) ∧ (∀ i, dist2 (Q10 i) (P i) < r) ∧
      (∀ i, dist2 (Q01 i) (P i) < r) ∧
      ∀ x y : Fin N, x < y →
        Complex.arg ((toC (Q11 y) - toC (Q11 x)) / (toC (P y) - toC (P x))) -
        Complex.arg ((toC (Q10 y) - toC (Q10 x)) / (toC (P y) - toC (P x))) -
        (Complex.arg ((toC (Q01 y) - toC (Q01 x)) / (toC (P y) - toC (P x))) -
         Complex.arg ((toC (P y) - toC (P x)) / (toC (P y) - toC (P x)))) =
          if (x, y) = (a, b) then c else 0 := by
  have hab : a ≠ b := ne_of_lt hlt
  -- Define four corners Q00, Q10, Q01, Q11 using d = P b - P a and d⊥ = (-d.2, d.1)
  set dx := (P b).1 - (P a).1
  set dy := (P b).2 - (P a).2
  set L := dist2 (P a) (P b)
  have hL : 0 < L := dist2_pos_of_ne (fun h => hab (hP h))
  set s := min (r / (2 * L)) (1 / 2)
  have hs_pos : 0 < s := lt_min (by positivity) (by norm_num)
  have hsL : s * L < r := by
    have h1 : s ≤ r / (2 * L) := min_le_left _ _
    have h2 : s * L ≤ r / 2 := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hL)
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hL)] at this
    linarith
  let Q10 : Fin N → Pt2 := fun i => if i = a then ((P a).1 + s * dy, (P a).2 - s * dx) else P i
  let Q01 : Fin N → Pt2 := fun i => if i = b then ((P b).1 + s * dx, (P b).2 + s * dy) else P i
  let Q11 : Fin N → Pt2 := fun i =>
    if i = a then ((P a).1 + s * dy, (P a).2 - s * dx)
    else if i = b then ((P b).1 + s * dx, (P b).2 + s * dy)
    else P i
  have hQ10_in : ∀ i, dist2 (Q10 i) (P i) < r := by
    intro i; dsimp only [Q10]; split_ifs with hi
    · rw [hi]; unfold dist2
      have hsq : ((P a).1 - ((P a).1 + s * dy)) ^ 2 + ((P a).2 - ((P a).2 - s * dx)) ^ 2 = (s * L) ^ 2 := by
        rw [mul_pow, show L ^ 2 = dx ^ 2 + dy ^ 2 from dist2_sq (P a) (P b)]; ring
      rw [hsq, Real.sqrt_sq (le_of_lt (mul_pos hs_pos hL))]; exact hsL
    · rw [dist2_self]; exact hr
  have hQ01_in : ∀ i, dist2 (Q01 i) (P i) < r := by
    intro i; dsimp only [Q01]; split_ifs with hi
    · rw [hi]; unfold dist2
      have hsq : ((P b).1 - ((P b).1 + s * dx)) ^ 2 + ((P b).2 - ((P b).2 + s * dy)) ^ 2 = (s * L) ^ 2 := by
        rw [mul_pow, show L ^ 2 = dx ^ 2 + dy ^ 2 from dist2_sq (P a) (P b)]; ring
      rw [hsq, Real.sqrt_sq (le_of_lt (mul_pos hs_pos hL))]; exact hsL
    · rw [dist2_self]; exact hr
  have hQ11_in : ∀ i, dist2 (Q11 i) (P i) < r := by
    intro i; dsimp only [Q11]; split_ifs with hi1 hi2
    · rw [hi1]; unfold dist2
      have hsq : ((P a).1 - ((P a).1 + s * dy)) ^ 2 + ((P a).2 - ((P a).2 - s * dx)) ^ 2 = (s * L) ^ 2 := by
        rw [mul_pow, show L ^ 2 = dx ^ 2 + dy ^ 2 from dist2_sq (P a) (P b)]; ring
      rw [hsq, Real.sqrt_sq (le_of_lt (mul_pos hs_pos hL))]; exact hsL
    · rw [hi2]; unfold dist2
      have hsq : ((P b).1 - ((P b).1 + s * dx)) ^ 2 + ((P b).2 - ((P b).2 + s * dy)) ^ 2 = (s * L) ^ 2 := by
        rw [mul_pow, show L ^ 2 = dx ^ 2 + dy ^ 2 from dist2_sq (P a) (P b)]; ring
      rw [hsq, Real.sqrt_sq (le_of_lt (mul_pos hs_pos hL))]; exact hsL
    · rw [dist2_self]; exact hr
  let ψOf : (Fin N → Pt2) → Fin N → Fin N → ℝ :=
    fun Q x y => Complex.arg ((toC (Q y) - toC (Q x)) / (toC (P y) - toC (P x)))
  have hd_ne : toC (P b) - toC (P a) ≠ 0 := toC_sub_ne_zero (fun h => hab (hP h))
  have hψ00 : ψOf P a b = 0 := by
    dsimp only [ψOf]; rw [div_self hd_ne]; exact Complex.arg_one
  have hψ01 : ψOf Q01 a b = 0 := by
    dsimp only [ψOf, Q01]
    simp only [↓reduceIte, hab]
    have hnum : toC ((P b).1 + s * dx, (P b).2 + s * dy) - toC (P a) =
        ((1 + s : ℝ) : ℂ) * (toC (P b) - toC (P a)) := by
      apply Complex.ext <;> simp [toC, dx, dy] <;> ring
    rw [hnum, mul_div_cancel_right₀ _ hd_ne]
    exact Complex.arg_ofReal_of_nonneg (by linarith)
  have hψ10 : ψOf Q10 a b = Real.arctan s := by
    dsimp only [ψOf, Q10]
    simp only [↓reduceIte, hab.symm]
    have hnum : toC (P b) - toC ((P a).1 + s * dy, (P a).2 - s * dx) =
        (⟨1, s⟩ : ℂ) * (toC (P b) - toC (P a)) := by
      apply Complex.ext <;> simp [toC, dx, dy] <;> ring
    rw [hnum, mul_div_cancel_right₀ _ hd_ne, arg_of_pos_re one_pos, div_one]
  have hψ11 : ψOf Q11 a b = Real.arctan (s / (1 + s)) := by
    dsimp only [ψOf, Q11]
    simp only [↓reduceIte, hab, hab.symm]
    have hnum : toC ((P b).1 + s * dx, (P b).2 + s * dy) -
        toC ((P a).1 + s * dy, (P a).2 - s * dx) =
        (⟨1 + s, s⟩ : ℂ) * (toC (P b) - toC (P a)) := by
      apply Complex.ext <;> simp [toC, dx, dy] <;> ring
    rw [hnum, mul_div_cancel_right₀ _ hd_ne, arg_of_pos_re (by linarith)]
  refine ⟨Q11, Q10, Q01, Real.arctan (s / (1 + s)) - Real.arctan s, ?_, hQ11_in, hQ10_in, hQ01_in,
    fun x y hxy => ?_⟩
  · have hlt_s : s / (1 + s) < s := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hlt_atan : Real.arctan (s / (1 + s)) < Real.arctan s := Real.arctan_strictMono hlt_s
    linarith
  change ψOf Q11 x y - ψOf Q10 x y - (ψOf Q01 x y - ψOf P x y) = _
  by_cases hne : (x, y) = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    rw [if_pos rfl, hψ11, hψ10, hψ01, hψ00]; ring
  · rw [if_neg hne]
    by_cases ha_in : x = a ∨ y = a
    · -- Then b ∉ {x, y} (since e ≠ (a, b) and x < y and a < b)
      have hb1 : x ≠ b := by
        intro h; rcases ha_in with h' | h'
        · exact hab (h'.symm.trans h)
        · have : b < a := by rw [← h, ← h']; exact hxy
          exact not_lt_of_gt hlt this
      have hb2 : y ≠ b := by
        intro h; rcases ha_in with h' | h'
        · exact hne (Prod.ext h' h)
        · exact hab (h'.symm.trans h)
      have h1 : Q11 x = Q10 x := by simp [Q11, Q10, hb1]
      have h2 : Q11 y = Q10 y := by simp [Q11, Q10, hb2]
      have h3 : Q01 x = P x := by simp [Q01, hb1]
      have h4 : Q01 y = P y := by simp [Q01, hb2]
      simp [ψOf, h1, h2, h3, h4]
    · push_neg at ha_in
      have h1 : Q11 x = Q01 x := by simp [Q11, Q01, ha_in.1]
      have h2 : Q11 y = Q01 y := by simp [Q11, Q01, ha_in.2]
      have h3 : Q10 x = P x := by simp [Q10, ha_in.1]
      have h4 : Q10 y = P y := by simp [Q10, ha_in.2]
      simp [ψOf, h1, h2, h3, h4]

/-- **Local span of the edge arguments (Proposition 5):** Let `P` have distinct points and let `U`
contain every tuple within some `r > 0` of `P`. Then the vectors of edge arguments
`(arg ((q_y - q_x) / (p_y - p_x)))_{x < y}`, for `Q ∈ U`, affinely span all of `ℝ^𝓔`, where `𝓔`
is the set of the `N(N-1)/2` edges. -/
theorem affineSpan_edge_args_eq_top {N : ℕ} {P : Fin N → Pt2} (hP : Function.Injective P)
    {U : Set (Fin N → Pt2)} {r : ℝ} (hr : 0 < r)
    (hU : ∀ Q : Fin N → Pt2, (∀ i, dist2 (Q i) (P i) < r) → Q ∈ U) :
    affineSpan ℝ ((fun (Q : Fin N → Pt2) (e : {e : Fin N × Fin N // e.1 < e.2}) =>
      Complex.arg ((toC (Q e.1.2) - toC (Q e.1.1)) / (toC (P e.1.2) - toC (P e.1.1)))) '' U) =
      ⊤ := by
  have hPU : P ∈ U := hU P (fun i => by rw [dist2_self]; exact hr)
  set Ψ : (Fin N → Pt2) → {e : Fin N × Fin N // e.1 < e.2} → ℝ := fun Q e =>
    Complex.arg ((toC (Q e.1.2) - toC (Q e.1.1)) / (toC (P e.1.2) - toC (P e.1.1))) with hΨ
  have hne : (Ψ '' U).Nonempty := ⟨Ψ P, P, hPU, rfl⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne, eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun e _ => ?_
  obtain ⟨Q11, Q10, Q01, c, hc, h11, h10, h01, hcorner⟩ := exists_four_corner_edge_args hP e.2 hr
  have hmem : (Ψ Q11 - Ψ Q10) - (Ψ Q01 - Ψ P) ∈ vectorSpan ℝ (Ψ '' U) :=
    Submodule.sub_mem _
      (vsub_mem_vectorSpan ℝ ⟨Q11, hU _ h11, rfl⟩ ⟨Q10, hU _ h10, rfl⟩)
      (vsub_mem_vectorSpan ℝ ⟨Q01, hU _ h01, rfl⟩ ⟨P, hPU, rfl⟩)
  have heq : Pi.single e (v e) = (v e * c⁻¹) • ((Ψ Q11 - Ψ Q10) - (Ψ Q01 - Ψ P)) := by
    funext f
    have hf := hcorner f.1.1 f.1.2 f.2
    have hval : ((Ψ Q11 - Ψ Q10) - (Ψ Q01 - Ψ P)) f = if f = e then c else 0 := by
      refine Eq.trans hf ?_
      by_cases hfe : f = e
      · subst hfe; simp
      · rw [if_neg hfe, if_neg (fun h => hfe (Subtype.ext h))]
    rw [Pi.smul_apply, hval, smul_eq_mul]
    by_cases hfe : f = e
    · subst hfe
      rw [if_pos rfl, Pi.single_eq_same, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    · rw [if_neg hfe, mul_zero, Pi.single_eq_of_ne hfe]
  rw [heq]
  exact Submodule.smul_mem _ _ hmem

/-- **Local affine hull of the angle vectors (Proposition 5):** Let `P` be a configuration with
chirotope `χ`. Let `U` contain every tuple within some `r > 0` of `P`, and let every `Q ∈ U` be a
configuration with chirotope `χ` and all edge ratios to `P` within `1/4` of `1`
(by `exists_chamber_radius` every sufficiently small neighbourhood of `P` qualifies). Then the
affine hull of `θ(U)` is `θ(P)` plus the span of the edge-rotation vectors `δ^{ab}(χ)`, `a < b`. -/
theorem affineSpan_angleVec_image_eq {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P)
    {U : Set (Fin N → Pt2)} {r : ℝ} (hr : 0 < r)
    (hU : ∀ Q : Fin N → Pt2, (∀ i, dist2 (Q i) (P i) < r) → Q ∈ U)
    (hUP : ∀ Q ∈ U, IsConfig Q ∧ chirotopeOf Q = chirotopeOf P ∧
      ∀ x y : Fin N, x ≠ y →
        ‖(toC (Q y) - toC (Q x)) / (toC (P y) - toC (P x)) - 1‖ < 1 / 4) :
    affineSpan ℝ (angleVec '' U) =
      AffineSubspace.mk' (angleVec P)
        (Submodule.span ℝ (Set.range fun e : {e : Fin N × Fin N // e.1 < e.2} =>
          edgeRotVec (chirotopeOf P) e.1.1 e.1.2)) := by
  set rot : {e : Fin N × Fin N // e.1 < e.2} → AngleVec N :=
    fun e => edgeRotVec (chirotopeOf P) e.1.1 e.1.2 with hrot
  set Ψ : (Fin N → Pt2) → {e : Fin N × Fin N // e.1 < e.2} → ℝ := fun Q e =>
    Complex.arg ((toC (Q e.1.2) - toC (Q e.1.1)) / (toC (P e.1.2) - toC (P e.1.1))) with hΨ
  let f : ({e : Fin N × Fin N // e.1 < e.2} → ℝ) →ᵃ[ℝ] AngleVec N :=
    (Fintype.linearCombination ℝ rot).toAffineMap + AffineMap.const ℝ _ (angleVec P)
  have hf : ∀ w, f w = (∑ e, w e • rot e) + angleVec P := fun w => rfl
  have himage : angleVec '' U = f '' (Ψ '' U) := by
    rw [Set.image_image]
    refine Set.image_congr fun Q hQ => ?_
    obtain ⟨hQc, hQχ, hQn⟩ := hUP Q hQ
    have hlift := local_angle_lift hP hQc hQχ hQn
    dsimp only at hlift
    rw [hf, ← sub_eq_iff_eq_add, hlift]
    exact Finset.sum_subtype _ (fun e => by simp) _
  rw [himage, ← AffineSubspace.map_span, affineSpan_edge_args_eq_top hP.1 hr hU]
  ext θ
  rw [AffineSubspace.mem_mk', vsub_eq_sub, ← Fintype.range_linearCombination, LinearMap.mem_range]
  constructor
  · rintro ⟨w, _, rfl⟩
    exact ⟨w, by rw [hf, add_sub_cancel_right, Fintype.linearCombination_apply]⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, AffineSubspace.mem_top ℝ _ w, ?_⟩
    rw [Fintype.linearCombination_apply] at hw
    rw [hf, hw, sub_add_cancel]

/-- **Proposition 5:** Every edge-rotation vector `δ^{ab}(χ_P)` lies in `T(E)` (the local affine
hull at `P` already contains `θ(P) + δ^{ab}(χ_P)`). -/
theorem edgeRotVec_mem_classTransSpace {N : ℕ} {E : Set (Fin N → Pt2)} (hE : IsEquivClass E)
    {P : Fin N → Pt2} (hP : P ∈ E) {a b : Fin N} (hab : a ≠ b) :
    edgeRotVec (chirotopeOf P) a b ∈ classTransSpace E := by
  rcases hE with ⟨P0, hP0, rfl⟩
  have hPcfg : IsConfig P := hP.1
  -- Without loss of generality assume a < b (since edgeRotVec χ b a = edgeRotVec χ a b)
  have hsym_rot : edgeRotVec (chirotopeOf P) a b = edgeRotVec (chirotopeOf P) b a := by
    funext s; unfold edgeRotVec
    simp only [hab, hab.symm, ↓reduceIte]
    have h12 := ne_of_lt s.hp1_lt_p2
    split_ifs <;> first | rfl | (exfalso; grind)
  wlog hlt : a < b generalizing a b
  · rw [hsym_rot]
    exact this hab.symm hsym_rot.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  obtain ⟨δ, hδ, hball⟩ := exists_chamber_radius hPcfg
  let U : Set (Fin N → Pt2) := {Q | ∀ i, dist2 (Q i) (P i) < δ}
  have hUE : U ⊆ equivClassOf P0 := fun Q hQ =>
    ⟨(hball Q hQ).1, sameRadialSystem_trans hP.2
      (sameRadialSystem_of_chirotope_eq hPcfg (hball Q hQ).1 (hball Q hQ).2.1.symm)⟩
  have hspan := affineSpan_angleVec_image_eq hPcfg (U := U) hδ (fun Q hQ => hQ) hball
  have hmem : edgeRotVec (chirotopeOf P) a b ∈ vectorSpan ℝ (angleVec '' U) := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_mk']
    exact Submodule.subset_span ⟨⟨(a, b), hlt⟩, rfl⟩
  exact vectorSpan_mono ℝ (Set.image_mono hUE) hmem

/-- **C5 (Proposition 5, formal edge rotations and hub irredundancy, all `N ≥ 4`).** -/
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
        ¬ IsRealizable θ') := by
  have hPcfg : IsConfig P := by rcases hE with ⟨_, _, rfl⟩; exact hP.1
  have hχ_alt : IsAltSign (chirotopeOf P) := chirotopeOf_isAltSign hPcfg
  have hpart_a : ∀ a b : Fin N, a ≠ b →
      edgeRotVec (chirotopeOf P) a b ∈ classTransSpace E ∧
      ∀ t : ℝ, angleVec P + t • edgeRotVec (chirotopeOf P) a b ∈ (classAffineHull E : Set (AngleVec N)) := by
    intro a b hab
    have hmem := edgeRotVec_mem_classTransSpace hE hP hab
    refine ⟨hmem, fun t => ?_⟩
    have hPaff : angleVec P ∈ classAffineHull E := subset_affineSpan ℝ _ ⟨P, hP, rfl⟩
    have hdir : t • edgeRotVec (chirotopeOf P) a b ∈ (classAffineHull E).direction := by
      rw [classAffineHull, direction_affineSpan]
      exact Submodule.smul_mem _ t hmem
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hdir hPaff
    simpa [vadd_eq_add, add_comm] using hadd
  refine ⟨hpart_a, fun j k hj hjk t ht0 hmargin => ?_⟩
  set χ := chirotopeOf P
  set δ := edgeRotVec χ j k
  set θ' := angleVec P + t • δ
  have hjk_ne : j ≠ k := ne_of_lt hjk
  have haff : θ' ∈ (classAffineHull E : Set (AngleVec N)) := (hpart_a j k hjk_ne).2 t
  have hcube : InOpenCube θ' := by
    intro s
    have hPs := hPcfg.inOpenCube s
    by_cases hs0 : δ s = 0
    · simp [θ', hs0, hPs]
    · have hm := hmargin s hs0
      have hδ1 : |δ s| = 1 := by
        dsimp only [δ] at hs0 ⊢; unfold edgeRotVec at hs0 ⊢
        simp only [hjk_ne, ↓reduceIte] at hs0 ⊢
        split_ifs at hs0 ⊢ with h1 h2 h3 h4
        · rcases hχ_alt.1 j s.p2 k (by rw [← h1.1]; exact s.hnode_ne_p2) hjk_ne
            (by rw [← h1.2]; exact ne_of_gt s.hp1_lt_p2) with h | h <;> (rw [h]; norm_num)
        · rcases hχ_alt.1 j s.p1 k (by rw [← h2.1]; exact s.hnode_ne_p1) hjk_ne
            (by rw [← h2.2]; exact ne_of_lt s.hp1_lt_p2) with h | h <;> (rw [h]; norm_num)
        · rcases hχ_alt.1 k s.p2 j (by rw [← h3.1]; exact s.hnode_ne_p2) hjk_ne.symm
            (by rw [← h3.2]; exact ne_of_gt s.hp1_lt_p2) with h | h <;> (rw [h]; norm_num)
        · rcases hχ_alt.1 k s.p1 j (by rw [← h4.1]; exact s.hnode_ne_p1) hjk_ne.symm
            (by rw [← h4.2]; exact ne_of_lt s.hp1_lt_p2) with h | h <;> (rw [h]; norm_num)
        · exact absurd rfl hs0
      have habs : |t * δ s| < min (angleVec P s) (Real.pi - angleVec P s) := by
        rw [abs_mul, hδ1, mul_one]; exact hm
      have h1 : |t * δ s| < angleVec P s := lt_of_lt_of_le habs (min_le_left _ _)
      have h2 : |t * δ s| < Real.pi - angleVec P s := lt_of_lt_of_le habs (min_le_right _ _)
      have hlt := abs_lt.mp h1
      have hlt2 := abs_lt.mp h2
      change 0 < angleVec P s + t * δ s ∧ angleVec P s + t * δ s < Real.pi
      exact ⟨by linarith, by linarith⟩
  have hS : SatisfiesS χ θ' := by
    intro a b c d hab hac had hbc hbd hcd
    simp only [θ', slotVal_add, slotVal_smul]
    have hP_S := hPcfg.satisfiesS a b c d hab hac had hbc hbd hcd
    have hδ_S := edgeRotVec_satisfiesS_hom hχ_alt j k a b c d hab hac had hbc hbd hcd
    linear_combination hP_S + t * hδ_S
  have hT : SatisfiesT θ' := by
    intro a b c hab hac hbc
    simp only [θ', slotVal_add, slotVal_smul]
    have hP_T := hPcfg.satisfiesT a b c hab hac hbc
    have hδ_T := edgeRotVec_satisfiesT_hom hχ_alt j k a b c hab hac hbc
    linear_combination hP_T + t * hδ_T
  -- Helper: δ vanishes at any slot whose node and pair do not form {j, k}
  have hδ_slot_zero : ∀ u v w : Fin N, ¬ ((u = j ∧ (v = k ∨ w = k)) ∨ (u = k ∧ (v = j ∨ w = j))) →
      slotVal δ u v w = 0 := by
    intro u v w hnot
    unfold slotVal
    split_ifs with h1 h2 h3 h4
    · dsimp only [δ]; unfold edgeRotVec; simp only [hjk_ne, ↓reduceIte]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · dsimp only [δ]; unfold edgeRotVec; simp only [hjk_ne, ↓reduceIte]
      split_ifs <;> first | rfl | (exfalso; tauto)
    all_goals rfl
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hj0 : j ≠ i0 := by intro h; simp [i0, Fin.ext_iff] at h; omega
  have hj1 : j ≠ i1 := by intro h; simp [i1, Fin.ext_iff] at h; omega
  have hk0 : k ≠ i0 := by intro h; simp [i0, Fin.ext_iff] at h; omega
  have hk1 : k ≠ i1 := by intro h; simp [i1, Fin.ext_iff] at h; omega
  -- Unselected hub constraints H_{j'k'} unchanged
  have hother : ∀ j' k' : Fin N, 2 ≤ j'.val → j' < k' → (j', k') ≠ (j, k) →
      SatisfiesOrderedSine θ' i0 i1 j' k' := by
    intro j' k' hj' hj'k' hpair_ne
    have hj'0 : j' ≠ i0 := by intro h; simp [i0, Fin.ext_iff] at h; omega
    have hj'1 : j' ≠ i1 := by intro h; simp [i1, Fin.ext_iff] at h; omega
    have hk'0 : k' ≠ i0 := by intro h; simp [i0, Fin.ext_iff] at h; omega
    have hk'1 : k' ≠ i1 := by intro h; simp [i1, Fin.ext_iff] at h; omega
    have hnot_eq_set : ¬ ((j' = j ∧ k' = k) ∨ (j' = k ∧ k' = j)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hpair_ne rfl
      · exact not_lt_of_gt hjk hj'k'
    have heq_slot : ∀ u v w : Fin N, ¬ ((u = j ∧ (v = k ∨ w = k)) ∨ (u = k ∧ (v = j ∨ w = j))) →
        slotVal θ' u v w = slotVal (angleVec P) u v w := by
      intro u v w hnot
      dsimp only [θ']; rw [slotVal_add, slotVal_smul, hδ_slot_zero u v w hnot, mul_zero, add_zero]
    unfold SatisfiesOrderedSine
    rw [heq_slot i1 i0 j' (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hj1 h.symm; exact hk1 h.symm),
        heq_slot j' i0 k' (by rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
                              · exact hk0 h2.symm
                              · exact hnot_eq_set (Or.inl ⟨h1, h2⟩)
                              · exact hj0 h2.symm
                              · exact hnot_eq_set (Or.inr ⟨h1, h2⟩)),
        heq_slot k' i0 i1 (by rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
                              · exact hk0 h.symm
                              · exact hk1 h.symm
                              · exact hj0 h.symm
                              · exact hj1 h.symm),
        heq_slot i1 i0 k' (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hj1 h.symm; exact hk1 h.symm),
        heq_slot j' i0 i1 (by rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
                              · exact hk0 h.symm
                              · exact hk1 h.symm
                              · exact hj0 h.symm
                              · exact hj1 h.symm),
        heq_slot k' i0 j' (by rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
                              · exact hk0 h2.symm
                              · exact hnot_eq_set (Or.inr ⟨h2, h1⟩)
                              · exact hj0 h2.symm
                              · exact hnot_eq_set (Or.inl ⟨h2, h1⟩))]
    exact hPcfg.mem_SineSet.2 i0 i1 j' k' (by simp [i0, i1, Fin.ext_iff]) hj'0.symm hk'0.symm
      hj'1.symm hk'1.symm (ne_of_lt hj'k')
  -- Selected hub constraint H_{jk} fails!
  have hfail : ¬ SatisfiesOrderedSine θ' i0 i1 j k := by
    intro hhold
    have h1 : slotVal θ' i1 i0 j = slotVal (angleVec P) i1 i0 j := by
      dsimp only [θ']; rw [slotVal_add, slotVal_smul,
        hδ_slot_zero i1 i0 j (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hj1 h.symm; exact hk1 h.symm),
        mul_zero, add_zero]
    have h2 : slotVal θ' i1 i0 k = slotVal (angleVec P) i1 i0 k := by
      dsimp only [θ']; rw [slotVal_add, slotVal_smul,
        hδ_slot_zero i1 i0 k (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hj1 h.symm; exact hk1 h.symm),
        mul_zero, add_zero]
    have h3 : slotVal θ' j i0 i1 = slotVal (angleVec P) j i0 i1 := by
      dsimp only [θ']; rw [slotVal_add, slotVal_smul,
        hδ_slot_zero j i0 i1 (by rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
                                 · exact hk0 h.symm
                                 · exact hk1 h.symm
                                 · exact hj0 h.symm
                                 · exact hj1 h.symm),
        mul_zero, add_zero]
    have h4 : slotVal θ' k i0 i1 = slotVal (angleVec P) k i0 i1 := by
      dsimp only [θ']; rw [slotVal_add, slotVal_smul,
        hδ_slot_zero k i0 i1 (by rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
                                 · exact hk0 h.symm
                                 · exact hk1 h.symm
                                 · exact hj0 h.symm
                                 · exact hj1 h.symm),
        mul_zero, add_zero]
    have h5 : slotVal θ' i0 j k = slotVal (angleVec P) i0 j k := by
      dsimp only [θ']; rw [slotVal_add, slotVal_smul,
        hδ_slot_zero i0 j k (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hj0 h.symm; exact hk0 h.symm),
        mul_zero, add_zero]
    have h0k : i0 < k := by rw [Fin.lt_def]; dsimp only [i0]; omega
    have h0j : i0 < j := by rw [Fin.lt_def]; dsimp only [i0]; omega
    have hδ_jk : slotVal δ j i0 k = (χ j i0 k : ℝ) := by
      rw [slotVal_eq_of_lt δ hj0 hjk_ne h0k]
      dsimp only [δ]; unfold edgeRotVec
      rw [if_neg hjk_ne, if_neg (fun h => hk0.symm h.2), if_pos ⟨rfl, rfl⟩]
    have hδ_kj : slotVal δ k i0 j = -(χ j i0 k : ℝ) := by
      rw [slotVal_eq_of_lt δ hk0 hjk_ne.symm h0j]
      dsimp only [δ]; unfold edgeRotVec
      rw [if_neg hjk_ne, if_neg (fun h => hjk_ne.symm h.1), if_neg (fun h => hjk_ne.symm h.1),
          if_neg (fun h => hj0.symm h.2), if_pos ⟨rfl, rfl⟩]
      have hsw : χ k i0 j = -χ j i0 k := by
        rw [hχ_alt.2.1 i0 k j, hχ_alt.2.2 i0 j k, hχ_alt.2.1 j i0 k]; omega
      rw [hsw]; push_cast; ring
    have hx' : slotVal θ' j i0 k = slotVal (angleVec P) j i0 k + t * (χ j i0 k : ℝ) := by
      dsimp only [θ']; rw [slotVal_add, slotVal_smul, hδ_jk]
    have hy' : slotVal θ' k i0 j = slotVal (angleVec P) k i0 j - t * (χ j i0 k : ℝ) := by
      dsimp only [θ']; rw [slotVal_add, slotVal_smul, hδ_kj]; ring
    have hPhold := hPcfg.mem_SineSet.2 i0 i1 j k (by simp [i0, i1, Fin.ext_iff]) hj0.symm hk0.symm
      hj1.symm hk1.symm hjk_ne
    unfold SatisfiesOrderedSine at hhold hPhold
    rw [h1, h2, h3, h4] at hhold
    -- Deduce sin(x') / sin(y') = sin(x) / sin(y) with x' + y' = x + y = c
    have hpos_slot : ∀ φ : AngleVec N, InOpenCube φ → ∀ u v w : Fin N, u ≠ v → u ≠ w → v ≠ w →
        0 < Real.sin (slotVal φ u v w) := by
      intro φ hφ u v w huv huw hvw
      rcases lt_or_gt_of_ne hvw with hlt | hgt
      · rw [slotVal_eq_of_lt φ huv huw hlt]
        exact Real.sin_pos_of_pos_of_lt_pi (hφ ⟨u, v, w, hlt, huv, huw⟩).1 (hφ _).2
      · rw [slotVal_symm, slotVal_eq_of_lt φ huw huv hgt]
        exact Real.sin_pos_of_pos_of_lt_pi (hφ ⟨u, w, v, hgt, huw, huv⟩).1 (hφ _).2
    have hPsin1 := ne_of_gt (hpos_slot (angleVec P) hPcfg.inOpenCube i1 i0 j (by simp [i0, i1, Fin.ext_iff]) hj1.symm hj0.symm)
    have hPsin2 := ne_of_gt (hpos_slot (angleVec P) hPcfg.inOpenCube i1 i0 k (by simp [i0, i1, Fin.ext_iff]) hk1.symm hk0.symm)
    have hPsin3 := ne_of_gt (hpos_slot (angleVec P) hPcfg.inOpenCube j i0 i1 hj0 hj1 (by simp [i0, i1, Fin.ext_iff]))
    have hPsin4 := ne_of_gt (hpos_slot (angleVec P) hPcfg.inOpenCube k i0 i1 hk0 hk1 (by simp [i0, i1, Fin.ext_iff]))
    have hPsin_y := ne_of_gt (hpos_slot (angleVec P) hPcfg.inOpenCube k i0 j hk0 hjk_ne.symm hj0.symm)
    have hθsin_y := ne_of_gt (hpos_slot θ' hcube k i0 j hk0 hjk_ne.symm hj0.symm)
    have h1eq : Real.sin (slotVal (angleVec P) i1 i0 j) * Real.sin (slotVal θ' j i0 k) *
        Real.sin (slotVal (angleVec P) k i0 i1) =
        Real.sin (slotVal (angleVec P) i1 i0 k) * Real.sin (slotVal (angleVec P) j i0 i1) *
        Real.sin (slotVal θ' k i0 j) := by
      have hden : Real.sin (slotVal (angleVec P) i1 i0 k) * Real.sin (slotVal (angleVec P) j i0 i1) *
          Real.sin (slotVal θ' k i0 j) ≠ 0 := mul_ne_zero (mul_ne_zero hPsin2 hPsin3) hθsin_y
      exact (div_eq_one_iff_eq hden).mp (by linarith)
    have h2eq : Real.sin (slotVal (angleVec P) i1 i0 j) * Real.sin (slotVal (angleVec P) j i0 k) *
        Real.sin (slotVal (angleVec P) k i0 i1) =
        Real.sin (slotVal (angleVec P) i1 i0 k) * Real.sin (slotVal (angleVec P) j i0 i1) *
        Real.sin (slotVal (angleVec P) k i0 j) := by
      have hden : Real.sin (slotVal (angleVec P) i1 i0 k) * Real.sin (slotVal (angleVec P) j i0 i1) *
          Real.sin (slotVal (angleVec P) k i0 j) ≠ 0 := mul_ne_zero (mul_ne_zero hPsin2 hPsin3) hPsin_y
      exact (div_eq_one_iff_eq hden).mp (by linarith)
    have hrat : Real.sin (slotVal θ' j i0 k) / Real.sin (slotVal θ' k i0 j) =
        Real.sin (slotVal (angleVec P) j i0 k) / Real.sin (slotVal (angleVec P) k i0 j) := by
      have hprod : Real.sin (slotVal θ' j i0 k) * Real.sin (slotVal (angleVec P) k i0 j) =
          Real.sin (slotVal (angleVec P) j i0 k) * Real.sin (slotVal θ' k i0 j) := by
        have hnz : Real.sin (slotVal (angleVec P) i1 i0 j) * Real.sin (slotVal (angleVec P) k i0 i1) ≠ 0 :=
          mul_ne_zero hPsin1 hPsin4
        apply mul_left_cancel₀ hnz
        calc (Real.sin (slotVal (angleVec P) i1 i0 j) * Real.sin (slotVal (angleVec P) k i0 i1)) *
              (Real.sin (slotVal θ' j i0 k) * Real.sin (slotVal (angleVec P) k i0 j))
            = (Real.sin (slotVal (angleVec P) i1 i0 j) * Real.sin (slotVal θ' j i0 k) *
                Real.sin (slotVal (angleVec P) k i0 i1)) * Real.sin (slotVal (angleVec P) k i0 j) := by ring
          _ = (Real.sin (slotVal (angleVec P) i1 i0 k) * Real.sin (slotVal (angleVec P) j i0 i1) *
                Real.sin (slotVal θ' k i0 j)) * Real.sin (slotVal (angleVec P) k i0 j) := by rw [h1eq]
          _ = (Real.sin (slotVal (angleVec P) i1 i0 k) * Real.sin (slotVal (angleVec P) j i0 i1) *
                Real.sin (slotVal (angleVec P) k i0 j)) * Real.sin (slotVal θ' k i0 j) := by ring
          _ = (Real.sin (slotVal (angleVec P) i1 i0 j) * Real.sin (slotVal (angleVec P) j i0 k) *
                Real.sin (slotVal (angleVec P) k i0 i1)) * Real.sin (slotVal θ' k i0 j) := by rw [← h2eq]
          _ = _ := by ring
      rw [div_eq_div_iff hθsin_y hPsin_y]; exact hprod
    set c := Real.pi - slotVal (angleVec P) i0 j k
    have hP0_th : 0 < slotVal (angleVec P) i0 j k ∧ slotVal (angleVec P) i0 j k < Real.pi := by
      rw [slotVal_eq_of_lt _ hj0.symm hk0.symm hjk]
      exact hPcfg.inOpenCube ⟨i0, j, k, hjk, hj0.symm, hk0.symm⟩
    have hPT := hPcfg.satisfiesT i0 j k hj0.symm hk0.symm hjk_ne
    have hsum_P : slotVal (angleVec P) j i0 k + slotVal (angleVec P) k i0 j = c := by
      dsimp only [c]; linarith
    have hsum_θ : slotVal θ' j i0 k + slotVal θ' k i0 j = c := by rw [hx', hy']; linarith
    have hx_pos : 0 < slotVal (angleVec P) j i0 k := by
      rw [slotVal_eq_of_lt _ hj0 hjk_ne h0k]
      exact (hPcfg.inOpenCube ⟨j, i0, k, h0k, hj0, hjk_ne⟩).1
    have hy_pos : 0 < slotVal (angleVec P) k i0 j := by
      rw [slotVal_eq_of_lt _ hk0 hjk_ne.symm h0j]
      exact (hPcfg.inOpenCube ⟨k, i0, j, h0j, hk0, hjk_ne.symm⟩).1
    have hx'_pos : 0 < slotVal θ' j i0 k := by
      rw [slotVal_eq_of_lt _ hj0 hjk_ne h0k]
      exact (hcube ⟨j, i0, k, h0k, hj0, hjk_ne⟩).1
    have hy'_pos : 0 < slotVal θ' k i0 j := by
      rw [slotVal_eq_of_lt _ hk0 hjk_ne.symm h0j]
      exact (hcube ⟨k, i0, j, h0j, hk0, hjk_ne.symm⟩).1
    have heq_x := sin_div_sin_sub_inj (c := c) (by dsimp only [c]; linarith)
      (by dsimp only [c]; linarith) hx'_pos (by linarith) hx_pos (by linarith)
      (by rw [show c - slotVal θ' j i0 k = slotVal θ' k i0 j by linarith,
              show c - slotVal (angleVec P) j i0 k = slotVal (angleVec P) k i0 j by linarith]; exact hrat)
    rw [hx'] at heq_x
    have h0 : t * (χ j i0 k : ℝ) = 0 := by linarith
    have ht_ne : t ≠ 0 := fun h => by simp [h] at ht0
    have hχ_ne : (χ j i0 k : ℝ) ≠ 0 := by
      rcases hχ_alt.1 j i0 k hj0 hjk_ne hk0.symm with h | h <;> (rw [h]; norm_num)
    exact (mul_eq_zero.mp h0).elim ht_ne hχ_ne
  have hnot_real : ¬ IsRealizable θ' := by
    rintro ⟨Q, hQ, hQa⟩
    apply hfail
    rw [← hQa]
    exact hQ.mem_SineSet.2 i0 i1 j k (by simp [i0, i1, Fin.ext_iff]) hj0.symm hk0.symm
      hj1.symm hk1.symm hjk_ne
  exact ⟨haff, hcube, hS, hT, hother, hfail, hnot_real⟩

/-! ### 2. Theorem 6 (One-Edge Flip ⇒ Failure) -/

/-- Helper: difference of edge-rotation vectors across a one-edge flip of `{a, b}`. -/
private theorem edgeRotVec_diff_of_flip {N : ℕ}
    {χ χ' : Fin N → Fin N → Fin N → ℤ} (hχ_alt : IsAltSign χ)
    {a b w : Fin N} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (hflip_ab : ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z →
      if (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) then χ' x y z = -χ x y z
      else χ' x y z = χ x y z) :
    edgeRotVec χ a w - edgeRotVec χ' a w =
      (2 * (χ a b w : ℝ)) • (slotBasis a b w - slotBasis w a b) := by
  funext s
  change edgeRotVec χ a w s - edgeRotVec χ' a w s =
    (2 * (χ a b w : ℝ)) * (slotBasis a b w s - slotBasis w a b s)
  unfold edgeRotVec slotBasis
  rw [if_neg haw, if_neg haw]
  have hsw1 : χ w b a = -χ a b w := by
    rw [hχ_alt.2.1 b w a, hχ_alt.2.2 b a w, hχ_alt.2.1 a b w]; omega
  by_cases h1 : s.node = a ∧ s.p1 = w
  · rw [if_pos h1, if_pos h1]
    have h2_ne : s.p2 ≠ a := by rw [← h1.1]; exact s.hnode_ne_p2.symm
    have h2_nw : s.p2 ≠ w := by rw [← h1.2]; exact ne_of_gt s.hp1_lt_p2
    have hf := hflip_ab a s.p2 w h2_ne.symm haw h2_nw
    by_cases hp2b : s.p2 = b
    · have hb1 : s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b)) := ⟨h1.1, Or.inr ⟨h1.2, hp2b⟩⟩
      have hb2 : ¬ (s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a))) := by
        rintro ⟨h, _⟩; exact haw (h1.1.symm.trans h)
      rw [if_pos hb1, if_neg hb2]
      rw [hp2b] at hf ⊢
      have hcond : (a = a ∨ a = b ∨ a = w) ∧ (b = a ∨ b = b ∨ b = w) := by tauto
      rw [if_pos hcond] at hf; rw [hf]; push_cast; ring
    · have hcond : ¬ ((a = a ∨ a = s.p2 ∨ a = w) ∧ (b = a ∨ b = s.p2 ∨ b = w)) := by
        rintro ⟨_, h⟩; rcases h with h | h | h; exact hab h.symm; exact hp2b h.symm; exact hbw h
      rw [if_neg hcond] at hf; rw [hf, sub_self]
      have hb1 : ¬ (s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b))) := by
        rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩; exact h2_nw h; exact hp2b h
      have hb2 : ¬ (s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a))) := by
        rintro ⟨h, _⟩; exact haw (h1.1.symm.trans h)
      rw [if_neg hb1, if_neg hb2]; ring
  · by_cases h2 : s.node = a ∧ s.p2 = w
    · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
      have h1_ne : s.p1 ≠ a := by rw [← h2.1]; exact s.hnode_ne_p1.symm
      have h1_nw : s.p1 ≠ w := by rw [← h2.2]; exact ne_of_lt s.hp1_lt_p2
      have hf := hflip_ab a s.p1 w h1_ne.symm haw h1_nw
      by_cases hp1b : s.p1 = b
      · have hb1 : s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b)) := ⟨h2.1, Or.inl ⟨hp1b, h2.2⟩⟩
        have hb2 : ¬ (s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a))) := by
          rintro ⟨h, _⟩; exact haw (h2.1.symm.trans h)
        rw [if_pos hb1, if_neg hb2]
        rw [hp1b] at hf ⊢
        have hcond : (a = a ∨ a = b ∨ a = w) ∧ (b = a ∨ b = b ∨ b = w) := by tauto
        rw [if_pos hcond] at hf; rw [hf]; push_cast; ring
      · have hcond : ¬ ((a = a ∨ a = s.p1 ∨ a = w) ∧ (b = a ∨ b = s.p1 ∨ b = w)) := by
          rintro ⟨_, h⟩; rcases h with h | h | h; exact hab h.symm; exact hp1b h.symm; exact hbw h
        rw [if_neg hcond] at hf; rw [hf, sub_self]
        have hb1 : ¬ (s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b))) := by
          rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩; exact hp1b h; exact h1_nw h
        have hb2 : ¬ (s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a))) := by
          rintro ⟨h, _⟩; exact haw (h2.1.symm.trans h)
        rw [if_neg hb1, if_neg hb2]; ring
    · by_cases h3 : s.node = w ∧ s.p1 = a
      · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_pos h3, if_pos h3]
        have h2_nw : s.p2 ≠ w := by rw [← h3.1]; exact s.hnode_ne_p2.symm
        have h2_na : s.p2 ≠ a := by rw [← h3.2]; exact ne_of_gt s.hp1_lt_p2
        have hf := hflip_ab w s.p2 a h2_nw.symm haw.symm h2_na
        by_cases hp2b : s.p2 = b
        · have hb1 : ¬ (s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b))) := by
            rintro ⟨h, _⟩; exact haw (h.symm.trans h3.1)
          have hb2 : s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a)) := ⟨h3.1, Or.inl ⟨h3.2, hp2b⟩⟩
          rw [if_neg hb1, if_pos hb2]
          rw [hp2b] at hf ⊢
          have hcond : (a = w ∨ a = b ∨ a = a) ∧ (b = w ∨ b = b ∨ b = a) := by tauto
          rw [if_pos hcond] at hf; rw [hf, hsw1]; push_cast; ring
        · have hcond : ¬ ((a = w ∨ a = s.p2 ∨ a = a) ∧ (b = w ∨ b = s.p2 ∨ b = a)) := by
            rintro ⟨_, h⟩; rcases h with h | h | h; exact hbw h; exact hp2b h.symm; exact hab h.symm
          rw [if_neg hcond] at hf; rw [hf, sub_self]
          have hb1 : ¬ (s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b))) := by
            rintro ⟨h, _⟩; exact haw (h.symm.trans h3.1)
          have hb2 : ¬ (s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a))) := by
            rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩; exact hp2b h; exact h2_na h
          rw [if_neg hb1, if_neg hb2]; ring
      · by_cases h4 : s.node = w ∧ s.p2 = a
        · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3, if_pos h4, if_pos h4]
          have h1_nw : s.p1 ≠ w := by rw [← h4.1]; exact s.hnode_ne_p1.symm
          have h1_na : s.p1 ≠ a := by rw [← h4.2]; exact ne_of_lt s.hp1_lt_p2
          have hf := hflip_ab w s.p1 a h1_nw.symm haw.symm h1_na
          by_cases hp1b : s.p1 = b
          · have hb1 : ¬ (s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b))) := by
              rintro ⟨h, _⟩; exact haw (h.symm.trans h4.1)
            have hb2 : s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a)) := ⟨h4.1, Or.inr ⟨hp1b, h4.2⟩⟩
            rw [if_neg hb1, if_pos hb2]
            rw [hp1b] at hf ⊢
            have hcond : (a = w ∨ a = b ∨ a = a) ∧ (b = w ∨ b = b ∨ b = a) := by tauto
            rw [if_pos hcond] at hf; rw [hf, hsw1]; push_cast; ring
          · have hcond : ¬ ((a = w ∨ a = s.p1 ∨ a = a) ∧ (b = w ∨ b = s.p1 ∨ b = a)) := by
              rintro ⟨_, h⟩; rcases h with h | h | h; exact hbw h; exact hp1b h.symm; exact hab h.symm
            rw [if_neg hcond] at hf; rw [hf, sub_self]
            have hb1 : ¬ (s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b))) := by
              rintro ⟨h, _⟩; exact haw (h.symm.trans h4.1)
            have hb2 : ¬ (s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a))) := by
              rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩; exact h1_na h; exact hp1b h
            rw [if_neg hb1, if_neg hb2]; ring
        · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3, if_neg h4, if_neg h4, sub_self]
          have hb1 : ¬ (s.node = a ∧ ((s.p1 = b ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = b))) := by
            rintro ⟨ha, ⟨_, hw⟩ | ⟨hw, _⟩⟩; exact h2 ⟨ha, hw⟩; exact h1 ⟨ha, hw⟩
          have hb2 : ¬ (s.node = w ∧ ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a))) := by
            rintro ⟨hw, ⟨ha, _⟩ | ⟨_, ha⟩⟩; exact h3 ⟨hw, ha⟩; exact h4 ⟨hw, ha⟩
          rw [if_neg hb1, if_neg hb2]; ring

/-- **C13 (Theorem 6, one-edge flip ⇒ failure, all `N ≥ 4`).** -/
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
    ¬ ClassConj1 E ∧ ¬ ClassConj2 E := by
  have hPcfg : IsConfig P := by rcases hE with ⟨_, _, rfl⟩; exact hP.1
  have hP'cfg : IsConfig P' := by rcases hE with ⟨_, _, rfl⟩; exact hP'.1
  have hχ_alt := chirotopeOf_isAltSign hPcfg
  set χ := chirotopeOf P
  set χ' := chirotopeOf P'
  have huv : u ≠ v := hflip.1
  -- Part (a): Rotation difference formula and facePlane u v w ≤ T(E)
  have hdiff_gen : ∀ a b w : Fin N, (a = u ∧ b = v) ∨ (a = v ∧ b = u) → w ≠ u → w ≠ v →
      edgeRotVec χ a w - edgeRotVec χ' a w =
        (2 * (χ a b w : ℝ)) • (slotBasis a b w - slotBasis w a b) := by
    intro a b w hab_cases hwu hwv
    have haw : a ≠ w := by rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Ne.symm ‹_›
    have hbw : b ≠ w := by rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Ne.symm ‹_›
    have hab : a ≠ b := by rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    have hflip_ab : ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z →
        if (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) then χ' x y z = -χ x y z
        else χ' x y z = χ x y z := by
      intro x y z hxy hxz hyz
      have h := hflip.2 x y z hxy hxz hyz
      rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · simpa [and_comm] using h
    exact edgeRotVec_diff_of_flip hχ_alt hab haw hbw hflip_ab
  have hpart_a : ∀ w : Fin N, w ≠ u → w ≠ v →
      edgeRotVec χ u w - edgeRotVec χ' u w =
        (2 * (χ u v w : ℝ)) • (slotBasis u v w - slotBasis w u v) ∧
      edgeRotVec χ v w - edgeRotVec χ' v w =
        (2 * (χ v u w : ℝ)) • (slotBasis v u w - slotBasis w u v) ∧
      facePlane u v w ≤ classTransSpace E := by
    intro w hwu hwv
    have hd1 := hdiff_gen u v w (Or.inl ⟨rfl, rfl⟩) hwu hwv
    have hd2 := hdiff_gen v u w (Or.inr ⟨rfl, rfl⟩) hwu hwv
    have hsw : slotBasis w v u = slotBasis w u v := by
      funext s; unfold slotBasis; simp [or_comm]
    rw [hsw] at hd2
    refine ⟨hd1, hd2, ?_⟩
    -- Both basis vectors of F_{uvw} lie in T(E)
    have hb1_mem : slotBasis u v w - slotBasis w u v ∈ classTransSpace E := by
      have hsub : edgeRotVec χ u w - edgeRotVec χ' u w ∈ classTransSpace E :=
        Submodule.sub_mem _ (edgeRotVec_mem_classTransSpace hE hP hwu.symm)
          (edgeRotVec_mem_classTransSpace hE hP' hwu.symm)
      rw [hd1] at hsub
      have hc : (2 * (χ u v w : ℝ)) ≠ 0 := by
        rcases hχ_alt.1 u v w huv hwu.symm hwv.symm with h | h <;> (rw [h]; norm_num)
      have := Submodule.smul_mem _ (2 * (χ u v w : ℝ))⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have hb2_mem : slotBasis v u w - slotBasis w u v ∈ classTransSpace E := by
      have hsub : edgeRotVec χ v w - edgeRotVec χ' v w ∈ classTransSpace E :=
        Submodule.sub_mem _ (edgeRotVec_mem_classTransSpace hE hP hwv.symm)
          (edgeRotVec_mem_classTransSpace hE hP' hwv.symm)
      rw [hd2] at hsub
      have hc : (2 * (χ v u w : ℝ)) ≠ 0 := by
        rcases hχ_alt.1 v u w huv.symm hwv.symm hwu.symm with h | h <;> (rw [h]; norm_num)
      have := Submodule.smul_mem _ (2 * (χ v u w : ℝ))⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    intro y hy
    have hy1 : ∀ s : Slot N, ¬ ({s.node, s.p1, s.p2} : Finset (Fin N)) = {u, v, w} → y s = 0 := by
      intro s hs
      have hmem := (Submodule.mem_inf.mp hy).1
      rw [Submodule.mem_iInf] at hmem
      have hmem' := hmem s
      rw [Submodule.mem_iInf] at hmem'
      exact LinearMap.mem_ker.mp (hmem' hs)
    have hy2 : slotVal y u v w + slotVal y v u w + slotVal y w u v = 0 := by
      have hmem := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hy).2
      have hlin : ∀ i j k : Fin N,
          (if hij : i ≠ j then
            if hik : i ≠ k then
              if hjk : j < k then LinearMap.proj (R := ℝ) (φ := fun _ : Slot N => ℝ) ⟨i, j, k, hjk, hij, hik⟩
              else if hkj : k < j then LinearMap.proj (R := ℝ) (φ := fun _ : Slot N => ℝ) ⟨i, k, j, hkj, hik, hij⟩
              else 0
            else 0
          else 0) y = slotVal y i j k := by
        intro i j k; unfold slotVal; split_ifs <;> rfl
      simpa only [LinearMap.add_apply, hlin] using hmem
    have hy_eq : y = slotVal y u v w • (slotBasis u v w - slotBasis w u v) +
        slotVal y v u w • (slotBasis v u w - slotBasis w u v) := by
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hset : ({s.node, s.p1, s.p2} : Finset (Fin N)) = {u, v, w}
      · have hmem_n : s.node = u ∨ s.node = v ∨ s.node = w := by
          have : s.node ∈ ({u, v, w} : Finset (Fin N)) := by rw [← hset]; simp
          simpa using this
        have hmem_1 : s.p1 = u ∨ s.p1 = v ∨ s.p1 = w := by
          have : s.p1 ∈ ({u, v, w} : Finset (Fin N)) := by rw [← hset]; simp
          simpa using this
        have hmem_2 : s.p2 = u ∨ s.p2 = v ∨ s.p2 = w := by
          have : s.p2 ∈ ({u, v, w} : Finset (Fin N)) := by rw [← hset]; simp
          simpa using this
        have hne1 := s.hnode_ne_p1; have hne2 := s.hnode_ne_p2; have hne12 := ne_of_lt s.hp1_lt_p2
        have hsv0 : slotVal y s.node s.p1 s.p2 = y s := slotVal_slot y s
        have hpair : ∀ (x a b : Fin N), s.node = x → ((s.p1 = a ∧ s.p2 = b) ∨ (s.p1 = b ∧ s.p2 = a)) →
            slotBasis x a b s = 1 := fun x a b hx hp => by unfold slotBasis; rw [if_pos ⟨hx, hp⟩]
        have hnotn : ∀ (x a b : Fin N), s.node ≠ x → slotBasis x a b s = 0 := fun x a b hx => by
          unfold slotBasis; rw [if_neg (fun h => hx h.1)]
        rcases hmem_n with hn | hn | hn
        · -- s.node = u ⇒ {s.p1, s.p2} = {v, w}
          have hp : (s.p1 = v ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = v) := by
            rcases hmem_1 with h1 | h1 | h1
            · exact absurd (hn.trans h1.symm) hne1
            · rcases hmem_2 with h2 | h2 | h2
              · exact absurd (hn.trans h2.symm) hne2
              · exact absurd (h1.trans h2.symm) hne12
              · exact Or.inl ⟨h1, h2⟩
            · rcases hmem_2 with h2 | h2 | h2
              · exact absurd (hn.trans h2.symm) hne2
              · exact Or.inr ⟨h1, h2⟩
              · exact absurd (h1.trans h2.symm) hne12
          rw [hpair u v w hn hp, hnotn v u w (hn ▸ huv), hnotn w u v (hn ▸ hwu.symm)]
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hn, h1, h2] at hsv0; linarith
          · rw [hn, h1, h2, slotVal_symm y u w v] at hsv0; linarith
        · -- s.node = v ⇒ {s.p1, s.p2} = {u, w}
          have hp : (s.p1 = u ∧ s.p2 = w) ∨ (s.p1 = w ∧ s.p2 = u) := by
            rcases hmem_1 with h1 | h1 | h1
            · rcases hmem_2 with h2 | h2 | h2
              · exact absurd (h1.trans h2.symm) hne12
              · exact absurd (hn.trans h2.symm) hne2
              · exact Or.inl ⟨h1, h2⟩
            · exact absurd (hn.trans h1.symm) hne1
            · rcases hmem_2 with h2 | h2 | h2
              · exact Or.inr ⟨h1, h2⟩
              · exact absurd (hn.trans h2.symm) hne2
              · exact absurd (h1.trans h2.symm) hne12
          rw [hnotn u v w (hn ▸ huv.symm), hpair v u w hn hp, hnotn w u v (hn ▸ hwv.symm)]
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hn, h1, h2] at hsv0; linarith
          · rw [hn, h1, h2, slotVal_symm y v w u] at hsv0; linarith
        · -- s.node = w ⇒ {s.p1, s.p2} = {u, v}
          have hp : (s.p1 = u ∧ s.p2 = v) ∨ (s.p1 = v ∧ s.p2 = u) := by
            rcases hmem_1 with h1 | h1 | h1
            · rcases hmem_2 with h2 | h2 | h2
              · exact absurd (h1.trans h2.symm) hne12
              · exact Or.inl ⟨h1, h2⟩
              · exact absurd (hn.trans h2.symm) hne2
            · rcases hmem_2 with h2 | h2 | h2
              · exact Or.inr ⟨h1, h2⟩
              · exact absurd (h1.trans h2.symm) hne12
              · exact absurd (hn.trans h2.symm) hne2
            · exact absurd (hn.trans h1.symm) hne1
          rw [hnotn u v w (hn ▸ hwu), hnotn v u w (hn ▸ hwv), hpair w u v hn hp]
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hn, h1, h2] at hsv0; linarith [hy2]
          · rw [hn, h1, h2, slotVal_symm y w v u] at hsv0; linarith [hy2]
      · have hy0 := hy1 s hset
        have hb0 : ∀ a b c : Fin N, ({a, b, c} : Finset (Fin N)) = {u, v, w} → slotBasis a b c s = 0 := by
          intro a b c habc; unfold slotBasis
          split_ifs with hc
          · exfalso; apply hset; rw [← habc]
            rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · rfl
            · ext x; simp [or_comm, or_left_comm]
          · rfl
        rw [hy0, hb0 u v w rfl, hb0 w u v (by ext x; simp; tauto), hb0 v u w (by ext x; simp; tauto)]
        ring
    rw [hy_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb1_mem) (Submodule.smul_mem _ _ hb2_mem)
  -- Part (b) and (c) for every R ∈ E
  have hpart_bc : ∀ R ∈ E,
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
          ¬ IsRealizable (angleVecOfLengths (perturbedLengths R u v ε))) := by
    intro R hRE
    have hR : IsConfig R := by rcases hE with ⟨_, _, rfl⟩; exact hRE.1
    have hRla := hR.dist2_isLengthArray
    let W := Finset.univ.filter (fun w : Fin N => w ≠ u ∧ w ≠ v)
    have hWne : W.Nonempty := by
      have hcard : ({u, v} : Finset (Fin N)).card = 2 := Finset.card_pair huv
      have hlt : ({u, v} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
        simp [hcard]; omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, _, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, by simp [W, hw.1, hw.2]⟩
    have hm_pos : ∀ w : Fin N, w ≠ u → w ≠ v →
        0 < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|) := by
      intro w hwu hwv
      have h1 := hRla.2.2.2 u v w huv hwu.symm hwv.symm
      have h2 := hRla.2.2.2 u w v hwu.symm huv hwv
      have h3 := hRla.2.2.2 v w u hwv.symm huv.symm hwu
      dsimp only at h1 h2 h3
      rw [dist2_symm (R w) (R v)] at h2
      rw [dist2_symm (R w) (R u), dist2_symm (R v) (R u)] at h3
      exact lt_min (by linarith) (by rw [sub_pos, abs_lt]; constructor <;> linarith)
    have hε0 : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ w : Fin N, w ≠ u → w ≠ v →
        ε0 ≤ min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                 (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|) := by
      refine ⟨W.inf' hWne (fun w => min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
          (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)), ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]; intro w hw
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hm_pos w hw.1 hw.2
      · intro w hwu hwv
        exact Finset.inf'_le _ (by simp [W, hwu, hwv])
    -- Length array and Λ(E) ∩ Σ membership
    have hpert_ok : ∀ ε : ℝ,
        (∀ w : Fin N, w ≠ u → w ≠ v →
          |ε| < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                    (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) →
        IsLengthArray (perturbedLengths R u v ε) ∧
        angleVecOfLengths (perturbedLengths R u v ε) ∈
          (classAffineHull E : Set (AngleVec N)) ∩ SineSet N := by
      intro ε hε
      have hε_pos_uv : 0 < dist2 (R u) (R v) + ε := by
        rcases hWne with ⟨w0, hw0⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
        have h := lt_of_lt_of_le (hε w0 hw0.1 hw0.2) (min_le_right _ _)
        linarith [abs_nonneg (dist2 (R u) (R w0) - dist2 (R v) (R w0)), (abs_lt.mp h).1]
      have hdε : IsLengthArray (perturbedLengths R u v ε) := by
        refine ⟨fun x => by
            unfold perturbedLengths
            rw [if_neg (by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩); exact huv h; exact huv h.symm), dist2_self],
          fun x y => by unfold perturbedLengths; split_ifs <;> first | rfl | exact dist2_symm _ _ | (exfalso; tauto),
          fun x y hxy => by
            unfold perturbedLengths; split_ifs
            · exact hε_pos_uv
            · exact hRla.2.2.1 x y hxy,
          fun x y z hxy hxz hyz => ?_⟩
        unfold perturbedLengths
        by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · have hzu : z ≠ u := by rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [exact fun h => hxz (hx.trans h.symm); exact fun h => hyz (hy.trans h.symm)]
          have hzv : z ≠ v := by rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [exact fun h => hyz (hy.trans h.symm); exact fun h => hxz (hx.trans h.symm)]
          have h2 : ¬ ((x = u ∧ z = v) ∨ (x = v ∧ z = u)) := by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hzv h; exact hzu h]
          have h3 : ¬ ((y = u ∧ z = v) ∨ (y = v ∧ z = u)) := by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hzv h; exact hzu h]
          simp only [h1, h2, h3, ↓reduceIte]
          have hm := lt_of_lt_of_le (hε z hzu hzv) (min_le_left _ _)
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [(abs_lt.mp hm).2]
        · by_cases h2 : (x = u ∧ z = v) ∨ (x = v ∧ z = u)
          · have hyu : y ≠ u := by rcases h2 with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;> [exact fun h => hxy (hx.trans h.symm); exact fun h => hyz (h.trans hz.symm)]
            have hyv : y ≠ v := by rcases h2 with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;> [exact fun h => hyz (h.trans hz.symm); exact fun h => hxy (hx.trans h.symm)]
            have h3 : ¬ ((y = u ∧ z = v) ∨ (y = v ∧ z = u)) := by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hyu h; exact hyv h]
            simp only [h1, h2, h3, ↓reduceIte]
            have hm := lt_of_lt_of_le (hε y hyu hyv) (min_le_right _ _)
            rcases h2 with ⟨hx, hz⟩ | ⟨hx, hz⟩
            · rw [hx, hz, dist2_symm (R y) (R v)]
              have ha := (abs_lt.mp hm).1
              linarith [le_abs_self (dist2 (R u) (R y) - dist2 (R v) (R y))]
            · rw [hx, hz, dist2_symm (R y) (R u)]
              have ha := (abs_lt.mp hm).1
              linarith [neg_le_abs (dist2 (R u) (R y) - dist2 (R v) (R y))]
          · by_cases h3 : (y = u ∧ z = v) ∨ (y = v ∧ z = u)
            · have hxu : x ≠ u := by rcases h3 with ⟨hy, hz⟩ | ⟨hy, hz⟩ <;> [exact fun h => hxy (h.trans hy.symm); exact fun h => hxz (h.trans hz.symm)]
              have hxv : x ≠ v := by rcases h3 with ⟨hy, hz⟩ | ⟨hy, hz⟩ <;> [exact fun h => hxz (h.trans hz.symm); exact fun h => hxy (h.trans hy.symm)]
              simp only [h1, h2, h3, ↓reduceIte]
              have hm := lt_of_lt_of_le (hε x hxu hxv) (min_le_right _ _)
              rcases h3 with ⟨hy, hz⟩ | ⟨hy, hz⟩
              · rw [hy, hz, dist2_symm (R x) (R u), dist2_symm (R x) (R v)]
                have ha := (abs_lt.mp hm).1
                linarith [le_abs_self (dist2 (R u) (R x) - dist2 (R v) (R x))]
              · rw [hy, hz, dist2_symm (R x) (R v), dist2_symm (R x) (R u)]
                have ha := (abs_lt.mp hm).1
                linarith [neg_le_abs (dist2 (R u) (R x) - dist2 (R v) (R x))]
            · simp only [h1, h2, h3, ↓reduceIte]
              exact hRla.2.2.2 x y z hxy hxz hyz
      -- Show θ^ε - θ(R) ∈ T(E) as sum of facePlane u v w vectors
      have hdiff_mem : angleVecOfLengths (perturbedLengths R u v ε) - angleVec R ∈ classTransSpace E := by
        let diff := angleVecOfLengths (perturbedLengths R u v ε) - angleVec R
        let piece : Fin N → AngleVec N := fun w s =>
          if ({s.node, s.p1, s.p2} : Finset (Fin N)) = {u, v, w} then diff s else 0
        have hsum_eq : diff = ∑ w ∈ W, piece w := by
          funext s
          simp only [Finset.sum_apply]
          by_cases hhas : u ∈ ({s.node, s.p1, s.p2} : Finset (Fin N)) ∧
              v ∈ ({s.node, s.p1, s.p2} : Finset (Fin N))
          · -- The third element of {s.node, s.p1, s.p2} is some unique w ∈ W
            have hexw : ∃ w ∈ W, ({s.node, s.p1, s.p2} : Finset (Fin N)) = {u, v, w} := by
              have hne1 := s.hnode_ne_p1; have hne2 := s.hnode_ne_p2; have hne12 := ne_of_lt s.hp1_lt_p2
              have hu_m : u = s.node ∨ u = s.p1 ∨ u = s.p2 := by simpa using hhas.1
              have hv_m : v = s.node ∨ v = s.p1 ∨ v = s.p2 := by simpa using hhas.2
              rcases hu_m with hu | hu | hu <;> rcases hv_m with hv | hv | hv
              · exact absurd (hu.trans hv.symm) huv
              · exact ⟨s.p2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hne2.symm, hv ▸ hne12.symm⟩,
                  by rw [hu, hv]⟩
              · exact ⟨s.p1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hne1.symm, hv ▸ hne12⟩,
                  by rw [hu, hv]; ext x; simp; tauto⟩
              · exact ⟨s.p2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hne12.symm, hv ▸ hne2.symm⟩,
                  by rw [hu, hv]; ext x; simp; tauto⟩
              · exact absurd (hu.trans hv.symm) huv
              · exact ⟨s.node, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hne1, hv ▸ hne2⟩,
                  by rw [hu, hv]; ext x; simp; tauto⟩
              · exact ⟨s.p1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hne12, hv ▸ hne1.symm⟩,
                  by rw [hu, hv]; ext x; simp; tauto⟩
              · exact ⟨s.node, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hne2, hv ▸ hne1⟩,
                  by rw [hu, hv]; ext x; simp; tauto⟩
              · exact absurd (hu.trans hv.symm) huv
            rcases hexw with ⟨w0, hw0W, hset0⟩
            rw [Finset.sum_eq_single w0]
            · simp [piece, hset0]
            · intro w hw hne
              have hne_set : ¬ ({s.node, s.p1, s.p2} : Finset (Fin N)) = {u, v, w} := by
                rw [hset0]; intro heq
                have hmem : w ∈ ({u, v, w0} : Finset (Fin N)) := by rw [heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                rcases hmem with rfl | rfl | rfl <;> tauto
              simp [piece, hne_set]
            · intro h; exact absurd hw0W h
          · -- No edge {u, v} in this slot's triangle ⇒ diff s = 0 and every piece w s = 0
            have hdiff0 : diff s = 0 := by
              change lawOfCosinesAngle (perturbedLengths R u v ε s.node s.p1)
                  (perturbedLengths R u v ε s.node s.p2) (perturbedLengths R u v ε s.p1 s.p2) -
                lawOfCosinesAngle (dist2 (R s.node) (R s.p1))
                  (dist2 (R s.node) (R s.p2)) (dist2 (R s.p1) (R s.p2)) = 0
              have hn1 : ¬ ((s.node = u ∧ s.p1 = v) ∨ (s.node = v ∧ s.p1 = u)) := by
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hhas ⟨by simp, by simp⟩
              have hn2 : ¬ ((s.node = u ∧ s.p2 = v) ∨ (s.node = v ∧ s.p2 = u)) := by
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hhas ⟨by simp, by simp⟩
              have hn3 : ¬ ((s.p1 = u ∧ s.p2 = v) ∨ (s.p1 = v ∧ s.p2 = u)) := by
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hhas ⟨by simp, by simp⟩
              simp [perturbedLengths, hn1, hn2, hn3]
            rw [hdiff0]; symm
            apply Finset.sum_eq_zero
            intro w _
            have hne_set : ¬ ({s.node, s.p1, s.p2} : Finset (Fin N)) = {u, v, w} := by
              intro heq; apply hhas; rw [heq]; exact ⟨by simp, by simp⟩
            simp [piece, hne_set]
        rw [show angleVecOfLengths (perturbedLengths R u v ε) - angleVec R = diff from rfl, hsum_eq]
        apply Submodule.sum_mem
        intro w hw
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        apply (hpart_a w hw.1 hw.2).2.2
        rw [facePlane, Submodule.mem_inf]
        refine ⟨?_, ?_⟩
        · rw [Submodule.mem_iInf]; intro s; rw [Submodule.mem_iInf]; intro hs
          exact LinearMap.mem_ker.mpr (by simp [piece, hs])
        · rw [LinearMap.mem_ker]
          have hlin : ∀ i j k : Fin N,
              (if hij : i ≠ j then
                if hik : i ≠ k then
                  if hjk : j < k then LinearMap.proj (R := ℝ) (φ := fun _ : Slot N => ℝ) ⟨i, j, k, hjk, hij, hik⟩
                  else if hkj : k < j then LinearMap.proj (R := ℝ) (φ := fun _ : Slot N => ℝ) ⟨i, k, j, hkj, hik, hij⟩
                  else 0
                else 0
              else 0) (piece w) = slotVal (piece w) i j k := by
            intro i j k; unfold slotVal; split_ifs <;> rfl
          simp only [LinearMap.add_apply, hlin]
          have hp_slot : ∀ a b c : Fin N, ({a, b, c} : Finset (Fin N)) = {u, v, w} →
              a ≠ b → a ≠ c → b ≠ c → slotVal (piece w) a b c = slotVal diff a b c := by
            intro a b c hset hab hac hbc
            rcases lt_trichotomy b c with hlt | heq | hgt
            · rw [slotVal_eq_of_lt _ hab hac hlt, slotVal_eq_of_lt _ hab hac hlt]
              dsimp only [piece]; rw [if_pos hset]
            · exact absurd heq hbc
            · have hset' : ({a, c, b} : Finset (Fin N)) = {u, v, w} := by
                rw [← hset]; ext x; simp; tauto
              rw [slotVal_symm (piece w) a b c, slotVal_symm diff a b c,
                  slotVal_eq_of_lt _ hac hab hgt, slotVal_eq_of_lt _ hac hab hgt]
              dsimp only [piece]; rw [if_pos hset']
          rw [hp_slot u v w rfl huv hw.1.symm hw.2.symm,
              hp_slot v u w (by ext x; simp; tauto) huv.symm hw.2.symm hw.1.symm,
              hp_slot w u v (by ext x; simp; tauto) hw.1 hw.2 huv]
          simp only [diff, slotVal_sub]
          have hT1 := hdε.satisfiesT u v w huv hw.1.symm hw.2.symm
          have hT2 := hR.satisfiesT u v w huv hw.1.symm hw.2.symm
          linarith
      have haff_mem : angleVecOfLengths (perturbedLengths R u v ε) ∈ (classAffineHull E : Set (AngleVec N)) := by
        have hRaff : angleVec R ∈ classAffineHull E := subset_affineSpan ℝ _ ⟨R, hRE, rfl⟩
        have hdir : angleVecOfLengths (perturbedLengths R u v ε) - angleVec R ∈ (classAffineHull E).direction := by
          rw [classAffineHull, direction_affineSpan]; exact hdiff_mem
        have := AffineSubspace.vadd_mem_of_mem_direction hdir hRaff
        simpa [vadd_eq_add] using this
      exact ⟨hdε, haff_mem, hdε.mem_SineSet⟩
    -- Continuity at ε = 0
    have htend : Filter.Tendsto (fun ε => angleVecOfLengths (perturbedLengths R u v ε))
        (nhds 0) (nhds (angleVec R)) := by
      rw [tendsto_pi_nhds]
      intro s
      have h0_eq : angleVec R s = angleVecOfLengths (perturbedLengths R u v 0) s := by
        have h0d : ∀ x y : Fin N, perturbedLengths R u v 0 x y = dist2 (R x) (R y) := by
          intro x y; unfold perturbedLengths
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · simp [dist2_symm]
          · rfl
        unfold angleVec angleVecOfLengths angle2
        rw [h0d, h0d, h0d]
      rw [h0_eq]
      unfold angleVecOfLengths lawOfCosinesAngle
      have hcont_d : ∀ x y : Fin N, ContinuousAt (fun ε => perturbedLengths R u v ε x y) 0 := by
        intro x y; unfold perturbedLengths; split_ifs
        · exact continuousAt_const.add continuousAt_id
        · exact continuousAt_const
      have hpos1 : 0 < perturbedLengths R u v 0 s.node s.p1 := by
        have h := (hpert_ok 0 (fun w hwu hwv => by simpa using hm_pos w hwu hwv)).1
        exact h.2.2.1 s.node s.p1 s.hnode_ne_p1
      have hpos2 : 0 < perturbedLengths R u v 0 s.node s.p2 := by
        have h := (hpert_ok 0 (fun w hwu hwv => by simpa using hm_pos w hwu hwv)).1
        exact h.2.2.1 s.node s.p2 s.hnode_ne_p2
      have hden0 : 2 * perturbedLengths R u v 0 s.node s.p1 * perturbedLengths R u v 0 s.node s.p2 ≠ 0 := by
        positivity
      have hcont_arg : ContinuousAt
          (fun ε => ((perturbedLengths R u v ε s.node s.p1) ^ 2 +
            (perturbedLengths R u v ε s.node s.p2) ^ 2 -
            (perturbedLengths R u v ε s.p1 s.p2) ^ 2) /
            (2 * perturbedLengths R u v ε s.node s.p1 * perturbedLengths R u v ε s.node s.p2)) 0 := by
        refine ContinuousAt.div ?_ ?_ hden0
        · exact (((hcont_d _ _).pow 2).add ((hcont_d _ _).pow 2)).sub ((hcont_d _ _).pow 2)
        · exact (continuousAt_const.mul (hcont_d _ _)).mul (hcont_d _ _)
      exact Real.continuous_arccos.continuousAt.comp hcont_arg
    -- Part (c) helper: if θ^ε = θ(Q), get similarity S matching R on V \ {v}
    have hsim_excl : ∀ ε : ℝ,
        (∀ w : Fin N, w ≠ u → w ≠ v →
          |ε| < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                    (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) →
        IsRealizable (angleVecOfLengths (perturbedLengths R u v ε)) →
        ∃ (Q : Fin N → Pt2),
          (∀ w : Fin N, w ≠ v → Q w = R w) ∧
          (∀ w : Fin N, w ≠ u → w ≠ v → dist2 (Q v) (R w) = dist2 (R v) (R w)) ∧
          dist2 (Q v) (R u) = dist2 (R u) (R v) + ε := by
      intro ε hε ⟨Q0, hQ0, hQ0a⟩
      have hdε := (hpert_ok ε hε).1
      rw [angleVec_eq_angleVecOfLengths] at hQ0a
      rcases law_of_sines_chain (by omega) hdε hQ0.dist2_isLengthArray hQ0a.symm with ⟨lam, hlam, hdist⟩
      -- Restrict R and Q0 to V \ {v} (size N - 1 ≥ 3)
      let emb : Fin (N - 1) → Fin N := fun i =>
        if h : i.val < v.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        dsimp only [emb] at hab
        split_ifs at hab with h1 h2 h2 <;> simp only [Fin.ext_iff] at hab ⊢ <;> omega
      have hemb_ne : ∀ i : Fin (N - 1), emb i ≠ v := by
        intro i heq; dsimp only [emb] at heq
        have hv := congrArg Fin.val heq
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hemb_surj : ∀ w : Fin N, w ≠ v → ∃ i : Fin (N - 1), emb i = w := by
        intro w hw
        by_cases hlt : w.val < v.val
        · exact ⟨⟨w.val, by omega⟩, by simp [emb, hlt]⟩
        · have hgt : v.val < w.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hw (Fin.ext h.symm))
          refine ⟨⟨w.val - 1, by omega⟩, ?_⟩
          have hnot : ¬ (w.val - 1 < v.val) := by omega
          simp only [emb, hnot, ↓reduceDIte]
          apply Fin.ext; dsimp only; omega
      have hdist_sub : ∀ i j : Fin (N - 1), dist2 (Q0 (emb i)) (Q0 (emb j)) =
          lam * dist2 (R (emb i)) (R (emb j)) := by
        intro i j
        rw [hdist (emb i) (emb j)]
        have h1 : ¬ ((emb i = u ∧ emb j = v) ∨ (emb i = v ∧ emb j = u)) := by
          rintro (⟨_, h⟩ | ⟨h, _⟩); exact hemb_ne j h; exact hemb_ne i h
        simp [perturbedLengths, h1]
      have hsim := planar_rigidity (by omega) (isConfig_comp hR hemb_inj)
        (isConfig_comp hQ0 hemb_inj) hlam hdist_sub
      -- Invert the similarity on Q0 to map Q0(emb i) ↦ R(emb i)
      rcases hsim with ⟨lam', c, s, tx, ty, hlam', hcs, hmap⟩ | ⟨lam', c, s, tx, ty, hlam', hcs, hmap⟩
      · have hlam'_eq : lam' = lam := by
          let i0 : Fin (N - 1) := ⟨0, by omega⟩
          let i1 : Fin (N - 1) := ⟨1, by omega⟩
          have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          have hd1 := hdist_sub i0 i1
          have hm0 : Q0 (emb i0) = _ := hmap i0
          have hm1 : Q0 (emb i1) = _ := hmap i1
          dsimp only [Function.comp_apply] at hm0 hm1
          have hd2 : dist2 (Q0 (emb i0)) (Q0 (emb i1)) = lam' * dist2 (R (emb i0)) (R (emb i1)) := by
            unfold dist2; rw [hm0, hm1]
            have hsq : ((lam' * (c * (R (emb i1)).1 - s * (R (emb i1)).2) + tx) -
                        (lam' * (c * (R (emb i0)).1 - s * (R (emb i0)).2) + tx)) ^ 2 +
                       ((lam' * (s * (R (emb i1)).1 + c * (R (emb i1)).2) + ty) -
                        (lam' * (s * (R (emb i0)).1 + c * (R (emb i0)).2) + ty)) ^ 2 =
                       lam' ^ 2 * (((R (emb i1)).1 - (R (emb i0)).1) ^ 2 +
                                   ((R (emb i1)).2 - (R (emb i0)).2) ^ 2) := by
              calc _ = lam' ^ 2 * (c ^ 2 + s ^ 2) * (((R (emb i1)).1 - (R (emb i0)).1) ^ 2 +
                         ((R (emb i1)).2 - (R (emb i0)).2) ^ 2) := by ring
                _ = _ := by rw [hcs, mul_one]
            rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hlam')]
          have hpos := dist2_pos_of_ne (fun h => h01 (hemb_inj (hR.1 h)))
          exact mul_right_cancel₀ (ne_of_gt hpos) (hd2.symm.trans hd1)
        rw [hlam'_eq] at hmap
        let Q : Fin N → Pt2 := fun w =>
          ((c * ((Q0 w).1 - tx) + s * ((Q0 w).2 - ty)) / lam,
           (-s * ((Q0 w).1 - tx) + c * ((Q0 w).2 - ty)) / lam)
        have hQ_dist : ∀ x y : Fin N, dist2 (Q x) (Q y) = (1 / lam) * dist2 (Q0 x) (Q0 y) := by
          intro x y; unfold dist2 Q
          have hsq : ((c * ((Q0 y).1 - tx) + s * ((Q0 y).2 - ty)) / lam -
                      (c * ((Q0 x).1 - tx) + s * ((Q0 x).2 - ty)) / lam) ^ 2 +
                     ((-s * ((Q0 y).1 - tx) + c * ((Q0 y).2 - ty)) / lam -
                      (-s * ((Q0 x).1 - tx) + c * ((Q0 x).2 - ty)) / lam) ^ 2 =
                     (1 / lam) ^ 2 * (((Q0 y).1 - (Q0 x).1) ^ 2 + ((Q0 y).2 - (Q0 x).2) ^ 2) := by
            have hlam0 := ne_of_gt hlam
            field_simp [hlam0]
            linear_combination (((Q0 y).1 - (Q0 x).1) ^ 2 + ((Q0 y).2 - (Q0 x).2) ^ 2) * hcs
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (div_pos one_pos hlam))]
        have hQ_match : ∀ w : Fin N, w ≠ v → Q w = R w := by
          intro w hw
          rcases hemb_surj w hw with ⟨i, rfl⟩
          have hm : Q0 (emb i) = _ := hmap i
          dsimp only [Function.comp_apply] at hm
          have hlam0 := ne_of_gt hlam
          apply Prod.ext <;> dsimp only [Q] <;> rw [hm]
          · field_simp [hlam0]
            linear_combination (R (emb i)).1 * lam * hcs
          · field_simp [hlam0]
            linear_combination (R (emb i)).2 * lam * hcs
        refine ⟨Q, hQ_match, fun w hwu hwv => ?_, ?_⟩
        · calc dist2 (Q v) (R w) = dist2 (Q v) (Q w) := by rw [hQ_match w hwv]
            _ = (1 / lam) * dist2 (Q0 v) (Q0 w) := hQ_dist v w
            _ = (1 / lam) * (lam * perturbedLengths R u v ε v w) := by rw [hdist v w]
            _ = dist2 (R v) (R w) := by
              have h1 : ¬ ((v = u ∧ w = v) ∨ (v = v ∧ w = u)) := by
                rintro (⟨h, _⟩ | ⟨_, h⟩); exact huv h.symm; exact hwu h
              unfold perturbedLengths; rw [if_neg h1]
              have hlam0 := ne_of_gt hlam; field_simp [hlam0]
        · calc dist2 (Q v) (R u) = dist2 (Q v) (Q u) := by rw [hQ_match u huv]
            _ = (1 / lam) * dist2 (Q0 v) (Q0 u) := hQ_dist v u
            _ = (1 / lam) * (lam * perturbedLengths R u v ε v u) := by rw [hdist v u]
            _ = dist2 (R u) (R v) + ε := by
              simp only [perturbedLengths, true_and, or_true, ↓reduceIte]
              have hlam0 := ne_of_gt hlam; field_simp [hlam0]
      · have hlam'_eq : lam' = lam := by
          let i0 : Fin (N - 1) := ⟨0, by omega⟩
          let i1 : Fin (N - 1) := ⟨1, by omega⟩
          have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          have hd1 := hdist_sub i0 i1
          have hm0 : Q0 (emb i0) = _ := hmap i0
          have hm1 : Q0 (emb i1) = _ := hmap i1
          dsimp only [Function.comp_apply] at hm0 hm1
          have hd2 : dist2 (Q0 (emb i0)) (Q0 (emb i1)) = lam' * dist2 (R (emb i0)) (R (emb i1)) := by
            unfold dist2; rw [hm0, hm1]
            have hsq : ((lam' * (c * (R (emb i1)).1 + s * (R (emb i1)).2) + tx) -
                        (lam' * (c * (R (emb i0)).1 + s * (R (emb i0)).2) + tx)) ^ 2 +
                       ((lam' * (s * (R (emb i1)).1 - c * (R (emb i1)).2) + ty) -
                        (lam' * (s * (R (emb i0)).1 - c * (R (emb i0)).2) + ty)) ^ 2 =
                       lam' ^ 2 * (((R (emb i1)).1 - (R (emb i0)).1) ^ 2 +
                                   ((R (emb i1)).2 - (R (emb i0)).2) ^ 2) := by
              calc _ = lam' ^ 2 * (c ^ 2 + s ^ 2) * (((R (emb i1)).1 - (R (emb i0)).1) ^ 2 +
                         ((R (emb i1)).2 - (R (emb i0)).2) ^ 2) := by ring
                _ = _ := by rw [hcs, mul_one]
            rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hlam')]
          have hpos := dist2_pos_of_ne (fun h => h01 (hemb_inj (hR.1 h)))
          exact mul_right_cancel₀ (ne_of_gt hpos) (hd2.symm.trans hd1)
        rw [hlam'_eq] at hmap
        let Q : Fin N → Pt2 := fun w =>
          ((c * ((Q0 w).1 - tx) + s * ((Q0 w).2 - ty)) / lam,
           (s * ((Q0 w).1 - tx) - c * ((Q0 w).2 - ty)) / lam)
        have hQ_dist : ∀ x y : Fin N, dist2 (Q x) (Q y) = (1 / lam) * dist2 (Q0 x) (Q0 y) := by
          intro x y; unfold dist2 Q
          have hsq : ((c * ((Q0 y).1 - tx) + s * ((Q0 y).2 - ty)) / lam -
                      (c * ((Q0 x).1 - tx) + s * ((Q0 x).2 - ty)) / lam) ^ 2 +
                     ((s * ((Q0 y).1 - tx) - c * ((Q0 y).2 - ty)) / lam -
                      (s * ((Q0 x).1 - tx) - c * ((Q0 x).2 - ty)) / lam) ^ 2 =
                     (1 / lam) ^ 2 * (((Q0 y).1 - (Q0 x).1) ^ 2 + ((Q0 y).2 - (Q0 x).2) ^ 2) := by
            have hlam0 := ne_of_gt hlam
            field_simp [hlam0]
            linear_combination (((Q0 y).1 - (Q0 x).1) ^ 2 + ((Q0 y).2 - (Q0 x).2) ^ 2) * hcs
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (div_pos one_pos hlam))]
        have hQ_match : ∀ w : Fin N, w ≠ v → Q w = R w := by
          intro w hw
          rcases hemb_surj w hw with ⟨i, rfl⟩
          have hm : Q0 (emb i) = _ := hmap i
          dsimp only [Function.comp_apply] at hm
          have hlam0 := ne_of_gt hlam
          apply Prod.ext <;> dsimp only [Q] <;> rw [hm]
          · field_simp [hlam0]
            linear_combination (R (emb i)).1 * lam * hcs
          · field_simp [hlam0]
            linear_combination (R (emb i)).2 * lam * hcs
        refine ⟨Q, hQ_match, fun w hwu hwv => ?_, ?_⟩
        · calc dist2 (Q v) (R w) = dist2 (Q v) (Q w) := by rw [hQ_match w hwv]
            _ = (1 / lam) * dist2 (Q0 v) (Q0 w) := hQ_dist v w
            _ = (1 / lam) * (lam * perturbedLengths R u v ε v w) := by rw [hdist v w]
            _ = dist2 (R v) (R w) := by
              have h1 : ¬ ((v = u ∧ w = v) ∨ (v = v ∧ w = u)) := by
                rintro (⟨h, _⟩ | ⟨_, h⟩); exact huv h.symm; exact hwu h
              unfold perturbedLengths; rw [if_neg h1]
              have hlam0 := ne_of_gt hlam; field_simp [hlam0]
        · calc dist2 (Q v) (R u) = dist2 (Q v) (Q u) := by rw [hQ_match u huv]
            _ = (1 / lam) * dist2 (Q0 v) (Q0 u) := hQ_dist v u
            _ = (1 / lam) * (lam * perturbedLengths R u v ε v u) := by rw [hdist v u]
            _ = dist2 (R u) (R v) + ε := by
              simp only [perturbedLengths, true_and, or_true, ↓reduceIte]
              have hlam0 := ne_of_gt hlam; field_simp [hlam0]
    -- N ≥ 5 non-realizability
    have hN5 : 5 ≤ N → ∀ ε : ℝ, 0 < |ε| →
        (∀ w : Fin N, w ≠ u → w ≠ v →
          |ε| < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                    (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) →
        ¬ IsRealizable (angleVecOfLengths (perturbedLengths R u v ε)) := by
      intro hN5 ε hε0 hε hreal
      rcases hsim_excl ε hε hreal with ⟨Q, hQ_match, hQ_w, hQ_u⟩
      have hWcard : 3 ≤ W.card := by
        have hunion : W = Finset.univ \ {u, v} := by
          ext w; simp [W]
        rw [hunion, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair huv]
        omega
      rcases Finset.two_lt_card.mp (by omega : 2 < W.card) with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      have hQv_eq : Q v = R v :=
        pt2_eq_of_dist2_eq_three (hR.2 a b c hab hac hbc)
          (hQ_w a ha.1 ha.2) (hQ_w b hb.1 hb.2) (hQ_w c hc.1 hc.2)
      rw [hQv_eq, dist2_symm (R v) (R u)] at hQ_u
      have : ε = 0 := by linarith
      simp [this] at hε0
    -- N = 4: ε* ≠ 0, and the angles are not realizable if ε ∉ {0, ε*} and |ε| is below every bound in C13
    have hN4 : ∀ x y : Fin N, N = 4 → x ≠ u → x ≠ v → y ≠ u → y ≠ v → x ≠ y →
        let εstar := dist2 (R u) (reflectAcrossLine (R x) (R y) (R v)) - dist2 (R u) (R v)
        εstar ≠ 0 ∧
        ∀ ε : ℝ, 0 < |ε| → ε ≠ εstar →
          (∀ w : Fin N, w ≠ u → w ≠ v →
            |ε| < min (dist2 (R u) (R w) + dist2 (R v) (R w) - dist2 (R u) (R v))
                      (dist2 (R u) (R v) - |dist2 (R u) (R w) - dist2 (R v) (R w)|)) →
          ¬ IsRealizable (angleVecOfLengths (perturbedLengths R u v ε)) := by
      intro x y _ hxu hxv hyu hyv hxy
      set εstar := dist2 (R u) (reflectAcrossLine (R x) (R y) (R v)) - dist2 (R u) (R v)
      have hεstar_ne : εstar ≠ 0 := by
        intro h0
        have hdeq : dist2 (R u) (reflectAcrossLine (R x) (R y) (R v)) = dist2 (R u) (R v) := by linarith
        -- Compute |R u - refl(R v)|² - |R u - R v|² = 4 * det(R x, R y, R u) * det(R x, R y, R v) / |R y - R x|²!
        set dx := (R y).1 - (R x).1; set dy := (R y).2 - (R x).2
        have hd2 : dx ^ 2 + dy ^ 2 ≠ 0 := by
          have := dist2_pos_of_ne (fun h => hxy (hR.1 h))
          rw [← dist2_sq]; exact pow_ne_zero 2 (ne_of_gt this)
        have hsq_eq : dist2 (R u) (reflectAcrossLine (R x) (R y) (R v)) ^ 2 - dist2 (R u) (R v) ^ 2 = 0 := by
          rw [hdeq, sub_self]
        have halg : (dx ^ 2 + dy ^ 2) *
            (dist2 (R u) (reflectAcrossLine (R x) (R y) (R v)) ^ 2 - dist2 (R u) (R v) ^ 2) =
            4 * orientDet (R x) (R y) (R u) * orientDet (R x) (R y) (R v) := by
          rw [dist2_sq, dist2_sq]
          unfold reflectAcrossLine orientDet
          change (dx ^ 2 + dy ^ 2) *
            (((2 * ((R x).1 + (((R v).1 - (R x).1) * dx + ((R v).2 - (R x).2) * dy) / (dx ^ 2 + dy ^ 2) * dx) - (R v).1 - (R u).1) ^ 2 +
              (2 * ((R x).2 + (((R v).1 - (R x).1) * dx + ((R v).2 - (R x).2) * dy) / (dx ^ 2 + dy ^ 2) * dy) - (R v).2 - (R u).2) ^ 2) -
             (((R v).1 - (R u).1) ^ 2 + ((R v).2 - (R u).2) ^ 2)) =
            4 * (dx * ((R u).2 - (R x).2) - dy * ((R u).1 - (R x).1)) *
                (dx * ((R v).2 - (R x).2) - dy * ((R v).1 - (R x).1))
          have h1 : ∀ a b c d e f g h : ℝ, a ^ 2 + b ^ 2 ≠ 0 →
              (a ^ 2 + b ^ 2) * (((2 * (c + ((e - c) * a + (f - d) * b) / (a ^ 2 + b ^ 2) * a) - e - g) ^ 2 +
                (2 * (d + ((e - c) * a + (f - d) * b) / (a ^ 2 + b ^ 2) * b) - f - h) ^ 2) -
                ((e - g) ^ 2 + (f - h) ^ 2)) =
              4 * (a * (h - d) - b * (g - c)) * (a * (f - d) - b * (e - c)) := by
            intro a b c d e f g h hab; field_simp [hab]; ring
          exact h1 dx dy (R x).1 (R x).2 (R v).1 (R v).2 (R u).1 (R u).2 hd2
        rw [hsq_eq, mul_zero] at halg
        have h1 := hR.2 x y u hxy hxu hyu
        have h2 := hR.2 x y v hxy hxv hyv
        have hprod0 : orientDet (R x) (R y) (R u) * orientDet (R x) (R y) (R v) = 0 := by linarith
        exact (mul_eq_zero.mp hprod0).elim h1 h2
      refine ⟨hεstar_ne, fun ε hε0 hne_star hε hreal => ?_⟩
      rcases hsim_excl ε hε hreal with ⟨Q, _, hQ_w, hQ_u⟩
      have hxy_pt : R x ≠ R y := fun h => hxy (hR.1 h)
      rcases pt2_eq_or_reflect_of_dist2_eq_two hxy_pt (hQ_w x hxu hxv) (hQ_w y hyu hyv) with h1 | h2
      · rw [h1, dist2_symm (R v) (R u)] at hQ_u
        have : ε = 0 := by linarith
        simp [this] at hε0
      · rw [h2, dist2_symm _ (R u)] at hQ_u
        exact hne_star (by dsimp only [εstar]; linarith)
    exact ⟨hε0, hpert_ok, htend, hN5, hN4⟩
  -- Deduce ¬ ClassConj1 E ∧ ¬ ClassConj2 E
  have hfail1 : ¬ ClassConj1 E := by
    intro hc1
    rcases hpart_bc P hP with ⟨⟨ε0, hε0, hε0_le⟩, hpert_ok, _, hN5, hN4⟩
    by_cases h5 : 5 ≤ N
    · have hhalf : ∀ w : Fin N, w ≠ u → w ≠ v →
          |ε0 / 2| < min (dist2 (P u) (P w) + dist2 (P v) (P w) - dist2 (P u) (P v))
                         (dist2 (P u) (P v) - |dist2 (P u) (P w) - dist2 (P v) (P w)|) := by
        intro w hwu hwv
        rw [abs_of_pos (by linarith)]
        linarith [hε0_le w hwu hwv]
      have hmem := (hpert_ok (ε0 / 2) hhalf).2
      exact hN5 h5 (ε0 / 2) (by rw [abs_of_pos (by linarith)]; linarith) hhalf
        (hc1 _ hmem.1 hmem.2)
    · have h4 : N = 4 := by omega
      let W := Finset.univ.filter (fun w : Fin N => w ≠ u ∧ w ≠ v)
      have hWcard : W.card = 2 := by
        have hunion : W = Finset.univ \ {u, v} := by ext w; simp [W]
        rw [hunion, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair huv]; omega
      rcases Finset.card_eq_two.mp hWcard with ⟨x, y, hxy, hWeq⟩
      have hx : x ≠ u ∧ x ≠ v := by
        have : x ∈ W := by rw [hWeq]; simp
        simpa [W] using this
      have hy : y ≠ u ∧ y ≠ v := by
        have : y ∈ W := by rw [hWeq]; simp
        simpa [W] using this
      have h4res := hN4 x y h4 hx.1 hx.2 hy.1 hy.2 hxy
      -- Pick ε = ε0 / 2 or ε = -ε0 / 2 avoiding εstar
      by_cases heq : ε0 / 2 = dist2 (P u) (reflectAcrossLine (P x) (P y) (P v)) - dist2 (P u) (P v)
      · have hne : -(ε0 / 2) ≠ dist2 (P u) (reflectAcrossLine (P x) (P y) (P v)) - dist2 (P u) (P v) := by
          linarith
        have hm : ∀ w : Fin N, w ≠ u → w ≠ v →
            |-(ε0 / 2)| < min (dist2 (P u) (P w) + dist2 (P v) (P w) - dist2 (P u) (P v))
                             (dist2 (P u) (P v) - |dist2 (P u) (P w) - dist2 (P v) (P w)|) := by
          intro w hwu hwv; rw [abs_neg, abs_of_pos (by linarith)]; linarith [hε0_le w hwu hwv]
        have hmem := (hpert_ok (-(ε0 / 2)) hm).2
        exact h4res.2 (-(ε0 / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) hne hm
          (hc1 _ hmem.1 hmem.2)
      · have hm : ∀ w : Fin N, w ≠ u → w ≠ v →
            |ε0 / 2| < min (dist2 (P u) (P w) + dist2 (P v) (P w) - dist2 (P u) (P v))
                           (dist2 (P u) (P v) - |dist2 (P u) (P w) - dist2 (P v) (P w)|) := by
          intro w hwu hwv; rw [abs_of_pos (by linarith)]; linarith [hε0_le w hwu hwv]
        have hmem := (hpert_ok (ε0 / 2) hm).2
        exact h4res.2 (ε0 / 2) (by rw [abs_of_pos (by linarith)]; linarith) heq hm
          (hc1 _ hmem.1 hmem.2)
  have hfail2 : ¬ ClassConj2 E := by
    intro hc2; apply hfail1
    intro θ haff hS
    have hmem : θ ∈ angleImage E := by rw [← hc2]; exact ⟨haff, hS⟩
    rcases hmem with ⟨Q, hQE, rfl⟩
    rcases hE with ⟨_, _, rfl⟩
    exact ⟨Q, hQE.1, rfl⟩
  exact ⟨hpart_a, hpart_bc, hfail1, hfail2⟩

/-! ### 3. Proposition 7 (Parabola Chains — General `m ≥ 3` Core) -/

/-- Position of base label `i : Fin m` in cut `c : Fin m`. -/
def chainPos (m : ℕ) (c : Fin m) (i : Fin m) : ℕ :=
  if c.val ≤ i.val then i.val - c.val else i.val + m - c.val

theorem chainPos_lt {m : ℕ} (c i : Fin m) : chainPos m c i < m := by
  unfold chainPos; split_ifs <;> omega

theorem chainPos_inj {m : ℕ} (c : Fin m) : Function.Injective (chainPos m c) := by
  intro i j hij
  unfold chainPos at hij
  apply Fin.ext
  split_ifs at hij <;> omega

set_option maxHeartbeats 600000 in
/-- General `m ≥ 3` core of Proposition 7: every parabola chain `Q^(c)` is a triangular
configuration, all `m` cuts lie in one equivalency class `E_N` and have pairwise distinct chirotopes,
consecutive cuts differ by a one-edge flip of `{c, m}`, and both conjectures fail for `E_N`. -/
theorem prop10_parabola_chains_general (m : ℕ) (hm : 3 ≤ m) :
    let E_N := equivClassOf (parabolaChain m ⟨0, by omega⟩)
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
        (chirotopeOf (parabolaChain m ⟨c, by omega⟩))
        (chirotopeOf (parabolaChain m ⟨c + 1, hc⟩))
        ⟨c, by omega⟩ (Fin.last m)) ∧
    ¬ ClassConj1 E_N ∧ ¬ ClassConj2 E_N := by
  let apex : Fin (m + 1) := Fin.last m
  -- Determinant formulas for base triples and apex triples
  have hbase_pt : ∀ (c : Fin m) (i : Fin m),
      parabolaChain m c i.castSucc =
        (2 * (chainPos m c i : ℝ), 4 * (chainPos m c i : ℝ) ^ 2) := by
    intro c i; unfold parabolaChain chainPos; simp [Fin.castSucc]
  have hapex_pt : ∀ (c : Fin m), parabolaChain m c apex = (1, -(10 * (m : ℝ) ^ 2)) := by
    intro c; unfold parabolaChain; simp [apex, Fin.last]
  have hdet_base : ∀ (c : Fin m) (i j k : Fin m),
      orientDet (parabolaChain m c i.castSucc) (parabolaChain m c j.castSucc) (parabolaChain m c k.castSucc) =
        8 * ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c j : ℝ)) := by
    intro c i j k; rw [hbase_pt, hbase_pt, hbase_pt]; unfold orientDet; ring
  have hdet_apex : ∀ (c : Fin m) (i j : Fin m),
      orientDet (parabolaChain m c apex) (parabolaChain m c i.castSucc) (parabolaChain m c j.castSucc) =
        ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) *
          (8 * (chainPos m c i : ℝ) * (chainPos m c j : ℝ) -
           4 * ((chainPos m c j : ℝ) + (chainPos m c i : ℝ)) - 20 * (m : ℝ) ^ 2) := by
    intro c i j; rw [hapex_pt, hbase_pt, hbase_pt]; unfold orientDet; ring
  have hbracket_neg : ∀ (c : Fin m) (i j : Fin m),
      8 * (chainPos m c i : ℝ) * (chainPos m c j : ℝ) -
      4 * ((chainPos m c j : ℝ) + (chainPos m c i : ℝ)) - 20 * (m : ℝ) ^ 2 < 0 := by
    intro c i j
    have hi : (chainPos m c i : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (chainPos_lt c i)
    have hj : (chainPos m c j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (chainPos_lt c j)
    have hi0 : (0 : ℝ) ≤ (chainPos m c i : ℝ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ (chainPos m c j : ℝ) := Nat.cast_nonneg _
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  -- Chirotope sign rules
  have hchi_apex : ∀ (c : Fin m) (i j : Fin m), i ≠ j →
      orientDet (parabolaChain m c apex) (parabolaChain m c i.castSucc) (parabolaChain m c j.castSucc) ≠ 0 ∧
      chirotopeOf (parabolaChain m c) apex i.castSucc j.castSucc =
        if chainPos m c i < chainPos m c j then -1 else 1 := by
    intro c i j hij
    rw [hdet_apex]
    have hne : chainPos m c i ≠ chainPos m c j := fun h => hij (chainPos_inj c h)
    have hbn := hbracket_neg c i j
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd_pos : 0 < (chainPos m c j : ℝ) - (chainPos m c i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      have hneg : ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) * _ < 0 := mul_neg_of_pos_of_neg hd_pos hbn
      refine ⟨ne_of_lt hneg, ?_⟩
      unfold chirotopeOf; rw [hdet_apex, signR_eq_neg_one_iff.mpr hneg]; simp [hlt]
    · have hd_neg : (chainPos m c j : ℝ) - (chainPos m c i : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr hgt)
      have hpos : 0 < ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) * _ := mul_pos_of_neg_of_neg hd_neg hbn
      refine ⟨ne_of_gt hpos, ?_⟩
      unfold chirotopeOf; rw [hdet_apex, signR_eq_one_iff.mpr hpos]; simp [not_lt_of_gt hgt]
  have hchi_base : ∀ (c : Fin m) (i j k : Fin m), i ≠ j → i ≠ k → j ≠ k →
      orientDet (parabolaChain m c i.castSucc) (parabolaChain m c j.castSucc) (parabolaChain m c k.castSucc) ≠ 0 ∧
      (chirotopeOf (parabolaChain m c) i.castSucc j.castSucc k.castSucc = 1 ↔
        (chainPos m c i < chainPos m c j ∧ chainPos m c j < chainPos m c k) ∨
        (chainPos m c j < chainPos m c k ∧ chainPos m c k < chainPos m c i) ∨
        (chainPos m c k < chainPos m c i ∧ chainPos m c i < chainPos m c j)) := by
    intro c i j k hij hik hjk
    have hij' : chainPos m c i ≠ chainPos m c j := fun h => hij (chainPos_inj c h)
    have hik' : chainPos m c i ≠ chainPos m c k := fun h => hik (chainPos_inj c h)
    have hjk' : chainPos m c j ≠ chainPos m c k := fun h => hjk (chainPos_inj c h)
    rw [hdet_base]
    have h1 : (chainPos m c j : ℝ) - (chainPos m c i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij'.symm)
    have h2 : (chainPos m c k : ℝ) - (chainPos m c i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik'.symm)
    have h3 : (chainPos m c k : ℝ) - (chainPos m c j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk'.symm)
    have hne : 8 * ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) *
        ((chainPos m c k : ℝ) - (chainPos m c i : ℝ)) *
        ((chainPos m c k : ℝ) - (chainPos m c j : ℝ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3
    refine ⟨hne, ?_⟩
    unfold chirotopeOf; rw [hdet_base, signR_eq_one_iff]
    rcases lt_or_gt_of_ne hij' with h1' | h1' <;>
    rcases lt_or_gt_of_ne hjk' with h2' | h2' <;>
    rcases lt_or_gt_of_ne hik' with h3' | h3'
    all_goals try omega
    · constructor <;> intro _
      · left; exact ⟨h1', h2'⟩
      · have a1 : 0 < (chainPos m c j : ℝ) - (chainPos m c i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h1')
        have a2 : 0 < (chainPos m c k : ℝ) - (chainPos m c i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h3')
        have a3 : 0 < (chainPos m c k : ℝ) - (chainPos m c j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h2')
        positivity
    · constructor <;> intro h
      · exfalso
        have a1 : 0 < (chainPos m c j : ℝ) - (chainPos m c i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h1')
        have a2 : 0 < (chainPos m c k : ℝ) - (chainPos m c i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h3')
        have a3 : (chainPos m c k : ℝ) - (chainPos m c j : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h2')
        have hneg : 8 * ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c j : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) a3
        linarith
      · omega
    · constructor <;> intro _
      · right; right; exact ⟨h3', h1'⟩
      · have a1 : 0 < (chainPos m c j : ℝ) - (chainPos m c i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h1')
        have a2 : (chainPos m c k : ℝ) - (chainPos m c i : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h3')
        have a3 : (chainPos m c k : ℝ) - (chainPos m c j : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h2')
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) a2) a3
    · constructor <;> intro h
      · exfalso
        have a1 : (chainPos m c j : ℝ) - (chainPos m c i : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h1')
        have a2 : 0 < (chainPos m c k : ℝ) - (chainPos m c i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h3')
        have a3 : 0 < (chainPos m c k : ℝ) - (chainPos m c j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h2')
        have hneg : 8 * ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c j : ℝ)) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) a1) a2) a3
        linarith
      · omega
    · constructor <;> intro _
      · right; left; exact ⟨h2', h3'⟩
      · have a1 : (chainPos m c j : ℝ) - (chainPos m c i : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h1')
        have a2 : (chainPos m c k : ℝ) - (chainPos m c i : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h3')
        have a3 : 0 < (chainPos m c k : ℝ) - (chainPos m c j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h2')
        exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) a1) a2) a3
    · constructor <;> intro h
      · exfalso
        have a1 : (chainPos m c j : ℝ) - (chainPos m c i : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h1')
        have a2 : (chainPos m c k : ℝ) - (chainPos m c i : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h3')
        have a3 : (chainPos m c k : ℝ) - (chainPos m c j : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr h2')
        have hneg : 8 * ((chainPos m c j : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c i : ℝ)) *
            ((chainPos m c k : ℝ) - (chainPos m c j : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) a1) a2) a3
        linarith
      · omega
  -- Every Q^(c) is a valid configuration
  have hcfg : ∀ c : Fin m, IsConfig (parabolaChain m c) := by
    intro c
    refine ⟨?_, ?_⟩
    · intro x y hxy
      revert hxy
      refine Fin.lastCases (motive := fun z => parabolaChain m c z = parabolaChain m c y → z = y) ?_ ?_ x
      · refine Fin.lastCases (motive := fun z => parabolaChain m c apex = parabolaChain m c z → apex = z)
            (fun _ => rfl) (fun j h2 => ?_) y
        rw [hapex_pt, hbase_pt] at h2
        have hy := congrArg Prod.snd h2
        have hnonneg : (0 : ℝ) ≤ 4 * (chainPos m c j : ℝ) ^ 2 := by positivity
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith
      · intro i
        refine Fin.lastCases (motive := fun z => parabolaChain m c i.castSucc = parabolaChain m c z → i.castSucc = z)
            (fun h2 => ?_) (fun j h2 => ?_) y
        · rw [hbase_pt, hapex_pt] at h2
          have hy := congrArg Prod.snd h2
          have hnonneg : (0 : ℝ) ≤ 4 * (chainPos m c i : ℝ) ^ 2 := by positivity
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          nlinarith
        · rw [hbase_pt, hbase_pt] at h2
          have hx := congrArg Prod.fst h2
          have heq : chainPos m c i = chainPos m c j := by exact_mod_cast (show (chainPos m c i : ℝ) = (chainPos m c j : ℝ) by linarith)
          exact congrArg Fin.castSucc (chainPos_inj c heq)
    · intro x y z hxy hxz hyz
      revert hxy hxz hyz
      refine Fin.lastCases (motive := fun w => w ≠ y → w ≠ z → y ≠ z → orientDet (parabolaChain m c w) (parabolaChain m c y) (parabolaChain m c z) ≠ 0)
          ?_ ?_ x
      · refine Fin.lastCases (motive := fun w => apex ≠ w → apex ≠ z → w ≠ z → orientDet (parabolaChain m c apex) (parabolaChain m c w) (parabolaChain m c z) ≠ 0)
            (fun h _ _ => absurd rfl h) (fun j _ => ?_) y
        refine Fin.lastCases (motive := fun w => apex ≠ w → j.castSucc ≠ w → orientDet (parabolaChain m c apex) (parabolaChain m c j.castSucc) (parabolaChain m c w) ≠ 0)
            (fun h _ => absurd rfl h) (fun k _ h4 => ?_) z
        exact (hchi_apex c j k (fun h => h4 (congrArg Fin.castSucc h))).1
      · intro i
        refine Fin.lastCases (motive := fun w => i.castSucc ≠ w → i.castSucc ≠ z → w ≠ z → orientDet (parabolaChain m c i.castSucc) (parabolaChain m c w) (parabolaChain m c z) ≠ 0)
            (fun _ => ?_) (fun j h3 => ?_) y
        · refine Fin.lastCases (motive := fun w => i.castSucc ≠ w → apex ≠ w → orientDet (parabolaChain m c i.castSucc) (parabolaChain m c apex) (parabolaChain m c w) ≠ 0)
              (fun _ h => absurd rfl h) (fun k h5 _ => ?_) z
          rw [orientDet_swap12]
          exact neg_ne_zero.mpr (hchi_apex c i k (fun h => h5 (congrArg Fin.castSucc h))).1
        · refine Fin.lastCases (motive := fun w => i.castSucc ≠ w → j.castSucc ≠ w → orientDet (parabolaChain m c i.castSucc) (parabolaChain m c j.castSucc) (parabolaChain m c w) ≠ 0)
              (fun _ _ => ?_) (fun k h5 h6 => ?_) z
          · rw [orientDet_cyc (parabolaChain m c apex) (parabolaChain m c i.castSucc) (parabolaChain m c j.castSucc)]
            exact (hchi_apex c i j (fun h => h3 (congrArg Fin.castSucc h))).1
          · exact (hchi_base c i j k (fun h => h3 (congrArg Fin.castSucc h))
              (fun h => h5 (congrArg Fin.castSucc h)) (fun h => h6 (congrArg Fin.castSucc h))).1
  -- Hull size = 3 (hull vertices are apex, pos 0 = c, pos m-1 = (c + m - 1) mod m)
  have hhull : ∀ c : Fin m, hullSize (parabolaChain m c) = 3 ∧
      (∀ j : Fin (m + 1), IsHullVertex (parabolaChain m c) j ↔
        parabolaChain m c j = (1, -(10 * (m : ℝ) ^ 2)) ∨
        parabolaChain m c j = (0, 0) ∨
        parabolaChain m c j = (2 * ((m : ℝ) - 1), 4 * ((m : ℝ) - 1) ^ 2)) := by
    intro c
    let v0 : Fin m := c
    let vm : Fin m := if c.val = 0 then ⟨m - 1, by omega⟩ else ⟨c.val - 1, by omega⟩
    have hp0 : chainPos m c v0 = 0 := by simp [chainPos, v0]
    have hpm : chainPos m c vm = m - 1 := by
      have hvm_val : vm.val = if c.val = 0 then m - 1 else c.val - 1 := by
        dsimp only [vm]; split_ifs <;> rfl
      unfold chainPos
      by_cases hc0 : c.val = 0
      · rw [if_pos hc0] at hvm_val; rw [hvm_val]; split_ifs <;> omega
      · rw [if_neg hc0] at hvm_val; rw [hvm_val]; split_ifs <;> omega
    have hv0m : v0 ≠ vm := by intro h; have := congrArg (chainPos m c) h; omega
    have fin_last_or : ∀ w : Fin (m + 1), w = apex ∨ ∃ i : Fin m, w = i.castSucc :=
      fun w => if h : w.val < m then Or.inr ⟨⟨w.val, h⟩, Fin.ext rfl⟩
        else Or.inl (Fin.ext (by simp [apex]; omega))
    have hverts : ∀ x : Fin (m + 1), IsHullVertex (parabolaChain m c) x ↔
        (x = apex ∨ x = v0.castSucc ∨ x = vm.castSucc) := by
      intro x
      constructor
      · intro hv
        by_contra hnot
        rcases fin_last_or x with rfl | ⟨i, rfl⟩
        · exact hnot (Or.inl rfl)
        · push Not at hnot
          have hi0' : i ≠ v0 := fun h => hnot.2.1 (congrArg Fin.castSucc h)
          have him' : i ≠ vm := fun h => hnot.2.2 (congrArg Fin.castSucc h)
          have hpi_gt : 0 < chainPos m c i := by
            have hne : chainPos m c i ≠ 0 := by rw [← hp0]; exact fun h => hi0' (chainPos_inj c h)
            omega
          have hpi_lt : chainPos m c i < m - 1 := by
            have hne : chainPos m c i ≠ m - 1 := by rw [← hpm]; exact fun h => him' (chainPos_inj c h)
            have hlt := chainPos_lt c i; omega
          apply (not_isHullVertex_iff (hcfg c) i.castSucc).mpr _ hv
          refine ⟨apex, v0.castSucc, vm.castSucc,
            Fin.castSucc_ne_last i |>.symm, fun h => hi0' (Fin.castSucc_injective m h).symm,
            fun h => him' (Fin.castSucc_injective m h).symm,
            Fin.castSucc_ne_last v0 |>.symm, Fin.castSucc_ne_last vm |>.symm,
            fun h => hv0m (Fin.castSucc_injective m h), ?_, ?_⟩
          · have h1 := (hchi_apex c v0 i hi0'.symm).2
            rw [hp0, if_pos hpi_gt] at h1
            have h2 : chirotopeOf (parabolaChain m c) v0.castSucc vm.castSucc i.castSucc = -1 := by
              have hne := (hchi_base c v0 vm i hv0m hi0'.symm him'.symm).1
              rcases signR_ne_zero hne with hpos | hneg
              · exfalso
                have hcyc := (hchi_base c v0 vm i hv0m hi0'.symm him'.symm).2.mp hpos
                omega
              · exact hneg
            rw [h1, h2]
          · have h2 : chirotopeOf (parabolaChain m c) v0.castSucc vm.castSucc i.castSucc = -1 := by
              have hne := (hchi_base c v0 vm i hv0m hi0'.symm him'.symm).1
              rcases signR_ne_zero hne with hpos | hneg
              · exfalso
                have hcyc := (hchi_base c v0 vm i hv0m hi0'.symm him'.symm).2.mp hpos
                omega
              · exact hneg
            have h3 : chirotopeOf (parabolaChain m c) vm.castSucc apex i.castSucc = -1 := by
              rw [chirotopeOf_swap12, chirotopeOf_swap23, neg_neg]
              have h3' := (hchi_apex c i vm him').2
              rw [hpm, if_pos hpi_lt] at h3'
              exact h3'
            rw [h2, h3]
      · rintro (rfl | rfl | rfl)
        · -- apex has strictly minimum y-coordinate (-10 m² < 0 ≤ 4 s²), so it's a hull vertex
          intro hmem
          have hsub : parabolaChain m c '' { j : Fin (m + 1) | j ≠ apex } ⊆ { p : Pt2 | 0 ≤ p.2 } := by
            rintro p ⟨j, hj, rfl⟩
            rcases fin_last_or j with rfl | ⟨i, rfl⟩
            · exact absurd rfl hj
            · rw [hbase_pt]; change (0 : ℝ) ≤ 4 * (chainPos m c i : ℝ) ^ 2; positivity
          have hconv : Convex ℝ { p : Pt2 | 0 ≤ p.2 } := by
            intro p hp q hq a b ha hb _; simp only [Set.mem_setOf_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
            nlinarith
          have hy := (convexHull_min hsub hconv hmem)
          simp only [Set.mem_setOf_eq, hapex_pt] at hy
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          nlinarith
        · -- v0 sits at (0, 0): every other point has x > 0 (either 2*s ≥ 2 or 1)!
          intro hmem
          have hsub : parabolaChain m c '' { j : Fin (m + 1) | j ≠ v0.castSucc } ⊆ { p : Pt2 | 1 ≤ p.1 } := by
            rintro p ⟨j, hj, rfl⟩
            rcases fin_last_or j with rfl | ⟨i, rfl⟩
            · rw [hapex_pt]; change (1 : ℝ) ≤ 1; linarith
            · rw [hbase_pt]
              have hi0 : i ≠ v0 := fun h => hj (congrArg Fin.castSucc h)
              have hge1 : 1 ≤ chainPos m c i := by
                have hne : chainPos m c i ≠ 0 := by rw [← hp0]; exact fun h => hi0 (chainPos_inj c h)
                omega
              have : (1 : ℝ) ≤ (chainPos m c i : ℝ) := by exact_mod_cast hge1
              change (1 : ℝ) ≤ 2 * (chainPos m c i : ℝ); linarith
          have hconv : Convex ℝ { p : Pt2 | 1 ≤ p.1 } := by
            intro p hp q hq a b ha hb hab; simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp hq ⊢
            nlinarith
          have hx := convexHull_min hsub hconv hmem
          simp only [Set.mem_setOf_eq, hbase_pt, hp0, Nat.cast_zero, mul_zero] at hx
          linarith
        · -- vm sits at (2(m-1), 4(m-1)²): every other point has x ≤ 2(m-2) < 2(m-1)!
          intro hmem
          have hsub : parabolaChain m c '' { j : Fin (m + 1) | j ≠ vm.castSucc } ⊆ { p : Pt2 | p.1 ≤ 2 * (m - 2 : ℝ) } := by
            rintro p ⟨j, hj, rfl⟩
            rcases fin_last_or j with rfl | ⟨i, rfl⟩
            · rw [hapex_pt]; have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              change (1 : ℝ) ≤ 2 * ((m : ℝ) - 2); linarith
            · rw [hbase_pt]
              have him' : i ≠ vm := fun h => hj (congrArg Fin.castSucc h)
              have hle : chainPos m c i ≤ m - 2 := by
                have hne : chainPos m c i ≠ m - 1 := by rw [← hpm]; exact fun h => him' (chainPos_inj c h)
                have hlt := chainPos_lt c i; omega
              have : (chainPos m c i : ℝ) ≤ (m : ℝ) - 2 := by
                have h1 : (chainPos m c i : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hle
                rw [Nat.cast_sub (by omega)] at h1; simpa using h1
              change 2 * (chainPos m c i : ℝ) ≤ 2 * ((m : ℝ) - 2); linarith
          have hconv : Convex ℝ { p : Pt2 | p.1 ≤ 2 * ((m : ℝ) - 2) } := by
            intro p hp q hq a b ha hb hab; simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp hq ⊢
            nlinarith
          have hx := convexHull_min hsub hconv hmem
          simp only [Set.mem_setOf_eq, hbase_pt, hpm] at hx
          rw [Nat.cast_sub (by omega)] at hx; push_cast at hx; linarith
    classical
    refine ⟨?_, fun j => ?_⟩
    · unfold hullSize
      have hfeq : @Finset.filter (Fin (m + 1)) (fun i => IsHullVertex (parabolaChain m c) i)
          (Classical.decPred _) Finset.univ = {apex, v0.castSucc, vm.castSucc} := by
        ext x; simp [hverts]
      rw [hfeq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Fin.castSucc_injective m |>.ne hv0m]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Fin.castSucc_ne_last v0).symm, (Fin.castSucc_ne_last vm).symm⟩
    · rw [hverts]
      have hv0_pt : parabolaChain m c v0.castSucc = (0, 0) := by
        rw [hbase_pt, hp0]; simp
      have hvm_pt : parabolaChain m c vm.castSucc = (2 * ((m : ℝ) - 1), 4 * ((m : ℝ) - 1) ^ 2) := by
        rw [hbase_pt, hpm, Nat.cast_sub (by omega)]; push_cast; rfl
      rw [← hapex_pt c, ← hv0_pt, ← hvm_pt,
          (hcfg c).1.eq_iff, (hcfg c).1.eq_iff, (hcfg c).1.eq_iff]
  -- Consecutive cuts differ by one-edge flip of {c, apex}
  have hflip_step : ∀ (c : ℕ) (hc : c + 1 < m),
      DiffersByEdgeFlip
        (chirotopeOf (parabolaChain m ⟨c, by omega⟩))
        (chirotopeOf (parabolaChain m ⟨c + 1, hc⟩))
        ⟨c, by omega⟩ apex := by
    intro c hc
    let c0 : Fin m := ⟨c, by omega⟩
    let c1 : Fin m := ⟨c + 1, hc⟩
    have hpos_shift : ∀ i : Fin m,
        (i = c0 → chainPos m c0 i = 0 ∧ chainPos m c1 i = m - 1) ∧
        (i ≠ c0 → chainPos m c1 i = chainPos m c0 i - 1 ∧ 1 ≤ chainPos m c0 i) := by
      intro i
      constructor
      · rintro rfl; unfold chainPos; dsimp only [c0, c1]; split_ifs <;> omega
      · intro hne; unfold chainPos; dsimp only [c0, c1]
        have hne' : i.val ≠ c := fun h => hne (Fin.ext h)
        split_ifs <;> omega
    refine ⟨Fin.castSucc_ne_last c0, fun x y z hxy hxz hyz => ?_⟩
    -- Case split on whether apex is among {x, y, z}
    have hbase_same : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
        chirotopeOf (parabolaChain m c1) i.castSucc j.castSucc k.castSucc =
        chirotopeOf (parabolaChain m c0) i.castSucc j.castSucc k.castSucc := by
      intro i j k hij hik hjk
      have h1 := (hchi_base c0 i j k hij hik hjk).2
      have h2 := (hchi_base c1 i j k hij hik hjk).2
      have hcyc_eq : ((chainPos m c1 i < chainPos m c1 j ∧ chainPos m c1 j < chainPos m c1 k) ∨
          (chainPos m c1 j < chainPos m c1 k ∧ chainPos m c1 k < chainPos m c1 i) ∨
          (chainPos m c1 k < chainPos m c1 i ∧ chainPos m c1 i < chainPos m c1 j)) ↔
          ((chainPos m c0 i < chainPos m c0 j ∧ chainPos m c0 j < chainPos m c0 k) ∨
          (chainPos m c0 j < chainPos m c0 k ∧ chainPos m c0 k < chainPos m c0 i) ∨
          (chainPos m c0 k < chainPos m c0 i ∧ chainPos m c0 i < chainPos m c0 j)) := by
        by_cases hi : i = c0
        · have hj : j ≠ c0 := fun h => hij (hi.trans h.symm)
          have hk : k ≠ c0 := fun h => hik (hi.trans h.symm)
          have pi := (hpos_shift i).1 hi
          have pj := (hpos_shift j).2 hj
          have pk := (hpos_shift k).2 hk
          have hjlt := chainPos_lt c0 j; have hklt := chainPos_lt c0 k
          omega
        · by_cases hj : j = c0
          · have hk : k ≠ c0 := fun h => hjk (hj.trans h.symm)
            have pi := (hpos_shift i).2 hi
            have pj := (hpos_shift j).1 hj
            have pk := (hpos_shift k).2 hk
            have hilt := chainPos_lt c0 i; have hklt := chainPos_lt c0 k
            omega
          · by_cases hk : k = c0
            · have pi := (hpos_shift i).2 hi
              have pj := (hpos_shift j).2 hj
              have pk := (hpos_shift k).1 hk
              have hilt := chainPos_lt c0 i; have hjlt := chainPos_lt c0 j
              omega
            · have pi := (hpos_shift i).2 hi
              have pj := (hpos_shift j).2 hj
              have pk := (hpos_shift k).2 hk
              omega
      rcases signR_ne_zero (hchi_base c0 i j k hij hik hjk).1 with hs0 | hs0 <;>
      rcases signR_ne_zero (hchi_base c1 i j k hij hik hjk).1 with hs1 | hs1
      · exact hs1.trans hs0.symm
      · exfalso
        have hpos1 : chirotopeOf (parabolaChain m c1) i.castSucc j.castSucc k.castSucc = 1 :=
          h2.mpr (hcyc_eq.mpr (h1.mp hs0))
        have hneg1 : chirotopeOf (parabolaChain m c1) i.castSucc j.castSucc k.castSucc = -1 := hs1
        omega
      · exfalso
        have hpos0 : chirotopeOf (parabolaChain m c0) i.castSucc j.castSucc k.castSucc = 1 :=
          h1.mpr (hcyc_eq.mp (h2.mp hs1))
        have hneg0 : chirotopeOf (parabolaChain m c0) i.castSucc j.castSucc k.castSucc = -1 := hs0
        omega
      · exact hs1.trans hs0.symm
    have hapex_change : ∀ i j : Fin m, i ≠ j →
        if i = c0 ∨ j = c0 then
          chirotopeOf (parabolaChain m c1) apex i.castSucc j.castSucc =
            -chirotopeOf (parabolaChain m c0) apex i.castSucc j.castSucc
        else
          chirotopeOf (parabolaChain m c1) apex i.castSucc j.castSucc =
            chirotopeOf (parabolaChain m c0) apex i.castSucc j.castSucc := by
      intro i j hij
      rw [(hchi_apex c0 i j hij).2, (hchi_apex c1 i j hij).2]
      by_cases hi : i = c0
      · rw [if_pos (Or.inl hi)]
        have hj : j ≠ c0 := fun h => hij (hi.trans h.symm)
        rcases (hpos_shift i).1 hi with ⟨pi0, pi1⟩
        rcases (hpos_shift j).2 hj with ⟨pj1, pj2⟩
        have hlt := chainPos_lt c0 j
        rw [if_neg (by omega), if_pos (by omega)]; norm_num
      · by_cases hj : j = c0
        · rw [if_pos (Or.inr hj)]
          rcases (hpos_shift i).2 hi with ⟨pi1, pi2⟩
          rcases (hpos_shift j).1 hj with ⟨pj0, pj1⟩
          have hlt := chainPos_lt c0 i
          rw [if_pos (by omega), if_neg (by omega)]
        · rw [if_neg (by tauto)]
          rcases (hpos_shift i).2 hi with ⟨pi1, pi2⟩
          rcases (hpos_shift j).2 hj with ⟨pj1, pj2⟩
          by_cases hlt : chainPos m c0 i < chainPos m c0 j
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
    -- Reduce general (x, y, z) to base or apex cases
    have hcast_eq : ∀ i : Fin m, (⟨c, by omega⟩ : Fin (m + 1)) = i.castSucc ↔ i = c0 := by
      intro i; simp [c0, Fin.ext_iff]; exact eq_comm
    have fin_last_or : ∀ w : Fin (m + 1), w = apex ∨ ∃ i : Fin m, w = i.castSucc :=
      fun w => if h : w.val < m then Or.inr ⟨⟨w.val, h⟩, Fin.ext rfl⟩
        else Or.inl (Fin.ext (by simp [apex]; omega))
    have hne_a : (⟨c, by omega⟩ : Fin (m + 1)) ≠ apex := Fin.castSucc_ne_last c0
    rcases fin_last_or x with rfl | ⟨i, rfl⟩
    · rcases fin_last_or y with rfl | ⟨j, rfl⟩
      · exact absurd rfl hxy
      · rcases fin_last_or z with rfl | ⟨k, rfl⟩
        · exact absurd rfl hxz
        · have ha := hapex_change j k (fun h => hyz (congrArg Fin.castSucc h))
          simpa [hne_a, hcast_eq] using ha
    · rcases fin_last_or y with rfl | ⟨j, rfl⟩
      · rcases fin_last_or z with rfl | ⟨k, rfl⟩
        · exact absurd rfl hyz
        · have ha := hapex_change i k (fun h => hxz (congrArg Fin.castSucc h))
          have hcond_iff : (((⟨c, by omega⟩ : Fin (m + 1)) = i.castSucc ∨ (⟨c, by omega⟩ : Fin (m + 1)) = apex ∨
              (⟨c, by omega⟩ : Fin (m + 1)) = k.castSucc) ∧ (apex = i.castSucc ∨ apex = apex ∨ apex = k.castSucc)) ↔
              (i = c0 ∨ k = c0) := by
            simp [hne_a, hcast_eq]
          rw [chirotopeOf_swap12 (parabolaChain m c1) apex i.castSucc k.castSucc,
              chirotopeOf_swap12 (parabolaChain m c0) apex i.castSucc k.castSucc]
          by_cases hc' : i = c0 ∨ k = c0
          · rw [if_pos (hcond_iff.mpr hc')]; rw [if_pos hc'] at ha; rw [ha]
          · rw [if_neg (fun h => hc' (hcond_iff.mp h))]; rw [if_neg hc'] at ha; rw [ha]
      · rcases fin_last_or z with rfl | ⟨k, rfl⟩
        · have ha := hapex_change i j (fun h => hxy (congrArg Fin.castSucc h))
          have hcond_iff : (((⟨c, by omega⟩ : Fin (m + 1)) = i.castSucc ∨ (⟨c, by omega⟩ : Fin (m + 1)) = j.castSucc ∨
              (⟨c, by omega⟩ : Fin (m + 1)) = apex) ∧ (apex = i.castSucc ∨ apex = j.castSucc ∨ apex = apex)) ↔
              (i = c0 ∨ j = c0) := by
            simp [hne_a, hcast_eq]
          rw [chirotopeOf_cyc (parabolaChain m c1) apex i.castSucc j.castSucc,
              chirotopeOf_cyc (parabolaChain m c0) apex i.castSucc j.castSucc]
          by_cases hc' : i = c0 ∨ j = c0
          · rw [if_pos (hcond_iff.mpr hc')]; rw [if_pos hc'] at ha; exact ha
          · rw [if_neg (fun h => hc' (hcond_iff.mp h))]; rw [if_neg hc'] at ha; exact ha
        · have hna : ¬ (apex = i.castSucc ∨ apex = j.castSucc ∨ apex = k.castSucc) := by
            rintro (h | h | h)
            · exact (Fin.castSucc_ne_last i).symm h
            · exact (Fin.castSucc_ne_last j).symm h
            · exact (Fin.castSucc_ne_last k).symm h
          rw [if_neg (fun h => hna h.2)]
          exact hbase_same i j k (fun h => hxy (congrArg Fin.castSucc h))
            (fun h => hxz (congrArg Fin.castSucc h)) (fun h => hyz (congrArg Fin.castSucc h))
  -- Consecutive cuts have the same radial system
  have hrad_step : ∀ (c : ℕ) (hc : c + 1 < m),
      SameRadialSystem (parabolaChain m ⟨c, by omega⟩) (parabolaChain m ⟨c + 1, hc⟩) := by
    intro c hc
    let c0 : Fin m := ⟨c, by omega⟩
    let c1 : Fin m := ⟨c + 1, hc⟩
    have hf := hflip_step c hc
    rw [sameRadialSystem_iff_majority (hcfg c0) (hcfg c1)]
    intro i j k l hij hik hil hjk hjl hkl
    set χ0 := chirotopeOf (parabolaChain m c0)
    set χ1 := chirotopeOf (parabolaChain m c1)
    let u : Fin (m + 1) := c0.castSucc
    have hu_pos : chainPos m c0 c0 = 0 := by simp [chainPos]
    -- Helper: check majority unchanged across all 4 cases
    have hflip_tri : ∀ a b d : Fin (m + 1), a ≠ b → a ≠ d → b ≠ d →
        χ1 a b d = if (u = a ∨ u = b ∨ u = d) ∧ (apex = a ∨ apex = b ∨ apex = d) then -χ0 a b d else χ0 a b d := by
      intro a b d hab had hbd
      have h := hf.2 a b d hab had hbd
      change if (u = a ∨ u = b ∨ u = d) ∧ (apex = a ∨ apex = b ∨ apex = d)
        then χ1 a b d = -χ0 a b d else χ1 a b d = χ0 a b d at h
      split_ifs at h ⊢ <;> exact h
    by_cases hboth : (u ∈ ({i, j, k, l} : Finset (Fin (m + 1)))) ∧ (apex ∈ ({i, j, k, l} : Finset (Fin (m + 1))))
    · -- Either i = apex, i = u, or i is a base label h ≠ u with {u, apex} ⊆ {j, k, l}
      have hcase_sum : (0 < χ0 i j k + χ0 i k l + χ0 i l j ↔ 0 < χ1 i j k + χ1 i k l + χ1 i l j) := by
        rw [hflip_tri i j k hij hik hjk, hflip_tri i k l hik hil hkl, hflip_tri i l j hil hij hjl.symm]
        by_cases hia : i = apex
        · subst hia
          -- One of j, k, l equals u; the two terms containing u have opposite signs in χ0!
          have hu_in : u = j ∨ u = k ∨ u = l := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hboth
            rcases hboth.1 with h | h | h | h
            · exact absurd h (Fin.castSucc_ne_last c0)
            · left; exact h
            · right; left; exact h
            · right; right; exact h
          have hsign_u : ∀ w : Fin (m + 1), w ≠ apex → w ≠ u → χ0 apex u w = -1 := by
            intro w
            refine Fin.lastCases (motive := fun z => z ≠ apex → z ≠ u → χ0 apex u z = -1)
                (fun h _ => absurd rfl h) (fun wb _ hwb => ?_) w
            have hne : c0 ≠ wb := fun h => hwb (congrArg Fin.castSucc h).symm
            have h := (hchi_apex c0 c0 wb hne).2
            have hpos : 0 < chainPos m c0 wb := by
              have : chainPos m c0 wb ≠ 0 := by rw [← hu_pos]; exact fun e => hne (chainPos_inj c0 e.symm)
              omega
            simpa [χ0, u, hu_pos, hpos] using h
          rcases hu_in with rfl | rfl | rfl
          · have h1 := hsign_u k hik.symm hjk.symm
            have h2 : χ0 apex l u = 1 := by
              change chirotopeOf (parabolaChain m c0) apex l u = 1
              rw [chirotopeOf_swap23]; change -χ0 apex u l = 1; rw [hsign_u l hil.symm hjl.symm]; norm_num
            have hnu1 : ¬ (u = apex ∨ u = k ∨ u = l) := by
              rintro (h | h | h); exact Fin.castSucc_ne_last c0 h; exact hjk h; exact hjl h
            simp only [true_or, or_true, and_true, hnu1, false_and, ↓reduceIte, h1, h2]
            omega
          · have h1 := hsign_u l hil.symm hkl.symm
            have h2 : χ0 apex j u = 1 := by
              change chirotopeOf (parabolaChain m c0) apex j u = 1
              rw [chirotopeOf_swap23]; change -χ0 apex u j = 1; rw [hsign_u j hij.symm hjk]; norm_num
            have hnu1 : ¬ (u = apex ∨ u = l ∨ u = j) := by
              rintro (h | h | h); exact Fin.castSucc_ne_last c0 h; exact hkl h; exact hjk.symm h
            simp only [true_or, or_true, and_true, hnu1, false_and, ↓reduceIte, h1, h2]
            omega
          · have h1 := hsign_u j hij.symm hjl
            have h2 : χ0 apex k u = 1 := by
              change chirotopeOf (parabolaChain m c0) apex k u = 1
              rw [chirotopeOf_swap23]; change -χ0 apex u k = 1; rw [hsign_u k hik.symm hkl]; norm_num
            have hnu1 : ¬ (u = apex ∨ u = j ∨ u = k) := by
              rintro (h | h | h); exact Fin.castSucc_ne_last c0 h; exact hjl.symm h; exact hkl.symm h
            simp only [true_or, or_true, and_true, hnu1, false_and, ↓reduceIte, h1, h2]
            omega
        · by_cases hiu : i = u
          · subst hiu
            have ha_in : apex = j ∨ apex = k ∨ apex = l := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hboth
              rcases hboth.2 with h | h | h | h
              · exact absurd h.symm (Fin.castSucc_ne_last c0)
              · left; exact h
              · right; left; exact h
              · right; right; exact h
            have hsign_a : ∀ w : Fin (m + 1), w ≠ apex → w ≠ u → χ0 u apex w = 1 := by
              intro w
              refine Fin.lastCases (motive := fun z => z ≠ apex → z ≠ u → χ0 u apex z = 1)
                  (fun h _ => absurd rfl h) (fun wb _ hwb => ?_) w
              have hne : c0 ≠ wb := fun h => hwb (congrArg Fin.castSucc h).symm
              have h := (hchi_apex c0 c0 wb hne).2
              have hpos : 0 < chainPos m c0 wb := by
                have : chainPos m c0 wb ≠ 0 := by rw [← hu_pos]; exact fun e => hne (chainPos_inj c0 e.symm)
                omega
              have h1 : χ0 apex u wb.castSucc = -1 := by simpa [χ0, u, hu_pos, hpos] using h
              change chirotopeOf (parabolaChain m c0) u apex wb.castSucc = 1
              rw [chirotopeOf_swap12]; change -χ0 apex u wb.castSucc = 1; rw [h1]; norm_num
            rcases ha_in with rfl | rfl | rfl
            · have h1 := hsign_a k hjk.symm hik.symm
              have h2 : χ0 u l apex = -1 := by
                change chirotopeOf (parabolaChain m c0) u l apex = -1
                rw [chirotopeOf_swap23]; change -χ0 u apex l = -1; rw [hsign_a l hjl.symm hil.symm]
              have hna : ¬ (apex = u ∨ apex = k ∨ apex = l) := by
                rintro (h | h | h); exact (Fin.castSucc_ne_last c0).symm h; exact hjk h; exact hjl h
              simp only [true_or, or_true, true_and, hna, and_false, ↓reduceIte, h1, h2]
              omega
            · have h1 := hsign_a l hkl.symm hil.symm
              have h2 : χ0 u j apex = -1 := by
                change chirotopeOf (parabolaChain m c0) u j apex = -1
                rw [chirotopeOf_swap23]; change -χ0 u apex j = -1; rw [hsign_a j hjk hij.symm]
              have hna : ¬ (apex = u ∨ apex = l ∨ apex = j) := by
                rintro (h | h | h); exact (Fin.castSucc_ne_last c0).symm h; exact hkl h; exact hjk.symm h
              simp only [true_or, or_true, true_and, hna, and_false, ↓reduceIte, h1, h2]
              omega
            · have h1 := hsign_a j hjl hij.symm
              have h2 : χ0 u k apex = -1 := by
                change chirotopeOf (parabolaChain m c0) u k apex = -1
                rw [chirotopeOf_swap23]; change -χ0 u apex k = -1; rw [hsign_a k hkl hik.symm]
              have hna : ¬ (apex = u ∨ apex = j ∨ apex = k) := by
                rintro (h | h | h); exact (Fin.castSucc_ne_last c0).symm h; exact hjl.symm h; exact hkl.symm h
              simp only [true_or, or_true, true_and, hna, and_false, ↓reduceIte, h1, h2]
              omega
          · -- i is a base label h ≠ u, and {u, apex} ⊆ {j, k, l}; only ONE of the three terms flips,
            -- and the other two agree!
            have hagree : ∀ (hb lb : Fin m), hb ≠ c0 → lb ≠ c0 → hb ≠ lb →
                χ0 hb.castSucc u lb.castSucc = χ0 hb.castSucc lb.castSucc apex := by
              intro hb lb hbc lbc hhl
              have h1 : χ0 hb.castSucc lb.castSucc apex = if chainPos m c0 hb < chainPos m c0 lb then -1 else 1 := by
                change chirotopeOf (parabolaChain m c0) hb.castSucc lb.castSucc apex = _
                rw [chirotopeOf_cyc (parabolaChain m c0) apex hb.castSucc lb.castSucc]
                exact (hchi_apex c0 hb lb hhl).2
              have h2 : χ0 hb.castSucc u lb.castSucc = if chainPos m c0 hb < chainPos m c0 lb then -1 else 1 := by
                have hb_pos : 0 < chainPos m c0 hb := by
                  have : chainPos m c0 hb ≠ 0 := by rw [← hu_pos]; exact fun e => hbc (chainPos_inj c0 e)
                  omega
                have hl_pos : 0 < chainPos m c0 lb := by
                  have : chainPos m c0 lb ≠ 0 := by rw [← hu_pos]; exact fun e => lbc (chainPos_inj c0 e)
                  omega
                have hne_det := (hchi_base c0 hb c0 lb hbc hhl lbc.symm).1
                have hiff := (hchi_base c0 hb c0 lb hbc hhl lbc.symm).2
                rcases lt_or_gt_of_ne (fun e => hhl (chainPos_inj c0 e)) with hlt | hgt
                · rw [if_pos hlt]
                  rcases signR_ne_zero hne_det with hpos | hneg
                  · exfalso; have := hiff.mp hpos; omega
                  · exact hneg
                · rw [if_neg (not_lt_of_gt hgt)]
                  rw [← hu_pos] at hl_pos
                  exact hiff.mpr (Or.inr (Or.inl ⟨hl_pos, hgt⟩))
              rw [h1, h2]
            have hagree_rev : ∀ (hb lb : Fin m), hb ≠ c0 → lb ≠ c0 → hb ≠ lb →
                χ0 hb.castSucc apex lb.castSucc = χ0 hb.castSucc lb.castSucc u := by
              intro hb lb hbc lbc hhl
              have h := hagree hb lb hbc lbc hhl
              change chirotopeOf (parabolaChain m c0) hb.castSucc apex lb.castSucc =
                chirotopeOf (parabolaChain m c0) hb.castSucc lb.castSucc u
              rw [chirotopeOf_swap23 (parabolaChain m c0) hb.castSucc lb.castSucc apex,
                  chirotopeOf_swap23 (parabolaChain m c0) hb.castSucc u lb.castSucc]
              change -χ0 hb.castSucc lb.castSucc apex = -χ0 hb.castSucc u lb.castSucc
              rw [h]
            have fin_last_or : ∀ w : Fin (m + 1), w = apex ∨ ∃ x : Fin m, w = x.castSucc :=
              fun w => if h : w.val < m then Or.inr ⟨⟨w.val, h⟩, Fin.ext rfl⟩
                else Or.inl (Fin.ext (by simp [apex]; omega))
            rcases fin_last_or i with rfl | ⟨hb, rfl⟩
            · exact absurd rfl hia
            · have hbc : hb ≠ c0 := fun h => hiu (congrArg Fin.castSucc h)
              have hbu : hb.castSucc ≠ u := hiu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hboth
              have hu_in : u = j ∨ u = k ∨ u = l := by rcases hboth.1 with h | h | h | h; exact absurd h.symm hbu; tauto; tauto; tauto
              have ha_in : apex = j ∨ apex = k ∨ apex = l := by rcases hboth.2 with h | h | h | h; exact absurd h.symm hia; tauto; tauto; tauto
              have hpm : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (0 < a + a + b ↔ 0 < a + a + -b) := by
                intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
              -- Handle the six orderings of (u, apex, third) at (j, k, l) by reducing each to one of
              -- the two equivalences in hcyc_one.
              have hbase_maj : ∀ (x y z : Fin (m + 1)),
                  (u = x ∨ u = y ∨ u = z) → (apex = x ∨ apex = y ∨ apex = z) →
                  hb.castSucc ≠ x → hb.castSucc ≠ y → hb.castSucc ≠ z →
                  x ≠ y → x ≠ z → y ≠ z →
                  (0 < χ0 hb.castSucc x y + χ0 hb.castSucc y z + χ0 hb.castSucc z x ↔
                   0 < (if (u = hb.castSucc ∨ u = x ∨ u = y) ∧ (apex = hb.castSucc ∨ apex = x ∨ apex = y)
                        then -χ0 hb.castSucc x y else χ0 hb.castSucc x y) +
                       (if (u = hb.castSucc ∨ u = y ∨ u = z) ∧ (apex = hb.castSucc ∨ apex = y ∨ apex = z)
                        then -χ0 hb.castSucc y z else χ0 hb.castSucc y z) +
                       (if (u = hb.castSucc ∨ u = z ∨ u = x) ∧ (apex = hb.castSucc ∨ apex = z ∨ apex = x)
                        then -χ0 hb.castSucc z x else χ0 hb.castSucc z x)) := by
                have hcyc_one : ∀ (lb : Fin m), lb ≠ c0 → hb ≠ lb →
                    (0 < χ0 hb.castSucc u apex + χ0 hb.castSucc apex lb.castSucc + χ0 hb.castSucc lb.castSucc u ↔
                     0 < -χ0 hb.castSucc u apex + χ0 hb.castSucc apex lb.castSucc + χ0 hb.castSucc lb.castSucc u) ∧
                    (0 < χ0 hb.castSucc apex u + χ0 hb.castSucc u lb.castSucc + χ0 hb.castSucc lb.castSucc apex ↔
                     0 < -χ0 hb.castSucc apex u + χ0 hb.castSucc u lb.castSucc + χ0 hb.castSucc lb.castSucc apex) := by
                  intro lb hlbc hhl
                  constructor
                  · rw [hagree_rev hb lb hbc hlbc hhl]
                    have hs1 := (chirotopeOf_isAltSign (hcfg c0)).1 hb.castSucc lb.castSucc u
                      (fun h => hhl (Fin.castSucc_injective m h)) hbu (fun h => hlbc (Fin.castSucc_injective m h))
                    have hs2 := (chirotopeOf_isAltSign (hcfg c0)).1 hb.castSucc u apex hbu hia (Fin.castSucc_ne_last c0)
                    have := hpm (χ0 hb.castSucc lb.castSucc u) (χ0 hb.castSucc u apex) hs1 hs2
                    omega
                  · rw [hagree hb lb hbc hlbc hhl]
                    have hs1 := (chirotopeOf_isAltSign (hcfg c0)).1 hb.castSucc lb.castSucc apex
                      (fun h => hhl (Fin.castSucc_injective m h)) hia (Fin.castSucc_ne_last lb)
                    have hs2 := (chirotopeOf_isAltSign (hcfg c0)).1 hb.castSucc apex u hia hbu (Fin.castSucc_ne_last c0).symm
                    have := hpm (χ0 hb.castSucc lb.castSucc apex) (χ0 hb.castSucc apex u) hs1 hs2
                    omega
                intro x y z hux hax hbx hby hbz hxy hxz hyz
                have hne_ua : u ≠ apex := Fin.castSucc_ne_last c0
                have hne_ba : hb.castSucc ≠ apex := Fin.castSucc_ne_last hb
                have hne_bu : hb.castSucc ≠ u := hbu
                rcases hux with rfl | rfl | rfl <;> rcases hax with h | h | h
                · exact absurd h hne_ua.symm
                · subst h
                  rcases fin_last_or z with rfl | ⟨lb, rfl⟩
                  · exact absurd rfl hyz
                  · have hlbc : lb ≠ c0 := fun h => hxz (congrArg Fin.castSucc h).symm
                    have hhl : hb ≠ lb := fun h => hbz (congrArg Fin.castSucc h)
                    have hnf1 : ¬ ((u = hb.castSucc ∨ u = apex ∨ u = lb.castSucc) ∧ (apex = hb.castSucc ∨ apex = apex ∨ apex = lb.castSucc)) := by
                      rintro ⟨h | h | h, _⟩; exact hne_bu h.symm; exact hne_ua h; exact hxz h
                    have hnf2 : ¬ ((u = hb.castSucc ∨ u = lb.castSucc ∨ u = u) ∧ (apex = hb.castSucc ∨ apex = lb.castSucc ∨ apex = u)) := by
                      rintro ⟨_, h | h | h⟩; exact hne_ba h.symm; exact (Fin.castSucc_ne_last lb).symm h; exact hne_ua.symm h
                    rw [if_pos ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, if_neg hnf1, if_neg hnf2]
                    exact (hcyc_one lb hlbc hhl).1
                · subst h
                  rcases fin_last_or y with rfl | ⟨lb, rfl⟩
                  · exact absurd rfl hyz
                  · have hlbc : lb ≠ c0 := fun h => hxy (congrArg Fin.castSucc h).symm
                    have hhl : hb ≠ lb := fun h => hby (congrArg Fin.castSucc h)
                    have hnf1 : ¬ ((u = hb.castSucc ∨ u = u ∨ u = lb.castSucc) ∧ (apex = hb.castSucc ∨ apex = u ∨ apex = lb.castSucc)) := by
                      rintro ⟨_, h | h | h⟩; exact hne_ba h.symm; exact hne_ua.symm h; exact (Fin.castSucc_ne_last lb).symm h
                    have hnf2 : ¬ ((u = hb.castSucc ∨ u = lb.castSucc ∨ u = apex) ∧ (apex = hb.castSucc ∨ apex = lb.castSucc ∨ apex = apex)) := by
                      rintro ⟨h | h | h, _⟩; exact hne_bu h.symm; exact hxy h; exact hne_ua h
                    rw [if_neg hnf1, if_neg hnf2, if_pos ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩]
                    have := (hcyc_one lb hlbc hhl).2; omega
                · subst h
                  rcases fin_last_or z with rfl | ⟨lb, rfl⟩
                  · exact absurd rfl hxz
                  · have hlbc : lb ≠ c0 := fun h => hyz (congrArg Fin.castSucc h).symm
                    have hhl : hb ≠ lb := fun h => hbz (congrArg Fin.castSucc h)
                    have hnf1 : ¬ ((u = hb.castSucc ∨ u = u ∨ u = lb.castSucc) ∧ (apex = hb.castSucc ∨ apex = u ∨ apex = lb.castSucc)) := by
                      rintro ⟨_, h | h | h⟩; exact hne_ba h.symm; exact hne_ua.symm h; exact (Fin.castSucc_ne_last lb).symm h
                    have hnf2 : ¬ ((u = hb.castSucc ∨ u = lb.castSucc ∨ u = apex) ∧ (apex = hb.castSucc ∨ apex = lb.castSucc ∨ apex = apex)) := by
                      rintro ⟨h | h | h, _⟩; exact hne_bu h.symm; exact hyz h; exact hne_ua h
                    rw [if_pos ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩, if_neg hnf1, if_neg hnf2]
                    exact (hcyc_one lb hlbc hhl).2
                · exact absurd h hne_ua.symm
                · subst h
                  rcases fin_last_or x with rfl | ⟨lb, rfl⟩
                  · exact absurd rfl hxz
                  · have hlbc : lb ≠ c0 := fun h => hxy (congrArg Fin.castSucc h)
                    have hhl : hb ≠ lb := fun h => hbx (congrArg Fin.castSucc h)
                    have hnf1 : ¬ ((u = hb.castSucc ∨ u = lb.castSucc ∨ u = u) ∧ (apex = hb.castSucc ∨ apex = lb.castSucc ∨ apex = u)) := by
                      rintro ⟨_, h | h | h⟩; exact hne_ba h.symm; exact (Fin.castSucc_ne_last lb).symm h; exact hne_ua.symm h
                    have hnf2 : ¬ ((u = hb.castSucc ∨ u = apex ∨ u = lb.castSucc) ∧ (apex = hb.castSucc ∨ apex = apex ∨ apex = lb.castSucc)) := by
                      rintro ⟨h | h | h, _⟩; exact hne_bu h.symm; exact hne_ua h; exact hxy h.symm
                    rw [if_neg hnf1, if_pos ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, if_neg hnf2]
                    have := (hcyc_one lb hlbc hhl).1; omega
                · subst h
                  rcases fin_last_or y with rfl | ⟨lb, rfl⟩
                  · exact absurd rfl hxy
                  · have hlbc : lb ≠ c0 := fun h => hyz (congrArg Fin.castSucc h)
                    have hhl : hb ≠ lb := fun h => hby (congrArg Fin.castSucc h)
                    have hnf1 : ¬ ((u = hb.castSucc ∨ u = apex ∨ u = lb.castSucc) ∧ (apex = hb.castSucc ∨ apex = apex ∨ apex = lb.castSucc)) := by
                      rintro ⟨h | h | h, _⟩; exact hne_bu h.symm; exact hne_ua h; exact hyz h.symm
                    have hnf2 : ¬ ((u = hb.castSucc ∨ u = lb.castSucc ∨ u = u) ∧ (apex = hb.castSucc ∨ apex = lb.castSucc ∨ apex = u)) := by
                      rintro ⟨_, h | h | h⟩; exact hne_ba h.symm; exact (Fin.castSucc_ne_last lb).symm h; exact hne_ua.symm h
                    rw [if_neg hnf1, if_neg hnf2, if_pos ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩]
                    have := (hcyc_one lb hlbc hhl).1; omega
                · subst h
                  rcases fin_last_or x with rfl | ⟨lb, rfl⟩
                  · exact absurd rfl hxy
                  · have hlbc : lb ≠ c0 := fun h => hxz (congrArg Fin.castSucc h)
                    have hhl : hb ≠ lb := fun h => hbx (congrArg Fin.castSucc h)
                    have hnf1 : ¬ ((u = hb.castSucc ∨ u = lb.castSucc ∨ u = apex) ∧ (apex = hb.castSucc ∨ apex = lb.castSucc ∨ apex = apex)) := by
                      rintro ⟨h | h | h, _⟩; exact hne_bu h.symm; exact hxz h.symm; exact hne_ua h
                    have hnf2 : ¬ ((u = hb.castSucc ∨ u = u ∨ u = lb.castSucc) ∧ (apex = hb.castSucc ∨ apex = u ∨ apex = lb.castSucc)) := by
                      rintro ⟨_, h | h | h⟩; exact hne_ba h.symm; exact hne_ua.symm h; exact (Fin.castSucc_ne_last lb).symm h
                    rw [if_neg hnf1, if_pos ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩, if_neg hnf2]
                    have := (hcyc_one lb hlbc hhl).2; omega
                · exact absurd h hne_ua.symm
              exact hbase_maj j k l hu_in ha_in hij hik hil hjk hjl hkl
      exact hcase_sum
    · -- {u, apex} ⊄ {i, j, k, l} ⇒ none of the three triples changes!
      have hnone : ∀ a b d : Fin (m + 1), a ∈ ({i, j, k, l} : Finset (Fin (m + 1))) →
          b ∈ ({i, j, k, l} : Finset (Fin (m + 1))) → d ∈ ({i, j, k, l} : Finset (Fin (m + 1))) →
          a ≠ b → a ≠ d → b ≠ d → χ1 a b d = χ0 a b d := by
        intro a b d ha hb hd hab had hbd
        rw [hflip_tri a b d hab had hbd]
        have hnot : ¬ ((u = a ∨ u = b ∨ u = d) ∧ (apex = a ∨ apex = b ∨ apex = d)) := by
          rintro ⟨h1, h2⟩; apply hboth; constructor
          · rcases h1 with rfl | rfl | rfl <;> assumption
          · rcases h2 with rfl | rfl | rfl <;> assumption
        simp [hnot]
      rw [hnone i j k (by simp) (by simp) (by simp) hij hik hjk,
          hnone i k l (by simp) (by simp) (by simp) hik hil hkl,
          hnone i l j (by simp) (by simp) (by simp) hil hij hjl.symm]
  -- By induction, all cuts lie in E_N
  have hall_rad : ∀ c : Fin m, SameRadialSystem (parabolaChain m ⟨0, by omega⟩) (parabolaChain m c) := by
    intro ⟨cv, hcv⟩
    induction cv with
    | zero => exact sameRadialSystem_refl _
    | succ k ih =>
      exact sameRadialSystem_trans (ih (by omega)) (hrad_step k hcv)
  -- Injectivity of chirotopes across cuts
  have hinj : Function.Injective (fun c : Fin m => chirotopeOf (parabolaChain m c)) := by
    intro c1 c2 heq
    by_contra hne
    have h1 := (hchi_apex c1 c1 c2 hne).2
    have h2 := (hchi_apex c2 c1 c2 hne).2
    have hp1 : chainPos m c1 c1 = 0 := by simp [chainPos]
    have hp2 : chainPos m c2 c2 = 0 := by simp [chainPos]
    have hpos1 : 0 < chainPos m c1 c2 := by
      have : chainPos m c1 c2 ≠ 0 := by rw [← hp1]; exact fun h => hne (chainPos_inj c1 h.symm)
      omega
    have hpos2 : 0 < chainPos m c2 c1 := by
      have : chainPos m c2 c1 ≠ 0 := by rw [← hp2]; exact fun h => hne (chainPos_inj c2 h)
      omega
    rw [hp1, if_pos hpos1] at h1
    rw [hp2, if_neg (by omega)] at h2
    have heval := congrFun (congrFun (congrFun heq apex) c1.castSucc) c2.castSucc
    dsimp only at heval
    rw [h1, h2] at heval; omega
  -- Apply Theorem 6 to cuts 0 and 1!
  let E_N := equivClassOf (parabolaChain m ⟨0, by omega⟩)
  have hE_N : IsEquivClass E_N := ⟨_, hcfg ⟨0, by omega⟩, rfl⟩
  have h0_mem : parabolaChain m ⟨0, by omega⟩ ∈ E_N := ⟨hcfg _, hall_rad _⟩
  have h1_mem : parabolaChain m ⟨1, by omega⟩ ∈ E_N := ⟨hcfg _, hall_rad _⟩
  have hthm9 := theorem9_one_edge_flip (by omega) E_N hE_N _ _ h0_mem h1_mem
    ⟨0, by omega⟩ apex (hflip_step 0 (by omega))
  exact ⟨fun c => ⟨hcfg c, (hhull c).1, (hhull c).2, ⟨hcfg c, hall_rad c⟩⟩, hinj, hflip_step,
         hthm9.2.2.1, hthm9.2.2.2⟩

end PlanarAngleClass
