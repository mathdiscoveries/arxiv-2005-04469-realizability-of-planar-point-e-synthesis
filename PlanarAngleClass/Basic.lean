/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Fundamental Geometric and Combinatorial Lemmas

Establishes slot/vector algebra, Plücker `(P4)` and Grassmann–Plücker `(GP3)`
identities, triangle law of cosines/sines/angle sum, the `Complex.arg` signed-angle
bridge (Lemmas 0 and 1), the majority rule for radial systems (Lemmas 2 and 2'),
Carathéodory convex-hull characterization (Lemma 2''), sine-test necessity and the
law-of-sines chain (Lemmas 3 and 4), planar similarity rigidity (Lemma 5), and
relabelling/reflection/restriction invariance.
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. Slot and Basis Vector Algebra -/

theorem slotVal_symm {N : ℕ} (θ : AngleVec N) (i j k : Fin N) :
    slotVal θ i j k = slotVal θ i k j := by
  unfold slotVal
  by_cases hij : i ≠ j <;> by_cases hik : i ≠ k
  · rw [dif_pos hij, dif_pos hik, dif_pos hik, dif_pos hij]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [dif_pos hjk, dif_neg (not_lt_of_gt hjk), dif_pos hjk]
    · rw [dif_neg (lt_irrefl j)]
    · rw [dif_neg (not_lt_of_gt hkj), dif_pos hkj, dif_pos hkj]
  · rw [dif_pos hij, dif_neg hik, dif_neg hik]
  · rw [dif_neg hij, dif_pos hik, dif_neg hij]
  · rw [dif_neg hij, dif_neg hik]

theorem slotVal_slot {N : ℕ} (θ : AngleVec N) (s : Slot N) :
    slotVal θ s.node s.p1 s.p2 = θ s := by
  unfold slotVal
  rw [dif_pos s.hnode_ne_p1, dif_pos s.hnode_ne_p2, dif_pos s.hp1_lt_p2]

theorem slotVal_add {N : ℕ} (θ₁ θ₂ : AngleVec N) (i j k : Fin N) :
    slotVal (θ₁ + θ₂) i j k = slotVal θ₁ i j k + slotVal θ₂ i j k := by
  unfold slotVal; split_ifs <;> simp

theorem slotVal_sub {N : ℕ} (θ₁ θ₂ : AngleVec N) (i j k : Fin N) :
    slotVal (θ₁ - θ₂) i j k = slotVal θ₁ i j k - slotVal θ₂ i j k := by
  unfold slotVal; split_ifs <;> simp

theorem slotVal_smul {N : ℕ} (c : ℝ) (θ : AngleVec N) (i j k : Fin N) :
    slotVal (c • θ) i j k = c * slotVal θ i j k := by
  unfold slotVal; split_ifs <;> simp

theorem slotVal_zero {N : ℕ} (i j k : Fin N) :
    slotVal (0 : AngleVec N) i j k = 0 := by
  unfold slotVal; split_ifs <;> rfl

theorem slotVal_angleVec {N : ℕ} (P : Fin N → Pt2) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    slotVal (angleVec P) i j k = angle2 (P i) (P j) (P k) := by
  have hsym : ∀ p q r : Pt2, angle2 p q r = angle2 p r q := by
    intro p q r
    unfold angle2 lawOfCosinesAngle dist2
    congr 1
    have hd : (r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2 = (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2 := by ring
    rw [hd]; ring
  unfold slotVal angleVec
  rw [dif_pos hij, dif_pos hik]
  rcases lt_trichotomy j k with hlt | heq | hgt
  · rw [dif_pos hlt]
  · exact absurd heq hjk
  · rw [dif_neg (not_lt_of_gt hgt), dif_pos hgt]
    exact hsym (P i) (P k) (P j)

theorem slotVal_angleVec3 {N : ℕ} (X : Fin N → Pt3) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    slotVal (angleVec3 X) i j k = angle3 (X i) (X j) (X k) := by
  have hsym : ∀ p q r : Pt3, angle3 p q r = angle3 p r q := by
    intro p q r
    unfold angle3 lawOfCosinesAngle dist3
    congr 1
    have hd : (r.1 - q.1) ^ 2 + (r.2.1 - q.2.1) ^ 2 + (r.2.2 - q.2.2) ^ 2 =
        (q.1 - r.1) ^ 2 + (q.2.1 - r.2.1) ^ 2 + (q.2.2 - r.2.2) ^ 2 := by ring
    rw [hd]; ring
  unfold slotVal angleVec3
  rw [dif_pos hij, dif_pos hik]
  rcases lt_trichotomy j k with hlt | heq | hgt
  · rw [dif_pos hlt]
  · exact absurd heq hjk
  · rw [dif_neg (not_lt_of_gt hgt), dif_pos hgt]
    exact hsym (X i) (X k) (X j)

theorem slotVal_angleVecOfLengths {N : ℕ} {d : Fin N → Fin N → ℝ}
    (hsym : ∀ x y, d x y = d y x) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    slotVal (angleVecOfLengths d) i j k = lawOfCosinesAngle (d i j) (d i k) (d j k) := by
  unfold slotVal angleVecOfLengths
  rw [dif_pos hij, dif_pos hik]
  rcases lt_trichotomy j k with hlt | heq | hgt
  · rw [dif_pos hlt]
  · exact absurd heq hjk
  · rw [dif_neg (not_lt_of_gt hgt), dif_pos hgt]
    unfold lawOfCosinesAngle
    rw [hsym k j]; congr 1; ring

theorem sum_slotBasis_mul {N : ℕ} (θ : AngleVec N) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ s : Slot N, slotBasis i j k s * θ s) = slotVal θ i j k := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · let s0 : Slot N := ⟨i, j, k, hlt, hij, hik⟩
    rw [Finset.sum_eq_single s0]
    · have h1 : slotBasis i j k s0 = 1 := by simp [slotBasis, s0]
      rw [h1, one_mul, ← slotVal_slot θ s0]
    · intro s _ hs
      have h0 : slotBasis i j k s = 0 := by
        unfold slotBasis
        rw [if_neg]
        rintro ⟨hn, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩
        · apply hs
          cases s; dsimp only [s0] at *; subst hn; subst hp1; subst hp2; rfl
        · have : k < j := by rw [← hp1, ← hp2]; exact s.hp1_lt_p2
          exact not_lt_of_gt hlt this
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s0) h
  · exact absurd heq hjk
  · let s0 : Slot N := ⟨i, k, j, hgt, hik, hij⟩
    rw [Finset.sum_eq_single s0]
    · have h1 : slotBasis i j k s0 = 1 := by simp [slotBasis, s0]
      rw [h1, one_mul, ← slotVal_slot θ s0, slotVal_symm]
    · intro s _ hs
      have h0 : slotBasis i j k s = 0 := by
        unfold slotBasis
        rw [ite_eq_right_iff.mpr]
        intro h; exfalso
        rcases h with ⟨hn, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩
        · have : j < k := by rw [← hp1, ← hp2]; exact s.hp1_lt_p2
          exact not_lt_of_gt hgt this
        · apply hs
          cases s; dsimp only [s0] at *; subst hn; subst hp1; subst hp2; rfl
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s0) h

/-! ### 2. `orientDet`, `signR`, `(P4)`, `(GP3)`, and `chirotopeOf` -/

theorem orientDet_swap23 (p q r : Pt2) : orientDet p r q = -orientDet p q r := by
  unfold orientDet; ring

theorem orientDet_swap12 (p q r : Pt2) : orientDet q p r = -orientDet p q r := by
  unfold orientDet; ring

theorem orientDet_cyc (p q r : Pt2) : orientDet q r p = orientDet p q r := by
  unfold orientDet; ring

theorem orientDet_self12 (p r : Pt2) : orientDet p p r = 0 := by
  unfold orientDet; ring

theorem orientDet_self13 (p q : Pt2) : orientDet p q p = 0 := by
  unfold orientDet; ring

theorem orientDet_self23 (p q : Pt2) : orientDet p q q = 0 := by
  unfold orientDet; ring

/-- Four-term Plücker identity `(P4)`. -/
theorem orientDet_P4 (p q r s : Pt2) :
    orientDet q r s - orientDet p r s + orientDet p q s - orientDet p q r = 0 := by
  unfold orientDet; ring

/-- Three-term Grassmann–Plücker identity `(GP3)`. -/
theorem orientDet_GP3 (a b c d e : Pt2) :
    orientDet a b c * orientDet a d e -
    orientDet a b d * orientDet a c e +
    orientDet a b e * orientDet a c d = 0 := by
  unfold orientDet; ring

theorem signR_neg (x : ℝ) : signR (-x) = -signR x := by
  unfold signR
  by_cases h1 : 0 < x
  · have h2 : ¬ (0 < -x) := by linarith
    have h3 : -x < 0 := by linarith
    simp [h1, h2, h3]
  · by_cases h2 : x < 0
    · have h3 : 0 < -x := by linarith
      simp [h1, h2, h3]
    · have h3 : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      simp [h3]

theorem signR_zero : signR 0 = 0 := by
  simp [signR]

theorem signR_eq_one_iff {x : ℝ} : signR x = 1 ↔ 0 < x := by
  unfold signR
  by_cases h1 : 0 < x
  · simp [h1]
  · by_cases h2 : x < 0 <;> simp [h1, h2]

theorem signR_eq_neg_one_iff {x : ℝ} : signR x = -1 ↔ x < 0 := by
  unfold signR
  by_cases h1 : 0 < x
  · have h2 : ¬ x < 0 := not_lt_of_gt h1
    simp [h1, h2]
  · by_cases h2 : x < 0 <;> simp [h1, h2]

theorem signR_ne_zero {x : ℝ} (hx : x ≠ 0) : signR x = 1 ∨ signR x = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · right; exact signR_eq_neg_one_iff.mpr h
  · left; exact signR_eq_one_iff.mpr h

theorem signR_mul_eq_abs (x : ℝ) : (signR x : ℝ) * x = |x| := by
  unfold signR
  by_cases h1 : 0 < x
  · simp [h1, abs_of_pos h1]
  · by_cases h2 : x < 0
    · simp [h1, h2, abs_of_neg h2]
    · have hx : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      simp [hx]

theorem signR_mul_pos_const {c x : ℝ} (hc : 0 < c) : signR (c * x) = signR x := by
  unfold signR
  by_cases h1 : 0 < x
  · simp [h1, mul_pos hc h1]
  · by_cases h2 : x < 0
    · have h3 : c * x < 0 := mul_neg_of_pos_of_neg hc h2
      have h4 : ¬ 0 < c * x := not_lt_of_gt h3
      simp [h1, h2, h3, h4]
    · have hx : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      simp [hx]

theorem chirotopeOf_swap12 {N : ℕ} (P : Fin N → Pt2) (i j k : Fin N) :
    chirotopeOf P j i k = -chirotopeOf P i j k := by
  unfold chirotopeOf; rw [orientDet_swap12, signR_neg]

theorem chirotopeOf_swap23 {N : ℕ} (P : Fin N → Pt2) (i j k : Fin N) :
    chirotopeOf P i k j = -chirotopeOf P i j k := by
  unfold chirotopeOf; rw [orientDet_swap23, signR_neg]

theorem chirotopeOf_cyc {N : ℕ} (P : Fin N → Pt2) (i j k : Fin N) :
    chirotopeOf P j k i = chirotopeOf P i j k := by
  unfold chirotopeOf; rw [orientDet_cyc]

theorem chirotopeOf_isAltSign {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    IsAltSign (chirotopeOf P) :=
  ⟨fun i j k hij hik hjk => signR_ne_zero (hP.2 i j k hij hik hjk),
   chirotopeOf_swap12 P, chirotopeOf_swap23 P⟩

theorem IsAltSign.cyc {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} (hχ : IsAltSign χ)
    (i j k : Fin N) : χ j k i = χ i j k := by
  have h1 := hχ.2.2 j i k
  have h2 := hχ.2.1 i j k
  omega

theorem IsAltSign.eq_zero_of_eq12 {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} (hχ : IsAltSign χ)
    (i k : Fin N) : χ i i k = 0 := by
  have h := hχ.2.1 i i k; omega

theorem IsAltSign.eq_zero_of_eq23 {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} (hχ : IsAltSign χ)
    (i j : Fin N) : χ i j j = 0 := by
  have h := hχ.2.2 i j j; omega

theorem IsAltSign.eq_zero_of_eq13 {N : ℕ} {χ : Fin N → Fin N → Fin N → ℤ} (hχ : IsAltSign χ)
    (i j : Fin N) : χ i j i = 0 := by
  rw [← hχ.cyc]; exact hχ.eq_zero_of_eq23 j i

/-! ### 3. Distances and Abstract Triangle Law of Cosines / Sines / Angle Sum -/

theorem dist2_nonneg (p q : Pt2) : 0 ≤ dist2 p q := Real.sqrt_nonneg _

theorem dist2_sq (p q : Pt2) : dist2 p q ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem dist2_symm (p q : Pt2) : dist2 p q = dist2 q p := by
  unfold dist2; congr 1; ring

theorem dist2_self (p : Pt2) : dist2 p p = 0 := by
  simp [dist2]

theorem dist2_pos_of_ne {p q : Pt2} (h : p ≠ q) : 0 < dist2 p q := by
  unfold dist2
  apply Real.sqrt_pos.mpr
  by_contra hle
  push_neg at hle
  have hx : q.1 = p.1 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  have hy : q.2 = p.2 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  exact h (Prod.ext hx.symm hy.symm)

theorem dist3_sq (p q : Pt3) :
    dist3 p q ^ 2 = (q.1 - p.1) ^ 2 + (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem dist3_symm (p q : Pt3) : dist3 p q = dist3 q p := by
  unfold dist3; congr 1; ring

theorem dist3_self (p : Pt3) : dist3 p p = 0 := by
  simp [dist3]

theorem dist3_pos_of_ne {p q : Pt3} (h : p ≠ q) : 0 < dist3 p q := by
  unfold dist3
  apply Real.sqrt_pos.mpr
  by_contra hle
  push_neg at hle
  have h1 : q.1 = p.1 := by
    nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2.1 - p.2.1), sq_nonneg (q.2.2 - p.2.2)]
  have h2 : q.2.1 = p.2.1 := by
    nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2.1 - p.2.1), sq_nonneg (q.2.2 - p.2.2)]
  have h3 : q.2.2 = p.2.2 := by
    nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2.1 - p.2.1), sq_nonneg (q.2.2 - p.2.2)]
  exact h (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))

theorem distEuclid_sq {d : ℕ} (p q : Fin d → ℝ) :
    distEuclid p q ^ 2 = ∑ c : Fin d, (q c - p c) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Heron quartic `H(a,b,c) = (a+b+c)(a+b-c)(b+c-a)(c+a-b)` is strictly positive for a
non-degenerate triangle. -/
theorem heron_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
        a ^ 4 - b ^ 4 - c ^ 4 := by
  have heq : 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
      a ^ 4 - b ^ 4 - c ^ 4 = (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b) := by
    ring
  rw [heq]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < b + c - a := by linarith
  have h4 : 0 < c + a - b := by linarith
  positivity

theorem cos_arg_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    -1 < (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ∧
    (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) < 1 := by
  have hden : 0 < 2 * a * b := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  · rw [div_lt_iff₀ hden]
    have hdiff : (a - b) ^ 2 < c ^ 2 := by
      have h1 : a - b < c := by linarith
      have h2 : b - a < c := by linarith
      nlinarith [abs_lt.mpr ⟨by linarith, h1⟩, sq_abs (a - b)]
    nlinarith

theorem lawOfCosinesAngle_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < lawOfCosinesAngle a b c := by
  unfold lawOfCosinesAngle
  exact Real.arccos_pos.mpr (cos_arg_bounds ha hb hc hab hbc hca).2

theorem lawOfCosinesAngle_lt_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    lawOfCosinesAngle a b c < Real.pi := by
  unfold lawOfCosinesAngle
  exact Real.arccos_lt_pi.mpr (cos_arg_bounds ha hb hc hab hbc hca).1

theorem cos_lawOfCosinesAngle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    Real.cos (lawOfCosinesAngle a b c) = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
  have hbnd := cos_arg_bounds ha hb hc hab hbc hca
  exact Real.cos_arccos (le_of_lt hbnd.1) (le_of_lt hbnd.2)

theorem sin_lawOfCosinesAngle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    Real.sin (lawOfCosinesAngle a b c) =
      Real.sqrt (2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
        a ^ 4 - b ^ 4 - c ^ 4) / (2 * a * b) := by
  unfold lawOfCosinesAngle
  rw [Real.sin_arccos]
  have hden : 0 < 2 * a * b := by positivity
  have h1 : 1 - ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) ^ 2 =
      (2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
        a ^ 4 - b ^ 4 - c ^ 4) / (2 * a * b) ^ 2 := by
    field_simp; ring
  rw [h1, Real.sqrt_div (le_of_lt (heron_pos ha hb hc hab hbc hca)), Real.sqrt_sq (le_of_lt hden)]

theorem sin_lawOfCosinesAngle_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < Real.sin (lawOfCosinesAngle a b c) :=
  Real.sin_pos_of_pos_of_lt_pi (lawOfCosinesAngle_pos ha hb hc hab hbc hca)
    (lawOfCosinesAngle_lt_pi ha hb hc hab hbc hca)

/-- Law of sines for an abstract triangle `(a, b, c)`: `sin γ / c = sin α / a`. -/
theorem law_of_sines_abstract {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    Real.sin (lawOfCosinesAngle a b c) / c = Real.sin (lawOfCosinesAngle b c a) / a := by
  rw [sin_lawOfCosinesAngle ha hb hc hab hbc hca,
      sin_lawOfCosinesAngle hb hc ha hbc hca hab]
  have hH : 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 + 2 * a ^ 2 * b ^ 2 -
      b ^ 4 - c ^ 4 - a ^ 4 =
      2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
      a ^ 4 - b ^ 4 - c ^ 4 := by ring
  rw [hH]; field_simp

/-- Ratio form of the law of sines: `sin(∠ opposite c) / sin(∠ opposite a) = c / a`. -/
theorem law_of_sines_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    Real.sin (lawOfCosinesAngle a b c) / Real.sin (lawOfCosinesAngle b c a) = c / a := by
  have hs := law_of_sines_abstract ha hb hc hab hbc hca
  have hsin : 0 < Real.sin (lawOfCosinesAngle b c a) :=
    sin_lawOfCosinesAngle_pos hb hc ha hbc hca hab
  rw [div_eq_div_iff (ne_of_gt hsin) (ne_of_gt ha)]
  rw [div_eq_div_iff (ne_of_gt hc) (ne_of_gt ha)] at hs
  linarith

/-- Triangle angle sum `(T)` for any abstract triangle `(a, b, c)`. -/
theorem triangle_angle_sum_abstract {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    lawOfCosinesAngle a b c + lawOfCosinesAngle b c a + lawOfCosinesAngle c a b = Real.pi := by
  set α := lawOfCosinesAngle b c a
  set β := lawOfCosinesAngle c a b
  set γ := lawOfCosinesAngle a b c
  have hα0 : 0 < α := lawOfCosinesAngle_pos hb hc ha hbc hca hab
  have hαp : α < Real.pi := lawOfCosinesAngle_lt_pi hb hc ha hbc hca hab
  have hβ0 : 0 < β := lawOfCosinesAngle_pos hc ha hb hca hab hbc
  have hβp : β < Real.pi := lawOfCosinesAngle_lt_pi hc ha hb hca hab hbc
  have hγ0 : 0 < γ := lawOfCosinesAngle_pos ha hb hc hab hbc hca
  have hγp : γ < Real.pi := lawOfCosinesAngle_lt_pi ha hb hc hab hbc hca
  have hHpos : 0 < 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
      a ^ 4 - b ^ 4 - c ^ 4 := heron_pos ha hb hc hab hbc hca
  set H := 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4
  have hsinα : Real.sin α = Real.sqrt H / (2 * b * c) := by
    have h := sin_lawOfCosinesAngle hb hc ha hbc hca hab
    have hHeq : 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 + 2 * a ^ 2 * b ^ 2 -
        b ^ 4 - c ^ 4 - a ^ 4 = H := by ring
    rwa [hHeq] at h
  have hsinβ : Real.sin β = Real.sqrt H / (2 * c * a) := by
    have h := sin_lawOfCosinesAngle hc ha hb hca hab hbc
    have hHeq : 2 * c ^ 2 * a ^ 2 + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 -
        c ^ 4 - a ^ 4 - b ^ 4 = H := by ring
    rwa [hHeq] at h
  have hcosα : Real.cos α = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) :=
    cos_lawOfCosinesAngle hb hc ha hbc hca hab
  have hcosβ : Real.cos β = (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) :=
    cos_lawOfCosinesAngle hc ha hb hca hab hbc
  have hcosγ : Real.cos γ = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) :=
    cos_lawOfCosinesAngle ha hb hc hab hbc hca
  have hsin_sum_pos : 0 < Real.sin (α + β) := by
    rw [Real.sin_add, hsinα, hsinβ, hcosα, hcosβ]
    have hval : Real.sqrt H / (2 * b * c) * ((c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a)) +
        (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) * (Real.sqrt H / (2 * c * a)) =
        Real.sqrt H / (2 * a * b) := by
      field_simp; ring
    rw [hval]
    have hsq : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHpos
    positivity
  have hsum_lt_pi : α + β < Real.pi := by
    by_contra hge
    push_neg at hge
    have hshift := Real.sin_add_pi (α + β - Real.pi)
    have hsub : α + β - Real.pi + Real.pi = α + β := by ring
    rw [hsub] at hshift
    have hs0 : 0 ≤ Real.sin (α + β - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  have hcos_eq : Real.cos (α + β) = Real.cos (Real.pi - γ) := by
    rw [Real.cos_add, Real.cos_pi_sub, hcosα, hcosβ, hsinα, hsinβ, hcosγ]
    have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt (le_of_lt hHpos)
    have h1 : Real.sqrt H / (2 * b * c) * (Real.sqrt H / (2 * c * a)) =
        H / (4 * a * b * c ^ 2) := by
      calc Real.sqrt H / (2 * b * c) * (Real.sqrt H / (2 * c * a))
          = (Real.sqrt H * Real.sqrt H) / ((2 * b * c) * (2 * c * a)) := by ring
        _ = H / (4 * a * b * c ^ 2) := by rw [hsq]; ring
    rw [h1]
    dsimp only [H]
    field_simp; ring
  have heq : α + β = Real.pi - γ :=
    Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos_eq
  linarith

/-- Scaling side lengths by `λ > 0` leaves `lawOfCosinesAngle` invariant. -/
theorem lawOfCosinesAngle_scale {lam a b c : ℝ} (hlam : 0 < lam) :
    lawOfCosinesAngle (lam * a) (lam * b) (lam * c) = lawOfCosinesAngle a b c := by
  unfold lawOfCosinesAngle
  congr 1
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  field_simp

/-- Any planar configuration induces a valid `IsLengthArray`. -/
theorem IsConfig.dist2_isLengthArray {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    IsLengthArray (fun x y => dist2 (P x) (P y)) := by
  refine ⟨fun x => dist2_self (P x), fun x y => dist2_symm (P x) (P y),
    fun x y hxy => dist2_pos_of_ne (fun h => hxy (hP.1 h)), ?_⟩
  intro x y z hxy hxz hyz
  have hdet : orientDet (P x) (P y) (P z) ≠ 0 := hP.2 x y z hxy hxz hyz
  set a := dist2 (P x) (P z)
  set b := dist2 (P y) (P z)
  set c := dist2 (P x) (P y)
  have ha : 0 < a := dist2_pos_of_ne (fun h => hxz (hP.1 h))
  have hb : 0 < b := dist2_pos_of_ne (fun h => hyz (hP.1 h))
  have hc : 0 < c := dist2_pos_of_ne (fun h => hxy (hP.1 h))
  set ux := (P x).1 - (P z).1; set uy := (P x).2 - (P z).2
  set vx := (P y).1 - (P z).1; set vy := (P y).2 - (P z).2
  have ha2 : a ^ 2 = ux ^ 2 + uy ^ 2 := by rw [dist2_sq]; dsimp only [ux, uy]; ring
  have hb2 : b ^ 2 = vx ^ 2 + vy ^ 2 := by rw [dist2_sq]; dsimp only [vx, vy]; ring
  have hc2 : c ^ 2 = (vx - ux) ^ 2 + (vy - uy) ^ 2 := by rw [dist2_sq]; dsimp only [ux, uy, vx, vy]; ring
  have hdet_eq : orientDet (P x) (P y) (P z) = ux * vy - uy * vx := by
    unfold orientDet; dsimp only [ux, uy, vx, vy]; ring
  have hlag : (ux * vx + uy * vy) ^ 2 + (ux * vy - uy * vx) ^ 2 = a ^ 2 * b ^ 2 := by
    rw [ha2, hb2]; ring
  have hdot_lt : -(ux * vx + uy * vy) < a * b := by
    have hpos : 0 < (ux * vy - uy * vx) ^ 2 := by rw [← hdet_eq]; exact sq_pos_of_ne_zero hdet
    have hsq : (ux * vx + uy * vy) ^ 2 < (a * b) ^ 2 := by linarith
    by_contra hge
    push Not at hge
    have h1 : (a * b) ^ 2 ≤ (-(ux * vx + uy * vy)) ^ 2 :=
      sq_le_sq' (by linarith [mul_pos ha hb]) hge
    linarith
  have hpol : c ^ 2 = a ^ 2 + b ^ 2 - 2 * (ux * vx + uy * vy) := by rw [ha2, hb2, hc2]; ring
  have hcsq : c ^ 2 < (a + b) ^ 2 := by linarith
  by_contra hge
  push Not at hge
  have h1 : (a + b) ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [add_pos ha hb]) hge
  linarith

/-- The distances of a tuple in `ℝ³`, pairwise distinct with no three collinear, form an
`IsLengthArray`. The tuple may be coplanar. -/
theorem dist3_isLengthArray_of_no_three_collinear {N : ℕ} {X : Fin N → Pt3}
    (hinj : Function.Injective X)
    (hcol : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      let ux := (X j).1 - (X i).1
      let uy := (X j).2.1 - (X i).2.1
      let uz := (X j).2.2 - (X i).2.2
      let vx := (X k).1 - (X i).1
      let vy := (X k).2.1 - (X i).2.1
      let vz := (X k).2.2 - (X i).2.2
      (uy * vz - uz * vy) ^ 2 + (uz * vx - ux * vz) ^ 2 + (ux * vy - uy * vx) ^ 2 ≠ 0) :
    IsLengthArray (fun x y => dist3 (X x) (X y)) := by
  refine ⟨fun x => dist3_self (X x), fun x y => dist3_symm (X x) (X y),
    fun x y hxy => dist3_pos_of_ne (fun h => hxy (hinj h)), ?_⟩
  intro x y z hxy hxz hyz
  have hcr := hcol z x y hxz.symm hyz.symm hxy
  dsimp only at hcr
  set ux := (X x).1 - (X z).1; set uy := (X x).2.1 - (X z).2.1; set uz := (X x).2.2 - (X z).2.2
  set vx := (X y).1 - (X z).1; set vy := (X y).2.1 - (X z).2.1; set vz := (X y).2.2 - (X z).2.2
  set a := dist3 (X x) (X z)
  set b := dist3 (X y) (X z)
  set c := dist3 (X x) (X y)
  have ha : 0 < a := dist3_pos_of_ne (fun h => hxz (hinj h))
  have hb : 0 < b := dist3_pos_of_ne (fun h => hyz (hinj h))
  have hc : 0 < c := dist3_pos_of_ne (fun h => hxy (hinj h))
  have ha2 : a ^ 2 = ux ^ 2 + uy ^ 2 + uz ^ 2 := by rw [dist3_sq]; dsimp only [ux, uy, uz]; ring
  have hb2 : b ^ 2 = vx ^ 2 + vy ^ 2 + vz ^ 2 := by rw [dist3_sq]; dsimp only [vx, vy, vz]; ring
  have hc2 : c ^ 2 = (vx - ux) ^ 2 + (vy - uy) ^ 2 + (vz - uz) ^ 2 := by
    rw [dist3_sq]; dsimp only [ux, uy, uz, vx, vy, vz]; ring
  have hlag : (ux * vx + uy * vy + uz * vz) ^ 2 +
      ((uy * vz - uz * vy) ^ 2 + (uz * vx - ux * vz) ^ 2 + (ux * vy - uy * vx) ^ 2) =
      a ^ 2 * b ^ 2 := by
    rw [ha2, hb2]; ring
  have hcr_pos : 0 < (uy * vz - uz * vy) ^ 2 + (uz * vx - ux * vz) ^ 2 + (ux * vy - uy * vx) ^ 2 :=
    lt_of_le_of_ne (by positivity) hcr.symm
  have hpol : c ^ 2 = a ^ 2 + b ^ 2 - 2 * (ux * vx + uy * vy + uz * vz) := by
    rw [ha2, hb2, hc2]; ring
  change c < a + b
  clear_value a b c ux uy uz vx vy vz
  have hdot_lt : -(ux * vx + uy * vy + uz * vz) < a * b := by
    have hsq : (ux * vx + uy * vy + uz * vz) ^ 2 < (a * b) ^ 2 := by linarith
    by_contra hge
    push Not at hge
    have h1 : (a * b) ^ 2 ≤ (-(ux * vx + uy * vy + uz * vz)) ^ 2 :=
      sq_le_sq' (by linarith [mul_pos ha hb]) hge
    linarith
  have hcsq : c ^ 2 < (a + b) ^ 2 := by linarith
  by_contra hge
  push Not at hge
  have h1 : (a + b) ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [add_pos ha hb]) hge
  linarith

/-- Any spatial witness induces a valid `IsLengthArray`. -/
theorem IsSpatialWitness.dist3_isLengthArray {N : ℕ} {X : Fin N → Pt3} (hX : IsSpatialWitness X) :
    IsLengthArray (fun x y => dist3 (X x) (X y)) :=
  dist3_isLengthArray_of_no_three_collinear hX.1 hX.2.1

/-! ### 4. Lemma 3 (Sine Tests) and Lemma 4 (Law-of-Sines Chain) -/

theorem IsLengthArray.inOpenCube {N : ℕ} {d : Fin N → Fin N → ℝ} (hd : IsLengthArray d) :
    InOpenCube (angleVecOfLengths d) := by
  intro s
  have ha := hd.2.2.1 s.node s.p1 s.hnode_ne_p1
  have hb := hd.2.2.1 s.node s.p2 s.hnode_ne_p2
  have hc := hd.2.2.1 s.p1 s.p2 (ne_of_lt s.hp1_lt_p2)
  have h1 := hd.2.2.2 s.p1 s.p2 s.node (ne_of_lt s.hp1_lt_p2) s.hnode_ne_p1.symm s.hnode_ne_p2.symm
  have h2 := hd.2.2.2 s.node s.p1 s.p2 s.hnode_ne_p1 s.hnode_ne_p2 (ne_of_lt s.hp1_lt_p2)
  have h3 := hd.2.2.2 s.node s.p2 s.p1 s.hnode_ne_p2 s.hnode_ne_p1 (ne_of_gt s.hp1_lt_p2)
  rw [hd.2.1 s.p1 s.node, hd.2.1 s.p2 s.node] at h1
  rw [hd.2.1 s.p2 s.p1] at h3
  exact ⟨lawOfCosinesAngle_pos ha hb hc h1 (by linarith) (by linarith),
         lawOfCosinesAngle_lt_pi ha hb hc h1 (by linarith) (by linarith)⟩

theorem IsLengthArray.satisfiesT {N : ℕ} {d : Fin N → Fin N → ℝ} (hd : IsLengthArray d) :
    SatisfiesT (angleVecOfLengths d) := by
  intro i j k hij hik hjk
  rw [slotVal_angleVecOfLengths hd.2.1 hij hik hjk,
      slotVal_angleVecOfLengths hd.2.1 hij.symm hjk hik,
      slotVal_angleVecOfLengths hd.2.1 hik.symm hjk.symm hij]
  rw [hd.2.1 j i, hd.2.1 k i, hd.2.1 k j]
  have ha := hd.2.2.1 i j hij
  have hb := hd.2.2.1 i k hik
  have hc := hd.2.2.1 j k hjk
  have h1 := hd.2.2.2 j k i hjk hij.symm hik.symm
  have h2 := hd.2.2.2 i j k hij hik hjk
  have h3 := hd.2.2.2 i k j hik hij hjk.symm
  rw [hd.2.1 j i, hd.2.1 k i] at h1
  rw [hd.2.1 k j] at h3
  have hsum := triangle_angle_sum_abstract ha hb hc h1 (by linarith) (by linarith)
  have hsym1 : lawOfCosinesAngle (d i k) (d j k) (d i j) =
      lawOfCosinesAngle (d j k) (d i k) (d i j) := by unfold lawOfCosinesAngle; congr 1; ring
  have hsym2 : lawOfCosinesAngle (d i j) (d j k) (d i k) =
      lawOfCosinesAngle (d j k) (d i j) (d i k) := by unfold lawOfCosinesAngle; congr 1; ring
  linarith

/-- Helper: sin ratio for any distinct triple in a length array. -/
theorem IsLengthArray.sin_ratio {N : ℕ} {d : Fin N → Fin N → ℝ} (hd : IsLengthArray d)
    {a x y : Fin N} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) :
    Real.sin (slotVal (angleVecOfLengths d) y a x) /
      Real.sin (slotVal (angleVecOfLengths d) x a y) = d a x / d a y := by
  rw [slotVal_angleVecOfLengths hd.2.1 hay.symm hxy.symm hax,
      slotVal_angleVecOfLengths hd.2.1 hax.symm hxy hay]
  rw [hd.2.1 y a, hd.2.1 y x, hd.2.1 x a]
  have h1 := hd.2.2.1 a x hax
  have h2 := hd.2.2.1 a y hay
  have h3 := hd.2.2.1 x y hxy
  have ht1 := hd.2.2.2 x y a hxy hax.symm hay.symm
  have ht2 := hd.2.2.2 a x y hax hay hxy
  have ht3 := hd.2.2.2 a y x hay hax hxy.symm
  rw [hd.2.1 x a, hd.2.1 y a] at ht1
  rw [hd.2.1 y x] at ht3
  set H := 2 * (d a y) ^ 2 * (d x y) ^ 2 + 2 * (d x y) ^ 2 * (d a x) ^ 2 +
      2 * (d a x) ^ 2 * (d a y) ^ 2 - (d a y) ^ 4 - (d x y) ^ 4 - (d a x) ^ 4
  have hHpos : 0 < H := by
    have hfac : H = (d a y + d x y + d a x) * (d a y + d x y - d a x) *
        (d a y + d a x - d x y) * (d x y + d a x - d a y) := by dsimp only [H]; ring
    rw [hfac]
    have hp1 : 0 < d a y + d x y + d a x := by linarith
    have hp2 : 0 < d a y + d x y - d a x := by linarith
    have hp3 : 0 < d a y + d a x - d x y := by linarith
    have hp4 : 0 < d x y + d a x - d a y := by linarith
    positivity
  have hs1 : Real.sin (lawOfCosinesAngle (d a y) (d x y) (d a x)) =
      Real.sqrt H / (2 * d a y * d x y) :=
    sin_lawOfCosinesAngle h2 h3 h1 (by linarith) (by linarith) (by linarith)
  have hs2 : Real.sin (lawOfCosinesAngle (d a x) (d x y) (d a y)) =
      Real.sqrt H / (2 * d a x * d x y) := by
    have h := sin_lawOfCosinesAngle h1 h3 h2 (by linarith) (by linarith) (by linarith)
    have hH2 : 2 * (d a x) ^ 2 * (d x y) ^ 2 + 2 * (d x y) ^ 2 * (d a y) ^ 2 +
        2 * (d a y) ^ 2 * (d a x) ^ 2 - (d a x) ^ 4 - (d x y) ^ 4 - (d a y) ^ 4 = H := by
      dsimp only [H]; ring
    rwa [hH2] at h
  rw [hs1, hs2]
  have hsqrt0 : Real.sqrt H ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hHpos)
  have h1' := ne_of_gt h1; have h2' := ne_of_gt h2; have h3' := ne_of_gt h3
  field_simp [hsqrt0, h1', h2', h3']

theorem IsLengthArray.sin_slot_pos {N : ℕ} {d : Fin N → Fin N → ℝ} (hd : IsLengthArray d)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < Real.sin (slotVal (angleVecOfLengths d) i j k) := by
  have hcube := hd.inOpenCube
  unfold slotVal; rw [dif_pos hij, dif_pos hik]
  rcases lt_trichotomy j k with hlt | heq | hgt
  · rw [dif_pos hlt]; exact Real.sin_pos_of_pos_of_lt_pi (hcube ⟨i, j, k, hlt, hij, hik⟩).1 (hcube _).2
  · exact absurd heq hjk
  · rw [dif_neg (not_lt_of_gt hgt), dif_pos hgt]
    exact Real.sin_pos_of_pos_of_lt_pi (hcube ⟨i, k, j, hgt, hik, hij⟩).1 (hcube _).2

/-- **Lemma 3 (length-array form):** Every length array's angle vector lies in `Σ`. -/
theorem IsLengthArray.mem_SineSet {N : ℕ} {d : Fin N → Fin N → ℝ} (hd : IsLengthArray d) :
    angleVecOfLengths d ∈ SineSet N := by
  refine ⟨hd.inOpenCube, ?_⟩
  intro a b c d' hab hac had hbc hbd hcd
  unfold SatisfiesOrderedSine
  have r1 := hd.sin_ratio hab hac hbc
  have r2 := hd.sin_ratio hac had hcd
  have r3 := hd.sin_ratio had hab hbd.symm
  have hs1 := ne_of_gt (hd.sin_slot_pos hab.symm hbc hac)
  have hs2 := ne_of_gt (hd.sin_slot_pos hac.symm hcd had)
  have hs3 := ne_of_gt (hd.sin_slot_pos had.symm hbd.symm hab)
  have hs4 := ne_of_gt (hd.sin_slot_pos hab.symm hbd had)
  have hs5 := ne_of_gt (hd.sin_slot_pos hac.symm hbc.symm hab)
  have hs6 := ne_of_gt (hd.sin_slot_pos had.symm hcd.symm hac)
  have hdb := ne_of_gt (hd.2.2.1 a b hab)
  have hdc := ne_of_gt (hd.2.2.1 a c hac)
  have hdd := ne_of_gt (hd.2.2.1 a d' had)
  have hprod :
      (Real.sin (slotVal (angleVecOfLengths d) c a b) /
        Real.sin (slotVal (angleVecOfLengths d) b a c)) *
      (Real.sin (slotVal (angleVecOfLengths d) d' a c) /
        Real.sin (slotVal (angleVecOfLengths d) c a d')) *
      (Real.sin (slotVal (angleVecOfLengths d) b a d') /
        Real.sin (slotVal (angleVecOfLengths d) d' a b)) = 1 := by
    rw [r1, r2, r3]; field_simp
  have hmul :
      Real.sin (slotVal (angleVecOfLengths d) b a c) *
      Real.sin (slotVal (angleVecOfLengths d) c a d') *
      Real.sin (slotVal (angleVecOfLengths d) d' a b) =
      Real.sin (slotVal (angleVecOfLengths d) b a d') *
      Real.sin (slotVal (angleVecOfLengths d) c a b) *
      Real.sin (slotVal (angleVecOfLengths d) d' a c) := by
    field_simp at hprod; linarith
  have hden2 : Real.sin (slotVal (angleVecOfLengths d) b a d') *
      Real.sin (slotVal (angleVecOfLengths d) c a b) *
      Real.sin (slotVal (angleVecOfLengths d) d' a c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs4 hs5) hs6
  rw [hmul, div_self hden2, sub_self]

theorem angleVec_eq_angleVecOfLengths {N : ℕ} (P : Fin N → Pt2) :
    angleVec P = angleVecOfLengths (fun x y => dist2 (P x) (P y)) := rfl

theorem angleVec3_eq_angleVecOfLengths {N : ℕ} (X : Fin N → Pt3) :
    angleVec3 X = angleVecOfLengths (fun x y => dist3 (X x) (X y)) := rfl

theorem IsConfig.mem_SineSet {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    angleVec P ∈ SineSet N := by
  rw [angleVec_eq_angleVecOfLengths]; exact hP.dist2_isLengthArray.mem_SineSet

theorem IsConfig.inOpenCube {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    InOpenCube (angleVec P) := hP.mem_SineSet.1

theorem IsConfig.satisfiesT {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    SatisfiesT (angleVec P) := by
  rw [angleVec_eq_angleVecOfLengths]; exact hP.dist2_isLengthArray.satisfiesT

/-- **Lemma 3 (in `ℝ³`):** The angle vector of a tuple in `ℝ³`, pairwise distinct with no three
collinear, satisfies every triangle sum and every ordered sine test. The tuple may be coplanar. -/
theorem angleVec3_satisfiesT_and_mem_SineSet {N : ℕ} {X : Fin N → Pt3}
    (hinj : Function.Injective X)
    (hcol : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      let ux := (X j).1 - (X i).1
      let uy := (X j).2.1 - (X i).2.1
      let uz := (X j).2.2 - (X i).2.2
      let vx := (X k).1 - (X i).1
      let vy := (X k).2.1 - (X i).2.1
      let vz := (X k).2.2 - (X i).2.2
      (uy * vz - uz * vy) ^ 2 + (uz * vx - ux * vz) ^ 2 + (ux * vy - uy * vx) ^ 2 ≠ 0) :
    SatisfiesT (angleVec3 X) ∧ angleVec3 X ∈ SineSet N := by
  rw [angleVec3_eq_angleVecOfLengths]
  have hd := dist3_isLengthArray_of_no_three_collinear hinj hcol
  exact ⟨hd.satisfiesT, hd.mem_SineSet⟩

theorem IsSpatialWitness.mem_SineSet {N : ℕ} {X : Fin N → Pt3} (hX : IsSpatialWitness X) :
    angleVec3 X ∈ SineSet N := by
  rw [angleVec3_eq_angleVecOfLengths]; exact hX.dist3_isLengthArray.mem_SineSet

theorem IsSpatialWitness.satisfiesT {N : ℕ} {X : Fin N → Pt3} (hX : IsSpatialWitness X) :
    SatisfiesT (angleVec3 X) := by
  rw [angleVec3_eq_angleVecOfLengths]; exact hX.dist3_isLengthArray.satisfiesT

/-- **Lemma 4 (law-of-sines chain):** Two length arrays on `N ≥ 3` points with identical
angle vectors are positive scalar multiples of each other. -/
theorem law_of_sines_chain {N : ℕ} (hN : 3 ≤ N) {d₁ d₂ : Fin N → Fin N → ℝ}
    (hd₁ : IsLengthArray d₁) (hd₂ : IsLengthArray d₂)
    (heq : angleVecOfLengths d₁ = angleVecOfLengths d₂) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x y : Fin N, d₂ x y = lam * d₁ x y := by
  have hstep : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      d₂ i j / d₁ i j = d₂ i k / d₁ i k := by
    intro i j k hij hik hjk
    have h1 := hd₁.sin_ratio hij hik hjk
    have h2 := hd₂.sin_ratio hij hik hjk
    rw [heq] at h1
    have h12 : d₁ i j / d₁ i k = d₂ i j / d₂ i k := h1.symm.trans h2
    have hp1 := ne_of_gt (hd₁.2.2.1 i j hij)
    have hp2 := ne_of_gt (hd₁.2.2.1 i k hik)
    have hp3 := ne_of_gt (hd₂.2.2.1 i j hij)
    have hp4 := ne_of_gt (hd₂.2.2.1 i k hik)
    rw [div_eq_div_iff hp2 hp4] at h12
    rw [div_eq_div_iff hp1 hp2]
    linarith
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  refine ⟨d₂ i0 i1 / d₁ i0 i1, div_pos (hd₂.2.2.1 i0 i1 h01) (hd₁.2.2.1 i0 i1 h01), ?_⟩
  have hconst : ∀ a b : Fin N, a ≠ b → d₂ a b / d₁ a b = d₂ i0 i1 / d₁ i0 i1 := by
    intro a b hab
    by_cases ha0 : a = i0
    · subst ha0
      by_cases hb1 : b = i1
      · subst hb1; rfl
      · exact hstep i0 b i1 hab h01 hb1
    · by_cases hb0 : b = i0
      · subst hb0
        rw [hd₂.2.1 a i0, hd₁.2.1 a i0]
        by_cases ha1 : a = i1
        · subst ha1; rfl
        · exact hstep i0 a i1 (Ne.symm ha0) h01 ha1
      · calc d₂ a b / d₁ a b
            = d₂ a i0 / d₁ a i0 := hstep a b i0 hab ha0 hb0
          _ = d₂ i0 a / d₁ i0 a := by rw [hd₂.2.1 a i0, hd₁.2.1 a i0]
          _ = d₂ i0 i1 / d₁ i0 i1 := by
              by_cases ha1 : a = i1
              · subst ha1; rfl
              · exact hstep i0 a i1 (Ne.symm ha0) h01 ha1
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp [hd₁.1, hd₂.1]
  · have hc := hconst x y hxy
    have hpos := ne_of_gt (hd₁.2.2.1 x y hxy)
    rw [← hc, div_mul_cancel₀ _ hpos]

/-- **Lemma 4 (tuples in `ℝ³`):** If `N ≥ 3` pairwise distinct points in `ℝ³`, no three
collinear, have the angle vector of a length array `d`, then their distances are a positive
multiple of `d`. -/
theorem dist3_eq_smul_of_angleVec3_eq {N : ℕ} (hN : 3 ≤ N) {X : Fin N → Pt3}
    (hinj : Function.Injective X)
    (hcol : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      let ux := (X j).1 - (X i).1
      let uy := (X j).2.1 - (X i).2.1
      let uz := (X j).2.2 - (X i).2.2
      let vx := (X k).1 - (X i).1
      let vy := (X k).2.1 - (X i).2.1
      let vz := (X k).2.2 - (X i).2.2
      (uy * vz - uz * vy) ^ 2 + (uz * vx - ux * vz) ^ 2 + (ux * vy - uy * vx) ^ 2 ≠ 0)
    {d : Fin N → Fin N → ℝ} (hd : IsLengthArray d) (heq : angleVec3 X = angleVecOfLengths d) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x y : Fin N, dist3 (X x) (X y) = lam * d x y :=
  law_of_sines_chain hN hd (dist3_isLengthArray_of_no_three_collinear hinj hcol)
    (heq.symm.trans (angleVec3_eq_angleVecOfLengths X))

/-! ### 5. Complex Argument Bridge, Lemma 0, Lemma 1, Lemma 2, Lemma 2' -/

/-- Embed `Pt2 = ℝ × ℝ` into `ℂ`. -/
def toC (p : Pt2) : ℂ := ⟨p.1, p.2⟩

theorem toC_sub_ne_zero {p q : Pt2} (h : p ≠ q) : toC q - toC p ≠ 0 := by
  intro heq; apply h
  have hre : q.1 - p.1 = 0 := by simpa [toC] using congrArg Complex.re heq
  have him : q.2 - p.2 = 0 := by simpa [toC] using congrArg Complex.im heq
  exact Prod.ext (by linarith) (by linarith)

theorem norm_toC_sub (p q : Pt2) : ‖toC q - toC p‖ = dist2 p q := by
  rw [Complex.norm_def, Complex.normSq_apply]
  unfold dist2 toC
  simp only [Complex.sub_re, Complex.sub_im]
  congr 1; ring

theorem isConfig_triple {p q r : Pt2} (hdet : orientDet p q r ≠ 0) :
    IsConfig (![p, q, r] : Fin 3 → Pt2) := by
  have hpq : p ≠ q := by rintro rfl; exact hdet (orientDet_self12 p r)
  have hpr : p ≠ r := by rintro rfl; exact hdet (orientDet_self13 p q)
  have hqr : q ≠ r := by rintro rfl; exact hdet (orientDet_self23 p q)
  refine ⟨?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact hpq hab
    · exact hpr hab
    · exact hpq hab.symm
    · exact hqr hab
    · exact hpr hab.symm
    · exact hqr hab.symm
  · intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢
    · exact hdet
    · rw [orientDet_swap23]; exact neg_ne_zero.mpr hdet
    · rw [orientDet_swap12]; exact neg_ne_zero.mpr hdet
    · rw [orientDet_cyc]; exact hdet
    · rw [orientDet_cyc, orientDet_cyc]; exact hdet
    · rw [orientDet_swap12, orientDet_cyc]; exact neg_ne_zero.mpr hdet

theorem angle2_bounds_of_det_ne_zero {p q r : Pt2} (hdet : orientDet p q r ≠ 0) :
    0 < angle2 p q r ∧ angle2 p q r < Real.pi :=
  (isConfig_triple hdet).inOpenCube ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- **Lemma 0:** If `x ∈ (-π, π) \ {0}`, `y ∈ (-π, π]`, and `y - x ∈ 2πℤ`, then `x = y`. -/
theorem lemma0_mod_two_pi {x y : ℝ} (hx1 : -Real.pi < x) (hx2 : x < Real.pi)
    (hy1 : -Real.pi < y) (hy2 : y ≤ Real.pi)
    (hmod : ∃ k : ℤ, y - x = (k : ℝ) * (2 * Real.pi)) : x = y := by
  rcases hmod with ⟨k, hk⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0; simp at hk; linarith

/-- Signed angle formula: for non-collinear `p, q, r`,
`arg ((toC r - toC p) / (toC q - toC p)) = χ(p, q, r) * angle2 p q r`. -/
theorem arg_div_eq_signed_angle {p q r : Pt2} (hdet : orientDet p q r ≠ 0) :
    Complex.arg ((toC r - toC p) / (toC q - toC p)) =
      (signR (orientDet p q r) : ℝ) * angle2 p q r := by
  have hpq : p ≠ q := by rintro rfl; exact hdet (orientDet_self12 p r)
  have hpr : p ≠ r := by rintro rfl; exact hdet (orientDet_self13 p q)
  have hqr : q ≠ r := by rintro rfl; exact hdet (orientDet_self23 p q)
  set u := toC q - toC p
  set v := toC r - toC p
  have hu : u ≠ 0 := toC_sub_ne_zero hpq
  have hv : v ≠ 0 := toC_sub_ne_zero hpr
  have hdu : 0 < dist2 p q := dist2_pos_of_ne hpq
  have hdv : 0 < dist2 p r := dist2_pos_of_ne hpr
  have hdw : 0 < dist2 q r := dist2_pos_of_ne hqr
  set z := v / u
  have hz : z ≠ 0 := div_ne_zero hv hu
  have hnz : ‖z‖ = dist2 p r / dist2 p q := by rw [norm_div, norm_toC_sub, norm_toC_sub]
  have hre : z.re = (((q.1 - p.1) * (r.1 - p.1) + (q.2 - p.2) * (r.2 - p.2)) / (dist2 p q) ^ 2) := by
    have hns : Complex.normSq u = (dist2 p q) ^ 2 := by
      rw [Complex.normSq_apply, dist2_sq]; simp [u, toC]; ring
    rw [show z = v / u from rfl, Complex.div_re, hns]
    simp only [u, v, toC, Complex.sub_re, Complex.sub_im]; ring
  have him : z.im = orientDet p q r / (dist2 p q) ^ 2 := by
    have hns : Complex.normSq u = (dist2 p q) ^ 2 := by
      rw [Complex.normSq_apply, dist2_sq]; simp [u, toC]; ring
    rw [show z = v / u from rfl, Complex.div_im, hns]
    simp only [u, v, toC, Complex.sub_re, Complex.sub_im, orientDet]; ring
  have hcos_z : Real.cos (Complex.arg z) = Real.cos (angle2 p q r) := by
    rw [Complex.cos_arg hz, hre, hnz]
    have hla := (isConfig_triple hdet).dist2_isLengthArray
    have h1 := hla.2.2.2 1 2 0 (by decide) (by decide) (by decide)
    have h2 := hla.2.2.2 0 1 2 (by decide) (by decide) (by decide)
    have h3 := hla.2.2.2 0 2 1 (by decide) (by decide) (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
    rw [dist2_symm q p, dist2_symm r p] at h1
    rw [dist2_symm r q] at h3
    rw [angle2, cos_lawOfCosinesAngle hdu hdv hdw h1 (by linarith) (by linarith)]
    have hpol : dist2 p q ^ 2 + dist2 p r ^ 2 - dist2 q r ^ 2 =
        2 * ((q.1 - p.1) * (r.1 - p.1) + (q.2 - p.2) * (r.2 - p.2)) := by
      rw [dist2_sq, dist2_sq, dist2_sq]; ring
    rw [hpol]; have hdu0 := ne_of_gt hdu; have hdv0 := ne_of_gt hdv; field_simp
  have hθ := angle2_bounds_of_det_ne_zero hdet
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hs : signR (orientDet p q r) = -1 := signR_eq_neg_one_iff.mpr hneg
    rw [hs]; push_cast
    have him_neg : z.im < 0 := by rw [him]; exact div_neg_of_neg_of_pos hneg (sq_pos_of_pos hdu)
    have harg_neg : Complex.arg z < 0 := Complex.arg_neg_iff.mpr him_neg
    have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hcos_neg : Real.cos (-Complex.arg z) = Real.cos (angle2 p q r) := by rw [Real.cos_neg]; exact hcos_z
    have heq := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ hcos_neg
    linarith
  · have hs : signR (orientDet p q r) = 1 := signR_eq_one_iff.mpr hpos
    rw [hs]; push_cast; rw [one_mul]
    have him_pos : 0 < z.im := by rw [him]; exact div_pos hpos (sq_pos_of_pos hdu)
    have hsin_pos : 0 < Real.sin (Complex.arg z) := by
      rw [Complex.sin_arg]; exact div_pos him_pos (norm_pos_iff.mpr hz)
    have harg_pos : 0 < Complex.arg z := by
      by_contra hle
      push Not at hle
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := -Complex.arg z) (by linarith)
        (by linarith [Complex.neg_pi_lt_arg z])
      rw [Real.sin_neg] at h1
      linarith
    have harg_lt : Complex.arg z < Real.pi := by
      by_contra hge
      have heq : Complex.arg z = Real.pi := le_antisymm (Complex.arg_le_pi z) (not_lt.mp hge)
      rw [heq, Real.sin_pi] at hsin_pos
      linarith
    exact Real.injOn_cos ⟨le_of_lt harg_pos, le_of_lt harg_lt⟩ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ hcos_z

/-- Congruence mod `2π` for complex arguments of a quotient: `arg(v/u) ≡ arg(v) - arg(u) (mod 2π)`. -/
theorem arg_div_mod_two_pi {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ k : ℤ, Complex.arg (v / u) - (Complex.arg v - Complex.arg u) = (k : ℝ) * (2 * Real.pi) := by
  have h1 : Complex.exp ((Complex.arg (v / u) : ℂ) * Complex.I) =
      Complex.exp (((Complex.arg v - Complex.arg u : ℝ) : ℂ) * Complex.I) := by
    have hev := Complex.norm_mul_exp_arg_mul_I v
    have heu := Complex.norm_mul_exp_arg_mul_I u
    have hevu := Complex.norm_mul_exp_arg_mul_I (v / u)
    have hnvu : (‖v / u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hv hu))
    have hdiv : v / u = (‖v / u‖ : ℂ) * Complex.exp (((Complex.arg v - Complex.arg u : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, norm_div, Complex.ofReal_div]
      calc v / u = ((‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * Complex.I)) /
            ((‖u‖ : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I)) := by rw [hev, heu]
        _ = (‖v‖ : ℂ) / (‖u‖ : ℂ) *
            (Complex.exp ((Complex.arg v : ℂ) * Complex.I) /
             Complex.exp ((Complex.arg u : ℂ) * Complex.I)) := by ring
    exact mul_left_cancel₀ hnvu (hevu.trans hdiv)
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  rcases h1 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2 : ((Complex.arg (v / u) - (Complex.arg v - Complex.arg u) : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_sub] at hk
    push_cast; linear_combination hk
  exact Complex.ofReal_injective (mul_right_cancel₀ hI h2)

/-- **Lemma 1 (`(S_χ)` relations):** Every configuration `P` satisfies all signed sector
relations `(S_{χ_P})`. -/
theorem IsConfig.satisfiesS {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    SatisfiesS (chirotopeOf P) (angleVec P) := by
  intro i j k l hij hik hil hjk hjl hkl
  rw [slotVal_angleVec P hij hik hjk,
      slotVal_angleVec P hik hil hkl,
      slotVal_angleVec P hil hij hjl.symm]
  have hd1 := hP.2 i j k hij hik hjk
  have hd2 := hP.2 i k l hik hil hkl
  have hd3 := hP.2 i l j hil hij hjl.symm
  have h1 := arg_div_eq_signed_angle hd1
  have h2 := arg_div_eq_signed_angle hd2
  have h3 := arg_div_eq_signed_angle hd3
  have hj := toC_sub_ne_zero (fun h => hij (hP.1 h))
  have hk := toC_sub_ne_zero (fun h => hik (hP.1 h))
  have hl := toC_sub_ne_zero (fun h => hil (hP.1 h))
  rcases arg_div_mod_two_pi hj hk with ⟨m1, hm1⟩
  rcases arg_div_mod_two_pi hk hl with ⟨m2, hm2⟩
  rcases arg_div_mod_two_pi hl hj with ⟨m3, hm3⟩
  have hsum_mod : (chirotopeOf P i j k : ℝ) * angle2 (P i) (P j) (P k) +
      (chirotopeOf P i k l : ℝ) * angle2 (P i) (P k) (P l) +
      (chirotopeOf P i l j : ℝ) * angle2 (P i) (P l) (P j) =
      ((m1 + m2 + m3 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    unfold chirotopeOf
    rw [← h1, ← h2, ← h3]
    linear_combination hm1 + hm2 + hm3
  have ha1 := angle2_bounds_of_det_ne_zero hd1
  have ha2 := angle2_bounds_of_det_ne_zero hd2
  have ha3 := angle2_bounds_of_det_ne_zero hd3
  have hpi : 0 < Real.pi := Real.pi_pos
  set m := m1 + m2 + m3
  unfold chirotopeOf at hsum_mod ⊢
  rcases signR_ne_zero hd1 with hs1 | hs1 <;>
  rcases signR_ne_zero hd2 with hs2 | hs2 <;>
  rcases signR_ne_zero hd3 with hs3 | hs3 <;>
  rw [hs1, hs2, hs3] at hsum_mod ⊢ <;>
  simp only [sRhs, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    show (1 : ℤ) = 1 from rfl, show (-1 : ℤ) = -1 from rfl,
    show ¬((1 : ℤ) = -1) by omega, show ¬((-1 : ℤ) = 1) by omega,
    and_self, and_false, false_and, ↓reduceIte] at hsum_mod ⊢
  · have hm1' : m = 1 := by
      have : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (2 : ℤ) := by exact_mod_cast (show (m : ℝ) < 2 by nlinarith)
      omega
    rw [hm1'] at hsum_mod; push_cast at hsum_mod; linarith
  · have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      omega
    rw [hm0] at hsum_mod; push_cast at hsum_mod; linarith
  · have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      omega
    rw [hm0] at hsum_mod; push_cast at hsum_mod; linarith
  · have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      omega
    rw [hm0] at hsum_mod; push_cast at hsum_mod; linarith
  · have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      omega
    rw [hm0] at hsum_mod; push_cast at hsum_mod; linarith
  · have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      omega
    rw [hm0] at hsum_mod; push_cast at hsum_mod; linarith
  · have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      omega
    rw [hm0] at hsum_mod; push_cast at hsum_mod; linarith
  · have hm1' : m = -1 := by
      have : (-2 : ℤ) < m := by exact_mod_cast (show (-2 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by nlinarith)
      omega
    rw [hm1'] at hsum_mod; push_cast at hsum_mod; linarith

/-- Counterclockwise turning gap in `(0, 2π)` between two distinct ray angles in `(-π, π]`. -/
noncomputable def ccwGap (a b : ℝ) : ℝ :=
  if a < b then b - a else b - a + 2 * Real.pi

theorem ccwGap_lt_pi_iff_pos_det {p q r : Pt2} (hdet : orientDet p q r ≠ 0) :
    ccwGap (rayAngle p q) (rayAngle p r) < Real.pi ↔ 0 < orientDet p q r := by
  have hpq : p ≠ q := by rintro rfl; exact hdet (orientDet_self12 p r)
  have hpr : p ≠ r := by rintro rfl; exact hdet (orientDet_self13 p q)
  set a := rayAngle p q
  set b := rayAngle p r
  have ha1 : -Real.pi < a := Complex.neg_pi_lt_arg _
  have ha2 : a ≤ Real.pi := Complex.arg_le_pi _
  have hb1 : -Real.pi < b := Complex.neg_pi_lt_arg _
  have hb2 : b ≤ Real.pi := Complex.arg_le_pi _
  have harg := arg_div_eq_signed_angle hdet
  rcases arg_div_mod_two_pi (toC_sub_ne_zero hpq) (toC_sub_ne_zero hpr) with ⟨m, hm⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ := angle2_bounds_of_det_ne_zero hdet
  have hab_ne : a ≠ b := by
    intro heq
    have h0 : Complex.arg ((toC r - toC p) / (toC q - toC p)) = (m : ℝ) * (2 * Real.pi) := by
      change _ - (b - a) = _ at hm; rw [heq, sub_self, sub_zero] at hm; exact hm
    have hlt1 : -Real.pi < Complex.arg ((toC r - toC p) / (toC q - toC p)) := Complex.neg_pi_lt_arg _
    have hlt2 : Complex.arg ((toC r - toC p) / (toC q - toC p)) ≤ Real.pi := Complex.arg_le_pi _
    have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      have : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      omega
    rw [hm0, Int.cast_zero, zero_mul, harg] at h0
    rcases signR_ne_zero hdet with hs | hs <;> rw [hs] at h0 <;> push_cast at h0 <;> linarith
  have hgap_mod : ∃ k : ℤ, Complex.arg ((toC r - toC p) / (toC q - toC p)) - ccwGap a b =
      (k : ℝ) * (2 * Real.pi) := by
    unfold ccwGap
    split_ifs with hlt
    · exact ⟨m, by change _ - (b - a) = _ at hm; linarith⟩
    · exact ⟨m - 1, by push_cast; change _ - (b - a) = _ at hm; linarith⟩
  have hgap_pos : 0 < ccwGap a b := by unfold ccwGap; split_ifs with hlt <;> linarith
  have hgap_lt : ccwGap a b < 2 * Real.pi := by
    unfold ccwGap; split_ifs with hlt
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hab_ne.symm]
  rcases hgap_mod with ⟨k, hk⟩
  rw [harg] at hk
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hs : signR (orientDet p q r) = -1 := signR_eq_neg_one_iff.mpr hneg
    rw [hs] at hk; push_cast at hk
    have hk_eq : k = -1 := by
      have h1 : (-2 : ℤ) < k := by exact_mod_cast (show (-2 : ℝ) < (k : ℝ) by nlinarith)
      have h2 : k < (0 : ℤ) := by exact_mod_cast (show (k : ℝ) < 0 by nlinarith)
      omega
    rw [hk_eq] at hk; push_cast at hk
    exact ⟨fun hlt => by linarith, fun hpos' => by linarith⟩
  · have hs : signR (orientDet p q r) = 1 := signR_eq_one_iff.mpr hpos
    rw [hs] at hk; push_cast at hk
    have hk_eq : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith)
      have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
      omega
    rw [hk_eq] at hk; push_cast at hk
    exact ⟨fun _ => hpos, fun _ => by linarith⟩

/-- **Lemma 2 (majority rule):** Three distinct rays `(j, k, l)` around `P i` are in
counterclockwise cyclic order iff at least two of `χ(i,j,k), χ(i,k,l), χ(i,l,j)` equal `+1`. -/
theorem lemma2_majority_rule {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P)
    {i j k l : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    CycOrder (rayAngle (P i) (P j)) (rayAngle (P i) (P k)) (rayAngle (P i) (P l)) ↔
      0 < chirotopeOf P i j k + chirotopeOf P i k l + chirotopeOf P i l j := by
  set a := rayAngle (P i) (P j)
  set b := rayAngle (P i) (P k)
  set c := rayAngle (P i) (P l)
  have ha1 : -Real.pi < a := Complex.neg_pi_lt_arg _
  have ha2 : a ≤ Real.pi := Complex.arg_le_pi _
  have hb1 : -Real.pi < b := Complex.neg_pi_lt_arg _
  have hb2 : b ≤ Real.pi := Complex.arg_le_pi _
  have hc1 : -Real.pi < c := Complex.neg_pi_lt_arg _
  have hc2 : c ≤ Real.pi := Complex.arg_le_pi _
  have hd1 := hP.2 i j k hij hik hjk
  have hd2 := hP.2 i k l hik hil hkl
  have hd3 := hP.2 i l j hil hij hjl.symm
  have hg1 := ccwGap_lt_pi_iff_pos_det hd1
  have hg2 := ccwGap_lt_pi_iff_pos_det hd2
  have hg3 := ccwGap_lt_pi_iff_pos_det hd3
  -- Helper: non-collinear rays have distinct angles and gap ≠ π
  have hray_props : ∀ x y : Fin N, orientDet (P i) (P x) (P y) ≠ 0 →
      rayAngle (P i) (P x) ≠ rayAngle (P i) (P y) ∧
      ccwGap (rayAngle (P i) (P x)) (rayAngle (P i) (P y)) ≠ Real.pi := by
    intro x y hd
    have hga := ccwGap_lt_pi_iff_pos_det hd
    have hd' : orientDet (P i) (P y) (P x) ≠ 0 := by rw [orientDet_swap23]; exact neg_ne_zero.mpr hd
    have hgb := ccwGap_lt_pi_iff_pos_det hd'
    have hne : rayAngle (P i) (P x) ≠ rayAngle (P i) (P y) := by
      intro heq
      have h1 : ccwGap (rayAngle (P i) (P x)) (rayAngle (P i) (P y)) = 2 * Real.pi := by
        simp [ccwGap, heq]
      have h2 : ccwGap (rayAngle (P i) (P y)) (rayAngle (P i) (P x)) = 2 * Real.pi := by
        simp [ccwGap, heq]
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · have hpos' : 0 < orientDet (P i) (P y) (P x) := by rw [orientDet_swap23]; linarith
        linarith [hgb.mpr hpos', Real.pi_pos]
      · linarith [hga.mpr hpos, Real.pi_pos]
    refine ⟨hne, fun hpi_eq => ?_⟩
    have hswap : ccwGap (rayAngle (P i) (P y)) (rayAngle (P i) (P x)) = Real.pi := by
      unfold ccwGap at hpi_eq ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [if_pos hlt] at hpi_eq; rw [if_neg (not_lt_of_gt hlt)]; linarith
      · rw [if_neg (not_lt_of_gt hgt)] at hpi_eq; rw [if_pos hgt]; linarith
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have hpos' : 0 < orientDet (P i) (P y) (P x) := by rw [orientDet_swap23]; linarith
      linarith [hgb.mpr hpos']
    · linarith [hga.mpr hpos]
  obtain ⟨hab, hg1_ne⟩ := hray_props j k hd1
  obtain ⟨hbc, hg2_ne⟩ := hray_props k l hd2
  obtain ⟨hca, hg3_ne⟩ := hray_props l j hd3
  have hg1_pos : 0 < ccwGap a b := by unfold ccwGap; split_ifs <;> linarith
  have hg2_pos : 0 < ccwGap b c := by unfold ccwGap; split_ifs <;> linarith
  have hg3_pos : 0 < ccwGap c a := by unfold ccwGap; split_ifs <;> linarith
  have hg1_lt2 : ccwGap a b < 2 * Real.pi := by
    unfold ccwGap; split_ifs with hlt
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hab.symm]
  have hg2_lt2 : ccwGap b c < 2 * Real.pi := by
    unfold ccwGap; split_ifs with hlt
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hbc.symm]
  have hg3_lt2 : ccwGap c a < 2 * Real.pi := by
    unfold ccwGap; split_ifs with hlt
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hca.symm]
  have hsum_cases :
      (CycOrder a b c → ccwGap a b + ccwGap b c + ccwGap c a = 2 * Real.pi) ∧
      (¬ CycOrder a b c → ccwGap a b + ccwGap b c + ccwGap c a = 4 * Real.pi) := by
    unfold CycOrder ccwGap
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hca with h3 | h3
    · linarith
    · exact ⟨fun _ => by rw [if_pos h1, if_pos h2, if_neg (not_lt_of_gt h3)]; ring,
             fun hn => absurd (Or.inl ⟨h1, h2⟩) hn⟩
    · exact ⟨fun _ => by rw [if_pos h1, if_neg (not_lt_of_gt h2), if_pos h3]; ring,
             fun hn => absurd (Or.inr (Or.inr ⟨h3, h1⟩)) hn⟩
    · exact ⟨fun hc => by exfalso; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
             fun _ => by rw [if_pos h1, if_neg (not_lt_of_gt h2), if_neg (not_lt_of_gt h3)]; ring⟩
    · exact ⟨fun _ => by rw [if_neg (not_lt_of_gt h1), if_pos h2, if_pos h3]; ring,
             fun hn => absurd (Or.inr (Or.inl ⟨h2, h3⟩)) hn⟩
    · exact ⟨fun hc => by exfalso; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
             fun _ => by rw [if_neg (not_lt_of_gt h1), if_pos h2, if_neg (not_lt_of_gt h3)]; ring⟩
    · exact ⟨fun hc => by exfalso; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
             fun _ => by rw [if_neg (not_lt_of_gt h1), if_neg (not_lt_of_gt h2), if_pos h3]; ring⟩
    · linarith
  have hgt_of_neg : ∀ (g d : ℝ), (g < Real.pi ↔ 0 < d) → g ≠ Real.pi → signR d = -1 → Real.pi < g := by
    intro g d hiff hne hs
    have hdn : d < 0 := signR_eq_neg_one_iff.mp hs
    exact lt_of_le_of_ne (not_lt.mp fun hlt => by linarith [hiff.mp hlt]) hne.symm
  unfold chirotopeOf
  constructor
  · intro hcyc
    have hsum := hsum_cases.1 hcyc
    rcases signR_ne_zero hd1 with hs1 | hs1 <;>
    rcases signR_ne_zero hd2 with hs2 | hs2 <;>
    rcases signR_ne_zero hd3 with hs3 | hs3 <;>
    rw [hs1, hs2, hs3]
    · omega
    · omega
    · omega
    · exfalso; linarith [hgt_of_neg _ _ hg2 hg2_ne hs2, hgt_of_neg _ _ hg3 hg3_ne hs3]
    · omega
    · exfalso; linarith [hgt_of_neg _ _ hg1 hg1_ne hs1, hgt_of_neg _ _ hg3 hg3_ne hs3]
    · exfalso; linarith [hgt_of_neg _ _ hg1 hg1_ne hs1, hgt_of_neg _ _ hg2 hg2_ne hs2]
    · exfalso; linarith [hgt_of_neg _ _ hg1 hg1_ne hs1, hgt_of_neg _ _ hg2 hg2_ne hs2]
  · intro hpos
    by_contra hncyc
    have hsum := hsum_cases.2 hncyc
    rcases signR_ne_zero hd1 with hs1 | hs1 <;>
    rcases signR_ne_zero hd2 with hs2 | hs2 <;>
    rcases signR_ne_zero hd3 with hs3 | hs3 <;>
    rw [hs1, hs2, hs3] at hpos
    · linarith [hg1.mpr (signR_eq_one_iff.mp hs1), hg2.mpr (signR_eq_one_iff.mp hs2)]
    · linarith [hg1.mpr (signR_eq_one_iff.mp hs1), hg2.mpr (signR_eq_one_iff.mp hs2)]
    · linarith [hg1.mpr (signR_eq_one_iff.mp hs1), hg3.mpr (signR_eq_one_iff.mp hs3)]
    · omega
    · linarith [hg2.mpr (signR_eq_one_iff.mp hs2), hg3.mpr (signR_eq_one_iff.mp hs3)]
    · omega
    · omega
    · omega

/-- Same radial system characterized purely in terms of the majority rule on chirotopes. -/
theorem sameRadialSystem_iff_majority {N : ℕ} {P Q : Fin N → Pt2} (hP : IsConfig P) (hQ : IsConfig Q) :
    SameRadialSystem P Q ↔
      ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        (0 < chirotopeOf P i j k + chirotopeOf P i k l + chirotopeOf P i l j ↔
         0 < chirotopeOf Q i j k + chirotopeOf Q i k l + chirotopeOf Q i l j) := by
  constructor <;> intro h i j k l hij hik hil hjk hjl hkl
  · rw [← lemma2_majority_rule hP hij hik hil hjk hjl hkl,
        ← lemma2_majority_rule hQ hij hik hil hjk hjl hkl]
    exact h i j k l hij hik hil hjk hjl hkl
  · rw [lemma2_majority_rule hP hij hik hil hjk hjl hkl,
        lemma2_majority_rule hQ hij hik hil hjk hjl hkl]
    exact h i j k l hij hik hil hjk hjl hkl

theorem sameRadialSystem_refl {N : ℕ} (P : Fin N → Pt2) : SameRadialSystem P P :=
  fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl

theorem sameRadialSystem_symm {N : ℕ} {P Q : Fin N → Pt2} (h : SameRadialSystem P Q) :
    SameRadialSystem Q P :=
  fun i j k l hij hik hil hjk hjl hkl => (h i j k l hij hik hil hjk hjl hkl).symm

theorem sameRadialSystem_trans {N : ℕ} {P Q R : Fin N → Pt2}
    (h1 : SameRadialSystem P Q) (h2 : SameRadialSystem Q R) :
    SameRadialSystem P R :=
  fun i j k l hij hik hil hjk hjl hkl =>
    (h1 i j k l hij hik hil hjk hjl hkl).trans (h2 i j k l hij hik hil hjk hjl hkl)

theorem sameRadialSystem_of_chirotope_eq {N : ℕ} {P Q : Fin N → Pt2}
    (hP : IsConfig P) (hQ : IsConfig Q) (hχ : chirotopeOf P = chirotopeOf Q) :
    SameRadialSystem P Q := by
  rw [sameRadialSystem_iff_majority hP hQ, hχ]
  intro _ _ _ _ _ _ _ _ _ _; exact Iff.rfl

/-- **Lemma 2' (reversal):** For `N ≥ 4`, configurations with opposite chirotopes have
different radial systems. (By `sameRadialSystem_iff_majority`, negating the chirotope reverses the
majority sign at every node.) -/
theorem lemma2_prime_reversal {N : ℕ} (hN : 4 ≤ N) {P Q : Fin N → Pt2}
    (hP : IsConfig P) (hQ : IsConfig Q)
    (hneg : ∀ i j k, chirotopeOf Q i j k = -(chirotopeOf P i j k)) :
    ¬ SameRadialSystem P Q := by
  intro hrad
  rw [sameRadialSystem_iff_majority hP hQ] at hrad
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  let i3 : Fin N := ⟨3, by omega⟩
  have h := hrad i0 i1 i2 i3 (by simp [i0, i1, Fin.ext_iff]) (by simp [i0, i2, Fin.ext_iff])
    (by simp [i0, i3, Fin.ext_iff]) (by simp [i1, i2, Fin.ext_iff])
    (by simp [i1, i3, Fin.ext_iff]) (by simp [i2, i3, Fin.ext_iff])
  rw [hneg, hneg, hneg] at h
  unfold chirotopeOf at h
  rcases signR_ne_zero (hP.2 i0 i1 i2 (by simp [i0, i1, Fin.ext_iff])
      (by simp [i0, i2, Fin.ext_iff]) (by simp [i1, i2, Fin.ext_iff])) with hs1 | hs1 <;>
  rcases signR_ne_zero (hP.2 i0 i2 i3 (by simp [i0, i2, Fin.ext_iff])
      (by simp [i0, i3, Fin.ext_iff]) (by simp [i2, i3, Fin.ext_iff])) with hs2 | hs2 <;>
  rcases signR_ne_zero (hP.2 i0 i3 i1 (by simp [i0, i3, Fin.ext_iff])
      (by simp [i0, i1, Fin.ext_iff]) (by simp [i3, i1, Fin.ext_iff])) with hs3 | hs3 <;>
  rw [hs1, hs2, hs3] at h <;> omega

theorem equivClassOf_eq_iff {N : ℕ} {P Q : Fin N → Pt2} (hP : IsConfig P) (hQ : IsConfig Q) :
    equivClassOf P = equivClassOf Q ↔ SameRadialSystem P Q := by
  constructor
  · intro heq
    have hmem : Q ∈ equivClassOf P := by rw [heq]; exact ⟨hQ, sameRadialSystem_refl Q⟩
    exact hmem.2
  · intro hrad
    ext R
    constructor
    · rintro ⟨hR, hPR⟩; exact ⟨hR, sameRadialSystem_trans (sameRadialSystem_symm hrad) hPR⟩
    · rintro ⟨hR, hQR⟩; exact ⟨hR, sameRadialSystem_trans hrad hQR⟩

theorem mem_equivClassOf_self {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    P ∈ equivClassOf P := ⟨hP, sameRadialSystem_refl P⟩

/-! ### 6. Lemma 2'' (Direct Planar Carathéodory Convex-Hull Characterization) -/

/-- Direct planar Carathéodory reduction: any strictly positive convex combination of
finitely many points in `ℝ²` reduces to a strictly positive convex combination of at most `3` of them. -/
theorem planar_caratheodory_aux :
    ∀ (k : ℕ) (s : Finset Pt2) (w : Pt2 → ℝ) (p : Pt2),
      s.card = k → (∀ q ∈ s, 0 < w q) → (∑ q ∈ s, w q = 1) → (∑ q ∈ s, w q • q = p) →
      ∃ t : Finset Pt2, t ⊆ s ∧ t.card ≤ 3 ∧
        ∃ u : Pt2 → ℝ, (∀ q ∈ t, 0 < u q) ∧ (∑ q ∈ t, u q = 1) ∧ (∑ q ∈ t, u q • q = p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s w p hcard hwpos hw1 hwp
    by_cases hle : s.card ≤ 3
    · exact ⟨s, Finset.Subset.refl s, hle, w, hwpos, hw1, hwp⟩
    · -- s.card ≥ 4: pick 4 distinct points a, b, c, d ∈ s
      have hgt3 : 3 < s.card := by omega
      rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨a, ha⟩
      let s1 := s.erase a
      have hs1_card : 2 < s1.card := by rw [Finset.card_erase_of_mem ha]; omega
      rcases Finset.two_lt_card.mp hs1_card with ⟨b, hb1, c, hc1, d, hd1, hbc, hbd, hcd⟩
      have hb : b ∈ s := Finset.mem_of_mem_erase hb1
      have hc : c ∈ s := Finset.mem_of_mem_erase hc1
      have hd : d ∈ s := Finset.mem_of_mem_erase hd1
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb1).symm
      have hac : a ≠ c := (Finset.ne_of_mem_erase hc1).symm
      have had : a ≠ d := (Finset.ne_of_mem_erase hd1).symm
      -- Find a nontrivial affine relation α_a a + α_b b + α_c c + α_d d = 0 with ∑ α = 0
      have hex_aff : ∃ (α : Pt2 → ℝ), (∀ q ∉ ({a, b, c, d} : Finset Pt2), α q = 0) ∧
          (∑ q ∈ s, α q = 0) ∧ (∑ q ∈ s, α q • q = (0, 0)) ∧ (∃ q ∈ s, 0 < α q) := by
        -- Try the 3×2 matrix relation: αb = det(a,c,d), αc = -det(a,b,d), αd = det(a,b,c)
        let db := orientDet a c d
        let dc := -orientDet a b d
        let dd := orientDet a b c
        have hex_nz : ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
            x * (b.1 - a.1) + y * (c.1 - a.1) + z * (d.1 - a.1) = 0 ∧
            x * (b.2 - a.2) + y * (c.2 - a.2) + z * (d.2 - a.2) = 0 := by
          by_cases hnz : db ≠ 0 ∨ dc ≠ 0 ∨ dd ≠ 0
          · exact ⟨db, dc, dd, hnz, by dsimp only [db, dc, dd]; unfold orientDet; ring,
              by dsimp only [db, dc, dd]; unfold orientDet; ring⟩
          · push_neg at hnz
            -- All three determinants vanish ⇒ b-a, c-a, d-a are collinear!
            by_cases hb0 : b.1 - a.1 = 0 ∧ b.2 - a.2 = 0
            · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hb0.1], by simp [hb0.2]⟩
            · by_cases hx : b.1 - a.1 ≠ 0
              · refine ⟨-(c.1 - a.1), b.1 - a.1, 0, Or.inr (Or.inl hx), by ring, ?_⟩
                have hdet0 : orientDet a b c = 0 := hnz.2.2
                unfold orientDet at hdet0; linarith
              · push_neg at hx
                have hy : b.2 - a.2 ≠ 0 := fun h => hb0 ⟨hx, h⟩
                refine ⟨-(c.2 - a.2), b.2 - a.2, 0, Or.inr (Or.inl hy), ?_, by ring⟩
                have hdet0 : orientDet a b c = 0 := hnz.2.2
                unfold orientDet at hdet0; linarith
        rcases hex_nz with ⟨x, y, z, hnz, hx0, hy0⟩
        let β : Pt2 → ℝ := fun q =>
          if q = a then -(x + y + z) else if q = b then x else if q = c then y else if q = d then z else 0
        have hβ_out : ∀ q ∉ ({a, b, c, d} : Finset Pt2), β q = 0 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          simp [β, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
        have hβ_sub : ({a, b, c, d} : Finset Pt2) ⊆ s := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> assumption
        have hβ_sum : ∑ q ∈ s, β q = 0 := by
          rw [← Finset.sum_subset hβ_sub (fun q _ hq => hβ_out q hq)]
          simp [β, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
          ring
        have hβ_comb : ∑ q ∈ s, β q • q = (0, 0) := by
          rw [← Finset.sum_subset hβ_sub (fun q _ hq => by rw [hβ_out q hq, zero_smul])]
          apply Prod.ext
          · simp [β, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
            linarith
          · simp [β, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
            linarith
        have hβ_nz : ∃ q ∈ s, β q ≠ 0 := by
          rcases hnz with hx' | hy' | hz'
          · exact ⟨b, hb, by simp [β, hab.symm, hx']⟩
          · exact ⟨c, hc, by simp [β, hac.symm, hbc.symm, hy']⟩
          · exact ⟨d, hd, by simp [β, had.symm, hbd.symm, hcd.symm, hz']⟩
        rcases hβ_nz with ⟨q0, hq0s, hq0nz⟩
        rcases lt_or_gt_of_ne hq0nz with hneg | hpos
        · refine ⟨fun q => -β q, fun q hq => by simp [hβ_out q hq],
            by simp [hβ_sum], by simp [Finset.sum_neg_distrib, hβ_comb], ⟨q0, hq0s, by linarith⟩⟩
        · exact ⟨β, hβ_out, hβ_sum, hβ_comb, ⟨q0, hq0s, hpos⟩⟩
      rcases hex_aff with ⟨α, _, hαsum, hαcomb, ⟨q_pos, hq_pos_s, hq_pos_gt⟩⟩
      let Pset := s.filter (fun q => 0 < α q)
      have hPne : Pset.Nonempty := ⟨q_pos, by simp [Pset, hq_pos_s, hq_pos_gt]⟩
      rcases Finset.exists_min_image Pset (fun q => w q / α q) hPne with ⟨qmin, hqmin_P, hqmin_le⟩
      have hqmin_s : qmin ∈ s := (Finset.mem_filter.mp hqmin_P).1
      have hαmin_pos : 0 < α qmin := (Finset.mem_filter.mp hqmin_P).2
      set t := w qmin / α qmin
      have ht_pos : 0 < t := div_pos (hwpos qmin hqmin_s) hαmin_pos
      let w' : Pt2 → ℝ := fun q => w q - t * α q
      have hw'_nonneg : ∀ q ∈ s, 0 ≤ w' q := by
        intro q hqs
        by_cases hαq : 0 < α q
        · have hle_q := hqmin_le q (by simp [Pset, hqs, hαq])
          have : t * α q ≤ w q := (le_div_iff₀ hαq).mp hle_q
          dsimp only [w']; linarith
        · push_neg at hαq
          have : t * α q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hαq
          dsimp only [w']; linarith [hwpos q hqs]
      have hw'_qmin : w' qmin = 0 := by
        dsimp only [w', t]; rw [div_mul_cancel₀ _ (ne_of_gt hαmin_pos), sub_self]
      let s' := s.filter (fun q => 0 < w' q)
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
      have hqmin_not : qmin ∉ s' := by simp [s', hw'_qmin]
      have hs'_card_lt : s'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs'_sub, fun heq => hqmin_not (heq ▸ hqmin_s)⟩)
      have hw'_sum : ∑ q ∈ s', w' q = 1 := by
        have hfull : ∑ q ∈ s, w' q = 1 := by
          simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hαsum, mul_zero, sub_zero]
        rw [← hfull]
        apply Finset.sum_subset hs'_sub
        intro q hqs hqns
        have hle : w' q ≤ 0 := not_lt.mp (by simpa [s', hqs] using hqns)
        exact le_antisymm hle (hw'_nonneg q hqs)
      have hw'_comb : ∑ q ∈ s', w' q • q = p := by
        have hfull : ∑ q ∈ s, w' q • q = p := by
          have : ∑ q ∈ s, w' q • q = ∑ q ∈ s, w q • q - t • ∑ q ∈ s, α q • q := by
            simp only [w', sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
          rw [this, hwp, hαcomb]; ext <;> simp
        rw [← hfull]
        apply Finset.sum_subset hs'_sub
        intro q hqs hqns
        have hle : w' q ≤ 0 := not_lt.mp (by simpa [s', hqs] using hqns)
        rw [le_antisymm hle (hw'_nonneg q hqs), zero_smul]
      rcases ih s'.card hs'_card_lt s' w' p rfl (fun q hq => (Finset.mem_filter.mp hq).2)
        hw'_sum hw'_comb with ⟨t0, ht0_sub, ht0_card, u, hu_pos, hu1, hup⟩
      exact ⟨t0, ht0_sub.trans hs'_sub, ht0_card, u, hu_pos, hu1, hup⟩

/-- **Lemma 2'' (hull size from chirotope):** In a non-degenerate configuration `P`,
`P i` is NOT a hull vertex iff there exist three distinct other labels `a, b, d` with
`χ(a,b,i) = χ(b,d,i) = χ(d,a,i)`. -/
theorem not_isHullVertex_iff {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) (i : Fin N) :
    ¬ IsHullVertex P i ↔
      ∃ a b d : Fin N, a ≠ i ∧ b ≠ i ∧ d ≠ i ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        chirotopeOf P a b i = chirotopeOf P b d i ∧
        chirotopeOf P b d i = chirotopeOf P d a i := by
  unfold IsHullVertex
  rw [not_not]
  constructor
  · intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    rcases hmem with ⟨ι, _, w0, z, hw0, hw1, hz, hsum0⟩
    -- Collapse to a Finset of points in P '' {j | j ≠ i} with strictly positive weights
    let img : Finset Pt2 := Finset.univ.image z
    let w : Pt2 → ℝ := fun q => ∑ r ∈ Finset.univ.filter (fun r => z r = q), w0 r
    let s0 := img.filter (fun q => 0 < w q)
    have hs0_sub : (s0 : Set Pt2) ⊆ P '' { j : Fin N | j ≠ i } := by
      intro q hq
      have hqm : q ∈ img := (Finset.mem_filter.mp hq).1
      rcases Finset.mem_image.mp hqm with ⟨r, _, rfl⟩
      exact hz r
    have hw_nonneg : ∀ q ∈ img, 0 ≤ w q := fun q _ => Finset.sum_nonneg fun r _ => hw0 r
    have hw_sum_img : ∑ q ∈ img, w q = 1 := by
      rw [← hw1]; simp only [w]
      exact (Finset.sum_fiberwise_of_maps_to (fun r _ => Finset.mem_image_of_mem z (Finset.mem_univ r)) w0)
    have hw_sum : ∑ q ∈ s0, w q = 1 := by
      rw [← hw_sum_img]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hqm hqns
      exact le_antisymm (not_lt.mp (by simpa [s0, hqm] using hqns)) (hw_nonneg q hqm)
    have hw_comb_img : ∑ q ∈ img, w q • q = P i := by
      rw [← hsum0]; simp only [w, Finset.sum_smul]
      have h1 : ∀ q ∈ img, ∑ r ∈ Finset.univ.filter (fun r => z r = q), w0 r • q =
          ∑ r ∈ Finset.univ.filter (fun r => z r = q), w0 r • z r := by
        intro q _; apply Finset.sum_congr rfl; intro r hr; rw [(Finset.mem_filter.mp hr).2]
      rw [Finset.sum_congr rfl h1]
      exact Finset.sum_fiberwise_of_maps_to (fun r _ => Finset.mem_image_of_mem z (Finset.mem_univ r)) (fun r => w0 r • z r)
    have hw_comb : ∑ q ∈ s0, w q • q = P i := by
      rw [← hw_comb_img]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hqm hqns
      rw [le_antisymm (not_lt.mp (by simpa [s0, hqm] using hqns)) (hw_nonneg q hqm), zero_smul]
    rcases planar_caratheodory_aux s0.card s0 w (P i) rfl
      (fun q hq => (Finset.mem_filter.mp hq).2) hw_sum hw_comb with
      ⟨s, hssub0, hscard_le, u, hu_pos, hs_sum, hs_comb⟩
    have hssub : (s : Set Pt2) ⊆ P '' { j : Fin N | j ≠ i } :=
      (Finset.coe_subset.mpr hssub0).trans hs0_sub
    have hscard_eq3 : s.card = 3 := by
      have h0 : s.card ≠ 0 := by intro hc; rw [Finset.card_eq_zero.mp hc] at hs_sum; simp at hs_sum
      have h1 : s.card ≠ 1 := by
        intro hc; rcases Finset.card_eq_one.mp hc with ⟨q, rfl⟩
        simp only [Finset.sum_singleton] at hs_sum hs_comb
        rw [hs_sum, one_smul] at hs_comb
        rcases hssub (show q ∈ ({q} : Finset Pt2) by simp) with ⟨j, hji, hqj⟩
        exact hji (hP.1 (hqj.trans hs_comb))
      have h2 : s.card ≠ 2 := by
        intro hc; rcases Finset.card_eq_two.mp hc with ⟨q1, q2, hq12, rfl⟩
        simp only [Finset.sum_pair hq12] at hs_sum hs_comb
        rcases hssub (show q1 ∈ ({q1, q2} : Finset Pt2) by simp) with ⟨j1, hj1i, rfl⟩
        rcases hssub (show q2 ∈ ({P j1, q2} : Finset Pt2) by simp) with ⟨j2, hj2i, rfl⟩
        have hj12 : j1 ≠ j2 := fun h => hq12 (congrArg P h)
        have hpi1 : (P i).1 = u (P j1) * (P j1).1 + u (P j2) * (P j2).1 := by
          have := congrArg Prod.fst hs_comb; simpa [Prod.smul_fst, smul_eq_mul] using this.symm
        have hpi2 : (P i).2 = u (P j1) * (P j1).2 + u (P j2) * (P j2).2 := by
          have := congrArg Prod.snd hs_comb; simpa [Prod.smul_snd, smul_eq_mul] using this.symm
        have hdet0 : orientDet (P j1) (P j2) (P i) = 0 := by
          unfold orientDet; rw [hpi1, hpi2]
          have : u (P j2) = 1 - u (P j1) := by linarith
          rw [this]; ring
        exact hP.2 j1 j2 i hj12 hj1i hj2i hdet0
      omega
    rcases Finset.card_eq_three.mp hscard_eq3 with ⟨q1, q2, q3, h12, h13, h23, hseq⟩
    rw [hseq] at hs_sum hs_comb hssub hu_pos
    rcases hssub (show q1 ∈ ({q1, q2, q3} : Finset Pt2) by simp) with ⟨a, hai, rfl⟩
    rcases hssub (show q2 ∈ ({P a, q2, q3} : Finset Pt2) by simp) with ⟨b, hbi, rfl⟩
    rcases hssub (show q3 ∈ ({P a, P b, q3} : Finset Pt2) by simp) with ⟨d, hdi, rfl⟩
    have hab : a ≠ b := fun h => h12 (congrArg P h)
    have had : a ≠ d := fun h => h13 (congrArg P h)
    have hbd : b ≠ d := fun h => h23 (congrArg P h)
    have hwa : 0 < u (P a) := hu_pos (P a) (by simp)
    have hwb : 0 < u (P b) := hu_pos (P b) (by simp)
    have hwd : 0 < u (P d) := hu_pos (P d) (by simp)
    have hws : u (P a) + u (P b) + u (P d) = 1 := by
      simp only [Finset.sum_insert (show P a ∉ ({P b, P d} : Finset Pt2) by simp [h12, h13]),
        Finset.sum_pair h23] at hs_sum
      linarith
    have hpi1 : (P i).1 = u (P a) * (P a).1 + u (P b) * (P b).1 + u (P d) * (P d).1 := by
      simp only [Finset.sum_insert (show P a ∉ ({P b, P d} : Finset Pt2) by simp [h12, h13]),
        Finset.sum_pair h23] at hs_comb
      have := congrArg Prod.fst hs_comb
      simpa [Prod.smul_fst, smul_eq_mul, add_assoc] using this.symm
    have hpi2 : (P i).2 = u (P a) * (P a).2 + u (P b) * (P b).2 + u (P d) * (P d).2 := by
      simp only [Finset.sum_insert (show P a ∉ ({P b, P d} : Finset Pt2) by simp [h12, h13]),
        Finset.sum_pair h23] at hs_comb
      have := congrArg Prod.snd hs_comb
      simpa [Prod.smul_snd, smul_eq_mul, add_assoc] using this.symm
    have hd_ab : orientDet (P a) (P b) (P i) = u (P d) * orientDet (P a) (P b) (P d) := by
      unfold orientDet; rw [hpi1, hpi2]; have hw : u (P a) = 1 - u (P b) - u (P d) := by linarith
      rw [hw]; ring
    have hd_bd : orientDet (P b) (P d) (P i) = u (P a) * orientDet (P a) (P b) (P d) := by
      unfold orientDet; rw [hpi1, hpi2]; have hw : u (P a) = 1 - u (P b) - u (P d) := by linarith
      rw [hw]; ring
    have hd_da : orientDet (P d) (P a) (P i) = u (P b) * orientDet (P a) (P b) (P d) := by
      unfold orientDet; rw [hpi1, hpi2]; have hw : u (P a) = 1 - u (P b) - u (P d) := by linarith
      rw [hw]; ring
    refine ⟨a, b, d, hai, hbi, hdi, hab, had, hbd, ?_, ?_⟩
    · unfold chirotopeOf; rw [hd_ab, hd_bd, signR_mul_pos_const hwd, signR_mul_pos_const hwa]
    · unfold chirotopeOf; rw [hd_bd, hd_da, signR_mul_pos_const hwa, signR_mul_pos_const hwb]
  · rintro ⟨a, b, d, hai, hbi, hdi, hab, had, hbd, hs1, hs2⟩
    set D1 := orientDet (P b) (P d) (P i)
    set D2 := orientDet (P d) (P a) (P i)
    set D3 := orientDet (P a) (P b) (P i)
    set D := orientDet (P a) (P b) (P d)
    have hP4 : D = D1 + D2 + D3 := by
      have h := orientDet_P4 (P a) (P b) (P d) (P i)
      have h2 : orientDet (P a) (P d) (P i) = -D2 := orientDet_swap12 (P d) (P a) (P i)
      linarith
    have hD1_ne : D1 ≠ 0 := hP.2 b d i hbd hbi hdi
    have hD2_ne : D2 ≠ 0 := hP.2 d a i had.symm hdi hai
    have hD3_ne : D3 ≠ 0 := hP.2 a b i hab hai hbi
    have hD_ne : D ≠ 0 := hP.2 a b d hab had hbd
    have hs1' : signR D3 = signR D1 := hs1
    have hs2' : signR D1 = signR D2 := hs2
    have hpos_ratios : 0 < D1 / D ∧ 0 < D2 / D ∧ 0 < D3 / D := by
      rcases signR_ne_zero hD3_ne with h3 | h3
      · have hp1 : 0 < D1 := signR_eq_one_iff.mp (hs1'.symm.trans h3)
        have hp2 : 0 < D2 := signR_eq_one_iff.mp (hs2'.symm.trans (hs1'.symm.trans h3))
        have hp3 : 0 < D3 := signR_eq_one_iff.mp h3
        have hpD : 0 < D := by linarith
        exact ⟨div_pos hp1 hpD, div_pos hp2 hpD, div_pos hp3 hpD⟩
      · have hn1 : D1 < 0 := signR_eq_neg_one_iff.mp (hs1'.symm.trans h3)
        have hn2 : D2 < 0 := signR_eq_neg_one_iff.mp (hs2'.symm.trans (hs1'.symm.trans h3))
        have hn3 : D3 < 0 := signR_eq_neg_one_iff.mp h3
        have hnD : D < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg hn1 hnD, div_pos_of_neg_of_neg hn2 hnD,
               div_pos_of_neg_of_neg hn3 hnD⟩
    have hsum1 : D1 / D + D2 / D + D3 / D = 1 := by
      rw [← add_div, ← add_div, ← hP4, div_self hD_ne]
    have hpi1 : (D1 / D) * (P a).1 + (D2 / D) * (P b).1 + (D3 / D) * (P d).1 = (P i).1 := by
      have hnum : D1 * (P a).1 + D2 * (P b).1 + D3 * (P d).1 = D * (P i).1 := by
        dsimp only [D1, D2, D3, D]; unfold orientDet; ring
      field_simp; linarith
    have hpi2 : (D1 / D) * (P a).2 + (D2 / D) * (P b).2 + (D3 / D) * (P d).2 = (P i).2 := by
      have hnum : D1 * (P a).2 + D2 * (P b).2 + D3 * (P d).2 = D * (P i).2 := by
        dsimp only [D1, D2, D3, D]; unfold orientDet; ring
      field_simp; linarith
    have hsub : ({P a, P b, P d} : Set Pt2) ⊆ P '' { j : Fin N | j ≠ i } := by
      intro q hq; rcases hq with rfl | rfl | rfl
      · exact ⟨a, hai, rfl⟩
      · exact ⟨b, hbi, rfl⟩
      · exact ⟨d, hdi, rfl⟩
    apply convexHull_mono hsub
    have hmem_a : P a ∈ convexHull ℝ ({P a, P b, P d} : Set Pt2) := subset_convexHull ℝ _ (by simp)
    have hmem_b : P b ∈ convexHull ℝ ({P a, P b, P d} : Set Pt2) := subset_convexHull ℝ _ (by simp)
    have hmem_d : P d ∈ convexHull ℝ ({P a, P b, P d} : Set Pt2) := subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({P a, P b, P d} : Set Pt2)
    have h12_pos : 0 < D1 / D + D2 / D := by linarith [hpos_ratios.1, hpos_ratios.2.1]
    set t := D1 / D + D2 / D
    have hcomb_ab : (D1 / D / t) • P a + (D2 / D / t) • P b ∈
        convexHull ℝ ({P a, P b, P d} : Set Pt2) := by
      apply hconv hmem_a hmem_b (le_of_lt (div_pos hpos_ratios.1 h12_pos))
        (le_of_lt (div_pos hpos_ratios.2.1 h12_pos))
      rw [← add_div, div_self (ne_of_gt h12_pos)]
    have hcomb : t • ((D1 / D / t) • P a + (D2 / D / t) • P b) + (D3 / D) • P d ∈
        convexHull ℝ ({P a, P b, P d} : Set Pt2) :=
      hconv hcomb_ab hmem_d (le_of_lt h12_pos) (le_of_lt hpos_ratios.2.2) (by linarith)
    convert hcomb using 1
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have ht0 := ne_of_gt h12_pos; rw [← hpi1]; field_simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have ht0 := ne_of_gt h12_pos; rw [← hpi2]; field_simp

theorem hullSize_eq_of_chirotope_eq {N : ℕ} {P Q : Fin N → Pt2}
    (hP : IsConfig P) (hQ : IsConfig Q) (hχ : chirotopeOf P = chirotopeOf Q) :
    hullSize P = hullSize Q := by
  unfold hullSize; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← not_iff_not, not_isHullVertex_iff hP, not_isHullVertex_iff hQ, hχ]

/-! ### 7. Lemma 5 (Planar Rigidity and Similarities) -/

theorem IsOrientPresSim.dist2_eq {N : ℕ} {P Q : Fin N → Pt2} (h : IsOrientPresSim P Q) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ i j : Fin N, dist2 (Q i) (Q j) = lam * dist2 (P i) (P j) := by
  rcases h with ⟨lam, c, s, tx, ty, hlam, hcs, hQ⟩
  refine ⟨lam, hlam, fun i j => ?_⟩
  rw [hQ i, hQ j]; unfold dist2
  have hsq : ((lam * (c * (P j).1 - s * (P j).2) + tx) -
              (lam * (c * (P i).1 - s * (P i).2) + tx)) ^ 2 +
             ((lam * (s * (P j).1 + c * (P j).2) + ty) -
              (lam * (s * (P i).1 + c * (P i).2) + ty)) ^ 2 =
             lam ^ 2 * (((P j).1 - (P i).1) ^ 2 + ((P j).2 - (P i).2) ^ 2) := by
    calc _ = lam ^ 2 * (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) ^ 2 + ((P j).2 - (P i).2) ^ 2) := by ring
      _ = _ := by rw [hcs, mul_one]
  rw [hsq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam)]

theorem IsOrientRevSim.dist2_eq {N : ℕ} {P Q : Fin N → Pt2} (h : IsOrientRevSim P Q) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ i j : Fin N, dist2 (Q i) (Q j) = lam * dist2 (P i) (P j) := by
  rcases h with ⟨lam, c, s, tx, ty, hlam, hcs, hQ⟩
  refine ⟨lam, hlam, fun i j => ?_⟩
  rw [hQ i, hQ j]; unfold dist2
  have hsq : ((lam * (c * (P j).1 + s * (P j).2) + tx) -
              (lam * (c * (P i).1 + s * (P i).2) + tx)) ^ 2 +
             ((lam * (s * (P j).1 - c * (P j).2) + ty) -
              (lam * (s * (P i).1 - c * (P i).2) + ty)) ^ 2 =
             lam ^ 2 * (((P j).1 - (P i).1) ^ 2 + ((P j).2 - (P i).2) ^ 2) := by
    calc _ = lam ^ 2 * (c ^ 2 + s ^ 2) * (((P j).1 - (P i).1) ^ 2 + ((P j).2 - (P i).2) ^ 2) := by ring
      _ = _ := by rw [hcs, mul_one]
  rw [hsq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam)]

theorem IsOrientPresSim.orientDet_eq {N : ℕ} {P Q : Fin N → Pt2} (h : IsOrientPresSim P Q) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ i j k : Fin N, orientDet (Q i) (Q j) (Q k) = lam ^ 2 * orientDet (P i) (P j) (P k) := by
  rcases h with ⟨lam, c, s, tx, ty, hlam, hcs, hQ⟩
  refine ⟨lam, hlam, fun i j k => ?_⟩
  rw [hQ i, hQ j, hQ k]; unfold orientDet
  calc _ = lam ^ 2 * (c ^ 2 + s ^ 2) *
      (((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1)) := by ring
    _ = _ := by rw [hcs, mul_one]

theorem IsOrientRevSim.orientDet_eq {N : ℕ} {P Q : Fin N → Pt2} (h : IsOrientRevSim P Q) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ i j k : Fin N, orientDet (Q i) (Q j) (Q k) = -(lam ^ 2 * orientDet (P i) (P j) (P k)) := by
  rcases h with ⟨lam, c, s, tx, ty, hlam, hcs, hQ⟩
  refine ⟨lam, hlam, fun i j k => ?_⟩
  rw [hQ i, hQ j, hQ k]; unfold orientDet
  calc _ = -(lam ^ 2 * (c ^ 2 + s ^ 2) *
      (((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1))) := by ring
    _ = _ := by rw [hcs, mul_one]

theorem IsOrientPresSim.isConfig_and_chirotope {N : ℕ} {P Q : Fin N → Pt2}
    (hP : IsConfig P) (h : IsOrientPresSim P Q) :
    IsConfig Q ∧ chirotopeOf Q = chirotopeOf P ∧ angleVec Q = angleVec P := by
  rcases h.dist2_eq with ⟨lam1, hlam1, hdist⟩
  rcases h.orientDet_eq with ⟨lam2, hlam2, hdet⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij; by_contra hne
    have h0 : dist2 (Q i) (Q j) = 0 := by rw [hij, dist2_self]
    have hp : 0 < lam1 * dist2 (P i) (P j) := mul_pos hlam1 (dist2_pos_of_ne (fun e => hne (hP.1 e)))
    linarith [hdist i j]
  · intro i j k hij hik hjk; rw [hdet i j k]
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hlam2)) (hP.2 i j k hij hik hjk)
  · funext i j k; unfold chirotopeOf
    rw [hdet i j k, signR_mul_pos_const (sq_pos_of_pos hlam2)]
  · funext s; unfold angleVec angle2
    rw [hdist s.node s.p1, hdist s.node s.p2, hdist s.p1 s.p2, lawOfCosinesAngle_scale hlam1]

theorem IsOrientRevSim.isConfig_and_chirotope {N : ℕ} {P Q : Fin N → Pt2}
    (hP : IsConfig P) (h : IsOrientRevSim P Q) :
    IsConfig Q ∧ (∀ i j k, chirotopeOf Q i j k = -(chirotopeOf P i j k)) ∧ angleVec Q = angleVec P := by
  rcases h.dist2_eq with ⟨lam1, hlam1, hdist⟩
  rcases h.orientDet_eq with ⟨lam2, hlam2, hdet⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij; by_contra hne
    have h0 : dist2 (Q i) (Q j) = 0 := by rw [hij, dist2_self]
    have hp : 0 < lam1 * dist2 (P i) (P j) := mul_pos hlam1 (dist2_pos_of_ne (fun e => hne (hP.1 e)))
    linarith [hdist i j]
  · intro i j k hij hik hjk; rw [hdet i j k]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hlam2)) (hP.2 i j k hij hik hjk))
  · intro i j k; unfold chirotopeOf
    rw [hdet i j k, signR_neg, signR_mul_pos_const (sq_pos_of_pos hlam2)]
  · funext s; unfold angleVec angle2
    rw [hdist s.node s.p1, hdist s.node s.p2, hdist s.p1 s.p2, lawOfCosinesAngle_scale hlam1]

theorem IsSimilar.isConfig_and_angleVec {N : ℕ} {P Q : Fin N → Pt2}
    (hP : IsConfig P) (h : IsSimilar P Q) :
    IsConfig Q ∧ angleVec Q = angleVec P := by
  rcases h with h1 | h2
  · exact ⟨(h1.isConfig_and_chirotope hP).1, (h1.isConfig_and_chirotope hP).2.2⟩
  · exact ⟨(h2.isConfig_and_chirotope hP).1, (h2.isConfig_and_chirotope hP).2.2⟩

/-- Point uniqueness from distances to three non-collinear points (Lemma 5 helper). -/
theorem pt2_eq_of_dist2_eq_three {a b c x y : Pt2} (hdet : orientDet a b c ≠ 0)
    (ha : dist2 x a = dist2 y a) (hb : dist2 x b = dist2 y b) (hc : dist2 x c = dist2 y c) :
    x = y := by
  have ha2 : (a.1 - x.1) ^ 2 + (a.2 - x.2) ^ 2 = (a.1 - y.1) ^ 2 + (a.2 - y.2) ^ 2 := by
    rw [← dist2_sq, ← dist2_sq, ha]
  have hb2 : (b.1 - x.1) ^ 2 + (b.2 - x.2) ^ 2 = (b.1 - y.1) ^ 2 + (b.2 - y.2) ^ 2 := by
    rw [← dist2_sq, ← dist2_sq, hb]
  have hc2 : (c.1 - x.1) ^ 2 + (c.2 - x.2) ^ 2 = (c.1 - y.1) ^ 2 + (c.2 - y.2) ^ 2 := by
    rw [← dist2_sq, ← dist2_sq, hc]
  have heq1 : (b.1 - a.1) * (x.1 - y.1) + (b.2 - a.2) * (x.2 - y.2) = 0 := by linarith
  have heq2 : (c.1 - a.1) * (x.1 - y.1) + (c.2 - a.2) * (x.2 - y.2) = 0 := by linarith
  have hx : orientDet a b c * (x.1 - y.1) = 0 := by
    unfold orientDet; linear_combination (c.2 - a.2) * heq1 - (b.2 - a.2) * heq2
  have hy : orientDet a b c * (x.2 - y.2) = 0 := by
    unfold orientDet; linear_combination -(c.1 - a.1) * heq1 + (b.1 - a.1) * heq2
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet))
                 (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet))

/-- Point determined up to reflection across the line `a b` by distances to distinct `a, b`. -/
theorem pt2_eq_or_reflect_of_dist2_eq_two {a b x y : Pt2} (hab : a ≠ b)
    (ha : dist2 x a = dist2 y a) (hb : dist2 x b = dist2 y b) :
    x = y ∨ x = reflectAcrossLine a b y := by
  set dx := b.1 - a.1
  set dy := b.2 - a.2
  have hd2 : 0 < dx ^ 2 + dy ^ 2 := by
    have := dist2_pos_of_ne hab
    rw [← dist2_sq]; exact sq_pos_of_pos this
  have hd2_ne : dx ^ 2 + dy ^ 2 ≠ 0 := ne_of_gt hd2
  have ha2 : (x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2 = (y.1 - a.1) ^ 2 + (y.2 - a.2) ^ 2 := by
    have h1 := dist2_sq a x; have h2 := dist2_sq a y
    rw [dist2_symm a x, ha, dist2_symm y a] at h1; linarith
  have hb2 : (x.1 - b.1) ^ 2 + (x.2 - b.2) ^ 2 = (y.1 - b.1) ^ 2 + (y.2 - b.2) ^ 2 := by
    have h1 := dist2_sq b x; have h2 := dist2_sq b y
    rw [dist2_symm b x, hb, dist2_symm y b] at h1; linarith
  have hproj : (x.1 - a.1) * dx + (x.2 - a.2) * dy = (y.1 - a.1) * dx + (y.2 - a.2) * dy := by
    dsimp only [dx, dy]; linarith
  have hperp_sq : ((x.1 - a.1) * dy - (x.2 - a.2) * dx) ^ 2 =
      ((y.1 - a.1) * dy - (y.2 - a.2) * dx) ^ 2 := by
    have h1 : ((x.1 - a.1) * dx + (x.2 - a.2) * dy) ^ 2 +
        ((x.1 - a.1) * dy - (x.2 - a.2) * dx) ^ 2 =
        ((x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2) * (dx ^ 2 + dy ^ 2) := by ring
    have h2 : ((y.1 - a.1) * dx + (y.2 - a.2) * dy) ^ 2 +
        ((y.1 - a.1) * dy - (y.2 - a.2) * dx) ^ 2 =
        ((y.1 - a.1) ^ 2 + (y.2 - a.2) ^ 2) * (dx ^ 2 + dy ^ 2) := by ring
    rw [hproj, ha2] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hperp_sq with hsame | hopp
  · left
    have hx : (dx ^ 2 + dy ^ 2) * (x.1 - y.1) = 0 := by linear_combination dx * hproj + dy * hsame
    have hy : (dx ^ 2 + dy ^ 2) * (x.2 - y.2) = 0 := by linear_combination dy * hproj - dx * hsame
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd2_ne))
                   (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd2_ne))
  · right
    unfold reflectAcrossLine; dsimp only
    apply Prod.ext
    · have h1 : (dx ^ 2 + dy ^ 2) * x.1 =
          2 * (a.1 * (dx ^ 2 + dy ^ 2) + ((y.1 - a.1) * dx + (y.2 - a.2) * dy) * dx) -
          (dx ^ 2 + dy ^ 2) * y.1 := by linear_combination dx * hproj + dy * hopp
      have h2 : (dx ^ 2 + dy ^ 2) * (2 * (a.1 + ((y.1 - a.1) * dx + (y.2 - a.2) * dy) /
          (dx ^ 2 + dy ^ 2) * dx) - y.1) =
          2 * (a.1 * (dx ^ 2 + dy ^ 2) + ((y.1 - a.1) * dx + (y.2 - a.2) * dy) * dx) -
          (dx ^ 2 + dy ^ 2) * y.1 := by field_simp
      exact mul_left_cancel₀ hd2_ne (h1.trans h2.symm)
    · have h1 : (dx ^ 2 + dy ^ 2) * x.2 =
          2 * (a.2 * (dx ^ 2 + dy ^ 2) + ((y.1 - a.1) * dx + (y.2 - a.2) * dy) * dy) -
          (dx ^ 2 + dy ^ 2) * y.2 := by linear_combination dy * hproj - dx * hopp
      have h2 : (dx ^ 2 + dy ^ 2) * (2 * (a.2 + ((y.1 - a.1) * dx + (y.2 - a.2) * dy) /
          (dx ^ 2 + dy ^ 2) * dy) - y.2) =
          2 * (a.2 * (dx ^ 2 + dy ^ 2) + ((y.1 - a.1) * dx + (y.2 - a.2) * dy) * dy) -
          (dx ^ 2 + dy ^ 2) * y.2 := by field_simp
      exact mul_left_cancel₀ hd2_ne (h1.trans h2.symm)

/-- **Lemma 5 (rigidity):** Let `P, Q` be tuples in `ℝ²` with
`dist2 (Q i) (Q j) = lam * dist2 (P i) (P j)` for all `i, j` (`lam > 0`), and let `P` contain
three non-collinear points. Then `Q` is the image of `P` under one similarity of ratio `lam`.
For `lam = 1` this is an isometry. Other points of the tuples may coincide or be collinear. -/
theorem planar_rigidity_of_triangle {N : ℕ} {P Q : Fin N → Pt2} {i0 i1 i2 : Fin N}
    (htri : orientDet (P i0) (P i1) (P i2) ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hdist : ∀ i j : Fin N, dist2 (Q i) (Q j) = lam * dist2 (P i) (P j)) :
    (∃ c s tx ty : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ∀ i : Fin N,
      Q i = (lam * (c * (P i).1 - s * (P i).2) + tx,
             lam * (s * (P i).1 + c * (P i).2) + ty)) ∨
    (∃ c s tx ty : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ∀ i : Fin N,
      Q i = (lam * (c * (P i).1 + s * (P i).2) + tx,
             lam * (s * (P i).1 - c * (P i).2) + ty)) := by
  have hP01 : P i0 ≠ P i1 := by
    intro h; apply htri; rw [h]; exact orientDet_self12 _ _
  set ux := (P i1).1 - (P i0).1
  set uy := (P i1).2 - (P i0).2
  set vx := (Q i1).1 - (Q i0).1
  set vy := (Q i1).2 - (Q i0).2
  have hu_pos : 0 < dist2 (P i0) (P i1) := dist2_pos_of_ne hP01
  have hu2 : ux ^ 2 + uy ^ 2 = dist2 (P i0) (P i1) ^ 2 := (dist2_sq (P i0) (P i1)).symm
  have hu2_ne : ux ^ 2 + uy ^ 2 ≠ 0 := by rw [hu2]; exact pow_ne_zero 2 (ne_of_gt hu_pos)
  have hv2 : vx ^ 2 + vy ^ 2 = lam ^ 2 * (ux ^ 2 + uy ^ 2) := by
    rw [hu2, ← dist2_sq (Q i0) (Q i1), hdist i0 i1]; ring
  set c1 := (ux * vx + uy * vy) / (lam * (ux ^ 2 + uy ^ 2))
  set s1 := (ux * vy - uy * vx) / (lam * (ux ^ 2 + uy ^ 2))
  have hcs1 : c1 ^ 2 + s1 ^ 2 = 1 := by
    have hnum : (ux * vx + uy * vy) ^ 2 + (ux * vy - uy * vx) ^ 2 =
        (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by ring
    dsimp only [c1, s1]
    rw [div_pow, div_pow, ← add_div, hnum, hv2]
    have hlam0 := ne_of_gt hlam
    field_simp
  set tx1 := (Q i0).1 - lam * (c1 * (P i0).1 - s1 * (P i0).2)
  set ty1 := (Q i0).2 - lam * (s1 * (P i0).1 + c1 * (P i0).2)
  let R1 : Fin N → Pt2 := fun i =>
    (lam * (c1 * (P i).1 - s1 * (P i).2) + tx1,
     lam * (s1 * (P i).1 + c1 * (P i).2) + ty1)
  have hR1_sim : IsOrientPresSim P R1 := ⟨lam, c1, s1, tx1, ty1, hlam, hcs1, fun _ => rfl⟩
  have hR1_0 : R1 i0 = Q i0 := by apply Prod.ext <;> dsimp only [R1, tx1, ty1] <;> ring
  have hR1_1 : R1 i1 = Q i1 := by
    have hlam0 := ne_of_gt hlam
    apply Prod.ext <;> dsimp only [R1, tx1, ty1, c1, s1]
    · have : lam * ((ux * vx + uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).1 -
          (ux * vy - uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).2) +
          ((Q i0).1 - lam * ((ux * vx + uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).1 -
          (ux * vy - uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).2)) =
          (Q i0).1 + ((ux * vx + uy * vy) * ux - (ux * vy - uy * vx) * uy) / (ux ^ 2 + uy ^ 2) := by
        dsimp only [ux, uy]; field_simp; ring
      rw [this]
      have : (ux * vx + uy * vy) * ux - (ux * vy - uy * vx) * uy = vx * (ux ^ 2 + uy ^ 2) := by ring
      rw [this, mul_div_cancel_right₀ _ hu2_ne]; dsimp only [vx]; ring
    · have : lam * ((ux * vy - uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).1 +
          (ux * vx + uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).2) +
          ((Q i0).2 - lam * ((ux * vy - uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).1 +
          (ux * vx + uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).2)) =
          (Q i0).2 + ((ux * vy - uy * vx) * ux + (ux * vx + uy * vy) * uy) / (ux ^ 2 + uy ^ 2) := by
        dsimp only [ux, uy]; field_simp; ring
      rw [this]
      have : (ux * vy - uy * vx) * ux + (ux * vx + uy * vy) * uy = vy * (ux ^ 2 + uy ^ 2) := by ring
      rw [this, mul_div_cancel_right₀ _ hu2_ne]; dsimp only [vy]; ring
  set c2 := (ux * vx - uy * vy) / (lam * (ux ^ 2 + uy ^ 2))
  set s2 := (ux * vy + uy * vx) / (lam * (ux ^ 2 + uy ^ 2))
  have hcs2 : c2 ^ 2 + s2 ^ 2 = 1 := by
    have hnum : (ux * vx - uy * vy) ^ 2 + (ux * vy + uy * vx) ^ 2 =
        (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by ring
    dsimp only [c2, s2]
    rw [div_pow, div_pow, ← add_div, hnum, hv2]
    have hlam0 := ne_of_gt hlam
    field_simp
  set tx2 := (Q i0).1 - lam * (c2 * (P i0).1 + s2 * (P i0).2)
  set ty2 := (Q i0).2 - lam * (s2 * (P i0).1 - c2 * (P i0).2)
  let R2 : Fin N → Pt2 := fun i =>
    (lam * (c2 * (P i).1 + s2 * (P i).2) + tx2,
     lam * (s2 * (P i).1 - c2 * (P i).2) + ty2)
  have hR2_sim : IsOrientRevSim P R2 := ⟨lam, c2, s2, tx2, ty2, hlam, hcs2, fun _ => rfl⟩
  have hR2_0 : R2 i0 = Q i0 := by apply Prod.ext <;> dsimp only [R2, tx2, ty2] <;> ring
  have hR2_1 : R2 i1 = Q i1 := by
    have hlam0 := ne_of_gt hlam
    apply Prod.ext <;> dsimp only [R2, tx2, ty2, c2, s2]
    · have : lam * ((ux * vx - uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).1 +
          (ux * vy + uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).2) +
          ((Q i0).1 - lam * ((ux * vx - uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).1 +
          (ux * vy + uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).2)) =
          (Q i0).1 + ((ux * vx - uy * vy) * ux + (ux * vy + uy * vx) * uy) / (ux ^ 2 + uy ^ 2) := by
        dsimp only [ux, uy]; field_simp; ring
      rw [this]
      have : (ux * vx - uy * vy) * ux + (ux * vy + uy * vx) * uy = vx * (ux ^ 2 + uy ^ 2) := by ring
      rw [this, mul_div_cancel_right₀ _ hu2_ne]; dsimp only [vx]; ring
    · have : lam * ((ux * vy + uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).1 -
          (ux * vx - uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i1).2) +
          ((Q i0).2 - lam * ((ux * vy + uy * vx) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).1 -
          (ux * vx - uy * vy) / (lam * (ux ^ 2 + uy ^ 2)) * (P i0).2)) =
          (Q i0).2 + ((ux * vy + uy * vx) * ux - (ux * vx - uy * vy) * uy) / (ux ^ 2 + uy ^ 2) := by
        dsimp only [ux, uy]; field_simp; ring
      rw [this]
      have : (ux * vy + uy * vx) * ux - (ux * vx - uy * vy) * uy = vy * (ux ^ 2 + uy ^ 2) := by ring
      rw [this, mul_div_cancel_right₀ _ hu2_ne]; dsimp only [vy]; ring
  rcases hR1_sim.dist2_eq with ⟨l1, _, hd1⟩
  rcases hR2_sim.dist2_eq with ⟨l2, _, hd2⟩
  have hl1_eq : l1 = lam := by
    have := hd1 i0 i1; rw [hR1_0, hR1_1, hdist i0 i1] at this
    exact mul_right_cancel₀ (ne_of_gt hu_pos) this.symm
  have hl2_eq : l2 = lam := by
    have := hd2 i0 i1; rw [hR2_0, hR2_1, hdist i0 i1] at this
    exact mul_right_cancel₀ (ne_of_gt hu_pos) this.symm
  rw [hl1_eq] at hd1; rw [hl2_eq] at hd2
  have hQ01 : Q i0 ≠ Q i1 := by
    intro h
    have h1 := hdist i0 i1
    rw [h, dist2_self] at h1
    exact absurd h1 (ne_of_lt (mul_pos hlam hu_pos))
  have hdetR1 : orientDet (R1 i0) (R1 i1) (R1 i2) = lam ^ 2 * orientDet (P i0) (P i1) (P i2) := by
    unfold orientDet; dsimp only [R1, tx1, ty1]
    calc _ = lam ^ 2 * (c1 ^ 2 + s1 ^ 2) *
        (((P i1).1 - (P i0).1) * ((P i2).2 - (P i0).2) -
         ((P i1).2 - (P i0).2) * ((P i2).1 - (P i0).1)) := by ring
      _ = _ := by rw [hcs1, mul_one]
  have hdetR2 : orientDet (R2 i0) (R2 i1) (R2 i2) =
      -(lam ^ 2 * orientDet (P i0) (P i1) (P i2)) := by
    unfold orientDet; dsimp only [R2, tx2, ty2]
    calc _ = -(lam ^ 2 * (c2 ^ 2 + s2 ^ 2) *
        (((P i1).1 - (P i0).1) * ((P i2).2 - (P i0).2) -
         ((P i1).2 - (P i0).2) * ((P i2).1 - (P i0).1))) := by ring
      _ = _ := by rw [hcs2, mul_one]
  have hdet_ne : lam ^ 2 * orientDet (P i0) (P i1) (P i2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ne_of_gt hlam)) htri
  have hR1_refl : R2 i2 = reflectAcrossLine (Q i0) (Q i1) (R1 i2) := by
    have hne : R2 i2 ≠ R1 i2 := by
      intro heq
      have hdet_eq1 := hdetR1
      have hdet_eq2 := hdetR2
      rw [hR1_0, hR1_1] at hdet_eq1
      rw [hR2_0, hR2_1, heq] at hdet_eq2
      exact hdet_ne (by linarith)
    have ha : dist2 (R2 i2) (Q i0) = dist2 (R1 i2) (Q i0) := by
      calc dist2 (R2 i2) (Q i0) = dist2 (R2 i2) (R2 i0) := by rw [hR2_0]
        _ = lam * dist2 (P i2) (P i0) := hd2 i2 i0
        _ = dist2 (R1 i2) (R1 i0) := (hd1 i2 i0).symm
        _ = dist2 (R1 i2) (Q i0) := by rw [hR1_0]
    have hb : dist2 (R2 i2) (Q i1) = dist2 (R1 i2) (Q i1) := by
      calc dist2 (R2 i2) (Q i1) = dist2 (R2 i2) (R2 i1) := by rw [hR2_1]
        _ = lam * dist2 (P i2) (P i1) := hd2 i2 i1
        _ = dist2 (R1 i2) (R1 i1) := (hd1 i2 i1).symm
        _ = dist2 (R1 i2) (Q i1) := by rw [hR1_1]
    exact (pt2_eq_or_reflect_of_dist2_eq_two hQ01 ha hb).resolve_left hne
  have hQ2_or : Q i2 = R1 i2 ∨ Q i2 = R2 i2 := by
    have ha : dist2 (Q i2) (Q i0) = dist2 (R1 i2) (Q i0) := by rw [hdist, ← hR1_0, hd1]
    have hb : dist2 (Q i2) (Q i1) = dist2 (R1 i2) (Q i1) := by rw [hdist, ← hR1_1, hd1]
    rcases pt2_eq_or_reflect_of_dist2_eq_two hQ01 ha hb with h1 | h2
    · left; exact h1
    · right; rw [h2, hR1_refl]
  rcases hQ2_or with hQ2 | hQ2
  · left
    have hQtri : orientDet (Q i0) (Q i1) (Q i2) ≠ 0 := by
      rw [← hR1_0, ← hR1_1, hQ2, hdetR1]; exact hdet_ne
    have hQeq : Q = R1 := by
      funext k
      apply pt2_eq_of_dist2_eq_three hQtri
      · rw [hdist, ← hR1_0, hd1]
      · rw [hdist, ← hR1_1, hd1]
      · rw [hdist, hQ2, hd1]
    exact ⟨c1, s1, tx1, ty1, hcs1, fun i => congrFun hQeq i⟩
  · right
    have hQtri : orientDet (Q i0) (Q i1) (Q i2) ≠ 0 := by
      rw [← hR2_0, ← hR2_1, hQ2, hdetR2]; exact neg_ne_zero.mpr hdet_ne
    have hQeq : Q = R2 := by
      funext k
      apply pt2_eq_of_dist2_eq_three hQtri
      · rw [hdist, ← hR2_0, hd2]
      · rw [hdist, ← hR2_1, hd2]
      · rw [hdist, hQ2, hd2]
    exact ⟨c2, s2, tx2, ty2, hcs2, fun i => congrFun hQeq i⟩

/-- **Lemma 5 (planar similarity rigidity):** If `P, Q` are non-degenerate configurations on
`N ≥ 3` points and `dist2 (Q i) (Q j) = lam * dist2 (P i) (P j)` (`lam > 0`), then `Q` is a similarity
image of `P`. -/
theorem planar_rigidity {N : ℕ} (hN : 3 ≤ N) {P Q : Fin N → Pt2}
    (hP : IsConfig P) (_hQ : IsConfig Q) {lam : ℝ} (hlam : 0 < lam)
    (hdist : ∀ i j : Fin N, dist2 (Q i) (Q j) = lam * dist2 (P i) (P j)) :
    IsSimilar P Q := by
  have htri : orientDet (P ⟨0, by omega⟩) (P ⟨1, by omega⟩) (P ⟨2, by omega⟩) ≠ 0 :=
    hP.2 _ _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  rcases planar_rigidity_of_triangle htri hlam hdist with
    ⟨c, s, tx, ty, hcs, h⟩ | ⟨c, s, tx, ty, hcs, h⟩
  · exact Or.inl ⟨lam, c, s, tx, ty, hlam, hcs, h⟩
  · exact Or.inr ⟨lam, c, s, tx, ty, hlam, hcs, h⟩

/-! ### 8. Relabelling, Reflection, and Restriction Invariance -/

theorem reflectConfig_invol {N : ℕ} (P : Fin N → Pt2) :
    reflectConfig (reflectConfig P) = P := by
  funext i; simp [reflectConfig]

theorem reflectConfig_isOrientRevSim {N : ℕ} (P : Fin N → Pt2) :
    IsOrientRevSim P (reflectConfig P) :=
  ⟨1, -1, 0, 0, 0, by norm_num, by norm_num, fun i => by apply Prod.ext <;> simp [reflectConfig]⟩

theorem reflectConfig_isConfig {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    IsConfig (reflectConfig P) :=
  ((reflectConfig_isOrientRevSim P).isConfig_and_chirotope hP).1

theorem reflectConfig_chirotope {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) (i j k : Fin N) :
    chirotopeOf (reflectConfig P) i j k = -(chirotopeOf P i j k) :=
  ((reflectConfig_isOrientRevSim P).isConfig_and_chirotope hP).2.1 i j k

theorem reflectConfig_angleVec {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    angleVec (reflectConfig P) = angleVec P :=
  ((reflectConfig_isOrientRevSim P).isConfig_and_chirotope hP).2.2

theorem reflectClass_eq_equivClassOf {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    reflectClass (equivClassOf P) = equivClassOf (reflectConfig P) := by
  have hneg_maj : ∀ (a1 a2 a3 b1 b2 b3 : ℤ),
      (a1 = 1 ∨ a1 = -1) → (a2 = 1 ∨ a2 = -1) → (a3 = 1 ∨ a3 = -1) →
      (b1 = 1 ∨ b1 = -1) → (b2 = 1 ∨ b2 = -1) → (b3 = 1 ∨ b3 = -1) →
      ((0 < a1 + a2 + a3 ↔ 0 < b1 + b2 + b3) ↔ (0 < -a1 + -a2 + -a3 ↔ 0 < -b1 + -b2 + -b3)) := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;>
    rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> rcases hb3 with rfl | rfl <;> omega
  ext Q
  constructor
  · rintro ⟨R, ⟨hR, hPR⟩, rfl⟩
    refine ⟨reflectConfig_isConfig hR, ?_⟩
    rw [sameRadialSystem_iff_majority (reflectConfig_isConfig hP) (reflectConfig_isConfig hR)]
    rw [sameRadialSystem_iff_majority hP hR] at hPR
    intro i j k l hij hik hil hjk hjl hkl
    rw [reflectConfig_chirotope hP, reflectConfig_chirotope hP, reflectConfig_chirotope hP,
        reflectConfig_chirotope hR, reflectConfig_chirotope hR, reflectConfig_chirotope hR]
    exact (hneg_maj _ _ _ _ _ _
      (signR_ne_zero (hP.2 i j k hij hik hjk)) (signR_ne_zero (hP.2 i k l hik hil hkl))
      (signR_ne_zero (hP.2 i l j hil hij hjl.symm)) (signR_ne_zero (hR.2 i j k hij hik hjk))
      (signR_ne_zero (hR.2 i k l hik hil hkl)) (signR_ne_zero (hR.2 i l j hil hij hjl.symm))).mp
      (hPR i j k l hij hik hil hjk hjl hkl)
  · rintro ⟨hQ, hPQ⟩
    refine ⟨reflectConfig Q, ⟨reflectConfig_isConfig hQ, ?_⟩, reflectConfig_invol Q⟩
    rw [sameRadialSystem_iff_majority hP (reflectConfig_isConfig hQ)]
    rw [sameRadialSystem_iff_majority (reflectConfig_isConfig hP) hQ] at hPQ
    intro i j k l hij hik hil hjk hjl hkl
    rw [reflectConfig_chirotope hQ, reflectConfig_chirotope hQ, reflectConfig_chirotope hQ]
    have h := hPQ i j k l hij hik hil hjk hjl hkl
    rw [reflectConfig_chirotope hP, reflectConfig_chirotope hP, reflectConfig_chirotope hP] at h
    have hm := hneg_maj (chirotopeOf P i j k) (chirotopeOf P i k l) (chirotopeOf P i l j)
      (-chirotopeOf Q i j k) (-chirotopeOf Q i k l) (-chirotopeOf Q i l j)
      (signR_ne_zero (hP.2 i j k hij hik hjk)) (signR_ne_zero (hP.2 i k l hik hil hkl))
      (signR_ne_zero (hP.2 i l j hil hij hjl.symm))
      (by rcases signR_ne_zero (hQ.2 i j k hij hik hjk) with h' | h' <;> [right; left] <;> (change -signR _ = _; omega))
      (by rcases signR_ne_zero (hQ.2 i k l hik hil hkl) with h' | h' <;> [right; left] <;> (change -signR _ = _; omega))
      (by rcases signR_ne_zero (hQ.2 i l j hil hij hjl.symm) with h' | h' <;> [right; left] <;> (change -signR _ = _; omega))
    simp only [neg_neg] at hm
    exact hm.mpr h

theorem reflectClass_angleImage {N : ℕ} {E : Set (Fin N → Pt2)} (hE : ∀ P ∈ E, IsConfig P) :
    angleImage (reflectClass E) = angleImage E := by
  ext θ; constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨P, hP, (reflectConfig_angleVec (hE P hP)).symm⟩
  · rintro ⟨P, hP, rfl⟩; exact ⟨reflectConfig P, ⟨P, hP, rfl⟩, reflectConfig_angleVec (hE P hP)⟩

theorem slotVal_eq_of_lt {N : ℕ} (θ : AngleVec N) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j < k) :
    slotVal θ i j k = θ ⟨i, j, k, hjk, hij, hik⟩ := by
  unfold slotVal; split_ifs <;> first | rfl | contradiction

theorem slotVal_eq_of_gt {N : ℕ} (θ : AngleVec N) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k < j) :
    slotVal θ i j k = θ ⟨i, k, j, hkj, hik, hij⟩ := by
  unfold slotVal; split_ifs <;> first | rfl | (exfalso; omega) | contradiction

/-- Linear coordinate permutation `π_* : AngleVec N ≃ₗ[ℝ] AngleVec N`. -/
def permAngleVec {N : ℕ} (π : Equiv.Perm (Fin N)) : AngleVec N ≃ₗ[ℝ] AngleVec N where
  toFun θ s := slotVal θ (π.symm s.node) (π.symm s.p1) (π.symm s.p2)
  invFun θ s := slotVal θ (π s.node) (π s.p1) (π s.p2)
  map_add' θ₁ θ₂ := by funext s; exact slotVal_add θ₁ θ₂ _ _ _
  map_smul' c θ := by funext s; exact slotVal_smul c θ _ _ _
  left_inv θ := by
    funext s
    have h1 : π s.node ≠ π s.p1 := fun h => s.hnode_ne_p1 (π.injective h)
    have h2 : π s.node ≠ π s.p2 := fun h => s.hnode_ne_p2 (π.injective h)
    have h3 : π s.p1 ≠ π s.p2 := fun h => (ne_of_lt s.hp1_lt_p2) (π.injective h)
    rcases lt_trichotomy (π s.p1) (π s.p2) with hlt | heq | hgt
    · change slotVal (fun t => slotVal θ (π.symm t.node) (π.symm t.p1) (π.symm t.p2))
          (π s.node) (π s.p1) (π s.p2) = θ s
      rw [slotVal_eq_of_lt _ h1 h2 hlt]
      dsimp only
      simp only [Equiv.symm_apply_apply]
      exact slotVal_slot θ s
    · exact absurd heq h3
    · change slotVal (fun t => slotVal θ (π.symm t.node) (π.symm t.p1) (π.symm t.p2))
          (π s.node) (π s.p1) (π s.p2) = θ s
      rw [slotVal_eq_of_gt _ h1 h2 hgt]
      dsimp only
      simp only [Equiv.symm_apply_apply]
      rw [slotVal_symm, slotVal_slot]
  right_inv θ := by
    funext s
    have h1 : π.symm s.node ≠ π.symm s.p1 := fun h => s.hnode_ne_p1 (π.symm.injective h)
    have h2 : π.symm s.node ≠ π.symm s.p2 := fun h => s.hnode_ne_p2 (π.symm.injective h)
    have h3 : π.symm s.p1 ≠ π.symm s.p2 := fun h => (ne_of_lt s.hp1_lt_p2) (π.symm.injective h)
    rcases lt_trichotomy (π.symm s.p1) (π.symm s.p2) with hlt | heq | hgt
    · change slotVal (fun t => slotVal θ (π t.node) (π t.p1) (π t.p2))
          (π.symm s.node) (π.symm s.p1) (π.symm s.p2) = θ s
      rw [slotVal_eq_of_lt _ h1 h2 hlt]
      dsimp only
      simp only [Equiv.apply_symm_apply]
      exact slotVal_slot θ s
    · exact absurd heq h3
    · change slotVal (fun t => slotVal θ (π t.node) (π t.p1) (π t.p2))
          (π.symm s.node) (π.symm s.p1) (π.symm s.p2) = θ s
      rw [slotVal_eq_of_gt _ h1 h2 hgt]
      dsimp only
      simp only [Equiv.apply_symm_apply]
      rw [slotVal_symm, slotVal_slot]

theorem permAngleVec_symm_eq {N : ℕ} (π : Equiv.Perm (Fin N)) :
    permAngleVec π.symm = (permAngleVec π).symm := by
  ext θ s; rfl

theorem slotVal_permAngleVec {N : ℕ} (π : Equiv.Perm (Fin N)) (θ : AngleVec N)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    slotVal (permAngleVec π θ) i j k = slotVal θ (π.symm i) (π.symm j) (π.symm k) := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · rw [slotVal_eq_of_lt _ hij hik hlt]; rfl
  · exact absurd heq hjk
  · rw [slotVal_eq_of_gt _ hij hik hgt]
    change slotVal θ (π.symm i) (π.symm k) (π.symm j) = _
    exact slotVal_symm θ (π.symm i) (π.symm k) (π.symm j)

theorem relabelConfig_isConfig {N : ℕ} (π : Equiv.Perm (Fin N)) {P : Fin N → Pt2} (hP : IsConfig P) :
    IsConfig (relabelConfig π P) :=
  ⟨hP.1.comp π.symm.injective, fun i j k hij hik hjk =>
    hP.2 (π.symm i) (π.symm j) (π.symm k) (fun h => hij (π.symm.injective h))
      (fun h => hik (π.symm.injective h)) (fun h => hjk (π.symm.injective h))⟩

theorem relabelConfig_angleVec {N : ℕ} (π : Equiv.Perm (Fin N)) (P : Fin N → Pt2) :
    angleVec (relabelConfig π P) = permAngleVec π (angleVec P) := by
  funext s
  change angle2 (P (π.symm s.node)) (P (π.symm s.p1)) (P (π.symm s.p2)) =
    slotVal (angleVec P) (π.symm s.node) (π.symm s.p1) (π.symm s.p2)
  rw [slotVal_angleVec P (fun h => s.hnode_ne_p1 (π.symm.injective h))
    (fun h => s.hnode_ne_p2 (π.symm.injective h))
    (fun h => (ne_of_lt s.hp1_lt_p2) (π.symm.injective h))]

theorem relabelConfig_chirotope {N : ℕ} (π : Equiv.Perm (Fin N)) (P : Fin N → Pt2) (i j k : Fin N) :
    chirotopeOf (relabelConfig π P) i j k = chirotopeOf P (π.symm i) (π.symm j) (π.symm k) := rfl

theorem relabelClass_eq_equivClassOf {N : ℕ} (π : Equiv.Perm (Fin N)) {P : Fin N → Pt2}
    (_hP : IsConfig P) :
    relabelClass π (equivClassOf P) = equivClassOf (relabelConfig π P) := by
  ext Q; constructor
  · rintro ⟨R, ⟨hR, hPR⟩, rfl⟩
    refine ⟨relabelConfig_isConfig π hR, fun i j k l hij hik hil hjk hjl hkl => ?_⟩
    exact hPR (π.symm i) (π.symm j) (π.symm k) (π.symm l)
      (fun h => hij (π.symm.injective h)) (fun h => hik (π.symm.injective h))
      (fun h => hil (π.symm.injective h)) (fun h => hjk (π.symm.injective h))
      (fun h => hjl (π.symm.injective h)) (fun h => hkl (π.symm.injective h))
  · rintro ⟨hQ, hPQ⟩
    refine ⟨relabelConfig π.symm Q, ⟨relabelConfig_isConfig π.symm hQ,
      fun i j k l hij hik hil hjk hjl hkl => ?_⟩, ?_⟩
    · simpa [relabelConfig] using hPQ (π i) (π j) (π k) (π l)
        (fun h => hij (π.injective h)) (fun h => hik (π.injective h))
        (fun h => hil (π.injective h)) (fun h => hjk (π.injective h))
        (fun h => hjl (π.injective h)) (fun h => hkl (π.injective h))
    · funext b; simp [relabelConfig]

theorem permAngleVec_mem_SineSet_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (θ : AngleVec N) :
    permAngleVec π θ ∈ SineSet N ↔ θ ∈ SineSet N := by
  have h1 : ∀ (σ : Equiv.Perm (Fin N)) (φ : AngleVec N), φ ∈ SineSet N → permAngleVec σ φ ∈ SineSet N := by
    intro σ φ ⟨hcube, hsine⟩
    refine ⟨fun s => ?_, fun a b c d hab hac had hbc hbd hcd => ?_⟩
    · have h1 := fun h => s.hnode_ne_p1 (σ.symm.injective h)
      have h2 := fun h => s.hnode_ne_p2 (σ.symm.injective h)
      have h3 := fun h => (ne_of_lt s.hp1_lt_p2) (σ.symm.injective h)
      change 0 < slotVal φ (σ.symm s.node) (σ.symm s.p1) (σ.symm s.p2) ∧
        slotVal φ (σ.symm s.node) (σ.symm s.p1) (σ.symm s.p2) < Real.pi
      rcases lt_trichotomy (σ.symm s.p1) (σ.symm s.p2) with hlt | heq | hgt
      · rw [slotVal_eq_of_lt _ h1 h2 hlt]
        exact hcube ⟨σ.symm s.node, σ.symm s.p1, σ.symm s.p2, hlt, h1, h2⟩
      · exact absurd heq h3
      · rw [slotVal_eq_of_gt _ h1 h2 hgt]
        exact hcube ⟨σ.symm s.node, σ.symm s.p2, σ.symm s.p1, hgt, h2, h1⟩
    · unfold SatisfiesOrderedSine
      rw [slotVal_permAngleVec σ φ hab.symm hbc hac,
          slotVal_permAngleVec σ φ hac.symm hcd had,
          slotVal_permAngleVec σ φ had.symm hbd.symm hab,
          slotVal_permAngleVec σ φ hab.symm hbd had,
          slotVal_permAngleVec σ φ hac.symm hbc.symm hab,
          slotVal_permAngleVec σ φ had.symm hcd.symm hac]
      exact hsine (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)
        (fun h => hab (σ.symm.injective h)) (fun h => hac (σ.symm.injective h))
        (fun h => had (σ.symm.injective h)) (fun h => hbc (σ.symm.injective h))
        (fun h => hbd (σ.symm.injective h)) (fun h => hcd (σ.symm.injective h))
  refine ⟨fun h => ?_, h1 π θ⟩
  have h2 := h1 π.symm (permAngleVec π θ) h
  rwa [permAngleVec_symm_eq, LinearEquiv.symm_apply_apply] at h2

theorem relabelClass_conj1_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (E : Set (Fin N → Pt2)) :
    ClassConj1 (relabelClass π E) ↔ ClassConj1 E := by
  have himg : angleImage (relabelClass π E) = (permAngleVec π) '' angleImage E := by
    ext θ; constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨angleVec P, ⟨P, hP, rfl⟩, (relabelConfig_angleVec π P).symm⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨relabelConfig π P, ⟨P, hP, rfl⟩, relabelConfig_angleVec π P⟩
  have haff : (classAffineHull (relabelClass π E) : Set (AngleVec N)) =
      (permAngleVec π) '' (classAffineHull E : Set (AngleVec N)) := by
    unfold classAffineHull; rw [himg]
    exact congrArg SetLike.coe (AffineSubspace.map_span (permAngleVec π).toAffineMap (angleImage E)).symm
  constructor
  · intro h θ hθ hS
    have hθ' : permAngleVec π θ ∈ (classAffineHull (relabelClass π E) : Set (AngleVec N)) := by
      rw [haff]; exact ⟨θ, hθ, rfl⟩
    rcases h _ hθ' ((permAngleVec_mem_SineSet_iff π θ).mpr hS) with ⟨Q, hQ, hQa⟩
    refine ⟨relabelConfig π.symm Q, relabelConfig_isConfig π.symm hQ, ?_⟩
    rw [relabelConfig_angleVec, hQa, permAngleVec_symm_eq]
    exact (permAngleVec π).symm_apply_apply θ
  · intro h θ hθ hS
    rw [haff] at hθ; rcases hθ with ⟨φ, hφ, rfl⟩
    rcases h φ hφ ((permAngleVec_mem_SineSet_iff π φ).mp hS) with ⟨Q, hQ, hQa⟩
    exact ⟨relabelConfig π Q, relabelConfig_isConfig π hQ, by rw [relabelConfig_angleVec, hQa]⟩

theorem relabelClass_conj2_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (E : Set (Fin N → Pt2)) :
    ClassConj2 (relabelClass π E) ↔ ClassConj2 E := by
  have himg : angleImage (relabelClass π E) = (permAngleVec π) '' angleImage E := by
    ext θ; constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨angleVec P, ⟨P, hP, rfl⟩, (relabelConfig_angleVec π P).symm⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨relabelConfig π P, ⟨P, hP, rfl⟩, relabelConfig_angleVec π P⟩
  have haff : (classAffineHull (relabelClass π E) : Set (AngleVec N)) =
      (permAngleVec π) '' (classAffineHull E : Set (AngleVec N)) := by
    unfold classAffineHull; rw [himg]
    exact congrArg SetLike.coe (AffineSubspace.map_span (permAngleVec π).toAffineMap (angleImage E)).symm
  unfold ClassConj2; rw [haff, himg]
  have hinter : ((permAngleVec π) '' (classAffineHull E : Set (AngleVec N))) ∩ SineSet N =
      (permAngleVec π) '' ((classAffineHull E : Set (AngleVec N)) ∩ SineSet N) := by
    ext θ; constructor
    · rintro ⟨⟨φ, hφ, rfl⟩, hS⟩; exact ⟨φ, ⟨hφ, (permAngleVec_mem_SineSet_iff π φ).mp hS⟩, rfl⟩
    · rintro ⟨φ, ⟨hφ, hS⟩, rfl⟩; exact ⟨⟨φ, hφ, rfl⟩, (permAngleVec_mem_SineSet_iff π φ).mpr hS⟩
  rw [hinter]
  exact Set.image_eq_image (permAngleVec π).injective

theorem reflectClass_conj1_iff {N : ℕ} {E : Set (Fin N → Pt2)} (hE : ∀ P ∈ E, IsConfig P) :
    ClassConj1 (reflectClass E) ↔ ClassConj1 E := by
  unfold ClassConj1 classAffineHull; rw [reflectClass_angleImage hE]

theorem reflectClass_conj2_iff {N : ℕ} {E : Set (Fin N → Pt2)} (hE : ∀ P ∈ E, IsConfig P) :
    ClassConj2 (reflectClass E) ↔ ClassConj2 E := by
  unfold ClassConj2 classAffineHull; rw [reflectClass_angleImage hE]

/-- Restriction of radial-system equivalence to any injective subset of labels. -/
theorem sameRadialSystem_comp {N k : ℕ} {P Q : Fin N → Pt2}
    (hrad : SameRadialSystem P Q) {emb : Fin k → Fin N} (hemb : Function.Injective emb) :
    SameRadialSystem (P ∘ emb) (Q ∘ emb) :=
  fun i j l m hij hil him hjl hjm hlm =>
    hrad (emb i) (emb j) (emb l) (emb m)
      (fun h => hij (hemb h)) (fun h => hil (hemb h)) (fun h => him (hemb h))
      (fun h => hjl (hemb h)) (fun h => hjm (hemb h)) (fun h => hlm (hemb h))

theorem isConfig_comp {N k : ℕ} {P : Fin N → Pt2} (hP : IsConfig P)
    {emb : Fin k → Fin N} (hemb : Function.Injective emb) :
    IsConfig (P ∘ emb) :=
  ⟨hP.1.comp hemb, fun i j l hij hil hjl =>
    hP.2 (emb i) (emb j) (emb l) (fun h => hij (hemb h)) (fun h => hil (hemb h)) (fun h => hjl (hemb h))⟩

end PlanarAngleClass
