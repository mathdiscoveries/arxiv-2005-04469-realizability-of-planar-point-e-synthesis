/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.Basic
public import PlanarAngleClass.GeneralTheory
public import PlanarAngleClass.EdgeRotations
public import PlanarAngleClass.HullAndInsertion
public import PlanarAngleClass.CertHelpers

/-!
# Exact Classification at `N = 4` (Theorem 8)

Pure-kernel enumeration of all `14` realizable chirotopes and `8` radial equivalency
classes at `N = 4` (`6` convex single-chirotope classes + `2` triangular four-chirotope
classes `C⁺, C⁻`), exact `8`-dimensional affine hull `Λ(C^±) = T₄` certified by an
`8 × 8` integer inverse minor (`D = 2`), exact `π/3` angles of the regular tetrahedron
`regTet`, and the `V₄` centroid average realizing all-`π/3` in `Λ(C^±)`.
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. Finite Chirotope Keys and Pure-Kernel Combinatorics at `N = 4` -/

/-- Compact chirotope key at `N = 4`: signs on `(0,1,2), (0,1,3), (0,2,3), (1,2,3)`. -/
abbrev Key4 := Fin 4 → Bool

instance instDecidableEqFin4Bool : DecidableEq (Fin 4 → Bool) := fun f g =>
  if h : f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 then
    isTrue (by funext i; fin_cases i; exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2)
  else
    isFalse (fun heq => h ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2, congrFun heq 3⟩)

def boolToSign (b : Bool) : ℤ := if b then 1 else -1

/-- Alternating sign function `Fin 4 → Fin 4 → Fin 4 → ℤ` decoded from a `Key4`. -/
def chiOfKey4 (k : Key4) (i j l : Fin 4) : ℤ :=
  if i = j ∨ i = l ∨ j = l then 0
  else
    let sgn : ℤ :=
      (if i < j then 1 else -1) * (if i < l then 1 else -1) * (if j < l then 1 else -1)
    let b : Bool :=
      if i ≠ 3 ∧ j ≠ 3 ∧ l ≠ 3 then k 0
      else if i ≠ 2 ∧ j ≠ 2 ∧ l ≠ 2 then k 1
      else if i ≠ 1 ∧ j ≠ 1 ∧ l ≠ 1 then k 2
      else k 3
    sgn * boolToSign b

/-- Plücker `(P4)` sign condition on `Key4`: the four signs `(s123, -s023, s013, -s012)`
cannot all be equal. -/
def validP4_4 (k : Key4) : Bool :=
  !((k 3 == !k 2) && (k 3 == k 1) && (k 3 == !k 0))

/-- Majority-rule radial signature at the 4 vertices for a `Key4`. -/
def radKey4 (k : Key4) : Fin 4 → Bool :=
  ![0 < chiOfKey4 k 0 1 2 + chiOfKey4 k 0 2 3 + chiOfKey4 k 0 3 1,
    0 < chiOfKey4 k 1 0 2 + chiOfKey4 k 1 2 3 + chiOfKey4 k 1 3 0,
    0 < chiOfKey4 k 2 0 1 + chiOfKey4 k 2 1 3 + chiOfKey4 k 2 3 0,
    0 < chiOfKey4 k 3 0 1 + chiOfKey4 k 3 1 2 + chiOfKey4 k 3 2 0]

/-- Combinatorial hull-vertex test from `Key4` (matches Lemma 2''). -/
def isHullKey4 (k : Key4) (i : Fin 4) : Bool :=
  match i with
  | 0 => !(chiOfKey4 k 1 2 0 == chiOfKey4 k 2 3 0 && chiOfKey4 k 2 3 0 == chiOfKey4 k 3 1 0)
  | 1 => !(chiOfKey4 k 0 2 1 == chiOfKey4 k 2 3 1 && chiOfKey4 k 2 3 1 == chiOfKey4 k 3 0 1)
  | 2 => !(chiOfKey4 k 0 1 2 == chiOfKey4 k 1 3 2 && chiOfKey4 k 1 3 2 == chiOfKey4 k 3 0 2)
  | 3 => !(chiOfKey4 k 0 1 3 == chiOfKey4 k 1 2 3 && chiOfKey4 k 1 2 3 == chiOfKey4 k 2 0 3)

def hullSizeKey4 (k : Key4) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => isHullKey4 k i = true)).card

def relabelKey4 (π : Equiv.Perm (Fin 4)) (k : Key4) : Key4 :=
  ![decide (0 < chiOfKey4 k (π.symm 0) (π.symm 1) (π.symm 2)),
    decide (0 < chiOfKey4 k (π.symm 0) (π.symm 1) (π.symm 3)),
    decide (0 < chiOfKey4 k (π.symm 0) (π.symm 2) (π.symm 3)),
    decide (0 < chiOfKey4 k (π.symm 1) (π.symm 2) (π.symm 3))]

def negKey4 (k : Key4) : Key4 := fun i => !k i

def k_conv4 : Key4 := ![true, true, true, true]
def k_tri4 : Key4 := ![false, true, false, false]

/-- Integer convex-square witness at `N = 4`. -/
def P4_conv : Fin 4 → Pt2 := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- Integer triangular witness at `N = 4` (same chirotope as `P4_plus`). -/
def P4_tri : Fin 4 → Pt2 := ![(0, 0), (0, 2), (2, -1), (-2, -1)]

/-- Extract `Key4` from a planar configuration. -/
noncomputable def key4Of (P : Fin 4 → Pt2) : Key4 :=
  ![decide (chirotopeOf P 0 1 2 = 1),
    decide (chirotopeOf P 0 1 3 = 1),
    decide (chirotopeOf P 0 2 3 = 1),
    decide (chirotopeOf P 1 2 3 = 1)]

theorem chiOfKey4_injective : Function.Injective chiOfKey4 := by
  intro k1 k2 h
  have hbool : ∀ b1 b2 : Bool, boolToSign b1 = boolToSign b2 → b1 = b2 := by decide
  funext idx
  fin_cases idx
  · exact hbool _ _ (by simpa [chiOfKey4] using congrFun (congrFun (congrFun h 0) 1) 2)
  · exact hbool _ _ (by simpa [chiOfKey4] using congrFun (congrFun (congrFun h 0) 1) 3)
  · exact hbool _ _ (by simpa [chiOfKey4] using congrFun (congrFun (congrFun h 0) 2) 3)
  · exact hbool _ _ (by simpa [chiOfKey4] using congrFun (congrFun (congrFun h 1) 2) 3)

theorem chiOfKey4_isAltSign (k : Key4) : IsAltSign (chiOfKey4 k) := by
  refine ⟨?_, ?_, ?_⟩ <;> revert k <;> decide

theorem chiOfKey4_key4Of {P : Fin 4 → Pt2} (hP : IsConfig P) :
    chiOfKey4 (key4Of P) = chirotopeOf P := by
  have h012 : chiOfKey4 (key4Of P) 0 1 2 = chirotopeOf P 0 1 2 := by
    rcases signR_ne_zero (hP.2 0 1 2 (by decide) (by decide) (by decide)) with h | h <;>
      simp [chiOfKey4, key4Of, boolToSign, chirotopeOf, h]
  have h013 : chiOfKey4 (key4Of P) 0 1 3 = chirotopeOf P 0 1 3 := by
    rcases signR_ne_zero (hP.2 0 1 3 (by decide) (by decide) (by decide)) with h | h <;>
      simp [chiOfKey4, key4Of, boolToSign, chirotopeOf, h]
  have h023 : chiOfKey4 (key4Of P) 0 2 3 = chirotopeOf P 0 2 3 := by
    rcases signR_ne_zero (hP.2 0 2 3 (by decide) (by decide) (by decide)) with h | h <;>
      simp [chiOfKey4, key4Of, boolToSign, chirotopeOf, h]
  have h123 : chiOfKey4 (key4Of P) 1 2 3 = chirotopeOf P 1 2 3 := by
    rcases signR_ne_zero (hP.2 1 2 3 (by decide) (by decide) (by decide)) with h | h <;>
      simp [chiOfKey4, key4Of, boolToSign, chirotopeOf, h]
  have hsort : ∀ a b c : Fin 4, a < b → b < c →
      chiOfKey4 (key4Of P) a b c = chirotopeOf P a b c := by
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | (exfalso; revert hab hbc; decide) | exact h012 | exact h013 | exact h023 | exact h123
  have halt := chiOfKey4_isAltSign (key4Of P)
  have hPalt := chirotopeOf_isAltSign hP
  funext i j l
  by_cases hij : i = j
  · subst hij; rw [halt.eq_zero_of_eq12, hPalt.eq_zero_of_eq12]
  by_cases hil : i = l
  · subst hil; rw [halt.eq_zero_of_eq13, hPalt.eq_zero_of_eq13]
  by_cases hjl : j = l
  · subst hjl; rw [halt.eq_zero_of_eq23, hPalt.eq_zero_of_eq23]
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjl with h2 | h2
    · exact hsort i j l h1 h2
    · rcases lt_or_gt_of_ne hil with h3 | h3
      · have := halt.2.2 i l j; have := hPalt.2.2 i l j; have := hsort i l j h3 h2; omega
      · have := halt.2.1 l i j; have := halt.2.2 i l j
        have := hPalt.2.1 l i j; have := hPalt.2.2 i l j
        have := hsort l i j h3 h1; omega
  · rcases lt_or_gt_of_ne hil with h3 | h3
    · have := halt.2.1 j i l; have := hPalt.2.1 j i l; have := hsort j i l h1 h3; omega
    · rcases lt_or_gt_of_ne hjl with h2 | h2
      · have := halt.2.2 j l i; have := halt.2.1 j i l
        have := hPalt.2.2 j l i; have := hPalt.2.1 j i l
        have := hsort j l i h2 h3; omega
      · have := halt.2.1 l j i; have := halt.2.2 j l i; have := halt.2.1 j i l
        have := hPalt.2.1 l j i; have := hPalt.2.2 j l i; have := hPalt.2.1 j i l
        have := hsort l j i h2 h1; omega

theorem validP4_4_key4Of {P : Fin 4 → Pt2} (hP : IsConfig P) :
    validP4_4 (key4Of P) = true := by
  have hp4 := hP.chirotope_P4 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hs0 := signR_ne_zero (hP.2 0 1 2 (by decide) (by decide) (by decide))
  have hs1 := signR_ne_zero (hP.2 0 1 3 (by decide) (by decide) (by decide))
  have hs2 := signR_ne_zero (hP.2 0 2 3 (by decide) (by decide) (by decide))
  have hs3 := signR_ne_zero (hP.2 1 2 3 (by decide) (by decide) (by decide))
  unfold validP4_4 key4Of
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;>
  rcases hs2 with h2 | h2 <;> rcases hs3 with h3 | h3
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, chirotopeOf] at hp4 ⊢
    first | (exfalso; apply hp4; omega) | simp [h0, h1, h2, h3]

theorem key4Of_relabel {P : Fin 4 → Pt2} (hP : IsConfig P) (π : Equiv.Perm (Fin 4)) :
    key4Of (relabelConfig π P) = relabelKey4 π (key4Of P) := by
  apply chiOfKey4_injective
  rw [chiOfKey4_key4Of (relabelConfig_isConfig π hP)]
  funext i j l
  have hc := chiOfKey4_key4Of hP
  have hrel : ∀ a b c : Fin 4, chiOfKey4 (relabelKey4 π (key4Of P)) a b c =
      chiOfKey4 (key4Of P) (π.symm a) (π.symm b) (π.symm c) := by
    have : ∀ (k : Key4) (σ : Equiv.Perm (Fin 4)) (a b c : Fin 4),
        chiOfKey4 (relabelKey4 σ k) a b c = chiOfKey4 k (σ.symm a) (σ.symm b) (σ.symm c) := by
      decide
    exact this (key4Of P) π
  rw [hrel i j l, hc]
  rfl

theorem key4Of_reflect {P : Fin 4 → Pt2} (hP : IsConfig P) :
    key4Of (reflectConfig P) = negKey4 (key4Of P) := by
  have hc := reflectConfig_chirotope hP
  have hneg : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      decide (chirotopeOf (reflectConfig P) a b c = 1) = !decide (chirotopeOf P a b c = 1) := by
    intro a b c hab hac hbc
    rw [hc a b c]
    rcases signR_ne_zero (hP.2 a b c hab hac hbc) with h | h <;> simp [chirotopeOf, h]
  funext idx
  fin_cases idx
  · exact hneg 0 1 2 (by decide) (by decide) (by decide)
  · exact hneg 0 1 3 (by decide) (by decide) (by decide)
  · exact hneg 0 2 3 (by decide) (by decide) (by decide)
  · exact hneg 1 2 3 (by decide) (by decide) (by decide)

theorem sameRadialSystem_iff_radKey4 {P Q : Fin 4 → Pt2} (hP : IsConfig P) (hQ : IsConfig Q) :
    SameRadialSystem P Q ↔ radKey4 (key4Of P) = radKey4 (key4Of Q) := by
  rw [sameRadialSystem_iff_majority hP hQ]
  have hcp := chiOfKey4_key4Of hP
  have hcq := chiOfKey4_key4Of hQ
  constructor
  · intro h
    funext idx
    fin_cases idx
    · change decide (0 < chiOfKey4 (key4Of P) 0 1 2 + chiOfKey4 (key4Of P) 0 2 3 + chiOfKey4 (key4Of P) 0 3 1) =
             decide (0 < chiOfKey4 (key4Of Q) 0 1 2 + chiOfKey4 (key4Of Q) 0 2 3 + chiOfKey4 (key4Of Q) 0 3 1)
      rw [hcp, hcq, decide_eq_decide]
      exact h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · change decide (0 < chiOfKey4 (key4Of P) 1 0 2 + chiOfKey4 (key4Of P) 1 2 3 + chiOfKey4 (key4Of P) 1 3 0) =
             decide (0 < chiOfKey4 (key4Of Q) 1 0 2 + chiOfKey4 (key4Of Q) 1 2 3 + chiOfKey4 (key4Of Q) 1 3 0)
      rw [hcp, hcq, decide_eq_decide]
      exact h 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · change decide (0 < chiOfKey4 (key4Of P) 2 0 1 + chiOfKey4 (key4Of P) 2 1 3 + chiOfKey4 (key4Of P) 2 3 0) =
             decide (0 < chiOfKey4 (key4Of Q) 2 0 1 + chiOfKey4 (key4Of Q) 2 1 3 + chiOfKey4 (key4Of Q) 2 3 0)
      rw [hcp, hcq, decide_eq_decide]
      exact h 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · change decide (0 < chiOfKey4 (key4Of P) 3 0 1 + chiOfKey4 (key4Of P) 3 1 2 + chiOfKey4 (key4Of P) 3 2 0) =
             decide (0 < chiOfKey4 (key4Of Q) 3 0 1 + chiOfKey4 (key4Of Q) 3 1 2 + chiOfKey4 (key4Of Q) 3 2 0)
      rw [hcp, hcq, decide_eq_decide]
      exact h 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro h i j k l hij hik hil hjk hjl hkl
    have hsingle : ∀ (k : Key4) (a b c d : Fin 4),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (0 < chiOfKey4 k a b c + chiOfKey4 k a c d + chiOfKey4 k a d b ↔
          if (b < c ∧ c < d) ∨ (c < d ∧ d < b) ∨ (d < b ∧ b < c)
          then radKey4 k a = true else radKey4 k a = false) := by
      decide
    rw [← hcp, ← hcq, hsingle (key4Of P) i j k l hij hik hil hjk hjl hkl,
      hsingle (key4Of Q) i j k l hij hik hil hjk hjl hkl, h]

theorem isHullVertex_iff_isHullKey4 {P : Fin 4 → Pt2} (hP : IsConfig P) (i : Fin 4) :
    IsHullVertex P i ↔ isHullKey4 (key4Of P) i = true := by
  have hcp := chiOfKey4_key4Of hP
  have hcomb : ∀ (k : Key4) (i : Fin 4),
      isHullKey4 k i = false ↔
        ∃ a b d : Fin 4, a ≠ i ∧ b ≠ i ∧ d ≠ i ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
          chiOfKey4 k a b i = chiOfKey4 k b d i ∧ chiOfKey4 k b d i = chiOfKey4 k d a i := by
    decide
  have hn := not_isHullVertex_iff hP i
  rw [← hcp] at hn
  rw [← Bool.not_eq_false, hcomb (key4Of P) i, ← hn, not_not]

theorem hullSize_eq_hullSizeKey4 {P : Fin 4 → Pt2} (hP : IsConfig P) :
    hullSize P = hullSizeKey4 (key4Of P) := by
  unfold hullSize hullSizeKey4
  congr 1
  ext i
  simp [isHullVertex_iff_isHullKey4 hP]

/-! ### 2. Seed Verification and Pure-Kernel Enumeration of All 14 Chirotopes & 8 Classes -/

theorem isConfig_P4_conv : IsConfig P4_conv := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [P4_conv] at hij ⊢
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | (unfold orientDet P4_conv; norm_num)

theorem key4Of_P4_conv : key4Of P4_conv = k_conv4 := by
  funext idx
  fin_cases idx <;> simp [key4Of, k_conv4, chirotopeOf, orientDet, signR, P4_conv]

theorem isConfig_P4_tri : IsConfig P4_tri := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [P4_tri] at hij ⊢ <;> norm_num at hij
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | (unfold orientDet P4_tri; norm_num)

theorem key4Of_P4_tri : key4Of P4_tri = k_tri4 := by
  funext idx
  fin_cases idx <;> simp [key4Of, k_tri4, chirotopeOf, orientDet, signR, P4_tri] <;> norm_num

private theorem P4_plus_mk (n : ℕ) (hn : n < 4) :
    P4_plus ⟨n, hn⟩ =
      match n with
      | 0 => (0, 0)
      | 1 => (0, 1)
      | 2 => (Real.sqrt 3 / 2, -(1 / 2))
      | _ => (-(Real.sqrt 3 / 2), -(1 / 2)) := by
  rcases n with _ | _ | _ | _ | n <;> first | rfl | omega

theorem isConfig_P4_plus : IsConfig P4_plus := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [P4_plus_mk, Prod.mk.injEq] at hij ⊢
    all_goals first | rfl | linarith
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | (
        unfold orientDet
        simp only [P4_plus_mk]
        intro h; linarith)

theorem key4Of_P4_plus : key4Of P4_plus = k_tri4 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  funext idx
  fin_cases idx
  · change decide (signR (orientDet (P4_plus 0) (P4_plus 1) (P4_plus 2)) = 1) = false
    have hd : orientDet (P4_plus 0) (P4_plus 1) (P4_plus 2) = -(Real.sqrt 3 / 2) := by
      unfold orientDet P4_plus; norm_num
    rw [hd, signR_eq_neg_one_iff.mpr (by linarith)]; decide
  · change decide (signR (orientDet (P4_plus 0) (P4_plus 1) (P4_plus 3)) = 1) = true
    have hd : orientDet (P4_plus 0) (P4_plus 1) (P4_plus 3) = Real.sqrt 3 / 2 := by
      unfold orientDet P4_plus; norm_num
    rw [hd, signR_eq_one_iff.mpr (by linarith)]; decide
  · change decide (signR (orientDet (P4_plus 0) (P4_plus 2) (P4_plus 3)) = 1) = false
    have hd : orientDet (P4_plus 0) (P4_plus 2) (P4_plus 3) = -(Real.sqrt 3 / 2) := by
      unfold orientDet P4_plus; norm_num; ring
    rw [hd, signR_eq_neg_one_iff.mpr (by linarith)]; decide
  · change decide (signR (orientDet (P4_plus 1) (P4_plus 2) (P4_plus 3)) = 1) = false
    have hd : orientDet (P4_plus 1) (P4_plus 2) (P4_plus 3) = -(3 * Real.sqrt 3 / 2) := by
      unfold orientDet P4_plus; norm_num; ring
    rw [hd, signR_eq_neg_one_iff.mpr (by linarith)]; decide

/-- Every `Key4` satisfying `(P4)` is reachable from `k_conv4` or `k_tri4` under `S₄ × ℤ₂`. -/
theorem validP4_4_reachable :
    ∀ k : Key4, validP4_4 k = true →
      ∃ (π : Equiv.Perm (Fin 4)) (refl : Bool),
        (if refl then negKey4 (relabelKey4 π k_conv4) else relabelKey4 π k_conv4) = k ∨
        (if refl then negKey4 (relabelKey4 π k_tri4) else relabelKey4 π k_tri4) = k := by
  decide

/-- Every `Key4` satisfying `(P4)` is realized by a planar configuration. -/
theorem exists_config_of_validP4_4 {k : Key4} (hk : validP4_4 k = true) :
    ∃ P : Fin 4 → Pt2, IsConfig P ∧ key4Of P = k := by
  rcases validP4_4_reachable k hk with ⟨π, refl, h | h⟩
  · cases refl
    · refine ⟨relabelConfig π P4_conv, relabelConfig_isConfig π isConfig_P4_conv, ?_⟩
      rw [key4Of_relabel isConfig_P4_conv, key4Of_P4_conv]; exact h
    · refine ⟨reflectConfig (relabelConfig π P4_conv),
        reflectConfig_isConfig (relabelConfig_isConfig π isConfig_P4_conv), ?_⟩
      rw [key4Of_reflect (relabelConfig_isConfig π isConfig_P4_conv),
        key4Of_relabel isConfig_P4_conv, key4Of_P4_conv]
      exact h
  · cases refl
    · refine ⟨relabelConfig π P4_tri, relabelConfig_isConfig π isConfig_P4_tri, ?_⟩
      rw [key4Of_relabel isConfig_P4_tri, key4Of_P4_tri]; exact h
    · refine ⟨reflectConfig (relabelConfig π P4_tri),
        reflectConfig_isConfig (relabelConfig_isConfig π isConfig_P4_tri), ?_⟩
      rw [key4Of_reflect (relabelConfig_isConfig π isConfig_P4_tri),
        key4Of_relabel isConfig_P4_tri, key4Of_P4_tri]
      exact h

theorem validP4_4_card : (Finset.univ.filter (fun k : Key4 => validP4_4 k = true)).card = 14 := by
  decide

theorem realizableChirotopes_4_ncard : (RealizableChirotopes 4).ncard = 14 := by
  have heq : RealizableChirotopes 4 =
      chiOfKey4 '' ((Finset.univ.filter (fun k : Key4 => validP4_4 k = true) : Finset Key4) : Set Key4) := by
    ext χ; constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨key4Of P, by simp [validP4_4_key4Of hP], chiOfKey4_key4Of hP⟩
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      rcases exists_config_of_validP4_4 hk.2 with ⟨P, hP, rfl⟩
      exact ⟨P, hP, (chiOfKey4_key4Of hP).symm⟩
  rw [heq, Set.ncard_image_of_injective _ chiOfKey4_injective, Set.ncard_coe_finset, validP4_4_card]

theorem validRad4_card :
    ((Finset.univ.filter (fun k : Key4 => validP4_4 k = true)).image radKey4).card = 8 := by
  decide

theorem equivClasses_4_ncard : (EquivClasses 4).ncard = 8 := by
  classical
  let S : Finset (Fin 4 → Bool) :=
    (Finset.univ.filter (fun k : Key4 => validP4_4 k = true)).image radKey4
  have hbij : ∃ f : (Set (Fin 4 → Pt2)) → (Fin 4 → Bool),
      Set.BijOn f (EquivClasses 4) (S : Set (Fin 4 → Bool)) := by
    -- Choose a representative config for each E ∈ EquivClasses 4 via Classical.choose
    refine ⟨fun E => if h : ∃ P : Fin 4 → Pt2, IsConfig P ∧ E = equivClassOf P
        then radKey4 (key4Of (Classical.choose h)) else fun _ => false, ?_, ?_, ?_⟩
    · intro E hE
      have hE' : ∃ P : Fin 4 → Pt2, IsConfig P ∧ E = equivClassOf P := hE
      dsimp only
      rw [dif_pos hE']
      have hP := (Classical.choose_spec hE').1
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨key4Of (Classical.choose hE'), by simp [validP4_4_key4Of hP], rfl⟩
    · intro E1 hE1 E2 hE2 heq
      have hE1' : ∃ P : Fin 4 → Pt2, IsConfig P ∧ E1 = equivClassOf P := hE1
      have hE2' : ∃ P : Fin 4 → Pt2, IsConfig P ∧ E2 = equivClassOf P := hE2
      dsimp only at heq
      rw [dif_pos hE1', dif_pos hE2'] at heq
      have h1 := Classical.choose_spec hE1'
      have h2 := Classical.choose_spec hE2'
      rw [h1.2, h2.2, equivClassOf_eq_iff h1.1 h2.1, sameRadialSystem_iff_radKey4 h1.1 h2.1]
      exact heq
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_image] at hr
      rcases hr with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk
      rcases exists_config_of_validP4_4 hk.2 with ⟨P, hP, rfl⟩
      have hmem : equivClassOf P ∈ EquivClasses 4 := ⟨P, hP, rfl⟩
      have hmem' : ∃ Q : Fin 4 → Pt2, IsConfig Q ∧ equivClassOf P = equivClassOf Q := hmem
      refine ⟨equivClassOf P, hmem, ?_⟩
      dsimp only
      rw [dif_pos hmem']
      have hs := Classical.choose_spec hmem'
      have hrad := (equivClassOf_eq_iff hs.1 hP).mp hs.2.symm
      exact (sameRadialSystem_iff_radKey4 hs.1 hP).mp hrad
  rcases hbij with ⟨f, hbij⟩
  rw [Set.ncard_congr (fun E _ => f E) (fun E hE => hbij.mapsTo hE)
    (fun E1 E2 h1 h2 heq => hbij.injOn h1 h2 heq)
    (fun r hr => by rcases hbij.surjOn hr with ⟨E, hE, rfl⟩; exact ⟨E, hE, rfl⟩)]
  rw [Set.ncard_coe_finset, validRad4_card]

/-! ### 3. Exact Angles of `regTet` and `P4_plus` + `V₄` Centroid Average -/

private theorem arccos_half : Real.arccos (1 / 2) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

theorem isSpatialWitness_regTet : IsSpatialWitness regTet := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [regTet] at hij ⊢ <;> norm_num at hij
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | (dsimp only [regTet]; norm_num)
  · rintro ⟨a, b, c, d, hne, h⟩
    have heq0 := h 0; have heq1 := h 1; have heq2 := h 2; have heq3 := h 3
    simp only [regTet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at heq0 heq1 heq2 heq3
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    rcases hne with hne | hne | hne <;> contradiction

theorem dist3_regTet {i j : Fin 4} (hij : i ≠ j) :
    dist3 (regTet i) (regTet j) = Real.sqrt 8 := by
  fin_cases i <;> fin_cases j <;>
    first | contradiction | (unfold dist3 regTet; norm_num)

theorem angleVec3_regTet : angleVec3 regTet = fun _ : Slot 4 => Real.pi / 3 := by
  funext s
  unfold angleVec3 angle3 lawOfCosinesAngle
  rw [dist3_regTet s.hnode_ne_p1, dist3_regTet s.hnode_ne_p2,
    dist3_regTet (ne_of_lt s.hp1_lt_p2)]
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h8p : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hval : (Real.sqrt 8 ^ 2 + Real.sqrt 8 ^ 2 - Real.sqrt 8 ^ 2) /
      (2 * Real.sqrt 8 * Real.sqrt 8) = 1 / 2 := by
    rw [h8, mul_assoc, h8p]; norm_num
  rw [hval, arccos_half]

/-- Exact pairwise distances in `P4_plus`: center-to-outer = `1`, outer-to-outer = `√3`. -/
theorem dist2_P4_plus_center {j : Fin 4} (hj : j ≠ 0) :
    dist2 (P4_plus 0) (P4_plus j) = 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : P4_plus 0 = (0, 0) := rfl
  fin_cases j
  · exact absurd rfl hj
  · unfold dist2; simp only [h0, P4_plus_mk]; norm_num
  · unfold dist2; simp only [h0, P4_plus_mk]
    have : (Real.sqrt 3 / 2 - 0) ^ 2 + (-(1 / 2) - 0) ^ 2 = 1 := by nlinarith
    rw [this, Real.sqrt_one]
  · unfold dist2; simp only [h0, P4_plus_mk]
    have : (-(Real.sqrt 3 / 2) - 0) ^ 2 + (-(1 / 2) - 0) ^ 2 = 1 := by nlinarith
    rw [this, Real.sqrt_one]

theorem dist2_P4_plus_outer {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    dist2 (P4_plus i) (P4_plus j) = Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    unfold dist2; simp only [P4_plus_mk]; congr 1; nlinarith

theorem angle2_P4_plus_center {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    angle2 (P4_plus 0) (P4_plus j) (P4_plus k) = 2 * Real.pi / 3 := by
  unfold angle2 lawOfCosinesAngle
  rw [dist2_P4_plus_center hj, dist2_P4_plus_center hk, dist2_P4_plus_outer hj hk hjk]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (1 ^ 2 + 1 ^ 2 - Real.sqrt 3 ^ 2) / (2 * 1 * 1) = -(1 / 2) := by linarith
  rw [hval, Real.arccos_neg, arccos_half]; ring

theorem angle2_P4_plus_outer_outer {i j k : Fin 4}
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    angle2 (P4_plus i) (P4_plus j) (P4_plus k) = Real.pi / 3 := by
  unfold angle2 lawOfCosinesAngle
  rw [dist2_P4_plus_outer hi hj hij, dist2_P4_plus_outer hi hk hik, dist2_P4_plus_outer hj hk hjk]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hval : (Real.sqrt 3 ^ 2 + Real.sqrt 3 ^ 2 - Real.sqrt 3 ^ 2) /
      (2 * Real.sqrt 3 * Real.sqrt 3) = 1 / 2 := by
    rw [hs3, mul_assoc, hs3p]; norm_num
  rw [hval, arccos_half]

theorem angle2_P4_plus_outer_center {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    angle2 (P4_plus i) (P4_plus 0) (P4_plus j) = Real.pi / 6 := by
  unfold angle2 lawOfCosinesAngle
  rw [dist2_symm (P4_plus i) (P4_plus 0), dist2_P4_plus_center hi,
    dist2_P4_plus_outer hi hj hij, dist2_P4_plus_center hj]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hval : (1 ^ 2 + Real.sqrt 3 ^ 2 - 1 ^ 2) / (2 * 1 * Real.sqrt 3) = Real.sqrt 3 / 2 := by
    field_simp [hs3_ne]; linarith
  rw [hval]
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  rw [← hcos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- The 4 Klein four-group permutations in `S₄`. -/
def v4Perm (idx : Fin 4) : Equiv.Perm (Fin 4) :=
  match idx with
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 1 2

theorem v4Perm_rad_eq : ∀ idx : Fin 4, radKey4 (relabelKey4 (v4Perm idx) k_tri4) = radKey4 k_tri4 := by
  decide

theorem v4_mem_Cplus (idx : Fin 4) : relabelConfig (v4Perm idx) P4_plus ∈ equivClassOf P4_plus := by
  refine ⟨relabelConfig_isConfig _ isConfig_P4_plus, ?_⟩
  rw [sameRadialSystem_iff_radKey4 isConfig_P4_plus (relabelConfig_isConfig _ isConfig_P4_plus),
    key4Of_relabel isConfig_P4_plus, key4Of_P4_plus, v4Perm_rad_eq]

private def coeffP4Int (i j k : Fin 4) : ℤ :=
  if i = 0 then 8 else if j = 0 ∨ k = 0 then 2 else 4

private theorem coeffP4Int_v4_avg : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    coeffP4Int ((v4Perm 0).symm i) ((v4Perm 0).symm j) ((v4Perm 0).symm k) +
    coeffP4Int ((v4Perm 1).symm i) ((v4Perm 1).symm j) ((v4Perm 1).symm k) +
    coeffP4Int ((v4Perm 2).symm i) ((v4Perm 2).symm j) ((v4Perm 2).symm k) +
    coeffP4Int ((v4Perm 3).symm i) ((v4Perm 3).symm j) ((v4Perm 3).symm k) = 16 := by
  decide

theorem v4_centroid_Cplus :
    (fun _ : Slot 4 => Real.pi / 3) =
      (1 / 4 : ℝ) •
        (angleVec (relabelConfig (v4Perm 0) P4_plus) +
         angleVec (relabelConfig (v4Perm 1) P4_plus) +
         angleVec (relabelConfig (v4Perm 2) P4_plus) +
         angleVec (relabelConfig (v4Perm 3) P4_plus)) := by
  have hval : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      angle2 (P4_plus i) (P4_plus j) (P4_plus k) = ((coeffP4Int i j k : ℝ) / 12) * Real.pi := by
    intro i j k hij hik hjk
    unfold coeffP4Int
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; push_cast
      rw [angle2_P4_plus_center hij.symm hik.symm hjk]; ring
    · simp only [hi, ↓reduceIte]
      by_cases hj : j = 0
      · subst hj; simp only [true_or, ↓reduceIte]; push_cast
        rw [angle2_P4_plus_outer_center hi hjk.symm hik]; ring
      · by_cases hk : k = 0
        · subst hk; simp only [or_true, ↓reduceIte]; push_cast
          have hsym : angle2 (P4_plus i) (P4_plus j) (P4_plus 0) =
              angle2 (P4_plus i) (P4_plus 0) (P4_plus j) := by
            rw [← slotVal_angleVec P4_plus hij hik hjk, slotVal_symm,
              slotVal_angleVec P4_plus hik hij hjk.symm]
          rw [hsym, angle2_P4_plus_outer_center hi hj hij]; ring
        · simp only [hj, hk, or_self, ↓reduceIte]; push_cast
          rw [angle2_P4_plus_outer_outer hi hj hk hij hik hjk]; ring
  funext s
  rcases s with ⟨i, j, k, hjk, hij, hik⟩
  change Real.pi / 3 = (1 / 4 : ℝ) *
    (angle2 (P4_plus ((v4Perm 0).symm i)) (P4_plus ((v4Perm 0).symm j)) (P4_plus ((v4Perm 0).symm k)) +
     angle2 (P4_plus ((v4Perm 1).symm i)) (P4_plus ((v4Perm 1).symm j)) (P4_plus ((v4Perm 1).symm k)) +
     angle2 (P4_plus ((v4Perm 2).symm i)) (P4_plus ((v4Perm 2).symm j)) (P4_plus ((v4Perm 2).symm k)) +
     angle2 (P4_plus ((v4Perm 3).symm i)) (P4_plus ((v4Perm 3).symm j)) (P4_plus ((v4Perm 3).symm k)))
  have hne : ∀ idx : Fin 4,
      (v4Perm idx).symm i ≠ (v4Perm idx).symm j ∧
      (v4Perm idx).symm i ≠ (v4Perm idx).symm k ∧
      (v4Perm idx).symm j ≠ (v4Perm idx).symm k := fun idx =>
    ⟨fun h => hij ((v4Perm idx).symm.injective h),
     fun h => hik ((v4Perm idx).symm.injective h),
     fun h => (ne_of_lt hjk) ((v4Perm idx).symm.injective h)⟩
  rw [hval _ _ _ (hne 0).1 (hne 0).2.1 (hne 0).2.2,
      hval _ _ _ (hne 1).1 (hne 1).2.1 (hne 1).2.2,
      hval _ _ _ (hne 2).1 (hne 2).2.1 (hne 2).2.2,
      hval _ _ _ (hne 3).1 (hne 3).2.1 (hne 3).2.2]
  have hsum : ((coeffP4Int ((v4Perm 0).symm i) ((v4Perm 0).symm j) ((v4Perm 0).symm k) : ℝ) +
      (coeffP4Int ((v4Perm 1).symm i) ((v4Perm 1).symm j) ((v4Perm 1).symm k) : ℝ) +
      (coeffP4Int ((v4Perm 2).symm i) ((v4Perm 2).symm j) ((v4Perm 2).symm k) : ℝ) +
      (coeffP4Int ((v4Perm 3).symm i) ((v4Perm 3).symm j) ((v4Perm 3).symm k) : ℝ)) = 16 := by
    exact_mod_cast coeffP4Int_v4_avg i j k hij hik (ne_of_lt hjk)
  calc Real.pi / 3 = (1 / 4 : ℝ) * (16 / 12) * Real.pi := by ring
    _ = (1 / 4 : ℝ) * (((coeffP4Int ((v4Perm 0).symm i) ((v4Perm 0).symm j) ((v4Perm 0).symm k) : ℝ) +
          (coeffP4Int ((v4Perm 1).symm i) ((v4Perm 1).symm j) ((v4Perm 1).symm k) : ℝ) +
          (coeffP4Int ((v4Perm 2).symm i) ((v4Perm 2).symm j) ((v4Perm 2).symm k) : ℝ) +
          (coeffP4Int ((v4Perm 3).symm i) ((v4Perm 3).symm j) ((v4Perm 3).symm k) : ℝ)) / 12) * Real.pi := by
        rw [hsum]
    _ = _ := by ring

/-! ### 4. Rank-8 Affine Hull Certificate for `C⁺` and `C⁻` -/

def T4_tri (r : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match r.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 3)
  | 2 => (0, 2, 3)
  | _ => (1, 2, 3)

/-- `4 × 12` matrix of the `(T)` triangle-sum equations at `N = 4`. -/
def T4_mat : Matrix (Fin 4) (Slot 4) ℝ :=
  Matrix.of fun r s =>
    let (i, j, k) := T4_tri r
    slotBasis i j k s + slotBasis j i k s + slotBasis k i j s

theorem T4_mat_mulVec_iff (θ : AngleVec 4) :
    T4_mat.mulVec θ = (fun _ : Fin 4 => Real.pi) ↔ SatisfiesT θ := by
  have hrow : ∀ r : Fin 4, (T4_mat.mulVec θ) r =
      let (i, j, k) := T4_tri r
      slotVal θ i j k + slotVal θ j i k + slotVal θ k i j := by
    intro r
    unfold Matrix.mulVec dotProduct T4_mat
    fin_cases r <;> (
      dsimp only [Matrix.of_apply, T4_tri]
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide)])
  constructor
  · intro h i j k hij hik hjk
    have h0 : slotVal θ 0 1 2 + slotVal θ 1 0 2 + slotVal θ 2 0 1 = Real.pi :=
      (hrow 0).symm.trans (congrFun h 0)
    have h1 : slotVal θ 0 1 3 + slotVal θ 1 0 3 + slotVal θ 3 0 1 = Real.pi :=
      (hrow 1).symm.trans (congrFun h 1)
    have h2 : slotVal θ 0 2 3 + slotVal θ 2 0 3 + slotVal θ 3 0 2 = Real.pi :=
      (hrow 2).symm.trans (congrFun h 2)
    have h3 : slotVal θ 1 2 3 + slotVal θ 2 1 3 + slotVal θ 3 1 2 = Real.pi :=
      (hrow 3).symm.trans (congrFun h 3)
    have hsort : ∀ a b c : Fin 4, a < b → b < c →
        slotVal θ a b c + slotVal θ b a c + slotVal θ c a b = Real.pi := by
      intro a b c hab hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | (exfalso; revert hab hbc; decide) | exact h0 | exact h1 | exact h2 | exact h3
    have hsw12 : ∀ a b c : Fin 4,
        slotVal θ b a c + slotVal θ a b c + slotVal θ c b a =
          slotVal θ a b c + slotVal θ b a c + slotVal θ c a b := by
      intro a b c; rw [slotVal_symm θ c b a]; ring
    have hsw23 : ∀ a b c : Fin 4,
        slotVal θ a c b + slotVal θ c a b + slotVal θ b a c =
          slotVal θ a b c + slotVal θ b a c + slotVal θ c a b := by
      intro a b c; rw [slotVal_symm θ a c b]; ring
    rcases lt_or_gt_of_ne hij with c1 | c1
    · rcases lt_or_gt_of_ne hjk with c2 | c2
      · exact hsort i j k c1 c2
      · rcases lt_or_gt_of_ne hik with c3 | c3
        · rw [← hsw23 i j k]; exact hsort i k j c3 c2
        · rw [← hsw23 i j k, ← hsw12 i k j]; exact hsort k i j c3 c1
    · rcases lt_or_gt_of_ne hik with c3 | c3
      · rw [← hsw12 i j k]; exact hsort j i k c1 c3
      · rcases lt_or_gt_of_ne hjk with c2 | c2
        · rw [← hsw12 i j k, ← hsw23 j i k]; exact hsort j k i c2 c3
        · rw [← hsw12 i j k, ← hsw23 j i k, ← hsw12 j k i]; exact hsort k j i c2 c1
  · intro h
    funext r
    rw [hrow r]
    fin_cases r <;> exact h _ _ _ (by decide) (by decide) (by decide)

theorem T4_mat_rank_ge : 4 ≤ Matrix.rank T4_mat := by
  let cols : Fin 4 → Slot 4 := fun r =>
    match r.val with
    | 0 => ⟨0, 1, 2, by decide, by decide, by decide⟩
    | 1 => ⟨0, 1, 3, by decide, by decide, by decide⟩
    | 2 => ⟨0, 2, 3, by decide, by decide, by decide⟩
    | _ => ⟨1, 2, 3, by decide, by decide, by decide⟩
  have hcinj : Function.Injective cols := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [cols] at h ⊢
  let B : Fin 4 → Fin 4 → ℤ := fun i j => if i = j then 1 else 0
  apply matrix_rank_ge_of_right_inv_int T4_mat id cols hcinj B 1 (by decide)
  intro i j
  have hint : ∀ a b : Fin 4, T4_mat a (cols b) = ((if a = b then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [T4_mat, T4_tri, cols, slotBasis] <;> norm_num
  simp_rw [id_eq, hint]
  have hc : (∑ m : Fin 4, (if i = m then (1 : ℤ) else 0) * B m j) = if i = j then 1 else 0 := by
    revert i j; decide
  have hr := int_sum_eq_real (fun m => if i = m then 1 else 0) (fun m => B m j)
    (if i = j then 1 else 0) hc
  simpa using hr

/-- Exact `8 × 8` inverse certificate (`D = 2`) for the edge-rotation span of `C⁺`. -/
def rot4Slots : Fin 8 → Slot 4 :=
  ![⟨0, 1, 2, by decide, by decide, by decide⟩,
    ⟨0, 1, 3, by decide, by decide, by decide⟩,
    ⟨0, 2, 3, by decide, by decide, by decide⟩,
    ⟨1, 0, 2, by decide, by decide, by decide⟩,
    ⟨1, 0, 3, by decide, by decide, by decide⟩,
    ⟨1, 2, 3, by decide, by decide, by decide⟩,
    ⟨2, 0, 3, by decide, by decide, by decide⟩,
    ⟨2, 1, 3, by decide, by decide, by decide⟩]

def rot4ColsMeta : Fin 8 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 2),
    (0, 1, 3), (1, 0, 2), (1, 0, 3), (1, 1, 2)]

def rot4B : Fin 8 → Fin 8 → ℤ :=
  ![![ 0,  0,  0,  0,  2, -2,  0, -2],
    ![-1,  0,  0,  0,  1, -1, -1, -1],
    ![ 0,  1, -1,  0,  1, -1, -1, -1],
    ![ 0,  0,  0,  1,  1, -1,  0, -2],
    ![ 0,  0,  0,  0,  0, -2,  0, -2],
    ![-1,  0,  0,  0,  1, -1,  1, -1],
    ![ 0,  1,  1,  0,  1, -1,  1, -1],
    ![ 0,  0,  0,  1,  1, -1,  0,  0]]

theorem rot4_inv_int :
    ∀ i j : Fin 8,
      (∑ m : Fin 8, rot4B i m *
        edgeRotInt (chiOfKey4 (relabelKey4 (v4Perm (rot4ColsMeta j).1) k_tri4))
          (rot4ColsMeta j).2.1 (rot4ColsMeta j).2.2 (rot4Slots m)) =
      if i = j then 2 else 0 := by
  decide

theorem Cplus_affineHull_and_rotSpan :
    let Cplus := equivClassOf P4_plus
    (classAffineHull Cplus : Set (AngleVec 4)) = { θ | SatisfiesT θ } ∧
    Module.finrank ℝ (classTransSpace Cplus) = 8 ∧
    classTransSpace Cplus = Submodule.span ℝ
      { v | ∃ χ ∈ classChirotopes Cplus, ∃ a b : Fin 4, a ≠ b ∧ v = edgeRotVec χ a b } := by
  intro Cplus
  let rotSet : Set (AngleVec 4) :=
    { v | ∃ χ ∈ classChirotopes Cplus, ∃ a b : Fin 4, a ≠ b ∧ v = edgeRotVec χ a b }
  let V := Submodule.span ℝ rotSet
  have hCplus_eq : IsEquivClass Cplus := ⟨P4_plus, isConfig_P4_plus, rfl⟩
  have hV_le : V ≤ classTransSpace Cplus := by
    rw [Submodule.span_le]
    rintro v ⟨χ, ⟨P, hP, rfl⟩, a, b, hab, rfl⟩
    exact ((prop2_edge_rotations (by decide) Cplus hCplus_eq P hP).1 a b hab).1
  -- Build the 8 selected edge-rotation vectors
  let v8 : Fin 8 → AngleVec 4 := fun j =>
    edgeRotVec (chirotopeOf (relabelConfig (v4Perm (rot4ColsMeta j).1) P4_plus))
      (rot4ColsMeta j).2.1 (rot4ColsMeta j).2.2
  have hv8_mem : Set.range v8 ⊆ rotSet := by
    rintro _ ⟨j, rfl⟩
    refine ⟨chirotopeOf (relabelConfig (v4Perm (rot4ColsMeta j).1) P4_plus),
      ⟨relabelConfig (v4Perm (rot4ColsMeta j).1) P4_plus, v4_mem_Cplus _, rfl⟩,
      (rot4ColsMeta j).2.1, (rot4ColsMeta j).2.2, ?_, rfl⟩
    fin_cases j <;> decide
  have hV_ge : 8 ≤ Module.finrank ℝ V := by
    have h1 : 8 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v8)) := by
      apply finrank_span_ge_of_left_inv_int v8 rot4Slots rot4B 2 (by decide)
      intro i j
      have hchi : chirotopeOf (relabelConfig (v4Perm (rot4ColsMeta j).1) P4_plus) =
          chiOfKey4 (relabelKey4 (v4Perm (rot4ColsMeta j).1) k_tri4) := by
        rw [← chiOfKey4_key4Of (relabelConfig_isConfig _ isConfig_P4_plus),
          key4Of_relabel isConfig_P4_plus, key4Of_P4_plus]
      simp_rw [v8, hchi, edgeRotVec_eq_intCast]
      have hr := int_sum_eq_real (fun m => rot4B i m)
        (fun m => edgeRotInt (chiOfKey4 (relabelKey4 (v4Perm (rot4ColsMeta j).1) k_tri4))
          (rot4ColsMeta j).2.1 (rot4ColsMeta j).2.2 (rot4Slots m))
        (if i = j then 2 else 0) (rot4_inv_int i j)
      simpa using hr
    exact h1.trans (Submodule.finrank_mono (Submodule.span_mono hv8_mem))
  have hP0 : P4_plus ∈ Cplus := ⟨isConfig_P4_plus, sameRadialSystem_refl P4_plus⟩
  have heq_E : ∀ P ∈ Cplus, T4_mat.mulVec (angleVec P) = fun _ : Fin 4 => Real.pi := by
    intro P hP; exact (T4_mat_mulVec_iff (angleVec P)).mpr hP.1.satisfiesT
  have hmaster := affineHull_eq_of_rank_bounds hP0 T4_mat (fun _ => Real.pi) heq_E V hV_le
    T4_mat_rank_ge hV_ge (by rw [card_slot_4])
  refine ⟨?_, hmaster.2.2.1, hmaster.2.2.2.1⟩
  rw [hmaster.1]
  ext θ; exact T4_mat_mulVec_iff θ

/-! ### 5. Master Theorem 8 (`C7`) and `N = 4` Helper Corollaries -/

theorem N4_key_trichotomy :
    ∀ k : Key4, validP4_4 k = true →
      ((radKey4 k ≠ radKey4 k_tri4 ∧ radKey4 k ≠ radKey4 (negKey4 k_tri4)) ↔
      (hullSizeKey4 k = 4 ∧ ∀ k' : Key4, validP4_4 k' = true → radKey4 k' = radKey4 k → k' = k)) := by
  decide

theorem N4_tri_fibre_info :
    (Finset.univ.filter (fun k : Key4 => validP4_4 k = true ∧ radKey4 k = radKey4 k_tri4)).card = 4 ∧
    (Finset.univ.filter (fun k : Key4 => validP4_4 k = true ∧ radKey4 k = radKey4 (negKey4 k_tri4))).card = 4 ∧
    radKey4 k_tri4 ≠ radKey4 (negKey4 k_tri4) ∧
    (∀ k : Key4, validP4_4 k = true →
      (radKey4 k = radKey4 k_tri4 ∨ radKey4 k = radKey4 (negKey4 k_tri4)) →
      hullSizeKey4 k = 3) := by
  decide

/-- `C⁺` contains a one-edge-flip pair (needed for Corollary 16). The case of `C⁻` follows by
reflection in `N4_summary_equiv`. -/
theorem N4_Cplus_hasOneEdgeFlip : HasOneEdgeFlip (equivClassOf P4_plus) := by
  refine ⟨relabelConfig (v4Perm 0) P4_plus, v4_mem_Cplus 0,
    relabelConfig (v4Perm 1) P4_plus, v4_mem_Cplus 1, 2, 3, by decide, ?_⟩
  have h0 : chirotopeOf (relabelConfig (v4Perm 0) P4_plus) = chiOfKey4 (relabelKey4 (v4Perm 0) k_tri4) := by
    rw [← chiOfKey4_key4Of (relabelConfig_isConfig _ isConfig_P4_plus),
      key4Of_relabel isConfig_P4_plus, key4Of_P4_plus]
  have h1 : chirotopeOf (relabelConfig (v4Perm 1) P4_plus) = chiOfKey4 (relabelKey4 (v4Perm 1) k_tri4) := by
    rw [← chiOfKey4_key4Of (relabelConfig_isConfig _ isConfig_P4_plus),
      key4Of_relabel isConfig_P4_plus, key4Of_P4_plus]
  rw [h0, h1]
  have hc : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
      if ((2 : Fin 4) = x ∨ 2 = y ∨ 2 = z) ∧ ((3 : Fin 4) = x ∨ 3 = y ∨ 3 = z) then
        chiOfKey4 (relabelKey4 (v4Perm 1) k_tri4) x y z =
          -chiOfKey4 (relabelKey4 (v4Perm 0) k_tri4) x y z
      else
        chiOfKey4 (relabelKey4 (v4Perm 1) k_tri4) x y z =
          chiOfKey4 (relabelKey4 (v4Perm 0) k_tri4) x y z := by
    decide
  exact hc

/-- **C7 (Theorem 8, exact classification at `N = 4`).** -/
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
      ¬ ClassConj1 E ∧ ¬ ClassConj2 E := by
  intro Cplus Cminus
  have hCminus_eq : Cminus = equivClassOf (reflectConfig P4_plus) :=
    reflectClass_eq_equivClassOf isConfig_P4_plus
  have hCplus_mem : Cplus ∈ EquivClasses 4 := ⟨P4_plus, isConfig_P4_plus, rfl⟩
  have hCminus_mem : Cminus ∈ EquivClasses 4 :=
    ⟨reflectConfig P4_plus, reflectConfig_isConfig isConfig_P4_plus, hCminus_eq⟩
  have hne : Cplus ≠ Cminus := by
    intro heq
    rw [hCminus_eq, equivClassOf_eq_iff isConfig_P4_plus (reflectConfig_isConfig isConfig_P4_plus),
      sameRadialSystem_iff_radKey4 isConfig_P4_plus (reflectConfig_isConfig isConfig_P4_plus),
      key4Of_reflect isConfig_P4_plus, key4Of_P4_plus] at heq
    exact N4_tri_fibre_info.2.2.1 heq
  have htrich : ∀ E ∈ EquivClasses 4, (E ≠ Cplus ∧ E ≠ Cminus) ↔
      (IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4) := by
    rintro E ⟨P0, hP0, rfl⟩
    have hE_ne_p : equivClassOf P0 ≠ Cplus ↔ radKey4 (key4Of P0) ≠ radKey4 k_tri4 := by
      rw [not_iff_not, equivClassOf_eq_iff hP0 isConfig_P4_plus,
        sameRadialSystem_iff_radKey4 hP0 isConfig_P4_plus, key4Of_P4_plus]
    have hE_ne_m : equivClassOf P0 ≠ Cminus ↔ radKey4 (key4Of P0) ≠ radKey4 (negKey4 k_tri4) := by
      rw [hCminus_eq, not_iff_not, equivClassOf_eq_iff hP0 (reflectConfig_isConfig isConfig_P4_plus),
        sameRadialSystem_iff_radKey4 hP0 (reflectConfig_isConfig isConfig_P4_plus),
        key4Of_reflect isConfig_P4_plus, key4Of_P4_plus]
    rw [hE_ne_p, hE_ne_m, N4_key_trichotomy (key4Of P0) (validP4_4_key4Of hP0)]
    constructor
    · rintro ⟨hh4, huniq⟩
      refine ⟨?_, ?_⟩
      · intro P hP Q hQ
        have hrP : radKey4 (key4Of P) = radKey4 (key4Of P0) :=
          ((sameRadialSystem_iff_radKey4 hP0 hP.1).mp hP.2).symm
        have hrQ : radKey4 (key4Of Q) = radKey4 (key4Of P0) :=
          ((sameRadialSystem_iff_radKey4 hP0 hQ.1).mp hQ.2).symm
        have hkP := huniq (key4Of P) (validP4_4_key4Of hP.1) hrP
        have hkQ := huniq (key4Of Q) (validP4_4_key4Of hQ.1) hrQ
        rw [← chiOfKey4_key4Of hP.1, ← chiOfKey4_key4Of hQ.1, hkP, hkQ]
      · intro P hP
        have hrP : radKey4 (key4Of P) = radKey4 (key4Of P0) :=
          ((sameRadialSystem_iff_radKey4 hP0 hP.1).mp hP.2).symm
        rw [hullSize_eq_hullSizeKey4 hP.1, huniq (key4Of P) (validP4_4_key4Of hP.1) hrP, hh4]
    · rintro ⟨hsingle, hhull⟩
      refine ⟨by rw [← hullSize_eq_hullSizeKey4 hP0]; exact hhull P0 ⟨hP0, sameRadialSystem_refl P0⟩, ?_⟩
      intro k' hk' hr'
      rcases exists_config_of_validP4_4 hk' with ⟨Q, hQ, rfl⟩
      have hQmem : Q ∈ equivClassOf P0 :=
        ⟨hQ, (sameRadialSystem_iff_radKey4 hP0 hQ).mpr hr'.symm⟩
      have hchi := hsingle Q hQmem P0 ⟨hP0, sameRadialSystem_refl P0⟩
      rw [← chiOfKey4_key4Of hQ, ← chiOfKey4_key4Of hP0] at hchi
      exact chiOfKey4_injective hchi
  have hdiff_card : (EquivClasses 4 \ {Cplus, Cminus}).ncard = 6 := by
    have hsub : ({Cplus, Cminus} : Set (Set (Fin 4 → Pt2))) ⊆ EquivClasses 4 := by
      intro E hE; rcases hE with rfl | rfl <;> assumption
    have hfin : (EquivClasses 4).Finite := Set.finite_of_ncard_ne_zero (by rw [equivClasses_4_ncard]; omega)
    have hsum := Set.ncard_diff_add_ncard_of_subset hsub hfin
    rw [equivClasses_4_ncard, Set.ncard_pair hne] at hsum
    omega
  have hconv_conj : ∀ E ∈ EquivClasses 4, E ≠ Cplus → E ≠ Cminus → ClassConj1 E ∧ ClassConj2 E := by
    intro E hE h1 h2
    have ⟨hsingle, _⟩ := (htrich E hE).mp ⟨h1, h2⟩
    rcases hE with ⟨P0, hP0, rfl⟩
    have hthm := theorem1_single_chirotope (by decide) (equivClassOf P0) ⟨P0, hP0, rfl⟩ hsingle
      (chirotopeOf P0) (fun P hP => hsingle P hP P0 ⟨hP0, sameRadialSystem_refl P0⟩)
    exact ⟨hthm.1.2, hthm.1.1⟩
  have hCplus_chiro_card : (classChirotopes Cplus).ncard = 4 := by
    have heq : classChirotopes Cplus =
        chiOfKey4 '' ((Finset.univ.filter (fun k : Key4 => validP4_4 k = true ∧
          radKey4 k = radKey4 k_tri4) : Finset Key4) : Set Key4) := by
      ext χ; constructor
      · rintro ⟨P, hP, rfl⟩
        refine ⟨key4Of P, ?_, chiOfKey4_key4Of hP.1⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, validP4_4_key4Of hP.1, ?_⟩
        rw [← key4Of_P4_plus]
        exact ((sameRadialSystem_iff_radKey4 isConfig_P4_plus hP.1).mp hP.2).symm
      · rintro ⟨k, hk, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter] at hk
        rcases exists_config_of_validP4_4 hk.2.1 with ⟨P, hP, rfl⟩
        refine ⟨P, ⟨hP, (sameRadialSystem_iff_radKey4 isConfig_P4_plus hP).mpr ?_⟩, (chiOfKey4_key4Of hP).symm⟩
        rw [key4Of_P4_plus]; exact hk.2.2.symm
    rw [heq, Set.ncard_image_of_injective _ chiOfKey4_injective, Set.ncard_coe_finset,
      N4_tri_fibre_info.1]
  have hCplus_all := Cplus_affineHull_and_rotSpan
  refine ⟨realizableChirotopes_4_ncard, equivClasses_4_ncard, isConfig_P4_plus,
    hCplus_mem, hCminus_mem, hne, htrich, hdiff_card, hconv_conj,
    isSpatialWitness_regTet, angleVec3_regTet, ?_⟩
  intro E hE
  have hE_is : IsEquivClass E := by rcases hE with rfl | rfl <;> assumption
  have hE_aff : (classAffineHull E : Set (AngleVec 4)) = { θ | SatisfiesT θ } := by
    rcases hE with rfl | rfl
    · exact hCplus_all.1
    · unfold classAffineHull; rw [reflectClass_angleImage (fun P hP => hP.1)]
      exact hCplus_all.1
  have hE_tr_eq : classTransSpace E = classTransSpace Cplus := by
    rcases hE with rfl | rfl
    · rfl
    · unfold classTransSpace
      rw [reflectClass_angleImage (fun P hP => hP.1)]
  have hE_rot : classTransSpace E = Submodule.span ℝ
      { v | ∃ χ ∈ classChirotopes E, ∃ a b : Fin 4, a ≠ b ∧ v = edgeRotVec χ a b } := by
    rcases hE with rfl | rfl
    · exact hCplus_all.2.2
    · rw [hE_tr_eq, hCplus_all.2.2]
      have hneg_rot : ∀ (χ : Fin 4 → Fin 4 → Fin 4 → ℤ) (a b : Fin 4),
          edgeRotVec (fun i j k => -χ i j k) a b = -edgeRotVec χ a b := by
        intro χ a b; funext s
        simp only [Pi.neg_apply, edgeRotVec]
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab, ↓reduceIte]; split_ifs <;> simp_all
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro v ⟨χ, ⟨P, hP, rfl⟩, a, b, hab, rfl⟩
        have hmem : edgeRotVec (chirotopeOf (reflectConfig P)) a b ∈ Submodule.span ℝ
            { v | ∃ χ ∈ classChirotopes Cminus, ∃ a b : Fin 4, a ≠ b ∧ v = edgeRotVec χ a b } :=
          Submodule.subset_span ⟨chirotopeOf (reflectConfig P), ⟨reflectConfig P, ⟨P, hP, rfl⟩, rfl⟩, a, b, hab, rfl⟩
        have heq : chirotopeOf (reflectConfig P) = fun i j k => -(chirotopeOf P i j k) := by
          funext i j k; exact reflectConfig_chirotope hP.1 i j k
        rw [heq, hneg_rot] at hmem
        simpa using Submodule.neg_mem _ hmem
      · rw [Submodule.span_le]
        rintro v ⟨χ, ⟨_, ⟨P, hP, rfl⟩, rfl⟩, a, b, hab, rfl⟩
        have hmem : edgeRotVec (chirotopeOf P) a b ∈ Submodule.span ℝ
            { v | ∃ χ ∈ classChirotopes Cplus, ∃ a b : Fin 4, a ≠ b ∧ v = edgeRotVec χ a b } :=
          Submodule.subset_span ⟨chirotopeOf P, ⟨P, hP, rfl⟩, a, b, hab, rfl⟩
        have heq : chirotopeOf (reflectConfig P) = fun i j k => -(chirotopeOf P i j k) := by
          funext i j k; exact reflectConfig_chirotope hP.1 i j k
        rw [heq, hneg_rot]
        exact Submodule.neg_mem _ hmem
  have hE_card : (classChirotopes E).ncard = 4 := by
    rcases hE with rfl | rfl
    · exact hCplus_chiro_card
    · rw [ncard_classChirotopes_reflect (fun P hP => hP.1)]; exact hCplus_chiro_card
  have hE_hull : ∀ P ∈ E, hullSize P = 3 := by
    intro P hP
    rcases hE with rfl | rfl
    · rw [hullSize_eq_hullSizeKey4 hP.1]
      apply N4_tri_fibre_info.2.2.2 (key4Of P) (validP4_4_key4Of hP.1)
      left; rw [← key4Of_P4_plus]
      exact ((sameRadialSystem_iff_radKey4 isConfig_P4_plus hP.1).mp hP.2).symm
    · rw [hCminus_eq] at hP
      rw [hullSize_eq_hullSizeKey4 hP.1]
      apply N4_tri_fibre_info.2.2.2 (key4Of P) (validP4_4_key4Of hP.1)
      right; rw [← key4Of_P4_plus, ← key4Of_reflect isConfig_P4_plus]
      exact ((sameRadialSystem_iff_radKey4 (reflectConfig_isConfig isConfig_P4_plus) hP.1).mp hP.2).symm
  have hE_spatial : ∀ X : Fin 4 → Pt3, IsSpatialWitness X →
      angleVec3 X ∈ (classAffineHull E : Set (AngleVec 4)) ∩ SineSet 4 ∧
      ¬ IsRealizable (angleVec3 X) := by
    intro X hX
    have hmem : angleVec3 X ∈ (classAffineHull E : Set (AngleVec 4)) := by
      rw [hE_aff]; exact hX.satisfiesT
    have hp3 := prop3_spatial_witness E hE_is X hX hmem
    exact ⟨hp3.1, hp3.2.1⟩
  have hE_refute : ¬ ClassConj1 E ∧ ¬ ClassConj2 E := by
    have hmem : angleVec3 regTet ∈ (classAffineHull E : Set (AngleVec 4)) := by
      rw [hE_aff]; exact isSpatialWitness_regTet.satisfiesT
    have hp3 := prop3_spatial_witness E hE_is regTet isSpatialWitness_regTet hmem
    exact ⟨hp3.2.2.1, hp3.2.2.2⟩
  have hE_avg : ∃ Q1 Q2 Q3 Q4 : Fin 4 → Pt2, Q1 ∈ E ∧ Q2 ∈ E ∧ Q3 ∈ E ∧ Q4 ∈ E ∧
      (fun _ : Slot 4 => Real.pi / 3) =
        (1 / 4 : ℝ) • (angleVec Q1 + angleVec Q2 + angleVec Q3 + angleVec Q4) := by
    rcases hE with rfl | rfl
    · exact ⟨_, _, _, _, v4_mem_Cplus 0, v4_mem_Cplus 1, v4_mem_Cplus 2, v4_mem_Cplus 3, v4_centroid_Cplus⟩
    · refine ⟨reflectConfig (relabelConfig (v4Perm 0) P4_plus),
        reflectConfig (relabelConfig (v4Perm 1) P4_plus),
        reflectConfig (relabelConfig (v4Perm 2) P4_plus),
        reflectConfig (relabelConfig (v4Perm 3) P4_plus),
        ⟨_, v4_mem_Cplus 0, rfl⟩, ⟨_, v4_mem_Cplus 1, rfl⟩,
        ⟨_, v4_mem_Cplus 2, rfl⟩, ⟨_, v4_mem_Cplus 3, rfl⟩, ?_⟩
      rw [reflectConfig_angleVec (relabelConfig_isConfig _ isConfig_P4_plus),
          reflectConfig_angleVec (relabelConfig_isConfig _ isConfig_P4_plus),
          reflectConfig_angleVec (relabelConfig_isConfig _ isConfig_P4_plus),
          reflectConfig_angleVec (relabelConfig_isConfig _ isConfig_P4_plus)]
      exact v4_centroid_Cplus
  exact ⟨hE_card, hE_hull, hE_aff, by rw [hE_tr_eq]; exact hCplus_all.2.1,
    hE_rot, hE_spatial, hE_avg, hE_refute.1, hE_refute.2⟩

/-- Helper for Corollary 16 and Main Classification at `N = 4`. -/
theorem N4_summary_equiv :
    ∀ E ∈ EquivClasses 4,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P) ∧
      (¬ IsSingleChirotope E → HasOneEdgeFlip E) := by
  have h4 := theorem4_classification_N4
  intro E hE
  by_cases hcp : E = equivClassOf P4_plus
  · subst hcp
    have hnot : ¬ IsSingleChirotope (equivClassOf P4_plus) := by
      intro hs
      have hsub := h4.2.2.2.2.2.2.2.2.2.2.2 (equivClassOf P4_plus) (Or.inl rfl)
      have hc := hsub.1
      have h1 : (classChirotopes (equivClassOf P4_plus)).ncard ≤ 1 := by
        have hsub1 : classChirotopes (equivClassOf P4_plus) ⊆ {chirotopeOf P4_plus} := by
          rintro _ ⟨P, hP, rfl⟩
          exact hs P hP P4_plus ⟨isConfig_P4_plus, sameRadialSystem_refl P4_plus⟩
        exact (Set.ncard_le_ncard hsub1 (Set.finite_singleton _)).trans (by simp)
      omega
    have hsub := h4.2.2.2.2.2.2.2.2.2.2.2 (equivClassOf P4_plus) (Or.inl rfl)
    refine ⟨⟨fun h => absurd h hsub.2.2.2.2.2.2.2.1, fun h => absurd h hsub.2.2.2.2.2.2.2.2⟩,
      ⟨fun h => absurd h hsub.2.2.2.2.2.2.2.2, fun h => absurd h hnot⟩,
      ⟨fun h => absurd h hnot, fun hall => by
        have := hall P4_plus ⟨isConfig_P4_plus, sameRadialSystem_refl P4_plus⟩
        have := hsub.2.1 P4_plus ⟨isConfig_P4_plus, sameRadialSystem_refl P4_plus⟩
        omega⟩,
      fun _ => N4_Cplus_hasOneEdgeFlip⟩
  · by_cases hcm : E = reflectClass (equivClassOf P4_plus)
    · subst hcm
      have hsub := h4.2.2.2.2.2.2.2.2.2.2.2 (reflectClass (equivClassOf P4_plus)) (Or.inr rfl)
      have hnot : ¬ IsSingleChirotope (reflectClass (equivClassOf P4_plus)) := by
        intro hs
        have hPmem : reflectConfig P4_plus ∈ reflectClass (equivClassOf P4_plus) :=
          ⟨P4_plus, ⟨isConfig_P4_plus, sameRadialSystem_refl P4_plus⟩, rfl⟩
        have hsub1 : classChirotopes (reflectClass (equivClassOf P4_plus)) ⊆
            {chirotopeOf (reflectConfig P4_plus)} := by
          rintro _ ⟨P, hP, rfl⟩; exact hs P hP _ hPmem
        have h1 : (classChirotopes (reflectClass (equivClassOf P4_plus))).ncard ≤ 1 :=
          (Set.ncard_le_ncard hsub1 (Set.finite_singleton _)).trans (by simp)
        omega
      refine ⟨⟨fun h => absurd h hsub.2.2.2.2.2.2.2.1, fun h => absurd h hsub.2.2.2.2.2.2.2.2⟩,
        ⟨fun h => absurd h hsub.2.2.2.2.2.2.2.2, fun h => absurd h hnot⟩,
        ⟨fun h => absurd h hnot, fun hall => by
          have hPmem : reflectConfig P4_plus ∈ reflectClass (equivClassOf P4_plus) :=
            ⟨P4_plus, ⟨isConfig_P4_plus, sameRadialSystem_refl P4_plus⟩, rfl⟩
          have := hall _ hPmem; have := hsub.2.1 _ hPmem; omega⟩,
        fun _ => (hasOneEdgeFlip_reflect_iff (fun P hP => hP.1)).mpr N4_Cplus_hasOneEdgeFlip⟩
    · have htr := (h4.2.2.2.2.2.2.1 E hE).mp ⟨hcp, hcm⟩
      have hcj := h4.2.2.2.2.2.2.2.2.1 E hE hcp hcm
      exact ⟨⟨fun _ => hcj.2, fun _ => hcj.1⟩,
        ⟨fun _ => htr.1, fun _ => hcj.2⟩,
        ⟨fun _ P hP => le_of_eq (htr.2 P hP).symm, fun _ => htr.1⟩,
        fun h => absurd htr.1 h⟩

/-- Step of `proof.md` §6 (remark after part (a)). -/
theorem Cpm_no_common_sector_row
    (E : Set (Fin 4 → Pt2))
    (hE : E ∈ ({equivClassOf P4_plus, reflectClass (equivClassOf P4_plus)} : Set (Set (Fin 4 → Pt2))))
    (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (∃ χ₁ ∈ classChirotopes E, ∃ χ₂ ∈ classChirotopes E,
      (χ₁ i j k, χ₁ i k l, χ₁ i l j) ≠ (χ₂ i j k, χ₂ i k l, χ₂ i l j)) ∧
    (∀ s₁ s₂ s₃ : ℤ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → (s₃ = 1 ∨ s₃ = -1) →
      ∃ P ∈ E,
        (s₁ : ℝ) * slotVal (angleVec P) i j k +
        (s₂ : ℝ) * slotVal (angleVec P) i k l +
        (s₃ : ℝ) * slotVal (angleVec P) i l j ≠ sRhs s₁ s₂ s₃) := by
  have hdec : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (chiOfKey4 (relabelKey4 (v4Perm a) k_tri4) a b c,
       chiOfKey4 (relabelKey4 (v4Perm a) k_tri4) a c d,
       chiOfKey4 (relabelKey4 (v4Perm a) k_tri4) a d b) ≠
      (chiOfKey4 (relabelKey4 (v4Perm b) k_tri4) a b c,
       chiOfKey4 (relabelKey4 (v4Perm b) k_tri4) a c d,
       chiOfKey4 (relabelKey4 (v4Perm b) k_tri4) a d b) := by
    decide
  have hv4_chi : ∀ r : Fin 4,
      chirotopeOf (relabelConfig (v4Perm r) P4_plus) =
        chiOfKey4 (relabelKey4 (v4Perm r) k_tri4) := fun r => by
    rw [← chiOfKey4_key4Of (relabelConfig_isConfig _ isConfig_P4_plus),
      key4Of_relabel isConfig_P4_plus, key4Of_P4_plus]
  constructor
  · have hne := hdec i j k l hij hik hil hjk hjl hkl
    rcases hE with rfl | rfl
    · refine ⟨chirotopeOf (relabelConfig (v4Perm i) P4_plus),
        ⟨_, v4_mem_Cplus i, rfl⟩,
        chirotopeOf (relabelConfig (v4Perm j) P4_plus),
        ⟨_, v4_mem_Cplus j, rfl⟩, ?_⟩
      rw [hv4_chi i, hv4_chi j]
      exact hne
    · refine ⟨chirotopeOf (reflectConfig (relabelConfig (v4Perm i) P4_plus)),
        ⟨_, ⟨_, v4_mem_Cplus i, rfl⟩, rfl⟩,
        chirotopeOf (reflectConfig (relabelConfig (v4Perm j) P4_plus)),
        ⟨_, ⟨_, v4_mem_Cplus j, rfl⟩, rfl⟩, ?_⟩
      intro heq
      apply hne
      simp only [reflectConfig_chirotope (relabelConfig_isConfig _ isConfig_P4_plus),
        hv4_chi, Prod.mk.injEq, neg_inj] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)
  · intro s₁ s₂ s₃ hs₁ hs₂ hs₃
    by_contra hall
    push Not at hall
    have h4 := (theorem4_classification_N4).2.2.2.2.2.2.2.2.2.2.2 E hE
    rcases h4.2.2.2.2.2.2.1 with ⟨Q1, Q2, Q3, Q4, hQ1, hQ2, hQ3, hQ4, havg⟩
    have hconst : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
        slotVal (fun _ : Slot 4 => Real.pi / 3) x y z = Real.pi / 3 := by
      intro x y z hxy hxz hyz
      rcases lt_trichotomy y z with hlt | heq | hgt
      · rw [slotVal_eq_of_lt _ hxy hxz hlt]
      · exact absurd heq hyz
      · rw [slotVal_eq_of_gt _ hxy hxz hgt]
    have hslot_avg : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
        (1 / 4 : ℝ) * (slotVal (angleVec Q1) x y z + slotVal (angleVec Q2) x y z +
          slotVal (angleVec Q3) x y z + slotVal (angleVec Q4) x y z) = Real.pi / 3 := by
      intro x y z hxy hxz hyz
      have h1 := congrArg (fun θ => slotVal θ x y z) havg
      rw [hconst x y z hxy hxz hyz, slotVal_smul, slotVal_add, slotVal_add, slotVal_add] at h1
      exact h1.symm
    have hlin : ((s₁ : ℝ) + (s₂ : ℝ) + (s₃ : ℝ)) * (Real.pi / 3) = sRhs s₁ s₂ s₃ := by
      have h1 := hall Q1 hQ1
      have h2 := hall Q2 hQ2
      have h3 := hall Q3 hQ3
      have h4' := hall Q4 hQ4
      have ha1 := hslot_avg i j k hij hik hjk
      have ha2 := hslot_avg i k l hik hil hkl
      have ha3 := hslot_avg i l j hil hij hjl.symm
      calc ((s₁ : ℝ) + (s₂ : ℝ) + (s₃ : ℝ)) * (Real.pi / 3)
          = (s₁ : ℝ) * (Real.pi / 3) + (s₂ : ℝ) * (Real.pi / 3) + (s₃ : ℝ) * (Real.pi / 3) := by ring
        _ = (s₁ : ℝ) * ((1 / 4 : ℝ) * (slotVal (angleVec Q1) i j k + slotVal (angleVec Q2) i j k +
              slotVal (angleVec Q3) i j k + slotVal (angleVec Q4) i j k)) +
            (s₂ : ℝ) * ((1 / 4 : ℝ) * (slotVal (angleVec Q1) i k l + slotVal (angleVec Q2) i k l +
              slotVal (angleVec Q3) i k l + slotVal (angleVec Q4) i k l)) +
            (s₃ : ℝ) * ((1 / 4 : ℝ) * (slotVal (angleVec Q1) i l j + slotVal (angleVec Q2) i l j +
              slotVal (angleVec Q3) i l j + slotVal (angleVec Q4) i l j)) := by rw [ha1, ha2, ha3]
        _ = (1 / 4 : ℝ) *
              (((s₁ : ℝ) * slotVal (angleVec Q1) i j k + (s₂ : ℝ) * slotVal (angleVec Q1) i k l +
                  (s₃ : ℝ) * slotVal (angleVec Q1) i l j) +
               ((s₁ : ℝ) * slotVal (angleVec Q2) i j k + (s₂ : ℝ) * slotVal (angleVec Q2) i k l +
                  (s₃ : ℝ) * slotVal (angleVec Q2) i l j) +
               ((s₁ : ℝ) * slotVal (angleVec Q3) i j k + (s₂ : ℝ) * slotVal (angleVec Q3) i k l +
                  (s₃ : ℝ) * slotVal (angleVec Q3) i l j) +
               ((s₁ : ℝ) * slotVal (angleVec Q4) i j k + (s₂ : ℝ) * slotVal (angleVec Q4) i k l +
                  (s₃ : ℝ) * slotVal (angleVec Q4) i l j)) := by ring
        _ = sRhs s₁ s₂ s₃ := by rw [h1, h2, h3, h4']; ring
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
      simp [sRhs] at hlin <;>
      linarith [Real.pi_pos]

/-- Link for Proposition 7 at `m = 3` (`N = 4`). -/
theorem prop10_link_N4 :
    equivClassOf (parabolaChain 3 ⟨0, by omega⟩) = equivClassOf P4_plus ∨
    equivClassOf (parabolaChain 3 ⟨0, by omega⟩) = reflectClass (equivClassOf P4_plus) := by
  have hpc := prop10_parabola_chains_general 3 (by omega)
  have hP0 := (hpc.1 ⟨0, by omega⟩).1
  have hh3 := (hpc.1 ⟨0, by omega⟩).2.1
  have h4 := theorem4_classification_N4
  by_contra h
  push Not at h
  have htr := (h4.2.2.2.2.2.2.1 _ ⟨_, hP0, rfl⟩).mp h
  have hh4 := htr.2 _ ⟨hP0, sameRadialSystem_refl _⟩
  omega

end PlanarAngleClass
