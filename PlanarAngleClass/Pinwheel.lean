/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.Defs
public import PlanarAngleClass.Basic
public import PlanarAngleClass.GeneralTheory
public import PlanarAngleClass.EdgeRotations
public import PlanarAngleClass.HullAndInsertion
public import PlanarAngleClass.CertHelpers

/-!
# The Flip-Free Two-Chirotope Pinwheel Class `E_pin` at `N = 6` (Theorem 15, `C16`)

This module proves Lemma K (the Kawasaki relation) and every clause `(o), (a), (b), (b'), (c), (d)`
of Theorem 15 (`C16`) for the flip-free class `E_pin` and its `120`-class `S₆ × ℤ₂` orbit:

- Pure-kernel `Fin 256` transversal-sign enumeration + block convexity (`convex_four_single_chirotope`)
  certifying `classChirotopes E_pin = {χP, χM}` and `¬ HasOneEdgeFlip E_pin`.
- Exact sparse integer inverse certificates (`34 × 34` unimodular `D = 1` for `eqMatrixPin`,
  `25 × 25` with `D = 2` for `rotSet`) + the separating linear form `ellPin` giving `dim Λ(E_pin) = 26`.
- Verified rational interval arithmetic (`QIv`) + Mathlib's `intermediate_value_Icc'` certifying the
  non-realizable length array on `Δ` with exact factored quadratic Cayley–Menger determinants
  `CM_{1235} < 0` and `CM_{0123} < 0`.
- Explicit family `d_pin t` (`t > 2`), whose squared lengths are polynomials in `t`, with elementary
  midpoint/parallelogram refutation in every Euclidean dimension `ℝ^k`.
- Realizable outsider `D'_pin` and transfer across `symmOrbitClass E_pin`.
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. Exact Integer Chirotope Representation for `N = 6` -/

private theorem fin4_mk {α : Type*} (a b c d : α) (n : ℕ) (hn : n < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨n, hn⟩ =
      match n with | 0 => a | 1 => b | 2 => c | _ => d := by
  rcases n with _ | _ | _ | _ | n <;> first | rfl | omega

private theorem fin6_mk {α : Type*} (a b c d e f : α) (n : ℕ) (hn : n < 6) :
    (![a, b, c, d, e, f] : Fin 6 → α) ⟨n, hn⟩ =
      match n with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f := by
  rcases n with _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

private theorem fin4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private theorem fin4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private theorem fin4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private theorem fin4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem fin5_0 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 0 = a := rfl
private theorem fin5_1 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 1 = b := rfl
private theorem fin5_2 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl
private theorem fin5_3 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl
private theorem fin5_4 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl
private theorem fin5_mk {α : Type*} (a b c d e : α) (n : ℕ) (hn : n < 5) :
    (![a, b, c, d, e] : Fin 5 → α) ⟨n, hn⟩ =
      match n with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e := by
  rcases n with _ | _ | _ | _ | _ | n <;> first | rfl | omega

private theorem fin6_0 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 0 = a := rfl
private theorem fin6_1 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 1 = b := rfl
private theorem fin6_2 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 2 = c := rfl
private theorem fin6_3 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 3 = d := rfl
private theorem fin6_4 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 4 = e := rfl
private theorem fin6_5 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

private theorem sa5 (j : Fin 5) (k : Fin 4) :
    j.succAbove k = if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩ := by
  fin_cases j <;> fin_cases k <;> decide

private theorem sa4 (j : Fin 4) (k : Fin 3) :
    j.succAbove k = if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩ := by
  fin_cases j <;> fin_cases k <;> decide

/-- Index `0..19` of an increasing triple `(a, b, c)` in `Fin 6` (lexicographic). -/
def triIdx6 (a b c : Fin 6) : ℕ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 0  | 0, 1, 3 => 1  | 0, 1, 4 => 2  | 0, 1, 5 => 3
  | 0, 2, 3 => 4  | 0, 2, 4 => 5  | 0, 2, 5 => 6  | 0, 3, 4 => 7
  | 0, 3, 5 => 8  | 0, 4, 5 => 9  | 1, 2, 3 => 10 | 1, 2, 4 => 11
  | 1, 2, 5 => 12 | 1, 3, 4 => 13 | 1, 3, 5 => 14 | 1, 4, 5 => 15
  | 2, 3, 4 => 16 | 2, 3, 5 => 17 | 2, 4, 5 => 18 | 3, 4, 5 => 19
  | _, _, _ => 0

/-- Alternating sign function decoded from a 20-bit mask (`bit k = 1` iff triple `k` has sign `+1`). -/
def chi6OfMask (mask : ℕ) (a b c : Fin 6) : ℤ :=
  if a = b ∨ a = c ∨ b = c then 0
  else
    let bit (i j k : Fin 6) : ℤ := if (mask >>> triIdx6 i j k) &&& 1 == 1 then 1 else -1
    if a < b then
      if b < c then bit a b c
      else if a < c then -(bit a c b)
      else bit c a b
    else
      if a < c then -(bit b a c)
      else if b < c then bit b c a
      else -(bit c b a)

/-- Exact integer 2D orientation determinant. -/
def detInt (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Coerce an integer configuration `Fin N → ℤ × ℤ` to `Fin N → Pt2`. -/
def ptsOfInt {N : ℕ} (P : Fin N → ℤ × ℤ) : Fin N → Pt2 :=
  fun i => (((P i).1 : ℝ), ((P i).2 : ℝ))

theorem orientDet_ptsOfInt {N : ℕ} (P : Fin N → ℤ × ℤ) (i j k : Fin N) :
    orientDet (ptsOfInt P i) (ptsOfInt P j) (ptsOfInt P k) = (detInt (P i) (P j) (P k) : ℝ) := by
  unfold orientDet ptsOfInt detInt; push_cast; ring

theorem isConfig_ptsOfInt_ge3 {N : ℕ} (hN : 3 ≤ N) (P : Fin N → ℤ × ℤ)
    (hdet : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → detInt (P i) (P j) (P k) ≠ 0) :
    IsConfig (ptsOfInt P) := by
  refine ⟨fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · by_contra hne
    have hex : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
      have hlt : ({i, j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
        have h2 : ({i, j} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨k, _, hk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.1, hk.2⟩
    rcases hex with ⟨k, hki, hkj⟩
    have hd := hdet i j k hne hki.symm hkj.symm
    have hd0 : orientDet (ptsOfInt P i) (ptsOfInt P j) (ptsOfInt P k) = 0 := by
      rw [hij]; unfold orientDet; ring
    rw [orientDet_ptsOfInt] at hd0
    exact hd (Int.cast_eq_zero.mp hd0)
  · rw [orientDet_ptsOfInt]
    exact Int.cast_ne_zero.mpr (hdet i j k hij hik hjk)

theorem chirotopeOf_ptsOfInt_eq_mask6 (P : Fin 6 → ℤ × ℤ) (mask : ℕ)
    (hmatch : ∀ i j k : Fin 6,
      (let d := detInt (P i) (P j) (P k); if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0) =
      chi6OfMask mask i j k) :
    chirotopeOf (ptsOfInt P) = chi6OfMask mask := by
  funext i j k
  rw [← hmatch i j k]
  unfold chirotopeOf signR
  rw [orientDet_ptsOfInt]
  have hlt1 : (0 : ℝ) < (detInt (P i) (P j) (P k) : ℝ) ↔ 0 < detInt (P i) (P j) (P k) := by
    exact_mod_cast Iff.rfl
  have hlt2 : (detInt (P i) (P j) (P k) : ℝ) < 0 ↔ detInt (P i) (P j) (P k) < 0 := by
    exact_mod_cast Iff.rfl
  by_cases h1 : 0 < detInt (P i) (P j) (P k)
  · rw [if_pos (hlt1.mpr h1), if_pos h1]
  · rw [if_neg (mt hlt1.mp h1), if_neg h1]
    by_cases h2 : detInt (P i) (P j) (P k) < 0
    · rw [if_pos (hlt2.mpr h2), if_pos h2]
    · rw [if_neg (mt hlt2.mp h2), if_neg h2]

def P_pin_plus_int : Fin 6 → ℤ × ℤ :=
  ![(3, 1), (-2, 4), (-3, 5), (-6, -5), (-4, -1), (6, 1)]

def P_pin_minus_int : Fin 6 → ℤ × ℤ :=
  ![(-1, -5), (-6, 1), (-1, 0), (5, 4), (6, 5), (1, -1)]

def Delta_pin_int : Fin 6 → ℤ × ℤ :=
  ![(3, 1), (-5, 4), (-11, 5), (-14, -9), (-6, 2), (6, 0)]

def D'_pin_int : Fin 6 → ℤ × ℤ :=
  ![(3, 1), (-1, -2), (-4, -3), (1, -4), (4, -2), (-2, 1)]

def key6_P : ℕ := 519990
def key6_M : ℕ := 77568
def key6_Delta : ℕ := 524151
def key6_Dprime : ℕ := 1043638

theorem P_pin_plus_eq_int : P_pin_plus = ptsOfInt P_pin_plus_int := by
  funext i; fin_cases i <;> simp [P_pin_plus, P_pin_plus_int, ptsOfInt]

theorem P_pin_minus_eq_int : P_pin_minus = ptsOfInt P_pin_minus_int := by
  funext i; fin_cases i <;> simp [P_pin_minus, P_pin_minus_int, ptsOfInt]

theorem Delta_pin_eq_int : Delta_pin = ptsOfInt Delta_pin_int := by
  funext i; fin_cases i <;> simp [Delta_pin, Delta_pin_int, ptsOfInt]

theorem D'_pin_eq_int : D'_pin = ptsOfInt D'_pin_int := by
  funext i; fin_cases i <;> simp [D'_pin, D'_pin_int, ptsOfInt]

theorem isConfig_P_pin_plus : IsConfig P_pin_plus := by
  rw [P_pin_plus_eq_int]; exact isConfig_ptsOfInt_ge3 (by decide) P_pin_plus_int (by decide)

theorem isConfig_P_pin_minus : IsConfig P_pin_minus := by
  rw [P_pin_minus_eq_int]; exact isConfig_ptsOfInt_ge3 (by decide) P_pin_minus_int (by decide)

theorem isConfig_Delta_pin : IsConfig Delta_pin := by
  rw [Delta_pin_eq_int]; exact isConfig_ptsOfInt_ge3 (by decide) Delta_pin_int (by decide)

theorem isConfig_D'_pin : IsConfig D'_pin := by
  rw [D'_pin_eq_int]; exact isConfig_ptsOfInt_ge3 (by decide) D'_pin_int (by decide)

theorem chirotopeOf_P_pin_plus : chirotopeOf P_pin_plus = chi6OfMask key6_P := by
  rw [P_pin_plus_eq_int]; exact chirotopeOf_ptsOfInt_eq_mask6 P_pin_plus_int key6_P (by decide)

theorem chirotopeOf_P_pin_minus : chirotopeOf P_pin_minus = chi6OfMask key6_M := by
  rw [P_pin_minus_eq_int]; exact chirotopeOf_ptsOfInt_eq_mask6 P_pin_minus_int key6_M (by decide)

theorem chirotopeOf_Delta_pin : chirotopeOf Delta_pin = chi6OfMask key6_Delta := by
  rw [Delta_pin_eq_int]; exact chirotopeOf_ptsOfInt_eq_mask6 Delta_pin_int key6_Delta (by decide)

theorem chirotopeOf_D'_pin : chirotopeOf D'_pin = chi6OfMask key6_Dprime := by
  rw [D'_pin_eq_int]; exact chirotopeOf_ptsOfInt_eq_mask6 D'_pin_int key6_Dprime (by decide)

/-! ### 2. Part (o): Chirotope Fibre `{χP, χM}`, Flip-Freeness, and Hulls -/

/-- Build the 20-bit chirotope mask agreeing with `key6_P` on all 12 block triples and using
bits `0..7` of `t : Fin 256` on the 8 transversal triples. -/
def pinTransMask (t : Fin 256) : ℕ :=
  key6_M |||
  (if (t.val >>> 0) &&& 1 == 1 then (1 <<< 1) else 0) |||
  (if (t.val >>> 1) &&& 1 == 1 then (1 <<< 2) else 0) |||
  (if (t.val >>> 2) &&& 1 == 1 then (1 <<< 4) else 0) |||
  (if (t.val >>> 3) &&& 1 == 1 then (1 <<< 5) else 0) |||
  (if (t.val >>> 4) &&& 1 == 1 then (1 <<< 14) else 0) |||
  (if (t.val >>> 5) &&& 1 == 1 then (1 <<< 15) else 0) |||
  (if (t.val >>> 6) &&& 1 == 1 then (1 <<< 17) else 0) |||
  (if (t.val >>> 7) &&& 1 == 1 then (1 <<< 18) else 0)

private def checkPinTransOne (t : Fin 256) : Bool :=
  let m := pinTransMask t
  let chi := chi6OfMask m
  let chiP := chi6OfMask key6_P
  let sameRad := (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
    (List.finRange 6).all fun k =>
    (List.finRange 6).all fun l =>
      if i == j || i == k || i == l || !(j < k) || !(k < l) then true
      else decide (0 < chi i j k + chi i k l + chi i l j) ==
           decide (0 < chiP i j k + chiP i k l + chiP i l j)
  let passP4 := (List.finRange 6).all fun a =>
    (List.finRange 6).all fun b =>
    (List.finRange 6).all fun c =>
    (List.finRange 6).all fun d =>
      if !(a < b) || !(b < c) || !(c < d) then true
      else !(chi b c d == -chi a c d && chi b c d == chi a b d && chi b c d == -chi a b c)
  if sameRad && passP4 then (t.val == 0 || t.val == 255) else true

private theorem checkPinTrans256_all (hi lo : Fin 16) :
    checkPinTransOne ⟨hi.val * 16 + lo.val, by omega⟩ = true := by
  revert hi lo; decide

private theorem checkPinTransOne_true (t : Fin 256) : checkPinTransOne t = true := by
  have h := checkPinTrans256_all ⟨t.val / 16, by omega⟩ ⟨t.val % 16, by omega⟩
  have heq : (⟨t.val / 16 * 16 + t.val % 16, by omega⟩ : Fin 256) = t := Fin.ext (by dsimp; omega)
  rwa [heq] at h

theorem pinTransMask_255 : pinTransMask ⟨255, by decide⟩ = key6_P := by decide
theorem pinTransMask_0 : pinTransMask ⟨0, by decide⟩ = key6_M := by decide

theorem chi6OfMask_isAltSign (mask : ℕ) : IsAltSign (chi6OfMask mask) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hab hac hbc
    unfold chi6OfMask
    simp only [hab, hac, hbc, or_self, ↓reduceIte]
    split_ifs <;> simp
  · intro a b c
    unfold chi6OfMask
    by_cases h : a = b ∨ a = c ∨ b = c
    · have h' : b = a ∨ b = c ∨ a = c := by rcases h with rfl | rfl | rfl <;> simp
      simp [h, h']
    · have h' : ¬ (b = a ∨ b = c ∨ a = c) := fun h1 => h (by rcases h1 with rfl | rfl | rfl <;> simp)
      simp only [h, h', ↓reduceIte]
      have hab : a ≠ b := fun he => h (Or.inl he)
      have hac : a ≠ c := fun he => h (Or.inr (Or.inl he))
      have hbc : b ≠ c := fun he => h (Or.inr (Or.inr he))
      rcases lt_or_gt_of_ne hab with c1 | c1 <;>
      rcases lt_or_gt_of_ne hac with c2 | c2 <;>
      rcases lt_or_gt_of_ne hbc with c3 | c3 <;>
      first
      | exact absurd (lt_trans c1 c3) (not_lt_of_gt c2)
      | exact absurd (lt_trans c3 c1) (not_lt_of_gt c2)
      | simp [c1, c2, c3, not_lt_of_gt c1, not_lt_of_gt c2, not_lt_of_gt c3]
  · intro a b c
    unfold chi6OfMask
    by_cases h : a = b ∨ a = c ∨ b = c
    · have h' : a = c ∨ a = b ∨ c = b := by rcases h with rfl | rfl | rfl <;> simp
      simp [h, h']
    · have h' : ¬ (a = c ∨ a = b ∨ c = b) := fun h1 => h (by rcases h1 with rfl | rfl | rfl <;> simp)
      simp only [h, h', ↓reduceIte]
      have hab : a ≠ b := fun he => h (Or.inl he)
      have hac : a ≠ c := fun he => h (Or.inr (Or.inl he))
      have hbc : b ≠ c := fun he => h (Or.inr (Or.inr he))
      rcases lt_or_gt_of_ne hab with c1 | c1 <;>
      rcases lt_or_gt_of_ne hac with c2 | c2 <;>
      rcases lt_or_gt_of_ne hbc with c3 | c3 <;>
      first
      | exact absurd (lt_trans c1 c3) (not_lt_of_gt c2)
      | exact absurd (lt_trans c3 c1) (not_lt_of_gt c2)
      | simp [c1, c2, c3, not_lt_of_gt c1, not_lt_of_gt c2, not_lt_of_gt c3]

private theorem pinTransMask_bit_hi_lo (hi lo : Fin 16) (k : Fin 20) :
    let u : Fin 256 := ⟨hi.val * 16 + lo.val, by omega⟩
    ((pinTransMask u >>> k.val) &&& 1 == 1) =
      match k.val with
      | 1  => ((u.val >>> 0) &&& 1 == 1)
      | 2  => ((u.val >>> 1) &&& 1 == 1)
      | 4  => ((u.val >>> 2) &&& 1 == 1)
      | 5  => ((u.val >>> 3) &&& 1 == 1)
      | 14 => ((u.val >>> 4) &&& 1 == 1)
      | 15 => ((u.val >>> 5) &&& 1 == 1)
      | 17 => ((u.val >>> 6) &&& 1 == 1)
      | 18 => ((u.val >>> 7) &&& 1 == 1)
      | _  => ((key6_P >>> k.val) &&& 1 == 1) := by
  revert hi lo k; decide

private theorem pinTransMask_bit (u : Fin 256) (k : Fin 20) :
    ((pinTransMask u >>> k.val) &&& 1 == 1) =
      match k.val with
      | 1  => ((u.val >>> 0) &&& 1 == 1)
      | 2  => ((u.val >>> 1) &&& 1 == 1)
      | 4  => ((u.val >>> 2) &&& 1 == 1)
      | 5  => ((u.val >>> 3) &&& 1 == 1)
      | 14 => ((u.val >>> 4) &&& 1 == 1)
      | 15 => ((u.val >>> 5) &&& 1 == 1)
      | 17 => ((u.val >>> 6) &&& 1 == 1)
      | 18 => ((u.val >>> 7) &&& 1 == 1)
      | _  => ((key6_P >>> k.val) &&& 1 == 1) := by
  have h := pinTransMask_bit_hi_lo ⟨u.val / 16, by omega⟩ ⟨u.val % 16, by omega⟩ k
  have heq : (⟨u.val / 16 * 16 + u.val % 16, by omega⟩ : Fin 256) = u := Fin.ext (by dsimp; omega)
  have hval : u.val / 16 * 16 + u.val % 16 = u.val := by omega
  dsimp only at h
  rwa [heq, hval] at h

theorem P_pin_minus_mem_E_pin : P_pin_minus ∈ E_pin := by
  refine ⟨isConfig_P_pin_minus, ?_⟩
  rw [sameRadialSystem_iff_majority isConfig_P_pin_plus isConfig_P_pin_minus,
      chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus]
  decide

/-- Helper: hull vertex characterization in terms of `chi6OfMask`. -/
theorem isHullVertex_of_mask6 {P : Fin 6 → Pt2} (hP : IsConfig P) (mask : ℕ)
    (hch : chirotopeOf P = chi6OfMask mask) (i : Fin 6) :
    IsHullVertex P i ↔
      ¬ ∃ a b d : Fin 6, a ≠ i ∧ b ≠ i ∧ d ≠ i ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        chi6OfMask mask a b i = chi6OfMask mask b d i ∧
        chi6OfMask mask b d i = chi6OfMask mask d a i := by
  have h := not_isHullVertex_iff hP i
  rw [hch] at h
  rw [← not_not (a := IsHullVertex P i), h]

theorem P_pin_plus_hullVertices :
    (∀ i : Fin 6, IsHullVertex P_pin_plus i ↔ (i = 2 ∨ i = 3 ∨ i = 5)) ∧
    hullSize P_pin_plus = 3 := by
  have hiff : ∀ i : Fin 6, IsHullVertex P_pin_plus i ↔ (i = 2 ∨ i = 3 ∨ i = 5) := by
    intro i
    rw [isHullVertex_of_mask6 isConfig_P_pin_plus key6_P chirotopeOf_P_pin_plus i]
    fin_cases i <;> decide
  refine ⟨hiff, ?_⟩
  unfold hullSize
  have hfilt : (@Finset.filter (Fin 6) (fun i => IsHullVertex P_pin_plus i)
      (Classical.decPred _) Finset.univ) = {2, 3, 5} := by
    ext i; simp [hiff]
  rw [hfilt]; decide

theorem P_pin_minus_hullVertices :
    (∀ i : Fin 6, IsHullVertex P_pin_minus i ↔ (i = 0 ∨ i = 1 ∨ i = 4)) ∧
    hullSize P_pin_minus = 3 := by
  have hiff : ∀ i : Fin 6, IsHullVertex P_pin_minus i ↔ (i = 0 ∨ i = 1 ∨ i = 4) := by
    intro i
    rw [isHullVertex_of_mask6 isConfig_P_pin_minus key6_M chirotopeOf_P_pin_minus i]
    fin_cases i <;> decide
  refine ⟨hiff, ?_⟩
  unfold hullSize
  have hfilt : (@Finset.filter (Fin 6) (fun i => IsHullVertex P_pin_minus i)
      (Classical.decPred _) Finset.univ) = {0, 1, 4} := by
    ext i; simp [hiff]
  rw [hfilt]; decide

/-- Each of the three 4-point blocks of `P_pin_plus` is in convex position (`hullSize = 4`),
so every `Q ∈ E_pin` agrees with `χP` on all 12 block triples. -/
theorem E_pin_block_chirotope_eq {Q : Fin 6 → Pt2} (hQ : Q ∈ E_pin) :
    ∀ blk : Fin 4 → Fin 6,
      (blk = ![0, 1, 2, 5] ∨ blk = ![1, 2, 3, 4] ∨ blk = ![0, 3, 4, 5]) →
      ∀ i j k : Fin 4, chirotopeOf Q (blk i) (blk j) (blk k) =
        chirotopeOf P_pin_plus (blk i) (blk j) (blk k) := by
  intro blk hblk
  have hinj : Function.Injective blk := by
    rcases hblk with rfl | rfl | rfl <;> (intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢)
  have hP4 : IsConfig (P_pin_plus ∘ blk) := isConfig_comp isConfig_P_pin_plus hinj
  have hQ4 : IsConfig (Q ∘ blk) := isConfig_comp hQ.1 hinj
  have hrad4 : SameRadialSystem (P_pin_plus ∘ blk) (Q ∘ blk) :=
    sameRadialSystem_comp hQ.2 hinj
  have hhull4 : hullSize (P_pin_plus ∘ blk) = 4 := by
    have hall : ∀ i : Fin 4, IsHullVertex (P_pin_plus ∘ blk) i := by
      intro i
      have hnot := not_isHullVertex_iff hP4 i
      have hch4 : ∀ a b c : Fin 4, chirotopeOf (P_pin_plus ∘ blk) a b c =
          chi6OfMask key6_P (blk a) (blk b) (blk c) := by
        intro a b c; exact congrFun (congrFun (congrFun chirotopeOf_P_pin_plus (blk a)) (blk b)) (blk c)
      rw [← not_not (a := IsHullVertex (P_pin_plus ∘ blk) i), hnot]
      simp only [hch4]
      rcases hblk with rfl | rfl | rfl <;> fin_cases i <;> decide
    unfold hullSize
    have hfilt : (@Finset.filter (Fin 4) (fun i => IsHullVertex (P_pin_plus ∘ blk) i)
        (Classical.decPred _) Finset.univ) = Finset.univ := by
      ext i; simp [hall i]
    rw [hfilt]; decide
  have heq := convex_four_single_chirotope hP4 hQ4 hhull4 hrad4
  intro i j k
  exact congrFun (congrFun (congrFun heq i) j) k

private theorem bit_extract8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let v : ℕ :=
      (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0)
    v < 256 ∧
    (((v >>> 0) &&& 1) == 1) = b0 ∧ (((v >>> 1) &&& 1) == 1) = b1 ∧
    (((v >>> 2) &&& 1) == 1) = b2 ∧ (((v >>> 3) &&& 1) == 1) = b3 ∧
    (((v >>> 4) &&& 1) == 1) = b4 ∧ (((v >>> 5) &&& 1) == 1) = b5 ∧
    (((v >>> 6) &&& 1) == 1) = b6 ∧ (((v >>> 7) &&& 1) == 1) = b7 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

theorem classChirotopes_E_pin :
    classChirotopes E_pin = {chirotopeOf P_pin_plus, chirotopeOf P_pin_minus} := by
  ext χ
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    -- Build the Fin 256 transversal bitmask of Q
    let transTriples : Fin 8 → Fin 6 × Fin 6 × Fin 6 :=
      ![(0,1,3), (0,1,4), (0,2,3), (0,2,4), (1,3,5), (1,4,5), (2,3,5), (2,4,5)]
    let b0 := decide (chirotopeOf Q 0 1 3 = 1)
    let b1 := decide (chirotopeOf Q 0 1 4 = 1)
    let b2 := decide (chirotopeOf Q 0 2 3 = 1)
    let b3 := decide (chirotopeOf Q 0 2 4 = 1)
    let b4 := decide (chirotopeOf Q 1 3 5 = 1)
    let b5 := decide (chirotopeOf Q 1 4 5 = 1)
    let b6 := decide (chirotopeOf Q 2 3 5 = 1)
    let b7 := decide (chirotopeOf Q 2 4 5 = 1)
    let tval : ℕ :=
      (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0)
    have hbe := bit_extract8 b0 b1 b2 b3 b4 b5 b6 b7
    let t : Fin 256 := ⟨tval, hbe.1⟩
    -- Prove chirotopeOf Q = chi6OfMask (pinTransMask t)
    have hQ_alt := chirotopeOf_isAltSign hQ.1
    have hQ_blk := E_pin_block_chirotope_eq hQ
    have hQ_eq_mask : chirotopeOf Q = chi6OfMask (pinTransMask t) := by
      -- First check equality on all 20 increasing triples i < j < k
      have hbit_extract : ∀ b : Fin 8,
          ((t.val >>> b.val) &&& 1 == 1) = decide (chirotopeOf Q (transTriples b).1 (transTriples b).2.1 (transTriples b).2.2 = 1) := by
        intro b
        fin_cases b
        · exact hbe.2.1
        · exact hbe.2.2.1
        · exact hbe.2.2.2.1
        · exact hbe.2.2.2.2.1
        · exact hbe.2.2.2.2.2.1
        · exact hbe.2.2.2.2.2.2.1
        · exact hbe.2.2.2.2.2.2.2.1
        · exact hbe.2.2.2.2.2.2.2.2
      have hinc : ∀ i j k : Fin 6, i < j → j < k →
          chirotopeOf Q i j k = chi6OfMask (pinTransMask t) i j k := by
        have hblk_mask : ∀ i j k : Fin 6, i < j → j < k →
            (triIdx6 i j k ≠ 1 ∧ triIdx6 i j k ≠ 2 ∧ triIdx6 i j k ≠ 4 ∧ triIdx6 i j k ≠ 5 ∧
             triIdx6 i j k ≠ 14 ∧ triIdx6 i j k ≠ 15 ∧ triIdx6 i j k ≠ 17 ∧ triIdx6 i j k ≠ 18) →
            chi6OfMask (pinTransMask t) i j k = chi6OfMask key6_P i j k := by
          intro i j k hij hjk hnot
          have hlt20 : triIdx6 i j k < 20 := by
            revert i j k hij hjk; decide
          have hb := pinTransMask_bit t ⟨triIdx6 i j k, hlt20⟩
          have hne_or : ¬ (i = j ∨ i = k ∨ j = k) := by
            rintro (rfl | rfl | rfl)
            · exact lt_irrefl _ hij
            · exact lt_irrefl _ (hij.trans hjk)
            · exact lt_irrefl _ hjk
          have hmatch : ((pinTransMask t >>> triIdx6 i j k) &&& 1 == 1) =
              ((key6_P >>> triIdx6 i j k) &&& 1 == 1) := by
            rcases hnot with ⟨n1, n2, n4, n5, n14, n15, n17, n18⟩
            dsimp only at hb
            generalize triIdx6 i j k = idx at hb n1 n2 n4 n5 n14 n15 n17 n18
            match idx with
            | 1 => exact absurd rfl n1 | 2 => exact absurd rfl n2
            | 4 => exact absurd rfl n4 | 5 => exact absurd rfl n5
            | 14 => exact absurd rfl n14 | 15 => exact absurd rfl n15
            | 17 => exact absurd rfl n17 | 18 => exact absurd rfl n18
            | 0 | 3 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 16 | 19 | _ + 20 => exact hb
          unfold chi6OfMask
          simp only [hne_or, hij, hjk, ↓reduceIte, hmatch]
        have htr_mask : ∀ b : Fin 8,
            chi6OfMask (pinTransMask t) (transTriples b).1 (transTriples b).2.1 (transTriples b).2.2 =
              if (t.val >>> b.val) &&& 1 == 1 then 1 else -1 := by
          intro b
          fin_cases b
          · have hb := pinTransMask_bit t ⟨1, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
          · have hb := pinTransMask_bit t ⟨2, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
          · have hb := pinTransMask_bit t ⟨4, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
          · have hb := pinTransMask_bit t ⟨5, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
          · have hb := pinTransMask_bit t ⟨14, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
          · have hb := pinTransMask_bit t ⟨15, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
          · have hb := pinTransMask_bit t ⟨17, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
          · have hb := pinTransMask_bit t ⟨18, by decide⟩; unfold chi6OfMask; simpa [transTriples, triIdx6] using congrArg (fun x => if x then (1 : ℤ) else -1) hb
        have htr_eq : ∀ b : Fin 8,
            chirotopeOf Q (transTriples b).1 (transTriples b).2.1 (transTriples b).2.2 =
              chi6OfMask (pinTransMask t) (transTriples b).1 (transTriples b).2.1 (transTriples b).2.2 := by
          intro b
          rw [htr_mask b, hbit_extract b]
          have hne1 : (transTriples b).1 ≠ (transTriples b).2.1 := by fin_cases b <;> decide
          have hne2 : (transTriples b).1 ≠ (transTriples b).2.2 := by fin_cases b <;> decide
          have hne3 : (transTriples b).2.1 ≠ (transTriples b).2.2 := by fin_cases b <;> decide
          rcases hQ_alt.1 _ _ _ hne1 hne2 hne3 with h | h <;> simp [h]
        intro i j k hij hjk
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first
          | (exfalso; revert hij hjk; decide)
          | (exact htr_eq 0) | (exact htr_eq 1) | (exact htr_eq 2) | (exact htr_eq 3)
          | (exact htr_eq 4) | (exact htr_eq 5) | (exact htr_eq 6) | (exact htr_eq 7)
          | (rw [hblk_mask _ _ _ (by decide) (by decide) (by decide), ← chirotopeOf_P_pin_plus]
             first
             | exact hQ_blk ![0, 1, 2, 5] (Or.inl rfl) 0 1 2
             | exact hQ_blk ![0, 1, 2, 5] (Or.inl rfl) 0 1 3
             | exact hQ_blk ![0, 1, 2, 5] (Or.inl rfl) 0 2 3
             | exact hQ_blk ![0, 1, 2, 5] (Or.inl rfl) 1 2 3
             | exact hQ_blk ![1, 2, 3, 4] (Or.inr (Or.inl rfl)) 0 1 2
             | exact hQ_blk ![1, 2, 3, 4] (Or.inr (Or.inl rfl)) 0 1 3
             | exact hQ_blk ![1, 2, 3, 4] (Or.inr (Or.inl rfl)) 0 2 3
             | exact hQ_blk ![1, 2, 3, 4] (Or.inr (Or.inl rfl)) 1 2 3
             | exact hQ_blk ![0, 3, 4, 5] (Or.inr (Or.inr rfl)) 0 1 2
             | exact hQ_blk ![0, 3, 4, 5] (Or.inr (Or.inr rfl)) 0 1 3
             | exact hQ_blk ![0, 3, 4, 5] (Or.inr (Or.inr rfl)) 0 2 3
             | exact hQ_blk ![0, 3, 4, 5] (Or.inr (Or.inr rfl)) 1 2 3)
      -- Extend from i < j < k to all (i, j, k) via alternation
      have hmask_alt : IsAltSign (chi6OfMask (pinTransMask t)) :=
        chi6OfMask_isAltSign (pinTransMask t)
      funext a b c
      by_cases hab : a = b
      · subst hab; rw [hQ_alt.eq_zero_of_eq12, hmask_alt.eq_zero_of_eq12]
      by_cases hac : a = c
      · subst hac; rw [hQ_alt.eq_zero_of_eq13, hmask_alt.eq_zero_of_eq13]
      by_cases hbc : b = c
      · subst hbc; rw [hQ_alt.eq_zero_of_eq23, hmask_alt.eq_zero_of_eq23]
      rcases lt_or_gt_of_ne hab with h1 | h1
      · rcases lt_or_gt_of_ne hbc with h2 | h2
        · exact hinc a b c h1 h2
        · rcases lt_or_gt_of_ne hac with h3 | h3
          · have := hQ_alt.2.2 a c b; have := hmask_alt.2.2 a c b; have := hinc a c b h3 h2; omega
          · have := hQ_alt.2.1 c a b; have := hQ_alt.2.2 a c b
            have := hmask_alt.2.1 c a b; have := hmask_alt.2.2 a c b
            have := hinc c a b h3 h1; omega
      · rcases lt_or_gt_of_ne hac with h2 | h2
        · have := hQ_alt.2.1 b a c; have := hmask_alt.2.1 b a c; have := hinc b a c h1 h2; omega
        · rcases lt_or_gt_of_ne hbc with h3 | h3
          · have := hQ_alt.2.2 b c a; have := hQ_alt.2.1 b a c
            have := hmask_alt.2.2 b c a; have := hmask_alt.2.1 b a c
            have := hinc b c a h3 h2; omega
          · have := hQ_alt.2.1 c b a; have := hQ_alt.2.2 b c a; have := hQ_alt.2.1 b a c
            have := hmask_alt.2.1 c b a; have := hmask_alt.2.2 b c a; have := hmask_alt.2.1 b a c
            have := hinc c b a h3 h1; omega
    -- Apply checkPinTransOne_true to deduce t = 0 or t = 255!
    have ht_spec := checkPinTransOne_true t
    unfold checkPinTransOne at ht_spec
    have hsameRad : ((List.finRange 6).all fun i =>
        (List.finRange 6).all fun j =>
        (List.finRange 6).all fun k =>
        (List.finRange 6).all fun l =>
          if i == j || i == k || i == l || !(j < k) || !(k < l) then true
          else decide (0 < chi6OfMask (pinTransMask t) i j k +
                chi6OfMask (pinTransMask t) i k l + chi6OfMask (pinTransMask t) i l j) ==
               decide (0 < chi6OfMask key6_P i j k +
                chi6OfMask key6_P i k l + chi6OfMask key6_P i l j)) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      intro i j k l
      by_cases hcond : (i == j || i == k || i == l || !(j < k) || !(k < l)) = true
      · simp [hcond]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, decide_eq_decide]
        have hij : i ≠ j := by intro h; subst h; simp at hcond
        have hik : i ≠ k := by intro h; subst h; simp at hcond
        have hil : i ≠ l := by intro h; subst h; simp at hcond
        have hjk : j < k := by by_contra hc; simp [hc] at hcond
        have hkl : k < l := by by_contra hc; simp [hc] at hcond
        have hmaj := (sameRadialSystem_iff_majority isConfig_P_pin_plus hQ.1).mp hQ.2
          i j k l hij hik hil (ne_of_lt hjk) (ne_of_lt (hjk.trans hkl)) (ne_of_lt hkl)
        rw [chirotopeOf_P_pin_plus, hQ_eq_mask] at hmaj
        exact hmaj.symm
    have hpassP4 : ((List.finRange 6).all fun a =>
        (List.finRange 6).all fun b =>
        (List.finRange 6).all fun c =>
        (List.finRange 6).all fun d =>
          if !(a < b) || !(b < c) || !(c < d) then true
          else !(chi6OfMask (pinTransMask t) b c d == -chi6OfMask (pinTransMask t) a c d &&
                 chi6OfMask (pinTransMask t) b c d == chi6OfMask (pinTransMask t) a b d &&
                 chi6OfMask (pinTransMask t) b c d == -chi6OfMask (pinTransMask t) a b c)) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      intro a b c d
      by_cases hcond : (!(a < b) || !(b < c) || !(c < d)) = true
      · simp [hcond]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        have hab : a < b := by by_contra hc; simp [hc] at hcond
        have hbc : b < c := by by_contra hc; simp [hc] at hcond
        have hcd : c < d := by by_contra hc; simp [hc] at hcond
        by_contra hc; push Not at hc
        rw [← hQ_eq_mask] at hc
        exact hQ.1.chirotope_P4 a b c d (ne_of_lt hab) (ne_of_lt (hab.trans hbc))
          (ne_of_lt (hab.trans (hbc.trans hcd))) (ne_of_lt hbc)
          (ne_of_lt (hbc.trans hcd)) (ne_of_lt hcd) ⟨hc.1.1, hc.1.2, hc.2⟩
    dsimp only at ht_spec
    rw [hsameRad, hpassP4] at ht_spec
    simp only [Bool.and_self, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at ht_spec
    rcases ht_spec with ht0 | ht255
    · right
      have ht_eq : t = ⟨0, by decide⟩ := Fin.ext ht0
      rw [hQ_eq_mask, ht_eq, pinTransMask_0, ← chirotopeOf_P_pin_minus]; rfl
    · left
      have ht_eq : t = ⟨255, by decide⟩ := Fin.ext ht255
      rw [hQ_eq_mask, ht_eq, pinTransMask_255, ← chirotopeOf_P_pin_plus]
  · rintro (rfl | rfl)
    · exact ⟨P_pin_plus, ⟨isConfig_P_pin_plus, sameRadialSystem_refl P_pin_plus⟩, rfl⟩
    · exact ⟨P_pin_minus, P_pin_minus_mem_E_pin, rfl⟩

theorem E_pin_not_hasOneEdgeFlip : ¬ HasOneEdgeFlip E_pin := by
  rintro ⟨P, hP, P', hP', u, v, huv, hflip⟩
  have h1 : chirotopeOf P ∈ ({chirotopeOf P_pin_plus, chirotopeOf P_pin_minus} : Set _) := by
    rw [← classChirotopes_E_pin]; exact ⟨P, hP, rfl⟩
  have h2 : chirotopeOf P' ∈ ({chirotopeOf P_pin_plus, chirotopeOf P_pin_minus} : Set _) := by
    rw [← classChirotopes_E_pin]; exact ⟨P', hP', rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  have hno_same : ∀ χ : Fin 6 → Fin 6 → Fin 6 → ℤ, IsAltSign χ →
      ¬ (∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
        if (u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z) then χ x y z = -χ x y z else χ x y z = χ x y z) := by
    intro χ hχ hf
    have hex : ∃ w : Fin 6, w ≠ u ∧ w ≠ v := by
      have hlt : ({u, v} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
        have h2 : ({u, v} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, _, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    rcases hex with ⟨w, hwu, hwv⟩
    have h := hf u v w huv hwu.symm hwv.symm
    simp only [true_or, or_true, and_self, ↓reduceIte] at h
    rcases hχ.1 u v w huv hwu.symm hwv.symm with hs | hs <;> omega
  have hno_diff : ∀ a b : Fin 6, a ≠ b →
      ¬ (∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
        if (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)
        then chi6OfMask key6_M x y z = -chi6OfMask key6_P x y z
        else chi6OfMask key6_M x y z = chi6OfMask key6_P x y z) := by decide
  have hno_diff' : ∀ a b : Fin 6, a ≠ b →
      ¬ (∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
        if (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)
        then chi6OfMask key6_P x y z = -chi6OfMask key6_M x y z
        else chi6OfMask key6_P x y z = chi6OfMask key6_M x y z) := by decide
  rcases h1 with hP1 | hP1 <;> rcases h2 with hP2 | hP2
  · rw [hP1, hP2] at hflip
    exact hno_same _ (chirotopeOf_isAltSign isConfig_P_pin_plus) hflip
  · rw [hP1, hP2, chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus] at hflip
    exact hno_diff u v huv hflip
  · rw [hP1, hP2, chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus] at hflip
    exact hno_diff' u v huv hflip
  · rw [hP1, hP2] at hflip
    exact hno_same _ (chirotopeOf_isAltSign isConfig_P_pin_minus) hflip

/-! ### 3. Lemma K: The Kawasaki Relation -/

/-- **Lemma K (Kawasaki relation):** If `P` is a configuration on `Fin 6` whose chirotope has
constant sign on all 4 triples `(x, y, z)` (`y ∈ {y0, y1}`, `z ∈ {z0, z1}`), then `θ(P)`
satisfies the Kawasaki relation `θ_x(y0, z0) - θ_x(y0, z1) + θ_x(y1, z1) - θ_x(y1, z0) = 0`. -/
theorem kawasaki_of_const_sign {P : Fin 6 → Pt2} (hP : IsConfig P)
    {x y0 y1 z0 z1 : Fin 6}
    (hxy0 : x ≠ y0) (hxy1 : x ≠ y1) (hxz0 : x ≠ z0) (hxz1 : x ≠ z1)
    (hy0z0 : y0 ≠ z0) (hy0z1 : y0 ≠ z1) (hy1z0 : y1 ≠ z0) (hy1z1 : y1 ≠ z1)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hc00 : chirotopeOf P x y0 z0 = s)
    (hc01 : chirotopeOf P x y0 z1 = s)
    (hc10 : chirotopeOf P x y1 z0 = s)
    (hc11 : chirotopeOf P x y1 z1 = s) :
    SatisfiesKawasaki (angleVec P) x y0 y1 z0 z1 := by
  unfold SatisfiesKawasaki
  rw [slotVal_angleVec P hxy0 hxz0 hy0z0, slotVal_angleVec P hxy0 hxz1 hy0z1,
      slotVal_angleVec P hxy1 hxz1 hy1z1, slotVal_angleVec P hxy1 hxz0 hy1z0]
  -- Four outgoing ray vectors from P x
  let vy0 : ℂ := toC (P y0) - toC (P x)
  let vy1 : ℂ := toC (P y1) - toC (P x)
  let vz0 : ℂ := toC (P z0) - toC (P x)
  let vz1 : ℂ := toC (P z1) - toC (P x)
  have hvy0 : vy0 ≠ 0 := toC_sub_ne_zero (fun h => hxy0 (hP.1 h))
  have hvy1 : vy1 ≠ 0 := toC_sub_ne_zero (fun h => hxy1 (hP.1 h))
  have hvz0 : vz0 ≠ 0 := toC_sub_ne_zero (fun h => hxz0 (hP.1 h))
  have hvz1 : vz1 ≠ 0 := toC_sub_ne_zero (fun h => hxz1 (hP.1 h))
  -- Signed angle identities around P x
  have ha00 : Complex.arg (vz0 / vy0) = (s : ℝ) * angle2 (P x) (P y0) (P z0) := by
    have h := arg_div_eq_signed_angle (hP.2 x y0 z0 hxy0 hxz0 hy0z0)
    have hch : signR (orientDet (P x) (P y0) (P z0)) = s := hc00
    rwa [hch] at h
  have ha10 : Complex.arg (vy1 / vz0) = -(s : ℝ) * angle2 (P x) (P y1) (P z0) := by
    have h := arg_div_eq_signed_angle (hP.2 x z0 y1 hxz0 hxy1 hy1z0.symm)
    have hch : signR (orientDet (P x) (P z0) (P y1)) = -s := by
      have : chirotopeOf P x z0 y1 = -chirotopeOf P x y1 z0 := chirotopeOf_swap23 P x y1 z0
      rw [hc10] at this; exact this
    have hsym : angle2 (P x) (P z0) (P y1) = angle2 (P x) (P y1) (P z0) := by
      unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P z0) (P y1)]; congr 1; ring
    rw [hch, hsym] at h; push_cast at h; linarith
  have ha11 : Complex.arg (vz1 / vy1) = (s : ℝ) * angle2 (P x) (P y1) (P z1) := by
    have h := arg_div_eq_signed_angle (hP.2 x y1 z1 hxy1 hxz1 hy1z1)
    have hch : signR (orientDet (P x) (P y1) (P z1)) = s := hc11
    rwa [hch] at h
  have ha01 : Complex.arg (vy0 / vz1) = -(s : ℝ) * angle2 (P x) (P y0) (P z1) := by
    have h := arg_div_eq_signed_angle (hP.2 x z1 y0 hxz1 hxy0 hy0z1.symm)
    have hch : signR (orientDet (P x) (P z1) (P y0)) = -s := by
      have : chirotopeOf P x z1 y0 = -chirotopeOf P x y0 z1 := chirotopeOf_swap23 P x y0 z1
      rw [hc01] at this; exact this
    have hsym : angle2 (P x) (P z1) (P y0) = angle2 (P x) (P y0) (P z1) := by
      unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P z1) (P y0)]; congr 1; ring
    rw [hch, hsym] at h; push_cast at h; linarith
  -- Telescope around x modulo 2π
  rcases arg_div_mod_two_pi hvy0 hvz0 with ⟨k1, hk1⟩
  rcases arg_div_mod_two_pi hvz0 hvy1 with ⟨k2, hk2⟩
  rcases arg_div_mod_two_pi hvy1 hvz1 with ⟨k3, hk3⟩
  rcases arg_div_mod_two_pi hvz1 hvy0 with ⟨k4, hk4⟩
  have hsum_mod : (s : ℝ) * (angle2 (P x) (P y0) (P z0) - angle2 (P x) (P y0) (P z1) +
      angle2 (P x) (P y1) (P z1) - angle2 (P x) (P y1) (P z0)) =
      ((k1 + k2 + k3 + k4 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linear_combination -(ha00 + ha10 + ha11 + ha01) + hk1 + hk2 + hk3 + hk4
  have hb00 := angle2_bounds_of_det_ne_zero (hP.2 x y0 z0 hxy0 hxz0 hy0z0)
  have hb01 := angle2_bounds_of_det_ne_zero (hP.2 x y0 z1 hxy0 hxz1 hy0z1)
  have hb11 := angle2_bounds_of_det_ne_zero (hP.2 x y1 z1 hxy1 hxz1 hy1z1)
  have hb10 := angle2_bounds_of_det_ne_zero (hP.2 x y1 z0 hxy1 hxz0 hy1z0)
  set Δ := angle2 (P x) (P y0) (P z0) - angle2 (P x) (P y0) (P z1) +
      angle2 (P x) (P y1) (P z1) - angle2 (P x) (P y1) (P z0)
  have hΔ_lo : -(2 * Real.pi) < Δ := by dsimp only [Δ]; linarith
  have hΔ_hi : Δ < 2 * Real.pi := by dsimp only [Δ]; linarith
  set m : ℤ := k1 + k2 + k3 + k4
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm0 : m = 0 := by
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hsum_mod
      have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have h2 : (m : ℝ) < (1 : ℝ) := by nlinarith
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hsum_mod
      have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have h2 : (m : ℝ) < (1 : ℝ) := by nlinarith
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
  rw [hm0, Int.cast_zero, zero_mul] at hsum_mod
  rcases hs with rfl | rfl <;> (simp at hsum_mod; linarith)

/-- Applying Lemma K at all 6 nodes for any configuration with constant transversal sign `σ`. -/
theorem all_kawasaki_of_const_transversal {P : Fin 6 → Pt2} (hP : IsConfig P)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (htrans : ∀ a ∈ ({0, 5} : Finset (Fin 6)), ∀ b ∈ ({1, 2} : Finset (Fin 6)),
      ∀ c ∈ ({3, 4} : Finset (Fin 6)), chirotopeOf P a b c = σ) :
    SatisfiesKawasaki (angleVec P) 0 1 2 3 4 ∧
    SatisfiesKawasaki (angleVec P) 1 0 5 3 4 ∧
    SatisfiesKawasaki (angleVec P) 2 0 5 3 4 ∧
    SatisfiesKawasaki (angleVec P) 3 0 5 1 2 ∧
    SatisfiesKawasaki (angleVec P) 4 0 5 1 2 ∧
    SatisfiesKawasaki (angleVec P) 5 1 2 3 4 := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have htr : ∀ a b c : Fin 6, (a = 0 ∨ a = 5) → (b = 1 ∨ b = 2) → (c = 3 ∨ c = 4) →
      chirotopeOf P a b c = σ := by
    intro a b c ha hb hc
    exact htrans a (by simp [ha]) b (by simp [hb]) c (by simp [hc])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact kawasaki_of_const_sign hP (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) σ hσ
      (htr 0 1 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
      (htr 0 1 4 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))
      (htr 0 2 3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
      (htr 0 2 4 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
  · exact kawasaki_of_const_sign hP (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (-σ) hσ'
      (by rw [chirotopeOf_swap12, htr 0 1 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)])
      (by rw [chirotopeOf_swap12, htr 0 1 4 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)])
      (by rw [chirotopeOf_swap12, htr 5 1 3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)])
      (by rw [chirotopeOf_swap12, htr 5 1 4 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)])
  · exact kawasaki_of_const_sign hP (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (-σ) hσ'
      (by rw [chirotopeOf_swap12, htr 0 2 3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)])
      (by rw [chirotopeOf_swap12, htr 0 2 4 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)])
      (by rw [chirotopeOf_swap12, htr 5 2 3 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)])
      (by rw [chirotopeOf_swap12, htr 5 2 4 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)])
  · exact kawasaki_of_const_sign hP (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) σ hσ
      (by rw [← chirotopeOf_cyc, htr 0 1 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)])
      (by rw [← chirotopeOf_cyc, htr 0 2 3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)])
      (by rw [← chirotopeOf_cyc, htr 5 1 3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)])
      (by rw [← chirotopeOf_cyc, htr 5 2 3 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)])
  · exact kawasaki_of_const_sign hP (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) σ hσ
      (by rw [← chirotopeOf_cyc, htr 0 1 4 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)])
      (by rw [← chirotopeOf_cyc, htr 0 2 4 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)])
      (by rw [← chirotopeOf_cyc, htr 5 1 4 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)])
      (by rw [← chirotopeOf_cyc, htr 5 2 4 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)])
  · exact kawasaki_of_const_sign hP (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) σ hσ
      (htr 5 1 3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
      (htr 5 1 4 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))
      (htr 5 2 3 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
      (htr 5 2 4 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))

/-! ### 4. Part (a): Linear Algebra of `E_pin` (`34 + 26 = 60`, `rotSet` rank `25`, `ellPin`) -/

set_option maxHeartbeats 1200000 in
/-- Row-wise characterization of `eqMatrixPin.mulVec θ = eqRhsPin`. -/
theorem eqMatrixPin_mulVec_iff (θ : AngleVec 6) :
    eqMatrixPin.mulVec θ = eqRhsPin ↔
      (SatisfiesT θ ∧
       (∀ r : Fin 12,
          let blockNodes : Fin 12 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
            ![(0,1,2,5), (1,0,2,5), (2,0,1,5), (5,0,1,2),
              (1,2,3,4), (2,1,3,4), (3,1,2,4), (4,1,2,3),
              (0,3,4,5), (3,0,4,5), (4,0,3,5), (5,0,3,4)]
          let (a, j, k, l) := blockNodes r
          let χE := chirotopeOf P_pin_plus
          (χE a j k : ℝ) * slotVal θ a j k +
          (χE a k l : ℝ) * slotVal θ a k l +
          (χE a l j : ℝ) * slotVal θ a l j = sRhs (χE a j k) (χE a k l) (χE a l j)) ∧
       SatisfiesKawasaki θ 0 1 2 3 4 ∧
       SatisfiesKawasaki θ 1 0 5 3 4 ∧
       SatisfiesKawasaki θ 2 0 5 3 4 ∧
       SatisfiesKawasaki θ 3 0 5 1 2 ∧
       SatisfiesKawasaki θ 4 0 5 1 2 ∧
       SatisfiesKawasaki θ 5 1 2 3 4) := by
  have hrow_T : ∀ r : Fin 20,
      let triples : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
        ![(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3),
          (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
          (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
          (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5)]
      let (i, j, k) := triples r
      eqMatrixPin.mulVec θ ⟨r.val, by omega⟩ =
        slotVal θ i j k + slotVal θ j i k + slotVal θ k i j := by
    intro r
    have hr1 : r.val < 20 := r.isLt
    unfold Matrix.mulVec dotProduct eqMatrixPin
    simp only [Matrix.of_apply, hr1, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
    fin_cases r <;>
      (dsimp only; rw [sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide)])
  have hrow_B : ∀ r : Fin 12,
      let blockNodes : Fin 12 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
        ![(0,1,2,5), (1,0,2,5), (2,0,1,5), (5,0,1,2),
          (1,2,3,4), (2,1,3,4), (3,1,2,4), (4,1,2,3),
          (0,3,4,5), (3,0,4,5), (4,0,3,5), (5,0,3,4)]
      let (a, j, k, l) := blockNodes r
      let χE := chirotopeOf P_pin_plus
      eqMatrixPin.mulVec θ ⟨r.val + 20, by omega⟩ =
        (χE a j k : ℝ) * slotVal θ a j k +
        (χE a k l : ℝ) * slotVal θ a k l +
        (χE a l j : ℝ) * slotVal θ a l j := by
    intro r
    have hr1 : ¬ (r.val + 20 < 20) := by omega
    have hr2 : r.val + 20 < 32 := by omega
    unfold Matrix.mulVec dotProduct eqMatrixPin
    simp only [Matrix.of_apply, hr1, hr2, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    fin_cases r <;>
      (dsimp only; rw [sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide)])
  have hrow_K : ∀ r : Fin 6,
      let kawNodes : Fin 6 → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
        ![(0,1,2,3,4), (1,0,5,3,4), (2,0,5,3,4),
          (3,0,5,1,2), (4,0,5,1,2), (5,1,2,3,4)]
      let (x, y0, y1, z0, z1) := kawNodes r
      eqMatrixPin.mulVec θ ⟨r.val + 32, by omega⟩ =
        slotVal θ x y0 z0 - slotVal θ x y0 z1 + slotVal θ x y1 z1 - slotVal θ x y1 z0 := by
    intro r
    have hr1 : ¬ (r.val + 32 < 20) := by omega
    have hr2 : ¬ (r.val + 32 < 32) := by omega
    unfold Matrix.mulVec dotProduct eqMatrixPin
    simp only [Matrix.of_apply, hr1, hr2, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
      sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    fin_cases r <;>
      (dsimp only; rw [sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide)])
  constructor
  · intro heq
    have hT_inc : ∀ i j k : Fin 6, i < j → j < k →
        slotVal θ i j k + slotVal θ j i k + slotVal θ k i j = Real.pi := by
      intro i j k hij hjk
      have hget : ∀ r : Fin 20,
          let triples : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
            ![(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3),
              (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
              (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
              (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5)]
          let (a, b, c) := triples r
          slotVal θ a b c + slotVal θ b a c + slotVal θ c a b = Real.pi := by
        intro r
        have hr := congrFun heq ⟨r.val, by omega⟩
        rw [hrow_T r] at hr
        unfold eqRhsPin at hr; simp only [r.isLt, ↓reduceDIte] at hr; exact hr
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | (exfalso; revert hij hjk; decide)
              | exact hget 0  | exact hget 1  | exact hget 2  | exact hget 3  | exact hget 4
              | exact hget 5  | exact hget 6  | exact hget 7  | exact hget 8  | exact hget 9
              | exact hget 10 | exact hget 11 | exact hget 12 | exact hget 13 | exact hget 14
              | exact hget 15 | exact hget 16 | exact hget 17 | exact hget 18 | exact hget 19
    have hT : SatisfiesT θ := by
      have hsw12 : ∀ a b c : Fin 6,
          slotVal θ b a c + slotVal θ a b c + slotVal θ c b a =
            slotVal θ a b c + slotVal θ b a c + slotVal θ c a b := by
        intro a b c; rw [slotVal_symm θ c b a]; ring
      have hsw23 : ∀ a b c : Fin 6,
          slotVal θ a c b + slotVal θ c a b + slotVal θ b a c =
            slotVal θ a b c + slotVal θ b a c + slotVal θ c a b := by
        intro a b c; rw [slotVal_symm θ a c b]; ring
      intro i j k hij hik hjk
      rcases lt_or_gt_of_ne hij with c1 | c1
      · rcases lt_or_gt_of_ne hjk with c2 | c2
        · exact hT_inc i j k c1 c2
        · rcases lt_or_gt_of_ne hik with c3 | c3
          · rw [← hsw23 i j k]; exact hT_inc i k j c3 c2
          · rw [← hsw23 i j k, ← hsw12 i k j]; exact hT_inc k i j c3 c1
      · rcases lt_or_gt_of_ne hik with c3 | c3
        · rw [← hsw12 i j k]; exact hT_inc j i k c1 c3
        · rcases lt_or_gt_of_ne hjk with c2 | c2
          · rw [← hsw12 i j k, ← hsw23 j i k]; exact hT_inc j k i c2 c3
          · rw [← hsw12 i j k, ← hsw23 j i k, ← hsw12 j k i]; exact hT_inc k j i c2 c1
    have hB : ∀ r : Fin 12, _ := fun r => by
      have hr := congrFun heq ⟨r.val + 20, by omega⟩
      rw [hrow_B r] at hr
      unfold eqRhsPin at hr
      have h1 : ¬ (r.val + 20 < 20) := by omega
      have h2 : r.val + 20 < 32 := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hr
      exact hr
    have hK : ∀ r : Fin 6, _ := fun r => by
      have hr := congrFun heq ⟨r.val + 32, by omega⟩
      rw [hrow_K r] at hr
      unfold eqRhsPin at hr
      have h1 : ¬ (r.val + 32 < 20) := by omega
      have h2 : ¬ (r.val + 32 < 32) := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte] at hr
      exact hr
    exact ⟨hT, hB, hK 0, hK 1, hK 2, hK 3, hK 4, hK 5⟩
  · rintro ⟨hT, hB, hK0, hK1, hK2, hK3, hK4, hK5⟩
    have hT_all : ∀ idx : Fin 20,
        let triples : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
          ![(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3),
            (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
            (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
            (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5)]
        let (i, j, k) := triples idx
        slotVal θ i j k + slotVal θ j i k + slotVal θ k i j = Real.pi := by
      intro idx; fin_cases idx <;> exact hT _ _ _ (by decide) (by decide) (by decide)
    have hK_all : ∀ idx : Fin 6,
        let kawNodes : Fin 6 → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
          ![(0,1,2,3,4), (1,0,5,3,4), (2,0,5,3,4),
            (3,0,5,1,2), (4,0,5,1,2), (5,1,2,3,4)]
        let (x, y0, y1, z0, z1) := kawNodes idx
        slotVal θ x y0 z0 - slotVal θ x y0 z1 + slotVal θ x y1 z1 - slotVal θ x y1 z0 = 0 := by
      intro idx
      fin_cases idx
      · exact hK0
      · exact hK1
      · exact hK2
      · exact hK3
      · exact hK4
      · exact hK5
    funext r
    by_cases hr1 : r.val < 20
    · have heq : (⟨(⟨r.val, hr1⟩ : Fin 20).val, by omega⟩ : Fin 38) = r := Fin.ext rfl
      rw [← heq, hrow_T ⟨r.val, hr1⟩]; unfold eqRhsPin; simp only [hr1, ↓reduceDIte]
      exact hT_all ⟨r.val, hr1⟩
    · by_cases hr2 : r.val < 32
      · have heq : (⟨(⟨r.val - 20, by omega⟩ : Fin 12).val + 20, by omega⟩ : Fin 38) = r :=
          Fin.ext (by dsimp; omega)
        rw [← heq, hrow_B ⟨r.val - 20, by omega⟩]; unfold eqRhsPin
        have h1 : ¬ ((⟨r.val - 20, by omega⟩ : Fin 12).val + 20 < 20) := by omega
        have h2 : (⟨r.val - 20, by omega⟩ : Fin 12).val + 20 < 32 := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        exact hB ⟨r.val - 20, by omega⟩
      · have heq : (⟨(⟨r.val - 32, by omega⟩ : Fin 6).val + 32, by omega⟩ : Fin 38) = r :=
          Fin.ext (by dsimp; omega)
        rw [← heq, hrow_K ⟨r.val - 32, by omega⟩]; unfold eqRhsPin
        have h1 : ¬ ((⟨r.val - 32, by omega⟩ : Fin 6).val + 32 < 20) := by omega
        have h2 : ¬ ((⟨r.val - 32, by omega⟩ : Fin 6).val + 32 < 32) := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact hK_all ⟨r.val - 32, by omega⟩

/-- Integer entry of `eqMatrixPin`. -/
def eqPinInt (r : Fin 38) (s : Slot 6) : ℤ :=
  let χE := chi6OfMask key6_P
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
  if hr : r.val < 20 then
    let (i, j, k) := triples ⟨r.val, hr⟩
    slotBasisInt i j k s + slotBasisInt j i k s + slotBasisInt k i j s
  else if hr2 : r.val < 32 then
    let (a, j, k, l) := blockNodes ⟨r.val - 20, by omega⟩
    χE a j k * slotBasisInt a j k s +
    χE a k l * slotBasisInt a k l s +
    χE a l j * slotBasisInt a l j s
  else
    let (x, y0, y1, z0, z1) := kawNodes ⟨r.val - 32, by omega⟩
    slotBasisInt x y0 z0 s - slotBasisInt x y0 z1 s +
    slotBasisInt x y1 z1 s - slotBasisInt x y1 z0 s

theorem eqMatrixPin_eq_intCast (r : Fin 38) (s : Slot 6) :
    eqMatrixPin r s = (eqPinInt r s : ℝ) := by
  unfold eqMatrixPin eqPinInt
  simp only [Matrix.of_apply, chirotopeOf_P_pin_plus]
  split_ifs <;> simp only [slotBasis_eq_intCast, Int.cast_add, Int.cast_sub, Int.cast_mul]

private def eq6RowsArr : Array (Fin 38) :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36]

private def eq6Rows (i : Fin 34) : Fin 38 := eq6RowsArr[i.val]!

private def eq6ColsArr : Array (Slot 6) := #[
  ⟨0, 1, 2, by decide, by decide, by decide⟩,
  ⟨0, 1, 3, by decide, by decide, by decide⟩,
  ⟨0, 1, 4, by decide, by decide, by decide⟩,
  ⟨0, 1, 5, by decide, by decide, by decide⟩,
  ⟨0, 2, 3, by decide, by decide, by decide⟩,
  ⟨0, 2, 4, by decide, by decide, by decide⟩,
  ⟨0, 2, 5, by decide, by decide, by decide⟩,
  ⟨0, 3, 4, by decide, by decide, by decide⟩,
  ⟨0, 3, 5, by decide, by decide, by decide⟩,
  ⟨0, 4, 5, by decide, by decide, by decide⟩,
  ⟨1, 0, 2, by decide, by decide, by decide⟩,
  ⟨1, 0, 3, by decide, by decide, by decide⟩,
  ⟨1, 2, 3, by decide, by decide, by decide⟩,
  ⟨1, 2, 4, by decide, by decide, by decide⟩,
  ⟨1, 2, 5, by decide, by decide, by decide⟩,
  ⟨1, 3, 4, by decide, by decide, by decide⟩,
  ⟨1, 3, 5, by decide, by decide, by decide⟩,
  ⟨1, 4, 5, by decide, by decide, by decide⟩,
  ⟨2, 0, 1, by decide, by decide, by decide⟩,
  ⟨2, 0, 3, by decide, by decide, by decide⟩,
  ⟨2, 1, 3, by decide, by decide, by decide⟩,
  ⟨2, 3, 4, by decide, by decide, by decide⟩,
  ⟨2, 3, 5, by decide, by decide, by decide⟩,
  ⟨2, 4, 5, by decide, by decide, by decide⟩,
  ⟨3, 0, 1, by decide, by decide, by decide⟩,
  ⟨3, 0, 4, by decide, by decide, by decide⟩,
  ⟨3, 1, 2, by decide, by decide, by decide⟩,
  ⟨3, 4, 5, by decide, by decide, by decide⟩,
  ⟨4, 0, 1, by decide, by decide, by decide⟩,
  ⟨4, 0, 3, by decide, by decide, by decide⟩,
  ⟨4, 1, 2, by decide, by decide, by decide⟩,
  ⟨5, 0, 1, by decide, by decide, by decide⟩,
  ⟨5, 0, 3, by decide, by decide, by decide⟩,
  ⟨5, 1, 3, by decide, by decide, by decide⟩
]

private def eq6Cols (m : Fin 34) : Slot 6 :=
  eq6ColsArr[m.val]?.getD ⟨0, 1, 2, by decide, by decide, by decide⟩

private def eq6BData : Array (Array ℤ) := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,-1],
  #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
  #[1,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,-1,1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,-1,1,-1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,-1,0,1,-1,1],
  #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,-1,0,0,0,0,0,0,-1,1,-1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,-1,0,-1,1,0,0,0,0,0,0,0,0,0,1,0,1,-1,0,0,0,0,0,0,0,0,0,0,-1,-1,1,-1,1],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,-1,1,0,-1,0,0,1,0,0,0,0,0,0,1,-1,1,0,0,0,0,0,0,0,0],
  #[-1,0,0,1,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,1,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,-1,1,0,0,0,0,0],
  #[0,-1,1,0,1,-1,0,0,0,0,0,0,0,0,1,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,1,1,-1,1,-1]
]

private def eq6B (m j : Fin 34) : ℤ := (eq6BData[m.val]?.getD #[])[j.val]?.getD 0

private def eq6RowNzArr : Array (List (Fin 34 × ℤ)) := #[
  [(0, 1), (10, 1), (18, 1)],
  [(1, 1), (11, 1), (24, 1)],
  [(2, 1), (28, 1)],
  [(3, 1), (31, 1)],
  [(4, 1), (19, 1)],
  [(5, 1)],
  [(6, 1)],
  [(7, 1), (25, 1), (29, 1)],
  [(8, 1), (32, 1)],
  [(9, 1)],
  [(12, 1), (20, 1), (26, 1)],
  [(13, 1), (30, 1)],
  [(14, 1)],
  [(15, 1)],
  [(16, 1), (33, 1)],
  [(17, 1)],
  [(21, 1)],
  [(22, 1)],
  [(23, 1)],
  [(27, 1)],
  [(0, -1), (3, 1), (6, -1)],
  [(10, 1), (14, -1)],
  [(18, -1)],
  [(12, 1), (13, -1), (15, 1)],
  [(20, -1), (21, 1)],
  [(26, 1)],
  [(7, -1), (8, -1), (9, 1)],
  [(25, 1), (27, -1)],
  [(29, -1)],
  [(1, 1), (2, -1), (4, -1), (5, 1)],
  [(11, 1), (16, -1), (17, 1)],
  [(19, 1), (22, -1), (23, 1)],
  [(24, 1)],
  [(28, 1)]
]

private def eq6RowNz (i : Fin 34) : List (Fin 34 × ℤ) := eq6RowNzArr[i.val]?.getD []

private theorem eq6RowNz_ok :
    (∀ i : Fin 34, ((eq6RowNz i).map Prod.fst).Nodup) ∧
    (∀ i : Fin 34, ∀ p ∈ eq6RowNz i, eqPinInt (eq6Rows i) (eq6Cols p.1) = p.2) ∧
    (∀ i m : Fin 34, m ∉ (eq6RowNz i).map Prod.fst → eqPinInt (eq6Rows i) (eq6Cols m) = 0) ∧
    (∀ i j : Fin 34, (eq6RowNz i).foldl (fun acc p => acc + p.2 * eq6B p.1 j) 0 =
      if i = j then 1 else 0) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem eqMatrixPin_rank_ge : 34 ≤ Matrix.rank eqMatrixPin := by
  have hcinj : Function.Injective eq6Cols := by decide
  apply matrix_rank_ge_of_right_inv_int eqMatrixPin eq6Rows eq6Cols hcinj eq6B 1 (by decide)
  intro i j
  have hsum_int : (∑ m : Fin 34, eqPinInt (eq6Rows i) (eq6Cols m) * eq6B m j) =
      if i = j then 1 else 0 := by
    rw [sum_eq_list_foldl (eq6RowNz i) (fun m => eqPinInt (eq6Rows i) (eq6Cols m))
          (fun m => eq6B m j) (eq6RowNz_ok.1 i) (eq6RowNz_ok.2.1 i) (eq6RowNz_ok.2.2.1 i)]
    exact eq6RowNz_ok.2.2.2 i j
  have hreal := int_sum_eq_real (fun m => eqPinInt (eq6Rows i) (eq6Cols m))
    (fun m => eq6B m j) (if i = j then 1 else 0) hsum_int
  simpa only [eqMatrixPin_eq_intCast, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using hreal

private def rot6RowsArr : Array (Slot 6) := #[
  ⟨0, 1, 2, by decide, by decide, by decide⟩,
  ⟨0, 1, 3, by decide, by decide, by decide⟩,
  ⟨0, 1, 4, by decide, by decide, by decide⟩,
  ⟨0, 1, 5, by decide, by decide, by decide⟩,
  ⟨0, 2, 3, by decide, by decide, by decide⟩,
  ⟨0, 3, 4, by decide, by decide, by decide⟩,
  ⟨0, 3, 5, by decide, by decide, by decide⟩,
  ⟨1, 0, 2, by decide, by decide, by decide⟩,
  ⟨1, 0, 3, by decide, by decide, by decide⟩,
  ⟨1, 0, 4, by decide, by decide, by decide⟩,
  ⟨1, 0, 5, by decide, by decide, by decide⟩,
  ⟨1, 2, 3, by decide, by decide, by decide⟩,
  ⟨1, 2, 4, by decide, by decide, by decide⟩,
  ⟨1, 3, 5, by decide, by decide, by decide⟩,
  ⟨2, 0, 3, by decide, by decide, by decide⟩,
  ⟨2, 0, 4, by decide, by decide, by decide⟩,
  ⟨2, 0, 5, by decide, by decide, by decide⟩,
  ⟨2, 1, 3, by decide, by decide, by decide⟩,
  ⟨2, 1, 4, by decide, by decide, by decide⟩,
  ⟨2, 3, 5, by decide, by decide, by decide⟩,
  ⟨3, 0, 4, by decide, by decide, by decide⟩,
  ⟨3, 0, 5, by decide, by decide, by decide⟩,
  ⟨3, 1, 5, by decide, by decide, by decide⟩,
  ⟨4, 0, 5, by decide, by decide, by decide⟩,
  ⟨4, 1, 5, by decide, by decide, by decide⟩
]

private def rot6Rows (m : Fin 25) : Slot 6 :=
  rot6RowsArr[m.val]?.getD ⟨0, 1, 2, by decide, by decide, by decide⟩

private def rot6ColsArr : Array (Bool × Fin 6 × Fin 6) := #[
  (false, 0, 1), (false, 0, 2), (false, 0, 3), (false, 0, 4), (false, 0, 5),
  (false, 1, 2), (false, 1, 3), (false, 1, 4), (false, 1, 5), (false, 2, 3),
  (false, 2, 4), (false, 2, 5), (false, 3, 4), (false, 3, 5),
  (true, 0, 1), (true, 0, 2), (true, 0, 3), (true, 0, 4), (true, 1, 3),
  (true, 1, 4), (true, 1, 5), (true, 2, 3), (true, 2, 4), (true, 2, 5), (true, 3, 5)
]

private def rot6Cols (j : Fin 25) : Bool × Fin 6 × Fin 6 :=
  rot6ColsArr[j.val]?.getD (false, 0, 1)

private def rot6BData : Array (Array ℤ) := #[
  #[0,0,0,1,0,1,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
  #[-1,1,0,1,-1,1,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
  #[0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
  #[0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
  #[0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0],
  #[0,0,0,2,0,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0],
  #[0,0,0,1,0,1,1,1,-1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1],
  #[0,0,0,1,0,1,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1],
  #[0,0,0,1,0,1,1,0,-1,1,1,0,0,1,0,0,0,0,0,0,0,0,0,1,1],
  #[0,1,0,1,-1,1,1,1,0,1,0,0,0,0,-1,0,0,-1,0,0,0,0,0,1,1],
  #[0,1,0,1,-1,1,1,1,0,1,0,0,0,0,0,-1,0,0,-1,0,0,0,0,1,1],
  #[-1,1,0,1,-1,1,1,0,0,1,0,0,0,0,-1,0,1,0,0,1,0,0,0,1,1],
  #[0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,0],
  #[0,0,0,0,0,1,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1,1],
  #[0,0,0,1,0,1,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1],
  #[-1,-1,0,1,1,1,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1],
  #[0,-1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1],
  #[0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1],
  #[0,0,0,1,0,1,1,1,1,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,1,-1],
  #[0,0,0,1,0,1,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,-1],
  #[0,0,0,1,0,1,1,0,1,-1,1,0,0,-1,0,0,0,0,0,0,0,0,0,1,-1],
  #[0,-1,0,1,1,1,1,1,0,-1,0,0,0,0,1,0,0,-1,0,0,0,0,0,1,-1],
  #[0,-1,0,1,1,1,1,1,0,-1,0,0,0,0,0,1,0,0,-1,0,0,0,0,1,-1],
  #[-1,-1,0,1,1,1,1,0,0,-1,0,0,0,0,1,0,1,0,0,-1,0,0,0,1,-1],
  #[0,0,0,0,0,1,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,-1,1,1,-1]
]

private def rot6B (i m : Fin 25) : ℤ := (rot6BData[i.val]?.getD #[])[m.val]?.getD 0

private def rot6ColNzArr : Array (List (Fin 25 × ℤ)) := #[
  [(0, 1), (1, -1), (2, -1), (3, 1), (7, -1), (8, 1), (9, 1), (10, -1)],
  [(0, -1), (4, -1), (14, 1), (15, 1), (16, -1)],
  [(1, 1), (4, 1), (5, 1), (6, -1), (20, -1), (21, 1)],
  [(2, 1), (5, -1), (23, 1)],
  [(3, -1), (6, 1)],
  [(7, 1), (11, -1), (12, -1), (17, 1), (18, 1)],
  [(8, -1), (11, 1), (13, -1), (22, 1)],
  [(9, -1), (12, 1), (24, 1)],
  [(10, 1), (13, 1)],
  [(14, -1), (17, -1), (19, -1)],
  [(15, -1), (18, -1)],
  [(16, 1), (19, 1)],
  [(20, 1)],
  [(21, -1), (22, -1)],
  [(0, 1), (1, 1), (2, 1), (3, 1), (7, -1), (8, -1), (9, -1), (10, -1)],
  [(0, -1), (4, 1), (14, -1), (15, -1), (16, -1)],
  [(1, -1), (4, -1), (5, 1), (6, -1), (20, -1), (21, 1)],
  [(2, -1), (5, -1), (23, 1)],
  [(8, 1), (11, 1), (13, 1), (22, -1)],
  [(9, 1), (12, 1), (24, -1)],
  [(10, 1), (13, -1)],
  [(14, 1), (17, -1), (19, 1)],
  [(15, 1), (18, -1)],
  [(16, 1), (19, -1)],
  [(21, -1), (22, 1)]
]

private def rot6ColNz (j : Fin 25) : List (Fin 25 × ℤ) := rot6ColNzArr[j.val]?.getD []

private def rot6EntryInt (j : Fin 25) (s : Slot 6) : ℤ :=
  let (isM, a, b) := rot6Cols j
  edgeRotInt (if isM then chi6OfMask key6_M else chi6OfMask key6_P) a b s

private theorem rot6ColNz_ok :
    (∀ j : Fin 25, ((rot6ColNz j).map Prod.fst).Nodup) ∧
    (∀ j : Fin 25, ∀ p ∈ rot6ColNz j, rot6EntryInt j (rot6Rows p.1) = p.2) ∧
    (∀ j m : Fin 25, m ∉ (rot6ColNz j).map Prod.fst → rot6EntryInt j (rot6Rows m) = 0) ∧
    (∀ i j : Fin 25, (rot6ColNz j).foldl (fun acc p => acc + p.2 * rot6B i p.1) 0 =
      if i = j then 2 else 0) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Linear map packaging `ellPin`. -/
def ellPinLin : AngleVec 6 →ₗ[ℝ] ℝ where
  toFun := ellPin
  map_add' a b := by unfold ellPin; simp only [slotVal_add]; ring
  map_smul' c a := by unfold ellPin; simp only [slotVal_smul, RingHom.id_apply]; ring

/-- Value of `ellPin (angleVec P)` on any configuration with chirotope `χP` (`-3π`) or `χM` (`+π`). -/
theorem ellPin_on_chiP {P : Fin 6 → Pt2} (hP : IsConfig P)
    (hch : chirotopeOf P = chirotopeOf P_pin_plus) :
    ellPin (angleVec P) = -(3 * Real.pi) := by
  have hS1 := hP.satisfiesS 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hS2 := hP.satisfiesS 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hS3 := hP.satisfiesS 3 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT0 := hP.satisfiesT 0 1 3 (by decide) (by decide) (by decide)
  rw [hch, chirotopeOf_P_pin_plus] at hS1 hS2 hS3
  have c013 : chi6OfMask key6_P 0 1 3 = 1 := by decide
  have c035 : chi6OfMask key6_P 0 3 5 = 1 := by decide
  have c051 : chi6OfMask key6_P 0 5 1 = 1 := by decide
  have c102 : chi6OfMask key6_P 1 0 2 = 1 := by decide
  have c123 : chi6OfMask key6_P 1 2 3 = 1 := by decide
  have c130 : chi6OfMask key6_P 1 3 0 = 1 := by decide
  have c301 : chi6OfMask key6_P 3 0 1 = 1 := by decide
  have c314 : chi6OfMask key6_P 3 1 4 = -1 := by decide
  have c340 : chi6OfMask key6_P 3 4 0 = -1 := by decide
  rw [c013, c035, c051] at hS1
  rw [c102, c123, c130] at hS2
  rw [c301, c314, c340] at hS3
  simp only [sRhs, Int.cast_one, Int.cast_neg, one_mul, neg_mul, ↓reduceIte,
    show ¬((1 : ℤ) = -1) by decide, show ¬((-1 : ℤ) = 1) by decide,
    and_self, false_and, and_false] at hS1 hS2 hS3
  rw [slotVal_symm (angleVec P) 0 5 1] at hS1
  rw [slotVal_symm (angleVec P) 1 3 0] at hS2
  rw [slotVal_symm (angleVec P) 3 4 0] at hS3
  unfold ellPin; linarith

theorem ellPin_on_chiM {P : Fin 6 → Pt2} (hP : IsConfig P)
    (hch : chirotopeOf P = chirotopeOf P_pin_minus) :
    ellPin (angleVec P) = Real.pi := by
  have hS1 := hP.satisfiesS 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hS2 := hP.satisfiesS 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hS3 := hP.satisfiesS 3 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT0 := hP.satisfiesT 0 1 3 (by decide) (by decide) (by decide)
  rw [hch, chirotopeOf_P_pin_minus] at hS1 hS2 hS3
  have c013 : chi6OfMask key6_M 0 1 3 = -1 := by decide
  have c035 : chi6OfMask key6_M 0 3 5 = 1 := by decide
  have c051 : chi6OfMask key6_M 0 5 1 = 1 := by decide
  have c102 : chi6OfMask key6_M 1 0 2 = 1 := by decide
  have c123 : chi6OfMask key6_M 1 2 3 = 1 := by decide
  have c130 : chi6OfMask key6_M 1 3 0 = -1 := by decide
  have c301 : chi6OfMask key6_M 3 0 1 = -1 := by decide
  have c314 : chi6OfMask key6_M 3 1 4 = -1 := by decide
  have c340 : chi6OfMask key6_M 3 4 0 = -1 := by decide
  rw [c013, c035, c051] at hS1
  rw [c102, c123, c130] at hS2
  rw [c301, c314, c340] at hS3
  simp only [sRhs, Int.cast_one, Int.cast_neg, one_mul, neg_mul, ↓reduceIte,
    show ¬((1 : ℤ) = -1) by decide, show ¬((-1 : ℤ) = 1) by decide,
    false_and, and_false, and_self] at hS1 hS2 hS3
  rw [slotVal_symm (angleVec P) 0 5 1] at hS1
  rw [slotVal_symm (angleVec P) 1 3 0] at hS2
  rw [slotVal_symm (angleVec P) 3 4 0] at hS3
  unfold ellPin; linarith

/-- Part (a) master theorem for `E_pin`. -/
theorem E_pin_part_a :
    let χP := chirotopeOf P_pin_plus
    let χM := chirotopeOf P_pin_minus
    let rotSet : Set (AngleVec 6) :=
      { v | ∃ χ ∈ ({χP, χM} : Set _), ∃ a b : Fin 6, a < b ∧ v = edgeRotVec χ a b }
    (classAffineHull E_pin : Set (AngleVec 6)) = { θ | eqMatrixPin.mulVec θ = eqRhsPin } ∧
    Matrix.rank eqMatrixPin = 34 ∧
    Module.finrank ℝ (classTransSpace E_pin) = 26 ∧
    rotSet.ncard = 27 ∧
    (∀ a b : Fin 6, a < b →
      (edgeRotVec χP a b = edgeRotVec χM a b ↔
        (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4))) ∧
    Module.finrank ℝ (Submodule.span ℝ rotSet) = 25 ∧
    (∀ v ∈ rotSet, ellPin v = 0) := by
  intro χP χM rotSet
  have hE_eq : IsEquivClass E_pin := ⟨P_pin_plus, isConfig_P_pin_plus, rfl⟩
  -- 1. Every P ∈ E_pin satisfies eqMatrixPin * θ(P) = eqRhsPin
  have heq_E : ∀ P ∈ E_pin, eqMatrixPin.mulVec (angleVec P) = eqRhsPin := by
    intro P hP
    rw [eqMatrixPin_mulVec_iff]
    have hch_mem : chirotopeOf P ∈ ({χP, χM} : Set _) := by
      rw [← classChirotopes_E_pin]; exact ⟨P, hP, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hch_mem
    refine ⟨hP.1.satisfiesT, fun r => ?_, ?_⟩
    · -- Block (S_{χE}) holds because chirotopeOf P agrees with χP on every block
      let blockNodes : Fin 12 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
        ![(0,1,2,5), (1,0,2,5), (2,0,1,5), (5,0,1,2),
          (1,2,3,4), (2,1,3,4), (3,1,2,4), (4,1,2,3),
          (0,3,4,5), (3,0,4,5), (4,0,3,5), (5,0,3,4)]
      have hblk_eq : ∀ x y z : Fin 6,
          (x = (blockNodes r).1 ∨ x = (blockNodes r).2.1 ∨ x = (blockNodes r).2.2.1 ∨ x = (blockNodes r).2.2.2) →
          (y = (blockNodes r).1 ∨ y = (blockNodes r).2.1 ∨ y = (blockNodes r).2.2.1 ∨ y = (blockNodes r).2.2.2) →
          (z = (blockNodes r).1 ∨ z = (blockNodes r).2.1 ∨ z = (blockNodes r).2.2.1 ∨ z = (blockNodes r).2.2.2) →
          chirotopeOf P x y z = chirotopeOf P_pin_plus x y z := by
        intro x y z hx hy hz
        rcases hch_mem with h | h
        · dsimp only [χP] at h; rw [h]
        · dsimp only [χM] at h; rw [h, chirotopeOf_P_pin_minus, chirotopeOf_P_pin_plus]
          have hall : ∀ (r : Fin 12) (x y z : Fin 6),
              (x = (blockNodes r).1 ∨ x = (blockNodes r).2.1 ∨ x = (blockNodes r).2.2.1 ∨ x = (blockNodes r).2.2.2) →
              (y = (blockNodes r).1 ∨ y = (blockNodes r).2.1 ∨ y = (blockNodes r).2.2.1 ∨ y = (blockNodes r).2.2.2) →
              (z = (blockNodes r).1 ∨ z = (blockNodes r).2.1 ∨ z = (blockNodes r).2.2.1 ∨ z = (blockNodes r).2.2.2) →
              chi6OfMask key6_M x y z = chi6OfMask key6_P x y z := by decide
          exact hall r x y z hx hy hz
      have hne : (blockNodes r).1 ≠ (blockNodes r).2.1 ∧ (blockNodes r).1 ≠ (blockNodes r).2.2.1 ∧
          (blockNodes r).1 ≠ (blockNodes r).2.2.2 ∧ (blockNodes r).2.1 ≠ (blockNodes r).2.2.1 ∧
          (blockNodes r).2.1 ≠ (blockNodes r).2.2.2 ∧ (blockNodes r).2.2.1 ≠ (blockNodes r).2.2.2 := by
        fin_cases r <;> decide
      have hS := hP.1.satisfiesS _ _ _ _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
      rw [hblk_eq _ _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))),
          hblk_eq _ _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))),
          hblk_eq _ _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))] at hS
      exact hS
    · rcases hch_mem with h | h
      · dsimp only [χP] at h
        exact all_kawasaki_of_const_transversal hP.1 1 (Or.inl rfl) (by
          rw [h, chirotopeOf_P_pin_plus]; decide)
      · dsimp only [χM] at h
        exact all_kawasaki_of_const_transversal hP.1 (-1) (Or.inr rfl) (by
          rw [h, chirotopeOf_P_pin_minus]; decide)
  -- 2. Edge rotation coincidences & rotSet.ncard = 27
  have hcoinc : ∀ a b : Fin 6, a < b →
      (edgeRotVec χP a b = edgeRotVec χM a b ↔
        (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)) := by
    intro a b hab
    have hiff_int : edgeRotVec χP a b = edgeRotVec χM a b ↔
        ∀ s : Slot 6, edgeRotInt (chi6OfMask key6_P) a b s = edgeRotInt (chi6OfMask key6_M) a b s := by
      constructor
      · intro h s
        have hs := congrFun h s
        dsimp only [χP, χM] at hs
        rw [edgeRotVec_eq_intCast, edgeRotVec_eq_intCast,
            chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus] at hs
        exact Int.cast_injective hs
      · intro h; funext s
        dsimp only [χP, χM]
        rw [edgeRotVec_eq_intCast, edgeRotVec_eq_intCast,
            chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus, h s]
    rw [hiff_int]
    have hall : ∀ a b : Fin 6, a < b →
        ((∀ s : Slot 6, edgeRotInt (chi6OfMask key6_P) a b s = edgeRotInt (chi6OfMask key6_M) a b s) ↔
         (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)) := by decide
    exact hall a b hab
  have hrot_ncard : rotSet.ncard = 27 := by
    let idxList : List (Bool × Fin 6 × Fin 6) :=
      [(false,0,1),(false,0,2),(false,0,3),(false,0,4),(false,0,5),
       (false,1,2),(false,1,3),(false,1,4),(false,1,5),(false,2,3),
       (false,2,4),(false,2,5),(false,3,4),(false,3,5),(false,4,5),
       (true,0,1),(true,0,2),(true,0,3),(true,0,4),
       (true,1,3),(true,1,4),(true,1,5),(true,2,3),
       (true,2,4),(true,2,5),(true,3,5),(true,4,5)]
    let idx27 : Fin 27 → Bool × Fin 6 × Fin 6 := fun i => idxList[i.val]'(by
      have hlen : idxList.length = 27 := by decide
      omega)
    let f : Fin 27 → AngleVec 6 := fun i =>
      let p := idx27 i
      edgeRotVec (if p.1 then χM else χP) p.2.1 p.2.2
    have hsurj : Set.range f = rotSet := by
      ext v; constructor
      · rintro ⟨i, rfl⟩
        have hlt : (idx27 i).2.1 < (idx27 i).2.2 := by
          have hall : ∀ k : Fin 27, (idx27 k).2.1 < (idx27 k).2.2 := by decide
          exact hall i
        dsimp only [f]
        cases h : (idx27 i).1
        · exact ⟨χP, Or.inl rfl, (idx27 i).2.1, (idx27 i).2.2, hlt, by simp [h]⟩
        · exact ⟨χM, Or.inr rfl, (idx27 i).2.1, (idx27 i).2.2, hlt, by simp [h]⟩
      · rintro ⟨χ, hχ, a, b, hab, rfl⟩
        have hfindP : ∀ a b : Fin 6, a < b → ∃ i : Fin 27, idx27 i = (false, a, b) := by decide
        have hfindM : ∀ a b : Fin 6, a < b →
            ¬ ((a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)) →
            ∃ i : Fin 27, idx27 i = (true, a, b) := by decide
        rcases hχ with rfl | rfl
        · rcases hfindP a b hab with ⟨i, hi⟩
          exact ⟨i, by dsimp only [f]; rw [hi]; rfl⟩
        · by_cases hpair : (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)
          · rcases hfindP a b hab with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            dsimp only [f]; rw [hi]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact (hcoinc a b hab).mpr hpair
          · rcases hfindM a b hab hpair with ⟨i, hi⟩
            exact ⟨i, by dsimp only [f]; rw [hi]; rfl⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hint : ∀ s : Slot 6,
          edgeRotInt (if (idx27 i).1 then chi6OfMask key6_M else chi6OfMask key6_P) (idx27 i).2.1 (idx27 i).2.2 s =
          edgeRotInt (if (idx27 j).1 then chi6OfMask key6_M else chi6OfMask key6_P) (idx27 j).2.1 (idx27 j).2.2 s := by
        intro s
        have hs := congrFun hij s
        dsimp only [f, χP, χM] at hs
        cases h1 : (idx27 i).1 <;> cases h2 : (idx27 j).1 <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, edgeRotVec_eq_intCast,
            chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus] at hs ⊢ <;>
          exact Int.cast_injective hs
      have hall : ∀ i j : Fin 27,
          (∀ s : Slot 6,
            edgeRotInt (if (idx27 i).1 then chi6OfMask key6_M else chi6OfMask key6_P) (idx27 i).2.1 (idx27 i).2.2 s =
            edgeRotInt (if (idx27 j).1 then chi6OfMask key6_M else chi6OfMask key6_P) (idx27 j).2.1 (idx27 j).2.2 s) →
          i = j := by decide
      exact hall i j hint
    rw [← hsurj, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- 3. ellPin vanishes on every v ∈ rotSet
  have hell_rot : ∀ v ∈ rotSet, ellPin v = 0 := by
    have hall_int : ∀ (isM : Bool) (a b : Fin 6), a < b →
        let χ := if isM then chi6OfMask key6_M else chi6OfMask key6_P
        let e (i j k : Fin 6) (hlt : j < k) (h1 : i ≠ j) (h2 : i ≠ k) : ℤ :=
          edgeRotInt χ a b ⟨i, j, k, hlt, h1, h2⟩
        e 3 0 4 (by decide) (by decide) (by decide) +
        e 3 1 4 (by decide) (by decide) (by decide) -
        e 0 1 5 (by decide) (by decide) (by decide) -
        e 0 3 5 (by decide) (by decide) (by decide) -
        e 1 0 2 (by decide) (by decide) (by decide) -
        e 1 2 3 (by decide) (by decide) (by decide) = 0 := by decide
    rintro v ⟨χ, hχ, a, b, hab, rfl⟩
    unfold ellPin
    rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
        slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
        slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
        slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
        slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
        slotVal_eq_of_lt _ (by decide) (by decide) (by decide)]
    rcases hχ with rfl | rfl
    · have h := congrArg (Int.cast : ℤ → ℝ) (hall_int false a b hab)
      dsimp only [χP]
      simpa only [edgeRotVec_eq_intCast, chirotopeOf_P_pin_plus, Bool.false_eq_true, ↓reduceIte,
        Int.cast_add, Int.cast_sub, Int.cast_zero] using h
    · have h := congrArg (Int.cast : ℤ → ℝ) (hall_int true a b hab)
      dsimp only [χM]
      simpa only [edgeRotVec_eq_intCast, chirotopeOf_P_pin_minus, ↓reduceIte,
        Int.cast_add, Int.cast_sub, Int.cast_zero] using h
  -- 4. rotSet ⊆ classTransSpace E_pin and 25 ≤ finrank (span rotSet)
  have hrot_sub : Submodule.span ℝ rotSet ≤ classTransSpace E_pin := by
    rw [Submodule.span_le]
    rintro v ⟨χ, hχ, a, b, hab, rfl⟩
    rcases hχ with rfl | rfl
    · exact edgeRotVec_mem_classTransSpace hE_eq
        ⟨isConfig_P_pin_plus, sameRadialSystem_refl P_pin_plus⟩ (ne_of_lt hab)
    · exact edgeRotVec_mem_classTransSpace hE_eq P_pin_minus_mem_E_pin (ne_of_lt hab)
  have hrot_ge25 : 25 ≤ Module.finrank ℝ (Submodule.span ℝ rotSet) := by
    let vecs : Fin 25 → AngleVec 6 := fun j =>
      let (isM, a, b) := rot6Cols j
      edgeRotVec (if isM then χM else χP) a b
    have hvecs_mem : Set.range vecs ⊆ rotSet := by
      rintro _ ⟨j, rfl⟩
      have hlt : (rot6Cols j).2.1 < (rot6Cols j).2.2 := by
        have hall : ∀ k : Fin 25, (rot6Cols k).2.1 < (rot6Cols k).2.2 := by decide
        exact hall j
      dsimp only [vecs]
      cases h : (rot6Cols j).1
      · exact ⟨χP, Or.inl rfl, (rot6Cols j).2.1, (rot6Cols j).2.2, hlt, by simp [h]⟩
      · exact ⟨χM, Or.inr rfl, (rot6Cols j).2.1, (rot6Cols j).2.2, hlt, by simp [h]⟩
    have h25 : 25 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range vecs)) := by
      apply finrank_span_ge_of_left_inv_int vecs rot6Rows rot6B 2 (by decide)
      intro i j
      have hsum_int : (∑ m : Fin 25, rot6B i m * rot6EntryInt j (rot6Rows m)) =
          if i = j then 2 else 0 := by
        have hcomm : (∑ m : Fin 25, rot6B i m * rot6EntryInt j (rot6Rows m)) =
            ∑ m : Fin 25, rot6EntryInt j (rot6Rows m) * rot6B i m := by
          refine Finset.sum_congr rfl fun m _ => mul_comm _ _
        rw [hcomm, sum_eq_list_foldl (rot6ColNz j) (fun m => rot6EntryInt j (rot6Rows m))
              (fun m => rot6B i m) (rot6ColNz_ok.1 j) (rot6ColNz_ok.2.1 j) (rot6ColNz_ok.2.2.1 j)]
        exact rot6ColNz_ok.2.2.2 i j
      have hreal := int_sum_eq_real (fun m => rot6B i m) (fun m => rot6EntryInt j (rot6Rows m))
        (if i = j then 2 else 0) hsum_int
      have hvec_eq : ∀ m : Fin 25, vecs j (rot6Rows m) = (rot6EntryInt j (rot6Rows m) : ℝ) := by
        intro m
        dsimp only [vecs, rot6EntryInt, χP, χM]
        cases (rot6Cols j).1 <;> simp only [Bool.false_eq_true, ↓reduceIte,
          edgeRotVec_eq_intCast, chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus]
      simpa only [hvec_eq, apply_ite (Int.cast : ℤ → ℝ), Int.cast_ofNat, Int.cast_zero] using hreal
    exact h25.trans (Submodule.finrank_mono (Submodule.span_mono hvecs_mem))
  -- 5. Separating vector w = θ(P₋) - θ(P₊) ∉ span rotSet gives dim ≥ 26!
  let w : AngleVec 6 := angleVec P_pin_minus - angleVec P_pin_plus
  have hw_mem : w ∈ classTransSpace E_pin :=
    vsub_mem_vectorSpan ℝ ⟨P_pin_minus, P_pin_minus_mem_E_pin, rfl⟩
      ⟨P_pin_plus, ⟨isConfig_P_pin_plus, sameRadialSystem_refl P_pin_plus⟩, rfl⟩
  have hell_span_zero : ∀ v ∈ Submodule.span ℝ rotSet, ellPinLin v = 0 := by
    intro v hv
    refine Submodule.span_induction (fun x hx => hell_rot x hx) (map_zero ellPinLin)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hv
  have hw_not_mem : w ∉ Submodule.span ℝ rotSet := by
    intro hw
    have h0 : ellPinLin w = 0 := hell_span_zero w hw
    have h4 : ellPinLin w = 4 * Real.pi := by
      change ellPin (angleVec P_pin_minus - angleVec P_pin_plus) = 4 * Real.pi
      have hsub : ellPin (angleVec P_pin_minus - angleVec P_pin_plus) =
          ellPin (angleVec P_pin_minus) - ellPin (angleVec P_pin_plus) := by
        exact map_sub ellPinLin (angleVec P_pin_minus) (angleVec P_pin_plus)
      rw [hsub, ellPin_on_chiM isConfig_P_pin_minus rfl, ellPin_on_chiP isConfig_P_pin_plus rfl]
      ring
    linarith [Real.pi_pos]
  let V : Submodule ℝ (AngleVec 6) := Submodule.span ℝ rotSet ⊔ Submodule.span ℝ {w}
  have hV_le : V ≤ classTransSpace E_pin :=
    sup_le hrot_sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
  have hlt_sub : Submodule.span ℝ rotSet < V := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have : w ∈ Submodule.span ℝ rotSet := by
      rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w))
    exact hw_not_mem this
  have hlt_dim : Module.finrank ℝ (Submodule.span ℝ rotSet) < Module.finrank ℝ V :=
    Submodule.finrank_lt_finrank_of_lt hlt_sub
  have hV_ge26 : 26 ≤ Module.finrank ℝ V := by omega
  -- 6. Apply affineHull_eq_of_rank_bounds (34 + 26 = 60)!
  have hP0 : P_pin_plus ∈ E_pin := ⟨isConfig_P_pin_plus, sameRadialSystem_refl P_pin_plus⟩
  have hmaster := affineHull_eq_of_rank_bounds hP0 eqMatrixPin eqRhsPin heq_E V hV_le
    eqMatrixPin_rank_ge hV_ge26 (by rw [card_slot_6])
  have hrot_eq25 : Module.finrank ℝ (Submodule.span ℝ rotSet) = 25 := by
    have hle : Module.finrank ℝ V ≤ Module.finrank ℝ (classTransSpace E_pin) :=
      Submodule.finrank_mono hV_le
    omega
  exact ⟨hmaster.1, hmaster.2.1, hmaster.2.2.1, hrot_ncard, hcoinc, hrot_eq25, hell_rot⟩

/-! ### 5. Part (b): Verified Pure-Kernel Rational Interval Arithmetic, IVT, and Cayley–Menger -/

/-- Pure-kernel exact rational number `(n, d)` with `0 < d`, using only `Init` `ℤ`/`ℕ` operations
so every interval certificate reduces transparently inside `decide`. -/
structure QVal where
  n : ℤ
  d : ℕ
  hd : 0 < d := by decide
  deriving DecidableEq

noncomputable def QVal.toReal (q : QVal) : ℝ := (q.n : ℝ) / (q.d : ℝ)

def QVal.ofInt (k : ℤ) : QVal := ⟨k, 1, Nat.zero_lt_one⟩

def QVal.mkNorm (n : ℤ) (d : ℕ) (hd : 0 < d) : QVal :=
  let g := Nat.gcd n.natAbs d
  ⟨n / (g : ℤ), d / g,
    Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hd)⟩

def QVal.add (a b : QVal) : QVal :=
  QVal.mkNorm (a.n * (b.d : ℤ) + b.n * (a.d : ℤ)) (a.d * b.d) (Nat.mul_pos a.hd b.hd)

def QVal.sub (a b : QVal) : QVal :=
  QVal.mkNorm (a.n * (b.d : ℤ) - b.n * (a.d : ℤ)) (a.d * b.d) (Nat.mul_pos a.hd b.hd)

def QVal.neg (a : QVal) : QVal := ⟨-a.n, a.d, a.hd⟩

def QVal.mul (a b : QVal) : QVal :=
  QVal.mkNorm (a.n * b.n) (a.d * b.d) (Nat.mul_pos a.hd b.hd)

def QVal.invPos (a : QVal) : QVal :=
  if h : 0 < a.n then ⟨(a.d : ℤ), a.n.natAbs, Int.natAbs_pos.mpr (ne_of_gt h)⟩ else QVal.ofInt 0

def QVal.le (a b : QVal) : Bool := decide (a.n * (b.d : ℤ) ≤ b.n * (a.d : ℤ))
def QVal.lt (a b : QVal) : Bool := decide (a.n * (b.d : ℤ) < b.n * (a.d : ℤ))
def QVal.min (a b : QVal) : QVal := if a.le b then a else b
def QVal.max (a b : QVal) : QVal := if a.le b then b else a

theorem QVal.ofInt_toReal (k : ℤ) : (QVal.ofInt k).toReal = (k : ℝ) := by
  simp [QVal.ofInt, QVal.toReal]

theorem QVal.mkNorm_toReal (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (QVal.mkNorm n d hd).toReal = (n : ℝ) / (d : ℝ) := by
  unfold QVal.mkNorm QVal.toReal
  dsimp only
  set g : ℕ := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hgn : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hmul_n : ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.ediv_mul_cancel hgn
  have hmul_d : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hgd
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  have hdg_ne : ((d / g : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos))
  rw [div_eq_div_iff hdg_ne hd_ne]
  have hprod : ((n / (g : ℤ) : ℤ) : ℝ) * (d : ℝ) * (g : ℝ) =
      (n : ℝ) * ((d / g : ℕ) : ℝ) * (g : ℝ) := by
    calc ((n / (g : ℤ) : ℤ) : ℝ) * (d : ℝ) * (g : ℝ)
        = (((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ)) * (d : ℝ) := by ring
      _ = (n : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hmul_n, hmul_d]
      _ = _ := by ring
  exact mul_right_cancel₀ hg_ne hprod

theorem QVal.add_toReal (a b : QVal) : (a.add b).toReal = a.toReal + b.toReal := by
  unfold QVal.add; rw [QVal.mkNorm_toReal]; unfold QVal.toReal
  have ha : (a.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.hd)
  have hb : (b.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt b.hd)
  push_cast; field_simp [ha, hb]

theorem QVal.sub_toReal (a b : QVal) : (a.sub b).toReal = a.toReal - b.toReal := by
  unfold QVal.sub; rw [QVal.mkNorm_toReal]; unfold QVal.toReal
  have ha : (a.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.hd)
  have hb : (b.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt b.hd)
  push_cast; field_simp [ha, hb]

theorem QVal.neg_toReal (a : QVal) : (a.neg).toReal = -a.toReal := by
  unfold QVal.neg QVal.toReal; push_cast; ring

theorem QVal.mul_toReal (a b : QVal) : (a.mul b).toReal = a.toReal * b.toReal := by
  unfold QVal.mul; rw [QVal.mkNorm_toReal]; unfold QVal.toReal
  have ha : (a.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.hd)
  have hb : (b.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt b.hd)
  push_cast; field_simp [ha, hb]

theorem QVal.le_iff {a b : QVal} : a.le b = true ↔ a.toReal ≤ b.toReal := by
  unfold QVal.le QVal.toReal
  have ha : (0 : ℝ) < (a.d : ℝ) := Nat.cast_pos.mpr a.hd
  have hb : (0 : ℝ) < (b.d : ℝ) := Nat.cast_pos.mpr b.hd
  rw [decide_eq_true_eq, div_le_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

theorem QVal.lt_iff {a b : QVal} : a.lt b = true ↔ a.toReal < b.toReal := by
  unfold QVal.lt QVal.toReal
  have ha : (0 : ℝ) < (a.d : ℝ) := Nat.cast_pos.mpr a.hd
  have hb : (0 : ℝ) < (b.d : ℝ) := Nat.cast_pos.mpr b.hd
  rw [decide_eq_true_eq, div_lt_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

theorem QVal.invPos_toReal {a : QVal} (hpos : (QVal.ofInt 0).lt a = true) :
    (a.invPos).toReal = a.toReal⁻¹ := by
  have hreal : (0 : ℝ) < a.toReal := by
    have h := QVal.lt_iff.mp hpos; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
  have han : 0 < a.n := by
    unfold QVal.lt QVal.ofInt at hpos
    rw [decide_eq_true_eq] at hpos; dsimp only at hpos; omega
  unfold QVal.invPos
  rw [dif_pos han]; unfold QVal.toReal; dsimp only
  have hnat : ((a.n.natAbs : ℕ) : ℝ) = (a.n : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt han)]
  rw [hnat, Int.cast_natCast, inv_div]

theorem QVal.min_toReal (a b : QVal) : (a.min b).toReal = Min.min a.toReal b.toReal := by
  unfold QVal.min
  split_ifs with h
  · exact (min_eq_left (QVal.le_iff.mp h)).symm
  · have hgt : b.toReal ≤ a.toReal := by
      have hn : ¬ a.toReal ≤ b.toReal := mt QVal.le_iff.mpr h
      linarith
    exact (min_eq_right hgt).symm

theorem QVal.max_toReal (a b : QVal) : (a.max b).toReal = Max.max a.toReal b.toReal := by
  unfold QVal.max
  split_ifs with h
  · exact (max_eq_right (QVal.le_iff.mp h)).symm
  · have hgt : b.toReal ≤ a.toReal := by
      have hn : ¬ a.toReal ≤ b.toReal := mt QVal.le_iff.mpr h
      linarith
    exact (max_eq_left hgt).symm

/-- Rational endpoints of an interval `[lo, hi]`. The order `lo ≤ hi` is not required: `QIv.Mem` asks
for both bounds after the cast to `ℝ`, so an interval with a member has `lo ≤ hi`. -/
structure QIv where
  lo : QVal
  hi : QVal
  deriving DecidableEq

def QIv.Mem (I : QIv) (x : ℝ) : Prop := I.lo.toReal ≤ x ∧ x ≤ I.hi.toReal

def QIv.pt (q : QVal) : QIv := ⟨q, q⟩
def QIv.ptInt (k : ℤ) : QIv := QIv.pt (QVal.ofInt k)
def QIv.add (I J : QIv) : QIv := ⟨I.lo.add J.lo, I.hi.add J.hi⟩
def QIv.sub (I J : QIv) : QIv := ⟨I.lo.sub J.hi, I.hi.sub J.lo⟩
def QIv.neg (I : QIv) : QIv := ⟨I.hi.neg, I.lo.neg⟩

def QIv.mul (I J : QIv) : QIv :=
  let a := I.lo.mul J.lo; let b := I.lo.mul J.hi
  let c := I.hi.mul J.lo; let d := I.hi.mul J.hi
  ⟨(a.min b).min (c.min d), (a.max b).max (c.max d)⟩

def QIv.sq (I : QIv) : QIv :=
  if (QVal.ofInt 0).le I.lo then ⟨I.lo.mul I.lo, I.hi.mul I.hi⟩
  else if I.hi.le (QVal.ofInt 0) then ⟨I.hi.mul I.hi, I.lo.mul I.lo⟩
  else ⟨QVal.ofInt 0, (I.lo.mul I.lo).max (I.hi.mul I.hi)⟩

def QIv.invPos (I : QIv) : QIv := ⟨I.hi.invPos, I.lo.invPos⟩
def QIv.divPos (I J : QIv) : QIv := QIv.mul I (QIv.invPos J)

theorem QIv.pt_mem (q : QVal) : (QIv.pt q).Mem q.toReal := ⟨le_rfl, le_rfl⟩

theorem QIv.ptInt_mem (k : ℤ) : (QIv.ptInt k).Mem (k : ℝ) := by
  rw [← QVal.ofInt_toReal k]; exact QIv.pt_mem (QVal.ofInt k)

theorem QIv.add_mem {I J : QIv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.add J).Mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> (simp only [QIv.add, QVal.add_toReal]; linarith [hx.1, hx.2, hy.1, hy.2])

theorem QIv.sub_mem {I J : QIv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.sub J).Mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> (simp only [QIv.sub, QVal.sub_toReal]; linarith [hx.1, hx.2, hy.1, hy.2])

theorem QIv.neg_mem {I : QIv} {x : ℝ} (hx : I.Mem x) : (I.neg).Mem (-x) := by
  refine ⟨?_, ?_⟩ <;> (simp only [QIv.neg, QVal.neg_toReal]; linarith [hx.1, hx.2])

theorem QIv.mul_mem {I J : QIv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.mul J).Mem (x * y) := by
  have h1 : ∀ u v : ℝ, I.lo.toReal ≤ u → u ≤ I.hi.toReal → J.lo.toReal ≤ v → v ≤ J.hi.toReal →
      min (min (I.lo.toReal * J.lo.toReal) (I.lo.toReal * J.hi.toReal))
          (min (I.hi.toReal * J.lo.toReal) (I.hi.toReal * J.hi.toReal)) ≤ u * v ∧
      u * v ≤ max (max (I.lo.toReal * J.lo.toReal) (I.lo.toReal * J.hi.toReal))
                  (max (I.hi.toReal * J.lo.toReal) (I.hi.toReal * J.hi.toReal)) := by
    intro u v hu1 hu2 hv1 hv2
    have hmin_y : ∀ a : ℝ, min (a * J.lo.toReal) (a * J.hi.toReal) ≤ a * v ∧
        a * v ≤ max (a * J.lo.toReal) (a * J.hi.toReal) := by
      intro a
      rcases le_total 0 a with ha | ha
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv1 ha),
               (mul_le_mul_of_nonneg_left hv2 ha).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv2 ha),
               (mul_le_mul_of_nonpos_left hv1 ha).trans (le_max_left _ _)⟩
    have hmin_x : min (I.lo.toReal * v) (I.hi.toReal * v) ≤ u * v ∧
        u * v ≤ max (I.lo.toReal * v) (I.hi.toReal * v) := by
      rcases le_total 0 v with hv | hv
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hu1 hv),
               (mul_le_mul_of_nonneg_right hu2 hv).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu2 hv),
               (mul_le_mul_of_nonpos_right hu1 hv).trans (le_max_left _ _)⟩
    constructor
    · exact (min_le_min (hmin_y I.lo.toReal).1 (hmin_y I.hi.toReal).1).trans hmin_x.1
    · exact hmin_x.2.trans (max_le_max (hmin_y I.lo.toReal).2 (hmin_y I.hi.toReal).2)
  have h := h1 x y hx.1 hx.2 hy.1 hy.2
  refine ⟨?_, ?_⟩
  · simpa only [QIv.mul, QVal.min_toReal, QVal.mul_toReal] using h.1
  · simpa only [QIv.mul, QVal.max_toReal, QVal.mul_toReal] using h.2

theorem QIv.sq_mem {I : QIv} {x : ℝ} (hx : I.Mem x) : (I.sq).Mem (x ^ 2) := by
  unfold QIv.sq QIv.Mem
  split_ifs with h1 h2
  · have h1r : (0 : ℝ) ≤ I.lo.toReal := by
      have h := QVal.le_iff.mp h1; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
    simp only [QVal.mul_toReal]; constructor <;> nlinarith [hx.1, hx.2]
  · have h2r : I.hi.toReal ≤ 0 := by
      have h := QVal.le_iff.mp h2; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
    simp only [QVal.mul_toReal]; constructor <;> nlinarith [hx.1, hx.2]
  · simp only [QVal.ofInt_toReal, Int.cast_zero, QVal.max_toReal, QVal.mul_toReal]
    refine ⟨sq_nonneg x, ?_⟩
    rcases le_total 0 x with hx0 | hx0
    · have hle : x ^ 2 ≤ I.hi.toReal * I.hi.toReal := by nlinarith [hx0, hx.2]
      exact le_max_of_le_right hle
    · have hle : x ^ 2 ≤ I.lo.toReal * I.lo.toReal := by nlinarith [hx0, hx.1]
      exact le_max_of_le_left hle

theorem QIv.invPos_mem {I : QIv} {x : ℝ} (hpos : (QVal.ofInt 0).lt I.lo = true) (hx : I.Mem x) :
    (I.invPos).Mem x⁻¹ := by
  have hlo : (0 : ℝ) < I.lo.toReal := by
    have h := QVal.lt_iff.mp hpos; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
  have hx0 : 0 < x := lt_of_lt_of_le hlo hx.1
  have hhi_pos : (QVal.ofInt 0).lt I.hi = true := by
    rw [QVal.lt_iff, QVal.ofInt_toReal, Int.cast_zero]; exact lt_of_lt_of_le hx0 hx.2
  refine ⟨?_, ?_⟩
  · simp only [QIv.invPos, QVal.invPos_toReal hhi_pos]
    exact inv_anti₀ hx0 hx.2
  · simp only [QIv.invPos, QVal.invPos_toReal hpos]
    exact inv_anti₀ hlo hx.1

theorem QIv.divPos_mem {I J : QIv} {x y : ℝ} (hpos : (QVal.ofInt 0).lt J.lo = true)
    (hx : I.Mem x) (hy : J.Mem y) :
    (I.divPos J).Mem (x / y) := by
  rw [div_eq_mul_inv]
  exact QIv.mul_mem hx (QIv.invPos_mem hpos hy)

theorem QIv.sqrt_mem {I W : QIv} {x : ℝ} (hx : I.Mem x)
    (hw : (QVal.ofInt 0).lt W.lo = true ∧ (W.lo.mul W.lo).le I.lo = true ∧
          I.hi.le (W.hi.mul W.hi) = true ∧ (QVal.ofInt 0).le W.hi = true) :
    W.Mem (Real.sqrt x) := by
  have hhi_nn : (0 : ℝ) ≤ W.hi.toReal := by
    have h := QVal.le_iff.mp hw.2.2.2; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
  have h1 : W.lo.toReal ^ 2 ≤ x := by
    have h := QVal.le_iff.mp hw.2.1; rw [QVal.mul_toReal] at h; nlinarith [hx.1]
  have h2 : x ≤ W.hi.toReal ^ 2 := by
    have h := QVal.le_iff.mp hw.2.2.1; rw [QVal.mul_toReal] at h; nlinarith [hx.2]
  exact ⟨Real.le_sqrt_of_sq_le h1, (Real.sqrt_le_iff).mpr ⟨hhi_nn, h2⟩⟩

/-! #### Exact Real & Rational-Interval Block Step Functions -/

/-- First coordinate of `blockPt`. For `x > 0`, `dp2, dq2 ≥ 0`, `blockH2 dp2 dq2 x ≥ 0` and `s = ±1`,
the point `blockPt dp2 dq2 s x` has distance `√dp2` from `(0, 0)` and `√dq2` from `(x, 0)`
(`blockPt_dists`), on the side given by `s` when `blockH2 dp2 dq2 x > 0`. `blockStep` is the distance
between two such points. -/
noncomputable def blockU (dp2 dq2 x : ℝ) : ℝ := (dp2 - dq2 + x ^ 2) / (2 * x)
noncomputable def blockH2 (dp2 dq2 x : ℝ) : ℝ := dp2 - blockU dp2 dq2 x ^ 2
noncomputable def blockPt (dp2 dq2 s x : ℝ) : Pt2 :=
  (blockU dp2 dq2 x, s * Real.sqrt (blockH2 dp2 dq2 x))
noncomputable def blockStep (dp0 dq0 s0 dp1 dq1 s1 x : ℝ) : ℝ :=
  dist2 (blockPt dp0 dq0 s0 x) (blockPt dp1 dq1 s1 x)

noncomputable def G_AB (a : ℝ) : ℝ := blockStep 73 137 1 212 314 1 a
noncomputable def G_BC (b : ℝ) : ℝ := blockStep 250 205 1 5 34 1 b
noncomputable def G_CA (c : ℝ) : ℝ := blockStep 389 82 (-1) 481 148 (-1) c
noncomputable def F_pin (a : ℝ) : ℝ := G_CA (G_BC (G_AB a)) - a

def pinLO_q : QVal := ⟨15807105787, 5000000000, by decide⟩
def pinHI_q : QVal := ⟨1264568463, 400000000, by decide⟩

/-- Rational interval evaluation of one block step using 3 sqrt witnesses `(wh0, wh1, wd)`. -/
def blockStepQIv (dp0 dq0 s0 dp1 dq1 s1 : ℤ) (X wh0 wh1 wd : QIv) :
    Bool × (QIv × QIv) × (QIv × QIv) × QIv :=
  let z0 := QVal.ofInt 0
  let twoX := QIv.mul (QIv.ptInt 2) X
  let u0 := QIv.divPos (QIv.add (QIv.ptInt (dp0 - dq0)) X.sq) twoX
  let h0sq := QIv.sub (QIv.ptInt dp0) u0.sq
  let u1 := QIv.divPos (QIv.add (QIv.ptInt (dp1 - dq1)) X.sq) twoX
  let h1sq := QIv.sub (QIv.ptInt dp1) u1.sq
  let y0 := if s0 = 1 then wh0 else wh0.neg
  let y1 := if s1 = 1 then wh1 else wh1.neg
  let d2 := QIv.add (QIv.sub u0 u1).sq (QIv.sub y0 y1).sq
  let ok :=
    z0.lt twoX.lo &&
    (z0.lt wh0.lo && (wh0.lo.mul wh0.lo).le h0sq.lo && h0sq.hi.le (wh0.hi.mul wh0.hi) && z0.le wh0.hi) &&
    (z0.lt wh1.lo && (wh1.lo.mul wh1.lo).le h1sq.lo && h1sq.hi.le (wh1.hi.mul wh1.hi) && z0.le wh1.hi) &&
    (z0.lt wd.lo && (wd.lo.mul wd.lo).le d2.lo && d2.hi.le (wd.hi.mul wd.hi) && z0.le wd.hi)
  (ok, (u0, y0), (u1, y1), wd)

theorem blockStepQIv_sound {dp0 dq0 s0 dp1 dq1 s1 : ℤ}
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1)
    {X wh0 wh1 wd : QIv} {x : ℝ} (hx : X.Mem x)
    (hok : (blockStepQIv dp0 dq0 s0 dp1 dq1 s1 X wh0 wh1 wd).1 = true) :
    let res := blockStepQIv dp0 dq0 s0 dp1 dq1 s1 X wh0 wh1 wd
    0 < blockH2 dp0 dq0 x ∧ 0 < blockH2 dp1 dq1 x ∧
    res.2.1.1.Mem (blockPt dp0 dq0 s0 x).1 ∧ res.2.1.2.Mem (blockPt dp0 dq0 s0 x).2 ∧
    res.2.2.1.1.Mem (blockPt dp1 dq1 s1 x).1 ∧ res.2.2.1.2.Mem (blockPt dp1 dq1 s1 x).2 ∧
    res.2.2.2.Mem (blockStep dp0 dq0 s0 dp1 dq1 s1 x) := by
  dsimp only [blockStepQIv] at hok ⊢
  set twoX := QIv.mul (QIv.ptInt 2) X
  set u0 := QIv.divPos (QIv.add (QIv.ptInt (dp0 - dq0)) X.sq) twoX
  set h0sq := QIv.sub (QIv.ptInt dp0) u0.sq
  set u1 := QIv.divPos (QIv.add (QIv.ptInt (dp1 - dq1)) X.sq) twoX
  set h1sq := QIv.sub (QIv.ptInt dp1) u1.sq
  set y0 := if s0 = 1 then wh0 else wh0.neg
  set y1 := if s1 = 1 then wh1 else wh1.neg
  set d2 := QIv.add (QIv.sub u0 u1).sq (QIv.sub y0 y1).sq
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨h2x, ⟨⟨⟨hw0a, hw0b⟩, hw0c⟩, hw0d⟩⟩, ⟨⟨⟨hw1a, hw1b⟩, hw1c⟩, hw1d⟩⟩, ⟨⟨⟨hwda, hwdb⟩, hwdc⟩, hwdd⟩⟩
  have htwoX : twoX.Mem (2 * x) := by
    simpa [twoX] using QIv.mul_mem (QIv.ptInt_mem 2) hx
  have hu0 : u0.Mem (blockU dp0 dq0 x) := by
    unfold blockU
    have hnum : (QIv.add (QIv.ptInt (dp0 - dq0)) X.sq).Mem ((dp0 : ℝ) - (dq0 : ℝ) + x ^ 2) := by
      simpa [Int.cast_sub] using QIv.add_mem (QIv.ptInt_mem (dp0 - dq0)) (QIv.sq_mem hx)
    exact QIv.divPos_mem h2x hnum htwoX
  have hh0sq : h0sq.Mem (blockH2 dp0 dq0 x) := by
    unfold blockH2; exact QIv.sub_mem (QIv.ptInt_mem dp0) (QIv.sq_mem hu0)
  have hu1 : u1.Mem (blockU dp1 dq1 x) := by
    unfold blockU
    have hnum : (QIv.add (QIv.ptInt (dp1 - dq1)) X.sq).Mem ((dp1 : ℝ) - (dq1 : ℝ) + x ^ 2) := by
      simpa [Int.cast_sub] using QIv.add_mem (QIv.ptInt_mem (dp1 - dq1)) (QIv.sq_mem hx)
    exact QIv.divPos_mem h2x hnum htwoX
  have hh1sq : h1sq.Mem (blockH2 dp1 dq1 x) := by
    unfold blockH2; exact QIv.sub_mem (QIv.ptInt_mem dp1) (QIv.sq_mem hu1)
  have hrt0 : wh0.Mem (Real.sqrt (blockH2 dp0 dq0 x)) := QIv.sqrt_mem hh0sq ⟨hw0a, hw0b, hw0c, hw0d⟩
  have hrt1 : wh1.Mem (Real.sqrt (blockH2 dp1 dq1 x)) := QIv.sqrt_mem hh1sq ⟨hw1a, hw1b, hw1c, hw1d⟩
  have hh0_pos : 0 < blockH2 dp0 dq0 x := by
    have hlo : (0 : ℝ) < wh0.lo.toReal := by
      have h := QVal.lt_iff.mp hw0a; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
    have hle : wh0.lo.toReal * wh0.lo.toReal ≤ h0sq.lo.toReal := by
      have h := QVal.le_iff.mp hw0b; rwa [QVal.mul_toReal] at h
    nlinarith [hh0sq.1]
  have hh1_pos : 0 < blockH2 dp1 dq1 x := by
    have hlo : (0 : ℝ) < wh1.lo.toReal := by
      have h := QVal.lt_iff.mp hw1a; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
    have hle : wh1.lo.toReal * wh1.lo.toReal ≤ h1sq.lo.toReal := by
      have h := QVal.le_iff.mp hw1b; rwa [QVal.mul_toReal] at h
    nlinarith [hh1sq.1]
  have hy0 : y0.Mem ((s0 : ℝ) * Real.sqrt (blockH2 dp0 dq0 x)) := by
    dsimp only [y0]
    rcases hs0 with rfl | rfl
    · simp [hrt0]
    · simp only [show ¬((-1 : ℤ) = 1) by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact QIv.neg_mem hrt0
  have hy1 : y1.Mem ((s1 : ℝ) * Real.sqrt (blockH2 dp1 dq1 x)) := by
    dsimp only [y1]
    rcases hs1 with rfl | rfl
    · simp [hrt1]
    · simp only [show ¬((-1 : ℤ) = 1) by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact QIv.neg_mem hrt1
  have hd2_mem : d2.Mem
      (((blockPt dp0 dq0 s0 x).1 - (blockPt dp1 dq1 s1 x).1) ^ 2 +
       ((blockPt dp0 dq0 s0 x).2 - (blockPt dp1 dq1 s1 x).2) ^ 2) :=
    QIv.add_mem (QIv.sq_mem (QIv.sub_mem hu0 hu1)) (QIv.sq_mem (QIv.sub_mem hy0 hy1))
  have hdist_eq : blockStep dp0 dq0 s0 dp1 dq1 s1 x =
      Real.sqrt (((blockPt dp0 dq0 s0 x).1 - (blockPt dp1 dq1 s1 x).1) ^ 2 +
        ((blockPt dp0 dq0 s0 x).2 - (blockPt dp1 dq1 s1 x).2) ^ 2) := by
    unfold blockStep dist2; congr 1; ring
  have hd_mem : wd.Mem (blockStep dp0 dq0 s0 dp1 dq1 s1 x) := by
    rw [hdist_eq]; exact QIv.sqrt_mem hd2_mem ⟨hwda, hwdb, hwdc, hwdd⟩
  exact ⟨hh0_pos, hh1_pos, hu0, hy0, hu1, hy1, hd_mem⟩

/-- Three-block rational interval evaluation with 9 sqrt witnesses. -/
def pin3StepQIv (X : QIv) (w : Fin 9 → QIv) :=
  let ab := blockStepQIv 73 137 1 212 314 1 X (w 0) (w 1) (w 2)
  let bc := blockStepQIv 250 205 1 5 34 1 ab.2.2.2 (w 3) (w 4) (w 5)
  let ca := blockStepQIv 389 82 (-1) 481 148 (-1) bc.2.2.2 (w 6) (w 7) (w 8)
  (ab.1 && bc.1 && ca.1, ab, bc, ca)

private def sqrtWits_LO (i : Fin 9) : QIv :=
  match i.val with
  | 0 => ⟨⟨2141528681687, 10000000000000, by decide⟩, ⟨267691085211, 1250000000000, by decide⟩⟩
  | 1 => ⟨⟨510294675149, 1000000000000, by decide⟩, ⟨5102946751491, 10000000000000, by decide⟩⟩
  | 2 => ⟨⟨15043117879213, 2500000000000, by decide⟩, ⟨30086235758427, 5000000000000, by decide⟩⟩
  | 3 => ⟨⟨17873959014389, 1250000000000, by decide⟩, ⟨28598334423023, 2000000000000, by decide⟩⟩
  | 4 => ⟨⟨10771882650461, 5000000000000, by decide⟩, ⟨5385941325231, 2500000000000, by decide⟩⟩
  | 5 => ⟨⟨136127158904729, 10000000000000, by decide⟩, ⟨68063579452369, 5000000000000, by decide⟩⟩
  | 6 => ⟨⟨78752980602299, 10000000000000, by decide⟩, ⟨78752980602349, 10000000000000, by decide⟩⟩
  | 7 => ⟨⟨27222574456313, 2500000000000, by decide⟩, ⟨10889029782529, 1000000000000, by decide⟩⟩
  | _ => ⟨⟨30873253491, 9765625000, by decide⟩, ⟨15807105787441, 5000000000000, by decide⟩⟩

private def sqrtWits_HI (i : Fin 9) : QIv :=
  match i.val with
  | 0 => ⟨⟨133845551833, 625000000000, by decide⟩, ⟨2141528829329, 10000000000000, by decide⟩⟩
  | 1 => ⟨⟨1020589382251, 2000000000000, by decide⟩, ⟨637868363907, 1250000000000, by decide⟩⟩
  | 2 => ⟨⟨1203449430311, 200000000000, by decide⟩, ⟨60172471515551, 10000000000000, by decide⟩⟩
  | 3 => ⟨⟨71495836057519, 5000000000000, by decide⟩, ⟨893697950719, 62500000000, by decide⟩⟩
  | 4 => ⟨⟨21543765301249, 10000000000000, by decide⟩, ⟨17235012241, 8000000000, by decide⟩⟩
  | 5 => ⟨⟨68063579452487, 5000000000000, by decide⟩, ⟨6806357945249, 500000000000, by decide⟩⟩
  | 6 => ⟨⟨78752980602491, 10000000000000, by decide⟩, ⟨19688245150631, 2500000000000, by decide⟩⟩
  | 7 => ⟨⟨108890297825427, 10000000000000, by decide⟩, ⟨54445148912727, 5000000000000, by decide⟩⟩
  | _ => ⟨⟨31614211574781, 10000000000000, by decide⟩, ⟨493972055857, 156250000000, by decide⟩⟩

private def pinBOX : QIv := ⟨⟨31614, 10000, by decide⟩, ⟨31615, 10000, by decide⟩⟩

private def sqrtWits_BOX (i : Fin 9) : QIv :=
  match i.val with
  | 0 => ⟨⟨211, 1000, by decide⟩, ⟨451, 2000, by decide⟩⟩
  | 1 => ⟨⟨5069, 10000, by decide⟩, ⟨1307, 2500, by decide⟩⟩
  | 2 => ⟨⟨752, 125, by decide⟩, ⟨12037, 2000, by decide⟩⟩
  | 3 => ⟨⟨142979, 10000, by decide⟩, ⟨28601, 2000, by decide⟩⟩
  | 4 => ⟨⟨21539, 10000, by decide⟩, ⟨5387, 2500, by decide⟩⟩
  | 5 => ⟨⟨136093, 10000, by decide⟩, ⟨68081, 5000, by decide⟩⟩
  | 6 => ⟨⟨9821, 1250, by decide⟩, ⟨39469, 5000, by decide⟩⟩
  | 7 => ⟨⟨21749, 2000, by decide⟩, ⟨27259, 2500, by decide⟩⟩
  | _ => ⟨⟨25, 8, by decide⟩, ⟨31979, 10000, by decide⟩⟩

/-- Interval orientation determinant of three interval points. -/
def detQIv (p q r : QIv × QIv) : QIv :=
  QIv.sub (QIv.mul (QIv.sub q.1 p.1) (QIv.sub r.2 p.2))
          (QIv.mul (QIv.sub q.2 p.2) (QIv.sub r.1 p.1))

theorem detQIv_mem {p q r : QIv × QIv} {P Q R : Pt2}
    (hp : p.1.Mem P.1 ∧ p.2.Mem P.2) (hq : q.1.Mem Q.1 ∧ q.2.Mem Q.2)
    (hr : r.1.Mem R.1 ∧ r.2.Mem R.2) :
    (detQIv p q r).Mem (orientDet P Q R) := by
  unfold detQIv orientDet
  exact QIv.sub_mem
    (QIv.mul_mem (QIv.sub_mem hq.1 hp.1) (QIv.sub_mem hr.2 hp.2))
    (QIv.mul_mem (QIv.sub_mem hq.2 hp.2) (QIv.sub_mem hr.1 hp.1))

private def checkPinLO : Bool :=
  let r := pin3StepQIv (QIv.pt pinLO_q) sqrtWits_LO
  r.1 && pinLO_q.lt r.2.2.2.2.2.2.lo

private def checkPinHI : Bool :=
  let r := pin3StepQIv (QIv.pt pinHI_q) sqrtWits_HI
  r.1 && r.2.2.2.2.2.2.hi.lt pinHI_q

private def checkPinBOX : Bool :=
  let z0val := QVal.ofInt 0
  let r := pin3StepQIv pinBOX sqrtWits_BOX
  let ab := r.2.1; let bc := r.2.2.1; let ca := r.2.2.2
  let z0 : QIv × QIv := (QIv.ptInt 0, QIv.ptInt 0)
  let pAB0 := z0; let pAB1 := ab.2.1; let pAB2 := ab.2.2.1; let pAB3 := (pinBOX, QIv.ptInt 0)
  let dAB := (detQIv pAB0 pAB1 pAB2).hi.lt z0val &&
             (detQIv pAB0 pAB1 pAB3).hi.lt z0val &&
             (detQIv pAB0 pAB2 pAB3).hi.lt z0val &&
             (detQIv pAB1 pAB2 pAB3).hi.lt z0val
  let pBC0 := z0; let pBC1 := (ab.2.2.2, QIv.ptInt 0); let pBC2 := bc.2.1; let pBC3 := bc.2.2.1
  let dBC := z0val.lt (detQIv pBC0 pBC1 pBC2).lo &&
             z0val.lt (detQIv pBC0 pBC1 pBC3).lo &&
             z0val.lt (detQIv pBC0 pBC2 pBC3).lo &&
             z0val.lt (detQIv pBC1 pBC2 pBC3).lo
  let pCA0 := ca.2.1; let pCA1 := z0; let pCA2 := (bc.2.2.2, QIv.ptInt 0); let pCA3 := ca.2.2.1
  let dCA := (detQIv pCA0 pCA1 pCA2).hi.lt z0val &&
             z0val.lt (detQIv pCA0 pCA1 pCA3).lo &&
             z0val.lt (detQIv pCA0 pCA2 pCA3).lo &&
             (detQIv pCA1 pCA2 pCA3).hi.lt z0val
  r.1 && (pinBOX.lo.le pinLO_q && pinLO_q.le pinHI_q && pinHI_q.le pinBOX.hi) &&
    (z0val.lt pinBOX.lo && z0val.lt ab.2.2.2.lo && ab.2.2.2.hi.lt ⟨608, 100, by decide⟩ &&
      z0val.lt bc.2.2.2.lo) &&
    dAB && dBC && dCA

private theorem checkPinLO_true : checkPinLO = true := by decide
private theorem checkPinHI_true : checkPinHI = true := by decide
private theorem checkPinBOX_true : checkPinBOX = true := by decide

set_option maxHeartbeats 600000 in
/-- Exact algebraic 22-term expansion of `cayleyMenger4 d w x y z`. -/
theorem cayleyMenger4_eq_poly {N : ℕ} (d : Fin N → Fin N → ℝ)
    (h0 : ∀ i, d i i = 0) (hsym : ∀ i j, d i j = d j i) (w x y z : Fin N) :
    let s01 := d w x ^ 2; let s02 := d w y ^ 2; let s03 := d w z ^ 2
    let s12 := d x y ^ 2; let s13 := d x z ^ 2; let s23 := d y z ^ 2
    cayleyMenger4 d w x y z =
      -2 * s01 ^ 2 * s23 - 2 * s01 * s02 * s12 + 2 * s01 * s02 * s13 + 2 * s01 * s02 * s23 +
       2 * s01 * s03 * s12 - 2 * s01 * s03 * s13 + 2 * s01 * s03 * s23 + 2 * s01 * s12 * s23 +
       2 * s01 * s13 * s23 - 2 * s01 * s23 ^ 2 - 2 * s02 ^ 2 * s13 + 2 * s02 * s03 * s12 +
       2 * s02 * s03 * s13 - 2 * s02 * s03 * s23 + 2 * s02 * s12 * s13 - 2 * s02 * s13 ^ 2 +
       2 * s02 * s13 * s23 - 2 * s03 ^ 2 * s12 - 2 * s03 * s12 ^ 2 + 2 * s03 * s12 * s13 +
       2 * s03 * s12 * s23 - 2 * s12 * s13 * s23 := by
  have hdet5 : ∀ M : Matrix (Fin 5) (Fin 5) ℝ, M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det +
      M 0 4 * (M.submatrix Fin.succ (Fin.succAbove 4)).det := by
    intro M
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
      show (4 : Fin 5).val = 4 from rfl]
    norm_num; ring
  have hdet4 : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
    intro M
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num; ring
  have h5 : ∀ (a b c e f g : ℝ),
      Matrix.det (!![0, 1, 1, 1, 1;
                     1, 0, a, b, c;
                     1, a, 0, e, f;
                     1, b, e, 0, g;
                     1, c, f, g, 0] : Matrix (Fin 5) (Fin 5) ℝ) =
        -2 * a ^ 2 * g - 2 * a * b * e + 2 * a * b * f + 2 * a * b * g +
         2 * a * c * e - 2 * a * c * f + 2 * a * c * g + 2 * a * e * g +
         2 * a * f * g - 2 * a * g ^ 2 - 2 * b ^ 2 * f + 2 * b * c * e +
         2 * b * c * f - 2 * b * c * g + 2 * b * e * f - 2 * b * f ^ 2 +
         2 * b * f * g - 2 * c ^ 2 * e - 2 * c * e ^ 2 + 2 * c * e * f +
         2 * c * e * g - 2 * e * f * g := by
    intro a b c e f g
    have hs5 : ∀ i : Fin 4, Fin.succ i = (⟨i.val + 1, by omega⟩ : Fin 5) := fun _ => rfl
    have hs4 : ∀ i : Fin 3, Fin.succ i = (⟨i.val + 1, by omega⟩ : Fin 4) := fun _ => rfl
    rw [hdet5]
    simp only [hdet4, Matrix.det_fin_three, Matrix.submatrix_apply]
    simp only [sa5, sa4, hs5, hs4, Fin.val_mk, Matrix.of_apply,
      show (0 : Fin 5).val = 0 from rfl, show (1 : Fin 5).val = 1 from rfl,
      show (2 : Fin 5).val = 2 from rfl, show (3 : Fin 5).val = 3 from rfl,
      show (4 : Fin 5).val = 4 from rfl,
      show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl,
      Nat.reduceLT, Nat.reduceAdd, ↓reduceIte,
      fin5_0, fin5_1, fin5_2, fin5_3, fin5_4, fin5_mk]
    ring
  have hM : (Matrix.of fun r c : Fin 5 =>
      if hr : r.val = 0 then if c.val = 0 then (0 : ℝ) else 1
      else if hc : c.val = 0 then 1
      else (d ((![w, x, y, z] : Fin 4 → Fin N) ⟨r.val - 1, by omega⟩)
              ((![w, x, y, z] : Fin 4 → Fin N) ⟨c.val - 1, by omega⟩)) ^ 2) =
      !![0, 1, 1, 1, 1;
         1, 0, d w x ^ 2, d w y ^ 2, d w z ^ 2;
         1, d w x ^ 2, 0, d x y ^ 2, d x z ^ 2;
         1, d w y ^ 2, d x y ^ 2, 0, d y z ^ 2;
         1, d w z ^ 2, d x z ^ 2, d y z ^ 2, 0] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [fin4_mk, h0, hsym x w, hsym y w, hsym z w, hsym y x, hsym z x, hsym z y]
  dsimp only [cayleyMenger4]
  rw [hM, h5]

/-- Any 4 planar points have `cayleyMenger4 = 0`. -/
theorem planar_cayleyMenger4_eq_zero {N : ℕ} (P : Fin N → Pt2) (w x y z : Fin N) :
    cayleyMenger4 (fun i j => dist2 (P i) (P j)) w x y z = 0 := by
  rw [cayleyMenger4_eq_poly (fun i j => dist2 (P i) (P j))
        (fun i => dist2_self (P i)) (fun i j => dist2_symm (P i) (P j))]
  simp only [dist2_sq]
  -- Translate by P w so only 6 coordinates appear in ring!
  set x1 := (P x).1 - (P w).1; set y1 := (P x).2 - (P w).2
  set x2 := (P y).1 - (P w).1; set y2 := (P y).2 - (P w).2
  set x3 := (P z).1 - (P w).1; set y3 := (P z).2 - (P w).2
  have h12 : ((P y).1 - (P x).1) ^ 2 + ((P y).2 - (P x).2) ^ 2 = (x2 - x1) ^ 2 + (y2 - y1) ^ 2 := by
    dsimp only [x1, y1, x2, y2]; ring
  have h13 : ((P z).1 - (P x).1) ^ 2 + ((P z).2 - (P x).2) ^ 2 = (x3 - x1) ^ 2 + (y3 - y1) ^ 2 := by
    dsimp only [x1, y1, x3, y3]; ring
  have h23 : ((P z).1 - (P y).1) ^ 2 + ((P z).2 - (P y).2) ^ 2 = (x3 - x2) ^ 2 + (y3 - y2) ^ 2 := by
    dsimp only [x2, y2, x3, y3]; ring
  rw [h12, h13, h23]
  clear_value x1 y1 x2 y2 x3 y3
  ring

theorem cayleyMenger4_scale {N : ℕ} {d : Fin N → Fin N → ℝ}
    (h0 : ∀ i, d i i = 0) (hsym : ∀ i j, d i j = d j i) (lam : ℝ) (w x y z : Fin N) :
    cayleyMenger4 (fun i j => lam * d i j) w x y z = lam ^ 6 * cayleyMenger4 d w x y z := by
  rw [cayleyMenger4_eq_poly (fun i j => lam * d i j) (fun i => by rw [h0, mul_zero])
        (fun i j => by rw [hsym]),
      cayleyMenger4_eq_poly d h0 hsym]
  ring

/-- Distance identities for `blockPt dp2 dq2 s x`. -/
theorem blockPt_dists {dp2 dq2 s x : ℝ} (hs : s = 1 ∨ s = -1) (hx : 0 < x)
    (hdp : 0 ≤ dp2) (hdq : 0 ≤ dq2) (hh : 0 ≤ blockH2 dp2 dq2 x) :
    dist2 (0, 0) (blockPt dp2 dq2 s x) = Real.sqrt dp2 ∧
    dist2 (x, 0) (blockPt dp2 dq2 s x) = Real.sqrt dq2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hrt : Real.sqrt (blockH2 dp2 dq2 x) ^ 2 = blockH2 dp2 dq2 x := Real.sq_sqrt hh
  have hx0 : x ≠ 0 := ne_of_gt hx
  constructor
  · unfold dist2 blockPt
    have h1 : (blockU dp2 dq2 x - 0) ^ 2 + (s * Real.sqrt (blockH2 dp2 dq2 x) - 0) ^ 2 = dp2 := by
      have : (s * Real.sqrt (blockH2 dp2 dq2 x) - 0) ^ 2 = blockH2 dp2 dq2 x := by
        rw [sub_zero, mul_pow, hs2, one_mul, hrt]
      unfold blockH2 at this ⊢; linarith
    rw [h1]
  · unfold dist2 blockPt
    have h1 : (blockU dp2 dq2 x - x) ^ 2 + (s * Real.sqrt (blockH2 dp2 dq2 x) - 0) ^ 2 = dq2 := by
      have : (s * Real.sqrt (blockH2 dp2 dq2 x) - 0) ^ 2 = blockH2 dp2 dq2 x := by
        rw [sub_zero, mul_pow, hs2, one_mul, hrt]
      rw [this]; unfold blockH2 blockU; field_simp; ring
    rw [h1]

private theorem pin_tri_decomp (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∃ a b c : Fin 4, (![0, 1, 2, 5] : Fin 4 → Fin 6) a = x ∧ (![0, 1, 2, 5] : Fin 4 → Fin 6) b = y ∧ (![0, 1, 2, 5] : Fin 4 → Fin 6) c = z) ∨
    (∃ a b c : Fin 4, (![1, 2, 3, 4] : Fin 4 → Fin 6) a = x ∧ (![1, 2, 3, 4] : Fin 4 → Fin 6) b = y ∧ (![1, 2, 3, 4] : Fin 4 → Fin 6) c = z) ∨
    (∃ a b c : Fin 4, (![0, 3, 4, 5] : Fin 4 → Fin 6) a = x ∧ (![0, 3, 4, 5] : Fin 4 → Fin 6) b = y ∧ (![0, 3, 4, 5] : Fin 4 → Fin 6) c = z) ∨
    ((¬((x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0)) ∧ ¬((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ∧ ¬((x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3))) ∧
     (¬((x = 0 ∧ z = 5) ∨ (x = 5 ∧ z = 0)) ∧ ¬((x = 1 ∧ z = 2) ∨ (x = 2 ∧ z = 1)) ∧ ¬((x = 3 ∧ z = 4) ∨ (x = 4 ∧ z = 3))) ∧
     (¬((y = 0 ∧ z = 5) ∨ (y = 5 ∧ z = 0)) ∧ ¬((y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1)) ∧ ¬((y = 3 ∧ z = 4) ∨ (y = 4 ∧ z = 3)))) := by
  have hpart : ∀ u : Fin 6, (u = 0 ∨ u = 5) ∨ (u = 1 ∨ u = 2) ∨ (u = 3 ∨ u = 4) := by
    intro u; fin_cases u <;> simp
  have hAB : ∀ u : Fin 6, (u = 0 ∨ u = 5) ∨ (u = 1 ∨ u = 2) → ∃ a : Fin 4, (![0, 1, 2, 5] : Fin 4 → Fin 6) a = u := by
    rintro u ((rfl | rfl) | (rfl | rfl))
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hBC : ∀ u : Fin 6, (u = 1 ∨ u = 2) ∨ (u = 3 ∨ u = 4) → ∃ a : Fin 4, (![1, 2, 3, 4] : Fin 4 → Fin 6) a = u := by
    rintro u ((rfl | rfl) | (rfl | rfl))
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hAC : ∀ u : Fin 6, (u = 0 ∨ u = 5) ∨ (u = 3 ∨ u = 4) → ∃ a : Fin 4, (![0, 3, 4, 5] : Fin 4 → Fin 6) a = u := by
    rintro u ((rfl | rfl) | (rfl | rfl))
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hdiff : ∀ u v : Fin 6,
      (((u = 0 ∨ u = 5) ∧ (v = 1 ∨ v = 2)) ∨ ((u = 0 ∨ u = 5) ∧ (v = 3 ∨ v = 4)) ∨
       ((u = 1 ∨ u = 2) ∧ (v = 0 ∨ v = 5)) ∨ ((u = 1 ∨ u = 2) ∧ (v = 3 ∨ v = 4)) ∨
       ((u = 3 ∨ u = 4) ∧ (v = 0 ∨ v = 5)) ∨ ((u = 3 ∨ u = 4) ∧ (v = 1 ∨ v = 2))) →
      ¬((u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0)) ∧ ¬((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∧
      ¬((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
  rcases hpart x with hxA | hxB | hxC <;> rcases hpart y with hyA | hyB | hyC <;> rcases hpart z with hzA | hzB | hzC
  · rcases hAB x (Or.inl hxA) with ⟨a, ha⟩; rcases hAB y (Or.inl hyA) with ⟨b, hb⟩; rcases hAB z (Or.inl hzA) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · rcases hAB x (Or.inl hxA) with ⟨a, ha⟩; rcases hAB y (Or.inl hyA) with ⟨b, hb⟩; rcases hAB z (Or.inr hzB) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · rcases hAC x (Or.inl hxA) with ⟨a, ha⟩; rcases hAC y (Or.inl hyA) with ⟨b, hb⟩; rcases hAC z (Or.inr hzC) with ⟨c, hc⟩; exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩))
  · rcases hAB x (Or.inl hxA) with ⟨a, ha⟩; rcases hAB y (Or.inr hyB) with ⟨b, hb⟩; rcases hAB z (Or.inl hzA) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · rcases hAB x (Or.inl hxA) with ⟨a, ha⟩; rcases hAB y (Or.inr hyB) with ⟨b, hb⟩; rcases hAB z (Or.inr hzB) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hdiff x y (Or.inl ⟨hxA, hyB⟩), hdiff x z (Or.inr (Or.inl ⟨hxA, hzC⟩)), hdiff y z (Or.inr (Or.inr (Or.inr (Or.inl ⟨hyB, hzC⟩))))⟩))
  · rcases hAC x (Or.inl hxA) with ⟨a, ha⟩; rcases hAC y (Or.inr hyC) with ⟨b, hb⟩; rcases hAC z (Or.inl hzA) with ⟨c, hc⟩; exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hdiff x y (Or.inr (Or.inl ⟨hxA, hyC⟩)), hdiff x z (Or.inl ⟨hxA, hzB⟩), hdiff y z (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyC, hzB⟩)))))⟩))
  · rcases hAC x (Or.inl hxA) with ⟨a, ha⟩; rcases hAC y (Or.inr hyC) with ⟨b, hb⟩; rcases hAC z (Or.inr hzC) with ⟨c, hc⟩; exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩))
  · rcases hAB x (Or.inr hxB) with ⟨a, ha⟩; rcases hAB y (Or.inl hyA) with ⟨b, hb⟩; rcases hAB z (Or.inl hzA) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · rcases hAB x (Or.inr hxB) with ⟨a, ha⟩; rcases hAB y (Or.inl hyA) with ⟨b, hb⟩; rcases hAB z (Or.inr hzB) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hdiff x y (Or.inr (Or.inr (Or.inl ⟨hxB, hyA⟩))), hdiff x z (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxB, hzC⟩)))), hdiff y z (Or.inr (Or.inl ⟨hyA, hzC⟩))⟩))
  · rcases hAB x (Or.inr hxB) with ⟨a, ha⟩; rcases hAB y (Or.inr hyB) with ⟨b, hb⟩; rcases hAB z (Or.inl hzA) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · rcases hAB x (Or.inr hxB) with ⟨a, ha⟩; rcases hAB y (Or.inr hyB) with ⟨b, hb⟩; rcases hAB z (Or.inr hzB) with ⟨c, hc⟩; exact Or.inl ⟨a, b, c, ha, hb, hc⟩
  · rcases hBC x (Or.inl hxB) with ⟨a, ha⟩; rcases hBC y (Or.inl hyB) with ⟨b, hb⟩; rcases hBC z (Or.inr hzC) with ⟨c, hc⟩; exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hdiff x y (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxB, hyC⟩)))), hdiff x z (Or.inr (Or.inr (Or.inl ⟨hxB, hzA⟩))), hdiff y z (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hyC, hzA⟩)))))⟩))
  · rcases hBC x (Or.inl hxB) with ⟨a, ha⟩; rcases hBC y (Or.inr hyC) with ⟨b, hb⟩; rcases hBC z (Or.inl hzB) with ⟨c, hc⟩; exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)
  · rcases hBC x (Or.inl hxB) with ⟨a, ha⟩; rcases hBC y (Or.inr hyC) with ⟨b, hb⟩; rcases hBC z (Or.inr hzC) with ⟨c, hc⟩; exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)
  · rcases hAC x (Or.inr hxC) with ⟨a, ha⟩; rcases hAC y (Or.inl hyA) with ⟨b, hb⟩; rcases hAC z (Or.inl hzA) with ⟨c, hc⟩; exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hdiff x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxC, hyA⟩))))), hdiff x z (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxC, hzB⟩))))), hdiff y z (Or.inl ⟨hyA, hzB⟩)⟩))
  · rcases hAC x (Or.inr hxC) with ⟨a, ha⟩; rcases hAC y (Or.inl hyA) with ⟨b, hb⟩; rcases hAC z (Or.inr hzC) with ⟨c, hc⟩; exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hdiff x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxC, hyB⟩))))), hdiff x z (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxC, hzA⟩))))), hdiff y z (Or.inr (Or.inr (Or.inl ⟨hyB, hzA⟩)))⟩))
  · rcases hBC x (Or.inr hxC) with ⟨a, ha⟩; rcases hBC y (Or.inl hyB) with ⟨b, hb⟩; rcases hBC z (Or.inl hzB) with ⟨c, hc⟩; exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)
  · rcases hBC x (Or.inr hxC) with ⟨a, ha⟩; rcases hBC y (Or.inl hyB) with ⟨b, hb⟩; rcases hBC z (Or.inr hzC) with ⟨c, hc⟩; exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)
  · rcases hAC x (Or.inr hxC) with ⟨a, ha⟩; rcases hAC y (Or.inr hyC) with ⟨b, hb⟩; rcases hAC z (Or.inl hzA) with ⟨c, hc⟩; exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩))
  · rcases hBC x (Or.inr hxC) with ⟨a, ha⟩; rcases hBC y (Or.inr hyC) with ⟨b, hb⟩; rcases hBC z (Or.inl hzB) with ⟨c, hc⟩; exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)
  · rcases hBC x (Or.inr hxC) with ⟨a, ha⟩; rcases hBC y (Or.inr hyC) with ⟨b, hb⟩; rcases hBC z (Or.inr hzC) with ⟨c, hc⟩; exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc⟩)

set_option maxHeartbeats 2400000 in
/-- Part (b): IVT existence of `(astar, bstar, cstar)`, block realizations, `θ(d) ∈ Λ(E_pin) ∩ Σ`,
`CM_{1235} < 0`, `CM_{0123} < 0`, and non-realizability. -/
theorem E_pin_part_b :
    let χP := chirotopeOf P_pin_plus
    ∃ astar bstar cstar : ℝ,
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
      ¬ IsRealizable (angleVecOfLengths d)) := by
  -- Extract boolean certificates
  have hLO := checkPinLO_true
  have hHI := checkPinHI_true
  have hBOX := checkPinBOX_true
  unfold checkPinLO at hLO; simp only [Bool.and_eq_true] at hLO
  unfold checkPinHI at hHI; simp only [Bool.and_eq_true] at hHI
  unfold checkPinBOX at hBOX; simp only [Bool.and_eq_true] at hBOX
  rcases hBOX with ⟨⟨⟨⟨⟨hB_ok, ⟨⟨hB_sub1, hB_sub2⟩, hB_sub3⟩⟩, ⟨⟨⟨hB_b1, hB_b2⟩, hB_b3⟩, hB_b4⟩⟩,
    ⟨⟨⟨hB_dAB1, hB_dAB2⟩, hB_dAB3⟩, hB_dAB4⟩⟩,
    ⟨⟨⟨hB_dBC1, hB_dBC2⟩, hB_dBC3⟩, hB_dBC4⟩⟩,
    ⟨⟨⟨hB_dCA1, hB_dCA2⟩, hB_dCA3⟩, hB_dCA4⟩⟩
  have hLO_le_HI : pinLO_q.toReal ≤ pinHI_q.toReal := QVal.le_iff.mp hB_sub2
  -- Evaluate F_pin(LO) > 0 and F_pin(HI) < 0
  have hF_LO_pos : 0 < F_pin pinLO_q.toReal := by
    have hLO1 := hLO.1
    dsimp only [pin3StepQIv] at hLO1
    simp only [Bool.and_eq_true] at hLO1
    rcases hLO1 with ⟨⟨h1, h2⟩, h3⟩
    have hgt := hLO.2
    have s1 := blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) (QIv.pt_mem pinLO_q) h1
    have s2 := blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) s1.2.2.2.2.2.2 h2
    have s3 := blockStepQIv_sound (Or.inr rfl) (Or.inr rfl) s2.2.2.2.2.2.2 h3
    have hlo_lt : pinLO_q.toReal < (pin3StepQIv (QIv.pt pinLO_q) sqrtWits_LO).2.2.2.2.2.2.lo.toReal :=
      QVal.lt_iff.mp hgt
    have ha2 : (pin3StepQIv (QIv.pt pinLO_q) sqrtWits_LO).2.2.2.2.2.2.lo.toReal ≤
        G_CA (G_BC (G_AB pinLO_q.toReal)) := by
      simpa [G_AB, G_BC, G_CA, pin3StepQIv] using s3.2.2.2.2.2.2.1
    unfold F_pin; linarith
  have hF_HI_neg : F_pin pinHI_q.toReal < 0 := by
    have hHI1 := hHI.1
    dsimp only [pin3StepQIv] at hHI1
    simp only [Bool.and_eq_true] at hHI1
    rcases hHI1 with ⟨⟨h1, h2⟩, h3⟩
    have hlt := hHI.2
    have s1 := blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) (QIv.pt_mem pinHI_q) h1
    have s2 := blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) s1.2.2.2.2.2.2 h2
    have s3 := blockStepQIv_sound (Or.inr rfl) (Or.inr rfl) s2.2.2.2.2.2.2 h3
    have hhi_lt : (pin3StepQIv (QIv.pt pinHI_q) sqrtWits_HI).2.2.2.2.2.2.hi.toReal < pinHI_q.toReal :=
      QVal.lt_iff.mp hlt
    have ha2 : G_CA (G_BC (G_AB pinHI_q.toReal)) ≤
        (pin3StepQIv (QIv.pt pinHI_q) sqrtWits_HI).2.2.2.2.2.2.hi.toReal := by
      simpa [G_AB, G_BC, G_CA, pin3StepQIv] using s3.2.2.2.2.2.2.2
    unfold F_pin; linarith
  -- Continuity of F_pin on [pinLO_q, pinHI_q]
  have hmem_BOX : ∀ a ∈ Set.Icc pinLO_q.toReal pinHI_q.toReal, pinBOX.Mem a := by
    intro a ha
    exact ⟨(QVal.le_iff.mp hB_sub1).trans ha.1, ha.2.trans (QVal.le_iff.mp hB_sub3)⟩
  have hcont_block : ∀ (dp0 dq0 s0 dp1 dq1 s1 : ℝ) (S : Set ℝ),
      (∀ x ∈ S, x ≠ 0) → ContinuousOn (blockStep dp0 dq0 s0 dp1 dq1 s1) S := by
    intro dp0 dq0 s0 dp1 dq1 s1 S hne
    have hcu : ∀ dp dq, ContinuousOn (blockU dp dq) S := fun dp dq =>
      (continuousOn_const.add (continuousOn_id.pow 2)).div
        (continuousOn_const.mul continuousOn_id) (fun x hx => mul_ne_zero (by norm_num) (hne x hx))
    have hch : ∀ dp dq, ContinuousOn (fun x => Real.sqrt (blockH2 dp dq x)) S := fun dp dq =>
      (continuousOn_const.sub ((hcu dp dq).pow 2)).sqrt
    unfold blockStep dist2 blockPt
    exact ((((hcu dp1 dq1).sub (hcu dp0 dq0)).pow 2).add
      (((continuousOn_const.mul (hch dp1 dq1)).sub (continuousOn_const.mul (hch dp0 dq0))).pow 2)).sqrt
  have hB_ok3 : (pin3StepQIv pinBOX sqrtWits_BOX).2.1.1 = true ∧
      (pin3StepQIv pinBOX sqrtWits_BOX).2.2.1.1 = true ∧
      (pin3StepQIv pinBOX sqrtWits_BOX).2.2.2.1 = true := by
    have h := hB_ok; dsimp only [pin3StepQIv] at h; simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hcont_F : ContinuousOn F_pin (Set.Icc pinLO_q.toReal pinHI_q.toReal) := by
    rcases hB_ok3 with ⟨h1, h2, h3⟩
    have ha_pos : ∀ a ∈ Set.Icc pinLO_q.toReal pinHI_q.toReal, a ≠ 0 := fun a ha => by
      have hm := hmem_BOX a ha
      have hpos : (0 : ℝ) < pinBOX.lo.toReal := by
        have h := QVal.lt_iff.mp hB_b1; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
      linarith [hm.1]
    have hAB_c : ContinuousOn G_AB (Set.Icc pinLO_q.toReal pinHI_q.toReal) :=
      hcont_block 73 137 1 212 314 1 _ ha_pos
    have hb_mem : ∀ a ∈ Set.Icc pinLO_q.toReal pinHI_q.toReal,
        (pin3StepQIv pinBOX sqrtWits_BOX).2.1.2.2.2.Mem (G_AB a) := fun a ha => by
      simpa [G_AB, pin3StepQIv] using (blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) (hmem_BOX a ha) h1).2.2.2.2.2.2
    have hBC_c : ContinuousOn (fun a => G_BC (G_AB a)) (Set.Icc pinLO_q.toReal pinHI_q.toReal) :=
      (hcont_block 250 205 1 5 34 1 (G_AB '' Set.Icc pinLO_q.toReal pinHI_q.toReal) (by
        rintro _ ⟨a, ha, rfl⟩
        have hpos : (0 : ℝ) < (pin3StepQIv pinBOX sqrtWits_BOX).2.1.2.2.2.lo.toReal := by
          have h := QVal.lt_iff.mp hB_b2; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
        linarith [(hb_mem a ha).1])).comp hAB_c (Set.mapsTo_image _ _)
    have hc_mem : ∀ a ∈ Set.Icc pinLO_q.toReal pinHI_q.toReal,
        (pin3StepQIv pinBOX sqrtWits_BOX).2.2.1.2.2.2.Mem (G_BC (G_AB a)) := fun a ha => by
      simpa [G_BC, pin3StepQIv] using (blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) (hb_mem a ha) h2).2.2.2.2.2.2
    have hCA_c : ContinuousOn (fun a => G_CA (G_BC (G_AB a))) (Set.Icc pinLO_q.toReal pinHI_q.toReal) :=
      (hcont_block 389 82 (-1) 481 148 (-1)
        ((fun a => G_BC (G_AB a)) '' Set.Icc pinLO_q.toReal pinHI_q.toReal) (by
          rintro _ ⟨a, ha, rfl⟩
          have hpos : (0 : ℝ) < (pin3StepQIv pinBOX sqrtWits_BOX).2.2.1.2.2.2.lo.toReal := by
            have h := QVal.lt_iff.mp hB_b4; rwa [QVal.ofInt_toReal, Int.cast_zero] at h
          linarith [(hc_mem a ha).1])).comp hBC_c (Set.mapsTo_image _ _)
    exact hCA_c.sub continuousOn_id
  -- Apply IVT!
  have h0_mem : (0 : ℝ) ∈ Set.Icc (F_pin pinHI_q.toReal) (F_pin pinLO_q.toReal) :=
    ⟨le_of_lt hF_HI_neg, le_of_lt hF_LO_pos⟩
  rcases intermediate_value_Icc' hLO_le_HI hcont_F h0_mem with ⟨astar, hastar_icc, hF0⟩
  let bstar := G_AB astar
  let cstar := G_BC bstar
  have hGCA_eq : G_CA cstar = astar := by
    unfold F_pin at hF0; dsimp only [bstar, cstar]; linarith
  -- Box enclosures for astar, bstar, cstar and the 3 block point placements
  rcases hB_ok3 with ⟨h1, h2, h3⟩
  have ha_box : pinBOX.Mem astar := hmem_BOX astar hastar_icc
  have sAB := blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) ha_box h1
  have hb_box : (pin3StepQIv pinBOX sqrtWits_BOX).2.1.2.2.2.Mem bstar := by
    simpa [bstar, G_AB, pin3StepQIv] using sAB.2.2.2.2.2.2
  have sBC := blockStepQIv_sound (Or.inl rfl) (Or.inl rfl) hb_box h2
  have hc_box : (pin3StepQIv pinBOX sqrtWits_BOX).2.2.1.2.2.2.Mem cstar := by
    simpa [cstar, G_BC, pin3StepQIv] using sBC.2.2.2.2.2.2
  have sCA := blockStepQIv_sound (Or.inr rfl) (Or.inr rfl) hc_box h3
  rw [Int.cast_one] at sAB sBC
  rw [Int.cast_neg, Int.cast_one] at sCA
  have ha_pos : 0 < astar := by
    have h : (0 : ℝ) < pinBOX.lo.toReal := by
      have h' := QVal.lt_iff.mp hB_b1; rwa [QVal.ofInt_toReal, Int.cast_zero] at h'
    linarith [ha_box.1]
  have hb_pos : 0 < bstar := by
    have h : (0 : ℝ) < (pin3StepQIv pinBOX sqrtWits_BOX).2.1.2.2.2.lo.toReal := by
      have h' := QVal.lt_iff.mp hB_b2; rwa [QVal.ofInt_toReal, Int.cast_zero] at h'
    linarith [hb_box.1]
  have hb_lt : bstar < 608 / 100 := by
    have h : (pin3StepQIv pinBOX sqrtWits_BOX).2.1.2.2.2.hi.toReal < (608 / 100 : ℝ) := by
      have h' := QVal.lt_iff.mp hB_b3
      have h608 : (⟨608, 100, by decide⟩ : QVal).toReal = (608 / 100 : ℝ) := by
        unfold QVal.toReal; norm_num
      linarith
    linarith [hb_box.2]
  have hc_pos : 0 < cstar := by
    have h : (0 : ℝ) < (pin3StepQIv pinBOX sqrtWits_BOX).2.2.1.2.2.2.lo.toReal := by
      have h' := QVal.lt_iff.mp hB_b4; rwa [QVal.ofInt_toReal, Int.cast_zero] at h'
    linarith [hc_box.1]
  -- Define d and the 3 explicit block realizations Q_AB, Q_BC, Q_CA
  let d : Fin 6 → Fin 6 → ℝ := fun x y =>
    if (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) then astar
    else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then bstar
    else if (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) then cstar
    else dist2 (Delta_pin x) (Delta_pin y)
  -- Helper for Delta_pin distances
  have hDL_dist : ∀ x y : Fin 6, dist2 (Delta_pin x) (Delta_pin y) =
      Real.sqrt (((Delta_pin_int y).1 - (Delta_pin_int x).1 : ℤ) ^ 2 +
                 ((Delta_pin_int y).2 - (Delta_pin_int x).2 : ℤ) ^ 2 : ℝ) := by
    intro x y; rw [Delta_pin_eq_int]; unfold dist2 ptsOfInt; push_cast; rfl
  -- Helper: from 4 strictly signed increasing-triple dets on Fin 4 → Pt2, deduce IsConfig and chirotope
  have hcfg4_of_signs : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6)
      (s012 s013 s023 s123 : ℤ),
      (∀ i j k : Fin 4, i < j → j < k →
        chi6OfMask key6_P (blk i) (blk j) (blk k) =
          if i = 0 ∧ j = 1 ∧ k = 2 then s012
          else if i = 0 ∧ j = 1 ∧ k = 3 then s013
          else if i = 0 ∧ j = 2 ∧ k = 3 then s023
          else s123) →
      (s012 = 1 → 0 < orientDet (Q 0) (Q 1) (Q 2)) →
      (s012 = -1 → orientDet (Q 0) (Q 1) (Q 2) < 0) →
      (s012 = 1 ∨ s012 = -1) →
      (s013 = 1 → 0 < orientDet (Q 0) (Q 1) (Q 3)) →
      (s013 = -1 → orientDet (Q 0) (Q 1) (Q 3) < 0) →
      (s013 = 1 ∨ s013 = -1) →
      (s023 = 1 → 0 < orientDet (Q 0) (Q 2) (Q 3)) →
      (s023 = -1 → orientDet (Q 0) (Q 2) (Q 3) < 0) →
      (s023 = 1 ∨ s023 = -1) →
      (s123 = 1 → 0 < orientDet (Q 1) (Q 2) (Q 3)) →
      (s123 = -1 → orientDet (Q 1) (Q 2) (Q 3) < 0) →
      (s123 = 1 ∨ s123 = -1) →
      IsConfig Q ∧ ∀ i j k : Fin 4, chirotopeOf Q i j k = chirotopeOf P_pin_plus (blk i) (blk j) (blk k) := by
    intro Q blk s012 s013 s023 s123 hblk_s hp0 hn0 hv0 hp1 hn1 hv1 hp2 hn2 hv2 hp3 hn3 hv3
    have hsgn : ∀ i j k : Fin 4, i < j → j < k →
        orientDet (Q i) (Q j) (Q k) ≠ 0 ∧
        chirotopeOf Q i j k = chirotopeOf P_pin_plus (blk i) (blk j) (blk k) := by
      intro i j k hij hjk
      rw [chirotopeOf_P_pin_plus, hblk_s i j k hij hjk]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | (exfalso; revert hij hjk; decide) | (
          simp only [Fin.mk_eq_zero, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
          first
          | (rcases hv0 with rfl | rfl
             · exact ⟨ne_of_gt (hp0 rfl), signR_eq_one_iff.mpr (hp0 rfl)⟩
             · exact ⟨ne_of_lt (hn0 rfl), signR_eq_neg_one_iff.mpr (hn0 rfl)⟩)
          | (rcases hv1 with rfl | rfl
             · exact ⟨ne_of_gt (hp1 rfl), signR_eq_one_iff.mpr (hp1 rfl)⟩
             · exact ⟨ne_of_lt (hn1 rfl), signR_eq_neg_one_iff.mpr (hn1 rfl)⟩)
          | (rcases hv2 with rfl | rfl
             · exact ⟨ne_of_gt (hp2 rfl), signR_eq_one_iff.mpr (hp2 rfl)⟩
             · exact ⟨ne_of_lt (hn2 rfl), signR_eq_neg_one_iff.mpr (hn2 rfl)⟩)
          | (rcases hv3 with rfl | rfl
             · exact ⟨ne_of_gt (hp3 rfl), signR_eq_one_iff.mpr (hp3 rfl)⟩
             · exact ⟨ne_of_lt (hn3 rfl), signR_eq_neg_one_iff.mpr (hn3 rfl)⟩))
    have hall_det : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → orientDet (Q i) (Q j) (Q k) ≠ 0 := by
      intro i j k hij hik hjk
      rcases lt_trichotomy i j with h1 | h1 | h1
      · rcases lt_trichotomy j k with h2 | h2 | h2
        · exact (hsgn i j k h1 h2).1
        · exact absurd h2 hjk
        · rcases lt_trichotomy i k with h3 | h3 | h3
          · rw [orientDet_swap23]; exact neg_ne_zero.mpr (hsgn i k j h3 h2).1
          · exact absurd h3 hik
          · rw [orientDet_cyc (Q k) (Q i) (Q j)]; exact (hsgn k i j h3 h1).1
      · exact absurd h1 hij
      · rcases lt_trichotomy i k with h2 | h2 | h2
        · rw [orientDet_swap12]; exact neg_ne_zero.mpr (hsgn j i k h1 h2).1
        · exact absurd h2 hik
        · rcases lt_trichotomy j k with h3 | h3 | h3
          · rw [← orientDet_cyc (Q i) (Q j) (Q k)]; exact (hsgn j k i h3 h2).1
          · exact absurd h3 hjk
          · rw [orientDet_swap12, orientDet_cyc (Q k) (Q j) (Q i)]; exact neg_ne_zero.mpr (hsgn k j i h3 h1).1
    have hQcfg : IsConfig Q := by
      refine ⟨fun i j hij => ?_, hall_det⟩
      by_contra hne
      have hex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;>
          first
          | contradiction
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
      rcases hex with ⟨k, hki, hkj⟩
      have hd := hall_det i j k hne hki.symm hkj.symm
      rw [hij] at hd; unfold orientDet at hd; exact hd (by ring)
    have hQalt := chirotopeOf_isAltSign hQcfg
    have hPalt := chirotopeOf_isAltSign isConfig_P_pin_plus
    refine ⟨hQcfg, fun a b c => ?_⟩
    by_cases hab : a = b
    · subst hab; rw [hQalt.eq_zero_of_eq12, hPalt.eq_zero_of_eq12]
    by_cases hac : a = c
    · subst hac; rw [hQalt.eq_zero_of_eq13, hPalt.eq_zero_of_eq13]
    by_cases hbc : b = c
    · subst hbc; rw [hQalt.eq_zero_of_eq23, hPalt.eq_zero_of_eq23]
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact (hsgn a b c h1 h2).2
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · have := hQalt.2.2 a c b; have := hPalt.2.2 (blk a) (blk c) (blk b); have := (hsgn a c b h3 h2).2; omega
        · have := hQalt.2.1 c a b; have := hQalt.2.2 a c b
          have := hPalt.2.1 (blk c) (blk a) (blk b); have := hPalt.2.2 (blk a) (blk c) (blk b)
          have := (hsgn c a b h3 h1).2; omega
    · rcases lt_or_gt_of_ne hac with h2 | h2
      · have := hQalt.2.1 b a c; have := hPalt.2.1 (blk b) (blk a) (blk c); have := (hsgn b a c h1 h2).2; omega
      · rcases lt_or_gt_of_ne hbc with h3 | h3
        · have := hQalt.2.2 b c a; have := hQalt.2.1 b a c
          have := hPalt.2.2 (blk b) (blk c) (blk a); have := hPalt.2.1 (blk b) (blk a) (blk c)
          have := (hsgn b c a h3 h2).2; omega
        · have := hQalt.2.1 c b a; have := hQalt.2.2 b c a; have := hQalt.2.1 b a c
          have := hPalt.2.1 (blk c) (blk b) (blk a); have := hPalt.2.2 (blk b) (blk c) (blk a); have := hPalt.2.1 (blk b) (blk a) (blk c)
          have := (hsgn c b a h3 h1).2; omega
  -- Construct the 3 block embeddings Q_AB, Q_BC, Q_CA
  have hdet_lt0 : ∀ (p q r : QIv × QIv) {P Q R : Pt2},
      p.1.Mem P.1 → p.2.Mem P.2 → q.1.Mem Q.1 → q.2.Mem Q.2 → r.1.Mem R.1 → r.2.Mem R.2 →
      (detQIv p q r).hi.lt (QVal.ofInt 0) = true →
      orientDet P Q R < 0 := fun p q r {P Q R} hpx hpy hqx hqy hrx hry hlt => by
    have hm := detQIv_mem (p := p) (q := q) (r := r) (P := P) (Q := Q) (R := R)
      ⟨hpx, hpy⟩ ⟨hqx, hqy⟩ ⟨hrx, hry⟩
    have hhi := QVal.lt_iff.mp hlt; rw [QVal.ofInt_toReal, Int.cast_zero] at hhi
    exact lt_of_le_of_lt hm.2 hhi
  have hdet_gt0 : ∀ (p q r : QIv × QIv) {P Q R : Pt2},
      p.1.Mem P.1 → p.2.Mem P.2 → q.1.Mem Q.1 → q.2.Mem Q.2 → r.1.Mem R.1 → r.2.Mem R.2 →
      (QVal.ofInt 0).lt (detQIv p q r).lo = true →
      0 < orientDet P Q R := fun p q r {P Q R} hpx hpy hqx hqy hrx hry hlt => by
    have hm := detQIv_mem (p := p) (q := q) (r := r) (P := P) (Q := Q) (R := R)
      ⟨hpx, hpy⟩ ⟨hqx, hqy⟩ ⟨hrx, hry⟩
    have hlo := QVal.lt_iff.mp hlt; rw [QVal.ofInt_toReal, Int.cast_zero] at hlo
    exact lt_of_lt_of_le hlo hm.1
  let rB := pin3StepQIv pinBOX sqrtWits_BOX
  let z0I : QIv × QIv := (QIv.ptInt 0, QIv.ptInt 0)
  let Q_AB : Fin 4 → Pt2 := ![(0, 0), blockPt 73 137 1 astar, blockPt 212 314 1 astar, (astar, 0)]
  let Q_BC : Fin 4 → Pt2 := ![(0, 0), (bstar, 0), blockPt 250 205 1 bstar, blockPt 5 34 1 bstar]
  let Q_CA : Fin 4 → Pt2 := ![blockPt 389 82 (-1) cstar, (0, 0), (cstar, 0), blockPt 481 148 (-1) cstar]
  have hAB_ok : IsConfig Q_AB ∧
      (∀ i j k : Fin 4, chirotopeOf Q_AB i j k = chirotopeOf P_pin_plus ((![0, 1, 2, 5] : Fin 4 → Fin 6) i)
        ((![0, 1, 2, 5] : Fin 4 → Fin 6) j) ((![0, 1, 2, 5] : Fin 4 → Fin 6) k)) ∧
      (∀ i j : Fin 4, dist2 (Q_AB i) (Q_AB j) = d ((![0, 1, 2, 5] : Fin 4 → Fin 6) i) ((![0, 1, 2, 5] : Fin 4 → Fin 6) j)) := by
    have hz : (QIv.ptInt 0).Mem (0 : ℝ) := by simpa using QIv.ptInt_mem 0
    have h012 : orientDet (Q_AB 0) (Q_AB 1) (Q_AB 2) < 0 :=
      hdet_lt0 z0I rB.2.1.2.1 rB.2.1.2.2.1 hz hz sAB.2.2.1 sAB.2.2.2.1 sAB.2.2.2.2.1 sAB.2.2.2.2.2.1 hB_dAB1
    have h013 : orientDet (Q_AB 0) (Q_AB 1) (Q_AB 3) < 0 :=
      hdet_lt0 z0I rB.2.1.2.1 (pinBOX, QIv.ptInt 0) hz hz sAB.2.2.1 sAB.2.2.2.1 ha_box hz hB_dAB2
    have h023 : orientDet (Q_AB 0) (Q_AB 2) (Q_AB 3) < 0 :=
      hdet_lt0 z0I rB.2.1.2.2.1 (pinBOX, QIv.ptInt 0) hz hz sAB.2.2.2.2.1 sAB.2.2.2.2.2.1 ha_box hz hB_dAB3
    have h123 : orientDet (Q_AB 1) (Q_AB 2) (Q_AB 3) < 0 :=
      hdet_lt0 rB.2.1.2.1 rB.2.1.2.2.1 (pinBOX, QIv.ptInt 0) sAB.2.2.1 sAB.2.2.2.1 sAB.2.2.2.2.1 sAB.2.2.2.2.2.1 ha_box hz hB_dAB4
    have hc := hcfg4_of_signs Q_AB ![0, 1, 2, 5] (-1) (-1) (-1) (-1) (by decide)
      (by omega) (fun _ => h012) (Or.inr rfl)
      (by omega) (fun _ => h013) (Or.inr rfl)
      (by omega) (fun _ => h023) (Or.inr rfl)
      (by omega) (fun _ => h123) (Or.inr rfl)
    refine ⟨hc.1, hc.2, fun i j => ?_⟩
    have hd1 := blockPt_dists (dp2 := 73) (dq2 := 137) (Or.inl rfl) ha_pos (by norm_num) (by norm_num) (le_of_lt sAB.1)
    have hd2 := blockPt_dists (dp2 := 212) (dq2 := 314) (Or.inl rfl) ha_pos (by norm_num) (by norm_num) (le_of_lt sAB.2.1)
    have hd03 : dist2 (0, 0) (astar, 0) = astar := by
      unfold dist2; simp [Real.sqrt_sq (le_of_lt ha_pos)]
    fin_cases i <;> fin_cases j <;>
      simp only [Q_AB, d, fin4_mk, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte,
        dist2_self]
    all_goals first
      | rfl
      | exact hd03 | (rw [dist2_symm]; exact hd03)
      | (rw [hd1.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd1.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd1.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd1.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd2.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd2.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd2.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd2.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (exact rfl) | (rw [dist2_symm]; exact rfl)
  have hBC_ok : IsConfig Q_BC ∧
      (∀ i j k : Fin 4, chirotopeOf Q_BC i j k = chirotopeOf P_pin_plus ((![1, 2, 3, 4] : Fin 4 → Fin 6) i)
        ((![1, 2, 3, 4] : Fin 4 → Fin 6) j) ((![1, 2, 3, 4] : Fin 4 → Fin 6) k)) ∧
      (∀ i j : Fin 4, dist2 (Q_BC i) (Q_BC j) = d ((![1, 2, 3, 4] : Fin 4 → Fin 6) i) ((![1, 2, 3, 4] : Fin 4 → Fin 6) j)) := by
    have hz : (QIv.ptInt 0).Mem (0 : ℝ) := by simpa using QIv.ptInt_mem 0
    have h012 : 0 < orientDet (Q_BC 0) (Q_BC 1) (Q_BC 2) :=
      hdet_gt0 z0I (rB.2.1.2.2.2, QIv.ptInt 0) rB.2.2.1.2.1 hz hz hb_box hz sBC.2.2.1 sBC.2.2.2.1 hB_dBC1
    have h013 : 0 < orientDet (Q_BC 0) (Q_BC 1) (Q_BC 3) :=
      hdet_gt0 z0I (rB.2.1.2.2.2, QIv.ptInt 0) rB.2.2.1.2.2.1 hz hz hb_box hz sBC.2.2.2.2.1 sBC.2.2.2.2.2.1 hB_dBC2
    have h023 : 0 < orientDet (Q_BC 0) (Q_BC 2) (Q_BC 3) :=
      hdet_gt0 z0I rB.2.2.1.2.1 rB.2.2.1.2.2.1 hz hz sBC.2.2.1 sBC.2.2.2.1 sBC.2.2.2.2.1 sBC.2.2.2.2.2.1 hB_dBC3
    have h123 : 0 < orientDet (Q_BC 1) (Q_BC 2) (Q_BC 3) :=
      hdet_gt0 (rB.2.1.2.2.2, QIv.ptInt 0) rB.2.2.1.2.1 rB.2.2.1.2.2.1 hb_box hz sBC.2.2.1 sBC.2.2.2.1 sBC.2.2.2.2.1 sBC.2.2.2.2.2.1 hB_dBC4
    have hc := hcfg4_of_signs Q_BC ![1, 2, 3, 4] 1 1 1 1 (by decide)
      (fun _ => h012) (by omega) (Or.inl rfl)
      (fun _ => h013) (by omega) (Or.inl rfl)
      (fun _ => h023) (by omega) (Or.inl rfl)
      (fun _ => h123) (by omega) (Or.inl rfl)
    refine ⟨hc.1, hc.2, fun i j => ?_⟩
    have hd1 := blockPt_dists (dp2 := 250) (dq2 := 205) (Or.inl rfl) hb_pos (by norm_num) (by norm_num) (le_of_lt sBC.1)
    have hd2 := blockPt_dists (dp2 := 5) (dq2 := 34) (Or.inl rfl) hb_pos (by norm_num) (by norm_num) (le_of_lt sBC.2.1)
    have hd01 : dist2 (0, 0) (bstar, 0) = bstar := by
      unfold dist2; simp [Real.sqrt_sq (le_of_lt hb_pos)]
    fin_cases i <;> fin_cases j <;>
      simp only [Q_BC, d, fin4_mk, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte,
        dist2_self]
    all_goals first
      | rfl
      | exact hd01 | (rw [dist2_symm]; exact hd01)
      | (rw [hd1.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd1.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd1.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd1.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd2.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd2.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd2.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd2.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (exact rfl) | (rw [dist2_symm]; exact rfl)
  have hCA_ok : IsConfig Q_CA ∧
      (∀ i j k : Fin 4, chirotopeOf Q_CA i j k = chirotopeOf P_pin_plus ((![0, 3, 4, 5] : Fin 4 → Fin 6) i)
        ((![0, 3, 4, 5] : Fin 4 → Fin 6) j) ((![0, 3, 4, 5] : Fin 4 → Fin 6) k)) ∧
      (∀ i j : Fin 4, dist2 (Q_CA i) (Q_CA j) = d ((![0, 3, 4, 5] : Fin 4 → Fin 6) i) ((![0, 3, 4, 5] : Fin 4 → Fin 6) j)) := by
    have hz : (QIv.ptInt 0).Mem (0 : ℝ) := by simpa using QIv.ptInt_mem 0
    have h012 : orientDet (Q_CA 0) (Q_CA 1) (Q_CA 2) < 0 :=
      hdet_lt0 rB.2.2.2.2.1 z0I (rB.2.2.1.2.2.2, QIv.ptInt 0) sCA.2.2.1 sCA.2.2.2.1 hz hz hc_box hz hB_dCA1
    have h013 : 0 < orientDet (Q_CA 0) (Q_CA 1) (Q_CA 3) :=
      hdet_gt0 rB.2.2.2.2.1 z0I rB.2.2.2.2.2.1 sCA.2.2.1 sCA.2.2.2.1 hz hz sCA.2.2.2.2.1 sCA.2.2.2.2.2.1 hB_dCA2
    have h023 : 0 < orientDet (Q_CA 0) (Q_CA 2) (Q_CA 3) :=
      hdet_gt0 rB.2.2.2.2.1 (rB.2.2.1.2.2.2, QIv.ptInt 0) rB.2.2.2.2.2.1 sCA.2.2.1 sCA.2.2.2.1 hc_box hz sCA.2.2.2.2.1 sCA.2.2.2.2.2.1 hB_dCA3
    have h123 : orientDet (Q_CA 1) (Q_CA 2) (Q_CA 3) < 0 :=
      hdet_lt0 z0I (rB.2.2.1.2.2.2, QIv.ptInt 0) rB.2.2.2.2.2.1 hz hz hc_box hz sCA.2.2.2.2.1 sCA.2.2.2.2.2.1 hB_dCA4
    have hc := hcfg4_of_signs Q_CA ![0, 3, 4, 5] (-1) 1 1 (-1) (by decide)
      (by omega) (fun _ => h012) (Or.inr rfl)
      (fun _ => h013) (by omega) (Or.inl rfl)
      (fun _ => h023) (by omega) (Or.inl rfl)
      (by omega) (fun _ => h123) (Or.inr rfl)
    refine ⟨hc.1, hc.2, fun i j => ?_⟩
    have hd1 := blockPt_dists (dp2 := 389) (dq2 := 82) (Or.inr rfl) hc_pos (by norm_num) (by norm_num) (le_of_lt sCA.1)
    have hd2 := blockPt_dists (dp2 := 481) (dq2 := 148) (Or.inr rfl) hc_pos (by norm_num) (by norm_num) (le_of_lt sCA.2.1)
    have hd12 : dist2 (0, 0) (cstar, 0) = cstar := by
      unfold dist2; simp [Real.sqrt_sq (le_of_lt hc_pos)]
    fin_cases i <;> fin_cases j <;>
      simp only [Q_CA, d, fin4_mk, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte,
        dist2_self]
    all_goals first
      | rfl
      | exact hGCA_eq | (rw [dist2_symm]; exact hGCA_eq)
      | exact hd12 | (rw [dist2_symm]; exact hd12)
      | (rw [hd1.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd1.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd1.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd1.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd2.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd2.1, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [hd2.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
      | (rw [dist2_symm, hd2.2, hDL_dist]; simp only [Delta_pin_int, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; norm_num)
  -- Assemble IsLengthArray d
  have hd_la : IsLengthArray d := by
    have hdl := isConfig_Delta_pin.dist2_isLengthArray
    have hab_la := hAB_ok.1.dist2_isLengthArray
    have hbc_la := hBC_ok.1.dist2_isLengthArray
    have hca_la := hCA_ok.1.dist2_isLengthArray
    refine ⟨fun x => by
        dsimp only [d]
        have h1 : ¬ ((x = 0 ∧ x = 5) ∨ (x = 5 ∧ x = 0)) := by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)
        have h2 : ¬ ((x = 1 ∧ x = 2) ∨ (x = 2 ∧ x = 1)) := by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)
        have h3 : ¬ ((x = 3 ∧ x = 4) ∨ (x = 4 ∧ x = 3)) := by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)
        simp only [h1, h2, h3, ↓reduceIte, dist2_self],
      fun x y => by
        dsimp only [d]
        have e1 : ((x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0)) ↔ ((y = 0 ∧ x = 5) ∨ (y = 5 ∧ x = 0)) :=
          ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
           fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
        have e2 : ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ↔ ((y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 1)) :=
          ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
           fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
        have e3 : ((x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)) ↔ ((y = 3 ∧ x = 4) ∨ (y = 4 ∧ x = 3)) :=
          ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
           fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
        simp only [e1, e2, e3, dist2_symm],
      fun x y hxy => by
        dsimp only [d]; split_ifs
        · exact ha_pos
        · exact hb_pos
        · exact hc_pos
        · exact hdl.2.2.1 x y hxy,
      fun x y z hxy hxz hyz => ?_⟩
    -- Every triple either lies in a block (use Q_AB/Q_BC/Q_CA) or is transversal (use Delta_pin)!
    have hfrom : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6),
        IsConfig Q → (∀ i j, dist2 (Q i) (Q j) = d (blk i) (blk j)) →
        ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
          d (blk a) (blk b) < d (blk a) (blk c) + d (blk b) (blk c) := by
      intro Q blk hQ hdq a b c hab hac hbc
      rw [← hdq a b, ← hdq a c, ← hdq b c]
      exact hQ.dist2_isLengthArray.2.2.2 a b c hab hac hbc
    rcases pin_tri_decomp x y z hxy hxz hyz with
      ⟨a, b, c, rfl, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · exact hfrom Q_AB ![0, 1, 2, 5] hAB_ok.1 hAB_ok.2.2 a b c
        (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h)) (fun h => hyz (congrArg _ h))
    · exact hfrom Q_BC ![1, 2, 3, 4] hBC_ok.1 hBC_ok.2.2 a b c
        (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h)) (fun h => hyz (congrArg _ h))
    · exact hfrom Q_CA ![0, 3, 4, 5] hCA_ok.1 hCA_ok.2.2 a b c
        (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h)) (fun h => hyz (congrArg _ h))
    · dsimp only [d]
      simp only [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, ↓reduceIte]
      exact hdl.2.2.2 x y z hxy hxz hyz
  -- Prove θ(d) ∈ Λ(E_pin) ∩ SineSet 6
  have hmem_aff : angleVecOfLengths d ∈ (classAffineHull E_pin : Set (AngleVec 6)) := by
    rw [E_pin_part_a.1]; show eqMatrixPin.mulVec (angleVecOfLengths d) = eqRhsPin
    rw [eqMatrixPin_mulVec_iff]
    have hslot_blk : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6),
        (∀ i j, dist2 (Q i) (Q j) = d (blk i) (blk j)) →
        ∀ a b c : Fin 4, blk a ≠ blk b → blk a ≠ blk c → blk b ≠ blk c → a ≠ b → a ≠ c → b ≠ c →
          slotVal (angleVecOfLengths d) (blk a) (blk b) (blk c) = slotVal (angleVec Q) a b c := by
      intro Q blk hdq a b c h1 h2 h3 ha hb hc
      rw [slotVal_angleVecOfLengths hd_la.2.1 h1 h2 h3, slotVal_angleVec Q ha hb hc]
      unfold angle2; rw [hdq a b, hdq a c, hdq b c]
    have hslot_tr : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
        (¬ ((x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0)) ∧ ¬ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ∧ ¬ ((x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3))) →
        (¬ ((x = 0 ∧ z = 5) ∨ (x = 5 ∧ z = 0)) ∧ ¬ ((x = 1 ∧ z = 2) ∨ (x = 2 ∧ z = 1)) ∧ ¬ ((x = 3 ∧ z = 4) ∨ (x = 4 ∧ z = 3))) →
        (¬ ((y = 0 ∧ z = 5) ∨ (y = 5 ∧ z = 0)) ∧ ¬ ((y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1)) ∧ ¬ ((y = 3 ∧ z = 4) ∨ (y = 4 ∧ z = 3))) →
        slotVal (angleVecOfLengths d) x y z = slotVal (angleVec Delta_pin) x y z := by
      intro x y z h1 h2 h3 e1 e2 e3
      rw [slotVal_angleVecOfLengths hd_la.2.1 h1 h2 h3, slotVal_angleVec Delta_pin h1 h2 h3]
      unfold angle2; dsimp only [d]
      rw [if_neg e1.1, if_neg e1.2.1, if_neg e1.2.2,
          if_neg e2.1, if_neg e2.2.1, if_neg e2.2.2,
          if_neg e3.1, if_neg e3.2.1, if_neg e3.2.2]
    have hkaw_DL := all_kawasaki_of_const_transversal isConfig_Delta_pin 1 (Or.inl rfl) (by
      rw [chirotopeOf_Delta_pin]; decide)
    refine ⟨hd_la.satisfiesT, fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hblkS : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6),
          IsConfig Q →
          (∀ i j k : Fin 4, chirotopeOf Q i j k = chirotopeOf P_pin_plus (blk i) (blk j) (blk k)) →
          (∀ i j : Fin 4, dist2 (Q i) (Q j) = d (blk i) (blk j)) →
          ∀ a b c e : Fin 4, blk a ≠ blk b → blk a ≠ blk c → blk a ≠ blk e →
            blk b ≠ blk c → blk b ≠ blk e → blk c ≠ blk e →
            a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
            (chirotopeOf P_pin_plus (blk a) (blk b) (blk c) : ℝ) * slotVal (angleVecOfLengths d) (blk a) (blk b) (blk c) +
            (chirotopeOf P_pin_plus (blk a) (blk c) (blk e) : ℝ) * slotVal (angleVecOfLengths d) (blk a) (blk c) (blk e) +
            (chirotopeOf P_pin_plus (blk a) (blk e) (blk b) : ℝ) * slotVal (angleVecOfLengths d) (blk a) (blk e) (blk b) =
            sRhs (chirotopeOf P_pin_plus (blk a) (blk b) (blk c))
                 (chirotopeOf P_pin_plus (blk a) (blk c) (blk e))
                 (chirotopeOf P_pin_plus (blk a) (blk e) (blk b)) := by
        intro Q blk hQ hchi hdq a b c e h1 h2 h3 h4 h5 h6 ha1 ha2 ha3 hb1 hb2 hc1
        rw [hslot_blk Q blk hdq a b c h1 h2 h4 ha1 ha2 hb1,
            hslot_blk Q blk hdq a c e h2 h3 h6 ha2 ha3 hc1,
            hslot_blk Q blk hdq a e b h3 h1 h5.symm ha3 ha1 hb2.symm,
            ← hchi a b c, ← hchi a c e, ← hchi a e b]
        exact hQ.satisfiesS a b c e ha1 ha2 ha3 hb1 hb2 hc1
      fin_cases r
      · exact hblkS Q_AB ![0,1,2,5] hAB_ok.1 hAB_ok.2.1 hAB_ok.2.2 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_AB ![0,1,2,5] hAB_ok.1 hAB_ok.2.1 hAB_ok.2.2 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_AB ![0,1,2,5] hAB_ok.1 hAB_ok.2.1 hAB_ok.2.2 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_AB ![0,1,2,5] hAB_ok.1 hAB_ok.2.1 hAB_ok.2.2 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_BC ![1,2,3,4] hBC_ok.1 hBC_ok.2.1 hBC_ok.2.2 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_BC ![1,2,3,4] hBC_ok.1 hBC_ok.2.1 hBC_ok.2.2 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_BC ![1,2,3,4] hBC_ok.1 hBC_ok.2.1 hBC_ok.2.2 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_BC ![1,2,3,4] hBC_ok.1 hBC_ok.2.1 hBC_ok.2.2 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_CA ![0,3,4,5] hCA_ok.1 hCA_ok.2.1 hCA_ok.2.2 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_CA ![0,3,4,5] hCA_ok.1 hCA_ok.2.1 hCA_ok.2.2 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_CA ![0,3,4,5] hCA_ok.1 hCA_ok.2.1 hCA_ok.2.2 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hblkS Q_CA ![0,3,4,5] hCA_ok.1 hCA_ok.2.1 hCA_ok.2.2 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · unfold SatisfiesKawasaki
      rw [hslot_tr 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hkaw_DL.1
    · unfold SatisfiesKawasaki
      rw [hslot_tr 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 1 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 1 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hkaw_DL.2.1
    · unfold SatisfiesKawasaki
      rw [hslot_tr 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hkaw_DL.2.2.1
    · unfold SatisfiesKawasaki
      rw [hslot_tr 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hkaw_DL.2.2.2.1
    · unfold SatisfiesKawasaki
      rw [hslot_tr 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hkaw_DL.2.2.2.2.1
    · unfold SatisfiesKawasaki
      rw [hslot_tr 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hslot_tr 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hkaw_DL.2.2.2.2.2
  have hmem_sine : angleVecOfLengths d ∈ SineSet 6 := hd_la.mem_SineSet
  -- Factored quadratic Cayley-Menger determinants CM_{1235} < 0 and CM_{0123} < 0!
  have hb2_lt : bstar ^ 2 < 37 := by
    have hmul : bstar * bstar < (608 / 100 : ℝ) * (608 / 100) :=
      mul_lt_mul' (le_of_lt hb_lt) hb_lt (le_of_lt hb_pos) (by norm_num)
    rw [sq]; linarith
  have hcm1235 : cayleyMenger4 d 1 2 3 5 < 0 := by
    rw [cayleyMenger4_eq_poly d hd_la.1 hd_la.2.1 1 2 3 5]
    have h12 : d 1 2 ^ 2 = bstar ^ 2 := by simp [d]
    have h13 : d 1 3 ^ 2 = 250 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h15 : d 1 5 ^ 2 = 137 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h23 : d 2 3 ^ 2 = 205 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h25 : d 2 5 ^ 2 = 314 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h35 : d 3 5 ^ 2 = 481 := by simp [d, dist2_sq, Delta_pin]; norm_num
    rw [h12, h13, h15, h23, h25, h35]
    have hfac : -2 * (bstar ^ 2) ^ 2 * 481 - 2 * bstar ^ 2 * 250 * 205 + 2 * bstar ^ 2 * 250 * 314 +
        2 * bstar ^ 2 * 250 * 481 + 2 * bstar ^ 2 * 137 * 205 - 2 * bstar ^ 2 * 137 * 314 +
        2 * bstar ^ 2 * 137 * 481 + 2 * bstar ^ 2 * 205 * 481 + 2 * bstar ^ 2 * 314 * 481 -
        2 * bstar ^ 2 * 481 ^ 2 - 2 * 250 ^ 2 * 314 + 2 * 250 * 137 * 205 +
        2 * 250 * 137 * 314 - 2 * 250 * 137 * 481 + 2 * 250 * 205 * 314 - 2 * 250 * 314 ^ 2 +
        2 * 250 * 314 * 481 - 2 * 137 ^ 2 * 205 - 2 * 137 * 205 ^ 2 + 2 * 137 * 205 * 314 +
        2 * 137 * 205 * 481 - 2 * 205 * 314 * 481 =
        (37 - bstar ^ 2) * (962 * bstar ^ 2 - 397890) := by ring
    rw [hfac]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hcm0123 : cayleyMenger4 d 0 1 2 3 < 0 := by
    rw [cayleyMenger4_eq_poly d hd_la.1 hd_la.2.1 0 1 2 3]
    have h01 : d 0 1 ^ 2 = 73 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h02 : d 0 2 ^ 2 = 212 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h03 : d 0 3 ^ 2 = 389 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h12 : d 1 2 ^ 2 = bstar ^ 2 := by simp [d]
    have h13 : d 1 3 ^ 2 = 250 := by simp [d, dist2_sq, Delta_pin]; norm_num
    have h23 : d 2 3 ^ 2 = 205 := by simp [d, dist2_sq, Delta_pin]; norm_num
    rw [h01, h02, h03, h12, h13, h23]
    have hfac : -2 * 73 ^ 2 * 205 - 2 * 73 * 212 * bstar ^ 2 + 2 * 73 * 212 * 250 +
        2 * 73 * 212 * 205 + 2 * 73 * 389 * bstar ^ 2 - 2 * 73 * 389 * 250 +
        2 * 73 * 389 * 205 + 2 * 73 * bstar ^ 2 * 205 + 2 * 73 * 250 * 205 -
        2 * 73 * 205 ^ 2 - 2 * 212 ^ 2 * 250 + 2 * 212 * 389 * bstar ^ 2 +
        2 * 212 * 389 * 250 - 2 * 212 * 389 * 205 + 2 * 212 * bstar ^ 2 * 250 -
        2 * 212 * 250 ^ 2 + 2 * 212 * 250 * 205 - 2 * 389 ^ 2 * bstar ^ 2 -
        2 * 389 * (bstar ^ 2) ^ 2 + 2 * 389 * bstar ^ 2 * 250 + 2 * 389 * bstar ^ 2 * 205 -
        2 * bstar ^ 2 * 250 * 205 =
        (37 - bstar ^ 2) * (778 * bstar ^ 2 - 246770) := by ring
    rw [hfac]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  -- Non-realizability from CM_{1235}(d) < 0
  have hnot_real : ¬ IsRealizable (angleVecOfLengths d) := by
    rintro ⟨Q, hQ, hQa⟩
    rw [angleVec_eq_angleVecOfLengths] at hQa
    rcases law_of_sines_chain (by decide : 3 ≤ 6) hd_la hQ.dist2_isLengthArray hQa.symm with ⟨lam, hlam, hsc⟩
    have h0 := planar_cayleyMenger4_eq_zero Q 1 2 3 5
    have hfun : (fun i j => dist2 (Q i) (Q j)) = (fun i j => lam * d i j) := by
      funext i j; exact hsc i j
    rw [hfun, cayleyMenger4_scale hd_la.1 hd_la.2.1 lam 1 2 3 5] at h0
    have hlam6 : 0 < lam ^ 6 := pow_pos hlam 6
    nlinarith
  refine ⟨astar, bstar, cstar, ha_pos, hb_pos, hc_pos, ?_, ?_, hd_la, ?_, ⟨hmem_aff, hmem_sine⟩,
    hcm1235, hcm0123, hnot_real⟩
  · have h := hastar_icc.1; unfold pinLO_q QVal.toReal at h; norm_num at h; exact h
  · have h := hastar_icc.2; unfold pinHI_q QVal.toReal at h; norm_num at h; exact h
  · intro blk hblk
    rcases hblk with rfl | rfl | rfl
    · exact ⟨Q_AB, hAB_ok⟩
    · exact ⟨Q_BC, hBC_ok⟩
    · exact ⟨Q_CA, hCA_ok⟩

/-! ### 6. Part (b'): Explicit Family `d_pin t` with Polynomial Squared Lengths (`t > 2`) -/

/-- Helper: `distEuclid` satisfies the triangle inequality via Lagrange's Cauchy–Schwarz identity. -/
theorem distEuclid_triangle {k : ℕ} (x y z : Fin k → ℝ) :
    distEuclid x z ≤ distEuclid x y + distEuclid y z := by
  unfold distEuclid
  have h1 : 0 ≤ ∑ j : Fin k, (y j - x j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin k, (z j - y j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs : (∑ j : Fin k, (y j - x j) * (z j - y j)) ^ 2 ≤
      (∑ j : Fin k, (y j - x j) ^ 2) * (∑ j : Fin k, (z j - y j) ^ 2) := by
    have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
        ((y i - x i) * (z j - y j) - (y j - x j) * (z i - y i)) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hid : ∑ i : Fin k, ∑ j : Fin k,
        ((y i - x i) * (z j - y j) - (y j - x j) * (z i - y i)) ^ 2 =
        2 * ((∑ i : Fin k, (y i - x i) ^ 2) * (∑ j : Fin k, (z j - y j) ^ 2) -
             (∑ i : Fin k, (y i - x i) * (z i - y i)) ^ 2) := by
      have hterm : ∀ i j : Fin k,
          ((y i - x i) * (z j - y j) - (y j - x j) * (z i - y i)) ^ 2 =
          (y i - x i) ^ 2 * (z j - y j) ^ 2 + (y j - x j) ^ 2 * (z i - y i) ^ 2 -
          2 * ((y i - x i) * (z i - y i)) * ((y j - x j) * (z j - y j)) := fun i j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ha : ∑ i : Fin k, ∑ j : Fin k, (y i - x i) ^ 2 * (z j - y j) ^ 2 =
          (∑ i : Fin k, (y i - x i) ^ 2) * (∑ j : Fin k, (z j - y j) ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hb : ∑ i : Fin k, ∑ j : Fin k, (y j - x j) ^ 2 * (z i - y i) ^ 2 =
          (∑ i : Fin k, (y i - x i) ^ 2) * (∑ j : Fin k, (z j - y j) ^ 2) := by
        rw [Finset.sum_comm]; exact ha
      have hc : ∑ i : Fin k, ∑ j : Fin k,
          2 * ((y i - x i) * (z i - y i)) * ((y j - x j) * (z j - y j)) =
          2 * (∑ i : Fin k, (y i - x i) * (z i - y i)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [ha, hb, hc]; ring
    linarith
  have hdot : ∑ j : Fin k, (y j - x j) * (z j - y j) ≤
      Real.sqrt (∑ j : Fin k, (y j - x j) ^ 2) * Real.sqrt (∑ j : Fin k, (z j - y j) ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j : Fin k, (z j - x j) ^ 2 =
      (∑ j : Fin k, (y j - x j) ^ 2) + 2 * (∑ j : Fin k, (y j - x j) * (z j - y j)) +
      (∑ j : Fin k, (z j - y j) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  linarith

/-- Helper: midpoint / parallelogram identity for `distEuclid`. -/
theorem distEuclid_midpoint_sq {k : ℕ} (a p q : Fin k → ℝ) :
    let m : Fin k → ℝ := fun j => (p j + q j) / 2
    4 * distEuclid a m ^ 2 =
      2 * distEuclid a p ^ 2 + 2 * distEuclid a q ^ 2 - distEuclid p q ^ 2 := by
  intro m
  have hsq : ∀ u v : Fin k → ℝ, distEuclid u v ^ 2 = ∑ j : Fin k, (v j - u j) ^ 2 := fun u v =>
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [hsq a m, hsq a p, hsq a q, hsq p q]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [m]; ring

set_option maxHeartbeats 2400000 in
theorem E_pin_part_b_prime :
    (∀ t : ℝ, 2 < t →
      IsLengthArray (d_pin t) ∧
      angleVecOfLengths (d_pin t) ∈ (classAffineHull E_pin : Set (AngleVec 6)) ∩ SineSet 6 ∧
      ¬ IsEuclideanUpToScale (d_pin t) ∧
      ¬ IsRealizable (angleVecOfLengths (d_pin t))) ∧
    (∀ t1 t2 : ℝ, 2 < t1 → 2 < t2 →
      angleVecOfLengths (d_pin t1) = angleVecOfLengths (d_pin t2) → t1 = t2) := by
  -- Helper: from 6-point config with explicit increasing-triple dets, derive IsConfig + transversal signs
  have hU_cfg : ∀ t : ℝ, 2 < t →
      IsConfig (U_pin t) ∧
      (∀ a ∈ ({0, 5} : Finset (Fin 6)), ∀ b ∈ ({1, 2} : Finset (Fin 6)),
        ∀ c ∈ ({3, 4} : Finset (Fin 6)), chirotopeOf (U_pin t) a b c = -1) := by
    intro t ht
    have hdet_inc : ∀ i j k : Fin 6, i < j → j < k → orientDet (U_pin t i) (U_pin t j) (U_pin t k) ≠ 0 := by
      intro i j k hij hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | (exfalso; revert hij hjk; decide)
              | (unfold orientDet U_pin; simp only [fin6_mk]; linarith)
    have hdet_all : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
        orientDet (U_pin t i) (U_pin t j) (U_pin t k) ≠ 0 := by
      intro i j k hij hik hjk
      rcases lt_trichotomy i j with h1 | h1 | h1
      · rcases lt_trichotomy j k with h2 | h2 | h2
        · exact hdet_inc i j k h1 h2
        · exact absurd h2 hjk
        · rcases lt_trichotomy i k with h3 | h3 | h3
          · rw [orientDet_swap23]; exact neg_ne_zero.mpr (hdet_inc i k j h3 h2)
          · exact absurd h3 hik
          · rw [orientDet_cyc (U_pin t k) (U_pin t i) (U_pin t j)]; exact hdet_inc k i j h3 h1
      · exact absurd h1 hij
      · rcases lt_trichotomy i k with h2 | h2 | h2
        · rw [orientDet_swap12]; exact neg_ne_zero.mpr (hdet_inc j i k h1 h2)
        · exact absurd h2 hik
        · rcases lt_trichotomy j k with h3 | h3 | h3
          · rw [← orientDet_cyc (U_pin t i) (U_pin t j) (U_pin t k)]; exact hdet_inc j k i h3 h2
          · exact absurd h3 hjk
          · rw [orientDet_swap12, orientDet_cyc (U_pin t k) (U_pin t j) (U_pin t i)]
            exact neg_ne_zero.mpr (hdet_inc k j i h3 h1)
    have hcfg : IsConfig (U_pin t) := by
      refine ⟨fun i j hij => ?_, hdet_all⟩
      by_contra hne
      have hex : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
        have hlt : ({i, j} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
          have h2 : ({i, j} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
          simp only [Finset.card_univ, Fintype.card_fin]; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨k, _, hk⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact ⟨k, hk.1, hk.2⟩
      rcases hex with ⟨k, hki, hkj⟩
      have hd := hdet_all i j k hne hki.symm hkj.symm
      rw [hij] at hd; unfold orientDet at hd; exact hd (by ring)
    refine ⟨hcfg, fun a ha b hb c hc => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      (unfold chirotopeOf; rw [signR_eq_neg_one_iff]; unfold orientDet U_pin;
       simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; linarith)
  -- Recover one (S) equation from the equation with all three signs negated. The case sgn = -1 of
  -- hblkS_sgn below uses this step.
  have hS_neg : ∀ (s1 s2 s3 : ℤ) (a b c : ℝ),
      ((-s1 : ℤ) : ℝ) * a + ((-s2 : ℤ) : ℝ) * b + ((-s3 : ℤ) : ℝ) * c = sRhs (-s1) (-s2) (-s3) →
      (s1 : ℝ) * a + (s2 : ℝ) * b + (s3 : ℝ) * c = sRhs s1 s2 s3 := by
    intro s1 s2 s3 a b c h
    have hsr : sRhs (-s1) (-s2) (-s3) = -sRhs s1 s2 s3 := by
      unfold sRhs
      by_cases h1 : s1 = 1 ∧ s2 = 1 ∧ s3 = 1
      · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
      · by_cases h2 : s1 = -1 ∧ s2 = -1 ∧ s3 = -1
        · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
        · have h1' : ¬ (-s1 = 1 ∧ -s2 = 1 ∧ -s3 = 1) := fun ⟨a, b, c⟩ => h2 ⟨by omega, by omega, by omega⟩
          have h2' : ¬ (-s1 = -1 ∧ -s2 = -1 ∧ -s3 = -1) := fun ⟨a, b, c⟩ => h1 ⟨by omega, by omega, by omega⟩
          simp [h1, h2, h1', h2']
    rw [hsr] at h; push_cast at h; linarith
  -- Prove the main family properties for fixed t > 2
  have hfam : ∀ t : ℝ, 2 < t →
      IsLengthArray (d_pin t) ∧
      angleVecOfLengths (d_pin t) ∈ (classAffineHull E_pin : Set (AngleVec 6)) ∩ SineSet 6 ∧
      ¬ IsEuclideanUpToScale (d_pin t) ∧
      ¬ IsRealizable (angleVecOfLengths (d_pin t)) := by
    intro t ht
    have hU := hU_cfg t ht
    -- Three explicit block embeddings for d_pin t
    let Q_AB : Fin 4 → Pt2 := ![(-3, -3), (t, 0), (0, -1), (-2, -2)]
    let Q_BC : Fin 4 → Pt2 := ![(-t, 0), (0, -1), (2, -2), (3, -3)]
    let Q_AC : Fin 4 → Pt2 := ![(-3, -3), (2, -2), (3, -3), (-2, -2)]
    have hmk4 : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6) (sgnBlk : ℤ),
        (sgnBlk = 1 ∨ sgnBlk = -1) →
        (∀ i j k : Fin 4, i < j → j < k →
          0 < (sgnBlk * chi6OfMask key6_P (blk i) (blk j) (blk k) : ℝ) * orientDet (Q i) (Q j) (Q k)) →
        IsConfig Q ∧
        ∀ i j k : Fin 4, chirotopeOf Q i j k = sgnBlk * chirotopeOf P_pin_plus (blk i) (blk j) (blk k) := by
      intro Q blk sgnBlk hsgn hpos
      have hsinc : ∀ i j k : Fin 4, i < j → j < k →
          orientDet (Q i) (Q j) (Q k) ≠ 0 ∧
          chirotopeOf Q i j k = sgnBlk * chirotopeOf P_pin_plus (blk i) (blk j) (blk k) := by
        intro i j k hij hjk
        have hp := hpos i j k hij hjk
        rw [chirotopeOf_P_pin_plus]
        have hch : chi6OfMask key6_P (blk i) (blk j) (blk k) = 1 ∨
            chi6OfMask key6_P (blk i) (blk j) (blk k) = -1 := by
          have : blk i ≠ blk j ∧ blk i ≠ blk k ∧ blk j ≠ blk k := by
            by_contra h
            have hz : chi6OfMask key6_P (blk i) (blk j) (blk k) = 0 := by
              unfold chi6OfMask
              have : blk i = blk j ∨ blk i = blk k ∨ blk j = blk k := by tauto
              rw [if_pos this]
            rw [hz] at hp; simp at hp
          have halt := chirotopeOf_isAltSign isConfig_P_pin_plus
          rw [chirotopeOf_P_pin_plus] at halt
          exact halt.1 _ _ _ this.1 this.2.1 this.2.2
        rcases hsgn with rfl | rfl <;> rcases hch with hc | hc <;> rw [hc] at hp ⊢ <;>
          (simp only [mul_one, mul_neg, neg_neg, one_mul, Int.cast_one, Int.cast_neg, neg_mul] at hp ⊢;
           first
           | exact ⟨ne_of_gt hp, signR_eq_one_iff.mpr hp⟩
           | exact ⟨ne_of_lt (by linarith), signR_eq_neg_one_iff.mpr (by linarith)⟩)
      have hall_det : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → orientDet (Q i) (Q j) (Q k) ≠ 0 := by
        intro i j k hij hik hjk
        rcases lt_trichotomy i j with h1 | h1 | h1
        · rcases lt_trichotomy j k with h2 | h2 | h2
          · exact (hsinc i j k h1 h2).1
          · exact absurd h2 hjk
          · rcases lt_trichotomy i k with h3 | h3 | h3
            · rw [orientDet_swap23]; exact neg_ne_zero.mpr (hsinc i k j h3 h2).1
            · exact absurd h3 hik
            · rw [orientDet_cyc (Q k) (Q i) (Q j)]; exact (hsinc k i j h3 h1).1
        · exact absurd h1 hij
        · rcases lt_trichotomy i k with h2 | h2 | h2
          · rw [orientDet_swap12]; exact neg_ne_zero.mpr (hsinc j i k h1 h2).1
          · exact absurd h2 hik
          · rcases lt_trichotomy j k with h3 | h3 | h3
            · rw [← orientDet_cyc (Q i) (Q j) (Q k)]; exact (hsinc j k i h3 h2).1
            · exact absurd h3 hjk
            · rw [orientDet_swap12, orientDet_cyc (Q k) (Q j) (Q i)]; exact neg_ne_zero.mpr (hsinc k j i h3 h1).1
      have hQcfg : IsConfig Q := by
        refine ⟨fun i j hij => ?_, hall_det⟩
        by_contra hne
        have hex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
          fin_cases i <;> fin_cases j <;>
            first
            | contradiction
            | exact ⟨0, by decide, by decide⟩
            | exact ⟨1, by decide, by decide⟩
            | exact ⟨2, by decide, by decide⟩
        rcases hex with ⟨k, hki, hkj⟩
        have hd := hall_det i j k hne hki.symm hkj.symm
        rw [hij] at hd; unfold orientDet at hd; exact hd (by ring)
      have hQalt := chirotopeOf_isAltSign hQcfg
      have hPalt := chirotopeOf_isAltSign isConfig_P_pin_plus
      refine ⟨hQcfg, fun a b c => ?_⟩
      by_cases hab : a = b
      · subst hab; rw [hQalt.eq_zero_of_eq12, hPalt.eq_zero_of_eq12, mul_zero]
      by_cases hac : a = c
      · subst hac; rw [hQalt.eq_zero_of_eq13, hPalt.eq_zero_of_eq13, mul_zero]
      by_cases hbc : b = c
      · subst hbc; rw [hQalt.eq_zero_of_eq23, hPalt.eq_zero_of_eq23, mul_zero]
      rcases lt_or_gt_of_ne hab with h1 | h1
      · rcases lt_or_gt_of_ne hbc with h2 | h2
        · exact (hsinc a b c h1 h2).2
        · rcases lt_or_gt_of_ne hac with h3 | h3
          · have hq := hQalt.2.2 a c b; have hp := hPalt.2.2 (blk a) (blk c) (blk b); have he := (hsinc a c b h3 h2).2
            rw [hq, hp, he]; ring
          · have hq1 := hQalt.2.1 c a b; have hq2 := hQalt.2.2 a c b
            have hp1 := hPalt.2.1 (blk c) (blk a) (blk b); have hp2 := hPalt.2.2 (blk a) (blk c) (blk b)
            have he := (hsinc c a b h3 h1).2; rw [hq2, hq1, hp2, hp1, he]; ring
      · rcases lt_or_gt_of_ne hac with h2 | h2
        · have hq := hQalt.2.1 b a c; have hp := hPalt.2.1 (blk b) (blk a) (blk c); have he := (hsinc b a c h1 h2).2
          rw [hq, hp, he]; ring
        · rcases lt_or_gt_of_ne hbc with h3 | h3
          · have hq1 := hQalt.2.2 b c a; have hq2 := hQalt.2.1 b a c
            have hp1 := hPalt.2.2 (blk b) (blk c) (blk a); have hp2 := hPalt.2.1 (blk b) (blk a) (blk c)
            have he := (hsinc b c a h3 h2).2; rw [hq2, hq1, hp2, hp1, he]; ring
          · have hq1 := hQalt.2.1 c b a; have hq2 := hQalt.2.2 b c a; have hq3 := hQalt.2.1 b a c
            have hp1 := hPalt.2.1 (blk c) (blk b) (blk a); have hp2 := hPalt.2.2 (blk b) (blk c) (blk a); have hp3 := hPalt.2.1 (blk b) (blk a) (blk c)
            have he := (hsinc c b a h3 h1).2; rw [hq3, hq2, hq1, hp3, hp2, hp1, he]; ring
    have hAB := hmk4 Q_AB ![0, 1, 2, 5] (-1) (Or.inr rfl) (by
      have hchi : ∀ i j k : Fin 4, i < j → j < k →
          chi6OfMask key6_P ((![0, 1, 2, 5] : Fin 4 → Fin 6) i)
            ((![0, 1, 2, 5] : Fin 4 → Fin 6) j) ((![0, 1, 2, 5] : Fin 4 → Fin 6) k) = -1 := by decide
      intro i j k hij hjk
      rw [hchi i j k hij hjk]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | (exfalso; revert hij hjk; decide)
              | (unfold orientDet Q_AB; simp only [fin4_mk]; norm_num; try linarith))
    have hBC := hmk4 Q_BC ![1, 2, 3, 4] (-1) (Or.inr rfl) (by
      have hchi : ∀ i j k : Fin 4, i < j → j < k →
          chi6OfMask key6_P ((![1, 2, 3, 4] : Fin 4 → Fin 6) i)
            ((![1, 2, 3, 4] : Fin 4 → Fin 6) j) ((![1, 2, 3, 4] : Fin 4 → Fin 6) k) = 1 := by decide
      intro i j k hij hjk
      rw [hchi i j k hij hjk]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | (exfalso; revert hij hjk; decide)
              | (unfold orientDet Q_BC; simp only [fin4_mk]; norm_num; try linarith))
    have hAC := hmk4 Q_AC ![0, 3, 4, 5] 1 (Or.inl rfl) (by
      have hchi : ∀ i j k : Fin 4, i < j → j < k →
          chi6OfMask key6_P ((![0, 3, 4, 5] : Fin 4 → Fin 6) i)
            ((![0, 3, 4, 5] : Fin 4 → Fin 6) j) ((![0, 3, 4, 5] : Fin 4 → Fin 6) k) =
            if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 3) then -1 else 1 := by decide
      intro i j k hij hjk
      rw [hchi i j k hij hjk]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first | (exfalso; revert hij hjk; decide)
              | (unfold orientDet Q_AC; simp only [fin4_mk]; norm_num))
    have hdAB : ∀ i j : Fin 4, dist2 (Q_AB i) (Q_AB j) =
        d_pin t ((![0, 1, 2, 5] : Fin 4 → Fin 6) i) ((![0, 1, 2, 5] : Fin 4 → Fin 6) j) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        (unfold Q_AB d_pin U_pin dist2;
         simp only [fin4_mk, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5, Fin.reduceEq,
           and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte];
         try (congr 1; ring))
    have hdBC : ∀ i j : Fin 4, dist2 (Q_BC i) (Q_BC j) =
        d_pin t ((![1, 2, 3, 4] : Fin 4 → Fin 6) i) ((![1, 2, 3, 4] : Fin 4 → Fin 6) j) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        (unfold Q_BC d_pin U_pin dist2;
         simp only [fin4_mk, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5, Fin.reduceEq,
           and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte];
         try (congr 1; ring))
    have hdAC : ∀ i j : Fin 4, dist2 (Q_AC i) (Q_AC j) =
        d_pin t ((![0, 3, 4, 5] : Fin 4 → Fin 6) i) ((![0, 3, 4, 5] : Fin 4 → Fin 6) j) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        (unfold Q_AC d_pin U_pin dist2;
         simp only [fin4_mk, fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5, Fin.reduceEq,
           and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte];
         try (congr 1; ring))
    -- 1. IsLengthArray (d_pin t)
    have hd_la : IsLengthArray (d_pin t) := by
      have hula := hU.1.dist2_isLengthArray
      refine ⟨fun x => by
          unfold d_pin
          have h1 : ¬ ((x = 1 ∧ x = 2) ∨ (x = 2 ∧ x = 1)) := by
            rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)
          simp only [h1, ↓reduceIte, dist2_self],
        fun x y => by
          unfold d_pin
          have e1 : ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ↔ ((y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 1)) := by tauto
          simp only [e1, dist2_symm],
        fun x y hxy => by
          unfold d_pin; split_ifs
          · exact Real.sqrt_pos.mpr (by nlinarith)
          · exact hula.2.2.1 x y hxy,
        fun x y z hxy hxz hyz => ?_⟩
      have hfrom : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6),
          IsConfig Q → (∀ i j, dist2 (Q i) (Q j) = d_pin t (blk i) (blk j)) →
          ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
            d_pin t (blk a) (blk b) < d_pin t (blk a) (blk c) + d_pin t (blk b) (blk c) := by
        intro Q blk hQ hdq a b c hab hac hbc
        rw [← hdq a b, ← hdq a c, ← hdq b c]
        exact hQ.dist2_isLengthArray.2.2.2 a b c hab hac hbc
      rcases pin_tri_decomp x y z hxy hxz hyz with
        ⟨a, b, c, rfl, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl, rfl⟩ | ⟨h1, h2, h3⟩
      · exact hfrom Q_AB ![0, 1, 2, 5] hAB.1 hdAB a b c
          (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h)) (fun h => hyz (congrArg _ h))
      · exact hfrom Q_BC ![1, 2, 3, 4] hBC.1 hdBC a b c
          (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h)) (fun h => hyz (congrArg _ h))
      · exact hfrom Q_AC ![0, 3, 4, 5] hAC.1 hdAC a b c
          (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h)) (fun h => hyz (congrArg _ h))
      · unfold d_pin
        simp only [h1.2.1, h2.2.1, h3.2.1, ↓reduceIte]
        exact hula.2.2.2 x y z hxy hxz hyz
    -- 2. θ(d_pin t) ∈ Λ(E_pin) ∩ SineSet 6
    have hmem_aff : angleVecOfLengths (d_pin t) ∈ (classAffineHull E_pin : Set (AngleVec 6)) := by
      rw [E_pin_part_a.1]; show eqMatrixPin.mulVec (angleVecOfLengths (d_pin t)) = eqRhsPin
      rw [eqMatrixPin_mulVec_iff]
      have hslot_blk : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6),
          (∀ i j, dist2 (Q i) (Q j) = d_pin t (blk i) (blk j)) →
          ∀ a b c : Fin 4, blk a ≠ blk b → blk a ≠ blk c → blk b ≠ blk c → a ≠ b → a ≠ c → b ≠ c →
            slotVal (angleVecOfLengths (d_pin t)) (blk a) (blk b) (blk c) = slotVal (angleVec Q) a b c := by
        intro Q blk hdq a b c h1 h2 h3 ha hb hc
        rw [slotVal_angleVecOfLengths hd_la.2.1 h1 h2 h3, slotVal_angleVec Q ha hb hc]
        unfold angle2; rw [hdq a b, hdq a c, hdq b c]
      have hslot_tr : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
          ¬ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) →
          ¬ ((x = 1 ∧ z = 2) ∨ (x = 2 ∧ z = 1)) →
          ¬ ((y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1)) →
          slotVal (angleVecOfLengths (d_pin t)) x y z = slotVal (angleVec (U_pin t)) x y z := by
        intro x y z h1 h2 h3 e1 e2 e3
        rw [slotVal_angleVecOfLengths hd_la.2.1 h1 h2 h3, slotVal_angleVec (U_pin t) h1 h2 h3]
        unfold angle2 d_pin; rw [if_neg e1, if_neg e2, if_neg e3]
      have hkaw_U := all_kawasaki_of_const_transversal hU.1 (-1) (Or.inr rfl) hU.2
      refine ⟨hd_la.satisfiesT, fun r => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hblkS_sgn : ∀ (Q : Fin 4 → Pt2) (blk : Fin 4 → Fin 6) (sgn : ℤ),
            (sgn = 1 ∨ sgn = -1) → IsConfig Q →
            (∀ i j k : Fin 4, chirotopeOf Q i j k = sgn * chirotopeOf P_pin_plus (blk i) (blk j) (blk k)) →
            (∀ i j : Fin 4, dist2 (Q i) (Q j) = d_pin t (blk i) (blk j)) →
            ∀ a b c e : Fin 4, blk a ≠ blk b → blk a ≠ blk c → blk a ≠ blk e →
              blk b ≠ blk c → blk b ≠ blk e → blk c ≠ blk e →
              a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
              (chirotopeOf P_pin_plus (blk a) (blk b) (blk c) : ℝ) * slotVal (angleVecOfLengths (d_pin t)) (blk a) (blk b) (blk c) +
              (chirotopeOf P_pin_plus (blk a) (blk c) (blk e) : ℝ) * slotVal (angleVecOfLengths (d_pin t)) (blk a) (blk c) (blk e) +
              (chirotopeOf P_pin_plus (blk a) (blk e) (blk b) : ℝ) * slotVal (angleVecOfLengths (d_pin t)) (blk a) (blk e) (blk b) =
              sRhs (chirotopeOf P_pin_plus (blk a) (blk b) (blk c))
                   (chirotopeOf P_pin_plus (blk a) (blk c) (blk e))
                   (chirotopeOf P_pin_plus (blk a) (blk e) (blk b)) := by
          intro Q blk sgn hsgn hQ hchi hdq a b c e h1 h2 h3 h4 h5 h6 ha1 ha2 ha3 hb1 hb2 hc1
          rw [hslot_blk Q blk hdq a b c h1 h2 h4 ha1 ha2 hb1,
              hslot_blk Q blk hdq a c e h2 h3 h6 ha2 ha3 hc1,
              hslot_blk Q blk hdq a e b h3 h1 h5.symm ha3 ha1 hb2.symm]
          have h := hQ.satisfiesS a b c e ha1 ha2 ha3 hb1 hb2 hc1
          rcases hsgn with rfl | rfl
          · simpa [hchi] using h
          · apply hS_neg; simpa [hchi] using h
        fin_cases r
        · exact hblkS_sgn Q_AB ![0,1,2,5] (-1) (Or.inr rfl) hAB.1 hAB.2 hdAB 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_AB ![0,1,2,5] (-1) (Or.inr rfl) hAB.1 hAB.2 hdAB 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_AB ![0,1,2,5] (-1) (Or.inr rfl) hAB.1 hAB.2 hdAB 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_AB ![0,1,2,5] (-1) (Or.inr rfl) hAB.1 hAB.2 hdAB 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_BC ![1,2,3,4] (-1) (Or.inr rfl) hBC.1 hBC.2 hdBC 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_BC ![1,2,3,4] (-1) (Or.inr rfl) hBC.1 hBC.2 hdBC 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_BC ![1,2,3,4] (-1) (Or.inr rfl) hBC.1 hBC.2 hdBC 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_BC ![1,2,3,4] (-1) (Or.inr rfl) hBC.1 hBC.2 hdBC 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_AC ![0,3,4,5] 1 (Or.inl rfl) hAC.1 hAC.2 hdAC 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_AC ![0,3,4,5] 1 (Or.inl rfl) hAC.1 hAC.2 hdAC 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_AC ![0,3,4,5] 1 (Or.inl rfl) hAC.1 hAC.2 hdAC 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hblkS_sgn Q_AC ![0,3,4,5] 1 (Or.inl rfl) hAC.1 hAC.2 hdAC 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold SatisfiesKawasaki
        rw [hslot_tr 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hkaw_U.1
      · unfold SatisfiesKawasaki
        rw [hslot_tr 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 1 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 1 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hkaw_U.2.1
      · unfold SatisfiesKawasaki
        rw [hslot_tr 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hkaw_U.2.2.1
      · unfold SatisfiesKawasaki
        rw [hslot_tr 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 3 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hkaw_U.2.2.2.1
      · unfold SatisfiesKawasaki
        rw [hslot_tr 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hkaw_U.2.2.2.2.1
      · unfold SatisfiesKawasaki
        rw [hslot_tr 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hslot_tr 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hkaw_U.2.2.2.2.2
    -- 3. Non-Euclidean in every dimension k via midpoint O of (X 0, X 4)!
    have hnot_euclid : ¬ IsEuclideanUpToScale (d_pin t) := by
      rintro ⟨k, lam, X, hlam, hX⟩
      let O : Fin k → ℝ := fun j => (X 0 j + X 4 j) / 2
      have h04 : distEuclid (X 0) (X 4) ^ 2 = lam ^ 2 * 36 := by
        rw [hX 0 4 (by decide)]
        have : d_pin t 0 4 ^ 2 = 36 := by simp [d_pin, dist2_sq, U_pin, fin6_0, fin6_4]; norm_num
        rw [mul_pow, this]
      have h10 : distEuclid (X 1) (X 0) ^ 2 = lam ^ 2 * (9 + (t + 3) ^ 2) := by
        rw [hX 1 0 (by decide)]
        have : d_pin t 1 0 ^ 2 = 9 + (t + 3) ^ 2 := by simp [d_pin, dist2_sq, U_pin, fin6_0, fin6_1]; ring
        rw [mul_pow, this]
      have h14 : distEuclid (X 1) (X 4) ^ 2 = lam ^ 2 * (9 + (t + 3) ^ 2) := by
        rw [hX 1 4 (by decide)]
        have : d_pin t 1 4 ^ 2 = 9 + (t + 3) ^ 2 := by simp [d_pin, dist2_sq, U_pin, fin6_1, fin6_4]; ring
        rw [mul_pow, this]
      have h20 : distEuclid (X 2) (X 0) ^ 2 = lam ^ 2 * 13 := by
        rw [hX 2 0 (by decide)]
        have : d_pin t 2 0 ^ 2 = 13 := by simp [d_pin, dist2_sq, U_pin, fin6_0, fin6_2]; norm_num
        rw [mul_pow, this]
      have h24 : distEuclid (X 2) (X 4) ^ 2 = lam ^ 2 * 13 := by
        rw [hX 2 4 (by decide)]
        have : d_pin t 2 4 ^ 2 = 13 := by simp [d_pin, dist2_sq, U_pin, fin6_2, fin6_4]; norm_num
        rw [mul_pow, this]
      have h1O_sq : distEuclid (X 1) O ^ 2 = (lam * (t + 3)) ^ 2 := by
        have hm := distEuclid_midpoint_sq (X 1) (X 0) (X 4)
        dsimp only at hm
        have : 4 * distEuclid (X 1) O ^ 2 = 4 * (lam * (t + 3)) ^ 2 := by
          rw [hm, h10, h14, h04]; ring
        linarith
      have h2O_sq : distEuclid (X 2) O ^ 2 = (lam * 2) ^ 2 := by
        have hm := distEuclid_midpoint_sq (X 2) (X 0) (X 4)
        dsimp only at hm
        have : 4 * distEuclid (X 2) O ^ 2 = 4 * (lam * 2) ^ 2 := by
          rw [hm, h20, h24, h04]; ring
        linarith
      have h1O_nn : 0 ≤ distEuclid (X 1) O := Real.sqrt_nonneg _
      have h2O_nn : 0 ≤ distEuclid (X 2) O := Real.sqrt_nonneg _
      have h1O : distEuclid (X 1) O = lam * (t + 3) := by
        have hpos : 0 ≤ lam * (t + 3) := mul_nonneg (le_of_lt hlam) (by linarith)
        nlinarith
      have h2O : distEuclid (X 2) O = lam * 2 := by
        have hpos : 0 ≤ lam * 2 := mul_nonneg (le_of_lt hlam) (by norm_num)
        nlinarith
      have htri := distEuclid_triangle (X 1) (X 2) O
      rw [h1O, h2O, hX 1 2 (by decide)] at htri
      have hd12 : d_pin t 1 2 = Real.sqrt (t ^ 2 + 1) := by simp [d_pin]
      rw [hd12] at htri
      have hle : t + 1 ≤ Real.sqrt (t ^ 2 + 1) := by nlinarith
      have hsq_le : (t + 1) ^ 2 ≤ Real.sqrt (t ^ 2 + 1) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by nlinarith)] at hsq_le
      linarith
    -- 4. Non-realizable in ℝ²
    have hnot_real : ¬ IsRealizable (angleVecOfLengths (d_pin t)) := by
      rintro ⟨Q, hQ, hQa⟩
      rw [angleVec_eq_angleVecOfLengths] at hQa
      rcases law_of_sines_chain (by decide : 3 ≤ 6) hd_la hQ.dist2_isLengthArray hQa.symm with ⟨lam, hlam, hsc⟩
      apply hnot_euclid
      refine ⟨2, lam, fun i j => if j = 0 then (Q i).1 else (Q i).2, hlam, fun x y hxy => ?_⟩
      rw [← hsc x y]
      unfold distEuclid dist2
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide]
    exact ⟨hd_la, ⟨hmem_aff, hd_la.mem_SineSet⟩, hnot_euclid, hnot_real⟩
  refine ⟨hfam, fun t1 t2 ht1 ht2 heq => ?_⟩
  rcases law_of_sines_chain (by decide : 3 ≤ 6) (hfam t1 ht1).1 (hfam t2 ht2).1 heq with
    ⟨lam, hlam, hsc⟩
  have h04 : d_pin t2 0 4 = lam * d_pin t1 0 4 := hsc 0 4
  have hd04_1 : d_pin t1 0 4 = 6 := by
    simp only [d_pin, Fin.reduceEq, and_false, or_self, ↓reduceIte, U_pin, dist2, fin6_0, fin6_4]
    rw [show ((3 : ℝ) - -3) ^ 2 + (-3 - -3) ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd04_2 : d_pin t2 0 4 = 6 := by
    simp only [d_pin, Fin.reduceEq, and_false, or_self, ↓reduceIte, U_pin, dist2, fin6_0, fin6_4]
    rw [show ((3 : ℝ) - -3) ^ 2 + (-3 - -3) ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam1 : lam = 1 := by rw [hd04_1, hd04_2] at h04; linarith
  have h12 := hsc 1 2
  rw [hlam1, one_mul] at h12
  simp only [d_pin, and_self, true_or, ↓reduceIte] at h12
  have hsq := congrArg (fun x => x ^ 2) h12
  rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at hsq
  nlinarith

/-! ### 7. Part (c) (`D'_pin`), Part (d) (`symmOrbitClass E_pin`), and Master Theorem 15 (`C16`) -/

theorem E_pin_part_c :
    let χP := chirotopeOf P_pin_plus
    let χM := chirotopeOf P_pin_minus
    IsConfig D'_pin ∧
    chirotopeOf D'_pin ≠ χP ∧ chirotopeOf D'_pin ≠ χM ∧
    (∃ i j k, chirotopeOf D'_pin i j k ≠ -(χP i j k)) ∧
    (∃ i j k, chirotopeOf D'_pin i j k ≠ -(χM i j k)) ∧
    angleVec D'_pin ∈ (classAffineHull E_pin : Set (AngleVec 6)) ∩ SineSet 6 ∧
    IsRealizable (angleVec D'_pin) ∧
    angleVec D'_pin ∉ angleImage E_pin := by
  intro χP χM
  have hD := isConfig_D'_pin
  have hneP : chirotopeOf D'_pin ≠ χP := by
    intro h
    have h0 := congrFun (congrFun (congrFun h 0) 3) 4
    dsimp only [χP] at h0
    rw [chirotopeOf_D'_pin, chirotopeOf_P_pin_plus] at h0
    exact absurd h0 (by decide)
  have hneM : chirotopeOf D'_pin ≠ χM := by
    intro h
    have h0 := congrFun (congrFun (congrFun h 0) 3) 4
    dsimp only [χM] at h0
    rw [chirotopeOf_D'_pin, chirotopeOf_P_pin_minus] at h0
    exact absurd h0 (by decide)
  have hneNegP : ∃ i j k, chirotopeOf D'_pin i j k ≠ -(χP i j k) :=
    ⟨0, 1, 2, by dsimp only [χP]; rw [chirotopeOf_D'_pin, chirotopeOf_P_pin_plus]; decide⟩
  have hneNegM : ∃ i j k, chirotopeOf D'_pin i j k ≠ -(χM i j k) :=
    ⟨0, 1, 2, by dsimp only [χM]; rw [chirotopeOf_D'_pin, chirotopeOf_P_pin_minus]; decide⟩
  have hmem_aff : angleVec D'_pin ∈ (classAffineHull E_pin : Set (AngleVec 6)) := by
    rw [E_pin_part_a.1]; show eqMatrixPin.mulVec (angleVec D'_pin) = eqRhsPin
    rw [eqMatrixPin_mulVec_iff]
    have hkaw_D := all_kawasaki_of_const_transversal hD 1 (Or.inl rfl) (by
      rw [chirotopeOf_D'_pin]; decide)
    have hS_neg : ∀ (s1 s2 s3 : ℤ) (a b c : ℝ),
        ((-s1 : ℤ) : ℝ) * a + ((-s2 : ℤ) : ℝ) * b + ((-s3 : ℤ) : ℝ) * c = sRhs (-s1) (-s2) (-s3) →
        (s1 : ℝ) * a + (s2 : ℝ) * b + (s3 : ℝ) * c = sRhs s1 s2 s3 := by
      intro s1 s2 s3 a b c h
      have hsr : sRhs (-s1) (-s2) (-s3) = -sRhs s1 s2 s3 := by
        unfold sRhs
        by_cases h1 : s1 = 1 ∧ s2 = 1 ∧ s3 = 1
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
        · by_cases h2 : s1 = -1 ∧ s2 = -1 ∧ s3 = -1
          · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
          · have h1' : ¬ (-s1 = 1 ∧ -s2 = 1 ∧ -s3 = 1) := fun ⟨a, b, c⟩ => h2 ⟨by omega, by omega, by omega⟩
            have h2' : ¬ (-s1 = -1 ∧ -s2 = -1 ∧ -s3 = -1) := fun ⟨a, b, c⟩ => h1 ⟨by omega, by omega, by omega⟩
            simp [h1, h2, h1', h2']
      rw [hsr] at h; push_cast at h; linarith
    refine ⟨hD.satisfiesT, fun r => ?_, hkaw_D⟩
    -- D'_pin agrees with +χP on blocks AB and BC (r < 8), and with -χP on block AC (r ≥ 8)!
    have hne : let blockNodes : Fin 12 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
        ![(0,1,2,5), (1,0,2,5), (2,0,1,5), (5,0,1,2),
          (1,2,3,4), (2,1,3,4), (3,1,2,4), (4,1,2,3),
          (0,3,4,5), (3,0,4,5), (4,0,3,5), (5,0,3,4)]
      let (a, j, k, l) := blockNodes r
      a ≠ j ∧ a ≠ k ∧ a ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by fin_cases r <;> decide
    have hS := hD.satisfiesS _ _ _ _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
    have hsigns : ∀ r : Fin 12,
        let blockNodes : Fin 12 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
          ![(0,1,2,5), (1,0,2,5), (2,0,1,5), (5,0,1,2),
            (1,2,3,4), (2,1,3,4), (3,1,2,4), (4,1,2,3),
            (0,3,4,5), (3,0,4,5), (4,0,3,5), (5,0,3,4)]
        let (a, j, k, l) := blockNodes r
        if r.val < 8 then
          chi6OfMask key6_Dprime a j k = chi6OfMask key6_P a j k ∧
          chi6OfMask key6_Dprime a k l = chi6OfMask key6_P a k l ∧
          chi6OfMask key6_Dprime a l j = chi6OfMask key6_P a l j
        else
          chi6OfMask key6_Dprime a j k = -chi6OfMask key6_P a j k ∧
          chi6OfMask key6_Dprime a k l = -chi6OfMask key6_P a k l ∧
          chi6OfMask key6_Dprime a l j = -chi6OfMask key6_P a l j := by decide
    have hs := hsigns r
    by_cases hr : r.val < 8
    · simp only [hr, ↓reduceIte] at hs
      dsimp only
      rw [chirotopeOf_D'_pin] at hS
      rw [chirotopeOf_P_pin_plus, ← hs.1, ← hs.2.1, ← hs.2.2]
      exact hS
    · simp only [hr, ↓reduceIte] at hs
      dsimp only
      rw [chirotopeOf_D'_pin] at hS
      apply hS_neg
      rw [chirotopeOf_P_pin_plus, ← hs.1, ← hs.2.1, ← hs.2.2]
      exact hS
  have hnot_img : angleVec D'_pin ∉ angleImage E_pin := by
    rintro ⟨Q, hQ, hQa⟩
    have hsim : IsSimilar D'_pin Q := by
      have hd := law_of_sines_chain (by decide : 3 ≤ 6) hD.dist2_isLengthArray
        hQ.1.dist2_isLengthArray (by simpa [angleVec_eq_angleVecOfLengths] using hQa.symm)
      rcases hd with ⟨lam, hlam, hsc⟩
      exact planar_rigidity (by decide : 3 ≤ 6) hD hQ.1 hlam (fun i j => hsc i j)
    have hchQ : chirotopeOf Q ∈ ({χP, χM} : Set _) := by
      rw [← classChirotopes_E_pin]; exact ⟨Q, hQ, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hchQ
    rcases hsim with hpres | hrev
    · have heq := (hpres.isConfig_and_chirotope hD).2.1
      rcases hchQ with h | h
      · exact hneP (heq.symm.trans h)
      · exact hneM (heq.symm.trans h)
    · have hneg := (hrev.isConfig_and_chirotope hD).2.1
      rcases hchQ with h | h
      · rcases hneNegP with ⟨i, j, k, hne⟩
        have h1 := congrFun (congrFun (congrFun h i) j) k
        have h2 := hneg i j k
        exact hne (by omega)
      · rcases hneNegM with ⟨i, j, k, hne⟩
        have h1 := congrFun (congrFun (congrFun h i) j) k
        have h2 := hneg i j k
        exact hne (by omega)
  exact ⟨hD, hneP, hneM, hneNegP, hneNegM, ⟨hmem_aff, hD.mem_SineSet⟩, ⟨D'_pin, hD, rfl⟩, hnot_img⟩

private theorem hullSize_relabel_pin (π : Equiv.Perm (Fin 6)) {P : Fin 6 → Pt2} (hP : IsConfig P) :
    hullSize (relabelConfig π P) = hullSize P := by
  unfold hullSize
  refine Finset.card_bij (fun i _ => π.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hhi : ¬ ∃ a b d : Fin 6, a ≠ i ∧ b ≠ i ∧ d ≠ i ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        chirotopeOf (relabelConfig π P) a b i = chirotopeOf (relabelConfig π P) b d i ∧
        chirotopeOf (relabelConfig π P) b d i = chirotopeOf (relabelConfig π P) d a i := by
      rw [← not_isHullVertex_iff (relabelConfig_isConfig π hP) i]; exact not_not.mpr hi
    rw [← not_not (a := IsHullVertex P (π.symm i)), not_isHullVertex_iff hP (π.symm i)]
    rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩
    apply hhi
    refine ⟨π a, π b, π d, fun h => ha (π.injective (by simpa using h)),
      fun h => hb (π.injective (by simpa using h)),
      fun h => hd (π.injective (by simpa using h)),
      fun h => hab (π.injective h), fun h => had (π.injective h), fun h => hbd (π.injective h), ?_, ?_⟩
    · simp only [relabelConfig_chirotope, Equiv.symm_apply_apply]; exact h1
    · simp only [relabelConfig_chirotope, Equiv.symm_apply_apply]; exact h2
  · intro a _ b _ h; exact π.symm.injective h
  · intro j hj
    refine ⟨π j, ?_, Equiv.symm_apply_apply π j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hhj : ¬ ∃ a b d : Fin 6, a ≠ j ∧ b ≠ j ∧ d ≠ j ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        chirotopeOf P a b j = chirotopeOf P b d j ∧
        chirotopeOf P b d j = chirotopeOf P d a j := by
      rw [← not_isHullVertex_iff hP j]; exact not_not.mpr hj
    rw [← not_not (a := IsHullVertex (relabelConfig π P) (π j)),
      not_isHullVertex_iff (relabelConfig_isConfig π hP) (π j)]
    rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩
    apply hhj
    refine ⟨π.symm a, π.symm b, π.symm d, fun h => ha (by simpa using congrArg π h),
      fun h => hb (by simpa using congrArg π h), fun h => hd (by simpa using congrArg π h),
      fun h => hab (π.symm.injective h), fun h => had (π.symm.injective h),
      fun h => hbd (π.symm.injective h), ?_, ?_⟩
    · simpa [relabelConfig_chirotope] using h1
    · simpa [relabelConfig_chirotope] using h2

private theorem isHullVertex_relabel_pin (π : Equiv.Perm (Fin 6)) (P : Fin 6 → Pt2) (i : Fin 6) :
    IsHullVertex (relabelConfig π P) (π i) ↔ IsHullVertex P i := by
  have himg : relabelConfig π P '' { j : Fin 6 | j ≠ π i } = P '' { j : Fin 6 | j ≠ i } := by
    ext q; constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j ≠ π i := hj
      exact ⟨π.symm j, fun h => hj' (by rw [← h, Equiv.apply_symm_apply]), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' : j ≠ i := hj
      exact ⟨π j, fun h => hj' (π.injective h), by simp only [relabelConfig, Equiv.symm_apply_apply]⟩
  unfold IsHullVertex
  rw [himg]
  simp only [relabelConfig, Equiv.symm_apply_apply]

private theorem isHullVertex_reflect_pin {P : Fin 6 → Pt2} (hP : IsConfig P) (i : Fin 6) :
    IsHullVertex (reflectConfig P) i ↔ IsHullVertex P i := by
  rw [← not_iff_not, not_isHullVertex_iff (reflectConfig_isConfig hP) i, not_isHullVertex_iff hP i]
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩
    simp only [reflectConfig_chirotope hP] at h1 h2
    exact ⟨a, b, d, ha, hb, hd, hab, had, hbd, by omega, by omega⟩
  · rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩
    refine ⟨a, b, d, ha, hb, hd, hab, had, hbd, ?_, ?_⟩
    · simp only [reflectConfig_chirotope hP]; rw [h1]
    · simp only [reflectConfig_chirotope hP]; rw [h2]

private theorem hullSize_reflect_pin {P : Fin 6 → Pt2} (hP : IsConfig P) :
    hullSize (reflectConfig P) = hullSize P := by
  unfold hullSize; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isHullVertex_reflect_pin hP i

private theorem edgeRotVec_symm_pin (χ : Fin 6 → Fin 6 → Fin 6 → ℤ) (a b : Fin 6) :
    edgeRotVec χ a b = edgeRotVec χ b a := by
  funext s; unfold edgeRotVec
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    by_cases h1 : s.node = a ∧ s.p1 = b
    · have h2 : ¬ (s.node = b ∧ s.p1 = a) := fun h => hab (h1.1.symm.trans h.1)
      have h3 : ¬ (s.node = b ∧ s.p2 = a) := fun h => hab (h1.1.symm.trans h.1)
      simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
    · by_cases h2 : s.node = a ∧ s.p2 = b
      · have h3 : ¬ (s.node = b ∧ s.p1 = a) := fun h => hab (h2.1.symm.trans h.1)
        have h4 : ¬ (s.node = b ∧ s.p2 = a) := fun h => hab (h2.1.symm.trans h.1)
        simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right h4]
      · simp only [h1, h2, ↓reduceIte]

private theorem edgeRotVec_neg_pin (χ : Fin 6 → Fin 6 → Fin 6 → ℤ) (a b : Fin 6) :
    edgeRotVec (fun i j k => -χ i j k) a b = -(edgeRotVec χ a b) := by
  funext s; change _ = -(edgeRotVec χ a b s); unfold edgeRotVec
  split_ifs <;> simp

private theorem edgeRotVec_relabel_pin (π : Equiv.Perm (Fin 6))
    (χ : Fin 6 → Fin 6 → Fin 6 → ℤ) (a b : Fin 6) :
    edgeRotVec (fun i j k => χ (π.symm i) (π.symm j) (π.symm k)) (π a) (π b) =
      permAngleVec π (edgeRotVec χ a b) := by
  funext s
  have h1 : π.symm s.node ≠ π.symm s.p1 := fun h => s.hnode_ne_p1 (π.symm.injective h)
  have h2 : π.symm s.node ≠ π.symm s.p2 := fun h => s.hnode_ne_p2 (π.symm.injective h)
  have h3 : π.symm s.p1 ≠ π.symm s.p2 := fun h => (ne_of_lt s.hp1_lt_p2) (π.symm.injective h)
  change _ = slotVal (edgeRotVec χ a b) (π.symm s.node) (π.symm s.p1) (π.symm s.p2)
  have hval : ∀ u v w : Fin 6, u ≠ v → u ≠ w → v ≠ w →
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
    · rw [slotVal_eq_of_gt _ huv huw hgt]
      change (if a = b then 0
        else if u = a ∧ w = b then (χ a v b : ℝ)
        else if u = a ∧ v = b then (χ a w b : ℝ)
        else if u = b ∧ w = a then (χ b v a : ℝ)
        else if u = b ∧ v = a then (χ b w a : ℝ)
        else 0) = _
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        by_cases hA1 : u = a ∧ v = b
        · have hA2 : ¬ (u = a ∧ w = b) := fun h => hvw (hA1.2.trans h.2.symm)
          simp only [ite_eq_left hA1, ite_eq_right hA2]
        · by_cases hA2 : u = a ∧ w = b
          · simp only [ite_eq_right hA1, ite_eq_left hA2]
          · by_cases hB1 : u = b ∧ v = a
            · have hB2 : ¬ (u = b ∧ w = a) := fun h => hvw (hB1.2.trans h.2.symm)
              simp only [ite_eq_right hA1, ite_eq_right hA2, ite_eq_left hB1, ite_eq_right hB2]
            · simp only [hA1, hA2, hB1, ↓reduceIte]
  rw [hval _ _ _ h1 h2 h3]
  unfold edgeRotVec
  have ha : (π a = π b) ↔ a = b := π.injective.eq_iff
  have hn1 : (s.node = π a) ↔ (π.symm s.node = a) :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  have hn2 : (s.node = π b) ↔ (π.symm s.node = b) :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  have hp1a : (s.p1 = π a) ↔ (π.symm s.p1 = a) :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  have hp1b : (s.p1 = π b) ↔ (π.symm s.p1 = b) :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  have hp2a : (s.p2 = π a) ↔ (π.symm s.p2 = a) :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  have hp2b : (s.p2 = π b) ↔ (π.symm s.p2 = b) :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  simp only [ha, hn1, hn2, hp1a, hp1b, hp2a, hp2b, Equiv.symm_apply_apply]

set_option maxHeartbeats 1200000 in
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
        IsRealizable (angleVec (T D'_pin)) ∧ angleVec (T D'_pin) ∉ angleImage E') := by
  have ha := E_pin_part_a
  have hb := E_pin_part_b
  have hbp := E_pin_part_b_prime
  have hc := E_pin_part_c
  have hnotC1 : ¬ ClassConj1 E_pin := by
    intro h1
    have h3 := hbp.1 3 (by norm_num)
    exact h3.2.2.2 (h1 _ h3.2.1.1 h3.2.1.2)
  have hnotC2 : ¬ ClassConj2 E_pin := by
    intro h2
    have h3 := hbp.1 3 (by norm_num)
    have hmem : angleVecOfLengths (d_pin 3) ∈ angleImage E_pin := by rw [← h2]; exact h3.2.1
    rcases hmem with ⟨Q, hQ, hQa⟩
    exact h3.2.2.2 ⟨Q, hQ.1, hQa⟩
  have hnePM : chirotopeOf P_pin_plus ≠ chirotopeOf P_pin_minus := by
    intro h
    have h0 := congrFun (congrFun (congrFun h 0) 1) 3
    rw [chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus] at h0
    exact absurd h0 (by decide)
  have htrans_signs : ∀ a ∈ ({0, 5} : Finset (Fin 6)), ∀ b ∈ ({1, 2} : Finset (Fin 6)),
      ∀ c ∈ ({3, 4} : Finset (Fin 6)),
      chirotopeOf P_pin_plus a b c = 1 ∧ chirotopeOf P_pin_minus a b c = -1 := by
    rw [chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus]; decide
  have hdiff_iff : ∀ i j k : Fin 6, i < j → j < k →
      (chirotopeOf P_pin_plus i j k ≠ chirotopeOf P_pin_minus i j k ↔
        (i ∈ ({0, 5} : Finset (Fin 6)) ∧ j ∈ ({1, 2} : Finset (Fin 6)) ∧ k ∈ ({3, 4} : Finset (Fin 6))) ∨
        (i ∈ ({0, 5} : Finset (Fin 6)) ∧ j ∈ ({3, 4} : Finset (Fin 6)) ∧ k ∈ ({1, 2} : Finset (Fin 6))) ∨
        (i ∈ ({1, 2} : Finset (Fin 6)) ∧ j ∈ ({0, 5} : Finset (Fin 6)) ∧ k ∈ ({3, 4} : Finset (Fin 6))) ∨
        (i ∈ ({1, 2} : Finset (Fin 6)) ∧ j ∈ ({3, 4} : Finset (Fin 6)) ∧ k ∈ ({0, 5} : Finset (Fin 6))) ∨
        (i ∈ ({3, 4} : Finset (Fin 6)) ∧ j ∈ ({0, 5} : Finset (Fin 6)) ∧ k ∈ ({1, 2} : Finset (Fin 6))) ∨
        (i ∈ ({3, 4} : Finset (Fin 6)) ∧ j ∈ ({1, 2} : Finset (Fin 6)) ∧ k ∈ ({0, 5} : Finset (Fin 6)))) := by
    rw [chirotopeOf_P_pin_plus, chirotopeOf_P_pin_minus]; decide
  have hpart_d : ∃ astar bstar cstar : ℝ, 0 < astar ∧ 0 < bstar ∧ 0 < cstar ∧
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
        (∀ i j k : Fin 6, χ'P (π i) (π j) (π k) = (if refl then -(chirotopeOf P_pin_plus i j k) else chirotopeOf P_pin_plus i j k) ∧
          χ'M (π i) (π j) (π k) = (if refl then -(chirotopeOf P_pin_minus i j k) else chirotopeOf P_pin_minus i j k)) ∧
        (∀ i j k : Fin 6, χ'P (π i) (π j) (π k) ≠ χ'M (π i) (π j) (π k) ↔
          chirotopeOf P_pin_plus i j k ≠ chirotopeOf P_pin_minus i j k) ∧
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
        IsRealizable (angleVec (T D'_pin)) ∧ angleVec (T D'_pin) ∉ angleImage E' := by
    rcases hb with ⟨astar, bstar, cstar, hapos, hbpos, hcpos, halo, hahi, hb_d⟩
    refine ⟨astar, bstar, cstar, hapos, hbpos, hcpos, halo, hahi, ?_⟩
    intro d₀ E' hE'
    have hC12 : ¬ ClassConj1 E' ∧ ¬ ClassConj2 E' := by
      rcases hE' with ⟨π, refl, rfl⟩
      have hEcfg : ∀ P ∈ relabelClass π E_pin, IsConfig P := by
        rintro _ ⟨Q, hQ, rfl⟩; exact relabelConfig_isConfig π hQ.1
      cases refl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [relabelClass_conj1_iff, relabelClass_conj2_iff]; exact ⟨hnotC1, hnotC2⟩
      · simp only [↓reduceIte]
        rw [reflectClass_conj1_iff hEcfg, reflectClass_conj2_iff hEcfg,
            relabelClass_conj1_iff, relabelClass_conj2_iff]; exact ⟨hnotC1, hnotC2⟩
    refine ⟨hC12.1, hC12.2, ?_⟩
    rintro π refl rfl
    let E0 := if refl then reflectClass (relabelClass π E_pin) else relabelClass π E_pin
    let T : (Fin 6 → Pt2) → (Fin 6 → Pt2) :=
      fun Q => if refl then reflectConfig (relabelConfig π Q) else relabelConfig π Q
    let permInvΘ : AngleVec 6 → AngleVec 6 :=
      fun θ s => slotVal θ (π s.node) (π s.p1) (π s.p2)
    let permD : (Fin 6 → Fin 6 → ℝ) → (Fin 6 → Fin 6 → ℝ) :=
      fun d x y => d (π.symm x) (π.symm y)
    have hpermInv : ∀ θ, permInvΘ θ = permAngleVec π.symm θ := fun _ => rfl
    have hEcfg : ∀ P ∈ relabelClass π E_pin, IsConfig P := by
      rintro _ ⟨Q, hQ, rfl⟩; exact relabelConfig_isConfig π hQ.1
    have hT_cfg : ∀ {Q : Fin 6 → Pt2}, IsConfig Q → IsConfig (T Q) := by
      intro Q hQ; dsimp only [T]; cases refl
      · exact relabelConfig_isConfig π hQ
      · exact reflectConfig_isConfig (relabelConfig_isConfig π hQ)
    have hT_mem_iff : ∀ Q' : Fin 6 → Pt2, Q' ∈ E0 ↔ ∃ Q ∈ E_pin, T Q = Q' := by
      intro Q'; dsimp only [E0, T]; cases refl
      · simp only [Bool.false_eq_true, ↓reduceIte, relabelClass, Set.mem_image]
      · simp only [↓reduceIte, reflectClass, relabelClass, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩; exact ⟨Q, hQ, rfl⟩
        · rintro ⟨Q, hQ, rfl⟩; exact ⟨relabelConfig π Q, ⟨Q, hQ, rfl⟩, rfl⟩
    have hT_angle : ∀ {Q : Fin 6 → Pt2}, IsConfig Q → angleVec (T Q) = permAngleVec π (angleVec Q) := by
      intro Q hQ; dsimp only [T]; cases refl
      · exact relabelConfig_angleVec π Q
      · simp only [↓reduceIte]
        rw [reflectConfig_angleVec (relabelConfig_isConfig π hQ), relabelConfig_angleVec]
    have hT_chi : ∀ {Q : Fin 6 → Pt2}, IsConfig Q → ∀ i j k : Fin 6,
        chirotopeOf (T Q) i j k =
          if refl then -chirotopeOf Q (π.symm i) (π.symm j) (π.symm k)
          else chirotopeOf Q (π.symm i) (π.symm j) (π.symm k) := by
      intro Q hQ i j k; dsimp only [T]; cases refl
      · exact relabelConfig_chirotope π Q i j k
      · simp only [↓reduceIte, reflectConfig_chirotope (relabelConfig_isConfig π hQ), relabelConfig_chirotope]
    have hT_hull : ∀ {Q : Fin 6 → Pt2}, IsConfig Q → hullSize (T Q) = hullSize Q := by
      intro Q hQ; dsimp only [T]; cases refl
      · exact hullSize_relabel_pin π hQ
      · simp only [↓reduceIte]
        rw [hullSize_reflect_pin (relabelConfig_isConfig π hQ), hullSize_relabel_pin π hQ]
    have hT_hullVertex : ∀ {Q : Fin 6 → Pt2}, IsConfig Q → ∀ i : Fin 6,
        IsHullVertex (T Q) (π i) ↔ IsHullVertex Q i := by
      intro Q hQ i; dsimp only [T]; cases refl
      · exact isHullVertex_relabel_pin π Q i
      · exact (isHullVertex_reflect_pin (relabelConfig_isConfig π hQ) (π i)).trans
          (isHullVertex_relabel_pin π Q i)
    have hT_sign : ∀ {Q : Fin 6 → Pt2}, IsConfig Q → ∀ i j k : Fin 6,
        chirotopeOf (T Q) (π i) (π j) (π k) =
          if refl then -(chirotopeOf Q i j k) else chirotopeOf Q i j k := by
      intro Q hQ i j k; rw [hT_chi hQ]; simp only [Equiv.symm_apply_apply]
    have hE0_eq : E0 = equivClassOf (T P_pin_plus) := by
      dsimp only [E0, T, E_pin]; cases refl
      · exact relabelClass_eq_equivClassOf π isConfig_P_pin_plus
      · simp only [↓reduceIte]
        rw [relabelClass_eq_equivClassOf π isConfig_P_pin_plus,
            reflectClass_eq_equivClassOf (relabelConfig_isConfig π isConfig_P_pin_plus)]
    have hE0_img : angleImage E0 = (permAngleVec π) '' angleImage E_pin := by
      ext θ; constructor
      · rintro ⟨Q', hQ', rfl⟩
        rcases (hT_mem_iff Q').mp hQ' with ⟨Q, hQ, rfl⟩
        exact ⟨angleVec Q, ⟨Q, hQ, rfl⟩, (hT_angle hQ.1).symm⟩
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        exact ⟨T Q, (hT_mem_iff (T Q)).mpr ⟨Q, hQ, rfl⟩, hT_angle hQ.1⟩
    have hE0_aff : (classAffineHull E0 : Set (AngleVec 6)) =
        (permAngleVec π) '' (classAffineHull E_pin : Set (AngleVec 6)) := by
      unfold classAffineHull; rw [hE0_img]
      exact congrArg SetLike.coe (AffineSubspace.map_span (permAngleVec π).toAffineMap _).symm
    have hE0_trans : classTransSpace E0 =
        Submodule.map (permAngleVec π).toLinearMap (classTransSpace E_pin) := by
      unfold classTransSpace; rw [hE0_img]
      rw [← direction_affineSpan ℝ, ← direction_affineSpan ℝ]
      change (affineSpan ℝ ((permAngleVec π).toAffineMap '' angleImage E_pin)).direction = _
      rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
      rfl
    have hclassChi : classChirotopes E0 = {chirotopeOf (T P_pin_plus), chirotopeOf (T P_pin_minus)} := by
      ext χ; constructor
      · rintro ⟨Q', hQ', rfl⟩
        rcases (hT_mem_iff Q').mp hQ' with ⟨Q, hQ, rfl⟩
        have hQm : chirotopeOf Q ∈ ({chirotopeOf P_pin_plus, chirotopeOf P_pin_minus} : Set _) := by
          rw [← classChirotopes_E_pin]; exact ⟨Q, hQ, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQm ⊢
        rcases hQm with h | h
        · left; funext i j k; rw [hT_chi hQ.1, hT_chi isConfig_P_pin_plus, h]
        · right; funext i j k; rw [hT_chi hQ.1, hT_chi isConfig_P_pin_minus, h]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨T P_pin_plus, (hT_mem_iff _).mpr ⟨P_pin_plus, mem_equivClassOf_self isConfig_P_pin_plus, rfl⟩, rfl⟩
        · exact ⟨T P_pin_minus, (hT_mem_iff _).mpr ⟨P_pin_minus, P_pin_minus_mem_E_pin, rfl⟩, rfl⟩
    have hchi_ne' : chirotopeOf (T P_pin_plus) ≠ chirotopeOf (T P_pin_minus) := by
      intro h; apply hnePM; funext i j k
      have h1 := congrFun (congrFun (congrFun h (π i)) (π j)) (π k)
      rw [hT_chi isConfig_P_pin_plus, hT_chi isConfig_P_pin_minus] at h1
      simp only [Equiv.symm_apply_apply] at h1
      cases refl <;> simp at h1 <;> exact h1
    have hdiff_iff' : ∀ i j k : Fin 6,
        chirotopeOf (T P_pin_plus) (π i) (π j) (π k) ≠ chirotopeOf (T P_pin_minus) (π i) (π j) (π k) ↔
        chirotopeOf P_pin_plus i j k ≠ chirotopeOf P_pin_minus i j k := by
      intro i j k
      rw [hT_chi isConfig_P_pin_plus, hT_chi isConfig_P_pin_minus]
      simp only [Equiv.symm_apply_apply]
      cases refl <;> simp [neg_inj]
    have hnoflip' : ¬ HasOneEdgeFlip E0 := by
      dsimp only [E0]; cases refl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hasOneEdgeFlip_relabel_iff]; exact E_pin_not_hasOneEdgeFlip
      · simp only [↓reduceIte]
        rw [hasOneEdgeFlip_reflect_iff hEcfg, hasOneEdgeFlip_relabel_iff]; exact E_pin_not_hasOneEdgeFlip
    have haff_eq' : (classAffineHull E0 : Set (AngleVec 6)) =
        { θ | eqMatrixPin.mulVec (permInvΘ θ) = eqRhsPin } := by
      rw [hE0_aff, ha.1]
      ext θ; simp only [Set.mem_image, Set.mem_setOf_eq, hpermInv]
      constructor
      · rintro ⟨φ, hφ, rfl⟩; rw [permAngleVec_symm_eq, LinearEquiv.symm_apply_apply]; exact hφ
      · intro h; exact ⟨permAngleVec π.symm θ, h, by rw [permAngleVec_symm_eq, LinearEquiv.apply_symm_apply]⟩
    have hrot_block :
        let rotSet' : Set (AngleVec 6) :=
          { v | ∃ χ ∈ ({chirotopeOf (T P_pin_plus), chirotopeOf (T P_pin_minus)} : Set _),
                ∃ a b : Fin 6, a < b ∧ v = edgeRotVec χ a b }
        rotSet'.ncard = 27 ∧
        (∀ a b : Fin 6, a < b →
          (edgeRotVec (chirotopeOf (T P_pin_plus)) (π a) (π b) =
              edgeRotVec (chirotopeOf (T P_pin_minus)) (π a) (π b) ↔
            (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4))) ∧
        Module.finrank ℝ (Submodule.span ℝ rotSet') = 25 ∧
        (∀ v ∈ rotSet', ellPin (permInvΘ v) = 0) := by
      let rotSet : Set (AngleVec 6) :=
        { v | ∃ χ ∈ ({chirotopeOf P_pin_plus, chirotopeOf P_pin_minus} : Set _),
              ∃ a b : Fin 6, a < b ∧ v = edgeRotVec χ a b }
      let L : AngleVec 6 ≃ₗ[ℝ] AngleVec 6 :=
        if refl then
          { toFun := fun v => -(permAngleVec π v),
            invFun := fun v => -(permAngleVec π.symm v),
            map_add' := fun x y => by rw [map_add, neg_add],
            map_smul' := fun c x => by simp [map_smul, smul_neg],
            left_inv := fun x => by simp [permAngleVec_symm_eq],
            right_inv := fun x => by simp [permAngleVec_symm_eq] }
        else permAngleVec π
      have hL_rot : ∀ {Q : Fin 6 → Pt2}, IsConfig Q → ∀ a b : Fin 6,
          edgeRotVec (chirotopeOf (T Q)) (π a) (π b) = L (edgeRotVec (chirotopeOf Q) a b) := by
        intro Q hQ a b
        have hch : chirotopeOf (T Q) =
            if refl then (fun i j k => -chirotopeOf Q (π.symm i) (π.symm j) (π.symm k))
            else (fun i j k => chirotopeOf Q (π.symm i) (π.symm j) (π.symm k)) := by
          funext i j k; rw [hT_chi hQ]; cases refl <;> rfl
        rw [hch]; dsimp only [L]; cases refl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact edgeRotVec_relabel_pin π (chirotopeOf Q) a b
        · simp only [↓reduceIte]
          change edgeRotVec (fun i j k => -(fun i j k => chirotopeOf Q (π.symm i) (π.symm j) (π.symm k)) i j k)
              (π a) (π b) = -(permAngleVec π (edgeRotVec (chirotopeOf Q) a b))
          rw [edgeRotVec_neg_pin, edgeRotVec_relabel_pin]
      have hrot_eq :
          { v | ∃ χ ∈ ({chirotopeOf (T P_pin_plus), chirotopeOf (T P_pin_minus)} : Set _),
                ∃ a b : Fin 6, a < b ∧ v = edgeRotVec χ a b } = L '' rotSet := by
        ext v; constructor
        · rintro ⟨χ, hχ, a, b, hab, rfl⟩
          have hne : π.symm a ≠ π.symm b := fun h => (ne_of_lt hab) (π.symm.injective h)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
          rcases lt_trichotomy (π.symm a) (π.symm b) with hlt | heq | hgt
          · rcases hχ with rfl | rfl
            · refine ⟨edgeRotVec (chirotopeOf P_pin_plus) (π.symm a) (π.symm b),
                ⟨_, Or.inl rfl, _, _, hlt, rfl⟩, ?_⟩
              rw [← hL_rot isConfig_P_pin_plus, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            · refine ⟨edgeRotVec (chirotopeOf P_pin_minus) (π.symm a) (π.symm b),
                ⟨_, Or.inr rfl, _, _, hlt, rfl⟩, ?_⟩
              rw [← hL_rot isConfig_P_pin_minus, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          · exact absurd heq hne
          · rcases hχ with rfl | rfl
            · refine ⟨edgeRotVec (chirotopeOf P_pin_plus) (π.symm b) (π.symm a),
                ⟨_, Or.inl rfl, _, _, hgt, rfl⟩, ?_⟩
              rw [← hL_rot isConfig_P_pin_plus, Equiv.apply_symm_apply, Equiv.apply_symm_apply, edgeRotVec_symm_pin]
            · refine ⟨edgeRotVec (chirotopeOf P_pin_minus) (π.symm b) (π.symm a),
                ⟨_, Or.inr rfl, _, _, hgt, rfl⟩, ?_⟩
              rw [← hL_rot isConfig_P_pin_minus, Equiv.apply_symm_apply, Equiv.apply_symm_apply, edgeRotVec_symm_pin]
        · rintro ⟨_, ⟨χ, hχ, a, b, hab, rfl⟩, rfl⟩
          have hne : π a ≠ π b := fun h => (ne_of_lt hab) (π.injective h)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
          rcases lt_trichotomy (π a) (π b) with hlt | heq | hgt
          · rcases hχ with rfl | rfl
            · exact ⟨_, Or.inl rfl, π a, π b, hlt, (hL_rot isConfig_P_pin_plus a b).symm⟩
            · exact ⟨_, Or.inr rfl, π a, π b, hlt, (hL_rot isConfig_P_pin_minus a b).symm⟩
          · exact absurd heq hne
          · rcases hχ with rfl | rfl
            · exact ⟨_, Or.inl rfl, π b, π a, hgt, by rw [edgeRotVec_symm_pin, hL_rot isConfig_P_pin_plus]⟩
            · exact ⟨_, Or.inr rfl, π b, π a, hgt, by rw [edgeRotVec_symm_pin, hL_rot isConfig_P_pin_minus]⟩
      dsimp only
      rw [hrot_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Set.ncard_image_of_injective rotSet L.injective]; exact ha.2.2.2.1
      · intro a b hab
        rw [hL_rot isConfig_P_pin_plus, hL_rot isConfig_P_pin_minus, L.injective.eq_iff]
        exact ha.2.2.2.2.1 a b hab
      · change Module.finrank ℝ (Submodule.span ℝ (L.toLinearMap '' rotSet)) = 25
        rw [← Submodule.map_span L.toLinearMap rotSet, LinearEquiv.finrank_map_eq]
        exact ha.2.2.2.2.2.1
      · rintro _ ⟨w, hw, rfl⟩
        rw [hpermInv]; dsimp only [L]; cases refl
        · simp only [Bool.false_eq_true, ↓reduceIte, permAngleVec_symm_eq, LinearEquiv.symm_apply_apply]
          exact ha.2.2.2.2.2.2 w hw
        · simp only [↓reduceIte, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            map_neg, permAngleVec_symm_eq, LinearEquiv.symm_apply_apply]
          change ellPinLin (-w) = 0
          rw [map_neg]; change -(ellPin w) = 0; rw [ha.2.2.2.2.2.2 w hw, neg_zero]
    have hell_P : ∀ P : Fin 6 → Pt2, IsConfig P → chirotopeOf P = chirotopeOf (T P_pin_plus) →
        ellPin (permInvΘ (angleVec P)) = -(3 * Real.pi) := by
      intro P hP hch
      let Q : Fin 6 → Pt2 := if refl then reflectConfig (relabelConfig π.symm P) else relabelConfig π.symm P
      have hQ : IsConfig Q := by
        dsimp only [Q]; cases refl
        · exact relabelConfig_isConfig π.symm hP
        · exact reflectConfig_isConfig (relabelConfig_isConfig π.symm hP)
      have hQch : chirotopeOf Q = chirotopeOf P_pin_plus := by
        funext i j k; dsimp only [Q]
        have h1 := congrFun (congrFun (congrFun hch (π i)) (π j)) (π k)
        rw [hT_chi isConfig_P_pin_plus] at h1
        simp only [Equiv.symm_apply_apply] at h1
        cases refl
        · simp only [Bool.false_eq_true, ↓reduceIte, relabelConfig_chirotope, Equiv.symm_symm] at h1 ⊢
          exact h1
        · simp only [↓reduceIte, reflectConfig_chirotope (relabelConfig_isConfig π.symm hP),
            relabelConfig_chirotope, Equiv.symm_symm] at h1 ⊢
          rw [h1, neg_neg]
      have hQa : angleVec Q = permInvΘ (angleVec P) := by
        rw [hpermInv]; dsimp only [Q]; cases refl
        · exact relabelConfig_angleVec π.symm P
        · simp only [↓reduceIte]
          rw [reflectConfig_angleVec (relabelConfig_isConfig π.symm hP), relabelConfig_angleVec]
      rw [← hQa]; exact ellPin_on_chiP hQ hQch
    have hell_M : ∀ P : Fin 6 → Pt2, IsConfig P → chirotopeOf P = chirotopeOf (T P_pin_minus) →
        ellPin (permInvΘ (angleVec P)) = Real.pi := by
      intro P hP hch
      let Q : Fin 6 → Pt2 := if refl then reflectConfig (relabelConfig π.symm P) else relabelConfig π.symm P
      have hQ : IsConfig Q := by
        dsimp only [Q]; cases refl
        · exact relabelConfig_isConfig π.symm hP
        · exact reflectConfig_isConfig (relabelConfig_isConfig π.symm hP)
      have hQch : chirotopeOf Q = chirotopeOf P_pin_minus := by
        funext i j k; dsimp only [Q]
        have h1 := congrFun (congrFun (congrFun hch (π i)) (π j)) (π k)
        rw [hT_chi isConfig_P_pin_minus] at h1
        simp only [Equiv.symm_apply_apply] at h1
        cases refl
        · simp only [Bool.false_eq_true, ↓reduceIte, relabelConfig_chirotope, Equiv.symm_symm] at h1 ⊢
          exact h1
        · simp only [↓reduceIte, reflectConfig_chirotope (relabelConfig_isConfig π.symm hP),
            relabelConfig_chirotope, Equiv.symm_symm] at h1 ⊢
          rw [h1, neg_neg]
      have hQa : angleVec Q = permInvΘ (angleVec P) := by
        rw [hpermInv]; dsimp only [Q]; cases refl
        · exact relabelConfig_angleVec π.symm P
        · simp only [↓reduceIte]
          rw [reflectConfig_angleVec (relabelConfig_isConfig π.symm hP), relabelConfig_angleVec]
      rw [← hQa]; exact ellPin_on_chiM hQ hQch
    have hpermD_len : ∀ {d : Fin 6 → Fin 6 → ℝ}, IsLengthArray d → IsLengthArray (permD d) := by
      intro d hd
      refine ⟨fun x => hd.1 _, fun x y => hd.2.1 _ _,
        fun x y hxy => hd.2.2.1 _ _ (fun h => hxy (π.symm.injective h)),
        fun x y z hxy hxz hyz => hd.2.2.2 _ _ _
          (fun h => hxy (π.symm.injective h))
          (fun h => hxz (π.symm.injective h))
          (fun h => hyz (π.symm.injective h))⟩
    have hpermD_ang : ∀ {d : Fin 6 → Fin 6 → ℝ}, IsLengthArray d →
        angleVecOfLengths (permD d) = permAngleVec π (angleVecOfLengths d) := by
      intro d hd; funext s
      change lawOfCosinesAngle (d (π.symm s.node) (π.symm s.p1))
          (d (π.symm s.node) (π.symm s.p2)) (d (π.symm s.p1) (π.symm s.p2)) =
        slotVal (angleVecOfLengths d) (π.symm s.node) (π.symm s.p1) (π.symm s.p2)
      rw [slotVal_angleVecOfLengths hd.2.1
        (fun h => s.hnode_ne_p1 (π.symm.injective h))
        (fun h => s.hnode_ne_p2 (π.symm.injective h))
        (fun h => (ne_of_lt s.hp1_lt_p2) (π.symm.injective h))]
    have hpermD_cm : ∀ (d : Fin 6 → Fin 6 → ℝ) (w x y z : Fin 6),
        cayleyMenger4 (permD d) (π w) (π x) (π y) (π z) = cayleyMenger4 d w x y z := by
      intro d w x y z; unfold cayleyMenger4; dsimp only; congr 1; funext r c
      have hpts : ∀ idx : Fin 4, π.symm ((![π w, π x, π y, π z] : Fin 4 → Fin 6) idx) =
          (![w, x, y, z] : Fin 4 → Fin 6) idx := by
        intro idx
        fin_cases idx
        · exact π.symm_apply_apply w
        · exact π.symm_apply_apply x
        · exact π.symm_apply_apply y
        · exact π.symm_apply_apply z
      simp only [Matrix.of_apply, permD, hpts]
    have hperm_not_real : ∀ {θ : AngleVec 6}, ¬ IsRealizable θ → ¬ IsRealizable (permAngleVec π θ) := by
      rintro θ hnr ⟨Q, hQ, hQa⟩
      apply hnr
      refine ⟨relabelConfig π.symm Q, relabelConfig_isConfig π.symm hQ, ?_⟩
      rw [relabelConfig_angleVec, hQa, permAngleVec_symm_eq, LinearEquiv.symm_apply_apply]
    have hpart_b' : IsLengthArray (permD d₀) ∧
        (∀ blk : Fin 4 → Fin 6,
          (blk = ![0, 1, 2, 5] ∨ blk = ![1, 2, 3, 4] ∨ blk = ![0, 3, 4, 5]) →
          ∃ Q : Fin 4 → Pt2, IsConfig Q ∧
            (∀ i j k : Fin 4, chirotopeOf Q i j k = chirotopeOf (T P_pin_plus) (π (blk i)) (π (blk j)) (π (blk k))) ∧
            (∀ i j : Fin 4, dist2 (Q i) (Q j) = permD d₀ (π (blk i)) (π (blk j)))) ∧
        angleVecOfLengths (permD d₀) ∈ (classAffineHull E0 : Set (AngleVec 6)) ∩ SineSet 6 ∧
        cayleyMenger4 (permD d₀) (π 1) (π 2) (π 3) (π 5) < 0 ∧
        cayleyMenger4 (permD d₀) (π 0) (π 1) (π 2) (π 3) < 0 ∧
        ¬ IsRealizable (angleVecOfLengths (permD d₀)) := by
      rcases hb_d with ⟨hd, hblks, hmem, hcm1, hcm2, hnr⟩
      refine ⟨hpermD_len hd, fun blk hblk => ?_, ?_, ?_, ?_, ?_⟩
      · rcases hblks blk hblk with ⟨Q, hQ, hQch, hQd⟩
        let Q' : Fin 4 → Pt2 := if refl then reflectConfig Q else Q
        refine ⟨Q', ?_, fun i j k => ?_, fun i j => ?_⟩
        · dsimp only [Q']; cases refl
          · exact hQ
          · exact reflectConfig_isConfig hQ
        · rw [hT_chi isConfig_P_pin_plus]; simp only [Equiv.symm_apply_apply]
          dsimp only [Q']; cases refl
          · exact hQch i j k
          · simp only [↓reduceIte, reflectConfig_chirotope hQ, hQch]
        · simp only [permD, Equiv.symm_apply_apply]
          dsimp only [Q']; cases refl
          · exact hQd i j
          · simp only [↓reduceIte]
            have hdist_refl : dist2 (reflectConfig Q i) (reflectConfig Q j) = dist2 (Q i) (Q j) := by
              unfold dist2 reflectConfig; congr 1; ring
            rw [hdist_refl, hQd i j]
      · rw [hpermD_ang hd, hE0_aff]
        exact ⟨⟨_, hmem.1, rfl⟩, (permAngleVec_mem_SineSet_iff π _).mpr hmem.2⟩
      · exact lt_of_eq_of_lt (hpermD_cm d₀ 1 2 3 5) hcm1
      · exact lt_of_eq_of_lt (hpermD_cm d₀ 0 1 2 3) hcm2
      · rw [hpermD_ang hd]; exact hperm_not_real hnr
    have hpart_bp' : ∀ t : ℝ, 2 < t →
        IsLengthArray (permD (d_pin t)) ∧
        angleVecOfLengths (permD (d_pin t)) ∈ (classAffineHull E0 : Set (AngleVec 6)) ∩ SineSet 6 ∧
        ¬ IsEuclideanUpToScale (permD (d_pin t)) ∧
        ¬ IsRealizable (angleVecOfLengths (permD (d_pin t))) := by
      intro t ht
      rcases hbp.1 t ht with ⟨hd, hmem, hneuc, hnr⟩
      refine ⟨hpermD_len hd, ?_, ?_, ?_⟩
      · rw [hpermD_ang hd, hE0_aff]
        exact ⟨⟨_, hmem.1, rfl⟩, (permAngleVec_mem_SineSet_iff π _).mpr hmem.2⟩
      · rintro ⟨k, lam, Q, hlam, hdist⟩
        apply hneuc
        refine ⟨k, lam, fun i => Q (π i), hlam, fun x y hxy => ?_⟩
        have h := hdist (π x) (π y) (fun h => hxy (π.injective h))
        simpa [permD] using h
      · rw [hpermD_ang hd]; exact hperm_not_real hnr
    have hbp_inj' : ∀ t1 t2 : ℝ, 2 < t1 → 2 < t2 →
        angleVecOfLengths (permD (d_pin t1)) = angleVecOfLengths (permD (d_pin t2)) → t1 = t2 := by
      intro t1 t2 ht1 ht2 heq
      rw [hpermD_ang (hbp.1 t1 ht1).1, hpermD_ang (hbp.1 t2 ht2).1] at heq
      exact hbp.2 t1 t2 ht1 ht2 ((permAngleVec π).injective heq)
    have hc_ne1 : chirotopeOf (T D'_pin) ≠ chirotopeOf (T P_pin_plus) := by
      intro h; apply hc.2.1; funext i j k
      have h1 := congrFun (congrFun (congrFun h (π i)) (π j)) (π k)
      rw [hT_chi hc.1, hT_chi isConfig_P_pin_plus] at h1; simp only [Equiv.symm_apply_apply] at h1
      cases refl <;> simp at h1 <;> exact h1
    have hc_ne2 : chirotopeOf (T D'_pin) ≠ chirotopeOf (T P_pin_minus) := by
      intro h; apply hc.2.2.1; funext i j k
      have h1 := congrFun (congrFun (congrFun h (π i)) (π j)) (π k)
      rw [hT_chi hc.1, hT_chi isConfig_P_pin_minus] at h1; simp only [Equiv.symm_apply_apply] at h1
      cases refl <;> simp at h1 <;> exact h1
    have hc_ne3 : ∃ i j k, chirotopeOf (T D'_pin) i j k ≠ -(chirotopeOf (T P_pin_plus) i j k) := by
      rcases hc.2.2.2.1 with ⟨i, j, k, hne⟩
      refine ⟨π i, π j, π k, ?_⟩
      rw [hT_chi hc.1, hT_chi isConfig_P_pin_plus]; simp only [Equiv.symm_apply_apply]
      cases refl <;> simp <;> omega
    have hc_ne4 : ∃ i j k, chirotopeOf (T D'_pin) i j k ≠ -(chirotopeOf (T P_pin_minus) i j k) := by
      rcases hc.2.2.2.2.1 with ⟨i, j, k, hne⟩
      refine ⟨π i, π j, π k, ?_⟩
      rw [hT_chi hc.1, hT_chi isConfig_P_pin_minus]; simp only [Equiv.symm_apply_apply]
      cases refl <;> simp <;> omega
    have hc_mem' : angleVec (T D'_pin) ∈ (classAffineHull E0 : Set (AngleVec 6)) ∩ SineSet 6 := by
      rw [hT_angle hc.1, hE0_aff]
      exact ⟨⟨_, hc.2.2.2.2.2.1.1, rfl⟩, (permAngleVec_mem_SineSet_iff π _).mpr hc.2.2.2.2.2.1.2⟩
    have hc_not_img' : angleVec (T D'_pin) ∉ angleImage E0 := by
      rw [hT_angle hc.1, hE0_img]
      rintro ⟨φ, hφ, heq⟩
      have hEq := (permAngleVec π).injective heq
      exact hc.2.2.2.2.2.2.2 (hEq ▸ hφ)
    exact ⟨hE0_eq, hT_cfg isConfig_P_pin_plus, hT_cfg isConfig_P_pin_minus,
      (hT_mem_iff _).mpr ⟨P_pin_minus, P_pin_minus_mem_E_pin, rfl⟩,
      hclassChi, hchi_ne',
      fun i j k => ⟨hT_sign isConfig_P_pin_plus i j k, hT_sign isConfig_P_pin_minus i j k⟩,
      hdiff_iff', hnoflip',
      by rw [hT_hull isConfig_P_pin_plus]; exact P_pin_plus_hullVertices.2,
      fun i => (hT_hullVertex isConfig_P_pin_plus i).trans (P_pin_plus_hullVertices.1 i),
      by rw [hT_hull isConfig_P_pin_minus]; exact P_pin_minus_hullVertices.2,
      fun i => (hT_hullVertex isConfig_P_pin_minus i).trans (P_pin_minus_hullVertices.1 i),
      haff_eq', by rw [hE0_trans, LinearEquiv.finrank_map_eq, ha.2.2.1],
      hrot_block, hell_P, hell_M, hpart_b', hpart_bp', hbp_inj',
      hT_cfg hc.1, hc_ne1, hc_ne2, hc_ne3, hc_ne4, hc_mem',
      ⟨T D'_pin, hT_cfg hc.1, rfl⟩, hc_not_img'⟩
  exact ⟨isConfig_P_pin_plus, isConfig_P_pin_minus, P_pin_minus_mem_E_pin,
    classChirotopes_E_pin, hnePM, htrans_signs, hdiff_iff, E_pin_not_hasOneEdgeFlip,
    P_pin_plus_hullVertices.2, P_pin_plus_hullVertices.1,
    P_pin_minus_hullVertices.2, P_pin_minus_hullVertices.1,
    ha.1, ha.2.1, ha.2.2.1, ⟨ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2⟩,
    fun P hP hch => ellPin_on_chiP hP hch,
    fun P hP hch => ellPin_on_chiM hP hch,
    hb, hbp.1, hbp.2,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
    hpart_d⟩

end PlanarAngleClass
