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
public import PlanarAngleClass.ClassN4

/-!
# Exact Classification at `N = 5` (Theorem 9 & Proposition 7)

Pure-kernel enumeration of all `264` realizable chirotopes and `174` radial equivalency
classes at `N = 5` (`144 = 120 + 24` single-chirotope classes with hull `4, 5`; `30`
triangular four-chirotope classes forming one `S₅`-orbit of `E₀ = equivClassOf P5_rep`
in bijection with `(m, χ_B)`), exact affine-hull certification `Λ(E) = W_E` (equations
of rank `13`, dimension `17`, translation space `T(E)` spanned by edge rotations) via
  unimodular `13 × 13` and `D = 2` `17 × 17`
integer inverses, exact `6 / 12 / 12` angles of `squarePyramid5`, and completion of
Proposition 7 (`prop10_parabola_chains`).
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. `(GP3)` Chirotope Identity and Compact `Key5` (`Fin 1024`) Combinatorics -/

/-- Any realizable chirotope satisfies the 3-term Grassmann–Plücker sign identity `(GP3)`. -/
theorem IsConfig.chirotope_GP3 {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P)
    (a b c d e : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ¬ (chirotopeOf P a b c * chirotopeOf P a d e = -(chirotopeOf P a b d * chirotopeOf P a c e) ∧
       chirotopeOf P a b c * chirotopeOf P a d e = chirotopeOf P a b e * chirotopeOf P a c d) := by
  rintro ⟨h1, h2⟩
  have hgp := orientDet_GP3 (P a) (P b) (P c) (P d) (P e)
  have ht1 : orientDet (P a) (P b) (P c) * orientDet (P a) (P d) (P e) ≠ 0 :=
    mul_ne_zero (hP.2 a b c hab hac hbc) (hP.2 a d e had hae hde)
  have ht2 : orientDet (P a) (P b) (P d) * orientDet (P a) (P c) (P e) ≠ 0 :=
    mul_ne_zero (hP.2 a b d hab had hbd) (hP.2 a c e hac hae hce)
  have ht3 : orientDet (P a) (P b) (P e) * orientDet (P a) (P c) (P d) ≠ 0 :=
    mul_ne_zero (hP.2 a b e hab hae hbe) (hP.2 a c d hac had hcd)
  have hsmul : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → signR (x * y) = signR x * signR y := by
    intro x y hx hy
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · rw [signR_eq_neg_one_iff.mpr hx', signR_eq_neg_one_iff.mpr hy',
        signR_eq_one_iff.mpr (mul_pos_of_neg_of_neg hx' hy')]; norm_num
    · rw [signR_eq_neg_one_iff.mpr hx', signR_eq_one_iff.mpr hy',
        signR_eq_neg_one_iff.mpr (mul_neg_of_neg_of_pos hx' hy')]; norm_num
    · rw [signR_eq_one_iff.mpr hx', signR_eq_neg_one_iff.mpr hy',
        signR_eq_neg_one_iff.mpr (mul_neg_of_pos_of_neg hx' hy')]; norm_num
    · rw [signR_eq_one_iff.mpr hx', signR_eq_one_iff.mpr hy',
        signR_eq_one_iff.mpr (mul_pos hx' hy')]; norm_num
  unfold chirotopeOf at h1 h2
  rw [← hsmul _ _ (hP.2 a b c hab hac hbc) (hP.2 a d e had hae hde),
      ← hsmul _ _ (hP.2 a b d hab had hbd) (hP.2 a c e hac hae hce)] at h1
  rw [← hsmul _ _ (hP.2 a b c hab hac hbc) (hP.2 a d e had hae hde),
      ← hsmul _ _ (hP.2 a b e hab hae hbe) (hP.2 a c d hac had hcd)] at h2
  rcases signR_ne_zero ht1 with hs | hs
  · have p1 := signR_eq_one_iff.mp hs
    have p2 := signR_eq_neg_one_iff.mp (by omega : signR (orientDet (P a) (P b) (P d) * orientDet (P a) (P c) (P e)) = -1)
    have p3 := signR_eq_one_iff.mp (by omega : signR (orientDet (P a) (P b) (P e) * orientDet (P a) (P c) (P d)) = 1)
    linarith
  · have n1 := signR_eq_neg_one_iff.mp hs
    have n2 := signR_eq_one_iff.mp (by omega : signR (orientDet (P a) (P b) (P d) * orientDet (P a) (P c) (P e)) = 1)
    have n3 := signR_eq_neg_one_iff.mp (by omega : signR (orientDet (P a) (P b) (P e) * orientDet (P a) (P c) (P d)) = -1)
    linarith

/-- Compact 10-bit chirotope key at `N = 5`, indexed by the 10 sorted triples. -/
abbrev Key5 := Fin 1024

def triIdx5 (a b c : Fin 5) : ℕ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 1, 4 => 2
  | 0, 2, 3 => 3 | 0, 2, 4 => 4 | 0, 3, 4 => 5
  | 1, 2, 3 => 6 | 1, 2, 4 => 7 | 1, 3, 4 => 8
  | 2, 3, 4 => 9 | _, _, _ => 0

def key5Bit (m : Key5) (t : ℕ) : Bool := (m.val >>> t) &&& 1 == 1

def chiOfKey5 (m : Key5) (i j k : Fin 5) : ℤ :=
  if i = j ∨ i = k ∨ j = k then 0
  else
    let sgn : ℤ :=
      (if i < j then 1 else -1) * (if i < k then 1 else -1) * (if j < k then 1 else -1)
    let a := min i (min j k)
    let c := max i (max j k)
    let b := if i ≠ a ∧ i ≠ c then i else if j ≠ a ∧ j ≠ c then j else k
    sgn * boolToSign (key5Bit m (triIdx5 a b c))

def validP4_5 (m : Key5) : Bool :=
  let chk (a b c d : Fin 5) : Bool :=
    let s1 := chiOfKey5 m b c d
    let s2 := -chiOfKey5 m a c d
    let s3 := chiOfKey5 m a b d
    let s4 := -chiOfKey5 m a b c
    !(s1 == s2 && s1 == s3 && s1 == s4)
  chk 0 1 2 3 && chk 0 1 2 4 && chk 0 1 3 4 && chk 0 2 3 4 && chk 1 2 3 4

def validGP3_5 (m : Key5) : Bool :=
  let chk (a b c d e : Fin 5) : Bool :=
    let s1 := chiOfKey5 m a b c * chiOfKey5 m a d e
    let s2 := -(chiOfKey5 m a b d * chiOfKey5 m a c e)
    let s3 := chiOfKey5 m a b e * chiOfKey5 m a c d
    !(s1 == s2 && s1 == s3)
  chk 0 1 2 3 4 && chk 1 0 2 3 4 && chk 2 0 1 3 4 && chk 3 0 1 2 4 && chk 4 0 1 2 3

def valid5 (m : Key5) : Bool := validP4_5 m && validGP3_5 m

def radKey5 (m : Key5) : ℕ :=
  let bit (i j k l : Fin 5) : ℕ :=
    if 0 < chiOfKey5 m i j k + chiOfKey5 m i k l + chiOfKey5 m i l j then 1 else 0
  let vals : List ℕ :=
    [bit 0 1 2 3, bit 0 1 2 4, bit 0 1 3 4, bit 0 2 3 4,
     bit 1 0 2 3, bit 1 0 2 4, bit 1 0 3 4, bit 1 2 3 4,
     bit 2 0 1 3, bit 2 0 1 4, bit 2 0 3 4, bit 2 1 3 4,
     bit 3 0 1 2, bit 3 0 1 4, bit 3 0 2 4, bit 3 1 2 4,
     bit 4 0 1 2, bit 4 0 1 3, bit 4 0 2 3, bit 4 1 2 3]
  vals.foldl (fun acc b => acc * 2 + b) 0

def isHullKey5 (m : Key5) (i : Fin 5) : Bool :=
  !((List.finRange 5).any fun a : Fin 5 =>
    (List.finRange 5).any fun b : Fin 5 =>
      (List.finRange 5).any fun d : Fin 5 =>
        a != i && b != i && d != i && a != b && a != d && b != d &&
        chiOfKey5 m a b i == chiOfKey5 m b d i &&
        chiOfKey5 m b d i == chiOfKey5 m d a i)

def hullSizeKey5 (m : Key5) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 => isHullKey5 m i = true)).card

def packKey5 (f : Fin 10 → Bool) : Key5 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
   (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
   (if f 6 then 64 else 0) + (if f 7 then 128 else 0) + (if f 8 then 256 else 0) +
   (if f 9 then 512 else 0), by split_ifs <;> omega⟩

def relabelKey5 (π : Equiv.Perm (Fin 5)) (m : Key5) : Key5 :=
  packKey5 ![decide (0 < chiOfKey5 m (π.symm 0) (π.symm 1) (π.symm 2)),
             decide (0 < chiOfKey5 m (π.symm 0) (π.symm 1) (π.symm 3)),
             decide (0 < chiOfKey5 m (π.symm 0) (π.symm 1) (π.symm 4)),
             decide (0 < chiOfKey5 m (π.symm 0) (π.symm 2) (π.symm 3)),
             decide (0 < chiOfKey5 m (π.symm 0) (π.symm 2) (π.symm 4)),
             decide (0 < chiOfKey5 m (π.symm 0) (π.symm 3) (π.symm 4)),
             decide (0 < chiOfKey5 m (π.symm 1) (π.symm 2) (π.symm 3)),
             decide (0 < chiOfKey5 m (π.symm 1) (π.symm 2) (π.symm 4)),
             decide (0 < chiOfKey5 m (π.symm 1) (π.symm 3) (π.symm 4)),
             decide (0 < chiOfKey5 m (π.symm 2) (π.symm 3) (π.symm 4))]

def negKey5 (m : Key5) : Key5 := ⟨1023 - m.val, by omega⟩

noncomputable def key5Of (P : Fin 5 → Pt2) : Key5 :=
  packKey5 ![decide (chirotopeOf P 0 1 2 = 1),
             decide (chirotopeOf P 0 1 3 = 1),
             decide (chirotopeOf P 0 1 4 = 1),
             decide (chirotopeOf P 0 2 3 = 1),
             decide (chirotopeOf P 0 2 4 = 1),
             decide (chirotopeOf P 0 3 4 = 1),
             decide (chirotopeOf P 1 2 3 = 1),
             decide (chirotopeOf P 1 2 4 = 1),
             decide (chirotopeOf P 1 3 4 = 1),
             decide (chirotopeOf P 2 3 4 = 1)]

/-- The 3 integer seed configurations generating all 264 realizable chirotopes at `N = 5`. -/
def S5_hull5 : Fin 5 → Pt2 := ![(0, 0), (2, 0), (3, 2), (1, 4), (-1, 2)]
def S5_hull4 : Fin 5 → Pt2 := ![(0, 0), (4, 0), (4, 4), (0, 4), (1, 2)]

def k5_hull5 : Key5 := ⟨1023, by omega⟩
def k5_hull4 : Key5 := ⟨991, by omega⟩
def k5_P5_rep : Key5 := ⟨127, by omega⟩

/-- The 4 integer witnesses realizing the 4 chirotopes of `E₀ = equivClassOf P5_rep`. -/
def E5_wit (idx : Fin 4) : Fin 5 → Pt2 :=
  match idx with
  | 0 => P5_rep
  | 1 => ![(4, 16), (6, 36), (0, 0), (2, 4), (1, -160)]
  | 2 => ![(2, 4), (4, 16), (6, 36), (0, 0), (1, -160)]
  | 3 => ![(0, 0), (4, 0), (3, 2), (1, 3), (10, -1)]

def E5_witKey (idx : Fin 4) : Key5 :=
  match idx with
  | 0 => ⟨127, by omega⟩
  | 1 => ⟨507, by omega⟩
  | 2 => ⟨875, by omega⟩
  | 3 => ⟨75, by omega⟩

private theorem fin4_mk5 {α : Type*} (a b c d : α) (n : ℕ) (hn : n < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨n, hn⟩ =
      match n with | 0 => a | 1 => b | 2 => c | _ => d := by
  rcases n with _ | _ | _ | _ | n <;> first | rfl | omega

private theorem fin5_mk5 {α : Type*} (a b c d e : α) (n : ℕ) (hn : n < 5) :
    (![a, b, c, d, e] : Fin 5 → α) ⟨n, hn⟩ =
      match n with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e := by
  rcases n with _ | _ | _ | _ | _ | n <;> first | rfl | omega

private theorem isConfig_of_int5 (P : Fin 5 → Pt2)
    (hdet : ∀ a b c : Fin 5, a < b → b < c → orientDet (P a) (P b) (P c) ≠ 0) :
    IsConfig P := by
  have hall : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → orientDet (P a) (P b) (P c) ≠ 0 := by
    intro a b c hab hac hbc
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact hdet a b c h1 h2
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · rw [orientDet_swap23]; exact neg_ne_zero.mpr (hdet a c b h3 h2)
        · rw [orientDet_cyc (P c) (P a) (P b)]; exact hdet c a b h3 h1
    · rcases lt_or_gt_of_ne hac with h2 | h2
      · rw [orientDet_swap12]; exact neg_ne_zero.mpr (hdet b a c h1 h2)
      · rcases lt_or_gt_of_ne hbc with h3 | h3
        · rw [← orientDet_cyc (P a) (P b) (P c)]; exact hdet b c a h3 h2
        · rw [orientDet_swap12, orientDet_cyc (P c) (P b) (P a)]; exact neg_ne_zero.mpr (hdet c b a h3 h1)
  refine ⟨fun a b h => ?_, hall⟩
  by_contra hne
  have hex : ∃ c : Fin 5, c ≠ a ∧ c ≠ b := by
    have hlt : ({a, b} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      have h2 : ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, _, hc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  rcases hex with ⟨c, hca, hcb⟩
  exact hall a b c hne hca.symm hcb.symm (by rw [h, orientDet_self12])

theorem isConfig_S5_hull5 : IsConfig S5_hull5 :=
  isConfig_of_int5 S5_hull5 fun a b c hab hbc => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | (exfalso; revert hab hbc; decide) | (unfold orientDet S5_hull5; simp only [fin5_mk5]; norm_num)

theorem isConfig_S5_hull4 : IsConfig S5_hull4 :=
  isConfig_of_int5 S5_hull4 fun a b c hab hbc => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | (exfalso; revert hab hbc; decide) | (unfold orientDet S5_hull4; simp only [fin5_mk5]; norm_num)

theorem isConfig_P5_rep : IsConfig P5_rep :=
  isConfig_of_int5 P5_rep fun a b c hab hbc => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | (exfalso; revert hab hbc; decide) | (unfold orientDet P5_rep; simp only [fin5_mk5]; norm_num)

theorem isConfig_E5_wit (idx : Fin 4) : IsConfig (E5_wit idx) := by
  fin_cases idx
  · exact isConfig_P5_rep
  · exact isConfig_of_int5 (E5_wit 1) fun a b c hab hbc => by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | (exfalso; revert hab hbc; decide) | (unfold orientDet E5_wit; simp only [fin5_mk5]; norm_num)
  · exact isConfig_of_int5 (E5_wit 2) fun a b c hab hbc => by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | (exfalso; revert hab hbc; decide) | (unfold orientDet E5_wit; simp only [fin5_mk5]; norm_num)
  · exact isConfig_of_int5 (E5_wit 3) fun a b c hab hbc => by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | (exfalso; revert hab hbc; decide) | (unfold orientDet E5_wit; simp only [fin5_mk5]; norm_num)

theorem key5Of_S5_hull5 : key5Of S5_hull5 = k5_hull5 := by
  apply Fin.ext; simp [key5Of, packKey5, k5_hull5, chirotopeOf, orientDet, signR, S5_hull5]; norm_num

theorem key5Of_S5_hull4 : key5Of S5_hull4 = k5_hull4 := by
  apply Fin.ext; simp [key5Of, packKey5, k5_hull4, chirotopeOf, orientDet, signR, S5_hull4]; norm_num

theorem key5Of_P5_rep : key5Of P5_rep = k5_P5_rep := by
  apply Fin.ext; simp [key5Of, packKey5, k5_P5_rep, chirotopeOf, orientDet, signR, P5_rep]; norm_num

theorem key5Of_E5_wit (idx : Fin 4) : key5Of (E5_wit idx) = E5_witKey idx := by
  fin_cases idx
  · exact key5Of_P5_rep
  · apply Fin.ext; simp [key5Of, packKey5, E5_witKey, E5_wit, chirotopeOf, orientDet, signR]; norm_num
  · apply Fin.ext; simp [key5Of, packKey5, E5_witKey, E5_wit, chirotopeOf, orientDet, signR]; norm_num
  · apply Fin.ext; simp [key5Of, packKey5, E5_witKey, E5_wit, chirotopeOf, orientDet, signR]; norm_num

/-! ### 2. Bridge Between `Key5` and Geometric Chirotopes/Radial Systems/Hull Size -/

theorem chiOfKey5_isAltSign (m : Key5) : IsAltSign (chiOfKey5 m) := by
  have h1 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      chiOfKey5 m a b c = 1 ∨ chiOfKey5 m a b c = -1 := by
    intro a b c hab hac hbc
    unfold chiOfKey5
    simp only [hab, hac, hbc, or_self, ↓reduceIte]
    cases key5Bit m _ <;> simp [boolToSign] <;> split_ifs <;> decide
  have h2 : ∀ a b c : Fin 5, chiOfKey5 m b a c = -chiOfKey5 m a b c := by
    intro a b c
    by_cases h : a = b ∨ a = c ∨ b = c
    · unfold chiOfKey5; have h' : b = a ∨ b = c ∨ a = c := by tauto
      simp [h, h']
    · have hab_ne : a ≠ b := fun e => h (Or.inl e)
      have h' : ¬ (b = a ∨ b = c ∨ a = c) := fun e => h (by tauto)
      unfold chiOfKey5; simp only [h, h', ↓reduceIte]
      have hmin : min b (min a c) = min a (min b c) := by rw [← min_assoc, min_comm b a, min_assoc]
      have hmax : max b (max a c) = max a (max b c) := by rw [← max_assoc, max_comm b a, max_assoc]
      have hmid : (if b ≠ min a (min b c) ∧ b ≠ max a (max b c) then b
                   else if a ≠ min a (min b c) ∧ a ≠ max a (max b c) then a else c) =
                  (if a ≠ min a (min b c) ∧ a ≠ max a (max b c) then a
                   else if b ≠ min a (min b c) ∧ b ≠ max a (max b c) then b else c) := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          first | (exfalso; revert h; decide) | decide
      rw [hmin, hmax, hmid]
      have hsgn : (if b < a then (1 : ℤ) else -1) * (if b < c then 1 else -1) * (if a < c then 1 else -1) =
          -((if a < b then (1 : ℤ) else -1) * (if a < c then 1 else -1) * (if b < c then 1 else -1)) := by
        rcases lt_or_gt_of_ne hab_ne with hab | hab
        · have hba : ¬ b < a := not_lt_of_gt hab; simp only [hab, hba, ↓reduceIte]; ring
        · have hba : ¬ a < b := not_lt_of_gt hab; simp only [hab, hba, ↓reduceIte]; ring
      rw [hsgn]; ring
  have h3 : ∀ a b c : Fin 5, chiOfKey5 m a c b = -chiOfKey5 m a b c := by
    intro a b c
    by_cases h : a = b ∨ a = c ∨ b = c
    · unfold chiOfKey5; have h' : a = c ∨ a = b ∨ c = b := by tauto
      simp [h, h']
    · have hbc_ne : b ≠ c := fun e => h (Or.inr (Or.inr e))
      have h' : ¬ (a = c ∨ a = b ∨ c = b) := fun e => h (by tauto)
      unfold chiOfKey5; simp only [h, h', ↓reduceIte]
      have hmin : min a (min c b) = min a (min b c) := by rw [min_comm c b]
      have hmax : max a (max c b) = max a (max b c) := by rw [max_comm c b]
      have hmid : (if a ≠ min a (min b c) ∧ a ≠ max a (max b c) then a
                   else if c ≠ min a (min b c) ∧ c ≠ max a (max b c) then c else b) =
                  (if a ≠ min a (min b c) ∧ a ≠ max a (max b c) then a
                   else if b ≠ min a (min b c) ∧ b ≠ max a (max b c) then b else c) := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          first | (exfalso; revert h; decide) | decide
      rw [hmin, hmax, hmid]
      have hsgn : (if a < c then (1 : ℤ) else -1) * (if a < b then 1 else -1) * (if c < b then 1 else -1) =
          -((if a < b then (1 : ℤ) else -1) * (if a < c then 1 else -1) * (if b < c then 1 else -1)) := by
        rcases lt_or_gt_of_ne hbc_ne with hbc | hbc
        · have hcb : ¬ c < b := not_lt_of_gt hbc; simp only [hbc, hcb, ↓reduceIte]; ring
        · have hcb : ¬ b < c := not_lt_of_gt hbc; simp only [hbc, hcb, ↓reduceIte]; ring
      rw [hsgn]; ring
  exact ⟨h1, h2, h3⟩

theorem key5Bit_packKey5 (f : Fin 10 → Bool) (t : Fin 10) :
    key5Bit (packKey5 f) t.val = f t := by
  unfold key5Bit packKey5
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  set x0 : ℕ := if f 0 then 1 else 0
  set x1 : ℕ := if f 1 then 1 else 0
  set x2 : ℕ := if f 2 then 1 else 0
  set x3 : ℕ := if f 3 then 1 else 0
  set x4 : ℕ := if f 4 then 1 else 0
  set x5 : ℕ := if f 5 then 1 else 0
  set x6 : ℕ := if f 6 then 1 else 0
  set x7 : ℕ := if f 7 then 1 else 0
  set x8 : ℕ := if f 8 then 1 else 0
  set x9 : ℕ := if f 9 then 1 else 0
  have hb0 : x0 ≤ 1 := by dsimp [x0]; split_ifs <;> omega
  have hb1 : x1 ≤ 1 := by dsimp [x1]; split_ifs <;> omega
  have hb2 : x2 ≤ 1 := by dsimp [x2]; split_ifs <;> omega
  have hb3 : x3 ≤ 1 := by dsimp [x3]; split_ifs <;> omega
  have hb4 : x4 ≤ 1 := by dsimp [x4]; split_ifs <;> omega
  have hb5 : x5 ≤ 1 := by dsimp [x5]; split_ifs <;> omega
  have hb6 : x6 ≤ 1 := by dsimp [x6]; split_ifs <;> omega
  have hb7 : x7 ≤ 1 := by dsimp [x7]; split_ifs <;> omega
  have hb8 : x8 ≤ 1 := by dsimp [x8]; split_ifs <;> omega
  have hb9 : x9 ≤ 1 := by dsimp [x9]; split_ifs <;> omega
  have hsum :
      (if f 0 = true then 1 else 0) + (if f 1 = true then 2 else 0) +
      (if f 2 = true then 4 else 0) + (if f 3 = true then 8 else 0) +
      (if f 4 = true then 16 else 0) + (if f 5 = true then 32 else 0) +
      (if f 6 = true then 64 else 0) + (if f 7 = true then 128 else 0) +
      (if f 8 = true then 256 else 0) + (if f 9 = true then 512 else 0) =
      x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9 := by
    dsimp [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
    have hmul : ∀ (b : Bool) (c : ℕ), (if b = true then c else 0) = c * (if b = true then 1 else 0) := by
      intro b c; cases b <;> simp
    rw [hmul (f 1) 2, hmul (f 2) 4, hmul (f 3) 8, hmul (f 4) 16, hmul (f 5) 32,
        hmul (f 6) 64, hmul (f 7) 128, hmul (f 8) 256, hmul (f 9) 512]
  rw [hsum]
  fin_cases t
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 0 % 2 = x0 := by omega
    rw [this]; dsimp [x0]; cases f 0 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 1 % 2 = x1 := by omega
    rw [this]; dsimp [x1]; cases f 1 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 2 % 2 = x2 := by omega
    rw [this]; dsimp [x2]; cases f 2 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 3 % 2 = x3 := by omega
    rw [this]; dsimp [x3]; cases f 3 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 4 % 2 = x4 := by omega
    rw [this]; dsimp [x4]; cases f 4 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 5 % 2 = x5 := by omega
    rw [this]; dsimp [x5]; cases f 5 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 6 % 2 = x6 := by omega
    rw [this]; dsimp [x6]; cases f 6 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 7 % 2 = x7 := by omega
    rw [this]; dsimp [x7]; cases f 7 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 8 % 2 = x8 := by omega
    rw [this]; dsimp [x8]; cases f 8 <;> rfl
  · have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9) / 2 ^ 9 % 2 = x9 := by omega
    rw [this]; dsimp [x9]; cases f 9 <;> rfl

theorem chiOfKey5_injective : Function.Injective chiOfKey5 := by
  intro m1 m2 h
  have hbit : ∀ t : Fin 10, key5Bit m1 t.val = key5Bit m2 t.val := by
    intro t
    have htri : ∀ a b c : Fin 5, a < b → b < c →
        key5Bit m1 (triIdx5 a b c) = key5Bit m2 (triIdx5 a b c) := by
      intro a b c hab hbc
      have hc := congrFun (congrFun (congrFun h a) b) c
      have hmin : min a (min b c) = a := min_eq_left (le_min (le_of_lt hab) (le_of_lt (hab.trans hbc)))
      have hmax : max a (max b c) = c := by rw [max_eq_right (le_of_lt hbc), max_eq_right (le_of_lt (hab.trans hbc))]
      have hmid : (if a ≠ a ∧ a ≠ c then a else if b ≠ a ∧ b ≠ c then b else c) = b := by
        simp [(ne_of_lt hab).symm, ne_of_lt hbc]
      unfold chiOfKey5 at hc
      simp only [ne_of_lt hab, ne_of_lt (hab.trans hbc), ne_of_lt hbc, or_self, ↓reduceIte,
        hab, hab.trans hbc, hbc, hmin, hmax, hmid, one_mul] at hc
      cases hb1 : key5Bit m1 (triIdx5 a b c) <;> cases hb2 : key5Bit m2 (triIdx5 a b c) <;>
        simp [hb1, hb2, boolToSign] at hc ⊢
    fin_cases t
    · exact htri 0 1 2 (by decide) (by decide)
    · exact htri 0 1 3 (by decide) (by decide)
    · exact htri 0 1 4 (by decide) (by decide)
    · exact htri 0 2 3 (by decide) (by decide)
    · exact htri 0 2 4 (by decide) (by decide)
    · exact htri 0 3 4 (by decide) (by decide)
    · exact htri 1 2 3 (by decide) (by decide)
    · exact htri 1 2 4 (by decide) (by decide)
    · exact htri 1 3 4 (by decide) (by decide)
    · exact htri 2 3 4 (by decide) (by decide)
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 10
  · have hb := hbit ⟨k, hk⟩
    unfold key5Bit at hb
    simpa [Nat.testBit, Nat.and_one_is_mod] using hb
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le m1.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ k by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le m2.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ k by omega)))]

theorem key5Bit_packKey5_tri (f : Fin 5 → Fin 5 → Fin 5 → Bool) (x y z : Fin 5)
    (hxy : x < y) (hyz : y < z) :
    key5Bit (packKey5 ![f 0 1 2, f 0 1 3, f 0 1 4, f 0 2 3, f 0 2 4,
                        f 0 3 4, f 1 2 3, f 1 2 4, f 1 3 4, f 2 3 4]) (triIdx5 x y z) = f x y z := by
  have hlt10 : triIdx5 x y z < 10 := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> first | (exfalso; revert hxy hyz; decide) | decide
  rw [show triIdx5 x y z = (⟨triIdx5 x y z, hlt10⟩ : Fin 10).val from rfl, key5Bit_packKey5]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> first | (exfalso; revert hxy hyz; decide) | rfl

theorem chiOfKey5_relabel (σ : Equiv.Perm (Fin 5)) (k : Key5) (a b c : Fin 5) :
    chiOfKey5 (relabelKey5 σ k) a b c = chiOfKey5 k (σ.symm a) (σ.symm b) (σ.symm c) := by
  have hlt : ∀ x y z : Fin 5, x < y → y < z →
      chiOfKey5 (relabelKey5 σ k) x y z = chiOfKey5 k (σ.symm x) (σ.symm y) (σ.symm z) := by
    intro x y z hxy hyz
    have hmin : min x (min y z) = x := min_eq_left (le_min (le_of_lt hxy) (le_of_lt (hxy.trans hyz)))
    have hmax : max x (max y z) = z := by rw [max_eq_right (le_of_lt hyz), max_eq_right (le_of_lt (hxy.trans hyz))]
    have hmid : (if x ≠ x ∧ x ≠ z then x else if y ≠ x ∧ y ≠ z then y else z) = y := by
      simp [(ne_of_lt hxy).symm, ne_of_lt hyz]
    conv_lhs => unfold chiOfKey5
    simp only [ne_of_lt hxy, ne_of_lt (hxy.trans hyz), ne_of_lt hyz, or_self, ↓reduceIte,
      hxy, hxy.trans hyz, hyz, hmin, hmax, hmid, one_mul]
    have hnz := (chiOfKey5_isAltSign k).1 (σ.symm x) (σ.symm y) (σ.symm z)
      (fun h => ne_of_lt hxy (σ.symm.injective h))
      (fun h => ne_of_lt (hxy.trans hyz) (σ.symm.injective h))
      (fun h => ne_of_lt hyz (σ.symm.injective h))
    unfold relabelKey5
    rw [key5Bit_packKey5_tri (fun u v w => decide (0 < chiOfKey5 k (σ.symm u) (σ.symm v) (σ.symm w))) x y z hxy hyz]
    rcases hnz with h | h <;> (rw [h]; rfl)
  have halt1 := chiOfKey5_isAltSign (relabelKey5 σ k)
  have halt2 := chiOfKey5_isAltSign k
  by_cases hab : a = b
  · subst hab; rw [halt1.eq_zero_of_eq12, halt2.eq_zero_of_eq12]
  by_cases hac : a = c
  · subst hac; rw [halt1.eq_zero_of_eq13, halt2.eq_zero_of_eq13]
  by_cases hbc : b = c
  · subst hbc; rw [halt1.eq_zero_of_eq23, halt2.eq_zero_of_eq23]
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact hlt a b c h1 h2
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · have := halt1.2.2 a c b; have := halt2.2.2 (σ.symm a) (σ.symm c) (σ.symm b); have := hlt a c b h3 h2; omega
      · have := halt1.2.1 c a b; have := halt1.2.2 a c b
        have := halt2.2.1 (σ.symm c) (σ.symm a) (σ.symm b); have := halt2.2.2 (σ.symm a) (σ.symm c) (σ.symm b)
        have := hlt c a b h3 h1; omega
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · have := halt1.2.1 b a c; have := halt2.2.1 (σ.symm b) (σ.symm a) (σ.symm c); have := hlt b a c h1 h2; omega
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · have := halt1.2.2 b c a; have := halt1.2.1 b a c
        have := halt2.2.2 (σ.symm b) (σ.symm c) (σ.symm a); have := halt2.2.1 (σ.symm b) (σ.symm a) (σ.symm c)
        have := hlt b c a h3 h2; omega
      · have := halt1.2.1 c b a; have := halt1.2.2 b c a; have := halt1.2.1 b a c
        have := halt2.2.1 (σ.symm c) (σ.symm b) (σ.symm a); have := halt2.2.2 (σ.symm b) (σ.symm c) (σ.symm a)
        have := halt2.2.1 (σ.symm b) (σ.symm a) (σ.symm c)
        have := hlt c b a h3 h1; omega

theorem chiOfKey5_neg (k : Key5) (a b c : Fin 5) :
    chiOfKey5 (negKey5 k) a b c = -chiOfKey5 k a b c := by
  have hbit_neg : ∀ (q : Key5) (t : Fin 10), key5Bit (negKey5 q) t.val = !(key5Bit q t.val) := by
    intro q t
    have hlt := q.isLt
    unfold key5Bit negKey5
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hdiv : (1023 - q.val) / 2 ^ t.val % 2 = 1 - q.val / 2 ^ t.val % 2 := by
      fin_cases t <;> (dsimp only; omega)
    rw [hdiv]
    have hmod : q.val / 2 ^ t.val % 2 = 0 ∨ q.val / 2 ^ t.val % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm]
  by_cases h : a = b ∨ a = c ∨ b = c
  · unfold chiOfKey5; simp [h]
  · unfold chiOfKey5; simp only [h, ↓reduceIte]
    have ht : triIdx5 (min a (min b c))
        (if a ≠ min a (min b c) ∧ a ≠ max a (max b c) then a
         else if b ≠ min a (min b c) ∧ b ≠ max a (max b c) then b else c)
        (max a (max b c)) < 10 := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rw [hbit_neg k ⟨_, ht⟩]
    cases key5Bit k _ <;> simp [boolToSign]

theorem chiOfKey5_key5Of {P : Fin 5 → Pt2} (hP : IsConfig P) :
    chiOfKey5 (key5Of P) = chirotopeOf P := by
  have hlt : ∀ a b c : Fin 5, a < b → b < c → chiOfKey5 (key5Of P) a b c = chirotopeOf P a b c := by
    intro a b c hab hbc
    have hnz := signR_ne_zero (hP.2 a b c (ne_of_lt hab) (ne_of_lt (hab.trans hbc)) (ne_of_lt hbc))
    have hmin : min a (min b c) = a := min_eq_left (le_min (le_of_lt hab) (le_of_lt (hab.trans hbc)))
    have hmax : max a (max b c) = c := by rw [max_eq_right (le_of_lt hbc), max_eq_right (le_of_lt (hab.trans hbc))]
    have hmid : (if a ≠ a ∧ a ≠ c then a else if b ≠ a ∧ b ≠ c then b else c) = b := by
      simp [(ne_of_lt hab).symm, ne_of_lt hbc]
    unfold chiOfKey5
    simp only [ne_of_lt hab, ne_of_lt (hab.trans hbc), ne_of_lt hbc, or_self, ↓reduceIte,
      hab, hab.trans hbc, hbc, hmin, hmax, hmid, one_mul]
    unfold key5Of
    rw [key5Bit_packKey5_tri (fun u v w => decide (chirotopeOf P u v w = 1)) a b c hab hbc]
    rcases hnz with h | h <;> simp [boolToSign, chirotopeOf, h]
  have halt := chiOfKey5_isAltSign (key5Of P)
  have hPalt := chirotopeOf_isAltSign hP
  funext a b c
  by_cases hab : a = b
  · subst hab; rw [halt.eq_zero_of_eq12, hPalt.eq_zero_of_eq12]
  by_cases hac : a = c
  · subst hac; rw [halt.eq_zero_of_eq13, hPalt.eq_zero_of_eq13]
  by_cases hbc : b = c
  · subst hbc; rw [halt.eq_zero_of_eq23, hPalt.eq_zero_of_eq23]
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact hlt a b c h1 h2
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · have := halt.2.2 a c b; have := hPalt.2.2 a c b; have := hlt a c b h3 h2; omega
      · have := halt.2.1 c a b; have := halt.2.2 a c b
        have := hPalt.2.1 c a b; have := hPalt.2.2 a c b
        have := hlt c a b h3 h1; omega
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · have := halt.2.1 b a c; have := hPalt.2.1 b a c; have := hlt b a c h1 h2; omega
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · have := halt.2.2 b c a; have := halt.2.1 b a c
        have := hPalt.2.2 b c a; have := hPalt.2.1 b a c
        have := hlt b c a h3 h2; omega
      · have := halt.2.1 c b a; have := halt.2.2 b c a; have := halt.2.1 b a c
        have := hPalt.2.1 c b a; have := hPalt.2.2 b c a; have := hPalt.2.1 b a c
        have := hlt c b a h3 h1; omega

theorem valid5_key5Of {P : Fin 5 → Pt2} (hP : IsConfig P) : valid5 (key5Of P) = true := by
  have hc := chiOfKey5_key5Of hP
  have hp4 : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      !(chiOfKey5 (key5Of P) b c d == -chiOfKey5 (key5Of P) a c d &&
        chiOfKey5 (key5Of P) b c d == chiOfKey5 (key5Of P) a b d &&
        chiOfKey5 (key5Of P) b c d == -chiOfKey5 (key5Of P) a b c) = true := by
    intro a b c d hab hac had hbc hbd hcd
    rw [hc, Bool.not_eq_true']
    by_contra h
    have ht : (chirotopeOf P b c d == -chirotopeOf P a c d &&
        chirotopeOf P b c d == chirotopeOf P a b d &&
        chirotopeOf P b c d == -chirotopeOf P a b c) = true := Bool.eq_true_of_not_eq_false h
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hP.chirotope_P4 a b c d hab hac had hbc hbd hcd ⟨ht.1.1, ht.1.2, ht.2⟩
  have hgp3 : ∀ a b c d e : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      !(chiOfKey5 (key5Of P) a b c * chiOfKey5 (key5Of P) a d e ==
          -(chiOfKey5 (key5Of P) a b d * chiOfKey5 (key5Of P) a c e) &&
        chiOfKey5 (key5Of P) a b c * chiOfKey5 (key5Of P) a d e ==
          chiOfKey5 (key5Of P) a b e * chiOfKey5 (key5Of P) a c d) = true := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    rw [hc, Bool.not_eq_true']
    by_contra h
    have ht : (chirotopeOf P a b c * chirotopeOf P a d e ==
          -(chirotopeOf P a b d * chirotopeOf P a c e) &&
        chirotopeOf P a b c * chirotopeOf P a d e ==
          chirotopeOf P a b e * chirotopeOf P a c d) = true := Bool.eq_true_of_not_eq_false h
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hP.chirotope_GP3 a b c d e hab hac had hae hbc hbd hbe hcd hce hde ⟨ht.1, ht.2⟩
  unfold valid5 validP4_5 validGP3_5
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hp4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hp4 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hp4 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hp4 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hp4 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
   ⟨⟨⟨⟨hgp3 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hgp3 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hgp3 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hgp3 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hgp3 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩

theorem key5Of_relabel {P : Fin 5 → Pt2} (hP : IsConfig P) (π : Equiv.Perm (Fin 5)) :
    key5Of (relabelConfig π P) = relabelKey5 π (key5Of P) := by
  apply chiOfKey5_injective
  rw [chiOfKey5_key5Of (relabelConfig_isConfig π hP)]
  funext a b c
  rw [chiOfKey5_relabel, chiOfKey5_key5Of hP]; rfl

theorem key5Of_reflect {P : Fin 5 → Pt2} (hP : IsConfig P) :
    key5Of (reflectConfig P) = negKey5 (key5Of P) := by
  apply chiOfKey5_injective
  rw [chiOfKey5_key5Of (reflectConfig_isConfig hP)]
  funext a b c
  rw [chiOfKey5_neg, chiOfKey5_key5Of hP, reflectConfig_chirotope hP]

theorem sameRadialSystem_iff_radKey5 {P Q : Fin 5 → Pt2} (hP : IsConfig P) (hQ : IsConfig Q) :
    SameRadialSystem P Q ↔ radKey5 (key5Of P) = radKey5 (key5Of Q) := by
  rw [sameRadialSystem_iff_majority hP hQ]
  have hcp := chiOfKey5_key5Of hP
  have hcq := chiOfKey5_key5Of hQ
  have hfold_inj : ∀ l1 l2 : List ℕ, l1.length = l2.length →
      (∀ x ∈ l1, x = 0 ∨ x = 1) → (∀ x ∈ l2, x = 0 ∨ x = 1) →
      (l1.foldl (fun acc b => acc * 2 + b) 0 = l2.foldl (fun acc b => acc * 2 + b) 0 ↔ l1 = l2) := by
    intro l1 l2 hlen h1 h2
    constructor
    · intro heq
      have hgen : ∀ (xs ys : List ℕ) (a b : ℕ), xs.length = ys.length →
          (∀ x ∈ xs, x = 0 ∨ x = 1) → (∀ y ∈ ys, y = 0 ∨ y = 1) →
          xs.foldl (fun acc d => acc * 2 + d) a = ys.foldl (fun acc d => acc * 2 + d) b →
          a = b ∧ xs = ys := by
        intro xs; induction xs with
        | nil => intro ys a b hl _ _ hf; cases ys with | nil => exact ⟨hf, rfl⟩ | cons _ _ => simp at hl
        | cons x xs ih =>
          intro ys a b hl hx hy hf
          cases ys with
          | nil => simp at hl
          | cons y ys =>
            simp only [List.length_cons, Nat.succ.injEq] at hl
            simp only [List.foldl_cons] at hf
            have ⟨hab, htail⟩ := ih ys (a * 2 + x) (b * 2 + y) hl
              (fun z hz => hx z (List.mem_cons_of_mem _ hz))
              (fun z hz => hy z (List.mem_cons_of_mem _ hz)) hf
            have hxy : a = b ∧ x = y := by
              rcases hx x (by simp) with rfl | rfl <;> rcases hy y (by simp) with rfl | rfl <;> omega
            exact ⟨hxy.1, by rw [hxy.2, htail]⟩
      exact (hgen l1 l2 0 0 hlen h1 h2 heq).2
    · intro h; rw [h]
  constructor
  · intro h; unfold radKey5
    apply congrArg (List.foldl (fun acc b => acc * 2 + b) 0)
    rw [hcp, hcq]
    simp only [List.cons.injEq, and_true]
    have hbit : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        (if 0 < chirotopeOf P i j k + chirotopeOf P i k l + chirotopeOf P i l j then (1 : ℕ) else 0) =
        (if 0 < chirotopeOf Q i j k + chirotopeOf Q i k l + chirotopeOf Q i l j then 1 else 0) := by
      intro i j k l h1 h2 h3 h4 h5 h6; simp [h i j k l h1 h2 h3 h4 h5 h6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact hbit _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro h i j k l hij hik hil hjk hjl hkl
    have heq_list : ∀ a b : Fin 5 → Fin 5 → Fin 5 → ℤ,
        IsAltSign a → IsAltSign b →
        (∀ x y z w : Fin 5, x ≠ y → x ≠ z → x ≠ w → y < z → z < w →
          (0 < a x y z + a x z w + a x w y ↔ 0 < b x y z + b x z w + b x w y)) →
        (0 < a i j k + a i k l + a i l j ↔ 0 < b i j k + b i k l + b i l j) := by
      intro a b ha hb hord
      have hcycmaj : ∀ (f : Fin 5 → Fin 5 → Fin 5 → ℤ), IsAltSign f →
          ∀ x y z w : Fin 5, f x y w + f x w z + f x z y = -(f x y z + f x z w + f x w y) := by
        intro f hf x y z w
        have s1 := hf.2.2 x y w; have s2 := hf.2.2 x w z; have s3 := hf.2.2 x z y; omega
      have hne0 : ∀ (f : Fin 5 → Fin 5 → Fin 5 → ℤ), IsAltSign f →
          ∀ x y z w : Fin 5, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
            f x y z + f x z w + f x w y ≠ 0 := by
        intro f hf x y z w h1 h2 h3 h4 h5 h6
        rcases hf.1 x y z h1 h2 h4 with s1 | s1 <;>
        rcases hf.1 x z w h2 h3 h6 with s2 | s2 <;>
        rcases hf.1 x w y h3 h1 h5.symm with s3 | s3 <;> omega
      rcases lt_trichotomy j k with hjk' | heq | hjk'
      · rcases lt_trichotomy k l with hkl' | heq | hkl'
        · exact hord i j k l hij hik hil hjk' hkl'
        · exact absurd heq hkl
        · rcases lt_trichotomy j l with hjl' | heq | hjl'
          · have h1 := hord i j l k hij hil hik hjl' hkl'
            rw [hcycmaj a ha i j k l, hcycmaj b hb i j k l] at h1
            have := hne0 a ha i j k l hij hik hil hjk hjl hkl
            have := hne0 b hb i j k l hij hik hil hjk hjl hkl; omega
          · exact absurd heq hjl
          · have h1 := hord i l j k hil hij hik hjl' hjk'
            have hca : a i j k + a i k l + a i l j = a i l j + a i j k + a i k l := by omega
            have hcb : b i j k + b i k l + b i l j = b i l j + b i j k + b i k l := by omega
            rwa [hca, hcb]
      · exact absurd heq hjk
      · rcases lt_trichotomy j l with hjl' | heq | hjl'
        · have h1 := hord i k j l hik hij hil hjk' hjl'
          rw [hcycmaj a ha i k l j, hcycmaj b hb i k l j] at h1
          have := hne0 a ha i k l j hik hil hij hkl hjk.symm hjl.symm
          have := hne0 b hb i k l j hik hil hij hkl hjk.symm hjl.symm; omega
        · exact absurd heq hjl
        · rcases lt_trichotomy k l with hkl' | heq | hkl'
          · have h1 := hord i k l j hik hil hij hkl' hjl'
            have hca : a i j k + a i k l + a i l j = a i k l + a i l j + a i j k := by omega
            have hcb : b i j k + b i k l + b i l j = b i k l + b i l j + b i j k := by omega
            rwa [hca, hcb]
          · exact absurd heq hkl
          · have h1 := hord i l k j hil hik hij hkl' hjk'
            rw [hcycmaj a ha i l j k, hcycmaj b hb i l j k] at h1
            have := hne0 a ha i l j k hil hij hik hjl.symm hkl.symm hjk
            have := hne0 b hb i l j k hil hij hik hjl.symm hkl.symm hjk; omega
    unfold radKey5 at h
    dsimp only at h
    rw [hcp, hcq] at h
    have hlist := (hfold_inj _ _ (by rfl)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> simp)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> simp)).mp h
    simp only [List.cons.injEq, and_true] at hlist
    apply heq_list _ _ (chirotopeOf_isAltSign hP) (chirotopeOf_isAltSign hQ)
    intro x y z w hxy hxz hxw hyz hzw
    have hite : ∀ (p q : Prop) [Decidable p] [Decidable q],
        (if p then (1 : ℕ) else 0) = (if q then 1 else 0) → (p ↔ q) := by
      intro p q _ _ heq; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at heq ⊢
    rcases hlist with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
    have hcases_bool :
        ((List.finRange 5).all fun x =>
         (List.finRange 5).all fun y =>
         (List.finRange 5).all fun z =>
         (List.finRange 5).all fun w =>
           if x == y || x == z || x == w || !(y < z) || !(z < w) then true
           else ([(0,1,2,3), (0,1,2,4), (0,1,3,4), (0,2,3,4),
                  (1,0,2,3), (1,0,2,4), (1,0,3,4), (1,2,3,4),
                  (2,0,1,3), (2,0,1,4), (2,0,3,4), (2,1,3,4),
                  (3,0,1,2), (3,0,1,4), (3,0,2,4), (3,1,2,4),
                  (4,0,1,2), (4,0,1,3), (4,0,2,3), (4,1,2,3)] :
                 List (Fin 5 × Fin 5 × Fin 5 × Fin 5)).contains (x, y, z, w)) = true := by decide
    have hcases : (x, y, z, w) = (0, 1, 2, 3) ∨ (x, y, z, w) = (0, 1, 2, 4) ∨
        (x, y, z, w) = (0, 1, 3, 4) ∨ (x, y, z, w) = (0, 2, 3, 4) ∨
        (x, y, z, w) = (1, 0, 2, 3) ∨ (x, y, z, w) = (1, 0, 2, 4) ∨
        (x, y, z, w) = (1, 0, 3, 4) ∨ (x, y, z, w) = (1, 2, 3, 4) ∨
        (x, y, z, w) = (2, 0, 1, 3) ∨ (x, y, z, w) = (2, 0, 1, 4) ∨
        (x, y, z, w) = (2, 0, 3, 4) ∨ (x, y, z, w) = (2, 1, 3, 4) ∨
        (x, y, z, w) = (3, 0, 1, 2) ∨ (x, y, z, w) = (3, 0, 1, 4) ∨
        (x, y, z, w) = (3, 0, 2, 4) ∨ (x, y, z, w) = (3, 1, 2, 4) ∨
        (x, y, z, w) = (4, 0, 1, 2) ∨ (x, y, z, w) = (4, 0, 1, 3) ∨
        (x, y, z, w) = (4, 0, 2, 3) ∨ (x, y, z, w) = (4, 1, 2, 3) := by
      rw [List.all_eq_true] at hcases_bool
      have h1 := hcases_bool x (List.mem_finRange x)
      rw [List.all_eq_true] at h1
      have h2 := h1 y (List.mem_finRange y)
      rw [List.all_eq_true] at h2
      have h3 := h2 z (List.mem_finRange z)
      rw [List.all_eq_true] at h3
      have h4 := h3 w (List.mem_finRange w)
      simp only [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hxz, beq_eq_false_iff_ne.mpr hxw,
        hyz, hzw, decide_true, Bool.not_true, Bool.or_self, Bool.false_or, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, List.mem_nil_iff, or_false] at h4
      exact h4
    rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
      cases hc
    · exact hite _ _ h0
    · exact hite _ _ h1
    · exact hite _ _ h2
    · exact hite _ _ h3
    · exact hite _ _ h4
    · exact hite _ _ h5
    · exact hite _ _ h6
    · exact hite _ _ h7
    · exact hite _ _ h8
    · exact hite _ _ h9
    · exact hite _ _ h10
    · exact hite _ _ h11
    · exact hite _ _ h12
    · exact hite _ _ h13
    · exact hite _ _ h14
    · exact hite _ _ h15
    · exact hite _ _ h16
    · exact hite _ _ h17
    · exact hite _ _ h18
    · exact hite _ _ h19

theorem isHullVertex_iff_isHullKey5 {P : Fin 5 → Pt2} (hP : IsConfig P) (i : Fin 5) :
    IsHullVertex P i ↔ isHullKey5 (key5Of P) i = true := by
  have hcp := chiOfKey5_key5Of hP
  rw [← not_iff_not, not_isHullVertex_iff hP i, ← hcp]
  simp only [isHullKey5, Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩
    exact ⟨a, b, d, ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hd⟩, hab⟩, had⟩, hbd⟩, h1⟩, h2⟩⟩
  · rintro ⟨a, b, d, ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hd⟩, hab⟩, had⟩, hbd⟩, h1⟩, h2⟩⟩
    exact ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩

theorem hullSize_eq_hullSizeKey5 {P : Fin 5 → Pt2} (hP : IsConfig P) :
    hullSize P = hullSizeKey5 (key5Of P) := by
  unfold hullSize hullSizeKey5; congr 1; ext i; simp [isHullVertex_iff_isHullKey5 hP]

/-! ### 3. Pure-Kernel Realizability of All 264 Valid `Key5` via `N = 4 → N = 5` Reduction -/

def liftPerm45 (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun i := if h : i.val < 4 then ⟨(π ⟨i.val, h⟩).val, by omega⟩ else 4
  invFun i := if h : i.val < 4 then ⟨(π.symm ⟨i.val, h⟩).val, by omega⟩ else 4
  left_inv i := by
    by_cases h : i.val < 4
    · simp [h]
    · have hi4 : i = 4 := Fin.ext (by omega); subst hi4; simp
  right_inv i := by
    by_cases h : i.val < 4
    · simp [h]
    · have hi4 : i = 4 := Fin.ext (by omega); subst hi4; simp

def mkPerm5 (v : Fin 5 → Fin 5) : Equiv.Perm (Fin 5) :=
  let inv (y : Fin 5) : Fin 5 :=
    if v 0 = y then 0 else if v 1 = y then 1 else if v 2 = y then 2 else if v 3 = y then 3 else 4
  if h : (∀ i : Fin 5, inv (v i) = i) ∧ (∀ i : Fin 5, v (inv i) = i) then
    ⟨v, inv, h.1, h.2⟩
  else 1

def restrict5to4 (m : Key5) : Key4 :=
  ![key5Bit m 0, key5Bit m 1, key5Bit m 3, key5Bit m 6]

def extend4to5 (b4 : Key4) (ext : Fin 64) : Key5 :=
  packKey5 ![b4 0, b4 1, (ext.val >>> 0) &&& 1 == 1,
             b4 2, (ext.val >>> 1) &&& 1 == 1, (ext.val >>> 2) &&& 1 == 1,
             b4 3, (ext.val >>> 3) &&& 1 == 1, (ext.val >>> 4) &&& 1 == 1,
             (ext.val >>> 5) &&& 1 == 1]

def seedKey5 (s : Fin 3) : Key5 :=
  match s with | 0 => k5_hull5 | 1 => k5_hull4 | 2 => k5_P5_rep

def seedConfig5 (s : Fin 3) : Fin 5 → Pt2 :=
  match s with | 0 => S5_hull5 | 1 => S5_hull4 | 2 => P5_rep

def applySymmKey5 (m : Key5) (π : Equiv.Perm (Fin 5)) (refl : Bool) : Key5 :=
  if refl then negKey5 (relabelKey5 π m) else relabelKey5 π m

def applySymmConfig5 (P : Fin 5 → Pt2) (π : Equiv.Perm (Fin 5)) (refl : Bool) : Fin 5 → Pt2 :=
  if refl then reflectConfig (relabelConfig π P) else relabelConfig π P

theorem applySymmKey5_inv (k : Key5) (σ : Equiv.Perm (Fin 5)) (r : Bool) :
    applySymmKey5 (applySymmKey5 k σ.symm r) σ r = k := by
  apply chiOfKey5_injective
  funext a b c
  unfold applySymmKey5
  cases r
  · simp [chiOfKey5_relabel]
  · simp [chiOfKey5_neg, chiOfKey5_relabel]

def conv4ExtWit (ext : Fin 64) : Fin 3 × (Fin 5 → Fin 5) × Bool :=
  match ext.val with
  | 0  => (2, ![0, 3, 2, 1, 4], true)
  | 1  => (1, ![3, 0, 1, 4, 2], false)
  | 3  => (1, ![1, 0, 3, 4, 2], true)
  | 7  => (2, ![0, 1, 2, 3, 4], false)
  | 11 => (0, ![0, 1, 2, 4, 3], false)
  | 15 => (1, ![0, 1, 2, 4, 3], false)
  | 30 => (2, ![1, 2, 3, 0, 4], false)
  | 31 => (1, ![2, 1, 0, 4, 3], true)
  | 32 => (1, ![0, 3, 2, 4, 1], true)
  | 33 => (0, ![0, 1, 4, 2, 3], false)
  | 41 => (1, ![1, 0, 3, 2, 4], true)
  | 43 => (1, ![2, 1, 0, 3, 4], true)
  | 48 => (1, ![2, 3, 0, 4, 1], false)
  | 52 => (2, ![2, 3, 0, 1, 4], false)
  | 56 => (0, ![0, 3, 2, 1, 4], true)
  | 57 => (1, ![0, 3, 2, 1, 4], true)
  | 59 => (1, ![0, 1, 2, 3, 4], false)
  | 60 => (1, ![3, 2, 1, 4, 0], true)
  | 62 => (1, ![1, 2, 3, 4, 0], false)
  | 63 => (0, ![0, 1, 2, 3, 4], false)
  | _  => (0, ![0, 1, 2, 3, 4], false)

def tri4ExtWit (ext : Fin 64) : Fin 3 × (Fin 5 → Fin 5) × Bool :=
  match ext.val with
  | 1  => (1, ![1, 4, 3, 2, 0], false)
  | 3  => (1, ![2, 1, 4, 3, 0], false)
  | 10 => (2, ![2, 4, 1, 0, 3], false)
  | 11 => (2, ![3, 4, 1, 0, 2], true)
  | 17 => (2, ![2, 3, 4, 0, 1], true)
  | 18 => (2, ![1, 3, 0, 4, 2], false)
  | 19 => (2, ![1, 2, 0, 4, 3], true)
  | 20 => (2, ![1, 2, 4, 0, 3], true)
  | 21 => (2, ![1, 3, 4, 0, 2], false)
  | 22 => (2, ![2, 3, 0, 4, 1], true)
  | 26 => (1, ![2, 4, 1, 3, 0], false)
  | 30 => (1, ![1, 4, 2, 3, 0], true)
  | 33 => (2, ![1, 4, 3, 0, 2], false)
  | 37 => (2, ![2, 4, 3, 0, 1], true)
  | 52 => (1, ![1, 2, 4, 3, 0], true)
  | 53 => (1, ![1, 3, 4, 2, 0], false)
  | 60 => (2, ![3, 4, 2, 0, 1], false)
  | 62 => (2, ![1, 4, 2, 0, 3], true)
  | _  => (0, ![0, 1, 2, 3, 4], false)

theorem conv4ExtWit_ok :
    ∀ ext : Fin 64, valid5 (extend4to5 k_conv4 ext) = true →
      let w := conv4ExtWit ext
      applySymmKey5 (seedKey5 w.1) (mkPerm5 w.2.1) w.2.2 = extend4to5 k_conv4 ext := by
  decide

theorem tri4ExtWit_ok :
    ∀ ext : Fin 64, valid5 (extend4to5 k_tri4 ext) = true →
      let w := tri4ExtWit ext
      applySymmKey5 (seedKey5 w.1) (mkPerm5 w.2.1) w.2.2 = extend4to5 k_tri4 ext := by
  decide

theorem valid5_restrict_validP4 :
    ∀ m : Key5, valid5 m = true → validP4_4 (restrict5to4 m) = true := by
  have h32 : ∀ hi lo : Fin 32,
      valid5 ⟨hi.val * 32 + lo.val, by omega⟩ = true →
      validP4_4 (restrict5to4 ⟨hi.val * 32 + lo.val, by omega⟩) = true := by
    decide
  intro m hm
  have h := h32 ⟨m.val / 32, by omega⟩ ⟨m.val % 32, by omega⟩
  have heq : (⟨m.val / 32 * 32 + m.val % 32, by omega⟩ : Key5) = m := Fin.ext (by dsimp; omega)
  rw [heq] at h; exact h hm

private theorem ordered4_fin5 (a1 b1 c1 s : Fin 5) (h1 : a1 < b1) (h2 : b1 < c1) (h3 : c1 < s) :
    (a1, b1, c1, s) = (0, 1, 2, 3) ∨ (a1, b1, c1, s) = (0, 1, 2, 4) ∨
    (a1, b1, c1, s) = (0, 1, 3, 4) ∨ (a1, b1, c1, s) = (0, 2, 3, 4) ∨
    (a1, b1, c1, s) = (1, 2, 3, 4) := by
  rcases a1 with ⟨a1, ha1⟩; rcases b1 with ⟨b1, hb1⟩; rcases c1 with ⟨c1, hc1⟩; rcases s with ⟨s, hs⟩
  simp only [Fin.lt_def, Prod.mk.injEq, Fin.ext_iff] at *
  omega

private theorem ordered5_fin5 (a b1 c1 d1 s : Fin 5)
    (hb1 : b1 < c1) (hc1 : c1 < d1) (hd1 : d1 < s)
    (hab1 : a ≠ b1) (hac1 : a ≠ c1) (had1 : a ≠ d1) (has : a ≠ s) :
    (a, b1, c1, d1, s) = (0, 1, 2, 3, 4) ∨ (a, b1, c1, d1, s) = (1, 0, 2, 3, 4) ∨
    (a, b1, c1, d1, s) = (2, 0, 1, 3, 4) ∨ (a, b1, c1, d1, s) = (3, 0, 1, 2, 4) ∨
    (a, b1, c1, d1, s) = (4, 0, 1, 2, 3) := by
  rcases a with ⟨a, ha⟩; rcases b1 with ⟨b1, hb1'⟩; rcases c1 with ⟨c1, hc1'⟩
  rcases d1 with ⟨d1, hd1'⟩; rcases s with ⟨s, hs⟩
  simp only [Fin.lt_def, Prod.mk.injEq, Fin.ext_iff, ne_eq] at *
  omega

theorem applySymmKey5_valid5 (m : Key5) (π : Equiv.Perm (Fin 5)) (refl : Bool) :
    valid5 m = true → valid5 (applySymmKey5 m π refl) = true := by
  intro hm
  have hp4_all : ∀ k : Key5, validP4_5 k = true →
      ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ¬ (chiOfKey5 k b c d = -chiOfKey5 k a c d ∧
           chiOfKey5 k b c d = chiOfKey5 k a b d ∧
           chiOfKey5 k b c d = -chiOfKey5 k a b c) := by
    intro k hk a b c d hab hac had hbc hbd hcd h0
    have halt0 := chiOfKey5_isAltSign k
    have s12 : ∀ p q r s : Fin 5,
        (chiOfKey5 k q r s = -chiOfKey5 k p r s ∧ chiOfKey5 k q r s = chiOfKey5 k p q s ∧
         chiOfKey5 k q r s = -chiOfKey5 k p q r) →
        (chiOfKey5 k p r s = -chiOfKey5 k q r s ∧ chiOfKey5 k p r s = chiOfKey5 k q p s ∧
         chiOfKey5 k p r s = -chiOfKey5 k q p r) := by
      intro p q r s ⟨e1, e2, e3⟩; have := halt0.2.1 p q s; have := halt0.2.1 p q r; omega
    have s23 : ∀ p q r s : Fin 5,
        (chiOfKey5 k q r s = -chiOfKey5 k p r s ∧ chiOfKey5 k q r s = chiOfKey5 k p q s ∧
         chiOfKey5 k q r s = -chiOfKey5 k p q r) →
        (chiOfKey5 k r q s = -chiOfKey5 k p q s ∧ chiOfKey5 k r q s = chiOfKey5 k p r s ∧
         chiOfKey5 k r q s = -chiOfKey5 k p r q) := by
      intro p q r s ⟨e1, e2, e3⟩; have := halt0.2.1 q r s; have := halt0.2.2 p q r; omega
    have s34 : ∀ p q r s : Fin 5,
        (chiOfKey5 k q r s = -chiOfKey5 k p r s ∧ chiOfKey5 k q r s = chiOfKey5 k p q s ∧
         chiOfKey5 k q r s = -chiOfKey5 k p q r) →
        (chiOfKey5 k q s r = -chiOfKey5 k p s r ∧ chiOfKey5 k q s r = chiOfKey5 k p q r ∧
         chiOfKey5 k q s r = -chiOfKey5 k p q s) := by
      intro p q r s ⟨e1, e2, e3⟩; have := halt0.2.2 q r s; have := halt0.2.2 p r s; omega
    have pass1 : ∃ p q r s : Fin 5, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        p < s ∧ q < s ∧ r < s ∧
        (chiOfKey5 k q r s = -chiOfKey5 k p r s ∧ chiOfKey5 k q r s = chiOfKey5 k p q s ∧
         chiOfKey5 k q r s = -chiOfKey5 k p q r) := by
      rcases lt_or_gt_of_ne hab with h1 | h1
      · rcases lt_or_gt_of_ne hbc with h2 | h2
        · rcases lt_or_gt_of_ne hcd with h3 | h3
          · exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1.trans (h2.trans h3), h2.trans h3, h3, h0⟩
          · exact ⟨a, b, d, c, hab, had, hac, hbd, hbc, hcd.symm, h1.trans h2, h2, h3, s34 _ _ _ _ h0⟩
        · rcases lt_or_gt_of_ne hbd with h3 | h3
          · exact ⟨a, c, b, d, hac, hab, had, hbc.symm, hcd, hbd, h1.trans h3, h2.trans h3, h3, s23 _ _ _ _ h0⟩
          · exact ⟨a, c, d, b, hac, had, hab, hcd, hbc.symm, hbd.symm, h1, h2, h3, s34 _ _ _ _ (s23 _ _ _ _ h0)⟩
      · rcases lt_or_gt_of_ne hac with h2 | h2
        · rcases lt_or_gt_of_ne hcd with h3 | h3
          · exact ⟨b, a, c, d, hab.symm, hbc, hbd, hac, had, hcd, h1.trans (h2.trans h3), h2.trans h3, h3, s12 _ _ _ _ h0⟩
          · exact ⟨b, a, d, c, hab.symm, hbd, hbc, had, hac, hcd.symm, h1.trans h2, h2, h3, s34 _ _ _ _ (s12 _ _ _ _ h0)⟩
        · rcases lt_or_gt_of_ne had with h3 | h3
          · exact ⟨b, c, a, d, hbc, hab.symm, hbd, hac.symm, hcd, had, h1.trans h3, h2.trans h3, h3, s23 _ _ _ _ (s12 _ _ _ _ h0)⟩
          · exact ⟨b, c, d, a, hbc, hbd, hab.symm, hcd, hac.symm, had.symm, h1, h2, h3, s34 _ _ _ _ (s23 _ _ _ _ (s12 _ _ _ _ h0))⟩
    rcases pass1 with ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hps', hqs', hrs', h1⟩
    have pass2 : ∃ a1 b1 c1 : Fin 5, a1 < b1 ∧ b1 < c1 ∧ c1 < s ∧
        (chiOfKey5 k b1 c1 s = -chiOfKey5 k a1 c1 s ∧ chiOfKey5 k b1 c1 s = chiOfKey5 k a1 b1 s ∧
         chiOfKey5 k b1 c1 s = -chiOfKey5 k a1 b1 c1) := by
      rcases lt_or_gt_of_ne hpq with h2 | h2
      · rcases lt_or_gt_of_ne hqr with h3 | h3
        · exact ⟨p, q, r, h2, h3, hrs', h1⟩
        · rcases lt_or_gt_of_ne hpr with h4 | h4
          · exact ⟨p, r, q, h4, h3, hqs', s23 _ _ _ _ h1⟩
          · exact ⟨r, p, q, h4, h2, hqs', s12 _ _ _ _ (s23 _ _ _ _ h1)⟩
      · rcases lt_or_gt_of_ne hpr with h3 | h3
        · exact ⟨q, p, r, h2, h3, hrs', s12 _ _ _ _ h1⟩
        · rcases lt_or_gt_of_ne hqr with h4 | h4
          · exact ⟨q, r, p, h4, h3, hps', s23 _ _ _ _ (s12 _ _ _ _ h1)⟩
          · exact ⟨r, q, p, h4, h2, hps', s12 _ _ _ _ (s23 _ _ _ _ (s12 _ _ _ _ h1))⟩
    rcases pass2 with ⟨a1, b1, c1, ha1, hb1, hc1, hfin⟩
    unfold validP4_5 at hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at hk
    rcases hk with ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩
    rcases hfin with ⟨e1, e2, e3⟩
    rcases ordered4_fin5 a1 b1 c1 s ha1 hb1 hc1 with h | h | h | h | h <;> cases h
    · rcases k0 with (hc | hc) | hc <;> [exact hc e1; exact hc e2; exact hc e3]
    · rcases k1 with (hc | hc) | hc <;> [exact hc e1; exact hc e2; exact hc e3]
    · rcases k2 with (hc | hc) | hc <;> [exact hc e1; exact hc e2; exact hc e3]
    · rcases k3 with (hc | hc) | hc <;> [exact hc e1; exact hc e2; exact hc e3]
    · rcases k4 with (hc | hc) | hc <;> [exact hc e1; exact hc e2; exact hc e3]
  have hgp3_all : ∀ k : Key5, validGP3_5 k = true →
      ∀ a b c d e : Fin 5,
        a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
        ¬ (chiOfKey5 k a b c * chiOfKey5 k a d e = -(chiOfKey5 k a b d * chiOfKey5 k a c e) ∧
           chiOfKey5 k a b c * chiOfKey5 k a d e = chiOfKey5 k a b e * chiOfKey5 k a c d) := by
    intro k hk a b c d e hab hac had hae hbc hbd hbe hcd hce hde hbad
    have halt := chiOfKey5_isAltSign k
    have s12 : ∀ p q r s : Fin 5,
        (chiOfKey5 k a p q * chiOfKey5 k a r s = -(chiOfKey5 k a p r * chiOfKey5 k a q s) ∧
         chiOfKey5 k a p q * chiOfKey5 k a r s = chiOfKey5 k a p s * chiOfKey5 k a q r) →
        (chiOfKey5 k a q p * chiOfKey5 k a r s = -(chiOfKey5 k a q r * chiOfKey5 k a p s) ∧
         chiOfKey5 k a q p * chiOfKey5 k a r s = chiOfKey5 k a q s * chiOfKey5 k a p r) := by
      intro p q r s ⟨e1, e2⟩; have sw := halt.2.2 a p q; rw [sw]; constructor <;> linarith
    have s23 : ∀ p q r s : Fin 5,
        (chiOfKey5 k a p q * chiOfKey5 k a r s = -(chiOfKey5 k a p r * chiOfKey5 k a q s) ∧
         chiOfKey5 k a p q * chiOfKey5 k a r s = chiOfKey5 k a p s * chiOfKey5 k a q r) →
        (chiOfKey5 k a p r * chiOfKey5 k a q s = -(chiOfKey5 k a p q * chiOfKey5 k a r s) ∧
         chiOfKey5 k a p r * chiOfKey5 k a q s = chiOfKey5 k a p s * chiOfKey5 k a r q) := by
      intro p q r s ⟨e1, e2⟩; have sw := halt.2.2 a q r; rw [sw]; constructor <;> linarith
    have s34 : ∀ p q r s : Fin 5,
        (chiOfKey5 k a p q * chiOfKey5 k a r s = -(chiOfKey5 k a p r * chiOfKey5 k a q s) ∧
         chiOfKey5 k a p q * chiOfKey5 k a r s = chiOfKey5 k a p s * chiOfKey5 k a q r) →
        (chiOfKey5 k a p q * chiOfKey5 k a s r = -(chiOfKey5 k a p s * chiOfKey5 k a q r) ∧
         chiOfKey5 k a p q * chiOfKey5 k a s r = chiOfKey5 k a p r * chiOfKey5 k a q s) := by
      intro p q r s ⟨e1, e2⟩; have sw := halt.2.2 a r s; rw [sw]; constructor <;> linarith
    have pass1 : ∃ p q r s : Fin 5, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        a ≠ p ∧ a ≠ q ∧ a ≠ r ∧ a ≠ s ∧ p < s ∧ q < s ∧ r < s ∧
        (chiOfKey5 k a p q * chiOfKey5 k a r s = -(chiOfKey5 k a p r * chiOfKey5 k a q s) ∧
         chiOfKey5 k a p q * chiOfKey5 k a r s = chiOfKey5 k a p s * chiOfKey5 k a q r) := by
      rcases lt_or_gt_of_ne hbc with h1 | h1
      · rcases lt_or_gt_of_ne hcd with h2 | h2
        · rcases lt_or_gt_of_ne hde with h3 | h3
          · exact ⟨b, c, d, e, hbc, hbd, hbe, hcd, hce, hde, hab, hac, had, hae, h1.trans (h2.trans h3), h2.trans h3, h3, hbad⟩
          · exact ⟨b, c, e, d, hbc, hbe, hbd, hce, hcd, hde.symm, hab, hac, hae, had, h1.trans h2, h2, h3, s34 _ _ _ _ hbad⟩
        · rcases lt_or_gt_of_ne hce with h3 | h3
          · exact ⟨b, d, c, e, hbd, hbc, hbe, hcd.symm, hde, hce, hab, had, hac, hae, h1.trans h3, h2.trans h3, h3, s23 _ _ _ _ hbad⟩
          · exact ⟨b, d, e, c, hbd, hbe, hbc, hde, hcd.symm, hce.symm, hab, had, hae, hac, h1, h2, h3, s34 _ _ _ _ (s23 _ _ _ _ hbad)⟩
      · rcases lt_or_gt_of_ne hbd with h2 | h2
        · rcases lt_or_gt_of_ne hde with h3 | h3
          · exact ⟨c, b, d, e, hbc.symm, hcd, hce, hbd, hbe, hde, hac, hab, had, hae, h1.trans (h2.trans h3), h2.trans h3, h3, s12 _ _ _ _ hbad⟩
          · exact ⟨c, b, e, d, hbc.symm, hce, hcd, hbe, hbd, hde.symm, hac, hab, hae, had, h1.trans h2, h2, h3, s34 _ _ _ _ (s12 _ _ _ _ hbad)⟩
        · rcases lt_or_gt_of_ne hbe with h3 | h3
          · exact ⟨c, d, b, e, hcd, hbc.symm, hce, hbd.symm, hde, hbe, hac, had, hab, hae, h1.trans h3, h2.trans h3, h3, s23 _ _ _ _ (s12 _ _ _ _ hbad)⟩
          · exact ⟨c, d, e, b, hcd, hce, hbc.symm, hde, hbd.symm, hbe.symm, hac, had, hae, hab, h1, h2, h3, s34 _ _ _ _ (s23 _ _ _ _ (s12 _ _ _ _ hbad))⟩
    rcases pass1 with ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hap, haq, har, has, hps', hqs', hrs', h1⟩
    have pass2 : ∃ b1 c1 d1 : Fin 5, b1 < c1 ∧ c1 < d1 ∧ d1 < s ∧ a ≠ b1 ∧ a ≠ c1 ∧ a ≠ d1 ∧
        (chiOfKey5 k a b1 c1 * chiOfKey5 k a d1 s = -(chiOfKey5 k a b1 d1 * chiOfKey5 k a c1 s) ∧
         chiOfKey5 k a b1 c1 * chiOfKey5 k a d1 s = chiOfKey5 k a b1 s * chiOfKey5 k a c1 d1) := by
      rcases lt_or_gt_of_ne hpq with h2 | h2
      · rcases lt_or_gt_of_ne hqr with h3 | h3
        · exact ⟨p, q, r, h2, h3, hrs', hap, haq, har, h1⟩
        · rcases lt_or_gt_of_ne hpr with h4 | h4
          · exact ⟨p, r, q, h4, h3, hqs', hap, har, haq, s23 _ _ _ _ h1⟩
          · exact ⟨r, p, q, h4, h2, hqs', har, hap, haq, s12 _ _ _ _ (s23 _ _ _ _ h1)⟩
      · rcases lt_or_gt_of_ne hpr with h3 | h3
        · exact ⟨q, p, r, h2, h3, hrs', haq, hap, har, s12 _ _ _ _ h1⟩
        · rcases lt_or_gt_of_ne hqr with h4 | h4
          · exact ⟨q, r, p, h4, h3, hps', haq, har, hap, s23 _ _ _ _ (s12 _ _ _ _ h1)⟩
          · exact ⟨r, q, p, h4, h2, hps', har, haq, hap, s12 _ _ _ _ (s23 _ _ _ _ (s12 _ _ _ _ h1))⟩
    rcases pass2 with ⟨b1, c1, d1, hb1, hc1, hd1, hab1, hac1, had1, hfin⟩
    unfold validGP3_5 at hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at hk
    rcases hk with ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩
    rcases hfin with ⟨e1, e2⟩
    rcases ordered5_fin5 a b1 c1 d1 s hb1 hc1 hd1 hab1 hac1 had1 has with h | h | h | h | h <;> cases h
    · rcases k0 with hc | hc <;> [exact hc e1; exact hc e2]
    · rcases k1 with hc | hc <;> [exact hc e1; exact hc e2]
    · rcases k2 with hc | hc <;> [exact hc e1; exact hc e2]
    · rcases k3 with hc | hc <;> [exact hc e1; exact hc e2]
    · rcases k4 with hc | hc <;> [exact hc e1; exact hc e2]
  unfold valid5 at hm ⊢; simp only [Bool.and_eq_true] at hm ⊢
  have hchi_symm : ∀ a b c : Fin 5,
      chiOfKey5 (applySymmKey5 m π refl) a b c =
      (if refl then -1 else 1) * chiOfKey5 m (π.symm a) (π.symm b) (π.symm c) := by
    intro a b c; unfold applySymmKey5; cases refl <;> simp [chiOfKey5_relabel, chiOfKey5_neg]
  constructor
  · unfold validP4_5
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    have hstep : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (chiOfKey5 (applySymmKey5 m π refl) b c d ≠ -chiOfKey5 (applySymmKey5 m π refl) a c d ∨
         chiOfKey5 (applySymmKey5 m π refl) b c d ≠ chiOfKey5 (applySymmKey5 m π refl) a b d) ∨
        chiOfKey5 (applySymmKey5 m π refl) b c d ≠ -chiOfKey5 (applySymmKey5 m π refl) a b c := by
      intro a b c d hab hac had hbc hbd hcd
      by_contra h; push Not at h; simp only [hchi_symm] at h
      have hbad := hp4_all m hm.1 (π.symm a) (π.symm b) (π.symm c) (π.symm d)
        (fun h => hab (π.symm.injective h)) (fun h => hac (π.symm.injective h))
        (fun h => had (π.symm.injective h)) (fun h => hbc (π.symm.injective h))
        (fun h => hbd (π.symm.injective h)) (fun h => hcd (π.symm.injective h))
      cases refl <;> simp at h <;> exact hbad ⟨by omega, by omega, by omega⟩
    exact ⟨⟨⟨⟨hstep 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hstep 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      hstep 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      hstep 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      hstep 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · unfold validGP3_5
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    have hstep : ∀ a b c d e : Fin 5,
        a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
        chiOfKey5 (applySymmKey5 m π refl) a b c * chiOfKey5 (applySymmKey5 m π refl) a d e ≠
          -(chiOfKey5 (applySymmKey5 m π refl) a b d * chiOfKey5 (applySymmKey5 m π refl) a c e) ∨
        chiOfKey5 (applySymmKey5 m π refl) a b c * chiOfKey5 (applySymmKey5 m π refl) a d e ≠
          chiOfKey5 (applySymmKey5 m π refl) a b e * chiOfKey5 (applySymmKey5 m π refl) a c d := by
      intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
      by_contra h; push Not at h; simp only [hchi_symm] at h
      have hbad := hgp3_all m hm.2 (π.symm a) (π.symm b) (π.symm c) (π.symm d) (π.symm e)
        (fun h => hab (π.symm.injective h)) (fun h => hac (π.symm.injective h))
        (fun h => had (π.symm.injective h)) (fun h => hae (π.symm.injective h))
        (fun h => hbc (π.symm.injective h)) (fun h => hbd (π.symm.injective h))
        (fun h => hbe (π.symm.injective h)) (fun h => hcd (π.symm.injective h))
        (fun h => hce (π.symm.injective h)) (fun h => hde (π.symm.injective h))
      cases refl <;> simp at h <;> exact hbad ⟨by linarith, by linarith⟩
    exact ⟨⟨⟨⟨hstep 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hstep 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      hstep 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      hstep 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      hstep 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem restrict5to4_applySymm_lift (m : Key5) (π4 : Equiv.Perm (Fin 4)) (refl : Bool) :
    restrict5to4 (applySymmKey5 m (liftPerm45 π4) refl) =
      if refl then negKey4 (relabelKey4 π4 (restrict5to4 m))
      else relabelKey4 π4 (restrict5to4 m) := by
  have haux : ∀ (b0 b1 b3 b6 : Bool) (π : Equiv.Perm (Fin 4)) (r : Bool) (m0 : Key5),
      restrict5to4 m0 = ![b0, b1, b3, b6] →
      restrict5to4 (applySymmKey5 m0 (liftPerm45 π) r) =
        if r then negKey4 (relabelKey4 π ![b0, b1, b3, b6])
        else relabelKey4 π ![b0, b1, b3, b6] := by
    intro b0 b1 b3 b6 π r m0 hm0
    have hchi4 : ∀ i j l : Fin 4,
        chiOfKey5 m0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ =
        chiOfKey4 ![b0, b1, b3, b6] i j l := by
      intro i j l
      have h0 : key5Bit m0 0 = b0 := by have := congrFun hm0 0; simpa [restrict5to4] using this
      have h1 : key5Bit m0 1 = b1 := by have := congrFun hm0 1; simpa [restrict5to4] using this
      have h3 : key5Bit m0 3 = b3 := by have := congrFun hm0 2; simpa [restrict5to4] using this
      have h6 : key5Bit m0 6 = b6 := by have := congrFun hm0 3; simpa [restrict5to4] using this
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [chiOfKey5, chiOfKey4, triIdx5, h0, h1, h3, h6, boolToSign]
    have hbit_pack : ∀ f : Fin 10 → Bool,
        restrict5to4 (packKey5 f) = ![f 0, f 1, f 3, f 6] := by
      intro f
      funext idx; fin_cases idx
      · exact key5Bit_packKey5 f 0
      · exact key5Bit_packKey5 f 1
      · exact key5Bit_packKey5 f 3
      · exact key5Bit_packKey5 f 6
    have hneg_res : ∀ k : Key5, restrict5to4 (negKey5 k) = negKey4 (restrict5to4 k) := by
      have h32 : ∀ hi lo : Fin 32,
          restrict5to4 (negKey5 ⟨hi.val * 32 + lo.val, by omega⟩) =
          negKey4 (restrict5to4 ⟨hi.val * 32 + lo.val, by omega⟩) := by decide
      intro k
      have h := h32 ⟨k.val / 32, by omega⟩ ⟨k.val % 32, by omega⟩
      have heq : (⟨k.val / 32 * 32 + k.val % 32, by omega⟩ : Key5) = k := Fin.ext (by dsimp; omega)
      rwa [heq] at h
    have hlift : ∀ x : Fin 4, (liftPerm45 π).symm ⟨x.val, by omega⟩ = ⟨(π.symm x).val, by omega⟩ := by
      intro x; simp [liftPerm45]
    have hlift0 : (liftPerm45 π).symm 0 = ⟨(π.symm 0).val, by omega⟩ := hlift 0
    have hlift1 : (liftPerm45 π).symm 1 = ⟨(π.symm 1).val, by omega⟩ := hlift 1
    have hlift2 : (liftPerm45 π).symm 2 = ⟨(π.symm 2).val, by omega⟩ := hlift 2
    have hlift3 : (liftPerm45 π).symm 3 = ⟨(π.symm 3).val, by omega⟩ := hlift 3
    unfold applySymmKey5
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte, relabelKey5, hbit_pack]
      funext idx; fin_cases idx <;> simp [relabelKey4, fin4_mk5, hlift0, hlift1, hlift2, hlift3, hchi4]
    · simp only [↓reduceIte, hneg_res, relabelKey5, hbit_pack]
      funext idx; fin_cases idx <;> simp [negKey4, relabelKey4, fin4_mk5, hlift0, hlift1, hlift2, hlift3, hchi4]
  have hr : restrict5to4 m = ![restrict5to4 m 0, restrict5to4 m 1, restrict5to4 m 2, restrict5to4 m 3] := by
    funext i; fin_cases i <;> rfl
  rw [haux _ _ _ _ π4 refl m hr, ← hr]

theorem applySymmConfig5_isConfig {P : Fin 5 → Pt2} (hP : IsConfig P)
    (π : Equiv.Perm (Fin 5)) (refl : Bool) : IsConfig (applySymmConfig5 P π refl) := by
  unfold applySymmConfig5; cases refl
  · exact relabelConfig_isConfig π hP
  · exact reflectConfig_isConfig (relabelConfig_isConfig π hP)

theorem key5Of_applySymmConfig5 {P : Fin 5 → Pt2} (hP : IsConfig P)
    (π : Equiv.Perm (Fin 5)) (refl : Bool) :
    key5Of (applySymmConfig5 P π refl) = applySymmKey5 (key5Of P) π refl := by
  unfold applySymmConfig5 applySymmKey5; cases refl
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact key5Of_relabel hP π
  · simp only [↓reduceIte]; rw [key5Of_reflect (relabelConfig_isConfig π hP), key5Of_relabel hP π]

/-- Every valid `Key5` is in the `S₅ × ℤ₂`-orbit of one of the 3 integer seeds (`S5_hull5`,
`S5_hull4`, `P5_rep`), hence is realized by a planar configuration! -/
theorem valid5_in_seed_orbit {m : Key5} (hm : valid5 m = true) :
    ∃ (s : Fin 3) (π : Equiv.Perm (Fin 5)) (refl : Bool),
      applySymmKey5 (seedKey5 s) π refl = m := by
  have h1 : ∀ (k : Key4) (σ : Equiv.Perm (Fin 4)) (r : Bool),
      (if r then negKey4 (relabelKey4 σ.symm (if r then negKey4 (relabelKey4 σ k) else relabelKey4 σ k))
       else relabelKey4 σ.symm (if r then negKey4 (relabelKey4 σ k) else relabelKey4 σ k)) = k := by
    decide
  have hrec : ∀ k : Key5, k = extend4to5 (restrict5to4 k)
      ⟨(if key5Bit k 2 then 1 else 0) + (if key5Bit k 4 then 2 else 0) +
       (if key5Bit k 5 then 4 else 0) + (if key5Bit k 7 then 8 else 0) +
       (if key5Bit k 8 then 16 else 0) + (if key5Bit k 9 then 32 else 0), by split_ifs <;> omega⟩ := by
    have h32 : ∀ hi lo : Fin 32,
        let k : Key5 := ⟨hi.val * 32 + lo.val, by omega⟩
        k = extend4to5 (restrict5to4 k)
          ⟨(if key5Bit k 2 then 1 else 0) + (if key5Bit k 4 then 2 else 0) +
           (if key5Bit k 5 then 4 else 0) + (if key5Bit k 7 then 8 else 0) +
           (if key5Bit k 8 then 16 else 0) + (if key5Bit k 9 then 32 else 0), by split_ifs <;> omega⟩ := by
      decide
    intro k
    have h := h32 ⟨k.val / 32, by omega⟩ ⟨k.val % 32, by omega⟩
    have heq : (⟨k.val / 32 * 32 + k.val % 32, by omega⟩ : Key5) = k := Fin.ext (by dsimp; omega)
    dsimp only at h; rwa [heq] at h
  have hcomp : ∀ (k : Key5) (σ1 σ2 : Equiv.Perm (Fin 5)) (r1 r2 : Bool),
      applySymmKey5 (applySymmKey5 k σ1 r1) σ2 r2 =
      applySymmKey5 k (σ2 * σ1) (xor r1 r2) := by
    intro k σ1 σ2 r1 r2
    have hsymm : ∀ a : Fin 5, (σ2 * σ1).symm a = σ1.symm (σ2.symm a) := fun a => by
      rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
    apply chiOfKey5_injective; funext a b c
    unfold applySymmKey5
    cases r1 <;> cases r2 <;>
      simp [chiOfKey5_relabel, chiOfKey5_neg, hsymm]
  rcases validP4_4_reachable (restrict5to4 m) (valid5_restrict_validP4 m hm) with ⟨π4, refl4, hreach | hreach⟩
  · let m' := applySymmKey5 m (liftPerm45 π4.symm) refl4
    have hm'_val : valid5 m' = true := applySymmKey5_valid5 m _ _ hm
    have hm'_res : restrict5to4 m' = k_conv4 := by
      rw [restrict5to4_applySymm_lift, ← hreach, h1]
    let ext : Fin 64 := ⟨(if key5Bit m' 2 then 1 else 0) + (if key5Bit m' 4 then 2 else 0) +
      (if key5Bit m' 5 then 4 else 0) + (if key5Bit m' 7 then 8 else 0) +
      (if key5Bit m' 8 then 16 else 0) + (if key5Bit m' 9 then 32 else 0), by split_ifs <;> omega⟩
    have hm'_eq : m' = extend4to5 k_conv4 ext := by rw [← hm'_res]; exact hrec m'
    rw [hm'_eq] at hm'_val
    have hw := conv4ExtWit_ok ext hm'_val
    let w := conv4ExtWit ext
    refine ⟨w.1, liftPerm45 π4 * mkPerm5 w.2.1, xor w.2.2 refl4, ?_⟩
    rw [← hcomp, hw, ← hm'_eq]
    dsimp only [m']
    have hlift_symm : liftPerm45 π4.symm = (liftPerm45 π4).symm := rfl
    rw [hlift_symm]; exact applySymmKey5_inv m (liftPerm45 π4) refl4
  · let m' := applySymmKey5 m (liftPerm45 π4.symm) refl4
    have hm'_val : valid5 m' = true := applySymmKey5_valid5 m _ _ hm
    have hm'_res : restrict5to4 m' = k_tri4 := by
      rw [restrict5to4_applySymm_lift, ← hreach, h1]
    let ext : Fin 64 := ⟨(if key5Bit m' 2 then 1 else 0) + (if key5Bit m' 4 then 2 else 0) +
      (if key5Bit m' 5 then 4 else 0) + (if key5Bit m' 7 then 8 else 0) +
      (if key5Bit m' 8 then 16 else 0) + (if key5Bit m' 9 then 32 else 0), by split_ifs <;> omega⟩
    have hm'_eq : m' = extend4to5 k_tri4 ext := by rw [← hm'_res]; exact hrec m'
    rw [hm'_eq] at hm'_val
    have hw := tri4ExtWit_ok ext hm'_val
    let w := tri4ExtWit ext
    refine ⟨w.1, liftPerm45 π4 * mkPerm5 w.2.1, xor w.2.2 refl4, ?_⟩
    rw [← hcomp, hw, ← hm'_eq]
    dsimp only [m']
    have hlift_symm : liftPerm45 π4.symm = (liftPerm45 π4).symm := rfl
    rw [hlift_symm]; exact applySymmKey5_inv m (liftPerm45 π4) refl4

theorem exists_config_of_valid5 {m : Key5} (hm : valid5 m = true) :
    ∃ P : Fin 5 → Pt2, IsConfig P ∧ key5Of P = m := by
  rcases valid5_in_seed_orbit hm with ⟨s, π, refl, hsymm⟩
  have hsc : IsConfig (seedConfig5 s) := by
    fin_cases s
    · exact isConfig_S5_hull5
    · exact isConfig_S5_hull4
    · exact isConfig_P5_rep
  have hsk : key5Of (seedConfig5 s) = seedKey5 s := by
    fin_cases s
    · exact key5Of_S5_hull5
    · exact key5Of_S5_hull4
    · exact key5Of_P5_rep
  refine ⟨applySymmConfig5 (seedConfig5 s) π refl, applySymmConfig5_isConfig hsc π refl, ?_⟩
  rw [key5Of_applySymmConfig5 hsc π refl, hsk, hsymm]

/-! ### 4. Pure-Kernel Counts, `S₅`-Orbit of `E₀`, and Fibre Structure at `N = 5` -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem valid5_counts :
    (Finset.univ.filter (fun m : Key5 => valid5 m = true)).card = 264 ∧
    (Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ hullSizeKey5 m = 5)).card = 24 ∧
    (Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ hullSizeKey5 m = 4)).card = 120 ∧
    (Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ hullSizeKey5 m = 3)).card = 120 ∧
    ((Finset.univ.filter (fun m : Key5 => valid5 m = true)).image radKey5).card = 174 ∧
    ((Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ hullSizeKey5 m = 5)).image radKey5).card = 24 ∧
    ((Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ hullSizeKey5 m = 4)).image radKey5).card = 120 ∧
    ((Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ hullSizeKey5 m = 3)).image radKey5).card = 30 ∧
    (∀ m : Key5, valid5 m = true → hullSizeKey5 m = 3 ∨ hullSizeKey5 m = 4 ∨ hullSizeKey5 m = 5) := by
  decide

/-- Exact 4-chirotope fibre of `E₀ = equivClassOf P5_rep`, a relabelling that gives the reflected
radial signature, and a one-edge-flip pair in the fibre. -/
theorem E0_fibre_dec :
    (∀ m : Key5, valid5 m = true →
      (radKey5 m = radKey5 k5_P5_rep ↔
        m = E5_witKey 0 ∨ m = E5_witKey 1 ∨ m = E5_witKey 2 ∨ m = E5_witKey 3)) ∧
    (∀ i j : Fin 4, i ≠ j → E5_witKey i ≠ E5_witKey j) ∧
    (∀ idx : Fin 4, hullSizeKey5 (E5_witKey idx) = 3) ∧
    (∀ idx : Fin 4, restrict5to4 (E5_witKey idx) = k_conv4) ∧
    (∀ i j : Fin 5, i ≠ 4 → j ≠ 4 → i ≠ j →
      (∃ a : Fin 4, chiOfKey5 (E5_witKey a) 4 i j = 1) ∧
      (∃ b : Fin 4, chiOfKey5 (E5_witKey b) 4 i j = -1)) ∧
    radKey5 (negKey5 k5_P5_rep) =
      radKey5 (relabelKey5 (Equiv.swap 0 3 * Equiv.swap 1 2) k5_P5_rep) ∧
    (∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      if ((1 : Fin 5) = x ∨ 1 = y ∨ 1 = z) ∧ ((4 : Fin 5) = x ∨ 4 = y ∨ 4 = z) then
        chiOfKey5 (E5_witKey 1) x y z = -chiOfKey5 (E5_witKey 0) x y z
      else
        chiOfKey5 (E5_witKey 1) x y z = chiOfKey5 (E5_witKey 0) x y z) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h32 : ∀ hi lo : Fin 32,
      let m : Key5 := ⟨hi.val * 32 + lo.val, by omega⟩
      valid5 m = true →
      (radKey5 m = radKey5 k5_P5_rep ↔
        m = E5_witKey 0 ∨ m = E5_witKey 1 ∨ m = E5_witKey 2 ∨ m = E5_witKey 3) := by
    decide
  intro m hm
  have h := h32 ⟨m.val / 32, by omega⟩ ⟨m.val % 32, by omega⟩
  have heq : (⟨m.val / 32 * 32 + m.val % 32, by omega⟩ : Key5) = m := Fin.ext (by dsimp; omega)
  dsimp only at h; rw [heq] at h; exact h hm

/-- Cyclic rotations of the convex square `{0, 1, 2, 3}` (the 4 permutations preserving `k_conv4`)
fix the radial class `E₀`. -/
theorem E0_base_rot_stabilizer :
    ∀ π4 : Equiv.Perm (Fin 4),
      relabelKey4 π4 k_conv4 = k_conv4 →
      radKey5 (relabelKey5 (liftPerm45 π4) k5_P5_rep) = radKey5 k5_P5_rep := by
  decide

theorem conv4_S4_transitive :
    ∀ k : Key4, validP4_4 k = true → hullSizeKey4 k = 4 →
      ∃ π4 : Equiv.Perm (Fin 4), relabelKey4 π4 k_conv4 = k := by
  decide

theorem hullSize_relabel {N : ℕ} (π : Equiv.Perm (Fin N)) {P : Fin N → Pt2} (hP : IsConfig P) :
    hullSize (relabelConfig π P) = hullSize P := by
  unfold hullSize
  refine Finset.card_bij (fun i _ => π.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hhi : ¬ ∃ a b d : Fin N, a ≠ i ∧ b ≠ i ∧ d ≠ i ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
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
    have hhj : ¬ ∃ a b d : Fin N, a ≠ j ∧ b ≠ j ∧ d ≠ j ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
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

theorem hullSize_reflect {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P) :
    hullSize (reflectConfig P) = hullSize P := by
  unfold hullSize; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← not_iff_not, not_isHullVertex_iff (reflectConfig_isConfig hP) i, not_isHullVertex_iff hP i]
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩
    simp only [reflectConfig_chirotope hP] at h1 h2
    exact ⟨a, b, d, ha, hb, hd, hab, had, hbd, by omega, by omega⟩
  · rintro ⟨a, b, d, ha, hb, hd, hab, had, hbd, h1, h2⟩
    refine ⟨a, b, d, ha, hb, hd, hab, had, hbd, ?_, ?_⟩
    · simp only [reflectConfig_chirotope hP]; rw [h1]
    · simp only [reflectConfig_chirotope hP]; rw [h2]

theorem E0_wit_mem (idx : Fin 4) : E5_wit idx ∈ equivClassOf P5_rep := by
  refine ⟨isConfig_E5_wit idx, ?_⟩
  rw [sameRadialSystem_iff_radKey5 isConfig_P5_rep (isConfig_E5_wit idx),
    key5Of_P5_rep, key5Of_E5_wit]
  exact ((E0_fibre_dec.1 (E5_witKey idx) (by rw [← key5Of_E5_wit]; exact valid5_key5Of (isConfig_E5_wit idx))).mpr
    (by fin_cases idx <;> simp)).symm

theorem E0_hasOneEdgeFlip : HasOneEdgeFlip (equivClassOf P5_rep) := by
  refine ⟨E5_wit 0, E0_wit_mem 0, E5_wit 1, E0_wit_mem 1, 1, 4, by decide, ?_⟩
  rw [← chiOfKey5_key5Of (isConfig_E5_wit 0), ← chiOfKey5_key5Of (isConfig_E5_wit 1),
    key5Of_E5_wit 0, key5Of_E5_wit 1]
  exact E0_fibre_dec.2.2.2.2.2.2

theorem E0_chirotopes_ncard : (classChirotopes (equivClassOf P5_rep)).ncard = 4 := by
  have hset : classChirotopes (equivClassOf P5_rep) =
      Set.range (fun idx : Fin 4 => chiOfKey5 (E5_witKey idx)) := by
    ext χ; constructor
    · rintro ⟨P, ⟨hP, hrad⟩, rfl⟩
      have hr := ((sameRadialSystem_iff_radKey5 isConfig_P5_rep hP).mp hrad).symm
      rw [key5Of_P5_rep] at hr
      rcases (E0_fibre_dec.1 (key5Of P) (valid5_key5Of hP)).mp hr with h | h | h | h
      · exact ⟨0, by dsimp only; rw [← h, chiOfKey5_key5Of hP]⟩
      · exact ⟨1, by dsimp only; rw [← h, chiOfKey5_key5Of hP]⟩
      · exact ⟨2, by dsimp only; rw [← h, chiOfKey5_key5Of hP]⟩
      · exact ⟨3, by dsimp only; rw [← h, chiOfKey5_key5Of hP]⟩
    · rintro ⟨idx, rfl⟩
      exact ⟨E5_wit idx, E0_wit_mem idx, by rw [← chiOfKey5_key5Of (isConfig_E5_wit idx), key5Of_E5_wit]⟩
  rw [hset, Set.ncard_range_of_injective]
  · simp
  · intro i j h
    by_contra hne
    exact E0_fibre_dec.2.1 i j hne (chiOfKey5_injective h)

/-! ### 5. Exact Linear Algebra for `E₀` (`rank = 13`, `dim = 17`, `Λ(E₀) = W_{E₀}`) -/

/-- Exact RHS of the 14 linear equations `eqMatrix5 m χ_B *ᵥ θ = eqRhs5 m χ_B`. -/
noncomputable def eqRhs5 (m : Fin 5) (χ_B : Fin 5 → Fin 5 → Fin 5 → ℤ) : Fin 14 → ℝ :=
  let base : Fin 4 → Fin 5 := fun r => if r.val < m.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
  fun r =>
    if r.val < 10 then Real.pi
    else
      let idx : Fin 4 := ⟨r.val - 10, by omega⟩
      let a := base idx
      let o0 := base (if 0 < idx.val then (0 : Fin 4) else 1)
      let o1 := base (if 1 < idx.val then (1 : Fin 4) else 2)
      let o2 := base (if 2 < idx.val then (2 : Fin 4) else 3)
      sRhs (χ_B a o0 o1) (χ_B a o1 o2) (χ_B a o2 o0)

theorem eqMatrix5_mulVec_iff (m : Fin 5) (χ_B : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (hχB : ∀ i j k : Fin 5, i ≠ m → j ≠ m → k ≠ m →
      (i ≠ j → i ≠ k → j ≠ k → χ_B i j k = 1 ∨ χ_B i j k = -1) ∧
      χ_B j i k = -χ_B i j k ∧ χ_B i k j = -χ_B i j k)
    (θ : AngleVec 5) :
    (eqMatrix5 m χ_B).mulVec θ = eqRhs5 m χ_B ↔ θ ∈ W_class5 m χ_B := by
  let base : Fin 4 → Fin 5 := fun r => if r.val < m.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
  have hbase_ne : ∀ r : Fin 4, base r ≠ m := by
    intro r; dsimp only [base]; split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hbase_inj : Function.Injective base := by
    intro r1 r2 h; dsimp only [base] at h
    split_ifs at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega
  have hbase_surj : ∀ x : Fin 5, x ≠ m → ∃ r : Fin 4, base r = x := by
    intro x hxm
    by_cases hx : x.val < m.val
    · refine ⟨⟨x.val, by omega⟩, ?_⟩; dsimp only [base]; simp [hx]
    · have hgt : m.val < x.val := by
        have hne : x.val ≠ m.val := fun h => hxm (Fin.ext h); omega
      refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
      dsimp only [base]
      have hn : ¬ (x.val - 1 < m.val) := by omega
      simp [hn]; apply Fin.ext; dsimp only; omega
  have hrow_T : ∀ r : Fin 10,
      ((eqMatrix5 m χ_B).mulVec θ) ⟨r.val, by omega⟩ =
        let (i, j, k) := (![(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4),
          (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)] : Fin 10 → Fin 5 × Fin 5 × Fin 5) r
        slotVal θ i j k + slotVal θ j i k + slotVal θ k i j := by
    intro r
    have hr1 : r.val < 10 := r.isLt
    unfold Matrix.mulVec dotProduct eqMatrix5
    simp only [Matrix.of_apply, hr1, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
    fin_cases r <;>
      (dsimp only; rw [sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide),
          sum_slotBasis_mul θ (by decide) (by decide) (by decide)])
  have hrow_S : ∀ idx : Fin 4,
      let a := base idx
      let o0 := base (if 0 < idx.val then (0 : Fin 4) else 1)
      let o1 := base (if 1 < idx.val then (1 : Fin 4) else 2)
      let o2 := base (if 2 < idx.val then (2 : Fin 4) else 3)
      ((eqMatrix5 m χ_B).mulVec θ) ⟨idx.val + 10, by omega⟩ =
        (χ_B a o0 o1 : ℝ) * slotVal θ a o0 o1 +
        (χ_B a o1 o2 : ℝ) * slotVal θ a o1 o2 +
        (χ_B a o2 o0 : ℝ) * slotVal θ a o2 o0 := by
    intro idx; unfold Matrix.mulVec dotProduct eqMatrix5
    have hlt10 : ¬ (idx.val + 10 < 10) := by omega
    have hne : (base idx ≠ base (if 0 < idx.val then 0 else 1)) ∧
        (base idx ≠ base (if 1 < idx.val then 1 else 2)) ∧
        (base idx ≠ base (if 2 < idx.val then 2 else 3)) ∧
        (base (if 0 < idx.val then 0 else 1) ≠ base (if 1 < idx.val then 1 else 2)) ∧
        (base (if 0 < idx.val then 0 else 1) ≠ base (if 2 < idx.val then 2 else 3)) ∧
        (base (if 1 < idx.val then 1 else 2) ≠ base (if 2 < idx.val then 2 else 3)) := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      all_goals (have := hbase_inj h; fin_cases idx <;> simp at this)
    simp only [Matrix.of_apply, hlt10, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (χ_B (base idx) (base (if 0 < idx.val then 0 else 1)) (base (if 1 < idx.val then 1 else 2)) : ℝ) *
        (∑ s, slotBasis (base idx) (base (if 0 < idx.val then 0 else 1)) (base (if 1 < idx.val then 1 else 2)) s * θ s) +
      (χ_B (base idx) (base (if 1 < idx.val then 1 else 2)) (base (if 2 < idx.val then 2 else 3)) : ℝ) *
        (∑ s, slotBasis (base idx) (base (if 1 < idx.val then 1 else 2)) (base (if 2 < idx.val then 2 else 3)) s * θ s) +
      (χ_B (base idx) (base (if 2 < idx.val then 2 else 3)) (base (if 0 < idx.val then 0 else 1)) : ℝ) *
        (∑ s, slotBasis (base idx) (base (if 2 < idx.val then 2 else 3)) (base (if 0 < idx.val then 0 else 1)) s * θ s) = _
    rw [sum_slotBasis_mul θ hne.1 hne.2.1 hne.2.2.2.1,
        sum_slotBasis_mul θ hne.2.1 hne.2.2.1 hne.2.2.2.2.2,
        sum_slotBasis_mul θ hne.2.2.1 hne.1 hne.2.2.2.2.1.symm]
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · -- SatisfiesT from rows 0..9
      intro i j k hij hik hjk
      have hord : ∀ a b c : Fin 5, a < b → b < c →
          slotVal θ a b c + slotVal θ b a c + slotVal θ c a b = Real.pi := by
        intro a b c hab hbc
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          first | (exfalso; revert hab hbc; decide)
                | simpa [eqRhs5] using (hrow_T 0).symm.trans (congrFun heq ⟨0, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 1).symm.trans (congrFun heq ⟨1, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 2).symm.trans (congrFun heq ⟨2, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 3).symm.trans (congrFun heq ⟨3, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 4).symm.trans (congrFun heq ⟨4, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 5).symm.trans (congrFun heq ⟨5, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 6).symm.trans (congrFun heq ⟨6, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 7).symm.trans (congrFun heq ⟨7, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 8).symm.trans (congrFun heq ⟨8, by omega⟩)
                | simpa [eqRhs5] using (hrow_T 9).symm.trans (congrFun heq ⟨9, by omega⟩)
      -- Sort {i, j, k} using slotVal_symm
      have hsw12 : ∀ a b c : Fin 5,
          slotVal θ b a c + slotVal θ a b c + slotVal θ c b a =
            slotVal θ a b c + slotVal θ b a c + slotVal θ c a b := by
        intro a b c; rw [slotVal_symm θ c b a]; ring
      have hsw23 : ∀ a b c : Fin 5,
          slotVal θ a c b + slotVal θ c a b + slotVal θ b a c =
            slotVal θ a b c + slotVal θ b a c + slotVal θ c a b := by
        intro a b c; rw [slotVal_symm θ a c b]; ring
      rcases lt_or_gt_of_ne hij with h1 | h1
      · rcases lt_or_gt_of_ne hjk with h2 | h2
        · exact hord i j k h1 h2
        · rcases lt_or_gt_of_ne hik with h3 | h3
          · rw [← hsw23 i j k]; exact hord i k j h3 h2
          · rw [← hsw23 i j k, ← hsw12 i k j]; exact hord k i j h3 h1
      · rcases lt_or_gt_of_ne hik with h2 | h2
        · rw [← hsw12 i j k]; exact hord j i k h1 h2
        · rcases lt_or_gt_of_ne hjk with h3 | h3
          · rw [← hsw12 i j k, ← hsw23 j i k]; exact hord j k i h3 h2
          · rw [← hsw12 i j k, ← hsw23 j i k, ← hsw12 j k i]; exact hord k j i h3 h1
    · -- All 4 base (S_{χ_B}) equations (all 6 permutations of {j,k,l} from the canonical one!)
      intro a j k l ham hjm hkm hlm haj hak hal hjk hjl hkl
      rcases hbase_surj a ham with ⟨idx, rfl⟩
      rcases hbase_surj j hjm with ⟨rj, rfl⟩
      rcases hbase_surj k hkm with ⟨rk, rfl⟩
      rcases hbase_surj l hlm with ⟨rl, rfl⟩
      have hij' : idx ≠ rj := fun h => haj (congrArg base h)
      have hik' : idx ≠ rk := fun h => hak (congrArg base h)
      have hil' : idx ≠ rl := fun h => hal (congrArg base h)
      have hjk' : rj ≠ rk := fun h => hjk (congrArg base h)
      have hjl' : rj ≠ rl := fun h => hjl (congrArg base h)
      have hkl' : rk ≠ rl := fun h => hkl (congrArg base h)
      have hcanon : (χ_B (base idx) (base (if 0 < idx.val then 0 else 1)) (base (if 1 < idx.val then 1 else 2)) : ℝ) *
            slotVal θ (base idx) (base (if 0 < idx.val then 0 else 1)) (base (if 1 < idx.val then 1 else 2)) +
          (χ_B (base idx) (base (if 1 < idx.val then 1 else 2)) (base (if 2 < idx.val then 2 else 3)) : ℝ) *
            slotVal θ (base idx) (base (if 1 < idx.val then 1 else 2)) (base (if 2 < idx.val then 2 else 3)) +
          (χ_B (base idx) (base (if 2 < idx.val then 2 else 3)) (base (if 0 < idx.val then 0 else 1)) : ℝ) *
            slotVal θ (base idx) (base (if 2 < idx.val then 2 else 3)) (base (if 0 < idx.val then 0 else 1)) =
          sRhs (χ_B (base idx) (base (if 0 < idx.val then 0 else 1)) (base (if 1 < idx.val then 1 else 2)))
               (χ_B (base idx) (base (if 1 < idx.val then 1 else 2)) (base (if 2 < idx.val then 2 else 3)))
               (χ_B (base idx) (base (if 2 < idx.val then 2 else 3)) (base (if 0 < idx.val then 0 else 1))) := by
        have h := (hrow_S idx).symm.trans (congrFun heq ⟨idx.val + 10, by omega⟩)
        have hlt10 : ¬ (idx.val + 10 < 10) := by omega
        have hsub10 : (⟨idx.val + 10 - 10, by omega⟩ : Fin 4) = idx := Fin.ext (by dsimp only; omega)
        simpa [eqRhs5, hlt10, hsub10] using h
      -- Cyclic shift and swap preserve the (S) equation!
      have hsRhs_cyc : ∀ s1 s2 s3 : ℤ, sRhs s2 s3 s1 = sRhs s1 s2 s3 := by
        intro s1 s2 s3; unfold sRhs
        by_cases h1 : s1 = 1 ∧ s2 = 1 ∧ s3 = 1
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
        · by_cases h2 : s1 = -1 ∧ s2 = -1 ∧ s3 = -1
          · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
          · have h1' : ¬ (s2 = 1 ∧ s3 = 1 ∧ s1 = 1) := fun ⟨a, b, c⟩ => h1 ⟨c, a, b⟩
            have h2' : ¬ (s2 = -1 ∧ s3 = -1 ∧ s1 = -1) := fun ⟨a, b, c⟩ => h2 ⟨c, a, b⟩
            simp [h1, h2, h1', h2']
      have hsRhs_rev : ∀ s1 s2 s3 : ℤ, sRhs s3 s2 s1 = sRhs s1 s2 s3 := by
        intro s1 s2 s3; unfold sRhs
        by_cases h1 : s1 = 1 ∧ s2 = 1 ∧ s3 = 1
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
        · by_cases h2 : s1 = -1 ∧ s2 = -1 ∧ s3 = -1
          · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
          · have h1' : ¬ (s3 = 1 ∧ s2 = 1 ∧ s1 = 1) := fun ⟨a, b, c⟩ => h1 ⟨c, b, a⟩
            have h2' : ¬ (s3 = -1 ∧ s2 = -1 ∧ s1 = -1) := fun ⟨a, b, c⟩ => h2 ⟨c, b, a⟩
            simp [h1, h2, h1', h2']
      have hsRhs_neg : ∀ s1 s2 s3 : ℤ, sRhs (-s1) (-s2) (-s3) = -sRhs s1 s2 s3 := by
        intro s1 s2 s3; unfold sRhs
        by_cases h1 : s1 = 1 ∧ s2 = 1 ∧ s3 = 1
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
        · by_cases h2 : s1 = -1 ∧ s2 = -1 ∧ s3 = -1
          · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
          · have h1' : ¬ (-s1 = 1 ∧ -s2 = 1 ∧ -s3 = 1) := fun ⟨a, b, c⟩ => h2 ⟨by omega, by omega, by omega⟩
            have h2' : ¬ (-s1 = -1 ∧ -s2 = -1 ∧ -s3 = -1) := fun ⟨a, b, c⟩ => h1 ⟨by omega, by omega, by omega⟩
            simp [h1, h2, h1', h2']
      have hcyc : ∀ x y z : Fin 4,
          (χ_B (base idx) (base x) (base y) : ℝ) * slotVal θ (base idx) (base x) (base y) +
          (χ_B (base idx) (base y) (base z) : ℝ) * slotVal θ (base idx) (base y) (base z) +
          (χ_B (base idx) (base z) (base x) : ℝ) * slotVal θ (base idx) (base z) (base x) =
          sRhs (χ_B (base idx) (base x) (base y)) (χ_B (base idx) (base y) (base z)) (χ_B (base idx) (base z) (base x)) →
          (χ_B (base idx) (base y) (base z) : ℝ) * slotVal θ (base idx) (base y) (base z) +
          (χ_B (base idx) (base z) (base x) : ℝ) * slotVal θ (base idx) (base z) (base x) +
          (χ_B (base idx) (base x) (base y) : ℝ) * slotVal θ (base idx) (base x) (base y) =
          sRhs (χ_B (base idx) (base y) (base z)) (χ_B (base idx) (base z) (base x)) (χ_B (base idx) (base x) (base y)) := by
        intro x y z h; rw [hsRhs_cyc]; linarith
      have hrev : ∀ x y z : Fin 4,
          (χ_B (base idx) (base x) (base y) : ℝ) * slotVal θ (base idx) (base x) (base y) +
          (χ_B (base idx) (base y) (base z) : ℝ) * slotVal θ (base idx) (base y) (base z) +
          (χ_B (base idx) (base z) (base x) : ℝ) * slotVal θ (base idx) (base z) (base x) =
          sRhs (χ_B (base idx) (base x) (base y)) (χ_B (base idx) (base y) (base z)) (χ_B (base idx) (base z) (base x)) →
          (χ_B (base idx) (base x) (base z) : ℝ) * slotVal θ (base idx) (base x) (base z) +
          (χ_B (base idx) (base z) (base y) : ℝ) * slotVal θ (base idx) (base z) (base y) +
          (χ_B (base idx) (base y) (base x) : ℝ) * slotVal θ (base idx) (base y) (base x) =
          sRhs (χ_B (base idx) (base x) (base z)) (χ_B (base idx) (base z) (base y)) (χ_B (base idx) (base y) (base x)) := by
        intro x y z h
        have s1 := (hχB (base idx) (base z) (base x) (hbase_ne idx) (hbase_ne z) (hbase_ne x)).2.2
        have s2 := (hχB (base idx) (base y) (base z) (hbase_ne idx) (hbase_ne y) (hbase_ne z)).2.2
        have s3 := (hχB (base idx) (base x) (base y) (hbase_ne idx) (hbase_ne x) (hbase_ne y)).2.2
        rw [s1, s2, s3, hsRhs_neg, hsRhs_rev,
            slotVal_symm θ (base idx) (base x) (base z),
            slotVal_symm θ (base idx) (base z) (base y),
            slotVal_symm θ (base idx) (base y) (base x)]
        push_cast; linarith
      fin_cases idx <;> fin_cases rj <;> fin_cases rk <;> fin_cases rl <;>
        first | contradiction | exact hcanon | exact hcyc _ _ _ hcanon
              | exact hcyc _ _ _ (hcyc _ _ _ hcanon)
              | exact hrev _ _ _ hcanon
              | exact hcyc _ _ _ (hrev _ _ _ hcanon)
              | exact hcyc _ _ _ (hcyc _ _ _ (hrev _ _ _ hcanon))
  · rintro ⟨hT, hS⟩
    have hT_all : ∀ idx : Fin 10,
        let (i, j, k) := (![(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4),
          (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)] : Fin 10 → Fin 5 × Fin 5 × Fin 5) idx
        slotVal θ i j k + slotVal θ j i k + slotVal θ k i j = Real.pi := by
      intro idx; fin_cases idx <;> exact hT _ _ _ (by decide) (by decide) (by decide)
    have hne_all : ∀ idx : Fin 4,
        (base idx ≠ base (if 0 < idx.val then 0 else 1)) ∧
        (base idx ≠ base (if 1 < idx.val then 1 else 2)) ∧
        (base idx ≠ base (if 2 < idx.val then 2 else 3)) ∧
        (base (if 0 < idx.val then 0 else 1) ≠ base (if 1 < idx.val then 1 else 2)) ∧
        (base (if 0 < idx.val then 0 else 1) ≠ base (if 2 < idx.val then 2 else 3)) ∧
        (base (if 1 < idx.val then 1 else 2) ≠ base (if 2 < idx.val then 2 else 3)) := by
      intro idx
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      all_goals (have := hbase_inj h; fin_cases idx <;> simp at this)
    funext r
    by_cases hr : r.val < 10
    · have h := hrow_T ⟨r.val, hr⟩
      have heq : (⟨(⟨r.val, hr⟩ : Fin 10).val, by omega⟩ : Fin 14) = r := Fin.ext rfl
      rw [heq] at h; rw [h]; unfold eqRhs5; simp only [hr, ↓reduceIte]
      exact hT_all ⟨r.val, hr⟩
    · have h := hrow_S ⟨r.val - 10, by omega⟩
      have heq : (⟨(⟨r.val - 10, by omega⟩ : Fin 4).val + 10, by omega⟩ : Fin 14) = r :=
        Fin.ext (by dsimp; omega)
      rw [heq] at h; rw [h]; unfold eqRhs5; simp only [hr, ↓reduceIte]
      have hne := hne_all ⟨r.val - 10, by omega⟩
      exact hS _ _ _ _ (hbase_ne _) (hbase_ne _) (hbase_ne _) (hbase_ne _)
        hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2

/-- Integer entry of `eqMatrix5 4 (chiOfKey5 k5_P5_rep)`. -/
def eq5Int (r : Fin 14) (s : Slot 5) : ℤ :=
  let triples : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
    ![(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4),
      (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]
  let base : Fin 4 → Fin 5 := fun t => ⟨t.val, by omega⟩
  if hr : r.val < 10 then
    let (i, j, k) := triples ⟨r.val, hr⟩
    slotBasisInt i j k s + slotBasisInt j i k s + slotBasisInt k i j s
  else
    let idx : Fin 4 := ⟨r.val - 10, by omega⟩
    let a := base idx
    let o0 := base (if 0 < idx.val then (0 : Fin 4) else 1)
    let o1 := base (if 1 < idx.val then (1 : Fin 4) else 2)
    let o2 := base (if 2 < idx.val then (2 : Fin 4) else 3)
    chiOfKey5 k5_P5_rep a o0 o1 * slotBasisInt a o0 o1 s +
    chiOfKey5 k5_P5_rep a o1 o2 * slotBasisInt a o1 o2 s +
    chiOfKey5 k5_P5_rep a o2 o0 * slotBasisInt a o2 o0 s

def eq5ColSlots : Fin 13 → Slot 5 :=
  ![⟨0, 1, 2, by decide, by decide, by decide⟩,
    ⟨0, 1, 3, by decide, by decide, by decide⟩,
    ⟨0, 1, 4, by decide, by decide, by decide⟩,
    ⟨0, 2, 3, by decide, by decide, by decide⟩,
    ⟨0, 2, 4, by decide, by decide, by decide⟩,
    ⟨0, 3, 4, by decide, by decide, by decide⟩,
    ⟨1, 0, 2, by decide, by decide, by decide⟩,
    ⟨1, 2, 3, by decide, by decide, by decide⟩,
    ⟨1, 2, 4, by decide, by decide, by decide⟩,
    ⟨1, 3, 4, by decide, by decide, by decide⟩,
    ⟨2, 0, 1, by decide, by decide, by decide⟩,
    ⟨2, 3, 4, by decide, by decide, by decide⟩,
    ⟨3, 0, 1, by decide, by decide, by decide⟩]

def eq5B : Fin 13 → Fin 13 → ℤ :=
  ![![ 1, 0, 0,  0, 0, 0, -1, 0, 0, 0,  0,  1, -1],
    ![ 1, 0, 0,  1, 0, 0, -1, 0, 0, 0, -1,  1, -1],
    ![ 0, 0, 1,  0, 0, 0,  0, 0, 0, 0,  0,  0,  0],
    ![ 0, 0, 0,  1, 0, 0,  0, 0, 0, 0,  0,  0,  0],
    ![ 0, 0, 0,  0, 1, 0,  0, 0, 0, 0,  0,  0,  0],
    ![ 0, 0, 0,  0, 0, 1,  0, 0, 0, 0,  0,  0,  0],
    ![ 0, 0, 0,  0, 0, 0,  1, 0, 0, 0,  0, -1,  0],
    ![ 0, 0, 0,  0, 0, 0,  1, 0, 0, 0,  0,  0,  0],
    ![ 0, 0, 0,  0, 0, 0,  0, 1, 0, 0,  0,  0,  0],
    ![ 0, 0, 0,  0, 0, 0,  0, 0, 1, 0,  0,  0,  0],
    ![ 0, 0, 0,  0, 0, 0,  0, 0, 0, 0,  0,  0,  1],
    ![ 0, 0, 0,  0, 0, 0,  0, 0, 0, 1,  0,  0,  0],
    ![-1, 1, 0, -1, 0, 0,  1, 0, 0, 0,  1, -1,  1]]

theorem eq5_inv_int :
    ∀ i j : Fin 13,
      (∑ m : Fin 13, eq5Int ⟨i.val, by omega⟩ (eq5ColSlots m) * eq5B m j) =
      if i = j then 1 else 0 := by
  decide

def rot5Slots : Fin 17 → Slot 5 :=
  ![⟨0, 1, 2, by decide, by decide, by decide⟩,
    ⟨0, 1, 3, by decide, by decide, by decide⟩,
    ⟨0, 1, 4, by decide, by decide, by decide⟩,
    ⟨0, 2, 4, by decide, by decide, by decide⟩,
    ⟨0, 3, 4, by decide, by decide, by decide⟩,
    ⟨1, 0, 2, by decide, by decide, by decide⟩,
    ⟨1, 0, 3, by decide, by decide, by decide⟩,
    ⟨1, 0, 4, by decide, by decide, by decide⟩,
    ⟨1, 2, 4, by decide, by decide, by decide⟩,
    ⟨1, 3, 4, by decide, by decide, by decide⟩,
    ⟨2, 0, 3, by decide, by decide, by decide⟩,
    ⟨2, 0, 4, by decide, by decide, by decide⟩,
    ⟨2, 1, 4, by decide, by decide, by decide⟩,
    ⟨2, 3, 4, by decide, by decide, by decide⟩,
    ⟨3, 0, 4, by decide, by decide, by decide⟩,
    ⟨3, 1, 4, by decide, by decide, by decide⟩,
    ⟨3, 2, 4, by decide, by decide, by decide⟩]

def rot5ColsMeta : Fin 17 → Fin 4 × Fin 5 × Fin 5 :=
  ![(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
    (1, 0, 1), (1, 0, 4), (1, 1, 2), (1, 1, 3), (1, 2, 4),
    (2, 0, 2), (2, 0, 4), (2, 2, 3)]

def rot5B : Fin 17 → Fin 17 → ℤ :=
  ![![ 0, -1,  0,  0, 0,  0,  0,  1,  0, -1,  0,  0,  0,  0, 1, -1,  0],
    ![ 1, -1,  0,  0, 0,  0,  0,  0,  0,  0,  0,  1,  0, -1, 1,  0, -1],
    ![ 0,  0,  0,  0, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 2,  0,  0],
    ![ 0,  0,  1,  0, 1,  0,  0,  1,  0, -1,  0,  0,  0,  0, 1, -1,  0],
    ![ 0, -1,  0,  0, 0, -1,  0,  0,  1, -1,  0,  0,  0,  0, 1, -1,  0],
    ![ 0, -1,  0,  0, 0,  0, -1,  0,  0,  0,  0,  0,  0,  0, 1, -1,  0],
    ![ 0,  0,  0,  0, 0,  0,  0,  0,  0, -2,  0,  0,  0,  0, 0, -2,  0],
    ![ 1, -1,  0,  0, 0,  0,  0,  0,  0,  0, -1,  0,  0,  0, 1,  0, -1],
    ![ 0,  0,  0,  0, 0,  0,  0,  0,  1, -1,  0,  0,  1, -1, 0, -1, -1],
    ![ 0, -1,  0,  0, 0,  0,  0, -1,  0,  1,  0,  0,  0,  0, 1,  1,  0],
    ![ 0,  0, -1,  1, 0,  0,  0, -1,  0,  1,  0,  1,  0, -1, 0,  1, -1],
    ![ 0, -1,  0,  0, 0, -1,  0,  0, -1,  1,  0,  0,  0,  0, 1,  1,  0],
    ![ 0, -1,  0,  0, 0,  0, -1,  0,  0,  0,  0,  0,  0,  0, 1,  1,  0],
    ![ 0,  0,  0,  0, 0,  0,  0,  0, -1,  1,  0,  0, -1, -1, 0,  1, -1],
    ![ 1, -1,  0,  0, 0,  0,  0,  0,  0,  0,  0, -1,  0,  1, 1,  0,  1],
    ![ 0,  0,  0, -1, 1,  0,  0,  0,  0,  0,  0, -1,  0,  1, 1,  0,  1],
    ![ 1, -1,  0,  0, 0,  0,  0,  0,  0,  0, -1,  0,  0,  0, 1,  0,  1]]

theorem rot5_inv_int :
    ∀ i j : Fin 17,
      (∑ m : Fin 17, rot5B i m *
        edgeRotInt (chiOfKey5 (E5_witKey (rot5ColsMeta j).1))
          (rot5ColsMeta j).2.1 (rot5ColsMeta j).2.2 (rot5Slots m)) =
      if i = j then 2 else 0 := by
  decide

theorem E0_affineHull_and_rotSpan :
    let E0 := equivClassOf P5_rep
    let χ0 := chirotopeOf P5_rep
    (classAffineHull E0 : Set (AngleVec 5)) = W_class5 4 χ0 ∧
    Matrix.rank (eqMatrix5 4 χ0) = 13 ∧
    Module.finrank ℝ (classTransSpace E0) = 17 ∧
    classTransSpace E0 = Submodule.span ℝ
      { v | ∃ χ ∈ classChirotopes E0, ∃ a b : Fin 5, a ≠ b ∧ v = edgeRotVec χ a b } := by
  intro E0 χ0
  have hE0_eq : IsEquivClass E0 := ⟨P5_rep, isConfig_P5_rep, rfl⟩
  have hχ0_eq : χ0 = chiOfKey5 k5_P5_rep := by
    dsimp only [χ0]; rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]
  have hχ0_alt : ∀ i j k : Fin 5, i ≠ 4 → j ≠ 4 → k ≠ 4 →
      (i ≠ j → i ≠ k → j ≠ k → χ0 i j k = 1 ∨ χ0 i j k = -1) ∧
      χ0 j i k = -χ0 i j k ∧ χ0 i k j = -χ0 i j k := by
    have ha := chirotopeOf_isAltSign isConfig_P5_rep
    exact fun i j k _ _ _ => ⟨ha.1 i j k, ha.2.1 i j k, ha.2.2 i j k⟩
  have hrank_ge : 13 ≤ Matrix.rank (eqMatrix5 4 χ0) := by
    have hcinj : Function.Injective eq5ColSlots := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp [eq5ColSlots] at h ⊢
    apply matrix_rank_ge_of_right_inv_int (eqMatrix5 4 χ0)
      (fun i : Fin 13 => ⟨i.val, by omega⟩) eq5ColSlots hcinj eq5B 1 (by decide)
    intro i j
    have hint : ∀ (r : Fin 14) (s : Slot 5), eqMatrix5 4 χ0 r s = (eq5Int r s : ℝ) := by
      intro r s; unfold eqMatrix5 eq5Int; dsimp only [Matrix.of_apply]
      by_cases hr : r.val < 10
      · simp only [hr, ↓reduceDIte, slotBasis_eq_intCast]; push_cast; rfl
      · simp only [hr, ↓reduceDIte]
        have hlt4 : ∀ x : Fin 4, x.val < (4 : Fin 5).val := fun x => x.isLt
        have hlt4' : r.val - 10 < (4 : Fin 5).val := by
          have := r.isLt; show r.val - 10 < 4; omega
        simp only [hlt4, hlt4', ↓reduceIte, hχ0_eq, slotBasis_eq_intCast]
        push_cast; rfl
    simp_rw [hint]
    have hr := int_sum_eq_real (fun m => eq5Int ⟨i.val, by omega⟩ (eq5ColSlots m))
      (fun m => eq5B m j) (if i = j then 1 else 0) (eq5_inv_int i j)
    simpa using hr
  let rotSet : Set (AngleVec 5) :=
    { v | ∃ χ ∈ classChirotopes E0, ∃ a b : Fin 5, a ≠ b ∧ v = edgeRotVec χ a b }
  let V := Submodule.span ℝ rotSet
  have hV_le : V ≤ classTransSpace E0 := by
    rw [Submodule.span_le]
    rintro v ⟨χ, ⟨P, hP, rfl⟩, a, b, hab, rfl⟩
    exact ((prop2_edge_rotations (by decide) E0 hE0_eq P hP).1 a b hab).1
  let v17 : Fin 17 → AngleVec 5 := fun j =>
    edgeRotVec (chirotopeOf (E5_wit (rot5ColsMeta j).1)) (rot5ColsMeta j).2.1 (rot5ColsMeta j).2.2
  have hv17_mem : Set.range v17 ⊆ rotSet := by
    rintro _ ⟨j, rfl⟩
    refine ⟨chirotopeOf (E5_wit (rot5ColsMeta j).1), ⟨E5_wit _, E0_wit_mem _, rfl⟩,
      (rot5ColsMeta j).2.1, (rot5ColsMeta j).2.2, ?_, rfl⟩
    fin_cases j <;> decide
  have hV_ge : 17 ≤ Module.finrank ℝ V := by
    have h1 : 17 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v17)) := by
      apply finrank_span_ge_of_left_inv_int v17 rot5Slots rot5B 2 (by decide)
      intro i j
      have hchi : chirotopeOf (E5_wit (rot5ColsMeta j).1) = chiOfKey5 (E5_witKey (rot5ColsMeta j).1) := by
        rw [← chiOfKey5_key5Of (isConfig_E5_wit _), key5Of_E5_wit]
      simp_rw [v17, hchi, edgeRotVec_eq_intCast]
      have hr := int_sum_eq_real (fun m => rot5B i m)
        (fun m => edgeRotInt (chiOfKey5 (E5_witKey (rot5ColsMeta j).1))
          (rot5ColsMeta j).2.1 (rot5ColsMeta j).2.2 (rot5Slots m))
        (if i = j then 2 else 0) (rot5_inv_int i j)
      simpa using hr
    exact h1.trans (Submodule.finrank_mono (Submodule.span_mono hv17_mem))
  have heq_E : ∀ P ∈ E0, (eqMatrix5 4 χ0).mulVec (angleVec P) = eqRhs5 4 χ0 := by
    intro P hP
    rw [eqMatrix5_mulVec_iff 4 χ0 hχ0_alt]
    refine ⟨hP.1.satisfiesT, ?_⟩
    intro a j k l ha hj hk hl haj hak hal hjk hjl hkl
    have hagree : ∀ x y z : Fin 5, x ≠ 4 → y ≠ 4 → z ≠ 4 → chirotopeOf P x y z = χ0 x y z := by
      intro x y z hx hy hz
      have hrad := ((sameRadialSystem_iff_radKey5 isConfig_P5_rep hP.1).mp hP.2).symm
      rw [key5Of_P5_rep] at hrad
      have hmem := (E0_fibre_dec.1 (key5Of P) (valid5_key5Of hP.1)).mp hrad
      have hall : ∀ (idx : Fin 4) (x y z : Fin 5), x ≠ 4 → y ≠ 4 → z ≠ 4 →
          chiOfKey5 (E5_witKey idx) x y z = chiOfKey5 k5_P5_rep x y z := by decide
      rw [← chiOfKey5_key5Of hP.1, hχ0_eq]
      rcases hmem with h | h | h | h <;> rw [h]
      · exact hall 0 x y z hx hy hz
      · exact hall 1 x y z hx hy hz
      · exact hall 2 x y z hx hy hz
      · exact hall 3 x y z hx hy hz
    rw [← hagree a j k ha hj hk, ← hagree a k l ha hk hl, ← hagree a l j ha hl hj]
    exact hP.1.satisfiesS a j k l haj hak hal hjk hjl hkl
  have hP0 : P5_rep ∈ E0 := ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩
  have hmaster := affineHull_eq_of_rank_bounds hP0 (eqMatrix5 4 χ0) (eqRhs5 4 χ0)
    heq_E V hV_le hrank_ge hV_ge (by rw [card_slot_5])
  refine ⟨?_, hmaster.2.1, hmaster.2.2.1, hmaster.2.2.2.1⟩
  rw [hmaster.1]; ext θ; exact eqMatrix5_mulVec_iff 4 χ0 hχ0_alt θ

/-! ### 6. Exact Angles of `squarePyramid5` and `(π/3) ∉ Λ(E)` -/

theorem isSpatialWitness_squarePyramid5 : IsSpatialWitness squarePyramid5 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [squarePyramid5, fin5_mk5, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at hij ⊢
    all_goals first | rfl | (exfalso; norm_num at hij) | (exfalso; linarith)
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | (
        dsimp only [squarePyramid5]
        simp only [fin5_mk5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        intro h
        have hpos : (0 : ℝ) < (1 / Real.sqrt 2) ^ 2 := by positivity
        nlinarith [sq_nonneg (1 / Real.sqrt 2)])
  · rintro ⟨a, b, c, d, hne, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    have s0 : squarePyramid5 0 = (0, 0, 0) := rfl
    have s1 : squarePyramid5 1 = (1, 0, 0) := rfl
    have s2 : squarePyramid5 2 = (1, 1, 0) := rfl
    have s3 : squarePyramid5 3 = (0, 1, 0) := rfl
    have s4 : squarePyramid5 4 = (1 / 2, 1 / 2, 1 / Real.sqrt 2) := rfl
    rw [s0] at h0; rw [s1] at h1; rw [s2] at h2; rw [s3] at h3; rw [s4] at h4
    dsimp only at h0 h1 h2 h3 h4
    have hd0 : d = 0 := by linarith
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by
      have : c * (1 / Real.sqrt 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    rcases hne with h' | h' | h' <;> contradiction

theorem dist3_squarePyramid5 (i j : Fin 5) (hij : i ≠ j) :
    dist3 (squarePyramid5 i) (squarePyramid5 j) =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)
      then Real.sqrt 2 else 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hs2]
  fin_cases i <;> fin_cases j <;> first | contradiction | (
    unfold dist3 squarePyramid5
    simp only [fin5_mk5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
    first
    | (norm_num)
    | (have h : ((1 / 2 : ℝ) - _) ^ 2 + ((1 / 2 : ℝ) - _) ^ 2 + (1 / Real.sqrt 2 - 0) ^ 2 = 1 := by
         have : (1 / Real.sqrt 2 - 0) ^ 2 = 1 / 2 := by rw [sub_zero, hinv2]
         linarith
       rw [h, Real.sqrt_one])
    | (have h : (_ - (1 / 2 : ℝ)) ^ 2 + (_ - (1 / 2 : ℝ)) ^ 2 + (0 - 1 / Real.sqrt 2) ^ 2 = 1 := by
         have : (0 - 1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [zero_sub, neg_sq, hinv2]
         linarith
       rw [h, Real.sqrt_one]))

/-- Classification of each slot of `squarePyramid5` into `0 = π/2`, `1 = π/4`, `2 = π/3`. -/
def sqPyrSlotKind (s : Slot 5) : Fin 3 :=
  let isDiag (x y : Fin 5) : Bool :=
    (x == 0 && y == 2) || (x == 2 && y == 0) || (x == 1 && y == 3) || (x == 3 && y == 1)
  if isDiag s.p1 s.p2 then 0
  else if isDiag s.node s.p1 || isDiag s.node s.p2 then 1
  else 2

theorem angleVec3_squarePyramid5_kind (s : Slot 5) :
    angleVec3 squarePyramid5 s =
      match sqPyrSlotKind s with
      | 0 => Real.pi / 2
      | 1 => Real.pi / 4
      | 2 => Real.pi / 3 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hlo_eq : lawOfCosinesAngle 1 1 1 = Real.pi / 3 := by
    unfold lawOfCosinesAngle; norm_num
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hlo_90 : lawOfCosinesAngle 1 1 (Real.sqrt 2) = Real.pi / 2 := by
    unfold lawOfCosinesAngle
    have : (1 ^ 2 + 1 ^ 2 - Real.sqrt 2 ^ 2) / (2 * 1 * 1) = 0 := by linarith
    rw [this, Real.arccos_zero]
  have hlo_45a : lawOfCosinesAngle 1 (Real.sqrt 2) 1 = Real.pi / 4 := by
    unfold lawOfCosinesAngle
    have : (1 ^ 2 + Real.sqrt 2 ^ 2 - 1 ^ 2) / (2 * 1 * Real.sqrt 2) = Real.sqrt 2 / 2 := by
      field_simp [hs2_ne]; linarith
    rw [this, ← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hlo_45b : lawOfCosinesAngle (Real.sqrt 2) 1 1 = Real.pi / 4 := by
    unfold lawOfCosinesAngle
    have : (Real.sqrt 2 ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * Real.sqrt 2 * 1) = Real.sqrt 2 / 2 := by
      field_simp [hs2_ne]; linarith
    rw [this, ← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  unfold angleVec3 angle3
  rw [dist3_squarePyramid5 s.node s.p1 s.hnode_ne_p1,
      dist3_squarePyramid5 s.node s.p2 s.hnode_ne_p2,
      dist3_squarePyramid5 s.p1 s.p2 (ne_of_lt s.hp1_lt_p2)]
  rcases s with ⟨i, j, k, hjk, hij, hik⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | (exfalso; revert hjk; decide) | (
      simp only [sqPyrSlotKind, Fin.reduceEq, and_self, and_false, false_and, or_self, or_true,
        true_or, ↓reduceIte, beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_and,
        Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_eq_true]
      first | exact hlo_eq | exact hlo_90 | exact hlo_45a | exact hlo_45b)

theorem sqPyrSlotKind_counts :
    (Finset.univ.filter (fun s : Slot 5 => sqPyrSlotKind s = 0)).card = 6 ∧
    (Finset.univ.filter (fun s : Slot 5 => sqPyrSlotKind s = 1)).card = 12 ∧
    (Finset.univ.filter (fun s : Slot 5 => sqPyrSlotKind s = 2)).card = 12 := by
  decide

theorem angleVec3_squarePyramid5_mem_E0 :
    angleVec3 squarePyramid5 ∈ (classAffineHull (equivClassOf P5_rep) : Set (AngleVec 5)) := by
  rw [E0_affineHull_and_rotSpan.1]
  refine ⟨isSpatialWitness_squarePyramid5.satisfiesT, ?_⟩
  intro a j k l ha hj hk hl haj hak hal hjk hjl hkl
  have hlt4 : ∀ x : Fin 5, x ≠ 4 → x.val < 4 := fun x hx => by
    have : x.val ≠ 4 := fun h => hx (Fin.ext h); omega
  have hne4 : ∀ (u v : Fin 5) (hu : u.val < 4) (hv : v.val < 4), u ≠ v →
      (⟨u.val, hu⟩ : Fin 4) ≠ ⟨v.val, hv⟩ := fun u v _ _ huv h =>
        huv (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
  -- Base {0, 1, 2, 3} of squarePyramid5 has z = 0 and matches P4_conv!
  have hbase_ang : ∀ (x y z : Fin 5) (hx : x ≠ 4) (hy : y ≠ 4) (hz : z ≠ 4), x ≠ y → x ≠ z → y ≠ z →
      slotVal (angleVec3 squarePyramid5) x y z =
        slotVal (angleVec P4_conv) ⟨x.val, hlt4 x hx⟩ ⟨y.val, hlt4 y hy⟩ ⟨z.val, hlt4 z hz⟩ := by
    intro x y z hx hy hz hxy hxz hyz
    rw [slotVal_angleVec3 squarePyramid5 hxy hxz hyz,
        slotVal_angleVec P4_conv (hne4 x y _ _ hxy) (hne4 x z _ _ hxz) (hne4 y z _ _ hyz)]
    unfold angle3 angle2
    have hdist : ∀ (u v : Fin 5) (hu : u ≠ 4) (hv : v ≠ 4),
        dist3 (squarePyramid5 u) (squarePyramid5 v) =
        dist2 (P4_conv ⟨u.val, hlt4 u hu⟩) (P4_conv ⟨v.val, hlt4 v hv⟩) := by
      intro u v hu hv
      fin_cases u <;> fin_cases v <;>
        first | contradiction | (unfold dist3 dist2 squarePyramid5 P4_conv; norm_num)
    rw [hdist x y hx hy, hdist x z hx hz, hdist y z hy hz]
  have hbase_chi : ∀ (x y z : Fin 5) (hx : x ≠ 4) (hy : y ≠ 4) (hz : z ≠ 4),
      chirotopeOf P5_rep x y z =
        chirotopeOf P4_conv ⟨x.val, hlt4 x hx⟩ ⟨y.val, hlt4 y hy⟩ ⟨z.val, hlt4 z hz⟩ := by
    intro x y z hx hy hz
    rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep,
        ← chiOfKey4_key4Of isConfig_P4_conv, key4Of_P4_conv]
    have hall : ∀ u v w : Fin 4,
        chiOfKey5 k5_P5_rep ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ⟨w.val, by omega⟩ =
        chiOfKey4 k_conv4 u v w := by decide
    exact hall ⟨x.val, hlt4 x hx⟩ ⟨y.val, hlt4 y hy⟩ ⟨z.val, hlt4 z hz⟩
  rw [hbase_ang a j k ha hj hk haj hak hjk,
      hbase_ang a k l ha hk hl hak hal hkl,
      hbase_ang a l j ha hl hj hal haj hjl.symm,
      hbase_chi a j k ha hj hk, hbase_chi a k l ha hk hl, hbase_chi a l j ha hl hj]
  exact isConfig_P4_conv.satisfiesS ⟨a.val, hlt4 a ha⟩ ⟨j.val, hlt4 j hj⟩
    ⟨k.val, hlt4 k hk⟩ ⟨l.val, hlt4 l hl⟩
    (hne4 a j _ _ haj) (hne4 a k _ _ hak) (hne4 a l _ _ hal)
    (hne4 j k _ _ hjk) (hne4 j l _ _ hjl) (hne4 k l _ _ hkl)

theorem pi_div_three_not_mem_E0 :
    (fun _ : Slot 5 => Real.pi / 3) ∉ (classAffineHull (equivClassOf P5_rep) : Set (AngleVec 5)) := by
  rw [E0_affineHull_and_rotSpan.1]
  rintro ⟨_, hS⟩
  have h := hS 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc1 : chirotopeOf P5_rep 0 1 2 = 1 := by
    rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]; decide
  have hc2 : chirotopeOf P5_rep 0 2 3 = 1 := by
    rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]; decide
  have hc3 : chirotopeOf P5_rep 0 3 1 = -1 := by
    rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]; decide
  have hs1 : slotVal (fun _ : Slot 5 => Real.pi / 3) 0 1 2 = Real.pi / 3 := by
    rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide)]
  have hs2 : slotVal (fun _ : Slot 5 => Real.pi / 3) 0 2 3 = Real.pi / 3 := by
    rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide)]
  have hs3 : slotVal (fun _ : Slot 5 => Real.pi / 3) 0 3 1 = Real.pi / 3 := by
    rw [slotVal_eq_of_gt _ (by decide) (by decide) (by decide)]
  rw [hc1, hc2, hc3, hs1, hs2, hs3] at h
  simp [sRhs] at h

/-- Step of `proof.md` §7(d) (choice independence of the labelled square pyramid). -/
theorem squarePyramid5_angleVec3_indep (π₁ π₂ : Equiv.Perm (Fin 5))
    (hapex : π₁ 4 = π₂ 4)
    (hbase : ∀ x y z : Fin 5, x ≠ π₁ 4 → y ≠ π₁ 4 → z ≠ π₁ 4 →
      chirotopeOf (relabelConfig π₁ P5_rep) x y z = chirotopeOf (relabelConfig π₂ P5_rep) x y z) :
    (∃ k : Fin 4, π₁.symm * π₂ = liftPerm45 (Equiv.addRight k)) ∧
    (∃ R : Pt3 → Pt3, (∀ p q : Pt3, dist3 (R p) (R q) = dist3 p q) ∧
      ∀ i : Fin 5, R (squarePyramid5 (π₂.symm i)) = squarePyramid5 (π₁.symm i)) ∧
    angleVec3 (fun i => squarePyramid5 (π₁.symm i)) =
      angleVec3 (fun i => squarePyramid5 (π₂.symm i)) := by
  let τ : Equiv.Perm (Fin 5) := π₁.symm * π₂
  have hτ4 : τ 4 = 4 := by
    change π₁.symm (π₂ 4) = 4
    rw [← hapex, Equiv.symm_apply_apply]
  have hlt4 : ∀ a : Fin 4, (τ a.castSucc).val < 4 := by
    intro a
    have hne : τ a.castSucc ≠ 4 := by
      intro h
      have h' : a.castSucc = 4 := τ.injective (h.trans hτ4.symm)
      have hv : a.val = 4 := congrArg Fin.val h'
      omega
    have hlt := (τ a.castSucc).isLt
    have hval : (τ a.castSucc).val ≠ 4 := fun h => hne (Fin.ext h)
    omega
  let f4 : Fin 4 → Fin 4 := fun a => ⟨(τ a.castSucc).val, hlt4 a⟩
  have hf4_inj : Function.Injective f4 := fun a b h => by
    have h1 : τ a.castSucc = τ b.castSucc := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
    exact Fin.castSucc_injective 4 (τ.injective h1)
  let σ4 : Equiv.Perm (Fin 4) := Equiv.ofBijective f4 (Finite.injective_iff_bijective.mp hf4_inj)
  have hlift : liftPerm45 σ4 = τ := by
    ext i
    by_cases h : i.val < 4
    · simp only [liftPerm45, Equiv.coe_fn_mk, h, ↓reduceDIte]
      change (f4 ⟨i.val, h⟩).val = (τ i).val
      have hi : (⟨i.val, h⟩ : Fin 4).castSucc = i := Fin.ext rfl
      simp only [f4, hi]
    · have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4
      simp [liftPerm45, hτ4]
  have hchi_P5_base : ∀ a b c : Fin 4,
      chirotopeOf P5_rep a.castSucc b.castSucc c.castSucc = chiOfKey4 k_conv4 a b c := by
    intro a b c
    rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]
    revert a b c; decide
  have hσ4_pres : ∀ a b c : Fin 4,
      chiOfKey4 k_conv4 (σ4 a) (σ4 b) (σ4 c) = chiOfKey4 k_conv4 a b c := by
    intro a b c
    have hne : ∀ u : Fin 4, π₂ u.castSucc ≠ π₁ 4 := fun u hu => by
      have h' : u.castSucc = 4 := π₂.injective (hu.trans hapex)
      have hv : u.val = 4 := congrArg Fin.val h'
      omega
    have h := hbase (π₂ a.castSucc) (π₂ b.castSucc) (π₂ c.castSucc) (hne a) (hne b) (hne c)
    simp only [relabelConfig_chirotope, Equiv.symm_apply_apply] at h
    have hcast : ∀ u : Fin 4, π₁.symm (π₂ u.castSucc) = (σ4 u).castSucc := fun u => by
      apply Fin.ext
      change (τ u.castSucc).val = (f4 u).val
      rfl
    rw [hcast a, hcast b, hcast c, hchi_P5_base, hchi_P5_base] at h
    exact h
  have hrot4_dec : ∀ g : Equiv.Perm (Fin 4),
      (∀ a b c : Fin 4, chiOfKey4 k_conv4 (g a) (g b) (g c) = chiOfKey4 k_conv4 a b c) →
      ∀ a : Fin 4, g a = a + g 0 := by
    decide
  let k : Fin 4 := σ4 0
  have hσ4_eq : σ4 = Equiv.addRight k := Equiv.ext (hrot4_dec σ4 hσ4_pres)
  have hτ_eq : π₁.symm * π₂ = liftPerm45 (Equiv.addRight k) := by
    rw [← hσ4_eq, hlift]
  let R1 : Pt3 → Pt3 := fun p => (1 - p.2.1, p.1, p.2.2)
  have hR1_iso : ∀ p q : Pt3, dist3 (R1 p) (R1 q) = dist3 p q := by
    intro p q; unfold dist3; dsimp only [R1]; congr 1; ring
  have hRn_iso : ∀ n : ℕ, ∀ p q : Pt3, dist3 (R1^[n] p) (R1^[n] q) = dist3 p q := by
    intro n; induction n with
    | zero => intro p q; rfl
    | succ n ih => intro p q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hR1_iso, ih]
  have hR_pyr : ∀ (r : Fin 4) (u : Fin 5), R1^[r.val] (squarePyramid5 u) =
      squarePyramid5 (liftPerm45 (Equiv.addRight r) u) := by
    intro r u
    fin_cases r <;> fin_cases u <;>
      (simp [R1, squarePyramid5, liftPerm45, Equiv.addRight]; try norm_num)
  have hR_map : ∀ i : Fin 5, R1^[k.val] (squarePyramid5 (π₂.symm i)) = squarePyramid5 (π₁.symm i) := by
    intro i
    rw [hR_pyr k (π₂.symm i), ← hτ_eq]
    simp [Equiv.Perm.mul_apply]
  have hang : angleVec3 (fun i => squarePyramid5 (π₁.symm i)) =
      angleVec3 (fun i => squarePyramid5 (π₂.symm i)) := by
    funext s
    unfold angleVec3 angle3
    dsimp only
    rw [← hR_map s.node, ← hR_map s.p1, ← hR_map s.p2,
      hRn_iso k.val, hRn_iso k.val, hRn_iso k.val]
  exact ⟨⟨k, hτ_eq⟩, ⟨R1^[k.val], hRn_iso k.val, hR_map⟩, hang⟩

/-- Corollary of `squarePyramid5_angleVec3_indep` for two relabellings presenting the same class
(`proof.md` §7(d)). -/
theorem squarePyramid5_angleVec3_indep_of_relabelClass (π₁ π₂ : Equiv.Perm (Fin 5))
    (hEq : relabelClass π₁ (equivClassOf P5_rep) = relabelClass π₂ (equivClassOf P5_rep)) :
    π₁ 4 = π₂ 4 ∧
    (∀ x y z : Fin 5, x ≠ π₁ 4 → y ≠ π₁ 4 → z ≠ π₁ 4 →
      chirotopeOf (relabelConfig π₁ P5_rep) x y z = chirotopeOf (relabelConfig π₂ P5_rep) x y z) ∧
    angleVec3 (fun i => squarePyramid5 (π₁.symm i)) =
      angleVec3 (fun i => squarePyramid5 (π₂.symm i)) := by
  let τ : Equiv.Perm (Fin 5) := π₁.symm * π₂
  have hE0_eq : relabelClass τ (equivClassOf P5_rep) = equivClassOf P5_rep := by
    have hmul : ∀ R : Fin 5 → Pt2, relabelConfig π₁ (relabelConfig τ R) = relabelConfig π₂ R := by
      intro R; funext i; dsimp only [relabelConfig, τ]
      congr 1; exact (Equiv.symm_apply_eq (π₁.symm * π₂)).mpr (by simp [Equiv.Perm.mul_apply])
    ext Q; constructor
    · rintro ⟨R, hR, rfl⟩
      have h1 : relabelConfig π₁ (relabelConfig τ R) ∈ relabelClass π₁ (equivClassOf P5_rep) := by
        rw [hmul, hEq]; exact ⟨R, hR, rfl⟩
      rcases h1 with ⟨S, hS, hSQ⟩
      have : S = relabelConfig τ R := by
        funext i
        have := congrFun hSQ (π₁ i)
        simpa [relabelConfig] using this
      exact this ▸ hS
    · intro hQ
      have h1 : relabelConfig π₁ Q ∈ relabelClass π₂ (equivClassOf P5_rep) := by
        rw [← hEq]; exact ⟨Q, hQ, rfl⟩
      rcases h1 with ⟨R, hR, hRQ⟩
      refine ⟨R, hR, ?_⟩
      funext i
      have := congrFun ((hmul R).trans hRQ) (π₁ i)
      simpa [relabelConfig] using this
  have hE0_base_const : ∀ R ∈ equivClassOf P5_rep, ∀ x y z : Fin 5,
      x ≠ 4 → y ≠ 4 → z ≠ 4 → chirotopeOf R x y z = chirotopeOf P5_rep x y z := by
    intro R hR x y z hx hy hz
    have hrad := ((sameRadialSystem_iff_radKey5 isConfig_P5_rep hR.1).mp hR.2).symm
    rw [key5Of_P5_rep] at hrad
    rw [← chiOfKey5_key5Of hR.1, ← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]
    have hsub : ∀ idx : Fin 4, ∀ a b c : Fin 5, a ≠ 4 → b ≠ 4 → c ≠ 4 →
        chiOfKey5 (E5_witKey idx) a b c = chiOfKey5 k5_P5_rep a b c := by decide
    rcases (E0_fibre_dec.1 (key5Of R) (valid5_key5Of hR.1)).mp hrad with h | h | h | h <;> rw [h]
    · exact hsub 0 x y z hx hy hz
    · exact hsub 1 x y z hx hy hz
    · exact hsub 2 x y z hx hy hz
    · exact hsub 3 x y z hx hy hz
  have hτ4 : τ 4 = 4 := by
    by_contra hne
    have hex2 : ∀ a b : Fin 5, ∃ x y : Fin 5, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ y ≠ x := by
      decide
    rcases hex2 4 (τ 4) with ⟨x, y, hx4, hxτ, hy4, hyτ, hyx⟩
    have hpm := E0_fibre_dec.2.2.2.2.1 (τ.symm x) (τ.symm y)
      (fun h => hxτ ((Equiv.symm_apply_eq τ).mp h))
      (fun h => hyτ ((Equiv.symm_apply_eq τ).mp h))
      (fun h => hyx.symm (τ.symm.injective h))
    rcases hpm with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hma : relabelConfig τ (E5_wit a) ∈ equivClassOf P5_rep := by
      rw [← hE0_eq]; exact ⟨E5_wit a, E0_wit_mem a, rfl⟩
    have hmb : relabelConfig τ (E5_wit b) ∈ equivClassOf P5_rep := by
      rw [← hE0_eq]; exact ⟨E5_wit b, E0_wit_mem b, rfl⟩
    have h1 := hE0_base_const _ hma (τ 4) x y hne hx4 hy4
    have h2 := hE0_base_const _ hmb (τ 4) x y hne hx4 hy4
    have ha' : chirotopeOf (relabelConfig τ (E5_wit a)) (τ 4) x y = 1 := by
      change chirotopeOf (E5_wit a) (τ.symm (τ 4)) (τ.symm x) (τ.symm y) = 1
      rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit a), key5Of_E5_wit]; exact ha
    have hb' : chirotopeOf (relabelConfig τ (E5_wit b)) (τ 4) x y = -1 := by
      change chirotopeOf (E5_wit b) (τ.symm (τ 4)) (τ.symm x) (τ.symm y) = -1
      rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit b), key5Of_E5_wit]; exact hb
    omega
  have hapex : π₁ 4 = π₂ 4 := by
    change π₁.symm (π₂ 4) = 4 at hτ4
    exact ((Equiv.symm_apply_eq π₁).mp hτ4).symm
  have hlt4 : ∀ a : Fin 4, (τ a.castSucc).val < 4 := by
    intro a
    have hne : τ a.castSucc ≠ 4 := by
      intro h
      have hv : a.val = 4 := congrArg Fin.val (τ.injective (h.trans hτ4.symm))
      omega
    have hlt := (τ a.castSucc).isLt
    have hval : (τ a.castSucc).val ≠ 4 := fun h => hne (Fin.ext h)
    omega
  let f4 : Fin 4 → Fin 4 := fun a => ⟨(τ a.castSucc).val, hlt4 a⟩
  have hf4_inj : Function.Injective f4 := fun a b h => by
    exact Fin.castSucc_injective 4 (τ.injective (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
  let σ4 : Equiv.Perm (Fin 4) := Equiv.ofBijective f4 (Finite.injective_iff_bijective.mp hf4_inj)
  have hlift : liftPerm45 σ4 = τ := by
    ext i
    by_cases h : i.val < 4
    · simp only [liftPerm45, Equiv.coe_fn_mk, h, ↓reduceDIte]
      change (f4 ⟨i.val, h⟩).val = (τ i).val
      have hi : (⟨i.val, h⟩ : Fin 4).castSucc = i := Fin.ext rfl
      simp only [f4, hi]
    · have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4
      simp [liftPerm45, hτ4]
  have hrad_key : radKey5 (relabelKey5 (liftPerm45 σ4) k5_P5_rep) = radKey5 k5_P5_rep := by
    rw [hlift]
    have hmem : relabelConfig τ P5_rep ∈ equivClassOf P5_rep := by
      rw [← hE0_eq]; exact ⟨P5_rep, ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩, rfl⟩
    have hk := (sameRadialSystem_iff_radKey5 isConfig_P5_rep (relabelConfig_isConfig τ isConfig_P5_rep)).mp hmem.2
    rw [key5Of_relabel isConfig_P5_rep, key5Of_P5_rep] at hk
    exact hk.symm
  have hstab4_dec : ∀ g : Equiv.Perm (Fin 4),
      radKey5 (relabelKey5 (liftPerm45 g) k5_P5_rep) = radKey5 k5_P5_rep →
      ∀ a : Fin 4, g a = a + g 0 := by
    decide
  let k : Fin 4 := σ4 0
  have hτ_eq : π₁.symm * π₂ = liftPerm45 (Equiv.addRight k) := by
    have hσ4_eq : σ4 = Equiv.addRight k := Equiv.ext (hstab4_dec σ4 hrad_key)
    rw [← hσ4_eq, hlift]
  have hbase : ∀ x y z : Fin 5, x ≠ π₁ 4 → y ≠ π₁ 4 → z ≠ π₁ 4 →
      chirotopeOf (relabelConfig π₁ P5_rep) x y z = chirotopeOf (relabelConfig π₂ P5_rep) x y z := by
    intro x y z hx hy hz
    have hchi_rot : ∀ (r : Fin 4) (u v w : Fin 5), u ≠ 4 → v ≠ 4 → w ≠ 4 →
        chirotopeOf P5_rep (liftPerm45 (Equiv.addRight r) u)
          (liftPerm45 (Equiv.addRight r) v) (liftPerm45 (Equiv.addRight r) w) =
        chirotopeOf P5_rep u v w := by
      intro r u v w hu hv hw
      rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]
      revert r u v w hu hv hw; decide
    have hne4 : ∀ u : Fin 5, u ≠ π₁ 4 → π₂.symm u ≠ 4 := fun u hu h =>
      hu (((Equiv.symm_apply_eq π₂).mp h).trans hapex.symm)
    have hmul : ∀ u : Fin 5, π₁.symm u = liftPerm45 (Equiv.addRight k) (π₂.symm u) := fun u => by
      rw [← hτ_eq]; simp [Equiv.Perm.mul_apply]
    simp only [relabelConfig_chirotope]
    rw [hmul x, hmul y, hmul z]
    exact hchi_rot k (π₂.symm x) (π₂.symm y) (π₂.symm z) (hne4 x hx) (hne4 y hy) (hne4 z hz)
  exact ⟨hapex, hbase, (squarePyramid5_angleVec3_indep π₁ π₂ hapex hbase).2.2⟩

/-- Step of `proof.md` §7 (remark on fixed signed sectors). -/
theorem squarePyramid5_violates_fixed_S (π : Equiv.Perm (Fin 5))
    (χ : Fin 5 → Fin 5 → Fin 5 → ℤ) (hχ : IsAltSign χ) :
    ¬ SatisfiesS χ (angleVec3 (fun i => squarePyramid5 (π.symm i))) := by
  intro hS
  let X : Fin 5 → Pt3 := fun i => squarePyramid5 (π.symm i)
  have hX_sp : IsSpatialWitness X :=
    ⟨isSpatialWitness_squarePyramid5.1.comp π.symm.injective,
     fun i j k hij hik hjk => isSpatialWitness_squarePyramid5.2.1 (π.symm i) (π.symm j) (π.symm k)
       (fun h => hij (π.symm.injective h)) (fun h => hik (π.symm.injective h))
       (fun h => hjk (π.symm.injective h)),
     fun ⟨a, b, c, d, hne, h⟩ => isSpatialWitness_squarePyramid5.2.2
       ⟨a, b, c, d, hne, fun i => by simpa [X] using h (π i)⟩⟩
  have hSine : angleVec3 X ∈ SineSet 5 := hX_sp.mem_SineSet
  have hHub : SatisfiesHubSine (by decide : 4 ≤ 5) (angleVec3 X) := by
    intro j k hj hjk
    have hj_ne0 : (⟨0, by decide⟩ : Fin 5) ≠ j := by intro h; subst h; simp at hj
    have hj_ne1 : (⟨1, by decide⟩ : Fin 5) ≠ j := by intro h; subst h; simp at hj
    have hk_ne0 : (⟨0, by decide⟩ : Fin 5) ≠ k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hk_ne1 : (⟨1, by decide⟩ : Fin 5) ≠ k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact hSine.2 ⟨0, by decide⟩ ⟨1, by decide⟩ j k
      (by decide) hj_ne0 hk_ne0 hj_ne1 hk_ne1 (ne_of_lt hjk)
  rcases (theorem1_prime_fixed_sign (by decide : 4 ≤ 5) χ hχ).1
    (angleVec3 X) hSine.1 hS hX_sp.satisfiesT hHub with ⟨P, hP, _, hθ⟩
  have hX_ang : angleVec3 X = permAngleVec π (angleVec3 squarePyramid5) := by
    funext s
    change angle3 (squarePyramid5 (π.symm s.node)) (squarePyramid5 (π.symm s.p1))
      (squarePyramid5 (π.symm s.p2)) =
      slotVal (angleVec3 squarePyramid5) (π.symm s.node) (π.symm s.p1) (π.symm s.p2)
    rw [slotVal_angleVec3 squarePyramid5 (fun h => s.hnode_ne_p1 (π.symm.injective h))
      (fun h => s.hnode_ne_p2 (π.symm.injective h))
      (fun h => (ne_of_lt s.hp1_lt_p2) (π.symm.injective h))]
  have hreal0 : IsRealizable (angleVec3 squarePyramid5) := by
    refine ⟨relabelConfig π.symm P, relabelConfig_isConfig π.symm hP, ?_⟩
    rw [relabelConfig_angleVec, hθ, hX_ang, permAngleVec_symm_eq, LinearEquiv.symm_apply_apply]
  have hp3 := prop3_spatial_witness _ ⟨P5_rep, isConfig_P5_rep, rfl⟩ squarePyramid5
    isSpatialWitness_squarePyramid5 angleVec3_squarePyramid5_mem_E0
  exact hp3.2.1 hreal0

/-! ### 7. Master Theorem 9 (`C8`), `N = 5` Summary, and Proposition 7 (`C14`) -/

/-- Helper: bijection between `EquivClasses 5` subsets and `radKey5` Finsets. -/
private theorem ncard_equivClasses5_subset (Ppred : Key5 → Bool)
    (hcompat : ∀ m1 m2 : Key5, valid5 m1 = true → valid5 m2 = true →
      radKey5 m1 = radKey5 m2 → Ppred m1 = Ppred m2)
    (Epred : Set (Fin 5 → Pt2) → Prop)
    (hEpred : ∀ P : Fin 5 → Pt2, IsConfig P → (Epred (equivClassOf P) ↔ Ppred (key5Of P) = true)) :
    { E ∈ EquivClasses 5 | Epred E }.ncard =
      ((Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ Ppred m = true)).image radKey5).card := by
  classical
  let S : Finset ℕ := (Finset.univ.filter (fun m : Key5 => valid5 m = true ∧ Ppred m = true)).image radKey5
  let f : Set (Fin 5 → Pt2) → ℕ := fun E =>
    if h : ∃ P : Fin 5 → Pt2, IsConfig P ∧ E = equivClassOf P
    then radKey5 (key5Of (Classical.choose h)) else 0
  have hbij : Set.BijOn f { E ∈ EquivClasses 5 | Epred E } (S : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro E ⟨hE, hEp⟩
      have hE' : ∃ P : Fin 5 → Pt2, IsConfig P ∧ E = equivClassOf P := hE
      dsimp only [f]; rw [dif_pos hE']
      have hs := Classical.choose_spec hE'
      have hpm : Ppred (key5Of (Classical.choose hE')) = true :=
        (hEpred _ hs.1).mp (hs.2 ▸ hEp)
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨key5Of (Classical.choose hE'), by simp [valid5_key5Of hs.1, hpm], rfl⟩
    · rintro E1 ⟨hE1, _⟩ E2 ⟨hE2, _⟩ heq
      have hE1' : ∃ P : Fin 5 → Pt2, IsConfig P ∧ E1 = equivClassOf P := hE1
      have hE2' : ∃ P : Fin 5 → Pt2, IsConfig P ∧ E2 = equivClassOf P := hE2
      dsimp only [f] at heq; rw [dif_pos hE1', dif_pos hE2'] at heq
      have h1 := Classical.choose_spec hE1'; have h2 := Classical.choose_spec hE2'
      rw [h1.2, h2.2, equivClassOf_eq_iff h1.1 h2.1, sameRadialSystem_iff_radKey5 h1.1 h2.1]
      exact heq
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_image] at hr
      rcases hr with ⟨m, hm, rfl⟩
      rw [Finset.mem_filter] at hm
      rcases exists_config_of_valid5 hm.2.1 with ⟨P, hP, rfl⟩
      have hmem : equivClassOf P ∈ EquivClasses 5 := ⟨P, hP, rfl⟩
      have hmem' : ∃ P1 : Fin 5 → Pt2, IsConfig P1 ∧ equivClassOf P = equivClassOf P1 := ⟨P, hP, rfl⟩
      have hEp : Epred (equivClassOf P) := (hEpred P hP).mpr hm.2.2
      refine ⟨equivClassOf P, ⟨hmem, hEp⟩, ?_⟩
      dsimp only [f]; rw [dif_pos hmem']
      have hs := Classical.choose_spec hmem'
      exact (sameRadialSystem_iff_radKey5 hs.1 hP).mp ((equivClassOf_eq_iff hs.1 hP).mp hs.2.symm)
  rw [Set.ncard_congr (fun E _ => f E) (fun E hE => hbij.mapsTo hE)
    (fun E1 E2 h1 h2 heq => hbij.injOn h1 h2 heq)
    (fun r hr => by rcases hbij.surjOn hr with ⟨E, hE, rfl⟩; exact ⟨E, hE, rfl⟩),
    Set.ncard_coe_finset]

/-- Helper: every hull-3 class at `N = 5` is in the `S₅`-orbit of `equivClassOf P5_rep`. -/
theorem N5_hull3_in_S5_orbit {P : Fin 5 → Pt2} (hP : IsConfig P) (hh3 : hullSize P = 3) :
    ∃ π : Equiv.Perm (Fin 5), equivClassOf P = relabelClass π (equivClassOf P5_rep) := by
  rcases valid5_in_seed_orbit (valid5_key5Of hP) with ⟨s, π, refl, hsymm⟩
  have hsc : IsConfig (seedConfig5 s) := by
    fin_cases s <;> first | exact isConfig_S5_hull5 | exact isConfig_S5_hull4 | exact isConfig_P5_rep
  have hsk : key5Of (seedConfig5 s) = seedKey5 s := by
    fin_cases s <;> first | exact key5Of_S5_hull5 | exact key5Of_S5_hull4 | exact key5Of_P5_rep
  have hEq : equivClassOf P = equivClassOf (applySymmConfig5 (seedConfig5 s) π refl) := by
    rw [equivClassOf_eq_iff hP (applySymmConfig5_isConfig hsc π refl),
      sameRadialSystem_iff_radKey5 hP (applySymmConfig5_isConfig hsc π refl),
      key5Of_applySymmConfig5 hsc π refl, hsk, hsymm]
  have hs2 : s = 2 := by
    have hh_eq : hullSize (seedConfig5 s) = 3 := by
      have h1 : hullSize (applySymmConfig5 (seedConfig5 s) π refl) = hullSize (seedConfig5 s) := by
        unfold applySymmConfig5; cases refl
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hullSize_relabel π hsc
        · simp only [↓reduceIte]; rw [hullSize_reflect (relabelConfig_isConfig π hsc), hullSize_relabel π hsc]
      have h2 : hullSize (applySymmConfig5 (seedConfig5 s) π refl) = 3 := by
        rw [hullSize_eq_hullSizeKey5 (applySymmConfig5_isConfig hsc π refl),
          key5Of_applySymmConfig5 hsc π refl, hsk, hsymm, ← hullSize_eq_hullSizeKey5 hP, hh3]
      omega
    fin_cases s
    · change hullSize S5_hull5 = 3 at hh_eq
      rw [hullSize_eq_hullSizeKey5 isConfig_S5_hull5, key5Of_S5_hull5] at hh_eq
      have : hullSizeKey5 k5_hull5 = 5 := by decide
      omega
    · change hullSize S5_hull4 = 3 at hh_eq
      rw [hullSize_eq_hullSizeKey5 isConfig_S5_hull4, key5Of_S5_hull4] at hh_eq
      have : hullSizeKey5 k5_hull4 = 4 := by decide
      omega
    · rfl
  subst hs2
  cases refl
  · refine ⟨π, ?_⟩
    rw [hEq, relabelClass_eq_equivClassOf π isConfig_P5_rep]; rfl
  · -- Replace reflection by `Equiv.swap 0 3 * Equiv.swap 1 2`!
    let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 1 2
    refine ⟨π * τ, ?_⟩
    have hrefl_eq : reflectClass (equivClassOf P5_rep) = relabelClass τ (equivClassOf P5_rep) := by
      rw [reflectClass_eq_equivClassOf isConfig_P5_rep, relabelClass_eq_equivClassOf τ isConfig_P5_rep,
        equivClassOf_eq_iff (reflectConfig_isConfig isConfig_P5_rep) (relabelConfig_isConfig τ isConfig_P5_rep),
        sameRadialSystem_iff_radKey5 (reflectConfig_isConfig isConfig_P5_rep) (relabelConfig_isConfig τ isConfig_P5_rep),
        key5Of_reflect isConfig_P5_rep, key5Of_relabel isConfig_P5_rep, key5Of_P5_rep]
      exact E0_fibre_dec.2.2.2.2.2.1
    have hcomm : reflectConfig (relabelConfig π P5_rep) = relabelConfig π (reflectConfig P5_rep) := by
      funext i; rfl
    have hsymm_pt : ∀ i : Fin 5, (π * τ).symm i = τ.symm (π.symm i) := fun i => by
      rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
    rw [hEq]
    change equivClassOf (reflectConfig (relabelConfig π P5_rep)) = _
    rw [hcomm, ← relabelClass_eq_equivClassOf π (reflectConfig_isConfig isConfig_P5_rep),
      ← reflectClass_eq_equivClassOf isConfig_P5_rep, hrefl_eq]
    ext Q; constructor
    · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
      refine ⟨R, hR, ?_⟩; funext i; simp [relabelConfig, hsymm_pt]
    · rintro ⟨R, hR, rfl⟩
      refine ⟨relabelConfig τ R, ⟨R, hR, rfl⟩, ?_⟩; funext i; simp [relabelConfig, hsymm_pt]

private theorem E5_witKey_restrict4 (idx : Fin 4) (a b c : Fin 4) :
    chiOfKey5 (E5_witKey idx) a.castSucc b.castSucc c.castSucc = chiOfKey4 k_conv4 a b c := by
  revert idx a b c; decide

private theorem hex2_fin5 (a b : Fin 5) :
    ∃ x y : Fin 5, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ y ≠ x := by
  revert a b; decide

set_option maxHeartbeats 1600000 in
/-- **C8 (Theorem 9, exact classification at `N = 5`).** -/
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
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P)) := by
  -- 1. RealizableChirotopes 5 has card 264
  have hreal264 : (RealizableChirotopes 5).ncard = 264 := by
    have heq : RealizableChirotopes 5 =
        chiOfKey5 '' ((Finset.univ.filter (fun m : Key5 => valid5 m = true) : Finset Key5) : Set Key5) := by
      ext χ; constructor
      · rintro ⟨P, hP, rfl⟩; exact ⟨key5Of P, by simp [valid5_key5Of hP], chiOfKey5_key5Of hP⟩
      · rintro ⟨m, hm, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter] at hm
        rcases exists_config_of_valid5 hm.2 with ⟨P, hP, rfl⟩
        exact ⟨P, hP, (chiOfKey5_key5Of hP).symm⟩
    rw [heq, Set.ncard_image_of_injective _ chiOfKey5_injective, Set.ncard_coe_finset, valid5_counts.1]
  -- 2. For every P : Fin 5 → Pt2 with IsConfig P, its class is single-chirotope iff hullSize P ≥ 4
  have hsingle_iff_hull : ∀ P : Fin 5 → Pt2, IsConfig P →
      (IsSingleChirotope (equivClassOf P) ↔ 4 ≤ hullSize P) := by
    intro P hP
    constructor
    · intro hsingle
      by_contra hlt
      have h3 : hullSize P = 3 := by
        have h := valid5_counts.2.2.2.2.2.2.2.2 (key5Of P) (valid5_key5Of hP)
        rw [← hullSize_eq_hullSizeKey5 hP] at h; omega
      rcases N5_hull3_in_S5_orbit hP h3 with ⟨π, hE⟩
      rw [hE, isSingleChirotope_relabel_iff] at hsingle
      have hc := E0_chirotopes_ncard
      have h1 : (classChirotopes (equivClassOf P5_rep)).ncard ≤ 1 := by
        have hsub : classChirotopes (equivClassOf P5_rep) ⊆ {chirotopeOf P5_rep} := by
          rintro _ ⟨Q, hQ, rfl⟩
          exact hsingle Q hQ P5_rep ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
      omega
    · intro h4
      exact ((theorem6_hull_ge_four (by decide) (equivClassOf P) ⟨P, hP, rfl⟩).1
        ⟨P, ⟨hP, sameRadialSystem_refl P⟩, h4⟩).1
  have hhull_const : ∀ {P Q : Fin 5 → Pt2}, IsConfig P → IsConfig Q →
      SameRadialSystem P Q → hullSize P = hullSize Q := by
    intro P Q hP hQ hrad
    by_cases h4 : 4 ≤ hullSize P
    · exact ((theorem6_hull_ge_four (by decide) (equivClassOf P) ⟨P, hP, rfl⟩).1
        ⟨P, ⟨hP, sameRadialSystem_refl P⟩, h4⟩).2.1 P ⟨hP, sameRadialSystem_refl P⟩ Q ⟨hQ, hrad⟩
    · have hP3 : hullSize P = 3 := by
        have h := valid5_counts.2.2.2.2.2.2.2.2 (key5Of P) (valid5_key5Of hP)
        rw [← hullSize_eq_hullSizeKey5 hP] at h; omega
      by_cases hQ4 : 4 ≤ hullSize Q
      · have hsym := ((theorem6_hull_ge_four (by decide) (equivClassOf Q) ⟨Q, hQ, rfl⟩).1
          ⟨Q, ⟨hQ, sameRadialSystem_refl Q⟩, hQ4⟩).2.1 Q ⟨hQ, sameRadialSystem_refl Q⟩
          P ⟨hP, sameRadialSystem_symm hrad⟩
        omega
      · have hQ3 : hullSize Q = 3 := by
          have h := valid5_counts.2.2.2.2.2.2.2.2 (key5Of Q) (valid5_key5Of hQ)
          rw [← hullSize_eq_hullSizeKey5 hQ] at h; omega
        omega
  have hhullKey_compat : ∀ m1 m2 : Key5, valid5 m1 = true → valid5 m2 = true →
      radKey5 m1 = radKey5 m2 → hullSizeKey5 m1 = hullSizeKey5 m2 := by
    intro m1 m2 hm1 hm2 hr
    rcases exists_config_of_valid5 hm1 with ⟨P1, hP1, rfl⟩
    rcases exists_config_of_valid5 hm2 with ⟨P2, hP2, rfl⟩
    rw [← hullSize_eq_hullSizeKey5 hP1, ← hullSize_eq_hullSizeKey5 hP2]
    exact hhull_const hP1 hP2 ((sameRadialSystem_iff_radKey5 hP1 hP2).mpr hr)
  -- 3. Class counts: 174 = 144 (120 + 24) + 30
  have heq174 : (EquivClasses 5).ncard = 174 := by
    have h1 := ncard_equivClasses5_subset (fun _ => true) (fun _ _ _ _ _ => rfl) (fun _ => True)
      (fun _ _ => by simp)
    simpa [valid5_counts.2.2.2.2.1] using h1
  have hmulti30 : { E ∈ EquivClasses 5 | ¬ IsSingleChirotope E }.ncard = 30 := by
    have h1 := ncard_equivClasses5_subset (fun m => decide (hullSizeKey5 m = 3))
      (fun m1 m2 hm1 hm2 hr => by rw [hhullKey_compat m1 m2 hm1 hm2 hr])
      (fun E => ¬ IsSingleChirotope E)
      (fun P hP => by
        rw [hsingle_iff_hull P hP, ← hullSize_eq_hullSizeKey5 hP]
        have h := valid5_counts.2.2.2.2.2.2.2.2 (key5Of P) (valid5_key5Of hP)
        rw [← hullSize_eq_hullSizeKey5 hP] at h
        simp only [decide_eq_true_eq]; omega)
    simpa [valid5_counts.2.2.2.2.2.2.2.1] using h1
  have hhull4_120 : { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4 }.ncard = 120 := by
    have h1 := ncard_equivClasses5_subset (fun m => decide (hullSizeKey5 m = 4))
      (fun m1 m2 hm1 hm2 hr => by rw [hhullKey_compat m1 m2 hm1 hm2 hr])
      (fun E => IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4)
      (fun P hP => by
        rw [hsingle_iff_hull P hP, ← hullSize_eq_hullSizeKey5 hP]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨_, hall⟩; exact hall P ⟨hP, sameRadialSystem_refl P⟩
        · intro h4; exact ⟨by omega, fun Q hQ => (hhull_const hP hQ.1 hQ.2).symm.trans h4⟩)
    simpa [valid5_counts.2.2.2.2.2.2.1] using h1
  have hhull5_24 : { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 5 }.ncard = 24 := by
    have h1 := ncard_equivClasses5_subset (fun m => decide (hullSizeKey5 m = 5))
      (fun m1 m2 hm1 hm2 hr => by rw [hhullKey_compat m1 m2 hm1 hm2 hr])
      (fun E => IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 5)
      (fun P hP => by
        rw [hsingle_iff_hull P hP, ← hullSize_eq_hullSizeKey5 hP]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨_, hall⟩; exact hall P ⟨hP, sameRadialSystem_refl P⟩
        · intro h5; exact ⟨by omega, fun Q hQ => (hhull_const hP hQ.1 hQ.2).symm.trans h5⟩)
    simpa [valid5_counts.2.2.2.2.2.1] using h1
  have hsingle144 : { E ∈ EquivClasses 5 | IsSingleChirotope E }.ncard = 144 := by
    have hunion : { E ∈ EquivClasses 5 | IsSingleChirotope E } =
        { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4 } ∪
        { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 5 } := by
      ext E; constructor
      · rintro ⟨⟨P0, hP0, rfl⟩, hsingle⟩
        have h4 := (hsingle_iff_hull P0 hP0).mp hsingle
        have hcases := valid5_counts.2.2.2.2.2.2.2.2 (key5Of P0) (valid5_key5Of hP0)
        rw [← hullSize_eq_hullSizeKey5 hP0] at hcases
        rcases hcases with h3 | h4' | h5'
        · omega
        · left; exact ⟨⟨P0, hP0, rfl⟩, hsingle, fun P hP => (hhull_const hP0 hP.1 hP.2).symm.trans h4'⟩
        · right; exact ⟨⟨P0, hP0, rfl⟩, hsingle, fun P hP => (hhull_const hP0 hP.1 hP.2).symm.trans h5'⟩
      · rintro (⟨hE, h1, _⟩ | ⟨hE, h1, _⟩) <;> exact ⟨hE, h1⟩
    have hdisj : Disjoint
        { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4 }
        { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 5 } := by
      rw [Set.disjoint_left]
      rintro E ⟨⟨P0, hP0, rfl⟩, _, h4⟩ ⟨_, _, h5⟩
      have a := h4 P0 ⟨hP0, sameRadialSystem_refl P0⟩
      have b := h5 P0 ⟨hP0, sameRadialSystem_refl P0⟩; omega
    have hfin4 : { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 4 }.Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hhull4_120]; omega)
    have hfin5 : { E ∈ EquivClasses 5 | IsSingleChirotope E ∧ ∀ P ∈ E, hullSize P = 5 }.Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hhull5_24]; omega)
    rw [hunion, Set.ncard_union_eq hdisj hfin4 hfin5, hhull4_120, hhull5_24]
  -- 4. Multi-chirotope set = S₅-orbit of E₀
  have horbit_eq : { E ∈ EquivClasses 5 | ¬ IsSingleChirotope E } =
      { E | ∃ π : Equiv.Perm (Fin 5), E = relabelClass π (equivClassOf P5_rep) } := by
    ext E; constructor
    · rintro ⟨⟨P0, hP0, rfl⟩, hns⟩
      have h3 : hullSize P0 = 3 := by
        have h := valid5_counts.2.2.2.2.2.2.2.2 (key5Of P0) (valid5_key5Of hP0)
        rw [← hullSize_eq_hullSizeKey5 hP0] at h
        have hnot4 : ¬ (4 ≤ hullSize P0) := fun h4 => hns ((hsingle_iff_hull P0 hP0).mpr h4)
        omega
      exact N5_hull3_in_S5_orbit hP0 h3
    · rintro ⟨π, rfl⟩
      refine ⟨⟨relabelConfig π P5_rep, relabelConfig_isConfig π isConfig_P5_rep,
        relabelClass_eq_equivClassOf π isConfig_P5_rep⟩, ?_⟩
      rw [isSingleChirotope_relabel_iff]
      intro hs
      have hc := E0_chirotopes_ncard
      have h1 : (classChirotopes (equivClassOf P5_rep)).ncard ≤ 1 := by
        have hsub : classChirotopes (equivClassOf P5_rep) ⊆ {chirotopeOf P5_rep} := by
          rintro _ ⟨Q, hQ, rfl⟩; exact hs Q hQ P5_rep ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
      omega
  -- 5. Detailed properties of every multi-chirotope class E = relabelClass π E₀
  have hmulti_props : ∀ E ∈ EquivClasses 5, ¬ IsSingleChirotope E →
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
      (fun _ : Slot 5 => Real.pi / 3) ∉ (classAffineHull E : Set (AngleVec 5)) := by
    intro E hE hns
    have hmem_orb : E ∈ { E | ∃ π : Equiv.Perm (Fin 5), E = relabelClass π (equivClassOf P5_rep) } := by
      rw [← horbit_eq]; exact ⟨hE, hns⟩
    rcases hmem_orb with ⟨π, rfl⟩
    have hcard4 : (classChirotopes (relabelClass π (equivClassOf P5_rep))).ncard = 4 := by
      rw [ncard_classChirotopes_relabel, E0_chirotopes_ncard]
    have hhull3 : ∀ P ∈ relabelClass π (equivClassOf P5_rep), hullSize P = 3 := by
      rintro _ ⟨R, hR, rfl⟩
      rw [hullSize_relabel π hR.1, hullSize_eq_hullSizeKey5 hR.1]
      have hrad := ((sameRadialSystem_iff_radKey5 isConfig_P5_rep hR.1).mp hR.2).symm
      rw [key5Of_P5_rep] at hrad
      rcases (E0_fibre_dec.1 (key5Of R) (valid5_key5Of hR.1)).mp hrad with h | h | h | h <;> rw [h]
      · exact E0_fibre_dec.2.2.1 0
      · exact E0_fibre_dec.2.2.1 1
      · exact E0_fibre_dec.2.2.1 2
      · exact E0_fibre_dec.2.2.1 3
    -- Linear algebra transfer via permAngleVec π
    have himg : angleImage (relabelClass π (equivClassOf P5_rep)) =
        (permAngleVec π) '' angleImage (equivClassOf P5_rep) := by
      ext θ; constructor
      · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩; exact ⟨angleVec R, ⟨R, hR, rfl⟩, (relabelConfig_angleVec π R).symm⟩
      · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩; exact ⟨relabelConfig π R, ⟨R, hR, rfl⟩, relabelConfig_angleVec π R⟩
    have haff_map : (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) =
        (permAngleVec π) '' (classAffineHull (equivClassOf P5_rep) : Set (AngleVec 5)) := by
      unfold classAffineHull; rw [himg]
      exact congrArg SetLike.coe (AffineSubspace.map_span (permAngleVec π).toAffineMap _).symm
    have htr_map : classTransSpace (relabelClass π (equivClassOf P5_rep)) =
        Submodule.map (permAngleVec π).toLinearMap (classTransSpace (equivClassOf P5_rep)) := by
      unfold classTransSpace; rw [himg]
      rw [← direction_affineSpan ℝ, ← direction_affineSpan ℝ]
      change (affineSpan ℝ ((permAngleVec π).toAffineMap '' angleImage (equivClassOf P5_rep))).direction = _
      rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
      rfl
    have hfin17 : Module.finrank ℝ (classTransSpace (relabelClass π (equivClassOf P5_rep))) = 17 := by
      rw [htr_map, LinearEquiv.finrank_map_eq, E0_affineHull_and_rotSpan.2.2.1]
    -- Excluded label m = π 4 and base chirotope χ_B = chirotopeOf (relabelConfig π P5_rep)
    let m0 : Fin 5 := π 4
    let χB0 : Fin 5 → Fin 5 → Fin 5 → ℤ := chirotopeOf (relabelConfig π P5_rep)
    have hE0_agree : ∀ R ∈ equivClassOf P5_rep, ∀ i j k : Fin 5, i ≠ 4 → j ≠ 4 → k ≠ 4 →
        chirotopeOf R i j k = chirotopeOf P5_rep i j k := by
      intro R hR i j k hi hj hk
      have hrad := ((sameRadialSystem_iff_radKey5 isConfig_P5_rep hR.1).mp hR.2).symm
      rw [key5Of_P5_rep] at hrad
      have hmem := (E0_fibre_dec.1 (key5Of R) (valid5_key5Of hR.1)).mp hrad
      have hall : ∀ (idx : Fin 4) (i j k : Fin 5), i ≠ 4 → j ≠ 4 → k ≠ 4 →
          chiOfKey5 (E5_witKey idx) i j k = chiOfKey5 k5_P5_rep i j k := by decide
      rw [← chiOfKey5_key5Of hR.1, ← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]
      rcases hmem with h | h | h | h <;> rw [h]
      · exact hall 0 i j k hi hj hk
      · exact hall 1 i j k hi hj hk
      · exact hall 2 i j k hi hj hk
      · exact hall 3 i j k hi hj hk
    have hW_eq : (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) =
        W_class5 m0 χB0 := by
      rw [haff_map, E0_affineHull_and_rotSpan.1]
      ext θ; constructor
      · rintro ⟨φ, ⟨hTφ, hSφ⟩, rfl⟩
        refine ⟨fun i j k hij hik hjk => ?_, fun a j k l ha hj hk hl haj hak hal hjk hjl hkl => ?_⟩
        · rw [slotVal_permAngleVec π φ hij hik hjk,
              slotVal_permAngleVec π φ hij.symm hjk hik,
              slotVal_permAngleVec π φ hik.symm hjk.symm hij]
          exact hTφ _ _ _ (fun h => hij (π.symm.injective h))
            (fun h => hik (π.symm.injective h)) (fun h => hjk (π.symm.injective h))
        · rw [slotVal_permAngleVec π φ haj hak hjk,
              slotVal_permAngleVec π φ hak hal hkl,
              slotVal_permAngleVec π φ hal haj hjl.symm]
          exact hSφ _ _ _ _
            (fun h => ha (by simpa [m0] using congrArg π h))
            (fun h => hj (by simpa [m0] using congrArg π h))
            (fun h => hk (by simpa [m0] using congrArg π h))
            (fun h => hl (by simpa [m0] using congrArg π h))
            (fun h => haj (π.symm.injective h)) (fun h => hak (π.symm.injective h))
            (fun h => hal (π.symm.injective h)) (fun h => hjk (π.symm.injective h))
            (fun h => hjl (π.symm.injective h)) (fun h => hkl (π.symm.injective h))
      · rintro ⟨hTθ, hSθ⟩
        refine ⟨permAngleVec π.symm θ, ⟨?_, ?_⟩, by rw [permAngleVec_symm_eq]; exact (permAngleVec π).apply_symm_apply θ⟩
        · intro i j k hij hik hjk
          rw [slotVal_permAngleVec π.symm θ hij hik hjk,
              slotVal_permAngleVec π.symm θ hij.symm hjk hik,
              slotVal_permAngleVec π.symm θ hik.symm hjk.symm hij]
          exact hTθ _ _ _ (fun h => hij (π.injective h))
            (fun h => hik (π.injective h)) (fun h => hjk (π.injective h))
        · intro a j k l ha hj hk hl haj hak hal hjk hjl hkl
          rw [slotVal_permAngleVec π.symm θ haj hak hjk,
              slotVal_permAngleVec π.symm θ hak hal hkl,
              slotVal_permAngleVec π.symm θ hal haj hjl.symm]
          have h := hSθ (π a) (π j) (π k) (π l)
            (fun h => ha (π.injective h)) (fun h => hj (π.injective h))
            (fun h => hk (π.injective h)) (fun h => hl (π.injective h))
            (fun h => haj (π.injective h)) (fun h => hak (π.injective h))
            (fun h => hal (π.injective h)) (fun h => hjk (π.injective h))
            (fun h => hjl (π.injective h)) (fun h => hkl (π.injective h))
          simpa [χB0, relabelConfig_chirotope] using h
    have hrank13 : Matrix.rank (eqMatrix5 m0 χB0) = 13 := by
      have hχB_alt : ∀ i j k : Fin 5, i ≠ m0 → j ≠ m0 → k ≠ m0 →
          (i ≠ j → i ≠ k → j ≠ k → χB0 i j k = 1 ∨ χB0 i j k = -1) ∧
          χB0 j i k = -χB0 i j k ∧ χB0 i k j = -χB0 i j k := by
        have ha := chirotopeOf_isAltSign (relabelConfig_isConfig π isConfig_P5_rep)
        exact fun i j k _ _ _ => ⟨ha.1 i j k, ha.2.1 i j k, ha.2.2 i j k⟩
      have hP0_mem : angleVec (relabelConfig π P5_rep) ∈ W_class5 m0 χB0 := by
        rw [← hW_eq]
        exact subset_affineSpan ℝ _ ⟨relabelConfig π P5_rep,
          ⟨P5_rep, ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩, rfl⟩, rfl⟩
      have hP0_eq : (eqMatrix5 m0 χB0).mulVec (angleVec (relabelConfig π P5_rep)) = eqRhs5 m0 χB0 :=
        (eqMatrix5_mulVec_iff m0 χB0 hχB_alt _).mpr hP0_mem
      have hker_eq : LinearMap.ker (eqMatrix5 m0 χB0).mulVecLin =
          classTransSpace (relabelClass π (equivClassOf P5_rep)) := by
        ext v; constructor
        · intro hv
          change (eqMatrix5 m0 χB0).mulVec v = 0 at hv
          have hv1 : v + angleVec (relabelConfig π P5_rep) ∈
              (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) := by
            rw [hW_eq, ← eqMatrix5_mulVec_iff m0 χB0 hχB_alt]
            rw [Matrix.mulVec_add, hv, hP0_eq, zero_add]
          have hv0 : angleVec (relabelConfig π P5_rep) ∈
              (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) := by
            rw [hW_eq]; exact hP0_mem
          unfold classTransSpace
          rw [← direction_affineSpan ℝ]
          simpa [classAffineHull] using AffineSubspace.vsub_mem_direction hv1 hv0
        · intro hv
          unfold classTransSpace at hv
          rw [← direction_affineSpan ℝ] at hv
          have hv0 : angleVec (relabelConfig π P5_rep) ∈
              (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) := by
            rw [hW_eq]; exact hP0_mem
          have hv1 : v + angleVec (relabelConfig π P5_rep) ∈
              (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) :=
            AffineSubspace.vadd_mem_of_mem_direction hv hv0
          rw [hW_eq, ← eqMatrix5_mulVec_iff m0 χB0 hχB_alt] at hv1
          show (eqMatrix5 m0 χB0).mulVec v = 0
          have hsub : v = (v + angleVec (relabelConfig π P5_rep)) - angleVec (relabelConfig π P5_rep) := by abel
          rw [hsub, Matrix.mulVec_sub, hv1, hP0_eq, sub_self]
      have hrn : Matrix.rank (eqMatrix5 m0 χB0) +
          Module.finrank ℝ (LinearMap.ker (eqMatrix5 m0 χB0).mulVecLin) = 30 := by
        have h := LinearMap.finrank_range_add_finrank_ker (eqMatrix5 m0 χB0).mulVecLin
        rw [Module.finrank_fintype_fun_eq_card, card_slot_5] at h
        exact h
      rw [hker_eq, hfin17] at hrn; omega
    have hrot_span : classTransSpace (relabelClass π (equivClassOf P5_rep)) =
        Submodule.span ℝ { v | ∃ χ ∈ classChirotopes (relabelClass π (equivClassOf P5_rep)),
          ∃ a b : Fin 5, a ≠ b ∧ v = edgeRotVec χ a b } := by
      have hrot_perm : ∀ (χ : Fin 5 → Fin 5 → Fin 5 → ℤ) (a b : Fin 5),
          permAngleVec π (edgeRotVec χ a b) =
          edgeRotVec (fun i j k => χ (π.symm i) (π.symm j) (π.symm k)) (π a) (π b) := by
        intro χ a b; funext s
        have h1 := fun h => s.hnode_ne_p1 (π.symm.injective h)
        have h2 := fun h => s.hnode_ne_p2 (π.symm.injective h)
        have h3 := fun h => (ne_of_lt s.hp1_lt_p2) (π.symm.injective h)
        have hp12 : s.p1 ≠ s.p2 := ne_of_lt s.hp1_lt_p2
        have hnp1 := s.hnode_ne_p1
        have hnp2 := s.hnode_ne_p2
        change slotVal (edgeRotVec χ a b) (π.symm s.node) (π.symm s.p1) (π.symm s.p2) = _
        rcases lt_trichotomy (π.symm s.p1) (π.symm s.p2) with hlt | heq | hgt
        · rw [slotVal_eq_of_lt _ h1 h2 hlt]; unfold edgeRotVec
          simp [Equiv.symm_apply_eq, π.injective.eq_iff]
        · exact absurd heq h3
        · rw [slotVal_eq_of_gt _ h1 h2 hgt]; unfold edgeRotVec
          simp only [Equiv.symm_apply_eq, π.injective.eq_iff, Equiv.symm_apply_apply]
          split_ifs <;> first | rfl | (exfalso; simp_all)
      rw [htr_map, E0_affineHull_and_rotSpan.2.2.2, Submodule.map_span]
      congr 1; ext v; constructor
      · rintro ⟨_, ⟨χ, ⟨R, hR, rfl⟩, a, b, hab, rfl⟩, rfl⟩
        exact ⟨chirotopeOf (relabelConfig π R), ⟨relabelConfig π R, ⟨R, hR, rfl⟩, rfl⟩,
          π a, π b, fun h => hab (π.injective h), hrot_perm (chirotopeOf R) a b⟩
      · rintro ⟨χ, ⟨_, ⟨R, hR, rfl⟩, rfl⟩, a, b, hab, rfl⟩
        refine ⟨edgeRotVec (chirotopeOf R) (π.symm a) (π.symm b),
          ⟨chirotopeOf R, ⟨R, hR, rfl⟩, π.symm a, π.symm b, fun h => hab (π.symm.injective h), rfl⟩, ?_⟩
        have hch : (fun i j k => chirotopeOf R (π.symm i) (π.symm j) (π.symm k)) =
            chirotopeOf (relabelConfig π R) := by
          funext i j k; exact (relabelConfig_chirotope π R i j k).symm
        simpa [hch] using hrot_perm (chirotopeOf R) (π.symm a) (π.symm b)
    -- Exists unique m
    have hex_m : ∃! m : Fin 5, ∃ χ_B : Fin 5 → Fin 5 → Fin 5 → ℤ,
        (∃ P ∈ relabelClass π (equivClassOf P5_rep),
          ∀ i j k : Fin 5, i ≠ m → j ≠ m → k ≠ m → χ_B i j k = chirotopeOf P i j k) ∧
        (∀ P ∈ relabelClass π (equivClassOf P5_rep),
          ∀ i j k : Fin 5, i ≠ m → j ≠ m → k ≠ m → chirotopeOf P i j k = χ_B i j k) ∧
        (∀ i j : Fin 5, i ≠ m → j ≠ m → i ≠ j →
          (∃ P ∈ relabelClass π (equivClassOf P5_rep), chirotopeOf P m i j = 1) ∧
          (∃ Q ∈ relabelClass π (equivClassOf P5_rep), chirotopeOf Q m i j = -1)) ∧
        (∀ P ∈ relabelClass π (equivClassOf P5_rep), hullSize (fun r : Fin 4 =>
          P (if r.val < m.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩)) = 4) ∧
        (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) = W_class5 m χ_B ∧
        Matrix.rank (eqMatrix5 m χ_B) = 13 ∧
        Module.finrank ℝ (classTransSpace (relabelClass π (equivClassOf P5_rep))) = 17 ∧
        classTransSpace (relabelClass π (equivClassOf P5_rep)) = Submodule.span ℝ
          { v | ∃ χ ∈ classChirotopes (relabelClass π (equivClassOf P5_rep)),
            ∃ a b : Fin 5, a ≠ b ∧ v = edgeRotVec χ a b } := by
      refine ⟨m0, ⟨χB0, ?_, ?_, ?_, ?_, hW_eq, hrank13, hfin17, hrot_span⟩, ?_⟩
      · exact ⟨relabelConfig π P5_rep, ⟨P5_rep, ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩, rfl⟩,
          fun _ _ _ _ _ _ => rfl⟩
      · rintro _ ⟨R, hR, rfl⟩ i j k hi hj hk
        exact hE0_agree R hR (π.symm i) (π.symm j) (π.symm k)
          (fun h => hi (by simpa [m0] using congrArg π h))
          (fun h => hj (by simpa [m0] using congrArg π h))
          (fun h => hk (by simpa [m0] using congrArg π h))
      · intro i j hi hj hij
        have hpm := E0_fibre_dec.2.2.2.2.1 (π.symm i) (π.symm j)
          (fun h => hi (by simpa [m0] using congrArg π h))
          (fun h => hj (by simpa [m0] using congrArg π h))
          (fun h => hij (π.symm.injective h))
        rcases hpm with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨⟨relabelConfig π (E5_wit a), ⟨E5_wit a, E0_wit_mem a, rfl⟩, ?_⟩,
                ⟨relabelConfig π (E5_wit b), ⟨E5_wit b, E0_wit_mem b, rfl⟩, ?_⟩⟩
        · change chirotopeOf (E5_wit a) (π.symm (π 4)) (π.symm i) (π.symm j) = 1
          rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit a), key5Of_E5_wit]; exact ha
        · change chirotopeOf (E5_wit b) (π.symm (π 4)) (π.symm i) (π.symm j) = -1
          rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit b), key5Of_E5_wit]; exact hb
      · rintro _ ⟨R, hR, rfl⟩
        -- The 4 remaining points are a relabelling of R|_{0,1,2,3}, which has chirotope k_conv4 (hull 4)!
        let emb : Fin 4 → Fin 5 := fun r => if r.val < m0.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro r1 r2 h; dsimp only [emb] at h; split_ifs at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega
        have hemb_ne : ∀ r : Fin 4, emb r ≠ m0 := by
          intro r; dsimp only [emb]; split_ifs <;> simp [Fin.ext_iff] <;> omega
        let Q4 : Fin 4 → Pt2 := fun r => relabelConfig π R (emb r)
        have hQ4 : IsConfig Q4 := isConfig_comp (relabelConfig_isConfig π hR.1) hemb_inj
        -- Build σ : Equiv.Perm (Fin 4) with π.symm (emb r) = ⟨(σ r).val, _⟩
        have hlt4 : ∀ r : Fin 4, (π.symm (emb r)).val < 4 := by
          intro r
          have hne4 : π.symm (emb r) ≠ 4 := fun h => hemb_ne r (by simpa [m0] using congrArg π h)
          have := (π.symm (emb r)).isLt; omega
        let f4 : Fin 4 → Fin 4 := fun r => ⟨(π.symm (emb r)).val, hlt4 r⟩
        have hf4_inj : Function.Injective f4 := fun r1 r2 h =>
          hemb_inj (π.symm.injective (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
        let σ : Equiv.Perm (Fin 4) := (Equiv.ofBijective f4 (Finite.injective_iff_bijective.mp hf4_inj)).symm
        have hQ4_eq : Q4 = relabelConfig σ (fun r : Fin 4 => R ⟨r.val, by omega⟩) := by
          funext r; dsimp only [Q4, relabelConfig, σ]; congr 1
        have hR4_cfg : IsConfig (fun r : Fin 4 => R ⟨r.val, by omega⟩) :=
          isConfig_comp hR.1 (emb := Fin.castSucc) (Fin.castSucc_injective 4)
        change hullSize Q4 = 4
        rw [hQ4_eq, hullSize_relabel σ hR4_cfg]
        have hR4_key : key4Of (fun r : Fin 4 => R ⟨r.val, by omega⟩) = k_conv4 := by
          have hrad := ((sameRadialSystem_iff_radKey5 isConfig_P5_rep hR.1).mp hR.2).symm
          rw [key5Of_P5_rep] at hrad
          have hres : restrict5to4 (key5Of R) = k_conv4 := by
            rcases (E0_fibre_dec.1 (key5Of R) (valid5_key5Of hR.1)).mp hrad with h | h | h | h <;> rw [h]
            · exact E0_fibre_dec.2.2.2.1 0
            · exact E0_fibre_dec.2.2.2.1 1
            · exact E0_fibre_dec.2.2.2.1 2
            · exact E0_fibre_dec.2.2.2.1 3
          have heq4 : key4Of (fun r : Fin 4 => R ⟨r.val, by omega⟩) = restrict5to4 (key5Of R) := by
            funext idx; fin_cases idx
            · change decide (chirotopeOf R 0 1 2 = 1) = key5Bit (key5Of R) (0 : Fin 10).val
              unfold key5Of; rw [key5Bit_packKey5]; rfl
            · change decide (chirotopeOf R 0 1 3 = 1) = key5Bit (key5Of R) (1 : Fin 10).val
              unfold key5Of; rw [key5Bit_packKey5]; rfl
            · change decide (chirotopeOf R 0 2 3 = 1) = key5Bit (key5Of R) (3 : Fin 10).val
              unfold key5Of; rw [key5Bit_packKey5]; rfl
            · change decide (chirotopeOf R 1 2 3 = 1) = key5Bit (key5Of R) (6 : Fin 10).val
              unfold key5Of; rw [key5Bit_packKey5]; rfl
          exact heq4.trans hres
        rw [hullSize_eq_hullSizeKey4 hR4_cfg, hR4_key]
        decide
      · -- Uniqueness of m
        rintro m' ⟨χB', _, hagree', _⟩
        by_contra hne
        rcases hex2_fin5 m0 m' with ⟨x, y, hxm0, hxm', hym0, hym', hyx⟩
        have hpm := E0_fibre_dec.2.2.2.2.1 (π.symm x) (π.symm y)
          (fun h => hxm0 (by simpa [m0] using congrArg π h))
          (fun h => hym0 (by simpa [m0] using congrArg π h))
          (fun h => hyx.symm (π.symm.injective h))
        rcases hpm with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have h1 := hagree' (relabelConfig π (E5_wit a)) ⟨E5_wit a, E0_wit_mem a, rfl⟩ m0 x y
          (Ne.symm hne) hxm' hym'
        have h2 := hagree' (relabelConfig π (E5_wit b)) ⟨E5_wit b, E0_wit_mem b, rfl⟩ m0 x y
          (Ne.symm hne) hxm' hym'
        have ha' : chirotopeOf (relabelConfig π (E5_wit a)) m0 x y = 1 := by
          change chirotopeOf (E5_wit a) (π.symm (π 4)) (π.symm x) (π.symm y) = 1
          rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit a), key5Of_E5_wit]; exact ha
        have hb' : chirotopeOf (relabelConfig π (E5_wit b)) m0 x y = -1 := by
          change chirotopeOf (E5_wit b) (π.symm (π 4)) (π.symm x) (π.symm y) = -1
          rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit b), key5Of_E5_wit]; exact hb
        omega
    -- Spatial witness squarePyramid5 ∘ π⁻¹
    have hsp : ∃ π' : Equiv.Perm (Fin 5),
        relabelClass π (equivClassOf P5_rep) = relabelClass π' (equivClassOf P5_rep) ∧
        let X : Fin 5 → Pt3 := fun i => squarePyramid5 (π'.symm i)
        IsSpatialWitness X ∧
        angleVec3 X ∈ (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) ∩ SineSet 5 ∧
        ¬ IsRealizable (angleVec3 X) ∧
        (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 2)
          (Classical.decPred _) Finset.univ).card = 6 ∧
        (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 4)
          (Classical.decPred _) Finset.univ).card = 12 ∧
        (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 3)
          (Classical.decPred _) Finset.univ).card = 12 := by
      refine ⟨π, rfl, ?_⟩
      let X : Fin 5 → Pt3 := fun i => squarePyramid5 (π.symm i)
      have hX_sp : IsSpatialWitness X :=
        ⟨isSpatialWitness_squarePyramid5.1.comp π.symm.injective,
         fun i j k hij hik hjk => isSpatialWitness_squarePyramid5.2.1 (π.symm i) (π.symm j) (π.symm k)
           (fun h => hij (π.symm.injective h)) (fun h => hik (π.symm.injective h))
           (fun h => hjk (π.symm.injective h)),
         fun ⟨a, b, c, d, hne, h⟩ => isSpatialWitness_squarePyramid5.2.2
           ⟨a, b, c, d, hne, fun i => by simpa [X] using h (π i)⟩⟩
      have hX_ang : angleVec3 X = permAngleVec π (angleVec3 squarePyramid5) := by
        funext s
        change angle3 (squarePyramid5 (π.symm s.node)) (squarePyramid5 (π.symm s.p1))
          (squarePyramid5 (π.symm s.p2)) =
          slotVal (angleVec3 squarePyramid5) (π.symm s.node) (π.symm s.p1) (π.symm s.p2)
        rw [slotVal_angleVec3 squarePyramid5 (fun h => s.hnode_ne_p1 (π.symm.injective h))
          (fun h => s.hnode_ne_p2 (π.symm.injective h))
          (fun h => (ne_of_lt s.hp1_lt_p2) (π.symm.injective h))]
      have hX_mem : angleVec3 X ∈ (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) := by
        rw [haff_map, hX_ang]; exact ⟨angleVec3 squarePyramid5, angleVec3_squarePyramid5_mem_E0, rfl⟩
      have hE_is : IsEquivClass (relabelClass π (equivClassOf P5_rep)) :=
        ⟨relabelConfig π P5_rep, relabelConfig_isConfig π isConfig_P5_rep,
          relabelClass_eq_equivClassOf π isConfig_P5_rep⟩
      have hp3 := prop3_spatial_witness _ hE_is X hX_sp hX_mem
      -- Slot bijection induced by π on Slot 5
      let slotPerm : Slot 5 → Slot 5 := fun s =>
        if h : π.symm s.p1 < π.symm s.p2 then
          ⟨π.symm s.node, π.symm s.p1, π.symm s.p2, h,
           fun e => s.hnode_ne_p1 (π.symm.injective e), fun e => s.hnode_ne_p2 (π.symm.injective e)⟩
        else
          ⟨π.symm s.node, π.symm s.p2, π.symm s.p1,
           lt_of_le_of_ne (not_lt.mp h) (fun e => (ne_of_lt s.hp1_lt_p2) (π.symm.injective e.symm)),
           fun e => s.hnode_ne_p2 (π.symm.injective e), fun e => s.hnode_ne_p1 (π.symm.injective e)⟩
      have hsp_val : ∀ s : Slot 5, angleVec3 X s = angleVec3 squarePyramid5 (slotPerm s) := by
        intro s; rw [hX_ang]
        change slotVal (angleVec3 squarePyramid5) (π.symm s.node) (π.symm s.p1) (π.symm s.p2) = _
        have h1 := fun h => s.hnode_ne_p1 (π.symm.injective h)
        have h2 := fun h => s.hnode_ne_p2 (π.symm.injective h)
        by_cases hlt : π.symm s.p1 < π.symm s.p2
        · rw [slotVal_eq_of_lt _ h1 h2 hlt]; simp [slotPerm, hlt]
        · have hgt : π.symm s.p2 < π.symm s.p1 :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun e => (ne_of_lt s.hp1_lt_p2) (π.symm.injective e.symm))
          rw [slotVal_eq_of_gt _ h1 h2 hgt]; simp [slotPerm, hlt]
      have hsp_bij : Function.Bijective slotPerm := by
        refine (Finite.injective_iff_bijective).mp fun s1 s2 h => ?_
        unfold slotPerm at h
        split_ifs at h with h1 h2 h2 <;> simp only [Slot.mk.injEq] at h
        · rcases s1 with ⟨n1, a1, b1, hab1, _, _⟩; rcases s2 with ⟨n2, a2, b2, hab2, _, _⟩
          simp only at h
          have en := π.symm.injective h.1; have ea := π.symm.injective h.2.1; have eb := π.symm.injective h.2.2
          subst en; subst ea; subst eb; rfl
        · rcases s1 with ⟨n1, a1, b1, hab1, _, _⟩; rcases s2 with ⟨n2, a2, b2, hab2, _, _⟩
          simp only at h
          have ea := π.symm.injective h.2.1; have eb := π.symm.injective h.2.2
          subst ea; subst eb; exact absurd hab1 (not_lt_of_gt hab2)
        · rcases s1 with ⟨n1, a1, b1, hab1, _, _⟩; rcases s2 with ⟨n2, a2, b2, hab2, _, _⟩
          simp only at h
          have ea := π.symm.injective h.2.1; have eb := π.symm.injective h.2.2
          subst ea; subst eb; exact absurd hab1 (not_lt_of_gt hab2)
        · rcases s1 with ⟨n1, a1, b1, hab1, _, _⟩; rcases s2 with ⟨n2, a2, b2, hab2, _, _⟩
          simp only at h
          have en := π.symm.injective h.1; have ea := π.symm.injective h.2.2; have eb := π.symm.injective h.2.1
          subst en; subst ea; subst eb; rfl
      have hcnt : ∀ (v : ℝ) (k : Fin 3),
          (∀ s : Slot 5, angleVec3 squarePyramid5 s = v ↔ sqPyrSlotKind s = k) →
          (@Finset.filter (Slot 5) (fun s => angleVec3 X s = v) (Classical.decPred _) Finset.univ).card =
          (Finset.univ.filter (fun s : Slot 5 => sqPyrSlotKind s = k)).card := by
        intro v k hiff
        refine Finset.card_bij (fun s _ => slotPerm s) ?_ (fun _ _ _ _ h => hsp_bij.1 h) ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          rw [hsp_val] at hs; exact (hiff (slotPerm s)).mp hs
        · intro t ht
          rcases hsp_bij.2 t with ⟨s, rfl⟩
          refine ⟨s, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rw [hsp_val]; exact (hiff (slotPerm s)).mpr ht
      have hpi := Real.pi_pos
      have hc6 : (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 2)
          (Classical.decPred _) Finset.univ).card = 6 := by
        have hk0 : ∀ k : Fin 3, (match k with | 0 => Real.pi / 2 | 1 => Real.pi / 4 | 2 => Real.pi / 3) = Real.pi / 2 ↔ k = 0 := by
          intro k; fin_cases k <;> simp <;> linarith
        rw [hcnt _ 0 (fun s => by rw [angleVec3_squarePyramid5_kind]; exact hk0 (sqPyrSlotKind s)), sqPyrSlotKind_counts.1]
      have hc12a : (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 4)
          (Classical.decPred _) Finset.univ).card = 12 := by
        have hk1 : ∀ k : Fin 3, (match k with | 0 => Real.pi / 2 | 1 => Real.pi / 4 | 2 => Real.pi / 3) = Real.pi / 4 ↔ k = 1 := by
          intro k; fin_cases k <;> simp <;> linarith
        rw [hcnt _ 1 (fun s => by rw [angleVec3_squarePyramid5_kind]; exact hk1 (sqPyrSlotKind s)), sqPyrSlotKind_counts.2.1]
      have hc12b : (@Finset.filter (Slot 5) (fun s => angleVec3 X s = Real.pi / 3)
          (Classical.decPred _) Finset.univ).card = 12 := by
        have hk2 : ∀ k : Fin 3, (match k with | 0 => Real.pi / 2 | 1 => Real.pi / 4 | 2 => Real.pi / 3) = Real.pi / 3 ↔ k = 2 := by
          intro k; fin_cases k <;> simp <;> linarith
        rw [hcnt _ 2 (fun s => by rw [angleVec3_squarePyramid5_kind]; exact hk2 (sqPyrSlotKind s)), sqPyrSlotKind_counts.2.2]
      exact ⟨hX_sp, hp3.1, hp3.2.1, hc6, hc12a, hc12b⟩
    -- (fun _ => π/3) ∉ classAffineHull E
    have hpi3_not : (fun _ : Slot 5 => Real.pi / 3) ∉
        (classAffineHull (relabelClass π (equivClassOf P5_rep)) : Set (AngleVec 5)) := by
      rw [haff_map]
      rintro ⟨φ, hφ, heq⟩
      have hφ_eq : φ = fun _ : Slot 5 => Real.pi / 3 := by
        have h1 : φ = permAngleVec π.symm (fun _ : Slot 5 => Real.pi / 3) := by
          rw [← heq, permAngleVec_symm_eq, LinearEquiv.symm_apply_apply]
        rw [h1]; funext s
        change slotVal (fun _ : Slot 5 => Real.pi / 3) (π s.node) (π s.p1) (π s.p2) = Real.pi / 3
        have hne1 : π s.node ≠ π s.p1 := fun h => s.hnode_ne_p1 (π.injective h)
        have hne2 : π s.node ≠ π s.p2 := fun h => s.hnode_ne_p2 (π.injective h)
        rcases lt_trichotomy (π s.p1) (π s.p2) with hlt | heq' | hgt
        · rw [slotVal_eq_of_lt _ hne1 hne2 hlt]
        · exact absurd heq' (fun h => (ne_of_lt s.hp1_lt_p2) (π.injective h))
        · rw [slotVal_eq_of_gt _ hne1 hne2 hgt]
      rw [hφ_eq] at hφ
      exact pi_div_three_not_mem_E0 hφ
    exact ⟨hcard4, hhull3, hex_m, hsp, hpi3_not⟩
  -- 6. Bijection with (m, χ_B)
  have hbij_mB : ∀ m : Fin 5, ∀ χ_B : Fin 4 → Fin 4 → Fin 4 → ℤ,
      (∃ Q : Fin 4 → Pt2, IsConfig Q ∧ hullSize Q = 4 ∧ chirotopeOf Q = χ_B) →
      ∃! E : Set (Fin 5 → Pt2), E ∈ EquivClasses 5 ∧ ¬ IsSingleChirotope E ∧
        ∀ P ∈ E, ∀ i j k : Fin 4,
          let emb : Fin 4 → Fin 5 :=
            fun r => if r.val < m.val then ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ else ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
          chirotopeOf P (emb i) (emb j) (emb k) = χ_B i j k := by
    rintro m χ_B ⟨Q, hQ, hhQ4, rfl⟩
    have hhQ4k : hullSizeKey4 (key4Of Q) = 4 := by rw [← hullSize_eq_hullSizeKey4 hQ, hhQ4]
    rcases conv4_S4_transitive (key4Of Q) (validP4_4_key4Of hQ) hhQ4k with ⟨π4, hπ4⟩
    let emb : Fin 4 → Fin 5 := fun r => if r.val < m.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro r1 r2 h; dsimp only [emb] at h; split_ifs at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega
    have hemb_ne : ∀ r : Fin 4, emb r ≠ m := by
      intro r; dsimp only [emb]; split_ifs <;> simp [Fin.ext_iff] <;> omega
    -- Build π : Equiv.Perm (Fin 5) sending r < 4 ↦ emb (π4 r) and 4 ↦ m
    let f : Fin 5 → Fin 5 := fun i => if h : i.val < 4 then emb (π4 ⟨i.val, h⟩) else m
    have hf_inj : Function.Injective f := by
      intro a b h; dsimp only [f] at h
      split_ifs at h with ha hb hb
      · exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (π4.injective (hemb_inj h)))
      · exact absurd h (hemb_ne _)
      · exact absurd h.symm (hemb_ne _)
      · exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hπ_emb : ∀ r : Fin 4, π.symm (emb r) = ⟨(π4.symm r).val, by omega⟩ := by
      intro r; apply π.injective
      rw [Equiv.apply_symm_apply]
      change emb r = f ⟨(π4.symm r).val, by omega⟩
      simp [f]
    have hπ4_eq : π 4 = m := by change f 4 = m; simp [f]
    have hE_mem : relabelClass π (equivClassOf P5_rep) ∈ EquivClasses 5 ∧
        ¬ IsSingleChirotope (relabelClass π (equivClassOf P5_rep)) := by
      have : relabelClass π (equivClassOf P5_rep) ∈ { E ∈ EquivClasses 5 | ¬ IsSingleChirotope E } := by
        rw [horbit_eq]; exact ⟨π, rfl⟩
      exact this
    have hagree : ∀ P ∈ relabelClass π (equivClassOf P5_rep), ∀ i j k : Fin 4,
        chirotopeOf P (emb i) (emb j) (emb k) = chirotopeOf Q i j k := by
      rintro _ ⟨R, hR, rfl⟩ i j k
      change chirotopeOf R (π.symm (emb i)) (π.symm (emb j)) (π.symm (emb k)) = chirotopeOf Q i j k
      rw [hπ_emb i, hπ_emb j, hπ_emb k]
      have hrad := ((sameRadialSystem_iff_radKey5 isConfig_P5_rep hR.1).mp hR.2).symm
      rw [key5Of_P5_rep] at hrad
      have hmem := (E0_fibre_dec.1 (key5Of R) (valid5_key5Of hR.1)).mp hrad
      rw [← chiOfKey5_key5Of hR.1, ← chiOfKey4_key4Of hQ, ← hπ4]
      have hrel4 : ∀ (σ : Equiv.Perm (Fin 4)) (a b c : Fin 4),
          chiOfKey4 (relabelKey4 σ k_conv4) a b c = chiOfKey4 k_conv4 (σ.symm a) (σ.symm b) (σ.symm c) := by
        decide
      rw [hrel4]
      rcases hmem with h | h | h | h <;> rw [h]
      · exact E5_witKey_restrict4 0 (π4.symm i) (π4.symm j) (π4.symm k)
      · exact E5_witKey_restrict4 1 (π4.symm i) (π4.symm j) (π4.symm k)
      · exact E5_witKey_restrict4 2 (π4.symm i) (π4.symm j) (π4.symm k)
      · exact E5_witKey_restrict4 3 (π4.symm i) (π4.symm j) (π4.symm k)
    refine ⟨relabelClass π (equivClassOf P5_rep), ⟨hE_mem.1, hE_mem.2, hagree⟩, ?_⟩
    -- Uniqueness: any E' with same (m, chirotopeOf Q) equals relabelClass π E₀
    rintro E' ⟨hE', hns', hagree'⟩
    have hmem' : E' ∈ { E | ∃ σ : Equiv.Perm (Fin 5), E = relabelClass σ (equivClassOf P5_rep) } := by
      rw [← horbit_eq]; exact ⟨hE', hns'⟩
    rcases hmem' with ⟨σ, rfl⟩
    -- First show σ 4 = m (otherwise m cannot be invariant on E'!)
    have hσ4 : σ 4 = m := by
      by_contra hne
      have hex_xy : ∃ x y : Fin 4, emb x ≠ σ 4 ∧ emb y ≠ σ 4 ∧ y ≠ x := by
        have hlt : (Finset.univ.filter fun x : Fin 4 => emb x = σ 4).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb =>
            hemb_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hcomp : 1 < (Finset.univ.filter fun x : Fin 4 => emb x ≠ σ 4).card := by
          have hsum : (Finset.univ.filter fun x : Fin 4 => emb x ≠ σ 4).card +
              (Finset.univ.filter fun x : Fin 4 => emb x = σ 4).card = 4 := by
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
            have hun : (Finset.univ.filter fun x : Fin 4 => emb x ≠ σ 4) ∪
                (Finset.univ.filter fun x : Fin 4 => emb x = σ 4) = Finset.univ := by
              ext x; by_cases h : emb x = σ 4 <;> simp [h]
            rw [hun, Finset.card_univ, Fintype.card_fin]
          omega
        rcases Finset.one_lt_card.mp hcomp with ⟨x, hx, y, hy, hxy⟩
        exact ⟨x, y, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, hxy.symm⟩
      rcases hex_xy with ⟨x, y, hxm, hym, hyx⟩
      have hex3 : ∃ z : Fin 4, emb z = σ 4 := by
        by_cases hlt : (σ 4).val < m.val
        · exact ⟨⟨(σ 4).val, by omega⟩, by dsimp [emb]; simp [hlt]⟩
        · have hgt : m.val < (σ 4).val := by
            have : (σ 4).val ≠ m.val := fun h => hne (Fin.ext h); omega
          refine ⟨⟨(σ 4).val - 1, by omega⟩, ?_⟩
          dsimp [emb]; have hn : ¬ ((σ 4).val - 1 < m.val) := by omega
          simp [hn]; exact Fin.ext (by dsimp only; omega)
      rcases hex3 with ⟨z, hz⟩
      have hpm := E0_fibre_dec.2.2.2.2.1 (σ.symm (emb x)) (σ.symm (emb y))
        (fun h => hxm (by simpa using congrArg σ h))
        (fun h => hym (by simpa using congrArg σ h))
        (fun h => hyx.symm (hemb_inj (σ.symm.injective h)))
      rcases hpm with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have h1 : chirotopeOf (relabelConfig σ (E5_wit a)) (emb z) (emb x) (emb y) = chirotopeOf Q z x y :=
        hagree' (relabelConfig σ (E5_wit a)) ⟨E5_wit a, E0_wit_mem a, rfl⟩ z x y
      have h2 : chirotopeOf (relabelConfig σ (E5_wit b)) (emb z) (emb x) (emb y) = chirotopeOf Q z x y :=
        hagree' (relabelConfig σ (E5_wit b)) ⟨E5_wit b, E0_wit_mem b, rfl⟩ z x y
      have ha' : chirotopeOf (relabelConfig σ (E5_wit a)) (emb z) (emb x) (emb y) = 1 := by
        rw [hz]; change chirotopeOf (E5_wit a) (σ.symm (σ 4)) (σ.symm (emb x)) (σ.symm (emb y)) = 1
        rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit a), key5Of_E5_wit]; exact ha
      have hb' : chirotopeOf (relabelConfig σ (E5_wit b)) (emb z) (emb x) (emb y) = -1 := by
        rw [hz]; change chirotopeOf (E5_wit b) (σ.symm (σ 4)) (σ.symm (emb x)) (σ.symm (emb y)) = -1
        rw [Equiv.symm_apply_apply, ← chiOfKey5_key5Of (isConfig_E5_wit b), key5Of_E5_wit]; exact hb
      omega
    -- Now τ := π.symm * σ fixes 4 and preserves k_conv4 on {0,1,2,3}, so relabelClass τ E₀ = E₀!
    let τ : Equiv.Perm (Fin 5) := π.symm * σ
    have hτ4 : τ 4 = 4 := by simp [τ, hσ4, ← hπ4_eq]
    have hτ_lt : ∀ r : Fin 4, (τ ⟨r.val, by omega⟩).val < 4 := by
      intro r
      have hne4 : τ ⟨r.val, by omega⟩ ≠ 4 := fun h => by
        have := τ.injective (h.trans hτ4.symm); simp [Fin.ext_iff] at this; omega
      have := (τ ⟨r.val, by omega⟩).isLt; omega
    let f4 : Fin 4 → Fin 4 := fun r => ⟨(τ ⟨r.val, by omega⟩).val, hτ_lt r⟩
    have hf4_inj : Function.Injective f4 := fun a b h =>
      Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (τ.injective (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))))
    let τ4 : Equiv.Perm (Fin 4) := Equiv.ofBijective f4 (Finite.injective_iff_bijective.mp hf4_inj)
    have hτ_eq : τ = liftPerm45 τ4 := by
      ext i; by_cases hi : i.val < 4
      · simp [liftPerm45, hi, τ4, f4]
      · have hi4 : i = 4 := Fin.ext (by omega); subst hi4; simp [liftPerm45, hτ4]
    have hτ4_stab : relabelKey4 τ4 k_conv4 = k_conv4 := by
      have hagree_τ : ∀ a b c : Fin 4,
          chirotopeOf P5_rep (τ.symm ⟨a.val, by omega⟩) (τ.symm ⟨b.val, by omega⟩) (τ.symm ⟨c.val, by omega⟩) =
          chirotopeOf P5_rep ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ := by
        intro a b c
        have h1 := hagree' (relabelConfig σ P5_rep)
          ⟨P5_rep, ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩, rfl⟩ (π4 a) (π4 b) (π4 c)
        have h2 := hagree (relabelConfig π P5_rep)
          ⟨P5_rep, ⟨isConfig_P5_rep, sameRadialSystem_refl P5_rep⟩, rfl⟩ (π4 a) (π4 b) (π4 c)
        have heq := h1.trans h2.symm
        change chirotopeOf P5_rep (σ.symm (emb (π4 a))) (σ.symm (emb (π4 b))) (σ.symm (emb (π4 c))) =
          chirotopeOf P5_rep (π.symm (emb (π4 a))) (π.symm (emb (π4 b))) (π.symm (emb (π4 c))) at heq
        have hpe : ∀ r : Fin 4, π ⟨r.val, by omega⟩ = emb (π4 r) := by
          intro r; change f ⟨r.val, by omega⟩ = emb (π4 r); simp [f]
        have hτs : ∀ r : Fin 4, τ.symm ⟨r.val, by omega⟩ = σ.symm (emb (π4 r)) := by
          intro r
          rw [Equiv.symm_apply_eq]; dsimp only [τ]
          rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, ← hpe r, Equiv.symm_apply_apply]
        have hps : ∀ r : Fin 4, π.symm (emb (π4 r)) = ⟨r.val, by omega⟩ := by
          intro r; rw [← hpe r, Equiv.symm_apply_apply]
        rw [← hτs a, ← hτs b, ← hτs c, hps a, hps b, hps c] at heq
        exact heq
      apply chiOfKey4_injective; funext a b c
      have hrel4 : ∀ (u : Equiv.Perm (Fin 4)) (x y z : Fin 4),
          chiOfKey4 (relabelKey4 u k_conv4) x y z = chiOfKey4 k_conv4 (u.symm x) (u.symm y) (u.symm z) := by
        decide
      rw [hrel4]
      have hτs4 : ∀ x : Fin 4, τ.symm ⟨x.val, by omega⟩ = ⟨(τ4.symm x).val, by omega⟩ := by
        intro x; rw [hτ_eq]; simp [liftPerm45]
      have hbase5 : ∀ x y z : Fin 4,
          chiOfKey4 k_conv4 x y z = chirotopeOf P5_rep ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ⟨z.val, by omega⟩ := by
        intro x y z
        rw [← chiOfKey5_key5Of isConfig_P5_rep, key5Of_P5_rep]
        exact (E5_witKey_restrict4 0 x y z).symm
      rw [hbase5, hbase5, ← hτs4 a, ← hτs4 b, ← hτs4 c]
      exact hagree_τ a b c
    have hτ_rad : radKey5 (relabelKey5 τ k5_P5_rep) = radKey5 k5_P5_rep := by
      rw [hτ_eq]; exact E0_base_rot_stabilizer τ4 hτ4_stab
    have hE0_fix : relabelClass τ (equivClassOf P5_rep) = equivClassOf P5_rep := by
      rw [relabelClass_eq_equivClassOf τ isConfig_P5_rep,
        equivClassOf_eq_iff (relabelConfig_isConfig τ isConfig_P5_rep) isConfig_P5_rep,
        sameRadialSystem_iff_radKey5 (relabelConfig_isConfig τ isConfig_P5_rep) isConfig_P5_rep,
        key5Of_relabel isConfig_P5_rep, key5Of_P5_rep]
      exact hτ_rad
    have hσ_eq : σ = π * τ := by dsimp only [τ]; ext i; simp
    rw [hσ_eq]
    have hsymm_pt : ∀ i : Fin 5, (π * τ).symm i = τ.symm (π.symm i) := fun i => by
      rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
    have hcomp_cls : relabelClass (π * τ) (equivClassOf P5_rep) =
        relabelClass π (relabelClass τ (equivClassOf P5_rep)) := by
      ext R; constructor
      · rintro ⟨Q, hQ, rfl⟩
        exact ⟨relabelConfig τ Q, ⟨Q, hQ, rfl⟩, by funext i; simp [relabelConfig, hsymm_pt]⟩
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        exact ⟨Q, hQ, by funext i; simp [relabelConfig, hsymm_pt]⟩
    rw [hcomp_cls, hE0_fix]
  -- 7. Full equivalence at N = 5
  have hequiv5 : ∀ E ∈ EquivClasses 5,
      (ClassConj1 E ↔ ClassConj2 E) ∧
      (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P) := by
    intro E hE
    rcases hE with ⟨P0, hP0, rfl⟩
    by_cases hs : IsSingleChirotope (equivClassOf P0)
    · have h4 : 4 ≤ hullSize P0 := (hsingle_iff_hull P0 hP0).mp hs
      have h6 := (theorem6_hull_ge_four (by decide) (equivClassOf P0) ⟨P0, hP0, rfl⟩).1
        ⟨P0, ⟨hP0, sameRadialSystem_refl P0⟩, h4⟩
      exact ⟨⟨fun _ => h6.2.2.2.1, fun _ => h6.2.2.1⟩,
        ⟨fun _ => hs, fun _ => h6.2.2.2.1⟩,
        ⟨fun _ P hP => by rw [← hhull_const hP0 hP.1 hP.2]; exact h4, fun _ => hs⟩⟩
    · have hmp := hmulti_props (equivClassOf P0) ⟨P0, hP0, rfl⟩ hs
      rcases hmp.2.2.2.1 with ⟨π, hEq, hsp, hmem_sp, hnot_real, _⟩
      have hnc1 : ¬ ClassConj1 (equivClassOf P0) := fun hc1 => hnot_real (hc1 _ hmem_sp.1 hmem_sp.2)
      have hnc2 : ¬ ClassConj2 (equivClassOf P0) := fun hc2 => by
        have hmem_img : angleVec3 (fun i => squarePyramid5 (π.symm i)) ∈ angleImage (equivClassOf P0) := by
          rw [← hc2]; exact hmem_sp
        rcases hmem_img with ⟨Q, hQE, hQa⟩
        exact hnot_real ⟨Q, hQE.1, hQa⟩
      exact ⟨⟨fun h => absurd h hnc1, fun h => absurd h hnc2⟩,
        ⟨fun h => absurd h hnc2, fun h => absurd h hs⟩,
        ⟨fun h => absurd h hs, fun hall => by
          have h1 := hall P0 ⟨hP0, sameRadialSystem_refl P0⟩
          have h3 := hmp.2.1 P0 ⟨hP0, sameRadialSystem_refl P0⟩; omega⟩⟩
  exact ⟨hreal264, heq174, hsingle144, hhull4_120, hhull5_24, hmulti30,
    isConfig_P5_rep, horbit_eq, hmulti_props, hbij_mB, hequiv5⟩

/-- Every multi-chirotope class at `N = 5` has a one-edge-flip pair (needed for Corollary 16). -/
theorem N5_multi_hasOneEdgeFlip {E : Set (Fin 5 → Pt2)} (hE : E ∈ EquivClasses 5)
    (hns : ¬ IsSingleChirotope E) : HasOneEdgeFlip E := by
  have h5 := theorem5_classification_N5
  have hmem : E ∈ { E | ∃ π : Equiv.Perm (Fin 5), E = relabelClass π (equivClassOf P5_rep) } := by
    rw [← h5.2.2.2.2.2.2.2.1]; exact ⟨hE, hns⟩
  rcases hmem with ⟨π, rfl⟩
  exact (hasOneEdgeFlip_relabel_iff π (equivClassOf P5_rep)).mpr E0_hasOneEdgeFlip

/-- **C14 (Proposition 7, parabola chains, all `N ≥ 4`).** -/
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
     (classChirotopes (equivClassOf (parabolaChain 4 ⟨0, Nat.zero_lt_succ 3⟩))).ncard = 4) := by
  have hgen := prop10_parabola_chains_general
  have h4 := prop10_link_N4
  have h5_gen := hgen 4 (by omega)
  have hP0 := (h5_gen.1 ⟨0, by omega⟩).1
  have hE5_mem : equivClassOf (parabolaChain 4 ⟨0, by omega⟩) ∈ EquivClasses 5 := ⟨_, hP0, rfl⟩
  have h5 := theorem5_classification_N5
  have hns : ¬ IsSingleChirotope (equivClassOf (parabolaChain 4 ⟨0, by omega⟩)) := by
    intro hs
    have h4le := ((h5.2.2.2.2.2.2.2.2.2.2 _ hE5_mem).2.2.mp hs) _ ⟨hP0, sameRadialSystem_refl _⟩
    have hh3 := (h5_gen.1 ⟨0, by omega⟩).2.1
    omega
  have hcard4 := (h5.2.2.2.2.2.2.2.2.1 _ hE5_mem hns).1
  exact ⟨hgen, h4, hE5_mem, hns, hcard4⟩

end PlanarAngleClass
