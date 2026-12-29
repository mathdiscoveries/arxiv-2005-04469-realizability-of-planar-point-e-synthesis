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
public import PlanarAngleClass.ClassN4
public import PlanarAngleClass.ClassN5
public import PlanarAngleClass.Pinwheel

/-!
# Exact Classification at `N = 6` (`C15`), Propositions 12 & 13 (`C11`, `C12`),
# Corollary 16 (`C18`), and Main Classification (`C1`)

Pure-kernel orbit-stabilizer + radial-fibre double-counting proof for `N = 6`:
- `N = 5 → N = 6` pruned `(P4) + (GP3)` completeness (`140` survivors → `16` integer seeds `seed6Int`).
- Vertex-invariant global invariant separating all `16` `S₆ × ℤ₂`-orbits.
- Edge-split-pruned stabilizer DFS (`770` total nodes across all `16` seeds) ⇒ `11,904` chirotopes.
- Pruned bitmask radial-fibre DFS (`2,998` total nodes across all `16` seeds) + double-counting
  ⇒ `9,048` equivalency classes (`7,344` size 1, `840` size 2, `720` size 3, `144` size 5;
  `1,584` multi with one-edge flip, `120` flip-free = `symmOrbitClass E_pin`).
- `prop7_N6_triangular_single` (`C11`), `prop8_insertion_all_N_ge_6` (`C12`) via parabolic-arc
  general-position insertion, `theorem12_classification_N6` (`C15`), `corollary11_summary` (`C18`),
  and `main_classification_4_to_6` (`C1`).
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. `Key6` Bitmask Toolkit & `S₆ × ℤ₂` Group Action -/

abbrev Key6 := Fin 1048576

def tri6List : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
  ![(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3),
    (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
    (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
    (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5)]

def key6Bit (m : ℕ) (t : ℕ) : Bool := ((m >>> t) &&& 1) == 1

def packKey6 (f : Fin 20 → Bool) : Key6 :=
  ⟨(List.finRange 20).foldl (fun acc t => if f t then acc ||| (1 <<< t.val) else acc) 0, by
    have hlt : ∀ (l : List (Fin 20)) (a : ℕ), a < 2 ^ 20 →
        l.foldl (fun acc t => if f t then acc ||| (1 <<< t.val) else acc) a < 2 ^ 20 := by
      intro l; induction l with
      | nil => intro a ha; exact ha
      | cons x xs ih =>
        intro a ha
        simp only [List.foldl_cons]
        apply ih
        by_cases hfx : f x = true
        · simp only [hfx, ↓reduceIte]
          have h1 : 1 <<< x.val < 2 ^ 20 := by
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by decide) x.isLt
          exact Nat.or_lt_two_pow ha h1
        · simp only [hfx, ↓reduceIte]; exact ha
    exact hlt (List.finRange 20) 0 (by decide)⟩

theorem testBit_packKey6 (f : Fin 20 → Bool) (t : Fin 20) :
    (packKey6 f).val.testBit t.val = f t := by
  have hgen : ∀ (l : List (Fin 20)) (a : ℕ),
      (l.foldl (fun acc x => if f x then acc ||| (1 <<< x.val) else acc) a).testBit t.val =
      (a.testBit t.val || (l.any fun x => decide (x = t) && f x)) := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.any_cons, ih]
      cases hfx : f x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
      · simp only [↓reduceIte, Bool.and_true, Nat.testBit_or,
          show (1 <<< x.val) = 2 ^ x.val by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow]
        by_cases hxt : x = t
        · subst hxt; simp
        · have hne : x.val ≠ t.val := fun h => hxt (Fin.ext h)
          simp [hxt, hne]
  unfold packKey6; dsimp only
  rw [hgen, Nat.zero_testBit, Bool.false_or]
  cases hft : f t
  · rw [Bool.eq_false_iff]; intro h
    rcases List.any_eq_true.mp h with ⟨x, _, hx⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [hx.1, hft] at hx; exact Bool.false_ne_true hx.2
  · exact List.any_eq_true.mpr ⟨t, List.mem_finRange t, by simp [hft]⟩

theorem key6Bit_eq_testBit (m t : ℕ) : key6Bit m t = m.testBit t := by
  unfold key6Bit Nat.testBit
  have h1 : (m >>> t) &&& 1 = (m >>> t) % 2 := by
    rw [Nat.and_one_is_mod]
  rw [h1]
  have hmod : (m >>> t) % 2 = 0 ∨ (m >>> t) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmod with h | h <;> simp [h]

theorem key6Bit_packKey6 (f : Fin 20 → Bool) (t : Fin 20) :
    key6Bit (packKey6 f).val t.val = f t := by
  rw [key6Bit_eq_testBit, testBit_packKey6]

private theorem altSign_eq_of_lt {N : ℕ} {f g : Fin N → Fin N → Fin N → ℤ}
    (hf : IsAltSign f) (hg : IsAltSign g)
    (hinc : ∀ a b c : Fin N, a < b → b < c → f a b c = g a b c) :
    ∀ a b c : Fin N, f a b c = g a b c := by
  intro a b c
  by_cases hab : a = b
  · subst hab; rw [hf.eq_zero_of_eq12, hg.eq_zero_of_eq12]
  by_cases hac : a = c
  · subst hac; rw [hf.eq_zero_of_eq13, hg.eq_zero_of_eq13]
  by_cases hbc : b = c
  · subst hbc; rw [hf.eq_zero_of_eq23, hg.eq_zero_of_eq23]
  rcases lt_trichotomy a b with h1 | h1 | h1
  · rcases lt_trichotomy b c with h2 | h2 | h2
    · exact hinc a b c h1 h2
    · exact absurd h2 hbc
    · rcases lt_trichotomy a c with h3 | h3 | h3
      · rw [hf.2.2 a c b, hg.2.2 a c b, hinc a c b h3 h2]
      · exact absurd h3 hac
      · rw [hf.cyc c a b, hg.cyc c a b, hinc c a b h3 h1]
  · exact absurd h1 hab
  · rcases lt_trichotomy a c with h2 | h2 | h2
    · rw [hf.2.1 b a c, hg.2.1 b a c, hinc b a c h1 h2]
    · exact absurd h2 hac
    · rcases lt_trichotomy b c with h3 | h3 | h3
      · rw [← hf.cyc a b c, ← hg.cyc a b c, hinc b c a h3 h2]
      · exact absurd h3 hbc
      · rw [hf.2.1 b a c, hg.2.1 b a c, hf.cyc c b a, hg.cyc c b a, hinc c b a h3 h1]

private theorem tri6_roundtrip (a b c : Fin 6) (hab : a < b) (hbc : b < c) :
    triIdx6 a b c < 20 ∧ ∃ t : Fin 20, t.val = triIdx6 a b c ∧ tri6List t = (a, b, c) := by
  have hb : ((List.finRange 6).all fun x => (List.finRange 6).all fun y => (List.finRange 6).all fun z =>
      if !(x < y) || !(y < z) then true
      else decide (triIdx6 x y z < 20) &&
           ((List.finRange 20).any fun t => t.val == triIdx6 x y z && tri6List t == (x, y, z))) = true := by decide
  rw [List.all_eq_true] at hb
  have h1 := hb a (List.mem_finRange a); rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_finRange b); rw [List.all_eq_true] at h2
  have h3 := h2 c (List.mem_finRange c)
  simp only [hab, hbc, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at h3
  exact h3

theorem chi6OfMask_eq_of_key6Bit {m1 m2 : Key6}
    (h : ∀ i j k : Fin 6, chi6OfMask m1.val i j k = chi6OfMask m2.val i j k) : m1 = m2 := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 20
  · let t : Fin 20 := ⟨b, hb⟩
    have htri : ∀ x : Fin 20,
        (tri6List x).1 < (tri6List x).2.1 ∧ (tri6List x).2.1 < (tri6List x).2.2 ∧
        triIdx6 (tri6List x).1 (tri6List x).2.1 (tri6List x).2.2 = x.val := by decide
    have ht := htri t
    have h1 := h (tri6List t).1 (tri6List t).2.1 (tri6List t).2.2
    have hne1 : (tri6List t).1 ≠ (tri6List t).2.1 := ne_of_lt ht.1
    have hne2 : (tri6List t).1 ≠ (tri6List t).2.2 := ne_of_lt (ht.1.trans ht.2.1)
    have hne3 : (tri6List t).2.1 ≠ (tri6List t).2.2 := ne_of_lt ht.2.1
    unfold chi6OfMask at h1
    simp only [hne1, hne2, hne3, or_self, ↓reduceIte, ht.1, ht.2.1, ht.2.2] at h1
    dsimp only [t] at h1
    rw [← key6Bit_eq_testBit, ← key6Bit_eq_testBit]
    unfold key6Bit
    cases hb1 : ((m1.val >>> b) &&& 1 == 1) <;> cases hb2 : ((m2.val >>> b) &&& 1 == 1)
    · rfl
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1; omega
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1; omega
    · rfl
  · have hpow : 1048576 ≤ 2 ^ b :=
      (show 1048576 = 2 ^ 20 by rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le m1.isLt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le m2.isLt hpow)]

noncomputable def key6Of (P : Fin 6 → Pt2) : Key6 :=
  packKey6 fun t =>
    let (a, b, c) := tri6List t
    decide (chirotopeOf P a b c = 1)

theorem chi6OfMask_key6Of {P : Fin 6 → Pt2} (hP : IsConfig P) :
    chi6OfMask (key6Of P).val = chirotopeOf P := by
  have hPalt := chirotopeOf_isAltSign hP
  have hmalt := chi6OfMask_isAltSign (key6Of P).val
  funext a b c
  refine altSign_eq_of_lt hmalt hPalt (fun x y z hxy hyz => ?_) a b c
  rcases (tri6_roundtrip x y z hxy hyz).2 with ⟨idx, hidx_val, htl⟩
  have hbit := key6Bit_packKey6 (fun t => let (u, v, w) := tri6List t; decide (chirotopeOf P u v w = 1)) idx
  rw [htl, hidx_val] at hbit
  unfold chi6OfMask
  simp only [ne_of_lt hxy, ne_of_lt (hxy.trans hyz), ne_of_lt hyz, or_self, ↓reduceIte, hxy, hyz]
  have hbit' : (((key6Of P).val >>> triIdx6 x y z) &&& 1 == 1) = decide (chirotopeOf P x y z = 1) := hbit
  rw [hbit']
  rcases hPalt.1 x y z (ne_of_lt hxy) (ne_of_lt (hxy.trans hyz)) (ne_of_lt hyz) with h | h <;> simp [h]

/-! ### 2. `S₆ × ℤ₂` Group Action on `Key6` and Configurations -/

def applySymmConfig6 (P : Fin 6 → Pt2) (π : Equiv.Perm (Fin 6)) (refl : Bool) : Fin 6 → Pt2 :=
  if refl then reflectConfig (relabelConfig π P) else relabelConfig π P

def applySymmKey6 (m : Key6) (π : Equiv.Perm (Fin 6)) (refl : Bool) : Key6 :=
  packKey6 fun t =>
    let (a, b, c) := tri6List t
    let s := chi6OfMask m.val (π.symm a) (π.symm b) (π.symm c)
    decide ((if refl then -s else s) = 1)

theorem applySymmConfig6_isConfig {P : Fin 6 → Pt2} (hP : IsConfig P)
    (π : Equiv.Perm (Fin 6)) (refl : Bool) : IsConfig (applySymmConfig6 P π refl) := by
  unfold applySymmConfig6; cases refl
  · exact relabelConfig_isConfig π hP
  · exact reflectConfig_isConfig (relabelConfig_isConfig π hP)

theorem chi6OfMask_applySymmKey6 (m : Key6) (π : Equiv.Perm (Fin 6)) (refl : Bool) (a b c : Fin 6) :
    chi6OfMask (applySymmKey6 m π refl).val a b c =
      (if refl then -1 else 1) * chi6OfMask m.val (π.symm a) (π.symm b) (π.symm c) := by
  have hm1 := chi6OfMask_isAltSign (applySymmKey6 m π refl).val
  have hm2 := chi6OfMask_isAltSign m.val
  have hg : IsAltSign (fun u v w => (if refl then -1 else 1) * chi6OfMask m.val (π.symm u) (π.symm v) (π.symm w)) := by
    refine ⟨fun u v w huv huw hvw => ?_, fun u v w => ?_, fun u v w => ?_⟩
    · rcases hm2.1 _ _ _ (fun h => huv (π.symm.injective h))
        (fun h => huw (π.symm.injective h)) (fun h => hvw (π.symm.injective h)) with h | h <;>
        cases refl <;> simp [h]
    · dsimp only; rw [hm2.2.1]; ring
    · dsimp only; rw [hm2.2.2]; ring
  refine altSign_eq_of_lt hm1 hg (fun x y z hxy hyz => ?_) a b c
  rcases (tri6_roundtrip x y z hxy hyz).2 with ⟨idx, hidx_val, htl⟩
  have hbit := key6Bit_packKey6 (fun t =>
    let (u, v, w) := tri6List t
    let s := chi6OfMask m.val (π.symm u) (π.symm v) (π.symm w)
    decide ((if refl then -s else s) = 1)) idx
  rw [htl, hidx_val] at hbit
  conv_lhs => unfold chi6OfMask
  simp only [ne_of_lt hxy, ne_of_lt (hxy.trans hyz), ne_of_lt hyz, or_self, ↓reduceIte, hxy, hyz]
  change (if key6Bit (applySymmKey6 m π refl).val (triIdx6 x y z) == true then (1 : ℤ) else -1) = _
  rw [show key6Bit (applySymmKey6 m π refl).val (triIdx6 x y z) = _ from hbit]
  dsimp only
  have h1 : π.symm x ≠ π.symm y := fun h => ne_of_lt hxy (π.symm.injective h)
  have h2 : π.symm x ≠ π.symm z := fun h => ne_of_lt (hxy.trans hyz) (π.symm.injective h)
  have h3 : π.symm y ≠ π.symm z := fun h => ne_of_lt hyz (π.symm.injective h)
  rcases hm2.1 _ _ _ h1 h2 h3 with hs | hs <;> cases refl <;> simp [hs]

theorem key6Of_applySymmConfig6 {P : Fin 6 → Pt2} (hP : IsConfig P)
    (π : Equiv.Perm (Fin 6)) (refl : Bool) :
    key6Of (applySymmConfig6 P π refl) = applySymmKey6 (key6Of P) π refl := by
  apply chi6OfMask_eq_of_key6Bit
  intro a b c
  rw [chi6OfMask_key6Of (applySymmConfig6_isConfig hP π refl), chi6OfMask_applySymmKey6,
      chi6OfMask_key6Of hP]
  unfold applySymmConfig6
  cases refl
  · simp [relabelConfig_chirotope]
  · simp [reflectConfig_chirotope (relabelConfig_isConfig π hP), relabelConfig_chirotope]

theorem applySymmKey6_comp (m : Key6) (π1 π2 : Equiv.Perm (Fin 6)) (r1 r2 : Bool) :
    applySymmKey6 (applySymmKey6 m π1 r1) π2 r2 = applySymmKey6 m (π2 * π1) (xor r1 r2) := by
  apply chi6OfMask_eq_of_key6Bit
  intro a b c
  have hsym : ∀ x : Fin 6, (π2 * π1).symm x = π1.symm (π2.symm x) := fun x => by
    rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
  rw [chi6OfMask_applySymmKey6, chi6OfMask_applySymmKey6, chi6OfMask_applySymmKey6,
      hsym a, hsym b, hsym c]
  cases r1 <;> cases r2 <;> simp

theorem applySymmKey6_one (m : Key6) : applySymmKey6 m 1 false = m := by
  apply chi6OfMask_eq_of_key6Bit
  intro a b c
  have h1 : ∀ x : Fin 6, (1 : Equiv.Perm (Fin 6)).symm x = x := fun _ => rfl
  simp [chi6OfMask_applySymmKey6, h1]

theorem applySymmKey6_inv (m : Key6) (π : Equiv.Perm (Fin 6)) (r : Bool) :
    applySymmKey6 (applySymmKey6 m π r) π.symm r = m := by
  have hinv : π.symm * π = 1 := by ext x; simp [Equiv.Perm.mul_apply]
  rw [applySymmKey6_comp, hinv, Bool.xor_self, applySymmKey6_one]

/-! ### 3. Generic 20-Bit Pruned DFS & `(P4) + (GP3)` Validation -/

def p4Tuples6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 4), (0, 1, 3, 5), (0, 1, 4, 5),
   (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 5), (0, 3, 4, 5),
   (1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)]

def gp3Tuples6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2, 3, 4), (0, 1, 2, 3, 5), (0, 1, 2, 4, 5), (0, 1, 3, 4, 5), (0, 2, 3, 4, 5),
   (1, 0, 2, 3, 4), (1, 0, 2, 3, 5), (1, 0, 2, 4, 5), (1, 0, 3, 4, 5), (1, 2, 3, 4, 5),
   (2, 0, 1, 3, 4), (2, 0, 1, 3, 5), (2, 0, 1, 4, 5), (2, 0, 3, 4, 5), (2, 1, 3, 4, 5),
   (3, 0, 1, 2, 4), (3, 0, 1, 2, 5), (3, 0, 1, 4, 5), (3, 0, 2, 4, 5), (3, 1, 2, 4, 5),
   (4, 0, 1, 2, 3), (4, 0, 1, 2, 5), (4, 0, 1, 3, 5), (4, 0, 2, 3, 5), (4, 1, 2, 3, 5),
   (5, 0, 1, 2, 3), (5, 0, 1, 2, 4), (5, 0, 1, 3, 4), (5, 0, 2, 3, 4), (5, 1, 2, 3, 4)]

private theorem p4Tuples6_sound : ∀ q ∈ p4Tuples6,
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  have hb : (p4Tuples6.all fun q =>
      decide (q.1 < q.2.1) && decide (q.2.1 < q.2.2.1) && decide (q.2.2.1 < q.2.2.2)) = true := by decide
  intro q hq
  have h := (List.all_eq_true.mp hb) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem p4Tuples6_complete (a b c d : Fin 6) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (a, b, c, d) ∈ p4Tuples6 := by
  have hb : ((List.finRange 6).all fun x => (List.finRange 6).all fun y =>
      (List.finRange 6).all fun z => (List.finRange 6).all fun w =>
        if !(x < y) || !(y < z) || !(z < w) then true
        else p4Tuples6.contains (x, y, z, w)) = true := by decide
  have h1 := (List.all_eq_true.mp hb) a (List.mem_finRange a)
  have h2 := (List.all_eq_true.mp h1) b (List.mem_finRange b)
  have h3 := (List.all_eq_true.mp h2) c (List.mem_finRange c)
  have h4 := (List.all_eq_true.mp h3) d (List.mem_finRange d)
  simp only [hab, hbc, hcd, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.contains_eq_mem, decide_eq_true_eq] at h4
  exact h4

private theorem gp3Tuples6_sound : ∀ q ∈ gp3Tuples6,
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2.1 ∧ q.1 ≠ q.2.2.2.2 ∧
    q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2.1 ∧ q.2.2.2.1 < q.2.2.2.2 := by
  have hb : (gp3Tuples6.all fun q =>
      q.1 != q.2.1 && q.1 != q.2.2.1 && q.1 != q.2.2.2.1 && q.1 != q.2.2.2.2 &&
      decide (q.2.1 < q.2.2.1) && decide (q.2.2.1 < q.2.2.2.1) && decide (q.2.2.2.1 < q.2.2.2.2)) = true := by decide
  intro q hq
  have h := (List.all_eq_true.mp hb) q hq
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem gp3Tuples6_complete (a b c d e : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b < c) (hcd : c < d) (hde : d < e) :
    (a, b, c, d, e) ∈ gp3Tuples6 := by
  have hmem := p4Tuples6_complete b c d e hbc hcd hde
  have hb : ((List.finRange 6).all fun x => p4Tuples6.all fun q =>
      if x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2 then true
      else gp3Tuples6.contains (x, q.1, q.2.1, q.2.2.1, q.2.2.2)) = true := by decide
  have h1 := (List.all_eq_true.mp hb) a (List.mem_finRange a)
  have h2 := (List.all_eq_true.mp h1) (b, c, d, e) hmem
  simp only [beq_eq_false_iff_ne.mpr hab, beq_eq_false_iff_ne.mpr hac,
    beq_eq_false_iff_ne.mpr had, beq_eq_false_iff_ne.mpr hae,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at h2
  exact h2

/-- `(P4)` check on all 15 4-subsets of `Fin 6`. -/
def validP4_6 (m : ℕ) : Bool :=
  p4Tuples6.all fun (a, b, c, d) =>
    let ch := chi6OfMask m
    !(ch b c d == -ch a c d && ch b c d == ch a b d && ch b c d == -ch a b c)

/-- `(GP3)` check on all 30 ordered `(a, b < c < d < e)` 5-tuples in `Fin 6`. -/
def validGP3_6 (m : ℕ) : Bool :=
  gp3Tuples6.all fun (a, b, c, d, e) =>
    let ch := chi6OfMask m
    !(ch a b c * ch a d e == -(ch a b d * ch a c e) &&
      ch a b c * ch a d e == ch a b e * ch a c d)

def valid6 (m : ℕ) : Bool := validP4_6 m && validGP3_6 m

theorem valid6_key6Of {P : Fin 6 → Pt2} (hP : IsConfig P) : valid6 (key6Of P).val = true := by
  unfold valid6 validP4_6 validGP3_6
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    rintro ⟨a, b, c, d⟩ hmem
    rcases p4Tuples6_sound _ hmem with ⟨hab, hbc, hcd⟩
    dsimp only at hab hbc hcd ⊢
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_contra hc; push Not at hc
    rw [chi6OfMask_key6Of hP] at hc
    exact hP.chirotope_P4 a b c d (ne_of_lt hab) (ne_of_lt (hab.trans hbc))
      (ne_of_lt (hab.trans (hbc.trans hcd))) (ne_of_lt hbc)
      (ne_of_lt (hbc.trans hcd)) (ne_of_lt hcd) ⟨hc.1.1, hc.1.2, hc.2⟩
  · rw [List.all_eq_true]
    rintro ⟨a, b, c, d, e⟩ hmem
    rcases gp3Tuples6_sound _ hmem with ⟨hab, hac, had, hae, hbc, hcd, hde⟩
    dsimp only at hab hac had hae hbc hcd hde ⊢
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_contra hc; push Not at hc
    rw [chi6OfMask_key6Of hP] at hc
    exact hP.chirotope_GP3 a b c d e hab hac had hae
      (ne_of_lt hbc) (ne_of_lt (hbc.trans hcd)) (ne_of_lt (hbc.trans (hcd.trans hde)))
      (ne_of_lt hcd) (ne_of_lt (hcd.trans hde)) (ne_of_lt hde) ⟨hc.1, hc.2⟩

/-- Generic 20-bit DFS enumerating masks `m < 2^20` passing incremental `okAt pos pref` and final `okEnd m`. -/
def dfs20 (okAt : ℕ → ℕ → Bool) (okEnd : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, m => if okEnd m then [m] else []
  | k + 1, m =>
    let pos := 19 - k
    let m0 := m
    let m1 := m ||| (1 <<< pos)
    let r0 := if okAt pos m0 then dfs20 okAt okEnd k m0 else []
    let r1 := if okAt pos m1 then dfs20 okAt okEnd k m1 else []
    r0 ++ r1

theorem dfs20_complete (okAt : ℕ → ℕ → Bool) (okEnd : ℕ → Bool) (m : ℕ) (hm : m < 1048576)
    (hpref : ∀ pos < 20, okAt pos (m &&& ((1 <<< (pos + 1)) - 1)) = true)
    (hend : okEnd m = true) :
    m ∈ dfs20 okAt okEnd 20 0 := by
  have hgo : ∀ k ≤ 20, m ∈ dfs20 okAt okEnd k (m &&& ((1 <<< (20 - k)) - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : m &&& ((1 <<< 20) - 1) = m := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_and, show (1 <<< 20) = 2 ^ 20 by rfl, Nat.testBit_two_pow_sub_one]
        by_cases hb : b < 20
        · simp [hb]
        · have hpow : 1048576 ≤ 2 ^ b :=
            (show 1048576 = 2 ^ 20 by rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
          have hm0 : m.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)
          simp [hm0]
      unfold dfs20; simp only [heq, hend, ↓reduceIte, List.mem_singleton]
    | succ k ih =>
      intro hk
      let pos := 19 - k
      have hpos : pos < 20 := by omega
      have h20k : 20 - (k + 1) = pos := by omega
      have h20k' : 20 - k = pos + 1 := by omega
      have hstep : m &&& ((1 <<< (pos + 1)) - 1) =
          if m.testBit pos then (m &&& ((1 <<< pos) - 1)) ||| (1 <<< pos)
          else (m &&& ((1 <<< pos) - 1)) := by
        apply Nat.eq_of_testBit_eq; intro b
        cases htb : m.testBit pos
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and,
            show ∀ n, (1 <<< n) = 2 ^ n from fun n => by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one]
          by_cases hbp : b < pos
          · have hbp1 : b < pos + 1 := by omega
            simp [hbp, hbp1]
          · by_cases hbe : b = pos
            · subst hbe; simp [htb]
            · have h1 : ¬ (b < pos + 1) := by omega
              simp [hbp, h1]
        · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_and,
            show ∀ n, (1 <<< n) = 2 ^ n from fun n => by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
          by_cases hbp : b < pos
          · have hbp1 : b < pos + 1 := by omega
            have hne : pos ≠ b := by omega
            simp [hbp, hbp1, hne]
          · by_cases hbe : b = pos
            · subst hbe; simp [htb]
            · have h1 : ¬ (b < pos + 1) := by omega
              have hne : pos ≠ b := by omega
              simp [hbp, h1, hne]
      have hih := ih (by omega)
      rw [h20k'] at hih
      rw [h20k]
      unfold dfs20
      dsimp only
      have hok := hpref pos hpos
      rw [List.mem_append]
      cases htb : m.testBit pos
      · rw [htb] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        rw [hstep] at hok hih
        dsimp only [pos] at hok hih ⊢
        left; simp only [hok, ↓reduceIte]; exact hih
      · rw [htb] at hstep; simp only [↓reduceIte] at hstep
        rw [hstep] at hok hih
        dsimp only [pos] at hok hih ⊢
        right; simp only [hok, ↓reduceIte]; exact hih
  simpa using hgo 20 (le_rfl)

/-! ### 4. The 16 Integer Seeds & `N = 5 → N = 6` Orbit Completeness -/

def seed6Int : Fin 16 → Fin 6 → ℤ × ℤ := ![
  ![(0, -3), (2, -2), (1, -2), (-3, 3), (-2, 3), (0, -1)],
  ![(-5, -1), (1, -3), (0, 2), (-5, 3), (-3, -6), (5, -3)],
  ![(4, 6), (-5, -5), (1, -2), (6, -4), (2, -3), (-1, -1)],
  ![(-2, -3), (-2, 1), (5, -1), (-4, -2), (-5, 2), (-4, -6)],
  ![(-10, -3), (-1, -3), (3, 10), (-2, -7), (3, 3), (10, -7)],
  ![(-3, 7), (-9, -6), (-4, 1), (-1, 4), (-4, 3), (8, 10)],
  ![(0, 0), (-8, 11), (-1, 8), (-3, 8), (1, -1), (4, -11)],
  ![(11, -1), (10, 11), (8, 4), (-12, 2), (12, -5), (8, -11)],
  ![(-2, -4), (1, -7), (12, -4), (-3, -10), (0, -7), (-5, 11)],
  ![(-8, -8), (-2, 1), (12, -5), (-2, 0), (-5, -5), (6, -3)],
  ![(-21, -27), (28, 10), (-28, 21), (1, -9), (23, -17), (-22, 16)],
  ![(9, 11), (-19, -16), (18, 13), (-19, 10), (15, -28), (0, -16)],
  ![(8, 6), (14, 15), (10, 11), (0, 24), (28, 23), (-6, 0)],
  ![(-11, 9), (5, 19), (25, 10), (-13, 16), (-29, -18), (-20, 7)],
  ![(-22, -22), (-30, 25), (-30, -17), (19, -17), (-20, 25), (-20, -12)],
  ![(-20, 29), (-21, -14), (-26, -9), (-11, 22), (8, 7), (-30, 8)]
]

def seed6Config (s : Fin 16) : Fin 6 → Pt2 := ptsOfInt (seed6Int s)

def seed6KeyArr : Array ℕ :=
  #[442495, 1027611, 192575, 969534, 483717, 76639, 459032, 227835,
    531145, 770160, 737035, 230813, 150363, 221594, 736641, 442422]

def seed6Key (s : Fin 16) : Key6 :=
  ⟨seed6KeyArr[s.val]?.getD 0, by fin_cases s <;> decide⟩

theorem isConfig_seed6Config (s : Fin 16) : IsConfig (seed6Config s) := by
  have hall : ∀ (s : Fin 16) (i j k : Fin 6), i ≠ j → i ≠ k → j ≠ k →
      detInt (seed6Int s i) (seed6Int s j) (seed6Int s k) ≠ 0 := by decide
  exact isConfig_ptsOfInt_ge3 (by decide) (seed6Int s) (hall s)

theorem key6Of_seed6Config (s : Fin 16) : key6Of (seed6Config s) = seed6Key s := by
  apply chi6OfMask_eq_of_key6Bit
  rw [chi6OfMask_key6Of (isConfig_seed6Config s)]
  have hall : ∀ (s : Fin 16) (i j k : Fin 6),
      (let d := detInt (seed6Int s i) (seed6Int s j) (seed6Int s k)
       if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0) =
      chi6OfMask (seed6Key s).val i j k := by decide
  exact fun a b c => congrFun (congrFun (congrFun (chirotopeOf_ptsOfInt_eq_mask6 (seed6Int s) (seed6Key s).val (hall s)) a) b) c

/-- Convert a bijective `f : Fin 6 → Fin 6` into `Equiv.Perm (Fin 6)`. -/
noncomputable def mkPerm6 (f : Fin 6 → Fin 6) (hf : Function.Bijective f) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective f hf

/-- Restriction of a 6-point mask to its first 5 points `{0,1,2,3,4}` as a `Key5`. -/
def restrict6to5 (m : Key6) : Key5 :=
  packKey5 fun t =>
    let pos5 : Fin 10 → ℕ := ![0, 1, 2, 4, 5, 7, 10, 11, 13, 16]
    key6Bit m.val (pos5 t)

theorem chiOfKey5_restrict6to5 (m : Key6) (a b c : Fin 5) :
    chiOfKey5 (restrict6to5 m) a b c = chi6OfMask m.val a.castSucc b.castSucc c.castSucc := by
  have h1 := chiOfKey5_isAltSign (restrict6to5 m)
  have h2_raw := chi6OfMask_isAltSign m.val
  have h2 : IsAltSign (fun u v w : Fin 5 => chi6OfMask m.val u.castSucc v.castSucc w.castSucc) :=
    ⟨fun u v w h1 h2 h3 => h2_raw.1 _ _ _
       (fun h => h1 (Fin.castSucc_injective 5 h))
       (fun h => h2 (Fin.castSucc_injective 5 h))
       (fun h => h3 (Fin.castSucc_injective 5 h)),
     fun u v w => h2_raw.2.1 _ _ _, fun u v w => h2_raw.2.2 _ _ _⟩
  refine altSign_eq_of_lt h1 h2 (fun x y z hxy hyz => ?_) a b c
  have hidx : ∃ t : Fin 10, triIdx5 x y z = t.val ∧
      (![0, 1, 2, 4, 5, 7, 10, 11, 13, 16] : Fin 10 → ℕ) t = triIdx6 x.castSucc y.castSucc z.castSucc := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> first | (exfalso; revert hxy hyz; decide) | decide
  rcases hidx with ⟨t, ht1, ht2⟩
  have hmin : min x (min y z) = x := min_eq_left (le_min (le_of_lt hxy) (le_of_lt (hxy.trans hyz)))
  have hmax : max x (max y z) = z := by rw [max_eq_right (le_of_lt hyz), max_eq_right (le_of_lt (hxy.trans hyz))]
  have hmid : (if x ≠ x ∧ x ≠ z then x else if y ≠ x ∧ y ≠ z then y else z) = y := by
    simp [(ne_of_lt hxy).symm, ne_of_lt hyz]
  have hbit5 : key5Bit (restrict6to5 m) t.val = key6Bit m.val (triIdx6 x.castSucc y.castSucc z.castSucc) := by
    unfold restrict6to5; dsimp only; rw [key5Bit_packKey5, ht2]
  unfold chiOfKey5 chi6OfMask
  simp only [ne_of_lt hxy, ne_of_lt (hxy.trans hyz), ne_of_lt hyz,
    ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hxy),
    ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr (hxy.trans hyz)),
    ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hyz),
    hxy, hxy.trans hyz, hyz, hmin, hmax, hmid, one_mul,
    Fin.castSucc_lt_castSucc_iff.mpr hxy, Fin.castSucc_lt_castSucc_iff.mpr hyz,
    or_self, ↓reduceIte, ht1, hbit5]
  unfold boolToSign key6Bit
  cases ((m.val >>> triIdx6 x.castSucc y.castSucc z.castSucc) &&& 1 == 1) <;> rfl

theorem restrict6to5_key6Of {P : Fin 6 → Pt2} (hP : IsConfig P) :
    restrict6to5 (key6Of P) = key5Of (P ∘ Fin.castSucc) := by
  apply chiOfKey5_injective
  have hP5 : IsConfig (P ∘ Fin.castSucc) := isConfig_comp hP (Fin.castSucc_injective 5)
  rw [chiOfKey5_key5Of hP5]
  funext a b c
  rw [chiOfKey5_restrict6to5, chi6OfMask_key6Of hP]; rfl

/-- Lift `π : Equiv.Perm (Fin 5)` to `Equiv.Perm (Fin 6)` fixing `5`. -/
def liftPerm56 (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) where
  toFun x := if h : x.val < 5 then (π ⟨x.val, h⟩).castSucc else 5
  invFun x := if h : x.val < 5 then (π.symm ⟨x.val, h⟩).castSucc else 5
  left_inv x := by
    by_cases h : x.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, (π ⟨x.val, h⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · have hx5 : x = 5 := Fin.ext (by omega)
      subst hx5; simp
  right_inv x := by
    by_cases h : x.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, (π.symm ⟨x.val, h⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · have hx5 : x = 5 := Fin.ext (by omega)
      subst hx5; simp

private def p4ByMax6 : Array (List (Fin 6 × Fin 6 × Fin 6 × Fin 6)) := #[
  [], [], [], [], [], [], [], [], [], [],
  [(0, 1, 2, 3)],
  [(0, 1, 2, 4)],
  [(0, 1, 2, 5)],
  [(0, 1, 3, 4)],
  [(0, 1, 3, 5)],
  [(0, 1, 4, 5)],
  [(0, 2, 3, 4), (1, 2, 3, 4)],
  [(0, 2, 3, 5), (1, 2, 3, 5)],
  [(0, 2, 4, 5), (1, 2, 4, 5)],
  [(0, 3, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)]
]

private def radByMax6 : Array (List (Fin 6 × Fin 6 × Fin 6 × Fin 6)) := #[
  [], [], [], [],
  [(0, 1, 2, 3)],
  [(0, 1, 2, 4)],
  [(0, 1, 2, 5)],
  [(0, 1, 3, 4), (0, 2, 3, 4)],
  [(0, 1, 3, 5), (0, 2, 3, 5)],
  [(0, 1, 4, 5), (0, 2, 4, 5), (0, 3, 4, 5)],
  [(1, 0, 2, 3), (2, 0, 1, 3), (3, 0, 1, 2)],
  [(1, 0, 2, 4), (2, 0, 1, 4), (4, 0, 1, 2)],
  [(1, 0, 2, 5), (2, 0, 1, 5), (5, 0, 1, 2)],
  [(1, 0, 3, 4), (1, 2, 3, 4), (3, 0, 1, 4), (4, 0, 1, 3)],
  [(1, 0, 3, 5), (1, 2, 3, 5), (3, 0, 1, 5), (5, 0, 1, 3)],
  [(1, 0, 4, 5), (1, 2, 4, 5), (1, 3, 4, 5), (4, 0, 1, 5), (5, 0, 1, 4)],
  [(2, 0, 3, 4), (2, 1, 3, 4), (3, 0, 2, 4), (3, 1, 2, 4), (4, 0, 2, 3), (4, 1, 2, 3)],
  [(2, 0, 3, 5), (2, 1, 3, 5), (3, 0, 2, 5), (3, 1, 2, 5), (5, 0, 2, 3), (5, 1, 2, 3)],
  [(2, 0, 4, 5), (2, 1, 4, 5), (2, 3, 4, 5), (4, 0, 2, 5), (4, 1, 2, 5), (5, 0, 2, 4), (5, 1, 2, 4)],
  [(3, 0, 4, 5), (3, 1, 4, 5), (3, 2, 4, 5), (4, 0, 3, 5), (4, 1, 3, 5), (4, 2, 3, 5),
   (5, 0, 3, 4), (5, 1, 3, 4), (5, 2, 3, 4)]
]

/-- Incremental `(P4)` check at bit `pos` of `m`. -/
private def okP4At (pos : ℕ) (m : ℕ) : Bool :=
  (p4ByMax6[pos]?.getD []).all fun (a, b, c, d) =>
    let ch := chi6OfMask m
    !(ch b c d == -ch a c d && ch b c d == ch a b d && ch b c d == -ch a b c)

/-- Position in `0..9` (inside `Key5`) for a bit `pos` not involving vertex `5`, else `none`. -/
private def baseBit5Of6 (pos : ℕ) : Option (Fin 10) :=
  match pos with
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 4 => some 3 | 5 => some 4
  | 7 => some 5 | 10 => some 6 | 11 => some 7 | 13 => some 8 | 16 => some 9
  | _ => none

/-- Pruned DFS finding all valid `Key6` masks extending a fixed `m5 : Key5` (`3,207` nodes across 3 seeds). -/
private def extSearch6 (m5 : Key5) : List ℕ :=
  dfs20 (fun pos pref =>
    (match baseBit5Of6 pos with
     | some t5 => key6Bit pref pos == key5Bit m5 t5
     | none => true) && okP4At pos pref) validGP3_6 20 0

private def ext6Wits : List (ℕ × Fin 16 × (Fin 6 → Fin 6) × Bool) := [
  (76983, 8, ![1, 3, 4, 5, 2, 0], false), (76991, 0, ![5, 4, 3, 1, 0, 2], false),
  (77055, 7, ![2, 5, 3, 4, 1, 0], false), (77311, 0, ![5, 1, 2, 4, 0, 3], true),
  (77823, 8, ![2, 4, 0, 5, 3, 1], false), (81151, 1, ![0, 3, 2, 1, 4, 5], true),
  (81407, 14, ![2, 0, 1, 5, 4, 3], false), (81919, 0, ![5, 0, 4, 2, 1, 3], false),
  (97791, 1, ![1, 3, 4, 0, 2, 5], false), (98303, 7, ![3, 5, 4, 0, 2, 1], false),
  (131063, 8, ![0, 3, 2, 5, 4, 1], true), (131071, 0, ![5, 2, 3, 0, 1, 4], true),
  (228863, 15, ![0, 3, 2, 4, 5, 1], false), (229375, 1, ![1, 4, 3, 2, 0, 5], true),
  (262135, 0, ![5, 1, 0, 3, 2, 4], false), (262143, 14, ![0, 2, 1, 5, 3, 4], true),
  (520119, 8, ![1, 4, 3, 5, 0, 2], true), (524215, 0, ![5, 3, 4, 1, 2, 0], true),
  (524279, 7, ![0, 5, 4, 3, 1, 2], true), (524287, 1, ![0, 4, 2, 1, 5, 3], true),
  (601271, 0, ![5, 0, 1, 3, 4, 2], true), (601279, 14, ![1, 4, 0, 5, 3, 2], false),
  (601343, 1, ![0, 2, 3, 4, 1, 5], false), (605439, 15, ![0, 5, 2, 4, 3, 1], false),
  (736511, 1, ![1, 5, 4, 0, 2, 3], false), (752895, 14, ![2, 0, 1, 3, 4, 5], false),
  (753151, 1, ![0, 5, 2, 1, 4, 3], true), (863415, 7, ![1, 5, 2, 3, 0, 4], false),
  (863423, 1, ![1, 2, 4, 0, 5, 3], false), (896183, 0, ![5, 3, 2, 0, 4, 1], false),
  (896695, 8, ![0, 2, 3, 5, 1, 4], false), (994487, 1, ![2, 1, 4, 3, 5, 0], true),
  (994495, 15, ![0, 2, 3, 1, 5, 4], true), (998591, 1, ![0, 5, 3, 4, 1, 2], false),
  (998655, 14, ![1, 4, 0, 2, 3, 5], false), (1014975, 14, ![0, 3, 4, 1, 2, 5], false),
  (1015039, 13, ![5, 0, 1, 4, 2, 3], true), (1015295, 14, ![0, 2, 1, 4, 3, 5], true),
  (1027255, 14, ![0, 3, 4, 5, 2, 1], false), (1027767, 0, ![5, 4, 0, 2, 3, 1], true),
  (1043639, 1, ![0, 1, 3, 4, 5, 2], false), (1044151, 7, ![0, 5, 1, 2, 4, 3], false),
  (1044407, 0, ![5, 2, 1, 4, 3, 0], false), (1047735, 15, ![0, 2, 1, 4, 3, 5], false),
  (1047743, 1, ![2, 5, 4, 3, 1, 0], true), (1047807, 14, ![1, 3, 2, 0, 4, 5], true),
  (1048063, 1, ![1, 5, 3, 2, 0, 4], true), (1048247, 1, ![1, 0, 3, 2, 5, 4], true),
  (1048503, 14, ![1, 3, 2, 5, 4, 0], true), (1048567, 1, ![2, 0, 4, 3, 1, 5], true),
  (1048575, 15, ![0, 3, 2, 5, 4, 1], false), (77695, 5, ![1, 5, 3, 4, 2, 0], false),
  (81791, 10, ![0, 2, 5, 4, 1, 3], false), (98175, 4, ![0, 4, 5, 1, 3, 2], false),
  (130935, 2, ![1, 5, 4, 2, 3, 0], true), (130943, 12, ![0, 3, 4, 2, 5, 1], true),
  (228991, 0, ![0, 3, 5, 1, 2, 4], true), (229247, 14, ![1, 3, 2, 0, 5, 4], true),
  (261759, 12, ![1, 5, 4, 3, 0, 2], true), (262007, 12, ![2, 0, 4, 5, 1, 3], true),
  (262015, 13, ![4, 0, 1, 5, 2, 3], true), (519223, 4, ![3, 4, 2, 0, 1, 5], false),
  (519479, 6, ![4, 2, 5, 1, 0, 3], false), (519991, 5, ![2, 5, 0, 4, 1, 3], true),
  (523319, 14, ![0, 1, 5, 3, 2, 4], true), (523327, 4, ![3, 4, 0, 2, 5, 1], true),
  (523391, 10, ![0, 2, 3, 5, 1, 4], false), (523575, 0, ![3, 5, 0, 2, 1, 4], false),
  (523903, 0, ![3, 0, 5, 2, 1, 4], false), (524087, 10, ![3, 1, 5, 4, 2, 0], true),
  (524151, 4, ![3, 4, 5, 2, 0, 1], true), (524159, 14, ![2, 0, 1, 3, 5, 4], false),
  (601143, 6, ![2, 3, 0, 4, 1, 5], true), (601151, 4, ![5, 2, 3, 1, 4, 0], true),
  (601215, 11, ![2, 0, 5, 1, 3, 4], true), (601727, 4, ![0, 4, 1, 3, 2, 5], true),
  (601983, 6, ![4, 1, 5, 2, 3, 0], true), (605311, 1, ![1, 4, 5, 2, 0, 3], true),
  (605823, 14, ![1, 5, 2, 0, 3, 4], true), (606079, 0, ![0, 5, 3, 1, 2, 4], true),
  (736383, 7, ![4, 3, 5, 2, 0, 1], true), (736895, 4, ![0, 4, 3, 1, 5, 2], false),
  (752767, 0, ![3, 0, 4, 2, 1, 5], false), (753279, 10, ![0, 2, 3, 4, 1, 5], false),
  (863287, 3, ![1, 2, 5, 4, 3, 0], false), (863295, 7, ![2, 3, 4, 0, 5, 1], false),
  (896055, 6, ![1, 0, 3, 4, 2, 5], false), (994359, 7, ![1, 0, 4, 3, 5, 2], true),
  (994367, 1, ![1, 4, 2, 5, 0, 3], true), (998463, 11, ![4, 1, 3, 0, 2, 5], false),
  (998527, 4, ![2, 5, 3, 1, 4, 0], true), (1014847, 4, ![1, 5, 0, 2, 4, 3], false),
  (1014911, 12, ![1, 4, 5, 3, 0, 2], true), (1027127, 4, ![5, 1, 0, 2, 4, 3], false),
  (1043511, 11, ![1, 0, 2, 5, 3, 4], true), (1047607, 1, ![2, 4, 5, 1, 3, 0], false),
  (1047615, 7, ![4, 0, 5, 1, 3, 2], false), (1047679, 0, ![0, 3, 4, 1, 2, 5], true),
  (1207, 2, ![4, 0, 2, 5, 1, 3], false), (1215, 12, ![1, 3, 2, 4, 0, 5], true),
  (1279, 4, ![1, 2, 0, 5, 3, 4], false), (1535, 10, ![0, 5, 1, 3, 4, 2], true),
  (2047, 5, ![5, 0, 3, 2, 4, 1], false), (33983, 2, ![0, 4, 2, 1, 5, 3], true),
  (34047, 6, ![2, 0, 4, 3, 5, 1], false), (34303, 5, ![4, 1, 2, 3, 5, 0], true),
  (132279, 6, ![2, 5, 0, 1, 3, 4], false), (132287, 0, ![4, 0, 3, 5, 1, 2], false),
  (148663, 5, ![0, 4, 2, 1, 3, 5], true), (152759, 8, ![1, 3, 0, 4, 2, 5], false),
  (165055, 8, ![3, 5, 1, 4, 2, 0], true), (169151, 5, ![0, 4, 2, 5, 3, 1], true),
  (185527, 0, ![4, 0, 3, 1, 5, 2], false), (185535, 6, ![2, 1, 0, 5, 3, 4], false),
  (296191, 5, ![0, 4, 5, 2, 3, 1], true), (296447, 9, ![0, 1, 4, 2, 3, 5], true),
  (300287, 8, ![2, 3, 0, 4, 5, 1], false), (300543, 5, ![1, 4, 5, 3, 2, 0], false),
  (431295, 6, ![5, 0, 4, 3, 2, 1], false), (431359, 2, ![0, 4, 5, 1, 2, 3], true),
  (447671, 7, ![2, 4, 3, 0, 1, 5], false), (447679, 3, ![2, 3, 4, 5, 0, 1], false),
  (447743, 6, ![5, 1, 4, 2, 3, 0], true), (526335, 9, ![0, 1, 5, 2, 3, 4], true),
  (788479, 5, ![5, 1, 2, 3, 4, 0], true), (820735, 5, ![4, 0, 3, 2, 5, 1], false),
  (821247, 10, ![0, 4, 1, 3, 5, 2], true), (824831, 6, ![3, 1, 4, 2, 5, 0], true),
  (825343, 4, ![0, 3, 1, 5, 2, 4], true), (841215, 2, ![0, 4, 3, 1, 2, 5], true),
  (841719, 2, ![4, 1, 3, 5, 0, 2], true), (841727, 12, ![0, 2, 3, 4, 1, 5], false),
  (971959, 0, ![4, 1, 2, 0, 5, 3], true), (971967, 6, ![3, 0, 1, 5, 2, 4], true),
  (972031, 5, ![1, 4, 3, 5, 2, 0], false), (972287, 8, ![2, 5, 0, 4, 3, 1], false),
  (972471, 8, ![0, 2, 1, 4, 3, 5], true), (972727, 5, ![1, 4, 3, 0, 2, 5], false),
  (972791, 6, ![3, 5, 1, 0, 2, 4], true), (972799, 0, ![4, 1, 2, 5, 0, 3], true)
]

private def checkRel6Fun (m0 : ℕ) (f : Fin 6 → Fin 6) (refl : Bool) (target : ℕ) : Bool :=
  (List.finRange 6).all (fun a => (List.finRange 6).all (fun b => if f a == f b then a == b else true)) &&
  (List.finRange 20).all fun t =>
    (if refl then -chi6OfMask m0 (tri6List t).1 (tri6List t).2.1 (tri6List t).2.2
     else chi6OfMask m0 (tri6List t).1 (tri6List t).2.1 (tri6List t).2.2) ==
    chi6OfMask target (f (tri6List t).1) (f (tri6List t).2.1) (f (tri6List t).2.2)

set_option maxHeartbeats 800000 in
private theorem checkExt6_s0 :
    ((extSearch6 (seedKey5 0)).all fun m => ext6Wits.any fun w => w.1 == m) = true := by decide

set_option maxHeartbeats 800000 in
private theorem checkExt6_s1 :
    ((extSearch6 (seedKey5 1)).all fun m => ext6Wits.any fun w => w.1 == m) = true := by decide

set_option maxHeartbeats 800000 in
private theorem checkExt6_s2 :
    ((extSearch6 (seedKey5 2)).all fun m => ext6Wits.any fun w => w.1 == m) = true := by decide

set_option maxHeartbeats 800000 in
private theorem checkExt6_wits :
    (ext6Wits.all fun w => checkRel6Fun (seed6Key w.2.1).val w.2.2.1 w.2.2.2 w.1) = true := by decide

private theorem checkExt6_all :
    (∀ s5 : Fin 3, ((extSearch6 (seedKey5 s5)).all fun m => ext6Wits.any fun w => w.1 == m) = true) ∧
    (ext6Wits.all fun w => checkRel6Fun (seed6Key w.2.1).val w.2.2.1 w.2.2.2 w.1) = true :=
  ⟨fun s5 => by fin_cases s5; exact checkExt6_s0; exact checkExt6_s1; exact checkExt6_s2,
   checkExt6_wits⟩

private theorem okP4At_of_validP4 {m : ℕ} (h : validP4_6 m = true) (pos : ℕ) (hpos : pos < 20) :
    okP4At pos (m &&& ((1 <<< (pos + 1)) - 1)) = true := by
  have hmax_b : ((List.finRange 20).all fun p =>
      (p4ByMax6[p.val]?.getD []).all fun q =>
        decide (q.1 < q.2.1) && decide (q.2.1 < q.2.2.1) && decide (q.2.2.1 < q.2.2.2) &&
        decide (triIdx6 q.2.1 q.2.2.1 q.2.2.2 ≤ p.val) &&
        decide (triIdx6 q.1 q.2.2.1 q.2.2.2 ≤ p.val) &&
        decide (triIdx6 q.1 q.2.1 q.2.2.2 ≤ p.val) &&
        decide (triIdx6 q.1 q.2.1 q.2.2.1 ≤ p.val)) = true := by decide
  have hmax : ∀ p : Fin 20, ∀ q ∈ p4ByMax6[p.val]?.getD [],
      q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      triIdx6 q.2.1 q.2.2.1 q.2.2.2 ≤ p.val ∧ triIdx6 q.1 q.2.2.1 q.2.2.2 ≤ p.val ∧
      triIdx6 q.1 q.2.1 q.2.2.2 ≤ p.val ∧ triIdx6 q.1 q.2.1 q.2.2.1 ≤ p.val := by
    intro p q hq
    have hp := (List.all_eq_true.mp hmax_b) p (List.mem_finRange p)
    have hqq := (List.all_eq_true.mp hp) q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqq
    exact ⟨hqq.1.1.1.1.1.1, hqq.1.1.1.1.1.2, hqq.1.1.1.1.2,
           hqq.1.1.1.2, hqq.1.1.2, hqq.1.2, hqq.2⟩
  have hbit_eq : ∀ t ≤ pos, key6Bit (m &&& ((1 <<< (pos + 1)) - 1)) t = key6Bit m t := by
    intro t ht
    rw [key6Bit_eq_testBit, key6Bit_eq_testBit, Nat.testBit_and,
        show (1 <<< (pos + 1)) = 2 ^ (pos + 1) by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one]
    have : t < pos + 1 := by omega
    simp [this]
  have hchi_eq : ∀ x y z : Fin 6, x < y → y < z → triIdx6 x y z ≤ pos →
      chi6OfMask (m &&& ((1 <<< (pos + 1)) - 1)) x y z = chi6OfMask m x y z := by
    intro x y z hxy hyz hle
    unfold chi6OfMask
    simp only [ne_of_lt hxy, ne_of_lt (hxy.trans hyz), ne_of_lt hyz, or_self, ↓reduceIte, hxy, hyz]
    change (if key6Bit (m &&& ((1 <<< (pos + 1)) - 1)) (triIdx6 x y z) == true then (1 : ℤ) else -1) =
      if key6Bit m (triIdx6 x y z) == true then 1 else -1
    rw [hbit_eq _ hle]
  unfold okP4At
  rw [List.all_eq_true]
  rintro ⟨a, b, c, d⟩ hmem
  have hm := hmax ⟨pos, hpos⟩ (a, b, c, d) hmem
  dsimp only at hm ⊢
  rw [hchi_eq b c d hm.2.1 hm.2.2.1 hm.2.2.2.1,
      hchi_eq a c d (hm.1.trans hm.2.1) hm.2.2.1 hm.2.2.2.2.1,
      hchi_eq a b d hm.1 (hm.2.1.trans hm.2.2.1) hm.2.2.2.2.2.1,
      hchi_eq a b c hm.1 hm.2.1 hm.2.2.2.2.2.2]
  unfold validP4_6 at h
  exact (List.all_eq_true.mp h) (a, b, c, d) (p4Tuples6_complete a b c d hm.1 hm.2.1 hm.2.2.1)

private theorem valid5_restrict6to5 {m : Key6} (hm : valid6 m.val = true) :
    valid5 (restrict6to5 m) = true := by
  unfold valid6 validP4_6 validGP3_6 at hm
  have hm' := (Bool.and_eq_true _ _).mp hm
  have hp4 : ∀ a b c d : Fin 5, a < b → b < c → c < d →
      (let ch := chiOfKey5 (restrict6to5 m)
       !(ch b c d == -ch a c d && ch b c d == ch a b d && ch b c d == -ch a b c)) = true := by
    intro a b c d hab hbc hcd
    have hq := (List.all_eq_true.mp hm'.1) (a.castSucc, b.castSucc, c.castSucc, d.castSucc)
      (p4Tuples6_complete _ _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr hab)
        (Fin.castSucc_lt_castSucc_iff.mpr hbc) (Fin.castSucc_lt_castSucc_iff.mpr hcd))
    dsimp only at hq ⊢
    rw [chiOfKey5_restrict6to5, chiOfKey5_restrict6to5, chiOfKey5_restrict6to5, chiOfKey5_restrict6to5]
    exact hq
  have hgp3 : ∀ a b c d e : Fin 5, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b < c → c < d → d < e →
      (let ch := chiOfKey5 (restrict6to5 m)
       !(ch a b c * ch a d e == -(ch a b d * ch a c e) &&
         ch a b c * ch a d e == ch a b e * ch a c d)) = true := by
    intro a b c d e hab hac had hae hbc hcd hde
    have hg := (List.all_eq_true.mp hm'.2) (a.castSucc, b.castSucc, c.castSucc, d.castSucc, e.castSucc)
      (gp3Tuples6_complete _ _ _ _ _
        (fun h => hab (Fin.castSucc_injective 5 h)) (fun h => hac (Fin.castSucc_injective 5 h))
        (fun h => had (Fin.castSucc_injective 5 h)) (fun h => hae (Fin.castSucc_injective 5 h))
        (Fin.castSucc_lt_castSucc_iff.mpr hbc) (Fin.castSucc_lt_castSucc_iff.mpr hcd)
        (Fin.castSucc_lt_castSucc_iff.mpr hde))
    dsimp only at hg ⊢
    rw [chiOfKey5_restrict6to5, chiOfKey5_restrict6to5, chiOfKey5_restrict6to5,
        chiOfKey5_restrict6to5, chiOfKey5_restrict6to5, chiOfKey5_restrict6to5]
    exact hg
  unfold valid5 validP4_5 validGP3_5
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hp4 0 1 2 3 (by decide) (by decide) (by decide),
             hp4 0 1 2 4 (by decide) (by decide) (by decide)⟩,
            hp4 0 1 3 4 (by decide) (by decide) (by decide)⟩,
           hp4 0 2 3 4 (by decide) (by decide) (by decide)⟩,
          hp4 1 2 3 4 (by decide) (by decide) (by decide)⟩,
         ⟨⟨⟨⟨hgp3 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
             hgp3 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
            hgp3 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
           hgp3 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
          hgp3 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩

private theorem valid6_applySymmKey6 {m : Key6} (hm : valid6 m.val = true)
    (π : Equiv.Perm (Fin 6)) (r : Bool) : valid6 (applySymmKey6 m π r).val = true := by
  have hch_m' := chi6OfMask_applySymmKey6 m π r
  have hP4_all : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (chi6OfMask m.val b c d = -chi6OfMask m.val a c d ∧
         chi6OfMask m.val b c d = chi6OfMask m.val a b d ∧
         chi6OfMask m.val b c d = -chi6OfMask m.val a b c) := by
    intro a b c d hab hac had hbc hbd hcd h0
    have halt0 := chi6OfMask_isAltSign m.val
    have s12 : ∀ p q r s : Fin 6,
        (chi6OfMask m.val q r s = -chi6OfMask m.val p r s ∧ chi6OfMask m.val q r s = chi6OfMask m.val p q s ∧
         chi6OfMask m.val q r s = -chi6OfMask m.val p q r) →
        (chi6OfMask m.val p r s = -chi6OfMask m.val q r s ∧ chi6OfMask m.val p r s = chi6OfMask m.val q p s ∧
         chi6OfMask m.val p r s = -chi6OfMask m.val q p r) := by
      intro p q r s ⟨e1, e2, e3⟩; have := halt0.2.1 p q s; have := halt0.2.1 p q r; omega
    have s23 : ∀ p q r s : Fin 6,
        (chi6OfMask m.val q r s = -chi6OfMask m.val p r s ∧ chi6OfMask m.val q r s = chi6OfMask m.val p q s ∧
         chi6OfMask m.val q r s = -chi6OfMask m.val p q r) →
        (chi6OfMask m.val r q s = -chi6OfMask m.val p q s ∧ chi6OfMask m.val r q s = chi6OfMask m.val p r s ∧
         chi6OfMask m.val r q s = -chi6OfMask m.val p r q) := by
      intro p q r s ⟨e1, e2, e3⟩; have := halt0.2.1 q r s; have := halt0.2.2 p q r; omega
    have s34 : ∀ p q r s : Fin 6,
        (chi6OfMask m.val q r s = -chi6OfMask m.val p r s ∧ chi6OfMask m.val q r s = chi6OfMask m.val p q s ∧
         chi6OfMask m.val q r s = -chi6OfMask m.val p q r) →
        (chi6OfMask m.val q s r = -chi6OfMask m.val p s r ∧ chi6OfMask m.val q s r = chi6OfMask m.val p q r ∧
         chi6OfMask m.val q s r = -chi6OfMask m.val p q s) := by
      intro p q r s ⟨e1, e2, e3⟩; have := halt0.2.2 q r s; have := halt0.2.2 p r s; omega
    have pass1 : ∃ p q r s : Fin 6, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        p < s ∧ q < s ∧ r < s ∧
        (chi6OfMask m.val q r s = -chi6OfMask m.val p r s ∧ chi6OfMask m.val q r s = chi6OfMask m.val p q s ∧
         chi6OfMask m.val q r s = -chi6OfMask m.val p q r) := by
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
    have pass2 : ∃ a1 b1 c1 : Fin 6, a1 < b1 ∧ b1 < c1 ∧ c1 < s ∧
        (chi6OfMask m.val b1 c1 s = -chi6OfMask m.val a1 c1 s ∧ chi6OfMask m.val b1 c1 s = chi6OfMask m.val a1 b1 s ∧
         chi6OfMask m.val b1 c1 s = -chi6OfMask m.val a1 b1 c1) := by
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
    have hp4m := ((Bool.and_eq_true _ _).mp hm).1
    unfold validP4_6 at hp4m
    have hq := (List.all_eq_true.mp hp4m) (a1, b1, c1, s) (p4Tuples6_complete a1 b1 c1 s ha1 hb1 hc1)
    dsimp only at hq
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hq
    tauto
  have hGP3_all : ∀ a b c d e : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      ¬ (chi6OfMask m.val a b c * chi6OfMask m.val a d e = -(chi6OfMask m.val a b d * chi6OfMask m.val a c e) ∧
         chi6OfMask m.val a b c * chi6OfMask m.val a d e = chi6OfMask m.val a b e * chi6OfMask m.val a c d) := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde hbad
    have halt := chi6OfMask_isAltSign m.val
    have s12 : ∀ p q r s : Fin 6,
        (chi6OfMask m.val a p q * chi6OfMask m.val a r s = -(chi6OfMask m.val a p r * chi6OfMask m.val a q s) ∧
         chi6OfMask m.val a p q * chi6OfMask m.val a r s = chi6OfMask m.val a p s * chi6OfMask m.val a q r) →
        (chi6OfMask m.val a q p * chi6OfMask m.val a r s = -(chi6OfMask m.val a q r * chi6OfMask m.val a p s) ∧
         chi6OfMask m.val a q p * chi6OfMask m.val a r s = chi6OfMask m.val a q s * chi6OfMask m.val a p r) := by
      intro p q r s ⟨e1, e2⟩; rw [halt.2.2 a p q]; constructor <;> linarith
    have s23 : ∀ p q r s : Fin 6,
        (chi6OfMask m.val a p q * chi6OfMask m.val a r s = -(chi6OfMask m.val a p r * chi6OfMask m.val a q s) ∧
         chi6OfMask m.val a p q * chi6OfMask m.val a r s = chi6OfMask m.val a p s * chi6OfMask m.val a q r) →
        (chi6OfMask m.val a p r * chi6OfMask m.val a q s = -(chi6OfMask m.val a p q * chi6OfMask m.val a r s) ∧
         chi6OfMask m.val a p r * chi6OfMask m.val a q s = chi6OfMask m.val a p s * chi6OfMask m.val a r q) := by
      intro p q r s ⟨e1, e2⟩; rw [halt.2.2 a q r]; constructor <;> linarith
    have s34 : ∀ p q r s : Fin 6,
        (chi6OfMask m.val a p q * chi6OfMask m.val a r s = -(chi6OfMask m.val a p r * chi6OfMask m.val a q s) ∧
         chi6OfMask m.val a p q * chi6OfMask m.val a r s = chi6OfMask m.val a p s * chi6OfMask m.val a q r) →
        (chi6OfMask m.val a p q * chi6OfMask m.val a s r = -(chi6OfMask m.val a p s * chi6OfMask m.val a q r) ∧
         chi6OfMask m.val a p q * chi6OfMask m.val a s r = chi6OfMask m.val a p r * chi6OfMask m.val a q s) := by
      intro p q r s ⟨e1, e2⟩; rw [halt.2.2 a r s]; constructor <;> linarith
    have pass1 : ∃ p q r s : Fin 6, a ≠ p ∧ a ≠ q ∧ a ≠ r ∧ a ≠ s ∧
        p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ p < s ∧ q < s ∧ r < s ∧
        (chi6OfMask m.val a p q * chi6OfMask m.val a r s = -(chi6OfMask m.val a p r * chi6OfMask m.val a q s) ∧
         chi6OfMask m.val a p q * chi6OfMask m.val a r s = chi6OfMask m.val a p s * chi6OfMask m.val a q r) := by
      rcases lt_or_gt_of_ne hbc with h1 | h1
      · rcases lt_or_gt_of_ne hcd with h2 | h2
        · rcases lt_or_gt_of_ne hde with h3 | h3
          · exact ⟨b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, h1.trans (h2.trans h3), h2.trans h3, h3, hbad⟩
          · exact ⟨b, c, e, d, hab, hac, hae, had, hbc, hbe, hbd, hce, hcd, hde.symm, h1.trans h2, h2, h3, s34 _ _ _ _ hbad⟩
        · rcases lt_or_gt_of_ne hce with h3 | h3
          · exact ⟨b, d, c, e, hab, had, hac, hae, hbd, hbc, hbe, hcd.symm, hde, hce, h1.trans h3, h2.trans h3, h3, s23 _ _ _ _ hbad⟩
          · exact ⟨b, d, e, c, hab, had, hae, hac, hbd, hbe, hbc, hde, hcd.symm, hce.symm, h1, h2, h3, s34 _ _ _ _ (s23 _ _ _ _ hbad)⟩
      · rcases lt_or_gt_of_ne hbd with h2 | h2
        · rcases lt_or_gt_of_ne hde with h3 | h3
          · exact ⟨c, b, d, e, hac, hab, had, hae, hbc.symm, hcd, hce, hbd, hbe, hde, h1.trans (h2.trans h3), h2.trans h3, h3, s12 _ _ _ _ hbad⟩
          · exact ⟨c, b, e, d, hac, hab, hae, had, hbc.symm, hce, hcd, hbe, hbd, hde.symm, h1.trans h2, h2, h3, s34 _ _ _ _ (s12 _ _ _ _ hbad)⟩
        · rcases lt_or_gt_of_ne hbe with h3 | h3
          · exact ⟨c, d, b, e, hac, had, hab, hae, hcd, hbc.symm, hce, hbd.symm, hde, hbe, h1.trans h3, h2.trans h3, h3, s23 _ _ _ _ (s12 _ _ _ _ hbad)⟩
          · exact ⟨c, d, e, b, hac, had, hae, hab, hcd, hce, hbc.symm, hde, hbd.symm, hbe.symm, h1, h2, h3, s34 _ _ _ _ (s23 _ _ _ _ (s12 _ _ _ _ hbad))⟩
    rcases pass1 with ⟨p, q, r, s, hap, haq, har, has, hpq, hpr, hps, hqr, hqs, hrs, hps', hqs', hrs', h1⟩
    have pass2 : ∃ b1 c1 d1 : Fin 6, a ≠ b1 ∧ a ≠ c1 ∧ a ≠ d1 ∧ b1 < c1 ∧ c1 < d1 ∧ d1 < s ∧
        (chi6OfMask m.val a b1 c1 * chi6OfMask m.val a d1 s = -(chi6OfMask m.val a b1 d1 * chi6OfMask m.val a c1 s) ∧
         chi6OfMask m.val a b1 c1 * chi6OfMask m.val a d1 s = chi6OfMask m.val a b1 s * chi6OfMask m.val a c1 d1) := by
      rcases lt_or_gt_of_ne hpq with h2 | h2
      · rcases lt_or_gt_of_ne hqr with h3 | h3
        · exact ⟨p, q, r, hap, haq, har, h2, h3, hrs', h1⟩
        · rcases lt_or_gt_of_ne hpr with h4 | h4
          · exact ⟨p, r, q, hap, har, haq, h4, h3, hqs', s23 _ _ _ _ h1⟩
          · exact ⟨r, p, q, har, hap, haq, h4, h2, hqs', s12 _ _ _ _ (s23 _ _ _ _ h1)⟩
      · rcases lt_or_gt_of_ne hpr with h3 | h3
        · exact ⟨q, p, r, haq, hap, har, h2, h3, hrs', s12 _ _ _ _ h1⟩
        · rcases lt_or_gt_of_ne hqr with h4 | h4
          · exact ⟨q, r, p, haq, har, hap, h4, h3, hps', s23 _ _ _ _ (s12 _ _ _ _ h1)⟩
          · exact ⟨r, q, p, har, haq, hap, h4, h2, hps', s12 _ _ _ _ (s23 _ _ _ _ (s12 _ _ _ _ h1))⟩
    rcases pass2 with ⟨b1, c1, d1, hab1, hac1, had1, hbc1, hcd1, hds1, hfin⟩
    have hgpm := ((Bool.and_eq_true _ _).mp hm).2
    unfold validGP3_6 at hgpm
    have hq := (List.all_eq_true.mp hgpm) (a, b1, c1, d1, s)
      (gp3Tuples6_complete a b1 c1 d1 s hab1 hac1 had1 has hbc1 hcd1 hds1)
    dsimp only at hq
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hq
    tauto
  unfold valid6 validP4_6 validGP3_6
  rw [Bool.and_eq_true]; constructor
  · rw [List.all_eq_true]
    rintro ⟨a, b, c, d⟩ hmem
    rcases p4Tuples6_sound _ hmem with ⟨hab, hbc, hcd⟩
    dsimp only at hab hbc hcd ⊢
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_contra hc; push Not at hc
    simp only [hch_m'] at hc
    let σ := π.symm
    apply hP4_all (σ a) (σ b) (σ c) (σ d)
      (fun h => ne_of_lt hab (σ.injective h))
      (fun h => ne_of_lt (hab.trans hbc) (σ.injective h))
      (fun h => ne_of_lt (hab.trans (hbc.trans hcd)) (σ.injective h))
      (fun h => ne_of_lt hbc (σ.injective h))
      (fun h => ne_of_lt (hbc.trans hcd) (σ.injective h))
      (fun h => ne_of_lt hcd (σ.injective h))
    dsimp only [σ]
    cases r <;> simp at hc <;> exact ⟨by omega, by omega, by omega⟩
  · rw [List.all_eq_true]
    rintro ⟨a, b, c, d, e⟩ hmem
    rcases gp3Tuples6_sound _ hmem with ⟨hab, hac, had, hae, hbc, hcd, hde⟩
    dsimp only at hab hac had hae hbc hcd hde ⊢
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_contra hc; push Not at hc
    simp only [hch_m'] at hc
    let σ := π.symm
    apply hGP3_all (σ a) (σ b) (σ c) (σ d) (σ e)
      (fun h => hab (σ.injective h)) (fun h => hac (σ.injective h))
      (fun h => had (σ.injective h)) (fun h => hae (σ.injective h))
      (fun h => ne_of_lt hbc (σ.injective h))
      (fun h => ne_of_lt (hbc.trans hcd) (σ.injective h))
      (fun h => ne_of_lt (hbc.trans (hcd.trans hde)) (σ.injective h))
      (fun h => ne_of_lt hcd (σ.injective h))
      (fun h => ne_of_lt (hcd.trans hde) (σ.injective h))
      (fun h => ne_of_lt hde (σ.injective h))
    cases r <;> simp at hc <;> exact ⟨by nlinarith, by nlinarith⟩

theorem valid6_in_seed_orbit {m : Key6} (hm : valid6 m.val = true) :
    ∃ (s : Fin 16) (π : Equiv.Perm (Fin 6)) (refl : Bool),
      applySymmKey6 (seed6Key s) π refl = m := by
  -- 1. The first five labels give a valid key. (π5, r5) takes seedKey5 s5 to restrict6to5 m, so
  -- (π5.symm, r5) takes restrict6to5 m back to seedKey5 s5.
  rcases valid5_in_seed_orbit (valid5_restrict6to5 hm) with ⟨s5, π5, r5, h5eq⟩
  let m' := applySymmKey6 m (liftPerm56 π5.symm) r5
  -- m' is valid6 and restricts to seedKey5 s5
  have hm'_res : restrict6to5 m' = seedKey5 s5 := by
    apply chiOfKey5_injective
    have hinv5 : applySymmKey5 (restrict6to5 m) π5.symm r5 = seedKey5 s5 := by
      rw [← h5eq]; exact applySymmKey5_inv (seedKey5 s5) π5.symm r5
    rw [← hinv5]
    funext a b c
    have hmatch : ∀ k : Key6, chiOfKey5 (restrict6to5 k) a b c = chi6OfMask k.val a.castSucc b.castSucc c.castSucc :=
      fun k => chiOfKey5_restrict6to5 k a b c
    rw [hmatch m', chi6OfMask_applySymmKey6]
    have hlift : ∀ x : Fin 5, (liftPerm56 π5.symm).symm x.castSucc = (π5 x).castSucc := by
      intro x; simp [liftPerm56]
    rw [hlift a, hlift b, hlift c, ← chiOfKey5_restrict6to5 m (π5 a) (π5 b) (π5 c)]
    unfold applySymmKey5
    cases r5
    · simp [chiOfKey5_relabel]
    · simp [chiOfKey5_neg, chiOfKey5_relabel]
  have hm'_val : valid6 m'.val = true := valid6_applySymmKey6 hm (liftPerm56 π5.symm) r5
  -- 2. By dfs20_complete, m'.val ∈ extSearch6 (seedKey5 s5)
  have hm'_in_dfs : m'.val ∈ extSearch6 (seedKey5 s5) := by
    apply dfs20_complete _ _ m'.val m'.isLt
    · intro pos hpos
      rw [Bool.and_eq_true]
      refine ⟨?_, okP4At_of_validP4 ((Bool.and_eq_true _ _).mp hm'_val).1 pos hpos⟩
      have hbit_eq : key6Bit (m'.val &&& ((1 <<< (pos + 1)) - 1)) pos = key6Bit m'.val pos := by
        rw [key6Bit_eq_testBit, key6Bit_eq_testBit, Nat.testBit_and,
            show (1 <<< (pos + 1)) = 2 ^ (pos + 1) by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one]; simp
      rw [hbit_eq]
      cases h5 : baseBit5Of6 pos with
      | none => rfl
      | some t5 =>
        have hpos_eq : (![0, 1, 2, 4, 5, 7, 10, 11, 13, 16] : Fin 10 → ℕ) t5 = pos := by
          interval_cases pos <;> simp [baseBit5Of6] at h5 <;> subst h5 <;> rfl
        have hb5 : key5Bit (restrict6to5 m') t5 = key6Bit m'.val pos := by
          unfold restrict6to5; dsimp only; rw [key5Bit_packKey5, hpos_eq]
        rw [hm'_res] at hb5
        simp [hb5]
    · exact ((Bool.and_eq_true _ _).mp hm'_val).2
  -- 3. Extract matching witness w ∈ ext6Wits and invert (liftPerm56 π5.symm, r5)
  have hex_w := List.any_eq_true.mp (List.all_eq_true.mp (checkExt6_all.1 s5) m'.val hm'_in_dfs)
  rcases hex_w with ⟨w, hw_mem, hw_eq⟩
  have hw_m : w.1 = m'.val := beq_iff_eq.mp hw_eq
  have hw_ok := List.all_eq_true.mp checkExt6_all.2 w hw_mem
  unfold checkRel6Fun at hw_ok
  rw [Bool.and_eq_true] at hw_ok
  have hf_inj : Function.Injective w.2.2.1 := by
    intro a b hab
    have h := List.all_eq_true.mp (List.all_eq_true.mp hw_ok.1 a (List.mem_finRange a)) b (List.mem_finRange b)
    simp only [hab, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
    exact h
  let πw : Equiv.Perm (Fin 6) := mkPerm6 w.2.2.1 (Finite.injective_iff_bijective.mp hf_inj)
  have hsymm_w : applySymmKey6 (seed6Key w.2.1) πw w.2.2.2 = m' := by
    apply chi6OfMask_eq_of_key6Bit
    intro a b c
    rw [chi6OfMask_applySymmKey6]
    have h1 := chi6OfMask_isAltSign (seed6Key w.2.1).val
    have h2 := chi6OfMask_isAltSign m'.val
    have h1s : IsAltSign (fun x y z => (if w.2.2.2 then -1 else 1) * chi6OfMask (seed6Key w.2.1).val x y z) :=
      ⟨fun x y z hxy hxz hyz => by rcases h1.1 x y z hxy hxz hyz with h | h <;> cases w.2.2.2 <;> simp [h],
       fun x y z => by dsimp only; rw [h1.2.1]; ring,
       fun x y z => by dsimp only; rw [h1.2.2]; ring⟩
    have h2p : IsAltSign (fun x y z => chi6OfMask m'.val (πw x) (πw y) (πw z)) :=
      ⟨fun x y z hxy hxz hyz => h2.1 _ _ _ (fun h => hxy (πw.injective h))
         (fun h => hxz (πw.injective h)) (fun h => hyz (πw.injective h)),
       fun x y z => h2.2.1 _ _ _, fun x y z => h2.2.2 _ _ _⟩
    have hall_tr := altSign_eq_of_lt h1s h2p fun x y z hxy hyz => by
      rcases (tri6_roundtrip x y z hxy hyz).2 with ⟨t, _, ht⟩
      have hchk := List.all_eq_true.mp hw_ok.2 t (List.mem_finRange t)
      rw [ht, hw_m] at hchk
      dsimp only at hchk
      simp only [beq_iff_eq] at hchk
      change _ = chi6OfMask m'.val (w.2.2.1 x) (w.2.2.1 y) (w.2.2.1 z)
      cases hr : w.2.2.2 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at hchk ⊢ <;> omega
    simpa using hall_tr (πw.symm a) (πw.symm b) (πw.symm c)
  refine ⟨w.2.1, liftPerm56 π5 * πw, xor w.2.2.2 r5, ?_⟩
  rw [← applySymmKey6_comp, hsymm_w]
  have hsym : liftPerm56 π5 = (liftPerm56 π5.symm).symm := by
    ext x; by_cases h : x.val < 5 <;> simp [liftPerm56, h]
  rw [hsym]; exact applySymmKey6_inv m (liftPerm56 π5.symm) r5

theorem exists_config_of_valid6 {m : Key6} (hm : valid6 m.val = true) :
    ∃ P : Fin 6 → Pt2, IsConfig P ∧ key6Of P = m := by
  rcases valid6_in_seed_orbit hm with ⟨s, π, r, hsym⟩
  refine ⟨applySymmConfig6 (seed6Config s) π r, applySymmConfig6_isConfig (isConfig_seed6Config s) π r, ?_⟩
  rw [key6Of_applySymmConfig6 (isConfig_seed6Config s) π r, key6Of_seed6Config s, hsym]

/-! ### 5. Orbit Disjointness & Edge-Split Stabilizer DFS (`11,904` Chirotopes) -/

/-- Unoriented edge-split invariant: `min(pos, 4 - pos)` where `pos = |{w ≠ u, v | χ(u, v, w) = 1}|`. -/
def edgeSplit6 (m : ℕ) (u v : Fin 6) : ℕ :=
  let pos := (Finset.univ.filter fun w : Fin 6 => w ≠ u ∧ w ≠ v ∧ chi6OfMask m u v w = 1).card
  min pos (4 - pos)

theorem edgeSplit6_applySymm (m : Key6) (π : Equiv.Perm (Fin 6)) (r : Bool) (u v : Fin 6) (huv : u ≠ v) :
    edgeSplit6 (applySymmKey6 m π r).val (π u) (π v) = edgeSplit6 m.val u v := by
  unfold edgeSplit6
  have halt := chi6OfMask_isAltSign m.val
  let S1 := Finset.univ.filter fun w : Fin 6 => w ≠ π u ∧ w ≠ π v ∧ chi6OfMask (applySymmKey6 m π r).val (π u) (π v) w = 1
  let S2 := Finset.univ.filter fun w : Fin 6 => w ≠ u ∧ w ≠ v ∧ chi6OfMask m.val u v w = 1
  let S2neg := Finset.univ.filter fun w : Fin 6 => w ≠ u ∧ w ≠ v ∧ chi6OfMask m.val u v w = -1
  cases r
  · have hcard : S1.card = S2.card := by
      refine Finset.card_bij (fun w _ => π.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [chi6OfMask_applySymmKey6] at hw
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_apply_apply] at hw
        exact ⟨fun h => hw.1 (by rw [← h, Equiv.apply_symm_apply]),
               fun h => hw.2.1 (by rw [← h, Equiv.apply_symm_apply]), hw.2.2⟩
      · intro a _ b _ h; exact π.symm.injective h
      · intro w hw
        refine ⟨π w, ?_, Equiv.symm_apply_apply π w⟩
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [chi6OfMask_applySymmKey6]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_apply_apply]
        exact ⟨fun h => hw.1 (π.injective h), fun h => hw.2.1 (π.injective h), hw.2.2⟩
    rw [hcard]
  · have hcard : S1.card = S2neg.card := by
      refine Finset.card_bij (fun w _ => π.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [S1, S2neg, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [chi6OfMask_applySymmKey6] at hw
        simp only [↓reduceIte, neg_mul, one_mul, Equiv.symm_apply_apply] at hw
        exact ⟨fun h => hw.1 (by rw [← h, Equiv.apply_symm_apply]),
               fun h => hw.2.1 (by rw [← h, Equiv.apply_symm_apply]), by omega⟩
      · intro a _ b _ h; exact π.symm.injective h
      · intro w hw
        refine ⟨π w, ?_, Equiv.symm_apply_apply π w⟩
        simp only [S1, S2neg, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [chi6OfMask_applySymmKey6]
        simp only [↓reduceIte, neg_mul, one_mul, Equiv.symm_apply_apply]
        exact ⟨fun h => hw.1 (π.injective h), fun h => hw.2.1 (π.injective h), by omega⟩
    have hsum4 : S2.card + S2neg.card = 4 := by
      have hunion : S2 ∪ S2neg = Finset.univ.filter (fun w : Fin 6 => w ≠ u ∧ w ≠ v) := by
        ext w; simp only [S2, S2neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          rcases halt.1 u v w huv h1.symm h2.symm with hs | hs
          · exact Or.inl ⟨h1, h2, hs⟩
          · exact Or.inr ⟨h1, h2, hs⟩
      have hdisj : Disjoint S2 S2neg := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [S2, S2neg, Finset.mem_filter] at h1 h2; omega
      have h4 : (Finset.univ.filter (fun w : Fin 6 => w ≠ u ∧ w ≠ v)).card = 4 := by
        have hcomp : Finset.univ.filter (fun w : Fin 6 => w ≠ u ∧ w ≠ v) = (Finset.univ \ {u, v}) := by
          ext w; simp
        rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair huv]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, h4]
    dsimp only
    change min S1.card (4 - S1.card) = min S2.card (4 - S2.card)
    rw [hcard, show S2neg.card = 4 - S2.card by omega, show 4 - (4 - S2.card) = S2.card by omega, min_comm]

/-- Number of ordered triples `(a, b, d)` enclosing `v` (invariant under `S₆ × ℤ₂`). -/
def enc6 (m : ℕ) (v : Fin 6) : ℕ :=
  (Finset.univ.filter fun t : Fin 6 × Fin 6 × Fin 6 =>
    t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 ≠ v ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    chi6OfMask m t.1 t.2.1 v = chi6OfMask m t.2.1 t.2.2 v ∧
    chi6OfMask m t.2.1 t.2.2 v = chi6OfMask m t.2.2 t.1 v).card

/-- Number of ordered `(x, a, b)` where triangle `(v, a, b)` encloses `x` (invariant under `S₆ × ℤ₂`). -/
def partEnc6 (m : ℕ) (v : Fin 6) : ℕ :=
  (Finset.univ.filter fun t : Fin 6 × Fin 6 × Fin 6 =>
    t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 ≠ v ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    chi6OfMask m v t.2.1 t.1 = chi6OfMask m t.2.1 t.2.2 t.1 ∧
    chi6OfMask m t.2.1 t.2.2 t.1 = chi6OfMask m t.2.2 v t.1).card

def vInv6 (m : ℕ) (v : Fin 6) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (enc6 m v, partEnc6 m v,
   (Finset.univ.filter fun u : Fin 6 => u ≠ v ∧ edgeSplit6 m v u = 0).card,
   (Finset.univ.filter fun u : Fin 6 => u ≠ v ∧ edgeSplit6 m v u = 1).card,
   (Finset.univ.filter fun u : Fin 6 => u ≠ v ∧ edgeSplit6 m v u = 2).card)

def gInv6 (m : ℕ) : Multiset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.univ : Finset (Fin 6)).val.map (vInv6 m)

theorem vInv6_applySymm (m : Key6) (π : Equiv.Perm (Fin 6)) (r : Bool) (v : Fin 6) :
    vInv6 (applySymmKey6 m π r).val (π v) = vInv6 m.val v := by
  have hbij3 : ∀ (P1 P2 : Fin 6 × Fin 6 × Fin 6 → Prop) [DecidablePred P1] [DecidablePred P2],
      (∀ t, P1 t ↔ P2 (π.symm t.1, π.symm t.2.1, π.symm t.2.2)) →
      (Finset.univ.filter P1).card = (Finset.univ.filter P2).card := by
    intro P1 P2 _ _ hiff
    refine Finset.card_bij (fun t _ => (π.symm t.1, π.symm t.2.1, π.symm t.2.2))
      (fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact (hiff t).mp ht)
      (fun a _ b _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (π.symm.injective h.1) (Prod.ext (π.symm.injective h.2.1) (π.symm.injective h.2.2)))
      (fun t ht => ⟨(π t.1, π t.2.1, π t.2.2), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [hiff]; simpa using ht, by simp⟩)
  have henc : enc6 (applySymmKey6 m π r).val (π v) = enc6 m.val v := by
    unfold enc6; apply hbij3; intro t
    simp only [chi6OfMask_applySymmKey6, Equiv.symm_apply_apply]
    have hne : ∀ x y : Fin 6, x ≠ y ↔ π.symm x ≠ π.symm y := fun x y =>
      ⟨fun h e => h (π.symm.injective e), fun h e => h (congrArg π.symm e)⟩
    have hnev : ∀ x : Fin 6, x ≠ π v ↔ π.symm x ≠ v := fun x => by
      rw [hne x (π v), Equiv.symm_apply_apply]
    rw [hnev t.1, hnev t.2.1, hnev t.2.2, hne t.1 t.2.1, hne t.1 t.2.2, hne t.2.1 t.2.2]
    cases r <;> simp
  have hpart : partEnc6 (applySymmKey6 m π r).val (π v) = partEnc6 m.val v := by
    unfold partEnc6; apply hbij3; intro t
    simp only [chi6OfMask_applySymmKey6, Equiv.symm_apply_apply]
    have hne : ∀ x y : Fin 6, x ≠ y ↔ π.symm x ≠ π.symm y := fun x y =>
      ⟨fun h e => h (π.symm.injective e), fun h e => h (congrArg π.symm e)⟩
    have hnev : ∀ x : Fin 6, x ≠ π v ↔ π.symm x ≠ v := fun x => by
      rw [hne x (π v), Equiv.symm_apply_apply]
    rw [hnev t.1, hnev t.2.1, hnev t.2.2, hne t.1 t.2.1, hne t.1 t.2.2, hne t.2.1 t.2.2]
    cases r <;> simp
  have hsp : ∀ k : ℕ,
      (Finset.univ.filter fun u : Fin 6 => u ≠ π v ∧ edgeSplit6 (applySymmKey6 m π r).val (π v) u = k).card =
      (Finset.univ.filter fun u : Fin 6 => u ≠ v ∧ edgeSplit6 m.val v u = k).card := by
    intro k
    refine Finset.card_bij (fun u _ => π.symm u) ?_ (fun a _ b _ h => π.symm.injective h) ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hne : π.symm u ≠ v := fun h => hu.1 (by rw [← h, Equiv.apply_symm_apply])
      have hs := edgeSplit6_applySymm m π r v (π.symm u) hne.symm
      rw [Equiv.apply_symm_apply] at hs
      exact ⟨hne, hs.symm.trans hu.2⟩
    · intro u hu
      refine ⟨π u, ?_, Equiv.symm_apply_apply π u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨fun h => hu.1 (π.injective h), (edgeSplit6_applySymm m π r v u hu.1.symm).trans hu.2⟩
  unfold vInv6; rw [henc, hpart, hsp 0, hsp 1, hsp 2]

theorem gInv6_applySymm (m : Key6) (π : Equiv.Perm (Fin 6)) (r : Bool) :
    gInv6 (applySymmKey6 m π r).val = gInv6 m.val := by
  unfold gInv6
  have hmap : (Finset.univ : Finset (Fin 6)).val.map π = (Finset.univ : Finset (Fin 6)).val := by
    have h := congrArg Finset.val (Finset.map_univ_equiv π)
    simpa only [Finset.map_val, Equiv.toEmbedding_apply] using h
  conv_lhs => rw [← hmap]
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ => vInv6_applySymm m π r v

private theorem seed6_gInv_distinct :
    ∀ s1 s2 : Fin 16, s1 ≠ s2 → gInv6 (seed6Key s1).val ≠ gInv6 (seed6Key s2).val := by
  decide

/-- The `S₆ × ℤ₂`-orbit of `seed6Key s` as a `Finset Key6` (defined via `Set.toFinite` to avoid
kernel reduction of the `720`-element `Fintype (Equiv.Perm (Fin 6))`). -/
noncomputable def seed6Orbit (s : Fin 16) : Finset Key6 :=
  (Set.toFinite { m : Key6 | ∃ (π : Equiv.Perm (Fin 6)) (r : Bool),
    applySymmKey6 (seed6Key s) π r = m }).toFinset

theorem mem_seed6Orbit {s : Fin 16} {m : Key6} :
    m ∈ seed6Orbit s ↔ ∃ (π : Equiv.Perm (Fin 6)) (r : Bool), applySymmKey6 (seed6Key s) π r = m := by
  simp [seed6Orbit]

theorem seed6Orbit_disjoint {s1 s2 : Fin 16} (hne : s1 ≠ s2) :
    Disjoint (seed6Orbit s1) (seed6Orbit s2) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rcases mem_seed6Orbit.mp hm1 with ⟨π1, r1, rfl⟩
  rcases mem_seed6Orbit.mp hm2 with ⟨π2, r2, heq⟩
  have h1 := gInv6_applySymm (seed6Key s1) π1 r1
  have h2 := gInv6_applySymm (seed6Key s2) π2 r2
  rw [heq] at h2
  exact seed6_gInv_distinct s1 s2 hne (h1.symm.trans h2)

/-- Polymorphic orbit-stabilizer counting (avoids unfolding concrete `Fintype G`). -/
private theorem orbit_card_mul_stab_card {G α β : Type*} [Fintype G] [DecidableEq α] [DecidableEq β]
    (mul : G → G → G) (inv : G → G)
    (hmul_inv_cancel : ∀ a b, mul (inv a) (mul a b) = b)
    (hmul_cancel_left : ∀ a b c, mul a b = mul a c → b = c)
    (act : G → α) (x0 : α)
    (hshift : ∀ g0 g, act g = act g0 ↔ act (mul (inv g0) g) = x0)
    (hshift_inv : ∀ g0 g, act g = x0 → act (mul g0 g) = act g0)
    (orb : Finset α) (horb : ∀ y, y ∈ orb ↔ ∃ g : G, act g = y)
    (φ : G → β) (hφ : Function.Injective φ) (L : List β) (hnodup : L.Nodup)
    (hL1 : ∀ g : G, act g = x0 → φ g ∈ L)
    (hL2 : ∀ p ∈ L, ∃ g : G, act g = x0 ∧ φ g = p) :
    orb.card * L.length = Fintype.card G := by
  let stab : Finset G := Finset.univ.filter fun g => act g = x0
  have hstab_card : stab.card = L.length := by
    have himg : stab.image φ = L.toFinset := by
      ext p; simp only [stab, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun ⟨g, hg, heq⟩ => heq ▸ hL1 g hg, hL2 p⟩
    rw [← Finset.card_image_of_injective stab hφ, himg, List.toFinset_card_of_nodup hnodup]
  have hfib_eq : ∀ y ∈ orb, (Finset.univ.filter fun g : G => act g = y).card = stab.card := by
    intro y hy
    rcases (horb y).mp hy with ⟨g0, rfl⟩
    refine Finset.card_bij (fun g _ => mul (inv g0) g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hg ⊢
      exact (hshift g0 g).mp hg
    · intro a _ b _ h; exact hmul_cancel_left (inv g0) a b h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hg
      exact ⟨mul g0 g, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hshift_inv g0 g hg,
             hmul_inv_cancel g0 g⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := act) (s := (Finset.univ : Finset G))
    (t := orb) (fun g _ => (horb (act g)).mpr ⟨g, rfl⟩)
  rw [Finset.card_univ, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul, hstab_card] at hsum
  exact hsum.symm

/-- Edge-split-pruned stabilizer DFS (`770` total nodes across all `16` seeds). -/
private def stabGo6 (m : Key6) : ℕ → List (Fin 6) → List (List (Fin 6) × Bool)
  | 0, acc =>
    let f : Fin 6 → Fin 6 := fun i => acc[i.val]?.getD 0
    (if checkRel6Fun m.val f false m.val then [(acc, false)] else []) ++
    (if checkRel6Fun m.val f true m.val then [(acc, true)] else [])
  | k + 1, acc =>
    (List.finRange 6).flatMap fun img =>
      if acc.contains img then []
      else if (List.range acc.length).all fun j =>
          if h1 : j < 6 then
            if h2 : acc.length < 6 then
              edgeSplit6 m.val (acc[j]?.getD 0) img == edgeSplit6 m.val ⟨j, h1⟩ ⟨acc.length, h2⟩
            else false
          else false
      then stabGo6 m k (acc ++ [img])
      else []

private def stabSearch6 (m : Key6) : List (List (Fin 6) × Bool) := stabGo6 m 6 []

def stabSize6 : Fin 16 → ℕ := ![1, 2, 2, 6, 1, 1, 1, 2, 2, 6, 2, 4, 2, 10, 2, 12]
def orbSize6 : Fin 16 → ℕ := ![1440, 720, 720, 240, 1440, 1440, 1440, 720, 720, 240, 720, 360, 720, 144, 720, 120]

set_option maxHeartbeats 1600000 in
private theorem stabSearch6_specs :
    (∀ s : Fin 16, (stabSearch6 (seed6Key s)).length = stabSize6 s) ∧
    (∀ s : Fin 16, (stabSearch6 (seed6Key s)).Nodup) ∧
    (∀ s : Fin 16, ∀ p ∈ stabSearch6 (seed6Key s),
      p.1.length = 6 ∧ checkRel6Fun (seed6Key s).val (fun i : Fin 6 => p.1[i.val]?.getD 0) p.2 (seed6Key s).val = true) := by
  refine ⟨by decide, by decide, by decide⟩

theorem seed6Orbit_card (s : Fin 16) : (seed6Orbit s).card = orbSize6 s := by
  let m := seed6Key s
  let G := Equiv.Perm (Fin 6) × Bool
  let act : G → Key6 := fun g => applySymmKey6 m g.1 g.2
  have hstab_complete : ∀ g : G, act g = m → (List.ofFn g.1, g.2) ∈ stabSearch6 m := by
    intro ⟨π, r⟩ hg
    dsimp only [act] at hg
    have hsplit : ∀ j k : Fin 6, j ≠ k → edgeSplit6 m.val (π j) (π k) = edgeSplit6 m.val j k := by
      intro j k hjk
      have h := edgeSplit6_applySymm m π r j k hjk
      rwa [hg] at h
    have hgo : ∀ k (hk : k ≤ 6),
        (List.ofFn π, r) ∈ stabGo6 m k ((List.finRange (6 - k)).map fun j => π ⟨j.val, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hlen : ((List.finRange 6).map fun j => π ⟨j.val, by omega⟩) = List.ofFn π := by
          apply List.ext_getElem (by simp)
          intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]; rfl
        rw [hlen]
        unfold stabGo6
        have hf_eq : (fun i : Fin 6 => (List.ofFn π)[i.val]?.getD 0) = fun i => π i := by
          funext i
          rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; rfl
        have hchk : checkRel6Fun m.val (fun i : Fin 6 => (List.ofFn π)[i.val]?.getD 0) r m.val = true := by
          rw [hf_eq]; unfold checkRel6Fun; rw [Bool.and_eq_true]; constructor
          · simp only [List.all_eq_true, List.mem_finRange, true_implies]
            intro a b; by_cases h : π a = π b
            · simp [π.injective h]
            · simp [beq_eq_false_iff_ne.mpr h]
          · simp only [List.all_eq_true, List.mem_finRange, true_implies]
            intro t
            rcases htl : tri6List t with ⟨a, b, c⟩
            have h1 := chi6OfMask_applySymmKey6 m π r (π a) (π b) (π c)
            rw [hg] at h1
            simp only [Equiv.symm_apply_apply] at h1
            dsimp only
            cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, beq_iff_eq] at h1 ⊢ <;> omega
        dsimp only
        cases r <;> simp only [hchk, ↓reduceIte, List.mem_append, List.mem_singleton, true_or, or_true]
      | succ k ih =>
        intro hk
        let cur := 6 - (k + 1)
        have hcur : cur < 6 := by omega
        let pref := (List.finRange cur).map fun j => π ⟨j.val, by omega⟩
        have hpref_len : pref.length = cur := by simp [pref]
        have hih := ih (by omega)
        have hstep : ((List.finRange (6 - k)).map fun j => π ⟨j.val, by omega⟩) = pref ++ [π ⟨cur, hcur⟩] := by
          apply List.ext_getElem (by simp [pref, cur]; omega)
          intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          by_cases hic : i < cur
          · rw [List.getElem_append_left (by omega)]
            simp [pref]
          · have hie : i = cur := by simp at h1; omega
            subst hie
            rw [List.getElem_append_right (by omega)]
            simp [hpref_len]
        rw [hstep] at hih
        change (List.ofFn π, r) ∈ stabGo6 m (k + 1) pref
        unfold stabGo6
        rw [List.mem_flatMap]
        refine ⟨π ⟨cur, hcur⟩, List.mem_finRange _, ?_⟩
        have hnotc : pref.contains (π ⟨cur, hcur⟩) = false := by
          rw [Bool.eq_false_iff]; intro hc
          rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨j, _, hjeq⟩
          have hjlt : j.val < cur := j.isLt
          have hveq : j.val = cur := congrArg (Fin.val : Fin 6 → ℕ) (π.injective hjeq)
          omega
        have hok_sp : ((List.range pref.length).all fun j =>
            if h1 : j < 6 then
              if h2 : pref.length < 6 then
                edgeSplit6 m.val (pref[j]?.getD 0) (π ⟨cur, hcur⟩) == edgeSplit6 m.val ⟨j, h1⟩ ⟨pref.length, h2⟩
              else false
            else false) = true := by
          rw [List.all_eq_true]; intro j hj
          have hjlt : j < cur := by rw [hpref_len] at hj; exact List.mem_range.mp hj
          have h1 : j < 6 := by omega
          have h2 : pref.length < 6 := by omega
          have hget : pref[j]?.getD 0 = π ⟨j, h1⟩ := by
            have : j < pref.length := by omega
            simp [pref, List.getElem?_eq_getElem this]
          have hcur_eq : (⟨pref.length, h2⟩ : Fin 6) = ⟨cur, hcur⟩ := Fin.ext hpref_len
          simp only [h1, h2, ↓reduceDIte, hget, hcur_eq, beq_iff_eq]
          exact hsplit ⟨j, h1⟩ ⟨cur, hcur⟩ (fun h => by have := congrArg (Fin.val : Fin 6 → ℕ) h; dsimp only at this; omega)
        simp only [hnotc, Bool.false_eq_true, ↓reduceIte, hok_sp]
        exact hih
    simpa [stabSearch6] using hgo 6 (le_rfl)
  have hL2 : ∀ p ∈ stabSearch6 m, ∃ g : G, act g = m ∧ (List.ofFn g.1, g.2) = p := by
    intro p hmem
    have hsp := stabSearch6_specs.2.2 s p hmem
    have hchk := hsp.2
    unfold checkRel6Fun at hchk; rw [Bool.and_eq_true] at hchk
    let f : Fin 6 → Fin 6 := fun i => p.1[i.val]?.getD 0
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      have h := List.all_eq_true.mp (List.all_eq_true.mp hchk.1 a (List.mem_finRange a)) b (List.mem_finRange b)
      simp only [hab, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h; exact h
    let π := mkPerm6 f (Finite.injective_iff_bijective.mp hf_inj)
    have hfix : act (π, p.2) = m := by
      apply chi6OfMask_eq_of_key6Bit
      intro a b c; rw [chi6OfMask_applySymmKey6]
      have h1 := chi6OfMask_isAltSign m.val
      have h1s : IsAltSign (fun x y z => (if p.2 then -1 else 1) * chi6OfMask m.val x y z) :=
        ⟨fun x y z hxy hxz hyz => by rcases h1.1 x y z hxy hxz hyz with h | h <;> cases p.2 <;> simp [h],
         fun x y z => by dsimp only; rw [h1.2.1]; ring,
         fun x y z => by dsimp only; rw [h1.2.2]; ring⟩
      have h2p : IsAltSign (fun x y z => chi6OfMask m.val (π x) (π y) (π z)) :=
        ⟨fun x y z hxy hxz hyz => h1.1 _ _ _ (fun h => hxy (π.injective h))
           (fun h => hxz (π.injective h)) (fun h => hyz (π.injective h)),
         fun x y z => h1.2.1 _ _ _, fun x y z => h1.2.2 _ _ _⟩
      have hall_tr := altSign_eq_of_lt h1s h2p fun x y z hxy hyz => by
        rcases (tri6_roundtrip x y z hxy hyz).2 with ⟨t, _, ht⟩
        have h2 := List.all_eq_true.mp hchk.2 t (List.mem_finRange t)
        rw [ht] at h2; dsimp only at h2; simp only [beq_iff_eq] at h2
        change _ = chi6OfMask m.val (f x) (f y) (f z)
        cases hr : p.2 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at h2 ⊢ <;> omega
      simpa using hall_tr (π.symm a) (π.symm b) (π.symm c)
    refine ⟨(π, p.2), hfix, Prod.ext ?_ rfl⟩
    apply List.ext_getElem (by simp [hsp.1])
    intro i h1 h2
    have hlt : i < p.1.length := h2
    dsimp only; rw [List.getElem_ofFn]
    dsimp only [π, mkPerm6]; rw [Equiv.ofBijective_apply]; dsimp only [f]
    rw [List.getElem?_eq_getElem hlt]; rfl
  have hφ_inj : Function.Injective (fun g : G => (List.ofFn g.1, g.2)) := by
    rintro ⟨π1, r1⟩ ⟨π2, r2⟩ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext ?_ h.2
    ext i
    have hgi := congrArg (fun l => l[i.val]?) h.1
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
        List.getElem_ofFn, List.getElem_ofFn] at hgi
    exact congrArg (Fin.val : Fin 6 → ℕ) (Option.some.inj hgi)
  have hmul_card := orbit_card_mul_stab_card (G := G)
    (mul := fun a b => (a.1 * b.1, xor b.2 a.2))
    (inv := fun a => (a.1.symm, a.2))
    (hmul_inv_cancel := fun a b => by
      refine Prod.ext (by ext x; simp [Equiv.Perm.mul_apply]) ?_
      cases a.2 <;> cases b.2 <;> rfl)
    (hmul_cancel_left := fun a b c h => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      refine Prod.ext (mul_left_cancel h1) ?_
      cases a2 <;> cases b2 <;> cases c2 <;> first | rfl | cases h2)
    (act := act) (x0 := m)
    (hshift := fun g0 g => by
      constructor
      · intro h
        have := congrArg (fun k => applySymmKey6 k g0.1.symm g0.2) h
        dsimp only [act] at this ⊢
        rw [applySymmKey6_comp, applySymmKey6_inv] at this
        exact this
      · intro h
        have := congrArg (fun k => applySymmKey6 k g0.1 g0.2) h
        dsimp only [act] at this ⊢
        rw [applySymmKey6_comp] at this
        have h1 : g0.1 * (g0.1.symm * g.1) = g.1 := by ext x; simp [Equiv.Perm.mul_apply]
        have h2 : xor (xor g.2 g0.2) g0.2 = g.2 := by cases g.2 <;> cases g0.2 <;> rfl
        rw [h1, h2] at this; exact this)
    (hshift_inv := fun g0 g hg => by
      dsimp only [act] at hg ⊢
      rw [← applySymmKey6_comp, hg])
    (orb := seed6Orbit s)
    (horb := fun y => by
      rw [mem_seed6Orbit]
      exact ⟨fun ⟨π, r, h⟩ => ⟨(π, r), h⟩, fun ⟨g, h⟩ => ⟨g.1, g.2, h⟩⟩)
    (φ := fun g => (List.ofFn g.1, g.2)) hφ_inj (stabSearch6 m) (stabSearch6_specs.2.1 s)
    hstab_complete hL2
  have hGcard : Fintype.card G = 1440 := by
    simp [G, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial]
  rw [stabSearch6_specs.1 s, hGcard] at hmul_card
  have hprod : orbSize6 s * stabSize6 s = 1440 := by fin_cases s <;> decide
  have hpos : 0 < stabSize6 s := by fin_cases s <;> decide
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul_card.trans hprod.symm)

theorem realizableChirotopes_6_ncard : (RealizableChirotopes 6).ncard = 11904 := by
  let U : Finset Key6 := Finset.univ.biUnion seed6Orbit
  have hU_card : U.card = 11904 := by
    rw [Finset.card_biUnion (fun s1 _ s2 _ hne => seed6Orbit_disjoint hne)]
    simp only [seed6Orbit_card]
    decide
  have himg : (fun m : Key6 => chi6OfMask m.val) '' (U : Set Key6) = RealizableChirotopes 6 := by
    ext χ; constructor
    · rintro ⟨m, hm, rfl⟩
      rcases Finset.mem_biUnion.mp hm with ⟨s, _, hms⟩
      rcases mem_seed6Orbit.mp hms with ⟨π, r, rfl⟩
      refine ⟨applySymmConfig6 (seed6Config s) π r,
        applySymmConfig6_isConfig (isConfig_seed6Config s) π r, ?_⟩
      rw [← chi6OfMask_key6Of (applySymmConfig6_isConfig (isConfig_seed6Config s) π r),
          key6Of_applySymmConfig6 (isConfig_seed6Config s) π r, key6Of_seed6Config s]
    · rintro ⟨P, hP, rfl⟩
      rcases valid6_in_seed_orbit (valid6_key6Of hP) with ⟨s, π, r, hsym⟩
      refine ⟨key6Of P, ?_, chi6OfMask_key6Of hP⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨s, Finset.mem_univ s, mem_seed6Orbit.mpr ⟨π, r, hsym⟩⟩
  have hinj : Function.Injective (fun m : Key6 => chi6OfMask m.val) :=
    fun a b h => chi6OfMask_eq_of_key6Bit fun i j k => congrFun (congrFun (congrFun h i) j) k
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hU_card]

/-! ### 6. Pruned Radial-Fibre DFS (`2,998` Nodes) & Double-Counting (`9,048` Classes) -/

private def okRadAt (target : ℕ) (pos : ℕ) (m : ℕ) : Bool :=
  (radByMax6[pos]?.getD []).all fun (i, j, l, k) =>
    let cm := chi6OfMask m; let ct := chi6OfMask target
    decide (0 < cm i j l + cm i l k + cm i k j) ==
    decide (0 < ct i j l + ct i l k + ct i k j)

private def radFibreSearch6 (target : ℕ) : List ℕ :=
  dfs20 (fun pos pref => okP4At pos pref && okRadAt target pos pref) validGP3_6 20 0

def fibSize6 : Fin 16 → ℕ := ![1, 1, 3, 1, 1, 3, 2, 1, 5, 2, 1, 1, 1, 1, 1, 1]

private def hasFlipMask6 (m1 m2 : ℕ) : Bool :=
  (List.finRange 6).any fun u =>
  (List.finRange 6).any fun v =>
    if !(u < v) then false
    else (List.finRange 20).all fun t =>
      let (a, b, c) := tri6List t
      let hasEdge := (u == a || u == b || u == c) && (v == a || v == b || v == c)
      if hasEdge then key6Bit m1 t.val == !(key6Bit m2 t.val)
      else key6Bit m1 t.val == key6Bit m2 t.val

set_option maxHeartbeats 1600000 in
private theorem radFibreSearch6_specs :
    (∀ s : Fin 16, (radFibreSearch6 (seed6Key s).val).length = fibSize6 s) ∧
    (∀ s : Fin 16, (radFibreSearch6 (seed6Key s).val).Nodup) ∧
    (∀ s : Fin 16, ∀ m ∈ radFibreSearch6 (seed6Key s).val,
      m < 1048576 ∧ valid6 m = true ∧
      (List.finRange 6).all (fun i =>
        (List.finRange 6).all fun j =>
        (List.finRange 6).all fun l =>
        (List.finRange 6).all fun k =>
          if i == j || i == l || i == k || !(j < l) || !(l < k) then true
          else decide (0 < chi6OfMask m i j l + chi6OfMask m i l k + chi6OfMask m i k j) ==
               decide (0 < chi6OfMask (seed6Key s).val i j l +
                 chi6OfMask (seed6Key s).val i l k + chi6OfMask (seed6Key s).val i k j)) = true) ∧
    (∀ s : Fin 16, (s = 2 ∨ s = 5 ∨ s = 6 ∨ s = 8) →
      (radFibreSearch6 (seed6Key s).val).any (fun m1 =>
        (radFibreSearch6 (seed6Key s).val).any (fun m2 => hasFlipMask6 m1 m2)) = true) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem seed6_class_fibre_card (s : Fin 16) :
    (classChirotopes (equivClassOf (seed6Config s))).ncard = fibSize6 s := by
  let L := radFibreSearch6 (seed6Key s).val
  have hrad_iff : ∀ P Q : Fin 6 → Pt2, IsConfig P → IsConfig Q →
      (SameRadialSystem P Q ↔
        ∀ i j l k : Fin 6, i ≠ j → i ≠ l → i ≠ k → j < l → l < k →
          (0 < chirotopeOf P i j l + chirotopeOf P i l k + chirotopeOf P i k j ↔
           0 < chirotopeOf Q i j l + chirotopeOf Q i l k + chirotopeOf Q i k j)) := by
    intro P Q hP hQ
    rw [sameRadialSystem_iff_majority hP hQ]
    constructor
    · intro h i j l k hij hil hik hjl hlk
      exact h i j l k hij hil hik (ne_of_lt hjl) (ne_of_lt (hjl.trans hlk)) (ne_of_lt hlk)
    · intro h i j k l hij hik hil hjk hjl hkl
      have ha := chirotopeOf_isAltSign hP; have hb := chirotopeOf_isAltSign hQ
      have hcycmaj : ∀ (f : Fin 6 → Fin 6 → Fin 6 → ℤ), IsAltSign f →
          ∀ x y z w : Fin 6, f x y w + f x w z + f x z y = -(f x y z + f x z w + f x w y) := by
        intro f hf x y z w
        have s1 := hf.2.2 x y w; have s2 := hf.2.2 x w z; have s3 := hf.2.2 x z y; omega
      have hne0 : ∀ (f : Fin 6 → Fin 6 → Fin 6 → ℤ), IsAltSign f →
          ∀ x y z w : Fin 6, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
            f x y z + f x z w + f x w y ≠ 0 := by
        intro f hf x y z w h1 h2 h3 h4 h5 h6
        rcases hf.1 x y z h1 h2 h4 with s1 | s1 <;>
        rcases hf.1 x z w h2 h3 h6 with s2 | s2 <;>
        rcases hf.1 x w y h3 h1 h5.symm with s3 | s3 <;> omega
      rcases lt_trichotomy j k with hjk' | heq | hjk'
      · rcases lt_trichotomy k l with hkl' | heq | hkl'
        · exact h i j k l hij hik hil hjk' hkl'
        · exact absurd heq hkl
        · rcases lt_trichotomy j l with hjl' | heq | hjl'
          · have h1 := h i j l k hij hil hik hjl' hkl'
            rw [hcycmaj _ ha i j k l, hcycmaj _ hb i j k l] at h1
            have := hne0 _ ha i j k l hij hik hil hjk hjl hkl
            have := hne0 _ hb i j k l hij hik hil hjk hjl hkl; omega
          · exact absurd heq hjl
          · have h1 := h i l j k hil hij hik hjl' hjk'
            have ca : chirotopeOf P i j k + chirotopeOf P i k l + chirotopeOf P i l j =
                chirotopeOf P i l j + chirotopeOf P i j k + chirotopeOf P i k l := by omega
            have cb : chirotopeOf Q i j k + chirotopeOf Q i k l + chirotopeOf Q i l j =
                chirotopeOf Q i l j + chirotopeOf Q i j k + chirotopeOf Q i k l := by omega
            rwa [ca, cb]
      · exact absurd heq hjk
      · rcases lt_trichotomy j l with hjl' | heq | hjl'
        · have h1 := h i k j l hik hij hil hjk' hjl'
          rw [hcycmaj _ ha i k l j, hcycmaj _ hb i k l j] at h1
          have := hne0 _ ha i k l j hik hil hij hkl hjk.symm hjl.symm
          have := hne0 _ hb i k l j hik hil hij hkl hjk.symm hjl.symm; omega
        · exact absurd heq hjl
        · rcases lt_trichotomy k l with hkl' | heq | hkl'
          · have h1 := h i k l j hik hil hij hkl' hjl'
            have ca : chirotopeOf P i j k + chirotopeOf P i k l + chirotopeOf P i l j =
                chirotopeOf P i k l + chirotopeOf P i l j + chirotopeOf P i j k := by omega
            have cb : chirotopeOf Q i j k + chirotopeOf Q i k l + chirotopeOf Q i l j =
                chirotopeOf Q i k l + chirotopeOf Q i l j + chirotopeOf Q i j k := by omega
            rwa [ca, cb]
          · exact absurd heq hkl
          · have h1 := h i l k j hil hik hij hkl' hjk'
            rw [hcycmaj _ ha i l j k, hcycmaj _ hb i l j k] at h1
            have := hne0 _ ha i l j k hil hij hik hjl.symm hkl.symm hjk
            have := hne0 _ hb i l j k hil hij hik hjl.symm hkl.symm hjk; omega
  have hokRad : ∀ (m : Key6),
      (∀ i j l k : Fin 6, i ≠ j → i ≠ l → i ≠ k → j < l → l < k →
        (0 < chi6OfMask m.val i j l + chi6OfMask m.val i l k + chi6OfMask m.val i k j ↔
         0 < chi6OfMask (seed6Key s).val i j l + chi6OfMask (seed6Key s).val i l k +
           chi6OfMask (seed6Key s).val i k j)) →
      ∀ pos < 20, okRadAt (seed6Key s).val pos (m.val &&& ((1 <<< (pos + 1)) - 1)) = true := by
    intro m hrad pos hpos
    have hmax_bool :
        ((List.finRange 20).all fun p =>
          (radByMax6[p.val]?.getD []).all fun q =>
            q.1 != q.2.1 && q.1 != q.2.2.1 && q.1 != q.2.2.2 &&
            decide (q.2.1 < q.2.2.1) && decide (q.2.2.1 < q.2.2.2) &&
            (List.finRange 20).all fun t =>
              let (x, y, z) := tri6List t
              if (x == q.1 || y == q.1 || z == q.1) &&
                 (x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2) &&
                 (y == q.1 || y == q.2.1 || y == q.2.2.1 || y == q.2.2.2) &&
                 (z == q.1 || z == q.2.1 || z == q.2.2.1 || z == q.2.2.2) then
                decide (triIdx6 x y z ≤ p.val)
              else true) = true := by decide
    have htri_mem : ∀ x y z : Fin 6, x < y → y < z →
        (x, y, z) ∈ (List.finRange 20).map tri6List := by
      have hb : ((List.finRange 6).all fun x => (List.finRange 6).all fun y => (List.finRange 6).all fun z =>
          if !(x < y) || !(y < z) then true else ((List.finRange 20).map tri6List).contains (x, y, z)) = true := by decide
      intro x y z hxy hyz
      rw [List.all_eq_true] at hb
      have h1 := hb x (List.mem_finRange x); rw [List.all_eq_true] at h1
      have h2 := h1 y (List.mem_finRange y); rw [List.all_eq_true] at h2
      have h3 := h2 z (List.mem_finRange z)
      simp only [hxy, hyz, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        List.contains_eq_mem, decide_eq_true_eq] at h3
      exact h3
    have hmax : ∀ p : Fin 20, ∀ q ∈ radByMax6[p.val]?.getD [],
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
        ∀ x y z : Fin 6, x < y → y < z →
          (x = q.1 ∨ y = q.1 ∨ z = q.1) →
          (x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2) →
          (y = q.1 ∨ y = q.2.1 ∨ y = q.2.2.1 ∨ y = q.2.2.2) →
          (z = q.1 ∨ z = q.2.1 ∨ z = q.2.2.1 ∨ z = q.2.2.2) →
          triIdx6 x y z ≤ p.val := by
      intro p q hq
      rw [List.all_eq_true] at hmax_bool
      have hp := hmax_bool p (List.mem_finRange p)
      rw [List.all_eq_true] at hp
      have hqq := hp q hq
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hqq
      refine ⟨hqq.1.1.1.1.1, hqq.1.1.1.1.2, hqq.1.1.1.2, hqq.1.1.2, hqq.1.2,
        fun x y z hxy hyz hhas hx hy hz => ?_⟩
      rcases List.mem_map.mp (htri_mem x y z hxy hyz) with ⟨t, ht, hteq⟩
      have hqt := (List.all_eq_true.mp hqq.2) t ht
      rw [hteq] at hqt
      have hbh : (x == q.1 || y == q.1 || z == q.1) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; rcases hhas with h | h | h <;> simp [h]
      have hbx : (x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; rcases hx with h | h | h | h <;> simp [h]
      have hby : (y == q.1 || y == q.2.1 || y == q.2.2.1 || y == q.2.2.2) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; rcases hy with h | h | h | h <;> simp [h]
      have hbz : (z == q.1 || z == q.2.1 || z == q.2.2.1 || z == q.2.2.2) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; rcases hz with h | h | h | h <;> simp [h]
      dsimp only at hqt
      rw [hbh, hbx, hby, hbz] at hqt
      simp only [and_self, ↓reduceIte, decide_eq_true_eq] at hqt
      exact hqt
    have hbit_eq : ∀ t ≤ pos, key6Bit (m.val &&& ((1 <<< (pos + 1)) - 1)) t = key6Bit m.val t := by
      intro t ht
      rw [key6Bit_eq_testBit, key6Bit_eq_testBit, Nat.testBit_and,
          show (1 <<< (pos + 1)) = 2 ^ (pos + 1) by simp [Nat.shiftLeft_eq],
          Nat.testBit_two_pow_sub_one]; simp [show t < pos + 1 by omega]
    have hchi_eq : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
        (∀ x y z : Fin 6, x < y → y < z →
          (x = a ∨ y = a ∨ z = a) →
          (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) →
          triIdx6 x y z ≤ pos) →
        chi6OfMask (m.val &&& ((1 <<< (pos + 1)) - 1)) a b c = chi6OfMask m.val a b c := by
      intro a b c hab hac hbc hle
      have hinc : ∀ x y z : Fin 6, x < y → y < z →
          (x = a ∨ y = a ∨ z = a) →
          (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) →
          chi6OfMask (m.val &&& ((1 <<< (pos + 1)) - 1)) x y z = chi6OfMask m.val x y z := by
        intro x y z hxy hyz hhas hx hy hz
        unfold chi6OfMask
        simp only [ne_of_lt hxy, ne_of_lt (hxy.trans hyz), ne_of_lt hyz, or_self, ↓reduceIte, hxy, hyz]
        change (if key6Bit _ (triIdx6 x y z) == true then (1 : ℤ) else -1) =
          if key6Bit _ (triIdx6 x y z) == true then 1 else -1
        rw [hbit_eq _ (hle x y z hxy hyz hhas hx hy hz)]
      have h1 := chi6OfMask_isAltSign (m.val &&& ((1 <<< (pos + 1)) - 1))
      have h2 := chi6OfMask_isAltSign m.val
      rcases lt_trichotomy a b with c1 | c1 | c1
      · rcases lt_trichotomy b c with c2 | c2 | c2
        · exact hinc a b c c1 c2 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        · exact absurd c2 hbc
        · rcases lt_trichotomy a c with c3 | c3 | c3
          · rw [h1.2.2 a c b, h2.2.2 a c b, hinc a c b c3 c2 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))]
          · exact absurd c3 hac
          · rw [h1.cyc c a b, h2.cyc c a b, hinc c a b c3 c1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))]
      · exact absurd c1 hab
      · rcases lt_trichotomy a c with c2 | c2 | c2
        · rw [h1.2.1 b a c, h2.2.1 b a c, hinc b a c c1 c2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))]
        · exact absurd c2 hac
        · rcases lt_trichotomy b c with c3 | c3 | c3
          · rw [← h1.cyc a b c, ← h2.cyc a b c, hinc b c a c3 c2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)]
          · exact absurd c3 hbc
          · rw [h1.2.1 b a c, h1.cyc c b a, h2.2.1 b a c, h2.cyc c b a,
                hinc c b a c3 c1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)]
    unfold okRadAt; rw [List.all_eq_true]
    rintro ⟨i, j, l, k⟩ hmem
    have hm := hmax ⟨pos, hpos⟩ (i, j, l, k) hmem
    dsimp only at hm ⊢
    rw [hchi_eq i j l hm.1 hm.2.1 (ne_of_lt hm.2.2.2.1) (fun x y z hxy hyz hhas hx hy hz =>
          hm.2.2.2.2.2 x y z hxy hyz hhas (by rcases hx with h | h | h <;> simp [h])
            (by rcases hy with h | h | h <;> simp [h]) (by rcases hz with h | h | h <;> simp [h])),
        hchi_eq i l k hm.2.1 hm.2.2.1 (ne_of_lt hm.2.2.2.2.1) (fun x y z hxy hyz hhas hx hy hz =>
          hm.2.2.2.2.2 x y z hxy hyz hhas (by rcases hx with h | h | h <;> simp [h])
            (by rcases hy with h | h | h <;> simp [h]) (by rcases hz with h | h | h <;> simp [h])),
        hchi_eq i k j hm.2.2.1 hm.1 (ne_of_lt (hm.2.2.2.1.trans hm.2.2.2.2.1)).symm (fun x y z hxy hyz hhas hx hy hz =>
          hm.2.2.2.2.2 x y z hxy hyz hhas (by rcases hx with h | h | h <;> simp [h])
            (by rcases hy with h | h | h <;> simp [h]) (by rcases hz with h | h | h <;> simp [h]))]
    simp only [beq_iff_eq, decide_eq_decide]
    exact hrad i j l k hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
  have himg : (fun m : ℕ => chi6OfMask m) '' (L.toFinset : Set ℕ) =
      classChirotopes (equivClassOf (seed6Config s)) := by
    ext χ; constructor
    · rintro ⟨m, hm, rfl⟩
      have hsp := radFibreSearch6_specs.2.2.1 s m (List.mem_toFinset.mp hm)
      rcases exists_config_of_valid6 (m := ⟨m, hsp.1⟩) hsp.2.1 with ⟨Q, hQ, hQk⟩
      refine ⟨Q, ⟨hQ, ?_⟩, ?_⟩
      · rw [hrad_iff (seed6Config s) Q (isConfig_seed6Config s) hQ,
            ← chi6OfMask_key6Of (isConfig_seed6Config s), key6Of_seed6Config s,
            ← chi6OfMask_key6Of hQ, hQk]
        intro i j l k hij hil hik hjl hlk
        have hall := hsp.2.2
        simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
        have hq := hall i j l k
        simp only [beq_eq_false_iff_ne.mpr hij, beq_eq_false_iff_ne.mpr hil, beq_eq_false_iff_ne.mpr hik,
          hjl, hlk, decide_true, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, beq_iff_eq, decide_eq_decide] at hq
        exact hq.symm
      · rw [← chi6OfMask_key6Of hQ, hQk]
    · rintro ⟨Q, hQ, rfl⟩
      have hQk := valid6_key6Of hQ.1
      have hrad := (hrad_iff (seed6Config s) Q (isConfig_seed6Config s) hQ.1).mp hQ.2
      rw [← chi6OfMask_key6Of (isConfig_seed6Config s), key6Of_seed6Config s,
          ← chi6OfMask_key6Of hQ.1] at hrad
      have hmem : (key6Of Q).val ∈ L := by
        apply dfs20_complete _ _ (key6Of Q).val (key6Of Q).isLt
        · intro pos hpos
          rw [Bool.and_eq_true]
          exact ⟨okP4At_of_validP4 ((Bool.and_eq_true _ _).mp hQk).1 pos hpos,
                 hokRad (key6Of Q) (fun i j l k h1 h2 h3 h4 h5 => (hrad i j l k h1 h2 h3 h4 h5).symm) pos hpos⟩
        · exact ((Bool.and_eq_true _ _).mp hQk).2
      exact ⟨(key6Of Q).val, List.mem_toFinset.mpr hmem, chi6OfMask_key6Of hQ.1⟩
  have hinj : Set.InjOn (fun m : ℕ => chi6OfMask m) (L.toFinset : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (radFibreSearch6_specs.2.2.1 s a (List.mem_toFinset.mp ha)).1
    have hb' := (radFibreSearch6_specs.2.2.1 s b (List.mem_toFinset.mp hb)).1
    exact congrArg Fin.val (chi6OfMask_eq_of_key6Bit (m1 := ⟨a, ha'⟩) (m2 := ⟨b, hb'⟩)
      fun i j k => congrFun (congrFun (congrFun hab i) j) k)
  have hcard : (chi6OfMask '' (L.toFinset : Set ℕ)).ncard = L.toFinset.card := by
    have hsub : chi6OfMask '' (L.toFinset : Set ℕ) = Set.range (fun x : L.toFinset => chi6OfMask x.1) := by
      ext y; simp
    rw [hsub, Set.ncard_range_of_injective (f := fun x : L.toFinset => chi6OfMask x.1)
          (fun a b h => Subtype.ext (hinj a.2 b.2 h)),
        Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← himg, hcard,
      List.toFinset_card_of_nodup (radFibreSearch6_specs.2.1 s), radFibreSearch6_specs.1 s]

set_option maxHeartbeats 800000 in
theorem seed6_hasOneEdgeFlip {s : Fin 16} (hs : s = 2 ∨ s = 5 ∨ s = 6 ∨ s = 8) :
    HasOneEdgeFlip (equivClassOf (seed6Config s)) := by
  have h1 := List.any_eq_true.mp (radFibreSearch6_specs.2.2.2 s hs)
  rcases h1 with ⟨m1, hm1, h2⟩
  rcases List.any_eq_true.mp h2 with ⟨m2, hm2, hfl⟩
  have hsp1 := radFibreSearch6_specs.2.2.1 s m1 hm1
  have hsp2 := radFibreSearch6_specs.2.2.1 s m2 hm2
  rcases exists_config_of_valid6 (m := ⟨m1, hsp1.1⟩) hsp1.2.1 with ⟨P1, hP1, hP1k⟩
  rcases exists_config_of_valid6 (m := ⟨m2, hsp2.1⟩) hsp2.2.1 with ⟨P2, hP2, hP2k⟩
  -- Re-use radial membership from hsp1.2.2 and hsp2.2.2 via sameRadialSystem_iff_majority
  have hmem_of_rad : ∀ (m : ℕ) (hm : m < 1048576) (P : Fin 6 → Pt2), IsConfig P → key6Of P = ⟨m, hm⟩ →
      ((List.finRange 6).all fun i => (List.finRange 6).all fun j =>
       (List.finRange 6).all fun l => (List.finRange 6).all fun k =>
        if i == j || i == l || i == k || !(j < l) || !(l < k) then true
        else decide (0 < chi6OfMask m i j l + chi6OfMask m i l k + chi6OfMask m i k j) ==
             decide (0 < chi6OfMask (seed6Key s).val i j l +
               chi6OfMask (seed6Key s).val i l k + chi6OfMask (seed6Key s).val i k j)) = true →
      P ∈ equivClassOf (seed6Config s) := by
    intro m hm P hP hPk hrad_b
    refine ⟨hP, ?_⟩
    rw [sameRadialSystem_iff_majority (isConfig_seed6Config s) hP,
        ← chi6OfMask_key6Of (isConfig_seed6Config s), key6Of_seed6Config s,
        ← chi6OfMask_key6Of hP, hPk]
    dsimp only
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hrad_b
    have hord : ∀ i j l k : Fin 6, i ≠ j → i ≠ l → i ≠ k → j < l → l < k →
        (0 < chi6OfMask (seed6Key s).val i j l + chi6OfMask (seed6Key s).val i l k +
          chi6OfMask (seed6Key s).val i k j ↔
         0 < chi6OfMask m i j l + chi6OfMask m i l k + chi6OfMask m i k j) := by
      intro i j l k hij hil hik hjl hlk
      have hq := hrad_b i j l k
      simp only [beq_eq_false_iff_ne.mpr hij, beq_eq_false_iff_ne.mpr hil, beq_eq_false_iff_ne.mpr hik,
        hjl, hlk, decide_true, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq, decide_eq_decide] at hq
      exact hq.symm
    intro i j k l hij hik hil hjk hjl hkl
    have ha := chi6OfMask_isAltSign (seed6Key s).val; have hb := chi6OfMask_isAltSign m
    have hcycmaj : ∀ (f : Fin 6 → Fin 6 → Fin 6 → ℤ), IsAltSign f →
        ∀ x y z w : Fin 6, f x y w + f x w z + f x z y = -(f x y z + f x z w + f x w y) := by
      intro f hf x y z w; have := hf.2.2 x y w; have := hf.2.2 x w z; have := hf.2.2 x z y; omega
    have hne0 : ∀ (f : Fin 6 → Fin 6 → Fin 6 → ℤ), IsAltSign f →
        ∀ x y z w : Fin 6, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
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
          rw [hcycmaj _ ha i j k l, hcycmaj _ hb i j k l] at h1
          have := hne0 _ ha i j k l hij hik hil hjk hjl hkl
          have := hne0 _ hb i j k l hij hik hil hjk hjl hkl; omega
        · exact absurd heq hjl
        · have h1 := hord i l j k hil hij hik hjl' hjk'
          have ca : chi6OfMask (seed6Key s).val i j k + chi6OfMask (seed6Key s).val i k l +
              chi6OfMask (seed6Key s).val i l j = chi6OfMask (seed6Key s).val i l j +
              chi6OfMask (seed6Key s).val i j k + chi6OfMask (seed6Key s).val i k l := by omega
          have cb : chi6OfMask m i j k + chi6OfMask m i k l + chi6OfMask m i l j =
              chi6OfMask m i l j + chi6OfMask m i j k + chi6OfMask m i k l := by omega
          rwa [ca, cb]
    · exact absurd heq hjk
    · rcases lt_trichotomy j l with hjl' | heq | hjl'
      · have h1 := hord i k j l hik hij hil hjk' hjl'
        rw [hcycmaj _ ha i k l j, hcycmaj _ hb i k l j] at h1
        have := hne0 _ ha i k l j hik hil hij hkl hjk.symm hjl.symm
        have := hne0 _ hb i k l j hik hil hij hkl hjk.symm hjl.symm; omega
      · exact absurd heq hjl
      · rcases lt_trichotomy k l with hkl' | heq | hkl'
        · have h1 := hord i k l j hik hil hij hkl' hjl'
          have ca : chi6OfMask (seed6Key s).val i j k + chi6OfMask (seed6Key s).val i k l +
              chi6OfMask (seed6Key s).val i l j = chi6OfMask (seed6Key s).val i k l +
              chi6OfMask (seed6Key s).val i l j + chi6OfMask (seed6Key s).val i j k := by omega
          have cb : chi6OfMask m i j k + chi6OfMask m i k l + chi6OfMask m i l j =
              chi6OfMask m i k l + chi6OfMask m i l j + chi6OfMask m i j k := by omega
          rwa [ca, cb]
        · exact absurd heq hkl
        · have h1 := hord i l k j hil hik hij hkl' hjk'
          rw [hcycmaj _ ha i l j k, hcycmaj _ hb i l j k] at h1
          have := hne0 _ ha i l j k hil hij hik hjl.symm hkl.symm hjk
          have := hne0 _ hb i l j k hil hij hik hjl.symm hkl.symm hjk; omega
  unfold hasFlipMask6 at hfl
  rcases List.any_eq_true.mp hfl with ⟨u, _, hu⟩
  rcases List.any_eq_true.mp hu with ⟨v, _, hv⟩
  by_cases huv : u < v
  · simp only [huv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true, List.mem_finRange, true_implies] at hv
    refine ⟨P1, hmem_of_rad m1 hsp1.1 P1 hP1 hP1k hsp1.2.2,
            P2, hmem_of_rad m2 hsp2.1 P2 hP2 hP2k hsp2.2.2, u, v, ne_of_lt huv, ?_⟩
    rw [← chi6OfMask_key6Of hP1, hP1k, ← chi6OfMask_key6Of hP2, hP2k]
    have h1 := chi6OfMask_isAltSign m1; have h2 := chi6OfMask_isAltSign m2
    have hinc : ∀ a b c : Fin 6, a < b → b < c →
        if (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) then
          chi6OfMask m2 a b c = -chi6OfMask m1 a b c
        else chi6OfMask m2 a b c = chi6OfMask m1 a b c := by
      intro a b c hab hbc
      rcases (tri6_roundtrip a b c hab hbc).2 with ⟨t, ht2, ht1⟩
      have hq := hv t; rw [ht1] at hq
      unfold chi6OfMask
      simp only [ne_of_lt hab, ne_of_lt (hab.trans hbc), ne_of_lt hbc, or_self, ↓reduceIte, hab, hbc, ← ht2]
      change if (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) then
          (if key6Bit m2 t.val == true then (1 : ℤ) else -1) = -(if key6Bit m1 t.val == true then 1 else -1)
        else (if key6Bit m2 t.val == true then (1 : ℤ) else -1) = (if key6Bit m1 t.val == true then 1 else -1)
      by_cases hedge : (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)
      · have hbe : ((u == a || u == b || u == c) && (v == a || v == b || v == c)) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨by rcases hedge.1 with h | h | h <;> simp [h],
                 by rcases hedge.2 with h | h | h <;> simp [h]⟩
        simp only [hbe, ↓reduceIte, beq_iff_eq] at hq
        rw [ite_cond_eq_true _ _ (eq_true hedge), hq]; cases key6Bit m2 t.val <;> rfl
      · have hbe : ((u == a || u == b || u == c) && (v == a || v == b || v == c)) = false := by
          rw [Bool.eq_false_iff]; intro hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          exact hedge ⟨by rcases hc.1 with (h | h) | h <;> simp [h],
                       by rcases hc.2 with (h | h) | h <;> simp [h]⟩
        simp only [hbe, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hq
        rw [ite_cond_eq_false _ _ (eq_false hedge), hq]
    intro x y z hxy hxz hyz
    rcases lt_trichotomy x y with c1 | c1 | c1
    · rcases lt_trichotomy y z with c2 | c2 | c2
      · exact hinc x y z c1 c2
      · exact absurd c2 hyz
      · rcases lt_trichotomy x z with c3 | c3 | c3
        · have h := hinc x z y c3 c2
          have heq_c : ((u = x ∨ u = z ∨ u = y) ∧ (v = x ∨ v = z ∨ v = y)) ↔
              ((u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z)) := by simp only [or_comm]
          simp only [heq_c] at h; rw [h2.2.2 x z y, h1.2.2 x z y]; split_ifs at h ⊢ <;> omega
        · exact absurd c3 hxz
        · have h := hinc z x y c3 c1
          have heq_c : ((u = z ∨ u = x ∨ u = y) ∧ (v = z ∨ v = x ∨ v = y)) ↔
              ((u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z)) := by simp only [or_left_comm, or_comm]
          simp only [heq_c] at h; rw [h2.cyc z x y, h1.cyc z x y]; exact h
    · exact absurd c1 hxy
    · rcases lt_trichotomy x z with c2 | c2 | c2
      · have h := hinc y x z c1 c2
        have heq_c : ((u = y ∨ u = x ∨ u = z) ∧ (v = y ∨ v = x ∨ v = z)) ↔
            ((u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z)) := by simp only [or_left_comm]
        simp only [heq_c] at h; rw [h2.2.1 y x z, h1.2.1 y x z]; split_ifs at h ⊢ <;> omega
      · exact absurd c2 hxz
      · rcases lt_trichotomy y z with c3 | c3 | c3
        · have h := hinc y z x c3 c2
          have heq_c : ((u = y ∨ u = z ∨ u = x) ∧ (v = y ∨ v = z ∨ v = x)) ↔
              ((u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z)) := by simp only [or_left_comm, or_comm]
          simp only [heq_c] at h; rw [← h2.cyc x y z, ← h1.cyc x y z]; exact h
        · exact absurd c3 hyz
        · have h := hinc z y x c3 c1
          have heq_c : ((u = z ∨ u = y ∨ u = x) ∧ (v = z ∨ v = y ∨ v = x)) ↔
              ((u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z)) := by simp only [or_left_comm, or_comm]
          simp only [heq_c] at h
          rw [h2.2.1 y x z, h2.cyc z y x, h1.2.1 y x z, h1.cyc z y x]
          split_ifs at h ⊢ <;> omega
  · simp [huv] at hv

/-- Link Seed 9 directly to `E_pin` (both in the same `S₆ × ℤ₂`-orbit). -/
theorem seed9_in_symmOrbitClass_E_pin :
    equivClassOf (seed6Config 9) ∈ symmOrbitClass E_pin ∧
    symmOrbitClass (equivClassOf (seed6Config 9)) = symmOrbitClass E_pin := by
  let f : Fin 6 → Fin 6 := ![2, 3, 5, 4, 1, 0]
  have hf : Function.Injective f := by decide
  let π : Equiv.Perm (Fin 6) := mkPerm6 f (Finite.injective_iff_bijective.mp hf)
  have hkey : applySymmKey6 (seed6Key 9) π true = key6Of P_pin_plus := by
    apply chi6OfMask_eq_of_key6Bit
    rw [chi6OfMask_key6Of isConfig_P_pin_plus, chirotopeOf_P_pin_plus]
    intro a b c
    rw [chi6OfMask_applySymmKey6]
    have hchk : ∀ a b c : Fin 6,
        (-1 : ℤ) * chi6OfMask (seed6Key 9).val (π.symm a) (π.symm b) (π.symm c) =
        chi6OfMask key6_P a b c := by
      -- Check using π a instead of π.symm a via bijection
      have hfwd : ∀ x y z : Fin 6,
          (-1 : ℤ) * chi6OfMask (seed6Key 9).val x y z = chi6OfMask key6_P (f x) (f y) (f z) := by decide
      have hf_symm : ∀ x : Fin 6, f (π.symm x) = x := fun x => Equiv.apply_symm_apply π x
      intro a b c
      have h := hfwd (π.symm a) (π.symm b) (π.symm c)
      rwa [hf_symm, hf_symm, hf_symm] at h
    simpa using hchk a b c
  have hE_eq : E_pin = reflectClass (relabelClass π (equivClassOf (seed6Config 9))) := by
    have hP9 := isConfig_seed6Config 9
    have hQ := applySymmConfig6_isConfig hP9 π true
    have hsame : SameRadialSystem P_pin_plus (applySymmConfig6 (seed6Config 9) π true) := by
      apply sameRadialSystem_of_chirotope_eq isConfig_P_pin_plus hQ
      rw [← chi6OfMask_key6Of isConfig_P_pin_plus, ← chi6OfMask_key6Of hQ,
          key6Of_applySymmConfig6 hP9 π true, key6Of_seed6Config 9, hkey]
    have h1 : E_pin = equivClassOf (applySymmConfig6 (seed6Config 9) π true) :=
      (equivClassOf_eq_iff isConfig_P_pin_plus hQ).mpr hsame
    rw [h1]
    unfold applySymmConfig6; simp only [↓reduceIte]
    rw [relabelClass_eq_equivClassOf π hP9,
        reflectClass_eq_equivClassOf (relabelConfig_isConfig π hP9)]
  -- SymmOrbit is symmetric & transitive
  have hsymm_eq : ∀ (E : Set (Fin 6 → Pt2)), (∀ P ∈ E, IsConfig P) →
      ∀ (σ : Equiv.Perm (Fin 6)) (r : Bool),
        let E' := if r then reflectClass (relabelClass σ E) else relabelClass σ E
        symmOrbitClass E' = symmOrbitClass E := by
    intro E hE σ r
    dsimp only
    have hcomp_rel : ∀ (π1 π2 : Equiv.Perm (Fin 6)) (S : Set (Fin 6 → Pt2)),
        relabelClass π1 (relabelClass π2 S) = relabelClass (π1 * π2) S := by
      intro π1 π2 S
      have hsym : ∀ i : Fin 6, (π1 * π2).symm i = π2.symm (π1.symm i) := fun i => by
        rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
      ext Q; constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
        exact ⟨P, hP, by funext i; exact congrArg P (hsym i)⟩
      · rintro ⟨P, hP, rfl⟩
        exact ⟨relabelConfig π2 P, ⟨P, hP, rfl⟩, by funext i; exact (congrArg P (hsym i)).symm⟩
    have hcomm_refl : ∀ (π1 : Equiv.Perm (Fin 6)) (S : Set (Fin 6 → Pt2)),
        relabelClass π1 (reflectClass S) = reflectClass (relabelClass π1 S) := by
      intro π1 S; ext Q; constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
        exact ⟨relabelConfig π1 P, ⟨P, hP, rfl⟩, by funext i; rfl⟩
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
        exact ⟨reflectConfig P, ⟨P, hP, rfl⟩, by funext i; rfl⟩
    have hrefl_invol : ∀ S : Set (Fin 6 → Pt2), reflectClass (reflectClass S) = S := by
      intro S; ext Q; constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; simpa [reflectConfig_invol] using hP
      · intro hQ; exact ⟨reflectConfig Q, ⟨Q, hQ, rfl⟩, reflectConfig_invol Q⟩
    ext X; constructor
    · rintro ⟨π1, r1, rfl⟩
      cases r <;> cases r1 <;> simp only [Bool.false_eq_true, ↓reduceIte, hcomp_rel, hcomm_refl, hrefl_invol]
      · exact ⟨π1 * σ, false, rfl⟩
      · exact ⟨π1 * σ, true, rfl⟩
      · exact ⟨π1 * σ, true, rfl⟩
      · exact ⟨π1 * σ, false, rfl⟩
    · rintro ⟨π1, r1, rfl⟩
      have hmul : π1 * σ.symm * σ = π1 := by ext x; simp [Equiv.Perm.mul_apply]
      refine ⟨π1 * σ.symm, xor r1 r, ?_⟩
      cases r <;> cases r1 <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hcomp_rel, hcomm_refl, hrefl_invol, hmul]
  have horb_eq : symmOrbitClass E_pin = symmOrbitClass (equivClassOf (seed6Config 9)) := by
    rw [hE_eq]
    exact hsymm_eq (equivClassOf (seed6Config 9)) (fun P hP => hP.1) π true
  refine ⟨?_, horb_eq.symm⟩
  rw [horb_eq]
  refine ⟨1, false, ?_⟩
  ext P; simp only [Bool.false_eq_true, ↓reduceIte, relabelClass, Set.mem_image]
  exact ⟨fun h => ⟨P, h, rfl⟩, fun ⟨Q, hQ, hQP⟩ => hQP ▸ hQ⟩

/-- Double-counting lemma: if every `E ∈ C` has `k > 0` chirotopes and `C ⊆ EquivClasses 6`,
then `k * C.ncard = (⋃ E ∈ C, classChirotopes E).ncard`. -/
theorem ncard_classes_mul_fibre {C : Set (Set (Fin 6 → Pt2))} {k : ℕ}
    (hC : C ⊆ EquivClasses 6) (hfin : C.Finite)
    (hk : ∀ E ∈ C, (classChirotopes E).ncard = k) :
    C.ncard * k = (⋃ E ∈ C, classChirotopes E).ncard := by
  have hdisj : Set.PairwiseDisjoint C classChirotopes := by
    intro E1 h1 E2 h2 hne
    rw [Function.onFun, Set.disjoint_left]
    rintro χ ⟨P1, hP1, rfl⟩ ⟨P2, hP2, hch⟩
    rcases hC h1 with ⟨Q1, hQ1, rfl⟩
    rcases hC h2 with ⟨Q2, hQ2, rfl⟩
    have hsame1 : SameRadialSystem Q1 P1 := hP1.2
    have hsame2 : SameRadialSystem Q2 P2 := hP2.2
    have hsame12 : SameRadialSystem P1 P2 := sameRadialSystem_of_chirotope_eq hP1.1 hP2.1 hch.symm
    have heq := (equivClassOf_eq_iff hQ1 hQ2).mpr
      (sameRadialSystem_trans hsame1 (sameRadialSystem_trans hsame12 (sameRadialSystem_symm hsame2)))
    exact hne heq
  have hfin_each : ∀ E ∈ C, (classChirotopes E).Finite := by
    intro E hE
    refine Set.Finite.subset (Set.finite_of_ncard_ne_zero (by rw [realizableChirotopes_6_ncard]; omega)) ?_
    rintro _ ⟨P, hP, rfl⟩
    rcases hC hE with ⟨_, _, rfl⟩
    exact ⟨P, hP.1, rfl⟩
  let sC : Finset (Set (Fin 6 → Pt2)) := hfin.toFinset
  have hbi : (⋃ E ∈ C, classChirotopes E) = ⋃ E ∈ sC, classChirotopes E := by
    ext χ; simp [sC]
  rw [hbi]
  have hsum : ∀ (T : Finset (Set (Fin 6 → Pt2))),
      (↑T : Set (Set (Fin 6 → Pt2))) ⊆ C →
      (⋃ E ∈ T, classChirotopes E).ncard = ∑ E ∈ T, (classChirotopes E).ncard := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert E0 T0 hnot ih =>
      intro hsub
      have hE0 : E0 ∈ C := hsub (Finset.mem_insert_self E0 T0)
      have hT0 : (↑T0 : Set (Set (Fin 6 → Pt2))) ⊆ C := fun E hE => hsub (Finset.mem_insert_of_mem hE)
      have hbi_ins : (⋃ E ∈ insert E0 T0, classChirotopes E) =
          classChirotopes E0 ∪ (⋃ E ∈ T0, classChirotopes E) := by
        ext χ; simp
      have hdisj_ins : Disjoint (classChirotopes E0) (⋃ E ∈ T0, classChirotopes E) := by
        rw [Set.disjoint_iUnion₂_right]
        intro E hET
        exact hdisj hE0 (hT0 hET) (fun h => hnot (h ▸ hET))
      have hfin_T0 : (⋃ E ∈ T0, classChirotopes E).Finite :=
        T0.finite_toSet.biUnion fun E hE => hfin_each E (hT0 hE)
      rw [hbi_ins, Set.ncard_union_eq hdisj_ins (hfin_each E0 hE0) hfin_T0,
          Finset.sum_insert hnot, ih hT0]
  rw [hsum sC (fun E hE => hfin.mem_toFinset.mp hE),
      Finset.sum_congr rfl (fun E hE => hk E (hfin.mem_toFinset.mp hE)),
      Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset]
  congr 2; ext E; simp

/-- Every `E ∈ EquivClasses 6` is the symmetry image of some `equivClassOf (seed6Config s)`. -/
theorem equivClass6_eq_symm_seed {E : Set (Fin 6 → Pt2)} (hE : E ∈ EquivClasses 6) :
    ∃ (s : Fin 16) (π : Equiv.Perm (Fin 6)) (r : Bool),
      E = if r then reflectClass (relabelClass π (equivClassOf (seed6Config s)))
          else relabelClass π (equivClassOf (seed6Config s)) := by
  rcases hE with ⟨P, hP, rfl⟩
  rcases valid6_in_seed_orbit (valid6_key6Of hP) with ⟨s, π, r, hsym⟩
  refine ⟨s, π, r, ?_⟩
  have hQ := applySymmConfig6_isConfig (isConfig_seed6Config s) π r
  have hsame : SameRadialSystem P (applySymmConfig6 (seed6Config s) π r) := by
    apply sameRadialSystem_of_chirotope_eq hP hQ
    rw [← chi6OfMask_key6Of hP, ← chi6OfMask_key6Of hQ,
        key6Of_applySymmConfig6 (isConfig_seed6Config s) π r, key6Of_seed6Config s, hsym]
  rw [(equivClassOf_eq_iff hP hQ).mpr hsame]
  unfold applySymmConfig6; cases r
  · simp [relabelClass_eq_equivClassOf π (isConfig_seed6Config s)]
  · simp [reflectClass_eq_equivClassOf (relabelConfig_isConfig π (isConfig_seed6Config s)),
          relabelClass_eq_equivClassOf π (isConfig_seed6Config s)]

/-- **C15 (Theorem 14, exact classification at `N = 6`):** -/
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
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E)) := by
  -- Helper: symmetry action preserves classChirotopes.ncard and HasOneEdgeFlip
  have hsymm_props : ∀ (s : Fin 16) (π : Equiv.Perm (Fin 6)) (r : Bool),
      let E := if r then reflectClass (relabelClass π (equivClassOf (seed6Config s)))
               else relabelClass π (equivClassOf (seed6Config s))
      (classChirotopes E).ncard = fibSize6 s ∧
      (HasOneEdgeFlip E ↔ HasOneEdgeFlip (equivClassOf (seed6Config s))) := by
    intro s π r; dsimp only
    have hcfg : ∀ P ∈ relabelClass π (equivClassOf (seed6Config s)), IsConfig P := by
      rintro _ ⟨Q, hQ, rfl⟩; exact relabelConfig_isConfig π hQ.1
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ncard_classChirotopes_relabel, seed6_class_fibre_card s, hasOneEdgeFlip_relabel_iff]
      exact ⟨rfl, Iff.rfl⟩
    · simp only [↓reduceIte]
      rw [ncard_classChirotopes_reflect hcfg, ncard_classChirotopes_relabel,
          seed6_class_fibre_card s, hasOneEdgeFlip_reflect_iff hcfg, hasOneEdgeFlip_relabel_iff]
      exact ⟨rfl, Iff.rfl⟩
  have hseed_mem_eq : ∀ (s : Fin 16) (π : Equiv.Perm (Fin 6)) (r : Bool),
      (if r then reflectClass (relabelClass π (equivClassOf (seed6Config s)))
       else relabelClass π (equivClassOf (seed6Config s))) ∈ EquivClasses 6 := by
    intro s π r; cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨relabelConfig π (seed6Config s), relabelConfig_isConfig π (isConfig_seed6Config s),
        relabelClass_eq_equivClassOf π (isConfig_seed6Config s)⟩
    · simp only [↓reduceIte]
      exact ⟨reflectConfig (relabelConfig π (seed6Config s)),
        reflectConfig_isConfig (relabelConfig_isConfig π (isConfig_seed6Config s)), by
          rw [relabelClass_eq_equivClassOf π (isConfig_seed6Config s),
              reflectClass_eq_equivClassOf (relabelConfig_isConfig π (isConfig_seed6Config s))]⟩
  -- For any E ∈ symmOrbitClass E_pin: ncard = 2 and ¬ HasOneEdgeFlip E
  have hpin_orb_props : ∀ E ∈ symmOrbitClass E_pin,
      E ∈ EquivClasses 6 ∧ (classChirotopes E).ncard = 2 ∧ ¬ HasOneEdgeFlip E := by
    rintro E ⟨π, r, rfl⟩
    have hEpin_cfg : ∀ P ∈ relabelClass π E_pin, IsConfig P := by
      rintro _ ⟨Q, hQ, rfl⟩; exact relabelConfig_isConfig π hQ.1
    have hEpin_card : (classChirotopes E_pin).ncard = 2 := by
      rw [classChirotopes_E_pin, Set.ncard_pair (theorem13_pinwheel_class.2.2.2.2.1)]
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨relabelConfig π P_pin_plus, relabelConfig_isConfig π isConfig_P_pin_plus,
        relabelClass_eq_equivClassOf π isConfig_P_pin_plus⟩, ?_, ?_⟩
      · rw [ncard_classChirotopes_relabel, hEpin_card]
      · rw [hasOneEdgeFlip_relabel_iff]; exact E_pin_not_hasOneEdgeFlip
    · simp only [↓reduceIte]
      refine ⟨⟨reflectConfig (relabelConfig π P_pin_plus),
        reflectConfig_isConfig (relabelConfig_isConfig π isConfig_P_pin_plus), by
          change reflectClass (relabelClass π (equivClassOf P_pin_plus)) = _
          rw [relabelClass_eq_equivClassOf π isConfig_P_pin_plus,
              reflectClass_eq_equivClassOf (relabelConfig_isConfig π isConfig_P_pin_plus)]⟩, ?_, ?_⟩
      · rw [ncard_classChirotopes_reflect hEpin_cfg, ncard_classChirotopes_relabel, hEpin_card]
      · rw [hasOneEdgeFlip_reflect_iff hEpin_cfg, hasOneEdgeFlip_relabel_iff]
        exact E_pin_not_hasOneEdgeFlip
  -- Exact identification of {E ∈ EquivClasses 6 | 2 ≤ ncard ∧ ¬ HasOneEdgeFlip E} = symmOrbitClass E_pin
  have hpin_set_eq : { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ ¬ HasOneEdgeFlip E } =
      symmOrbitClass E_pin := by
    ext E; constructor
    · rintro ⟨hE, hge2, hnf⟩
      rcases equivClass6_eq_symm_seed hE with ⟨s, π, r, rfl⟩
      have hp := hsymm_props s π r
      dsimp only at hp
      rw [hp.1] at hge2; rw [hp.2] at hnf
      have hs9 : s = 9 := by
        fin_cases s <;> dsimp only at hge2 hnf ⊢ <;>
          first | rfl
                | (exfalso; exact absurd hge2 (by decide))
                | (exfalso; exact hnf (seed6_hasOneEdgeFlip (by decide)))
      subst hs9
      rw [← seed9_in_symmOrbitClass_E_pin.2]
      exact ⟨π, r, rfl⟩
    · intro hE
      have hp := hpin_orb_props E hE
      exact ⟨hp.1, by omega, hp.2.2⟩
  -- Finiteness of EquivClasses 6 (surjection from RealizableChirotopes 6)
  have hfin_all : (EquivClasses 6).Finite := by
    classical
    have hfin_rc : (RealizableChirotopes 6).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [realizableChirotopes_6_ncard]; omega)
    let f : (Fin 6 → Fin 6 → Fin 6 → ℤ) → Set (Fin 6 → Pt2) := fun χ =>
      if h : ∃ P, IsConfig P ∧ chirotopeOf P = χ then equivClassOf (Classical.choose h) else ∅
    refine Set.Finite.subset (hfin_rc.image f) ?_
    rintro E ⟨P, hP, rfl⟩
    refine ⟨chirotopeOf P, ⟨P, hP, rfl⟩, ?_⟩
    have hex : ∃ Q, IsConfig Q ∧ chirotopeOf Q = chirotopeOf P := ⟨P, hP, rfl⟩
    dsimp only [f]; simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    exact (equivClassOf_eq_iff hspec.1 hP).mpr (sameRadialSystem_of_chirotope_eq hspec.1 hP hspec.2)
  -- Helper: compute union of classChirotopes over a class predicate from a Finset of seeds
  have hunion_seeds : ∀ (C : Set (Set (Fin 6 → Pt2))) (S : Finset (Fin 16)),
      C ⊆ EquivClasses 6 →
      (∀ (s : Fin 16) (π : Equiv.Perm (Fin 6)) (r : Bool),
        (if r then reflectClass (relabelClass π (equivClassOf (seed6Config s)))
         else relabelClass π (equivClassOf (seed6Config s))) ∈ C ↔ s ∈ S) →
      (⋃ E ∈ C, classChirotopes E).ncard = ∑ s ∈ S, orbSize6 s := by
    intro C S hC hmemC
    let U : Finset Key6 := S.biUnion seed6Orbit
    have hU_card : U.card = ∑ s ∈ S, orbSize6 s := by
      rw [Finset.card_biUnion (fun s1 _ s2 _ hne => seed6Orbit_disjoint hne)]
      exact Finset.sum_congr rfl fun s _ => seed6Orbit_card s
    have himg : (fun m : Key6 => chi6OfMask m.val) '' (U : Set Key6) = ⋃ E ∈ C, classChirotopes E := by
      ext χ; constructor
      · rintro ⟨m, hm, rfl⟩
        rcases Finset.mem_biUnion.mp hm with ⟨s, hs, hms⟩
        rcases mem_seed6Orbit.mp hms with ⟨π, r, rfl⟩
        let E := if r then reflectClass (relabelClass π (equivClassOf (seed6Config s)))
                 else relabelClass π (equivClassOf (seed6Config s))
        have hEC : E ∈ C := (hmemC s π r).mpr hs
        refine Set.mem_biUnion hEC ?_
        refine ⟨applySymmConfig6 (seed6Config s) π r, ?_, ?_⟩
        · dsimp only [E, applySymmConfig6]; cases r
          · exact ⟨seed6Config s, mem_equivClassOf_self (isConfig_seed6Config s), rfl⟩
          · exact ⟨relabelConfig π (seed6Config s),
              ⟨seed6Config s, mem_equivClassOf_self (isConfig_seed6Config s), rfl⟩, rfl⟩
        · rw [← chi6OfMask_key6Of (applySymmConfig6_isConfig (isConfig_seed6Config s) π r),
              key6Of_applySymmConfig6 (isConfig_seed6Config s) π r, key6Of_seed6Config s]
      · intro hχ
        rcases Set.mem_iUnion₂.mp hχ with ⟨E, hEC, P, hPE, rfl⟩
        rcases hC hEC with ⟨P0, hP0, rfl⟩
        have hE_eq : equivClassOf P = equivClassOf P0 :=
          (equivClassOf_eq_iff hPE.1 hP0).mpr (sameRadialSystem_symm hPE.2)
        rcases valid6_in_seed_orbit (valid6_key6Of hPE.1) with ⟨s, π, r, hsym⟩
        have hQ := applySymmConfig6_isConfig (isConfig_seed6Config s) π r
        have hsame : SameRadialSystem P (applySymmConfig6 (seed6Config s) π r) := by
          apply sameRadialSystem_of_chirotope_eq hPE.1 hQ
          rw [← chi6OfMask_key6Of hPE.1, ← chi6OfMask_key6Of hQ,
              key6Of_applySymmConfig6 (isConfig_seed6Config s) π r, key6Of_seed6Config s, hsym]
        have hE_symm : equivClassOf P0 =
            if r then reflectClass (relabelClass π (equivClassOf (seed6Config s)))
            else relabelClass π (equivClassOf (seed6Config s)) := by
          rw [← hE_eq, (equivClassOf_eq_iff hPE.1 hQ).mpr hsame]
          unfold applySymmConfig6; cases r
          · simp [relabelClass_eq_equivClassOf π (isConfig_seed6Config s)]
          · simp [reflectClass_eq_equivClassOf (relabelConfig_isConfig π (isConfig_seed6Config s)),
                  relabelClass_eq_equivClassOf π (isConfig_seed6Config s)]
        rw [hE_symm] at hEC
        have hs : s ∈ S := (hmemC s π r).mp hEC
        refine ⟨key6Of P, ?_, chi6OfMask_key6Of hPE.1⟩
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨s, hs, mem_seed6Orbit.mpr ⟨π, r, hsym⟩⟩
    have hinj : Function.Injective (fun m : Key6 => chi6OfMask m.val) :=
      fun a b h => chi6OfMask_eq_of_key6Bit fun i j k => congrFun (congrFun (congrFun h i) j) k
    rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hU_card]
  -- Derive each class count: sum the orbit sizes, then divide by the common fibre size.
  have hS1_card : { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 1 }.ncard = 7344 := by
    have h := ncard_classes_mul_fibre (C := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 1 }) (k := 1)
      (fun _ h => h.1) (hfin_all.subset fun _ h => h.1) (fun _ h => h.2)
    rw [hunion_seeds _ {0, 1, 3, 4, 7, 10, 11, 12, 13, 14, 15} (fun _ h => h.1) (fun s π r => by
      have hp := hsymm_props s π r; dsimp only at hp
      simp only [Set.mem_ofPred_eq, hseed_mem_eq s π r, true_and, hp.1]; fin_cases s <;> decide)] at h
    have hsum : (∑ s ∈ ({0, 1, 3, 4, 7, 10, 11, 12, 13, 14, 15} : Finset (Fin 16)), orbSize6 s) = 7344 := by decide
    omega
  have hS2_card : { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 2 }.ncard = 840 := by
    have h := ncard_classes_mul_fibre (C := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 2 }) (k := 2)
      (fun _ h => h.1) (hfin_all.subset fun _ h => h.1) (fun _ h => h.2)
    rw [hunion_seeds _ {6, 9} (fun _ h => h.1) (fun s π r => by
      have hp := hsymm_props s π r; dsimp only at hp
      simp only [Set.mem_ofPred_eq, hseed_mem_eq s π r, true_and, hp.1]; fin_cases s <;> decide)] at h
    have hsum : (∑ s ∈ ({6, 9} : Finset (Fin 16)), orbSize6 s) = 1680 := by decide
    omega
  have hS3_card : { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 3 }.ncard = 720 := by
    have h := ncard_classes_mul_fibre (C := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 3 }) (k := 3)
      (fun _ h => h.1) (hfin_all.subset fun _ h => h.1) (fun _ h => h.2)
    rw [hunion_seeds _ {2, 5} (fun _ h => h.1) (fun s π r => by
      have hp := hsymm_props s π r; dsimp only at hp
      simp only [Set.mem_ofPred_eq, hseed_mem_eq s π r, true_and, hp.1]; fin_cases s <;> decide)] at h
    have hsum : (∑ s ∈ ({2, 5} : Finset (Fin 16)), orbSize6 s) = 2160 := by decide
    omega
  have hS5_card : { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 5 }.ncard = 144 := by
    have h := ncard_classes_mul_fibre (C := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 5 }) (k := 5)
      (fun _ h => h.1) (hfin_all.subset fun _ h => h.1) (fun _ h => h.2)
    rw [hunion_seeds _ {8} (fun _ h => h.1) (fun s π r => by
      have hp := hsymm_props s π r; dsimp only at hp
      simp only [Set.mem_ofPred_eq, hseed_mem_eq s π r, true_and, hp.1]; fin_cases s <;> decide)] at h
    have hsum : (∑ s ∈ ({8} : Finset (Fin 16)), orbSize6 s) = 720 := by decide
    omega
  have hPin_card : { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ ¬ HasOneEdgeFlip E }.ncard = 120 := by
    have h := ncard_classes_mul_fibre
      (C := { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ ¬ HasOneEdgeFlip E }) (k := 2)
      (fun _ h => h.1) (hfin_all.subset fun _ h => h.1) (fun E hE => by
        rw [hpin_set_eq] at hE; exact (hpin_orb_props E hE).2.1)
    rw [hunion_seeds _ {9} (fun _ h => h.1) (fun s π r => by
      have hp := hsymm_props s π r; dsimp only at hp
      simp only [Set.mem_ofPred_eq, hseed_mem_eq s π r, true_and, hp.1, hp.2, Finset.mem_singleton]
      fin_cases s <;> dsimp only
      all_goals first
        | (constructor; intro _; rfl; intro _; exact ⟨by decide, by
            have := hpin_orb_props (equivClassOf (seed6Config 9)) seed9_in_symmOrbitClass_E_pin.1
            exact this.2.2⟩)
        | (constructor; rintro ⟨h1, _⟩; simp [fibSize6] at h1; intro h; exact absurd h (by decide))
        | (constructor; rintro ⟨_, h2⟩; exact absurd (seed6_hasOneEdgeFlip (by decide)) h2;
           intro h; exact absurd h (by decide)))] at h
    have hsum : (∑ s ∈ ({9} : Finset (Fin 16)), orbSize6 s) = 240 := by decide
    omega
  -- Total EquivClasses 6 = 7344 + 840 + 720 + 144 = 9048, and multi + flip = 1584
  have hall_sizes : ∀ E ∈ EquivClasses 6,
      (classChirotopes E).ncard = 1 ∨ (classChirotopes E).ncard = 2 ∨
      (classChirotopes E).ncard = 3 ∨ (classChirotopes E).ncard = 5 := by
    intro E hE
    rcases equivClass6_eq_symm_seed hE with ⟨s, π, r, rfl⟩
    have hp := (hsymm_props s π r).1; rw [hp]
    fin_cases s <;> decide
  have htot9048 : (EquivClasses 6).ncard = 9048 := by
    let A1 := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 1 }
    let A2 := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 2 }
    let A3 := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 3 }
    let A5 := { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 5 }
    have hu : EquivClasses 6 = (A1 ∪ A2) ∪ (A3 ∪ A5) := by
      ext E; constructor
      · intro hE; rcases hall_sizes E hE with h | h | h | h
        · exact Or.inl (Or.inl ⟨hE, h⟩)
        · exact Or.inl (Or.inr ⟨hE, h⟩)
        · exact Or.inr (Or.inl ⟨hE, h⟩)
        · exact Or.inr (Or.inr ⟨hE, h⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
    have hf1 : A1.Finite := hfin_all.subset fun _ h => h.1
    have hf2 : A2.Finite := hfin_all.subset fun _ h => h.1
    have hf3 : A3.Finite := hfin_all.subset fun _ h => h.1
    have hf5 : A5.Finite := hfin_all.subset fun _ h => h.1
    have hd12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun _ h1 h2 => by have := h1.2; have := h2.2; omega
    have hd35 : Disjoint A3 A5 := Set.disjoint_left.mpr fun _ h1 h2 => by have := h1.2; have := h2.2; omega
    have hd1235 : Disjoint (A1 ∪ A2) (A3 ∪ A5) := Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (have := h1.2; have := h2.2; omega)
    rw [hu, Set.ncard_union_eq hd1235 (hf1.union hf2) (hf3.union hf5),
        Set.ncard_union_eq hd12 hf1 hf2, Set.ncard_union_eq hd35 hf3 hf5,
        hS1_card, hS2_card, hS3_card, hS5_card]
  have hflip1584 : { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ HasOneEdgeFlip E }.ncard = 1584 := by
    let M := { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard }
    let MF := { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ HasOneEdgeFlip E }
    let MNF := { E ∈ EquivClasses 6 | 2 ≤ (classChirotopes E).ncard ∧ ¬ HasOneEdgeFlip E }
    have hu1 : EquivClasses 6 = { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 1 } ∪ M := by
      ext E; constructor
      · intro hE; rcases hall_sizes E hE with h | h | h | h
        · exact Or.inl ⟨hE, h⟩
        · exact Or.inr ⟨hE, by omega⟩
        · exact Or.inr ⟨hE, by omega⟩
        · exact Or.inr ⟨hE, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint { E ∈ EquivClasses 6 | (classChirotopes E).ncard = 1 } M :=
      Set.disjoint_left.mpr fun _ h1 h2 => by have := h1.2; have := h2.2; omega
    have hM_card : M.ncard = 1704 := by
      have := congrArg Set.ncard hu1
      rw [htot9048, Set.ncard_union_eq hd1 (hfin_all.subset fun _ h => h.1)
            (hfin_all.subset fun _ h => h.1), hS1_card] at this
      omega
    have hu2 : M = MF ∪ MNF := by
      ext E; constructor
      · rintro ⟨hE, h2⟩; by_cases hf : HasOneEdgeFlip E
        · exact Or.inl ⟨hE, h2, hf⟩
        · exact Or.inr ⟨hE, h2, hf⟩
      · rintro (⟨hE, h2, _⟩ | ⟨hE, h2, _⟩) <;> exact ⟨hE, h2⟩
    have hd2 : Disjoint MF MNF := Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2
    have := congrArg Set.ncard hu2
    rw [hM_card, Set.ncard_union_eq hd2 (hfin_all.subset fun _ h => h.1)
          (hfin_all.subset fun _ h => h.1), hPin_card] at this
    change MF.ncard = 1584; omega
  -- Equivalence ClassConj1 ↔ ClassConj2 ↔ IsSingleChirotope for every E ∈ EquivClasses 6
  have hequiv6 : ∀ E ∈ EquivClasses 6,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) := by
    intro E hE
    have hC2_C1 : ClassConj2 E → ClassConj1 E := by
      intro h2 θ hθ hS
      have hm : θ ∈ angleImage E := by rw [← h2]; exact ⟨hθ, hS⟩
      rcases hm with ⟨Q, hQE, rfl⟩
      rcases hE with ⟨_, _, rfl⟩
      exact ⟨Q, hQE.1, rfl⟩
    have hS_C2 : IsSingleChirotope E → ClassConj2 E := by
      intro hs
      rcases hE with ⟨P0, hP0, rfl⟩
      exact (theorem1_single_chirotope (by decide : 4 ≤ 6) (equivClassOf P0) ⟨P0, hP0, rfl⟩ hs
        (chirotopeOf P0) (fun P hP => hs P hP P0 (mem_equivClassOf_self hP0))).1.1
    have hC1_S : ClassConj1 E → IsSingleChirotope E := by
      intro h1
      by_contra hns
      have hge2 : 2 ≤ (classChirotopes E).ncard := by
        rcases hall_sizes E hE with h | h | h | h
        · exfalso; apply hns
          intro P hP Q hQ
          have hfin_c : (classChirotopes E).Finite :=
            Set.Finite.subset (Set.finite_of_ncard_ne_zero (by rw [realizableChirotopes_6_ncard]; omega))
              (by rintro _ ⟨R, hR, rfl⟩; rcases hE with ⟨_, _, rfl⟩; exact ⟨R, hR.1, rfl⟩)
          rcases Set.ncard_eq_one.mp h with ⟨χ0, hχ0⟩
          have hP' : chirotopeOf P ∈ ({χ0} : Set _) := by rw [← hχ0]; exact ⟨P, hP, rfl⟩
          have hQ' : chirotopeOf Q ∈ ({χ0} : Set _) := by rw [← hχ0]; exact ⟨Q, hQ, rfl⟩
          simp at hP' hQ'; rw [hP', hQ']
        · omega
        · omega
        · omega
      by_cases hfl : HasOneEdgeFlip E
      · rcases hfl with ⟨P, hP, P', hP', u, v, hflip⟩
        exact (theorem9_one_edge_flip (by decide : 4 ≤ 6) E hE P P' hP hP' u v hflip).2.2.1 h1
      · have hpin : E ∈ symmOrbitClass E_pin := by rw [← hpin_set_eq]; exact ⟨hE, hge2, hfl⟩
        rcases theorem13_pinwheel_class with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, hpart_d⟩⟩
        exact (hpart_d E hpin).1 h1
    exact ⟨⟨fun h1 => hS_C2 (hC1_S h1), hC2_C1⟩, ⟨fun h2 => hC1_S (hC2_C1 h2), hS_C2⟩⟩
  exact ⟨realizableChirotopes_6_ncard, htot9048, hS1_card, hS2_card, hS3_card, hS5_card,
    hflip1584, hPin_card, hpin_set_eq, fun E hE => (hpin_orb_props E hE).2, hequiv6⟩

/-! ### 7. Propositions 12 (`C11`) & 13 (`C12`) -/

def P6_witness_int : Fin 6 → ℤ × ℤ :=
  ![(-8, 11), (-12, 21), (10, -3), (24, -7), (3, -28), (7, 6)]

def P7_witness_int : Fin 7 → ℤ × ℤ :=
  ![(-8, 11), (-12, 21), (10, -3), (24, -7), (3, -28), (7, 6), (5, -1)]

theorem P6_witness_eq_int : P6_witness = ptsOfInt P6_witness_int := by
  funext i; fin_cases i <;> simp [P6_witness, P6_witness_int, ptsOfInt]

theorem P7_witness_eq_int : P7_witness = ptsOfInt P7_witness_int := by
  funext i; fin_cases i <;> simp [P7_witness, P7_witness_int, ptsOfInt]

theorem isConfig_P6_witness : IsConfig P6_witness := by
  rw [P6_witness_eq_int]; exact isConfig_ptsOfInt_ge3 (by decide) P6_witness_int (by decide)

theorem isConfig_P7_witness : IsConfig P7_witness := by
  rw [P7_witness_eq_int]; exact isConfig_ptsOfInt_ge3 (by decide) P7_witness_int (by decide)

/-- **C11 (Proposition 12, `N = 6` triangular single-chirotope class):** -/
theorem prop7_N6_triangular_single :
    IsConfig P6_witness ∧
    hullSize P6_witness = 3 ∧
    (∀ i : Fin 6, IsHullVertex P6_witness i ↔ (i = 1 ∨ i = 3 ∨ i = 4)) ∧
    IsSingleChirotope (equivClassOf P6_witness) ∧
    ClassConj1 (equivClassOf P6_witness) ∧
    ClassConj2 (equivClassOf P6_witness) := by
  have hP6 := isConfig_P6_witness
  -- The chirotope of P6_witness lies in the orbit of Seed 3's chirotope (π = [0, 2, 4, 5, 3, 1],
  -- refl = false), whose radial fibre has size 1.
  let f : Fin 6 → Fin 6 := ![0, 2, 4, 5, 3, 1]
  have hf : Function.Injective f := by decide
  let π : Equiv.Perm (Fin 6) := mkPerm6 f (Finite.injective_iff_bijective.mp hf)
  have hch_eq : chirotopeOf P6_witness = chi6OfMask (applySymmKey6 (seed6Key 3) π false).val := by
    rw [P6_witness_eq_int]
    apply chirotopeOf_ptsOfInt_eq_mask6
    intro a b c
    rw [chi6OfMask_applySymmKey6]
    have hfwd : ∀ x y z : Fin 6,
        (let d := detInt (P6_witness_int (f x)) (P6_witness_int (f y)) (P6_witness_int (f z))
         if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0) =
        chi6OfMask (seed6Key 3).val x y z := by decide
    have hf_symm : ∀ x : Fin 6, f (π.symm x) = x := fun x => Equiv.apply_symm_apply π x
    have h := hfwd (π.symm a) (π.symm b) (π.symm c)
    rw [hf_symm, hf_symm, hf_symm] at h
    simpa using h
  have hE_eq : equivClassOf P6_witness = relabelClass π (equivClassOf (seed6Config 3)) := by
    have hQ := relabelConfig_isConfig π (isConfig_seed6Config 3)
    have hsame : SameRadialSystem P6_witness (relabelConfig π (seed6Config 3)) := by
      apply sameRadialSystem_of_chirotope_eq hP6 hQ
      rw [hch_eq, ← chi6OfMask_key6Of hQ]
      have : key6Of (relabelConfig π (seed6Config 3)) = applySymmKey6 (seed6Key 3) π false := by
        rw [← key6Of_seed6Config 3]
        simpa [applySymmConfig6] using key6Of_applySymmConfig6 (isConfig_seed6Config 3) π false
      rw [this]
    rw [(equivClassOf_eq_iff hP6 hQ).mpr hsame, relabelClass_eq_equivClassOf π (isConfig_seed6Config 3)]
  have hcard1 : (classChirotopes (equivClassOf P6_witness)).ncard = 1 := by
    rw [hE_eq, ncard_classChirotopes_relabel, seed6_class_fibre_card 3]; decide
  have hsingle : IsSingleChirotope (equivClassOf P6_witness) := by
    intro P hP Q hQ
    rcases Set.ncard_eq_one.mp hcard1 with ⟨χ0, hχ0⟩
    have hP' : chirotopeOf P ∈ ({χ0} : Set _) := by rw [← hχ0]; exact ⟨P, hP, rfl⟩
    have hQ' : chirotopeOf Q ∈ ({χ0} : Set _) := by rw [← hχ0]; exact ⟨Q, hQ, rfl⟩
    simp at hP' hQ'; rw [hP', hQ']
  have hhull_iff : ∀ i : Fin 6, IsHullVertex P6_witness i ↔ (i = 1 ∨ i = 3 ∨ i = 4) := by
    intro i
    rw [isHullVertex_of_mask6 hP6 (applySymmKey6 (seed6Key 3) π false).val hch_eq i]
    have hall : ∀ j : Fin 6,
        (¬ ∃ a b d : Fin 6, a ≠ j ∧ b ≠ j ∧ d ≠ j ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
          chi6OfMask (applySymmKey6 (seed6Key 3) π false).val a b j =
            chi6OfMask (applySymmKey6 (seed6Key 3) π false).val b d j ∧
          chi6OfMask (applySymmKey6 (seed6Key 3) π false).val b d j =
            chi6OfMask (applySymmKey6 (seed6Key 3) π false).val d a j) ↔
        (j = 1 ∨ j = 3 ∨ j = 4) := by
      have hmask : (applySymmKey6 (seed6Key 3) π false).val = 169812 := by
        have hkey_p6 : key6Of P6_witness = ⟨169812, by decide⟩ := by
          apply chi6OfMask_eq_of_key6Bit
          rw [chi6OfMask_key6Of hP6, P6_witness_eq_int]
          exact fun a b c => congrFun (congrFun (congrFun
            (chirotopeOf_ptsOfInt_eq_mask6 P6_witness_int 169812 (by decide)) a) b) c
        have := chi6OfMask_eq_of_key6Bit (m1 := applySymmKey6 (seed6Key 3) π false)
          (m2 := key6Of P6_witness) (fun a b c => by rw [chi6OfMask_key6Of hP6, hch_eq])
        rw [this, hkey_p6]
      rw [hmask]; decide
    exact hall i
  have hhull3 : hullSize P6_witness = 3 := by
    unfold hullSize
    have hfilt : (@Finset.filter (Fin 6) (fun i => IsHullVertex P6_witness i)
        (Classical.decPred _) Finset.univ) = {1, 3, 4} := by ext i; simp [hhull_iff]
    rw [hfilt]; decide
  have h1 := theorem1_single_chirotope (by decide : 4 ≤ 6) (equivClassOf P6_witness)
    ⟨P6_witness, hP6, rfl⟩ hsingle (chirotopeOf P6_witness)
    (fun Q hQ => hsingle Q hQ P6_witness (mem_equivClassOf_self hP6))
  exact ⟨hP6, hhull3, hhull_iff, hsingle, h1.1.2, h1.1.1⟩

/-- **C12 (Proposition 13, insertion for every `N ≥ 6`):** -/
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
      ClassConj2 (equivClassOf P7_witness)) := by
  have hP6 := prop7_N6_triangular_single
  -- Part 1: direct from insertion_preserves_single_chirotope!
  have hpart1 : ∀ (N : ℕ) (hN : 6 ≤ N) (P : Fin N → Pt2),
      IsConfig P →
      (∀ i : Fin 6, P ⟨i.val, by omega⟩ = P6_witness i) →
      (∀ j : Fin N, 6 ≤ j.val →
        ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
          P j = (a * (P6_witness 1).1 + b * (P6_witness 3).1 + c * (P6_witness 4).1,
                 a * (P6_witness 1).2 + b * (P6_witness 3).2 + c * (P6_witness 4).2)) →
      hullSize P = 3 ∧
      IsSingleChirotope (equivClassOf P) ∧
      ClassConj1 (equivClassOf P) ∧
      ClassConj2 (equivClassOf P) := fun N hN P hP hext hins =>
    insertion_preserves_single_chirotope (by decide : 4 ≤ 6) hN hP6.1
      (by decide) (by decide) (by decide) hP6.2.2.1 hP6.2.2.2.1 hP hext hins
  -- Part 2: inductive construction via the interior parabolic arc γ(t) = (1 - t - t²) v1 + t v3 + t² v4
  have hex_strong : ∀ (N : ℕ) (hN : 6 ≤ N), ∃ P : Fin N → Pt2,
      IsConfig P ∧
      (∀ i : Fin 6, P ⟨i.val, by omega⟩ = P6_witness i) ∧
      (∀ j : Fin N, 6 ≤ j.val →
        ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
          P j = (a * (P6_witness 1).1 + b * (P6_witness 3).1 + c * (P6_witness 4).1,
                 a * (P6_witness 1).2 + b * (P6_witness 3).2 + c * (P6_witness 4).2)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      exact ⟨P6_witness, hP6.1, fun i => rfl, fun j hj => absurd hj (by omega)⟩
    | succ m hm ih =>
      rcases ih with ⟨P, hP, hext, hins⟩
      let v1 := P6_witness 1; let v3 := P6_witness 3; let v4 := P6_witness 4
      let γ : ℝ → Pt2 := fun t =>
        ((1 - t - t ^ 2) * v1.1 + t * v3.1 + t ^ 2 * v4.1,
         (1 - t - t ^ 2) * v1.2 + t * v3.2 + t ^ 2 * v4.2)
      -- For every distinct pair (i, j) in Fin m, {t | orientDet (P i) (P j) (γ t) = 0} has ≤ 2 elements!
      have hbad_fin : ∀ i j : Fin m, i ≠ j →
          ({ t : ℝ | orientDet (P i) (P j) (γ t) = 0 }).Finite := by
        intro i j hij
        let dx := (P j).1 - (P i).1; let dy := (P j).2 - (P i).2
        have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
          by_contra h; push Not at h
          apply hij; apply hP.1
          exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
        -- orientDet (P i) (P j) (γ t) = c2 * t^2 + c1 * t + c0 with (c2, c1) ≠ (0, 0)
        let c2 := dx * (v4.2 - v1.2) - dy * (v4.1 - v1.1)
        let c1 := dx * (v3.2 - v1.2) - dy * (v3.1 - v1.1)
        let c0 := dx * (v1.2 - (P i).2) - dy * (v1.1 - (P i).1)
        have hpoly : ∀ t : ℝ, orientDet (P i) (P j) (γ t) = c2 * t ^ 2 + c1 * t + c0 := by
          intro t; unfold orientDet γ; dsimp only [dx, dy, c2, c1, c0]; ring
        have hc_ne : c2 ≠ 0 ∨ c1 ≠ 0 := by
          by_contra hc; push Not at hc
          have hdet134 : orientDet v1 v3 v4 ≠ 0 := hP6.1.2 1 3 4 (by decide) (by decide) (by decide)
          have h1 : dx * orientDet v1 v3 v4 = 0 := by
            unfold orientDet; linear_combination (v3.1 - v1.1) * hc.1 - (v4.1 - v1.1) * hc.2
          have h2 : dy * orientDet v1 v3 v4 = 0 := by
            unfold orientDet; linear_combination (v3.2 - v1.2) * hc.1 - (v4.2 - v1.2) * hc.2
          rcases hd_ne with hx | hy
          · exact hdet134 ((mul_eq_zero.mp h1).resolve_left hx)
          · exact hdet134 ((mul_eq_zero.mp h2).resolve_left hy)
        by_cases hc2 : c2 = 0
        · have hc1 : c1 ≠ 0 := hc_ne.resolve_left (not_not.mpr hc2)
          refine (Set.finite_singleton (-c0 / c1)).subset fun t ht => ?_
          change orientDet (P i) (P j) (γ t) = 0 at ht
          rw [hpoly t, hc2, zero_mul, zero_add] at ht
          rw [Set.mem_singleton_iff]
          exact eq_div_of_mul_eq hc1 (by linarith)
        · let r := Real.sqrt (c1 ^ 2 - 4 * c2 * c0)
          refine ((Set.finite_singleton ((-c1 + r) / (2 * c2))).union
            (Set.finite_singleton ((-c1 - r) / (2 * c2)))).subset fun t ht => ?_
          change orientDet (P i) (P j) (γ t) = 0 at ht
          rw [hpoly t] at ht
          have hsq : (2 * c2 * t + c1) ^ 2 = c1 ^ 2 - 4 * c2 * c0 := by linear_combination 4 * c2 * ht
          have hnn : 0 ≤ c1 ^ 2 - 4 * c2 * c0 := by rw [← hsq]; exact sq_nonneg _
          have hr2 : (2 * c2 * t + c1) ^ 2 = r ^ 2 := by rw [hsq, Real.sq_sqrt hnn]
          have h2c2 : 2 * c2 ≠ 0 := mul_ne_zero two_ne_zero hc2
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr2 with hpos | hneg
          · left; rw [Set.mem_singleton_iff]
            exact eq_div_of_mul_eq h2c2 (by linarith)
          · right; rw [Set.mem_singleton_iff]
            exact eq_div_of_mul_eq h2c2 (by linarith)
      let bad : Set ℝ := ⋃ (i : Fin m), ⋃ (j : Fin m),
        if i ≠ j then { t : ℝ | orientDet (P i) (P j) (γ t) = 0 } else ∅
      have hbad_finite : bad.Finite :=
        Set.finite_iUnion fun i => Set.finite_iUnion fun j => by
          split_ifs with h
          · exact hbad_fin i j h
          · exact Set.finite_empty
      have hinf : (Set.Ioo (1 / 4 : ℝ) (1 / 2)).Infinite := Set.Ioo_infinite (by norm_num)
      rcases (hinf.sdiff hbad_finite).nonempty with ⟨t, ht_ioo, ht_not_bad⟩
      let Q : Fin (m + 1) → Pt2 := Fin.snoc P (γ t)
      have hdet_ne : ∀ i j k : Fin (m + 1), i ≠ j → i ≠ k → j ≠ k → orientDet (Q i) (Q j) (Q k) ≠ 0 := by
        have hnot_eq : ∀ i j : Fin m, i ≠ j → orientDet (P i) (P j) (γ t) ≠ 0 := by
          intro i j hij h0
          apply ht_not_bad
          refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
          simp [hij, h0]
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro j; refine Fin.lastCases (fun _ hij => absurd rfl hij) (fun j' => ?_) j
          intro k; refine Fin.lastCases (fun _ hik _ => absurd rfl hik) (fun k' _ _ hjk => ?_) k
          simp only [Q, Fin.snoc_last, Fin.snoc_castSucc]
          rw [← orientDet_cyc]
          exact hnot_eq j' k' (fun h => hjk (congrArg Fin.castSucc h))
        · intro j; refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro k; refine Fin.lastCases (fun _ _ hjk => absurd rfl hjk) (fun k' _ hik _ => ?_) k
            simp only [Q, Fin.snoc_last, Fin.snoc_castSucc]
            rw [orientDet_swap23]
            exact neg_ne_zero.mpr (hnot_eq i' k' (fun h => hik (congrArg Fin.castSucc h)))
          · intro k; refine Fin.lastCases (fun hij _ _ => ?_) (fun k' hij hik hjk => ?_) k
            · simp only [Q, Fin.snoc_last, Fin.snoc_castSucc]
              exact hnot_eq i' j' (fun h => hij (congrArg Fin.castSucc h))
            · simp only [Q, Fin.snoc_castSucc]
              exact hP.2 i' j' k' (fun h => hij (congrArg Fin.castSucc h))
                (fun h => hik (congrArg Fin.castSucc h)) (fun h => hjk (congrArg Fin.castSucc h))
      have hQ_cfg : IsConfig Q := by
        refine ⟨fun i j hij => ?_, hdet_ne⟩
        by_contra hne
        have hex : ∃ k : Fin (m + 1), k ≠ i ∧ k ≠ j := by
          have hlt : ({i, j} : Finset (Fin (m + 1))).card < (Finset.univ : Finset (Fin (m + 1))).card := by
            have h2 : ({i, j} : Finset (Fin (m + 1))).card ≤ 2 := Finset.card_le_two
            simp only [Finset.card_univ, Fintype.card_fin]; omega
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨k, _, hk⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact ⟨k, hk.1, hk.2⟩
        rcases hex with ⟨k, hki, hkj⟩
        have hd := hdet_ne i j k hne hki.symm hkj.symm
        rw [hij] at hd; unfold orientDet at hd; exact hd (by ring)
      refine ⟨Q, hQ_cfg, fun i => ?_, fun j => ?_⟩
      · have : (⟨i.val, by omega⟩ : Fin (m + 1)) = (⟨i.val, by omega⟩ : Fin m).castSucc := rfl
        rw [this]; simp only [Q, Fin.snoc_castSucc]; exact hext i
      · refine Fin.lastCases (fun _ => ?_) (fun j' hj => ?_) j
        · simp only [Q, Fin.snoc_last]
          exact ⟨1 - t - t ^ 2, t, t ^ 2, by nlinarith [ht_ioo.1, ht_ioo.2],
            by linarith [ht_ioo.1], by nlinarith [ht_ioo.1], by ring, rfl⟩
        · simp only [Q, Fin.snoc_castSucc]
          exact hins j' (by simpa using hj)
  -- Part 3: P7_witness via Part 1!
  have hP7 : IsConfig P7_witness ∧ hullSize P7_witness = 3 ∧
      IsSingleChirotope (equivClassOf P7_witness) ∧
      ClassConj1 (equivClassOf P7_witness) ∧
      ClassConj2 (equivClassOf P7_witness) := by
    have h7c := isConfig_P7_witness
    have hres := hpart1 7 (by decide) P7_witness h7c
      (fun i => by fin_cases i <;> rfl)
      (fun j hj => by
        have hj6 : j = 6 := Fin.ext (by omega)
        subst hj6
        refine ⟨25 / 64, 503 / 1344, 79 / 336, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        have hp7 : P7_witness 6 = (5, -1) := rfl
        have hp61 : P6_witness 1 = (-12, 21) := rfl
        have hp63 : P6_witness 3 = (24, -7) := rfl
        have hp64 : P6_witness 4 = (3, -28) := rfl
        rw [hp7, hp61, hp63, hp64]
        ext <;> norm_num)
    exact ⟨h7c, hres⟩
  refine ⟨hpart1, fun N hN => ?_, hP7⟩
  rcases hex_strong N hN with ⟨P, hP, hext, hins⟩
  exact ⟨P, hP, hext, hins, hpart1 N hN P hP hext hins⟩

/-! ### 8. Corollary 16 (`C18`) & Main Classification for `4 ≤ N ≤ 6` (`C1`) -/

/-- **C18 (Corollary 16, unified summary for `N = 3`, `4 ≤ N ≤ 6`, and general `N`):** -/
theorem corollary11_summary :
    (∀ E ∈ EquivClasses 3, ClassConj1 E ∧ ClassConj2 E) ∧
    (∀ E ∈ EquivClasses 4,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P) ∧
      (¬ IsSingleChirotope E → HasOneEdgeFlip E)) ∧
    (∀ E ∈ EquivClasses 5,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (IsSingleChirotope E ↔ ∀ P ∈ E, 4 ≤ hullSize P) ∧
      (¬ IsSingleChirotope E → HasOneEdgeFlip E)) ∧
    (∀ (N : ℕ) (hN : 4 ≤ N) (E : Set (Fin N → Pt2)), IsEquivClass E →
      ((∃ P ∈ E, 4 ≤ hullSize P) → IsSingleChirotope E) ∧
      (IsSingleChirotope E → ClassConj1 E ∧ ClassConj2 E) ∧
      (HasOneEdgeFlip E → ¬ ClassConj1 E ∧ ¬ ClassConj2 E)) ∧
    (∀ (N : ℕ) (hN : 4 ≤ N), ∃ E ∈ EquivClasses N,
      (∀ P ∈ E, hullSize P = 3) ∧ ¬ ClassConj1 E ∧ ¬ ClassConj2 E) ∧
    (∀ (N : ℕ) (hN : 6 ≤ N), ∃ E ∈ EquivClasses N,
      (∀ P ∈ E, hullSize P = 3) ∧ IsSingleChirotope E ∧ ClassConj1 E ∧ ClassConj2 E) ∧
    (∀ E ∈ EquivClasses 6,
      (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) ∧
      (¬ IsSingleChirotope E → HasOneEdgeFlip E ∨ E ∈ symmOrbitClass E_pin)) ∧
    (∀ (N : ℕ) (hN : 3 ≤ N) (E : Set (Fin N → Pt2)), IsEquivClass E →
      (ClassConj1 E ↔ ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
        angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) → IsPlanarUpToScale d) ∧
      (ClassConj2 E ↔ ∀ d : Fin N → Fin N → ℝ, IsLengthArray d →
        angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)) →
        ∃ (lam : ℝ) (Q : Fin N → Pt2), 0 < lam ∧ Q ∈ E ∧
          ∀ x y : Fin N, x ≠ y → dist2 (Q x) (Q y) = lam * d x y)) := by
  have h12 := theorem12_classification_N6
  have h8 := prop8_insertion_all_N_ge_6
  refine ⟨?_, N4_summary_equiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) N = 3
    intro E hE
    have h := theorem0_three_points.2 E hE
    exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · -- (b) N = 5
    intro E hE
    rcases theorem5_classification_N5 with ⟨_, _, _, _, _, _, _, _, _, _, h5equiv⟩
    have h5 := h5equiv E hE
    exact ⟨h5.1, h5.2.1, h5.2.2, N5_multi_hasOneEdgeFlip hE⟩
  · -- (c) general N ≥ 4
    intro N hN E hE
    refine ⟨fun h4 => ((theorem6_hull_ge_four hN E hE).1 h4).1, fun hs => ?_, fun hfl => ?_⟩
    · rcases hE with ⟨P0, hP0, rfl⟩
      have h1 := (theorem1_single_chirotope hN (equivClassOf P0) ⟨P0, hP0, rfl⟩ hs (chirotopeOf P0)
        (fun P hP => hs P hP P0 (mem_equivClassOf_self hP0))).1
      exact ⟨h1.2, h1.1⟩
    · rcases hfl with ⟨P, hP, P', hP', u, v, hflip⟩
      exact (theorem9_one_edge_flip hN E hE P P' hP hP' u v hflip).2.2
  · -- (c') general N ≥ 4 triangular failure via parabola chains!
    intro N hN
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : 3 ≤ m := by omega
    have hp := prop10_parabola_chains.1 m hm
    let E_N := equivClassOf (parabolaChain m ⟨0, by omega⟩)
    refine ⟨E_N, ⟨parabolaChain m ⟨0, by omega⟩, (hp.1 ⟨0, by omega⟩).1, rfl⟩,
      (theorem6_hull_ge_four hN E_N ⟨parabolaChain m ⟨0, by omega⟩, (hp.1 ⟨0, by omega⟩).1, rfl⟩).2 hp.2.2.2.1,
      hp.2.2.2.1, hp.2.2.2.2⟩
  · -- (d) general N ≥ 6 triangular single-chirotope via Proposition 13 (C12)!
    intro N hN
    rcases h8.2.1 N hN with ⟨P, hP, _, _, hh3, hs, h1, h2⟩
    refine ⟨equivClassOf P, ⟨P, hP, rfl⟩, ?_, hs, h1, h2⟩
    intro Q hQ
    rw [hullSize_eq_of_chirotope_eq hQ.1 hP (hs Q hQ P (mem_equivClassOf_self hP))]
    exact hh3
  · -- (e) N = 6
    intro E hE
    rcases h12 with ⟨_, _, _, _, _, _, _, _, hpin_eq, _, hequiv6⟩
    have h6 := hequiv6 E hE
    refine ⟨h6.1, h6.2, fun hns => ?_⟩
    by_cases hfl : HasOneEdgeFlip E
    · exact Or.inl hfl
    · right
      rw [← hpin_eq]
      refine ⟨hE, ?_, hfl⟩
      by_contra hlt2
      have hfin_c : (classChirotopes E).Finite := by
        refine Set.Finite.subset (Set.finite_of_ncard_ne_zero (by rw [realizableChirotopes_6_ncard]; omega)) ?_
        rintro _ ⟨R, hR, rfl⟩; rcases hE with ⟨_, _, rfl⟩; exact ⟨R, hR.1, rfl⟩
      have hpos : 0 < (classChirotopes E).ncard := by
        rcases hE with ⟨P0, hP0, rfl⟩
        exact (Set.ncard_pos hfin_c).mpr ⟨chirotopeOf P0, P0, mem_equivClassOf_self hP0, rfl⟩
      have h1 : (classChirotopes E).ncard = 1 := by omega
      rcases Set.ncard_eq_one.mp h1 with ⟨χ0, hχ0⟩
      apply hns
      intro P hP Q hQ
      have hP' : chirotopeOf P ∈ ({χ0} : Set _) := by rw [← hχ0]; exact ⟨P, hP, rfl⟩
      have hQ' : chirotopeOf Q ∈ ({χ0} : Set _) := by rw [← hχ0]; exact ⟨Q, hQ, rfl⟩
      simp at hP' hQ'; rw [hP', hQ']
  · -- (f) length-array characterizations for all N ≥ 3
    intro N hN E hE
    have h14 := theorem14_length_form hN
    refine ⟨(h14.2.2.2.2.1 E hE).2, ?_⟩
    constructor
    · intro hC2 d hd hmem
      have hθ_in : angleVecOfLengths d ∈ angleImage E := by
        rw [← hC2]; exact ⟨hmem, hd.mem_SineSet⟩
      rcases hθ_in with ⟨Q, hQE, hQa⟩
      rcases hE with ⟨_, _, rfl⟩
      rw [angleVec_eq_angleVecOfLengths] at hQa
      rcases law_of_sines_chain hN hd hQE.1.dist2_isLengthArray hQa.symm with ⟨lam, hlam, hsc⟩
      exact ⟨lam, Q, hlam, hQE, fun x y _ => hsc x y⟩
    · intro hall
      apply Set.Subset.antisymm
      · rintro θ ⟨haff, hS⟩
        have hθ_ex := (h14.1 θ hS.1).mp ⟨satisfiesT_of_mem_affineSpan (fun φ hφ => by
          rcases hφ with ⟨R, hR, rfl⟩; rcases hE with ⟨_, _, rfl⟩; exact hR.1.satisfiesT) haff, hS⟩
        rcases hθ_ex with ⟨d, hd, rfl⟩
        rcases hall d hd haff with ⟨lam, Q, hlam, hQE, hsc⟩
        refine ⟨Q, hQE, ?_⟩
        funext s
        unfold angleVec angleVecOfLengths angle2
        rw [hsc s.node s.p1 s.hnode_ne_p1, hsc s.node s.p2 s.hnode_ne_p2,
            hsc s.p1 s.p2 (ne_of_lt s.hp1_lt_p2)]
        exact lawOfCosinesAngle_scale hlam
      · rintro _ ⟨Q, hQE, rfl⟩
        rcases hE with ⟨_, _, rfl⟩
        exact ⟨subset_affineSpan ℝ _ ⟨Q, hQE, rfl⟩, hQE.1.mem_SineSet⟩

/-- **C1 (Theorem 17, Main Classification for `4 ≤ N ≤ 6`):**
For every `4 ≤ N ≤ 6` and every equivalency class `E`, class-wide Conjecture 1 holds
iff class-wide Conjecture 2 holds iff `E` is a single-chirotope class. -/
theorem main_classification_4_to_6 (N : ℕ) (hN : 4 ≤ N ∧ N ≤ 6)
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E) :
    (ClassConj1 E ↔ ClassConj2 E) ∧ (ClassConj2 E ↔ IsSingleChirotope E) := by
  have h11 := corollary11_summary
  have hcases : N = 4 ∨ N = 5 ∨ N = 6 := by omega
  rcases hcases with rfl | rfl | rfl
  · have h := h11.2.1 E hE; exact ⟨h.1, h.2.1⟩
  · have h := h11.2.2.1 E hE; exact ⟨h.1, h.2.1⟩
  · have h := h11.2.2.2.2.2.2.1 E hE; exact ⟨h.1, h.2.1⟩

end PlanarAngleClass
