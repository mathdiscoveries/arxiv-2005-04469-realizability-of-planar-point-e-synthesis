/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.GeneralTheory

/-!
# Extreme-Vertex Lemma, Hull Size `≥ 4`, and Interior Insertion

Proves:
- `lemmaX_extreme_vertex` (Lemma 10, parts (a) and (b)). Part (a) uses majority-rule cancellation where
  two of the three cyclic signs at `A` differ, and the four-point determinant identity where all three
  agree. Part (b) gets the sector signs of `P` from the equations `(S_χ)`, transfers them to `Q` by the
  majority rule and applies part (a).
- `convex_four_single_chirotope` (convex 4-point classes are single-chirotope)
- `theorem6_hull_ge_four` (Theorem 11, all `N ≥ 4`, unconditional)
- `insertion_preserves_single_chirotope` (general insertion mechanism for Proposition 13)
-/

@[expose] public section

namespace PlanarAngleClass

/-! ### 1. Lemma 10 (Extreme Vertex) -/

/-- Helper: if `χ(p, A, q)` and `χ(p, r, A)` have opposite signs in both `P` and `Q` and
`SameRadialSystem P Q`, then `χ_Q(p, q, r) = χ_P(p, q, r)`. -/
theorem chirotope_eq_of_opposite_flanks {N : ℕ} {P Q : Fin N → Pt2}
    (hP : IsConfig P) (hQ : IsConfig Q) (hrad : SameRadialSystem P Q)
    {i a b c : Fin N} (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP_opp : chirotopeOf P i a b + chirotopeOf P i c a = 0)
    (hQ_opp : chirotopeOf Q i a b + chirotopeOf Q i c a = 0) :
    chirotopeOf Q i b c = chirotopeOf P i b c := by
  have hm := (sameRadialSystem_iff_majority hP hQ).mp hrad i a b c hia hib hic hab hac hbc
  have hP1 : chirotopeOf P i a b + chirotopeOf P i b c + chirotopeOf P i c a = chirotopeOf P i b c := by
    omega
  have hQ1 : chirotopeOf Q i a b + chirotopeOf Q i b c + chirotopeOf Q i c a = chirotopeOf Q i b c := by
    omega
  rw [hP1, hQ1] at hm
  rcases (chirotopeOf_isAltSign hP).1 i b c hib hic hbc with hp | hp <;>
  rcases (chirotopeOf_isAltSign hQ).1 i b c hib hic hbc with hq | hq <;>
  rw [hp, hq] at hm ⊢ <;> omega

/-- If the angles at `P A` add up along the ray to `P x`, as they do in the open `< π` sector between
the rays to `P B` and `P C`, then `(S_χ)` gives both sign equalities. -/
theorem open_sector_signs {N : ℕ} {P : Fin N → Pt2} (hP : IsConfig P)
    {A B C x : Fin N} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hxA : x ≠ A) (hxB : x ≠ B) (hxC : x ≠ C)
    (hsum : angle2 (P A) (P B) (P x) + angle2 (P A) (P x) (P C) = angle2 (P A) (P B) (P C)) :
    chirotopeOf P A B x = chirotopeOf P A B C ∧
    chirotopeOf P A x C = chirotopeOf P A B C := by
  have hS := hP.satisfiesS A B x C hAB hxA.symm hAC hxB.symm hBC hxC
  rw [slotVal_angleVec P hAB hxA.symm hxB.symm,
      slotVal_angleVec P hxA.symm hAC hxC,
      slotVal_angleVec P hAC hAB hBC.symm] at hS
  have hsym : angle2 (P A) (P C) (P B) = angle2 (P A) (P B) (P C) := by
    unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P C) (P B)]; congr 1; ring
  rw [hsym, ← hsum, chirotopeOf_swap23 P A B C] at hS
  have ha := angle2_bounds_of_det_ne_zero (hP.2 A B x hAB hxA.symm hxB.symm)
  have hb := angle2_bounds_of_det_ne_zero (hP.2 A x C hxA.symm hAC hxC)
  have hc := angle2_bounds_of_det_ne_zero (hP.2 A B C hAB hAC hBC)
  have h1 := (chirotopeOf_isAltSign hP).1 A B x hAB hxA.symm hxB.symm
  have h2 := (chirotopeOf_isAltSign hP).1 A x C hxA.symm hAC hxC
  have h3 := (chirotopeOf_isAltSign hP).1 A B C hAB hAC hBC
  rcases h1 with s1 | s1 <;> rcases h2 with s2 | s2 <;> rcases h3 with s3 | s3 <;>
    rw [s1, s2, s3] at hS ⊢ <;>
    simp only [sRhs, Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_neg,
      show (1 : ℤ) = 1 from rfl, show (-1 : ℤ) = -1 from rfl,
      show ¬((1 : ℤ) = -1) by omega, show ¬((-1 : ℤ) = 1) by omega,
      and_self, and_false, false_and, ↓reduceIte] at hS ⊢
  all_goals first | exact ⟨rfl, rfl⟩ | linarith

/-- **C9 (Lemma 10, extreme vertex).** -/
theorem lemmaX_extreme_vertex {N : ℕ}
    (P Q : Fin N → Pt2) (hP : IsConfig P) (hQ : IsConfig Q)
    (hrad : SameRadialSystem P Q) (A B C : Fin N) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ((∀ x y : Fin N, x ≠ A → y ≠ A → chirotopeOf Q A x y = chirotopeOf P A x y) →
      chirotopeOf Q = chirotopeOf P) ∧
    ((∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
        angle2 (P A) (P B) (P x) + angle2 (P A) (P x) (P C) = angle2 (P A) (P B) (P C)) →
      chirotopeOf Q A B C = chirotopeOf P A B C →
      chirotopeOf Q = chirotopeOf P) := by
  -- Part (a)
  have hpart_a : (∀ x y : Fin N, x ≠ A → y ≠ A → chirotopeOf Q A x y = chirotopeOf P A x y) →
      chirotopeOf Q = chirotopeOf P := by
    intro hagree
    have htri_avoid : ∀ p q r : Fin N, p ≠ A → q ≠ A → r ≠ A → p ≠ q → p ≠ r → q ≠ r →
        chirotopeOf Q p q r = chirotopeOf P p q r := by
      have hcore : ∀ p q r : Fin N, p ≠ A → q ≠ A → r ≠ A → p ≠ q → p ≠ r → q ≠ r →
          chirotopeOf P A r p ≠ chirotopeOf P A p q →
          chirotopeOf Q p q r = chirotopeOf P p q r := by
        intro p q r hpA hqA hrA hpq hpr hqr hdiff
        have hP_opp : chirotopeOf P p A q + chirotopeOf P p r A = 0 := by
          have h1 : chirotopeOf P p A q = -chirotopeOf P A p q := chirotopeOf_swap12 P A p q
          have h2 : chirotopeOf P p r A = -chirotopeOf P A r p := by
            rw [chirotopeOf_cyc P A p r, chirotopeOf_swap23 P A r p]
          rcases (chirotopeOf_isAltSign hP).1 A r p hrA.symm hpA.symm hpr.symm with hs2 | hs2 <;>
          rcases (chirotopeOf_isAltSign hP).1 A p q hpA.symm hqA.symm hpq with hs3 | hs3 <;> omega
        have hQ_opp : chirotopeOf Q p A q + chirotopeOf Q p r A = 0 := by
          have h1 : chirotopeOf Q p A q = -chirotopeOf Q A p q := chirotopeOf_swap12 Q A p q
          have h2 : chirotopeOf Q p r A = -chirotopeOf Q A r p := by
            rw [chirotopeOf_cyc Q A p r, chirotopeOf_swap23 Q A r p]
          have heq1 : chirotopeOf Q A p q = chirotopeOf P A p q := hagree p q hpA hqA
          have heq2 : chirotopeOf Q A r p = chirotopeOf P A r p := hagree r p hrA hpA
          have hP1 : chirotopeOf P p A q = -chirotopeOf P A p q := chirotopeOf_swap12 P A p q
          have hP2 : chirotopeOf P p r A = -chirotopeOf P A r p := by
            rw [chirotopeOf_cyc P A p r, chirotopeOf_swap23 P A r p]
          omega
        exact chirotope_eq_of_opposite_flanks hP hQ hrad hpA hpq hpr hqA.symm hrA.symm hqr hP_opp hQ_opp
      intro p q r hpA hqA hrA hpq hpr hqr
      by_cases h23 : chirotopeOf P A r p ≠ chirotopeOf P A p q
      · exact hcore p q r hpA hqA hrA hpq hpr hqr h23
      · by_cases h31 : chirotopeOf P A p q ≠ chirotopeOf P A q r
        · rw [← chirotopeOf_cyc Q, ← chirotopeOf_cyc P]
          exact hcore q r p hqA hrA hpA hqr hpq.symm hpr.symm h31
        · push_neg at h23 h31
          -- All three signs s1 = χ(A,q,r), s2 = χ(A,r,p), s3 = χ(A,p,q) agree!
          have hP4_P : orientDet (P p) (P q) (P r) =
              orientDet (P A) (P q) (P r) + orientDet (P A) (P r) (P p) + orientDet (P A) (P p) (P q) := by
            have h := orientDet_P4 (P A) (P p) (P q) (P r)
            have hsw := orientDet_swap23 (P A) (P p) (P r)
            linarith
          have hP4_Q : orientDet (Q p) (Q q) (Q r) =
              orientDet (Q A) (Q q) (Q r) + orientDet (Q A) (Q r) (Q p) + orientDet (Q A) (Q p) (Q q) := by
            have h := orientDet_P4 (Q A) (Q p) (Q q) (Q r)
            have hsw := orientDet_swap23 (Q A) (Q p) (Q r)
            linarith
          have hs1Q : chirotopeOf Q A q r = chirotopeOf P A q r := hagree q r hqA hrA
          have hs2Q : chirotopeOf Q A r p = chirotopeOf P A r p := hagree r p hrA hpA
          have hs3Q : chirotopeOf Q A p q = chirotopeOf P A p q := hagree p q hpA hqA
          rcases (chirotopeOf_isAltSign hP).1 A q r hqA.symm hrA.symm hqr with hpos | hneg
          · have hp1 : 0 < orientDet (P A) (P q) (P r) := signR_eq_one_iff.mp hpos
            have hp2 : 0 < orientDet (P A) (P r) (P p) := signR_eq_one_iff.mp (h23.trans (h31.trans hpos))
            have hp3 : 0 < orientDet (P A) (P p) (P q) := signR_eq_one_iff.mp (h31.trans hpos)
            have hq1 : 0 < orientDet (Q A) (Q q) (Q r) := signR_eq_one_iff.mp (hs1Q.trans hpos)
            have hq2 : 0 < orientDet (Q A) (Q r) (Q p) := signR_eq_one_iff.mp (hs2Q.trans (h23.trans (h31.trans hpos)))
            have hq3 : 0 < orientDet (Q A) (Q p) (Q q) := signR_eq_one_iff.mp (hs3Q.trans (h31.trans hpos))
            unfold chirotopeOf; rw [hP4_P, hP4_Q, signR_eq_one_iff.mpr (by linarith), signR_eq_one_iff.mpr (by linarith)]
          · have hp1 : orientDet (P A) (P q) (P r) < 0 := signR_eq_neg_one_iff.mp hneg
            have hp2 : orientDet (P A) (P r) (P p) < 0 := signR_eq_neg_one_iff.mp (h23.trans (h31.trans hneg))
            have hp3 : orientDet (P A) (P p) (P q) < 0 := signR_eq_neg_one_iff.mp (h31.trans hneg)
            have hq1 : orientDet (Q A) (Q q) (Q r) < 0 := signR_eq_neg_one_iff.mp (hs1Q.trans hneg)
            have hq2 : orientDet (Q A) (Q r) (Q p) < 0 := signR_eq_neg_one_iff.mp (hs2Q.trans (h23.trans (h31.trans hneg)))
            have hq3 : orientDet (Q A) (Q p) (Q q) < 0 := signR_eq_neg_one_iff.mp (hs3Q.trans (h31.trans hneg))
            unfold chirotopeOf; rw [hP4_P, hP4_Q, signR_eq_neg_one_iff.mpr (by linarith), signR_eq_neg_one_iff.mpr (by linarith)]
    funext i j k
    by_cases hij : i = j
    · subst hij; simp [chirotopeOf, orientDet_self12]
    · by_cases hik : i = k
      · subst hik; simp [chirotopeOf, orientDet_self13]
      · by_cases hjk : j = k
        · subst hjk; simp [chirotopeOf, orientDet_self23]
        · by_cases hiA : i = A
          · rw [hiA]; exact hagree j k (hiA ▸ Ne.symm hij) (hiA ▸ Ne.symm hik)
          · by_cases hjA : j = A
            · rw [hjA, chirotopeOf_swap12 Q, chirotopeOf_swap12 P, hagree i k hiA (hjA ▸ Ne.symm hjk)]
            · by_cases hkA : k = A
              · rw [hkA, chirotopeOf_cyc Q A i j, chirotopeOf_cyc P A i j]
                exact hagree i j hiA hjA
              · exact htri_avoid i j k hiA hjA hkA hij hik hjk
  -- Part (b): derive the sector signs in `P`, transfer them to `Q` by the majority rule, apply part (a)
  have hpart_b : (∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
        angle2 (P A) (P B) (P x) + angle2 (P A) (P x) (P C) = angle2 (P A) (P B) (P C)) →
      chirotopeOf Q A B C = chirotopeOf P A B C →
      chirotopeOf Q = chirotopeOf P := by
    intro hsector hABC
    have hP_sec : ∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
        chirotopeOf P A B x = chirotopeOf P A B C ∧ chirotopeOf P A x C = chirotopeOf P A B C :=
      fun x hxA hxB hxC => open_sector_signs hP hAB hAC hBC hxA hxB hxC (hsector x hxA hxB hxC)
    -- Deduce same sector signs in Q via majority rule at A on (B, x, C)
    have hQ_sec : ∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
        chirotopeOf Q A B x = chirotopeOf P A B C ∧ chirotopeOf Q A x C = chirotopeOf P A B C := by
      intro x hxA hxB hxC
      have hP1 := hP_sec x hxA hxB hxC
      have hm := (sameRadialSystem_iff_majority hP hQ).mp hrad A B x C hAB hxA.symm hAC hxB.symm hBC hxC
      rw [chirotopeOf_swap23 P A B C, chirotopeOf_swap23 Q A B C, hABC, hP1.1, hP1.2] at hm
      rcases (chirotopeOf_isAltSign hP).1 A B C hAB hAC hBC with hσ | hσ <;>
      rcases (chirotopeOf_isAltSign hQ).1 A B x hAB hxA.symm hxB.symm with hq1 | hq1 <;>
      rcases (chirotopeOf_isAltSign hQ).1 A x C hxA.symm hAC hxC with hq2 | hq2 <;>
      rw [hσ, hq1, hq2] at hm ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega
    -- Now apply part (a): prove chirotopeOf Q A x y = chirotopeOf P A x y for all x, y ≠ A
    apply hpart_a
    intro x y hxA hyA
    by_cases hxy : x = y
    · subst hxy; simp [chirotopeOf, orientDet_self23]
    · by_cases hxB : x = B
      · subst hxB
        by_cases hyC : y = C
        · subst hyC; exact hABC
        · rw [(hQ_sec y hyA (Ne.symm hxy) hyC).1, (hP_sec y hyA (Ne.symm hxy) hyC).1]
      · by_cases hyB : y = B
        · subst hyB
          rw [chirotopeOf_swap23 Q, chirotopeOf_swap23 P]
          by_cases hxC : x = C
          · subst hxC; rw [hABC]
          · rw [(hQ_sec x hxA hxB hxC).1, (hP_sec x hxA hxB hxC).1]
        · -- Both x, y ≠ B: in both P and Q, χ(A, B, x) = σ and χ(A, y, B) = -σ,
          -- so the majority at A on (B, x, y) is literally χ(A, x, y)!
          by_cases hxC : x = C
          · subst hxC
            rw [chirotopeOf_swap23 Q, chirotopeOf_swap23 P, (hQ_sec y hyA hyB (Ne.symm hxy)).2,
                (hP_sec y hyA hyB (Ne.symm hxy)).2]
          · by_cases hyC : y = C
            · subst hyC
              rw [(hQ_sec x hxA hxB hxC).2, (hP_sec x hxA hxB hxC).2]
            · apply chirotope_eq_of_opposite_flanks hP hQ hrad hAB hxA.symm hyA.symm
                (Ne.symm hxB) (Ne.symm hyB) hxy
              · rw [chirotopeOf_swap23 P A B y, (hP_sec x hxA hxB hxC).1, (hP_sec y hyA hyB hyC).1]; omega
              · rw [chirotopeOf_swap23 Q A B y, (hQ_sec x hxA hxB hxC).1, (hQ_sec y hyA hyB hyC).1]; omega
  exact ⟨hpart_a, hpart_b⟩

/-! ### 2. Convex 4-Point Single-Chirotope Lemma & Theorem 11 -/

private def bsign (b : Bool) : ℤ := if b then 1 else -1

private def convex4Ok (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : Bool :=
  let p0 := bsign a0; let p1 := bsign a1; let p2 := bsign a2; let p3 := bsign a3
  let q0 := bsign b0; let q1 := bsign b1; let q2 := bsign b2; let q3 := bsign b3
  let okP := !(p0 == 1 && p1 == -1 && p2 == 1 && p3 == -1) &&
             !(p0 == -1 && p1 == 1 && p2 == -1 && p3 == 1) &&
             !(p0 == p2 && p2 == -p1) &&
             !(-p0 == p3 && p3 == p1) &&
             !(p0 == -p3 && -p3 == p2) &&
             !(p1 == p3 && p3 == -p2)
  let okQ := !(q0 == 1 && q1 == -1 && q2 == 1 && q3 == -1) &&
             !(q0 == -1 && q1 == 1 && q2 == -1 && q3 == 1)
  let maj := (decide (0 < p0 + p2 + -p1) == decide (0 < q0 + q2 + -q1)) &&
             (decide (0 < -p0 + p3 + p1) == decide (0 < -q0 + q3 + q1)) &&
             (decide (0 < p0 + -p3 + p2) == decide (0 < q0 + -q3 + q2)) &&
             (decide (0 < p1 + p3 + -p2) == decide (0 < q1 + q3 + -q2))
  !(okP && okQ && maj) || (b0 == a0 && b1 == a1 && b2 == a2 && b3 == a3)

private theorem convex4Ok_all :
    ([false, true].all fun a0 => [false, true].all fun a1 =>
     [false, true].all fun a2 => [false, true].all fun a3 =>
     [false, true].all fun b0 => [false, true].all fun b1 =>
     [false, true].all fun b2 => [false, true].all fun b3 =>
      convex4Ok a0 a1 a2 a3 b0 b1 b2 b3) = true := by
  decide

/-- Pure-kernel 4-point convex sign uniqueness table (256 Bool cases, 0 heartbeats). -/
private theorem convex4_signs_tab (a0 a1 a2 a3 b0 b1 b2 b3 : Bool)
    (hp4 : ¬ (bsign a0 = 1 ∧ bsign a1 = -1 ∧ bsign a2 = 1 ∧ bsign a3 = -1) ∧
           ¬ (bsign a0 = -1 ∧ bsign a1 = 1 ∧ bsign a2 = -1 ∧ bsign a3 = 1))
    (hq4 : ¬ (bsign b0 = 1 ∧ bsign b1 = -1 ∧ bsign b2 = 1 ∧ bsign b3 = -1) ∧
           ¬ (bsign b0 = -1 ∧ bsign b1 = 1 ∧ bsign b2 = -1 ∧ bsign b3 = 1))
    (h0 : ¬ (bsign a0 = bsign a2 ∧ bsign a2 = -bsign a1))
    (h1 : ¬ (-bsign a0 = bsign a3 ∧ bsign a3 = bsign a1))
    (h2 : ¬ (bsign a0 = -bsign a3 ∧ -bsign a3 = bsign a2))
    (h3 : ¬ (bsign a1 = bsign a3 ∧ bsign a3 = -bsign a2))
    (hm0 : 0 < bsign a0 + bsign a2 + -bsign a1 ↔ 0 < bsign b0 + bsign b2 + -bsign b1)
    (hm1 : 0 < -bsign a0 + bsign a3 + bsign a1 ↔ 0 < -bsign b0 + bsign b3 + bsign b1)
    (hm2 : 0 < bsign a0 + -bsign a3 + bsign a2 ↔ 0 < bsign b0 + -bsign b3 + bsign b2)
    (hm3 : 0 < bsign a1 + bsign a3 + -bsign a2 ↔ 0 < bsign b1 + bsign b3 + -bsign b2) :
    bsign b0 = bsign a0 ∧ bsign b1 = bsign a1 ∧ bsign b2 = bsign a2 ∧ bsign b3 = bsign a3 := by
  have hall := convex4Ok_all
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
  have hmem : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  have hok := hall a0 (hmem a0) a1 (hmem a1) a2 (hmem a2) a3 (hmem a3)
    b0 (hmem b0) b1 (hmem b1) b2 (hmem b2) b3 (hmem b3)
  have hnot_beq : ∀ {p : Prop} [Decidable p], ¬ p → decide p = false := fun h => decide_eq_false h
  have hiff_b : ∀ {p q : Prop} [Decidable p] [Decidable q], (p ↔ q) → (decide p == decide q) = true := by
    intro p q _ _ h; by_cases hp : p
    · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]; rfl
    · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]; rfl
  have hp1_f : (bsign a0 == 1 && bsign a1 == -1 && bsign a2 == 1 && bsign a3 == -1) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hp4.1 ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hp2_f : (bsign a0 == -1 && bsign a1 == 1 && bsign a2 == -1 && bsign a3 == 1) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hp4.2 ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have h0_f : (bsign a0 == bsign a2 && bsign a2 == -bsign a1) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h0 h
  have h1_f : (-bsign a0 == bsign a3 && bsign a3 == bsign a1) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h1 h
  have h2_f : (bsign a0 == -bsign a3 && -bsign a3 == bsign a2) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h2 h
  have h3_f : (bsign a1 == bsign a3 && bsign a3 == -bsign a2) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h3 h
  have hq1_f : (bsign b0 == 1 && bsign b1 == -1 && bsign b2 == 1 && bsign b3 == -1) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hq4.1 ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hq2_f : (bsign b0 == -1 && bsign b1 == 1 && bsign b2 == -1 && bsign b3 == 1) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hq4.2 ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  unfold convex4Ok at hok
  dsimp only at hok
  rw [hp1_f, hp2_f, h0_f, h1_f, h2_f, h3_f, hq1_f, hq2_f,
      hiff_b hm0, hiff_b hm1, hiff_b hm2, hiff_b hm3] at hok
  simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  rw [hok.1.1.1, hok.1.1.2, hok.1.2, hok.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Pure 4-point sign check: a convex 4-point configuration (`hullSize = 4`) has a
single-chirotope equivalency class. -/
theorem convex_four_single_chirotope {P Q : Fin 4 → Pt2} (hP : IsConfig P) (hQ : IsConfig Q)
    (hhull : hullSize P = 4) (hrad : SameRadialSystem P Q) :
    chirotopeOf Q = chirotopeOf P := by
  -- Every vertex of P is a hull vertex
  have hall_hull : ∀ i : Fin 4, IsHullVertex P i := by
    classical
    have hcard : (@Finset.filter (Fin 4) (fun i => IsHullVertex P i)
        (Classical.decPred _) Finset.univ).card = (Finset.univ : Finset (Fin 4)).card := by
      simpa [hullSize] using hhull
    have heq := Finset.eq_of_subset_of_card_le (@Finset.filter_subset (Fin 4) (fun i => IsHullVertex P i)
      (Classical.decPred _) Finset.univ) (le_of_eq hcard.symm)
    intro i
    have : i ∈ @Finset.filter (Fin 4) (fun j => IsHullVertex P j) (Classical.decPred _) Finset.univ := by
      rw [heq]; exact Finset.mem_univ i
    exact (@Finset.mem_filter (Fin 4) (fun j => IsHullVertex P j) (Classical.decPred _) _ _).mp this |>.2
  -- Extract the 4 canonical signs of P and Q on (0,1,2), (0,1,3), (0,2,3), (1,2,3)
  set p0 := chirotopeOf P 0 1 2
  set p1 := chirotopeOf P 0 1 3
  set p2 := chirotopeOf P 0 2 3
  set p3 := chirotopeOf P 1 2 3
  set q0 := chirotopeOf Q 0 1 2
  set q1 := chirotopeOf Q 0 1 3
  set q2 := chirotopeOf Q 0 2 3
  set q3 := chirotopeOf Q 1 2 3
  -- (P4) excludes (+,-,+,−) and (-,+,-,+) for both P and Q
  have hP4_filter : ∀ R : Fin 4 → Pt2, IsConfig R →
      ¬ (chirotopeOf R 0 1 2 = 1 ∧ chirotopeOf R 0 1 3 = -1 ∧ chirotopeOf R 0 2 3 = 1 ∧ chirotopeOf R 1 2 3 = -1) ∧
      ¬ (chirotopeOf R 0 1 2 = -1 ∧ chirotopeOf R 0 1 3 = 1 ∧ chirotopeOf R 0 2 3 = -1 ∧ chirotopeOf R 1 2 3 = 1) := by
    intro R _
    have hp4 := orientDet_P4 (R 0) (R 1) (R 2) (R 3)
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      have d0 := signR_eq_one_iff.mp h0; have d1 := signR_eq_neg_one_iff.mp h1
      have d2 := signR_eq_one_iff.mp h2; have d3 := signR_eq_neg_one_iff.mp h3
      linarith
    · rintro ⟨h0, h1, h2, h3⟩
      have d0 := signR_eq_neg_one_iff.mp h0; have d1 := signR_eq_one_iff.mp h1
      have d2 := signR_eq_neg_one_iff.mp h2; have d3 := signR_eq_one_iff.mp h3
      linarith
  -- Convexity (no vertex inside triangle of the other 3) excludes all 8 triangular sign patterns for P!
  have hno_in : ∀ a b d i : Fin 4, a ≠ i → b ≠ i → d ≠ i → a ≠ b → a ≠ d → b ≠ d →
      ¬ (chirotopeOf P a b i = chirotopeOf P b d i ∧ chirotopeOf P b d i = chirotopeOf P d a i) := by
    intro a b d i hai hbi hdi hab had hbd ⟨h1, h2⟩
    exact (not_isHullVertex_iff hP i).mpr ⟨a, b, d, hai, hbi, hdi, hab, had, hbd, h1, h2⟩ (hall_hull i)
  have hni0 := hno_in 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hni1 := hno_in 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hni2 := hno_in 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hni3 := hno_in 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Express all 4 majority equations from SameRadialSystem P Q
  have hm := (sameRadialSystem_iff_majority hP hQ).mp hrad
  have hm0 := hm 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hm1 := hm 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hm2 := hm 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hm3 := hm 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Simplify chirotopes to the 4 canonical triples
  have hrew : ∀ R : Fin 4 → Pt2,
      chirotopeOf R 0 3 1 = -chirotopeOf R 0 1 3 ∧
      chirotopeOf R 1 0 2 = -chirotopeOf R 0 1 2 ∧
      chirotopeOf R 1 3 0 = chirotopeOf R 0 1 3 ∧
      chirotopeOf R 2 0 1 = chirotopeOf R 0 1 2 ∧
      chirotopeOf R 2 1 3 = -chirotopeOf R 1 2 3 ∧
      chirotopeOf R 2 3 0 = chirotopeOf R 0 2 3 ∧
      chirotopeOf R 3 0 1 = chirotopeOf R 0 1 3 ∧
      chirotopeOf R 3 1 2 = chirotopeOf R 1 2 3 ∧
      chirotopeOf R 3 2 0 = -chirotopeOf R 0 2 3 ∧
      chirotopeOf R 1 2 0 = chirotopeOf R 0 1 2 ∧
      chirotopeOf R 2 3 1 = chirotopeOf R 1 2 3 ∧
      chirotopeOf R 3 1 0 = -chirotopeOf R 0 1 3 ∧
      chirotopeOf R 0 2 1 = -chirotopeOf R 0 1 2 ∧
      chirotopeOf R 0 3 2 = -chirotopeOf R 0 2 3 ∧
      chirotopeOf R 1 3 2 = -chirotopeOf R 1 2 3 ∧
      chirotopeOf R 2 0 3 = -chirotopeOf R 0 2 3 ∧
      chirotopeOf R 3 0 2 = chirotopeOf R 0 2 3 ∧
      chirotopeOf R 3 2 1 = -chirotopeOf R 1 2 3 := by
    intro R
    refine ⟨chirotopeOf_swap23 R 0 1 3, chirotopeOf_swap12 R 0 1 2,
      chirotopeOf_cyc R 0 1 3,
      (chirotopeOf_cyc R 2 0 1).symm, chirotopeOf_swap12 R 1 2 3,
      chirotopeOf_cyc R 0 2 3,
      by rw [← chirotopeOf_cyc R 3 0 1], by rw [← chirotopeOf_cyc R 3 1 2],
      by rw [chirotopeOf_swap23 R 3 0 2, ← chirotopeOf_cyc R 3 0 2],
      chirotopeOf_cyc R 0 1 2, chirotopeOf_cyc R 1 2 3,
      by rw [chirotopeOf_swap23 R 3 0 1, ← chirotopeOf_cyc R 3 0 1], chirotopeOf_swap23 R 0 1 2,
      chirotopeOf_swap23 R 0 2 3, chirotopeOf_swap23 R 1 2 3,
      chirotopeOf_swap12 R 0 2 3, by rw [← chirotopeOf_cyc R 3 0 2],
      by rw [chirotopeOf_swap23 R 3 1 2, ← chirotopeOf_cyc R 3 1 2]⟩
  have hP4P := hP4_filter P hP
  have hP4Q := hP4_filter Q hQ
  have hreP := hrew P
  have hreQ := hrew Q
  rw [hreP.1, hreQ.1] at hm0
  rw [hreP.2.1, hreP.2.2.1, hreQ.2.1, hreQ.2.2.1] at hm1
  rw [hreP.2.2.2.1, hreP.2.2.2.2.1, hreP.2.2.2.2.2.1,
      hreQ.2.2.2.1, hreQ.2.2.2.2.1, hreQ.2.2.2.2.2.1] at hm2
  rw [hreP.2.2.2.2.2.2.1, hreP.2.2.2.2.2.2.2.1, hreP.2.2.2.2.2.2.2.2.1,
      hreQ.2.2.2.2.2.2.1, hreQ.2.2.2.2.2.2.2.1, hreQ.2.2.2.2.2.2.2.2.1] at hm3
  rw [hreP.2.2.2.2.2.2.2.2.2.1, hreP.2.2.2.2.2.1, hreP.2.2.2.2.2.2.2.2.2.2.2.1] at hni0
  rw [hreP.2.2.2.2.2.2.2.2.2.2.2.2.1, hreP.2.2.2.2.2.2.2.2.2.2.1, hreP.2.2.2.2.2.2.1] at hni1
  rw [hreP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hreP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hni2
  rw [hreP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hni3
  -- Finite case split on the 4 signs of P and 4 signs of Q via pure kernel Bool table
  have h4eq : q0 = p0 ∧ q1 = p1 ∧ q2 = p2 ∧ q3 = p3 := by
    have hex : ∀ x : ℤ, x = 1 ∨ x = -1 → ∃ b : Bool, x = bsign b := by
      rintro x (rfl | rfl); exact ⟨true, rfl⟩; exact ⟨false, rfl⟩
    rcases hex p0 ((chirotopeOf_isAltSign hP).1 0 1 2 (by decide) (by decide) (by decide)) with ⟨a0, ha0⟩
    rcases hex p1 ((chirotopeOf_isAltSign hP).1 0 1 3 (by decide) (by decide) (by decide)) with ⟨a1, ha1⟩
    rcases hex p2 ((chirotopeOf_isAltSign hP).1 0 2 3 (by decide) (by decide) (by decide)) with ⟨a2, ha2⟩
    rcases hex p3 ((chirotopeOf_isAltSign hP).1 1 2 3 (by decide) (by decide) (by decide)) with ⟨a3, ha3⟩
    rcases hex q0 ((chirotopeOf_isAltSign hQ).1 0 1 2 (by decide) (by decide) (by decide)) with ⟨b0, hb0⟩
    rcases hex q1 ((chirotopeOf_isAltSign hQ).1 0 1 3 (by decide) (by decide) (by decide)) with ⟨b1, hb1⟩
    rcases hex q2 ((chirotopeOf_isAltSign hQ).1 0 2 3 (by decide) (by decide) (by decide)) with ⟨b2, hb2⟩
    rcases hex q3 ((chirotopeOf_isAltSign hQ).1 1 2 3 (by decide) (by decide) (by decide)) with ⟨b3, hb3⟩
    change ¬ (p0 = 1 ∧ p1 = -1 ∧ p2 = 1 ∧ p3 = -1) ∧ ¬ (p0 = -1 ∧ p1 = 1 ∧ p2 = -1 ∧ p3 = 1) at hP4P
    change ¬ (q0 = 1 ∧ q1 = -1 ∧ q2 = 1 ∧ q3 = -1) ∧ ¬ (q0 = -1 ∧ q1 = 1 ∧ q2 = -1 ∧ q3 = 1) at hP4Q
    change ¬ (p0 = p2 ∧ p2 = -p1) at hni0
    change ¬ (-p0 = p3 ∧ p3 = p1) at hni1
    change ¬ (p0 = -p3 ∧ -p3 = p2) at hni2
    change ¬ (p1 = p3 ∧ p3 = -p2) at hni3
    change 0 < p0 + p2 + -p1 ↔ 0 < q0 + q2 + -q1 at hm0
    change 0 < -p0 + p3 + p1 ↔ 0 < -q0 + q3 + q1 at hm1
    change 0 < p0 + -p3 + p2 ↔ 0 < q0 + -q3 + q2 at hm2
    change 0 < p1 + p3 + -p2 ↔ 0 < q1 + q3 + -q2 at hm3
    simp only [ha0, ha1, ha2, ha3] at hP4P hni0 hni1 hni2 hni3 hm0 hm1 hm2 hm3 ⊢
    simp only [hb0, hb1, hb2, hb3] at hP4Q hm0 hm1 hm2 hm3 ⊢
    exact convex4_signs_tab a0 a1 a2 a3 b0 b1 b2 b3 hP4P hP4Q hni0 hni1 hni2 hni3 hm0 hm1 hm2 hm3
  have hQ_alt := chirotopeOf_isAltSign hQ
  have hP_alt := chirotopeOf_isAltSign hP
  have hsort : ∀ (a b c : Fin 4), a < b → b < c → chirotopeOf Q a b c = chirotopeOf P a b c := by
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | (exfalso; revert hab hbc; decide)
      | exact h4eq.1
      | exact h4eq.2.1
      | exact h4eq.2.2.1
      | exact h4eq.2.2.2
  funext i j k
  by_cases hij : i = j
  · subst hij; simp [chirotopeOf, orientDet_self12]
  by_cases hik : i = k
  · subst hik; simp [chirotopeOf, orientDet_self13]
  by_cases hjk : j = k
  · subst hjk; simp [chirotopeOf, orientDet_self23]
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact hsort i j k h1 h2
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · have := hQ_alt.2.2 i k j; have := hP_alt.2.2 i k j; have := hsort i k j h3 h2; omega
      · have := hQ_alt.2.1 k i j; have := hQ_alt.2.2 i k j
        have := hP_alt.2.1 k i j; have := hP_alt.2.2 i k j
        have := hsort k i j h3 h1; omega
  · rcases lt_or_gt_of_ne hik with h3 | h3
    · have := hQ_alt.2.1 j i k; have := hP_alt.2.1 j i k; have := hsort j i k h1 h3; omega
    · rcases lt_or_gt_of_ne hjk with h2 | h2
      · have := hQ_alt.2.2 j k i; have := hQ_alt.2.1 j i k
        have := hP_alt.2.2 j k i; have := hP_alt.2.1 j i k
        have := hsort j k i h2 h3; omega
      · have := hQ_alt.2.1 k j i; have := hQ_alt.2.2 j k i; have := hQ_alt.2.1 j i k
        have := hP_alt.2.1 k j i; have := hP_alt.2.2 j k i; have := hP_alt.2.1 j i k
        have := hsort k j i h2 h1; omega

/-- At a hull vertex `A` of a non-degenerate configuration `P` (`N ≥ 3`), there exist two
distinct hull neighbours `B, C` such that every other point lies in the open angular sector
at `P A` between `P B` and `P C` (and `B, C` are themselves hull vertices). -/
theorem exists_hull_sector {N : ℕ} (hN : 3 ≤ N) {P : Fin N → Pt2} (hP : IsConfig P)
    {A : Fin N} (hA : IsHullVertex P A) :
    ∃ B C : Fin N, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ IsHullVertex P B ∧ IsHullVertex P C ∧
      ∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
        angle2 (P A) (P B) (P x) + angle2 (P A) (P x) (P C) = angle2 (P A) (P B) (P C) := by
  -- Pick the two extreme rays from P A: B with χ(A, B, x) = +1 for all x ∉ {A, B}
  -- and C with χ(A, x, C) = +1 for all x ∉ {A, C}!
  -- Because P A is a hull vertex, there exists a supporting line through P A keeping all other points on one side!
  -- Construct it explicitly: among all x ≠ A, the finite set of rays from P A is strictly contained in an open half-plane!
  -- Proof: if not, P A lies in the convex hull of some ≤ 3 other points (contradicting hA)!
  -- Even cleaner: pick an edge (A, B) that minimizes / maximizes ray angle in that half-plane!
  -- Wait: how do we get a supporting direction (ux, uy) ≠ (0,0) with ∀ x ≠ A, u · (P x - P A) > 0?
  -- By maximizing / finding B with ∀ x ∉ {A, B}, χ(A, B, x) = +1 (a hull edge!).
  -- Direct finite induction / Carathéodory: consider the nonempty set of pairs (B, C) with B ≠ A, C ≠ A, B ≠ C
  -- maximizing angle2 (P A) (P B) (P C) among all pairs (x, y) with χ(A, x, y) = +1!
  let pairs := Finset.univ.filter (fun p : Fin N × Fin N =>
    p.1 ≠ A ∧ p.2 ≠ A ∧ p.1 ≠ p.2 ∧ chirotopeOf P A p.1 p.2 = 1)
  have hp_ne : pairs.Nonempty := by
    have hcard : ({A} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by simp; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hcard with ⟨x, _, hx⟩
    simp only [Finset.mem_singleton] at hx
    have hcard2 : ({A, x} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_pair (Ne.symm hx)]; simp; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hcard2 with ⟨y, _, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rcases (chirotopeOf_isAltSign hP).1 A x y (Ne.symm hx) (Ne.symm hy.1) (Ne.symm hy.2) with h1 | h1
    · exact ⟨(x, y), by simp [pairs, hx, hy.1, Ne.symm hy.2, h1]⟩
    · exact ⟨(y, x), by
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hy.1, hx, hy.2, by rw [chirotopeOf_swap23 P A x y, h1]; rfl⟩⟩
  rcases Finset.exists_max_image pairs (fun p => angle2 (P A) (P p.1) (P p.2)) hp_ne with
    ⟨⟨B, C⟩, hBC_mem, hBC_max⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hBC_mem
  rcases hBC_mem with ⟨hBA, hCA, hBC, hχBC⟩
  have hsector : ∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
      chirotopeOf P A B x = 1 ∧ chirotopeOf P A x C = 1 := by
    intro x hxA hxB hxC
    -- Apply Lemma 1 (S_χ) at A to (B, x, C)
    have hS := hP.satisfiesS A B x C hBA.symm hxA.symm hCA.symm hxB.symm hBC hxC
    rw [slotVal_angleVec P hBA.symm hxA.symm hxB.symm,
        slotVal_angleVec P hxA.symm hCA.symm hxC,
        slotVal_angleVec P hCA.symm hBA.symm hBC.symm] at hS
    have hsym : angle2 (P A) (P C) (P B) = angle2 (P A) (P B) (P C) := by
      unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P C) (P B)]; congr 1; ring
    rw [hsym, chirotopeOf_swap23 P A B C, hχBC] at hS
    have ha := angle2_bounds_of_det_ne_zero (hP.2 A B x hBA.symm hxA.symm hxB.symm)
    have hb := angle2_bounds_of_det_ne_zero (hP.2 A x C hxA.symm hCA.symm hxC)
    have hc := angle2_bounds_of_det_ne_zero (hP.2 A B C hBA.symm hCA.symm hBC)
    rcases (chirotopeOf_isAltSign hP).1 A B x hBA.symm hxA.symm hxB.symm with hs1 | hs1 <;>
    rcases (chirotopeOf_isAltSign hP).1 A x C hxA.symm hCA.symm hxC with hs2 | hs2 <;>
      rw [hs1, hs2] at hS ⊢ <;>
      simp only [sRhs, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
        show (1 : ℤ) = 1 from rfl, show (-1 : ℤ) = -1 from rfl,
        show ¬((1 : ℤ) = -1) by omega, show ¬((-1 : ℤ) = 1) by omega,
        and_self, and_false, false_and, ↓reduceIte] at hS
    · exact ⟨rfl, rfl⟩
    · -- (+, -, -): θ(A; B, x) = θ(A; B, C) + θ(A; x, C) > θ(A; B, C), contradicting maximality of (B, C)!
      exfalso
      have hle := hBC_max (B, x) (by simp [pairs, hBA, hxA, hxB.symm, hs1])
      linarith
    · -- (-, +, -): θ(A; x, C) = θ(A; B, C) + θ(A; B, x) > θ(A; B, C), contradicting maximality of (B, C)!
      exfalso
      have hle := hBC_max (x, C) (by simp [pairs, hxA, hCA, hxC, hs2])
      linarith
    · -- (-, -, -): χ(A, B, x) = -1, χ(A, x, C) = -1, χ(A, C, B) = -1 ⇒ A is inside triangle B C x!
      exfalso
      apply (not_isHullVertex_iff hP A).mpr _ hA
      refine ⟨B, x, C, hBA, hxA, hCA, hxB.symm, hBC, hxC, ?_, ?_⟩
      · have h1 : chirotopeOf P B x A = -1 := by rw [chirotopeOf_cyc]; exact hs1
        have h2 : chirotopeOf P x C A = -1 := by rw [chirotopeOf_cyc]; exact hs2
        rw [h1, h2]
      · have h2 : chirotopeOf P x C A = -1 := by rw [chirotopeOf_cyc]; exact hs2
        have h3 : chirotopeOf P C B A = -1 := by rw [chirotopeOf_cyc, chirotopeOf_swap23, hχBC]
        rw [h2, h3]
  -- Deduce angle sum equality from (S_χ) and (1, 1, -1)
  have hsum_eq : ∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
      angle2 (P A) (P B) (P x) + angle2 (P A) (P x) (P C) = angle2 (P A) (P B) (P C) := by
    intro x hxA hxB hxC
    have hs := hsector x hxA hxB hxC
    have hS := hP.satisfiesS A B x C hBA.symm hxA.symm hCA.symm hxB.symm hBC hxC
    rw [slotVal_angleVec P hBA.symm hxA.symm hxB.symm,
        slotVal_angleVec P hxA.symm hCA.symm hxC,
        slotVal_angleVec P hCA.symm hBA.symm hBC.symm] at hS
    have hsym : angle2 (P A) (P C) (P B) = angle2 (P A) (P B) (P C) := by
      unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P C) (P B)]; congr 1; ring
    rw [hsym, chirotopeOf_swap23 P A B C, hχBC, hs.1, hs.2] at hS
    norm_num [sRhs] at hS
    linarith
  -- Also B and C are hull vertices (since every x ∉ {A, B} has χ(A, B, x) = 1, supporting line AB!)
  have hB_hull : IsHullVertex P B := by
    intro hmem
    rcases (not_isHullVertex_iff hP B).mp (by simp [IsHullVertex, hmem]) with
      ⟨a, b, d, haB, hbB, hdB, hab, had, hbd, h1, h2⟩
    -- Every other point x ∉ {A, B} lies strictly on the + side of line A → B
    have hall_pos : ∀ x : Fin N, x ≠ A → x ≠ B → 0 < orientDet (P A) (P B) (P x) := by
      intro x hxA hxB
      by_cases hxC : x = C
      · subst hxC; exact signR_eq_one_iff.mp hχBC
      · exact signR_eq_one_iff.mp (hsector x hxA hxB hxC).1
    -- Contradiction: affine function f(p) = orientDet (P A) (P B) p is ≥ 0 on all P j (j ≠ B)
    -- and strictly > 0 except at P A, whereas P B is a strictly positive convex combination of P a, P b, P d!
    have hpos_sum : 0 < orientDet (P A) (P B) (P a) ∨ 0 < orientDet (P A) (P B) (P b) ∨
        0 < orientDet (P A) (P B) (P d) := by
      by_cases haA : a = A
      · right; left; exact hall_pos b (haA ▸ hab.symm) hbB
      · left; exact hall_pos a haA haB
    have hnonneg : ∀ x : Fin N, 0 ≤ orientDet (P A) (P B) (P x) := by
      intro x
      by_cases hxA : x = A
      · subst hxA; rw [orientDet_self13]
      · by_cases hxB : x = B
        · subst hxB; rw [orientDet_self23]
        · exact le_of_lt (hall_pos x hxA hxB)
    -- Use Cramer weights from (a, b, d, B): orientDet(A, B, B) = 0 = w_a f(a) + w_b f(b) + w_d f(d) > 0!
    set D1 := orientDet (P b) (P d) (P B)
    set D2 := orientDet (P d) (P a) (P B)
    set D3 := orientDet (P a) (P b) (P B)
    set D := orientDet (P a) (P b) (P d)
    have hid : D1 * orientDet (P A) (P B) (P a) + D2 * orientDet (P A) (P B) (P b) +
        D3 * orientDet (P A) (P B) (P d) = 0 := by
      dsimp only [D1, D2, D3]; unfold orientDet; ring
    have hD3_ne : D3 ≠ 0 := hP.2 a b B hab haB hbB
    rcases signR_ne_zero hD3_ne with hs3 | hs3
    · have hp1 : 0 < D1 := signR_eq_one_iff.mp (h1.symm.trans hs3)
      have hp2 : 0 < D2 := signR_eq_one_iff.mp (h2.symm.trans (h1.symm.trans hs3))
      have hp3 : 0 < D3 := signR_eq_one_iff.mp hs3
      rcases hpos_sum with h | h | h <;> nlinarith [hnonneg a, hnonneg b, hnonneg d]
    · have hn1 : D1 < 0 := signR_eq_neg_one_iff.mp (h1.symm.trans hs3)
      have hn2 : D2 < 0 := signR_eq_neg_one_iff.mp (h2.symm.trans (h1.symm.trans hs3))
      have hn3 : D3 < 0 := signR_eq_neg_one_iff.mp hs3
      rcases hpos_sum with h | h | h <;> nlinarith [hnonneg a, hnonneg b, hnonneg d]
  have hC_hull : IsHullVertex P C := by
    intro hmem
    rcases (not_isHullVertex_iff hP C).mp (by simp [IsHullVertex, hmem]) with
      ⟨a, b, d, haC, hbC, hdC, hab, had, hbd, h1, h2⟩
    have hall_neg : ∀ x : Fin N, x ≠ A → x ≠ C → orientDet (P A) (P C) (P x) < 0 := by
      intro x hxA hxC
      rw [orientDet_swap23]
      by_cases hxB : x = B
      · subst hxB; linarith [signR_eq_one_iff.mp hχBC]
      · linarith [signR_eq_one_iff.mp (hsector x hxA hxB hxC).2]
    have hneg_or : orientDet (P A) (P C) (P a) < 0 ∨ orientDet (P A) (P C) (P b) < 0 ∨
        orientDet (P A) (P C) (P d) < 0 := by
      by_cases haA : a = A
      · right; left; exact hall_neg b (haA ▸ hab.symm) hbC
      · left; exact hall_neg a haA haC
    have hnonpos : ∀ x : Fin N, orientDet (P A) (P C) (P x) ≤ 0 := by
      intro x
      by_cases hxA : x = A
      · subst hxA; rw [orientDet_self13]
      · by_cases hxC : x = C
        · subst hxC; rw [orientDet_self23]
        · exact le_of_lt (hall_neg x hxA hxC)
    set D1 := orientDet (P b) (P d) (P C)
    set D2 := orientDet (P d) (P a) (P C)
    set D3 := orientDet (P a) (P b) (P C)
    have hid : D1 * orientDet (P A) (P C) (P a) + D2 * orientDet (P A) (P C) (P b) +
        D3 * orientDet (P A) (P C) (P d) = 0 := by
      dsimp only [D1, D2, D3]; unfold orientDet; ring
    have hD3_ne : D3 ≠ 0 := hP.2 a b C hab haC hbC
    rcases signR_ne_zero hD3_ne with hs3 | hs3
    · have hp1 : 0 < D1 := signR_eq_one_iff.mp (h1.symm.trans hs3)
      have hp2 : 0 < D2 := signR_eq_one_iff.mp (h2.symm.trans (h1.symm.trans hs3))
      have hp3 : 0 < D3 := signR_eq_one_iff.mp hs3
      rcases hneg_or with h | h | h <;> nlinarith [hnonpos a, hnonpos b, hnonpos d]
    · have hn1 : D1 < 0 := signR_eq_neg_one_iff.mp (h1.symm.trans hs3)
      have hn2 : D2 < 0 := signR_eq_neg_one_iff.mp (h2.symm.trans (h1.symm.trans hs3))
      have hn3 : D3 < 0 := signR_eq_neg_one_iff.mp hs3
      rcases hneg_or with h | h | h <;> nlinarith [hnonpos a, hnonpos b, hnonpos d]
  exact ⟨B, C, hBA.symm, hCA.symm, hBC, hB_hull, hC_hull, hsum_eq⟩

/-- Every configuration on `N ≥ 3` points has `hullSize P ≥ 3`. -/
theorem three_le_hullSize {N : ℕ} (hN : 3 ≤ N) {P : Fin N → Pt2} (hP : IsConfig P) :
    3 ≤ hullSize P := by
  -- Pick a point A minimizing x-coordinate (or lexicographically) → A is a hull vertex!
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (fun i : Fin N => (P i).1) hne with ⟨A0, _, hA0_min⟩
  -- Among minimizers of x-coordinate, minimize y-coordinate
  let Xmin := Finset.univ.filter (fun i : Fin N => (P i).1 = (P A0).1)
  have hXne : Xmin.Nonempty := ⟨A0, by simp [Xmin]⟩
  rcases Finset.exists_min_image Xmin (fun i : Fin N => (P i).2) hXne with ⟨A, hA_mem, hA_ymin⟩
  have hA_xmin : (P A).1 = (P A0).1 := (Finset.mem_filter.mp hA_mem).2
  have hA_hull : IsHullVertex P A := by
    intro hmem
    rcases (not_isHullVertex_iff hP A).mp (by simp [IsHullVertex, hmem]) with
      ⟨a, b, d, haA, hbA, hdA, hab, had, hbd, h1, h2⟩
    -- P A is a strict convex combination of P a, P b, P d, each with x ≥ (P A).1
    have hxa : (P A).1 ≤ (P a).1 := by rw [hA_xmin]; exact hA0_min a (Finset.mem_univ _)
    have hxb : (P A).1 ≤ (P b).1 := by rw [hA_xmin]; exact hA0_min b (Finset.mem_univ _)
    have hxd : (P A).1 ≤ (P d).1 := by rw [hA_xmin]; exact hA0_min d (Finset.mem_univ _)
    set D1 := orientDet (P b) (P d) (P A)
    set D2 := orientDet (P d) (P a) (P A)
    set D3 := orientDet (P a) (P b) (P A)
    set D := orientDet (P a) (P b) (P d)
    have hP4 : D = D1 + D2 + D3 := by
      have h := orientDet_P4 (P a) (P b) (P d) (P A)
      have hsw := orientDet_swap12 (P a) (P d) (P A)
      linarith
    have hx_comb : D1 * ((P a).1 - (P A).1) + D2 * ((P b).1 - (P A).1) + D3 * ((P d).1 - (P A).1) = 0 := by
      dsimp only [D1, D2, D3]; unfold orientDet; ring
    have hD3_ne : D3 ≠ 0 := hP.2 a b A hab haA hbA
    have heq_x : (P a).1 = (P A).1 ∧ (P b).1 = (P A).1 ∧ (P d).1 = (P A).1 := by
      rcases signR_ne_zero hD3_ne with hs3 | hs3
      · have hp1 : 0 < D1 := signR_eq_one_iff.mp (h1.symm.trans hs3)
        have hp2 : 0 < D2 := signR_eq_one_iff.mp (h2.symm.trans (h1.symm.trans hs3))
        have hp3 : 0 < D3 := signR_eq_one_iff.mp hs3
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have hn1 : D1 < 0 := signR_eq_neg_one_iff.mp (h1.symm.trans hs3)
        have hn2 : D2 < 0 := signR_eq_neg_one_iff.mp (h2.symm.trans (h1.symm.trans hs3))
        have hn3 : D3 < 0 := signR_eq_neg_one_iff.mp hs3
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    -- All three points a, b, d have the same x-coordinate ⇒ they are collinear!
    have hcol : orientDet (P a) (P b) (P d) = 0 := by
      unfold orientDet; rw [heq_x.1, heq_x.2.1, heq_x.2.2]; ring
    exact hP.2 a b d hab had hbd hcol
  rcases exists_hull_sector hN hP hA_hull with ⟨B, C, hAB, hAC, hBC, hB_hull, hC_hull, _⟩
  unfold hullSize
  have hsub : ({A, B, C} : Finset (Fin N)) ⊆
      @Finset.filter (Fin N) (fun i => IsHullVertex P i) (Classical.decPred _) Finset.univ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({A, B, C} : Finset (Fin N)).card = 3 := by simp [hAB, hAC, hBC]
  linarith [Finset.card_le_card hsub]

/-- **C10 (Theorem 11, hull size `≥ 4`, all `N ≥ 4`, unconditional).** -/
theorem theorem6_hull_ge_four {N : ℕ} (hN : 4 ≤ N)
    (E : Set (Fin N → Pt2)) (hE : IsEquivClass E) :
    ((∃ P ∈ E, 4 ≤ hullSize P) →
      IsSingleChirotope E ∧
      (∀ P ∈ E, ∀ Q ∈ E, hullSize P = hullSize Q) ∧
      ClassConj1 E ∧ ClassConj2 E ∧
      (∀ P ∈ E, ∀ θ : AngleVec N, InOpenCube θ →
        SatisfiesS (chirotopeOf P) θ → SatisfiesT θ → SatisfiesHubSine hN θ →
        ∃ Q ∈ E, chirotopeOf Q = chirotopeOf P ∧ angleVec Q = θ)) ∧
    (¬ ClassConj1 E → ∀ P ∈ E, hullSize P = 3) := by
  have hmain : (∃ P ∈ E, 4 ≤ hullSize P) →
      IsSingleChirotope E ∧
      (∀ P ∈ E, ∀ Q ∈ E, hullSize P = hullSize Q) ∧
      ClassConj1 E ∧ ClassConj2 E ∧
      (∀ P ∈ E, ∀ θ : AngleVec N, InOpenCube θ →
        SatisfiesS (chirotopeOf P) θ → SatisfiesT θ → SatisfiesHubSine hN θ →
        ∃ Q ∈ E, chirotopeOf Q = chirotopeOf P ∧ angleVec Q = θ) := by
    rintro ⟨P, hPE, hhullP⟩
    have hP : IsConfig P := by rcases hE with ⟨_, _, rfl⟩; exact hPE.1
    classical
    let H := @Finset.filter (Fin N) (fun i => IsHullVertex P i) (Classical.decPred _) Finset.univ
    have hHcard : 4 ≤ H.card := hhullP
    rcases Finset.card_pos.mp (by omega : 0 < H.card) with ⟨A, hAH⟩
    have hA : IsHullVertex P A := (@Finset.mem_filter (Fin N) (fun i => IsHullVertex P i)
      (Classical.decPred _) _ _).mp hAH |>.2
    rcases exists_hull_sector (by omega) hP hA with ⟨B, C, hAB, hAC, hBC, hB, hC, hsec⟩
    -- Pick a fourth hull vertex D ∈ H \ {A, B, C}
    have hcard_lt : ({A, B, C} : Finset (Fin N)).card < H.card := by
      have : ({A, B, C} : Finset (Fin N)).card = 3 := by simp [hAB, hAC, hBC]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨D, hDH, hDnot⟩
    have hD : IsHullVertex P D := (@Finset.mem_filter (Fin N) (fun i => IsHullVertex P i)
      (Classical.decPred _) _ _).mp hDH |>.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hDnot
    rcases hDnot with ⟨hDA, hDB, hDC⟩
    -- Define embedding emb : Fin 4 → Fin N sending ![A, B, C, D]
    let emb : Fin 4 → Fin N := ![A, B, C, D]
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [emb] at hxy ⊢
      · exact absurd hxy hAB
      · exact absurd hxy hAC
      · exact absurd hxy.symm hDA
      · exact absurd hxy.symm hAB
      · exact absurd hxy hBC
      · exact absurd hxy.symm hDB
      · exact absurd hxy.symm hAC
      · exact absurd hxy.symm hBC
      · exact absurd hxy.symm hDC
      · exact absurd hxy hDA
      · exact absurd hxy hDB
      · exact absurd hxy hDC
    have h4_hull : hullSize (P ∘ emb) = 4 := by
      have hall : ∀ i : Fin 4, IsHullVertex (P ∘ emb) i := by
        intro i hmem
        have hsub : (P ∘ emb) '' { j : Fin 4 | j ≠ i } ⊆ P '' { k : Fin N | k ≠ emb i } := by
          rintro p ⟨j, hji, rfl⟩
          exact ⟨emb j, fun h => hji (hemb_inj h), rfl⟩
        have hmem_big := convexHull_mono hsub hmem
        fin_cases i <;> exact ‹IsHullVertex P _› hmem_big
      unfold hullSize
      have hfeq : @Finset.filter (Fin 4) (fun i => IsHullVertex (P ∘ emb) i)
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext i; simp [hall i]
      rw [hfeq]; simp
    -- Every Q ∈ E has chirotopeOf Q = chirotopeOf P!
    have hsingle : IsSingleChirotope E := by
      have hall_eq : ∀ Q ∈ E, chirotopeOf Q = chirotopeOf P := by
        intro Q hQE
        rcases hE with ⟨R, hR, hEeq⟩
        rw [hEeq] at hPE hQE
        have hQ : IsConfig Q := hQE.1
        have hradPQ : SameRadialSystem P Q := sameRadialSystem_trans (sameRadialSystem_symm hPE.2) hQE.2
        have h4eq := convex_four_single_chirotope (isConfig_comp hP hemb_inj) (isConfig_comp hQ hemb_inj)
          h4_hull (sameRadialSystem_comp hradPQ hemb_inj)
        have hABC : chirotopeOf Q A B C = chirotopeOf P A B C := by
          have := congrFun (congrFun (congrFun h4eq 0) 1) 2
          simpa [chirotopeOf, emb] using this
        exact (lemmaX_extreme_vertex P Q hP hQ hradPQ A B C hAB hAC hBC).2 hsec hABC
      intro Q1 hQ1 Q2 hQ2
      rw [hall_eq Q1 hQ1, hall_eq Q2 hQ2]
    have hthm1 := theorem1_single_chirotope hN E hE hsingle (chirotopeOf P)
      (fun Q hQE => hsingle Q hQE P hPE)
    refine ⟨hsingle, fun Q1 hQ1 Q2 hQ2 => ?_, hthm1.1.2, hthm1.1.1, fun P' hP' θ hcube hS hT hHub => ?_⟩
    · rcases hE with ⟨_, _, hEeq⟩
      have hQ1' : Q1 ∈ equivClassOf _ := hEeq ▸ hQ1
      have hQ2' : Q2 ∈ equivClassOf _ := hEeq ▸ hQ2
      exact hullSize_eq_of_chirotope_eq hQ1'.1 hQ2'.1 (hsingle Q1 hQ1 Q2 hQ2)
    · have hχeq : chirotopeOf P' = chirotopeOf P := hsingle P' hP' P hPE
      rw [hχeq] at hS ⊢
      exact hthm1.2.2.1 θ hcube hS hT hHub
  refine ⟨hmain, fun hfail P hPE => ?_⟩
  have hP : IsConfig P := by rcases hE with ⟨_, _, rfl⟩; exact hPE.1
  have hge3 : 3 ≤ hullSize P := three_le_hullSize (by omega) hP
  have hlt4 : ¬ 4 ≤ hullSize P := fun h4 => hfail (hmain ⟨P, hPE, h4⟩).2.2.1
  omega

/-! ### 3. General Interior Insertion Mechanism (for Proposition 13) -/

/-- If `P₀` on `Fin k` (`k ≥ 4`) is a triangular single-chirotope configuration with hull
vertices `{A, B, C}`, and `P` on `Fin N` (`k ≤ N`) extends `P₀` by adding points strictly
inside the triangle `A B C` with no three collinear, then `P` is triangular and its
equivalency class is a single-chirotope class. -/
theorem insertion_preserves_single_chirotope {k N : ℕ} (hk : 4 ≤ k) (hkN : k ≤ N)
    {P₀ : Fin k → Pt2} (hP₀ : IsConfig P₀)
    {A B C : Fin k} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hP₀_hull : ∀ i : Fin k, IsHullVertex P₀ i ↔ (i = A ∨ i = B ∨ i = C))
    (hP₀_single : IsSingleChirotope (equivClassOf P₀))
    {P : Fin N → Pt2} (hP : IsConfig P)
    (hext : ∀ i : Fin k, P ⟨i.val, by omega⟩ = P₀ i)
    (hins : ∀ j : Fin N, k ≤ j.val →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
        P j = (a * (P₀ A).1 + b * (P₀ B).1 + c * (P₀ C).1,
               a * (P₀ A).2 + b * (P₀ B).2 + c * (P₀ C).2)) :
    hullSize P = 3 ∧
    IsSingleChirotope (equivClassOf P) ∧
    ClassConj1 (equivClassOf P) ∧
    ClassConj2 (equivClassOf P) := by
  let emb : Fin k → Fin N := fun i => ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb, Fin.ext_iff] using h)
  have hcomp : P ∘ emb = P₀ := funext hext
  let AN : Fin N := emb A; let BN : Fin N := emb B; let CN : Fin N := emb C
  have hABN : AN ≠ BN := fun h => hAB (hemb_inj h)
  have hACN : AN ≠ CN := fun h => hAC (hemb_inj h)
  have hBCN : BN ≠ CN := fun h => hBC (hemb_inj h)
  -- Every point j ∉ {AN, BN, CN} lies strictly inside triangle (P AN, P BN, P CN)
  have hall_inside : ∀ j : Fin N, j ≠ AN → j ≠ BN → j ≠ CN →
      chirotopeOf P AN BN j = chirotopeOf P AN BN CN ∧
      chirotopeOf P BN CN j = chirotopeOf P AN BN CN ∧
      chirotopeOf P CN AN j = chirotopeOf P AN BN CN := by
    intro j hjA hjB hjC
    by_cases hjk : j.val < k
    · let j0 : Fin k := ⟨j.val, hjk⟩
      have hj_eq : j = emb j0 := Fin.ext rfl
      have hnot_hull : ¬ IsHullVertex P₀ j0 := by
        rw [hP₀_hull]; push_neg
        exact ⟨fun h => hjA (hj_eq.trans (congrArg emb h)),
               fun h => hjB (hj_eq.trans (congrArg emb h)),
               fun h => hjC (hj_eq.trans (congrArg emb h))⟩
      -- Since j0 is not a hull vertex of P₀, it lies in convexHull (P₀ '' {A, B, C})!
      -- Equivalently, by exists_hull_sector at A on P₀, B and C are the unique other two hull vertices!
      -- Direct: convexHull of P₀ equals convexHull of {P₀ A, P₀ B, P₀ C} (since all other points are in hull of others)
      -- Even simpler: check directly using not_isHullVertex_iff on P₀!
      -- Wait: if j0 lies inside some triangle (a, b, d), what if {a, b, d} ≠ {A, B, C}?
      -- Use exists_hull_sector at A, B, C on P₀:
      have hA_h : IsHullVertex P₀ A := (hP₀_hull A).mpr (Or.inl rfl)
      have hB_h : IsHullVertex P₀ B := (hP₀_hull B).mpr (Or.inr (Or.inl rfl))
      have hC_h : IsHullVertex P₀ C := (hP₀_hull C).mpr (Or.inr (Or.inr rfl))
      rcases exists_hull_sector (by omega) hP₀ hA_h with ⟨B1, C1, hAB1, hAC1, hB1C1, hB1h, hC1h, hsecA⟩
      have hB1_in : B1 = B ∨ B1 = C := by
        have := (hP₀_hull B1).mp hB1h; rcases this with h | h | h; exact absurd h.symm hAB1; left; exact h; right; exact h
      have hC1_in : C1 = B ∨ C1 = C := by
        have := (hP₀_hull C1).mp hC1h; rcases this with h | h | h; exact absurd h.symm hAC1; left; exact h; right; exact h
      have hsecA_BC : angle2 (P₀ A) (P₀ B) (P₀ j0) + angle2 (P₀ A) (P₀ j0) (P₀ C) = angle2 (P₀ A) (P₀ B) (P₀ C) := by
        have h1 := hsecA j0 (fun h => hjA (hj_eq.trans (congrArg emb h)))
          (by intro h; rcases hB1_in with hB1 | hB1 <;> rw [hB1] at h; exact hjB (hj_eq.trans (congrArg emb h)); exact hjC (hj_eq.trans (congrArg emb h)))
          (by intro h; rcases hC1_in with hC1 | hC1 <;> rw [hC1] at h; exact hjB (hj_eq.trans (congrArg emb h)); exact hjC (hj_eq.trans (congrArg emb h)))
        rcases hB1_in with hB1 | hB1 <;> rcases hC1_in with hC1 | hC1 <;> rw [hB1, hC1] at h1 hB1C1
        · exact absurd rfl hB1C1
        · exact h1
        · have hsym : ∀ p q r : Pt2, angle2 p q r = angle2 p r q := fun p q r => by
            unfold angle2 lawOfCosinesAngle; rw [dist2_symm q r]; congr 1; ring
          rw [hsym (P₀ A) (P₀ C) (P₀ j0), hsym (P₀ A) (P₀ j0) (P₀ B), hsym (P₀ A) (P₀ C) (P₀ B)] at h1
          linarith
        · exact absurd rfl hB1C1
      rcases exists_hull_sector (by omega) hP₀ hB_h with ⟨A2, C2, hBA2, hBC2, hA2C2, hA2h, hC2h, hsecB⟩
      have hA2_in : A2 = A ∨ A2 = C := by
        have := (hP₀_hull A2).mp hA2h; rcases this with h | h | h; left; exact h; exact absurd h.symm hBA2; right; exact h
      have hC2_in : C2 = A ∨ C2 = C := by
        have := (hP₀_hull C2).mp hC2h; rcases this with h | h | h; left; exact h; exact absurd h.symm hBC2; right; exact h
      have hsecB_AC : angle2 (P₀ B) (P₀ A) (P₀ j0) + angle2 (P₀ B) (P₀ j0) (P₀ C) = angle2 (P₀ B) (P₀ A) (P₀ C) := by
        have h1 := hsecB j0 (fun h => hjB (hj_eq.trans (congrArg emb h)))
          (by intro h; rcases hA2_in with hA2 | hA2 <;> rw [hA2] at h; exact hjA (hj_eq.trans (congrArg emb h)); exact hjC (hj_eq.trans (congrArg emb h)))
          (by intro h; rcases hC2_in with hC2 | hC2 <;> rw [hC2] at h; exact hjA (hj_eq.trans (congrArg emb h)); exact hjC (hj_eq.trans (congrArg emb h)))
        rcases hA2_in with hA2 | hA2 <;> rcases hC2_in with hC2 | hC2 <;> rw [hA2, hC2] at h1 hA2C2
        · exact absurd rfl hA2C2
        · exact h1
        · have hsym : ∀ p q r : Pt2, angle2 p q r = angle2 p r q := fun p q r => by
            unfold angle2 lawOfCosinesAngle; rw [dist2_symm q r]; congr 1; ring
          rw [hsym (P₀ B) (P₀ C) (P₀ j0), hsym (P₀ B) (P₀ j0) (P₀ A), hsym (P₀ B) (P₀ C) (P₀ A)] at h1
          linarith
        · exact absurd rfl hA2C2
      have hsA := open_sector_signs hP₀ hAB hAC hBC
        (fun h => hjA (hj_eq.trans (congrArg emb h)))
        (fun h => hjB (hj_eq.trans (congrArg emb h)))
        (fun h => hjC (hj_eq.trans (congrArg emb h))) hsecA_BC
      have hsB := open_sector_signs hP₀ hAB.symm hBC hAC
        (fun h => hjB (hj_eq.trans (congrArg emb h)))
        (fun h => hjA (hj_eq.trans (congrArg emb h)))
        (fun h => hjC (hj_eq.trans (congrArg emb h))) hsecB_AC
      have hP_emb : ∀ x : Fin k, P (emb x) = P₀ x := hext
      have h1 : chirotopeOf P AN BN j = chirotopeOf P AN BN CN := by
        rw [hj_eq]; unfold chirotopeOf; dsimp only [AN, BN, CN]; rw [hP_emb, hP_emb, hP_emb, hP_emb]
        exact hsA.1
      have h2 : chirotopeOf P BN CN j = chirotopeOf P AN BN CN := by
        rw [hj_eq]; unfold chirotopeOf; dsimp only [AN, BN, CN]; rw [hP_emb, hP_emb, hP_emb, hP_emb]
        have : chirotopeOf P₀ B C j0 = chirotopeOf P₀ A B C := by
          rw [chirotopeOf_swap23 P₀ B j0 C, hsB.2, chirotopeOf_swap12 P₀ A B C]; ring
        exact this
      have h3 : chirotopeOf P CN AN j = chirotopeOf P AN BN CN := by
        rw [hj_eq]; unfold chirotopeOf; dsimp only [AN, BN, CN]; rw [hP_emb, hP_emb, hP_emb, hP_emb]
        have : chirotopeOf P₀ C A j0 = chirotopeOf P₀ A B C := by
          rw [chirotopeOf_cyc P₀ j0 C A, chirotopeOf_cyc P₀ A j0 C]; exact hsA.2
        exact this
      exact ⟨h1, h2, h3⟩
    · -- j.val ≥ k: explicit positive convex combination of P₀ A, P₀ B, P₀ C!
      have hge : k ≤ j.val := not_lt.mp hjk
      rcases hins j hge with ⟨a, b, c, ha, hb, hc, hsum1, hPj⟩
      have hP_emb : ∀ x : Fin k, P (emb x) = P₀ x := hext
      have hdet1 : orientDet (P AN) (P BN) (P j) = c * orientDet (P AN) (P BN) (P CN) := by
        dsimp only [AN, BN, CN]; rw [hP_emb, hP_emb, hP_emb, hPj]; unfold orientDet
        have : a = 1 - b - c := by linarith
        rw [this]; ring
      have hdet2 : orientDet (P BN) (P CN) (P j) = a * orientDet (P AN) (P BN) (P CN) := by
        dsimp only [AN, BN, CN]; rw [hP_emb, hP_emb, hP_emb, hPj]; unfold orientDet
        have : a = 1 - b - c := by linarith
        rw [this]; ring
      have hdet3 : orientDet (P CN) (P AN) (P j) = b * orientDet (P AN) (P BN) (P CN) := by
        dsimp only [AN, BN, CN]; rw [hP_emb, hP_emb, hP_emb, hPj]; unfold orientDet
        have : a = 1 - b - c := by linarith
        rw [this]; ring
      refine ⟨by unfold chirotopeOf; rw [hdet1, signR_mul_pos_const hc],
              by unfold chirotopeOf; rw [hdet2, signR_mul_pos_const ha],
              by unfold chirotopeOf; rw [hdet3, signR_mul_pos_const hb]⟩
  -- Hence hullSize P = 3 (every j ∉ {AN, BN, CN} is interior; {AN, BN, CN} are hull vertices since hullSize ≥ 3!)
  have hnot_hull_out : ∀ j : Fin N, j ≠ AN → j ≠ BN → j ≠ CN → ¬ IsHullVertex P j := by
    intro j hjA hjB hjC
    have hi := hall_inside j hjA hjB hjC
    exact (not_isHullVertex_iff hP j).mpr ⟨AN, BN, CN, hjA.symm, hjB.symm, hjC.symm,
      hABN, hACN, hBCN, hi.1.trans hi.2.1.symm, hi.2.1.trans hi.2.2.symm⟩
  have hhull_eq : hullSize P = 3 := by
    have hge3 := three_le_hullSize (by omega) hP
    have hsub : @Finset.filter (Fin N) (fun i => IsHullVertex P i) (Classical.decPred _) Finset.univ ⊆
        {AN, BN, CN} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push_neg at hnot
      exact hnot_hull_out j hnot.1 hnot.2.1 hnot.2.2 hj
    have hle3 : hullSize P ≤ 3 := by
      calc hullSize P ≤ ({AN, BN, CN} : Finset (Fin N)).card := Finset.card_le_card hsub
        _ = 3 := by simp [hABN, hACN, hBCN]
    omega
  -- Every j ∉ {AN, BN, CN} lies in the open angular sector at P AN between P BN and P CN!
  have hsec_P : ∀ x : Fin N, x ≠ AN → x ≠ BN → x ≠ CN →
      angle2 (P AN) (P BN) (P x) + angle2 (P AN) (P x) (P CN) = angle2 (P AN) (P BN) (P CN) := by
    intro x hxA hxB hxC
    have hi := hall_inside x hxA hxB hxC
    have hS := hP.satisfiesS AN BN x CN hABN hxA.symm hACN hxB.symm hBCN hxC
    rw [slotVal_angleVec P hABN hxA.symm hxB.symm,
        slotVal_angleVec P hxA.symm hACN hxC,
        slotVal_angleVec P hACN hABN hBCN.symm] at hS
    have hsym : angle2 (P AN) (P CN) (P BN) = angle2 (P AN) (P BN) (P CN) := by
      unfold angle2 lawOfCosinesAngle; rw [dist2_symm (P CN) (P BN)]; congr 1; ring
    have h3 : chirotopeOf P AN x CN = chirotopeOf P AN BN CN := by
      rw [← hi.2.2, chirotopeOf_cyc P x CN AN, chirotopeOf_cyc P AN x CN]
    rw [hsym, chirotopeOf_swap23 P AN BN CN, hi.1, h3] at hS
    rcases (chirotopeOf_isAltSign hP).1 AN BN CN hABN hACN hBCN with hs | hs <;>
      rw [hs] at hS <;>
      simp only [sRhs, Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_neg,
        show ¬((1 : ℤ) = -1) by omega, show ¬((-1 : ℤ) = 1) by omega,
        and_false, false_and, ↓reduceIte] at hS <;> linarith
  -- Single-chirotope via Restriction to P₀ + Lemma 10!
  have hsingle : IsSingleChirotope (equivClassOf P) := by
    have hall_eq : ∀ Q ∈ equivClassOf P, chirotopeOf Q = chirotopeOf P := by
      intro Q ⟨hQ, hradPQ⟩
      have hQ0_mem : Q ∘ emb ∈ equivClassOf P₀ := by
        refine ⟨isConfig_comp hQ hemb_inj, ?_⟩
        rw [← hcomp]
        exact sameRadialSystem_comp hradPQ hemb_inj
      have hQ0_eq : chirotopeOf (Q ∘ emb) = chirotopeOf P₀ :=
        hP₀_single (Q ∘ emb) hQ0_mem P₀ (mem_equivClassOf_self hP₀)
      have hABC_eq : chirotopeOf Q AN BN CN = chirotopeOf P AN BN CN := by
        have := congrFun (congrFun (congrFun hQ0_eq A) B) C
        unfold chirotopeOf at this ⊢; dsimp only [AN, BN, CN, Function.comp_apply] at this ⊢
        rw [hext A, hext B, hext C]; exact this
      exact (lemmaX_extreme_vertex P Q hP hQ hradPQ AN BN CN hABN hACN hBCN).2 hsec_P hABC_eq
    intro Q1 hQ1 Q2 hQ2; rw [hall_eq Q1 hQ1, hall_eq Q2 hQ2]
  have hthm1 := theorem1_single_chirotope (by omega) (equivClassOf P) ⟨P, hP, rfl⟩ hsingle
    (chirotopeOf P) (fun Q hQ => hsingle Q hQ P (mem_equivClassOf_self hP))
  exact ⟨hhull_eq, hsingle, hthm1.1.2, hthm1.1.1⟩

end PlanarAngleClass
