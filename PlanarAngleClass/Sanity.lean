/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass

/-!
# Definition Sanity Tests and Hypothesis-Satisfiability Witnesses

Verifies:
1. Canonical `∃ binders, True` **hypothesis-satisfiability witnesses** matching the exact
   outer binder telescopes of all 9 quantified compared theorems (`C1`, `C3`, `C4`, `C5`, `C6`,
   `C9`, `C10`, `C13`, `C17`), paired with separate **inner premise-set witnesses** for selected
   quantified theorems (`C3`, `C4`, `C5`, `C9`, `C10`, `C17`) whose conclusions carry further
   universally quantified hypotheses. The remaining 9 theorems (`C2`, `C7`, `C8`, `C11`, `C12`, `C14`, `C15`,
   `C16`, `C18`) are unquantified top-level propositions.
2. Dedicated standalone **affirmative** and **negative** (`¬`, `≠`) ground tests covering
   every testable project-local definition in `Challenge.lean` / `PlanarAngleClass.Defs`.
3. The direction of the relabelling of the length array in part (d) of `C16`, on the `6`-cycle `i ↦ i + 1`.
-/

@[expose] public section

namespace PlanarAngleClassSanity

open PlanarAngleClass

/-! ### 1. Canonical Outer-Binder Hypothesis-Satisfiability Witnesses (9 Quantified Theorems) -/

/-- **Hypothesis-satisfiability witness for C1 (`main_classification_4_to_6`):** `N = 4`, `E = equivClassOf P4_plus`. -/
theorem main_classification_4_to_6_hyp_sat :
    ∃ (N : ℕ) (_ : 4 ≤ N ∧ N ≤ 6) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E), True :=
  ⟨4, ⟨le_refl 4, by decide⟩, equivClassOf P4_plus,
    ⟨P4_plus, theorem4_classification_N4.2.2.1, rfl⟩, trivial⟩

/-- **Hypothesis-satisfiability witness for C3 (`theorem1_single_chirotope`):** `N = 6`, `E = equivClassOf P6_witness`. -/
theorem theorem1_single_chirotope_hyp_sat :
    ∃ (N : ℕ) (_ : 4 ≤ N) (E : Set (Fin N → Pt2))
      (_ : IsEquivClass E) (_ : IsSingleChirotope E)
      (χ : Fin N → Fin N → Fin N → ℤ) (_ : ∀ P ∈ E, chirotopeOf P = χ), True :=
  ⟨6, by decide, equivClassOf P6_witness,
    ⟨P6_witness, prop7_N6_triangular_single.1, rfl⟩,
    prop7_N6_triangular_single.2.2.2.1,
    chirotopeOf P6_witness,
    fun Q hQ => prop7_N6_triangular_single.2.2.2.1 Q hQ P6_witness
      (mem_equivClassOf_self prop7_N6_triangular_single.1),
    trivial⟩

/-- **Inner premise-set witness for C3 (`theorem1_single_chirotope`):** inhabits
`θ ∈ Λ(E)` together with the reconstruction hypotheses `InOpenCube θ`, `SatisfiesS χ θ`, `SatisfiesT θ`
and `SatisfiesHubSine`. -/
theorem theorem1_single_chirotope_inner_premise_set :
    ∃ (N : ℕ) (hN : 4 ≤ N) (E : Set (Fin N → Pt2))
      (_ : IsEquivClass E) (_ : IsSingleChirotope E)
      (χ : Fin N → Fin N → Fin N → ℤ) (_ : ∀ P ∈ E, chirotopeOf P = χ)
      (θ : AngleVec N)
      (_ : θ ∈ (classAffineHull E : Set (AngleVec N)) ∧
        InOpenCube θ ∧ SatisfiesS χ θ ∧ SatisfiesT θ ∧ SatisfiesHubSine hN θ), True := by
  have hp7 := prop7_N6_triangular_single
  refine ⟨6, by decide, equivClassOf P6_witness, ⟨P6_witness, hp7.1, rfl⟩,
    hp7.2.2.2.1, chirotopeOf P6_witness,
    fun Q hQ => hp7.2.2.2.1 Q hQ P6_witness (mem_equivClassOf_self hp7.1),
    angleVec P6_witness,
    ⟨subset_affineSpan ℝ _ ⟨P6_witness, mem_equivClassOf_self hp7.1, rfl⟩,
     hp7.1.inOpenCube, hp7.1.satisfiesS, hp7.1.satisfiesT, ?_⟩, trivial⟩
  intro j k hj hjk
  exact hp7.1.mem_SineSet.2 ⟨0, by decide⟩ ⟨1, by decide⟩ j k
    (by decide) (by intro h; simp [Fin.ext_iff] at h; omega)
    (by intro h; simp [Fin.ext_iff] at h; omega)
    (by intro h; simp [Fin.ext_iff] at h; omega)
    (by intro h; simp [Fin.ext_iff] at h; omega) (ne_of_lt hjk)

/-- **Hypothesis-satisfiability witness for C4 (`theorem1_prime_fixed_sign`):** `N = 4`, `χ = chirotopeOf P4_plus`. -/
theorem theorem1_prime_fixed_sign_hyp_sat :
    ∃ (N : ℕ) (_ : 4 ≤ N) (χ : Fin N → Fin N → Fin N → ℤ) (_ : IsAltSign χ), True :=
  ⟨4, le_refl 4, chirotopeOf P4_plus,
    chirotopeOf_isAltSign theorem4_classification_N4.2.2.1, trivial⟩

/-- **Inner premise-set witness for C4 (`theorem1_prime_fixed_sign`):** inhabits the inner
reconstruction antecedents `InOpenCube θ`, `SatisfiesS χ θ`, `SatisfiesT θ`, `SatisfiesHubSine`. -/
theorem theorem1_prime_fixed_sign_inner_premise_set :
    ∃ (N : ℕ) (hN : 4 ≤ N) (χ : Fin N → Fin N → Fin N → ℤ) (_ : IsAltSign χ)
      (θ : AngleVec N)
      (_ : InOpenCube θ ∧ SatisfiesS χ θ ∧ SatisfiesT θ ∧ SatisfiesHubSine hN θ), True := by
  have hP4 := theorem4_classification_N4.2.2.1
  refine ⟨4, le_refl 4, chirotopeOf P4_plus, chirotopeOf_isAltSign hP4,
    angleVec P4_plus, ⟨hP4.inOpenCube, hP4.satisfiesS, hP4.satisfiesT, ?_⟩, trivial⟩
  intro j k hj hjk
  exact hP4.mem_SineSet.2 ⟨0, by decide⟩ ⟨1, by decide⟩ j k
    (by decide) (by intro h; simp [Fin.ext_iff] at h; omega)
    (by intro h; simp [Fin.ext_iff] at h; omega)
    (by intro h; simp [Fin.ext_iff] at h; omega)
    (by intro h; simp [Fin.ext_iff] at h; omega) (ne_of_lt hjk)

/-- **Hypothesis-satisfiability witness for C5 (`prop2_edge_rotations`):** `N = 4`, `E = equivClassOf P4_plus`, `P = P4_plus ∈ E`. -/
theorem prop2_edge_rotations_hyp_sat :
    ∃ (N : ℕ) (_ : 4 ≤ N) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E)
      (P : Fin N → Pt2) (_ : P ∈ E), True :=
  ⟨4, le_refl 4, equivClassOf P4_plus,
    ⟨P4_plus, theorem4_classification_N4.2.2.1, rfl⟩,
    P4_plus, mem_equivClassOf_self theorem4_classification_N4.2.2.1, trivial⟩

/-- **Inner premise-set witness for C5 (`prop2_edge_rotations`):** inhabits `(j, k) = (2, 3)` and positive `t` inside the margin. -/
theorem prop2_edge_rotations_inner_premise_set :
    ∃ (N : ℕ) (_ : 4 ≤ N) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E)
      (P : Fin N → Pt2) (_ : P ∈ E)
      (j k : Fin N) (_ : 2 ≤ j.val) (_ : j < k) (t : ℝ)
      (_ : 0 < |t| ∧
        ∀ s : Slot N, edgeRotVec (chirotopeOf P) j k s ≠ 0 →
          |t| < min (angleVec P s) (Real.pi - angleVec P s)), True := by
  have hP4 := theorem4_classification_N4.2.2.1
  have hne : (Finset.univ : Finset (Slot 4)).Nonempty :=
    ⟨⟨0, 1, 2, by decide, by decide, by decide⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne (fun s => min (angleVec P4_plus s) (Real.pi - angleVec P4_plus s))
  have hm : 0 < m := by
    rw [Finset.lt_inf'_iff]; intro s _
    have h := hP4.inOpenCube s
    exact lt_min h.1 (by linarith [h.2])
  refine ⟨4, le_refl 4, equivClassOf P4_plus, ⟨P4_plus, hP4, rfl⟩,
    P4_plus, mem_equivClassOf_self hP4,
    ⟨2, by decide⟩, ⟨3, by decide⟩, le_refl 2, by decide, m / 2,
    ⟨by rw [abs_of_pos (by linarith)]; linarith, fun s _ => ?_⟩, trivial⟩
  rw [abs_of_pos (by linarith)]
  have hle : m ≤ min (angleVec P4_plus s) (Real.pi - angleVec P4_plus s) :=
    Finset.inf'_le (fun s => min (angleVec P4_plus s) (Real.pi - angleVec P4_plus s)) (Finset.mem_univ s)
  linarith

/-- **Hypothesis-satisfiability witness for C6 (`prop3_spatial_witness`):** `N = 4`, `E = equivClassOf P4_plus`, `X = regTet`. -/
theorem prop3_spatial_witness_hyp_sat :
    ∃ (N : ℕ) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E)
      (X : Fin N → Pt3) (_ : IsSpatialWitness X)
      (_ : angleVec3 X ∈ (classAffineHull E : Set (AngleVec N))), True := by
  rcases theorem4_classification_N4 with ⟨_, _, hP4, _, _, _, _, _, _, htet, _, htri⟩
  have hmem := ((htri (equivClassOf P4_plus) (Set.mem_insert _ _)).2.2.2.2.2.1 regTet htet).1.1
  exact ⟨4, equivClassOf P4_plus, ⟨P4_plus, hP4, rfl⟩, regTet, htet, hmem, trivial⟩

/-- **Hypothesis-satisfiability witness for C9 (`lemmaX_extreme_vertex`):** `N = 4`, `P = Q = P4_plus`, `(A, B, C) = (0, 1, 2)`. -/
theorem lemmaX_extreme_vertex_hyp_sat :
    ∃ (N : ℕ) (P Q : Fin N → Pt2) (_ : IsConfig P) (_ : IsConfig Q)
      (_ : SameRadialSystem P Q) (A B C : Fin N) (_ : A ≠ B) (_ : A ≠ C) (_ : B ≠ C), True :=
  ⟨4, P4_plus, P4_plus, theorem4_classification_N4.2.2.1, theorem4_classification_N4.2.2.1,
    sameRadialSystem_refl P4_plus, 0, 1, 2, by decide, by decide, by decide, trivial⟩

/-- **Inner premise-set witness for C9 (`lemmaX_extreme_vertex`):** inhabits the open-sector antecedent at a hull vertex of `P4_plus`. -/
theorem lemmaX_extreme_vertex_inner_premise_set :
    ∃ (N : ℕ) (P Q : Fin N → Pt2) (_ : IsConfig P) (_ : IsConfig Q)
      (_ : SameRadialSystem P Q) (A B C : Fin N) (_ : A ≠ B) (_ : A ≠ C) (_ : B ≠ C)
      (_ : (∀ x : Fin N, x ≠ A → x ≠ B → x ≠ C →
        angle2 (P A) (P B) (P x) + angle2 (P A) (P x) (P C) = angle2 (P A) (P B) (P C)) ∧
        chirotopeOf Q A B C = chirotopeOf P A B C), True := by
  have hP4 := theorem4_classification_N4.2.2.1
  have hge3 := three_le_hullSize (by decide : 3 ≤ 4) hP4
  classical
  have hpos : 0 < (@Finset.filter (Fin 4) (fun i => IsHullVertex P4_plus i)
      (Classical.decPred _) Finset.univ).card := by
    unfold hullSize at hge3; omega
  rcases Finset.card_pos.mp hpos with ⟨A, hA⟩
  have hAh : IsHullVertex P4_plus A :=
    (@Finset.mem_filter (Fin 4) (fun i => IsHullVertex P4_plus i)
      (Classical.decPred _) _ _).mp hA |>.2
  rcases exists_hull_sector (by decide : 3 ≤ 4) hP4 hAh with
    ⟨B, C, hAB, hAC, hBC, _, _, hsec⟩
  exact ⟨4, P4_plus, P4_plus, hP4, hP4, sameRadialSystem_refl P4_plus,
    A, B, C, hAB, hAC, hBC, ⟨hsec, rfl⟩, trivial⟩

/-- **Hypothesis-satisfiability witness for C10 (`theorem6_hull_ge_four`):** `N = 4`, `E = equivClassOf P4_plus`. -/
theorem theorem6_hull_ge_four_hyp_sat :
    ∃ (N : ℕ) (_ : 4 ≤ N) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E), True :=
  ⟨4, le_refl 4, equivClassOf P4_plus,
    ⟨P4_plus, theorem4_classification_N4.2.2.1, rfl⟩, trivial⟩

/-- **Inner premise-set witness for C10 (`theorem6_hull_ge_four`):** inhabits a convex `N = 4` class with `4 ≤ hullSize P`. -/
theorem theorem6_hull_ge_four_inner_premise_set :
    ∃ (N : ℕ) (_ : 4 ≤ N) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E)
      (P : Fin N → Pt2) (_ : P ∈ E ∧ 4 ≤ hullSize P), True := by
  rcases theorem4_classification_N4 with ⟨_, _, _, _, _, _, hconv, hcard6, _, _, _, _⟩
  have hcard : 0 < (EquivClasses 4 \ {equivClassOf P4_plus, reflectClass (equivClassOf P4_plus)}).ncard := by
    rw [hcard6]; decide
  rcases Set.nonempty_of_ncard_ne_zero (ne_of_gt hcard) with ⟨E, hE⟩
  have hEcl : E ∈ EquivClasses 4 := hE.1
  have hne : E ≠ equivClassOf P4_plus ∧ E ≠ reflectClass (equivClassOf P4_plus) := by
    simpa [Set.mem_sdiff] using hE.2
  have hhull := (hconv E hEcl).mp hne |>.2
  rcases hEcl with ⟨P, hP, hEeq⟩
  have hPE : P ∈ E := by rw [hEeq]; exact mem_equivClassOf_self hP
  exact ⟨4, le_refl 4, E, ⟨P, hP, hEeq⟩, P, ⟨hPE, le_of_eq (hhull P hPE).symm⟩, trivial⟩

/-- **Hypothesis-satisfiability witness for C13 (`theorem9_one_edge_flip`):** `N = 4`, parabola-chain flip `{0, 3}`. -/
theorem theorem9_one_edge_flip_hyp_sat :
    ∃ (N : ℕ) (_ : 4 ≤ N) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E)
      (P P' : Fin N → Pt2) (_ : P ∈ E) (_ : P' ∈ E) (u v : Fin N)
      (_ : DiffersByEdgeFlip (chirotopeOf P) (chirotopeOf P') u v), True := by
  have hp := prop10_parabola_chains.1 3 (le_refl 3)
  let E := equivClassOf (parabolaChain 3 ⟨0, by decide⟩)
  exact ⟨4, le_refl 4, E, ⟨parabolaChain 3 ⟨0, by decide⟩, (hp.1 ⟨0, by decide⟩).1, rfl⟩,
    parabolaChain 3 ⟨0, by decide⟩, parabolaChain 3 ⟨1, by decide⟩,
    (hp.1 ⟨0, by decide⟩).2.2.2, (hp.1 ⟨1, by decide⟩).2.2.2,
    ⟨0, by decide⟩, Fin.last 3, hp.2.2.1 0 (by decide), trivial⟩

/-- **Outer binder-inhabitation check for C17 (`theorem14_length_form`):** `N = 3` satisfies `3 ≤ N`. -/
theorem theorem14_length_form_hyp_sat :
    ∃ (N : ℕ) (_ : 3 ≤ N), True :=
  ⟨3, le_refl 3, trivial⟩

/-- **Inner premise-set witness for C17 (`theorem14_length_form`):** `N = 6`, `E = equivClassOf P6_witness`,
length array `d`, and constant-chirotope block witnessing the inner antecedents of Parts (a)–(d). -/
theorem theorem14_length_form_inner_premise_set :
    ∃ (N : ℕ) (_ : 3 ≤ N) (E : Set (Fin N → Pt2)) (_ : IsEquivClass E)
      (d : Fin N → Fin N → ℝ) (_ : IsLengthArray d)
      (_ : angleVecOfLengths d ∈ (classAffineHull E : Set (AngleVec N)))
      (k : ℕ) (_ : 4 ≤ k) (emb : Fin k → Fin N) (_ : Function.Injective emb)
      (χ_S : Fin k → Fin k → Fin k → ℤ)
      (_ : ∀ P ∈ E, ∀ a b c : Fin k, chirotopeOf P (emb a) (emb b) (emb c) = χ_S a b c), True := by
  have hp7 := prop7_N6_triangular_single
  let d : Fin 6 → Fin 6 → ℝ := fun x y => dist2 (P6_witness x) (P6_witness y)
  have hmem : angleVecOfLengths d ∈ (classAffineHull (equivClassOf P6_witness) : Set (AngleVec 6)) := by
    rw [← angleVec_eq_angleVecOfLengths]
    exact subset_affineSpan ℝ _ ⟨P6_witness, mem_equivClassOf_self hp7.1, rfl⟩
  exact ⟨6, by decide, equivClassOf P6_witness, ⟨P6_witness, hp7.1, rfl⟩,
    d, hp7.1.dist2_isLengthArray, hmem,
    6, by decide, id, Function.injective_id, chirotopeOf P6_witness,
    fun P hP a b c => congrFun (congrFun (congrFun (hp7.2.2.2.1 P hP P6_witness (mem_equivClassOf_self hp7.1)) a) b) c,
    trivial⟩

/-! ### 2. Standalone Affirmative Definition Sanity Tests -/

/-- Affirmative `dist2`, `dist3`, `distEuclid`, `orientDet`, `signR`, `lawOfCosinesAngle`, `angle2`, `angle3`, `rayAngle`, `CycOrder`. -/
theorem sanity_geom_primitives_pos :
    dist2 (0, 0) (3, 4) = 5 ∧
    dist3 (0, 0, 0) (0, 3, 4) = 5 ∧
    distEuclid (d := 2) (fun _ => 0) (![3, 4]) = 5 ∧
    orientDet (0, 0) (1, 0) (0, 1) = 1 ∧
    signR (1 : ℝ) = 1 ∧
    lawOfCosinesAngle 1 1 (Real.sqrt 2) = Real.pi / 2 ∧
    angle2 (0, 0) (1, 0) (0, 1) = Real.pi / 2 ∧
    angle3 (0, 0, 0) (1, 0, 0) (0, 1, 0) = Real.pi / 2 ∧
    rayAngle (0, 0) (1, 0) = 0 ∧
    CycOrder (0 : ℝ) 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · unfold dist2; norm_num; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · unfold dist3; norm_num; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · unfold distEuclid; rw [Fin.sum_univ_two]; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · unfold orientDet; norm_num
  · unfold signR; norm_num
  · unfold lawOfCosinesAngle; rw [Real.sq_sqrt (by norm_num)]; norm_num [Real.arccos_zero]
  · unfold angle2 dist2 lawOfCosinesAngle; norm_num [Real.sq_sqrt, Real.arccos_zero]
  · unfold angle3 dist3 lawOfCosinesAngle; norm_num [Real.sq_sqrt, Real.arccos_zero]
  · unfold rayAngle
    have h1 : (⟨(1 : ℝ) - 0, (0 : ℝ) - 0⟩ : ℂ) = 1 := Complex.ext (by norm_num) (by norm_num)
    rw [h1, Complex.arg_one]

/-- Affirmative `Slot`, `slotVal`, `slotBasis`, `angleVec`, `angleVec3`, `angleVecOfLengths`, `regTet`, `P4_plus`. -/
theorem sanity_slots_and_vecs_pos :
    slotVal (angleVec P4_plus) 0 1 2 = angle2 (P4_plus 0) (P4_plus 1) (P4_plus 2) ∧
    slotVal (angleVec3 regTet) 0 1 2 = Real.pi / 3 ∧
    slotBasis (N := 4) 0 1 2 ⟨0, 1, 2, by decide, by decide, by decide⟩ = 1 ∧
    angleVecOfLengths (fun x y : Fin 4 => dist2 (P4_plus x) (P4_plus y)) = angleVec P4_plus := by
  refine ⟨slotVal_angleVec P4_plus (by decide) (by decide) (by decide), ?_, ?_, rfl⟩
  · rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide)]
    exact congrFun theorem4_classification_N4.2.2.2.2.2.2.2.2.2.2.1
      ⟨0, 1, 2, by decide, by decide, by decide⟩
  · unfold slotBasis; simp

/-- Affirmative `IsConfig`, `IsSpatialWitness`, `IsAltSign`, `SameRadialSystem`, `IsEquivClass`, `EquivClasses`,
`RealizableChirotopes`, `classChirotopes`, `IsSingleChirotope`, `IsHullVertex`, `hullSize`, `relabelConfig`,
`relabelClass`, `reflectConfig`, `reflectClass`, `symmOrbitClass`, `IsOrientPresSim`, `IsOrientRevSim`,
`IsSimilar`, `DiffersByEdgeFlip`, `HasOneEdgeFlip`. -/
theorem sanity_configs_classes_symm_pos :
    IsConfig P4_plus ∧
    IsSpatialWitness regTet ∧
    IsAltSign (chirotopeOf P4_plus) ∧
    SameRadialSystem P_pin_plus P_pin_minus ∧
    IsEquivClass (equivClassOf P4_plus) ∧
    equivClassOf P4_plus ∈ EquivClasses 4 ∧
    chirotopeOf P4_plus ∈ RealizableChirotopes 4 ∧
    chirotopeOf P4_plus ∈ classChirotopes (equivClassOf P4_plus) ∧
    IsSingleChirotope (equivClassOf P6_witness) ∧
    IsHullVertex P6_witness 1 ∧
    hullSize P6_witness = 3 ∧
    relabelClass 1 (equivClassOf P4_plus) = equivClassOf (relabelConfig 1 P4_plus) ∧
    reflectClass (equivClassOf P4_plus) = equivClassOf (reflectConfig P4_plus) ∧
    E_pin ∈ symmOrbitClass E_pin ∧
    IsOrientPresSim P4_plus P4_plus ∧
    IsOrientRevSim P4_plus (reflectConfig P4_plus) ∧
    IsSimilar P4_plus (reflectConfig P4_plus) ∧
    DiffersByEdgeFlip
      (chirotopeOf (parabolaChain 3 ⟨0, by decide⟩))
      (chirotopeOf (parabolaChain 3 ⟨1, by decide⟩)) 0 (Fin.last 3) ∧
    HasOneEdgeFlip (equivClassOf (parabolaChain 3 ⟨0, by decide⟩)) := by
  have hP4 := theorem4_classification_N4.2.2.1
  have hp := prop10_parabola_chains.1 3 (le_refl 3)
  rcases theorem4_classification_N4 with ⟨_, _, _, _, _, _, _, _, _, htet, _, _⟩
  refine ⟨hP4, htet, chirotopeOf_isAltSign hP4, theorem13_pinwheel_class.2.2.1.2,
    ⟨P4_plus, hP4, rfl⟩, ⟨P4_plus, hP4, rfl⟩, ⟨P4_plus, hP4, rfl⟩,
    ⟨P4_plus, mem_equivClassOf_self hP4, rfl⟩,
    prop7_N6_triangular_single.2.2.2.1,
    (prop7_N6_triangular_single.2.2.1 1).mpr (Or.inl rfl),
    prop7_N6_triangular_single.2.1,
    relabelClass_eq_equivClassOf 1 hP4,
    reflectClass_eq_equivClassOf hP4,
    ⟨1, false, by
      ext P; simp only [Bool.false_eq_true, ↓reduceIte, relabelClass, Set.mem_image]
      exact ⟨fun h => ⟨P, h, rfl⟩, fun ⟨Q, hQ, hQP⟩ => hQP ▸ hQ⟩⟩,
    ⟨1, 1, 0, 0, 0, one_pos, by norm_num, fun i => by ext <;> simp⟩,
    ⟨1, -1, 0, 0, 0, one_pos, by norm_num, fun i => by ext <;> simp [reflectConfig]⟩,
    Or.inr ⟨1, -1, 0, 0, 0, one_pos, by norm_num, fun i => by ext <;> simp [reflectConfig]⟩,
    hp.2.2.1 0 (by decide),
    ⟨parabolaChain 3 ⟨0, by decide⟩, (hp.1 ⟨0, by decide⟩).2.2.2,
     parabolaChain 3 ⟨1, by decide⟩, (hp.1 ⟨1, by decide⟩).2.2.2,
     0, Fin.last 3, hp.2.2.1 0 (by decide)⟩⟩

/-- Affirmative `InOpenCube`, `SatisfiesT`, `sRhs`, `SatisfiesS`, `SatisfiesOrderedSine`, `SatisfiesHubSine`,
`SineSet`, `angleImage`, `classAffineHull`, `classTransSpace`, `IsRealizable`, `ClassConj1`, `ClassConj2`,
`edgeRotVec`, `facePlane`, `SatisfiesKawasaki`. -/
theorem sanity_angle_eqs_spaces_pos :
    InOpenCube (angleVec P4_plus) ∧
    SatisfiesT (angleVec P4_plus) ∧
    sRhs 1 1 1 = 2 * Real.pi ∧
    SatisfiesS (chirotopeOf P4_plus) (angleVec P4_plus) ∧
    SatisfiesOrderedSine (angleVec P4_plus) 0 1 2 3 ∧
    SatisfiesHubSine (le_refl 4) (angleVec P4_plus) ∧
    angleVec P4_plus ∈ SineSet 4 ∧
    angleVec P4_plus ∈ angleImage (equivClassOf P4_plus) ∧
    angleVec P4_plus ∈ (classAffineHull (equivClassOf P4_plus) : Set (AngleVec 4)) ∧
    edgeRotVec (chirotopeOf P4_plus) 0 1 ∈ classTransSpace (equivClassOf P4_plus) ∧
    IsRealizable (angleVec P4_plus) ∧
    ClassConj1 (equivClassOf P6_witness) ∧
    ClassConj2 (equivClassOf P6_witness) ∧
    (0 : AngleVec 4) ∈ facePlane (N := 4) 0 1 2 ∧
    SatisfiesKawasaki (angleVec P_pin_plus) 0 1 2 3 4 := by
  have hP4 := theorem4_classification_N4.2.2.1
  have hE4 : IsEquivClass (equivClassOf P4_plus) := ⟨P4_plus, hP4, rfl⟩
  refine ⟨hP4.inOpenCube, hP4.satisfiesT, by unfold sRhs; simp,
    hP4.satisfiesS,
    hP4.mem_SineSet.2 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    fun j k hj hjk => hP4.mem_SineSet.2 ⟨0, by decide⟩ ⟨1, by decide⟩ j k
      (by decide) (by intro h; simp [Fin.ext_iff] at h; omega)
      (by intro h; simp [Fin.ext_iff] at h; omega)
      (by intro h; simp [Fin.ext_iff] at h; omega)
      (by intro h; simp [Fin.ext_iff] at h; omega) (ne_of_lt hjk),
    hP4.mem_SineSet,
    ⟨P4_plus, mem_equivClassOf_self hP4, rfl⟩,
    subset_affineSpan ℝ _ ⟨P4_plus, mem_equivClassOf_self hP4, rfl⟩,
    (prop2_edge_rotations (le_refl 4) (equivClassOf P4_plus) hE4 P4_plus (mem_equivClassOf_self hP4)).1 0 1 (by decide) |>.1,
    ⟨P4_plus, hP4, rfl⟩,
    prop7_N6_triangular_single.2.2.2.2.1,
    prop7_N6_triangular_single.2.2.2.2.2,
    Submodule.zero_mem _, ?_⟩
  have hPp := isConfig_P_pin_plus
  have haff_pin : (classAffineHull E_pin : Set (AngleVec 6)) =
      { θ | eqMatrixPin.mulVec θ = eqRhsPin } := E_pin_part_a.1
  have haff : angleVec P_pin_plus ∈ (classAffineHull E_pin : Set (AngleVec 6)) :=
    subset_affineSpan ℝ _ ⟨P_pin_plus, mem_equivClassOf_self hPp, rfl⟩
  rw [haff_pin] at haff
  have hrow := congrFun haff ⟨32, by decide⟩
  have hrhs : eqRhsPin ⟨32, by decide⟩ = 0 := by
    unfold eqRhsPin
    simp only [show ¬ ((32 : ℕ) < 20) by decide, show ¬ ((32 : ℕ) < 32) by decide, ↓reduceDIte]
  rw [hrhs] at hrow
  have hlhs : (eqMatrixPin.mulVec (angleVec P_pin_plus)) ⟨32, by decide⟩ =
      slotVal (angleVec P_pin_plus) 0 1 3 - slotVal (angleVec P_pin_plus) 0 1 4 +
      slotVal (angleVec P_pin_plus) 0 2 4 - slotVal (angleVec P_pin_plus) 0 2 3 := by
    unfold Matrix.mulVec dotProduct eqMatrixPin
    simp only [Matrix.of_apply, show ¬ ((32 : ℕ) < 20) by decide,
      show ¬ ((32 : ℕ) < 32) by decide, ↓reduceDIte]
    change ∑ s : Slot 6, (slotBasis 0 1 3 s - slotBasis 0 1 4 s + slotBasis 0 2 4 s - slotBasis 0 2 3 s) *
      angleVec P_pin_plus s = _
    have hdot : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
        ∑ s : Slot 6, slotBasis a b c s * angleVec P_pin_plus s =
          slotVal (angleVec P_pin_plus) a b c := by
      intro a b c hab hac hbc
      rcases lt_or_gt_of_ne hbc with hlt | hgt
      · let s0 : Slot 6 := ⟨a, b, c, hlt, hab, hac⟩
        rw [Finset.sum_eq_single s0]
        · simp [slotBasis, s0, slotVal_eq_of_lt _ hab hac hlt]
        · intro s _ hs
          have h0 : slotBasis a b c s = 0 := by
            unfold slotBasis
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by
              rintro ⟨hn, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact hs (by cases s; simp_all [s0])
              · exact absurd (h1 ▸ h2 ▸ s.hp1_lt_p2) (not_lt_of_gt hlt)))]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ s0) h
      · let s0 : Slot 6 := ⟨a, c, b, hgt, hac, hab⟩
        rw [Finset.sum_eq_single s0]
        · rw [slotVal_symm]; simp [slotBasis, s0, slotVal_eq_of_lt _ hac hab hgt]
        · intro s _ hs
          have h0 : slotBasis a b c s = 0 := by
            unfold slotBasis
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by
              rintro ⟨hn, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact absurd (h1 ▸ h2 ▸ s.hp1_lt_p2) (not_lt_of_gt hgt)
              · exact hs (by cases s; simp_all [s0])))]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ s0) h
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hdot 0 1 3 (by decide) (by decide) (by decide),
        hdot 0 1 4 (by decide) (by decide) (by decide),
        hdot 0 2 4 (by decide) (by decide) (by decide),
        hdot 0 2 3 (by decide) (by decide) (by decide)]
  unfold SatisfiesKawasaki; linarith

/-- Affirmative `IsLengthArray`, `IsPlanarUpToScale`, `IsEuclideanUpToScale`, `perturbedLengths`,
`reflectAcrossLine`, `P5_rep`, `squarePyramid5`, `eqMatrix5`, `W_class5`, `P7_witness`,
`P_pin_plus`, `P_pin_minus`, `eqMatrixPin`, `eqRhsPin`, `ellPin`, `Delta_pin`, `cayleyMenger4`,
`U_pin`, `d_pin`, `D'_pin`. -/
theorem sanity_witnesses_and_arrays_pos :
    IsLengthArray (fun x y : Fin 4 => dist2 (P4_plus x) (P4_plus y)) ∧
    IsPlanarUpToScale (fun x y : Fin 4 => dist2 (P4_plus x) (P4_plus y)) ∧
    IsEuclideanUpToScale (fun x y : Fin 4 => dist2 (P4_plus x) (P4_plus y)) ∧
    perturbedLengths P4_plus 0 1 0 = (fun x y => dist2 (P4_plus x) (P4_plus y)) ∧
    reflectAcrossLine (0, 0) (1, 0) (0, 1) = (0, -1) ∧
    IsConfig P5_rep ∧
    squarePyramid5 0 = (0, 0, 0) ∧
    (eqMatrix5 4 (chirotopeOf P5_rep)) ⟨0, by decide⟩ ⟨0, 1, 2, by decide, by decide, by decide⟩ = 1 ∧
    angleVec P5_rep ∈ W_class5 4 (chirotopeOf P5_rep) ∧
    IsConfig P7_witness ∧
    IsConfig P_pin_plus ∧
    IsConfig P_pin_minus ∧
    eqMatrixPin.rank = 34 ∧
    eqRhsPin ⟨0, by decide⟩ = Real.pi ∧
    ellPin (angleVec P_pin_plus) = -(3 * Real.pi) ∧
    Delta_pin 0 = (3, 1) ∧
    cayleyMenger4 (fun _ _ : Fin 4 => (0 : ℝ)) 0 1 2 3 = 0 ∧
    U_pin 3 0 = (-3, -3) ∧
    IsLengthArray (d_pin 3) ∧
    IsConfig D'_pin := by
  have hP4 := theorem4_classification_N4.2.2.1
  have hP5 : IsConfig P5_rep := theorem5_classification_N5.2.2.2.2.2.2.1
  rcases theorem13_pinwheel_class with
    ⟨hPp, hPm, _, _, _, _, _, _, _, _, _, _, _, hrank, _, _, hell, _, _, hd_pin, _, hD', _⟩
  refine ⟨hP4.dist2_isLengthArray,
    ⟨1, P4_plus, one_pos, hP4, fun x y _ => by ring⟩,
    ⟨2, 1, fun i c => if c.val = 0 then (P4_plus i).1 else (P4_plus i).2, one_pos, fun x y _ => by
      rw [one_mul]; unfold distEuclid dist2; rw [Fin.sum_univ_two]; simp⟩,
    by funext x y; unfold perturbedLengths; split_ifs with h
       · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         · ring
         · rw [dist2_symm]; ring
       · rfl,
    by unfold reflectAcrossLine; ext <;> norm_num,
    hP5, rfl,
    by unfold eqMatrix5 slotBasis; norm_num,
    ⟨hP5.satisfiesT, fun a j k l _ _ _ _ h1 h2 h3 h4 h5 h6 => hP5.satisfiesS a j k l h1 h2 h3 h4 h5 h6⟩,
    prop8_insertion_all_N_ge_6.2.2.1, hPp, hPm, hrank,
    by unfold eqRhsPin; simp,
    hell P_pin_plus hPp rfl, rfl, ?_, rfl, (hd_pin 3 (by norm_num)).1, hD'⟩
  unfold cayleyMenger4
  apply Matrix.det_zero_of_row_eq (i := (1 : Fin 5)) (j := (2 : Fin 5)) (by decide)
  funext c; fin_cases c <;> simp

/-- Direction of the relabelling in part (d) of C16, on `π i = i + 1` (mod `6`), which is not its own
inverse. The array for `relabelClass π E_pin` has `a*, b*, c*` at the images `{1,0}, {2,3}, {4,5}` of
`{0,5}, {1,2}, {3,4}`, and at `(1, 2)` it has `|Δ₀Δ₁| = √73`. Relabelling by `π⁻¹` would give
`|Δ₂Δ₃| = √205` there. -/
theorem sanity_pinwheel_relabel_direction :
    finRotate 6 ≠ (finRotate 6).symm ∧
    relabelConfig (finRotate 6) P_pin_plus 1 = P_pin_plus 0 ∧
    dist2 (Delta_pin 2) (Delta_pin 3) = Real.sqrt 205 ∧
    ∃ (astar bstar cstar : ℝ) (d' : Fin 6 → Fin 6 → ℝ),
      (15807105787 / 5000000000 : ℝ) ≤ astar ∧ astar ≤ (1264568463 / 400000000 : ℝ) ∧
      IsLengthArray d' ∧
      angleVecOfLengths d' ∈
        (classAffineHull (relabelClass (finRotate 6) E_pin) : Set (AngleVec 6)) ∩ SineSet 6 ∧
      ¬ IsRealizable (angleVecOfLengths d') ∧
      d' 1 0 = astar ∧ d' 2 3 = bstar ∧ d' 4 5 = cstar ∧
      d' 1 2 = Real.sqrt 73 ∧ d' 1 2 ≠ Real.sqrt 205 := by
  have s0 : (finRotate 6).symm 0 = 5 := by decide
  have s1 : (finRotate 6).symm 1 = 0 := by decide
  have s2 : (finRotate 6).symm 2 = 1 := by decide
  have s3 : (finRotate 6).symm 3 = 2 := by decide
  have s4 : (finRotate 6).symm 4 = 3 := by decide
  have s5 : (finRotate 6).symm 5 = 4 := by decide
  have h73 : dist2 (Delta_pin 0) (Delta_pin 1) = Real.sqrt 73 := by
    simp only [dist2, Delta_pin, Matrix.cons_val]; norm_num
  have h205 : dist2 (Delta_pin 2) (Delta_pin 3) = Real.sqrt 205 := by
    simp only [dist2, Delta_pin, Matrix.cons_val]; norm_num
  have hne : Real.sqrt 73 ≠ Real.sqrt 205 := by
    intro h
    have h2 := (Real.sqrt_inj (by norm_num) (by norm_num)).mp h
    norm_num at h2
  refine ⟨by decide, congrArg P_pin_plus s1, h205, ?_⟩
  rcases theorem13_pinwheel_class with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨astar, bstar, cstar, _, _, _, hlo, hhi, hd⟩⟩
  have h := (hd (relabelClass (finRotate 6) E_pin) ⟨finRotate 6, false, by simp⟩).2.2
    (finRotate 6) false (by simp)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨hlen, _, hmem, _, _, hnr⟩, _⟩
  have h12 : ∀ a b c : ℝ, (if ((0 : Fin 6) = 0 ∧ (1 : Fin 6) = 5) ∨ ((0 : Fin 6) = 5 ∧ (1 : Fin 6) = 0)
      then a else if ((0 : Fin 6) = 1 ∧ (1 : Fin 6) = 2) ∨ ((0 : Fin 6) = 2 ∧ (1 : Fin 6) = 1) then b
      else if ((0 : Fin 6) = 3 ∧ (1 : Fin 6) = 4) ∨ ((0 : Fin 6) = 4 ∧ (1 : Fin 6) = 3) then c
      else dist2 (Delta_pin 0) (Delta_pin 1)) = Real.sqrt 73 := by
    intro a b c; simpa using h73
  refine ⟨astar, bstar, cstar, _, hlo, hhi, hlen, hmem, hnr, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s0, s1]; simp
  · simp only [s2, s3]; simp
  · simp only [s4, s5]; simp
  · simp only [s1, s2]; exact h12 astar bstar cstar
  · simp only [s1, s2]; exact fun h => hne ((h12 astar bstar cstar).symm.trans h)

/-! ### 3. Standalone Negative Definition Sanity Tests (`¬` / `≠`) -/

/-- Negative `IsConfig`: three collinear points fail `IsConfig`. -/
theorem sanity_isConfig_neg_collinear :
    ¬ IsConfig (![(0, 0), (1, 0), (2, 0)] : Fin 3 → Pt2) := by
  intro h
  have hd := h.2 0 1 2 (by decide) (by decide) (by decide)
  apply hd; unfold orientDet; norm_num

/-- Negative `IsConfig`: duplicate points fail `IsConfig`. -/
theorem sanity_isConfig_neg_dup :
    ¬ IsConfig (![(0, 0), (0, 0), (1, 1)] : Fin 3 → Pt2) := by
  intro h
  exact absurd (h.1 (a₁ := (0 : Fin 3)) (a₂ := (1 : Fin 3)) rfl) (by decide)

/-- Negative `IsSpatialWitness`: four coplanar points in `z = 0` fail `IsSpatialWitness`. -/
theorem sanity_isSpatialWitness_neg_coplanar :
    ¬ IsSpatialWitness (![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)] : Fin 4 → Pt3) := by
  intro h; apply h.2.2
  refine ⟨0, 0, 1, 0, Or.inr (Or.inr one_ne_zero), fun i => ?_⟩
  fin_cases i <;> norm_num

/-- Negative `dist2`: `dist2 (0, 0) (3, 4) ≠ 0`. -/
theorem sanity_dist2_neg : dist2 (0, 0) (3, 4) ≠ 0 := by
  rw [sanity_geom_primitives_pos.1]; norm_num

/-- Negative `dist3`: `dist3 (0, 0, 0) (0, 3, 4) ≠ 0`. -/
theorem sanity_dist3_neg : dist3 (0, 0, 0) (0, 3, 4) ≠ 0 := by
  rw [sanity_geom_primitives_pos.2.1]; norm_num

/-- Negative `distEuclid`: `distEuclid (0, 0) (3, 4) ≠ 0`. -/
theorem sanity_distEuclid_neg : distEuclid (d := 2) (fun _ => 0) (![3, 4]) ≠ 0 := by
  rw [sanity_geom_primitives_pos.2.2.1]; norm_num

/-- Negative `orientDet`: non-collinear triple has nonzero determinant. -/
theorem sanity_orientDet_neg : orientDet (0, 0) (1, 0) (0, 1) ≠ 0 := by
  rw [sanity_geom_primitives_pos.2.2.2.1]; norm_num

/-- Negative `signR`: `signR 0 ≠ 1`. -/
theorem sanity_signR_neg : signR (0 : ℝ) ≠ 1 := by
  unfold signR; norm_num

/-- Negative `lawOfCosinesAngle`: right-triangle angle is nonzero. -/
theorem sanity_lawOfCosinesAngle_neg : lawOfCosinesAngle 1 1 (Real.sqrt 2) ≠ 0 := by
  rw [sanity_geom_primitives_pos.2.2.2.2.2.1]; linarith [Real.pi_pos]

/-- Negative `angle2`: right angle in `ℝ²` is nonzero. -/
theorem sanity_angle2_neg : angle2 (0, 0) (1, 0) (0, 1) ≠ 0 := by
  rw [sanity_geom_primitives_pos.2.2.2.2.2.2.1]; linarith [Real.pi_pos]

/-- Negative `angle3`: right angle in `ℝ³` is nonzero. -/
theorem sanity_angle3_neg : angle3 (0, 0, 0) (1, 0, 0) (0, 1, 0) ≠ 0 := by
  rw [sanity_geom_primitives_pos.2.2.2.2.2.2.2.1]; linarith [Real.pi_pos]

/-- Negative `rayAngle`: upward ray `(0, 1)` has nonzero ray angle `π/2`. -/
theorem sanity_rayAngle_neg : rayAngle (0, 0) (0, 1) ≠ 0 := by
  unfold rayAngle
  have hI : (⟨(0 : ℝ) - 0, (1 : ℝ) - 0⟩ : ℂ) = Complex.I := Complex.ext (by norm_num) (by norm_num)
  rw [hI, Complex.arg_I]; linarith [Real.pi_pos]

/-- Negative `CycOrder`: `(0, 2, 1)` is not in cyclic increasing order. -/
theorem sanity_cycOrder_neg : ¬ CycOrder (0 : ℝ) 2 1 := by
  unfold CycOrder; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith

/-- Negative `Slot`: distinct angle slots are unequal. -/
theorem sanity_slot_neg :
    (⟨0, 1, 2, by decide, by decide, by decide⟩ : Slot 4) ≠
    ⟨0, 1, 3, by decide, by decide, by decide⟩ := by
  intro h; have := congrArg Slot.p2 h; exact absurd this (by decide)

/-- Negative `slotVal` and `slotBasis`: `slotBasis 0 1 2` vanishes at slot `(0, 1, 3)`. -/
theorem sanity_slotVal_slotBasis_neg :
    slotVal (slotBasis (N := 4) 0 1 2) 0 1 3 ≠ 1 := by
  rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide)]
  unfold slotBasis; norm_num

/-- Negative `angleVec` and `P4_plus`: `angleVec P4_plus ≠ 0`. -/
theorem sanity_angleVec_P4_plus_neg :
    angleVec P4_plus ≠ fun _ : Slot 4 => (0 : ℝ) := by
  intro h
  have h0 := congrFun h ⟨0, 1, 2, by decide, by decide, by decide⟩
  have hpos := (theorem4_classification_N4.2.2.1.inOpenCube ⟨0, 1, 2, by decide, by decide, by decide⟩).1
  linarith

/-- Negative `angleVec3` and `regTet`: `angleVec3 regTet ≠ 0`. -/
theorem sanity_angleVec3_regTet_neg :
    angleVec3 regTet ≠ fun _ : Slot 4 => (0 : ℝ) := by
  intro h
  have h0 := congrFun h ⟨0, 1, 2, by decide, by decide, by decide⟩
  have hpi := congrFun theorem4_classification_N4.2.2.2.2.2.2.2.2.2.2.1
    ⟨0, 1, 2, by decide, by decide, by decide⟩
  linarith [Real.pi_pos]

/-- Negative `angleVecOfLengths`: `angleVecOfLengths` of `P4_plus` distances is nonzero. -/
theorem sanity_angleVecOfLengths_neg :
    angleVecOfLengths (fun x y : Fin 4 => dist2 (P4_plus x) (P4_plus y)) ≠
    fun _ : Slot 4 => (0 : ℝ) :=
  sanity_angleVec_P4_plus_neg

/-- Negative `chirotopeOf`, `P_pin_plus`, `P_pin_minus`: pinwheel representatives have distinct chirotopes. -/
theorem sanity_chirotopeOf_pin_neg : chirotopeOf P_pin_plus ≠ chirotopeOf P_pin_minus :=
  theorem13_pinwheel_class.2.2.2.2.1

/-- Negative `IsAltSign`: constant `1` fails alternating antisymmetry. -/
theorem sanity_isAltSign_neg : ¬ IsAltSign (fun (_ _ _ : Fin 3) => (1 : ℤ)) := by
  intro h; have := h.2.1 0 1 2; dsimp only at this; omega

/-- Negative `SameRadialSystem` and `reflectConfig`: `P4_plus` and its reflection differ in radial system. -/
theorem sanity_sameRadialSystem_reflectConfig_neg :
    ¬ SameRadialSystem P4_plus (reflectConfig P4_plus) := by
  intro h
  have hP4 := theorem4_classification_N4.2.2.1
  have hne : equivClassOf P4_plus ≠ reflectClass (equivClassOf P4_plus) :=
    theorem4_classification_N4.2.2.2.2.2.1
  apply hne
  rw [reflectClass_eq_equivClassOf hP4]
  exact (equivClassOf_eq_iff hP4 (reflectConfig_isConfig hP4)).mpr h

/-- Negative `equivClassOf` and `reflectClass`: `C⁺ ≠ C⁻`. -/
theorem sanity_equivClassOf_reflectClass_neg :
    equivClassOf P4_plus ≠ reflectClass (equivClassOf P4_plus) :=
  theorem4_classification_N4.2.2.2.2.2.1

/-- Negative `IsEquivClass`: the empty set is not an equivalency class. -/
theorem sanity_isEquivClass_neg : ¬ IsEquivClass (∅ : Set (Fin 4 → Pt2)) := by
  rintro ⟨P, hP, h⟩
  have hmem : P ∈ (∅ : Set (Fin 4 → Pt2)) := h ▸ mem_equivClassOf_self hP
  exact Set.notMem_empty P hmem

/-- Negative `EquivClasses`: the empty set is not in `EquivClasses 4`. -/
theorem sanity_equivClasses_neg : (∅ : Set (Fin 4 → Pt2)) ∉ EquivClasses 4 :=
  sanity_isEquivClass_neg

/-- Negative `RealizableChirotopes`: the identically zero sign function is not realizable. -/
theorem sanity_realizableChirotopes_neg :
    (fun _ _ _ : Fin 4 => (0 : ℤ)) ∉ RealizableChirotopes 4 := by
  rintro ⟨P, hP, h⟩
  have hnz := (chirotopeOf_isAltSign hP).1 0 1 2 (by decide) (by decide) (by decide)
  have h0 : chirotopeOf P 0 1 2 = 0 := congrFun (congrFun (congrFun h 0) 1) 2
  omega

/-- Negative `classChirotopes`: the zero function is not a chirotope of `equivClassOf P4_plus`. -/
theorem sanity_classChirotopes_neg :
    (fun _ _ _ : Fin 4 => (0 : ℤ)) ∉ classChirotopes (equivClassOf P4_plus) := by
  rintro ⟨P, hP, h⟩
  exact sanity_realizableChirotopes_neg ⟨P, hP.1, h⟩

/-- Negative `IsSingleChirotope` and `E_pin`: `E_pin` has two chirotopes. -/
theorem sanity_isSingleChirotope_E_pin_neg : ¬ IsSingleChirotope E_pin := by
  intro hs
  rcases theorem13_pinwheel_class with ⟨hPp, _, hPm_mem, _, hχ_ne, _⟩
  exact hχ_ne (hs P_pin_plus (mem_equivClassOf_self hPp) P_pin_minus hPm_mem)

/-- Negative `IsHullVertex` and `P6_witness`: vertex `0` of `P6_witness` is interior. -/
theorem sanity_isHullVertex_P6_witness_neg : ¬ IsHullVertex P6_witness 0 := by
  intro h; have := (prop7_N6_triangular_single.2.2.1 0).mp h; simp at this

/-- Negative `hullSize`: `P6_witness` is triangular (`hullSize ≠ 4`). -/
theorem sanity_hullSize_neg : hullSize P6_witness ≠ 4 := by
  rw [prop7_N6_triangular_single.2.1]; decide

/-- Negative `relabelConfig`: swapping labels `0` and `1` changes `P4_plus`. -/
theorem sanity_relabelConfig_neg :
    relabelConfig (Equiv.swap (0 : Fin 4) 1) P4_plus ≠ P4_plus := by
  intro h
  have h0 := congrFun h 0
  simp [relabelConfig, P4_plus] at h0

/-- Negative `relabelClass`: relabelling `equivClassOf P4_plus` is nonempty. -/
theorem sanity_relabelClass_neg :
    relabelClass (Equiv.swap (0 : Fin 4) 1) (equivClassOf P4_plus) ≠ ∅ := by
  intro h
  have hmem : relabelConfig (Equiv.swap (0 : Fin 4) 1) P4_plus ∈ (∅ : Set (Fin 4 → Pt2)) :=
    h ▸ ⟨P4_plus, mem_equivClassOf_self theorem4_classification_N4.2.2.1, rfl⟩
  exact Set.notMem_empty _ hmem

/-- Negative `symmOrbitClass`: the empty set is not in `symmOrbitClass E_pin`. -/
theorem sanity_symmOrbitClass_neg : (∅ : Set (Fin 6 → Pt2)) ∉ symmOrbitClass E_pin := by
  rintro ⟨π, r, heq⟩
  have hPp := theorem13_pinwheel_class.1
  cases r
  · have hmem : relabelConfig π P_pin_plus ∈ (∅ : Set (Fin 6 → Pt2)) :=
      heq ▸ ⟨P_pin_plus, mem_equivClassOf_self hPp, rfl⟩
    exact Set.notMem_empty _ hmem
  · have hmem : reflectConfig (relabelConfig π P_pin_plus) ∈ (∅ : Set (Fin 6 → Pt2)) :=
      heq ▸ ⟨relabelConfig π P_pin_plus, ⟨P_pin_plus, mem_equivClassOf_self hPp, rfl⟩, rfl⟩
    exact Set.notMem_empty _ hmem

/-- Negative `IsOrientPresSim`: `P4_plus` is not orientation-preservingly similar to its reflection. -/
theorem sanity_isOrientPresSim_neg : ¬ IsOrientPresSim P4_plus (reflectConfig P4_plus) := by
  intro h
  have hP4 := theorem4_classification_N4.2.2.1
  have h4 := theorem1_prime_fixed_sign (le_refl 4) (chirotopeOf P4_plus) (chirotopeOf_isAltSign hP4)
  have hin := ((h4.2.1 P4_plus hP4 rfl).2.1 (reflectConfig P4_plus) h).2
  exact sanity_sameRadialSystem_reflectConfig_neg hin.2

/-- Negative `IsOrientRevSim`: `P4_plus` is not orientation-reversingly similar to itself. -/
theorem sanity_isOrientRevSim_neg : ¬ IsOrientRevSim P4_plus P4_plus := by
  intro h
  have hP4 := theorem4_classification_N4.2.2.1
  have h4 := theorem1_prime_fixed_sign (le_refl 4) (chirotopeOf P4_plus) (chirotopeOf_isAltSign hP4)
  exact ((h4.2.1 P4_plus hP4 rfl).2.2 P4_plus h).2 (mem_equivClassOf_self hP4)

/-- Negative `IsSimilar`: `P4_plus` is not similar to a constant configuration. -/
theorem sanity_isSimilar_neg : ¬ IsSimilar P4_plus (fun _ : Fin 4 => (0, 0)) := by
  rintro (⟨lam, c, s, tx, ty, hlam, hcs, hpt⟩ | ⟨lam, c, s, tx, ty, hlam, hcs, hpt⟩)
  · have h0 := hpt 0; have h1 := hpt 1
    simp [P4_plus] at h0 h1
    have h0x : tx = 0 := by linarith [h0.1]
    have h0y : ty = 0 := by linarith [h0.2]
    have hs : lam * s = 0 := by linarith [h1.1, h0x]
    have hc : lam * c = 0 := by linarith [h1.2, h0y]
    have : lam ^ 2 * (c ^ 2 + s ^ 2) = 0 := by nlinarith
    rw [hcs, mul_one] at this; nlinarith
  · have h0 := hpt 0; have h1 := hpt 1
    simp [P4_plus] at h0 h1
    have h0x : tx = 0 := by linarith [h0.1]
    have h0y : ty = 0 := by linarith [h0.2]
    have hs : lam * s = 0 := by linarith [h1.1, h0x]
    have hc : lam * c = 0 := by linarith [h1.2, h0y]
    have : lam ^ 2 * (c ^ 2 + s ^ 2) = 0 := by nlinarith
    rw [hcs, mul_one] at this; nlinarith

/-- Negative `DiffersByEdgeFlip`: identical edge endpoint `(0, 0)` violates `u ≠ v`. -/
theorem sanity_differsByEdgeFlip_neg :
    ¬ DiffersByEdgeFlip (chirotopeOf P4_plus) (chirotopeOf P4_plus) 0 0 :=
  fun h => h.1 rfl

/-- Negative `HasOneEdgeFlip`: `E_pin` is flip-free. -/
theorem sanity_hasOneEdgeFlip_neg : ¬ HasOneEdgeFlip E_pin :=
  theorem13_pinwheel_class.2.2.2.2.2.2.2.1

/-- Negative `InOpenCube`: zero vector violates `0 < θ s`. -/
theorem sanity_inOpenCube_neg : ¬ InOpenCube (fun _ : Slot 4 => (0 : ℝ)) := by
  intro h; have := (h ⟨0, 1, 2, by decide, by decide, by decide⟩).1; linarith

/-- Negative `SatisfiesT`: zero vector violates triangle sum `π`. -/
theorem sanity_satisfiesT_neg : ¬ SatisfiesT (fun _ : Slot 4 => (0 : ℝ)) := by
  intro h
  have := h 0 1 2 (by decide) (by decide) (by decide)
  simp [slotVal] at this; linarith [Real.pi_pos]

/-- Negative `sRhs`: `sRhs 1 1 1 = 2π ≠ 0`. -/
theorem sanity_sRhs_neg : sRhs 1 1 1 ≠ 0 := by
  unfold sRhs; simp [Real.pi_ne_zero]

/-- Negative `SatisfiesS`: zero vector fails `(S_χ)` at an interior vertex of `P4_plus`. -/
theorem sanity_satisfiesS_neg :
    ¬ SatisfiesS (chirotopeOf P4_plus) (fun _ : Slot 4 => (0 : ℝ)) := by
  intro h
  have h0 := h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hzv : ∀ i j k : Fin 4, slotVal (fun _ : Slot 4 => (0 : ℝ)) i j k = 0 := by
    intro i j k; unfold slotVal; split_ifs <;> rfl
  simp only [hzv, mul_zero, add_zero] at h0
  have hd1 : orientDet (P4_plus 0) (P4_plus 1) (P4_plus 2) < 0 := by
    unfold orientDet P4_plus; norm_num
  have hd2 : orientDet (P4_plus 0) (P4_plus 2) (P4_plus 3) < 0 := by
    unfold orientDet P4_plus; norm_num; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hd3 : orientDet (P4_plus 0) (P4_plus 3) (P4_plus 1) < 0 := by
    unfold orientDet P4_plus; norm_num
  have hs1 : chirotopeOf P4_plus 0 1 2 = -1 := signR_eq_neg_one_iff.mpr hd1
  have hs2 : chirotopeOf P4_plus 0 2 3 = -1 := signR_eq_neg_one_iff.mpr hd2
  have hs3 : chirotopeOf P4_plus 0 3 1 = -1 := signR_eq_neg_one_iff.mpr hd3
  rw [hs1, hs2, hs3] at h0; unfold sRhs at h0; simp at h0

/-- Negative `SatisfiesOrderedSine`: modifying one slot from `π/2` to `π/6` breaks the sine ratio. -/
theorem sanity_satisfiesOrderedSine_neg :
    ¬ SatisfiesOrderedSine
      (fun s : Slot 4 => if s.node = 1 ∧ s.p1 = 0 ∧ s.p2 = 2 then Real.pi / 6 else Real.pi / 2)
      0 1 2 3 := by
  unfold SatisfiesOrderedSine
  rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide)]
  norm_num [Real.sin_pi_div_two, Real.sin_pi_div_six]

/-- Negative `SatisfiesHubSine`: the same single-slot perturbation fails the hub sine test at `(2, 3)`. -/
theorem sanity_satisfiesHubSine_neg :
    ¬ SatisfiesHubSine (le_refl 4)
      (fun s : Slot 4 => if s.node = 1 ∧ s.p1 = 0 ∧ s.p2 = 2 then Real.pi / 6 else Real.pi / 2) :=
  fun h => sanity_satisfiesOrderedSine_neg (h 2 3 (le_refl 2) (by decide))

/-- Negative `SineSet`: zero vector is not in `SineSet 4`. -/
theorem sanity_sineSet_neg : (fun _ : Slot 4 => (0 : ℝ)) ∉ SineSet 4 :=
  fun h => sanity_inOpenCube_neg h.1

/-- Negative `IsRealizable`: regular tetrahedron angles are not planarly realizable. -/
theorem sanity_isRealizable_neg : ¬ IsRealizable (angleVec3 regTet) := by
  rcases theorem4_classification_N4 with ⟨_, _, _, _, _, _, _, _, _, htet, _, htri⟩
  exact ((htri (equivClassOf P4_plus) (Set.mem_insert _ _)).2.2.2.2.2.1 regTet htet).2

/-- Negative `angleImage`: regular tetrahedron angles lie outside `angleImage (equivClassOf P4_plus)`. -/
theorem sanity_angleImage_neg : angleVec3 regTet ∉ angleImage (equivClassOf P4_plus) := by
  rintro ⟨Q, hQ, hQa⟩
  exact sanity_isRealizable_neg ⟨Q, hQ.1, hQa⟩

/-- Negative `classAffineHull`: zero vector lies outside `classAffineHull (equivClassOf P4_plus)`. -/
theorem sanity_classAffineHull_neg :
    (fun _ : Slot 4 => (0 : ℝ)) ∉ (classAffineHull (equivClassOf P4_plus) : Set (AngleVec 4)) := by
  rcases theorem4_classification_N4 with ⟨_, _, _, _, _, _, _, _, _, _, _, htri⟩
  rw [(htri (equivClassOf P4_plus) (Set.mem_insert _ _)).2.2.1]
  exact sanity_satisfiesT_neg

/-- Negative `classTransSpace`: the constant `1` vector does not lie in `classTransSpace (equivClassOf P4_plus)`. -/
theorem sanity_classTransSpace_neg :
    (fun _ : Slot 4 => (1 : ℝ)) ∉ classTransSpace (equivClassOf P4_plus) := by
  intro hmem
  have hP4 := theorem4_classification_N4.2.2.1
  rcases theorem4_classification_N4 with ⟨_, _, _, _, _, _, _, _, _, _, _, htri⟩
  have haff := (htri (equivClassOf P4_plus) (Set.mem_insert _ _)).2.2.1
  have hPaff : angleVec P4_plus ∈ classAffineHull (equivClassOf P4_plus) :=
    subset_affineSpan ℝ _ ⟨P4_plus, mem_equivClassOf_self hP4, rfl⟩
  have hdir : (fun _ : Slot 4 => (1 : ℝ)) ∈ (classAffineHull (equivClassOf P4_plus)).direction := by
    rw [classAffineHull, direction_affineSpan]; exact hmem
  have hsum : (fun _ : Slot 4 => (1 : ℝ)) + angleVec P4_plus ∈
      (classAffineHull (equivClassOf P4_plus) : Set (AngleVec 4)) :=
    AffineSubspace.vadd_mem_of_mem_direction hdir hPaff
  rw [haff] at hsum
  have hT1 := hsum 0 1 2 (by decide) (by decide) (by decide)
  have hT0 := hP4.satisfiesT 0 1 2 (by decide) (by decide) (by decide)
  rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide)] at hT1 hT0
  simp only [Pi.add_apply] at hT1; linarith

/-- Negative `ClassConj1`: `E_pin` fails class-wide Conjecture 1. -/
theorem sanity_classConj1_neg : ¬ ClassConj1 E_pin := by
  rcases theorem13_pinwheel_class with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, hpin_orb⟩⟩
  exact (hpin_orb E_pin sanity_configs_classes_symm_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1

/-- Negative `ClassConj2`: `E_pin` fails class-wide Conjecture 2. -/
theorem sanity_classConj2_neg : ¬ ClassConj2 E_pin := by
  rcases theorem13_pinwheel_class with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, hpin_orb⟩⟩
  exact (hpin_orb E_pin sanity_configs_classes_symm_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.1

/-- Negative `edgeRotVec`: `edgeRotVec (chirotopeOf P4_plus) 0 1 ≠ 0`. -/
theorem sanity_edgeRotVec_neg : edgeRotVec (chirotopeOf P4_plus) 0 1 ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, 1, 2, by decide, by decide, by decide⟩
  simp only [edgeRotVec, Pi.zero_apply] at h0
  norm_num at h0
  have hnz := (chirotopeOf_isAltSign theorem4_classification_N4.2.2.1).1 0 2 1
    (by decide) (by decide) (by decide)
  have h0' : chirotopeOf P4_plus 0 2 1 = 0 := by exact_mod_cast h0
  omega

/-- Negative `facePlane`: the all-ones vector violates the zero-sum condition of `facePlane 0 1 2`. -/
theorem sanity_facePlane_neg : (fun _ : Slot 4 => (1 : ℝ)) ∉ facePlane (N := 4) 0 1 2 := by
  intro h
  have hker := h.2
  have h1 : (1 : ℝ) + 1 + 1 = 0 := by
    simpa [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) ≠ 0 by decide,
      show (1 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) < 2 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (0 : Fin 4) < 1 by decide] using hker
  linarith

/-- Negative `SatisfiesKawasaki`: single-slot basis vector fails Kawasaki relation. -/
theorem sanity_satisfiesKawasaki_neg :
    ¬ SatisfiesKawasaki (slotBasis (N := 6) 0 1 3) 0 1 2 3 4 := by
  unfold SatisfiesKawasaki
  rw [slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide),
      slotVal_eq_of_lt _ (by decide) (by decide) (by decide)]
  simp [slotBasis]

/-- Negative `IsLengthArray`: identically zero distance array fails positivity. -/
theorem sanity_isLengthArray_neg : ¬ IsLengthArray (fun (_ _ : Fin 4) => (0 : ℝ)) := by
  intro h; have := h.2.2.1 0 1 (by decide); linarith

/-- Negative `IsEuclideanUpToScale` and `d_pin`: `d_pin 3` is not Euclidean in any dimension. -/
theorem sanity_isEuclideanUpToScale_d_pin_neg : ¬ IsEuclideanUpToScale (d_pin 3) := by
  rcases theorem13_pinwheel_class with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd_pin, _⟩
  exact (hd_pin 3 (by norm_num)).2.2.1

/-- Negative `IsPlanarUpToScale`: `d_pin 3` is not planar up to scale. -/
theorem sanity_isPlanarUpToScale_neg : ¬ IsPlanarUpToScale (d_pin 3) := by
  rcases theorem13_pinwheel_class with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd_pin, _⟩
  have hd3 := hd_pin 3 (by norm_num)
  intro hpl
  exact hd3.2.2.2 ((theorem14_length_form (by decide : 3 ≤ 6)).2.2.2.1 (d_pin 3) hd3.1 |>.mpr hpl)

/-- Negative `perturbedLengths`: nonzero `ε` strictly changes entry `(0, 1)`. -/
theorem sanity_perturbedLengths_neg :
    perturbedLengths P4_plus 0 1 (1 / 10) 0 1 ≠ dist2 (P4_plus 0) (P4_plus 1) := by
  unfold perturbedLengths; norm_num

/-- Negative `reflectAcrossLine`: reflection across the x-axis moves `(0, 1)`. -/
theorem sanity_reflectAcrossLine_neg :
    reflectAcrossLine (0, 0) (1, 0) (0, 1) ≠ (0, 1) := by
  rw [sanity_witnesses_and_arrays_pos.2.2.2.2.1]
  intro h; have := congrArg Prod.snd h; norm_num at this

/-- Negative `P5_rep`, `squarePyramid5`, `P7_witness`, `parabolaChain`, `Delta_pin`, `U_pin`, `D'_pin`. -/
theorem sanity_P5_rep_neg : P5_rep 0 ≠ P5_rep 1 := by
  intro h; have := congrArg Prod.fst h; simp [P5_rep] at this

theorem sanity_squarePyramid5_neg : squarePyramid5 0 ≠ squarePyramid5 1 := by
  intro h; have := congrArg Prod.fst h; simp [squarePyramid5] at this

theorem sanity_eqMatrix5_neg : eqMatrix5 4 (chirotopeOf P5_rep) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, 1, 2, by decide, by decide, by decide⟩
  rw [sanity_witnesses_and_arrays_pos.2.2.2.2.2.2.2.1] at h0
  simp at h0

theorem sanity_W_class5_neg :
    (fun _ : Slot 5 => (0 : ℝ)) ∉ W_class5 4 (chirotopeOf P5_rep) := by
  intro h
  have hT := h.1 0 1 2 (by decide) (by decide) (by decide)
  simp [slotVal] at hT; linarith [Real.pi_pos]

theorem sanity_P7_witness_neg : P7_witness 0 ≠ P7_witness 6 := by
  intro h; have := congrArg Prod.fst h; simp [P7_witness] at this; norm_num at this

theorem sanity_parabolaChain_neg :
    parabolaChain 3 ⟨0, by decide⟩ 0 ≠ parabolaChain 3 ⟨0, by decide⟩ 1 := by
  intro h; have := congrArg Prod.fst h; simp [parabolaChain] at this

theorem sanity_eqMatrixPin_neg : eqMatrixPin ≠ 0 := by
  intro h
  have hrank := sanity_witnesses_and_arrays_pos.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [h, Matrix.rank_zero] at hrank; exact absurd hrank (by decide)

theorem sanity_eqRhsPin_neg : eqRhsPin ⟨0, by decide⟩ ≠ 0 := by
  rw [sanity_witnesses_and_arrays_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; linarith [Real.pi_pos]

theorem sanity_ellPin_neg : ellPin (angleVec P_pin_plus) ≠ 0 := by
  rw [sanity_witnesses_and_arrays_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; linarith [Real.pi_pos]

theorem sanity_Delta_pin_neg : Delta_pin 0 ≠ Delta_pin 1 := by
  intro h; have := congrArg Prod.fst h; simp [Delta_pin] at this; norm_num at this

theorem sanity_cayleyMenger4_neg : ¬ ∀ d : Fin 6 → Fin 6 → ℝ, cayleyMenger4 d 1 2 3 5 = 0 := by
  intro hall
  rcases theorem13_pinwheel_class with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbox, _⟩
  rcases hbox with ⟨a, b, c, _, _, _, _, _, _, _, _, hcm, _⟩
  rw [hall _] at hcm
  linarith

theorem sanity_U_pin_neg : U_pin 3 0 ≠ U_pin 3 1 := by
  intro h; have := congrArg Prod.fst h; simp [U_pin] at this

theorem sanity_D'_pin_neg : D'_pin 0 ≠ D'_pin 1 := by
  intro h; have := congrArg Prod.fst h; simp [D'_pin] at this; norm_num at this

end PlanarAngleClassSanity
