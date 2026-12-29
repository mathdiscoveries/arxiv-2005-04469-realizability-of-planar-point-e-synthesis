/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarAngleClass.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite Training Samples

The linear algebra behind learning the equations of `Λ(E)` from a nonempty finite family of samples.
For real sample vectors `θ^(t)` with finitely many coordinates, let `Θ` be the matrix with rows
`(θ^(t), -1)`.
- `mem_affineSpan_range_iff_equations`: the equations `c · θ = b` that hold on every sample cut out
  the affine hull of the samples.
- `mem_affineSpan_range_iff_kernel_family`: any family spanning `ker Θ` already cuts it out.
- `kernel_family_basis_iff_card`: `L` kernel vectors form a basis of `ker Θ` iff `L` is the nullity
  and they span; `L` independent kernel vectors span iff `L` is the nullity.
- `sample_affineSpan_eq_classAffineHull_iff`: samples of a class span `Λ(E)` iff their affine hull
  has the dimension of `Λ(E)`, iff `dim Λ(E) + 1` of them are affinely independent.
-/

@[expose] public section

namespace PlanarAngleClass

/-- **Finite training, all equations:** `v` lies in the affine hull of the samples iff it satisfies
every equation `c · x = b` that holds on all samples. -/
theorem mem_affineSpan_range_iff_equations {ι τ : Type*} [Fintype ι] [Nonempty τ]
    (θ : τ → ι → ℝ) (v : ι → ℝ) :
    v ∈ affineSpan ℝ (Set.range θ) ↔
      ∀ (c : ι → ℝ) (b : ℝ), (∀ t, ∑ s, c s * θ t s = b) → ∑ s, c s * v s = b := by
  classical
  constructor
  · intro hv c b hcb
    refine affineSpan_induction (p := fun x : ι → ℝ => ∑ s, c s * x s = b) hv ?_ ?_
    · rintro _ ⟨t, rfl⟩; exact hcb t
    · intro r u w z hu hw hz
      have hexp : ∑ s, c s * (r • (u -ᵥ w) +ᵥ z) s =
          r * (∑ s, c s * u s - ∑ s, c s * w s) + ∑ s, c s * z s := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      change ∑ s, c s * (r • (u -ᵥ w) +ᵥ z) s = b
      rw [hexp, hu, hw, hz]; ring
  · intro h
    by_contra hv
    obtain ⟨t0⟩ := ‹Nonempty τ›
    have ht0 : θ t0 ∈ affineSpan ℝ (Set.range θ) := subset_affineSpan ℝ _ ⟨t0, rfl⟩
    have hdir : v - θ t0 ∉ vectorSpan ℝ (Set.range θ) := by
      intro hmem
      rw [← direction_affineSpan] at hmem
      apply hv
      have := AffineSubspace.vadd_mem_of_mem_direction hmem ht0
      simpa [vadd_eq_add] using this
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hdir
    have hfsum : ∀ x : ι → ℝ, ∑ s, f (fun j => if s = j then 1 else 0) * x s = f x := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      exact Finset.sum_congr rfl fun s _ => by rw [smul_eq_mul, mul_comm]
    have key := h (fun s => f (fun j => if s = j then 1 else 0)) (f (θ t0)) (fun t => by
      rw [hfsum]
      have hker : θ t - θ t0 ∈ LinearMap.ker f :=
        hle (vsub_mem_vectorSpan ℝ ⟨t, rfl⟩ ⟨t0, rfl⟩)
      rw [LinearMap.mem_ker, map_sub] at hker
      linarith)
    rw [hfsum] at key
    exact hf (by rw [map_sub, key, sub_self])

/-- **Finite training, kernel families:** let `Θ` have rows `(θ^(t), -1)` and let the vectors `ρ l`
span `ker Θ`. Then `v` lies in the affine hull of the samples iff `(v, -1)` is orthogonal to every
`ρ l`. -/
theorem mem_affineSpan_range_iff_kernel_family {ι τ κ : Type*} [Fintype ι] [Nonempty τ]
    (θ : τ → ι → ℝ) (ρ : κ → ι ⊕ Unit → ℝ)
    (hρ : Submodule.span ℝ (Set.range ρ) =
      LinearMap.ker (Matrix.mulVecLin (Matrix.of fun t => Sum.elim (θ t) (fun _ : Unit => (-1 : ℝ)))))
    (v : ι → ℝ) :
    v ∈ affineSpan ℝ (Set.range θ) ↔
      ∀ l, ∑ s, ρ l s * Sum.elim v (fun _ : Unit => (-1 : ℝ)) s = 0 := by
  have hker : ∀ x : ι ⊕ Unit → ℝ,
      x ∈ Submodule.span ℝ (Set.range ρ) ↔ ∀ t, ∑ s, x (Sum.inl s) * θ t s = x (Sum.inr ()) := by
    intro x
    rw [hρ, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    refine forall_congr' fun t => ?_
    have hval : (Matrix.of fun t => Sum.elim (θ t) (fun _ : Unit => (-1 : ℝ))).mulVec x t =
        ∑ s, x (Sum.inl s) * θ t s - x (Sum.inr ()) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm, sub_eq_add_neg]
    rw [hval, Pi.zero_apply, sub_eq_zero]
  have hdot : ∀ x : ι ⊕ Unit → ℝ, ∑ s, x s * Sum.elim v (fun _ : Unit => (-1 : ℝ)) s =
      ∑ s, x (Sum.inl s) * v s - x (Sum.inr ()) := by
    intro x; simp [Fintype.sum_sum_type, sub_eq_add_neg]
  rw [mem_affineSpan_range_iff_equations]
  constructor
  · intro h l
    rw [hdot, sub_eq_zero]
    exact h (fun s => ρ l (Sum.inl s)) (ρ l (Sum.inr ()))
      ((hker (ρ l)).mp (Submodule.subset_span ⟨l, rfl⟩))
  · intro h c b hcb
    have hx : Sum.elim c (fun _ : Unit => b) ∈ Submodule.span ℝ (Set.range ρ) :=
      (hker _).mpr (fun t => by simpa using hcb t)
    have hzero : ∀ x ∈ Submodule.span ℝ (Set.range ρ),
        ∑ s, x s * Sum.elim v (fun _ : Unit => (-1 : ℝ)) s = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul r x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
    have h0 := hzero _ hx
    rw [hdot, sub_eq_zero] at h0
    simpa using h0

/-- **Finite training, a prescribed number of kernel vectors:** for `L` vectors in a
finite-dimensional space and a subspace `K` (here `ker Θ`), the vectors form a basis of `K` iff `L`
is the dimension of `K` and they span `K`. If they lie in `K` and are independent, they span `K`
iff `L` is the dimension of `K`. -/
theorem kernel_family_basis_iff_card {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (K : Submodule ℝ V) {L : ℕ} (ρ : Fin L → V) :
    ((LinearIndependent ℝ ρ ∧ Submodule.span ℝ (Set.range ρ) = K) ↔
      (L = Module.finrank ℝ K ∧ Submodule.span ℝ (Set.range ρ) = K)) ∧
    ((∀ l, ρ l ∈ K) → LinearIndependent ℝ ρ →
      (Submodule.span ℝ (Set.range ρ) = K ↔ L = Module.finrank ℝ K)) := by
  refine ⟨⟨?_, ?_⟩, fun hmem hli => ⟨fun hspan => ?_, fun hL => ?_⟩⟩
  · rintro ⟨hli, hspan⟩
    refine ⟨?_, hspan⟩
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · rintro ⟨hL, hspan⟩
    refine ⟨?_, hspan⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, hspan]
    exact hL
  · rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hmem l)) ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hL

/-- **Finite training, reaching `Λ(E)`:** the affine hull of samples `θ(P_t)`, `P_t ∈ E`, lies in
`Λ(E)`. It equals `Λ(E)` iff it has the dimension of `Λ(E)`, and iff the samples contain
`dim Λ(E) + 1` affinely independent vectors. -/
theorem sample_affineSpan_eq_classAffineHull_iff {N : ℕ} {τ : Type*} [Nonempty τ]
    {E : Set (Fin N → Pt2)} (P : τ → Fin N → Pt2) (hP : ∀ t, P t ∈ E) :
    affineSpan ℝ (Set.range fun t => angleVec (P t)) ≤ classAffineHull E ∧
    (affineSpan ℝ (Set.range fun t => angleVec (P t)) = classAffineHull E ↔
      Module.finrank ℝ (vectorSpan ℝ (Set.range fun t => angleVec (P t))) =
        Module.finrank ℝ (classTransSpace E)) ∧
    (affineSpan ℝ (Set.range fun t => angleVec (P t)) = classAffineHull E ↔
      ∃ g : Fin (Module.finrank ℝ (classTransSpace E) + 1) → τ,
        AffineIndependent ℝ (fun i => angleVec (P (g i)))) := by
  classical
  set θ : τ → AngleVec N := fun t => angleVec (P t) with hθ
  have hle : affineSpan ℝ (Set.range θ) ≤ classAffineHull E :=
    affineSpan_mono ℝ (by rintro _ ⟨t, rfl⟩; exact ⟨P t, hP t, rfl⟩)
  have hdirE : (classAffineHull E).direction = classTransSpace E := direction_affineSpan ℝ _
  have hne : ((affineSpan ℝ (Set.range θ) : AffineSubspace ℝ (AngleVec N)) :
      Set (AngleVec N)).Nonempty := (Set.range_nonempty θ).affineSpan ℝ
  refine ⟨hle, ⟨fun heq => ?_, fun hdim => ?_⟩, ⟨fun heq => ?_, ?_⟩⟩
  · rw [← direction_affineSpan, heq, hdirE]
  · refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ hne hle
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    rw [direction_affineSpan, hdirE]; exact hdim
  · obtain ⟨S, hSsub, hSspan, hSind⟩ :=
      exists_affineIndependent ℝ (AngleVec N) (Set.range θ)
    have hSfin : S.Finite := finite_set_of_fin_dim_affineIndependent ℝ hSind
    haveI : Fintype S := hSfin.fintype
    have hSne : S.Nonempty := by
      rw [← affineSpan_nonempty ℝ, hSspan]; exact hne
    haveI : Nonempty S := hSne.to_subtype
    have hcard : Fintype.card S = Module.finrank ℝ (classTransSpace E) + 1 := by
      rw [← hSind.finrank_vectorSpan_add_one, Subtype.range_coe, ← direction_affineSpan, hSspan,
        heq, hdirE]
    let e : Fin (Module.finrank ℝ (classTransSpace E) + 1) ≃ S :=
      (Fintype.equivFinOfCardEq hcard).symm
    have hpre : ∀ i, ∃ t, θ t = (e i : AngleVec N) := fun i => hSsub (e i).2
    choose g hg using hpre
    refine ⟨g, ?_⟩
    have hcomp : (fun i => angleVec (P (g i))) = ((↑) : S → AngleVec N) ∘ e := funext hg
    rw [hcomp]
    exact hSind.comp_embedding e.toEmbedding
  · rintro ⟨g, hg⟩
    have hsub : Set.range (fun i => angleVec (P (g i))) ⊆ Set.range θ := by
      rintro _ ⟨i, rfl⟩; exact ⟨g i, rfl⟩
    have hfull : affineSpan ℝ (Set.range fun i => angleVec (P (g i))) = classAffineHull E :=
      hg.affineSpan_eq_of_le_of_card_eq_finrank_add_one ((affineSpan_mono ℝ hsub).trans hle)
        (by rw [Fintype.card_fin, hdirE])
    exact le_antisymm hle (hfull ▸ affineSpan_mono ℝ hsub)

end PlanarAngleClass
