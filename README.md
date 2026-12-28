# PlanarAngleClass: When Clockwise Orders Determine Planar Angle Realizability for 4 ≤ N ≤ 6

Unconditional pure-kernel Lean 4 formalization (`v4.35.0`, Mathlib `v4.35.0`, targeted imports) of the classification of class-wide planar angle realizability for `4 ≤ N ≤ 6` and general-`N` structural theorems resolving the class-wide formulations of Conjectures 1 and 2 of Frederike Dümbgen, Majed El Helou, and Adam Scholefield (*Realizability of Planar Point Embeddings from Angle Measurements*, [arXiv:2005.04469v1](https://arxiv.org/abs/2005.04469); *ICASSP 2020*, `doi:10.1109/ICASSP40776.2020.9053903`, §4.4).

Companion page: https://mathdiscoveries.org/results/arxiv-2005-04469-realizability-of-planar-point-e-synthesis

> **Status & AI Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` will take place in the Palomar submission pipeline after submission.

## Scope

For non-degenerate planar point configurations (`N` pairwise distinct points in `ℝ²`, no three collinear), each configuration determines an angle vector `θ(P) ∈ (0, π)^M` (`M = N(N-1)(N-2)/2`) and a clockwise radial system; an equivalency class `E` is the set of all configurations sharing one radial system. In the class-wide formulation, linear constraints are the full affine hull `Λ(E) = aff R(E)` of the class angle image `R(E) = {θ(P) : P ∈ E}`, and nonlinear constraints `Σ` are all ordered four-point sine tests in `(0, π)^M`.

This package proves that for every `4 ≤ N ≤ 6` and every equivalency class `E`, class-wide Conjecture 1 (every `θ ∈ Λ(E) ∩ Σ` is planarly realizable) holds if and only if class-wide Conjecture 2 (`Λ(E) ∩ Σ = R(E)`) holds if and only if `E` is a single-chirotope class (its clockwise orders fix the orientation of every labelled triple). It also proves the separate `N = 3` result, general `N ≥ 4` sufficiency for single-chirotope classes and classes with hull size `≥ 4`, hub-sine irredundancy, one-edge-flip failure and parabola-chain families for all `N ≥ 4`, triangular single-chirotope insertion classes for all `N ≥ 6`, exact chirotope and class censuses at `N = 4, 5, 6`, failure of both conjectures for all `120` flip-free pinwheel classes at `N = 6`, and the length-array reformulation for all `N ≥ 3`.

Finite-sample linear estimation, single fixed-reference-sector subsets of linear constraints, and the classification of flip-free multi-chirotope classes for `N ≥ 7` are outside the scope of this formalization.

## Compared Theorems (`Challenge.lean` vs. `Solution.lean`)

All 18 compared theorems (`C1`–`C18`) are proved unconditionally in `Solution.lean` and the `PlanarAngleClass` library with zero external hypotheses, zero `sorry` outside `Challenge.lean` stubs (which intentionally hold 18 Palomar Comparator `sorry` placeholders), zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only across all 375 explicitly listed `#print axioms` queries in `PlanarAngleClass/Verify.lean`:

| Claim | Declaration | Summary |
|---|---|---|
| **C1** | `PlanarAngleClass.main_classification_4_to_6` | Theorem 17, Main classification (`4 ≤ N ≤ 6`): Conjecture 1 ⇔ Conjecture 2 ⇔ single-chirotope class. |
| **C2** | `PlanarAngleClass.theorem0_three_points` | Theorem 0 (`N = 3`): single class `E₃` with both chirotopes, `Λ(E₃) ∩ Σ = R(E₃)`, and both conjectures hold. |
| **C3** | `PlanarAngleClass.theorem1_single_chirotope` | Theorem 1 (`N ≥ 4`): single-chirotope sufficiency under `(S_χ)`, `(T)`, and `C(N-2, 2)` hub sine constraints, plus similarity uniqueness. |
| **C4** | `PlanarAngleClass.theorem1_prime_fixed_sign` | Theorem 2 (`N ≥ 4`): fixed-sign reconstruction for any alternating sign function `χ`, similarity uniqueness, and violation of `(S_χ)` on distinct chirotopes in multi-chirotope classes. |
| **C5** | `PlanarAngleClass.prop2_edge_rotations` | Proposition 5 (`N ≥ 4`): edge-rotation vectors lie in `T(E)` and witness irredundancy of each hub sine constraint within the hub family. |
| **C6** | `PlanarAngleClass.prop3_spatial_witness` | Proposition 4: any non-coplanar spatial witness `X` in `ℝ³` with `θ(X) ∈ Λ(E)` lies in `Λ(E) ∩ Σ`, is non-realizable, and refutes both conjectures for `E`. |
| **C7** | `PlanarAngleClass.theorem4_classification_N4` | Theorem 8 (`N = 4`): exact census (`14` chirotopes, `8` classes: `6` convex single-chirotope and `2` triangular four-chirotope `C⁺, C⁻`), rank/span of `Λ(C±)`, tetrahedron spatial witnesses, and regular-tetrahedron average. |
| **C8** | `PlanarAngleClass.theorem5_classification_N5` | Theorem 9 (`N = 5`): exact census (`264` chirotopes, `174` classes: `144` single-chirotope and `30` triangular four-chirotope in one `S₅` orbit), `Λ(E) = W_E` cut out by defining equations of coefficient rank `13`, so of dimension `17`, unit square pyramid witness, and equivalence with hull size `≥ 4`. |
| **C9** | `PlanarAngleClass.lemmaX_extreme_vertex` | Lemma 10: shared radial system plus agreement on triples incident to one vertex (or an extreme sector triple) forces equality of chirotopes. |
| **C10** | `PlanarAngleClass.theorem6_hull_ge_four` | Theorem 11 (`N ≥ 4`): hull size `≥ 4` implies single-chirotope and both conjectures already under the hub sine constraints. |
| **C11** | `PlanarAngleClass.prop7_N6_triangular_single` | Proposition 12 (`N = 6`): explicit integer configuration `P₆` is triangular and generates a single-chirotope class. |
| **C12** | `PlanarAngleClass.prop8_insertion_all_N_ge_6` | Proposition 13 (`N ≥ 6`): inserting `N - 6` points in general position strictly inside the hull triangle of `P₆` yields triangular single-chirotope classes for all `N ≥ 6`, with explicit `N = 7` witness `P₇`. |
| **C13** | `PlanarAngleClass.theorem9_one_edge_flip` | Theorem 6 (`N ≥ 4`): a one-edge-flip pair places face planes `F_{uvw}` in `T(E)`, admits non-realizable length perturbations converging to `θ(R)` (excluding one reflection value at `N = 4`), and refutes both conjectures. |
| **C14** | `PlanarAngleClass.prop10_parabola_chains` | Proposition 7 (`N ≥ 4`): explicit parabola-chain triangular classes `E_N` with at least `N - 1` distinct chirotopes. Consecutive configurations differ by one edge flip, so both conjectures fail for `E_N`. |
| **C15** | `PlanarAngleClass.theorem12_classification_N6` | Theorem 14 (`N = 6`): exact census (`11,904` chirotopes, `9,048` classes: `7,344`/`840`/`720`/`144` by size; `1,584` flip classes + `120` flip-free pinwheel orbit classes) and equivalence with single-chirotope. |
| **C16** | `PlanarAngleClass.theorem13_pinwheel_class` | Theorem 15 (`N = 6`, `E_pin`): exact chirotopes `χ₊, χ₋`, 38 equations of rank 34 defining the 26-dimensional affine hull `Λ(E_pin)` and rank-25 edge-rotation span with separating functional `ℓ`, `Δ` length-array witness with negative Cayley–Menger minors, explicit family of length arrays `d(t)` (`t > 2`; from the configuration `U(t)` with `d₂₃` replaced by `√(t² + 1)`), none Euclidean up to scale in any dimension, realizable angle vector `θ(D') ∉ R(E_pin)`, and, in each of the `120` orbit classes, transported witnesses (an existential length array with the block and Cayley–Menger properties, the relabelled `d(t)` and `D'`) refuting both conjectures. |
| **C17** | `PlanarAngleClass.theorem14_length_form` | Theorem 3 (`N ≥ 3`): length-array equivalence with `(T)` and all ordered sine tests, explicit sine-ratio reconstruction, planarity up to scale, and planar metric rigidity on subsets of size `≥ 4` with constant chirotope. |
| **C18** | `PlanarAngleClass.corollary11_summary` | Corollary 16: unified summary across `N = 3`, `N = 4, 5`, general `N ≥ 4`, `N ≥ 6` insertion, `N = 6` classification, and `N ≥ 3` length-array characterizations of Conjectures 1 and 2. |

## Architecture

- `Challenge.lean`: Self-contained Palomar specification defining the 83 project-local mathematical objects (plus `instFintypeSlot`) and the 18 theorem stubs (`C1`–`C18`).
- `Solution.lean`: Thin entry point re-exporting `PlanarAngleClass`.
- `PlanarAngleClass.lean`: Library root re-exporting all proof modules.
- `PlanarAngleClass/Defs.lean`: Core definitions matching `Challenge.lean` identically.
- `PlanarAngleClass/Basic.lean`: Geometric primitives, angle/chirotope identities, radial-system invariance, similarities, and reflection/relabelling lemmas.
- `PlanarAngleClass/CertHelpers.lean`: Pure-kernel rational/integer matrix rank, Cayley–Menger determinant, and exact arithmetic helper lemmas.
- `PlanarAngleClass/GeneralTheory.lean`: Proofs of **C2** (`theorem0_three_points`), **C3** (`theorem1_single_chirotope`), **C4** (`theorem1_prime_fixed_sign`), **C6** (`prop3_spatial_witness`), and **C17** (`theorem14_length_form`).
- `PlanarAngleClass/HullAndInsertion.lean`: Proofs of **C9** (`lemmaX_extreme_vertex`) and **C10** (`theorem6_hull_ge_four`).
- `PlanarAngleClass/EdgeRotations.lean`: Proofs of **C5** (`prop2_edge_rotations`), **C13** (`theorem9_one_edge_flip`), and **C14** (`prop10_parabola_chains`).
- `PlanarAngleClass/ClassN4.lean`: Exact `N = 4` classification and proof of **C7** (`theorem4_classification_N4`).
- `PlanarAngleClass/ClassN5.lean`: Exact `N = 5` classification and proof of **C8** (`theorem5_classification_N5`).
- `PlanarAngleClass/Pinwheel.lean`: Geometry of `E_pin` and proof of **C16** (`theorem13_pinwheel_class`).
- `PlanarAngleClass/ClassN6.lean`: Exact `N = 6` classification, triangular single-chirotope insertion, and proofs of **C1**, **C11**, **C12**, **C15**, and **C18**.
- `PlanarAngleClass/Sanity.lean`: All 9 exact outer-binder `∃ binders, True` hypothesis-satisfiability / binder-inhabitation witnesses (`*_hyp_sat`) for quantified compared theorems, 6 deeper inner premise-set witnesses (`*_inner_premise_set`), and affirmative and negative tests covering every testable definition in `Challenge.lean`.
- `PlanarAngleClass/Verify.lean`: Explicit `#check` and `#print axioms` audit: 375 `#print axioms` queries, namely the 18 compared theorems and 357 supporting theorems. Definitions such as `Slot` and `IsLengthArray` are not part of this count.

## Prior Work

- Frederike Dümbgen, Majed El Helou, and Adam Scholefield, *Realizability of Planar Point Embeddings from Angle Measurements*, [arXiv:2005.04469v1](https://arxiv.org/abs/2005.04469) (2020); *ICASSP 2020*, `doi:10.1109/ICASSP40776.2020.9053903`. Primary open-access source defining clockwise-order equivalency classes and posing Conjectures 1 and 2 (§4.4).
- Giuseppe Di Battista and Luca Vismara, *Angles of Planar Triangular Graphs*, *SIAM J. Discrete Math.* 9(3), 1996, `doi:10.1137/S0895480194264010` / `Zbl 0862.05033` (metadata and abstract checked during prior-work screening; full text not read).
- Liangming Chen, Ming Cao, and Chuanjiang Li, *Angle Rigidity and Its Usage to Stabilize Multiagent Formations in 2-D*, *IEEE Trans. Autom. Control* (2021) (metadata and abstract checked during prior-work screening; full text not read).
- Gangshan Jing, Changhuang Wan, and Ran Dai, *Angle-Based Sensor Network Localization*, [arXiv:1912.01665](https://arxiv.org/abs/1912.01665) (2021) (metadata and abstract checked during prior-work screening; full text not read).
- Huang, Jing, Zhao, and Song, *Equivalent Graphical Conditions for Angle Rigidity and Angle-Based Network Localization*, [arXiv:2611.02764](https://arxiv.org/abs/2611.02764) (2026) (metadata and abstract checked during prior-work screening; full text not read).
- Paul Balister, Béla Bollobás, Zoltán Füredi, Imre Leader, and Mark Walters, *Subtended Angles*, [arXiv:1502.07869](https://arxiv.org/abs/1502.07869) (2015) (metadata and abstract checked during prior-work screening; full text not read).
- Oswin Aichholzer, Franz Aurenhammer, and Hannes Krasser, *Enumerating Order Types for Small Point Sets with Applications*, *Order* 19(3), 2002, 265–281, `doi:10.1023/A:1021231927255` (metadata checked; full text not read). Standard enumeration of order types of small point sets.
- OEIS Foundation Inc., *OEIS A006247: Number of simple arrangements of n pseudolines / abstract order types*, [https://oeis.org/A006247](https://oeis.org/A006247).
- Luis Felipe Prieto-Martínez, *A Solution to Two Old Problems by Menger Concerning Angle Spaces*, *Mediterr. J. Math.* 19(4) (2022), Art. 194, `doi:10.1007/s00009-022-02092-5`; preprint [arXiv:2011.12152](https://arxiv.org/abs/2011.12152), version 3. For an angle space without collinear triples he shows when a compatible distance table exists, unique up to scale: for three points exactly when the triangle sum holds (Proposition 7(a)), for four or more exactly when every four-point subspace has one (Theorem 6), which triangle sums and sine identities test (Proposition 7(c)). The first and third statements of **C17** (the characterization and the uniqueness up to scale) are this result for angles in `(0, π)`, with our own proof. The planarity statement of C17 (the angles are realizable in the plane exactly when the distances are) is in the proof of his Theorem 9, which also states a planar test by unsigned angle sums at each vertex. The statements of C17 on classes are not in his paper. The full preprint was read; the journal PDF was not.

## Build and Verification

```bash
lake build PlanarAngleClass Challenge Solution
lake build PlanarAngleClass.Sanity PlanarAngleClass.Verify
```

## Prior work

For N ≥ 5, Aichholzer, Cardinal, Kusters, Langerman and Valtr (2014, https://doi.org/10.1007/978-3-319-13075-0_2 and 2016, https://doi.org/10.1142/S0218195916600037) established hull-size invariance, uniqueness for hull size at least four and the sharp N − 1 bound for triangular hulls. Proposition 7 realizes the known extremal count by explicit parabola chains and identifies consecutive one-edge flips. Theorem 11 gives an independent hull argument for the angle tests. At N = 4 the triangular classes have four chirotopes each.

The counts of realizable chirotopes in C7, C8 and C15 (14, 264 and 11,904 labelled chirotopes for N = 4, 5, 6) are labelled order-type counts; order types of small point sets were enumerated by Aichholzer, Aurenhammer and Krasser (2002, https://doi.org/10.1023/A:1021231927255). What is computed here is how those chirotopes split into radial-system fibres (the 8, 174 and 9,048 equivalency classes and their sizes) and the behaviour of the angle test on each class.

Aichholzer, Kusters, Mulzer, Pilz and Wettstein (2015, arXiv:1507.08080, https://arxiv.org/abs/1507.08080) give an algorithm for recovering the compatible order types. The angle test here asks for simultaneous realization of the measured angles.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
