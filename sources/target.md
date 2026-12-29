# For 4 ≤ N ≤ 6 the class-wide angle test is exact if and only if the clockwise orders determine every triple orientation

## 1. Published conjectures

F. Dümbgen, M. El Helou and A. Scholefield, [Realizability of Planar Point Embeddings from Angle Measurements](https://arxiv.org/pdf/2005.04469v1), ICASSP 2020, §4.4, verbatim from v1

> Conjecture 1. If both linear and non-linear constraints are satisfied, then the angle set θ is realizable.

> Conjecture 2. An angle set θ is realizable if and only if both linear and non-linear constraints are satisfied.

Definition 1 asks for one planar drawing realizing all labelled angles simultaneously. Section 3.1 excludes degenerate drawings and groups drawings by the clockwise cyclic order at every node. Sections 4.1 and 4.2 discuss geometric equations and equations learned from samples of that class. Section 4.3 prints K = C(N,4), with one equation per four-set. In the notation of (5) the equation is

 f(θ) = [sin θ_b(a,c) sin θ_c(a,d) sin θ_d(a,b)] / [sin θ_b(a,d) sin θ_c(a,b) sin θ_d(a,c)] − 1 = 0.

**Scope.** We study the class-wide formulation Λ(E) = aff R(E) with **all ordered** tests (5). This specifies the linear and nonlinear choices separately. Global realizability and realization in E are two different requirements. Neither finite training nor the choice of fixed reference sectors is part of this test.

## 2. Definitions

- N ≥ 3, labels V = {1, …, N}. A *configuration* is P = (p_1, …, p_N), p_i ∈ ℝ², pairwise distinct, with no three points collinear (the paper's non-degeneracy).
- *Slots and angle vector.* A slot is (i; {j,k}) with i, j, k distinct; there are M = N(N−1)(N−2)/2 slots. For points x_1, …, x_N in ℝ² or ℝ³, pairwise distinct with no three collinear, θ(x) ∈ ℝ^M has coordinate θ_i(j,k) = θ_i(k,j) = ∠(x_j − x_i, x_k − x_i) ∈ (0, π) at slot (i; {j,k}). A *spatial witness* is such a tuple X = (x_1, …, x_N) in ℝ³ whose points do not all lie in one plane. e_{i;jk} denotes the unit vector of ℝ^M at slot (i; {j,k}).
- *Realizable:* θ ∈ ℝ^M is realizable if θ = θ(Q) for some configuration Q in ℝ² (Definition 1).
- *Chirotope (order type):* χ_P(i,j,k) = sgn det(p_j − p_i, p_k − p_i) ∈ {+1, −1} for ordered triples of distinct labels. A chirotope is *realizable* if it is χ_P for some configuration P.
- *Radial system:* for each i, the cyclic clockwise order around p_i of the N − 1 rays from p_i to the other points. An *equivalency class* E is the nonempty set of all configurations with one given radial system (the paper's definition). R(E) = {θ(P) : P ∈ E}. The chirotopes *of* E are the chirotopes χ_P, P ∈ E; E is a *single-chirotope class* if it has exactly one.
- *Hull size* of a configuration: the number of its points that are vertices of its convex hull. A configuration or class is *triangular* if the hull size is 3 and *convex* if it is N.
- *Class-wide linear constraints.* Λ(E) = the set of θ ∈ ℝ^M satisfying every affine equation c·θ = b that holds for all vectors of R(E); equivalently Λ(E) = aff R(E), the affine hull of the whole class R(E). The *translation space* of Λ(E) is T(E) = {u − v : u, v ∈ Λ(E)}.
- *Sine tests.* For an injective assignment (a,b,c,d) of four labels to the corners, the *ordered sine test* is the equation f(θ) = 0 of eq. (5). Σ denotes the set of θ ∈ (0,π)^M satisfying (5) for every 4-subset of V and every one of its 24 corner assignments (for N = 3 there are none and Σ = (0,π)^M). The *hub sine constraint* H_{jk}, 3 ≤ j < k ≤ N, is (5) with (a,b,c,d) = (1,2,j,k); there are C(N−2,2) of them.
- *The class-wide test.* The test for the class E accepts θ iff θ ∈ Λ(E) ∩ Σ: the full-class affine hull intersected with all ordered sine tests. *Class-wide Conjecture 1 for E:* every θ ∈ Λ(E) ∩ Σ is realizable. *Class-wide Conjecture 2 for E:* Λ(E) ∩ Σ = R(E).
- *Alternating sign function:* a map χ from ordered triples of distinct labels to {+1, −1} with χ(σ(i,j,k)) = sgn(σ) χ(i,j,k) for every permutation σ of the three entries. Every chirotope is one; an alternating sign function need not be realizable.
- *Relations (S_χ) and (T)* for an alternating sign function χ: for distinct i, j, k, l,
  (S_χ) χ(i,j,k) θ_i(j,k) + χ(i,k,l) θ_i(k,l) + χ(i,l,j) θ_i(l,j) = 2π ε, where ε = +1 if the three signs are all +1, ε = −1 if they are all −1, and ε = 0 otherwise;
  (T) θ_i(j,k) + θ_j(i,k) + θ_k(i,j) = π for distinct i, j, k.
- *Edge-rotation vector.* For a chirotope χ and an unordered edge {a,b} with a ≠ b, δ^{ab}(χ) ∈ ℝ^M has coordinate χ(a,x,b) at slot (a; {x,b}), coordinate χ(b,x,a) at slot (b; {x,a}), for every x ∉ {a,b}, and 0 at all other slots.
- *One-edge flip.* Two chirotopes χ, χ′ on V *differ by a flip of the edge {u,v}* if χ′(x,y,z) = −χ(x,y,z) for every triple {x,y,z} ⊇ {u,v} and χ′(x,y,z) = χ(x,y,z) for every other triple.
- *Face plane.* For distinct u, v, w, F_{uvw} = {y ∈ ℝ^M : y is supported on the three slots (u; {v,w}), (v; {u,w}), (w; {u,v}) and its three coordinates sum to 0}, a 2-dimensional subspace.
- *Relabelling.* For a permutation π of V, the configuration Q = πP has q_{π(a)} = p_a.

- *Kawasaki relation.* For three disjoint pairs A = {a_0,a_1}, B = {b_0,b_1}, C = {c_0,c_1} of labels and a node x in one pair, with the other two pairs written {y_0,y_1}, {z_0,z_1}, the Kawasaki relation at x is θ_x(y_0,z_0) − θ_x(y_0,z_1) + θ_x(y_1,z_1) − θ_x(y_1,z_0) = 0. A chirotope χ has *constant transversal sign* for (A,B,C) if χ(a,b,c) is the same for all a ∈ A, b ∈ B, c ∈ C.
- *Angle vector of a length array.* A *length array* is d = (d_{xy})_{x,y ∈ V} with d_{xx} = 0 for every x ∈ V and d_{xy} = d_{yx} > 0 for x ≠ y in V (positivity is required only off the diagonal), satisfying the strict triangle inequalities d_{xy} < d_{xz} + d_{yz} for all distinct x, y, z. Its angle vector θ(d) ∈ (0,π)^M has coordinate θ_i(j,k) = the angle at i of the triangle with side lengths d_{ij}, d_{ik}, d_{jk} (law of cosines). d is *planar up to scale* if there are λ > 0 and a configuration Q with |q_x q_y| = λ d_{xy} for all x ≠ y. For four labels w, x, y, z, CM_{wxyz}(d) is the Cayley–Menger determinant det [[0,1,1,1,1],[1,0,d²_{wx},d²_{wy},d²_{wz}],[1,d²_{xw},0,d²_{xy},d²_{xz}],[1,d²_{yw},d²_{yx},0,d²_{yz}],[1,d²_{zw},d²_{zx},d²_{zy},0]].

**Separate choices of linear constraints.**

(i) *Finite training.* For T ≥ 1 samples θ^(t) ∈ R(E), let Θ have rows (θ^(t),−1) as in (4). The equations given by a full basis of ker Θ have solution set aff{θ^(t)} ⊆ Λ(E). Equality with Λ(E) holds exactly when the sample includes dim Λ(E) + 1 affinely independent vectors. A prescribed count L of right singular vectors supplies a basis of ker Θ only when L equals its nullity and the vectors span the zero singular subspace.

(ii) *Fixed signed sectors.* The equations (S_χ) encode the split or full turn for each triple of rays at a node, using one prescribed sign function χ. They are a geometric interpretation of §4.1. The upper summation index k+ℓ printed there would include θ_n(3,4) at N = 4, k = 1, ℓ = 2, with only three outgoing rays indexed. We use (S_χ) explicitly. At N = 3 there are no such rows. At N ≥ 4, a reference χ in a class containing several chirotopes imposes some rows that fail elsewhere in that class (Theorem 1′(c)).

## 3. Claims

**Main classification.** For every integer 4 ≤ N ≤ 6 and every equivalency class E, the following are equivalent.

1. Every vector in Λ(E) ∩ Σ is realizable in the plane.
2. Λ(E) ∩ Σ = R(E).
3. For every ordered triple of distinct labels, its orientation is constant on E.

Here Λ(E) = aff R(E), and Σ requires all ordered tests (5) in the open angle cube. The three-label case is separate.

**Theorem 0 (N = 3).** All configurations form one equivalency class E_3, which contains both chirotopes (a triangle and its mirror image). Λ(E_3) is the plane of the single relation (T), Σ = (0,π)³, and Λ(E_3) ∩ Σ = R(E_3) = {θ ∈ (0,π)³ : θ_1(2,3) + θ_2(1,3) + θ_3(1,2) = π}. So class-wide Conjectures 1 and 2 hold at N = 3.

**Theorem 1 (single chirotope ⇒ both conjectures, all N ≥ 4).** Let N ≥ 4 and let E be a single-chirotope class with chirotope χ.

(a) Λ(E) ∩ Σ = R(E); so class-wide Conjectures 1 and 2 hold for E.

(b) Stronger: if θ ∈ (0,π)^M satisfies every relation (S_χ) and (T) (in particular, if θ ∈ Λ(E)) and the C(N−2,2) hub sine constraints, then θ = θ(P) for a configuration P ∈ E with χ_P = χ.

(c) For such θ, the configurations Q with θ(Q) = θ are exactly the images of P under similarities of the plane; those lying in E are exactly the images under orientation-preserving similarities.

**Theorem 1′ (fixed-sign reconstruction, all N ≥ 4).** Let N ≥ 4 and let χ be any alternating sign function on V (not assumed realizable).

(a) If θ ∈ (0,π)^M satisfies every relation (S_χ), every relation (T) and the C(N−2,2) hub sine constraints, then θ = θ(P) for a configuration P with χ_P = χ. In particular χ is a realizable chirotope.

(b) For such θ, the configurations Q with θ(Q) = θ are exactly the images of P under similarities of the plane. Those of orientation-preserving similarities have chirotope χ and lie in the equivalency class of P; those of orientation-reversing similarities have chirotope −χ, whose radial system differs from that of χ, so they lie in a different class.

(c) Let E be an equivalency class with at least two chirotopes, χ a chirotope of E, and P′ ∈ E with χ_{P′} ≠ χ. Then θ(P′) violates at least one relation (S_χ).

**Proposition 2 (formal edge rotations; irredundancy within the hub family).** Let N ≥ 4, let E be any equivalency class (with one or several chirotopes), P ∈ E, χ = χ_P.

(a) For all distinct labels a, b, the vector δ^{ab}(χ) lies in T(E); so θ(P) + t δ^{ab}(χ) ∈ Λ(E) for every t ∈ ℝ.

(b) Let 3 ≤ j < k ≤ N, δ = δ^{jk}(χ), and τ = min over the slots s with δ_s ≠ 0 of min(θ_s(P), π − θ_s(P)). For every t with 0 < |t| < τ, the vector θ′ = θ(P) + tδ lies in Λ(E) ∩ (0,π)^M, satisfies every relation (S_χ) and (T) and every hub sine constraint H_{j′k′} with (j′,k′) ≠ (j,k), violates H_{jk}, and is not realizable. (τ is a sufficient symmetric margin for these conclusions; nothing is asserted for |t| ≥ τ.)

(c) Consequently none of the C(N−2,2) hub sine constraints can be omitted from the hypotheses of Theorem 1(b), in either of its forms (relations (S_χ) + (T), or Λ(E)). This concerns the hub family only; it does not say that other sine constraints cannot replace a hub constraint.

**Proposition 3 (spatial witnesses).** Let E be an equivalency class and X a spatial witness with θ(X) ∈ Λ(E). Then θ(X) ∈ Λ(E) ∩ Σ and θ(X) is not realizable; so class-wide Conjectures 1 and 2 fail for E.

**Theorem 4 (exact classification at N = 4).** There are exactly 14 realizable chirotopes of labelled 4-point configurations and exactly 8 equivalency classes. Six classes are convex and each is a single-chirotope class; class-wide Conjectures 1 and 2 hold for each of them. The other two classes, C+ and its mirror image C−, are triangular, each contains exactly 4 chirotopes, and:

(a) Λ(C+) = Λ(C−) = the set of θ ∈ ℝ^12 satisfying the four triangle relations (T), an affine subspace of dimension 8. In particular dim T(C±) = 8, and T(C±) is spanned by the 24 edge-rotation vectors δ^{ab}(χ), χ a chirotope of the class;

(b) for every spatial witness X of 4 points (every non-degenerate tetrahedron), θ(X) ∈ Λ(C±) ∩ Σ and θ(X) is not realizable; for the regular tetrahedron θ(X) = θ*, the vector with all 12 coordinates equal to π/3;

(c) θ* is also the average of the angle vectors of four members of C+ (and of four members of C−).

So class-wide Conjectures 1 and 2 fail for C+ and C−. Here C+ is the class of the configuration ((0,0), (0,1), (√3/2, −1/2), (−√3/2, −1/2)).

**Theorem 5 (exact classification at N = 5).**

(a) There are exactly 264 realizable chirotopes of labelled 5-point configurations and exactly 174 equivalency classes. Exactly 144 classes are single-chirotope classes: 120 of them have hull size 4 and 24 have hull size 5. The remaining 30 classes each contain exactly 4 chirotopes, and every member of each of them is triangular.

(b) For each of the 30 four-chirotope classes E there is a unique label m such that the four triples not containing m have the same sign in all 4 chirotopes of E, while each of the six triples containing m takes both signs within E; the restriction χ_B of the chirotopes of E to B = V ∖ {m} is a convex chirotope. The map E ↦ (m, χ_B) is a bijection from the 30 classes onto the 5 × 6 pairs (label, convex chirotope on the other four labels), and the 30 classes form one orbit under relabelling.

(c) For each such E, Λ(E) = W_E, where W_E is the set of θ ∈ ℝ^30 satisfying the ten triangle relations (T) and, for each a ∈ B, the relation (S_{χ_B}) at node a with the triple B ∖ {a}. The 14 defining equations have rank 13, so dim Λ(E) = 17, and T(E) is spanned by the 40 edge-rotation vectors δ^{ab}(χ), χ a chirotope of E.

(d) Let X_E be the square pyramid in ℝ³ whose base is the unit square with vertices (0,0,0), (1,0,0), (1,1,0), (0,1,0), labelled by B so that the planar chirotope of the base equals χ_B, and whose apex, labelled m, is (1/2, 1/2, 1/√2) (all eight edges have length 1). Then X_E is a spatial witness, θ(X_E) ∈ Λ(E) ∩ Σ, and θ(X_E) is not realizable. Its 30 coordinates are: π/2 six times (the four right angles of the base square, and the two angles at the apex between opposite base vertices); π/4 twelve times (at each base vertex, the two angles between a base side and the base diagonal, and the angle between the base diagonal and the edge to the apex); π/3 twelve times (the four equilateral lateral faces). The all-π/3 vector does not lie in Λ(E).

(e) Hence at N = 5, for every equivalency class E the following are equivalent: class-wide Conjecture 1 holds for E; class-wide Conjecture 2 holds for E; E is a single-chirotope class; the members of E have hull size at least 4.

Representative (labels 1–5, signs of χ(1,2,3), χ(1,2,4), χ(1,2,5), χ(1,3,4), χ(1,3,5), χ(1,4,5), χ(2,3,4), χ(2,3,5), χ(2,4,5), χ(3,4,5)): the class E_0 of P_0 = ((0,0), (4,0), (3,1), (1,1), (2,3)) has m = 5, χ_B the counterclockwise convex chirotope on B = {1,2,3,4} (all four signs +1), and the 4 chirotopes, in this order, (+,+,−,+,−,−,+,−,−,−), (+,+,−,+,−,+,+,−,+,+), (+,+,−,+,+,+,+,+,+,−), (+,+,+,+,+,+,+,−,−,−).

**Lemma X (extreme vertex).** Let P and Q be configurations with the same radial system, and let A, B, C be distinct labels.

(a) If χ_Q(A,x,y) = χ_P(A,x,y) for all distinct labels x, y ≠ A, then χ_Q = χ_P.

(b) If, in P, every point p_x with x ∉ {A,B,C} lies in the open angular sector at p_A bounded by the rays to p_B and p_C (of opening θ_A(B,C) < π), and χ_Q(A,B,C) = χ_P(A,B,C), then χ_Q = χ_P.

**Theorem 6 (hull at least 4, all N ≥ 4, unconditional).** If an equivalency class E contains a configuration of hull size at least 4, then E is a single-chirotope class (so all its members have that hull size), and class-wide Conjectures 1 and 2 hold for E, already with the hub sine constraints in place of Σ as in Theorem 1(b). Consequently every class for which class-wide Conjecture 1 fails is triangular.

**Proposition 7 (N = 6: a triangular single-chirotope class).** The configuration P6 = ((−8,11), (−12,21), (10,−3), (24,−7), (3,−28), (7,6)) is triangular, and its equivalency class is a single-chirotope class.

**Proposition 8 (insertion: triangular single-chirotope classes for every N ≥ 6).** Let N ≥ 6 and let P_N consist of P6 (labels 1–6) together with N − 6 further points strictly inside the triangle spanned by the three hull vertices of P6, chosen so that no three of the N points are collinear. Then P_N is triangular and its class is a single-chirotope class; so class-wide Conjectures 1 and 2 hold for it. For example P6 together with (5, −1) as label 7 is such a configuration for N = 7.

**Theorem 9 (one-edge flip ⇒ failure, all N ≥ 4).** Let N ≥ 4 and let E be an equivalency class containing configurations P, P′ whose chirotopes χ = χ_P and χ′ = χ_{P′} differ by a flip of the edge {u,v}.

(a) For every w ∉ {u,v}: δ^{uw}(χ) − δ^{uw}(χ′) = 2χ(u,v,w) (e_{u;vw} − e_{w;uv}) and δ^{vw}(χ) − δ^{vw}(χ′) = 2χ(v,u,w) (e_{v;uw} − e_{w;uv}). Hence F_{uvw} ⊆ T(E) for every w ∉ {u,v}.

(b) Let R ∈ E with distances d_{xy} = |r_x r_y|, and put ε_0 = min over w ∉ {u,v} of min(d_{uw} + d_{vw} − d_{uv}, d_{uv} − |d_{uw} − d_{vw}|) > 0. For |ε| < ε_0 let d^ε agree with d except d^ε_{uv} = d_{uv} + ε, and let θ^ε ∈ ℝ^M be given by the law of cosines: θ^ε_i(j,k) is the angle at i of a triangle with side lengths d^ε_{ij}, d^ε_{ik}, d^ε_{jk}. Then θ^ε ∈ Λ(E) ∩ Σ for every |ε| < ε_0, and θ^ε → θ(R) as ε → 0.

(c) If N ≥ 5, θ^ε is not realizable for every ε with 0 < |ε| < ε_0. If N = 4, the same holds for every such ε other than ε* = |r_u ρ(r_v)| − |r_u r_v|, where ρ is the reflection in the line through the two points r_x, x ∉ {u,v}; this excluded value satisfies ε* ≠ 0 (nothing is claimed about θ^{ε*}).

Consequently class-wide Conjectures 1 and 2 fail for E, and every point of R(E) is a limit of non-realizable points of Λ(E) ∩ Σ.

**Proposition 10 (parabola chains: failing triangular classes for every N ≥ 4).** Let m = N − 1 ≥ 3, b_s = (2s, 4s²) for 0 ≤ s < m, and a = (1, −10m²). For a cut c ∈ {0, …, m−1} let Q^(c) be the configuration with label t + 1 at b_{(t−c) mod m} for 0 ≤ t < m, and label N at a. Then:

(a) every Q^(c) is a triangular configuration (hull vertices a, b_0, b_{m−1});

(b) all m configurations Q^(0), …, Q^(m−1) lie in one equivalency class E_N, and their m chirotopes are distinct;

(c) for 0 ≤ c < m − 1 the chirotopes of Q^(c) and Q^(c+1) differ by a flip of the edge {c+1, N}.

Hence, by Theorem 9, class-wide Conjectures 1 and 2 fail for the triangular class E_N, for every N ≥ 4. E_4 is C+ or C−, and E_5 is one of the 30 four-chirotope classes of Theorem 5.

**Theorem 12 (exact classification at N = 6; computer-assisted, exact arithmetic).**

(a) There are exactly 11904 realizable chirotopes of labelled 6-point configurations and exactly 9048 equivalency classes: 7344 single-chirotope classes, 840 classes with 2 chirotopes, 720 with 3 and 144 with 5.

(b) Of the 1704 multi-chirotope classes, exactly 1584 contain two members whose chirotopes differ by a one-edge flip. The remaining 120 classes have exactly two chirotopes each, contain no one-edge-flip pair, and form a single orbit under relabelling and reflection, namely the orbit of the class E_pin of Theorem 13.

(c) Hence at N = 6, for every equivalency class E the following are equivalent: class-wide Conjecture 1 holds for E; class-wide Conjecture 2 holds for E; E is a single-chirotope class.

**Theorem 13 (the flip-free two-chirotope class at N = 6).** Let A = {1,6}, B = {2,3}, C = {4,5}; the *blocks* are A∪B = {1,2,3,6}, B∪C = {2,3,4,5} and C∪A = {1,4,5,6}; a *transversal triple* has one label in each of A, B, C. Let

 P₊ = ((3,1), (−2,4), (−3,5), (−6,−5), (−4,−1), (6,1)),  P₋ = ((−1,−5), (−6,1), (−1,0), (5,4), (6,5), (1,−1)).

(o) P₊ and P₋ are configurations lying in one equivalency class E_pin, and the chirotopes of E_pin are exactly χ₊ = χ_{P₊} and χ₋ = χ_{P₋}. Listing signs on the triples 123, 124, 125, 126, 134, 135, 136, 145, 146, 156, 234, 235, 236, 245, 246, 256, 345, 346, 356, 456 in this order,
 χ₊ = (−,+,+,−,+,+,−,−,+,+,+,+,−,+,+,+,+,+,+,−),
 χ₋ = (−,−,−,−,−,−,−,−,+,+,+,+,−,+,−,−,+,−,−,−).
They differ exactly on the 8 transversal triples, with χ₊(a,b,c) = +1 and χ₋(a,b,c) = −1 for all a ∈ A, b ∈ B, c ∈ C. In particular they do not differ by a one-edge flip, and they agree on every triple inside a block; χ_E denotes this common restriction to the blocks. Both displayed configurations are triangular (hull vertices 3, 4, 6 for P₊ and 1, 2, 5 for P₋).

(a) Λ(E_pin) is the solution set of the following 38 affine equations: the 20 relations (T); for each block and each node i of the block, the relation (S_{χ_E}) at i with the three other labels of the block (12 relations); and the Kawasaki relation for (A,B,C) at each of the 6 nodes. These 38 equations are consistent and have rank 34, so dim Λ(E_pin) = 26. There are 30 indexed edge rotations in 60 coordinates, one δ^{ab}(χ) per unordered edge {a,b} for each χ ∈ {χ₊, χ₋}. Exactly 27 vectors are distinct. The only coincidences are between the two chirotopes at edges 16, 23 and 45. The span of all 30 indexed vectors in T(E_pin) has dimension 25. The linear form

 ℓ(θ) = θ_4(1,5) + θ_4(2,5) − θ_1(2,6) − θ_1(4,6) − θ_2(1,3) − θ_2(3,4)

vanishes on all of them, while ℓ(θ(P)) = −3π for every configuration P with χ_P = χ₊ and ℓ(θ(P)) = π for every configuration P with χ_P = χ₋.

(b) *Class-wide Conjecture 1 fails for E_pin.* Let Δ = ((3,1), (−5,4), (−11,5), (−14,−9), (−6,2), (6,0)). There are positive numbers a*, b*, c* with

 15807105787/5000000000 ≤ a* ≤ 1264568463/400000000

such that the array d with d_{xx} = 0 for every x, d_{xy} = |Δ_x Δ_y| whenever x and y lie in different pairs among A, B, C, and d_{16} = a*, d_{23} = b*, d_{45} = c*, has these properties: d is a length array; for each block S there is a configuration on the labels S with chirotope χ_E restricted to S whose distances are d_{xy}, x, y ∈ S; θ(d) ∈ Λ(E_pin) ∩ Σ; and CM_{2346}(d) < 0, CM_{1234}(d) < 0. Consequently θ(d) is not realizable.

(b′) *Explicit family.* For every real t > 2 set

 U(t) = ((−3,−3), (0,t), (0,−1), (2,−2), (3,−3), (−2,−2)).

Let d(t) agree with its distances except that d_{23}(t) = √(t² + 1). Then d(t) is a length array, θ(d(t)) ∈ Λ(E_pin) ∩ Σ and no positive multiple of d(t) is a Euclidean distance array in any dimension. The angle vectors are pairwise distinct as t varies and none is realizable.

(c) *A globally realizable vector outside the class image.* D′ = ((3,1), (−1,−2), (−4,−3), (1,−4), (4,−2), (−2,1)) is a configuration with χ_{D′} ∉ {χ₊, χ₋} and −χ_{D′} ∉ {χ₊, χ₋}. Its angle vector θ(D′) lies in Λ(E_pin) ∩ Σ and is realizable, but θ(D′) ∉ R(E_pin).

(d) Let E′ be one of the 120 classes of Theorem 12(b), the image of E_pin under a relabelling π, possibly followed by reflection. Then (o), (a), (b′) and (c) hold for E′ with the transformed configurations P₊, P₋, D′, the transformed arrays d(t) and the transformed functional ℓ. Part (b) holds for E′ with the relabelled array: a*, b*, c* in (b), with the bounds on a* stated there, can be chosen once for all E′, π and reflections so that, for the resulting array d of (b), the array d′ with d′_{π(x)π(y)} = d_{xy} has the following properties. It equals a*, b*, c* at the images under π of the pairs {1,6}, {2,3}, {4,5}, and |Δ_x Δ_y| at the image of every other pair {x,y}. It is a length array, each relabelled block π(S) is realized with the chirotope of the transformed P₊ restricted to it and the distances of d′, θ(d′) ∈ Λ(E′) ∩ Σ, CM_{π(2)π(3)π(4)π(6)}(d′) < 0 and CM_{π(1)π(2)π(3)π(4)}(d′) < 0, and θ(d′) is not realizable. Class-wide Conjectures 1 and 2 fail for each E′.

**Theorem 14 (length form of the test, all N ≥ 3).**

(a) For θ ∈ (0,π)^M the following are equivalent: θ satisfies every relation (T) and every ordered sine test (5); θ = θ(d) for a length array d. The array d is unique up to a positive factor, and one choice is: with r(i;j,k) := sin θ_k(i,j) / sin θ_j(i,k), put d_{xx} = 0 for every x, d_{12} = d_{21} = 1, d_{1j} = d_{j1} = r(1;j,2) for j ≥ 3, and d_{jk} = d_{1j} r(j;k,1) for distinct j, k ≥ 2.

(b) For a length array d, θ(d) is realizable iff d is planar up to scale.

(c) For every equivalency class E, Λ(E) ∩ Σ = {θ(d) : d a length array with θ(d) ∈ Λ(E)}. So class-wide Conjecture 1 holds for E iff every length array d with θ(d) ∈ Λ(E) is planar up to scale.

(d) Let E be an equivalency class, S ⊆ V with |S| ≥ 4, and suppose all chirotopes of E agree on the triples inside S, with common restriction χ_S. Then for every length array d with θ(d) ∈ Λ(E), the restriction of d to S is the distance array, up to a positive factor, of a configuration on the labels S with chirotope χ_S.

**Corollary 11 (classification for 4 ≤ N ≤ 6 and results for general N).**

(a) N = 3: both conjectures hold (Theorem 0).

(b) N = 4 and N = 5: for every class E, class-wide Conjecture 1 holds ⇔ class-wide Conjecture 2 holds ⇔ E is a single-chirotope class ⇔ the members of E have hull size at least 4 (Theorems 4, 5). Moreover every multi-chirotope class at N = 4, 5 contains two members whose chirotopes differ by a one-edge flip, so Theorem 9 applies to each of them. At N = 6 this is no longer so: the 120 classes of Theorem 12(b) contain no such pair.

(c) Every N ≥ 4: hull size at least 4 ⇒ single chirotope ⇒ both conjectures hold (Theorems 1, 6); a class containing a one-edge-flip pair fails both (Theorem 9); failing triangular classes exist (Proposition 10).

(d) Every N ≥ 6: triangular single-chirotope classes exist and both conjectures hold for them (Propositions 7, 8). So for N ≥ 6 the hull size alone no longer decides the conjectures.

(e) N = 6: for every class E, class-wide Conjecture 1 holds ⇔ class-wide Conjecture 2 holds ⇔ E is a single-chirotope class (Theorem 12). Every multi-chirotope class fails, either through a one-edge flip (Theorem 9) or, for the 120 classes without one, through Theorem 13.

(f) For every N ≥ 3 and every E, consider all length arrays d with θ(d) ∈ Λ(E). Class-wide Conjecture 1 holds for E exactly when every such d is planar up to scale. Class-wide Conjecture 2 holds for E exactly when every such d is planar up to scale **with a drawing in E**. The classification by a single chirotope in (b) and (e) is restricted to 4 ≤ N ≤ 6. No classification of all classes for N ≥ 7 is asserted.
