# Proof

> This package omits the external scripts described here.

Notation and definitions are those of `target.md`. Configurations are labelled and pairwise distinct, with no three points collinear. The other notation:
- θ(·) is the angle vector and χ_P the chirotope.
- E is an equivalency class (a fixed radial system), Λ(E) = aff R(E), and T(E) is its translation space.
- Σ is the set of θ ∈ (0,π)^M satisfying all ordered sine tests (5).
- H_{jk} is the hub sine constraint, (5) with (a,b,c,d) = (1,2,j,k).

The finite facts are checked in the archived Lean Solution (`PlanarAngleClass`), in pure-kernel Lean with exact integer and rational arithmetic. Where this text names a Lean module or theorem, that check is the basis of the step. Every rank used below is exact: it comes from an exact integer inverse certificate in Lean. The enclosure of Theorem 13(b) is checked in Lean with exact rational interval arithmetic and no floating point. A separate Python script, the external script in the mathdisc repository, is not part of this package. It recomputes many of the same facts by other routes as an external consistency check, and no step of the proof depends on it. It uses 0-based labels: label i there is label i+1 here. §8 lists the Lean checks and the sections of that script.

The classification for 4 ≤ N ≤ 6 has two parts. A single chirotope gives signed equations for reconstruction (§3). When signs vary, a flip of one edge permits a perturbation of its length (§12). At six labels the 120 remaining ambiguous classes require a different argument. In §16 the affine hull splits the constraints into equations on three four-point blocks and equations on triples meeting all three pairs. This allows incompatible distances even though each block is planar. The explicit family in §16(b′) proves this independently of the interval calculation in §16(b).

## 1. Lemmas

**Directions and signed angles.** For points p_i ≠ p_j in ℝ², let φ_ij ∈ ℝ/2πℤ be the direction of p_j − p_i. For distinct i, j, k let α_i(j,k) be the representative of φ_ik − φ_ij in (−π, π]. Write D_{ijk} = det(p_j − p_i, p_k − p_i).

**Lemma 0.** If x ∈ (−π,π) ∖ {0}, y ∈ (−π,π] and x ≡ y (mod 2π), then x = y.

*Proof.* x − y ∈ (−2π, 2π) is a multiple of 2π, so it is 0. ∎

**Lemma 1 (signed form; the relations (S_χ) and (T)).** For a configuration P and distinct i, j, k, α_i(j,k) = χ_P(i,j,k) θ_i(j,k), and α_i(j,k) ∉ {0, π}. For distinct i, j, k, l the relation (S_χ) holds with χ = χ_P, and (T) holds for distinct i, j, k.

*Proof.* The unsigned angle between the rays is |α_i(j,k)|, and sin α_i(j,k) has the sign of D_{ijk}. Non-collinearity gives α ∉ {0, π}, so α_i(j,k) = χ(i,j,k) θ_i(j,k). The three signed angles in (S_χ) sum to (φ_ik − φ_ij) + (φ_il − φ_ik) + (φ_ij − φ_il) ≡ 0 (mod 2π). Each lies in (−π, π), so the sum is −2π, 0 or 2π.
- If all three signs are +1, the sum lies in (0, 3π), hence equals 2π.
- If all three are −1, it equals −2π.
- With two +1 and one −1, the sum lies in (−π, 2π), hence is 0.
- With two −1 and one +1, it lies in (−2π, π), hence is 0.

(T) is the angle sum of the non-degenerate triangle p_i p_j p_k. ∎

The coefficients and right-hand side of (S_χ) at node i with the triple (j,k,l) depend only on the three signs χ(i,j,k), χ(i,k,l), χ(i,l,j). Hence that relation holds on θ(P) for every configuration P whose chirotope has these three signs. In particular, (S_χ) and (T) hold on θ(P) for every P with χ_P = χ.

**Lemma 2 (majority rule; the radial system is a function of the chirotope).** Let P be a configuration and i, j, k, l distinct. The rays from p_i to p_j, p_k, p_l are in counterclockwise cyclic order (j, k, l) iff at least two of χ(i,j,k), χ(i,k,l), χ(i,l,j) equal +1. Consequently:
- the radial system of P is determined by χ_P;
- configurations with equal chirotopes lie in the same equivalency class;
- every equivalency class is a union of chirotope fibres.

*Proof.* Let g_1, g_2, g_3 ∈ (0, 2π) be the counterclockwise turning angles from ray j to ray k, from k to l, and from l to j. Then χ(i,j,k) = +1 iff g_1 < π, and likewise for g_2 and g_3. No gap equals π, by non-collinearity. The sum g_1 + g_2 + g_3 is 2π if the counterclockwise cyclic order is (j,k,l), and 4π if it is (j,l,k).
- In the first case at most one g_t exceeds π, so at least two signs are +1.
- In the second case, if two of the g_t were at most π, the third would be at least 2π, which is impossible. So at least two exceed π, and at least two signs are −1.

The cyclic order of N − 1 rays is determined by the cyclic orders of all its triples, and clockwise and counterclockwise orders determine each other. ∎

**Lemma 2′ (reversal).** For N ≥ 4 and any chirotope χ, the radial system of −χ is the reverse of that of χ, and the two differ.

*Proof.* By Lemma 2, the indicator "rays j, k, l counterclockwise around i" is the majority sign of (χ(i,j,k), χ(i,k,l), χ(i,l,j)), and this negates under χ ↦ −χ. With N ≥ 4 some node has three other labels, and a cyclic order of three rays differs from its reverse. ∎

**Lemma 2″ (hull size from the chirotope).** In a configuration, p_i is not a vertex of the convex hull iff there are pairwise distinct labels a, b, d ∉ {i} with χ(a,b,i) = χ(b,d,i) = χ(d,a,i).

*Proof.* With no three collinear, p_i is not a hull vertex iff it lies in the interior of a triangle of three other points (Carathéodory's theorem in the plane, plus non-collinearity). The sign condition says exactly that p_i lies on the same side of the three directed edges of the triangle abd, that is, in its interior. ∎

**Lemma 3 (Proposition 1 for the sine tests, in ℝ² or ℝ³).** Let x_1, …, x_N ∈ ℝ² or ℝ³ be pairwise distinct with no three collinear. Then θ(x) satisfies (5) for every injective corner assignment (a,b,c,d).

*Proof.* By the law of sines in the non-degenerate triangle x_a x_b x_c, which holds in any Euclidean space, |x_a x_b| / |x_a x_c| = sin θ_c(a,b) / sin θ_b(a,c). Multiplying the three such identities for (b,c), (c,d), (d,b) gives

 1 = [sin θ_c(a,b) sin θ_d(a,c) sin θ_b(a,d)] / [sin θ_b(a,c) sin θ_c(a,d) sin θ_d(a,b)],

whose reciprocal is f(θ) + 1 in (5). The same computation shows that if θ ∈ (0,π)^M is defined from any positive numbers d_{xy} = d_{yx} by giving each slot (i;{j,k}) the angle at i of a triangle with sides d_{ij}, d_{ik}, d_{jk}, with every such triple satisfying the strict triangle inequalities, then θ satisfies every ordered sine test. ∎

In Lean (`Basic.lean`) the abstract form is `IsLengthArray.mem_SineSet`. The planar case is `IsConfig.mem_SineSet`. The case of ℝ³, which includes coplanar tuples, is `angleVec3_satisfiesT_and_mem_SineSet`.

**Lemma 4 (law-of-sines chain).** Let x be an N-tuple in ℝ² or ℝ³, pairwise distinct with no three collinear. Let d be either the distances of another such tuple or an abstract positive symmetric array as in the last sentence of Lemma 3. Let θ(x) equal the angle vector of d. Then there is λ > 0 with |x_a x_b| = λ d_{ab} for all a ≠ b.

*Proof.* For distinct i, j, k, the law of sines (for x, and for the triangle with sides from d) gives |x_i x_j| / |x_i x_k| = sin θ_k(i,j) / sin θ_j(i,k) = d_{ij} / d_{ik}. So λ_{ij} := |x_i x_j| / d_{ij} satisfies λ_{ij} = λ_{ik} whenever two pairs share a label. Any two pairs are joined by a chain ({i,j}, {i,k}, {k,l}) of pairs sharing a label, so λ_{ij} = λ is constant. ∎

In Lean this is `law_of_sines_chain` for two arrays and `dist3_eq_smul_of_angleVec3_eq` for a tuple in ℝ³.

**Lemma 5 (rigidity).** If two tuples of points in ℝ² have equal distance matrices and contain three non-collinear points, then an isometry of the plane maps one onto the other. A point of ℝ² is determined by its distances to three non-collinear points. It is determined up to reflection in the line through two distinct points by its distances to those two points.

*Proof.* Two circles with distinct centres meet in at most two points, symmetric about the line of the centres. A third non-collinear centre separates them. For the first claim, take the isometry matching three non-collinear points; every other point is then determined by its distances to them. ∎

In Lean the three statements are `planar_rigidity_of_triangle` (for distances with a common ratio λ > 0; the case λ = 1 is the isometry statement), `pt2_eq_of_dist2_eq_three` and `pt2_eq_or_reflect_of_dist2_eq_two`.

**Relabelling.** For a permutation π of V, let π_* : ℝ^M → ℝ^M move the coordinate at slot (i; {j,k}) to slot (π i; {π j, π k}). Then:
- θ(πP) = π_* θ(P) and χ_{πP}(π a, π b, π c) = χ_P(a,b,c);
- the radial system transforms in the same way, so π maps equivalency classes to equivalency classes, with R(πE) = π_* R(E) and Λ(πE) = π_* Λ(E);
- π_* Σ = Σ, because the family of all corner assignments is permutation invariant;
- θ is realizable iff π_* θ is.

Hence class-wide Conjectures 1 and 2 hold for E iff they hold for πE. Reflection of the plane preserves θ, negates χ and reverses the radial system. So it maps each class E to a mirror class E′ with R(E′) = R(E).

**Restriction.** If P and Q are in one class and S ⊆ V, then P|_S and Q|_S (the sub-configurations on the labels S) are in one class. The cyclic order of a subset of the rays at a point is the induced order.

**Finite training.** A sample equation c·θ = b corresponds to (c,b) ∈ ker Θ exactly when all training rows annihilate (c,b). Thus a test vector satisfies the equations of a kernel basis precisely when (θ,−1) lies in (ker Θ)⊥, the row space of Θ. The last entry forces the coefficients of a row combination to sum to one. This gives exactly the sample affine hull. It equals Λ(E) precisely when its dimension reaches dim Λ(E), equivalently when there are dim Λ(E) + 1 affinely independent samples. A basis of ker Θ must have its nullity as cardinality and span the right null space.

In Lean (`FiniteTraining.lean`):
- `mem_affineSpan_range_iff_equations`: the equations valid on all samples cut out the sample affine hull;
- `mem_affineSpan_range_iff_kernel_family`: so does any family spanning ker Θ;
- `kernel_family_basis_iff_card`: the count condition for a basis of ker Θ;
- `sample_affineSpan_eq_classAffineHull_iff`: the two criteria for equality with Λ(E).

## 2. Proof of Theorem 0 (N = 3)

With N = 3, each node has exactly two rays, and a cyclic order of two elements is unique. So all configurations form one class E_3. It contains a triangle and its mirror image, with chirotopes χ and −χ.

The coordinates of θ(P) are the three angles of the triangle P. They are positive and sum to π. Conversely, given θ ∈ (0,π)³ with θ_1(2,3) + θ_2(1,3) + θ_3(1,2) = π, there is a triangle with these angles at vertices 1, 2, 3. So R(E_3) is the open triangle {θ ∈ (0,π)³ : the sum is π}. Its affine hull is the plane of (T), so Λ(E_3) is that plane.

There are no 4-subsets, so there are no sine tests and Σ = (0,π)³. Hence Λ(E_3) ∩ Σ = the positive solutions of (T) = R(E_3). Both class-wide conjectures hold. Theorem 1 does not apply, because E_3 has two chirotopes. ∎

## 3. Proof of Theorem 1 (N ≥ 4)

We first prove Theorem 1′(a). Steps 1–5 use only that χ is an alternating sign function, that θ ∈ (0,π)^M is symmetric in each slot, the relations (S_χ) and (T), and the hub sine constraints. They never use that χ is realizable or that it is the only chirotope of a class.

Let χ be an alternating sign function on V, N ≥ 4, and let θ ∈ (0,π)^M satisfy every relation (S_χ), every relation (T), and the hub sine constraints. Write α(i;j,k) := χ(i,j,k) θ_i(j,k) ∈ (−π,π) ∖ {0}. Then α(i;k,j) = −α(i;j,k), because χ is alternating and θ is symmetric. In this notation (S_χ) gives

 (S′)  α(i;j,k) + α(i;k,l) + α(i;l,j) ≡ 0 (mod 2π).

**Step 1 (construction).** Put p_1 = (0,0) and p_2 = (1,0). For 3 ≤ j ≤ N let

 φ_j = α(1;2,j),  r_j = sin θ_2(1,j) / sin θ_j(1,2) > 0,  p_j = r_j (cos φ_j, sin φ_j).

By (T), θ_1(2,j) + θ_2(1,j) + θ_j(1,2) = π with all three in (0,π), so a triangle has these angles at its vertices 1, 2, j. Scale it so that side 12 has length 1, and place vertex 1 at the origin, vertex 2 at (1,0), and vertex j on the side of sign χ(1,2,j). By the law of sines, vertex j is then at distance r_j from the origin, in direction φ_j; that is, it is p_j. So the triangle p_1 p_2 p_j is non-degenerate with angles θ_1(2,j), θ_2(1,j), θ_j(1,2), and sgn D_{12j} = sgn sin φ_j = χ(1,2,j). By Lemma 1 applied to this triangle, for every j ≥ 3,

 α^P_1(2,j) = α(1;2,j), α^P_2(1,j) = α(2;1,j), α^P_j(1,2) = α(j;1,2).   (1)

Here α^P denotes the signed angles of the tuple P, defined whenever the points involved are distinct.

**Step 2 (vertex 1).** Let j, k ≥ 3 be distinct. By (S′) at vertex 1 with the triple (2, j, k), φ_k − φ_j ≡ α(1;j,k) ≢ 0 (mod 2π). So the directions differ and p_j ≠ p_k. Also r_j > 0 and φ_j ∉ {0, π}, so p_j ∉ {p_1, p_2}. Hence p_1, …, p_N are pairwise distinct.

Now α^P_1(j,k) ∈ (−π, π] and α^P_1(j,k) ≡ α(1;j,k) ∈ (−π,π)∖{0}, so Lemma 0 gives α^P_1(j,k) = α(1;j,k). With (1), θ^P_1 = θ_1 and χ_P(1,x,y) = χ(1,x,y) for all x, y. In particular, every triple containing 1 is non-collinear.

**Step 3 (vertex 2).** For distinct j, k ≥ 3, (1) and (S′) at vertex 2 with the triple (1, j, k) give α^P_2(j,k) ≡ α(2;1,k) − α(2;1,j) ≡ α(2;j,k) (mod 2π). Lemma 0 gives equality. Hence θ^P_2 = θ_2 and χ_P(2,x,y) = χ(2,x,y).

**Step 4 (hub angles).** Fix distinct j, k ≥ 3 and put c = π − θ_1(j,k) ∈ (0,π). By (T), θ_j(1,k) + θ_k(1,j) = c. The triangle p_1 p_j p_k is non-degenerate and has angle θ_1(j,k) at p_1, so θ^P_j(1,k) + θ^P_k(1,j) = c as well. The law of sines in that triangle gives sin θ^P_j(1,k) / sin θ^P_k(1,j) = r_k / r_j. The hub constraint H_{jk} is sin θ_2(1,j) sin θ_j(1,k) sin θ_k(1,2) = sin θ_2(1,k) sin θ_j(1,2) sin θ_k(1,j), that is, sin θ_j(1,k) / sin θ_k(1,j) = r_k / r_j.

The function g(x) = sin x / sin(c − x) is strictly increasing on (0, c), since g′(x) = sin c / sin²(c − x) > 0. So θ^P_j(1,k) = θ_j(1,k). By Step 2, χ_P(j,1,k) = χ_P(1,k,j) = χ(1,k,j) = χ(j,1,k), and Lemma 1 gives α^P_j(1,k) = α(j;1,k).

**Step 5 (remaining angles).** Fix j ≥ 3. By (1) and Step 4, α^P_j(1,x) = α(j;1,x) for every x ∉ {1, j}. For distinct l, m ∉ {1, j}, (S′) at vertex j with the triple (1, l, m) gives α^P_j(l,m) ≡ α(j;1,m) − α(j;1,l) ≡ α(j;l,m), and Lemma 0 gives equality. Hence θ^P_j = θ_j and χ_P(j,l,m) = χ(j,l,m).

Steps 2–5 cover every vertex. So χ_P = χ, P has no three collinear points (so it is a configuration), and θ(P) = θ. This proves Theorem 1′(a).

**Theorem 1′(b).** Let θ(Q) = θ = θ(P). By Lemma 4, |q_a q_b| = λ|p_a p_b| for all pairs, with λ > 0. By Lemma 5, applied after scaling by 1/λ, Q is a similarity image of P. Conversely every similarity preserves θ. An orientation-preserving similarity preserves χ; an orientation-reversing one replaces it by −χ. By Lemma 2 the radial system is a function of the chirotope, so the images with chirotope χ lie in the class of P. By Lemma 2′ (N ≥ 4) the radial system of −χ differs from that of χ, so the images with chirotope −χ lie in another class.

**Theorem 1′(c).** Let E have at least two chirotopes, let χ be one of them, and let P′ ∈ E with χ′ := χ_{P′} ≠ χ. Suppose θ(P′) satisfied every relation (S_χ). It satisfies every (T) (Lemma 1) and every hub sine constraint (Lemma 3). By Theorem 1′(a) there is a configuration P with χ_P = χ and θ(P) = θ(P′). By Theorem 1′(b), P′ is a similarity image of P, so χ′ ∈ {χ, −χ}, and χ′ ≠ χ gives χ′ = −χ. But χ and χ′ are both chirotopes of members of E, so by Lemma 2 their radial systems are both the radial system of E, while by Lemma 2′ the radial systems of χ and −χ differ. This contradiction shows that θ(P′) violates some relation (S_χ). ∎

**Theorem 1(b).** Let E have the single chirotope χ. By Lemma 1, every relation (S_χ) and (T) holds on R(E), hence on its affine hull Λ(E). So θ ∈ Λ(E) implies the relations (S_χ) and (T), and it suffices to treat the first form of the hypothesis. Theorem 1′(a) gives a configuration P with χ_P = χ and θ(P) = θ, and P ∈ E by Lemma 2.

**Part (a).** If θ ∈ Λ(E) ∩ Σ, then θ ∈ (0,π)^M satisfies (S_χ), (T) and the hub constraints, so θ ∈ R(E) by (b). Conversely, R(E) ⊆ Λ(E) trivially, and R(E) ⊆ Σ by Lemma 3.

**Part (c).** Let θ(Q) = θ = θ(P).
1. By Lemma 4, |q_a q_b| = λ |p_a p_b| for all pairs.
2. By Lemma 5 (after scaling by 1/λ), Q is a similarity image of P.
3. Conversely, every similarity preserves θ.
4. An orientation-preserving similarity preserves χ; an orientation-reversing one replaces it by −χ.
5. E consists exactly of the configurations with chirotope χ (single chirotope plus Lemma 2), and −χ ≠ χ. So Q ∈ E iff the similarity preserves orientation. ∎

## 4. Proof of Proposition 2 (edge rotations)

Let N ≥ 4, let E be any class, P ∈ E and χ = χ_P. Write 𝓔 for the set of C(N,2) unordered pairs ("edges").

**Step 1 (a small neighbourhood inside E).** The set of point tuples with chirotope χ is open in ℝ^{2N}, because it is defined by finitely many strict inequalities sgn D = χ. Every tuple in it is a configuration, since coincident points make a determinant vanish. By Lemma 2 it lies in E. So there is a radius ρ > 0 such that every tuple Q with |q_i − p_i| < ρ for all i is a configuration in E with chirotope χ, and such that every ratio (q_y − q_x)/(p_y − p_x), x ≠ y, read as a complex number, lies within 1/4 of 1 (Lean: `EdgeRotations.lean`, `exists_chamber_radius`). Let U be any set of tuples that contains {Q : |q_i − p_i| < r for all i} for some r > 0 and is contained in the corresponding set for ρ, for example a sufficiently small open ball around P.

**Step 2 (local lift).** For Q ∈ U and an edge e = {x,y} with x < y, put ψ_e(Q) = arg((q_y − q_x)/(p_y − p_x)) with the principal argument. The ratio has positive real part and |ψ_e(Q)| < π/4, exchanging x and y does not change the ratio, and ψ(P) = 0. So ψ_e(Q) is the angle by which the edge e has turned.

Let A be the M × |𝓔| matrix whose row at slot s = (i; {j,k}) has entry +χ(i,j,k) in column {i,k}, −χ(i,j,k) in column {i,j}, and 0 elsewhere. This is well defined, because swapping j and k flips the sign and swaps the columns. Let α_i and α^P_i denote the signed angles of Q and P. For Q ∈ U, α_i(j,k) − α^P_i(j,k) ≡ ψ_{ik}(Q) − ψ_{ij}(Q) (mod 2π). By Lemma 1 the left side is χ(i,j,k)(θ_s(Q) − θ_s(P)), which lies in (−π, π), and the right side lies in (−π/2, π/2). Their difference is a multiple of 2π in (−3π/2, 3π/2), so it is 0. Hence

 θ(Q) = θ(P) + A ψ(Q) for all Q ∈ U.   (2)

The column of A at the edge {a,b} has entry χ(a,x,b) in row (a; {x,b}) and χ(b,x,a) in row (b; {x,a}), for x ∉ {a,b}, and 0 elsewhere, so A e_{ab} = δ^{ab}(χ), and (2) reads θ(Q) − θ(P) = Σ_e ψ_e(Q) δ^e(χ) (Lean: `local_angle_lift`).

**Step 3 (part (a): the edge arguments span ℝ^𝓔).** Fix the edge {a,b}, a < b, write points as complex numbers, put d = p_b − p_a and pick s ∈ (0, 1/2] so small that s|d| < r. Define four configurations:
- Q^{00} = P;
- Q^{10}: move p_a to p_a − i s d (a perpendicular move);
- Q^{01}: move p_b to p_b + s d (a move along the edge);
- Q^{11}: make both moves.

All four lie in U. Consider the alternating combination Δψ_e = ψ_e(Q^{11}) − ψ_e(Q^{10}) − ψ_e(Q^{01}) + ψ_e(Q^{00}).
- An edge meeting neither a nor b has the same ψ in all four, so Δψ_e = 0.
- An edge {a,x} with x ≠ b sees only q_a and q_x. Q^{11} and Q^{10} share q_a, and so do Q^{01} and Q^{00}, so the terms cancel in pairs.
- An edge {b,x} with x ≠ a cancels in the same way, pairing Q^{11} with Q^{01} and Q^{10} with Q^{00}.
- On the edge {a,b} the ratio (q_b − q_a)/d equals 1 + s + is, 1 + is, 1 + s and 1 in the four configurations. So Δψ_{ab} = κ := arctan(s/(1+s)) − arctan s, and κ ≠ 0 because 0 < s/(1+s) < s.

So Δψ = κ e_{ab} (Lean: `exists_four_corner_edge_args`). The coefficients of the combination sum to 0, so κ e_{ab}, and hence e_{ab}, lies in the translation space of aff ψ(U). This holds for every edge, so

 aff ψ(U) = ℝ^𝓔   (Lean: `affineSpan_edge_args_eq_top`).

An affine map sends affine hulls to affine hulls, so by (2)

 aff θ(U) = θ(P) + col(A) = θ(P) + span{δ^{ab}(χ) : a < b}   (Lean: `affineSpan_angleVec_image_eq`).

Since U ⊆ E, this affine space lies in Λ(E). Hence δ^{ab}(χ) ∈ T(E) (Lean: `edgeRotVec_mem_classTransSpace`), and θ(P) + tδ^{ab}(χ) ∈ Λ(E) for every t. This holds for every class, including classes with several chirotopes. No derivative is used.

**Step 4 (homogeneous relations).** Each δ^{ab}(χ) satisfies the homogeneous form of every relation (T) and every relation (S_χ) (`EdgeRotations.lean`, `edgeRotVec_satisfiesT_hom` and `edgeRotVec_satisfiesS_hom`). For (T) on {a,b,x}, the two nonzero entries are χ(a,x,b) and χ(b,x,a) = −χ(a,x,b). For (S_χ) at node a with a triple containing b, the two affected terms are χ(a,b,k)χ(a,k,b) = −1 and χ(a,l,b)χ(a,l,b) = 1. The other cases involve no nonzero entry.

**Step 5 (part (b)).** Let 3 ≤ j < k ≤ N, δ = δ^{jk}(χ), 0 < |t| < τ, and θ′ = θ(P) + tδ.
- θ′ ∈ Λ(E) by (a).
- θ′ ∈ (0,π)^M. An unaffected coordinate is unchanged. An affected coordinate θ_s(P) moves by ±t, and |t| < τ ≤ min(θ_s(P), π − θ_s(P)).
- θ′ satisfies every (S_χ) and (T). They hold at θ(P) by Lemma 1, and δ satisfies their homogeneous forms (Step 4).

τ is used only as a sufficient symmetric margin that keeps every coordinate of θ′ in (0,π). θ′ is a formal vector of Λ(E), not claimed to be the angle vector of any configuration, and nothing is asserted for |t| ≥ τ.

*Unselected hub constraints are unchanged.* H_{j′k′} involves exactly the six slots (2; {1,j′}), (j′; {1,k′}), (k′; {1,2}), (2; {1,k′}), (j′; {1,2}), (k′; {1,j′}). A slot is affected by δ^{jk} iff its node is j or k and its pair contains the other. Node 2 ∉ {j,k}, and the pair {1,2} contains neither j nor k. The slots (j′; {1,k′}) and (k′; {1,j′}) are affected iff {j′,k′} = {j,k}. So H_{j′k′} with (j′,k′) ≠ (j,k) sees only unchanged coordinates. It held at θ(P) by Lemma 3, so it holds at θ′.

*The selected constraint fails.*
1. In H_{jk} only x := θ_j(1,k) and y := θ_k(1,j) change: x′ = x + χ(j,1,k) t and y′ = y − χ(j,1,k) t, using χ(k,1,j) = −χ(j,1,k).
2. The slot (1; {j,k}) is unaffected, so x′ + y′ = x + y = c := π − θ_1(j,k), with x′ ∈ (0,c) and x′ ≠ x.
3. H_{jk} is equivalent to g(x) = K with g(u) = sin u / sin(c − u), where K involves only unchanged coordinates.
4. θ(P) satisfies it, and g is strictly increasing on (0,c), so g(x′) ≠ K.

By Lemma 3, θ′ is not realizable.

**Part (c).** If E has the single chirotope χ, the vector θ′ of (b) shows that the conclusion of Theorem 1(b) fails when H_{jk} alone is removed, in either form of the hypothesis. This is irredundancy within the hub family only. Nothing is claimed about replacing H_{jk} by sine tests outside that family. ∎

The external the external script (section D) re-checks (2), the full affine hull of ψ, the support and coefficients of δ^{jk}, and the behaviour of the hub constraints for t ∈ {±τ/2, 0.999τ}, on 30 cases with N = 4, 5, 6. This is a consistency check outside the Lean package, not part of the argument.

## 5. Proof of Proposition 3 (spatial witnesses)

Let X be a spatial witness with θ(X) ∈ Λ(E). No three points of X are collinear, so θ(X) ∈ (0,π)^M, and Lemma 3 gives θ(X) ∈ Σ.

Suppose θ(Q) = θ(X) for a planar configuration Q.
1. By Lemma 4, |q_a q_b| = λ|x_a x_b|.
2. X is not coplanar, so there are labels i_0, a_1, a_2, a_3 with x_{a_t} − x_{i_0} linearly independent. Their Gram matrix G_X has det G_X > 0.
3. By polarization, Gram entries are (d²(i_0,a) + d²(i_0,b) − d²(a,b))/2. So the Gram matrix for Q is λ²G_X, with positive determinant.
4. Three vectors in ℝ² have a singular Gram matrix. Contradiction.

So θ(X) ∈ Λ(E) ∩ Σ is not realizable, and both class-wide conjectures fail for E (R(E) consists of realizable vectors). ∎

## 6. Proof of Theorem 4 (N = 4)

**Chirotopes.** A chirotope of four labelled points is determined by (χ(1,2,3), χ(1,2,4), χ(1,3,4), χ(2,3,4)). Expanding the vanishing 4 × 4 determinant with rows (1, x_i, y_i, 1) gives

 D_{234} − D_{134} + D_{124} − D_{123} = 0   (P4)

(a polynomial identity; in Lean it is the filter `validP4_4`, proved for every configuration in `ClassN4.lean`). This excludes exactly (+,−,+,−) and (−,+,−,+). In Lean every one of the other 14 sign vectors lies in the orbit, under relabelling and reflection, of one of two integer configurations, a convex quadrilateral and a triangle with an interior point (`validP4_4_reachable`). So all 14 are realizable, and there are exactly 14 realizable chirotopes (`realizableChirotopes_4_ncard`).

**Classes.** By Lemma 2 each class is a union of chirotope fibres. The radial system of each chirotope is computed exactly by the majority rule. The 14 chirotopes have 8 radial systems (`ClassN4.lean`, `equivClasses_4_ncard`). Hull sizes come from Lemma 2″.

| class | chirotopes | hull |
|---|---|---|
| convex (6 classes) | (−,−,−,−); (−,−,+,+); (−,+,+,−); (+,−,−,+); (+,+,−,−); (+,+,+,+), one per class | 4 |
| C+ | χ^(1) = (−,+,+,+), χ^(2) = (−,−,−,+), χ^(3) = (+,+,−,+), χ^(4) = (−,+,−,−) | 3 |
| C− | the negatives of the four chirotopes of C+ | 3 |

The configuration of `target.md` has chirotope (−,+,−,−) ∈ C+, with D_{123} = −√3/2, D_{124} = √3/2, D_{134} = −√3/2 and D_{234} = −3√3/2. C− is the reflection of C+. Each convex class has a single chirotope, so Theorem 1 applies to it.

**(a) Λ(C±) is the triangle-sum flat.** Let F = {θ ∈ ℝ^12 : the four relations (T)}. The relations (T) hold on R(C±), so Λ(C±) ⊆ F. The four (T) equations involve disjoint slot sets, so they have rank 4 and dim F = 8. This is the upper bound.

*Exact lower bound.* By Proposition 2(a), δ^{ab}(χ) ∈ T(C+) for every chirotope χ of C+ and every edge ab. Form the 12 × 24 integer matrix whose columns are δ^{ab}(χ^(c)):
- blocks are taken in the order c = 1, 2, 3, 4 of the table;
- inside a block, edges are in lexicographic order 12, 13, 14, 23, 24, 34;
- rows are the slots in the order (1;23), (1;24), (1;34), (2;13), (2;14), (2;34), (3;12), (3;14), (3;24), (4;12), (4;13), (4;23).

Take rows 0, 1, 2, 3, 4, 5, 7, 8 and columns 0, 1, 2, 3, 4, 6, 7, 10 (0-based). The columns are δ^{12}, δ^{13}, δ^{14}, δ^{23}, δ^{24} of χ^(1) and δ^{12}, δ^{13}, δ^{24} of χ^(2). This 8 × 8 integer minor has determinant 8, so dim T(C+) ≥ 8. The Lean Solution certifies the same bound with its own choice of eight rotation vectors and eight slots: an exact integer matrix S with S·B = 2·I for the 8 × 8 integer block B (`ClassN4.lean`, `rot4_inv_int` and `Cplus_affineHull_and_rotSpan`). The determinant-8 minor above is recomputed only by the external the external script (B).

With the upper bound, dim Λ(C+) = 8 = dim F, so Λ(C+) = F, and T(C+) is spanned by the 24 vectors (their exact rank is 8). C− is the reflection of C+, so R(C−) = R(C+) and Λ(C−) = Λ(C+). Alternatively, δ^{ab}(−χ) = −δ^{ab}(χ), so the same 8 × 8 minor for C− is (−1)^8 · 8 = 8.

*Remark, not used in the proof.* For every node i and triple of other labels, the sign pattern (χ(i,j,k), χ(i,k,l), χ(i,l,j)) takes more than one value on C± (external check, the external script, B). So no individual relation (S) of Lemma 1 holds class-wide. This alone does not exclude other affine identities on R(C±). The exact minor above is what proves Λ(C±) = F.

**(b) Every tetrahedron is a witness.** If X ⊂ ℝ³ is a non-coplanar 4-tuple, then no three of its points are collinear and θ(X) satisfies (T). So θ(X) ∈ F = Λ(C±), and Proposition 3 applies. For the regular tetrahedron ((1,1,1), (1,−1,−1), (−1,1,−1), (−1,−1,1)), all six squared distances equal 8 and every cosine is exactly 1/2, so θ(X) = θ*. A direct check: if θ* = θ(Q), normalize q_1 = (0,0) and q_2 = (1,0). Then {q_3, q_4} = {(1/2, ±√3/2)}, and θ_1(3,4) = 2π/3 ≠ π/3.

**(c) Centroid average.** Let s = √3/2, O = (0,0), T = (0,1), L = (−s, −1/2) and R = (s, −1/2), so that O is the centroid of the equilateral triangle TRL. Put

 Q^(1) = (O, T, R, L), Q^(2) = (T, O, L, R), Q^(3) = (T, R, O, L), Q^(4) = (T, L, R, O)

(listing p_1, …, p_4), so that label c sits at the centroid in Q^(c). Their chirotopes are the four chirotopes of C+. The Lean Solution checks the average with four relabelled copies of one centroid configuration (`ClassN4.lean`, `v4_centroid_Cplus`). In each Q^(c):
- at the centroid, the angle between two vertices is 2π/3;
- at a vertex, the angle between the other two vertices is π/3;
- at a vertex, the angle between a vertex and the centroid is π/6.

Fix a slot (i; {j,k}). Across the four members, i is the centroid once (2π/3), j once and k once (π/6 each), and the fourth label once (π/3). So the average is (2π/3 + π/6 + π/6 + π/3)/4 = π/3, and θ* = (θ(Q^(1)) + ⋯ + θ(Q^(4)))/4 ∈ Λ(C+). The mirror images give the same for C−.

Class-wide Conjectures 1 and 2 hold for the six convex classes and fail for C+ and C−. ∎

## 7. Proof of Theorem 5 (N = 5)

**(a) Chirotopes and classes.** A chirotope on 5 labels is determined by its 10 signs on the triples a < b < c. Every realizable chirotope satisfies two filters:
- (P4) on every 4-subset;
- (GP3): D_{abc}D_{ade} − D_{abd}D_{ace} + D_{abe}D_{acd} = 0 for every label a and 4-subset {b,c,d,e} of the others (a polynomial identity, proved in `ClassN5.lean` §1). So the three terms do not all have one sign.

Exactly 264 sign vectors pass both filters. In Lean every one of them lies in the orbit, under relabelling and reflection, of one of three integer configurations, found by extending the N = 4 census by one label (`ClassN5.lean`, `valid5_in_seed_orbit`). So each is realizable, and there are exactly 264 realizable chirotopes.

The classes are the fibres of the radial-system map. It is computed exactly by the majority rule. There are 174 classes (`ClassN5.lean` §4):
- 144 single-chirotope classes, 120 of hull size 4 and 24 of hull size 5 (Lemma 2″);
- 30 classes with exactly 4 chirotopes, all of hull size 3.

**(b) Structure of the 30 classes.** For each four-chirotope class, the triples of constant sign on the class are exactly the four triples avoiding one label m, and χ_B has hull size 4. For E_0 this is read off its four chirotopes in `target.md`. It transfers to every class by relabelling, since the 30 classes are exactly the images of E_0 under the 120 relabellings (`ClassN5.lean` §4). The external the external script (E) also checks each class directly. There are 6 convex chirotopes on four labels, and the 30 classes give 30 distinct pairs (m, χ_B) out of 5 · 6 = 30, so E ↦ (m, χ_B) is a bijection. Applying all 120 permutations to E_0, the class of P_0 = ((0,0), (4,0), (3,1), (1,1), (2,3)), yields exactly the 30 classes. E_0 has m = 5, all four χ_B-signs +1, and the four chirotopes listed in `target.md`.

**(c) Λ(E) = W_E.** Consider E_0 first.

*Upper bound.*
1. The ten (T) relations hold on R(E_0).
2. At a ∈ B with the triple B ∖ {a}, the three signs entering (S) involve only labels of B, so they are constant on E_0. By the remark after Lemma 1, that relation holds on R(E_0).
3. With χ_B counterclockwise convex, these are the angle-additivity relations of the convex quadrilateral 1234. For example, at node 1 the relation is θ_1(2,3) + θ_1(3,4) − θ_1(2,4) = 0.

So Λ(E_0) ⊆ W_{E_0}. The 14 rows have exact rational rank 13 (the (T) rows alone have rank 10). So dim W_{E_0} = 17.

*Exact lower bound.* By Proposition 2(a), every δ^{ab}(χ) with χ a chirotope of E_0 lies in T(E_0). Form the 30 × 40 integer matrix of these vectors:
- blocks are the four chirotopes in the order listed in `target.md`;
- inside a block, edges are in lexicographic order 12, 13, 14, 15, 23, 24, 25, 34, 35, 45;
- slots are ordered by node and then lexicographically by pair.

Take rows 0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 20, 22, 23 and columns 0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 16, 17, 21, 23, 24 (0-based). This 17 × 17 integer minor has determinant −256, so dim T(E_0) ≥ 17. The Lean Solution certifies both bounds with exact integer inverse certificates of its own (`ClassN5.lean` §5). For the upper bound it uses a unimodular inverse for a 13 × 13 block of the 14 rows (`eq5_inv_int`). For the lower bound it uses S·B = 2·I for a 17 × 17 block of rotation vectors (`rot5_inv_int`). The determinant −256 minor above is recomputed only by the external the external script (F). Hence Λ(E_0) = W_{E_0}, of dimension 17, and T(E_0) is spanned by the 40 rotation vectors.

*All 30 classes.* Let E = πE_0.
- Λ(πE_0) = π_*Λ(E_0) = π_*W_{E_0}.
- π_* maps (T) rows to (T) rows, and the (S_{χ_B}) relation at a with B ∖ {a} to the (S_{χ′_{B′}}) relation at πa with π(B ∖ {a}).
- So π_*W_{E_0} = W_{πE_0}.

The Lean Solution obtains all 30 classes by this relabelling transfer and makes no separate rank computation for each class. The external the external script (F) recomputes, for each of the 30 classes, that the defining rows of W_E have rank 13 and that the 40 rotation vectors have rank 17. This is a consistency check outside the Lean package.

The upper bound uses only relations that hold class-wide. The lower bound uses only vectors in T(E). Neither step relies on sampling.

**(d) The square-pyramid witness.** Take E_0 with base labels 1, 2, 3, 4 at (0,0,0), (1,0,0), (1,1,0), (0,1,0). These are counterclockwise in z = 0, so the base chirotope is χ_B. Put the apex 5 at (1/2, 1/2, 1/√2). The squared distances are:
- 1 on the four base sides;
- 2 on the two diagonals;
- 1/4 + 1/4 + 1/2 = 1 from the apex to each base vertex.

So all eight edges have length 1, and the faces through the apex and a base side are equilateral. The angles are as follows.
- At each base vertex there are four rays: to the two adjacent base vertices, to the opposite base vertex along the diagonal, and to the apex.
  - Between the two sides: π/2.
  - Between each side and the diagonal: π/4 (twice).
  - Between each side and the apex edge: π/3, in an equilateral face (twice).
  - Between the diagonal and the apex edge: π/4. The triangle formed by the base vertex, the opposite base vertex and the apex has sides 1, 1, √2. Its right angle is at the apex, and its angles at the two base vertices are π/4.
- At the apex there are six pairs of base vertices.
  - Adjacent base vertices: π/3, four times.
  - Opposite base vertices: π/2, twice (the right angle just mentioned).

Totals: π/2 six times (four base corners and two at the apex), π/4 twelve times (three per base vertex), and π/3 twelve times (two per base vertex and four at the apex). The Lean Solution proves these exact angles (`ClassN5.lean` §6). The external the external script (F) recomputes all 30 slots from rational squared cosines and the signs of the inner products. Every angle lies in (0,π), so no three points are collinear.

*Membership in Λ(E_0).* The ten (T) relations hold, since every triangle in ℝ³ has angle sum π. The four (S_{χ_B}) relations involve only the base, where the angles are those of a planar square with chirotope χ_B (Lemma 1). All 14 rows are checked exactly in units of π/12.

*θ(X_{E_0}) ∈ Σ.* This follows from Lemma 3. The external the external script (F) also checks it: for all 120 ordered assignments, both sides of (5), squared, agree as rationals.

*Not realizable.* The Gram determinant of x_2 − x_1, x_3 − x_1, x_5 − x_1 is non-zero, so Proposition 3 applies. A direct check: a planar Q with these angles has all distances scaled by one λ (Lemma 4). So q_1q_2q_3q_4 would be a square of side λ with q_5 at distance λ from q_1, q_2, q_3. But the only planar point equidistant from three vertices of a square is its centre, at distance λ/√2.

*All 30 classes.* For E = πE_0, the relabelled pyramid πX_{E_0} has base square labelled by πB, base chirotope χ′_{B′} and apex πm. Its angle vector π_*θ(X_{E_0}) lies in π_*Λ(E_0) = Λ(E). Two labellings of the square with the same base chirotope differ by a rotation of the square, which extends to an isometry of the pyramid, so θ(X_E) does not depend on the choice.

*The all-π/3 vector is not in Λ(E).* For E_0 it gives θ_1(2,3) + θ_1(3,4) − θ_1(2,4) = π/3 ≠ 0 (exact). By permutation invariance of the vector and (c), it lies in no Λ(E) for a four-chirotope class E.

**(e)** If E has a single chirotope, Theorem 1 applies. If E has 4 chirotopes, (d) and Proposition 3 refute both conjectures. By (a), the single-chirotope classes are exactly those with hull size at least 4. ∎

*Remark (fixed signed sectors).* For every chirotope χ of a four-chirotope class E, θ(X_E) violates some relation (S_χ). Otherwise it would satisfy (S_χ), (T) and the hub constraints (it lies in Σ), and Theorem 1′(a), which needs no single-chirotope hypothesis, would make it realizable, contradicting (d). A system of all (S_χ) and (T) rows of one reference chirotope therefore excludes the witness, but such a system is not valid class-wide. By Theorem 1′(c), every member P′ of E with χ_{P′} ≠ χ violates one of its rows: if all held, Theorem 1′(a) would give P with χ_P = χ and θ(P) = θ(P′); equal angles force similarity (Lemmas 4–5), so χ_{P′} = −χ, and reversal changes the radial system for N ≥ 4 (Lemma 2′), which is impossible inside one class. So Proposition 1 of the paper would fail for those members. This is the distinction drawn in Remark (ii) of `target.md`.

## 8. Exact steps, the Lean checks, and the external script

Every rank bound used above is exact and checked in Lean (`PlanarAngleClass`):

| claim | upper bound | lower bound | Lean check |
|---|---|---|---|
| Theorem 4(a), C+ | rank 4 of (T), so dim ≤ 8 | eight rotation vectors of rank 8 | `ClassN4.lean`: `T4_mat_rank_ge`; `rot4_inv_int` (S·B = 2·I) |
| Theorem 4(a), C− | same | reflection (R(C−) = R(C+)) | `ClassN4.lean`, `theorem4_classification_N4` |
| Theorem 5(c), E_0 | rank 13 of the W rows, so dim ≤ 17 | 17 rotation vectors of rank 17 | `ClassN5.lean`: `eq5_inv_int` (unimodular, 13 × 13); `rot5_inv_int` (S·B = 2·I, 17 × 17) |
| Theorem 5(c), all 30 classes | relabelling | relabelling | `ClassN5.lean`, the S_5 orbit of E_0 |
| Theorem 13(a), E_pin | rank 34 of the 38 rows H, so dim ≤ 26 | rotation rank 25, plus θ(P₋) − θ(P₊) separated by ℓ | `Pinwheel.lean`: `eqMatrixPin_rank_ge` (unimodular, 34 × 34); S·B = 2·I for 25 rotation vectors; `ellPin` |

The census of Theorem 12 is checked in Lean by pruned finite searches over exact sign data, symmetry orbits and orbit counting (§15). The enclosure of Theorem 13(b) is checked in Lean with exact rational interval arithmetic and the intermediate value theorem (§16(b)). No floating point enters either check.

*The external script.* The external script in the mathdisc repository is not part of this Lean package, and no proof step depends on it. It recomputes many of the finite facts by other routes: exact integer and rational arithmetic for its checks, and floating-point interval arithmetic (mpmath `iv`, 40 digits) for its own recomputation of the Theorem 13(b) enclosure. It also prints one singular value of a sampled augmented angle matrix in each of sections B and F. These are diagnostics only, and no accuracy claim is made for them.

*Sections of the external script* (0-based labels):
- **A:** symbolic identities (P4) and (GP3); exact enumeration of 14 and 264 chirotopes.
- **B:** the N = 4 classes and the C± tables; the rotation columns equal δ^{ab} from the definition; minors of determinant 8 for C+ and C−; exact rotation rank 8; rotation columns satisfy homogeneous (T); the centroid average; no common (S) row (remark only); the regular tetrahedron.
- **C:** the reconstruction of Theorem 1 run on 175 random configurations, 25 for each N = 3, …, 9 (150 for N = 4..9 and 25 at N = 3), plus 50 separate random triangles for the N = 3 statement. These are consistency checks on realized inputs only; general sufficiency is the analytic proof of §3.
- **D:** the arg Hessian (symbolic; not used in the proof); (2), the affine hull, δ^{jk}, the range of t, and the hub constraints (consistency).
- **E:** the N = 5 classes; Lemma 2′; the hull census; hull ≥ 4 ⇒ single chirotope at N = 5; the (m, χ_B) bijection; the relabelling orbit.
- **F:** W_{E_0} and its exact rank 13; the minor of determinant −256; rotation columns annihilated by the W rows; exact ranks 13 and 17 for all 30 classes; the exact pyramid data; all 120 sine assignments; non-coplanarity; the planar circumcentre; the uniform vector.
- **G:** N = 6 (Proposition 7).
- **H:** Lemma X checked exhaustively on all classes at N = 4, 5 (1008 wedge cases, 1376 agreement cases); hull ≥ 4 ⇒ one chirotope; the N = 7 insertion example.
- **I:** parabola chains for m = 3..8 (one radial system, m distinct chirotopes, triangular, consecutive cuts flip exactly the edge {c+1, N}, rotation differences as in Theorem 9(a)); a one-edge-flip pair in each of the 32 multi-chirotope classes at N = 4, 5; and the perturbation θ^ε of Theorem 9 on 36 cases. For each case it checks θ^ε in (0,π)^M, support on uvw faces, zero face sums, all ordered sine tests, a non-zero Cayley–Menger determinant, and, at N = 5, membership in W_E (consistency).
- **J:** the N = 6 census of Theorem 12: 11904 candidates; the 16 integer seeds and their relabelled and reflected images (exact determinants) realize all of them; 9048 classes and their sizes; 1584 classes with a one-edge-flip pair and 120 without; P₊ and P₋, their chirotopes as printed, their common class E_pin = {χ₊, χ₋}, the transversal difference, hull vertices; the 120 classes form the orbit of E_pin.
- **K:** Theorem 13(a): the 12 class-wide (S) rows of E_pin all lie inside blocks and every block node carries one; the 38 rows H, rank 34 with and without the right-hand side (exact); rotation rank 25; ℓ annihilates all 30 indexed rotations in 60 coordinates (15 unordered edges per chirotope, 27 distinct vectors, coincidences at 16, 23 and 45) and is not in the row space of H; the two decompositions of ℓ with constants −3π and +π; Theorem 13(c): D′ is non-degenerate, has constant transversal sign, block chirotopes ±χ_E, and neither χ_{D′} nor −χ_{D′} is a chirotope of E_pin; H on θ(D′) (consistency).
- **L:** Theorem 13(b): Δ is non-degenerate with constant transversal sign; the interval maps G_AB, G_BC, G_CA with all positivity and sign conditions checked on the whole bracket; F(lo) > 0 and F(hi) < 0; CM_{2346} < 0 and CM_{1234} < 0 checked over the enclosures of a*, b*, c*; the printed determinant estimates are midpoints of the two determinant enclosures. The consistency checks for triangle inequalities, H and all 360 ordered sine tests use the separate midpoints of I_A, I_B and I_C for the three internal distances.
- **L′** checks the polynomials for the family of Theorem 13(b′), including all block distances, oriented signs and the squared distance obstruction for t > 2.
- **M:** Theorem 14(a) reconstruction on 30 distance arrays of random points in ℝ², ℝ³ and ℝ⁵, N = 3..7 (consistency).

## 9. Proof of Lemma X (extreme vertex)

**(a)** Let p, q, r be distinct labels other than A. Applying (P4) to the labelled points (A, p, q, r) gives

 D_{pqr} = D_{Aqr} − D_{Apr} + D_{Apq} = D_{Aqr} + D_{Arp} + D_{Apq}.

Put s_1 = χ(A,q,r), s_2 = χ(A,r,p) and s_3 = χ(A,p,q). These are the signs of the three summands, and by hypothesis they agree in P and Q. If s_1 = s_2 = s_3, then χ(p,q,r) equals this common sign in both P and Q.

Otherwise two cyclically adjacent signs differ. The rotation (p,q,r) ↦ (q,r,p) preserves χ(p,q,r) and permutes (s_1,s_2,s_3) cyclically, so we may assume s_2 ≠ s_3.

Now χ(p,A,q) = χ(A,q,p) = −s_3 and χ(p,A,r) = χ(A,r,p) = s_2. So s_2 ≠ s_3 means χ(p,A,q) = χ(p,A,r): in both P and Q, q and r lie on the same side of the line through p and A. Measure counterclockwise angles at p from the ray to A. The rays to q and r both have angles in (0,π) or both in (π,2π), so their difference lies in (−π,π). Hence χ(p,q,r) = +1 iff the ray to q comes before the ray to r, that is, iff the counterclockwise cyclic order of the rays A, q, r at p is (A,q,r). This order is part of the common radial system. So χ_Q(p,q,r) = χ_P(p,q,r). ∎

**(b)** Reflecting both P and Q preserves the hypotheses, so assume σ := χ_P(A,B,C) = +1. Measure counterclockwise angles β ∈ [0,2π) at A from the ray to B.

In P, β(C) = θ_A(B,C) < π, and every other x has 0 < β(x) < β(C), because it lies in the open sector. So, going counterclockwise from B, the rays to all other points come before the ray to C.

The counterclockwise cyclic order at A is the same in Q. So, going counterclockwise from B in Q, again every x ∉ {A,B,C} comes before C. Also χ_Q(A,B,C) = +1, so β_Q(C) < π. Thus every label x ≠ A has β_Q(x) ∈ [0, π), and the β_Q-order equals the β_P-order (both are the cyclic order cut at B).

For x, y ≠ A, all β values lie in [0,π), so χ(A,x,y) = sgn sin(β(y) − β(x)) = sgn(β(y) − β(x)). This is the same in P and Q. Part (a) finishes the proof. ∎

## 10. Proof of Theorem 6 (hull at least 4)

Let P ∈ E have hull size at least 4, and Q ∈ E. Choose a hull vertex A of P, its two hull neighbours B and C, and a fourth hull vertex D.

The hull angle at A is less than π. Every point other than A, B and C lies in the closed hull, and not on the rays AB or AC (no three collinear), so it lies in the open sector at A between the rays to B and C.

By Restriction, Q|_{A,B,C,D} lies in the class of P|_{A,B,C,D}. The four points A, B, C, D are hull vertices of P, so they are in convex position and that N = 4 class is convex. By Theorem 4 it is a single-chirotope class, so χ_Q(A,B,C) = χ_P(A,B,C). Lemma X(b) gives χ_Q = χ_P.

So E has the single chirotope χ_P, all members have the same hull size (Lemma 2″), and Theorem 1 applies, including part (b) with only the hub constraints. A class for which class-wide Conjecture 1 fails therefore has no member of hull size at least 4, so it is triangular. ∎

## 11. Proofs of Propositions 7 and 8

**Proposition 7.**
1. The filters (P4) and (GP3) hold for every realizable chirotope on 6 labels. They leave 11 904 candidate sign vectors, which form a superset of the realizable chirotopes.
2. P6 has integer coordinates, its chirotope is computed exactly, and no triple is collinear.
3. Its radial system is carried by exactly one candidate, χ_{P6}.
4. Every member of the class has a realizable chirotope with this radial system, so the class has the single chirotope χ_{P6}.
5. Its hull size is 3 (Lemma 2″).

In Lean (`ClassN6.lean`, `prop7_N6_triangular_single`), the chirotope of P6 equals that of a relabelling of census seed 3 (the point tuples differ), so the class of P6 is the relabelled class of that seed. That class has a single chirotope (§15). The hull vertices of P6 are computed exactly. ∎

**Proposition 8.** Let A, B, C be the hull vertices of P6 and Δ = the triangle ABC. All points of P_N other than A, B, C lie in the interior of Δ. For the three non-hull points of P6 this holds because they are interior to its hull. For the added points it holds by hypothesis. So P_N is triangular with hull Δ, and every x ∉ {A,B,C} lies in the open sector at A between the rays to B and C.

Let Q be in the class of P_N. By Restriction, Q|_{1..6} is in the class of P6. That class has a single chirotope (Proposition 7), so χ_Q(A,B,C) = χ_{P6}(A,B,C) = χ_{P_N}(A,B,C). Lemma X(b) gives χ_Q = χ_{P_N}. So the class is a single-chirotope class, and Theorem 1 gives both conjectures.

In Lean the argument above is `HullAndInsertion.lean`, `insertion_preserves_single_chirotope`, and the N = 7 example is the integer configuration `P7_witness` (`ClassN6.lean` §7).

*Existence for every N ≥ 6.* Configurations P_N as in the statement exist for every N ≥ 6, by induction on N (`ClassN6.lean`, `prop8_insertion_all_N_ge_6`). Let v, w, z be the points of P6 with labels 2, 4, 5 (three hull vertices) and γ(t) = (1 − t − t²) v + t w + t² z. For t ∈ (1/4, 1/2) the three coefficients are positive and sum to 1, so γ(t) lies in the open triangle. Given P_N, for each pair of its points the orientation determinant with γ(t) is a polynomial c₂t² + c₁t + c₀ in t with (c₂, c₁) ≠ (0, 0), because v, w, z are not collinear. So only finitely many t make γ(t) collinear with two points of P_N. The interval (1/4, 1/2) is infinite, so some t avoids them all, and P_{N+1} = P_N together with γ(t) again satisfies the hypotheses. For N = 7 with the added point (5,−1), the external the external script (H) also checks with exact integer determinants that no triple is collinear, that the hull vertices are those of P6, and that the radial system computed by the majority rule matches the sorted rays. ∎

## 12. Proof of Theorem 9 (one-edge flip)

**(a)** δ^{uw}(χ) has entry χ(u,x,w) at slot (u;{x,w}) and χ(w,x,u) at slot (w;{x,u}), for x ∉ {u,w}. The triple {u,x,w} contains {u,v} iff x = v, and χ′ differs from χ exactly on such triples. So δ^{uw}(χ) − δ^{uw}(χ′) is supported on the slots (u;{v,w}) and (w;{v,u}). Its entries there are 2χ(u,v,w) and 2χ(w,v,u) = −2χ(u,v,w); the latter holds because exchanging the first and third arguments is an odd permutation. This gives the first identity, and exchanging the roles of u and v gives the second.

By Proposition 2(a) applied to P and to P′, both δ^{uw}(χ) and δ^{uw}(χ′) lie in T(E), and so do their differences. The two difference vectors e_{u;vw} − e_{w;uv} and e_{v;uw} − e_{w;uv} are linearly independent and lie in the 2-dimensional face plane F_{uvw}. So they span F_{uvw}, and F_{uvw} ⊆ T(E).

**(b)** Let R ∈ E and d_{xy} = |r_x r_y|. Since R is non-degenerate, every triangle r_u r_v r_w satisfies the strict triangle inequalities d_{uv} < d_{uw} + d_{vw} and d_{uv} > |d_{uw} − d_{vw}|, so ε_0 > 0. For |ε| < ε_0, every triple of d^ε satisfies the strict triangle inequalities:
- triples not containing both u and v are unchanged;
- for {u,v,w}, |d_{uw} − d_{vw}| < d_{uv} + ε < d_{uw} + d_{vw}, by the choice of ε_0, and the other two inequalities d_{uw} < d^ε_{uv} + d_{vw} and d_{vw} < d^ε_{uv} + d_{uw} are equivalent to the first.

So θ^ε is well defined and θ^ε ∈ (0,π)^M.

*θ^ε ∈ Λ(E).* A triangle {x,y,z} not containing both u and v has unchanged sides, so its three angles are those of R. For w ∉ {u,v}, the triangle {u,v,w} has new angles at the slots (u;{v,w}), (v;{u,w}), (w;{u,v}). These sum to π, as do the old ones. So θ^ε − θ(R) = Σ_w y_w with y_w ∈ F_{uvw}. By (a), θ^ε ∈ θ(R) + T(E) = Λ(E).

*θ^ε ∈ Σ.* This is the last sentence of Lemma 3.

*Convergence.* The law of cosines is continuous, and θ^0 = θ(R).

**(c)** Let 0 < |ε| < ε_0, and suppose θ^ε = θ(Q) for a configuration Q.
1. By Lemma 4, |q_x q_y| = λd^ε_{xy} for all x ≠ y, with λ > 0.
2. On the labels V ∖ {v}, which number N − 1 ≥ 3 and contain three non-collinear points of R, Q has distances λd_{xy} = λ|r_x r_y|.
3. By Lemma 5, there is a similarity S with ratio λ such that q_x = S(r_x) for all x ≠ v.

For the point q_v:
- **N ≥ 5.** There are at least three labels x ∉ {u,v}, and the points S(r_x) are not collinear. Both q_v and S(r_v) have distance λd_{xv} to each of them, so q_v = S(r_v) by Lemma 5. Then |q_u q_v| = λd_{uv} ≠ λ(d_{uv} + ε). This is a contradiction.
- **N = 4.** Let x and y be the two labels other than u and v. By Lemma 5, q_v ∈ {S(r_v), S(ρ(r_v))}, where ρ is the reflection in the line r_x r_y.
  - The first option is excluded as above.
  - The second gives |q_u q_v| = λ|r_u ρ(r_v)| = λ(d_{uv} + ε*), which contradicts |q_u q_v| = λ(d_{uv} + ε) unless ε = ε*.

  Finally, ε* ≠ 0. If |r_u ρ(r_v)| = |r_u r_v|, then r_u lies on the perpendicular bisector of the segment r_v ρ(r_v), and r_v ∉ line r_x r_y. That bisector is the line r_x r_y, so r_u, r_x, r_y would be collinear, which is impossible.

*Consequences.* For every R ∈ E and every sufficiently small ε ≠ 0 (with ε ≠ ε* when N = 4), θ^ε ∈ Λ(E) ∩ Σ is not realizable, and θ^ε → θ(R). So class-wide Conjecture 1 fails for E, and so does Conjecture 2, since R(E) consists of realizable vectors. ∎

## 13. Proof of Proposition 10 (parabola chains)

Write the base positions as 0, …, m − 1 and a for the apex. In Q^(c), base label t + 1 sits at position pos_c(t+1) = (t − c) mod m.

**Signs.** For positions s < t < r, the points b_s, b_t, b_r lie on the convex curve y = x² (in the coordinate x = 2s), so D(b_s, b_t, b_r) = (x_t − x_s)(x_r − x_s)(x_r − x_t) > 0. Hence a base triple of labels has sign +1 iff their positions, read in the order of the triple, are cyclically increasing. For the apex,

 det(b_s − a, b_t − a) = (2s−1)(4t² + 10m²) − (2t−1)(4s² + 10m²) = (t − s)[8st − 4(t + s) − 20m²].

For 0 ≤ s < t ≤ m − 1, 8st < 8m², so the bracket is negative. Hence χ(N, x, y) = −1 iff pos(x) < pos(y). All these determinants are non-zero, so no three points are collinear.

**(a)** In the triangle (a, b_0, b_{m−1}) of sign −1, each b_s with 0 < s < m − 1 has χ(a, b_0, b_s) = −1, χ(b_0, b_{m−1}, b_s) = −χ(b_0, b_s, b_{m−1}) = −1 and χ(b_{m−1}, a, b_s) = χ(a, b_s, b_{m−1}) = −1. So it lies inside the triangle, and the hull is a b_0 b_{m−1}.

**(c)** Let u = c + 1, the label at position 0 in Q^(c). Then pos_{c+1}(x) = pos_c(x) − 1 for x ≠ u, and pos_{c+1}(u) = m − 1.
- *Base triples.* Cyclic order of positions is preserved by the cyclic shift x ↦ x − 1 mod m, which is exactly how all base positions change. So the signs of base triples do not change.
- *Apex triples without u.* For x, y ≠ u, the relative order of pos(x) and pos(y) is unchanged, so the sign does not change.
- *Apex triples with u.* χ(N, u, y) = −1 in Q^(c) (u is first) and +1 in Q^(c+1) (u is last), so the sign flips.

So χ^(c) and χ^(c+1) differ exactly on the triples containing {u, N}.


**(b)** The label at position 0 is the unique base label u with χ(N, u, y) = −1 for all base y ≠ u. It differs between cuts, so the m chirotopes are distinct.

It remains to show that consecutive cuts have the same radial system. By Lemma 2 it suffices to show, for every node i and every ordered triple (j,k,l) of other labels, that the majority of the three signs (χ(i,j,k), χ(i,k,l), χ(i,l,j)) agrees in Q^(c) and Q^(c+1). By (c), a sign changes only when its triple contains both u and N. All signs below are computed in Q^(c), where pos(u) = 0, and they use the two rules: base triples are +1 iff their positions are cyclically increasing, and χ(N,x,y) = −1 iff pos(x) < pos(y).
- **{i,j,k,l} does not contain both u and N.** No sign changes.
- **i is a base label h ≠ u, and the rays are (u, l, N).** Only χ(h,N,u) changes. The other two signs agree:
  - χ(h,u,l) = +1 iff (pos h, 0, pos l) is cyclically increasing, iff pos(l) < pos(h);
  - χ(h,l,N) = χ(N,h,l) = +1 iff pos(h) > pos(l).

  Two agreeing signs form a majority whatever the third is, so the order is unchanged.
- **i = N, and the rays are (u, k, l).** Both χ(N,u,k) and χ(N,l,u) change, and only χ(N,k,l) does not. Before the change χ(N,u,k) = −1 (pos u = 0 < pos k) and χ(N,l,u) = −χ(N,u,l) = +1. These disagree, and they still disagree after both flip, so the majority is χ(N,k,l) in both configurations.
- **i = u, and the rays are (N, k, l).** Both χ(u,N,k) and χ(u,l,N) change, and only χ(u,k,l) does not. Before the change χ(u,N,k) = χ(N,k,u) = −χ(N,u,k) = +1 and χ(u,l,N) = χ(N,u,l) = −1. These disagree, so the majority is χ(u,k,l) in both configurations.

Any other ordering of a triple is a cyclic rotation (same majority) or a reversal (negated majority) of one of these. So every cyclic order at every node agrees, Q^(c) and Q^(c+1) lie in one class, and by induction all m configurations lie in one class E_N.

Consecutive cuts give a one-edge-flip pair in E_N, so Theorem 9 applies: class-wide Conjectures 1 and 2 fail for the triangular class E_N, for every N ≥ 4. At N = 4 the class E_4 is triangular, and the three cuts exhibit three distinct chirotopes of it, so it is a multi-chirotope class and by Theorem 4 it is C+ or C−; these are three of the four chirotopes of E_4 (the cuts are not claimed to exhaust the class). At N = 5 it is triangular with four chirotopes, so it is one of the 30 classes of Theorem 5. The Lean Solution proves (a)–(c) for every m ≥ 3 (`EdgeRotations.lean`, `prop10_parabola_chains_general`) and the identification for m = 3, 4 (`ClassN4.lean`, `prop10_link_N4`; `ClassN5.lean`, `prop10_parabola_chains`). The external the external script (I) recomputes (a)–(c) for m = 3, …, 8. ∎

## 14. Proof of Corollary 11 and the main classification

(a) is Theorem 0.

(b) The first chain of equivalences is Theorems 4 and 5(e). For the second statement, by Theorem 4 and Theorem 5(a) the multi-chirotope classes at N = 4, 5 are C±, the 30 four-chirotope classes, and nothing else. Each of these 32 classes has two chirotopes that differ exactly on the triples through one edge (`ClassN4.lean`, `N4_Cplus_hasOneEdgeFlip`; `ClassN5.lean`, `N5_multi_hasOneEdgeFlip`). This is a finite comparison of exact sign vectors. The rotation differences of Theorem 9(a) hold for every such pair by `EdgeRotations.lean` §2.

(c) Theorems 1, 6, 9 and Proposition 10.

The addendum to (b), that at N = 6 the 120 classes of Theorem 12(b) contain no one-edge-flip pair, is Theorem 12(b).

(d) Propositions 7 and 8, with Theorem 1. A triangular single-chirotope class satisfies both conjectures, and by Proposition 10 there is also a triangular class that fails them. So at N ≥ 6 the hull size does not decide the conjectures.

(e) Theorem 12(c), with Theorems 9 and 13 for the two kinds of multi-chirotope classes (Theorem 12(b)).

Parts (b) and (e) cover exactly 4 ≤ N ≤ 6. Having one chirotope is exactly constancy of the orientation on every ordered triple, proving the main classification.

(f) Theorem 14(c) gives the equivalence for global realizability. For class equality, R(E) ⊆ Λ(E) ∩ Σ always holds by definition and Lemma 3. If equality holds, any array in (f) has θ(d) = θ(Q) for some Q ∈ E by Theorem 14(c). Lemma 4 makes its distances a positive multiple of d. Conversely, if every such array has a scaled drawing Q ∈ E, its angles agree with θ(Q) by triangle similarity. The set identity in Theorem 14(c) then gives Λ(E) ∩ Σ ⊆ R(E). Theorem 13(c) exhibits a planar array for which this extra membership condition fails. ∎

## 15. Proof of Theorem 12 (N = 6)

**(a)** 
The census is checked in Lean in `ClassN6.lean`.
1. *Reduction to 16 seeds.* Every realizable chirotope on 6 labels satisfies the filters (P4) and (GP3) (§11, Proposition 7, item 1). Let χ be any sign vector passing both filters on 6 labels. Its restriction to labels 1–5 passes the N = 5 filters, so by §7(a) a relabelling and possibly a reflection take this restriction to one of the three N = 5 seeds. Extend the relabelling by fixing 6 and, if reflecting, negate all 20 signs. The resulting extension still passes both filters, since relabelling permutes the determinant identities up to sign and reflection negates each determinant. A pruned depth-first search over the 10 signs of the triples containing label 6, cutting a branch as soon as (P4) fails and testing (GP3) on complete sign vectors, visits 3,207 nodes over the three seeds. Each of its 140 survivors is matched, by an explicit relabelling and reflection, to one of 16 integer configurations (`seed6Int`). So every sign vector passing the filters lies in the orbit of one of the 16 seeds under the 720 relabellings and the reflection (x,y) ↦ (−x,y) (`valid6_in_seed_orbit`). The image of a configuration is a configuration, so every such sign vector is realizable.
2. *Count.* An invariant unchanged by relabelling and reflection takes 16 different values on the seeds, so the 16 orbits are disjoint (`seed6Orbit_disjoint`). A search for the stabilizer of each seed, pruned by an edge-split invariant (770 nodes over the 16 seeds), gives the stabilizer orders. Orbit–stabilizer then gives orbit sizes summing to 11904 (`seed6Orbit_card`, `realizableChirotopes_6_ncard`). So there are exactly 11904 realizable chirotopes.
3. *Classes.* By Lemma 2 the radial system of a configuration is the majority-rule function of its chirotope, so the nonempty classes correspond to the distinct values of this function on realizable chirotopes, and the chirotopes of a class are the corresponding fibre. For each seed, a pruned search lists every filtered sign vector with the radial system of the seed (2,998 nodes over the 16 seeds). This gives the fibre size of the seed's class (`seed6_class_fibre_card`). Relabelling and reflection preserve fibre sizes. Double counting, with each class of fibre size k holding k realizable chirotopes (`ncard_classes_mul_fibre`), gives 9048 classes, with fibre sizes 1 (7344 times), 2 (840), 3 (720) and 5 (144).

The external the external script (A/G/J) recomputes these numbers by another route. It enumerates the filtered sign vectors directly and evaluates all 20 orientation determinants of the 16 · 720 · 2 seed images in integer arithmetic. This is a consistency check outside the Lean package.

**(b)** Whether two sign vectors differ by a one-edge flip is a finite comparison. Five of the 16 seeds have a class with more than one chirotope; their orbits hold the 1704 multi-chirotope classes. For four of them the radial fibre contains a one-edge-flip pair (`ClassN6.lean`, `seed6_hasOneEdgeFlip`), and their orbits hold 1584 classes. The fifth seed lies in the orbit of E_pin, whose chirotopes are χ₊ and χ₋ (`seed9_in_symmOrbitClass_E_pin`), which has no one-edge-flip pair (`Pinwheel.lean`, `E_pin_not_hasOneEdgeFlip`). So the other 120 classes are exactly the images of E_pin under the 720 relabellings and the reflection (Relabelling, §1: both act on classes, and on chirotopes by π_* and by negation). E_pin has two chirotopes, so each of the 120 has two.

**(c)** A single-chirotope class satisfies both conjectures by Theorem 1. A class with a one-edge-flip pair fails both by Theorem 9. Each of the other 120 classes fails Conjecture 1 by Theorem 13(b) or (b′), transferred by (d). Failure of Conjecture 1 implies failure of Conjecture 2, because R(E) consists of realizable vectors. Since (a) and (b) leave no other kind of class, the three conditions are equivalent. ∎

## 16. Proof of Theorem 13 (the flip-free class E_pin)

Labels are 1-based. A = {1,6}, B = {2,3}, C = {4,5}.

**(o)** P₊ and P₋ have integer coordinates. In Lean (`Pinwheel.lean`) their chirotopes are computed with exact integer determinants (no zero determinant) and equal the two sign strings printed in `target.md`. Their majority-rule radial systems coincide, so they lie in one class E_pin. Comparing the strings, they differ exactly on the 8 transversal triples 124, 125, 134, 135, 246, 256, 346, 356, where χ₊ is + and χ₋ is −. A one-edge flip of {u,v} changes exactly the 4 triples containing {u,v}, so this is not a one-edge flip. Every triple not transversal has two labels in one pair and so lies in a block; on these triples χ₊ = χ₋ =: χ_E. Hull vertices are read off with Lemma 2″.

On A∪B, B∪C and C∪A the signs of χ_E in lexicographic order of increasing triples are respectively (−,−,−,−), (+,+,+,+) and (−,+,+,−). All three blocks are therefore convex in P₊ by the table in §6. By Restriction (§1), every member of E_pin induces the same radial system as P₊ on each block. Theorem 4 makes each such four-label class single-chirotope, so all 12 block signs are fixed throughout E_pin.

With those signs fixed, assign either sign independently to each of the eight transversal triples and extend by alternation. Of the 256 assignments, 20 give the same majorities as χ₊ in Lemma 2 at every node for every increasing triple of other labels. Retain only those passing (P4) on every four-set and (GP3) at every label for every four-set of other labels (§7(a)). This leaves just the all-positive and all-negative transversal assignments. Both filters are necessary for every configuration, and P₊ and P₋ realize the two survivors. Thus the chirotope fibre of E_pin is exactly {χ₊, χ₋} (`classChirotopes_E_pin`).

**Lemma K (Kawasaki relation).** Let P be a configuration whose chirotope has constant transversal sign for (A,B,C). Then θ(P) satisfies the Kawasaki relation at each of the 6 nodes.

*Proof.* Let x be a node and {y_0,y_1}, {z_0,z_1} the two other pairs. For y ∈ {y_0,y_1} and z ∈ {z_0,z_1}, the triple (x,y,z) is a fixed permutation of (a,b,c) with a ∈ A, b ∈ B, c ∈ C (it depends only on which pairs contain x and y), so σ := χ(x,y,z) does not depend on y and z. By Lemma 1, α_x(y,z) = σ θ_x(y,z). The four signed angles going around x from y_0 to z_0 to y_1 to z_1 and back to y_0 sum to a multiple of 2π (the directions telescope):

 α_x(y_0,z_0) + α_x(z_0,y_1) + α_x(y_1,z_1) + α_x(z_1,y_0) ≡ 0 (mod 2π).

Since α_x(z,y) = −α_x(y,z), this is σ [θ_x(y_0,z_0) − θ_x(y_1,z_0) + θ_x(y_1,z_1) − θ_x(y_0,z_1)] ≡ 0 (mod 2π). The bracket is (θ_x(y_0,z_0) + θ_x(y_1,z_1)) − (θ_x(y_1,z_0) + θ_x(y_0,z_1)), a difference of two numbers in (0, 2π), so it lies in (−2π, 2π) and is 0. Exchanging the roles of the two pairs, or of y_0 and y_1, changes the relation only by a sign, so it is well defined. ∎

**(a)** Let H be the 38 rows: the 20 relations (T), the 12 relations (S_{χ_E}) at a node of a block with the other three labels of that block, and the 6 Kawasaki relations.

*H holds on Λ(E_pin).* Let P ∈ E_pin, so χ_P ∈ {χ₊, χ₋}. (T) holds by Lemma 1. A block relation at node i involves only the signs of triples inside the block, where χ_P = χ_E, so it holds on θ(P) by the remark after Lemma 1. χ₊ and χ₋ both have constant transversal sign, so the Kawasaki relations hold by Lemma K. Thus R(E_pin) lies in the affine space {θ : Hθ = h}, and so does its affine hull Λ(E_pin).

*Upper bound.* The 38 × 60 coefficient matrix has rank at least 34, certified in Lean by an exact unimodular integer inverse for a 34 × 34 block (`Pinwheel.lean`, `eqMatrixPin_rank_ge`). The system is consistent, since it holds on the non-empty set R(E_pin). So {Hθ = h} is an affine space of dimension at most 60 − 34 = 26, and dim Λ(E_pin) ≤ 26. (M = 6 · 5 · 4 / 2 = 60.)

*The functional ℓ.* Write out (S_χ) at node 1 with the ordered triple (2,4,6), at node 2 with (1,3,4), at node 4 with (1,2,5), and (T) for {1,2,4}. From the sign strings:
- for χ₊: (χ(1,2,4), χ(1,4,6), χ(1,6,2)) = (+,+,+), (χ(2,1,3), χ(2,3,4), χ(2,4,1)) = (+,+,+), (χ(4,1,2), χ(4,2,5), χ(4,5,1)) = (+,−,−). The three relations read θ_1(2,4) + θ_1(4,6) + θ_1(2,6) = 2π, θ_2(1,3) + θ_2(3,4) + θ_2(1,4) = 2π, θ_4(1,2) − θ_4(2,5) − θ_4(1,5) = 0;
- for χ₋: the signs are (−,+,+), (+,+,−), (−,−,−), and the relations read −θ_1(2,4) + θ_1(4,6) + θ_1(2,6) = 0, θ_2(1,3) + θ_2(3,4) − θ_2(1,4) = 0, −θ_4(1,2) − θ_4(2,5) − θ_4(1,5) = −2π.

With (T): θ_1(2,4) + θ_2(1,4) + θ_4(1,2) = π, minus the three relations plus (T) gives, for χ₊, ℓ(θ) = −2π − 2π − 0 + π = −3π; minus the three relations minus (T) gives, for χ₋, ℓ(θ) = 0 + 0 + 2π − π = π. (Expanding each combination yields exactly the six terms of ℓ; in Lean, `ellPin_on_chiP` and `ellPin_on_chiM`.) By Lemma 1 these relations hold on θ(P) whenever χ_P = χ₊, respectively χ₋, which gives the two values of ℓ in (a).

*ℓ vanishes on the rotation vectors.* Fix χ ∈ {χ₊, χ₋}. By §4, Step 4, every δ^{ab}(χ) satisfies the homogeneous form of every relation (S_χ) and (T). ℓ is the linear part of a combination of such relations for χ (above), so ℓ(δ^{ab}(χ)) = 0. The rotation vectors have rank 25. In Lean the lower bound is an integer left-inverse certificate shipped in `Pinwheel.lean` §4: 25 of the rotation vectors (`rot6Cols`) restricted to 25 slots (`rot6Rows`) form an integer 25 × 25 matrix V, and the shipped integer matrix B = `rot6B` satisfies B·V = 2·I, checked entrywise through the sparse column lists `rot6ColNz` and `rot6ColNz_ok`; `finrank_span_ge_of_left_inv_int` (`CertHelpers.lean`) turns this into rank ≥ 25 inside `E_pin_part_a`. Separately, the external the external script (K) recomputes the 30 zero values and the rank; it is not part of the Lean check. Indeed, each chirotope gives 15 unordered edges, each indexing one vector in 60 coordinates. The two endpoint labels are exactly the nodes with nonzero slots, so distinct edges give different vectors. For the same edge the two vectors agree precisely when no transversal contains it, since the chirotopes differ exactly on transversal triples. This happens just for 16, 23 and 45. The external script also compares the vectors directly and counts 30 − 3 = 27 distinct ones.

*Lower bound.* By Proposition 2(a), applied to P₊ and to P₋, all 30 indexed rotation vectors lie in T(E_pin). They span a space of dimension 25 on which ℓ vanishes. The vector u = θ(P₋) − θ(P₊) also lies in T(E_pin), and ℓ(u) = π − (−3π) = 4π ≠ 0, so u is not in that span. Hence dim T(E_pin) ≥ 26.

So Λ(E_pin) ⊆ {Hθ = h}, with 26 ≤ dim Λ(E_pin) ≤ dim {Hθ = h} ≤ 26. Hence Λ(E_pin) = {Hθ = h}, of dimension 26. This proves (a).

**(b)** *The certificate.* For x > 0 and two labels X = {x_0, x_1} forming one pair and Y = {y_0, y_1} forming the next pair, let G_{XY}(x) be computed as follows: put p_{x_0} = (0,0), p_{x_1} = (x,0); for y ∈ Y put p_y at distance |Δ_{x_0} Δ_y| from p_{x_0} and |Δ_{x_1} Δ_y| from p_{x_1}, on the side of sign χ_E(x_0,x_1,y), that is p_y = (u, χ_E(x_0,x_1,y) √(h²)) with u = (|Δ_{x_0}Δ_y|² − |Δ_{x_1}Δ_y|² + x²)/(2x) and h² = |Δ_{x_0}Δ_y|² − u²; and return |p_{y_0} p_{y_1}|. Put F(a) = G_{CA}(G_{BC}(G_{AB}(a))) − a, where AB uses (X,Y) = (A,B), BC uses (B,C), CA uses (C,A).

The Lean Solution (`Pinwheel.lean` §5, `E_pin_part_b`) evaluates this in exact rational interval arithmetic. Interval endpoints are exact rationals, and each operation is proved to enclose the true real value. Each square root is enclosed by a rational witness interval, checked against its radicand; there are nine such witnesses for the three block steps. Over the whole bracket I = [lo, hi], lo = 15807105787/5000000000, hi = 1264568463/400000000, it checks:
1. every h² that occurs has a positive lower bound, so each step is defined and continuous on I (and the intermediate lengths b = G_{AB}(a) ∈ I_B, c = G_{BC}(b) ∈ I_C are positive);
2. in each of the three placed blocks, all four triples have the strict sign χ_E (the determinant enclosure excludes 0 on the correct side);
3. F(lo) > 0 and F(hi) < 0, evaluating F at the two rational endpoints as point intervals.

By continuity and the intermediate value theorem (Mathlib's `intermediate_value_Icc'`) there is a* ∈ I with F(a*) = 0. Put b* = G_{AB}(a*) and c* = G_{BC}(b*). Then G_{CA}(c*) = a*.

*Blocks.* The placement for G_{AB}(a*) is a set of four points on the labels {1,6,2,3} with |p_1p_6| = a*, cross distances those of Δ, and |p_2p_3| = b*; by item 2 its chirotope is χ_E on this block, so it is a configuration. The same holds for {2,3,4,5} (with b*, Δ cross distances, c*) and {4,5,1,6} (with c*, Δ cross distances, G_{CA}(c*) = a*). These are exactly the restrictions of d to the three blocks.

*d is a length array.* Set d_{xx} = 0 for every x and use the prescribed length of each unordered pair in both orders. Then d_{xy} = d_{yx} > 0 for x ≠ y because a*, b*, c* are positive and the points of Δ are distinct. A triple with two labels in one pair lies in a block, and its three lengths are side lengths of a non-degenerate triangle of the block configuration, so they satisfy the strict triangle inequalities. A transversal triple has all three lengths from Δ, which is a configuration with integer coordinates (`Pinwheel.lean`, `isConfig_Delta_pin`).

*θ(d) ∈ Λ(E_pin) ∩ Σ.* θ(d) ∈ (0,π)^60. It satisfies (T) (angle sums of triangles). The angles at slots inside a block are those of the block configuration, which has chirotope χ_E there, so the block relations (S_{χ_E}) hold by Lemma 1. The angles at transversal slots are those of Δ, and every Kawasaki relation uses only transversal slots; Δ has constant transversal sign (`Pinwheel.lean`, `chirotopeOf_Delta_pin`), so Lemma K applied to Δ gives the Kawasaki relations. By (a), θ(d) ∈ Λ(E_pin). By the last sentence of Lemma 3, θ(d) ∈ Σ.

*Not realizable.* For points x_0, …, x_3 in a Euclidean space let G be the Gram matrix of x_i − x_0, i = 1, 2, 3. In the bordered Cayley–Menger matrix, subtract the row of x_0 from the rows of x_1, x_2, x_3 and then the column of x_0 from their columns. The entry at (x_i, x_j), i, j ≥ 1, becomes |x_ix_j|² − |x_ix_0|² − |x_0x_j|² = −2G_{ij}; the border entries in those rows and columns become 0, while row and column x_0 keep the border entry 1. Expanding along the border row gives CM = −det(−2G) = 8 det G. If the four points lie in a plane, the three vectors x_i − x_0 are linearly dependent, so det G = 0 and CM = 0. (For any four points, det G ≥ 0, since G is a Gram matrix.)

Suppose θ(d) = θ(Q) for a configuration Q. By Lemma 4, |q_xq_y| = λd_{xy} for all x ≠ y, with λ > 0. Then CM_{2346}(λd) = 0. Each entry d² scales by λ², and the bordered 5 × 5 determinant is homogeneous of degree 3 in these entries, so CM_{2346}(λd) = λ⁶ CM_{2346}(d). But in Lean CM is expanded exactly as a 22-term polynomial in the squared lengths (`cayleyMenger4_eq_poly`). Among the three solved lengths only b* = d_{23} occurs in these two determinants; the other squared lengths are integers from Δ. With β = b*² they factor as

 CM_{2346}(d) = (37 − β)(962β − 397890) and CM_{1234}(d) = (37 − β)(778β − 246770).

The enclosure I_B gives 0 < b* < 6.08, so 0 < β < 37. The first factor is then positive and the second is negative in each, so both determinants are negative (0-based in Lean: `cayleyMenger4 d 1 2 3 5 < 0` and `cayleyMenger4 d 0 1 2 3 < 0`). So CM_{2346}(d) < 0, a contradiction. Hence θ(d) is not realizable, and class-wide Conjecture 1 (and so Conjecture 2) fails for E_pin. The external the external script (L) evaluates both determinants by another route, in floating-point interval arithmetic with d_{16}, d_{23}, d_{45} replaced by their enclosures, and prints the rounded midpoints −287809.9 and −173292.8 of its determinant enclosures. A separate numerical check there uses the three distance midpoints mid(I_A), mid(I_B), mid(I_C) independently in slots 16, 23, 45. Those midpoints need not solve the block equations. Neither diagnostic enters the proof.

**(b′) An explicit family without root isolation.** Fix t > 2. Start with U(t) as in the statement. Its eight transversal determinants D_{abc} in lexicographic product order (a,b,c) ∈ A × B × C, with each pair increasing, are

 (−5t−12, −6t−18, −7, −12, −4t−8, −5t−12, −4, −7).

All are negative. For completeness the other twelve determinants of U(t), in increasing triple order within the blocks AB, BC, AC respectively, are

 (−3t−3, −t, 1, −2t−2), (2t+2, 3t+3, t, −1), (−6, 4, 6, −4).

Thus U(t) is a configuration. For block AB reflect point 2 alone across the line y = x through pair A, sending it to (t,0). For BC reflect it instead across y = −x through C, sending it to (−t,0). Leave AC unchanged. Each reflection preserves the distances from 2 to the two points on its axis and changes the squared distance to point 3 to t² + 1. Thus these drawings have precisely the prescribed block lengths. The four determinants in each drawing, again for increasing triples in lexicographic order, follow by expansion of D:

| block | triples | determinants | signs relative to χ_E |
|---|---|---|---|
| AB | 123, 126, 136, 236 | 2t−3, t, 1, t−2 | all reversed |
| BC | 234, 235, 245, 345 | 2−t, 3−2t, −t, −1 | all reversed |
| AC | 145, 146, 156, 456 | −6, 4, 6, −4 | all unchanged |

These strict signs show that every block triple is a nondegenerate triangle. The transversal triples still have their original distances and angles from U(t), so all strict triangle inequalities hold. The angles satisfy (T) and all ordered sine tests by triangle geometry and Lemma 3. Reversing every sign in one block negates both sides of each of its (S) equations, so all twelve block equations hold. Lemma K applied to U(t) gives all six remaining equations because only transversal angles occur in them. Part (a) gives θ(d(t)) ∈ Λ(E_pin).

Suppose there is a Euclidean drawing of these distances in any dimension, rescaled to remove the common factor. Let O be the midpoint of 15, a segment of length 6. Points 2 and 3 each have equal distances to 1 and 5. By the midpoint identity their squared distances to O are respectively 9 + (t+3)² − 9 and 9 + 2² − 9. The reverse triangle inequality forces d_{23} ≥ (t+3) − 2 = t+1, but (t+1)² − d_{23}² = 2t > 0. This excludes every Euclidean drawing, and Lemma 4 excludes planar realization of the angles. Finally d_{15} is fixed and d_{23} strictly increases, so no two arrays are proportional. The law of sines in connected triples (Lemma 4 applied to arrays as in §17) makes their angle vectors distinct. ∎

**(c)** D′ has integer coordinates. In Lean (`Pinwheel.lean`, `E_pin_part_c`), χ_{D′} is computed with exact integer determinants, and it is checked that χ_{D′} has constant transversal sign, that on each block χ_{D′} equals +χ_E or −χ_E (+ on {1,2,3,6} and {2,3,4,5}, − on {1,4,5,6}), and that neither χ_{D′} nor −χ_{D′} is χ₊ or χ₋.
- θ(D′) satisfies H: (T) by Lemma 1; a block relation (S_{χ_E}) at i holds on θ(D′) by Lemma 1 when χ_{D′} = χ_E on the block, and when χ_{D′} = −χ_E on the block it holds because the relation (S_{−χ_E}) at i, which holds by Lemma 1, is the negative of (S_{χ_E}) at i (all three coefficients and ε change sign); the Kawasaki relations by Lemma K. By (a), θ(D′) ∈ Λ(E_pin). By Lemma 3, θ(D′) ∈ Σ, and θ(D′) is realizable by D′ itself.
- θ(D′) ∉ R(E_pin): if θ(Q) = θ(D′) then, by Lemmas 4 and 5, Q is a similarity image of D′, so χ_Q = ±χ_{D′}, which is neither χ₊ nor χ₋; so Q ∉ E_pin.

Hence Λ(E_pin) ∩ Σ ≠ R(E_pin) also through a realizable vector.

**(d)** Let E′ be one of the 120 classes. By Theorem 12(b), E′ = πE_pin or the mirror class of πE_pin for a relabelling π. Relabelling (§1) maps R, Λ, Σ, realizability, chirotopes, blocks, transversal triples and Kawasaki relations to their images; reflection preserves θ and Λ and negates chirotopes (and (S_{−χ}) is the same equation as (S_χ)). So (o), (a), (b′) and (c) hold for E′ with the transformed data. In particular the hull vertices of the transformed P₊ and P₋ are the images under π of {3,4,6} and {1,2,5}. The two rotations at an edge transform by one injective linear map, so they coincide exactly at the images of {1,6}, {2,3} and {4,5}. This holds for every π and reflection that take E_pin to E′. For (b) fix one array d with its a*, b*, c*. The transformed array d′, with d′_{xy} = d_{π⁻¹(x)π⁻¹(y)}, is a length array and inherits the block realizations, membership in Λ(E′) ∩ Σ, the two negative Cayley–Menger minors at the relabelled quadruples and non-realizability; reflection leaves distances unchanged, so d′ is the same with or without it. In particular d′_{π(x)π(x)} = d_{xx} = 0 for every x. The compared statement (`Challenge.lean`, Theorem 13(d)) states this for d′ itself, with a*, b*, c* and the bounds on a* chosen before E′, π and the reflection. By the Relabelling paragraph class-wide Conjectures 1 and 2 fail for E′. ∎

## 17. Proof of Theorem 14 (length form)

Let θ ∈ (0,π)^M and r(i;j,k) = sin θ_k(i,j) / sin θ_j(i,k) > 0 for distinct i, j, k. Then r(i;k,j) = 1/r(i;j,k).

**Two facts.**
- *(C) Cocycle.* For distinct a, b, c, e, the ordered sine test (5) with corners (a,b,c,e) holds iff r(a;b,c) r(a;c,e) r(a;e,b) = 1. Indeed this product is [sin θ_c(a,b) sin θ_e(a,c) sin θ_b(a,e)] / [sin θ_b(a,c) sin θ_c(a,e) sin θ_e(a,b)], whose reciprocal is f(θ) + 1 in (5) (proof of Lemma 3).
- *(I) Identity, with no test needed.* For distinct j, k ≠ 1, r(j;k,1) / r(k;j,1) = [sin θ_1(j,k)/sin θ_k(j,1)] · [sin θ_j(k,1)/sin θ_1(k,j)] = sin θ_j(1,k)/sin θ_k(1,j) = r(1;k,j).

**(a)** *Necessity.* If θ = θ(d), the triangle angle sums give (T), and the last sentence of Lemma 3 gives every ordered sine test.

*Sufficiency.* Assume (T) and all ordered sine tests. Define d_{xx} = 0 for every x, d_{12} = d_{21} = 1, d_{1j} = d_{j1} = r(1;j,2) for j ≥ 3, and d_{jk} = d_{1j} r(j;k,1) for distinct j, k ≥ 2. All off-diagonal entries are positive.

*Step 1: d_{1j}/d_{1k} = r(1;j,k) for distinct j, k ≥ 2.* If j = 2 this is 1/r(1;k,2) = r(1;2,k), and k = 2 is the reciprocal case. If j, k ≥ 3, then d_{1j}/d_{1k} = r(1;j,2) r(1;2,k), which equals 1/r(1;k,j) = r(1;j,k) by (C) at node 1 with corners (1,j,2,k).

*Step 2: symmetry.* For distinct j, k ≥ 2, d_{jk} = d_{kj} iff d_{1j}/d_{1k} = r(k;j,1)/r(j;k,1) = 1/r(1;k,j) = r(1;j,k) (by (I)), which is Step 1.

*Step 3: d_{ij}/d_{ik} = r(i;j,k) for every triple and every vertex i.*
- i = 1: Step 1.
- i ≥ 2 and 1 ∈ {j,k}: d_{ik}/d_{i1} = r(i;k,1) is the definition (with Step 2 for d_{ik} = d_{ki}); the case k = 1 is the reciprocal.
- i, j, k ≥ 2: d_{ij}/d_{ik} = r(i;j,1)/r(i;k,1) = r(i;j,1) r(i;1,k), which equals 1/r(i;k,j) = r(i;j,k) by (C) at node i with corners (i,j,1,k). This case needs four labels, so it does not arise for N = 3.

*Step 4: triangles.* Fix a triple {i,j,k}. By Step 3, d_{ij} : d_{ik} : d_{jk} = sin θ_k(i,j) : sin θ_j(i,k) : sin θ_i(j,k). By (T) the three angles are positive and sum to π, so there is a non-degenerate triangle with these angles, and by the law of sines its sides are proportional to the sines of the opposite angles. So (d_{ij}, d_{ik}, d_{jk}) is a positive multiple of its side lengths: the strict triangle inequalities hold, and the law of cosines returns the angles θ_i(j,k), θ_j(i,k), θ_k(i,j). Hence d is a length array and θ(d) = θ.

*Uniqueness.* If θ(d) = θ(d′), the argument of Lemma 4 applied to the two arrays (the law of sines holds in each triangle of each) gives d′_{xy} = λd_{xy} for all x ≠ y, with λ > 0. Both arrays have zero diagonal, so d′ = λd entrywise.

**(b)** If θ(d) = θ(Q) for a configuration Q, Lemma 4 gives |q_xq_y| = λd_{xy}, so d is planar up to scale. Conversely, if |q_xq_y| = λd_{xy}, each triangle of Q is similar to the corresponding triangle of d, so θ(Q) = θ(d).

**(c)** Let θ ∈ Λ(E) ∩ Σ. Then θ ∈ (0,π)^M satisfies every ordered sine test, and every relation (T), because (T) holds on R(E) (Lemma 1) and so on Λ(E). By (a), θ = θ(d) for a length array d, and θ(d) ∈ Λ(E). Conversely, for a length array d with θ(d) ∈ Λ(E), θ(d) ∈ (0,π)^M and θ(d) ∈ Σ by Lemma 3. The second sentence follows from (b).

**(d)** Let s = |S| ≥ 4 and relabel S as 1, …, s in increasing order. For P ∈ E, χ_P = χ_S on triples inside S, so each relation (S_{χ_S}) at a node of S with three other labels of S holds on θ(P) (remark after Lemma 1), hence on Λ(E). Let d be a length array with θ(d) ∈ Λ(E). The coordinates of θ(d) at slots inside S form θ(d|_S), since each angle depends only on the three lengths of its triple. So θ(d|_S) satisfies (S_{χ_S}), (T) (angle sums), and all ordered sine tests on S, in particular the hub constraints (Lemma 3). χ_S is an alternating sign function on S. Theorem 1′(a) on the labels S gives a configuration P on S with χ_P = χ_S and θ(P) = θ(d|_S), and Lemma 4 gives |p_xp_y| = λd_{xy} for x, y ∈ S. The configuration P/λ has chirotope χ_S and distance array d|_S. ∎

This statement does not claim that an array all of whose 4-point Cayley–Menger determinants vanish is planar up to scale; Theorem 14 is used only in the forms (a)–(d).
