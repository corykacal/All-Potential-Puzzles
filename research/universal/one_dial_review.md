> A second written check of the proof, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Review R6: the metric results

Reviewed: [one_machine](one_machine.md) Theorem 3 with its consequence, and the planar price. [one_dial](one_dial.md) Theorems 1 to 6 and the Minimal list.
Not reviewed: the hardware, the rest of A1, and A2 Theorem 7 beyond its use of Theorem 2.

## Verdict: SOUND AFTER REPAIR

No theorem is false and no proof step fails. Three small gaps are repaired in full below (R1 to R3). None changes a theorem statement.
Two things outside the proofs need changing:

* **Wording (R4).** Row A- of `TARGETS.md` is false as worded. Four rows of A2's Minimal list omit a hypothesis that their own theorems use. Read literally, three of them contradict A1 Theorem 2.
* **The ratio (E1).** The bound in A2 Theorem 1.1 is correct but is the exact constant only for n = 4. The exact constant is min(⌊n/2⌋, n/3 + 1).

| Item | Verdict |
|---|---|
| A1 Theorem 3, four-point inequality, compact case | SOUND |
| A1 Theorem 3, "no mechanism", including strict clearance | SOUND AFTER REPAIR R1 (one sentence) |
| A1 planar price, citation of Zalgaller | Cited correctly. Repair R3 if some edge lies in no 2-cell |
| A2 Theorem 1.1, ratio bound | SOUND, not sharp for n ≥ 5 |
| A2 Theorem 1.2, block graph criterion | SOUND |
| A2 Theorem 2, two readings | SOUND for distances between points of K^1 (collar made explicit in R2). Not a class-by-class statement, see E5 |
| A2 Theorem 3, directed prices | SOUND |
| A2 Theorem 4, immediate departure | Matches its sources. Not re-proved |
| A2 Theorems 5 and 6, controller only | SOUND with the hypotheses written in them |

## What I certify

Setting: M is a path connected semialgebraic pose region, contact allowed or forbidden, with any number of movers. K is a finite connected 2-complex with edge-path distance d. The maps r: M → K and j: K → M satisfy rj = 1 and jr ≃ 1, and s_v = j(v). A *reading* is a continuous **semialgebraic** g: M → R. D(p,q) is the infimum of the total variation of gγ over all plays γ from p to q. It need not be attained.

* **C1.** Let K be simply connected (b_1(K) = 0 is enough, E2). Then D satisfies the four-point inequality on all of M. If D(s_v,s_w) = F(d(v,w)) for all states and a strictly increasing F, then K^1, ignoring loops and repeated edges, is a block graph. This contains A1 Theorem 3.
* **C2.** For every K, one reading can be exact class by class if and only if the 1-skeleton of the universal cover, ignoring loops and repeated edges, is a block graph. The "only if" holds for every such M, and also for F(length) in place of the length.
* **C3.** In the situation of A2 Theorem 1.1, c_2/c_1 ≥ min(⌊n/2⌋, n/3 + 1). This is at least the note's bound, and it is attained for every n ≥ 4.
* **C4.** For a finite complex of any dimension, the two piecewise linear (PL) readings of A2 Theorem 2 have least summed variation exactly d(x,y) for all x, y in K^1.
* **C5.** A2 Theorem 3 as stated.
* **C6.** A2 Theorem 5 when κ(c) = p(r(c,h)) holds at every pose, and A2 Theorem 6 under (i), (ii), (iii).

I do **not** certify "one scalar travel reading cannot show word length once an undistorted square is filled" without the extra hypotheses in R4. I also do not certify C1 to C3 for readings that are only continuous: there they are false (E4).

## Do the two notes agree?

| Topic | A1 | A2 | Finding |
|---|---|---|---|
| Four-point inequality | compact region, PL disc, Reeb tree | any region, square lemma | Agree. A2 is more general and supplies R1 |
| Excluded complexes | isometric m-gon, K simply connected, any increasing F | not a block graph, any K class by class, linear F | Agree. A2 excludes more complexes, for example the diamond (two filled triangles sharing an edge). A1 allows more F. C1 and E3 join them |
| Two coordinates suffice | Euclidean length of a planar reading, dimension ≤ 2, class by class | sum of two variations, any dimension, distance only | Compatible. The charges and the strengths differ |
| Controller-only decoding | Theorem 2: the controller alone reports a reduced word | Theorems 5 and 6: limits on such decoders | The theorems are compatible. Rows 5, 6, 7 of the Minimal list are not, until reworded |

Why the controller theorems do not clash. A1's word W jumps when a play is pushed across the cap of a 2-cell, so it violates (ii) of A2 Theorem 6. A1's controller map is only uniformly close to λr, so it violates the pointwise identity in A2 Theorem 5. That theorem in fact shows that A1's closeness (*) cannot be improved to equality when two states with different legal commands share the home pose.

Repository check. `lane_plate.md` and `free_plate.md` recover word length exactly from one clipped coordinate, D = 2(L-2)d, for every finite rule system, including ones with commuting squares. This is no contradiction. Those notes show that distinct reduced words are never deformable into each other there, so no relation is filled. By A2 Theorem 1.1 that is forced for every undistorted relation of length at least four.

## Steps, A1 Theorem 3 and planar price

| Step | Result | Reason |
|---|---|---|
| Triangulate P with f affine on simplices | OK | Coste, *o-minimal geometry*, Theorem 4.5: closed bounded set, continuous function to R |
| PL paths suffice | OK | After its last time in a simplex the path never returns there, so each simplex is used once. A segment in a simplex has variation equal to the height difference |
| PL disc | OK | Relative simplicial approximation |
| Finite Reeb graph | OK | Needed only for a PL function on a compact disc. Between consecutive vertex values the disc is a product |
| The Reeb graph is a tree | OK | Connected fibres give surjectivity on π_1 (Calcut, Gompf, McCarthy, Theorem 1.1). Own reason: lift the quotient map to the cover of G belonging to the image of π_1. Each fibre is connected, so it goes to one point, and the lift gives a section of a connected cover. So the cover is trivial |
| Lifting tree paths | OK | Over an open edge use the product. It closes up at the ends because everything is PL. Level components are connected compact polyhedra, so they are path connected and cost nothing. On the disc the infimum is attained |
| D ≤ τ, and τ ≤ D + δ on the four sides | OK | Projection to G keeps the variation, and height is a local isometry on edges of G |
| Infimum not attained | OK | Only paths within δ of the infimum are used |
| Parity of m | OK | m = 2k: {k,k} against {1,1} and {k-1,k-1}. m = 2k+1: {k,k} against {1,1} and {k-1,k}. Since k ≥ 2, both are strictly smaller for every strictly increasing F |
| Strict clearance, regions of `loose_path.md` | OK | The source has one continuous F on a compact chart, legal poses F < e, and F(H_s p) = (1-s)F(p). So all {F ≤ e'} are compact and retract to the same set. (A1 writes F0 for the source's F) |
| Strict clearance, arbitrary mechanism | GAP, repaired | R1 |
| Zalgaller's theorem | OK | arXiv 1405.6606, Theorem 1.3: "Any 2-dimensional polyhedral space admits a piecewise distance preserving map into the Euclidean plane." Length preservation is Exercise 1.1 there. K and Q are finite and polyhedral, also for m = 1 and 2 |
| K or Q not purely two-dimensional | GAP, repaired | R3 |
| Planar price equals the price | OK | The map shortens nothing. If its image of a path has finite length ℓ, split the path at first and last visits to edges and vertices to get d(γ(s),γ(t)) ≤ ℓ(s,t). So infinite prices agree too |

## Steps, A2

| Step | Result | Reason |
|---|---|---|
| A closed Z without a component joining A and C can be avoided by a path from B to E | OK | The sets A ∪ Z_1 and C ∪ Z_2 are disjoint and closed. A generic level has an odd number of ends on B and misses A, C and Z |
| Square lemma | OK | The least t exists by a Hausdorff limit of components. Both sign cases checked. In the positive case use that a continuum missing α has a path connected open neighbourhood missing α |
| Four-point lemma | OK | The two new trips use V(A)+V(C) or V(B)+V(E) exactly. Only path connectedness of level components is used. Finite mutual travel is not needed |
| Semialgebraic level sets are locally path connected | OK | The usual conic structure theorem is often stated for closed sets only, so here is a reason for all. A ∩ B(x,ρ) has finitely many components. One having x in its closure contains x. So the component of x is a neighbourhood of x in A. Connected semialgebraic sets are arcwise connected (Coste, Corollary 3.10). The property passes to covers |
| 1.1, bound 2⌊n/2⌋/(n-2) | OK | Opposite sides have length 1 and 1, or ⌊n/2⌋-1 and ⌈n/2⌉-1 |
| 1.1, bound ⌊n/4⌋ | OK | As written. "Homotopic" must mean with ends fixed. Taking both pairs of edge ends already gives ⌊n/4⌋+1. See E1 |
| 1.2, necessity | OK | A two-connected block minus a vertex is connected, and blocks are induced. Shorter proof in E3 |
| 1.2, sufficiency | OK | The deck group need not act freely on the tree (for a³ it fixes a block node), but only freeness on cells is used: a deck transformation preserving a cell fixes its points. Case a³ computed |
| Theorem 2 | OK | A path reaching depth 1 pays 2N. Any other path pays at least the length of its projection. R2 gives the collar |
| Theorem 3, 1 to 4 and sharpness | OK | V^+ - V^- is the change of g, or of its lift. On an open n-cycle the backward route to step k costs (n-k)(n-1) ≥ k. The proviso in 4 is needed: a parallel open cycle can carry the cheap steps |
| Theorem 4 | OK as citation | `departure.md` (valence at most two) and `section_links.md` (two faces per edge, connected vertex links) say this, with open charts and a continuous section |
| Theorem 5 | OK | Position along edge a near its start is read from c(t) alone. Near state 2 only edges labelled a and starting at state 2 have such points |
| Theorem 6, 1 to 3 and the sufficiency remark | OK | Radial projection off cell centres commutes with the label map. The seven-state example is disconnected as written. Add one further command joining its two parts |

## Repairs in full

**R1, arbitrary mechanisms with strict clearance.** Replace the last three sentences of A1's "Consequence" by: *apply A2's four-point lemma, which needs no compactness.* If P is simply connected, a loop of four near-optimal plays extends to a continuous F: Q → P. The square lemma gives a continuum L in one level of fF joining opposite sides. F(L) lies in one component of a level set of f, which is path connected by the table above, so it gives a play of zero travel. The rest is unchanged.
One should not use the Reeb quotient of an open P itself. For the slit square (-1,1)² minus [0,1)×{0} with f = x, level 0 has two components and both are limits of the same levels on the left. The quotient is not Hausdorff, and D((1/2,1/2),(1/2,-1/2)) = 1 is not attained.

**R2, the collar in A2 Theorem 2.** Triangulate K with K^1 a subcomplex whose edges are divided at their midpoints, and write L for it. After one barycentric subdivision L is full in the triangulation J. The vertices of sd J are the simplices s of J. For each s put h_2(s) = 0 if s is in L and N otherwise, and h_1(s) = f(barycentre of s ∩ L), or 0 if s ∩ L is empty. Extend linearly over sd J. By fullness s ∩ L is one simplex. On the union U of simplices meeting sd L the map s ↦ s ∩ L is a simplicial retraction π, because s_0 < ... < s_k gives s_0 ∩ L ≤ ... ≤ s_k ∩ L. So h_1 = fπ on U. Also h_2 = 0 exactly on K^1, and h_2 = N off U and on its frontier. This is the collar the note asks for, in every dimension.

**R3, edges outside 2-cells.** Glue a flat triangle along each edge that lies in no 2-cell, apply Zalgaller's theorem, and restrict. Lengths of paths in the original complex are unchanged.

**R4, wording.** *Counterexample to row A- of TARGETS.md.* Take the cell [0,3]×[0,1] with corners of the relation s1 = (0,0), s2 = (1,0), s3 = (2,0), s0 = (3,0). Its sides are the three unit segments on the bottom, and the fourth side is the rest of the boundary. Label s1→s2 and s0→s3 by b, and s2→s3 and s1→s0 by a. This is a filled commuting square with word distance equal to cyclic distance. Add one more command c: s1→s0, not filled. Let h(x,y) = ζ(x) with ζ the unit-slope zigzag through 0, 1, 0, 1 at x = 0, 1, 2, 3, and let h run monotonically from 0 to 1 along c. On the cell, travel between two points is |Δx|, and c costs 1. So on the four states D is the metric of a 4-cycle, which is exactly word distance. One PL reading shows it although the square is filled and undistorted. No theorem is contradicted: K is not simply connected, and the filled a-step from s1 costs 3 in its own class.

Suggested text for row A-: *Let a relation of length at least four be undistorted and filled. No single semialgebraic travel reading shows word length class by class. If b_1(K) = 0, for example if K is simply connected, none shows the distance between states either. Two readings always show the distance between states, and in dimension two they can show every class.*

Suggested changes to A2's Minimal list:

* Row 1: "S, D, one semialgebraic reading, **K simply connected**", or "S, one reading, exactness class by class".
* Row 5: C* must read "κ(c) = p(r(c,h)) **at every pose**". With C* as in the Setting, A1 Theorem 2 has all four properties.
* Rows 6 and 7: add "**the decoded value does not change when a play is deformed with fixed seats**". Without it A1 Theorem 2 is a counterexample to both.

## Additions by the referee

These go beyond the notes. They have had no second reader. I claim no priority.

**E1, the exact constant.** *For n ≥ 3, c_2/c_1 ≥ R_n = min(⌊n/2⌋, n/3+1), and a PL reading on the filled n-gon attains R_n.*

*Half-circle lemma.* For continuous u on a disc with boundary circle S, some component of a level set meets S in a set not contained in an open half circle. *Proof.* Let u be PL with quotient q to its Reeb tree, and suppose the lemma fails. By compactness q(S) has a finite open cover O_i and centres z_i such that q^{-1}(O_i) ∩ S lies in the open half circle centred at z_i. With a partition of unity let ψ = Σ λ_i z_i. Then ψ(q(x))·x > 0 on S, so ψq is homotopic to the inclusion of S in R²∖0. But it factors through q(S), a subtree, and is null-homotopic. Contradiction. For general u take PL approximations and a Hausdorff limit of components and of at most three points with 0 in their convex hull (Carathéodory). ∎

*Lower bound.* Let the sides be [i,i+1] on R/nZ. The lemma applied to gF gives points at mutual travel zero: two antipodal ones, or three with complementary arcs at most n/2. Write each as i + θ with 0 ≤ θ < 1. Let x_i, y_i be the travel of side i before and after it, so x_i + y_i ≤ c_2.
(a) If some index gap g satisfies |g - n/2| < 1, as it does for two antipodal points, then v_i, v_j and v_{i+1}, v_{j+1} are both at distance ⌊n/2⌋. So 2c_1⌊n/2⌋ ≤ (x_i+x_j)+(y_i+y_j) ≤ 2c_2.
(b) Otherwise there are three points i ≤ j ≤ k and all index gaps are at most n/2 - 1, with sum n. Then d(v_i,v_{j+1}) = g_1 + 1, and cyclically, while D(v_i,v_{j+1}) ≤ x_i + y_j. Adding three such inequalities gives c_1(n+3) ≤ 3c_2. ∎

*Attained.* A star with legs ⌊n/2⌋/2 gives ⌊n/2⌋. For n/3+1 mark three points at thirds of the circle and let m(v) be the distance from v to the nearest mark. Put vertex v at height n/6 + m(v) over the root. Let two vertices of one arc branch at height min(m,m'), and vertices of different arcs at the root. Then the tree distance is n/3 + |m-m'| in one arc and n/3 + m + m' otherwise. Neighbours are at most n/3+1 apart. In one arc the distance is at least n/3, hence at least the cyclic one. In different arcs let p, q ≤ n/3 be the distances to the separating mark. If m = p or m' = q, the sum is at least p+q. Otherwise it is n-p-q. Let w be the contour of this tree along S. The reading min(w, radius) on the disc realizes it. ∎

**E2, torsion is enough.** In the four-point lemma and in E1, "the loop bounds" may be replaced by "a nonzero multiple of the loop is zero in H_1(M;Z)", for M open or closed in its pose manifold. So b_1(K) = 0 replaces simple connectivity. *Proof.* The loop and a bounding chain lie in a compact semialgebraic X ⊂ M. Let q: X → T be the finite Reeb graph of g|X and Y the image of the loop ℓ. H_1(T) is free and H_1(Y) → H_1(T) is injective, so qℓ is zero in H_1(Y). If qA ∩ qC and qB ∩ qE were empty, choose α: Y → [0,1] equal to 0 on qA and 1 on qC, and β equal to 0 on qB and 1 on qE. Then (α,β) maps Y into the boundary of the square and has degree ±1 on ℓ, a contradiction. For E1 use ψ: q(S) → R²∖0 in the same way. ∎

**E3, criterion for every increasing F.** *Let D = F(d) on the vertices of a connected graph satisfy the four-point inequality, with F(2) > F(1) and F(k) ≥ F(1) for k ≥ 1. Then every block is complete.* *Proof.* Otherwise some block has y adjacent to x and z with d(x,z) = 2, and a path x = u_0,...,u_m = z avoiding y. Put (u|v) = ½(D(y,u)+D(y,v)-D(u,v)). The four-point inequality says (u|w) ≥ min{(u|v),(v|w)}. Consecutive vertices have (u_i|u_{i+1}) ≥ F(1)/2, so (x|z) ≥ F(1)/2. But (x|z) = F(1) - F(2)/2 < F(1)/2. ∎
Conversely, if K^1 is a block graph, the reading of A2 Theorem 1.2 built on K^1 itself gives D = d, for every K.

**E4, the regularity hypothesis cannot be dropped.** This settles the question left open in A2. *For every finite complex K of any dimension there is a continuous h: K → R, equal to the zigzag f on K^1, such that V(hγ) = ∞ for every path with ends in K^1 that leaves K^1.* So one merely continuous reading h∘r is exact, class by class, for every K.

*Proof.* Let X be compact metric and q = (A,B,U,V), with A, B closed and U ⊃ A, V ⊃ B open with disjoint closures. Call a closed set E *q-crooked* if E = E_0 ∪ E_1 ∪ E_2 with E_i closed, A∩E ⊂ E_0, B∩E ⊂ E_2, E_0∩E_1 ⊂ V, E_1∩E_2 ⊂ U and E_0∩E_2 = ∅. Closed subsets inherit this. So does some closed neighbourhood: fatten E_0 and E_2 slightly, then E_1 by much less.
Let G(q,m) be the set of u in C(X) for which there is η > 0 such that, whenever |u'-u| < η, every path γ with V(u'γ) ≤ m has q-crooked image. It is open.
It is dense. Given u_0 and ε, Levin's theorem gives u_1 within ε/2 all of whose level sets have only indecomposable subcontinua. By Krasinkiewicz and Minc every level set is q-crooked, so by compactness there is w > 0 with u_1^{-1}(J) q-crooked for every interval J of length at most w. Let z be a zigzag with |z(t)-t| < ε/2 such that every interval of length w contains n_0+1 successive turning points with total variation at least m+1, where n_0 depends only on m and ε. Put v = z u_1 and η = 1/(4n_0). If |u'-v| < η and u_1γ covers an interval of length w, then V(u'γ) ≥ m+1-2ηn_0 > m. So V(u'γ) ≤ m forces γ into some u_1^{-1}(J).
By Baire some dense G_δ of u lies in all G(q,m), with q from a countable family of ball quadruples of arbitrarily small size. For such u let V(uγ) < ∞ with γ not constant. Choose s < t with γ(s) = a ≠ b = γ(t) and neither value taken in between. Crookedness with A ∋ a, B ∋ b and U, V shrinking to a and b gives s ≤ s' < t' ≤ t with γ(s') near b and γ(t') near a. In the limit s' → t, so t' → t and γ(t) = a, a contradiction. So V(uγ) = ∞ for every nonconstant γ in X.
Now let X run through the compact sets {dist(x,K^1) ≥ 1/k}. By Tietze, restriction from {u in C(K): u = f on K^1} to C(X) is open and onto, so generic such u work for all k. A path with ends in K^1 that leaves K^1 has a nonconstant piece in one of these sets. ∎

**E5, what two readings do not do.** A2 Theorem 2 concerns the least travel over all plays.

* *Dimension at most two.* The same readings are exact class by class if 4N is at least the length of every relation. An excursion to depth 1 stays in one cell e and costs 2N ≥ m_e/2, at least the shorter boundary arc. The note's condition 2N ≥ diam K^1 is not enough: with one state and a^100 filled, N = 1/4 is allowed and the class a^50 costs 1/2.
* *Dimension three.* No two semialgebraic readings on a compact M ≃ T³ are exact class by class, even up to constant factors. *Proof.* A loop in a component Z of a joint level set has zero travel, as have its powers, and π_1 is torsion free. So every Z has trivial image in π_1(M). Cover the plane by small open rectangles, at most three meeting. The components of their preimages, split near the sets Z, give an open cover of M of multiplicity at most three by sets with trivial image in π_1. So the classifying map M → T³, a homotopy equivalence, factors through a complex of dimension at most two (the nerve of the lifted cover modulo the deck group). Then H_3(T³) = 0, a contradiction. ∎ The same argument gives at least n readings for the n-torus, and n zigzags of the coordinates suffice.

## Independent program

`g++ -O2 -std=c++17 -o metric A2_review_R6_metric.cpp && ./metric 1`, about one minute, one thread. D is found by a zero-one breadth-first search whose nodes are simplices, edges and vertices at integer levels. No tree or component is used. Moving inside one simplex at one level is free, and one level costs one. *It is exact.* Every step is a segment. Conversely the distance, extended between levels by min(ψ_t + f - t, ψ_{t+1} + t + 1 - f), is well defined on shared faces and is a 1-Lipschitz function of f in each simplex. So no continuous path is cheaper.

* Seeds 1, 2, 3. Discs up to 28,800 triangles (random diagonals or random edge flips), a sphere, a solid cube, the projective plane, and the cell with a³ filled. Readings: independent values with many ties, permutations, smoothed noise. 9,782,760 quadruples per seed with b_1 = 0, **no violation**.
* Controls (annulus, Möbius band, torus): 16,901, 37,166 and 29,828 violations in the three seeds. On a solid torus the random readings gave none. Positive b_1 permits a violation but does not force one.
* Edge incidence and Euler characteristic of every surface are asserted before use.

`python3 -B A2_review_R6_examples.py`, about 35 seconds: the counterexample in R4; E1 on triangulated discs for n ≤ 12, the explicit tree for n ≤ 80, and linear programs over all planar trees for n ≤ 11; all 995 connected graphs on 2 to 7 vertices (four-point condition if and only if block graph; 142 of the 898 others are not covered by A1's polygon); the relation a³; directed identities; R2 in dimensions 2 and 3, where a depth that is too small does produce shortcuts; essential zero-travel loops for random readings on T³. With `--cross ./metric` both programs and the author's own routine agree on 10,240 distances. The linear programs and the torus sampling use floating point. Both authors' checkers run and print what their notes say.

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| note's bound | 2 | 4/3 | 3/2 | 6/5 | 2 | 2 | 2 | 2 | 3 |
| exact | 2 | 2 | 3 | 3 | 11/3 | 4 | 13/3 | 14/3 | 5 |

## Sources checked

* [Petrunin and Yashinski](https://arxiv.org/abs/1405.6606), Theorem 1.3 and Exercise 1.1: as cited in A1. This also answers A2's remark that it did not check a planar route.
* [Petrunin, arXiv 1003.5621](https://arxiv.org/abs/1003.5621), *Intrinsic isometries in Euclidean space*: is about general compact metric spaces. Its Theorem 1.3 and Corollary 1.4 contain the needed statement in every dimension, so it can be cited beside Zalgaller's theorem for A2's remark.
* [Coste](https://perso.univ-rennes1.fr/michel.coste/polyens/OMIN.pdf), Theorem 4.5 and Corollary 3.10. [Calcut, Gompf and McCarthy](https://arxiv.org/abs/0904.4465), Theorem 1.1.
* [Block graphs](https://en.wikipedia.org/wiki/Block_graph) and the four-point condition: known, attributed there to Howorka (1979) and to Bandelt and Mulder (1986).
* For E4: [Levin](https://eudml.org/doc/212182), and the Krasinkiewicz and Minc criterion as stated in [arXiv math/0010234](https://arxiv.org/abs/math/0010234). I read the statements, not the proofs.
* `families.csv` and the notes contain no four-point or block graph claim.

## Remaining doubt

1. The metric theorems take "M retracts to K" as input. For real machines it comes from hardware notes that I did not review.
2. They are theorems about semialgebraic readings. By E4 this is essential. Every summary should say so.
3. E1 to E5 are new here and unreviewed. For E1 the order of growth is known ([Rabinovich and Raz 1998](https://doi.org/10.1007/PL00009336), lower bound g/3 - 1, seen in later papers). We found no source for the exact constant. E4 also rests on two cited theorems.
4. I did not search widely for prior work on E1. It is the least distortion of an n-cycle in a tree, which has been studied.
