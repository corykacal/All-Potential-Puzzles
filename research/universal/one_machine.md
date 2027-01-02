> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

Status: PROVED UNDER HYPOTHESES. The hypotheses are the repository's written hardware theorem, four-mover theorem and small-trim collapse, which are not Lean checked or refereed. Given those, Theorems 1 and 2 are proved below. Theorem 3 (impossibility) depends on none of them except in its application to these machines.

# One machine with prescribed rules, solution space, price and departure

## 1. Data and conventions

**Rule complex.** Let K be a finite connected CW complex of dimension at most two. Its vertices are the states. Each edge is oriented and carries a command from a finite list, and each command acts on vertices as a partial injection. So at each vertex at most one a-edge leaves and at most one a-edge enters; loops are allowed. Each 2-cell e is attached along a closed edge walk of length m_e >= 1. A *legal word* from v to w is a signed command word labelling a walk from v to w; the walk is then unique. Two legal words from v to w are *equivalent* if they are related by free insertion and cancellation and by insertion and deletion of 2-cell boundary words where these are legal. This is the edge-path groupoid of K, so equivalence means homotopy of walks in K with ends fixed.

**Control complex.** Let Q have one vertex *, one loop per command, and one 2-cell for each 2-cell of K, attached along its command word. Let R be its 1-skeleton. Labels define a cellular map λ: K -> Q that is the identity on each open 2-cell. It is locally injective everywhere:

* at vertices and on edges because commands are partial injections, so K^1 -> R is an immersion;
* across cells because different open 2-cells, and different corners of one 2-cell, have different images.

**The metric.** Give each edge length 1. Realize a 2-cell with boundary length m as a flat cylinder of circumference m and height H = m/4 + 1, capped by a flat cone made of m triangles. Glue the bottom circle by the attaching walk. *Height* is zero on the 1-skeleton and is distance from the bottom on the cylinder. The part at height at least h = m/4, including the cone, is the *cap*. Call the length metrics d_K and d_Q. They are polyhedral, and λ preserves lengths of paths. Below height H let ρ be vertical projection to the 1-skeleton. It does not increase length.

**Mechanism.** "Mover", "captive region P", "registered pose", "trim" and the two contact conventions are as in ray_hardware.md and loose_path.md. All simultaneous rigid motions, rotations, waits and reversals are allowed. A *play* is a path in P between registered seats. "For small trims" means: fix the trim rates, then take every sufficiently small scale. Each mover has an exposed post.

## 2. Statements

**Theorem 1 (four movers, full visible pose).** For every K as above there is a mechanism with four loose polyhedral movers in a connected enclosure, an embedding j: K -> P with positive clearance, and a continuous r: P -> K with a deformation H_s such that rj = 1, H_0 = 1, H_1 = jr, rH_s = r and H_s j = j. Three marked points on each exposed post determine all poses, so r is a function of visible markers. With seats j(v), and price M(γ) = length of rγ in d_K, conclusions (i) to (v) below hold. For this theorem the partial-injection hypothesis is not needed if words are read as edge walks.

**Theorem 2 (six movers, a shared controller that alone is read).** The mechanism can instead have six movers: a controller group C, W1, W2, U3 and a state group U1, U2, with j, r, H as in Theorem 1. In addition:

* All seats have the same controller pose. Every legal signed word is played with a controller trajectory that depends only on the word, not on the state. U3 rests at zero during these standard plays.
* There is a continuous map λ^ from the displacements of **one exposed marker on each of the four controller bodies** to Q, with λ^ j = λ. For small trims, the decoder W and the price M_c(γ) = length of λ^γ in d_Q, both computed from the controller alone, satisfy (ii) to (iv).

The conclusions, for M in Theorem 1 and for M_c in Theorem 2, are:

* **(i)** Seats correspond to vertices of K.
* **(ii)** Every play γ of finite price from seat v to seat w decodes to a reduced signed word W(γ), which is legal from v to w. Every legal word is playable, and its standard play decodes to its free reduction.
* **(iii)** P strongly deformation retracts to j(K). Two plays with the same ends are deformable into each other exactly when their decoded words are equivalent. Every play lies in the deformation class of its decoded word.
* **(iv)** |W(γ)| <= M(γ) for **every** play. Hence in every deformation class the least price is attained and equals the least length of a word in that class. Over all plays from v to w the least price is exactly the shortest word length. For each budget B, the classes containing a play of price at most B are exactly the classes containing a word of length at most B.
* **(v)** Fix arbitrary poses p, q in P and any set A of paths in K from r(p) to r(q) closed under adding initial and final waits. Then decoding by r is a homotopy equivalence from the plays p to q with rγ in A onto A. In particular A may be an upper bound on length of rγ. So from any hidden pose every continuation can be followed after a visible wait, at no extra r-price.

Plays of infinite price also decode by the rule in Section 4, with |W| finite; the inequality in (iv) is then vacuous. Equation (iv) is stronger than a statement about seat distance: it prices every solution class.

**Theorem 3 (one scalar travel meter is impossible).** Let P be a compact simply connected semialgebraic set (pose region) and f: P -> R any continuous semialgebraic reading. For seats put D(x,y) = infimum of total variation of fγ over paths γ from x to y. Then for any four seats x, y, z, w

    D(x,z) + D(y,w) <= max( D(x,y)+D(z,w), D(y,z)+D(x,w) ).

Consequently, if K is simply connected and contains four vertices lying in order 0, 1, k, k+1 on a closed walk of length m >= 4 with k = floor(m/2), with word distances equal to cyclic distances in that m-gon, then **no** mechanism satisfying (iii) with K has word distance d recovered as D = F(d) by one scalar total-variation meter, for any strictly increasing F. This holds for any number of movers. The smallest example is one square: two commuting one-use commands.

**Two coordinates suffice.** In Theorems 1 and 2 the price can be taken to be the Euclidean travel length of a continuous planar reading.

**Corollary (one fixed machine).** Let K be the presentation complex of a finite presentation with unsolvable word problem, relators of positive length. There is one fixed six-mover machine, with one seat and price read from the controller, for which no algorithm computes the least price of a play in the class of an input word. The least price is zero exactly when the word is trivial. (For a word, its standard play is an explicit representative.)

## 3. The hardware

**Triangulation.** Triangulate the cell discs compatibly with a subdivision of the loops of R. This gives a triangulated-cell structure on Q; pull it back to K. Two barycentric subdivisions of both make them simplicial complexes K0 and Q0, and λ: K0 -> Q0 simplicial, injective on each simplex, and locally injective. Every triangle of K0 is in one closed 2-cell with interior in the open cell, so λ is injective on the set of triangles.

**Theorem 1.** Apply the four-mover theorem of fewer_selectors.md to K0. Its zero-trim solution set S consists of a copy of K and finitely many closed intervals ("spurs"), each attached at one end to a registered vertex. Let r0: P -> S be the hardware retraction, with deformation along which r0 is constant. Let r1: S -> K collapse spurs, along which r1 is constant. Then r = r1 r0, and running the two deformations in succession gives H with all five identities. Departure.md makes the same observation for the earlier four-body construction.

**Theorem 2.** The movers U1, U2, U3, C are those of the four-mover theorem: U_i = t_i u_v for a face v of K0 with i vertices, and C = (t1,t2,t3). Since λ is injective on triangles, U3 already names a triangle of Q0. For i = 1, 2 add a mover W_i:

* a unary ray test W_i in the union of segments [0, w_c] over faces c of Q0 with i vertices, where w_c has i-th coordinate one and its other coordinates in (0,1);
* the displacement test U_i - W_i in the union over v of [0, u_v - w_{λ(v)}].

All the convex pieces in each test contain zero. W_i has the ray certificate. So the hardware theorem applies to six movers.

*Claim: the new tests force W_i = t_i w_{λ(v_i)} and impose nothing else.* The i-th coordinate of the allowed set is zero, so W_i has mass t_i. If t_i = 0 both are zero. Suppose t_i > 0, with labels v and c, and t_i(u_v - w_c) = s(u_z - w_{λ(z)}) with s >= 0. For generic rational directions this is impossible unless c = λ(v):

* No u_v - w_c vanishes, so s = 0 is excluded.
* If z is not v, move the two free coordinates of u_z: parallelism to the fixed nonzero vector u_v - w_c is a proper condition.
* If z = v and c is not λ(v), parallelism says that u_v, w_c, w_{λ(v)} are collinear in the plane where coordinate i is one, which is also a proper condition.

These are finitely many proper polynomial exclusions, so they can be imposed together with those of fewer_selectors.md, which involve only the u's. The claim follows.

The label v_i is locally constant where t_i > 0, so W_i depends continuously on the four-mover solution. Hence the six-mover solution set S projects homeomorphically onto the four-mover one. It is again K with the same spurs, and r, H exist as before.

**The controller image.** Let m: S -> R^12 read (C, W1, W2, U3). On K it is determined by masses and labels λ(v_i). So m j factors through λ and embeds Q; identify Q with its image. On a spur all masses are positive except at its attached end, and there is exactly one bad label pair. By fewer_selectors.md there are two kinds.

* *Kind 12.* v1, v2 are faces of v3 but v1 is not in v2. The spur is attached at the vertex of mass t3 = 1. As λ is injective on the simplex v3, λ(v1) is not in λ(v2).
* *Kind 23.* v1 is in both v2 and v3, but v2 is not in v3. The spur is attached at t1 = 1. Here λ(v2) is not in λ(v3): otherwise the edge v2' of v3 with λ(v2') = λ(v2) contains v1, since λ is injective on v3, and local injectivity at v1 gives v2' = v2, a contradiction.

So the interior of a spur image has labels that do not form a chain, and it misses Q. For fixed controller labels and a fixed mass fraction, the images are initial intervals from the same attached vertex, and their union is one such interval. Images with different labels or fractions meet at most at attached ends. Thus m(S) is Q with finitely many arcs attached. Let c: m(S) -> Q collapse the arcs. Then **c m = λ r1 on S**.

Let ν retract a neighborhood of the compact polyhedron m(S) in R^12 onto m(S). Let m^(p) be the displacement of one marker on each controller post, and put λ^ = c ν m^. At a registered pose orientations are nominal, so m^ j = m j and λ^ j = λ exactly. For fixed rates, as the scale tends to zero every captive pose converges uniformly to r0(p) (loose_path.md: the maximum displacement in the deformation tends to zero). Hence m^(p) - m(r0(p)) tends to zero uniformly, and by uniform continuity

    sup over p in P of d_Q( λ^(p), λ r(p) ) -> 0.        (*)

All seats have λ = *, so they have the same controller pose. The play jα of a walk α has controller pose determined by λα, which depends only on the word. It has U3 = 0 because the 1-skeleton carries no triangle label. This proves the first bullet of Theorem 2.

## 4. Decoding and price

**Close-lift lemma.** There is η0 > 0, and for each 0 < η < η0 an ε > 0, such that if x, y: [a,b] -> K have d_Q(λx(t), λy(t)) < ε for all t and d_K(x,y) < η at one time, then d_K(x,y) < η at all times.
*Proof.* By compactness and local injectivity, λ is injective on every ball of some radius 2η0. The set of pairs with η <= d_K <= η0 is compact and λ separates each of its pairs, so d_Q of the images has a positive minimum on it. Take ε smaller. Then the times with d_K < η equal those with d_K <= η0, a set both open and closed. ∎

**Decoder on Q.** Let κ be a loop at * in Q. Consider the maximal open intervals (s,t) on which κ is in an open 2-cell and which reach its cap. There are finitely many by uniform continuity, since each includes a move from height 0 to height at least 1/4. On such an interval replace κ by a shortest arc of the boundary circle from its first to its last foot, where the feet are the limits in the closed model disc; break ties by the given orientation. Everywhere else replace κ by ρκ. The result β is a continuous loop in R. Define W as its reduced word.

*Price.* |W| <= length β <= length κ. The first inequality holds because the reduced loop is shortest in its homotopy class in a graph. For the second, ρ does not increase length, and a replaced piece has length at least 2h = m/2, which is at least the length of the shortest arc.

The same rule for a path κ in K between vertices gives β in K^1 and a reduced walk W with |W| <= length κ. Here κ and β are homotopic in K with ends fixed: below the caps use ρ, and on each replaced interval use that the closed model disc is simply connected.

**Theorem 1.** Apply the rule in K to κ = rγ. This gives (ii) and |W| <= M. For a walk α, r jα = α, so W is its reduction and M(jα) = |α|. By the retraction, plays modulo deformation are paths in K modulo homotopy with fixed ends. That set is words modulo equivalence by the cellular description of the edge-path groupoid. As κ is homotopic to β, γ lies in the class of W(γ). This gives (iii). The lower bound in (iv) applies |W(γ)| <= M(γ) to a play in the given class, and the standard play of a shortest word in the class attains it.

**Theorem 2.** Let γ be a play from v to w. Put κ_Q = λ^γ and κ_K = rγ. By (*), λκ_K is within ε of κ_Q, with ε as small as desired. Let β_Q and W come from κ_Q. We show that W is legal from v to w and represents the class of κ_K.

1. *Outside replaced intervals* κ_Q is below the cap height h, so κ_K is below h + ε < H, and ρκ_K is defined. Also λρκ_K = ρλκ_K is within ε of ρκ_Q, because a short geodesic stays below height H and ρ does not increase length.
2. *On a replaced interval [s,t]* in cell e, κ_Q is the image of a path in the closed model disc. Map that path to K by the attaching map of e; call it κ'. Then λκ' = κ_Q. At a time when κ_Q has height h >= 1/4, κ_K is in the same open cell, where λ is the identity, and the two points are close. By the close-lift lemma κ' stays within η of κ_K on all of [s,t].
3. Define β_K as ρκ_K outside these intervals and, inside each, the attaching-map image of the same boundary arc used in β_Q. Join the pieces at each s and t by geodesics of length O(η) in K^1. These exist because κ'(s) is in K^1 and is close to κ_K(s), hence to ρκ_K(s). This is a path in K^1 from v to w.
4. In R, λβ_K is uniformly within O(η + ε) of a reparametrization of β_Q with pauses, with the same ends. So they are homotopic in R, and both reduce to W. Since K^1 -> R is an immersion, the reduced walk of β_K maps to a reduced word. That word is W. Therefore **W is legal from v to w**, and its walk is the reduction of β_K.
5. In K, κ_K is homotopic to β_K with ends fixed. Use ρ outside the intervals. Inside them pass from κ_K to the uniformly close κ', with short end tracks, and then to the arc in the simply connected disc. Uniformly close paths in a finite polyhedron are homotopic with short end tracks, and for small η these tracks match the geodesics in step 3.

Together with |W| <= length κ_Q = M_c(γ), this proves the lower bounds and the class statement for the controller decoder. The standard play of a walk α has λ^ jα = λα, so W is the reduction and M_c = |α|. The rest is as in Theorem 1. ∎

**(v)** is the path theorem of departure.md applied to r, j, H. Its only hypotheses are the five identities. It is stated for r and not for λ^: the hidden adjustment in the waits may move λ^ slightly and is not bounded in M_c. Waits cannot be dropped in general: departure.md proves that, for semialgebraic decoders on strict clearance regions, a graph with a vertex of valence three does not admit immediate departure from every pose.

**Planar price.** Q and K with these metrics are finite 2-dimensional polyhedral spaces. Zalgaller's theorem (Petrunin and Yashinski, *Lectures on piecewise distance preserving maps*, arXiv 1405.6606, Theorem 1.3) gives a piecewise distance preserving map φ to the Euclidean plane. Such a map preserves path lengths. So the Euclidean length of φλ^γ, respectively φrγ, equals the price.

**Corollary.** K has one vertex and each generator acts as the identity of a one-element set, so the hypotheses hold. By (iii) the class of a word is its group element. By (iv) the least price is its word length in the generators, which is zero exactly for the trivial element. An algorithm computing it would solve the word problem. ∎

## 5. Proof of Theorem 3

Triangulate P with f affine on simplices. This exists for continuous semialgebraic functions on compact sets and is the triangulation theorem used in loose_path.md.

*Piecewise linear paths suffice.* Take a path γ and a closed simplex σ1 containing γ(0). Replace γ up to its last time in σ1 by the straight segment. Variation does not increase, as f is affine there. After that time γ never returns to σ1, and its current point lies in another closed simplex that it meets again at arbitrarily close later times. Repeat. There are finitely many simplices, so this stops at a piecewise linear path of no greater variation.

Given δ > 0, join x to y, y to z, z to w and w to x by piecewise linear paths of variation at most D + δ. Their loop bounds a piecewise linear disc g: Δ -> P since P is simply connected. The function fg is piecewise linear on Δ. Its Reeb graph G (components of level sets) is a finite graph. The quotient Δ -> G has connected fibres, so it is surjective on fundamental groups, and G is a tree. Give each edge of G its height variation as length, and let τ be the resulting distance. Every path in G lifts to Δ up to motion inside level components, so points of Δ at tree distance τ are joined by paths of variation τ. Applying g gives D <= τ for all pairs of the four points. For the four consecutive pairs τ <= D + δ, since a boundary path of that variation projects to G. A tree metric satisfies the four-point inequality. So

    D(x,z)+D(y,w) <= τ(x,z)+τ(y,w) <= max(τ(x,y)+τ(z,w), τ(y,z)+τ(x,w)) <= max(D(x,y)+D(z,w), D(y,z)+D(x,w)) + 2δ.

Let δ tend to zero. ∎

*Consequence.* If P deformation retracts to K, it is simply connected. In the m-gon let x,y,z,w be at 0, 1, k, k+1. The opposite pairs have distances {k,k} for both parities. The other two sums use {1,1} and {k-1,k-1} for even m, and {1,1} and {k-1,k} for odd m. Since k >= 2, each is strictly smaller after applying a strictly increasing F. This contradicts the inequality. For strict clearance, P is {F0 < e} in the notation of loose_path.md. Any finite set of paths and a null-homotopy lie in some {F0 <= e'} with e' < e, which retracts to K by the same collapse. Apply the argument there, with an arbitrarily small loss in D, and let the loss tend to zero.

*Scope.* The theorem concerns total variation of one scalar reading. It does not exclude one scalar charge of another type, such as the length in Theorems 1 and 2 or a count of excursions. It does not cover nonsimply connected K.

## 6. What was machine checked

Command: `python3 -B /home/user/unified/A1/check.py` (under one second, exact integers). One example only: two commuting commands on four states with the square filled, K0 a 3 by 3 triangulated grid (16, 33, 18 faces), Q0 its quotient torus (9, 27, 18 faces).

* λ is simplicial, injective on simplices and on triangles, and locally injective.
* All 54 kind-12 and 148 kind-23 label triples that could carry a spur have controller labels not forming a chain.
* All 31,658 synchronization exclusions hold for one explicit rational choice of directions. For those directions the actual and rival fraction lists of the four-mover theorem are disjoint for each color pair (9,915, 4,309 and 10,349 records). The nonconcurrence condition of that theorem was **not** checked for these directions; its generic proof is relied on.
* The strict domination used in Section 5 holds for 4 <= m < 200. The written argument covers all m.

No solid geometry, continuous decoder, homotopy or Lean statement was checked.

## 7. What each step relies on

| Step | Source |
|---|---|
| Six tests become solids; retraction r0 | ray_hardware.md, hardware theorem |
| Spurs and their attachment, four movers | fewer_selectors.md, "Four movers by ordering the stroke limits" |
| r0 constant in the deformation; displacement tends to zero | loose_path.md, "A single collapse at all small clearances" |
| Waits | departure.md, path theorem |
| Planar price | Zalgaller's theorem, cited source |
| Controller, six movers, decoder, class prices, scalar impossibility | new here |

The closest existing results are free_plate.md (rules, controller and seat price, but no control of extra components and no 2-cells), loose_path.md (graphs, two movers, excursion counts) and fewer_selectors.md (2-complexes, no rules or price). A search of families.csv found no result combining them, and no form of Theorem 3. single_meter.md uses Reeb graphs for a different question. That a function on a simply connected space has a tree as its Reeb quotient is standard; no priority is claimed for it.

## 8. Limits and what remains

1. **Weakest step.** Everything physical inherits the unrefereed four-mover theorem, in particular its claim that each spur is one interval attached to a registered vertex. If only the six-mover hardware theorem without spurs is trusted, the same argument works with more movers and is easier, as the spur paragraph is not needed.
2. The price is a length computed from marker displacements through λ^ or r. It is not raw marker travel, and no mechanical pointer showing it is built. Raw travel can be made large by shaking.
3. The controller statements are proved for fixed trim rates and all small scales. The open box of independent trims keeps Theorem 1 and the r-based conclusions. I have not proved (*) uniformly over that box.
4. Inside a 2-cell, the controller position shows which 2-cell of K is being used, which can reveal the state. The state-independent controller trajectory is claimed for command words only.
5. Hypotheses: K is finite, connected and at most two-dimensional, with no 2-cell attached along a constant walk.
6. Optimality of four and six is open. In particular I do not know whether a controller that alone is read can be had with fewer than six movers when 2-cells are present.
7. Assembly, feature size, force and fabrication are outside the result.
