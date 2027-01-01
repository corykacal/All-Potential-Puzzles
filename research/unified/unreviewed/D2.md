> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

**STATUS: PROVED** for the undecidability theorem (every n >= 5), for the stated necessary conditions, and for the equivalence with the PL/smooth four-dimensional Poincare conjecture at source dimension d. The proofs use published theorems listed below and are not in Lean. **The threshold "exactly five"** also uses the repository's decision procedures for n <= 4. **PARTIAL** as a classification in dimension five and up: sufficiency is proved only for a class of links. No claim of priority is made.

# Exact departure in every dimension: what is necessary, and why no algorithm decides it

Model: exit_links.md. K is a finite connected simplicial complex of dimension n. A device is a second-countable manifold P without boundary with a continuous surjection r: P -> |K| that is semialgebraic in open Euclidean charts. *Departure*: every continuous path in |K| lifts on the same clock from every prescribed start. *Both endpoints*: the final pose may be prescribed too. *Section*: a continuous choice of pose over each reading. The dimension of P is not bounded.

## Main statements

**Theorem 1 (necessary conditions, every n).** Suppose K admits departure. Then K is pure, every codimension-one face lies in at most two facets, and for every nonempty face s of codimension c >= 2 with link L (of dimension c-1):

(a) L minus T is connected for every subcomplex T of L with dim T <= c-3;
(b) if c >= 3, pi_1(L minus T) is finite for every subcomplex T of L with dim T <= c-4, T empty included;
(c) if the device also has a section, L is (c-2)-connected.

**Theorem 2 (a sufficient class).** Let L be a finite simplicial complex PL homeomorphic to a smooth triangulation of a closed connected smooth manifold M of dimension m >= 2 that admits a metric of positive Ricci curvature. For every j >= 1 the j-fold suspension of L admits departure, with a standard sphere as pose manifold. If M is simply connected, both endpoints may be prescribed.

**Theorem 3 (no algorithm).** For every n >= 5 there is no algorithm that decides, given a finite connected simplicial complex of dimension n, whether it admits departure. The same holds with "both endpoints", and with "realization by finitely many loose polyhedra as in bridge_atlas.md". The set of complexes that admit departure is not even co-recursively enumerable. So no computable list of obstructions, each correct, catches every failure.

**Corollary (threshold).** Departure is decidable for each fixed n <= 4 (exit_links.md for n <= 3, bridge_atlas.md for n = 4) and undecidable for each n >= 5. The smallest n0 is 5.

**Theorem 4 (adding a section).** For every n >= 6 no algorithm decides whether K admits departure together with a section. For n = 5, an algorithm for "departure with a section on a pose manifold of dimension 5" would recognize the PL four-sphere among closed PL four-manifolds, which is an open problem.

**Theorem 5 (the PL four-sphere hypothesis).** Let SPC4 be: every closed PL four-manifold homotopy equivalent to S^4 is PL homeomorphic to S^4. This is equivalent to the smooth four-dimensional Poincare conjecture. These are equivalent:

(i) SPC4;
(ii) the four-sphere hypothesis of section_links.md holds automatically for every K satisfying its three necessary conditions;
(iii) for every d >= 5, every K of dimension d without boundary ridges satisfying those conditions has a device of dimension d with a section and departure.

So removing the hypothesis from the theorem **as it is stated there, with its dimension bound d,** is equivalent to SPC4. If the bound on dim P is dropped, the unconditional statement is implied by SPC4. Whether it implies SPC4 is not settled here.

## Proof of Theorem 1

Purity, ridges, (c), and (a), (b) for empty T are in exit_links.md. The argument for general T is that of cone_fold.md ("The example fails in every source dimension"), stated there for a cone. It works at every face, as follows.

Let F be the poses in a small open chart ball B of dimension N reading relint s, with B meeting F. Let Z be the union of F and the poses in B reading the open faces s*t, for t a nonempty open face of T. The exit estimate says that the poses in B reading the interior of a face of codimension e have dimension at most N-e. If dim t = i, then s*t has codimension c-i-1. This is at least 2 under (a) and at least 3 under (b). The set Z is relatively closed in B. By the coning argument in exit_links.md, B minus Z is connected under (a) and simply connected under (b). Departure along rays shows that the direction map G: B minus Z -> L minus T is onto. This proves (a).

For (b), lift G to the universal cover of L minus T. Fix a direction q. Its preimage under G is semialgebraic, so it has finitely many components, and each goes to one point over q. Suppose the group is infinite. Choose infinitely many distinct points over q, join consecutive ones by paths, and project to loops. Run loop k on [2^(-k-1), 2^-k] at radius equal to time, with the position along s fixed. The request is continuous at time 0. A lift from a pose in F stays in B for a short time, and at positive times it avoids Z. By unique lifting its directions visit infinitely many points over q, up to one deck transformation. This is a contradiction. QED

*Homology.* Departure alone does not force the homology of a link to be that of a sphere, and gives no bound on its second Betti number: by Theorem 2 the link #_k(S^2 x S^2) has second homology of rank 2k with k arbitrary. Condition (c) is therefore special to sections.

## Proof of Theorem 2

### Step 1. Two lifting lemmas

**Lemma A.** Let M, Q be manifolds without boundary, g a C^2 function on an open set U of M x Q, and X = {g <= 0} compact in U. Suppose that at each point of X with g = 0, either the derivative of g along Q is nonzero, or it is zero and the Hessian of g along Q has a negative eigenvalue. Then the projection X -> M lifts every path from every prescribed start. Moreover the lift can be chosen with g < 0 at all positive times in a short initial interval.

*Proof.* Work in product charts near (y0,q0). If g(y0,q0) < 0, hold q fixed on a neighborhood. Otherwise fix a unit vector v along Q. Consider starts (y1,q1) near (y0,q0) with g <= 0, and put D = |y(t)-y1| + (t-t1).

* First-order case: the v-derivative of g is at most -2a < 0 nearby. Use q1 + (A D)v. Then g <= g(y1,q1) + C|y-y1| - aAD, which is negative for D > 0 when A is large.
* Second-order case: the second v-derivative is at most -2a < 0 nearby. Choose the sign of v so the first v-derivative at (y1,q1) is <= 0. Use q1 + (A sqrt(D))v =: q1 + bv. Since mixed second derivatives are bounded, g <= g(y1,q1) + C|y-y1| + C b|y-y1| - a b^2 <= C D + C A D^(3/2) - a A^2 D. This is negative for small D > 0 when A is large.

The constants and the permitted size of D are uniform on a neighborhood of (y0,q0). By compactness there is one e > 0 such that, from every start in X, each request lifts as long as it stays within e of its initial reading and the elapsed time is below e. Uniform continuity splits any request into finitely many such pieces. QED

**Lemma B.** In Lemma A let 0 be a regular value of g and k >= 2. Put Y = {(x,w) in X x R^k : |w|^2 = -g(x)}. Then Y -> M also has departure. If X -> M allows both endpoints, so does Y -> M.

*Proof.* Lift to x(t) in X and put w(t) = sqrt(-g(x(t))) u(t) with u a path in the unit sphere of R^k. Where w = 0 at an endpoint, u may be chosen freely. QED

### Step 2. Short broken geodesics

Normalize the metric so Ric >= (m-1)b with b > 0. First let M be simply connected. Fix a base point * and a number c > 4 pi^2/b. Choose d > 0 with c - 3d > 4 pi^2/b. For large r define on M^r

    E(x_1,...,x_r) = r * sum_i dist(x_{i-1},x_i)^2,   x_0 = *,

on the open set U where consecutive distances are below the injectivity radius. Taking r large makes {E <= c+d} compact in U, and E is smooth there. Read y = x_r. So Q = M^(r-1) records the other vertices. This is Milnor's finite-dimensional model of paths from * (Morse Theory, section 16), with the final end free.

1. *{E <= c} is contractible.* Replace the broken geodesic w(t) by t -> w(st), take its vertices at times i/r, and let s go from 1 to 0. The energy of the new broken geodesic is at most the energy of w(s.), which is at most s^2 E(w).
2. *c is a regular value of E.* A critical point with free final end is a constant path, at energy 0.
3. *No local minimum with y fixed occurs at a level in [c-3d, c+d].* A critical point with y fixed is an unbroken geodesic of length l = sqrt(E) > 2 pi/sqrt(b). On each half, of length above pi/sqrt(b), the fields sin(.)e_i of the Bonnet-Myers proof have negative total second variation, so each half supplies a negative direction. The two have disjoint supports. So the index is at least 2. It equals the index in this finite model by Milnor, Theorem 16.2. In particular the Hessian along Q has a negative eigenvalue.
4. *{E < c'} with y fixed is path connected for c' in [c-3d, c].* If y is not conjugate to * then all fixed-end geodesics are nondegenerate. All those with energy at least c' have index at least 2. Milnor's Theorems 16.2 and 17.3 show that increasing the energy bound does not change the set of path components. In the limit one obtains the based path space from * to y, which is connected since M is simply connected. For any other y, take two points of {E < c'} in its fiber. Keep their Q coordinates and move y slightly to a nonconjugate y', which exists by Sard. Both energies stay below some c'' < c' (shrink the move as needed, with c'' > 4 pi^2/b). Join them over y' below c'', then move y' back to y keeping the Q coordinates along the whole compact join, with a small enough move. This needs the move chosen independently of the join, which holds because the change in E at fixed Q coordinates is uniformly small on {E <= c+d} as dist(y,y') -> 0.

### Step 3. A semialgebraic version

Take a Nash model of M in Euclidean space (Nash-Tognoli). Approximate E on the compact set {E <= c+d} by a polynomial E~ in the ambient coordinates, within d/2 in C^0 and as closely as needed in C^2. Put X = {E~ <= c} inside {E <= c+d}. It is compact and semialgebraic. For a close enough approximation c is a regular value throughout the straight homotopy from E to E~, so X is isotopic to {E <= c} and hence contractible. By compactness, item 3 is an open condition: at each point with E in [c-3d, c+d] the Q-derivative is bounded away from 0 or the Q-Hessian has an eigenvalue bounded below 0. Thus E~ has no fixed-y local minimum at levels in [c-2d, c]. Lemma A applies with g = E~ - c.

*The fixed-y sets {E~ < c} are connected.* On the closure of a component, E~ attains a minimum. It is below c, hence it is a local minimum, hence its value is below c-2d. So each component meets {E < c-d}. That set is connected and lies inside {E~ < c}.

*X -> M allows both endpoints.* Lift forward from the first pose up to time 1/2 and backward from the last pose down to time 1/2. By the last clause of Lemma A both lifts can be arranged to have g < 0 at and near time 1/2 (apply that clause starting just before, respectively just after, 1/2, and extend each lift slightly past 1/2 holding Q fixed). Join the two poses at time 1/2 by a path inside {g < 0} in that fiber. On a very short window around 1/2 run, in the Q coordinates alone, the last piece of the first lift, the join, and the first piece of the second lift, while y follows the request. By compactness g stays negative on a short enough window. QED

*The source is a sphere.* Take k >= 3 with mr+k >= 6. The set X' = {(x,w) : |w|^2 + g(x) <= 0} is a compact smooth manifold of dimension mr+k. Shrinking w deforms it to X, so it is contractible. Its boundary is the Y of Lemma B. Removing w = 0, which has codimension k >= 3 in Y, leaves int X x S^(k-1). So Y is simply connected. By the h-cobordism theorem X' is a smooth disk and Y is diffeomorphic to S^a with a = mr+k-1. Approximating the diffeomorphism gives a Nash diffeomorphism. Thus there is a semialgebraic F: S^a -> M with departure and both endpoints.

*From M to the polyhedron L.* Start with a smooth triangulation |L| -> M inside Euclidean space. After subdivision its secant map is C^1-close to it on each simplex. Follow the secant map by the nearest-point retraction to the Nash manifold M, which is semialgebraic. By Whitehead's theorem (Munkres, Elementary Differential Topology, sections 8-10) a close enough approximation is still a homeomorphism. So |L| and M are semialgebraically homeomorphic.

### Step 4. Suspension and finite groups

Let F: S^a -> |L| have departure. Suspend it: (x,u) -> (F(x),u), each end collapsed to a point. The source is S^(a+1). On each open time interval where the request avoids the two poles, lift its direction by F, starting at the prescribed end if there is one and otherwise at an interior time, along a compact exhaustion. Place the pole at the remaining times. This is continuous, even when visits accumulate, since u controls the distance to the pole. If the request avoids both poles and both poses are prescribed, use the two-end property of F. If it meets a pole, each interval contains at most one prescribed end. So both properties pass to the suspension, and then to all j-fold suspensions.

If M is not simply connected, its universal cover is compact by Myers' theorem and has positive Ricci curvature. Compose F for the cover with the covering map. This keeps departure. Two prescribed ends may now differ by a deck transformation, so the both-end claim is not made here. QED

## Proof of Theorem 3

**The input family.** Let P be a finite presentation from a family for which triviality is undecidable (Adian, Rabin). Replace P by the presentation P*P of the free product G*G. It is trivial if G is trivial and **infinite** otherwise. Let it have g generators and R relators. Add g empty relators. Let N be a regular neighborhood in R^5 of a PL embedding of the presentation complex, and let L = boundary of N. All of this is computable with rational coordinates. L is a triangulated closed connected PL four-manifold.

*Fundamental group.* N is obtained from a collar of L by attaching handles of index at least 3. So pi_1(L) = pi_1(N) = G*G.

*If G is trivial then L is PL homeomorphic to #_R(S^2 x S^2)* (Markov's argument). N has one 0-handle, g 1-handles and R+g 2-handles, attached along circles in a four-manifold, where homotopic links are isotopic. Each generator x_i is a product of conjugates of relators and inverses. Slide the i-th empty 2-handle over the relator handles until its circle is homotopic, hence isotopic, to the core of 1-handle i, and cancel the pair. Do this for all i. There remain R 2-handles on a five-ball along an unlinked trivial link in S^4. The two framings of each are distinguished by the second Stiefel-Whitney class, which vanishes because N lies in R^5. So N is the boundary sum of R copies of S^2 x D^3.

**The reduction.** Given n >= 5 let K be the (n-4)-fold suspension of L, a finite connected n-complex.

* If G is trivial, #_R(S^2 x S^2) has a metric of positive Ricci curvature for every R >= 0 (Sha and Yang, J. Differential Geom. 33 (1991), Theorem 1, as quoted in arXiv 1705.05055, Theorem 1.4). Theorem 2 gives both endpoints, with a sphere as source.
* If G is nontrivial, K has a face of codimension 5 with link L: a vertex for n = 5, and a top simplex of the suspension sphere S^(n-5) for n > 5. Since pi_1(L) is infinite, Theorem 1(b) excludes departure on every device of every dimension.

So K admits departure exactly when G is trivial, and likewise for both endpoints. This proves undecidability. The trivial presentations can be listed by a computer but do not form a decidable set, so they are not co-recursively enumerable. Neither then are the complexes that admit departure.

**Physical version.** A strict collision-free component with a semialgebraic reading is a device in this model, so the negative case is unchanged. In the positive case the source is a standard PL sphere. The theorem in collar_lift.md realizes a closed PL manifold of dimension at least 2 by loose polyhedra with both endpoints. Compose the readings. QED

## Proof of Theorem 4

For n >= 6 use Novikov's family of triangulated closed PL five-manifolds L. They are homology spheres, L is the PL five-sphere if a group G_w is trivial, and pi_1(L) is nontrivial otherwise (arXiv 1204.0299 gives the construction and the source). Let K be the (n-5)-fold suspension. In the first case K is a PL sphere and the identity is a device with a section. In the second case a face of codimension 6 has a link that is not simply connected, contradicting Theorem 1(c).

For n = 5 let L be a closed connected PL four-manifold and K its suspension. If L is a PL S^4 use the identity. Conversely suppose K has a device of dimension 5 with a section and departure. By Theorem 1(c) L is 3-connected, so it is a homotopy four-sphere. The next argument shows that L is PL S^4. QED

## Proof of Theorem 5

*The two forms of the conjecture.* PL manifolds of dimension at most 6 have a smoothing, unique up to diffeomorphism. So SPC4 has the same content for smooth and PL manifolds.

*(i) => (ii).* section_links.md shows that the links in question are homotopy spheres whose proper links are PL spheres, hence closed PL four-manifolds. Apply SPC4.

*(ii) => (iii).* This is the theorem of section_links.md. Without boundary ridges K is then a closed PL manifold and the identity works.

*(iii) => (i).* Suppose S is a closed PL four-manifold homotopy equivalent to S^4. Let K be the (d-4)-fold suspension of S, for any one d >= 5. Its face links are PL spheres or suspensions of S (including S itself), so it has no boundary ridges and meets the three conditions. Take the device P of dimension d with section j from (iii). By Freedman's theorem S is homeomorphic to S^4, so |K| is a topological d-manifold. Then j is an injective continuous map between d-manifolds, and by invariance of domain it is open. So near p = j(z), for z interior to a face with link S, the image V of j is an open set on which r is inverse to j. Take a closed chart ball B' about p inside V. The restriction of r to B' is a semialgebraic homeomorphism onto a compact neighborhood of z in |K|. Semialgebraic homeomorphisms between compact polyhedra imply PL homeomorphism (Shiota and Yokoi, Trans. AMS 286 (1984)). Triangulate compatibly with z. By PL invariance of links the link of z in |K| is a PL sphere. That link is the join of S with a PL sphere of dimension d-6 (just S when d = 5). In a combinatorial sphere every face link is a PL sphere, so S is PL S^4. QED

**Why the version without a dimension bound is different.** Let S be a hypothetical fake four-sphere, K its suspension, and take a device of dimension N > 5 with a section. Let B be a small chart ball about the preferred pose over the tip and F the tip fiber in B. The section makes H_4(S) = Z a direct summand of H_4(B minus F). By Alexander duality this group is the compactly supported cohomology of F in degree N-5. So F has dimension exactly N-5 > 0 near that pose. In particular the devices of Theorem 2, whose tip fiber is a single point, can never supply a section over S. This excludes one kind of device and does not exclude all of them. I have neither a device nor an obstruction. So the statement with unbounded dim P is known here only to follow from SPC4. I do not assert independence in the logical sense.

**Departure alone.** The hypothesis does not enter Theorems 1-3.

## Checks and attacks

* `python3 /home/user/unified/D2/check_index.py` evaluates the finite-dimensional energy Hessian numerically on round spheres of dimension m = 2,3,4, with 9 segments and lengths 2.5, 4, 5.5, 7, 8.5. The index was (m-1)*floor(length/pi) in all 15 cases. This is a sanity check of Step 2 item 3 only, not a proof.
* Could the yes-instances fail the necessary test? No. #_R(S^2 x S^2) is simply connected, and removing a subset of dimension at most 1 keeps it simply connected.
* Does Theorem 2 conflict with Theorem 1 for an infinite group? No. Myers' theorem excludes positive Ricci curvature there. In the proof, item 4 uses simple connectivity and the universal cover would not be compact.
* Is undecidability only an effect of large local groups? No. It comes from trivial versus infinite, as in the classical manifold results.
* The reduction puts the difficulty in a single vertex link at n = 5. For n <= 4 the corresponding links have dimension at most 3, where the repository's procedure applies.

## Dependence and what remains

Repository steps used: the exit dimension estimate, general position and tests in exit_links.md; the deletion argument of cone_fold.md; collar_lift.md (physical version only); section_links.md (Theorem 5); bridge_atlas.md (decidability at n = 4, which itself uses geometrization). Nothing here re-verifies those notes.

External theorems used: Adian-Rabin, Markov's construction, Novikov; Sha-Yang; Bonnet-Myers; Milnor's finite-dimensional Morse theory of paths; h-cobordism; Nash-Tognoli; Whitehead triangulation; Freedman and Shiota-Yokoi (Theorem 5 and the n = 5 part of Theorem 4 only). Sha-Yang was checked through a secondary quotation because the journal page was not accessible. The cited books were not re-read for this note.

Remaining:

1. Sufficiency in general. Is finite pi_1 of a closed PL manifold L enough for departure on its cone, without a positive Ricci metric? The proof needs only some contractible compact X over the universal cover with no fiberwise local minimum at its boundary level. Links with singular strata in dimension four and up are not treated.
2. Whether Theorem 1 is complete for some natural class in dimension five. By Theorem 3 any complete criterion must be undecidable.
3. Theorem 5 (iii) with no bound on the source dimension, and the section problem at n = 5 with no such bound.

## Sources

[Small undecidable groups and unrecognizable 4-manifolds](https://arxiv.org/pdf/2609.10461), [Undecidable problems: a sampler](https://arxiv.org/pdf/1204.0299), [Sha-Yang](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-33/issue-1/Positive-Ricci-curvature-on-the-connected-sums-of-Sn-times/10.4310/jdg/1214446032.full) quoted in [arXiv 1705.05055](https://arxiv.org/pdf/1705.05055), [Shiota-Yokoi](https://www.ams.org/tran/1984-286-02/S0002-9947-1984-0760983-2/), [PL and smooth four-manifolds and the open conjecture](https://arxiv.org/pdf/2412.04768).
