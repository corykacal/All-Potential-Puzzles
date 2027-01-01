> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

Status: PROVED (on top of the cited construction and zero-trim theorem of `loose_path.md`). The meter is a windowed reading of one tracked point; the same statement with the raw, unwindowed travel is REFUTED at nominal prices.

# A distance meter with contractible solution components on a loose device

## What is proved

**Device.** The two loose movers (a horizontal plate and an upright bar) and the connected enclosure of `loose_path.md`, section "Two movers for a command graph", built for a finite graph G of transitions. No guides: both movers have all six freedoms.

**Commands.** Let finitely many commands act as partial injections of a finite set of seats. G has one vertex per seat and one subdivided edge per pair (state, command) for which the command is defined, labelled by the command. All edges with one label share one first-coordinate band; different labels have disjoint bands. (The source gives every transition its own band. Sharing changes nothing: privacy of bands is never used in the two-bank rigidity proof, only genericity of the vertices inside open bands.) The registered heights along an edge are 0, 1/2, 1, 1/2, 0.
From a seat, legal reduced signed words correspond bijectively to reduced walks in G: as commands are partial injections, a letter followed by its inverse retraces the same edge, and conversely an immediate backtrack is a letter followed by its inverse.

**Meter.** Mark one point on the exposed post of the bar. Let zeta be its downward displacement from its registered height at a seat, in the enclosure frame, for the *actual* pose including rotation. Put an opaque plate with a horizontal slit, or finitely many disjoint ones, beside the post, so that the mark is visible exactly when zeta lies in W = [a_1,b_1] u ... u [a_k,b_k], with 0 < a_1 < b_1 < a_2 < ... < b_k < 1. The meter totals the vertical travel, up plus down, of the mark while it is visible. This is exactly Var(h(pose(t))) where

    h = sum_i ( clip_{[a_i,b_i]}(zeta) - a_i ),   clip_{[a,b]}(s) = min(b, max(a,s)).

Write w = sum_i (b_i - a_i). Nothing is corrected, decoded or replaced by a retracted pose.

**Theorem 1.** There are windows W, which may be chosen with w > 1 - delta for any prescribed delta > 0, and a nonempty open set of shapes, such that every device in it has the following properties. "Shapes" means every facet plane of every convex piece of every mover and of the enclosure may be perturbed independently, in offset and in slope. Every registered pose has positive clearance. For every two seats p, q and every budget B in [0, infinity), let P_B(p,q) be the space, in the uniform topology, of continuous plays [0,1] -> captive poses from p to q with meter total at most B. Then

* P_B(p,q) is homotopy equivalent to the discrete set of legal reduced words from p to q having m letters with 2wm <= B. So each affordable word gives exactly one path component, that component is contractible, and there are no others.
* The least meter total in the component of a word with m letters is exactly 2wm, and is attained.
* Increasing B keeps component labels.

It holds both when touching is allowed and when it is forbidden. It also holds for plays of arbitrarily complicated form, including infinitely many reversals and infinite raw variation, as long as the meter total is at most B.

**Theorem 2 (separate prices).** If all windows are in (1/2,1), let meter c run only while the plate marker's first coordinate is in the band of command c. Then the theorem holds for any simultaneous caps Var(h_c) <= B_c and for any cap on sum_c g_c Var(h_c) with prices g_c > 0. A word with m_c letters c^{+1} or c^{-1} costs exactly 2w m_c on meter c.

**Theorem 3 (general complexes).** Let T be any finite complex realised as the registered set A of the collapse theorem in `loose_path.md`, and let zeta be any continuous semialgebraic function of pose. For all but finitely many forbidden levels, and then for suitable open ranges of the source's offset rates and all small trims, the captive space strongly deformation retracts onto A by a deformation K_s with **h(K_s(x)) = h(x) for all x and s**. Hence, for every B and every pair of registered endpoints, the play space with Var(h) <= B is homotopy equivalent to the corresponding space of paths in T.

**Proposition 4 (why a window is needed).** For raw travel Var(zeta) the nominal statement is false for every device above and every pair of seats joined by one letter: registered one-letter plays cost 2, but there is a play with the same label of raw cost below 2. The raw infimum for an m-letter word lies in [2wm, 2m), so in [2(1-delta)m, 2m).

## The input from the existing note

From `loose_path.md` I use the following.

(I1) There is a compact semialgebraic pose chart D whose zero-trim legal set is exactly the registered copy A of G, strictly inside D. It is proved there by the ring argument and the two-bank yaw argument.

(I2) Bodies are finite unions of closed convex polytopes {g_l >= 0}. Joins have positive volume. Overlap of interiors of unions is equivalent to overlap of interiors of some pair of pieces.

(I3) A continuous semialgebraic function F on D can be triangulated with F affine on simplices and finitely many closed semialgebraic test sets as subcomplexes. For e below the positive vertex values, interpolation to the normalised zero-vertices strongly deformation retracts {F <= e} and {F < e} to F^{-1}(0), and preserves each test set.

**Allowing facet slopes to vary.** Replace each inequality g_l(y) >= 0 (g_l affine in the body's own coordinates y) by g_l(y) >= e(lambda_l + nu_l . y), with lambda_l in (1,2) and |nu_l| so small that 1/2 < lambda_l + nu_l . y < 3 on a bounded box containing all pieces. Let rho = (lambda, nu), ranging over an open box R of dimension N. Put

    F_rho(pose) = max(0, max over pairs of pieces on different bodies, max over world points p,
                     min_l g_l(p in local coords) / (lambda_l + nu_l . p in local coords)).

This is continuous and jointly semialgebraic in (rho, pose). Since the denominators are positive, F_rho^{-1}(0) = A for *every* rho. At trim e the legal poses in D are {F_rho <= e} with contact allowed and {F_rho < e} with contact forbidden. This is the argument of the source, which needs the denominators only to be positive and continuous. The plane g_l = b - u.y becomes (b - e lambda_l) - (u + e nu_l).y >= 0, so at fixed e an open set of rho gives an open set of all facet-plane coefficients. On the boundary of D, F_rho has a positive lower bound uniform in rho, as F_rho is at least a third of the unweighted function. So for small e the legal part of D is open and closed in the full legal space. This part is called the captive space X = X(rho,e). Registered poses have F = 0 < e, thus positive clearance. Joins survive small trims.

## Step 1. Choosing windows that are uniform as the trim shrinks

Let S be the set of (rho, e, c, x) with rho in R, 0 < e < 1, x in D, F_rho(x) <= e, zeta(x) = c. Mark in it {F_rho(x) < e} and {x in A}. By Hardt's theorem the (rho,e,c)-space divides into finitely many semialgebraic pieces over each of which S is a product, compatibly with the marked sets. Let Z be the complement of the union of the interiors of the pieces. It is closed of dimension at most N+1 in this (N+2)-dimensional space. Its frontier E in {e = 0} therefore has dimension at most N inside the (N+1)-dimensional R x {0} x (levels). So for some rho_0 in R the fibre E_{rho_0} is a finite set of levels.

Take any finite union W of disjoint compact intervals in (0,1) avoiding E_{rho_0}. Its total length may exceed 1 - delta. As E is closed and W compact, there are a smaller open box R_1 around rho_0 and e_0 > 0 with R_1 x (0,e_0) x W disjoint from Z. Each R_1 x (0,e_0) x [a_i,b_i] is connected, so it lies in the interior of one piece. Consequently, for each such rho, e, i there is a homeomorphism over the level coordinate

    X n {a_i <= zeta <= b_i}  =  [a_i,b_i] x Phi_i,                     (1)

taking the part in A to [a_i,b_i] x Phi_i^A, where Phi_i = X n {zeta = a_i} and Phi_i^A = A n Phi_i. It works for both contact conventions.

Cut X into the window parts X_i above and the *flat* parts Y_0 = {zeta <= a_1}, Y_i = {b_i <= zeta <= a_{i+1}}, Y_k = {zeta >= b_k}. Apply (I3) for each fixed rho in R_1 with all these closed sets and all levels {zeta = a_i}, {zeta = b_i} as tests. For sufficiently small e depending on rho,

    the inclusions of A n Y_j in Y_j, A n {zeta = a_i} in X n {zeta = a_i}, and the same at b_i, are homotopy equivalences.   (2)

To make e uniform, apply Hardt again over (rho,e)-space, marking A and all these sets. The closure at e = 0 of its bad set has dimension less than N, so there are a smaller open box R_2 and e_1 > 0 with R_2 x (0,e_1) in one piece. Property (2) holds at small e for some rho there, and transport by homeomorphisms of marked spaces gives it for all of R_2 x (0,e_1).

## Step 2. A deformation that does not change the reading

**Lemma.** For (rho,e) in R_2 x (0,e_1), X strongly deformation retracts onto A through maps K_s with h o K_s = h.

*Proof.* All sets in (2), and finite unions of closed ones inside X, are locally compact semialgebraic sets. They are finite-dimensional, metrizable and locally contractible, hence ANRs, and a closed inclusion of ANRs is a cofibration. A closed cofibration that is a homotopy equivalence is the inclusion of a strong deformation retract (Hatcher, *Algebraic Topology*, Corollary 0.20).

(a) Windows. By (2) choose a strong deformation retraction k^i_s of Phi_i onto Phi_i^A. In the product (1) put K^i_s = id x k^i_s. It fixes the level coordinate and hence h. It restricts to strong deformation retractions of both ends, {zeta = a_i} and {zeta = b_i}, onto their parts in A.

(b) Flats. Let Y be a flat part and V the union of its one or two window ends (disjoint closed level sets). The maps K^i on V, together with the constant homotopy on A n Y, give a strong deformation retraction of (A n Y) u V onto A n Y. They agree on the closed overlap A n V, where K^i is constant. By (2) and two-out-of-three, (A n Y) u V -> Y is a homotopy equivalence, and it is a closed cofibration. So Y strongly deformation retracts onto (A n Y) u V by some R^Y, fixing V at all times.

(c) Assembly. During the first half of the time run R^Y on every flat part and keep the window parts fixed. These agree because R^Y fixes V. During the second half run K^i on the window parts, and on the flat parts, which now lie in (A n Y) u V, run K^i on V and the constant homotopy on A n Y. All formulas agree on overlaps of finitely many closed sets, so the result is continuous. It ends in A and fixes A throughout. Every flat part stays in itself, where h is constant, and in every window part zeta is unchanged. So h is preserved exactly. QED.

Apply K_s pointwise to plays. This is a continuous deformation of path spaces over the compact time interval. Registered endpoints stay fixed since they lie in A, and the function t -> h(play(t)) is literally unchanged. Therefore the plays with any given restriction on the history of h, in particular Var(h) <= B, strongly deformation retract onto the paths in A with the same restriction. For this step A may be any compact registered set satisfying (I1) and (I3), using the source's rates when its pieces are not polytopes. This proves Theorem 3.

*This removes the obstacle recorded in the source.* The old collapse preserves the truth of closed tests but can move the reading inside a band. Here jitter inside the window is charged and remains charged at exactly the same price. Jitter outside is free.

## Step 3. Paths in the graph

On A = G we have zeta = registered height, and h rises monotonically from 0 to w and returns to 0 along each transition edge. Lift a path in G from p to the universal covering tree with unit edge lengths. The lifted endpoint is locally constant on the path space and labels the reduced walk. Fix it. For a lifted path g and 0 <= s <= 1 let g_s be the constant-speed geodesic from g(0) to g(s) on [0,s], followed by g on [s,1]. This is continuous in (g,s), including at s = 0.

A path in a tree visits any ordered finite set of points on the geodesic between its ends in order. So every sum of increments of h (lifted) sampled along the geodesic is bounded by the variation of the original prefix. Thus Var(h o g_s) <= Var(h o g). At s = 1 every path has become the unique constant-speed geodesic. Its variation is 2w times its number m of transition edges, and the same inequality shows that no path with this label costs less. So at budget B the label contributes one contractible component if 2wm <= B and nothing otherwise. Labels are locally constant, so these sets are open and closed. For m = 0 the argument contracts all affordable loops to the constant path. With the word correspondence and Step 2 this proves Theorem 1.

## Step 4. Separate prices

Take the windows in (1/2,1), so that A n {zeta >= a_1} lies over the open command bands: both end vertices of each peak segment are in the band, as are the segments. Let x be the first displacement of the plate's marked point. The closed set of poses in D with zeta >= a_1 and x outside all bands misses A, hence has a positive lower bound for F_rho, uniformly in rho. For small e no captive pose lies in it. So on X n {zeta >= a_1} the band label is locally constant. Define h_c = h where the label is c, and h_c = 0 elsewhere. It is continuous because h = 0 at zeta = a_1. K_s keeps {zeta >= a_1} invariant and moves points along paths, so it preserves the label and every h_c. Step 3 uses only continuity of the function on G to show that the deformation does not increase its variation, hence applies to all h_c at once. This proves Theorem 2.

## Step 5. Raw travel

For Proposition 4, take a one-letter registered play. Its peak pose has positive clearance, so a ball of poses about it is legal. The two registered poses at height 1 - t on either side of the peak have the same orientation and, for small t > 0, lie in that ball with the whole segment of translations between them. Shortcut along this segment at the constant height 1 - t. The raw cost is 2 - 2t. The shortcut stays in a small ball around the peak, so it is homotopic to the original and has the same label. Repeating at each peak gives raw cost below 2m for m letters. The lower bound holds since Var(zeta) >= Var(h) >= 2wm. QED.

Hence at budgets just below 2 there is already a play for a letter of nominal raw cost 2. Whether each label still has a *contractible* space of plays at every raw budget, with shifted thresholds, is not decided here.

## Arbitrary small shape errors: the exact weaker statement

Fix rho in R_2 and 0 < e' < e < e_1. Let an actual device have arbitrary solids, each containing the corresponding solid trimmed by e and contained in the one trimmed by e'. Its captive space X' satisfies X(e') c X' c X(e). For every B the composite P_B(X(e')) -> P_B(X') -> P_B(X(e)) is a homotopy equivalence, since both ends are classified by the same label. Therefore every affordable word still has a play, every play has a label, distinct labels cannot be joined, and no play is cheaper than 2wm. This gives the exact thresholds for all sufficiently small scratches and bumps. It does **not** exclude additional components or loops with the same label. Theorem 1 itself needs errors in the facet planes only.

## What was machine checked

Nothing. The argument has no finite computation. The discrete classification of reduced walks is already covered by `PeakBudget.lean`, which was not rerun and does not check the geometry or the lemma above.

## Self-attack and limits

* *Weakest dependency:* (I1), the zero-trim exactness of the two-body device. It is quoted, not reproved.
* *Order of choices.* The nominal geometry is fixed, then rho_0, then windows, then the open rate box and the trim bound. The windows do not shrink with the trim. But they must avoid finitely many unknown levels, and neither these nor e_1 is computed. One cannot prescribe a window in advance, only windows filling all but an arbitrarily small part of the range.
* *Why both Hardt steps are necessary.* A collapse compatible with finitely many levels does not by itself preserve the levels in between. Equation (1) supplies that.
* *Endpoints* are registered poses, with zeta = 0. Other endpoints are not covered.
* *Meaning of meter.* It reads an actual point through slits; its display is ideal, with no backlash or sampling error. A meter that forgets small reversals is a different functional.
* *Coupling.* The plays of one word from different seats are not claimed to have a common hand trajectory; that is the separate property of `free_plate.md`.
* No claim on force, assembly, size, fabrication or historical priority. Hardt triviality and the gluing argument are standard. One brief web search found no matching theorem, which is no evidence of novelty.

## Notes relied on

`loose_path.md` (device, I1-I3, command bands), and through it `track_dimension.md`, `exact_rods.md`, `free_plate.md`; the prefix-geodesic contraction is from `exact_rods.md`, "The topology of every budget". In `families.csv` the nearest entries are `loose_path` (counts only, "no raw distance guarantee"), `exact_lane` (ideal guides) and `free_plate` (minimum travel only). External: [Hardt's theorem](https://doi.org/10.2307/2374240), compatible form as cited in `loose_path.md`; [Hatcher](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Corollary 0.20.
