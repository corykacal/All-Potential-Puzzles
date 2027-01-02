> A second written check of the proofs. The [index](../../index/theorems.md) gives the current status.

# Second reading of [exact_travel](exact_travel.md)

**Verdict: the theorems hold.** The window lemma, both theorems and the sphere example are correct. Three steps needed a sentence that was missing, one consequence was worded too broadly, and the remarks on the full question are out of date. All repairs are written out below. No counterexample was found. With the repairs in the text the entry `minimum_travel` deserves the status `reviewed`.

Two extensions in section 5 are my own and have had no second reading.

## 1. The claims in my own words

A point moves in a compact polyhedron Q in space from a to b. Each meter j adds up all changes of a linear function l_j along the way. At least three of these functions are independent. The total shown by meter j can never be less than mu_j = |l_j(b) - l_j(a)|. X_d is the space of all plays on which meter j shows at most mu_j + 2d_j.

* Theorem 1: if X_0 has the homotopy type of a finite complex, every component has vanishing higher homotopy groups, and its fundamental group is built from free groups in finitely many steps (poly-free).
* Theorem 2: for positive d, if X_d has the type of a countable complex, some smaller positive d' exists for which X_d' -> X_d is zero on all higher homotopy groups.
* Proposition: with the meters x, y, z at the minimum and x-y allowed a surplus, every sphere occurs.

## 2. Verdict for each statement

| Statement | Verdict |
|---|---|
| Window lemma | Correct after repairs 1 and 2, which add missing reasons |
| Remark that the planes may vary | Correct. Cutting a plane by half-spaces of R^3 gives half-planes, the whole plane or nothing |
| Theorem 1 | Correct. Its assumption can be weakened, see section 5 |
| Theorem 2 | Correct. The last sentence does not need a finite complex, repair 3 |
| Consequence | Correct at the exact minimum. Too broad near the minimum, repair 4 |
| Proposition in section 5 | Correct |
| Section 6, bookkeeping | Correct as a remark. It can be sharpened, repair 5 |
| Header and section 8 | Out of date, repair 6. `no_fixed_meters` has answered the question against the leaning stated there |
| Section 9 | The script is in `lab/unified/`. Khovanov's theorem is now checked |

## 3. Repairs in full

**Repair 1, section 2(a).** The fibres S ∩ (f(e)+C) are said to vary continuously "as parallel polytopes do". This fails for general convex sets, so the reason must be given. The fibres are the slices of the polytope {(x,q) : q in S, q-x in C} over the points x = f(e) of its projection S-C. The slices of a polytope depend on the point of its projection in a Lipschitz way in Hausdorff distance (Walkup and Wets). Hence the point of the fibre nearest the origin depends continuously on e. This uses that S and C are polygons.

**Repair 2, section 2, inductive property and step (c).** Add to "good": (iii) every component of E has a poly-free fundamental group. Step (f) proves (iii) for E', and it uses (iii) for E. By (ii) and because subgroups of poly-free groups are poly-free, (iii) passes to the components of every window. In step (c) the pieces E'_T, E'_I and E'_J may be disconnected. The graph has one vertex for each component of an E'_T or E'_I and one edge for each component of an E'_J. Every component of E'_J lies in exactly one component of E'_T and one of E'_I, and the inclusions are injective on fundamental groups by (b).

**Repair 3, Theorem 2, last sentence.** Replace "If it is the type of a finite complex, its fundamental groups are poly-free" by "Its fundamental groups are then poly-free". When X_d' -> X_d is an equivalence that factors through X_N up to homotopy, it is injective on fundamental groups, so they embed in those of X_N.

**Repair 4, Consequence.** "This regime" must mean the exact minimum, or a type that is stable near the minimum in the sense of Theorem 2. It cannot mean every surplus below a fixed size. Multiply the housing of section 5 by a small factor t. The meter x-y then needs the surplus 2(n-1)t only, and the solution space is still a sphere S^(n-1). So for every sphere and every positive surplus, however small, some housing gives that sphere. The size d' in Theorem 2 depends on the housing.

**Repair 5, section 6, last paragraph.** "There is no obvious continuous section" can be replaced by "there is none in general". Let one meter have the cap V(g)+e for a play g. Let g_i converge to g with extra small jitter of total size e early in the play, and g'_i with the same jitter late in the play. For both sequences the bookkeeping is forced, because the cap is used up. The two limits of the bookkeeping differ, so no choice over g makes the bookkeeping continuous.

**Repair 6, header and section 8.** No fixed number of meters reaches every finite complex (`no_fixed_meters`). The sentence "The full question C remains OPEN" and the leaning towards YES have to go. No theorem uses them.

## 4. The main steps worked out again

*Window lemma.* For convex S the space E'_S of pairs over S projects onto f^{-1}(S-C) with convex fibres, so the two are equivalent. The map E'_S -> E is therefore the inclusion of a window of E, which is injective on fundamental groups. So is the first map of each factorization of it: E'_S -> E', and E'_J -> E'_S for convex J in S. This gives all edge injections. Lines through all vertices cut a planar polyhedron into trapezoids, segments and points. Each trapezoid meets a line in one interval or point, and different trapezoids meet only on the lines. So E' is a graph of aspherical spaces with injective edges, hence aspherical. A cut of P along a line has convex pieces again as edge spaces, so both sides inject. Finitely many cuts give any convex window. The kernel of pi_1(E') -> pi_1(E) meets every vertex group trivially. It acts freely on the tree and is free. *Every step uses that a line meets a planar set in convex pieces.*

*Theorem 1.* A meter is at its minimum exactly when its reading is monotone. So X_0 is the space of paths whose increments lie in a pointed polyhedral cone C. The sum z of the signed readings with mu_j > 0 is positive on C without 0. Equal z means equal position, so a play is a Lipschitz section over z together with a clock. The space Sigma of sections is compact. Sampling at N levels gives the spaces X_N of the lemma, and Sigma is their inverse limit. A map from Sigma to a polyhedron factors up to homotopy through some X_N. So the identity of K factors through such an X_N.

*Theorem 2.* On X_d the travel of a reading against its direction is at most d_j. So the increments stay within c|d| of C, and after the clock change all plays in X_d are equicontinuous up to an error c'|d|. Sequences with d tending to 0 have subsequences converging to points of X_0. So the averaged samples land near X_N, they agree with the exact samples on X_0 up to homotopy, and the neighbourhood O of X_0 contains n(X_d') for small d'. The homotopy extends from X_0 to O because X_0 is closed (travel is lower semicontinuous) and the target is an absolute neighbourhood retract.

*Proposition.* Monotone x and y give |dw| <= du. On an arch leg |dw| = 2|du|, so a play stands still horizontally in an arch. It needs w-travel at least 2h_i for an arch point of height h_i, and straight segments attain it. Solutions through fixed arch points form a convex set when x+y+z serves as time. The affordable arch choices are a cube without an open cross-polytope, a sphere of dimension n-1. For n=1 the surplus is zero and there are two points, in agreement with Theorem 1.

## 5. Two extensions

Status: written proofs without a second reading.

**Any complex.** Theorem 1 holds when X_0 has the homotopy type of a CW complex K of any size. K is then dominated by a finite complex.

*Proof.* The space Sigma of sections is compact, so a homotopy equivalence Sigma -> K has its image in a finite subcomplex K_0. It factors up to homotopy through some X_N -> K_0. Composing with an inverse K -> Sigma shows that the identity of K factors up to homotopy through the compact polyhedron X_N. The rest is as before. ∎

**Housings made of cubes.** Let Q be a finite union of unit cubes, faces, edges and corners of the integer grid, a and b grid points, and let the meters be x, y and z. Then X_0 has the type of a finite complex, so the conclusion of Theorem 1 holds without assumption.

*Proof.* Reflect the axes so that a <= b. X_0 consists of the paths on which all coordinates are nondecreasing. These are the directed paths of the cubical complex Q. Ziemiański (arXiv 1708.02055, Theorem 8.10) proves that this space is homotopy equivalent to a complex with finitely many cells. ∎

In dimension four the statement is false. The boundary of the four-dimensional cube gives a sphere S^2.

## 6. What stays open

* Whether X_0 has the type of a complex for every polyhedron Q. Without that assumption the proof still shows that every map from X_0 to a complex factors up to homotopy through an aspherical complex with poly-free groups. It does not show that the higher homotopy groups of X_0 vanish. The doubt concerns plays through a corner of Q, for example the common tip of two removed cones. Near it a play can turn infinitely often.
* An explicit d' in Theorem 2, and meters whose functions have rank two.

## 7. Attempts to break the claims

| Attempt | Outcome |
|---|---|
| Hollow cube as housing, corner to corner | A circle, aspherical |
| Hollow cube as one gate | A sphere, but a gate must be planar |
| Gates with isolated points, loose edges and holes | Covered, and tested below |
| Meters with mu_j = 0 | C becomes flat or a ray. The slices are degenerate polygons, which are allowed |
| Gate steps in a set that is not convex, or a window that is not convex | The lemma fails, as it should. The program uses the rim of a square as a control |
| Fixed positive surplus | Spheres occur, which led to repair 4 |

[`lab/exact_travel_check.py`](../../lab/exact_travel_check.py) makes four checks over the field with two elements. The numbers belong to the calls `chains 3000 7`, `hunt 600 3` and `windows 6000 5`.

* `chains`: the cube chain complexes of housings in a grid. For full grids without their solid cells the ranks agree with the published ones in eight cases. A component with H_1 = 0 must have no other homology, since a nontrivial poly-free group maps onto the integers. This held for all 10,468 components of 2x1x1 housings with every edge, and for about 65,000 components of random housings up to 3x2x2. In dimension four the same test failed 219 times in 6,000 housings.
* `hunt`: a local search that lowers H_1 while keeping higher homology. In dimension three it always stopped at 2, the value for a torus. In dimension four it reached 0 every time.
* `windows`: H_2(E') = 0 and H_2(E',W) = 0 for convex windows W, in 6,000 random pairs of gates with the first one free of holes.
* `spheres`: the least w-travel for n up to 3, and the homology of the affordable arch choices for n up to 6.

These are consequences on small cases and no proof. The script named in the note passed again with all four settings.

## 8. Lean

[`ExactTravel.lean`](../../proofs/ExactTravel.lean) proves, for plays recorded as finite lists, the first step of both theorems. Travel equals the distance of the ends exactly for monotone readings (`exact_minimum`). Travel exceeds it by at most 2d exactly when the play goes back by at most d (`near_minimum`), and then no later reading is more than d behind an earlier one (`drop_bound`). The sum of the readings is a clock (`clock`). The window lemma, the limits and the homotopy statements are not in Lean.

## 9. Relation to step E

The note reviewed here serves step C. It says nothing about word length. That is `windowed_distance`, which has its own [second reading](loose_distance_review.md). [`ClassPrice.lean`](../../proofs/ClassPrice.lean) has the equality of least price and shortest word for walks that pay one for every step. The second half of `ExactTravel.lean` proves it for travel measured by slits, with slack: the least travel over all plays from one seat to another is the price of a letter times the length of the shortest word (`least_travel`, `least_length`), also for every budget and for separate caps on several meters (`budget`, `caps`). Plays there are finite lists of positions. They may turn back, jitter, change tracks below the slits and cut across the tip above them. If the meter also counts near the tip, a cheaper play exists (`raw_short`). Loops of plays and solids are not treated.

## 10. Sources checked

* Graphs of aspherical spaces with injective edge maps are aspherical and the vertex groups inject: Hatcher, *Algebraic Topology*, Theorem 1B.11, [text of section 1.B](https://algebraic-topology.readthedocs.io/en/latest/ch1/additional-topics/k-g-1-spaces-and-graphs-of-groups.html). As used.
* Maps from an inverse limit of compact polyhedra to a polyhedron factor up to homotopy through a stage: conditions (M1) and (M2) in [Mardešić's survey of shape theory](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mardesic.pdf). As used. The cited book was not read.
* Subgroups of poly-free groups are poly-free: [Hermiller and Šunić](https://arxiv.org/pdf/math/0505666), Proposition 2.2. Freedom from torsion and the map onto the integers follow from the series directly.
* Slices of a polytope vary in a Lipschitz way: Walkup and Wets, *A Lipschitzian characterization of convex polyhedra*, as quoted in their [Lifting projections of convex polyhedra](https://msp.org/pjm/1969/28-2/pjm-v28-n2-p23-p.pdf).
* Every finite complex is a component of an execution space, with one process for each vertex: [Ziemiański](https://arxiv.org/pdf/1502.04498), Theorem 5.9 and section 6. As the note says.
* Khovanov's theorem that complements of real no-three-equal arrangements are aspherical: confirmed in [Barcelo, Severs and White](https://arxiv.org/pdf/0909.0720), section 1.
* Directed path spaces of cubical complexes in a grid have finite models: Ziemiański, [discrete vector fields](https://arxiv.org/pdf/1708.02055), Theorem 8.10, and [cube chains](https://arxiv.org/pdf/1901.05206), Theorem 7.6. Their ranks for grids without solid cells: Raussen and Ziemiański, quoted as Theorem 1.1 by [Meshulam and Raussen](https://arxiv.org/pdf/1512.05978).
* A countable complex has the type of a locally finite polyhedron: Milnor, 1959. Seen only in quotation, in the form of neighbourhood retracts, which is what the proof needs.

No earlier result was found that states asphericity for directed path spaces in dimension three. The homology papers above do not mention it.
