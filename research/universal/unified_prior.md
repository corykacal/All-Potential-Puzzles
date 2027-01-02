# P2. Prior-work check for C1, D1, A1, A2, B3, B2

**Status: PARTIAL.** A literature search, not a proof, and not an exhaustive one. "No source found in this search" means only that.
Nothing here checks whether the notes' proofs are correct. Date of search: 2027-01-01.

## How the sources were read

* **[T]** the text was opened and the numbered statement taken from it. The opening was through a fetch tool that returns an extracted or
  paraphrased answer, sometimes from a truncated copy. I did not read these papers line by line. Check wording against the PDF before quoting.
* **[A]** abstract or catalogue page only.
* **[S]** seen only as a search hit or through another paper's citation.
* **[I]** my own inference, not stated by the source.

Direct PDF download was blocked by the session's network settings, so no source was text-searched locally.

## Summary

| Claim | Verdict | Closest source |
|---|---|---|
| C1: no fixed number m of additive caps reaches all finite homotopy types; n <= 2(D+m)+1 for closed hyperbolic n-manifolds | **No source found** for the statement. The ingredients are known | Ziemianski Thm 5.9 and Prop 4.4; Kotschick-Loh Thms 1.4, 1.5; Gromov vanishing |
| D1 Thm 2: a finite complex is a semialgebraic exact-path-lifting image of a manifold iff local link groups are finite (*) | **No source found** for the equivalence. Neighbouring theorems exist in three other categories | Walsh II Thm 4.0; Floyd Thm 3; Kapovitch-Lytchak Thm 1.4; Pedersen Thm 1.1 |
| D1 Cor 4: undecidable from dimension five | **No source found** as stated; a routine consequence of Thm 2 and Markov, Adian-Rabin | as cited in D1 |
| A1 Thms 1, 2: one mechanism with rules, solution space, word length as price | **No source found**. Universality without price or labels is known | Kapovich-Millson Thm B, Cor C |
| A1 Cor: least price uncomputable on one fixed machine | **Partly known**: it is the word problem transported through A1 Thm 2 | unsolvable word problem |
| A1 Thm 3, A2 Thm 1 (four points): one scalar variation on a simply connected space is tree-like | **Partly known**. The tree factorization is published; the use as an obstruction was not found | Züst Thm 1.1; Esmayli-Hajlasz Sec. 6 and Thm 1.9 |
| A2 Thm 1.2: one exact reading iff the universal cover's graph is a block graph | **Partly known**: the graph half is known, the meter half was not found | Howorka 1979, via Wikipedia |
| A2 Thm 2: two readings always suffice | **No source found**. The analogue for Euclidean length in dimension two is known | Zalgaller's theorem |
| A2 Thm 3: directed prices and cyclic sums | **Partly known**: weightable quasi-metrics | see below |
| B3 Thm 1: rigid mechanism preserving guaranteed cost under hidden state | **No source found** | Reissig-Weber-Rungger Thms V.4, V.5; Canny-Reif 1987 |
| B3 Thm 3: withdrawal law, silent failure | **No source found**; elementary | none |
| B2 Thm 1 and EXPTIME upper bound | **Known** | Chatterjee et al. Lemmas 3.2, 3.3, Thms 3.4, 3.9 |
| B2 Thm 2(b), constant size of the hidden set | **Partly known** | **Bonet Thms 1 and 8, which B2 does not mention** |
| B2 rows e, e' | **Partly known** | Littman via Bonet; Birget et al. Props 5.1, 5.3 |
| B2 rows b, c, d, e'', f and Thm 4 | **No source found** in this exact form; the method for b is known | Chatterjee et al. Sec. 5; Martyugin |

## Points the authors should act on

1. **B2 should cite Bonet's permutation results.** The note cites this paper only for Littman. See B2 below.
2. **A1 and A2 should cite Züst and Esmayli-Hajlasz.** "A simply connected space with one real reading factors through a tree" is a
   published theorem in a metric setting, not only folklore about Reeb graphs.
3. **D1's condition (*) is not a topological invariant of |K|, and its semialgebraic hypothesis cannot be dropped.** See the example in D1.
   This does not contradict Theorem 2, but any summary saying "image of a manifold" without "semialgebraic" would be false.
4. **C1, if correct, also bounds directed path spaces.** See C1. It gives a nontrivial statement to test against known examples.

## C1. Additive caps and homotopy types

**Closest on realization.** K. Ziemianski, *On execution spaces of PV-programs*, https://arxiv.org/pdf/1502.04498 [T].
* Theorem 5.9: every finite simplicial complex is, up to homotopy, a component of an execution space.
* Prop 4.4: a Euclidean complex in R^n with bounded complement is the state space of a program with n processes and resources of capacity n-1.
  The construction uses n = number of vertices, as C1 says.
* Section 7 asks whether limiting *capacity* loses homotopy types: is some PV(n)-space not a PV(n-1)-space, and is every PV(2)-space aspherical?
  PV(1)-spaces are contractible. No question or theorem about a fixed *number of processes* was reported.

*Difference.* C1 caps total variations instead of imposing direction, and proves a lower bound. Ziemianski proves universality and has no lower bound.

*Consequence of C1 [I].* Let X be a Euclidean complex in R^n from 0 to b. Directed paths are exactly the paths with V(x_j) <= b_j for
all j, since the end points already force V(x_j) >= b_j. So C1 applies with D = m = n: a component of a directed path space on n processes that is
homotopy equivalent to a closed hyperbolic N-manifold needs N <= 4n+1. I found no such bound in the literature. It depends entirely on C1's proof.

**Dimension alone is not an obstruction.** M. Raussen, *Simplicial models for trace spaces*, https://msp.org/agt/2010/10-3/agt-v10-n3-p15-p.pdf [T].
Theorem 3.5 gives the prodsimplicial model. Lemma 3.3 puts it inside (S^{n-2})^l, so its dimension is at most (n-2)l for n processes and l holes, and
Example 3.4 attains this. With n fixed the bound grows with l. So these models do not give C1, and C1's need for a noncommutativity argument is consistent with them.

**Morse theory of bounded-length paths.** Goresky and Hingston, *Loop products and closed geodesics*, Prop 3.3,
https://arxiv.org/pdf/0707.3486 [T]: on a closed Riemannian manifold, sublevels of the (square-root energy) functional at regular or Bott-nondegenerate values have the homotopy type of finite complexes,
modelled on broken geodesics with N >= (a/rho)^2 pieces. They attribute the method to Morse, Bott and Milnor.
*Difference.* Closed loops, one functional, smooth metric, and a model whose dimension grows with the budget. It gives no bound independent of the budget.
No source on sublevels of several simultaneous total variations was found, nor one restricting the homotopy types of bounded-length path spaces.

**The commuting step.** Kotschick and Loh, *Fundamental classes not representable by products*, https://arxiv.org/pdf/0806.4540 [T].
Theorem 1.4: a closed oriented rationally essential manifold whose group is not presentable by a product is not dominated by a nontrivial product. Theorem 1.5(H):
hyperbolic groups that are not virtually cyclic are not presentable by products.
*Difference.* C1 has no product manifold mapping to M. It has a family of partial product maps, one over each state, and must glue over the cuts.

**The low-dimensional step.** C1's Lemma 3 (cells with cyclic stabilizers kill classes of degree at least k+2) belongs to the family of Gromov's vanishing theorem:
Capovilla, Loh and Moraschini, *Amenable category and complexity*, Theorem 3.12, https://arxiv.org/pdf/2012.00612 [T]. Example 7.8 there gives amenable category n+1
for closed aspherical n-manifolds with hyperbolic group, n >= 2. C1 uses ordinary equivariant cohomology with cyclic stabilizers, not bounded cohomology. The authors could cite this.

**Also near.**
* Avramidi and Delzant, *Cellular waists of hyperbolic spaces*, Cor 3, https://arxiv.org/pdf/2606.13585 [T]: for a closed hyperbolic d-manifold of large injectivity radius and a PL map to R^m,
  some fibre needs more than n k-cells for each 0<k<d-m. It says maps to low dimension have complicated fibres, but not about past and future groups or path spaces.
* Grant, Lupton and Oprea, Thm 1.1, https://ar5iv.arxiv.org/html/1309.4192 [T]: TC(G) >= cd(A x B) when all conjugates of A meet B trivially. Another use of pairs of subgroups with paths, with a different conclusion.

**Verdict: no source found in this search.** The particular theorem, the cut-by-state argument and the constant 2(D+m)+1 were not seen.

## D1. Images of manifolds under exact path lifting

**Open maps: the global index decides, with no local condition.** J. J. Walsh, *Light open and open mappings on manifolds II*, Trans. AMS 217 (1976),
https://scispace.com/pdf/light-open-and-open-mappings-on-manifolds-ii-49be6dynn8.pdf [T].
* Theorem 4.0: a map f from a compact connected PL manifold of dimension at least 3 to a compact connected polyhedron Q is homotopic to an open map onto Q iff f_*(pi_1 M) has finite index in pi_1(Q).
* Prop 4.1: a proper open surjection onto a semilocally simply connected space has finite index on pi_1. The paper credits Smale.
* Cors 5.15.1 to 5.15.3: light open maps when the range is a PL manifold.

Part I, https://www.ams.org/tran/1975-209-00/S0002-9947-1975-0375326-0/ [A]: homotopic to monotone iff onto on pi_1, and monotone maps are approximable by monotone open maps. D1 reports this correctly.
Walsh, *Monotone and open mappings onto ANR's*, https://www.ams.org/journals/proc/1976-060-01/S0002-9939-1976-0425888-6/ [A], extends the criteria to compact ANR targets.

*Difference.* A cone is contractible. So by Theorem 4.0 the closed cone on a torus is an open image of S^3 [I], while D1 and cone_fold.md say it has no semialgebraic device. Openness is strictly weaker than semialgebraic departure.

**Path lifting for light maps.** E. E. Floyd, *Some characterizations of interior maps* (1950), https://www2.oberlin.edu/faculty/jcalcut/Floyd_1950.pdf [T].
Theorem 3: a light surjection of locally connected compacta is open iff every path lifts from every point over its start (Theorem 2 is the lifting half). This is exactly D1's "departure", in the topological category for light maps.
No condition on the target appears, and it does not say which polyhedra occur.

**Example: semialgebraic is essential [I].** Let H be a PL homology 3-sphere with infinite fundamental group, and K = S^1 * H, its double suspension.
* By Cannon, Theorem 1.5, https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cannon2.pdf [T], K is homeomorphic to S^5. (Edwards, https://arxiv.org/pdf/math/0610573 [T], gives background and the polyhedral recognition theorem, Theorem 2.)
* The homeomorphism S^5 -> K lifts every path exactly from every pose, with both ends.
* Yet an edge of the S^1 factor has codimension 4 and link H. Removing the vertices of H leaves pi_1 unchanged, so it is infinite and D1's (*) fails.

So S^5 passes (*) in its standard triangulation and fails it in this one. D1 is consistent, because the homeomorphism cannot be semialgebraic in Euclidean charts of the kind D1 allows. Its theorem classifies polyhedra up to semialgebraic structure.
I suggest D1 state this. Whether a merely continuous path-lifting map from a manifold onto, say, the cone on T^2 exists was not settled by anything I read.

**Metric analogue.** Kapovitch and Lytchak, *Structure of submetries*, https://arxiv.org/pdf/2007.01325 and https://www.math.utoronto.ca/vtk/submetry-arxiv.pdf [T].
* Lemma 2.8: rectifiable curves have horizontal lifts with prescribed start.
* Theorem 1.4: a nonempty space of directions of the base of a submetry from a Riemannian manifold is itself the base of a submetry from a round sphere S^k. With Prop 4.1 above this makes its pi_1 finite when k >= 2 [I].
* The same discussion, using a theorem of Browder, says the Euclidean cone on the Cayley plane is *not* such a base.

*Difference.* The Cayley plane is a compact simply connected manifold, so D1's Corollary 3 gives its cone a device. Finite local pi_1 is therefore sufficient in D1's category and not in the metric one.
Submetries also lift only rectifiable curves. D1 lifts all continuous paths and needs no metric.

**Complex-analytic analogue.** H. M. Pedersen, *Images of maps from (C^2,0) to (C^n,0)*, Theorem 1.1, https://www.arxiv.org/pdf/2401.14941 [T]: a normal surface germ is the image of a finite holomorphic germ from (C^2,0) iff the link has finite fundamental group,
iff it is a quotient singularity. This is the closest "image of a smooth germ iff finite local fundamental group" found. *Difference.* Finite holomorphic maps, complex dimension two, one germ, and no path-lifting statement or global polyhedron.

**Searches that returned nothing closer.** Path lifting onto stratified or polyhedral spaces, semiflows, Chernavskii and Wilson on open maps (Wilson's light open maps onto cells are cited in Walsh II; Wilson and Chernavskii were not opened), definable open maps
(https://arxiv.org/pdf/2106.01593 [T], equal dimensions, no path lifting), orbit maps of compact groups [S]. Ferry was not reached.

**Verdict: no source found in this search** for Theorem 2, its closed-source form with both ends, or Theorem 1 on the cone over S^2 x S^2.

## A1 and A2. Word length as travel

**Realization.** Kapovich and Millson, *Universality theorems for configuration spaces of planar linkages*, https://arxiv.org/pdf/math/9803150 [T]. Theorem B: every compact real algebraic set is, up to finitely many disjoint copies,
the moduli space of a planar linkage. Corollary C: the same for compact smooth manifolds.
*Difference.* Linkages have ideal joints and no thickness, the realization is up to extra copies, and there is no decoder from visible marks, no command labels, no price and no departure.
**No source found in this search** for rigid loose parts realizing a presentation complex, or its edge-path groupoid, with word length as least travel in each homotopy class.

**The corollary on uncomputable price.** Once the machine exists, this is the unsolvable word problem for one fixed presentation. The physical realization is the only part not found.

**One reading gives a tree.**
* R. Züst, *Some results on maps that factor through a tree*, Theorem 1.1, https://arxiv.org/pdf/1408.5619 [T]: if X is quasi-convex with H_1(X)=0, and phi has a modulus of continuity and Property (T), then phi factors through a tree.
  Property (T) asks that for phi(x) != phi(x') some third value is met by every curve from x to x'. A real-valued map has it by the intermediate value theorem [I].
* Esmayli and Hajlasz, *Lipschitz mappings, metric differentiability, and factorization through metric trees*, https://ar5iv.labs.arxiv.org/html/2106.15763 [T]: Section 6 defines d_Phi(x,y) as the infimum of the length of the image curve over curves from x to y. For a real reading this is the travel D of A1 and A2, over rectifiable curves [I].
  Theorem 1.9 says a Lipschitz map from a cube factors through a metric tree iff its metric derivative has rank at most one almost everywhere (taken from the outline; its full statement was not in the copy opened).
* *On C^0-persistent homology and trees*, https://arxiv.org/html/2012.02634 [T]: a tree from superlevel sets of a function. A related but different distance.

*What differs.* A1 Theorem 3 and A2's four-point lemma state the result for infimum variation between seats, for continuous semialgebraic readings (A1) or readings with locally path connected level sets (A2), and use it to exclude word length on a filled square. Züst's d_T is built from diameters, not variation.
The four-point inequality for D is close to a corollary for Lipschitz readings on cubes. No source was found using it against word metrics, for the quantitative bounds in A2 Theorem 1.1, or for the meter classification in 1.2.

*A2's open point.* A2 asks whether a wild continuous reading can escape. Züst's theorem gives a tree for continuous readings on a compact quasi-convex space with H_1=0 [I], but not a path of small variation inside a level continuum. So it does not by itself close the gap.

**Block graphs.** https://en.wikipedia.org/wiki/Block_graph [T] states that graphs satisfying the four-point condition are exactly the block graphs, citing E. Howorka, J. Combin. Theory B 27 (1979) 67-74 and Bandelt-Mulder 1986. Neither original was opened.

**Two readings.** Zalgaller's theorem, as Theorem 1.3 of Petrunin and Yashinski, https://arxiv.org/pdf/1405.6606 [T]: every 2-dimensional polyhedral space has a piecewise distance preserving map to the Euclidean plane. So *joint Euclidean* length of two readings recovers the length metric, in dimension two.
A2 Theorem 2 uses the *sum* of two variations, recovers only distances in the 1-skeleton, and covers every dimension. That version was not found.

**Directed prices.** A quasi-metric is weightable when d(x,y)+w(x)=d(y,x)+w(y). The source opened, https://arxiv.org/pdf/1801.05636 [T], Lemma 4.1, gives an equivalent form, citing Vitolo. A2 Theorem 3.2 says such a D is weightable up to sign and offset.
I could not confirm a published three-point cyclic criterion at the source. The filled-cycle statement 3.4 was not found.

## B3. Preserving guaranteed cost under hidden state

**Strategy transfer between models.** Reissig, Weber and Rungger, *Feedback refinement relations for the synthesis of symbolic controllers*, https://arxiv.org/pdf/1503.03715 [T].
Theorem V.4: a feedback refinement relation is sufficient for closed-loop behaviour inclusion. Theorem V.5: it is necessary for simple systems and strict relations. Theorem VI.3: the refined controller, seeing only quantized symbols, solves the concrete problem.
*Difference.* These go from a given plant to an abstraction. B3 goes the other way: it builds a rigid plant from an arbitrary finite puzzle and proves *equality* of guaranteed cost in both directions. Costs were not seen in the extracted statements. In that paper the controller sees a quantized state, while in B3 the state stays partly hidden.

*Simulations for multi-agent systems with imperfect information*, Theorem 2, https://basics.sjtu.edu.cn/~yuxin/publications/ATL.pdf [T]: simulation preserves ATL* formulas under imperfect information. Qualitative, with no price and no physical model.

**Physical uncertainty and hardness.** Canny and Reif, *New lower bound techniques for robot motion planning problems*, FOCS 1987, https://fds.duke.edu/db/pratt/FIP/reif/publications/236911 [A]: guaranteed compliant motion with control uncertainty in 3D is NEXPTIME-hard.
It encodes computation in geometry with uncertain motion. *Difference.* The uncertainty is in the controlled velocity, the geometry is fixed and known, and it is a hardness reduction, not a preservation theorem for arbitrary hidden-state games.

**Gadgets.** Demaine, Hendrickson and Lynch, *Toward a general complexity theory of motion planning*, https://arxiv.org/pdf/1812.03592 [T], Theorems 15 and 16: team imperfect-information motion planning with the locking 2-toggle, and with interacting reversible deterministic k-tunnel gadgets, is RE-complete.
*Difference.* Gadgets are combinatorial. Teammates have limited views of a known configuration. No rigid-body realization or cost-exact transfer was seen.

*Not opened:* Erdmann-Mason, Goldberg and Lozano-Perez-Mason-Taylor on sensorless and fine motion, and Merkle et al., which B3 cites. They would be the next places to look.

**Verdict: no source found in this search** for B3 Theorems 1, 3 or 4, or for the corrected puzzle P*. Theorem 3 follows in a few lines from reversibility and finiteness, so it may appear elsewhere as a remark.

## B2. One prescription, partial injections

**Known framework.** Chatterjee, Doyen, Henzinger and Raskin, *Algorithms for omega-regular games with imperfect information*, https://arxiv.org/pdf/0706.2619 [T]: Lemmas 3.2, 3.3 and Theorem 3.4 (knowledge-set construction), Theorem 3.9 (antichain fixed point), Corollary 3.10 (EXPTIME for parity), Section 5 (hardness from polynomial-space alternating machines, crediting Reif for sure winning).
B2 Theorem 1 and its upper bound are instances, as B2 says. Its hardness proof for row b is of the same type but must work with deterministic visible requests and a reset. That restricted form was not found.

**Bonet, *Deterministic POMDPs revisited*, UAI 2009, https://arxiv.org/pdf/1205.2659 [T].** The closest source for the injective part, and B2 uses only its remark on Littman.
* Theorem 1: along any policy the size of the belief support never grows, and if it does not shrink the states are carried one-to-one.
* Theorem 8: if every action is a permutation with empty precondition, policy existence is in NP. The proof sketch guesses a permutation and tests group membership (Furst-Hopcroft-Luks); it covers the unobservable case and omits the general one.
* Theorem 7: some unobservable models need policies of superpolynomial size. The construction uses one permutation plus an action to the target.
* Theorem 4 and Corollary 5: NP-completeness for polynomial diameter.
* Littman's results, stated there without numbers: zero-cost infinite-horizon existence is PSPACE-complete, and polynomial-length existence is NP-complete.

*What differs.*
* B2 2(b) adds a prescribed visible reference and strong connection, from which whole fibres map onto whole fibres. The size argument itself is Bonet's Theorem 1.
* Bonet asks for one goal to be reached, with empty preconditions. B2 row c uses *partial* injections with endless adversarial requests and is EXPTIME-complete.
* B2 Theorem 4 has commands that are bijections between fibres, but each works only on some readings, and the hidden state must return to *itself*. It is EXPTIME-complete. There is no conflict with Bonet's NP bound: requests are adversarial and the objective is an endless chain of exact resets. The contrast is worth stating in B2.

**Injective automata.** Birget, Margolis, Meakin and Weil,
https://u.cs.biu.ac.il/~margolis/papers/My%20recent%20papers/Pspace%20complete%20problems%20for%20subgroups%20of%20free%20groups%20and%20inverse%20finite%20automata.pdf [T]: intersection emptiness is PSPACE-complete for injective (Prop 5.1) and inverse (Prop 5.3) automata, against NC for permutation automata with one accept state (credited there to Babai, Luks and Seress).
This is a one-player fact close to row e, and supports B2's reading of the gap.

**Careful synchronization.** Martyugin, https://link.springer.com/article/10.1007/s00224-013-9516-6 [A]: PSPACE-complete for partial automata, also with two letters. No injective case was seen in the abstract. Injective letters cannot merge states, so the question is different there [I].

**Succinct planning.** Rintanen 2004, https://users.aalto.fi/~rintanj1/papers/Rintanen04icaps.pdf [T]: unobservable planning is EXPSPACE-complete (Theorems 12, 13, the latter already for deterministic operators); partially observable planning is 2-EXP-complete (Theorems 14, 15, 17); with deterministic operators it is in EXPSPACE (Theorem 19). B2's comparison is right.
Injective or reversible actions are not discussed.

**Hidden state moved by a group.** S. Korsky, *Permutations of counters on a table*, Theorem 1.2, https://arxiv.org/pdf/2112.04965 [T], extends Bar Yehuda, Etzion and Moran (1993): the blind player wins iff the group order and the modulus are powers of one prime, or one of them is 1.
Here the adversary permutes and the player shifts blindly. It is a winnability criterion, not a complexity result, and has no requested reading or reset to the hidden start.

**Verdict.** Framework known. Theorem 2(b) and rows e, e' partly known. No source found in this search for the reset rows c and d, row e'' in this form, or Theorem 4.

## Limits of this check

* Two sources could not be opened: https://arxiv.org/pdf/2612.45855 (*Branched coverings of spheres and exceptional sets of codimension four*, December 2026, possibly relevant to D1) and https://zenodo.org/records/25116402 (*Target sets and feedback in blind spinning-switch games*, possibly relevant to B2). Both should be read before anyone relies on "no source found" for D1 or B2.
* Fajstrup was searched only through the directed-topology queries; none of her papers was opened individually.
* Extended search was used for D1 (five times), C1 (three times), A1 and A2, B3 and B2. Older topology (1950 to 1980) is poorly indexed by this tool, so D1 is the entry where a missed source is most likely.
* Inferences marked [I] are mine and have not been refereed.
