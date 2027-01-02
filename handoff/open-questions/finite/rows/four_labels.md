# Index changes for the question "Four labels without named trials"

## Open question row

REMOVE. The exact number is six, and for every n at least 3 it equals the middle binomial coefficient, the same as with named trials. See research/spaces/natural_meters.md (`written`, finite core in Lean).

If a follow-up is wanted, this row can take its place:

| [Four labels with rational homology](spaces/natural_meters.md) | With coefficients modulo 2 the middle binomial count is exact for every number of labels. For rational coefficients, or modulo an odd prime, four labels need at least five adjustable readings by linear algebra (checked modulo 3 and 10,007) and six suffice. The parity that excludes five modulo 2 can be balanced once 2 is invertible. | (C) Look for finite complexes with loops for the four triangles and three squares of the complete graph on four points such that each square lies, up to a multiple, in the subgroups of both pairs of triangles, with first rational homology of rank three and no second homology. Such loops would realize the table in FiveOrders.lean. |

Text elsewhere that the result overtakes: the last sentence of "Stronger lower bound without named trials" in research/spaces/flat_orders.md, the end of "What survives without named trials" in research/spaces/face_meters.md, and the table under "More independent obstructions" in research/spaces/flat_packing.md, whose lower bounds 22, 37, 130, 258, 475, 947 and 1760 become 35, 70, 252, 462, 924, 1716 and 3432. The bounds in those places for boundary columns alone stay correct and useful.

## index/lean.csv

NaturalMeters,antichain_needs six_readings no_balanced_loops three_readings,Counting of monotone readings from excluded comparisons and the group lemma that stops five readings on four labels,,C
FiveOrders,five_monotone five_extra,Five readings on the 167 complexes with four labels whose common comparisons are inclusions or move one edge of a forest,,C

## research/families.csv

natural_meters,Exact number of readings when only homology maps must agree,spaces/natural_meters.md,Statement,motion,one fixed machine selecting every complex on n labels,raise travel limits,reduced homology modulo 2 with all inclusion maps,select all complexes,adjustable readings,proof,the middle binomial coefficient is necessary and sufficient for every n at least three,coefficients modulo two and monotone settings required with topology on paper,homology_meters flat_homology face_meters natural_five
natural_five,Linear algebra alone allows five readings on four labels,spaces/natural_meters.md,Why the test on homology groups stops at five,motion,167 complexes on four labels,raise travel limits,vector spaces and maps,extend the homology maps to all settings,adjustable readings,proof,five readings admit compatible linear maps but no spaces have them as homology,four readings excluded by computation,natural_meters flat_homology
natural_lean,Counting and group lemma for unnamed trials,../proofs/NaturalMeters.lean,theorem no_balanced_loops,motion,monotone readings on complexes,compare a full simplex with the sets avoiding it,limits,exclude comparisons,adjustable readings,lean,antichains need separate readings and the seven circles of the complete graph on four points cannot be balanced modulo two,the topology joining the parts is outside Lean,natural_meters

## index/known.md

### module_realization
- cite: Harrington, Otter, Schenck and Tillmann, Stratifying multiparameter persistent homology, https://arxiv.org/abs/1708.07390
- says: Every finitely generated multigraded module over a prime field or the integers is the homology in any one chosen positive degree of a finite complex that grows with several parameters (Theorem 2.11).
- gives: One degree at a time there is no obstruction beyond linear algebra. It says nothing about prescribing all degrees at once, and research/spaces/natural_meters.md shows a system in degrees zero and one that no spaces realize when degree two must vanish.
- for: C limit
- read: statement of the theorem
- where: research/spaces/natural_meters.md

## index/dead_ends.md

### homology_factorization_only
- tried: Decide the number of adjustable readings on four labels by rejecting the extra comparisons that force impossible factorizations of homology maps.
- why: Five readings pass the test. Explicit linear maps fit all 167 complexes, but no spaces have them as homology.
- where: research/spaces/natural_meters.md; proofs/FiveOrders.lean `five_extra`
- instead: Follow the faces by chains. natural_meters gives the exact count.
- for: C

## research/README.md

| Does dropping the names of the trials save any controls? | [No, from three labels on](spaces/natural_meters.md) · [Lean](../proofs/NaturalMeters.lean) · [Checks](../lab/test_natural_meters.py) |
