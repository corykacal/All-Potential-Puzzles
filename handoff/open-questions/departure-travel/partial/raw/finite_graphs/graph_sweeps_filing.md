# Filing for research/departure/graph_sweeps.md

Status of the results: written, complete proof, no second reading. No Lean file. The key steps (triviality of circle bundles over open planar sets, extension of maps to the two-sphere) are topological and do not fit plain Lean, so no row for index/lean.csv.

Files: `research/departure/graph_sweeps.md`, `lab/test_graph_sweeps.py`.

## research/open_questions.md

The row "Finite graphs as a parameter test" is answered (no). Replace it by this row:

| [Finite graphs over several walls](departure/graph_sweeps.md) | One device over the cone on a two-wall shell follows every family indexed by a finite graph, and no device there follows the shrinking circles. Finite graphs force every vertex link of a four-complex to be a three-sphere with open balls removed. | (D) Is this condition also sufficient? Start with the cone over three walls. Find a semialgebraic map from a ball onto a 2-connected torus bundle with connected and simply connected fibers. |

## research/families.csv

New row:

graph_sweeps,Finite graphs miss the second wall of a shell,departure/graph_sweeps.md,The device,motion,cone on a spherical shell read from a two-sphere times a seven-sphere,follow timed paths continuously,compatible prescribed starts or both ends,separate finite graph families from shrinking circles,abstract dimension,proof,one device lifts every finite graph family while no device lifts the compact planar family and one torus already detects the whole section criterion,written without a second reading and three or more walls are open,compact_probe finite_lifts shell_lift bridge_atlas

In the row `compact_probe` change "and the finite graph question is open" to "and finite graphs do not suffice by graph_sweeps", and add graph_sweeps to its last field.

## research/departure/compact_probe.md

Replace the sentence "It does not settle the corresponding test with only finite graphs as parameters." by:

Finite graphs do not suffice as parameters, by [a device over the cone on a shell](graph_sweeps.md). A single torus does.

## research/README.md

Row after "Can one planar family detect every obstruction to a standard setup?":

| Do finite graphs of requests detect the same obstructions? | [No, they miss the second wall of a shell](departure/graph_sweeps.md) |

## index/known.md

### ungar_slicing
- cite: Ungar, Conditions for a mapping to have the slicing structure property, https://msp.org/pjm/1969/30-2/pjm-v30-n2-p18-p.pdf
- says: A map between finite-dimensional compact ANRs that lifts homotopies of all polyhedra is a Hurewicz fibration (Corollary 1).
- gives: Finite and compact parameter spaces can differ only when their dimension is limited. The limited case is not treated there. Only the statements were read.
- for: D
- where: research/departure/graph_sweeps.md

## index/dead_ends.md

### finite_graph_sweeps
- tried: Use all finite graphs of requests, or one arc with infinitely many short requests, in place of the interval with shrinking circles.
- why: On an arc each extra hidden turn can be handed to the next piece and unwound near the tip. One device over the cone on a two-wall shell follows all finite graphs although the section criterion fails.
- where: research/departure/graph_sweeps.md
- instead: compact_probe, or requests indexed by one torus
- for: D

## index/theorems.md

No entry proposed before a second reading.
