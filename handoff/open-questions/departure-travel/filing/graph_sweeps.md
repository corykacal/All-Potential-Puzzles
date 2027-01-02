# Filing for research/departure/graph_sweeps.md

Status of the results: reviewed, complete proof that passed a complete second reading in `research/departure/graph_sweeps_review.md`. The disk theorem in that review is written, with no second reading of its own. No Lean file. The key steps (triviality of circle bundles over open planar sets, extension of maps to the two-sphere) are topological and do not fit plain Lean, so no row for index/lean.csv.

Files: `research/departure/graph_sweeps.md`, `research/departure/graph_sweeps_review.md`, `lab/test_graph_sweeps.py`, `lab/test_graph_sweeps_turn.py`. Extra rows for the disk theorem are in `filing/graph_sweeps_review.md`.

## research/open_questions.md

The row "Finite graphs as a parameter test" is answered (no). Replace it by this row:

| [Finite graphs over several walls](departure/graph_sweeps.md) | One device over the cone on a two-wall shell follows every family indexed by a finite graph, and no device there follows the shrinking circles. Finite graphs force every vertex link of a four-complex to be a three-sphere with open balls removed. | (D) Is this condition also sufficient? Start with the cone over three walls. Find a semialgebraic map from a ball onto a 2-connected torus bundle with connected and simply connected fibers. |

## research/families.csv

New row:

graph_sweeps,Finite graphs miss the second wall of a shell,departure/graph_sweeps.md,The device,motion,cone on a spherical shell read from a two-sphere times a seven-sphere,follow timed paths continuously,compatible prescribed starts or both ends,separate finite graph families from shrinking circles,abstract dimension,proof,one device lifts every finite graph family while no device lifts the compact planar family and one torus already detects the whole section criterion,passed a second reading and three or more walls are open,compact_probe finite_lifts shell_lift bridge_atlas

In the row `compact_probe` change "and the finite graph question is open" to "and finite graphs do not suffice by graph_sweeps", and add graph_sweeps to its last field.

## research/departure/compact_probe.md

Replace the sentence "It does not settle the corresponding test with only finite graphs as parameters." by:

Finite graphs do not suffice as parameters, by [a device over the cone on a shell](graph_sweeps.md). A single torus does, and so does [a single disk](graph_sweeps_review.md#one-disk-is-enough).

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
- instead: compact_probe, or requests indexed by one disk or one torus
- for: D

## index/theorems.md

Under "## Departure":

### graph_sweeps
- status: reviewed
- where: research/departure/graph_sweeps.md; research/departure/graph_sweeps_review.md
- says: One device over the cone on a spherical shell follows every family of timed plays indexed by a finite graph, also with both hidden ends prescribed. No device over that cone follows the interval with shrinking circles. In dimension four a device for all families on one circle forces every vertex link to be a three-sphere with open balls removed, and a device for all families on one torus exists exactly when the section link test holds.
- limits: Nothing is in Lean. The source has dimension nine, or eight with free final poses, and no minimum is known. Whether the cone over three or more walls has such a device is open.
- for: D limit
- needs: exit_links compact_probe section_extension
