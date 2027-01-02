# Filing for research/spaces/seven_excess.md

## (a) research/open_questions.md
Remove the row "Do 25 triangles force 33 edges at order seven?". Add to "Avoid reopening these narrower cases":

- [Twenty-five triangles force 33 edges at order seven](spaces/seven_excess.md), counting the edges that lie in triangles. A support with only seven extra incidences needs at least 27 triangles and 37 edges. Counts 9, 34 and 25 occur only by adding an edge that lies in no triangle.

## (b) research/families.csv
seven_excess,Seven extra incidences need 27 triangles,spaces/seven_excess.md,Theorem (written),graph,triangle boundary with rank loss modulo seven,cut along four paths into three patches,first integral homology,force order seven,vertices edges and triangles,proof,25 triangles span exactly nine vertices and 33 edges and a support with excess seven has at least 37 edges and 27 triangles with equality only on eleven vertices,edges outside triangles are not counted and the three-color reduction is taken from seventh_min,seventh_min seventh_order seventh_census branch_flows

Changed limits of existing rows:
- seventh_min: replace "equality at 25 triangles still leaves 34 edges to exclude and the result covers finite abstract simplicial complexes" by "equality at 25 triangles forces 33 edges by seven_excess and the result covers finite abstract simplicial complexes"
- seventh_census: replace "and one case with nine vertices 34 edges and 25 triangles is not covered" by "and the case with nine vertices 34 edges and 25 triangles is settled in seven_excess"

No row for index/lean.csv.

## (c) index/known.md, index/dead_ends.md
known.md: nothing added. Both papers are already cited in research/spaces/seven_bounds.md.

dead_ends.md:
### support_by_counts_alone
- tried: Ask a SAT solver for 25 signed triangles in three colors on nine vertices with the right counts on the branch graph.
- why: It returns complexes with extra closed patches. Their counts are right, but the triangle boundaries are dependent over the rationals and there is no seven-torsion. Forbidding such patches one at a time did not finish in nine minutes.
- where: research/spaces/seven_excess.md
- instead: Grow one connected patch per color across open ordinary edges. This takes seconds.
- for: bound

## (d) sentences now out of date
research/spaces/seven_bounds.md, "Cutting into disks": "The exception is $s=7$, $v=9$, $g=1$, with counts $(9,34,25)$. It respects all three minima, so the bounds do not depend on it. It would be a second support with 25 triangles, and the argument below does not exclude it."
-> "The exception is $s=7$, $v=9$, $g=1$, with counts $(9,34,25)$. It respects all three minima, so the bounds do not depend on it. [Seven extra incidences](seven_excess.md) excludes it."

research/spaces/order_seven.md, "A finite lower bound on size": "The last one has counts $(9,34,25)$. It respects the three minima but is not excluded here, so uniqueness of the counts at 25 triangles stays open."
-> "The last one has counts $(9,34,25)$. It respects the three minima and is not excluded here. [Seven extra incidences](seven_excess.md) excludes it, so 25 triangles force 33 edges."
