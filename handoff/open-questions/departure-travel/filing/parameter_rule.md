# Filing for research/departure/parameter_rule.md

Files: `research/departure/parameter_rule.md`, `lab/test_parameter_rule.py`. No Lean file, so no row for index/lean.csv. Theorems 1 and 2 and Proposition 4 are written with complete proofs and no second reading. Theorem 3 is a draft and must not be entered as a result.

## research/open_questions.md

This replaces the row "Finite graphs over several walls" proposed in the filing text of graph_sweeps (or the row "Finite graphs as a parameter test", if that one still stands):

| [Finite families over several walls](departure/parameter_rule.md) | For targets of dimension d the finite complexes of requests that detect every obstruction to a section are those of dimension at least d − 2. One dimension less misses the cone on a two-wall shell for every d ≥ 4. A drafted argument extends this to any number of walls. | (D) Confirm the draft: check the positive Ricci metrics on connected sums of products of two spheres, and write the perturbation of the broken geodesic energy with constants. Then prescribe both ends, and join such cones over a whole four-complex. |

## index/theorems.md, section Departure

### parameter_dimension
- status: written
- where: research/departure/parameter_rule.md
- says: If one mechanism follows every family of requests over some finite complex of dimension m, then the link of every face of codimension c is connected up to dimension min(m, c-2). So every finite complex of dimension at least d-2 detects all violations of the section link test for targets of dimension d.
- limits: The converse uses the PL four-sphere hypothesis of section_links from dimension five on. No second reading and nothing in Lean.
- for: D
- needs: departure_necessary section_links

### parameter_dimension_sharp
- status: written
- where: research/departure/parameter_rule.md; lab/test_parameter_rule.py
- says: For every d at least five one mechanism over the cone on a shell of dimension d-1 follows every family over every finite complex of dimension at most d-3, with free final poses, although this cone fails the section link test. The source is a closed manifold of dimension 2(d-1)^2.
- limits: Dimension four is the separate device of graph_sweeps and dimension three the cone on the projective plane. Starts prescribed, final poses free. No minimum for the source. No second reading and nothing in Lean.
- for: D limit
- needs: parameter_dimension

## research/families.csv

parameter_rule,The dimension of a family that tests for a section,departure/parameter_rule.md,Results,motion,finite complexes and the cone on a shell in every dimension,follow timed paths continuously,compatible prescribed starts,least dimension of a finite parameter complex,abstract dimension,proof,dimension d-2 detects every violation and dimension d-3 misses the two-wall shell,written without a second reading and three or more walls are a draft,graph_sweeps compact_probe finite_lifts section_extension

## index/dead_ends.md

### compact_bundle_for_odd_shells
- tried: Follow directions on a sphere of odd dimension n through a bundle with compact fiber and highly connected total space, as the Hopf map does over the two-sphere.
- why: The Wang sequence gives a derivation with value one on a class of even degree, so all its powers survive and the fiber has infinite cohomology. For even n a sphere bundle needs Hopf invariant one.
- where: research/departure/parameter_rule.md
- instead: parameter_dimension_sharp. Use words of four rotations, whose fibers agree with the loop space only as far as the requests can see.
- for: D

## Small changes in existing notes

- research/departure/compact_probe.md, last section on finite graphs: add "Finite complexes of dimension two suffice and graphs do not, by [the dimension rule](parameter_rule.md)."
- research/departure/graph_sweeps.md, after its table: add "An interval can replace the circle in the second row and a square the torus in the third, by [the dimension rule](parameter_rule.md)."
- research/README.md, new row after the one on finite graphs: | How large must a finite family of requests be to test for a standard setup? | [Exactly two dimensions less than the target](departure/parameter_rule.md) |
