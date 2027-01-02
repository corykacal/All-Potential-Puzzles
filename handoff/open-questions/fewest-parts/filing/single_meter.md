# Filing for "One travel reading for mergers" (single_meter)

## (a) Replacement row for research/open_questions.md, section "Extremal constructions"

| [One travel reading for mergers](spaces/planar_mergers.md) | [Two meters](spaces/twin_bound.md) suffice for all finite graph filtrations. With one vertical meter and at most three holes per critical section component, [a finite collection of solution components never merges](spaces/planar_mergers.md). Infinitely many can. With solid sections, one dimension higher, k components merge into one already with one hole. | (C cost) Four holes. First list the groups that extra travel can leave at a section when crossings fill only four of its five boundary circles. Then test whether two edges that are not full can have finitely many double cosets in such a group. |

Add to "Avoid reopening these narrower cases":

- One travel reading cannot merge finitely many solution components in a three-dimensional maze whose critical sections have [at most three holes](spaces/planar_mergers.md). Erased loops that run parallel to the boundary of their section never help, with any number of holes.

## (b) Rows

index/lean.csv: none (no Lean file).

research/families.csv:

planar_mergers,Finite sets of solution components never merge with three holes,spaces/planar_mergers.md,Three holes,motion,polyhedral housing,translate and reverse,whole timed path,count and merge path components,vertical variation,proof,above each reduced walk there is one component or infinitely many when critical sections have at most three holes and a possible merger happens within a fixed extra travel,four or more holes open and the three hole case uses known facts on two-bridge links,single_meter twin_bound
solid_mergers,Finite merger with one reading one dimension higher,spaces/planar_mergers.md,A finite merger in four dimensions,motion,four box layers with a tube that winds k times,move a point with one counted coordinate,whole timed path,merge exactly k components into one,variation of the fourth coordinate,proof and finite check,exactly k components for travel from one up to three and one component from three on,region of positions without designed solid parts,planar_mergers twin_bound

research/README.md, next to the row of single_meter:

| Can a section with two or three holes merge finitely many solutions? | [No, but solid sections can](spaces/planar_mergers.md) · [Checks](../lab/test_planar_mergers.py) |

research/background/experiments.md, after the row of single_meter:

| Can a section with two or three holes merge finitely many solutions? | [No, but solid sections can](../spaces/planar_mergers.md) | [Tests](../../lab/test_planar_mergers.py) <!-- claims planar_mergers --> |

## (c) index/known.md and index/dead_ends.md

known.md:

### two_bridge_quotient
- cite: Lee and Sakuma, Simple loops on 2-bridge spheres in 2-bridge link complements, https://arxiv.org/abs/1104.3462
- says: The group of a two-bridge link is the group of a sphere with four holes divided by two simple closed curves, one filled on each side (Section 2).
- gives: The groups left at a flat section with three holes when one loop is erased from above and a crossing one from below. Nothing about travel limits.
- for: C cost
- read: Section 2
- where: research/spaces/planar_mergers.md

### quasiconvex_products
- cite: Minasyan, On products of quasiconvex subgroups in hyperbolic groups, https://arxiv.org/abs/math/0404397
- says: Products of quasiconvex subgroups of a hyperbolic group are quasiconvex, with a description of their intersections.
- gives: Background for double cosets. The case needed here, two finitely generated subgroups of infinite index in a free group, has a short proof in the note.
- for: C cost
- read: abstract
- where: research/spaces/planar_mergers.md

dead_ends.md:

### finite_merger_by_index
- tried: Merge finitely many solutions with one reading by letting a crossing reach a subgroup of finite index, or finitely many double cosets, in the group of a flat section with two or three holes.
- why: A flat surface inside a flat surface gives a free factor, so the index is one or infinite. Two subgroups of infinite index leave infinitely many double cosets. With three holes erased loops can leave a two-bridge link group, and the same alternative holds.
- where: research/spaces/planar_mergers.md; lab/test_planar_mergers.py
- instead: Use a second reading, or sections that are solid instead of flat.
- for: C cost

## (d) Sentences now out of date

research/spaces/single_meter.md
* "So a [two-circle merger](twin_bound.md#two-circles-that-merge) with just one meter requires a more complicated section." Add: "It needs a section with [at least four holes](planar_mergers.md), if it is possible at all."
* "It leaves the general one-meter question open." Correct: "[At most three holes](planar_mergers.md) are settled in the same way. Four or more are open."
* "The theorem does not decide whether such interactions permit a finite merger." Still true for four holes. Add a link to planar_mergers.md.

research/spaces/twin_bound.md
* "Whether a single reading in a different housing suffices for all mergers remains open." Still true. Add: "It would need critical sections with [at least four holes](planar_mergers.md)."
