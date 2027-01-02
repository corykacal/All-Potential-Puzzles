# Filing for departure_dimension

Files: research/universal/departure_dimension.md, proofs/DepartureSize.lean, lab/departure_sphere_map.py, lab/test_departure_sphere_map.py.

## research/open_questions.md, section "Exact departure and affordable paths"

Replace the row "Departure beyond dimension four" by:

| [Departure beyond dimension four](universal/departure_dimension.md) | A [test on links](universal/departure_criterion.md) decides departure in every dimension (`departure_all_dimensions`). The least source dimension for the cone on a product of two 2-spheres is exactly six (`departure_six`). When a complex of dimension d has a device, one of dimension (9·5^(d-2)-1)/2 exists, so the number of movers is bounded by d alone (`departure_size`). Both are written proofs without a second reading. | (D) With the final pose prescribed too, decide between six and seven for the same cone. Then replace the exponential bound by a linear one, or show a complex of dimension d that needs more than d+1. |

## index/theorems.md, section "Departure"

Add after `departure_all_dimensions`:

### departure_six
- status: draft
- where: research/universal/departure_dimension.md
- says: The cone on S^2 x S^2 has a device with departure of dimension six and none of smaller dimension. The reading off the tip is an explicit map from the five-sphere onto S^2 x S^2 that lifts every timed path from every start. With the final pose prescribed too, dimension seven is enough.
- limits: Written proof without a second reading. Whether six is enough with both ends is open.
- for: D
- needs: departure_all_dimensions

### departure_size
- status: draft
- where: research/universal/departure_dimension.md; proofs/DepartureSize.lean `source_size`
- says: If a finite complex of dimension d at least two has a device with departure, it has one with both ends and a closed source of dimension at most (9*5^(d-2)-1)/2. So the number of loose movers is bounded by d alone.
- limits: Written proof without a second reading. Lean covers only the arithmetic of the recursion. The bound is exponential in d and not claimed sharp.
- for: D
- needs: departure_all_dimensions

In `departure_all_dimensions` replace the sentences "The size of the device is not bounded in terms of the complex. For the cone on S^2 x S^2 the source has dimension at most 11." by "See `departure_size` and `departure_six` for the size of the device."

## research/families.csv

departure_dimension,Smallest devices for departure,universal/departure_dimension.md,Definitions and statements,motion,finite simplicial complex of any dimension,follow every continuous timed path,semialgebraic reading of full pose,leave every hidden pose on time,source dimension and loose movers,proof,the cone on a product of two 2-spheres needs exactly six pose dimensions and every complex needs at most a number of movers fixed by its dimension,written without a second reading and the general bound is exponential,departure_criterion exit_links collar_lift

In the row departure_criterion replace "read twice and not in Lean with no bound on movers from the dimension alone" by "read twice and not in Lean and for the size see departure_dimension".

## index/lean.csv

DepartureSize,flat_saddle source_size,A wave on a hexagonal torus has only saddles at critical points of value zero (determinant identity for integers) and the source of the departure construction has dimension (9*5^(d-2)-1)/2,,D bound

## index/known.md

Nothing to add.

## index/dead_ends.md

### remove_folds_locally
- tried: Get a departure map from a sphere onto a manifold by changing any given map near the places where its fibers are born or vanish.
- why: The same local changes would work over a Euclidean space. There a map with departure from a closed manifold cannot exist, because its image would be both compact and open.
- where: research/universal/departure_dimension.md
- instead: departure_six. Cut the sphere out of a torus bundle by a function whose restriction to each torus is an eigenfunction, so that no fiber begins or ends.
- for: D

## Small corrections in linked notes

research/universal/departure_criterion.md, Statements, Corollary 5: "The number of movers depends on K; no uniform bound is proved." can be followed by "A bound from d alone is in [departure_dimension.md](departure_dimension.md)." Section 6, item "Open", can drop the least source dimension and the mover bound. In Section 2 the representation V can be taken trivial, as shown there in Proposition 8.
