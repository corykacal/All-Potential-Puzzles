# Filing for departure_growth

Files: research/universal/departure_growth.md, proofs/DepartureGrowth.lean. File this after filing/departure_movers.md, whose row in open_questions.md stays the main one.

## research/open_questions.md, section "Exact departure and affordable paths"

Use the row "Departure beyond dimension four" from filing/departure_movers.md. In its last column replace "Then decide whether linear growth is possible." by:

Then decide whether linear growth is possible. Every gluing that keeps the whole earlier source over each new face needs at least (d^2+d+2)/2 pose dimensions ([growth](universal/departure_growth.md), `departure_growth`), so a linear bound needs pieces with smaller tip fibers.

## index/theorems.md, section "Departure"

Add after `departure_movers`:

### departure_growth
- status: written
- where: research/universal/departure_growth.md; proofs/DepartureGrowth.lean `base_two` `full_floor` `keep_floor`
- says: If the non-manifold part of a finite complex of dimension d has dimension s-1 and the complex has a device with departure, then it has one with both ends and a closed source of dimension 2^s(d+5-s)-3, which is linear in d for fixed s. The gluing that steers the whole slice cannot give less than 5*2^(d-2)-1 in general, and one that keeps the whole slice over each new face cannot give less than (d^2+d+2)/2.
- limits: Written proof without a second reading. Lean covers only the recursions. The two floors limit constructions and are not lower bounds for devices. Whether linear growth is enough in general is open.
- for: D
- needs: departure_all_dimensions departure_size departure_movers

## research/families.csv

departure_growth,How the pose dimension for departure grows,universal/departure_growth.md,Definitions,motion,finite simplicial complex of any dimension,follow every continuous timed path,semialgebraic reading of full pose,leave every hidden pose on time,source dimension,proof,linearly many pose dimensions suffice when the singular part has bounded dimension while gluing with the whole slice over the tip needs at least quadratically many,written without a second reading and the true growth is open,departure_dimension departure_movers departure_criterion exit_links

## index/lean.csv

DepartureGrowth,base_two full_three full_floor keep_floor,The recursions for the source of the departure constructions: 7*2^(d-2)-3 and (3^d-1)/2 from above and the floors 5*2^(d-2)-1 and (d^2+d+2)/2 for two kinds of gluing,,D bound

## index/known.md

Nothing to add.

## index/dead_ends.md

### tighten_the_slice_spheres
- tried: Get a polynomial number of pose dimensions for departure by choosing smaller spheres in the gluing that steers the whole slice over a singular face.
- why: The tip fiber of each glued piece is the whole slice, and a fiber over a face of codimension c has codimension at least c. So each sphere has at least the dimension of the slice and the slice dimension doubles at every step.
- where: research/universal/departure_growth.md
- instead: Steer only toward the requested point of the link, as in the draft departure_quadratic.md, or use pieces with small tip fibers.
- for: D

### sections_at_a_singular_tip
- tried: Build lifts for departure from continuous sections of the reading over closed stars.
- why: If the link has homology below its top degree, a section near the tip would inject that homology into the complement of the tip fiber in a ball, where it is zero.
- where: research/universal/departure_growth.md
- instead: departure_all_dimensions. Approximate the path through a map with connected fibers and correct it exactly with a coordinate that converges.
- for: D
