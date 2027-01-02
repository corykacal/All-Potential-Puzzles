### parts_to_map
- status: written
- where: research/universal/parts_to_map.md
- says: The legal positions of polyhedral parts that only slide split into finitely many classes of positions with the same small motions, joined while these stay the same. Each class is a connected open piece of a flat (stop, slide or area). Two positions are joined by a motion exactly when a chain of classes, each at the border of the next, joins them. The map depends only on the shapes and is computed exactly from linear programs.
- limits: Sliding only. The classes are the connected faces of a Nef polyhedron, which is known. The map keeps loops only if all classes are convex, otherwise use the rooms. It forgets lengths and the number of slides inside an area.
- for: M

### small_gap_same_map
- status: written
- where: research/universal/parts_to_map.md; proofs/GridMotion.lean `play_iff_whole` for reachability
- says: If rooms grow linearly with a gap, the space of legal positions keeps all components, loops and holes between two neighboring values of a finite list of linear programs, and small gaps agree with the tight design. For n loose parts made of boxes with sizes in multiples of u every gap below u/(2(n+1)) per face is small enough, and this bound is sharp.
- limits: Sliding only. The fixed part is pulled in too. General polyhedra have no such uniform bound here.
- for: T M
- needs: grid_motion

### tight_version_certificate
- status: written
- where: research/universal/parts_to_map.md
- says: If parts are grown and every two rooms that met still meet, and no room vanishes, both designs have the same components and the same answer. With triples of rooms they also have the same loops. Growing all faces evenly up to a cap and freezing each face that would lose a meeting gives a unique tight version.
- limits: Needs a cap that tells play from real steps. Two walls in line can come out with a tiny step.
- for: T

### gap_ladder
- status: written
- where: research/universal/parts_to_map.md; lab/parts_map
- says: For sliding polyhedral parts the map changes only at finitely many exact gaps. Start reaches goal exactly from a least gap on, which is the bottleneck value over chains of rooms. For boxes with whole sizes it is a fraction with denominator at most 2(n+1). If all printed parts lie between two versions whose gaps are both between the gap of the solution and the gap at which the lock opens, the solution works and the lock holds, also for uneven errors.
- limits: Sliding only. Exact when the error is measured with a polytope, for boxes a cube. Start and goal are fixed positions.
- for: T
- needs: small_gap_same_map

### map_size
- status: written
- where: research/universal/parts_to_map_limits.md
- says: n loose parts of at most k boxes each have at most (2e k^2 (n+1))^(3n) classes, with e = 2.718. There are examples with n! stops, and with k^(6n) up to a factor that depends on n when the tray has nk boxes. Groups of parts that never meet give a product of maps. A group that can leave by one shift does not change what the rest can reach.
- limits: Counts all components. No useful bound for the component of the start. In the k^(6n) example the pieces of a part do not touch.
- for: bound limit

### turn_gap_decision
- status: written
- where: research/universal/parts_to_map_limits.md
- says: Let inner and outer maps of turning parts be exact up to a clearance that tends to zero. Then refinement decides whether start and goal are joined for every gap except one value, where the answer is yes. For all but finitely many gaps the list of components is right as well. Only passages and pockets without clearance can stay open, and they are reported.
- limits: Assumes the error bounds of the linearization and a bounded region. No rate. A design without any play sits at the exceptional value.
- for: T A
- needs: finitely_many_maps

### box_slide_count
- status: written
- where: research/universal/parts_to_map_limits.md
- says: Two positions in one room of a box puzzle are joined by at most 3n slides of groups along axes, a chain of m rooms needs at most 3nm, and the fewest number of slides is computed exactly by projecting polyhedra. So every solvable box puzzle is solved by finitely many slides.
- limits: Fails for wedges, which can need infinitely many group slides or have none. Kanj and Parsa (2402.17846) bound single moves of rectangles in the plane in a similar way.
- for: cost
