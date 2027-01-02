### even_growth_to_last_gap
- tried: Turn printed parts into a tight design by growing all faces evenly as far as the solution survives.
- why: Growth stops at the tightest passage. A second part with more play still jiggles, and its stop stays a small box with many corners.
- where: research/universal/parts_to_map.md
- instead: tight_version_certificate, which freezes faces one by one up to a cap.
- for: T

### cluster_stops_by_distance
- tried: Merge the stops of printed parts that lie within a few gaps of each other and call each cluster one position.
- why: A loose block that sits flush in a wall can sit deeper with gaps. The sliding block then meets a notch in the middle of a slide, far from every stop of the tight design.
- where: research/universal/parts_to_map.md
- instead: Take the classes of a tight version with the same meetings of rooms.
- for: T

### loops_from_position_classes
- tried: Read all loops of the position space from the classes of equal small motions and their borders.
- why: A block that circles an island has one ring-shaped class above all others, so the map shows no loop.
- where: research/universal/parts_to_map.md
- instead: Use the rooms, which are convex, or cut classes into convex pieces.
- for: M

### straight_slides_are_polyhedral
- tried: Compute the positions reached by k straight slides in any direction as a finite union of polyhedra.
- why: Two straight moves of a point through three thin slits reach a region bounded by the curved surface z = xy.
- where: research/universal/parts_to_map_limits.md
- instead: box_slide_count, with a finite list of directions, or real algebra for free directions.
- for: cost

### finitely_many_group_slides
- tried: Show that every solvable sliding puzzle has a solution by finitely many straight slides of one group.
- why: Two wedges in a slanted slot move only together at different speeds. With play that grows from a point, each pair of slides covers only a fixed share of the way.
- where: research/universal/parts_to_map_limits.md
- instead: box_slide_count for boxes, and the condition on good classes for other parts.
- for: cost

### narrow_contacts_are_easy
- tried: Expect a small map or a fast search because each part touches only a few neighbors in a long narrow pattern.
- why: three_position_hardness is PSPACE-complete with a contact pattern of bounded bandwidth.
- where: research/universal/parts_to_map_limits.md
- instead: Split into groups that never meet, and drop parts that have left (map_size).
- for: limit
