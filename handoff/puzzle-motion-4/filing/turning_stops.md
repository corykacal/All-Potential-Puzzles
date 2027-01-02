# To file

Files: `research/turning_stops.md` to `research/universal/turning_stops.md`, `lab/turning_stops.py`, `lab/test_turning_stops.py`. No Lean file. `scratch/` is not needed.

## (a) index/theorems.md

### two_cap_cuts
- status: written
- where: research/universal/turning_stops.md; lab/turning_stops.py
- says: Two caps of a ball turn by 1/n and 1/m about axes at any angle. Let c be the point seen from the two axes under the angles pi/n and pi/m, and gamma the third angle of that triangle. If c lies inside both caps and gamma/pi is irrational, endless cuts are needed. If the lens seen from one axis has half width at most pi/n there, finitely many cuts suffice. If each axis point lies outside the other cap and the half widths are at most 2pi/n and 2pi/m, which always holds for n, m at most 4, the first condition decides the matter exactly. Two equal caps with equal turns have the critical radius tan r = tan(alpha/2)/cos(pi/n). For perpendicular threefold caps this is depth 1/sqrt 5. Shallow caps have n+m+2 pieces and nm(n+m-1)!/2 arrangements.
- limits: Caps have radius at most 90 degrees. Wider lenses with an order of at least 5 are open when no such point lies inside. More than two caps are covered only by `shallow_grips` and finite groups.
- needs: discrete_turns
- for: example limit

### spin_criterion
- status: written
- where: research/universal/turning_stops.md; lab/turning_stops.py
- says: If a repeatable sequence of turns of caps brings a point back, the point never meets a boundary or an axis of the turning grip, and its surroundings come back turned by an irrational part of a circle, then no finite set of cuts keeps the turns open. By this the partial turns of the Helicopter Cube need endless cuts at flat cut depth below 4/sqrt 34 of the radius even when each partial turn is undone right after the neighbor turned, and at every depth with overlapping neighbors when partial turns may be repeated.
- limits: Sufficient only. Whether endless cuts always come this way is open. The outline of the real Helicopter Cube is not modeled.
- for: example limit

### shallow_grips
- status: written
- where: research/universal/turning_stops.md
- says: Any number of caps with turns of finite order need finitely many cuts when, for each grip, the turned copies of its overlaps with other grips coincide or have no common inside point. The axes may generate an infinite group.
- limits: Three caps with a common inside point are excluded.
- for: example

### turning_stops
- status: written
- where: research/universal/turning_stops.md
- says: The turning version of `grid_motion`. In a finite puzzle of turning grips, every continuous play between stops can be replaced by turns from stop to stop with no more turns and no more total angle. Each grip has finitely many stops in each arrangement. With finitely many stop arrangements the space of all positions is a finite cell complex made of products of intervals. For grips permuted by a finite group the stops are computed from the axes, and the Rubik's Cube, Megaminx, Pyraminx, Skewb and Dino Cube have only their listed stops.
- limits: Parts move only by turns of free grips, with plane or cone boundaries. Grips on one axis are disjoint layers, and overlapping grips cross each other. Loose play between parts is not covered.
- for: M

## (b) index/lean.csv

None.

## (c) research/families.csv

two_cap_cuts,Turning caps with a critical size,universal/turning_stops.md,At which depth do two turning caps of a ball need endless cuts,motion,pieces of a ball cut by two caps,turn one cap by its listed angle,all pieces,keep every listed turn open after every sequence,cuts,proof,equal caps are finite up to tan r = tan(alpha/2)/cos(pi/n) and endless beyond it when one explicit angle is irrational,two caps of radius at most 90 degrees and some wide overlaps with orders above four stay open,discrete_turns
turning_stops,Stops of turning parts,universal/turning_stops.md,Does continuous turning reach more than turning from stop to stop,motion,pieces held in turning grips,turn a free grip by any angle,all pieces,join two stop arrangements,turns and total angle,proof,stop turns suffice with no more turns and no more angle,only turns of free grips and no loose play,two_cap_cuts
helicopter_partial,Partial turns of the Helicopter Cube,universal/turning_stops.md,Do the partial turns force endless cuts,motion,a ball with twelve edge grips,half turns and the partial turns that free a neighbor,all pieces,keep the demanded turns open,cuts,proof,endless below depth 4/sqrt 34 even when every partial turn is undone at once,flat cuts on a ball and not the outline of the real puzzle,two_cap_cuts

## (d) index/known.md

Change `two_disc_jumbling`, field `gives`: replace "The only theorem found that says" by "The first theorem found here that says", and add: "`two_cap_cuts` is the version for two caps of a ball."
Change `jumbling_solids`, field `gives`: add "`two_cap_cuts` and `spin_criterion` now decide several cases."

### niven_cosines
- cite: Niven, Irrational Numbers, Carus Mathematical Monographs 11 (1956), Corollary 3.12
- says: A rational part of a circle has a rational cosine only for the values 0, 1/2, -1/2, 1 and -1.
- read: secondary
- gives: Irrational turns from rational cosines, used in `spin_criterion`.
- for: limit
- where: research/universal/turning_stops.md

## (e) research/README.md, physical fit and movement

| When do turning parts have finitely many stops? | [Critical size of two turning caps, partial turns of the Helicopter Cube, and stops in place of continuous play](universal/turning_stops.md) · [Checks](../lab/test_turning_stops.py) |

## (f) research/open_questions.md

Replace the row "When does a twisty solid need endless cuts?" by

| [When does a twisty solid need endless cuts?](universal/turning_stops.md) | Two caps of a ball are settled in a range that covers all turns of order at most 4 and all equal caps up to the critical size (`two_cap_cuts`). Two threefold caps about perpendicular axes become endless exactly below depth 1/sqrt 5. The partial turns of the Helicopter Cube need endless cuts (`spin_criterion`). A finite group or shallow overlaps never do. | (example) Settle two caps with orders 6 and 7 at 2.069 radians and depths 0.083 and 0.361, where no spin center lies inside both caps and the cuts did not close within 300 circles. Then take three caps with a common overlap. |

In `index/plain_words.md` add `two_cap_cuts spin_criterion turning_stops` to the line that starts with "turn, twist, rotate".

## (g) index/dead_ends.md

### infinite_group_jumbles
- tried: Conclude that a twisty puzzle needs endless cuts because its turns generate an infinite group.
- why: Two threefold caps about perpendicular axes generate a free product, yet down to depth 1/sqrt 5 they have only 8 pieces.
- where: research/universal/turning_stops.md
- instead: spin_criterion, which needs a point that really returns.
- for: limit
