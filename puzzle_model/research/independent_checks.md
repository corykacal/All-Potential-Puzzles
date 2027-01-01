# Independent checks on three puzzle models

These checks use different representations of the same rules. They were run in memory. The counts below are reference values for a fresh implementation. They describe ideal puzzles, with no measured print tolerances.

## How many tracks change the solution?

Start each track at height 0 and finish at 5. A string such as `4141` lists successive turning heights, so the track climbs to 4, falls to 1, climbs to 4, falls to 1, then climbs to 5. Expand each segment into unit steps. Use two or four strict alternating turns, all between 1 and 4 inclusive. There are 6 two-turn and 31 four-turn tracks. Choose unordered subsets of distinct tracks. Keep reversals of the course as distinct inputs.

For the independent check, read a common word of rises and falls. At height h keep **all possible indices** on each track separately. Start each set with index 0. For each command, take both neighbors of every possible index and retain only those at the new height. Reject a command if any set empties. A bitset update is `((S << 1) | (S >> 1)) & positions[new_height]`. The joint possibilities after a fixed word are exactly the Cartesian product of these sets, since the tracks can choose their index directions independently. This argument stops applying when a rule couples local index choices.

Breadth-first search on tuples of sets gives minimum beats D. Sum incoming counts at equal minimum depth to count distinct shortest **direction words**. Several different index walks can produce the same word. The deletion gap is D minus the largest optimum obtained by removing one track.

| Tracks | Subsets | Positive gap | Largest gap | Largest D | Subsets attaining largest D | Unique shortest direction word |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 666 | 621 | 20 | 37 | 1 | 655 |
| 3 | 7,770 | 5,661 | 8 | 45 | 3 | 7,405 |
| 4 | 66,045 | 30,241 | 8 | 53 | 1 | 60,164 |

The 53-beat subset is `4141 4242 3131 3232`. The 45-beat triples all include `4141 3232`, with one of `4242 3142 3131`. For triples, the gap frequencies at 0, 2, 4, 6 and 8 are 2,109, 3,423, 1,454, 668 and 116.

### The unique minimal subset preserving all escape words

All 37 tracks together take **81 beats**, with **576 shortest direction words**. Exactly these 14 are necessary and sufficient to preserve the entire direction language.

    4141 4131 4121 4241 4242 4232 4341
    4342 4343 3131 3121 3231 3232 2121

1. Delete one listed track at a time from the full 37. In list order the new minima are 67, 77, 79, 77, 77, 79, 79, 79, 79, 77, 79, 79, 71 and 79. Removing more constraints cannot raise the minimum. Thus every equivalent subset needs all 14.
2. Keep all 37 sets in the state, but allow omitted tracks to reach the empty set and stay empty. Only the 14 retained tracks may reject a command. Explore to exhaustion, including continuations from height 5. Of 6,024 reachable tuples, none accepts on the retained tracks while failing on any omitted one. The converse inclusion is immediate. Stopping on first exit also preserves equivalence.

This reduction can erase choices, light patterns and other observations. Recheck it before changing the mission.

## Does a balanced history actually cancel?

Use tracks `414143`, `323232`, `314131` in A, B, C order. A joint move changes **each** zero-based index by one in either direction, ending at the same height on all tracks. There are 282 equal-height tuples including isolated ones. Start at (0,0,0) and stop at first exit (19,11,19).

- Visiting (11,9,3) records the checkpoint. This assumes a separate physical test has established the sighting at that station.
- Bit x is set at C indices 7 through 9. Bit y is set at A indices 5 through 7 or 10 through 13. Endpoints are inclusive. Rising bits emit `a` or `b`, falling bits `A` or `B`. Other moves are silent and still cost a beat.
- The x changes occur across local edges 6 and 9, and the y changes across 4, 7, 9 and 13. Edge i joins i and i+1. These two sets use disjoint height bands. An angle alone can be ambiguous. On A, forward edges 7 and 9 lie on the same outward run but emit opposite signs. A physical reader must distinguish their radial positions.

I checked neutral walks using a grammar over vertex pairs, following the approach of [Barrett, Jacob and Marathe](https://wwwmayr.in.tum.de/personen/jacob/Publications/regpath.pdf#page=9). For the checkpoint mission, double the vertex set with a seen bit updated on entering the checkpoint. Remove outgoing edges from both exit copies. Accept only the seen exit.

Initialize all pair distances to infinity, with zero on the diagonal and one for silent edges. Relax by concatenating two known neutral walks or surrounding one with two inverse letters, in either order, at two additional beats. Continue until stable. A neutral nonempty word either starts with silence or its first letter cancels a later letter after the intervening word cancels. The suffix must also cancel. Thus these rules cover all solutions. Retain derivations for witnesses. For lower bounds check that each table entry is at most every applicable rule cost, including the initial cases. Counting derivations would overcount walks.

| Mission | Minimum beats | Shortest index walks |
|---|---:|---:|
| Exit | 57 | 6 |
| Cancel and exit | 75 | 1 |
| Visit checkpoint and exit | 91 | 512 |
| Both and exit | 135 | 2,304 |

The combined grammar table has 77,411 finite ordered pairs out of 564². A separate check counted walks by tracking signed laps of the square of bit states, adding `(1 − y) Δx` per move. Cancellation deletes immediate reversals on that square. A closed walk with no reversals either stays put or winds around the square in one direction. Zero laps therefore exactly characterizes neutrality here. Modulo 256 is sufficient **through 135 beats**, since the signed total cannot reach 256.

All 512 shortest checkpoint walks wind twice. Parity accepts every one. Modulo three gives the correct combined lower bound but also accepts 5,120 extra 135-beat walks winding three times. Replay the actual word. Forbidding the state with both bits set still gives 75 and 135, but leaves only 256 shortest combined walks. Matching two optima alone does not establish equivalence.

## Breakwater without sampling puck positions

Use a square of side 2k+1 cells with the central cell missing. Cell centers are twice integer coordinates relative to the origin. Tile all other cells by dominoes and place a post at each domino midpoint. The puck center moves in the plane from the origin to the exterior. The sums of post and puck radii are 1.8 and 2.06. The board edge imposes no barrier. A robust layout releases the small puck and retains the large one after any deletion of at most k−1 posts.

### Counting the small exits

Between adjacent occupied cell centers the two posts block the connecting segment unless both partners point directly away along its line. For a perpendicular partner, the covered length from its cell center along the segment is at least √(1.8²−1). For an outward partner it is 0.8. Their sum exceeds the segment length 2. Facing partners share a post. Two open edges of a grid square away from the center cannot be adjacent, since the common cell would have two partners. A path leaving the four squares incident to the origin therefore needs a straight strip.

One possible strip pairs columns (−1,0) and (1,2) in each row 1 through k, in cell indices. In physical coordinates a path goes from (0,0) to (1,1) and then up the line x=1. It stays at least 2 from every post. Rotate and reflect this pattern to obtain eight possible exits.

For each of the 256 subsets of forced strips, reject conflicts, coalesce identical pairs and count completions. Scan cells in row order, skip occupied cells, branch right or down at the first free cell, and memoize by scan position and the next row's occupancy mask. Use exact integers. In these sizes no triple intersection has a completion.

| Side | All tilings | Sum over single exits | Sum over pairs | Small escapes | Robust |
|---:|---:|---:|---:|---:|---:|
| 5 | 196 | 120 | 8 | 112 | 4 |
| 7 | 75,272 | 4,920 | 36 | 4,884 | 8 |
| 9 | 599,466,256 | 22,883,392 | 92,636 | 22,790,756 | 8 |
| 11 | 28,838,245,503,008 | 160,957,310,024 | 95,452,900 | 160,861,857,124 | 8 |
| 13 | 22,463,213,552,677,201,984 | 58,083,558,382,551,240 | 16,135,259,241,728 | 58,067,423,123,309,512 | 8 |

### Ruling out competitors by matching

Join large-puck post centers at squared distances at most 16. The segment between them lies in the forbidden union. Confinement requires a cycle winding around the origin. A separating disk boundary can be traced through its consecutive disks and replaced by center segments inside them, preserving winding. Check the start is outside every disk. See [Kumar and colleagues on separation and obstacle removal](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2022.52).

Fix one strip. At each partial tiling include the selected dominoes and every domino still placeable. Omit edges between placements sharing a cell. For each ray from the origin consider only edges crossing its positive half. This graph is bipartite by side of the line. If its maximum matching is smaller than k, [König's theorem](https://www.cs.toronto.edu/~anikolov/CSC473W18/Lectures/koenig.pdf) gives a cover of fewer than k posts. Deleting whichever cover members occur in any completion leaves no winding cycle. Reject that branch. The ray certifies a cut in the graph, even when a straight puck motion along it would collide.

Use both infinitesimal angular offsets of every primitive integer direction (p,q) with max(|p|,|q|) ≤ 3. At post (a,b), use the sign of aq−bp, breaking ties by ±(ap+bq). Recheck affected rays after each placement. Fill the first free cell ordered by absolute row, then absolute column, then row-major index. For k=2 through 6, this search visited 12, 81, 2,092, 32,108 and 481,564 nodes respectively, with one surviving leaf each. Passing the matching filter is only necessary.

For k=2 the survivor has two disjoint enclosing cycles, listed in order around the origin.

    (−1,−2) (3,−2) (3,2) (−1,2)
    (−1,−4) (3,−4) (3,0) (3,4) (−1,4) (−4,3) (−3,0) (−4,−3)

Each larger survivor adds a domino perimeter, choosing the orientation preserving the strip. Each new perimeter adds one disjoint winding cycle with edge lengths at most 4. At least one cycle survives k−1 deletions. Each survivor on the 5×5 board admits two exits. Each survivor on larger tested boards admits one. This explains the orbit sizes. The perimeter construction continues beyond 13, but the uniqueness check stops there.

### Fabrication sensitivity

The 5-cell census changes from 4 robust layouts to 20 just above large radius √18/2, where the next contacts appear. The midpoint of the interval (2, √18/2) is about 2.06066. At nominal 2.06, combined radial error and individual post displacement below 0.06 units preserve these contact decisions. At 10 mm per unit that is 0.6 mm. Treat this as a geometric error budget. Tilt, moving dominoes, surface friction and any rim still need separate tests.
