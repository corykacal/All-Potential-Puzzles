# Breakwater census and an exact escape criterion

**Design result.** Starting with a 9×9 grid and a central vacancy gives 599,466,256 domino tilings. Of those, 22,790,756 allow a small disk to escape from the vacancy. Just eight still cage the large disk after every deletion of up to three posts. They form one orbit under the symmetries of the square. This note records the counting argument and the computational checks separately from the [general construction](breakwater.md).

## Model

Use a square of (2k+1)×(2k+1) cells for k≥2. The center cell is empty. Every other cell is used exactly once by an orthogonal domino. Cell centers have even coordinates in [−2k,2k]². A post sits at each domino midpoint. Treat the puck as a point and inflate every post by the puck radius. For a 20 mm cell pitch the coordinate unit is 10 mm. A 12 mm post and pucks of diameters 24 and 29.2 mm give exclusion radii 1.8 and 2.06. Touching is forbidden. The edges of the board have no wall. All non-post surfaces are assumed flush, including the central vacancy. The player can remove specified posts without changing other positions.

## Eight possible exit strips

For 5/3 < R < 2, a small puck can escape **if and only if** there is a straight strip of k rows, each holding the same two side-by-side parallel dominoes. One possible north strip occupies the four cell columns −1, 0, 1, 2 in cell indices, at rows 1 through k. Its posts have x-coordinates −1 and 3 in half-pitch units. Reflect and rotate this specification for all eight possibilities.

**Necessity.** Draw the grid joining adjacent cell centers, including the outside perimeter of centers. Any segment between two occupied cells has length 2. Normalize it to endpoints (0,0) and (2,0). If the left partner does not extend directly left, the distance from (t,0) to its post is at most √(1+t²). Distance to the other post is at most 3−t. The smaller bound is at most 5/3, since the two functions meet at t=4/3. Reflect for the right endpoint. Thus a crossing requires both dominoes to extend away from the segment along its line. This leaves a gap at the midpoint. On a face of the grid away from the vacancy, two adjacent edges cannot both have gaps. Their common endpoint would require two perpendicular partners. A path leaving the four faces incident to the vacant center for the last time can only proceed straight across successive opposite edges. Backtracking does not change this. The gaps enforce the stated strip all the way to the perimeter. A path cannot slip through an occupied grid vertex because its own post is at distance 1.

**Sufficiency.** For the north strip above, move from (0,0) to (1,1), then follow x=1 to infinity. Every strip post stays at distance at least 2 from the straight north leg. Outside the strip, posts in positive rows cannot intrude into its four covered columns. On the diagonal, a post would have to be unusually close to the origin. The four axial positions at distance 1 are impossible because the center cell is vacant. Of the candidates at squared distance 5, (1,2) and (2,1) contradict the strip. The nearest remaining positions (−1,2) and (2,−1) stay at least 3/√2 away from the diagonal. Posts at radius at least 3 need a separate check since 3−√2 < 2. At radius 3 the only lattice candidates are on the axes and their closest distance to the segment is √5 or larger. All others have radius at least √13. The route therefore has clearance for the entire open interval of R.

## Counting without listing every tiling

Represent vacant cells by a bit mask. The number of completions of the empty mask is one. Otherwise pair the first remaining cell with each remaining orthogonal neighbor, remove the two cells and sum the recursively memoized counts. Start with the central cell removed. To force a strip, first remove its prescribed dominoes. An intersection of strips is impossible if two distinct prescribed dominoes use the same cell. Shared identical dominoes count once.

The columns S₁ and S₂ below are sums over the eight individual strips and the 28 unordered strip pairs. No compatible triple occurs in these runs. A double exit contributes twice to S₁ and once to S₂. Use inclusion–exclusion over all nonempty strip subsets for extensions.

| Side | Tilings | S₁ | S₂ | Small escapes | Completions of one fixed strip |
|---:|---:|---:|---:|---:|---:|
| 5 | 196 | 120 | 8 | 112 | 15 |
| 7 | 75,272 | 4,920 | 36 | 4,884 | 615 |
| 9 | 599,466,256 | 22,883,392 | 92,636 | 22,790,756 | 2,860,424 |
| 11 | 28,838,245,503,008 | 160,957,310,024 | 95,452,900 | 160,861,857,124 | 20,119,663,753 |

The center-deleted matching counts for sides 3 and 13 were 2 and 22,463,213,552,677,201,984. Restricting to quarter-turn invariant tilings produced 300, 4,992 and 147,784 candidates at sides 9, 11 and 13. All blocked the small puck. A quarter turn would require four compatible escape strips.

## Proving a barrier survives deletion

Join two posts when their expanded disks overlap. For the large puck this means squared center distance at most 16. Every joining segment lies in the union. The center is outside each disk since every post has radius at least √5 from the origin. A cycle with odd winding about the origin is an obstruction. Conversely a surrounding boundary can be followed through the disks containing its arcs. Replace each arc by the two segments through the center of its disk. Replace each resulting two-center connection through a common point by the center segment within the two disks. Both replacements preserve winding about the free origin. This yields an odd closed walk in the graph. See [Kumar et al., Point Separation and Obstacle Removal by Finding and Hitting Odd Cycles](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2022.52) for a general separation reduction.

Label an edge by whether it crosses a ray from the origin. Use the positive horizontal ray with a half-open vertical test, one endpoint strictly above and the other on or below, and positive intersection x. This is equivalent here to a sufficiently small positive perturbation. Propagate XOR labels from one vertex of each component. An inconsistent edge closes an odd walk via the search tree. There is no inconsistency precisely when every cycle has even winding parity.

To survive every deletion of up to b posts, first exhibit an odd walk. If none exists the origin is free, even with zero deletions. If b=0 a walk certifies the barrier. Otherwise every successful removal set must hit this walk. Recurse for each vertex on the walk with one less removal available. Using a superset that includes a shared tree prefix is sound and does extra work. Require all branches to remain trapped.

## Independent filters and counts

A cheap rejection uses actual straight rays to infinity. Enumerate primitive integer directions (a,b) with coordinates from −22 to 22. A post (x,y) obstructs that ray when ax+by>0 and 2500(xb−ya)² < 10609(a²+b²). The search used this strict test on a finite set with no equality. In other settings include tangencies under the stated no-contact rule. If fewer than k posts obstruct a ray, removing them frees the large puck. This filter gives only a rejection. Every surviving layout still goes through the exact odd-walk test with budget k−1.

| Side | One strip | Distinct ray masks | Pass ray rejection | Pass exact test | All images after symmetry |
|---:|---:|---:|---:|---:|---:|
| 5 | 15 | 72 | 5 | 1 | 4 |
| 7 | 615 | 136 | 108 | 1 | 8 |
| 9 | 2,860,424 | 232 | 66,748 | 1 | 8 |

Fixing one strip suffices because the eight strip specifications are related by rotations and reflections. Count distinct images of the winners, since the same tiling can have two exits. A second census with no strip filter on sides 5 and 7 agreed. Of the 112 small escapes on side 5, 108 required one deletion and four required two. Of 4,884 on side 7, 4,876 required two deletions and eight required three. A separate [independent check](../background/independent_checks.md) used a different necessary condition to go farther.

## Scope and failure tests

Changing the puck radius can change both topology and the count. The enlarged small and large radii are on opposite sides of the threshold 2. A feasible centerline at an exact tangency is not a positive-clearance witness. Finite rays cannot prove confinement. A raised rim, sloping posts, sliding bases or a puck that tips over a post changes the game. The calculated counts apply to the ideal horizontal slice. A tabletop kit should allow checking the strip and post patterns even if its manufactured tolerances are unknown.
