# Shared model: machines whose parts only object in pairs

Two rigid bodies either overlap or they do not. So every contact rule between rigid parts is a condition on pairs of parts.
This file fixes the definitions for the "universal" group so that its results combine. The lead has checked the constructions marked CHECKED by brute force.

## Pair machine

* Bars 1..N. Bar i slides along its own straight track. Its position p_i is an integer in a finite interval. The number of positions minus one is its travel.
* For each pair i<j there is a set R_ij of allowed pairs (p_i,p_j). A pose is legal when every pair is allowed. P is the set of legal poses.
* A step moves one bar by one, staying in P. |P| is the cube complex made of all unit cubes whose corners all lie in P. Because rules are pairwise,
  a cube is present exactly when all its square faces are.
* Solid version: bar i carries a peg that runs in a window of bar j. The peg sees exactly the relative position (p_i,p_j), so ANY set R_ij can be cut as one flat maze window.
  Equivalent single-body version for three bars: one body made of three perpendicular rods through a common centre, moving inside a hollow cube. The rod along z
  passes through the maze R_xy cut in the two faces perpendicular to z, and so on. This is the mechanism of Oskar van Deventer's "Oskar's Cube". A position of the centre is
  legal when all three flat mazes allow it, so its space is the 3D maze whose three shadows are the three flat mazes.
* Equivalently P is a box with full axis-parallel rods drilled through it, one rod for each forbidden pair.

Computing the position space of a mechanism from the spaces of its pairs of parts is known from Joskowicz and Sacks (`pair_spaces` in index/known.md). The theorems here ask the reverse: which puzzles such pairs can make.

Existing theorem to build on, research/universal/guide_limit.md: for interval sliders with arbitrary pair rules, higher homotopy vanishes, and m commuting independent loops need at least 2m sliders.

## What "the machine is this puzzle" means

Let G be a finite graph (loops and parallel edges allowed), the states and reversible moves of a puzzle.
A machine *realizes* G when there are disjoint nonempty step-connected sets S_v in P (stations, one per vertex) such that P minus the stations splits into
step-connected corridors in bijection with the edges of G, each corridor touching exactly the stations at the ends of its edge, and |P| collapses to G respecting this. So every pose at a station can
take every exit, every play is a walk in G, every walk can be played, undo is always available, and each reduced walk is one contractible family of plays.

For rule sets on bits instead (each visible bar reads off or on by the part of its track it is in) use the exactness conditions:
(1) every legal pose reads an allowed state; (2) the legal poses with a given reading are nonempty and step-connected; (3) every allowed single change of reading is available by one step from that set.
Together these give a branching bisimulation between the machine and the abstract rule, from every pose.

## The three-maze construction (CHECKED on K5, K7, K3,3, Petersen and 300 random graphs: components, Euler characteristic and absence of squares all match)

Bars x, y, z. Put spine points p = 0..k-1 at x = 2p. The fixed GATE for (y,z) near 0 is the ring around (0,0) with the centre forbidden and one corner removed:
(0,-1),(1,-1),(1,0),(1,1),(0,1),(-1,1),(-1,0). In addition (y,0) is allowed for |y|>=2 and (0,z) for |z|>=2. Nothing else. So a big y forces z=0, a big z forces y=0, and (0,0) is never allowed.
R_xy allows (x,0) for all x (the highway), (2p,1) and (2p,-1) at spine points only (the doors), and a planar maze of arcs for y>=2 and another for y<=-2. R_xz is the same with two further planar mazes.
At a spine point x is frozen and the gate lets the player switch between the four half-planes ("pages"). So P is a book with four pages whose spine is the x axis, made of planar arcs.
Any graph whose edges can be drawn as arcs in four pages works directly. Every finite graph can be drawn in a book with three pages if edges may cross the spine (a classical theorem), and with four pages
there is an elementary routing by merging mirrored shuffles in about log2 layers. Hence: **three bars, two flat mazes and one fixed gate realize every finite graph.** With two bars P is planar, so only planar graphs can occur.
Seed code: shared/three_mazes_seed.py. In it an arc must run at height at least 3 so that it does not touch the door of a point below it.

## An OR of three without extra parts (CHECKED)

Bars x in {0,1}, y and z in {0,1,2}. Off means below the top position. Rules: x=0 forces y>=1 and z>=1, and (y,z)=(1,1) is forbidden.
Then "at least one of the three is on" holds in every legal pose, every pair of bars can be off together, conditions (1) to (3) hold, and all contacts are between pairs. Seed code: shared/or_three_seed.py.
With plain two-position inputs and a hidden pair (s,t) going around a post the same rule is x=0 => s,t>=1; y=0 => s<=1; z=0 => t<=1; (s,t)!=(1,1).
