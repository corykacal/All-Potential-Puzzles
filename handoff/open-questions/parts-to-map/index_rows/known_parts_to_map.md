### sliding_cell_search
- cite: Schweikard and Schwarzer, Detecting geometric infeasibility, Artificial Intelligence 105 (1998) 139-159, https://www.sciencedirect.com/science/article/pii/S0004370298000769
- says: Many polyhedral parts slide at the same time. Choose one convex region outside the obstacle of every pair and test the choice by a linear program. Changing one pair at a time from the start follows every free path, so the search finds a way out or proves that there is none (Lemmas 1 to 3). It visits at most about (k^2 m)^D choices for k parts, m regions per pair and D coordinates (Lemma 4).
- read: body, from extracted text with some damaged formulas
- gives: The exact method for parts that only slide. Do not claim it. The follow-up at ICRA 2001, pages 1537-1542, merges redundant cells and was read as an abstract.
- limits: No turning, no gap as a parameter, no stored certificate and no fewest moves.
- use: Cite it for every search that flips the cell of one pair at a time.
- for: M T
- where: research/background/parts_to_map_prior.md

### rectangle_orders
- cite: Kanj and Parsa, On the parameterized complexity of motion planning for rectangular robots, SoCG 2024, https://arxiv.org/abs/2402.17846
- says: Axis-parallel rectangles of any sizes move in a box. Two placements in which every pair has the same order along both axes are joined by at most 2k straight moves of single rectangles (Proposition 3). A solvable case has a plan of at most 2k*5^(k(k-1)) moves (Proposition 4).
- read: theorems and the proof of Proposition 3
- gives: The cells of our box engine for single rectangles, and a bound on plan length that does not depend on sizes.
- limits: Plane only. Parts made of several boxes are not treated.
- for: M bound
- where: research/background/parts_to_map_prior.md

### shrunk_body_proof
- cite: Varava, Carvalho, Kragic, Pokorny, Free space of rigid objects, https://arxiv.org/abs/2002.02715
- says: Shrink the moving body by e. A turn by angle t moves its points by at most 2 sin(t/2) times its radius, so finitely many orientations cover all others. If the shrunk body cannot get from a to b by shifts within neighboring orientations, the real body cannot (Proposition 2).
- read: body
- gives: The outer map for large turns. It proves "impossible" only.
- limits: One moving body built from balls. It used up to 36,864 orientations.
- use: Charts for big turns of one loose part.
- for: T limit
- where: research/background/parts_to_map_prior.md

### halving_cut_proof
- cite: Basch, Guibas, Hsu, Nguyen, Disconnection proofs for motion planning, ICRA 2001, https://geometry.stanford.edu/lgl_2024/papers/bghn-dpmp-2001/bghn-dpmp-2001.pdf
- says: While a solid passes a hole in a wall, some flat cut that halves its volume lies in the hole. If no such cut fits in any direction, the solid cannot pass. Shrinking the cut by e settles all directions within e over its diameter (Lemma 4.1).
- read: body
- gives: A short proof that a key cannot pass a keyhole, with turning.
- limits: One solid and a flat wall. The proved size was 1.25 where the true one is at most 1.03.
- use: A quick lock test before a full search.
- for: T limit
- where: research/background/parts_to_map_prior.md

### blocked_cells_proof
- cite: Zhang, Kim, Manocha, A simple path non-existence algorithm using C-obstacle query, WAFR 2006, https://gamma.cs.unc.edu/NOPATH/nopath.pdf
- says: A cell of poses is free if the distance at its center exceeds the largest motion inside the cell, and blocked if the penetration depth does. Blocked cells that separate start from goal prove that no path exists.
- read: body
- gives: Inner and outer maps in one search for one body with three coordinates.
- limits: It may run forever when contact is exact.
- use: Keep a positive gap in every question with turning.
- for: T limit
- where: research/background/parts_to_map_prior.md

### soft_subdivision
- cite: Hsu, Chiang, Yap, Rods and rings: soft subdivision planner for R^3 x S^2, https://arxiv.org/abs/1903.09416, and a planner for a flat triangle in space, https://arxiv.org/abs/2407.05135
- says: A subdivision planner that always stops. It returns a path if one with clearance above K e exists, and "no path" only if none with clearance above that exists. For the triangle K is below 18.3 (Theorem 3.2).
- read: body
- gives: The right form of a promise for a planner with a resolution. Between the two clearances either answer is allowed.
- limits: One body. The runs use floating point. The triangle planner has not been run.
- for: T limit
- where: research/background/parts_to_map_prior.md

### planar_turning_exact
- cite: Milenkovic, Sacks, Trac, Robust complete path planning in the plane, WAFR 2012, https://cs.miami.edu/home/vjm/robust/cspace.pdf, and Sacks, Butt, Milenkovic, Computer-Aided Design 2017, https://www.cs.purdue.edu/cgvlab/www/resources/papers/Sacks-CAD-2017-Robust_free_space_construction_polyhedron_planar_motion.pdf
- says: The whole free space of one flat part that slides and turns is built for an input changed by at most 10^-8. Bisection on the size gives the widest path. The second paper does this for a solid that moves parallel to a plane.
- read: body
- gives: Test cases with known widest gaps, such as a pin wheel in a channel.
- limits: One moving part. The answer belongs to the slightly changed input.
- for: T example
- where: research/background/parts_to_map_prior.md

### critical_square_sizes
- cite: Plachta, Configuration spaces of squares in a rectangle, Algebraic and Geometric Topology 21 (2021) 1445-1478, https://msp.org/agt/2021/21-3/agt-v21-n3-p08-s.pdf
- says: For k equal squares in an a by b rectangle the space is made of convex polytopes. Its homotopy type changes only at finitely many sizes, where a chain of touching squares reaches from wall to wall. Every one of them is a side divided by a whole number (Proposition 11, Theorem 16, Corollary 15).
- read: theorems
- gives: The gap ladder for equal squares. Our note parts_to_map.md treats boxes of any sizes and polyhedra.
- use: A test of any list of critical gaps.
- for: T
- where: research/background/parts_to_map_prior.md

### caging_distances
- cite: Vahedi and van der Stappen, Caging polygons with two and three fingers, WAFR 2006, https://parasollab.web.illinois.edu/events/wafr06/papers/p43.pdf
- says: As the distance between two fingers grows, the graph of reachable cells around a polygon changes at O(n^2) distances. All placements that trap the polygon are reported in O(n^2 log n) time (Theorem 3.6).
- read: body
- gives: A full list of critical values with a graph for each interval, for one small family.
- for: T example
- where: research/background/parts_to_map_prior.md

### certified_free_regions
- cite: Dai, Amice, Werner, Zhang, Tedrake, Certified polyhedral decompositions of collision-free configuration space, https://arxiv.org/abs/2302.12219
- says: A convex region of joint values is proved free by one separating plane for every pair of bodies. The plane may depend on the position as a polynomial, and sums of squares prove the separation.
- read: body
- gives: Inner regions for parts that turn by large angles, with a certificate.
- limits: Nothing ensures that the regions cover the whole space, so "no path" is not proved.
- for: T
- where: research/background/parts_to_map_prior.md

### rotations_by_pieces
- cite: Dai, Izatt, Tedrake, Global inverse kinematics via mixed-integer convex optimization, 2017, https://groups.csail.mit.edu/robotics-center/public_papers/Dai17.pdf
- says: Cut the entries of a rotation matrix into intervals. On each piece a convex set contains all rotations. If the larger problem has no solution, the real one has none. With six intervals the axes are within about 7 degrees of a right angle (Table 1).
- read: body
- gives: An outer map for all turns with a known looseness.
- limits: It asks for one pose, not for a path. Pieces multiply with the number of turning parts.
- for: T limit
- where: research/background/parts_to_map_prior.md

### loose_chains
- cite: Lensgraf and others, PuzzleFlex: kinematic motion of chains with loose joints, https://arxiv.org/abs/1906.08708
- says: Linear programs with a linearized turn estimate how far flat structures of thousands of loosely joined blocks can bend.
- read: body
- gives: The nearest earlier program for many parts with gaps and turning.
- limits: No bound on the error of the linear step and no proof that something cannot move. Flat parts only.
- use: Compare with an error bound of |w|^2 |v| / 2 for a tilt w and a corner v.
- for: T
- where: research/background/parts_to_map_prior.md

### high_level_puzzles
- cite: Chen, Wang, Song, Bickel, Computational design of high-level interlocking puzzles, SIGGRAPH 2022, https://infoscience.epfl.ch/record/296639/files/high-level_interlocking_puzzles.pdf and https://github.com/Linsanity81/High-LevelPuzzle
- says: The level is the fewest slides that free the first group. A search in the graph of all grid positions measures it, and changes to the pieces raise it. The record is 27 moves for five pieces in a 6 by 6 by 6 cube.
- read: body, and the puzzle files
- gives: 52 puzzles with known answers. A separate search confirmed the level of the 49 files it could read.
- limits: Whole grid steps only. The repository has no license text, so link the files and do not copy them.
- use: Tests for any program that computes a map of sliding parts.
- for: example bound
- where: research/background/parts_to_map_prior.md

### coordinate_motion
- cite: Bell, An initial attempt at a mathematical treatment of translational coordinate-motion puzzles, Bridges 2024, 187-194, https://archive.bridgesmathart.org/2024/bridges2024-187.pdf
- says: Some puzzles open only when three or more parts move at once in different directions. The possible sets of directions form a cone in many cases, and its dimension counts the independent ways to open. The hexagon of three parts with rods and holes has one way.
- read: body
- gives: Words and examples for moves that BurrTools does not try. Parts made of whole cubes never need them, by `grid_motion`.
- use: Use slanted pegs in a ring to force several hands at once.
- for: example
- where: research/background/parts_to_map_prior.md

### one_shot_many_hands
- cite: Schwarzer, Geometric reasoning about translational motions, thesis, TU Munich, 2000, https://d-nb.info/962069280/34
- says: It is NP-complete to decide whether flat parts come apart when each moves once in its own straight direction, all at the same time (Theorem 1). The same holds for polyhedra. If no two parts are separated at the start, flat parts can be decided in polynomial time.
- read: chapters 1 and 2. The polynomial case was read as the abstract of the paper of 2000 by Schwarzer and others.
- gives: Even one coordinated move is hard to find in general.
- for: limit
- where: research/background/parts_to_map_prior.md
