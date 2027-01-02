# Computing every motion of a set of parts: what already exists

Give a program the shapes of some rigid parts. It should return every position that matters, how the positions connect, and a proof in both directions: a motion exists, or none does. This note lists the earlier results for that task, says what each leaves open for real puzzles with many printed parts, and compares them with the method used in this library piece by piece. The method itself is described in [parts to map](../universal/parts_to_map.md).

Each source is marked with what was read. *Body* means the text of the paper, in many cases text extracted from a PDF, where formulas can be damaged. *Abstract* means no more than that. "No earlier result found" means that the searches behind this note found none. It does not claim that none exists.

## The short answer

- **The search for sliding parts is known since 1998.** Schweikard and Schwarzer choose one convex region for every pair of parts, test the choice with a linear program, and change one pair at a time. They prove that the search finds a way out or proves that there is none.
- **Proofs of "impossible" with turning exist for one moving body.** Varava and others shrink the body a little and check finitely many orientations. We found no program that proves "impossible" for several loose parts that all slide and turn.
- **Puzzle programs work on grids.** BurrTools and its relatives count whole steps of a grid. They cover neither coordinated motion at different speeds, nor turning, nor printed gaps.
- **No earlier result found** for a program that combines many loose parts, real gaps, turning with proved error bounds and a certificate that a small separate checker accepts.

## The method piece by piece

| Piece of the method | Verdict | Closest source |
|---|---|---|
| Parts that slide: one convex cell for every pair, a linear program for each choice | known | Schweikard and Schwarzer 1998 |
| Changing one pair at a time finds the whole reachable space, and an empty list proves "impossible" | known | Same paper, Lemmas 1 to 3 |
| Merging redundant cells during the search | known | Schwarzer and Schweikard 2001 (abstract) |
| Plain rectangles of any sizes: all placements with the same order of every pair are joined | known | Kanj and Parsa 2024, Proposition 3 |
| Shortest-path closure of difference constraints | known | Standard for timed automata, Bengtsson and Yi |
| The same closure as the exact engine for the motion of parts made of boxes | close: Kanj and Parsa use the orders but solve general linear programs | No program found |
| The map changes at finitely many gaps, listed explicitly | known for equal squares in a rectangle (Plachta 2021). Close: two-finger caging (Vahedi and van der Stappen 2006), discs (Baryshnikov, Bubenik, Kahle) | |
| Least gap at which the start reaches the goal, as an exact fraction, for many parts of any box or polyhedral shape | close: bisection for one body (Milenkovic, Sacks, Trac 2012) | No exact version for many parts found |
| Inner and outer map, one proving "possible" and one "impossible" | known for one body or few dimensions | Zhang, Kim, Manocha; Varava and others for the outer half; Arluck for the inner half |
| Linear tilt with a second-order error bound that makes the inner and outer maps exact statements | close: Basch and others, Varava and others and Arluck bound the error over slices of orientation. PuzzleFlex uses the linear step without a bound | No earlier result found for several loose parts |
| Trust region: the outer map itself shows that no part can tilt beyond the limit | close: a cage is the same idea for one body | No earlier result found as a step of a planner |
| Canonical list of stops that keeps dead ends and choices | close: coarsest stratification (Nanda), contact state graphs (Xiao and Ji), disassembly graphs (Chen and others) | No earlier result found for puzzles with gaps |
| Certificate checked by an independent small program or by Lean | close: separating surfaces of Li and Dantam, checked in floating point | No earlier result found for many parts |

## Parts that only slide

**[Schweikard and Schwarzer, Detecting geometric infeasibility, Artificial Intelligence 105 (1998) 139-159](https://www.sciencedirect.com/science/article/pii/S0004370298000769)** (body). Polyhedral parts move at the same time, each in its own direction. For every pair of parts the outside of its obstacle is cut into convex regions, and a graph records which regions share a door. A *D-node* picks one region for every pair. It is kept if its linear inequalities have a solution. The search starts at the D-node of the start and replaces one pair's region by a neighbor.

- Lemma 1: a straight segment inside a D-node, or to a door, is free.
- Lemma 2: neighboring D-nodes differ in one pair.
- Lemma 3: every free path is followed by a chain of D-nodes. So if the list runs empty, the parts cannot be separated.
- At most about (k²m)^D D-nodes are expanded, for k parts, m regions per pair and D coordinates. An example with 17 nested parts needed one D-node, another needed 18,600 for its proof. These tests were flat.

It leaves open: turning, gaps as a parameter, paths with the fewest moves (named open there), a stored certificate, and a map with dead ends instead of a yes or no. The [follow-up of 2001](https://research.uni-luebeck.de/en/publications/c-space-cell-defragmentation-for-general-translational-assembly-p/) (abstract) joins redundant cells during the search and reports spatial examples. [Schwarzer's thesis](https://d-nb.info/962069280/34) (chapters 1 and 2) also proves that it is NP-complete to decide whether polygons come apart when each moves once in its own straight direction. No public code was found.

**[Kanj and Parsa, On the parameterized complexity of motion planning for rectangular robots, 2024](https://arxiv.org/abs/2402.17846)** (body of the relevant section). Axis-parallel rectangles of any sizes in a box. Every pair has 25 relative orders. Two placements with the same orders are joined by at most 2k single straight moves (Proposition 3). So a solvable case has a plan of at most 2k·5^(k(k-1)) moves (Proposition 4). They use this to bound the running time, not to draw a map. Parts made of several boxes, solids and gaps are not treated.

**One step at a time.** [Wilson and Schweikard](https://apps.dtic.mil/sti/pdfs/ADA254623.pdf) (body) find all single straight removals of a group from k polyhedra with n corners in O(k²n⁴) steps. [Halperin, Latombe and Wilson](https://doi.org/10.1007/s004539910025) (abstract) treat one shift, short sequences and tiny turns. [Guibas, Halperin, Hirukawa, Latombe and Wilson](https://cris.tau.ac.il/en/publications/polyhedral-assembly-partitioning-using-maximally-covered-cells-in/) (abstract) need only one test direction in each maximally covered cell. These tests are fast and exact. They find the first removal, not the wandering moves before it, and only for two hands. [Schwarzer and others](https://cris.huji.ac.il/en/publications/efficient-linear-unboundedness-testing-algorithm-and-applications/) (abstract) test many hands at once in polynomial time if no two flat parts are separated at the start.

**One sliding polyhedron.** [Lozano-Pérez](https://lis.csail.mit.edu/pubs/tlp/spatial-planning.pdf) turned the part into a point by growing the obstacles. [Varadhan and others](https://www.academia.edu/56030485/A_Simple_Algorithm_for_Complete_Motion_Planning_of_Translating_Polyhedral_Robots) (body) build a graph with the same components as the free space from star-shaped cells. It may not stop when contact is exact. For a box among polyhedra the free space has at most O(n²) corners, edges and faces ([2025](https://arxiv.org/abs/2510.22386), body).

**Packing.** Models for cutting and nesting also choose one convex region of the no-fit polygon for every pair, as in [Lastra-Díaz and Ortuño](https://arxiv.org/abs/2206.00032) (abstract). They ask whether parts fit, not whether they can get there.

## Proofs that no motion exists

| Source | What is proved | Limits for puzzles |
|---|---|---|
| [Basch, Guibas, Hsu, Nguyen 2001](https://geometry.stanford.edu/lgl_2024/papers/bghn-dpmp-2001/bghn-dpmp-2001.pdf) (body) | A solid cannot pass a hole in a wall: the cut that halves its volume never fits the hole. Shrinking the cut by ε settles all directions within ε over its diameter | One body, one hole. The proved bound for a snake shape was 1.25 while the true value is at most 1.03 |
| [Zhang, Kim, Manocha](https://gamma.cs.unc.edu/NOPATH/nopath.pdf) (body) | Cells are labelled free, blocked or mixed from one distance at the center. Separation by blocked cells proves "no path" | Three coordinates. May not stop at exact contact |
| [McCarthy, Bretl, Hutchinson 2012](https://ideals.illinois.edu/items/46510) (abstract) | Blocked samples with their penetration depth fill a separating solid | Three coordinates |
| [Varava, Carvalho, Kragic, Pokorny 2020](https://arxiv.org/abs/2002.02715) (body) | If the body shrunk by ε cannot move from a to b by shifts in finitely many orientations that cover all others, the body cannot (Proposition 2) | One body made of balls. Never proves that a path exists. 576 to 36,864 orientations and up to hours |
| [Li and Dantam](https://arxiv.org/abs/2406.04795) (body) | A learned surface inside the blocked space separates start and goal | Up to six joints. The cited version checks sampled points of the surface and replaces shapes by balls |
| [Thomas, Mastrogiovanni, Baglietto 2025](https://arxiv.org/abs/2501.11434) and [Rath, Jindal, Thomas 2026](https://arxiv.org/abs/2609.32806) (body) | Separation in a grid of samples or along a traced surface. The second names the obstacles to blame | Right only if the grid is fine enough |
| [Soft subdivision, rod and ring](https://arxiv.org/abs/1903.09416) and [flat triangle in space](https://arxiv.org/abs/2407.05135) (body) | Stops always. "No path" means that no path with clearance above a fixed multiple of ε exists | One body. The reported runs use ordinary floating point. No program for the triangle yet |

A turn by angle t moves a point at distance r from the axis by at most 2r·sin(t/2). All of these methods use this bound or a weaker one.

**Exact planar turning for one body.** [Milenkovic, Sacks and Trac](https://cs.miami.edu/home/vjm/robust/cspace.pdf) (body) build the whole free space of one flat part that slides and turns, for inputs changed by at most 10⁻⁸. They find the widest path by bisection. [Sacks, Butt and Milenkovic](https://www.cs.purdue.edu/cgvlab/www/resources/papers/Sacks-CAD-2017-Robust_free_space_construction_polyhedron_planar_motion.pdf) (body) do it for a solid that moves parallel to a plane. [Arluck](https://www.cs.purdue.edu/cgvlab/www/resources/papers/Arluck-CCCG-2018-Approximate_free_space_construction_maximum_clearance_path_planning.pdf) (body) adds height with an inner map only: a path found is real, a path not found proves nothing.

**Interval methods.** [Delanoue, Jaulin and Cottenceau](https://webperso.ensta.fr/jaulin/paper_proving_path_connected.pdf) (body) cover a set by boxes in which it is star-shaped and so count its components with proof. Their examples have two coordinates, and no condition for stopping is known. Jaulin's *Path planning using intervals and graphs* uses inner and outer boxes for paths. It could not be opened.

## Convex regions and contact

- **Certified regions.** [C-IRIS](https://arxiv.org/abs/2302.12219) (body) proves that a convex region of joint values is free of collisions. Each pair of bodies gets a separating plane that may turn with the position. Regions grow around seeds and need not cover everything, so "no path" is not claimed. Graphs of convex sets find good paths through given regions.
- **All rotations by convex pieces.** [Dai, Izatt and Tedrake](https://groups.csail.mit.edu/robotics-center/public_papers/Dai17.pdf) (body) replace rotation matrices by a larger set that is convex on each piece. If the larger problem has no solution, neither has the real one. With six intervals per entry, axes stay within about 7 degrees of a right angle. This is an outer map for large turns and a candidate for the charts in our method.
- **Contact modes.** [Huang, Cheng and Mason](https://www.ri.cmu.edu/publications/efficient-contact-mode-enumeration-in-3d) list the ways in which contacts can hold, slide or open. The paper was not opened for this note. Such a list describes one position and not the connections between positions.
- **Loose joints.** [PuzzleFlex](https://arxiv.org/abs/1906.08708) (body) finds how far flat structures with gaps can move, by linear programs with a linearized turn, for thousands of bodies. The step is checked afterwards, the error has no proved bound, and "cannot move" is not proved.
- **Tolerances.** [Ostrovsky-Berman and Joskowicz](https://journals.sagepub.com/doi/full/10.1177/0278364906060133) (abstract) plan for the worst case of flat parts with errors. [Davis](https://cs.nyu.edu/~ed1/papers/path.pdf) shows that a small enough tolerance is harmless. See `kinematic_tolerance` and `toleranced_assembly` in the [index](../../index/known.md).

## Puzzle programs

| Program | Motion | Proof of "impossible" | Runs here? |
|---|---|---|---|
| [BurrTools](https://burrtools.sourceforge.net/), based on Bill Cutler's method ([documentation](https://burrtools.sourceforge.net/lib-doc/classmovementAnalysator__c.html)) | Groups slide along the axes of a grid. Its [change log](https://burrtools.sourceforge.net/repos/stable-0.4/NEWS) says it never moves two pieces by different amounts at once | On the grid | Not on PyPI and not in Ubuntu 24.04. Source on SourceForge |
| [GENDA and BURR6](https://billcutlerpuzzles.com/stock/program_history.html), Cutler | Cubic grid | On the grid | No public code found |
| [High-level puzzles, Chen and others 2022](https://github.com/Linsanity81/High-LevelPuzzle) | Groups slide on a voxel grid | On the grid for the first removal. Full disassembly is heuristic | Downloaded with 52 puzzles, not built |
| [DESIA](https://github.com/KIKI007/DESIA) | First moves only, by blocking graphs | Of interlocking for axis-aligned contacts | Not tried |
| [Puzzle tunnels, Zhang, Belfer, Kry, Vouga 2020](https://relatedrepos.com/gh/xinyazhang/PuzzleTunnelDiscovery) | Two parts, slide and turn | No | Code on GitHub, last changed in 2020, not tried. Hours to days of computing |
| [Assemble Them All](https://github.com/yunshengtian/assemble-them-all), ASAP | Simulated pushes, slide and turn | No | Code on GitHub, not tried |
| [State-based disassembly 2025](https://arxiv.org/abs/2501.05156) | The same, one part at a time | No | No code found |
| [Tight assemblies, Livnat and others 2026](https://arxiv.org/abs/2607.17898) | Sampling close to contact, slide and turn | No | Python, linked from the project page. The Elk puzzle took 156 minutes on 16 cores |

**What the grid misses.** Reviewers note that puzzles with diagonal or coordinated moves, such as Crenel by Gregory Benedetti, [cannot be solved by BurrTools](https://puzzlemad.co.uk/2016/02/diagonal-moves-are-great.html). For parts made of whole cubes the grid is enough, by [GridMotion.lean](../../proofs/GridMotion.lean). So these puzzles must have slanted faces, sizes off the grid, or turns. Coffin states the same rule for coordinated motion: [its diagram of directions cannot be rectangular](https://puzzleworld.org/PuzzlingWorld/chap12.htm). [Bell](https://archive.bridgesmathart.org/2024/bridges2024-187.pdf) (body) gives the first mathematical treatment of such puzzles. It describes the directions by cones and names no program that solves them.

## Test puzzles with known answers

- **52 voxel puzzles with published levels**, from 3 to 27 moves and 3 to 8 parts, come with the [code of Chen and others](https://github.com/Linsanity81/High-LevelPuzzle). An independent search read 49 of the files and confirmed the level of each. The other three use a different layout. The repository shows a license badge but contains no license text, so the files are linked and not copied.
- **Three at once.** Three flat parts in a ring, each with a peg in the next. They come apart only when all three move at the same speed. Glue two of them together, or widen one peg, and nothing moves. It is an affine picture of the hexagon in Bell's paper, so all corners are whole numbers. The three cases were worked out by hand. The [generator](../../lab/parts_map/examples/three_at_once.py) writes them, and the sliding program of this library returns the same three answers.
- **Six-piece burrs.** Cutler's complete analysis gives the largest level. It is 12 for burrs with several solutions and 5 for pieces that can be cut with a saw ([summary](https://en.wikipedia.org/wiki/Burr_puzzle)).
- **Equal squares in a rectangle.** The shape of the space changes only at squares of side a/j or b/j for whole numbers j, where a and b are the sides of the rectangle (Plachta). This tests a list of critical gaps.
- **Turning.** [TIC puzzles](https://docs.google.com/spreadsheets/d/1JvvOs7HVr8Td94maFpIM5UmJ1YjXtrK2cobPjWWhTUc) are listed with their numbers of moves and turns, for example CatharTIC with 23 moves and 5 turns. They are designs of Andrew Crowell, so ask before shipping them. The capsule in [motion](motion.md) has an exact answer.

## Short descriptions of the space

- **Stratification.** [Nanda](https://arxiv.org/abs/1707.00354) (theorems) computes the coarsest stratification of a cell complex whose layers are unions of cells and look like manifolds to cohomology. It is unique. It is made for topology and not for hand moves.
- **Contact states.** [Xiao and Ji](https://webpages.charlotte.edu/xiao/pdf/IJRRXiaoJi.pdf) (known only from its title and a search listing) generate the touching states of two polyhedra and their neighbors automatically. With gaps, or with many parts, the list grows fast and says little to a player.
- **Disassembly graph.** Chen and others take every grid position as a node and every slide as an edge. This keeps dead ends and choices but depends on the grid.
- **Merge trees.** For two fingers around a polygon, [Vahedi and van der Stappen](https://parasollab.web.illinois.edu/events/wafr06/papers/p43.pdf) (body) list all O(n²) finger distances at which the graph of cells changes and sort them in O(n² log n) time. This is the gap ladder for a case with few coordinates.

## Critical gaps

- [Plachta, Configuration spaces of squares in a rectangle, 2021](https://msp.org/agt/2021/21-3/agt-v21-n3-p08-s.pdf) (abstract and theorems). For k equal squares of half side r the space is cut into convex polytopes, the critical sizes are finite in number and listed (Proposition 11, Corollary 15), and between two of them nothing changes up to homotopy (Theorem 16). At a critical size a chain of touching squares reaches from wall to wall. For boxes of any size the same chains are the cycles in the difference constraints. [Theorem 3 of our note](../universal/parts_to_map.md) gives the matching denominators.
- [Baryshnikov, Bubenik and Kahle](https://arxiv.org/abs/1108.3061) give the same picture for discs. See `tolerance_topology`.
- Best clearance for one body is found by bisection in the work of Milenkovic and Sacks. We found no exact list of critical gaps for several parts of different shapes.

## What stays open

1. Several loose parts that slide and turn, with proofs in both directions. The sources above handle many parts without turning or one part with turning.
2. Large turns of several parts. The convex pieces of Dai and others and the orientation balls of Varava and others are the two ready tools. Both grow as a power of the number of parts.
3. The number of cells. Schweikard and Schwarzer already needed 18,600 for a flat example. Real burrs have many pieces per pair, so merging cells decides what is practical.
4. Fewest hand moves. None of the exact methods for free sliding computes it.
