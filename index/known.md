# Published results the project builds on

Search the web before proving something, then record here what was found. `says` is in our own words, `gives` tells what it settles or leaves for this project, and `use` how it can serve a proof or a generator. `read` tells how much of the source was read. An entry marked abstract or secondary needs the full text before anything rests on it. [INDEX.md](../INDEX.md) explains the step codes. Longer reading lists are in [papers.md](../research/papers.md) and in the notes whose names end in `_prior.md`.

## Encoding rules in small pieces

### solution_graphs
- cite: Gopalan, Kolaitis, Maneva, Papadimitriou, The connectivity of Boolean satisfiability, https://arxiv.org/abs/cs/0609072
- says: Every relation is expressed by clauses of three literals so that connected solutions stay connected, and reachability and connectivity are PSPACE-complete in general. Schwerdtfeger (https://arxiv.org/abs/1312.4524) corrects one composition lemma.
- gives: The notion of keeping connectivity. It starts from a list of positions, so a circuit at polynomial size and the filled squares are not covered.
- for: M
- where: research/universal/compact_machine_prior.md

### solution_topology
- cite: Schnider and Weber, A topological version of Schaefer's dichotomy theorem, https://arxiv.org/abs/2307.03446
- says: Solution spaces of 3-SAT formulas take every homotopy type of a finite complex. NP-completeness alone is not enough: 1-IN-3-SAT is NP-complete and its solution spaces have contractible components.
- gives: Universality of shapes. It gives no bound on the size of the formula and does not start from a circuit. Close relatives are https://arxiv.org/abs/2409.12627 and https://arxiv.org/abs/2408.08199.
- for: M
- where: research/universal/compact_machine_prior.md

### quillen_fibre
- cite: Quillen, Homotopy properties of the poset of nontrivial p-subgroups, https://doi.org/10.1016/0001-8708(78)90058-0
- says: An order map whose fibers over lower sets are contractible is a homotopy equivalence.
- gives: The standard last step of the compiler proofs.
- for: M A

### motion_gadgets
- cite: Chung, Demaine and others, Gadgets and gizmos: a formal model of simulation in the gadget framework for motion planning, https://arxiv.org/abs/2612.10147
- says: A general theory of which finite gadgets simulate which others in motion planning.
- gives: The closest published result to UniversalPuzzle.lean. A gizmo is a set of traversal sequences, so lengths and the topology of the solution space are not addressed. Compare definitions before claiming novelty for a gadget simulation.
- for: M limit
- where: research/universal/compact_machine_prior.md

### sliding_hardness
- cite: Hearn and Demaine, nondeterministic constraint logic, https://arxiv.org/abs/cs/0205005
- says: Sliding blocks and similar puzzles are PSPACE-complete through small planar gadgets.
- gives: Reachability in physical puzzles. Topology, exact prices and hidden information are not addressed.
- for: M limit
- where: research/universal/compact_machine_prior.md

### sliding_squares
- cite: Abrahamsen, Buchin, Buchin, Kleist, Löffler, Schlipf, Schulz, Stade, Reconfiguration of unit squares and disks, SoCG 2025, https://arxiv.org/abs/2412.21017
- says: Moving equal 8 by 8 squares in a simple grid polygon is PSPACE-complete (Theorem 2). The proof of Lemma 13 replaces any simultaneous continuous motion of the squares by unit steps of single squares.
- read: proof of Lemma 13, otherwise the statements
- gives: Covers `grid_motion` for equal squares in the plane. Other shapes, mixed sizes, three axes and the converse are left. The closest physical precedent for the compact compiler, for reachability alone.
- use: Order the movers by coordinate to move one part at a time. `proofs/GridMotion.lean` does this for rectangular blocks of mixed sizes.
- for: M T
- where: research/universal/compact_machine_prior.md

## Shapes made by mechanisms

### linkage_universality
- cite: Kapovich and Millson, Universality theorems for configuration spaces of planar linkages, https://arxiv.org/abs/math/9803150
- says: Every compact real algebraic set is, up to finitely many copies, the space of a planar linkage.
- gives: Universal topology for hinged linkages. Loose rigid bodies, one connected component and exact commands still need their own proof. See also https://arxiv.org/abs/math/9807023 and https://doi.org/10.1007/PL00009462.
- for: A M
- where: research/universal/unified_prior.md

### scene_groups
- cite: Sellen, On the topological structure of configuration spaces, LNCS 737 (1993), https://doi.org/10.1007/3-540-57322-4_3, and Annals of Mathematics and Artificial Intelligence 19 (1997), https://doi.org/10.1023/A:1018963923924
- says: For every finitely presented group there is a plane scene of rigid objects that move independently whose configuration space has that fundamental group. Only the abstracts were read.
- gives: The closest earlier theorem to one_body. It concerns the group only and does not say how many objects move.
- for: M A
- where: research/universal/one_body_review.md

### concurrent_programs
- cite: Ziemiański, execution spaces of concurrent programs with locks, https://arxiv.org/abs/1502.04498
- says: Every finite simplicial complex is up to homotopy a component of the execution space of such a program, with a number of processes that grows with the complex.
- gives: Sources of every shape with one travel meter per process. No published lower bound was found, and no_fixed_meters supplies one.
- for: C
- where: research/universal/unified_prior.md

### trace_models
- cite: Raussen, Simplicial models of trace spaces, https://msp.org/agt/2010/10-3/agt-v10-n3-p15-p.pdf
- says: Gives finite models of trace spaces with a dimension bound from the number of processes and locks.
- gives: An upper bound on the dimension with few meters, to compare with the lower bounds.
- for: C
- where: research/universal/unified_prior.md

### bounded_loops
- cite: Goresky and Hingston, Loop products and closed geodesics, https://arxiv.org/abs/0707.3486
- says: Loops of bounded length on a closed manifold have finite models that grow with the bound.
- gives: Why every length budget gives a finite shape.
- for: C E
- where: research/universal/unified_prior.md

### hyperbolic_products
- cite: Kotschick and Löh, Fundamental classes not representable by products, https://arxiv.org/abs/0806.4540
- says: Closed hyperbolic manifolds are not dominated by nontrivial products.
- gives: The obstruction behind no_fixed_meters. Related tools are in https://arxiv.org/abs/2012.00612.
- for: C limit
- where: research/universal/unified_prior.md; research/universal/travel_meters.md

## Distances from readings

### tree_readings
- cite: Züst, https://arxiv.org/abs/1408.5619, and Esmayli and Hajłasz, https://arxiv.org/abs/2106.15763
- says: One real reading on a simply connected space factors through a tree.
- gives: Most of one_reading_fails.
- for: A-
- where: research/universal/unified_prior.md

### block_graphs
- cite: Howorka, On metric properties of certain clique graphs, Journal of Combinatorial Theory B 27 (1979) 67-74
- says: A graph obeys the four-point condition exactly when every block is complete.
- gives: Names the graphs that one reading can measure exactly.
- limits: Taken from a secondary source.
- for: A-
- where: research/universal/unified_prior.md

### folded_maps
- cite: Petrunin and Yashinski, Piecewise isometric mappings, https://arxiv.org/abs/1405.6606
- says: Polyhedral surfaces fold onto the plane while keeping the length of every path.
- gives: The two-reading construction in dimension two. For higher dimensions the project uses graph distances between vertices only.
- for: A-
- where: research/universal/unified_prior.md

### weighted_distances
- cite: Weightable quasi-metrics, https://arxiv.org/abs/1801.05636
- says: Describes directed distances that are a symmetric part plus a potential difference.
- gives: The form of the prices in directed_price.
- for: A- cost
- where: research/universal/unified_prior.md

## Departure and open maps

### open_maps
- cite: Walsh, Light open and open mappings on manifolds II, Transactions of the AMS 217 (1976)
- says: A map from a compact manifold of dimension at least three to a polyhedron deforms to an open map exactly when its image on loops has finite index.
- gives: The source of the finite-group condition for departure. It does not give a motion that departs on time from every hidden pose.
- for: D
- where: research/universal/unified_prior.md

### light_open_maps
- cite: Floyd, Some characterizations of interior maps, Annals of Mathematics 51 (1950)
- says: For maps with totally disconnected fibers, openness is the same as lifting every path from every point.
- gives: The motion version of openness in the light case only.
- for: D
- where: research/universal/unified_prior.md

### quotient_links
- cite: Kapovitch and Lytchak, https://arxiv.org/abs/2007.01325, and Pedersen, https://arxiv.org/abs/2401.14941
- says: The first describes the structure of distance-respecting quotients. The second identifies images of a complex plane germ by a finite link group.
- gives: Special cases to compare with the link condition for departure.
- for: D
- where: research/universal/unified_prior.md

### manifold_undecidable
- cite: Markov, and Adian and Rabin, unsolvable properties of finitely presented groups
- says: Finiteness and triviality of a finitely presented group are undecidable, and every such group is the fundamental group of a closed manifold in each dimension from four on.
- gives: The undecidability half of departure_undecidable.
- for: D limit
- where: research/universal/departure_criterion.md; research/universal/departure_limits.md

### word_problem
- cite: Novikov (1955) and Boone (1959), finitely presented groups with unsolvable word problem
- says: One fixed finite presentation has no algorithm that decides whether a word is trivial.
- gives: uncomputable_price and the undecidable loop question in one_body.
- for: A limit
- where: research/universal/one_machine.md

## Hidden information

### knowledge_sets
- cite: Chatterjee, Doyen, Henzinger, Raskin, https://arxiv.org/abs/0706.2619
- says: Games with partial observation reduce to games on sets of possible states and are EXPTIME-complete.
- gives: The greatest family in hidden_games. Fiber collapse and the reversible commuting case are not in it.
- for: B limit
- where: research/universal/unified_prior.md

### belief_planning
- cite: Bonet, https://arxiv.org/abs/1205.2659
- says: With deterministic actions the number of possible states never grows, and planning with permutation actions has lower complexity.
- gives: Bounds for reversible hidden puzzles.
- for: B
- where: research/universal/unified_prior.md

### careful_words
- cite: Martyugin, careful synchronization, https://doi.org/10.1007/s00224-013-9516-6
- says: Finding a word that is legal from every state and brings all states together is PSPACE-complete.
- gives: Hardness of blind resets with merging commands.
- for: B
- where: research/universal/unified_prior.md

### robust_control
- cite: Reissig, Weber, Rungger, https://arxiv.org/abs/1503.03715
- says: Gives the exact relation under which a controller for a finite model works on the real system with disturbances.
- gives: A standard form for carrying hidden-information strategies to a physical device. Exact prices are not part of it.
- for: B O
- where: research/universal/unified_prior.md

### hidden_teams
- cite: Demaine, Hendrickson, Lynch, https://arxiv.org/abs/1812.03592
- says: Team games with hidden information built from small gadgets can be undecidable.
- gives: Limits for puzzles with several players.
- for: B limit
- where: research/universal/unified_prior.md

## Taking parts apart, and how they fit

### toleranced_assembly
- cite: Latombe, Wilson, Cazals, Assembly sequencing with toleranced parts, Computer-Aided Design 29 (1997)
- says: For planar polygons whose edges keep their angles and only shift, it is decided in polynomial time whether one order of straight removals works for every part within tolerance. With three or more parts the largest parts need not be the worst case.
- read: proof, in the 1995 report version
- gives: Limits `compact_solid`, whose constant clearance is that of the ideal model. Testing only the largest and smallest parts is not a proof of fit.
- use: For each pair of parts intersect the free directions over the whole tolerance range, then test the blocking graph. This certifies fit for kits whose parts only slide.
- for: T
- where: research/universal/guided_robustness.md

### two_handed_assembly
- cite: Wilson, Kavraki, Latombe, Lozano-Pérez, Two-handed assembly sequencing, International Journal of Robotics Research 14 (1995), https://people.csail.mit.edu/tlp/publications/two-handed-sequencing.pdf
- says: Deciding whether some group of parts can be removed from a planar polygon assembly is NP-complete (Theorem 1). It is polynomial for a single translation and for infinitesimal motions.
- read: proof, in outline for the variants
- gives: No general argument shows that a compiled mechanism can be put together.
- use: Give compiled boxes an explicit order of assembly. Use the single-translation test as a check of each kit.
- for: M limit
- where: research/background/complexity.md

### connected_partition
- cite: Agarwal, Aronov, Geft, Halperin, On two-handed planar assembly partitioning with connectivity constraints, https://arxiv.org/abs/2009.12369
- says: Splitting an assembly by one translation with both halves connected is NP-complete even for unit grid squares (Theorems 8 and 14). For a moving group of at most k parts it takes O(2^k n^2) after preprocessing (Theorem 15).
- read: theorem
- gives: Hardness remains on the unit grid once each half must hold together.
- use: Search groups of few parts when checking that a player can take a kit apart by hand.
- for: limit
- where: research/background/complexity.md

### two_hands_fail
- cite: Snoeyink, Stolfi, Objects that cannot be taken apart with two hands, Discrete and Computational Geometry 12 (1994), https://doi.org/10.1007/BF02574386
- says: Six tetrahedra that two hands cannot separate by translation (Theorem 4), and thirty convex sticks that two hands cannot separate by any rigid motion (Theorem 13).
- read: theorem
- gives: Convex parts can still lock. How many hands always suffice is open.
- use: Test cases for an interlocking checker. A disassembly search must try more than two groups at once.
- for: example limit
- where: research/puzzles/false_twin.md

### small_polyomino_interlock
- cite: Dhawan, Abel, Complexity of interlocking polyominoes, https://arxiv.org/abs/1112.4087
- says: Polyominoes of at most five squares never interlock, hexominoes can, and deciding it is PSPACE-hard with pieces of at most six squares (Theorems 1 to 3).
- read: theorem
- gives: Loose pieces can be very small and still hard. Only separability is addressed.
- use: A lower limit on piece size when searching for flat interlocking kits.
- for: limit bound
- where: research/background/complexity.md

### ziggu_moves
- cite: Goertz, Williams, The quaternary Gray code and Ziggu puzzles, https://arxiv.org/abs/2411.19291
- says: The n-digit puzzle has a shortest solution of 6*2^n-3n-5 states and a longest of (3^(n+1)-1)/2 (Theorem 4).
- read: theorem
- gives: Exact exponential counts for a family that exists as burrs. The physical shape is not part of the proof.
- use: Known answers for testing a solver, and a baseline before calling a puzzle deep.
- for: bound example
- where: research/background/precedents.md

### interlocking_tests
- cite: Wang, Song, Pauly, DESIA, ACM Transactions on Graphics 37 (2018), https://github.com/KIKI007/DESIA, and Song, Fu, Cohen-Or, Recursive interlocking puzzles, ACM Transactions on Graphics 31 (2012), https://dl.acm.org/doi/10.1145/2366145.2366147
- says: For sliding parts with axis-aligned contacts an assembly with one key interlocks if each axis has a strongly connected blocking graph, or one that splits only into that key and the rest. The earlier paper carves voxel puzzles that still interlock after each removal.
- read: abstract, and the test as restated in later papers by the same authors
- gives: A polynomial test for interlocking. Nothing about gaps or turning, and no control of how many moves a puzzle takes.
- use: Three graph checks in a kit generator in place of trying every group of parts. Keep a local condition while carving, as the second paper does.
- for: example T
- where: research/background/search_design.md

### learned_interlocking
- cite: Ma, Kim, Zhang, Chen, Wang, Song, RL-Lock, https://arxiv.org/abs/2608.01744
- says: A learned search cuts a voxel shape into interlocking pieces while an exact checker confirms each step. It reports 25 pieces in a 6 by 6 by 6 cube and promises no solution in general.
- read: body, which has no theorem
- gives: A recent benchmark for interlocking voxel designs.
- use: Compare piece counts, and copy the split between a free search and an exact checker.
- for: example
- where: research/background/search_design.md

### tight_assembly_planner
- cite: Livnat, Bilevich, Kleinbort, Halperin, Manifold-guided motion planning for tight rigid-body assemblies, https://arxiv.org/abs/2607.17898
- says: A sampling planner that stays near poses where parts touch. It finds a solution with probability one in the limit under a clearance assumption, and solves the Elk disentanglement puzzle.
- read: abstract
- gives: Finds escapes that need turning. A failed search proves nothing.
- use: Attack kits that are proved only for sliding and look for a cheat by turning.
- for: T
- where: research/puzzles/cage_tolerance.md

### interlocking_foundations
- cite: Goertzen, Mathematical foundations of interlocking assemblies, https://arxiv.org/abs/2405.17644
- says: If the linearized contact inequalities allow only the zero motion for every finite set of free blocks, no continuous motion exists with the frame fixed (Proposition 3.10).
- read: secondary, a summary of the statement
- gives: Parts in exact contact only. A printed gap needs its own argument.
- use: A linear-programming certificate for designs without gaps, paired with a separate check of the gap.
- for: T
- where: research/puzzles/cage_tolerance.md

### printed_fits
- cite: Print-in-place joints, Technologies 13 (2025) 436, https://www.mdpi.com/2227-7080/13/10/436; Pareek and others, Solid Freeform Fabrication Symposium (2014), https://utw10945.utweb.utexas.edu/sites/default/files/2014-059-Pareek.pdf; Grgić and others, Processes 11 (2023) 2810, https://www.mdpi.com/2227-9717/11/10/2810
- says: Filament prints. Joints of 10 mm printed in place fused below 0.05 mm and turned best at 0.15 to 0.25 mm. Separate 20 mm shafts could not be assembled below 0.25 mm on the diameter. A calibrated printer held 35 mm holes and shafts to a mean difference of 0.054 mm.
- read: body for the second, a summary for the other two. The last number is a subtraction of two reported means.
- gives: Sliding gaps of 0.3 to 0.4 mm per side are safe but loose. Each study used one printer. No measured study of flat sliding fits was found.
- use: State every fit as per side or on the diameter. Offer a tighter calibrated setting. A coupon with flat slides at 0.2, 0.3 and 0.4 mm would answer what the papers do not.
- for: T
- where: research/puzzles/comb_fit.md

### nonassembly_review
- cite: Review of mechanisms printed without assembly, Additive Manufacturing (2018), https://doi.org/10.1016/j.addma.2018.02.004
- says: Smallest working gaps by process: resin 0.3 mm flat and 0.5 mm round, sintered nylon 0.3 mm, material jetting 0.1 to 0.2 mm, hobby filament printers about 0.3 mm.
- read: body
- gives: The only resin figures found in a journal, from older machines.
- use: Drum-shaped pins where play must be small, tight in the middle and open at the ends.
- for: T
- where: research/puzzles/comb_fit.md
