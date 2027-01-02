# Published results the project builds on

Search the web before proving something, then record here what was found. `says` is in our own words, `gives` tells what it settles or leaves for this project. [INDEX.md](../INDEX.md) explains the step codes. Longer reading lists are in [papers.md](../research/papers.md) and in the notes whose names end in `_prior.md`.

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
- cite: Abrahamsen and others, https://arxiv.org/abs/2412.21017
- says: Compiles reachability problems into motion of simple translating solids.
- gives: The closest published physical precedent for the compact compiler, for reachability alone.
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
