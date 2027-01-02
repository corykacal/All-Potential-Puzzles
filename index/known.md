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
- cite: Abrahamsen, Buchin, Buchin, Kleist, Löffler, Schlipf, Schulz, Stade, Reconfiguration of unit squares and disks: PSPACE-hardness in simple settings, SoCG 2025, https://arxiv.org/abs/2412.21017
- says: Moving equal 8 by 8 squares in a simple grid polygon is PSPACE-complete (Theorem 2). The proof of Lemma 13 replaces any simultaneous continuous motion of the squares by unit steps of single squares.
- read: proof of Lemma 13, otherwise the statements
- gives: Covers `grid_motion` for equal squares in the plane. Other shapes, mixed sizes, any number of axes and the converse are proved in `proofs/GridMotion.lean`. The closest physical precedent for the compact compiler, for reachability alone.
- use: Order the movers by coordinate to move one part at a time. `proofs/GridMotion.lean` does this for rectangular blocks of mixed sizes.
- for: M T
- where: proofs/GridMotion.lean; research/universal/compact_machine_prior.md

### hard_squares
- cite: Alpert, Bauer, Kahle, MacPherson, Spendlove, Homology of configuration spaces of hard squares in a rectangle, 2023, https://arxiv.org/abs/2010.14480
- says: The space of all placements of n numbered unit squares in a rectangle deforms onto a cubical complex made of the whole placements and the slides between them (Theorem 3.5).
- read: theorem
- gives: Covers `grid_motion` for unit squares in a rectangle and keeps loops too. `proofs/GridMotion.lean` covers other shapes, mixed sizes and any number of axes, for reachability alone. Whether whole steps keep loops for those solids is not shown.
- for: M T
- where: proofs/GridMotion.lean; research/universal/compact_machine_prior.md

### hidden_variables
- cite: Dechter, On the expressiveness of networks with hidden variables, AAAI 1990, https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf
- says: Two-valued hidden variables never help pair constraints express a relation (Theorem 2). One hidden variable with as many values as the relation has tuples always does. "Exactly one of n" needs n values in a single hidden variable (Theorem 3). With k > 2 values, about |R|/(k-2) hidden variables suffice (Theorem 4).
- read: theorems and proofs
- gives: The static half of the two-position lemma behind `arrow_chain`. Straight tracks, connected hidden poses and every allowed move are left, and those set the count in `two_thirds_hidden`.
- use: A floor for any compiler with pair contacts. Every useful hidden part needs at least three positions.
- for: M bound limit
- where: handoff/universal-research/pair_gates/research/or_bars.md

### pair_expressiveness
- cite: Cohen, Jeavons, Živný, The expressive power of valued constraints: hierarchies and collapses, TCS 409 (2008) 137-153, https://repository.royalholloway.ac.uk/items/e6c5aeca-b5f7-6ecb-07a3-e11350f69a19/7/cjz08tcs_preprint.pdf
- says: Hidden variables let a set of constraints express exactly the relations that keep all its polymorphisms (Theorem 7). With two values, pair rules are weaker than triple rules (Theorem 22). With three or more values, pair rules express everything (Theorem 25).
- read: theorems
- gives: The jump in expressive power behind `three_position_hardness`. Motion and connected hidden poses are left.
- use: Test a stock of contact shapes. If every contact keeps some operation that the wanted rule breaks, no machine from that stock enforces the rule.
- for: M limit
- where: handoff/universal-research/pair_gates/research/three_positions.md

### door_gadgets
- cite: Bosboom, Demaine, Diomidova, Hendrickson, Layers, Lynch, Walking through doors is hard, even without staircases, 2020, https://arxiv.org/abs/2006.01256
- says: Any door that closes itself when used simulates every finite gadget (Theorem 2.4), also in the plane (2.7). Any door that is opened and closed on purpose does so in the plane (3.7). The smallest base has two states and three ports (Lemma 2.1).
- read: theorems
- gives: The strongest known result that one part suffices, for one walking token. It concerns where the token can go and leaves lengths, topology and rigid parts.
- use: Build one printable self-closing door for one captive slider. Every finite puzzle for one token then follows from copies and planar tracks.
- for: M bound
- where: research/universal/compact_machine_prior.md

### interacting_tunnels
- cite: Demaine, Hendrickson, Lynch, Toward a general theory of motion planning complexity, ITCS 2020, https://arxiv.org/abs/1812.03592
- says: For reversible deterministic gadgets made of tunnels, deciding reachability is easy when no tunnel affects another (Theorem 2). Otherwise the gadget simulates a locking 2-toggle and planar puzzles are PSPACE-complete (3, 9, 10).
- read: theorems
- gives: The exact line between trivial and hard parts of this kind.
- use: Drop every passage design in which using one passage never changes another.
- for: M limit
- where: research/background/reconfiguration.md

### two_state_toggles
- cite: Demaine, Grosof, Lynch, Rudoy, Computational complexity of motion planning of a robot through simple gadgets, FUN 2018, https://arxiv.org/abs/1806.03539
- says: 2-toggles, toggle-locks, tripwire-locks and tripwire-toggles all simulate one another (Theorem 5.1). Two-state planar gadgets split into easy and PSPACE-complete ones (7.1). Spinners with four or more arms are PSPACE-complete (6.1).
- read: theorems
- gives: A short list of two-state pairs of passages, each enough on its own.
- use: Choose the one that is easiest to print. A spinner with four arms is a single rigid part.
- for: M bound
- where: research/background/complexity.md

### input_output_gadgets
- cite: Ani, Demaine, Hendrickson, Lynch, Trains, games, and complexity, 2020, https://arxiv.org/abs/2005.03192
- says: A train on track with no choices and two-state switches is PSPACE-hard to predict (Theorem 2.6). One such switch simulates all deterministic gadgets with separate inputs and outputs (Corollary 2.10) and, for one player, every gadget (2.12, 2.13).
- read: theorems
- gives: One part for machines that run by themselves, such as marbles and trains.
- use: A marble kit from one flip-flop tile. The player sets the tiles and the marble checks the answer.
- for: M example
- where: research/universal/compact_machine_prior.md

### reversible_elements
- cite: Morita, Reversible logic elements with memory and their universality, EPTCS 2013, https://arxiv.org/abs/1309.1264
- says: The rotary element builds every reversible sequential machine (Theorem 1), and so does every non-degenerate two-state element with more than two symbols (Theorem 2). The two-symbol elements 2-2, 2-3 and 2-4 do not (Theorem 3).
- read: theorems
- gives: A list of sufficient two-state modules. A player who backs up in the middle of a passage is not covered.
- use: Realize one two-state element with three ports by `lane_rules` and compose copies, after proving that backing out undoes the last passage.
- for: M A example
- where: research/universal/lane_plate.md

### reversible_zero_player
- cite: Demaine, Hearn, Hendrickson, Lynch, PSPACE-completeness of reversible deterministic systems, https://arxiv.org/abs/2207.07229
- says: Planar networks of three reversible modules (a switch, a fan-in and a crossover) with one forced signal are PSPACE-complete to predict (Theorem 1).
- read: theorem
- gives: Hardness with fully forced, reversible motion and no crossing tracks.
- use: Three modules are enough for a one-slider puzzle with forced moves.
- for: M limit example
- where: research/universal/lane_plate.md

### reversible_gate_classes
- cite: Aaronson, Grier, Schaeffer, The classification of reversible bit operations, ITCS 2017, https://arxiv.org/abs/1504.05155
- says: Lists every class of reversible bit gates closed under swaps and clean spare bits (Theorem 3), finds the class of a gate in linear time (7) and builds any member with a bounded number of spare bits (8).
- read: theorems
- gives: A complete test of what binary modules can reach when swaps are free.
- use: Compute the class of a planned module before drawing parts. Check first that the mechanism really gives free swaps and clean spares.
- for: M cost limit
- where: research/universal/lane_plate.md

### borrowed_symbols
- cite: Boykett, Kari, Salo, Strongly universal reversible gate sets, https://arxiv.org/abs/1602.04967
- says: Even permutations of words come from even permutations of four letters (Theorem 1). One borrowed letter gives all permutations over every alphabet (Corollary 7). Without it no finite gate set suffices over even alphabets (Theorem 3). Permutations that conserve the letters are never finitely generated (Theorem 4).
- read: theorems
- gives: A limit on fixed kits of local modules that only move pieces around.
- use: Add one spare dial in any position to a dial kit. Do not promise a finite module set for tile puzzles that conserve their pieces.
- for: M cost limit
- where: research/universal/lane_plate.md

### noncrossing_linkages
- cite: Abel, E. Demaine, M. Demaine, Eisenstat, Lynch, Schardl, Who needs crossings? Hardness of plane graph rigidity, https://arxiv.org/abs/2510.17737
- says: A planar linkage whose bars never cross traces any bounded semialgebraic set. For m variables and degree d its size is polynomial in m^d, d^d and the number of polynomials s. It needs three pins and has explicit feature sizes, and motions lift with finitely many choices (Theorem 2.14).
- read: theorem
- gives: A second route to a compact compiler, in one layer of hinged bars. Bars with thickness are left.
- use: Thicken the bars inside the stated feature size. A proof that this is harmless would give a flat hinged realization of every position space.
- for: M T
- where: research/background/folding.md

### links_only_logic
- cite: Merkle, Freitas, Hogg, Moore, Moses, Ryley, Mechanical computing systems using only links and rotary joints, https://arxiv.org/abs/1801.03534
- says: Two four-bar linkages that share a link allow either to move and never both (section 2.2). With a balance and clock phases this builds logic (section 3). There is no formal theorem.
- read: sections 2 to 4
- gives: A "not both" lock with pivots alone.
- use: Replace a sliding lock where friction binds.
- for: M T example
- where: research/universal/hidden_parts.md

### conditional_locking
- cite: Tuttle, Principles of interlocking, https://mysite.du.edu/~etuttle/rail/lock.htm
- says: Railway lever frames enforce pair rules with sliding tappets. A rule that depends on a third lever uses a loose piece carried by that lever.
- read: secondary description of historical practice
- gives: A precedent for adding a part when a rule concerns three levers. No limit is proved.
- use: The starting point of the carried rider in the open questions.
- for: M example
- where: research/universal/two_keys.md

### soft_hidden
- cite: Boros, Crama, Rodríguez-Heck, Compact quadratizations for pseudo-Boolean functions, J. Comb. Optim. 2020, https://orbi.uliege.be/handle/2268/229971
- says: A product of n bits is the minimum of a pair energy with about log2(n) auxiliary bits, and fewer do not suffice.
- read: secondary, and the symmetric case
- gives: A contrast to `two_thirds_hidden`. Energies between pairs need far fewer hidden parts than rigid contacts.
- use: A lock with springs or magnets and about log2(k) hidden flippers in place of two thirds of k hidden bars.
- for: M bound example
- where: handoff/universal-research/pair_gates/research/hidden_two_thirds.md

### fewer_contacts
- cite: Przybocki, Subercaseaux, Heule, Automated reencoding meets graph theory, 2026, https://arxiv.org/abs/2603.27774
- says: Auxiliary variables shrink every two-literal formula on n variables to O(n^2 / log n) clauses (Corollary 1), and some formulas need that order (Proposition 3).
- read: statements
- gives: Two-position hidden bars add no rule, and they can still save contacts.
- use: Cut the number of studs in a large board by adding relay bars.
- for: M bound
- where: handoff/universal-research/weave_board/research/weave_board.md

### pair_shape_synthesis
- cite: Kyung, Sacks, Parameter synthesis of higher kinematic pairs, 2002, https://www.cs.purdue.edu/cgvlab/papers/eps/sacks-kyung03.pdf
- says: An optimizer changes the sizes of two planar parts until their position space matches an edited one. It can fail.
- read: abstract, introduction and algorithm
- gives: A practical tool, without a guarantee.
- use: Tune clearances while the table of allowed pairs stays fixed.
- for: M T
- where: research/universal/guided_robustness.md

### sketch_to_shapes
- cite: Stahovich, Davis, Shrobe, Generating multiple new designs from a sketch, AAAI 1996, 1022-1029
- says: Turns a sketch into a qualitative position space and then into new part shapes with the same behavior.
- read: abstract
- gives: The closest earlier library from pair tables to shapes.
- use: Offer several contact shapes for one pair table.
- for: M example
- where: research/universal/profile_gate.md

### flat_origami
- cite: Hull, Zakharevich, Flat origami is Turing complete, https://arxiv.org/abs/2309.07932
- says: Flat folded states follow the cellular automaton Rule 110 (Theorems 1 and 20).
- read: theorems, through a digest
- gives: Final flat states alone. Rigid folding motion is left.
- use: A compiler to rigid folding would be new.
- for: M limit
- where: research/travel/lever_prior.md

## Solution graphs and counts of moves

### median_contacts
- cite: Bodirsky, Mamino, A polynomial-time algorithm for median-closed semilinear constraints, https://arxiv.org/abs/1808.10068
- says: Rules of the form "x is beyond c or y is beyond d" are kept by taking medians coordinate by coordinate. On a finite ordered range, every rule kept by medians is a conjunction of such pair rules (after Jeavons, Cohen and Cooper, 1998).
- read: statements. The 1998 paper is secondary.
- gives: A test for easy machines. If every contact blocks only a corner of two bars' positions, `corner_contacts` applies.
- use: Keep at least one contact that is not a corner in a puzzle meant to be hard. Use corners alone where play has to stay easy.
- for: M A limit
- where: handoff/universal-research/weave_board/research/relay_bars.md

### two_variable_systems
- cite: Kimura, Suzuki, Trichotomy for the reconfiguration problem of integer linear systems, 2019, https://arxiv.org/abs/1911.02786
- says: With at most two variables in each inequality the solutions are closed under medians (Proposition 3.2), greedy play works (Lemma 3.4, Proposition 3.8) and distances are at most the number of values times the number of variables (3.7, 3.9). One move may change a variable to any value.
- read: theorems
- gives: The easy side of the line drawn in `three_position_hardness`. Moves by single steps are our `corner_contacts`.
- use: Count the contacts that are not corners before claiming a hard machine.
- for: M cost limit
- where: research/background/reconfiguration.md

### lattice_dimension
- cite: Eppstein, The lattice dimension of a graph, European J. Combin. 2005, https://arxiv.org/abs/cs/0402028
- says: The fewest coordinates that embed a graph in an integer grid with exact distances is its hypercube dimension minus a maximum matching in its semicube graph (Theorem 1). Both are computed in polynomial time (Theorem 2).
- read: theorems
- gives: The fewest straight bars that show every state by one pose at its exact distance. Only isometric subgraphs of hypercubes have such a set.
- use: Count the bars before drawing a machine without hidden parts.
- for: M A cost bound
- where: handoff/universal-research/weave_board/research/weave_board.md

### tree_products
- cite: Bandelt, Chepoi, Eppstein, Combinatorics and geometry of finite and infinite squaregraphs, https://arxiv.org/abs/0905.4537
- says: Every finite squaregraph embeds with exact distances in a product of at most five trees (Theorem 3).
- read: theorem
- gives: The version of `lattice_dimension` for branched tracks.
- use: Five beads on branched tracks play any squaregraph.
- for: M cost bound
- where: handoff/universal-research/weave_board/research/weave_board.md

### cat0_planning
- cite: Ardila, CAT(0) geometry, robots, and society, https://arxiv.org/abs/1912.10007
- says: Nonpositively curved cube complexes match posets with inconsistent pairs (Theorem 8). On them shortest play is computed for the number of moves, the time with moves in parallel and the length (Theorem 5).
- read: theorems
- gives: An exact solver for every machine whose complex is of this kind, such as corner contacts.
- use: Build generators from a poset with inconsistent pairs. The shortest solution needs no search.
- for: A cost example
- where: research/travel/return_prior.md

### reconfiguration_cubes
- cite: Abrams, Ghrist, State complexes for metamorphic robots, https://arxiv.org/abs/cs/0307004
- says: The cube complex of any local reconfigurable system is nonpositively curved (Theorem 6.2), and each play is shortened to the quickest one in its class (8.5).
- read: theorems. Ghrist and Peterson, The geometry and topology of reconfiguration, Adv. Appl. Math. 2007, is secondary.
- gives: The published basis of `guide_limit`. Loops in such a puzzle never have finite order.
- use: A puzzle whose loop vanishes after going around n times needs rules on three or more moving parts.
- for: M A limit cost
- where: research/universal/guide_limit.md

### universal_hom
- cite: Dochtermann, The universality of Hom complexes, https://arxiv.org/abs/math/0702471
- says: For every connected graph T with an edge and every finite simplicial complex X there is a graph G, with a loop at each vertex, whose complex of maps Hom(T, G) has the homotopy type of X (Theorem 1.1).
- read: theorem
- gives: Crossing boards with the extra rule that no side is empty reach every finite homotopy type. Pair contacts on tracks alone do not, by `guide_limit`.
- use: A generator for a board of any shape. Its one cost is a part that enforces the extra rule.
- for: M A example
- where: handoff/universal-research/weave_board/research/weave_board.md

### square_free_targets
- cite: Wrochna, Homomorphism reconfiguration via homotopy, https://arxiv.org/abs/1408.2812 and Matsushita, Hom complexes of graphs whose codomains are square-free, https://arxiv.org/abs/2412.19144
- says: When the target graph has no 4-cycle, reachability and a shortest play between two graph maps are found in polynomial time (Wrochna, Corollary 8.2 and Theorem 8.3). The pieces then have the shape of a point, a circle, the target or its double cover (Matsushita, Theorem 1.2).
- read: theorems
- gives: A large class of puzzles with fast exact solvers and known topology.
- use: Draw tokens on a target without 4-cycles when a generator has to certify the shortest solution.
- for: cost A example
- where: research/universal/compact_machine_prior.md

### partial_polymorphisms
- cite: Kimura, Towards an algebraic approach to the reconfiguration CSP, 2025, https://arxiv.org/abs/2511.22914
- says: Partial operations that the rules keep decide how hard reconfiguration is. An ordered partial Maltsev operation makes it polynomial (Theorem 3.8) with plays no longer than about the number of variables times values (Corollary 3.9).
- read: theorems
- gives: Three positions per bar are not hard as such. The contact shapes decide.
- use: Test a table of contacts for such operations before searching for long solutions.
- for: bound cost
- where: handoff/universal-research/pair_gates/research/three_positions.md

### shortest_path_switches
- cite: Gajjar, Jha, Kumar, Lahiri, Reconfiguring shortest paths in graphs, https://arxiv.org/abs/2112.07499
- says: Changing one shortest path into another with at most k consecutive vertices at a time is PSPACE-complete for k at least 2 (Theorem 5) and can need exponentially many changes (31). The least possible largest change is hard to approximate (38 to 40).
- read: theorems
- gives: Background for `forced_edit`, which asks for the least largest change under night rules. They call the problem MinMaxSPR.
- use: Report both the largest forced change and the number of changes.
- for: cost bound
- where: handoff/universal-research/o_night/research/night_gap.md

### many_small_edits
- cite: Kamiński, Medvedev, Milanič, Shortest paths between shortest paths and independent sets, https://arxiv.org/abs/1008.4563
- says: Graphs of linear size exist in which two shortest paths are about 2^k single changes apart (Theorem 1).
- read: theorem
- gives: The opposite extreme of `forced_edit`. Every change is small and very many are needed.
- use: A seed for puzzles in which the player turns one best solution into another.
- for: cost example
- where: handoff/universal-research/o_night/research/night_gap.md

### unary_planning
- cite: A. Jonsson, P. Jonsson, Lööw, Limitations of acyclic causal graphs for planning, Artif. Intell. 2014, https://www.ida.liu.se/~petjo00/Research/Papers/Journal/J42/J42.pdf and Edelkamp, Fink, Gregor, A. Jonsson, Nebel, Intermediate results on the complexity of STRIPS with one precondition and one effect, 2026, https://arxiv.org/abs/2602.08708
- says: Planning with actions that change one switch is PSPACE-complete with acyclic dependence and two conditions per action (Theorems 1 and 2). It is NP-complete when every switch flips once. Shortest plans reach at least 3 * 2^(n-2) steps for n at least 16 switches (2026, Theorem 1).
- read: theorems
- gives: The planning form of switch puzzles such as UniversalPuzzle.lean. Physical parts are left.
- use: Ready families of switch puzzles with the longest known solutions.
- for: M cost bound
- where: research/travel/night_law.md

### response_graphs
- cite: Teunisse, van Hecke, Transition graphs of interacting hysterons, https://arxiv.org/abs/2404.11344
- says: A wanted response to one rising and falling input is realized by thresholds exactly when its inequalities have no cycle, and sorting them gives the thresholds (sections 2.1 to 2.4). Two elements give 117 candidate graphs and 35 possible ones (3.3).
- read: sections 1 to 3
- gives: An exact test for machines with one knob.
- use: Draw the wanted response of a one-knob puzzle, test for a cycle, then read off the detent heights.
- for: O D
- where: research/travel/lever_prior.md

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

## Difficulty and generating puzzles

### sokoban_decomposition
- cite: Jarušek, Pelánek, Human problem solving: Sokoban case study, FIMU-RS-2010-01, 2010, https://www.fi.muni.cz/adaptivelearning/documents/sokoban.pdf
- says: For 35 Sokoban levels and 294 players, the rank correlation with median solving time is 0.82 for the fewest switches between two groups of boxes, 0.74 for changes of box, 0.69 for moves that lead away from the goal, 0.66 for a guided random walk, 0.47 for shortest length and about zero for the number of states (Table 2).
- read: section 6 and Table 2
- gives: Shortest length alone is a weak grade for puzzles with interacting parts.
- use: Split the movable parts into two groups, charge one for each change of group along a solution, and take the least total over solutions and splits. A shortest-path search on states paired with the active group computes it.
- for: cost example
- where: research/background/human.md

### transport_difficulty
- cite: Jarušek, Pelánek, What determines difficulty of transport puzzles?, FLAIRS 2011, https://cdn.aaai.org/ocs/2518/2518-11200-1-PB.pdf
- says: The rank correlation of shortest length with human time is 0.90 on Rush Hour, 0.41 on Sokoban and 0.21 on a replacement puzzle. A random walk that prefers steps toward the goal gets 0.90, 0.61 and 0.49 (Table 2).
- read: Tables 1 and 2
- gives: No single solver number carries over between kinds of puzzle.
- use: Report the expected length of that walk beside the shortest length. It is one linear system on the state graph.
- for: cost example
- where: research/background/human.md

### rush_hour_structure
- cite: Ragni, Steffenhagen, Fangmeier, A structural complexity measure for predicting human planning performance, CogSci 2011, https://escholarship.org/uc/item/1wr6b29g
- says: With 20 people on 21 Rush Hour tasks, shortest length correlates at 0.77 with extra moves and 0.66 with log time. A measure from the graph of blocking cars gets 0.44 to 0.66 (Tables 3 and 5).
- read: results
- gives: Support for shortest length on sliding blocks.
- for: cost example
- where: research/background/human.md

### rush_hour_planning
- cite: Olieslagers, Ma, PLOS Comput. Biol., https://doi.org/10.1371/journal.pcbi.1014945
- says: A planning model predicts the extra moves of people on 35 Rush Hour puzzles at 0.53. Beyond shortest length it adds 0.28, which is not significant (Figure 9B).
- read: that figure and its text
- gives: A warning. A new measure has to beat shortest length, not chance.
- use: Judge each difficulty measure by what it adds after length.
- for: example
- where: research/background/human.md

### rush_hour_errors
- cite: Li, Bnaya, Ma, CogSci 2019, https://escholarship.org/uc/item/2nx113qk
- says: Among 86 players, errors, restarts and giving up are more likely far from the goal, with many moves available and after an error.
- read: abstract
- gives: What to record in player trials.
- use: Log the distance to the goal and the number of legal moves at each step.
- for: example
- where: research/background/human.md

### maze_solving_time
- cite: Kadner, Willkomm, Ibs, Rothkopf, Finding your way out, CogSci 2023, https://escholarship.org/uc/item/94t1t8kw
- says: For 16 people on nine mazes of 25 by 25 cells without loops, a longer solution and more junctions each made solving slower.
- read: methods and results
- gives: Fewer openings do not make a maze harder for people.
- use: Grade mazes on a two-way grid of solution length and junctions.
- for: cost example
- where: research/tracks/track_census.md

### planning_depth
- cite: Eluchans and others, Adaptive planning depth in human problem-solving, R. Soc. Open Sci. 2025, https://pmc.ncbi.nlm.nih.gov/articles/PMC11978448/
- says: For 65 players the least lookahead at which a greedy player succeeds lowers the success rate. Its effect on time is not significant.
- read: results, through a digest
- gives: A third candidate number for a difficulty label.
- use: Compute the smallest lookahead that solves each generated level.
- for: cost example
- where: research/background/human.md

### sudoku_difficulty
- cite: Pelánek, Difficulty rating of Sudoku puzzles, https://arxiv.org/abs/1403.7373
- says: Solver backtracking correlates with human time at 0.16 to 0.25, the number of givens at about 0.25, and the work of refuting candidates at 0.68 to 0.83 (Table 3).
- read: Table 3 and its text
- gives: Counts from a general solver do not grade logic puzzles.
- use: Score the steps of reasoning that people use.
- for: cost example
- where: research/background/logic.md

### interlocking_user_study
- cite: Chen, Wang, Song, Bickel, Computational design of high-level interlocking puzzles, ACM Trans. Graph. 41 (2022), supplement https://sutd-cgl.github.io/supp/Publication/projects/2022-SIGGRAPH-High-LevelPuzzle/download/Supplementary_other.pdf
- says: Eight people took apart five printed puzzles. Three of level 8 took 0.4 to 2.4 minutes on average, and four of eight people failed on one of level 16 within 15 minutes.
- read: section 3 of the supplement
- gives: The only timing we found of printed puzzles sorted by solver level. It is very small.
- use: Keep the appearance fixed when levels are compared, and report the size of the state graph too.
- for: M example
- where: research/background/search_design.md

### tunnel_measure
- cite: Zhang, Kry, Vouga, On understanding disentanglement puzzles, Bridges 2023, https://archive.bridgesmathart.org/2023/bridges2023-353.html
- says: The distance a part can travel in a random direction falls to about a tenth at the narrow passages of real puzzles. There is no player data.
- read: methods and results
- gives: A geometric signal for the hard step of a solid puzzle.
- use: Sample it along the solution of a solid design. The same spots are the ones most at risk from print tolerance.
- for: M T example
- where: research/background/search_design.md

### rush_hour_mining
- cite: Fogleman, Solving Rush Hour, 2018, https://michaelfogleman.com/rush
- says: Enumerates the 6 by 6 boards, keeps one hardest start for each connected set of positions, and drops a board when some piece is not needed. This leaves 2,577,412 puzzles. The longest need 51, 60 and 58 moves with no, one and two walls.
- read: full article, not peer reviewed
- gives: A recipe for mining a whole family instead of sampling it.
- use: Add the test "removing any piece changes the solution" to generators that lack it, such as Sliders.
- for: cost bound example
- where: guides/workshop.md

### rush_hour_hardest
- cite: van Assema, BSc thesis, University of Amsterdam 2014, https://staff.fnwi.uva.nl/b.bredeweg/pdf/BSc/20132014/VanAssema.pdf
- says: With a slide of any length as one move, the hardest 6 by 6 start without walls needs 51 moves. The older record of 93 counts single cells and needs 49 slides.
- read: sections 5.1 to 5.5
- gives: "Hardest" depends on the unit of a move.
- use: State the move unit beside every length.
- for: cost bound example
- where: research/tracks/track_census.md

### shortcut_free
- cite: Smith, Butler, Popović, Quantifying over play, FDG 2013, https://grail.cs.washington.edu/wp-content/uploads/2015/08/smith2013qop.pdf
- says: Generates puzzles in which every solution uses the intended idea. Checking one board is coNP-complete (section 5.4) and generation is one level higher (5.5). Their cases took 7 to 152 seconds (6.4).
- read: sections 1 to 6
- gives: The general form of our filters against shortcuts.
- use: Ask a solver for a board and a route such that no route avoids the idea. If it finds none, no board of that size exists.
- for: cost limit example
- where: research/puzzles/sacrifice.md

### backward_novelty
- cite: Bento, Pereira, Lelis, Procedural generation of initial states of Sokoban, IJCAI 2019, https://ijcai.org/proceedings/2019/0646.pdf
- says: Searches backward from the goal, prefers new patterns and measures conflicts that appear only among k boxes together. Its starts are harder for a solver than expert ones. People were not tested.
- read: methods and results
- gives: A rank for starts when the space is too large to exhaust.
- use: Rank by conflicts of pairs and triples of parts.
- for: cost example
- where: research/background/search_design.md

### farthest_state
- cite: Taylor, Parberry, Procedural generation of Sokoban levels, LARC-2011-01, https://ianparberry.com/techreports/LARC-2011-01.pdf
- says: Builds rooms from templates and takes the start farthest from the goal.
- read: abstract
- gives: An early source for backward search from the goal.
- for: cost example
- where: research/background/synthesis.md

### uniform_mazes
- cite: Wilson, Generating random spanning trees more quickly than the cover time, STOC 1996, https://sites.math.rutgers.edu/~zeilberg/akherim/WilsonSpanningTree.pdf and Masson, https://arxiv.org/abs/0806.0357
- says: Loop-erased random walks give an exactly uniform maze without loops (Theorem 1). On the square grid its path between far points grows with exponent 5/4.
- read: theorem for the first, abstract for the second
- gives: An unbiased baseline.
- use: Compare a maze generator with it. It does not aim at a given length.
- for: cost example
- where: research/tracks/track_census.md

### drawn_solution_mazes
- cite: Xu, Kaplan, Image-guided maze construction, SIGGRAPH 2007, https://cgl.uwaterloo.ca/jiexu/paper/xu_siggraph07.pdf
- says: The designer draws the solution first and the maze grows around it (section 5).
- read: that section
- gives: Control of the route without search.
- use: Fix the route and the tempting wrong branches, then fill the rest with a random forest.
- for: M example
- where: research/tracks/track_census.md

### wall_placement_hardness
- cite: Most vital segment barriers, https://arxiv.org/abs/1905.01185
- says: Placing barriers in a polygon so that the shortest path becomes as long as possible is NP-hard in several versions (Theorems 22 to 24).
- read: statements
- gives: A warning for generators that place walls for length. Grids are not treated.
- for: limit cost
- where: research/tracks/track_census.md

### logic_maze_search
- cite: Henke, Mehta, Unified logic maze generation using network science, 2024, https://link.springer.com/chapter/10.1007/978-3-031-53472-0_19
- says: Generates several kinds of logic maze by local search on measures of the state graph.
- read: abstract
- gives: One scoring module for many kinds of puzzle.
- for: cost example
- where: research/background/search_design.md

### mobile_level_difficulty
- cite: Kristensen, Burelli, Difficulty modelling in mobile puzzle games, https://arxiv.org/abs/2401.17436
- says: Features of a level alone do not predict its difficulty better than a baseline. Results of automatic play have to be added.
- read: results, through a digest
- gives: A reason to simulate a player.
- for: example
- where: research/background/human.md
