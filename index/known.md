# Published results the project builds on

Search the web before proving something, then record here what was found. `says` is in our own words, `gives` tells what it settles or leaves for this project, and `use` how it can serve a proof or a generator. `read` tells how much of the source was read. An entry marked abstract or secondary needs the full text before anything rests on it. [INDEX.md](../INDEX.md) explains the step codes. Longer reading lists are in [papers.md](../research/papers.md) and in the notes whose names end in `_prior.md`.

## Encoding rules in small pieces

### solution_graphs
- cite: Gopalan, Kolaitis, Maneva, Papadimitriou, The connectivity of Boolean satisfiability, https://arxiv.org/abs/cs/0609072
- says: Every relation is expressed by clauses of three literals so that connected solutions stay connected (Lemma 3.5, Definition 3.1), and reachability and connectivity are PSPACE-complete in general. With clauses of two literals each component is closed under majorities (Lemma 4.2), and the distance between two solutions in it is the number of variables in which they differ (Lemma 4.3). Schwerdtfeger (https://arxiv.org/abs/1312.4524) corrects one composition lemma.
- gives: The notion of keeping connectivity. Lemma 3.5 is `every_puzzle` of TwoCopy.lean without a size, and Lemma 4.3 is `shortest_play` of PuzzleLimits.lean. It starts from a list of positions, so a circuit at polynomial size and the filled squares are not covered.
- for: M
- where: research/universal/compact_machine_prior.md; research/bars/long_plays.md

### easy_rule_kinds
- cite: Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity of Boolean satisfiability, https://arxiv.org/abs/cs/0609072, Theorems 2.8 to 2.10, corrected by Schwerdtfeger, A computational trichotomy for connectivity of Boolean satisfiability, https://arxiv.org/abs/1312.4524, Section 3 and Theorem 13
- says: Fix a finite set of kinds of rules and allow fixed switches. Going from one solution to another by single changes is a polynomial question when all kinds are safely componentwise bijunctive, or all are safely OR-free, or all are safely NAND-free. Otherwise it is PSPACE-complete. In the first case a shortest way has linear length, otherwise it can be exponentially long. Clauses with two entries, Horn clauses and their mirror images are easy. Whether all solutions are joined is coNP-complete already for Horn clauses with three entries.
- gives: The exact border between quick and hard kinds of rods in `rod_box_hardness`. Without the word safely the statement is false (Example 11 of the second paper).
- for: M limit
- where: research/universal/rod_box_hardness.md
- use: Before a search look whether all rules have two entries, or whether one place of every piece can be marked so that each rule asks for at most one marked place.
- read: Definitions, theorem statements and the proofs for the easy classes in both papers

### analog_machines
- cite: Vergis, Steiglitz and Dickinson, The complexity of analog computation, 1986, https://www.cs.princeton.edu/~ken/MCS86.pdf
- says: Section 7 proposes a mechanical device for rules with three choices each. It serves an argument that physical machines should not solve hard problems with small resources.
- gives: The nearest earlier machine for such rules. `plates_on_rods` proves for solid blocks that the plays of the box are the solutions of the puzzle.
- for: M
- where: proofs/PlatesOnRods.lean
- read: section 7

### logic_engine
- cite: The idea of Bhatt, Cosmadakis and of Eades, Whitesides, described in Tikhomirov, On complexity of multidistance graph recognition in R^1, 2017, https://arxiv.org/abs/1710.05140; see also The three dimensional logic engine, https://www.cs.mcgill.ca/~sue/gd04.pdf
- says: Rods on a shared axle carry flags inside a frame. Each rod can point either way, and each flag can be flipped. The device lies flat without collisions exactly when a list of rules "these three are not all equal" has a solution. It is used to prove that drawing problems are NP-hard.
- read: secondary, search extracts that describe the device
- gives: An older picture of rods whose collisions are the rules, close to `plates_on_rods`. It is used to ask whether a flat position exists. `plates_on_rods` also proves which moves join the legal positions, for solid parts in a closed box and for every list of rules.
- for: M cost example
- where: proofs/PlatesOnRods.lean; research/background/complexity.md

### network_counting
- cite: Riordan, Shannon, The number of two-terminal series-parallel networks, J. Math. Phys. 21, 83-93, 1942, scan at https://oeis.org/A000084/a000084_1.pdf; Dunne, The Complexity of Boolean Networks, Academic Press, 1988
- says: There are too few small series-parallel networks for all on-off functions of n inputs. Almost every function needs a formula of size above about 2^n / log n (Theorem 4.1 in the book, credited there to the 1942 paper).
- read: secondary, the theorem and the start of its proof in the book. The 1942 paper itself was not read.
- gives: The counting argument behind `SwitchCount`, where some set of positions of n parts needs more than 2^n/(3n) rules even with hidden parts. Formulas may not reuse a result and hidden parts may, so neither bound gives the other. Like ours, it names no explicit hard function.
- for: M bound
- where: proofs/SwitchCount.lean

### solution_topology
- cite: Schnider and Weber, A topological version of Schaefer's dichotomy theorem, https://arxiv.org/abs/2307.03446
- says: Solution spaces of 3-SAT formulas take every homotopy type of a finite complex. NP-completeness alone is not enough: 1-IN-3-SAT is NP-complete and its solution spaces have contractible components.
- read: The construction of the induced cubical complex and the clause splitting in Lemma 2.5
- gives: Universality of shapes. It gives no bound on the size of the formula and does not start from a circuit. Close relatives are https://arxiv.org/abs/2409.12627 and https://arxiv.org/abs/2408.08199.
- use: `plate_complex` gives a count from a face list and adds independent rod coordinates for an embedded copy of the complex.
- for: M
- where: research/universal/compact_machine_prior.md; research/universal/plate_turns.md

### quillen_fibre
- cite: Quillen, Homotopy properties of the poset of nontrivial p-subgroups, https://doi.org/10.1016/0001-8708(78)90058-0
- says: An order map whose fibers over lower sets are contractible is a homotopy equivalence.
- gives: The standard last step of the compiler proofs.
- for: M A

### motion_gadgets
- cite: Chung, Demaine, Diomidova, Hendrickson, Hu, Layers, Lynch, Nag, Gadgets and Gizmos: A Formal Model of Simulation in the Gadget Framework for Motion Planning, preprint, December 2026, https://arxiv.org/abs/2612.10147
- says: A finite-state part is described by the walks it permits. If its walks stay permitted when stopped early, doors simulate it: k + 2m doors for k states and m transitions (Theorem 5.8). The 2-toggle and the tripwire lock do this for the reversible parts among these (5.10, Corollary 5.11), and the locking 2-toggle for reversible ones with bounded net entries per port (Corollary 5.16). Simulation preserves rules "if this walk is permitted, so is that one" whose first walk repeats no step (4.3). So reversible parts never make a lasting one-way passage (4.15).
- read: theorems
- gives: One universal part for each class, with a count of doors, and a test that shows one part cannot be built from others. The closest published result to UniversalPuzzle.lean: compare definitions before claiming novelty for a gadget simulation.
- limits: Passages may cross freely, and the flat case is left open. Only permitted walks are kept, not the number of moves or the loops of the solution space.
- use: Before designing a module, list the walks it must permit and find its class. Build copies of that class's universal part. If all parts are reversible, a one-way passage needs another kind of part, such as a latch.
- for: M limit
- where: research/universal/universal_puzzle_prior.md research/universal/compact_machine_prior.md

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

### cell_quotients
- cite: Hatcher, Algebraic Topology, Propositions 0.17, 1.26 and 1.30, Corollary 0.20 and section 1.A, https://pi.math.cornell.edu/~hatcher/AT/AT.pdf
- says: A contractible CW subcomplex may be collapsed to a point up to homotopy. The fundamental group depends only on the two-skeleton. The universal cover of a connected graph is a tree.
- read: quotient and cell attachment arguments, statements on retractions and covering homotopy, and the graph application
- gives: On legal cubes the relations between walks are the square boundaries and immediate reversals. Collapsing contractible rooms can recover a move graph once their intersections with the passages are known.
- use: First determine the whole space of legal solid arrangements. Knowing the edge graph alone cannot distinguish a square boundary from a filled square.
- for: M
- where: research/universal/plate_paths.md

### hard_squares
- cite: Alpert, Bauer, Kahle, MacPherson, Spendlove, Homology of configuration spaces of hard squares in a rectangle, 2023, https://arxiv.org/abs/2010.14480
- says: The space of all placements of n numbered unit squares in a rectangle deforms onto a cubical complex made of the whole placements and the slides between them (Theorem 3.5). Wawrykow, https://arxiv.org/abs/2504.10406, Theorem 1.4, does the same for unit squares on some closed surfaces and one-hole surfaces built from squares.
- read: proof of Theorem 3.5
- gives: Covers `grid_motion` for unit squares in a rectangle and keeps loops too. `proofs/GridMotion.lean` covers other shapes, mixed sizes and any number of axes for reachability. `plate_equivalence` settles the topology of the sliding plate-and-rod box. General cube solids with group slides remain separate.
- use: Try the cell-by-cell push of Lemma 3.4 for solids made of cubes.
- for: M T
- where: proofs/GridMotion.lean; research/universal/compact_machine_prior.md

### hidden_variables
- cite: Dechter, On the expressiveness of networks with hidden variables, AAAI 1990, https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf
- says: Two-valued hidden variables never help pair constraints express a relation (Theorem 2). One hidden variable with as many values as the relation has tuples always does. "Exactly one of n" needs n values in a single hidden variable (Theorem 3). With k > 2 values, about |R|/(k-2) hidden variables suffice (Theorem 4).
- read: theorems and proofs
- gives: The static half of the two-position lemma behind `arrow_chain`. Straight tracks, connected hidden poses and every allowed move are left, and those set the count in `two_thirds_hidden`.
- use: A floor for any compiler with pair contacts. Every useful hidden part needs at least three positions.
- for: M bound limit
- where: research/bars/or_bars.md

### pair_expressiveness
- cite: Cohen, Jeavons, Živný, The expressive power of valued constraints: hierarchies and collapses, TCS 409 (2008) 137-153, https://repository.royalholloway.ac.uk/items/e6c5aeca-b5f7-6ecb-07a3-e11350f69a19/7/cjz08tcs_preprint.pdf
- says: Hidden variables let a set of constraints express exactly the relations that keep all its polymorphisms (Theorem 7). With two values, pair rules are weaker than triple rules (Theorem 22). With three or more values, pair rules express everything (Theorem 25).
- read: theorems
- gives: The jump in expressive power behind `three_position_hardness`. Motion and connected hidden poses are left.
- use: Test a stock of contact shapes. If every contact keeps some operation that the wanted rule breaks, no machine from that stock enforces the rule.
- for: M limit
- where: research/bars/three_positions.md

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

### marble_machines
- cite: Pitt, Turing Tumble is Turing-complete, 2021, https://arxiv.org/abs/2110.09343
- says: A toy in which marbles roll down a sloping board past two-state parts can carry out any computation, if the board may be endlessly long and the parts unlimited (Theorem 5.4). One lever that releases the next marble is enough (Theorem 6.9).
- read: theorem statements and the description of the parts
- gives: Falling supplies every one-way step there, as it does for the pawl of `falling_latch`. The result is about what the toy can compute. In the parts that were read the pieces follow ideal rules, so it does not give solid shapes or a proof that nothing else can move, which `falling_latch` does for three dominoes.
- for: M example
- where: proofs/FallingLatch.lean; research/background/complexity.md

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
- says: Railway lever frames enforce pair rules with sliding notched bars. Each pair rule also holds in its converse form, with the two levers and their positions exchanged. A rule that depends on a third lever uses a loose piece between two bars, set by that lever. A lever locks the others at the start of its stroke and frees others only at the end. A locking sheet lists all rules, with a column for conditions.
- read: secondary description of historical practice
- gives: A precedent for pair rules between sliders, for adding a part when a rule concerns three levers, and for timing within a stroke so that no half-moved lever breaks a rule. No limit is proved, and no claim is made that every list of rules can be built. `plates_on_rods` proves that for its own parts.
- use: The starting point of the carried rider in the open questions.
- for: M example
- where: research/universal/two_keys.md; proofs/PlatesOnRods.lean

### mechanical_card_locks
- cite: Preddey, Mechanical card lock, US patent 5884511, 1999, https://patents.google.com/patent/US5884511A/en; MacArthur, Sliding logic, https://github.com/jmacarthur/slidinglogic
- says: In the lock, slots cut in a card set how far each of several plates travels, and the bolt is freed only when all plates match the stored pattern. The second source builds an OR gate from sliding plates after Zuse, driven by a hand lever that runs a fixed cycle.
- read: secondary, digests of the patent and of the project page
- gives: Working examples of a card that programs sliders and of plates that compute. The lock tests for one stored pattern, and the gate follows a cycle. `punched_card` lets the card choose every rule about which slider may move next, and neither source claims that.
- for: M example
- where: research/universal/punched_card.md

### puzzle_box_graphs
- cite: Lin, Wang, Cheng, Hsiao, Structural analysis of traditional Chinese puzzle boxes, Mechanical Sciences 15, 645-651, 2024, https://ms.copernicus.org/articles/15/645/2024/
- says: Draws a puzzle box as a graph with parts as points and joints as labeled lines. Opening the box changes the joints step by step. Four traditional boxes are described this way, with turning the box, sliding a part, turning a part and pulling a pin as moves.
- read: secondary, a digest of the article
- gives: A vocabulary for describing boxes that exist. It proposes changing joint types to find new boxes but gives no theorem that a wanted map of moves can be built. `universal_box` and `punched_card` start from the map and give the box.
- for: M example
- where: research/universal/two_keys.md

### soft_hidden
- cite: Boros, Crama, Rodríguez-Heck, Compact quadratizations for pseudo-Boolean functions, J. Comb. Optim. 2020, https://orbi.uliege.be/handle/2268/229971
- says: A product of n bits is the minimum of a pair energy with about log2(n) auxiliary bits, and fewer do not suffice.
- read: secondary, and the symmetric case
- gives: A contrast to `two_thirds_hidden`. Energies between pairs need far fewer hidden parts than rigid contacts.
- use: A lock with springs or magnets and about log2(k) hidden flippers in place of two thirds of k hidden bars.
- for: M bound example
- where: research/bars/hidden_two_thirds.md

### fewer_contacts
- cite: Przybocki, Subercaseaux, Heule, Automated reencoding meets graph theory, 2026, https://arxiv.org/abs/2603.27774
- says: Auxiliary variables shrink every two-literal formula on n variables to O(n^2 / log n) clauses (Corollary 1), and some formulas need that order (Proposition 3).
- read: statements
- gives: Two-position hidden bars add no rule, and they can still save contacts.
- use: Cut the number of studs in a large board by adding relay bars.
- for: M bound
- where: research/bars/weave_board.md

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

### plane_drawing_parity
- cite: Skopenkov, Invariants of graph drawings in the plane, https://arxiv.org/abs/1805.10237, after van Kampen, Hanani 1934 and Tutte 1970 (https://en.wikipedia.org/wiki/Hanani%E2%80%93Tutte_theorem)
- says: Draw the complete graph on five points in the plane in general position. Then edges without a common end cross an odd number of times in all (Lemma 1.4.3). So five points cannot all be joined without such a crossing.
- read: Sections 1.3 and 1.4. The papers from 1934 and 1970 were not read.
- gives: The idea behind `five_regions` and `no_drawing` in OneKey.lean, which prove the statement for walks of unit steps in the plane grid by counting crossings with rays modulo two. No version for walks in a grid was found. Nguyen and Cook (https://arxiv.org/abs/1002.2954) use a related count in grid columns for the discrete Jordan curve theorem.
- use: Whenever the hidden places of a mechanism lie in one plane, five settings that are joined two by two show that it is not enough.
- for: M limit
- where: proofs/OneKey.lean

### string_graphs
- cite: Sinden, Topology of thin film RC-circuits, https://doi.org/10.1002/j.1538-7305.1966.tb01713.x; Ehrlich, Even and Tarjan, Intersection graphs of curves in the plane, https://doi.org/10.1016/0095-8956(76)90022-8
- says: A string graph tells which of finitely many connected sets in the plane meet. Put a new point on every edge of a graph. The result is a string graph exactly when the graph can be drawn without crossings.
- read: A summary only (https://en.wikipedia.org/wiki/String_graph).
- gives: Limits for hidden parts with two free directions. If the places of a hidden part over the positions of a puzzle are connected sets in one plane, their pattern of contacts has to be a string graph. `five_regions` in OneKey.lean is the case of five points with all ten edges.
- for: M limit
- where: proofs/OneKey.lean

### push_one
- cite: DeStefano, Liang, Push-1 is PSPACE-complete, and the automated verification of motion planning gadgets, https://arxiv.org/abs/2508.17602
- says: Walking on a grid and pushing single loose blocks, with no fixed walls, is PSPACE-complete. The proof gives the walker a state and ends in a self-closing door. A program checks each gadget and can build gadgets from small layouts.
- read: abstract
- gives: Hard routes from one kind of loose block. It needs a walker that pushes and never pulls.
- use: Check our own gadgets the same way: compare every reachable state of a small layout with the intended state machine.
- for: M cost
- where: research/background/reconfiguration.md

### not_all_equal_flips
- cite: Cardinal, Demaine, Eppstein, Hearn, Winslow, Reconfiguration of satisfying assignments and subset sums, https://arxiv.org/abs/1805.04055
- says: Changing one yes-or-no value at a time is PSPACE-complete even for planar rules that only say "these three are not all equal", with no negated value (Theorem 2.2). Finding one solution of such a planar system is easy.
- read: theorems
- gives: One simple symmetric rule is enough for hard routes on a flat layout.
- use: Try one not-all-equal piece as the only clue part of a flat kit.
- for: A M cost
- where: research/background/complexity.md

### direct_encoding
- cite: Walsh, SAT v CSP, https://www.dcs.gla.ac.uk/~pat/cpM/papers/satVcsp.pdf
- says: A variable with many values becomes one yes or no variable per value, a clause that some value is taken and a clause of two literals for each forbidden pair.
- gives: The idea of one bar per position. It keeps solutions and is used for search. Plays and loops are not treated.
- for: M
- where: research/universal/branched_tracks.md

### train_points
- cite: Chalcraft, Greene, Train Sets, Eureka, 1994, http://www.monochrom.at/turingtrainterminal/Chalcraft.pdf
- says: One train runs on track with two kinds of points. A lazy point sends the train to the branch it last came from. A sprung point always sends it to the same branch. Every finite layout settles. Then the used sprung points form roundabouts, and each lazy point is used both ways on both branches. So no finite layout sends successive trains to two exits in turn. An infinite layout of the same two kinds simulates every Turing machine. Sprung points can replace bridges, so the layout can be flat.
- read: full
- gives: Beyond `push_switch_tracks`, which covers lazy points on finite track: sprung points do not help either, the missing behaviour is an alternating exit, and infinite track is universal.
- limits: One train. The Turing machine needs infinitely many points and slows down when it reuses the same piece of tape. That random points do not help is only conjectured.
- use: Do not try to make a marble alternate between two exits with points that only remember or only spring back. Add a part that alternates. A layout of the two weak kinds can still be a puzzle of predicting the final loop.
- for: M limit
- where: research/background/complexity.md

### wandering_tokens
- cite: Peper, Lee, Carmona, Cortadella, Morita, Brownian circuits: fundamentals, ACM Journal on Emerging Technologies in Computing Systems 9(1), 2013, https://doi.org/10.1145/2422094.2422097; Utsumi, Join gate with memory in token-conserving Brownian circuits, Physical Review E 113, 2026, https://arxiv.org/abs/2505.12390
- says: Tokens move along wires and may wander back as well as forward. The first paper states that a part which does little with forward motion alone becomes universal once tokens may wander, and that wandering resolves deadlocks. The second lists a usual set of three parts: a three-way junction, a join that two tokens pass only together, and a one-way ratchet. Without the join the tokens move independently and compute nothing useful.
- read: abstract for the first, introduction for the second
- gives: A sign that a player who may always back up can use simpler parts than a machine that only runs forward.
- limits: The full proofs were not seen. Random motion says nothing about the number of moves. A path that exists may be very long.
- use: Look for a small set of plate contacts that act as the join: two sliders pass a place only together. Junctions are then plain forks in a track. Test the set with the solver before drawing parts.
- for: M example
- where: research/universal/compact_machine_prior.md

### token_circuits
- cite: Patra, Fussell, A framework for conservative and delay-insensitive computing, University of Texas at Austin technical report TR-95-10, 1995, https://www.cs.utexas.edu/ftp/techreports/tr95-10.pdf
- says: Signals are single tokens that may take any time to arrive. Four parts build every circuit of Keller's class: a fork, a merge, an arbiter that lets one token through first, and a triangle that answers a pair of tokens at the corner between them. No part can be left out. If tokens in and out differ by at most a constant, a merge, an arbiter and a triangle that returns two tokens suffice, so no token is ever copied.
- read: theorems
- gives: Three part kinds for machines whose loose pieces are never copied and may travel at any speed.
- limits: The minimality of the four parts is quoted from an earlier paper of the authors. None is claimed for the three. The construction keeps a store of spare tokens. The surroundings must sometimes wait for an answer. The merge cannot be run backwards.
- use: Design one triangle plate for two marbles and join copies by plain tracks with merges. The speed of each marble does not matter. Stops must still keep the player from sending a marble too early or backwards.
- for: M example
- where: research/universal/compact_machine_prior.md

### two_counter_rules
- cite: Dudenhefner, Certified decision procedures for two-counter machines, FSCD 2022, LIPIcs 228, 16, https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf
- says: A program changes two counters. It may add one, or subtract one and jump, where a zero counter just moves on to the next line. Halting is undecidable (Theorem 6). If each configuration has at most one predecessor, halting is decidable (Theorem 21), in polynomial time (Remark 22). Halting is also decidable if the jump happens only when the subtraction fails and no free jump exists, even with an instruction that sets a counter to zero (Remark 1). The decision procedures are checked in Coq.
- read: theorems
- gives: A sharp border between two nearly equal rule sets, one too weak and one that does everything.
- limits: Richer instructions with separate tests and jumps do give a universal two-counter machine with unique predecessors (Morita 1996, cited there).
- use: For a machine with two long sliders as counters, print the jump on a successful step down. If every position should have only one way back, add separate tests for zero and free jumps, since this small rule set is then too weak.
- for: M limit
- where: research/gates/two_passages.md

### turning_ants
- cite: Maldonado, Gajardo, Hellouin de Menibus, Moreira, Nontrivial turmites are Turing-universal, Journal of Cellular Automata 13, 2018, 373-392, https://arxiv.org/abs/1702.05547
- says: One ant walks on a square grid whose cells each show one of n symbols. The ant turns left or right as a fixed rule assigns to the symbol, and the symbol advances by one in a cycle. If the rule contains both turns, the ant simulates every Turing machine from a periodic board changed in finitely many cells (Theorem 3.1). From finitely many marked cells, whether it visits a cell before time t is P-complete, with cost measured in t (Proposition 4.1). If all turns agree, it just circles four cells.
- read: theorems
- gives: A complete split of a whole family of one-piece machines. Two symbols and one walker are already enough.
- limits: Universality needs an infinite board filled with a repeating pattern. Whether Langton's ant ends in the same repeating march from every finite set of marked cells is open.
- use: A board of equal two-sided tiles and one walker that turns and flips makes a prediction puzzle with one rule. Choose the start pattern so that the walker reaches a marked exit.
- for: M example
- where: research/background/complexity.md

### reversible_machine_sizes
- cite: Yokoyama, On small universal reversible Turing machines, 2026 (preprint), https://arxiv.org/abs/2611.00153
- says: A Turing machine is reversible if each configuration has at most one predecessor. Universal ones exist with 3 states and 600 symbols, 4 and 38, 8 and 21, 9 and 8, 10 and 7, 17 and 5, 24 and 4, 32 and 3, and 85 and 2 (Theorem 8). With at most two states halting is decidable on tapes with finitely many marks, for any number of symbols (Theorem 9), so none is universal (Corollary 10). Three states with two symbols also fail under the strict definition of the paper (Theorem 12).
- read: theorems
- gives: Sizes for one carriage over a row of dials, and a proof that a carriage with two positions is too weak.
- limits: Not yet reviewed. The author reports proofs in Lean. Halting states are not counted. Unbounded tape. Smallest sizes from three states on are open.
- use: If the universal puzzle is one carriage over equal dials with every step undoable, give the carriage at least three positions. On an unbounded row, ten positions and seven marks per dial are enough.
- for: M bound limit
- where: research/universal/universal_puzzle_prior.md

### two_letter_tags
- cite: Neary, Undecidability in binary tag systems and the Post correspondence problem for five pairs of words, STACS 2015, LIPIcs 30, 649-661, https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.649/LIPIcs.STACS.2015.649.pdf
- says: A row of letters is changed by one repeated step. Read the first letter, cut a fixed number of letters from the front, and add at the back the word that belongs to the letter read. Whether the row ever gets too short to cut is undecidable with only two letters (Theorem 6). One of the two rules is trivial: it puts back a single copy of the letter read.
- read: theorems
- gives: A universal machine with one queue, two kinds of beads and a single word to store.
- limits: The cut length and the word grow with the program, and the simulation is exponentially slow. The row has no length limit. Each step is forced and discards letters it did not read, so it cannot be undone from the row alone.
- use: A tube of beads in two colours, filled at one end and emptied at the other, needs one strip that holds the word and one fixed cut length. This is a compact source for a compiler if an overflow reservoir is allowed.
- for: M example
- where: research/universal/compact_machine_prior.md

### thick_wiring
- cite: Gromov and Guth, Generalizations of the Kolmogorov-Barzdin embedding estimates, Duke Math. J. 161 (2012) 2549-2603, https://arxiv.org/abs/1103.3423; Barrett and Hume with an appendix by Guth and Portnoy, Thick embeddings of graphs into symmetric spaces via coarse geometry, Trans. Amer. Math. Soc. 378 (2025) 885-909, https://arxiv.org/abs/2112.05305
- says: Every graph with N points and at most d links per point fits in space with unrelated points and links at distance at least 1, in diameter C N^(1/2) and volume C N^(3/2), C depending on d (Theorem 1.3 of Barrett and Hume). Random bipartite graphs of degree 6 with 2N points need volume c N^(3/2) with high probability (Theorem 1 of Gromov and Guth, after Kolmogorov and Barzdin). An expander in a box 10 by L by L needs volume of order N^2.
- read: theorems and the remark on flat blocks
- gives: A target for the size of a compact solid. The box of `plates_on_rods` grows like N^3 when pieces and rules both number about N. Fixed links alone need N^(3/2) at worst.
- limits: The links are fixed curves. Nothing says that sliding links, their windows and their walls pack as well. The constants are not given. The lower bounds are for random or expander patterns. Other patterns may fit in less.
- use: Before shrinking a machine, compare its volume with N^(3/2) in a block and N^2 in a flat tray. For expander patterns with separate links of fixed thickness no smaller order is possible.
- for: M bound
- where: research/universal/two_keys.md

### straight_bend_wiring
- cite: Eades, Symvonis, Whitesides, Three-dimensional orthogonal graph drawing algorithms, Discrete Applied Mathematics 103 (2000) 55-87, https://www.cs.mcgill.ca/~sue/papers/eades-sym-whi.pdf
- says: Every graph with n points and at most six links per point can be drawn on the cubic grid with disjoint links made of straight runs. With at most 7 bends per link the box is about 3 by 5 by 8 times the square root of n (Theorem 2). With at most 3 bends it is 3n by 3n by 3n (Theorem 6). Theorems 3 to 5 lie between. With at most four links per point, 3 bends and a box 2n by n+2 by 3 suffice (Theorem 7).
- read: theorems
- gives: An explicit recipe with constants that reaches the order N^(3/2) of `thick_wiring`, and a flat three-layer version.
- limits: A bent link does not slide. Each bend needs a joint or a second part.
- use: A router for channels, tubes or chains of short sliders. Each bend stands for one extra hidden part, so the theorems trade parts against volume.
- for: M cost
- where: research/universal/compact_compiler.md

### flat_board_cost
- cite: Bhatt and Leighton, A framework for solving VLSI graph layout problems, MIT report TR-305, also J. Comput. System Sci. 28 (1984), https://ftp.mirrorservice.org/sites/www.bitsavers.org/pdf/mit/lcs/tr/MIT-LCS-TR-0305.pdf; Ackerman, On topological graphs with at most four crossings per edge, Comput. Geom. 85 (2019), https://arxiv.org/abs/1509.01932
- says: Take N points with at most four links each, drawn on a grid. Split it in two repeatedly down to single points, cutting at most F/2^(i/2) links of each piece at step i. For the least such F the area is at least of order F^2, and O(F^2 log^2(N/F)) suffices, with O(F^2 log(N/F)) crossings. Crossings and points together number at least of order F^2. Any simple graph with n points and m links, m at least 6.95n, has at least m^3/(29 n^2) crossings in every plane drawing (Theorem 6 of Ackerman).
- read: theorems and model
- gives: Lower bounds for bridges and tray area that follow from the link pattern alone. They are close in kind to the cut bound of Thompson that the tilt notes cite.
- limits: The paper calls small F very hard to find in general. Unequal halves are allowed. The crossing bound says nothing for sparse patterns. A later abstract states the better constant 1/27.48 for m above 6.77n (https://arxiv.org/abs/2409.01733).
- use: Count pieces and contacts of a rule, then read off how many bridges a flat kit with one link per contact must have. If that is too many, go to a block or use relay parts.
- for: M bound cost
- where: research/tilt/tilt_bound.md

### simple_shape_relations
- cite: Cardinal and Yuditsky, Compact representation of semilinear and terrain-like graphs, ESA 2025, LIPIcs 351, 67:1-67:19, https://arxiv.org/abs/2507.00252
- says: Give each of n things a point in a space of fixed dimension. Let two be joined by a fixed yes-or-no formula in the signs of a fixed number of linear functions of the two points. Then the links are a union of complete two-sided blocks whose sizes add up to O(n polylog n) (Theorem 8), found in that time (Lemma 10). General graphs need order n^2/log n at worst (Theorem 1, after Chung, Erdos and Spencer, and Tuza).
- read: theorems
- gives: A smaller count than `fewer_contacts` when the exclusions come from flat-faced geometry. A block of a by b exclusions can be handled by one hidden two-place bar and a+b contacts.
- limits: The constants and the power of the logarithm grow with the dimension and the number of linear functions. Layout is not treated.
- use: Cut the studs of a large pair board whose exclusions follow a geometric pattern. In reverse, parts of finitely many flat-faced shapes that only slide have cheap clash patterns, so most rules on many pieces need more shapes or more parts.
- for: M bound cost
- where: research/bars/weave_board.md

### relations_from_few_numbers
- cite: Sauermann, On the speed of algebraically defined graph classes, Advances in Mathematics, 2021, https://arxiv.org/abs/1908.11575
- says: Describe each of n labelled parts by d real numbers, and let the relation of two parts be a fixed function of the signs of fixed polynomials in their numbers. For fixed d and fixed polynomials at most n^((1+o(1))dn) relations arise (Theorem 1.2, from Warren's bound). The count is reached when the allowed region is open and given by polynomials and a third part can tell any two apart strictly (Theorem 1.5).
- read: theorems
- gives: Most relations on n parts do not come from one fixed family of parts with d settings each, once n is large, because there are 2^(n(n-1)/2) relations.
- limits: A count only. It names no relation that fails, and it does not cover hidden parts.
- use: A quick no for any plan that encodes every pair rule by the place, size and angle of one standard part per piece. Add hidden parts, or let the detail of a part grow with n.
- for: M limit bound
- where: research/universal/hole_free_bars.md

### convex_shadow_limit
- cite: Fiorini, Massar, Pokutta, Tiwary, de Wolf, Exponential lower bounds for polytopes in combinatorial optimization, J. ACM 62 (2015), https://arxiv.org/abs/1111.0837; Goos, Jain, Watson, Extension complexity of independent set polytopes, SIAM J. Comput. 47 (2018) 241-269, https://arxiv.org/abs/1604.07062
- says: The fewest facets of a polytope that projects onto a given polytope of dimension at least 1 is the nonnegative rank of its slack matrix (Theorem 3, Yannakakis). It is at least the number of all-one rectangles needed to cover the nonzero entries (Theorem 4). For some graphs on n points the hull of all independent sets needs 2^(c n^(1/2)) facets (Theorem 10). The second paper gives an explicit family with few links per point that needs 2^(c n/log n) (its Theorem 1).
- read: theorems
- gives: A limit for machines without either-or contacts. If all contacts are linear and hold at once, the free space is convex. Hidden sliders then cannot show these hulls cheaply.
- limits: It is about the filled hull of the legal settings, not the settings alone. Pair studs are either-or contacts and play the same independent set rule with one stud per link.
- use: Do not try to compile rules with wedges and linear stops that all act at once. Plan for parts that pass on one side or the other of a stud.
- for: M limit
- where: research/universal/compact_compiler.md

### one_board_all_links
- cite: Alon and Capalbo, Optimal universal graphs with deterministic embedding, SODA 2008, https://web.math.princeton.edu/~nalon/PDFS/uopt2.pdf; Esperet, Joret, Morin, Sparse universal graphs for planarity, J. London Math. Soc. 108 (2023) 1333-1357, https://arxiv.org/abs/2010.05779
- says: For k at least 3 one explicit graph with at most c n points and c n^(2-2/k) links contains every graph on n points with at most k links per point, and a fast method finds the copy (Theorem 1.1 of Alon and Capalbo). The order of links is best possible. For planar graphs (1+o(1))n points and n^(1+o(1)) links suffice (Theorem 1 of Esperet, Joret and Morin). With n^(1+o(1)) points and links every planar graph appears with no extra links among its points (their Theorem 4).
- read: theorems
- gives: One board for a whole family of maps, with far fewer link places than the n(n-1)/2 of a full board.
- limits: The constants are not worked out. At small n a full board is likely better, as with the 28 posts for eight states in the one-plate note. Unused links must be blocked in the first two cases.
- use: A reusable board where each challenge tells which links to plug. For planar maps of the last kind a mask over the unused stations sets the challenge.
- for: M cost example
- where: research/bars/one_plate.md

### one_board_exact_links
- cite: Alon, Asymptotically optimal induced universal graphs, Geometric and Functional Analysis, 2017, https://web.math.princeton.edu/~nalon/PDFS/induniv1.pdf
- says: The smallest graph that contains every graph on k points with no extra links among the chosen points has (1+o(1)) 2^((k-1)/2) points (Theorem 1.1). Moon's count shows that at least 2^((k-1)/2) are needed. Similar sharp values hold for directed graphs, tournaments and two-sided graphs.
- read: theorem 1.1 and introduction
- gives: The exact price of a board on which the start position alone sets the puzzle and nothing is plugged. The price is exponential in the number of states.
- limits: The player has to stay on the chosen stations. The proof uses random graphs and gives no small explicit board.
- use: Choose between settable posts, which grow like k^2, and a fixed board with a promise, which grows like 2^(k/2).
- for: M bound
- where: research/bars/one_plate.md

### marble_gates
- cite: Holroyd, Levine, Winkler, Abelian logic gates, Combinatorics, Probability and Computing 28 (2019) 388-422, https://arxiv.org/abs/1511.00422
- says: An abelian processor is a finite machine whose final state and output counts do not depend on the order of its inputs. Each is emulated by a finite feedback-free network of adders, splitters, topplers, delayers and presinks (Theorem 1.1). Bounded ones need no topplers (Theorem 1.2). Recurrent ones need only adders, splitters and topplers (Theorem 1.3). With feedback, adders, splitters and the toppler of size two make all larger topplers and the delayers (Proposition 1.4). The functions computed are exactly those that are zero at zero, never decrease, and are linear plus eventually periodic (Theorem 2.4).
- read: theorems
- gives: A complete parts list for marble machines in which the order of drops does not matter. A toppler of size two passes on every second marble. Two of them in parallel, set oppositely, make a flip-flop.
- limits: Some functions need a number of gates exponential in the number of inputs. Without feedback no finite list of recurrent parts is enough (Corollary 7.3). A splitter sends out two marbles for one, so a real machine needs a supply.
- use: Compile a counting rule into a marble board from five printed tiles, with feedback paths allowed. A rule that depends on the order of drops needs a part outside this list.
- for: M limit
- where: research/universal/mechanical_router.md

### determined_helpers
- cite: Lagerkvist, Nordh, On the Strength of Uniqueness Quantification in Primitive Positive Formulas, MFCS 2019, https://doi.org/10.4230/LIPIcs.MFCS.2019.36, https://arxiv.org/abs/1906.07031
- says: A rule is built from a fixed stock with helper variables. Each helper must be determined by the other variables, so the number of solutions stays the same. If only projections and constants preserve the stock, every rule it builds has such a form, for finitely many values (Theorem 13). For two values it is enough that preserving operations depend on one argument (17). The two-valued classes where it fails are listed completely (26): IE, IE0, IV, IV1 and the families IS01, IS11 with their bounded versions.
- read: theorems
- gives: Helpers without idle positions are possible for every strong enough stock. Counts and uniqueness then carry over from the rule to the parts.
- limits: The proof uses a number of helpers that can be exponential in the number of allowed settings. Settings are static, so nothing is said about moves or hidden loops.
- use: When hidden parts serve a rule, ask that each has one place per visible setting. Then a puzzle with one answer stays a puzzle with one answer after it is built. Test this by enumeration.
- for: M
- where: research/background/logic.md

### rules_without_helpers
- cite: Lagerkvist, Roy, Complexity of Inverse Constraint Problems and a Dichotomy for the Inverse Satisfiability Problem, Journal of Computer and System Sciences 117 (2021) 23-39, https://doi.org/10.1016/j.jcss.2020.10.004, author copy https://victorlagerkvist.github.io/assets/pdf/jcss2020.pdf
- says: Given a list of allowed settings and a fixed finite stock of two-valued rules, decide whether some combination of stock rules, with no helpers, allows exactly these settings. This is co-NP-complete if every operation that preserves the stock depends on one argument at most, and polynomial otherwise (Theorem 6). For more values it is co-NP-complete whenever only projections preserve the stock (25). The same holds for lists of colourings with k colours, for every k from 3 on (26).
- read: theorems
- gives: Deciding which rules a stock of contacts carves out without hidden parts is itself hard for strong stocks.
- limits: The input is the full list of settings, and equality of two variables may be used freely. Small cases can still be tested directly. With helpers the two-valued question is tractable, as the paper recalls.
- use: To test a rule on a few switches, join all stock contacts that the allowed settings satisfy and see whether any extra setting survives. An extra setting proves that a hidden part or a new contact shape is needed.
- for: M limit
- where: research/background/logic.md

### one_token_any_nimber
- cite: Burke, Ferland, Teng, Nimber-Preserving Reduction: Game Secrets and Homomorphic Sprague-Grundy Theorem, FUN 2022, and Theoretical Computer Science 1005 (2024), 114636, theorem numbers from the preprint https://arxiv.org/abs/2109.05622
- says: Consider games where both players have the same moves, play lasts polynomially many turns, and the last mover wins. Every position of such a game maps in polynomial time to a position with the same Grundy value in Generalized Geography. That is one token on a directed graph whose used places are removed (Theorem 3.1). The value of two games played side by side is also the value of one such board, built in polynomial time (Theorem 4.1). Not every PSPACE-complete game can do this, since some have only bounded values (Proposition 1.1).
- read: theorems
- gives: One walking token is a common form for the Grundy values of all such games, including how they combine with other games.
- limits: The value is kept, not the tree of plays. Games with different moves for the two players are left open.
- use: Build one board type with one-way passages and single-use places, then compile other last-mover games onto it. Two games can share one board and one token with the same winner.
- for: M A example
- where: research/background/games.md

### coloured_tile_values
- cite: Suetsugu, Discovering a new universal partizan ruleset, preprint, 2022, https://arxiv.org/abs/2201.06069 and Suetsugu, Universal partisan rulesets and a universal partisan dicotic ruleset, International Journal of Game Theory 53 (2024), 1385 to 1406, https://arxiv.org/abs/2301.05497 and Hanaka, Kiya, Ono, Suetsugu, Yoshiwatari, Computational complexity of Turning Tiles, International Journal of Game Theory 53 (2024), 1211 to 1222, https://arxiv.org/abs/2310.01983
- says: A piece slides in a straight line over tiles of the mover's colour. The tiles it passes turn black and are closed. The last mover wins. Every value of a finite loop-free game for two players with different moves occurs on such a board, even with one piece (first paper, Theorem 1). The same holds for rooms whose doors are painted on each side, where a room closes when left (second paper, Theorem 6). Finding the winner is PSPACE-complete with one piece (third paper, Theorem 3.1).
- read: theorems
- gives: A very small rule set that reaches every value of this kind of game, with a form made of rooms and doors.
- limits: Equal value is not the same tree of plays. No bound on board size is given. The first paper is a preprint. Theorem numbers of the other two are from their preprints.
- use: Make a tray of flip tiles in two colours and one sliding piece. Any finite loop-free last-mover game has a position of equal value on a large enough tray.
- for: A example limit
- where: research/background/games.md

### opponent_memory_lift
- cite: Bouyer, Le Roux, Oualhadj, Randour, Vandenhove, Games Where You Can Play Optimally with Arena-Independent Finite Memory, Logical Methods in Computer Science 18(1) (2022), paper 11, https://arxiv.org/abs/2001.03894 and Gimbert, Zielonka, Games Where You Can Play Optimally Without Any Memory, CONCUR 2005, https://link.springer.com/doi/10.1007/11539452_33
- says: Two players take turns on a finite graph with coloured edges and see everything. A fixed preference ranks the infinite colour sequences. Suppose each player, when alone, can play best on every graph with one fixed finite memory that reads only colours. Then both play best in every two-player graph with the product of the two memories (first paper, Corollary 3.9). If no memory is needed alone, none is needed together (second paper, Corollary 7).
- read: theorems, secondary for the second paper
- gives: To bound the memory of a perfect opponent, only the two one-player cases must be checked.
- limits: The memory must not depend on the graph. The first paper shows that the lift fails without this condition.
- use: For a goal that passes the test, a mechanical opponent needs a table of positions and one dial that turns with the colours. The table grows with the board, the dial does not.
- for: M A bound
- where: research/background/games.md

### opened_by_any_k
- cite: Dreier, Dumas, Lafourcade, Robert, Optimal Threshold Padlock Systems, J. Computer Security 30(5), 2022, 655-688, https://doi.org/10.3233/JCS-210065, https://arxiv.org/abs/2004.11552
- says: A box opens exactly when at least k of n people act. A sliding bar held by n equal removable blocks does this (Algorithm 1). If people share keys to common locks, no key set contains another for k at least 2 (Lemma 6). For k = 2 the least number of locks is the least t with C(t, ⌊t/2⌋) at least n (Corollary 12). In general at least min(n, k(k+1)/2) are needed (Theorem 20). Any normal form of and and or without negation on m variables needs only m locks (Proposition 13).
- read: theorems
- gives: One moving part that counts, and a build for every monotone rule, with lower bounds on the number of parts.
- limits: The bar must overlap its catch by more than k - 1 and at most k blocks. So the play summed over all blocks must stay below one block. No exact lock count for shared keys at general k and n.
- use: A toy bar that slides free once any three of six blocks are out. It replaces a gate for each of the twenty triples. Proposition 13 supplies and-or rules by chains through latches.
- for: M bound example
- where: research/background/logic.md

### heavy_weights
- cite: Håstad, On the size of weights for threshold gates, SIAM J. Discrete Math. 7(3), 1994, 484-492, https://doi.org/10.1137/S0895480192235878, https://www.csc.kth.se/~johanh/threshweights.pdf
- says: A threshold rule on n inputs of value 1 or -1 answers by the sign of a weighted sum. Integer weights of size 2^-n (n+1)^((n+1)/2) always suffice (Theorem 3.2). For n a power of 2 and at least 8, one explicit rule needs every weight to be at least (1/(2n)) e^(-4 n^b) 2^((n log n)/2 - n), where b = log2(3/2) and log is to base 2 (Theorem 2.10).
- read: theorems
- gives: A limit on replacing logic by one balance or one adding bar. Some rules that a balance can express need weights that grow faster than any fixed power c^n.
- limits: A worst case. Counting rules such as any k of n need only equal weights. Splitting a rule over several bars is not covered.
- use: Before joining many parts to one adding lever or bar, compute the least integer weights. They fix the ratio of the largest to the smallest step, and so the tolerance. If the ratio is too large, use several small gates.
- for: M T bound limit
- where: research/background/logic.md

### cover_free_keys
- cite: Wei, On Cover-Free Families, survey, 2023 preprint, https://arxiv.org/abs/2303.17524
- says: A family of sets is r-cover-free when no set lies inside the union of r others. For r at least 2, T such sets need at least c (r^2 / log r) log T points for a constant c (Theorem 2.4). If every set has k points and t = ⌈k/r⌉, then T is at most C(N,t)/C(k-1,t-1) on N points (Theorem 2.3). For a prime power q and N at most q + 1, Reed-Solomon codes give such families on qN points (Theorem 3.10).
- read: theorems
- gives: Plates whose joined outline names them. For up to r plates stacked together, the plates used are exactly those whose notches all lie in the union.
- limits: Only unions are read, not order or count. The gap between the bounds and the constructions stays open in general.
- use: Code plates by the holes they block and read the stack by one row of feelers. No r wrong plates together can imitate the missing one, which rules out false solutions in a stacking puzzle.
- for: bound O
- where: research/background/information.md

### parts_without_hiding
- cite: Klavžar, Peterin, Characterizing subgraphs of Hamming graphs, J. Graph Theory 49, 2005, 302-312, https://doi.org/10.1002/jgt.20084 and Milanič, Muršič, Mydlarz, Induced Embeddings into Hamming Graphs, MFCS 2017, 28:1-28:15, https://doi.org/10.4230/LIPIcs.MFCS.2017.28
- says: Give each position its own setting of d parts, two positions sharing a move exactly when one part differs. A connected graph allows this exactly when its moves take d labels so that each triangle has one label and, for any two positions without a common move, two labels occur on every induced path between them (Theorems 3.3 and 4). Two parts suffice exactly for line graphs of bipartite graphs (Theorem 1). A ring of five never works (Theorem 2). For each fixed d from 3 on, deciding is NP-complete (Theorem 9).
- read: theorems, with Theorem 3.3 as the second paper states it
- gives: An exact test for puzzles where nothing is hidden, one part moves at a time and every such step between legal settings is allowed. Finding the fewest parts is hard in general.
- limits: A part may jump between any two of its places. Bars that must pass the places between form a smaller class, which these theorems do not settle. No shapes.
- use: Test a wanted map of moves before adding hidden pieces. The fewest parts can be found in linear time for trees, chordal graphs and all graphs without induced houses, dominoes or rings of five or more (Theorem 16).
- for: M limit
- where: research/universal/universal_puzzle_prior.md research/background/reconfiguration.md

### hidden_switch_price
- cite: Wood, Clique minors in Cartesian products of graphs, section 8, https://arxiv.org/abs/0711.1189, reporting Kotlov, Minors and strong products, European J. Combin. 22, 2001, 511-512
- says: The d-cube can be cut into connected blocks, every two of them touching, with at least 2^((d+1)/2) blocks for d odd and 3 times 2^((d-2)/2) for d even. No such family has more than 5/2 + sqrt(2^d (d-3) + 25/4) blocks.
- read: theorems, as Wood reports them
- gives: Our reading, for two-place switches flipped one at a time: with every move allowed among N positions, N at least 2, 2 ceil(log2 N) - 1 switches suffice without rules. About 2 log2 N - log2 log2 N are necessary, rules or not. Eight positions need exactly five.
- limits: Only the puzzle with every move allowed. Each position is a connected set of settings. Forbidding a move may need rules or more switches. Logic only. Huffman studied the memory of switching circuits in 1955. We have not compared his counts.
- use: Build five toggles whose reading can go from any of eight values to any other in one visible change. Some flips in between leave the reading alone. `clique_box` spends a switch per pair because it serves every undoable puzzle on N positions.
- for: M bound cost
- where: research/universal/universal_puzzle_prior.md

### too_many_moves
- cite: Squier, Torrence, Vogt, The number of edges in a subgraph of a Hamming graph, Applied Mathematics Letters 14, 2001, 701-705, https://doi.org/10.1016/s0893-9659(01)80030-6
- says: Take n settings of any number of parts, each with at most p places. At most (p-1)/2 times n log_p n pairs of them differ in exactly one part. Equality holds exactly when the settings are all those of some parts with p places each.
- read: abstract, with the inequality rechecked by hand
- gives: A quick count that can show one visible part moving at a time is not enough. With two-place parts, eight positions carry at most 12 moves.
- limits: A graph below the bound can still fail. `parts_without_hiding` is the exact test.
- use: Count moves and positions of a wanted puzzle first. If there are more moves than the bound, add a hidden part, allow more places, or let one move shift several parts.
- for: M bound
- where: research/universal/universal_puzzle_prior.md

### split_into_two_parts
- cite: Hellmuth, On the complexity of recognizing S-composite and S-prime graphs, Discrete Applied Mathematics 161, 2013, 1006-1013, https://arxiv.org/abs/1205.0991
- says: A connected graph sits inside a product of two graphs, neither of which contains it alone, exactly when its positions take between 2 and n-1 colours so that every path whose steps all change colour has ends of different colours (Theorem 1.1, from Klavžar, Lipovec and Petkovšek). Deciding this is NP-complete (Theorem 2.12). Complete graphs, and complete bipartite graphs with sides at least 2 and 3, never split.
- read: theorems
- gives: The test for two visible parts when rules may also block a step between two legal settings. Even the first split of a state graph is hard to find in general.
- limits: The product may have settings and steps that the puzzle forbids. A graph that is a full product can be factored in linear time (cited there).
- use: Look for a colouring by hand in small state graphs. One part shows the colour. The other shows the cluster of positions joined by colour-changing moves. If no colouring exists, use hidden parts.
- for: M limit
- where: research/background/reconfiguration.md research/universal/universal_puzzle_prior.md

### independent_factors
- cite: Devillers, Articulations and products of transition systems and their applications to Petri net synthesis, Fundamenta Informaticae 183, 2021, https://arxiv.org/abs/2111.00202
- says: Let the named moves of a finite deterministic state graph fall into two groups, with every state reachable from the start. Suppose each move of one group and each move of the other always complete a square, whichever two sides are present, backward sides included. Then the graph is the state graph of a Petri net exactly when both graphs reached by one group alone are, and it is their product (Theorem 3.12).
- read: theorems
- gives: A test on pairs of moves that finds independent parts. Two moves that fail the square test stay together, and the resulting classes are the finest split (Definition 3.13).
- limits: The product conclusion is proved for state graphs of Petri nets. The moves must already have names that fit the split.
- use: Before drawing bars for a large state graph, join any two moves that miss a square. Each class becomes a separate mechanism and can be designed alone.
- for: M cost
- where: research/background/reconfiguration.md research/background/synthesis.md

### counters_as_parts
- cite: Tredup, The complexity of synthesis of b-bounded Petri nets, Fundamenta Informaticae 183, 2021, 125-167, https://arxiv.org/abs/2106.15256
- says: Each part is a counter from 0 to b. Each named move needs fixed amounts in the counters, removes them and adds fixed amounts. For every fixed b from 1 on, deciding whether such parts have exactly a given state graph is NP-complete, even when the graph is one line of moves (Theorem 4.1). It is polynomial if each move, at each counter, either needs one exact value or adds modulo b+1 (Corollary 5.17). Adding modulo b+1 but keeping the "at least" tests stays NP-complete for b from 2 on.
- read: theorems and the introduction
- gives: Fixing the number of stops on each bar makes the search for bars hard. With the number of stops left free it is polynomial (cited there from Badouel, Bernardinello and Darondeau).
- limits: The names of the moves are given. The number of counters is not minimized. No shapes.
- use: When turning a named state graph into sliding bars with numbered stops, let the solver choose how many stops. Or fix the stops and allow two kinds of contact only: a lug that meets one exact notch, and a free turn on a dial that wraps round.
- for: M limit
- where: research/background/synthesis.md research/background/complexity.md

### parts_from_state_graph
- cite: Stefanescu, Automatic Synthesis of Distributed Transition Systems, thesis, Universität Stuttgart, 2006, https://elib.uni-stuttgart.de/server/api/core/bitstreams/efcc0d01-320f-4ed5-89fc-f67849221723/content
- says: A finite reachable state graph has named moves, each with the parts it involves. Up to renaming states it is a synchronous product of parts exactly when each part has an equivalence on states such that a move keeps the class of every uninvolved part, all classes together determine the state, and a move that each involved part allows is allowed, with matching results (Theorem 3.26). With deterministic moves the least such equivalences suffice (Theorem 3.29) and the test is polynomial (Proposition 4.9). Without determinism it is NP-complete, even without cycles (Theorem 4.3).
- read: theorems, in the thesis only. Theorems 3.26 and 3.29 are older, by Castellani, Mukund, Thiagarajan and by Morin
- gives: An exact test for building a wanted state graph from given parts, with the parts as output. Each part is the graph of classes.
- limits: Which parts a move involves is given in advance. Choosing that assignment well is not solved. Shapes are not treated.
- use: Before drawing solids, name the moves and say which bars each one pushes. The test returns the track of every bar, or two states the bars cannot tell apart, or a state where they would allow an unwanted move.
- for: M A cost
- where: research/background/reconfiguration.md research/universal/universal_puzzle_prior.md

### nets_are_special
- cite: Chalopin, Chepoi, 1-safe Petri nets and special cube complexes: equivalence and applications, ACM Trans. Comput. Logic 20(3), 2019, https://arxiv.org/abs/1810.03395
- says: A finite cube complex with two-sided walls is special exactly when its edges, directed consistently across squares, can be lettered so that equal letters never leave or enter one vertex twice, opposite edges agree, and two edges at a vertex span a square exactly when their letters are independent (Theorem 7.5). The reachable states of a finite 1-safe Petri net form such a complex (Theorem 8.2). Conversely, for a finite special complex, the part of its universal cover ahead of any vertex is the unfolding of a finite net (Proposition 8.5).
- read: theorems
- gives: A labelling test for `special_cubes` that reads only edges and squares, and a translation between special complexes and systems of two-state places with moves that claim and release them.
- limits: The converse matches the tree of one-way plays, not the finite state graph. Nothing about shapes.
- use: Letter the moves of a wanted state graph this way. Each letter is one kind of move, each place a slot that is full or empty. If no lettering exists, no such slot system has exactly these states and squares.
- for: M A
- where: research/background/reconfiguration.md research/universal/curvature_rule.md

### state_complex_gaps
- cite: Peterson, State complexes and special cube complexes, Topology Proceedings 45, 2015, https://topology.nipissingu.ca/tp/reprints/v45/tp45007.pdf
- says: State complexes of local moves are nonpositively curved and A-special (Theorems 3.2 and 3.9, from Ghrist and Peterson), but three explicit A-special square complexes are not state complexes (Theorem 4.1). One is two squares glued at all four corners with a half twist, and no state complex contains it (Lemma 4.11). Finite products of state complexes are state complexes (Theorem 4.8). Locally convex subcomplexes and finite covers of state complexes can fail to be (Proposition 4.10, Theorem 4.13).
- read: theorems, and the proofs of 4.1 and 4.10
- gives: Narrows which complexes occur in `state_complexes`. Being special is necessary for local moves without hidden state, but not sufficient.
- limits: Gives no criterion for which special complexes are state complexes. Whether every special complex has a finite cover that is one is left open. The three examples do have such covers.
- use: Small test cases for any compiler from state graphs to local moves without hidden state. Forbidding some states of a good machine can leave a graph that no such system gives.
- for: M limit example
- where: research/background/topology.md research/universal/curvature_rule.md

### unique_independent_parts
- cite: Balabonski, Haucourt, A geometric approach to the problem of unique decomposition of processes, CONCUR 2010, LNCS, https://arxiv.org/abs/1004.2780
- says: Nonempty sets of words of equal length, taken up to reordering the coordinates, factor uniquely, up to order, into sets that are not products (Theorem 1). The same holds for finite unions of boxes in any number of dimensions (Theorem 2). A group of coordinates splits off exactly when the allowed completions are the same for every allowed setting of the group (section 4.1). The algorithm given there tries groups of coordinates and is exponential in their number.
- read: theorems and the algorithm
- gives: A puzzle given by its legal settings has one finest split into independent groups of coordinates.
- limits: The coordinates are given. It does not find a split that needs new coordinates, and it reads only the set of settings, not the moves between them.
- use: Run it on the legal poses of a generated kit. If there is more than one group and no move needs two groups at once, the box holds several separate puzzles. Reject it or add a link.
- for: M cost
- where: research/background/reconfiguration.md

### tree_product_limits
- cite: Chepoi, Hagen, On embeddings of CAT(0) cube complexes into products of trees via colouring their hyperplanes, J. Combin. Theory B 103, 2013, with a corrigendum in volume 179, 2026, both in https://arxiv.org/abs/1107.0863
- says: The fewest trees whose product holds the graph of a CAT(0) cube complex at exact distances equal the chromatic number of its graph of crossing walls. In dimension 2, with degrees at most D and no 5-cycle in the link of a vertex, a constant times D^26 trees suffice (Theorem A of the corrigendum). The original Theorem 1 omits the 5-cycle condition and is incorrect as stated. Some finite complexes of one fixed maximum degree need arbitrarily many trees (Theorem 2).
- read: theorems and the correction
- gives: Counts branched tracks for `tree_products` beyond squaregraphs. A bound on the moves at every state does not bound the number of branched tracks.
- limits: The bound is far from practical sizes. Deciding whether k trees suffice is NP-complete already for k = 3 in dimension 2 (cited there).
- use: To show a median state graph with few branched bars, colour its walls so that crossing walls differ. Each colour is one branched track.
- for: M A cost bound
- where: research/universal/branched_tracks.md research/background/reconfiguration.md

### checkable_gizmos
- cite: MIT Hardness Group (Brunner, Chung, Demaine, Diomidova, Hendrickson, Lynch), Pushing Blocks without Fixed Walls via Checkable Gizmos: Push-1 is PSPACE-Complete, preprint, 2025, revised 2026, https://arxiv.org/abs/2508.19759
- says: Add a single-use opening and a single-use closing with two separate paths to any part. Then the walker can be forced to end with any chosen list of walks through that part, without new crossings (Theorem 3.3). So "leave every part in its stated position" becomes "reach the exit". Theorem 4.4 turns reconfiguration of edge directions into such a walk, for vertex rules that more incoming edges never break. In the plane it also needs a crossing part. Push-1 without fixed blocks is PSPACE-complete (6.1).
- read: theorems
- gives: Stronger than `checkable_gadgets`: a misused part need not stay broken for the final check to work. A goal about all parts becomes a goal about one place.
- limits: One walker. The check uses up its single-use parts, so a physical version needs a reset. Push-*, where any number of blocks may be pushed, stays open between NP and PSPACE without fixed blocks.
- use: In a maze with settable modules, let the last stretch of track pass a feeler at every module. A wrong setting blocks the exit, so the win is one visible event.
- for: M limit
- where: research/background/complexity.md

### planar_orientation_gadgets
- cite: MIT Hardness Group (Abel, Demaine, Diomidova, Li, Zhou), Planar Graph Orientation Frameworks, Applied to KPlumber and Polyomino Tiling, preprint, March 2026, https://arxiv.org/abs/2603.03488
- says: Direct every edge of a graph so that each vertex has an allowed number of incoming edges. With fixed edges available this is NP-hard, except when all vertices are bijunctive, all are affine, or no gap between neighbouring allowed numbers exceeds 2 (Theorem 3.12). The plane adds two easy cases: the gaps have greatest common divisor at least 5, and apart from fixed edges every vertex is all-or-none or exactly-one, or every vertex is all-or-none or all-but-one (3.16). Lemma 3.13 lists vertex sets that make a crossing, such as exactly-one-of-three with all-or-none-of-three.
- read: theorems
- gives: A table of which small joints make a flat static board hard. One case: exact cover in the plane by sets of size k is NP-hard for k = 3 and 4 and easy for every other k (Corollary 3.18).
- limits: Static settings only, not motion between them. A vertex counts its incoming edges and cannot tell them apart.
- use: Treat a contact between two parts as an edge pushed one way or the other. For a one-layer board take joints from Lemma 3.13, which need no bridge. Avoid the easy families if the board should be hard.
- for: M limit
- where: research/background/logic.md

### abelian_networks
- cite: Bond, Levine, Abelian networks I. Foundations and examples, SIAM Journal on Discrete Mathematics, 2016, https://arxiv.org/abs/1309.3445
- says: Each part takes letters, changes state and sends letters on. Call it abelian if reordering its inputs changes neither its final state nor how many letters of each kind it sends. In a network of such parts, whether the run stops, the final state and the work at each place do not depend on order (Lemma 4.4, Theorem 4.6). No legal run does more work at any place than a run that finishes the job (Lemma 4.3). A network that always stops acts as one abelian part (Lemma 4.7).
- read: theorems
- gives: A test on single parts that fixes the outcome and the move count of the whole machine, whatever the player does first. Chip firing and rotor walks are special cases.
- limits: Parts must pass the swap test exactly. Order cannot carry a choice, so such a network alone is no puzzle of which move to make next.
- use: Build counters, carries and reset chains from parts that pass the swap test. Any order of pushes then ends in the same place after the same number of pushes, so that section needs no solver check of orders.
- for: M A cost
- where: research/universal/compact_machine_prior.md

### order_free_test
- cite: Gács, Deterministic computations whose history is independent of the order of asynchronous updating, 2001, https://arxiv.org/abs/cs/0101026
- says: Cells update one at a time in any order. Histories are invariant if the states each cell passes through depend only on the start. A rule is commutative exactly when its histories are invariant and updating one cell never stops another from changing (Theorem 1.6). Checking neighbouring pairs is enough for commutativity (Lemma 1.4). Any local rule can be simulated by a commutative one in which each cell also keeps its previous state and a counter modulo three (Theorem 3.1). Deciding invariance alone is undecidable in one dimension (Theorem 1.3).
- read: theorems
- gives: A way to run any step-by-step local rule without a shared clock. Each cell waits for neighbours that are a step behind, and reads the previous state of those a step ahead.
- limits: Each cell must show its old state as well as its new one. The paper builds no mechanism and does not treat a player who may move backward.
- use: Give each part a three-position ratchet wheel and a second slot showing its previous state. Let it move only when no neighbour lags. The parts can then be pushed in any order and the machine still follows its clocked rule.
- for: M A
- where: research/background/logic.md

### freezing_universality
- cite: Becker, Maldonado, Ollinger, Theyssier, Universality in freezing cellular automata, 2018, https://arxiv.org/abs/1805.00059
- says: In a freezing automaton a cell's state can only go down a fixed order, so it changes boundedly often. Some such rules simulate all others of their dimension: on the square grid with edge neighbours, five states and two changes per cell (Theorem 2); with edge and corner neighbours, four states and one change (Theorem 4); in space with face neighbours, two states and one change (Theorem 3). None exists in one dimension (Theorem 5), or on the square grid with edge neighbours and one change (Theorem 6).
- read: theorems
- gives: An exact line for boards of one-way parts. A flat board touching only across edges needs at least two changes per part, or corner contact, or depth.
- limits: Universal means simulating every freezing rule by blocks of cells, where a block's code may depend on its neighbours. All cells update together. No monotone freezing rule is universal in any dimension (Theorem 7).
- use: Plan one-way boards with tiles that drop twice, or stack a second layer where signals must cross. Do not look for a universal flat board whose tiles drop once and touch only across edges.
- for: M limit
- where: research/background/logic.md

### block_permutation_steps
- cite: Durand-Lose, Representing reversible cellular automata with reversible block cellular automata, DMTCS Proceedings AA, 2001, 145-154, https://dmtcs.episciences.org/2297
- says: Take any reversible cellular automaton of radius r in dimension d. One step of it equals d+1 rounds. In each round space is cut into cubes of side 3(d+1)r and the same permutation acts on every cube. The cuts are shifted by 0, 3r, up to 3dr (Theorem 7). Cells may hold a pair of states between rounds.
- read: theorems
- gives: Every reversible local rule splits into separate blocks that never interact within a round. On a flat board three rounds are enough.
- limits: The inverse rule must be known to build the permutation. The block permutation can be large, and the paper does not split it into simple motions.
- use: Cut the board into equal trays that each carry out one reversible rearrangement, then shift the cut and repeat. For a given reversible rule on a flat board, one tray design used in three offsets is enough.
- for: M
- where: research/background/manifestations.md

### lever_lock_algebra
- cite: Descubes, Étude sur les enclenchements, Revue générale des chemins de fer et des tramways, November 1898, https://jonroma.net/media/signaling/articles/rgcf/Revue%20ge%CC%81ne%CC%81rale%20des%20chemins%20de%20fer%20et%20des%20tramways.%20E%CC%81tude%20sur%20les%20enclenchements.%20DESCUBES.%201898-11.pdf ; Feit, A canonical partition of the primes of logic functions, preprint, 2013, https://arxiv.org/abs/1309.0029
- says: A lock between railway levers is written as a group of lever positions that cannot hold together. Fundamental theorem, credited to Bricka: if one group excludes a lever's normal position and another excludes its reversed position, the two groups together are forbidden. Descubes repeats this step until nothing new appears and reads off levers that can no longer move. Feit's Theorem 2.1, credited to Brown: a list of products holds all primes exactly when no product contains another and each such combination of two contains a listed product.
- read: full for the first, in a damaged scan without its last plate; theorems for the second
- gives: A hand method that finds every forbidden group implied by a list of pair and group locks, as long as each lever rests in one of two positions.
- limits: Descubes calls the method absolutely safe and reports that it found errors in tables made by experienced staff, but gives no completeness proof. Feit warns that the worst-case data can be enormous. A lever in mid stroke is a third case outside the two-valued theorem.
- use: Before building a set of blocking parts, close its list of forbidden groups. The closed list shows locks that follow from others and need no part, and levers that are stuck by mistake.
- for: M O example
- where: research/universal/levels.md

### loose_clockwork_machine
- cite: Bennett, The thermodynamics of computation, a review, International Journal of Theoretical Physics 21, 905-940, 1982, https://doi.org/10.1007/BF02084158
- says: Describes a Turing machine made of rigid, frictionless parts that fit loosely. Neighbours alone hold each part, which is grasped before it is unlocked and locked before it is let go. A bit is a block that stands up or down. To read it, the path splits in two and the bit closes one branch. Apart from that fork, the joint motion is one channel of finite width. The parts jiggle along it at random, and one weak spring gives a slight drift. The machine is taken to be logically reversible.
- read: full for the section on this machine
- gives: An early model of play as a corridor in the space of all placements, with slack allowed everywhere. The author compares it to a worn wooden cube puzzle.
- limits: A design with drawings. There are no dimensions, no tolerance bound and no proof that the parts cannot jam.
- use: Copy the handover rule, grasp then unlock, lock then release, and the split path for reading a bit, so that no stored part is ever free.
- for: M T example
- where: research/universal/compact_machine_prior.md

### two_outputs_without_clock
- cite: Manohar, Moses, Asynchronous signalling processes, IEEE ASYNC 2019, 68-75, https://doi.org/10.1109/ASYNC.2019.00018 ; author copy, https://csl.yale.edu/~rajit/ps/asyncsignal.pdf
- says: Modules are joined by wires of unknown delay, and a signal stays until it has been used. Theorem 3: if every module is a fork or has one output wire, then after some time each module receives a signal on every feedback input between two signals on its output, however complex it is inside. Theorem 4: modules with at most four inputs and two outputs, with forks, build a pipeline stage for every Boolean function. That construction uses two wires per bit and timing assumptions only inside a module.
- read: theorems
- gives: By analogy, a reason to expect that logic driven by hand in any order needs some parts with two exits. The paper does not treat mechanisms.
- limits: The model has signals and delays. It has no solid parts, and nothing in it is moved back by a player.
- use: When a player may move parts in any order, give each bit a track for yes and a track for no, and let the receiver block the next change until it has answered.
- for: M limit
- where: research/universal/lane_plate.md

### plate_relays_one_stroke
- cite: Rojas, The design principles of Konrad Zuse's mechanical computers, preprint, 2015, https://arxiv.org/abs/1603.02396
- says: Describes the basic part of Zuse's Z1. A control plate decides whether a driven plate carries a third plate along. Such relays in series give AND, side by side give OR, and a changed rest position gives NOT. A long AND is done in one stroke, while gates that feed one another need further strokes. A cycle has four strokes at right angles. A part set in one stroke returns two strokes later, and addition needs three.
- read: full
- gives: A working catalogue of flat sliding logic in which stroke order prevents conflicts, with depth counted in strokes.
- limits: History and design, with no theorem. Upright pins between plates could topple, and only the memories worked well.
- use: Put every condition that must hold together into one series of plates, so that one push tests them all. Zuse pushed a pin evenly with doubled plates. Short pins guided at both ends are our own advice.
- for: M T example
- where: research/universal/two_keys.md

### tape_of_loose_blocks
- cite: Shapiro, A mechanical Turing machine: blueprint for a biomolecular computer, Interface Focus 2, 497-503, 2012, https://doi.org/10.1098/rsfs.2011.0118
- says: A built plastic device of 18 by 29 by 9 cm works on a chain of symbol blocks. The player pushes a block that stands for one rule into a tunnel. Spring-loaded levers open the tunnel only if the block fits the present state and the next symbol. The new block pushes out the old rule block and the old symbol, and these form a second chain that records the whole run. All moves are made by hand.
- read: abstract and main sections
- gives: A hand-operated machine whose rules are loose pieces chosen by the player, with a physical record that makes the run reversible.
- limits: The author states that it is universal and gives no formal proof. The gates use springs, and the record grows with every step.
- use: Let the player choose the next rule block, and let solid gates refuse wrong ones. The pushed-out chain can serve as the proof that a solution was legal.
- for: M example
- where: research/universal/compact_machine_prior.md

### toppling_domino_circuits
- cite: Stevens, Computing with planar toppling domino arrangements, Unconventional Computation 2011, 224-233, https://doi.org/10.1007/978-3-642-21341-0_25 ; extended version, Natural Computing 11, 665-672, 2012, https://doi.org/10.1007/s11047-012-9341-x
- says: Domino circuits laid out on a flat floor without bridges can compute any combinational function. They need no timing and no fixed order of the inputs. The extended version uses only lines and forks, with two lines for each bit.
- read: abstract
- gives: Any fixed logic function in one flat layer with no crossing bridge, in a system where each part falls once.
- limits: Each circuit works once and must be set up again by hand. Falling needs gravity, so this is outside purely blocking parts.
- use: A source of flat layouts around a falling part such as `falling_latch`, or for a last stage that shows a win.
- for: example limit
- where: research/background/precedents.md

### springy_logic_cells
- cite: Ion, Wall, Kovacs, Baudisch, Digital mechanical metamaterials, CHI 2017, 977-988, https://doi.org/10.1145/3025453.3025624
- says: A block of cells passes a push from cell to cell. Each cell holds a spring with two rest positions that restores the strength of the push. Inputs move small blockers, and then one test push runs through the block and is stopped or let through. NOT, OR, NOR, NAND and AND are shown, and a door lock with a digit code was built from printed cells.
- read: full
- gives: A built remedy for lost motion in long chains, and the plan set the blockers first, then send one test push.
- limits: The springs must be loaded again before each new run, and the parts bend. A blocked push cannot be told from a machine at rest, so the output is no usable 0 for the next gate.
- use: Separate setting from testing. The player sets sliders freely, and one final push checks all rules at once.
- for: T example
- where: research/background/precedents.md

### jigsaw_equivalence
- cite: E. D. Demaine and M. L. Demaine, Jigsaw Puzzles, Edge Matching, and Polyomino Packing: Connections and Complexity, Graphs and Combinatorics 23 (Suppl.), 2007, 195-208, https://doi.org/10.1007/s00373-007-0713-4, author copy https://erikdemaine.org/papers/Jigsaw_GC/paper.pdf
- says: Edge matching, jigsaws and polyomino packing convert into each other. Unsigned matching with c colours and t tile types becomes signed matching with 2c+t colours and 4t types (Theorem 4). If every border colour occurs once, signed matching becomes a jigsaw in the same box (Theorem 5). A jigsaw with c pocket shapes in an x by y box becomes a packing of an xs by ys box, s = 4 + ceil(log2(c+1)) (Theorem 6). Packing converts back to unsigned matching (Theorem 7). Both kinds of matching are NP-complete (Theorem 3, Corollary 1).
- read: theorems and constructions
- gives: A jigsaw with many pocket shapes becomes plain pieces made of unit squares. The side of a piece grows with the logarithm of the number of pocket shapes.
- limits: The results concern finished placements. They do not say whether pieces can be slid or lifted into place.
- use: Write each pocket shape as a row of unit bumps and dents in the middle of a tile edge and keep the corners whole. This gives printable pieces without colours, and a packing solver can check them.
- for: M cost limit
- where: research/background/packing.md

### shape_only_rules
- cite: J. Stade, Two Tiling is Undecidable, preprint, 2025, version 2 of November 2026, https://arxiv.org/abs/2506.11628
- says: No algorithm decides whether two given polygons tile the plane by translations and rotations, with reflections forbidden (Theorem 1). The same holds for one tile with a list of which edges may touch (Theorem 2), and for four tiles moved by translation only (Theorem 3). Section 3.1 turns the list for the tile of the proof into bumps and dents and adds a small second tile, the staple. Allowed edges leave only holes that staples fill. Forbidden edges make two bumps overlap. Both versions tile the plane in the same cases (Lemma 18).
- read: theorems and Section 3
- gives: A pattern for turning a list of allowed neighbours into shape with one extra kind of piece. The list need not come from equal colours.
- limits: A preprint. The author's Lean proof of Theorem 2, https://github.com/JackStade/stick-tiling-lean, was not checked here. Lemma 18 covers the tile of the paper only. The plane is unbounded. One polygon without a list stays open.
- use: When the allowed pairs of a tray puzzle are not a colour match, give each edge a spot for every edge label and add identical staples. Forbidden neighbours then cannot close up. Check each new tile set separately.
- for: M limit
- where: research/background/packing.md

### one_tile_all
- cite: Demaine, Demaine, Fekete, Patitz, Schweller, Winslow, Woods, One Tile to Rule Them All: Simulating Any Turing Machine, Tile Assembly System, or Tiling System with a Single Puzzle Piece, ICALP 2014, https://arxiv.org/abs/1212.4756 and Doty, Lutz, Patitz, Schweller, Summers, Woods, The tile assembly model is intrinsically universal, FOCS 2012, https://arxiv.org/abs/1111.3097 and Demaine, Patitz, Rogers, Schweller, Summers, Woods, The two-handed tile assembly model is not intrinsically universal, https://arxiv.org/abs/1306.6710
- says: One fixed polygon that may turn and flip simulates every square tile system that grows from one tile at strength above 1. The starting cluster holds the program (Theorem 5.2 of the first). A single tile that may only shift makes its seed alone or grows without bound (Theorem 6.4). One set of square tiles simulates all systems that grow tile by tile (Theorem 3.1 of the second). When large clusters may join, no set simulates all (Theorem 3.1 of the third), but each fixed strength of at least 2 has a universal set (Theorem 4.1).
- read: theorems
- gives: A published case of one part for every rule, where rotation carries the symbol and the start carries the program. How parts join decides whether one set can serve all.
- limits: Growth by random arrival of unlimited copies with attraction between tiles, not a machine that a hand moves back and forth. The copies fit with tiny gaps.
- use: Give one molded part many roles by its angle. A kit then has one part file, and the challenge is the starting cluster.
- for: M A limit example
- where: research/universal/compact_machine_prior.md

### shape_only_tiles
- cite: Fekete, Hendricks, Patitz, Rogers, Schweller, Universal Computation with Arbitrary Polyomino Tiles in Non-Cooperative Self-Assembly, 2014, https://arxiv.org/abs/1408.3351 and Hader, Patitz, Geometric Tiles and Powers and Limitations of Geometric Hindrance in Self-Assembly, UCNC 2019, https://arxiv.org/abs/1903.05774
- says: One matching contact holds a tile, and tiles steer growth by blocking. For each polyomino P of at least 3 cells, tiles of shape P simulate every Turing machine (Theorem 5.1 of the first). Unit squares, or dominoes all pointing one way, cannot read a bit by blocking (Theorems 6.1 and 6.2), but any two distinct shapes compute (Theorem 7.2). In the second, any single-contact system with n glues and a symmetric matching rule is simulated by 2 glues and edge profiles of length 4n (Theorem 1). Blocking cannot replace two-sided support in general (Theorems 4 and 5).
- read: theorems
- gives: Three cells are the least size at which one repeated shape can read a bit by blocking. Any symmetric table of which parts mate becomes an edge profile of linear length.
- limits: In the first paper tiles of the same shape still differ in their glues. Growth only adds tiles and never undoes them.
- use: Try L or I pieces of three cells as small logic pieces in blocking puzzles. Use the profile of Theorem 1 as a first upper bound for edge length in comb designs.
- for: M limit bound
- where: research/puzzles/comb_fit.md

### printed_logic_gates
- cite: Song, Panas, Chizari, Shaw, Jackson, Hopkins, Pascall, Additively manufacturable micro-mechanical logic gates, Nature Communications 10, 882, 2019, https://pmc.ncbi.nlm.nih.gov/articles/PMC6382908/, and Serra-Garcia, Turing-complete mechanical processor via automated nonlinear system design, Physical Review E 100, 042202, 2019, https://arxiv.org/abs/1906.05846
- says: In the first paper a bit is which of two rest positions a buckled flexure holds. Designs are given for NOT, AND, OR, NAND and NOR, with no sliding joints and no reset between operations. A NAND about 250 mm wide was printed in ABS, and its measured input force agreed with simulation. One of about 25 mm was also printed. In the second paper one kind of gate made of masses, nonlinear springs and dampers is combined, in simulation only, into an 8-bit processor.
- read: first paper main text, second paper abstract and parts of the text
- gives: Evidence that one printed part can hold and combine bits by bending.
- limits: The flexures work only while squeezed by a fixed amount. No circuit of several gates was built, and the main text reports no wear test or test of one gate driving others. The second machine is a numerical model, sensitive to damping.
- use: Consider a bending two-position part as the latch in a relay, in place of a loose slider. Test a chain of two before relying on ten, since each stage must flip the next.
- for: M example
- where: research/background/physics.md research/background/embodiments.md

### slim_three_way_tables
- cite: De Loera, Onn, All linear and integer programs are slim 3-way transportation programs, SIAM J. Optim. 17 (2006) 806-821, https://doi.org/10.1137/040610623
- says: Take r by c by 3 tables of nonnegative numbers in which every line sum along all three axes is given. Every rational polytope {y ≥ 0, Ay = b} equals such a table polytope after erasing some coordinates. The match is one to one, keeps integer points, and is built in polynomial time (Theorem 1.1). Deciding whether an integer table with given line sums exists is NP-complete (Corollary 2.2). Depth three is the smallest possible.
- read: theorems
- gives: One fixed kind of clue, counts along lines in a block three layers deep, encodes every bounded system of linear equations in nonnegative whole numbers. Only the block size and the counts change.
- limits: Cells hold any nonnegative whole number, not only 0 or 1. The result concerns the set of solutions, not moves between them. The three color problem in `polyomino_from_counts` is the 0 or 1 case with every vertical sum 1.
- use: A block of stacks three layers deep with a count printed at the end of each line. One empty frame serves every rule set that fits its size.
- for: M word cost
- where: research/universal/universal_realization.md

### any_machine_as_graph
- cite: Liu, Teunisse, Korovin, Vermaire, Jin, Bense, van Hecke, Controlled pathways and sequential information processing in serially coupled mechanical hysterons, PNAS 121(22), 2024, https://doi.org/10.1073/pnas.2308414121
- says: A box rests at one input, and each letter is a push to its own height and back. For every finite machine there is an up and down response graph that plays it, with one resting state per machine state and a raised state for each state and letter. Independent snapping parts give only eight machines with two letters, of at most four states. Three snapping parts in a row, squeezed together, give 27, of at most five states (counts found by sampling).
- read: theorems and main text, not the supplement
- gives: As an abstract graph, every finite rule table fits one knob, moves that cannot be undone included. Turning the graph into real snapping parts is a separate step.
- limits: Parts for the graph are given only for one letter. Every machine is left open. Four small graphs were built. The paper counts N times L graph states, but a two-state toggle with one letter needs four. By our count N(L + 1) always suffice.
- use: Treat each push depth of a one-knob lock as a letter and write its rule table. Give the states up and down labels, then test them with `response_graphs` before shaping a beam.
- for: M word limit example
- where: research/universal/compact_compiler.md research/travel/lever_prior.md

### beam_stroke_counter
- cite: Kwakernaak, van Hecke, Counting and sequential information processing in mechanical metamaterials, Physical Review Letters 130, 268204 (2023), https://arxiv.org/abs/2302.06947
- says: Experiment. A soft strip of eleven cells with bending beams is pressed between two heights. Each stroke copies a bent cell one place further, so the strip counts strokes up to its length and then stays full. With cells tuned to different depths, several strips read together single out one chosen order of three stroke depths among all strings of three.
- read: abstract and main text
- gives: A working counter with no sliding parts, where the count is visible as a row of bent beams.
- limits: No theorem says which stroke orders can be told apart. A longer string can fool some sets of strips. Letting the strip relax far enough clears the count.
- use: A lock that opens after k squeezes or after strokes of the right depths in the right order. Two stops keep the strokes in range, and full release is the reset.
- for: word example C
- where: research/travel/lever_prior.md

## Solution graphs and counts of moves

### clique_reconfiguration
- cite: Ito, Ono, Otachi, Reconfiguration of cliques in a graph, https://arxiv.org/abs/1412.3976
- says: Cliques that change by adding or removing one vertex form the simplex graph. Sliding one token at a time is the same problem with every distance halved (Theorem 1).
- read: theorems
- gives: With `solution_graphs` it gives `clique_box`: the cliques of any graph are a machine with short rules that plays exactly that graph. The paper does not say this.
- use: Start from the cliques when one box has to serve every puzzle on a given number of positions.
- for: M bound
- where: research/universal/universal_puzzle_prior.md

### contracted_solutions
- cite: Bonsma, Paulusma, Using contracted solution graphs for solving reconfiguration problems, https://arxiv.org/abs/1509.06357
- says: Solutions that agree on a chosen part and are connected are merged into one point. Small graphs of this kind are passed along a tree of the instance to decide reachability.
- read: definitions and theorems
- gives: The published name for the puzzle a machine shows when hidden moves are free. It does not ask which graphs occur. `every_puzzle` and `clique_box` say all do.
- for: M
- where: research/universal/universal_puzzle_prior.md

### hypercube_minors
- cite: Hogan and coauthors, https://arxiv.org/abs/2502.06629
- says: Every graph with at most c 2^d/d edges and no isolated vertices is a minor of the d-cube, and the bound is tight up to the constant (Theorems 2.2 and 3.1).
- read: theorems
- gives: A hint that rules of any width need only about log2 of the number of moves in pieces. A minor may also delete edges, which a machine cannot do for free, so this is not yet a theorem about machines.
- for: M bound
- where: research/universal/universal_puzzle_prior.md

### encoding_counts
- cite: The CNF encoding complexity of Boolean functions, https://arxiv.org/abs/2611.05614
- says: Clauses of any width with hidden variables describe every function of n bits by about 2^(n/2) clauses, and no fewer suffice in general (Theorem 6). Few functions have encodings with few clauses (Lemma 34).
- read: part
- limits: These encodings do not keep solutions connected.
- gives: The count behind the size bound for the hardest puzzles. The bound 2^n/n of SwitchCount.lean needs rules on at most three pieces.
- for: M bound
- where: research/universal/universal_puzzle_prior.md

### cube_complexes_from_local_moves
- cite: Ghrist, Peterson, The geometry and topology of reconfiguration, https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf
- says: A system of local moves that commute has a cube complex of nonpositive curvature. Every finite CAT(0) cube complex arises this way (Corollary 5.14), and some nonpositively curved ones do not (Corollary 5.6).
- read: theorems
- gives: Shapes without hidden pieces. The rules may look at many pieces at once, and there is no bound on their size.
- for: M A limit
- where: research/universal/universal_puzzle_prior.md

### median_complexes
- cite: Chalopin, Chepoi, Hirai, Osajda, Weakly modular graphs and nonpositive curvature, https://arxiv.org/abs/1409.3892
- says: A graph is median exactly when its cubes form a simply connected complex with the cube condition (Theorem 2.7). In a larger class of graphs, median graphs included, every closed walk shrinks through triangles and squares (Lemma 2.28).
- read: theorems
- gives: Why rules on two pieces make no ring of five or more positions. `two_piece_iff` of PuzzleLimits.lean proves this and its converse.
- for: M limit
- where: research/universal/universal_puzzle_prior.md

### discrete_loops
- cite: Barcelo, Kramer, Laubenbacher, Weaver, Foundations of a connectivity theory for simplicial complexes, Adv. Appl. Math. 26 (2001), as quoted in https://arxiv.org/abs/math/0403146
- says: The discrete fundamental group of a graph is that of the complex in which every closed walk of length three and four is filled (Proposition 5.12).
- read: secondary
- gives: The published name for the group that PuzzleLimits.lean tests: rules on two pieces suffice exactly when moves can be undone and this group is trivial.
- for: M limit
- where: research/universal/universal_puzzle_prior.md

### median_contacts
- cite: Bodirsky, Mamino, A polynomial-time algorithm for median-closed semilinear constraints, https://arxiv.org/abs/1808.10068
- says: Rules of the form "x is beyond c or y is beyond d" are kept by taking medians coordinate by coordinate. On a finite ordered range, every rule kept by medians is a conjunction of such pair rules (after Jeavons, Cohen and Cooper, 1998).
- read: statements. The 1998 paper is secondary.
- gives: A test for easy machines. If every contact blocks only a corner of two bars' positions, `corner_contacts` applies.
- use: Keep at least one contact that is not a corner in a puzzle meant to be hard. Use corners alone where play has to stay easy.
- for: M A limit
- where: research/bars/relay_bars.md

### distributive_polyhedra
- cite: Felsner, Knauer, Distributive lattices, polyhedra, and generalized flow, European Journal of Combinatorics 32 (2011) 45-59, https://arxiv.org/abs/0811.1541
- says: A polyhedron that contains the smaller and the larger of any two of its points, taken coordinate by coordinate, is a distributive lattice. Its bounding hyperplanes are characterized.
- read: abstract and definitions.
- gives: The legal places of parts that slide along one line are of this kind, since every contact compares two places. This is the reason why such puzzles are easy.
- use: `one_direction` adds the solids, the hidden parts and the exact lengths of plays.
- for: M limit
- where: research/universal/directions.md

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
- use: Count the bars before drawing a machine without hidden parts. For a median graph that many bars with corner contacts are also enough (`corner_contacts`).
- for: M A cost bound
- where: research/bars/weave_board.md

### tree_products
- cite: Bandelt, Chepoi, Eppstein, Combinatorics and geometry of finite and infinite squaregraphs, https://arxiv.org/abs/0905.4537
- says: Every finite squaregraph embeds with exact distances in a product of at most five trees (Theorem 3).
- read: theorem
- gives: The version of `lattice_dimension` for branched tracks.
- use: Five beads on branched tracks play any squaregraph.
- for: M cost bound
- where: research/bars/weave_board.md

### cat0_planning
- cite: Ardila, CAT(0) geometry, robots, and society, https://arxiv.org/abs/1912.10007, and Ardila, Owen, Sullivant, Geodesics in CAT(0) cubical complexes, https://arxiv.org/abs/1101.2428
- says: Nonpositively curved cube complexes match posets with inconsistent pairs (Theorem 8). On them shortest play is computed for the number of moves, the time with moves in parallel and the length (Theorem 5).
- read: theorems
- gives: An exact solver for every machine whose complex is of this kind, such as corner contacts. Also one two-position bar per wall for rules without corner and loop, see `median_machine`.
- use: Build generators from a poset with inconsistent pairs. The shortest solution needs no search.
- for: A cost example
- where: research/travel/return_prior.md; research/universal/curvature_rule.md

### reconfiguration_cubes
- cite: Abrams, Ghrist, State complexes for metamorphic robots, https://arxiv.org/abs/cs/0307004
- says: The cube complex of any local reconfigurable system is nonpositively curved (Theorem 6.2), and each play is shortened to the quickest one in its class (8.5).
- read: theorems
- gives: The published basis of `guide_limit`. Loops in such a puzzle never have finite order.
- use: A puzzle whose loop vanishes after going around n times needs rules on three or more moving parts.
- for: M A limit cost
- where: research/universal/guide_limit.md

### state_complexes
- cite: Ghrist and Peterson, The geometry and topology of reconfiguration, Adv. Appl. Math. 2007, https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf
- says: The fundamental group of a finite state complex embeds in a right-angled Artin group with one generator per kind of move (Theorem 5.7). Example 5.2 builds closed manifolds from flag spheres. Every finite nonpositively curved subcomplex of a product of graphs occurs (Theorem 5.11).
- gives: The group behind closed plays, and the manifolds of `halfway_rule` with two-way switches in place of bars. Shortest plays in a class, procedures and the number of coordinates are not treated. Which spaces occur is asked in Question 6.5.
- for: A M
- where: research/universal/unwind.md; research/universal/manifold_bars.md; research/universal/guide_limit.md

### coordination_curvature
- cite: Ghrist and LaValle, Nonpositive curvature and Pareto optimal coordination of robots, https://epubs.siam.org/doi/10.1137/040609860
- says: Robots that each move on a graph, with obstacles that concern pairs of robots only, have a coordination space of nonpositive curvature (Theorem 4.4).
- gives: Machines with pair conditions have no holes of higher dimension, so agreement of components and loops is agreement of shape. Nothing is said about replacing a graph by intervals.
- for: M
- where: research/universal/branched_tracks.md

### special_cubes
- cite: Haglund and Wise, Special cube complexes, https://www.imo.universite-paris-saclay.fr/~frederic.haglund/special(corrected).pdf
- says: If the walls of a nonpositively curved cube complex have two sides, never cross or touch themselves, and never cross each other in one place and touch in another, the loop group embeds in a right-angled Artin group.
- gives: The poses of every machine with pair contacts form such a complex. So a rule whose loop group does not embed needs a hidden loop. The converse fails for bridge_gates. Whether every special rule has a machine without hidden loops is open.
- for: M limit
- where: research/universal/curvature_rule.md

### cube_axis
- cite: Haglund, Isometries of CAT(0) cube complexes are semi-simple, https://arxiv.org/abs/0705.3386
- says: A symmetry of a CAT(0) cube complex none of whose powers exchanges the two sides of a wall fixes a vertex or moves an infinite shortest edge path along itself.
- gives: The axis used in double_crossing and root_walls.
- for: M limit
- where: research/universal/curvature_rule.md

### median_graphs
- cite: Theorem of Chepoi and Roller, quoted as Theorem 3 in https://arxiv.org/abs/2310.04223
- says: The graphs in which any three vertices have exactly one median are the edge graphs of CAT(0) cube complexes.
- gives: A direct test for the rules served by median_machine.
- for: M
- where: research/universal/curvature_rule.md

### universal_hom
- cite: Dochtermann, The universality of Hom complexes, https://arxiv.org/abs/math/0702471
- says: For every connected graph T with an edge and every finite simplicial complex X there is a graph G, with a loop at each vertex, whose complex of maps Hom(T, G) has the homotopy type of X (Theorem 1.1).
- read: theorem
- gives: Crossing boards with the extra rule that no side is empty reach every finite homotopy type. Pair contacts on tracks alone do not, by `guide_limit`.
- use: A generator for a board of any shape. Its one cost is a part that enforces the extra rule.
- for: M A example
- where: research/bars/weave_board.md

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
- where: research/bars/three_positions.md

### shortest_path_switches
- cite: Gajjar, Jha, Kumar, Lahiri, Reconfiguring shortest paths in graphs, https://arxiv.org/abs/2112.07499
- says: Changing one shortest path into another with at most k consecutive vertices at a time is PSPACE-complete for k at least 2 (Theorem 5) and can need exponentially many changes (31). The least possible largest change is hard to approximate (38 to 40).
- read: theorems
- gives: Background for `forced_edit`, which asks for the least largest change under night rules. They call the problem MinMaxSPR.
- use: Report both the largest forced change and the number of changes.
- for: cost bound
- where: research/travel/night_gap.md

### many_small_edits
- cite: Kamiński, Medvedev, Milanič, Shortest paths between shortest paths and independent sets, https://arxiv.org/abs/1008.4563
- says: Graphs of linear size exist in which two shortest paths are about 2^k single changes apart (Theorem 1).
- read: theorem
- gives: The opposite extreme of `forced_edit`. Every change is small and very many are needed.
- use: A seed for puzzles in which the player turns one best solution into another.
- for: cost example
- where: research/travel/night_gap.md

### unary_planning
- cite: A. Jonsson, P. Jonsson, Lööw, Limitations of acyclic causal graphs for planning, Artif. Intell. 2014, https://www.ida.liu.se/~petjo00/Research/Papers/Journal/J42/J42.pdf and Edelkamp, Fink, Gregor, A. Jonsson, Nebel, Intermediate results on the complexity of STRIPS with one precondition and one effect, 2026, https://arxiv.org/abs/2602.08708
- says: Planning with actions that change one switch is PSPACE-complete with acyclic dependence and two conditions per action (Theorems 1 and 2). It is NP-complete when every switch flips once. Shortest plans reach at least 3 * 2^(n-2) steps for n at least 16 switches (2026, Theorem 1).
- read: theorems
- gives: The planning form of switch puzzles such as UniversalPuzzle.lean. Physical parts are left.
- use: Ready families of switch puzzles with the longest known solutions.
- for: M cost bound
- where: research/travel/night_law.md

### gray_code_puzzles
- cite: Chinese rings, Spin-Out and the Crazy Elephant Dance, The Mathematical Gazette, https://www.cambridge.org/core/journals/mathematical-gazette/article/chinese-ring-puzzle-the-crazy-elephant-dance-puzzle-the-bspinout-puzzle-and-gray-codes/37D48DF58EBEAD490A2D1E7F4E824C5B
- says: The states of these puzzles follow a Gray code and their graphs are paths, so shortest solutions are exponentially long.
- gives: The track used in rings_length. Conditions on pairs of parts with a middle place are not treated there.
- for: M cost
- where: research/bars/long_plays.md

### snakes_in_complete_powers
- cite: Wojciechowski, On the length of snakes in powers of complete graphs, https://math.wvu.edu/~jwojciec/research/26gsna3.pdf
- says: Induced cycles in the d-th power of the complete graph on n points can have length at least a constant times n^(d-1).
- gives: The comparison for long_play_bound. Conditions on pairs exclude such lengths for three places.
- for: bound
- where: research/bars/long_plays.md

### response_graphs
- cite: Teunisse, van Hecke, Transition graphs of interacting hysterons, https://arxiv.org/abs/2404.11344
- says: A wanted response to one rising and falling input is realized by thresholds exactly when its inequalities have no cycle, and sorting them gives the thresholds (sections 2.1 to 2.4). Two elements give 117 candidate graphs and 35 possible ones (3.3).
- read: sections 1 to 3
- gives: An exact test for machines with one knob.
- use: Draw the wanted response of a one-knob puzzle, test for a cycle, then read off the detent heights.
- for: O D
- where: research/travel/lever_prior.md

### shortest_flips
- cite: Mouawad, Nishimura, Pathak, Raman, Shortest reconfiguration paths in the solution space of Boolean formulas, https://arxiv.org/abs/1404.3801
- says: Finding the shortest flip sequence between two solutions is easy, NP-complete or PSPACE-complete, and the kinds of rule allowed decide which (Theorem 1). Two-value rules, taken on each connected part, are in the easy class. In some easy families a shortest solution must flip a value that is the same at start and goal.
- read: theorems
- gives: A test on the local rules that says whether a player can be given the shortest solution by a fast solver.
- use: Choose rules from the easy class when a kit must print exact shortest lengths for large sizes.
- for: cost limit
- where: research/background/reconfiguration.md

### narrow_reconfiguration
- cite: Wrochna, Reconfiguration in bounded bandwidth and treedepth, https://arxiv.org/abs/1405.0847
- says: Several one-change-at-a-time problems stay PSPACE-complete on long narrow graphs of bounded bandwidth. For a fixed digraph of allowed values they become easy when treedepth is bounded, and for one such digraph bounded treedepth is the exact border (Theorem 13, if P differs from PSPACE).
- read: theorems
- gives: A narrow strip does not make a puzzle easy. Shallow nesting does.
- use: Use a strip layout for hard puzzles of fixed width.
- for: A cost limit
- where: research/background/complexity.md

### blanks_needed
- cite: Brunck, Kwan, Books, hallways and social butterflies: a note on sliding block puzzles, https://arxiv.org/abs/2303.09459, extending Wilson, Graph puzzles, homotopy and the alternating group, J. Combin. Theory B 16 (1974) 86-96
- says: For labelled tokens sliding on any connected graph, the number of blanks that lets every order be reached is one more than the longest hallway, a bare path between cut vertices that lies on no cycle. A cycle needs n-1 blanks. Without cut vertices, a bipartite graph or one exceptional graph on seven vertices needs two. The number of separate parts is given by a formula and two orders can be compared by a fast algorithm.
- read: abstract and main theorem; Wilson secondary
- gives: Exactly how much free space a token puzzle needs, with no search.
- use: Set the number of empty cells of a sliding kit from its map, or use one fewer to make some orders impossible on purpose.
- for: M example bound
- where: research/background/reconfiguration.md

### tokens_on_a_cube
- cite: Beyer, Mereta, Roldán, Voran, Higher-dimensional cubical sliding puzzles, 2023, https://arxiv.org/abs/2307.14143
- says: Labeled tokens sit on corners of a d-dimensional cube. A token may slide within a k-dimensional face when all other corners of that face are empty. The paper finds the exact number of empty corners needed before every token can move (Theorems 1.9 and 1.11), with a recurrence like the one for binomial coefficients (Theorem 1.14). On the ordinary cube with square faces four empty corners are needed.
- read: theorem statements
- gives: A count of blanks for a rule that looks at several places at once, next to the one-blank graph puzzles of `blanks_needed`. Tokens are points with a rule, so solid parts that enforce the rule are left open.
- use: A ready family of small puzzles with known numbers of blanks.
- for: bound example
- where: research/background/reconfiguration.md

### cube_robots
- cite: Abel, Akitaya, Kominers, Korman, Stock, A universal in-place reconfiguration algorithm for sliding cube-shaped robots in a quadratic number of moves, https://arxiv.org/abs/0802.3414; MIT-NASA Space Robots Team and others, Reconfiguration algorithms for cubic modular robots with realistic movement constraints, 2024, https://arxiv.org/abs/2405.15724
- says: Any two connected shapes made of n equal unlabeled cubes can be turned into each other by about n^2 slides along the surface, staying connected, and some pairs need that many (first paper, Theorem 1). The second paper forbids squeezing through gaps one cube wide. It then handles every connected shape with helper cubes, and shapes without very small outer features without helpers.
- read: theorem statements of the first paper, abstract of the second
- gives: Equal unlabeled cubes with free surface slides have no locked shape, so a puzzle of this kind needs walls, labels or joined cubes. Neither result builds a prescribed map of moves.
- for: limit
- where: research/background/reconfiguration.md

### swap_if_friends
- cite: Defant, Kravitz, Friends and strangers walking on graphs, https://arxiv.org/abs/2009.05040
- says: Two neighbours on a board X may swap only if a second graph Y calls them friends. On a path the reachable classes correspond one for one to the acyclic orientations of the graph of pairs that may not swap, so every order is reachable only if all pairs may (Theorem 3.1, Corollary 3.2). Theorem 4.1 does the same for a cycle.
- read: theorems
- gives: A complete picture of sorting puzzles in which some neighbours refuse to pass.
- use: Draw the refusing pairs on the pieces. The fixed left-to-right order of each refusing pair is the invariant a player discovers.
- for: M word
- where: research/background/algebra.md

### token_swapping
- cite: Miltzow, Narins, Okamoto, Rote, Thomas, Uno, Approximation and hardness for token swapping, https://arxiv.org/abs/1602.05150
- says: Sorting tokens on a graph by the fewest swaps of neighbours is NP-complete, even with bounded degree. A simple method is within four times the best on any graph and twice on a tree (Theorems 1 to 3).
- read: theorems
- gives: Shortest solutions of swap puzzles are hard to find in general, yet a fair solution is easy.
- use: Quote the simple solution and its guarantee when exact search is too large.
- for: cost bound
- where: research/background/complexity.md

### cube_diameter
- cite: Demaine, Demaine, Eisenstat, Lubiw, Winslow, Algorithms for solving Rubik's cubes, https://arxiv.org/abs/1106.5736
- says: The worst position of an n by n by n cube needs a number of turns proportional to n squared over log n, and a method achieves it.
- read: abstract
- gives: A counting bound that is met: many parts can be solved at once by shared turns.
- use: Count positions and moves first to see how long the worst case must be.
- for: cost bound example
- where: research/background/algebra.md

### rings_force_doubling
- cite: Przytycki, Sikora, Topological Insights from the Chinese Rings, Proceedings of the American Mathematical Society 130, 2002, https://arxiv.org/abs/math/0007134
- says: The loop of the Chinese rings puzzle is made elastic, and a helper arc joins the last column to the base. Every solution with n columns passes the loop through that arc at least 2^(n−1) times, and this is attained (Theorem 1.1). The arc is taken only up to homotopy. The proof is a count on words in a free group (Theorem 3.2).
- read: theorems
- gives: The exponential count is forced by topology and survives an elastic loop, as long as the helper arc is carried along.
- limits: It counts passages through one arc, not all moves, and not travel. Other ring puzzles are not treated.
- use: Slack in the loop will not shorten a rings puzzle by this count. The same word count is a candidate for lower bounds on other cord and post puzzles.
- for: bound cost word
- where: research/puzzles/rings.md research/puzzles/wire_projection.md

### random_tile_scrambles
- cite: Parberry, A Real-Time Algorithm for the (n²-1)-Puzzle, Information Processing Letters 56, 1995, 23 to 28, https://ianparberry.com/pubs/saml.pdf
- says: On the n by n sliding tile puzzle every solvable start can be solved in at most 5n³ moves, and some need n³, both up to lower order terms. A random start needs at least 2n³/3 moves on average (Theorem 3). For large n all but an exponentially small share of starts need at least 0.264n³ (Theorem 4).
- read: theorems, proof of Theorem 4
- gives: Almost every scramble is within a constant factor of the worst one. There is no rare long start to hunt for by order of growth.
- limits: Constants are not sharp. Length is not human difficulty. Nothing is said about boards with walls or larger blocks.
- use: Do not search for hard scrambles of a plain tile tray. Add walls, large blocks or a partial goal, and search there.
- for: bound cost
- where: research/background/reconfiguration.md

### plain_tray_tilts
- cite: Akitaya, Demaine, Ku, Lynch, Paterson, Toth, 2048 without merging, CCCG 2020, https://erikdemaine.org/papers/2048_CCCG2020/
- says: Unit tiles in a rectangular tray without posts move by full tilts. Every shortest sequence between two arrangements turns the tilt direction always clockwise or always counterclockwise (Lemma 2). After one horizontal and one vertical tilt the filled shape is fixed for each corner, and every further four tilts apply one fixed permutation or its inverse (Lemmas 1 and 3). For one family of t tiles on a square board, three full quarters and a triangular fourth, exp(Theta(sqrt(t))) arrangements can be reached (Theorem 7).
- read: theorems
- gives: After the first two tilts a player only chooses a turning direction and when to stop. With dominoes added, moving a tile to a place in a plain rectangle is PSPACE-complete by another paper (Balanza-Martinez and others, Full tilt, SODA 2019, Theorem 5.13).
- limits: The turning rule fails in three dimensions, and that case is left open.
- use: Reject tilt designs with only unit tiles in an open box. Try dominoes or posts.
- for: limit example bound
- where: research/background/precedents.md

### snake_lengths
- cite: Taylor, Constructing longer snakes and improved asymptotic bounds in hypercubes, preprint 2026, https://arxiv.org/abs/2609.27483 and Byrnes, Harley, Spinu, Linear programming upper bounds for the coil-in-the-box problem, preprint 2026, https://arxiv.org/abs/2610.36461 and Orland and nine others, New snake-in-the-box records via snakepit surgery and learned construction, preprint 2026, https://arxiv.org/abs/2607.15270
- says: A snake is a path in the n-cube with no shortcut edge. A coil is such a closed loop. For n at least 21 there are snakes and coils with at least (17/48)2^n edges (Taylor, Theorem 1 and Corollary 1). Coils have at most 2^(n-1)(1 - 1/(30 sqrt(3n)) + O(1/n)) edges (Byrnes and others). The longest snakes are known only up to n = 8, with 50 edges for n = 7 and 98 for n = 8. For n = 9 the record is 191.
- read: theorems
- gives: Our remark: a shortest solution with n two-place pieces moved one at a time is a snake, and the poses of a snake are a legal rule. So the longest snake is exactly the longest shortest solution over all rules on n such pieces.
- limits: The rules of a long snake involve many pieces at once. With rules on pairs the answer is n (`two_places_distance`). The upper bound is for coils only.
- use: Set the scale for hard switch puzzles. Eight switches never need more than 98 moves. A known snake is a one-track puzzle of record length, if one plate can carry its many-piece rule. Splitting the rule by `plates_on_rods` adds hidden pieces and moves.
- for: cost bound example
- where: research/bars/long_plays.md

### diameter_dichotomy
- cite: Schwerdtfeger, Connectivity of Boolean satisfiability, thesis, 2015, https://arxiv.org/abs/1510.06700
- says: Fix a finite menu of rules on two-place pieces. If the menu is safely tight, reachability is in P and every distance inside a component is at most linear in the number of pieces. Otherwise reachability is PSPACE-complete and some puzzles from the menu have exponential distances (Theorem 2.2.1, and Theorem 3.1.1 without fixed pieces). A menu is safely tight if all its rules are on pairs, or all Horn, or all dual Horn, or all parity rules (Lemma 2.1.9).
- read: theorems
- gives: A test on the menu alone. Safely tight menus have distances at most 2n (Corollary 2.5.6, correcting Gopalan and others, `solution_graphs`). Their Lemma 3.7 gives one-track puzzles with n switches, three-piece rules and more than 2^(n/2) moves, n even.
- limits: Two places per piece and one piece per move. A menu outside the class still has easy puzzles.
- use: Before searching for hard instances, check the contact menu. If every contact says "this one may be in only if those are in", stop, because no instance is long. Add one kind of contact outside the class.
- for: M cost limit
- where: research/bars/long_plays.md research/universal/compact_machine_prior.md

### grid_snakes
- cite: Beluhov, Snake paths in king and knight graphs, Enumerative Combinatorics and Applications 3(2), 2023, https://arxiv.org/abs/2301.01152
- says: The longest path without a shortcut in the m by n square grid has length 2mn/3 + O(m+n), and so has the longest such closed loop (Section 8, Proposition 3). For a chess king on an n by n board with n even the longest path has n^2/2 - 1 moves (Theorem 1), and for n odd (n^2-1)/2 (Theorem 2). For a knight on an m by n board it is mn/2 + O(m+n) (Theorem 3).
- read: theorems, and the proof of Proposition 3
- gives: Two bars with any contacts between them walk on such a grid. So the longest shortest play of two bars with k places each is 2k^2/3 + O(k). This sharpens `long_play_bound` for two bars and fits the computed 6, 10 and 16.
- limits: Three or more bars are not treated. The error term is not explicit.
- use: On a contact plate for two bars, block the cells with x and y equal modulo 3 and join the diagonal tracks at the rim. Two bars then give nearly the longest possible play.
- for: cost bound example
- where: research/bars/long_plays.md

### token_diameters
- cite: Bousquet, Durain, Pierron, Thomasse, Extremal independent set reconfiguration, Electronic J. Combin. 30(3), 2023, P3.8, https://doi.org/10.37236/11771
- says: Put k alike tokens on a graph with n vertices, no two on neighbours. One token may jump to any vertex. Let D(n,k) be the largest distance inside a component over all graphs. Then D(n,2) = n - 2 (Theorem 1), D(n,k) = o(n^(k-1)) for fixed k at least 3 (Theorem 2), and D(n,3) is at least n^2/e^(O(sqrt(log n))) (Theorem 3). Some graph on 10n vertices with 3n tokens has a single path of length of order 4^n as its state graph (Lemma 6).
- read: theorems
- gives: Rules on pairs and two places per piece still give exponential one-track puzzles if each move takes one piece out and puts another in. With single moves the distance is at most n (`two_places_distance`).
- limits: The authors say the lower bounds also hold for sliding along edges. The upper bounds are for jumping. The maximum over k is open (Question 8).
- use: A peg board with links that forbid two joined pegs. The graph of Lemma 6 has one forced track, grows about four times longer with every ten holes, and needs only alike pegs.
- for: cost bound example
- where: research/background/reconfiguration.md research/bars/long_plays.md

### partial_cube_test
- cite: Eppstein, Recognizing partial cubes in quadratic time, J. Graph Algorithms Appl. 15(2), 2011, https://arxiv.org/abs/0705.1025
- says: A graph lies in a hypercube with exact distances if and only if it is connected, bipartite and the Djokovic-Winkler relation on its edges is an equivalence relation (Lemma 1, after Winkler). Each class is then one coordinate. Such a graph with n vertices has at most n log2 n edges and n - 1 classes (Lemmas 2 and 10). Testing and labelling the vertices take time O(n^2) (Theorem 1).
- read: theorems
- gives: The quickest front end for `lattice_dimension`. It decides whether a state graph can be shown by two-place parts so that no shortest play moves a part twice, and returns the settings.
- limits: It does not test for median graphs and gives no contacts or shapes.
- use: Run it on a wanted state graph first. A success gives one switch per edge class. A failure means that no set of switches does it with every shortest play moving each switch at most once. Odd cycles have no switch form at all.
- for: M A cost
- where: research/bars/weave_board.md research/background/reconfiguration.md

### three_colour_windings
- cite: Cereceda, van den Heuvel, Johnson, Finding paths between 3-colourings, J. Graph Theory 67, 2011, https://matthewjohnsondurham.github.io/papers/cdam-2007-31.pdf and Johnson, Kratsch, Kratsch, Patel, Paulusma, Finding shortest paths between graph colourings, Algorithmica 75, 2016, https://arxiv.org/abs/1403.6347
- says: Joined vertices must differ in colour, three colours are allowed and one vertex changes at a time. Two colourings are connected exactly when they have the same frozen vertices with the same colours, the same winding on every cycle and the same winding on every path between frozen vertices (Theorem 7). Distances in a component are O(n^2) (Theorem 2), and some are of order n^2 (Theorem 14). A shortest play is found in time O(n+m) (Johnson and others, Theorem 1).
- read: theorems
- gives: Explicit invariants, a sharp worst length and a linear solver for one case of `square_free_targets`, where the target is a triangle.
- use: A board of three-way dials in which joined dials must never show the same mark. Count turns around each loop, and between stuck dials, to know whether a goal can be reached.
- for: cost bound example
- where: research/background/reconfiguration.md research/universal/compact_machine_prior.md

### four_colour_distances
- cite: Cereceda, Mixing graph colourings, thesis, London School of Economics, 2007, https://researchonline.lse.ac.uk/id/eprint/131216/ and Bonsma, Mouawad, The complexity of bounded length graph recoloring, preprint 2014 (later version with Nishimura and Raman, IPEC 2014), https://arxiv.org/abs/1404.0337
- says: For each fixed k at least 4, reachability between k-colourings by single changes is PSPACE-complete, also on bipartite graphs, planar graphs for k from 4 to 6, and bipartite planar graphs for k = 4 (Theorem 5.1). Graphs of size O(N^2) have connected colourings at distance of order at least 2^N (Theorem 5.2, and planar ones of size O(N^4) for k from 4 to 6). Deciding whether l moves suffice is NP-complete for l in unary (Bonsma and Mouawad, Theorem 11), and fixed-parameter tractable in k + l (Theorem 18).
- read: theorems
- gives: The step from three to four places with the one rule "joined pieces differ" turns plays of at most quadratic length into ones longer than any polynomial.
- limits: A joined pair needs a contact for every shared colour. The distance is exponential in N, which is about the square root of the size of the graph.
- use: Flat boards of four-way dials with one kind of link are enough for long and hard puzzles. For a goal l moves away the cost of a search blows up only in k + l.
- for: M cost bound
- where: research/background/complexity.md research/bars/long_plays.md

### row_of_dials
- cite: Sonnleitner, Unlocking Your Bike the Easy Way, American Mathematical Monthly 131, 2024, 581-594, https://doi.org/10.1080/00029890.2024.2346070, https://arxiv.org/abs/2308.10321
- says: A row of n dials carries N numbers each. One step turns any block of neighbouring dials together by one number. Let d be their difference, with a zero added at each end. Without wrap-around the least number of steps is half the sum of the absolute jumps of d (Proposition 4). With wrap-around, take d modulo N, sort upward and downward jumps by size, pair largest with largest and so on, and subtract the excess of each pair over N where it is positive (Theorem 1).
- read: theorems
- gives: A closed formula for the exact distance between any two states, with an explicit shortest solution.
- limits: Every block of neighbours must be free to turn together, and each step costs one. The goal is visible.
- use: A toy row of coupled rings with a picture to restore. The formula gives the par for every start, and the cases where wrap-around helps give starts with a surprise.
- for: cost example
- where: research/background/reconfiguration.md

### near_miss_cover
- cite: Marosi, New upper and lower bounds on covering codes K_q(n,R) for alphabets of size 5 ≤ q ≤ 21, 2026 preprint, https://arxiv.org/abs/2608.19872 and Florath, Formal Foundations and Proof-Carrying Certificates for q-ary Covering Codes in Lean 4, 2026 preprint, https://arxiv.org/abs/2606.09600
- says: K_q(n,R) is the least number of settings of n dials with q numbers such that every setting differs from one of them in at most R dials. It is at least q^n divided by the number of settings within R changes of one. Products and shorter lengths give upper bounds, and Marosi improves 26 upper and 58 lower bounds. For every q, K_q(3,1) is at most ⌈q^2/2⌉, with an explicit list checked in Lean (Florath, section 9.4).
- read: theorems
- gives: How many tries suffice when a puzzle accepts a setting that is almost right.
- limits: Exact values are rare. K_6(10,4) is only known to lie between 441 and 2751. Florath does not prove that ⌈q^2/2⌉ is least for every q, though it agrees with his comparison table for q from 2 to 21.
- use: Three dials with eight pictures each and a latch that gives way when any two are right need at most 32 tries. Count this before using loose stops, since each tolerated error shortens the blind search.
- for: bound cost T
- where: research/background/search_design.md

### legal_shortest_words
- cite: Genevois, Algebraic characterisation of relatively hyperbolic special groups, Israel J. Math. 241, 2021, https://arxiv.org/abs/1709.01258
- says: In a special cube complex plays are words of wall letters. Exchanging commuting neighbours or cancelling a letter against its inverse keeps a word legal (Lemma 4.2). Two plays from one vertex deform into each other exactly when their words agree in the right-angled Artin group (Fact 4.3). Reduced words are the shortest plays of their kind, unique up to exchanges (section 3, Lemma 3.7). Every closed play is a legal connecting play, a cyclically reduced closed play, and the way back (section 4.2 of the first paper in `tokens_on_graphs`).
- read: theorems and proofs of the quoted statements
- gives: `unwind` for every special complex. A cyclically reduced form of a closed play can always be reached legally, one step towards the question `partly_commuting_words` leaves open.
- limits: The cyclic form is stated with a one-line reason. Deciding when two closed plays slide into each other through legal poses is not treated as a procedure.
- use: Shorten a looping solution by exchanges and cancellations only. No step has to be added, so a hint program never leaves legal poses.
- for: A cost word
- where: research/universal/unwind.md research/universal/guide_limit.md

### tokens_on_graphs
- cite: Genevois, Negative curvature in graph braid groups, Internat. J. Algebra Comput. 31, 2021, https://arxiv.org/abs/1912.10674 and Prue, Scrimshaw, Abrams's stable equivalence for graph braid groups, Topology Appl. 178, 2014, https://arxiv.org/abs/0909.5511
- says: Alike tokens stand on different vertices and slide along edges, and slides on disjoint edges commute. The cube complex is nonpositively curved and special, with edges as letters (first paper, Propositions 3.4 and 3.7). For n > 1 tokens, alike or distinct, on a finite connected graph with at least n vertices it keeps the shape of the continuous motion if paths between different vertices of degree other than 2 have at least n - 1 edges and loops that cannot be shrunk at least n + 1 (second paper, Theorem 3.2).
- read: theorems
- gives: Shortest token routes of each kind follow from `legal_shortest_words`. On a track board with long enough edges, stepwise play reaches the same arrangements and has the same kinds of loop as smooth sliding.
- limits: The conditions are sufficient. Their necessity is stated as a conjecture of Abrams.
- use: Choose the number of stops on a board of pegs in grooves. With shorter edges the stepwise puzzle can have traps that smooth sliding does not have.
- for: M cost
- where: research/background/topology.md research/universal/crossbar_retract.md

### smooth_shortest_path
- cite: Hayashi, A polynomial time algorithm to compute geodesics in CAT(0) cubical complexes, Discrete Comput. Geom. 65, 2021 (first at ICALP 2018), https://arxiv.org/abs/1710.09932
- says: A CAT(0) cube complex is given by its finite poset P with inconsistent pairs. For two points and any e > 0, a path at most e longer than the straight-line shortest path is found in time O(|P|^7 log(|P|/e)), with O(log(|P|/e)) bits for each coordinate (Theorem 3.10). Exact breakpoints can need numbers that no formula in radicals gives (cited there from Ardila, Owen, Sullivant).
- read: theorem and main argument
- gives: The first polynomial bound for shortest smooth plays in `cat0_planning`. It is polynomial in the number of walls, not of states.
- limits: The complex must be CAT(0), so no loops. The exponent is a proof bound. Fewest moves are already easy from P.
- use: Animate a solution in which all free parts glide together along a nearly shortest path, for machines whose complex is CAT(0).
- for: cost A
- where: research/background/planning.md research/background/reconfiguration.md

### spare_capacity
- cite: Raussen, Connectivity of spaces of directed paths in geometric models for concurrent computation, Computational Geometry 109, 2023, https://arxiv.org/abs/2106.11703 and Fajstrup, Raussen, Detecting deadlocks in concurrent systems, BRICS RS-96-16, 1996, https://tidsskrift.dk/brics/article/download/19978/17629/
- says: One-way programs lock and release shared resources. Where every unfinished one waits for a lock, add up the free places of the requested resources, or take infinity if one resource can serve all who ask. Zero means dead end, one means that the next steps fall into unlinked groups (Proposition 3.12). If every state that can still reach the goal has value at least 2, all plays from it to the goal deform into each other (Theorem 4.3, Corollary 4.4). Deleting dead ends repeatedly leaves exactly the safe states (second paper, Theorem 2.6).
- read: theorems
- gives: A count at single states that finds dead ends and, at 2 or more everywhere, rules out different kinds of solution.
- limits: Each program is a line and asks for one resource at a time. Branches and loops are only sketched, by unfolding (section 4.4). Steps back are not covered.
- use: Bars that only advance and share slots. States of value 0 are traps. States of value 1 are candidates for the decisions a player has to get right.
- for: C A bound
- where: research/background/planning.md research/puzzles/puzzle_dead_ends.md

### past_link_test
- cite: Belton, Brooks, Ebli, Fajstrup, Fasy, Ray, Sanderson, Vidaurre, Towards directed collapsibility, Advances in Mathematical Sciences, AWM Series, Springer, 2020, https://arxiv.org/abs/1902.01039
- says: Moves only raise coordinates in a cubical complex in R^n with least vertex 0. The past link of a state records which sets of parts could have arrived together. If all past links are connected, any two plays from 0 to one state deform into each other (Theorem 2). If each past link is contractible or empty, every space of plays from 0 is contractible (Theorem 1). Once states not reachable from 0 are deleted, a disconnected past link gives two plays to that state of different kinds (Theorem 3).
- read: theorems and proofs of 1 to 3
- gives: An exact local test for plays with travel meters. Delete unreachable states. Then all plays to each state are of one kind if and only if no past link is disconnected.
- limits: One-way moves from one start only. No converse of Theorem 1 is given. Two kinds of play to a state can merge again later.
- use: Look for a reachable state that can be entered by two moves that cannot be done together and are not linked by others. Each one has two truly different ways in. Make it the goal for two different solutions.
- for: C A
- where: research/background/topology.md research/universal/travel_meters.md

### instruction_cases
- cite: Farber, Topological complexity of motion planning, Discrete Comput. Geom. 29, 2003, https://arxiv.org/abs/math/0111197 and Knudsen, Farber's conjecture and beyond, in Topology and AI, EMS Press, 2024 (survey), https://arxiv.org/abs/2402.03022
- says: A rule that picks a route for each start and goal and varies continuously with both exists exactly when the pose space is contractible (Theorem 1). Otherwise count the fewest open sets that cover all start and goal pairs and each have such a rule. A product of n circles needs exactly n + 1 (Theorem 13). Distinct tokens on a connected graph with m > 1 vertices of degree at least 3 need exactly 2m + 1 once there are at least 2m tokens (Knudsen, Theorem 1.1, restated for this count).
- read: theorems of Farber, introduction of the survey
- gives: A lower bound on the cases in any instruction that works from every start to every goal. It depends only on the pose space up to deformation (Theorem 3), not on its size.
- limits: It counts continuous cases, not moves or difficulty. A fixed goal never needs more cases and can need fewer. The token count fails for alike tokens.
- use: A box of n free dials needs n + 1 cases for going from any setting to any other. Once a track board has twice as many distinct tokens as junctions, more tokens add no cases.
- for: limit bound
- where: research/background/topology.md research/background/planning.md

### flexagon_state_counts
- cite: Iacob, McLean, Wang, The V-flex, triangle orientation, and Catalan numbers in hexaflexagons, College Mathematics Journal 43 (2012), https://mcleanb.github.io/flex/cmj006-010-mclean.pdf; Hampton, Constructing and counting hexaflexagons, 2017 (preprint), https://arxiv.org/abs/1704.07775
- says: The six-colour hexaflexagon has 9 states under the usual pinch move. With one more hand move, the V-flex, it has 3,420 (first paper, citing earlier work). The stacks of triangles in a hexaflexagon are counted up to a natural equivalence by C(4n,n)/(3n+1) for 3n+1 layers and 2C(4n+1,n)/(3n+2) for 3n+2 layers. Theorem 1 of the second paper counts the different hexaflexagons with n faces, up to rotation, reversal and mirror image. There are three with six faces.
- read: theorems
- gives: A clear case where one unplanned hand move makes the state graph hundreds of times larger.
- limits: The counts hold for thin paper. The two numbers of states are reported without a proof there. No shortest solution lengths are given.
- use: Before drawing the graph of a folding puzzle, list every move a hand can make, including moves that look like mistakes. Then block the extra move or make it the secret.
- for: bound example
- where: research/background/folding.md

### hardest_sliding_trays
- cite: van Prooijen, Constructing maximally difficult sliding-block puzzles using state space analysis, BSc thesis, Leiden University 2026, https://theses.liacs.nl/pdf/2025-2026-ProoijenSvanSimon.pdf
- says: Searches sets of sliding polyomino blocks that do not turn. One move is one cell, equal blocks are interchangeable, and the goal is the whole position. Longest shortest plays: 3 by 3 needs 19, 3 by 4 94, 4 by 4 217, 3 by 6 348, 4 by 5 547, 3 by 8 652, 4 by 6 1236. 5 by 5 gives 1337, from sets filling 21 to 24 cells. For 4 by 7 the best found is 2070, from one mix of block sizes only.
- read: methods, results and discussion. Not peer reviewed
- gives: A record table by tray size, and its pattern. The hardest trays nearly always have two empty cells (three on 3 by 8 and 4 by 6), mostly single cells and dominoes, few three-cell blocks and at most one 2 by 2.
- limits: Block size was capped by the user, though the larger blocks that were tried never won. Large runs compared positions by a 64-bit code only, so a clash is unlikely but possible.
- use: Aim a tray generator at two empty cells and small blocks. Use the table as a ceiling when judging a new tray. The thesis finds the exact longest play with about 58 floods on 965,296 positions instead of one flood per position.
- for: bound cost example
- where: research/background/search_design.md

### two_gap_trays
- cite: Mütze, Sliding block puzzles, web page, https://tmuetze.de/puzzle.html
- says: Lists the hardest sets of rectangular blocks that fill a tray except for exactly two cells. In one-cell moves, 3 by 3 needs 19, 4 by 3 94, 4 by 4 123, 5 by 3 191, 6 by 3 269, 5 by 4 359 and 6 by 4 927. Klotski needs 116 one-cell moves, 90 straight moves or 81 finger moves to bring the large block out. Shortest counts are also given for many classic 5 by 4 trays, correcting several older ones.
- read: full page, not peer reviewed
- gives: Exact shortest counts for known puzzles in three ways of counting a move. They can test a solver.
- limits: Rectangles and two gaps only. With other block shapes the hardest 4 by 4, 4 by 5 and 4 by 6 trays are longer (see hardest_sliding_trays).
- use: Run our sliding solver on these trays before trusting it on a new one. The hardest 5 by 4 tray uses the same blocks as Klotski, with some turned, so one printed kit can hold both.
- for: example bound cost
- where: research/background/precedents.md

### layers_as_diagrams
- cite: Ito, Kawahara, Nakahata, Soh, Suzuki, Teruyama, Toda, ZDD-based algorithmic framework for solving shortest reconfiguration problems, CPAIOR 2023, https://arxiv.org/abs/2207.13959
- says: Floods a move graph layer by layer, with each whole layer stored as one decision diagram. It gives shortest plays, reachability and farthest positions for independent sets, matchings, trees and other families, with tokens that slide, jump, or come and go. The longest shortest play found has 5,767,157 moves, on a graph with 247 vertices. Layers of more than 10^10 sets fit in tens of thousands of nodes.
- read: abstract, experiments and conclusion
- gives: A way to certify very long plays when each layer has a regular structure.
- limits: No bound on diagram size is proved. Tests covered only independent sets with jumping tokens. The long run took 151,567 seconds. With answers of at most 10 moves it solved 70 of 178, and graphs with over 10,000 edges go badly.
- use: Try it on puzzles with long plays and small boards, such as ring and bar puzzles, where a plain list of positions is too large. Write a position as a set of occupied places.
- for: cost example
- where: research/background/reconfiguration.md

### two_bit_search
- cite: Korf, Minimizing disk I/O in two-bit breadth-first search, AAAI 2008, https://cdn.aaai.org/AAAI/2008/AAAI08-050.pdf and Korf, Schultze, Large-scale parallel breadth-first search, AAAI 2005, https://cdn.aaai.org/AAAI/2005/AAAI05-219.pdf
- says: A full flood needs only two bits per position when positions are numbered without gaps. The first paper floods 15! and 2^12 times 12! positions and gets the worst case for flipping stacks: 17 flips for 15 pancakes, 21 for 12 burned ones. The second, by another method, floods all 16!/2 positions of the Fifteen puzzle from a corner blank, over 10^13. The farthest need 80 single moves and there are exactly 17 of them.
- read: methods and results of both
- gives: Exact farthest positions for puzzles with about 10^12 to 10^13 positions, and the disk and time used: 327 GB and 41.67 days for 15 pancakes.
- limits: The two-bit method needs a formula that turns a position into a number and back. The farthest distance from one start can fall short of the worst case over all pairs, unless every start looks alike.
- use: Number the positions of a permutation puzzle and store two bits each. About 16 billion positions then fit in 4 GB, enough to certify the farthest start of a medium puzzle.
- for: cost example bound
- where: research/background/search_design.md

### cube_twenty
- cite: Rokicki, Kociemba, Davidson, Dethridge, The diameter of the Rubik's Cube group is twenty, SIAM Journal on Discrete Mathematics 27 (2013) 1082 to 1105, https://doi.org/10.1137/120867366
- says: Every position of the 3 by 3 by 3 cube can be solved in 20 face turns, where a half turn counts as one, and some position needs 20. The 4.3 x 10^19 positions are split into 2,217,093,120 cosets of a subgroup with 19,508,428,800 elements. Symmetry and a covering argument leave 55,882,296 cosets to solve. The proof is by computation, about 35 processor years.
- read: abstract, introduction and method
- gives: A pattern for proving a worst case without visiting every position by itself: split by a subgroup, drop symmetric classes, and let each solved class cover its neighbours.
- limits: Needs a group with a good subgroup. It gives an upper bound for each class. The lower bound 20 comes from one named position, settled earlier by Reid.
- use: For a turning puzzle with too many positions to list, choose a subgroup of easy positions and solve whole cosets at once.
- for: bound cost example
- where: research/background/algebra.md

### three_power_plans
- cite: Giménez, A. Jonsson, The complexity of planning problems with simple causal graphs, JAIR 2008, https://arxiv.org/abs/1111.0056
- says: Parts have two places, with no circle of dependence. Each part cannot or need not move, or can reverse each move under the same outside conditions, or splits the graph into separate pieces that rely on its first and its second place (Definitions 3.2 to 3.4). A nested plan is found exactly when one exists (Theorem 4.12), in polynomial time (Theorem 4.17). Written out, it has at most (3^n - 1)/2 moves for n parts (Theorem 4.24), or ((1 + 2n/(d+1))^(d+1) - 1)/2 when the longest directed path has d arrows (Theorem 4.23).
- read: theorems
- gives: A ceiling on the play that grows with the depth of dependence and is polynomial for a fixed depth.
- limits: The bounds are for the plan the algorithm writes, which can reach them. A shortest plan may be shorter. Outside the class, plan existence is NP-complete even for two places and a graph that is a tree without directions (Theorem 6.3).
- use: Choose the depth first and the number of parts second. Depth is the setting that lets a play explode, and the bound says how far it can go.
- for: bound cost M
- where: research/background/reconfiguration.md

### unary_graph_shapes
- cite: Brafman, Domshlak, Structure and complexity in planning with unary operators, JAIR 2003, https://arxiv.org/abs/1106.5256 and Katz, Domshlak, New islands of tractability of cost-optimal planning, JAIR 2008, https://jair.org/index.php/jair/article/download/10548/25253/19602
- says: Parts have two places and each move changes one part. If at most one directed path joins any two of n parts, each needs at most n moves (Lemma 1), yet plan existence is NP-complete (Theorem 2). If the graph is a tree without directions and arrows into a part are bounded, plans take polynomial time to find, and so do cheapest plans (Katz and Domshlak, Theorem 3). Graphs without circles can force 2^n - 1 moves (Theorem 3), but a part moves at most once plus the number of directed paths to later parts (Lemma 3).
- read: theorems
- gives: With two-place parts and no circle, a long play needs one part to influence another along many routes.
- limits: Two places only. The counts of moves are not stated for three or more places.
- use: When there is no circle, count the directed paths in the drawing of who opens whom. This bounds the moves of each part before any search. A second route of influence makes room for a longer play.
- for: bound M limit
- where: research/background/reconfiguration.md

### depth_change_bounds
- cite: Bäckström, P. Jonsson, Ordyniak, Novel structural parameters for acyclic planning using tree embeddings, IJCAI 2018, https://www.ijcai.org/proceedings/2018/0647.pdf
- says: Dependence has no circle. Hang the parts on a forest with every arrow going up. The least possible height is the up-depth. In a minimal plan, a part at level x, counted from 1 at a root, changes at most x!(D - 1)^x times, where D is the largest number of places (Lemma 5). Cheapest plans are polynomial for fixed D and up-depth (Theorem 6), but planning is W[1]-hard in the up-depth even with two places (Theorem 7). With arrows going down instead, time is linear for fixed D and depth (Theorem 9).
- read: theorems
- gives: A cap on how often each part moves, from the number of places and the depth alone.
- limits: The authors leave open how to bound the moves by the treewidth of the graph. Finding the best forest is NP-complete (Theorem 3).
- use: Cap the count of moves per part while drawing the parts, for wear and for play time. Many parts with few places on a shallow forest keep an exact solver polynomial.
- for: bound cost
- where: research/background/search_design.md

### part_length_bounds
- cite: Abdulaziz, Gretton, Norrish, A state-space acyclicity property for exponentially tighter plan length bounds, ICAPS 2017, https://users.cecs.anu.edu.au/~charlesg/abdulaziz2017.pdf and Abdulaziz, Berger, Computing plan-length bounds using lengths of longest paths, AAAI 2021, https://arxiv.org/abs/2006.01011
- says: Split the parts into groups whose dependence has no circle. For each group alone, let b bound the sublist diameter: the most moves left after dropping all that can be dropped from any play. Give each group b times one plus the sum of the numbers of groups that depend on it. The sum over all groups bounds the longest shortest play (Theorem 1). If a group can never return to an earlier state, the costliest route through its states bounds it too, adding at each state a bound for the rest (Theorem 2, checked in HOL4).
- read: theorems
- gives: An upper bound on the longest shortest play, put together from small searches on modules.
- limits: The plain diameter of a group is not allowed as b in Theorem 1. Mutual dependence between all parts gives one big group and no gain from Theorem 1. The bounds can be far above the true value.
- use: Bound a large kit from its modules without listing its states. A one-way part, such as a ratchet or a falling pin, cuts the count by its stages.
- for: bound cost
- where: research/background/verification.md

### free_base_loops
- cite: Bridson and Riley, Free and fragmenting filling length, J. Algebra 307 (2007) 171-190, https://arxiv.org/abs/math/0512162
- says: In one explicit group with five generators and five relators, certain words of length 8n+8 contract with peak length of order n if cyclic shifts are allowed. With the base point held fixed they need order 2^n (Theorem A). Other words in the same group still need order 2^n with shifts, but order n if the loop may also be pinched in two (Theorem B). For every finite presentation the number of relator moves is at most exponential in the peak length, even with shifts and pinching (Theorem C).
- read: theorems
- gives: Proof that free recutting, and splitting a loop, can each save an exponential amount of working length.
- limits: Theorem A concerns special words. Whether the worst-case peak with and without shifts can grow differently for some group is left open. Braid words are not treated.
- use: State for each loop puzzle whether the start may slide and whether the loop may split. Price the three versions separately.
- for: word cost bound
- where: research/words/clasp_power.md research/words/band_peak.md research/puzzles/loop_game.md

### filling_length
- cite: Gersten and Riley, Filling length in finitely presentable groups, Geom. Dedicata 92 (2002) 41-58, https://arxiv.org/abs/math/0008030
- says: Take relators of length at most three and a contractible word of length n. If a disc diagram for it has area A and diameter D, the word contracts with peak length at most (2D+1)(log2(A+1)+1)+4D+1+n (Proposition 2). If the number of relator moves is at most a polynomial of degree r, with r at least 2, then a peak of order n^(r-1) log(n+1) suffices (Theorem 1 with Proposition 3).
- read: theorems
- gives: An explicit limit on the slack a loop needs, from the size of one picture of its solution.
- limits: It bounds the peak of some contraction, not one that also uses the fewest moves. It is an upper bound only.
- use: Draw a disc of triangles for a loop puzzle, count triangles and diameter, and read off enough rope or row length for the tray.
- for: word cost bound
- where: research/words/band_peak.md research/puzzles/loop_game.md

### lit_only_grid
- cite: Goldwasser, Wang, Wu, Minimum light numbers in the sigma-game and lit-only sigma-game on unicyclic and grid graphs, Electronic Journal of Combinatorics 18, 2011, P214, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p214
- says: Pressing a cell flips its neighbours, and also itself if it is marked as self-flipping. Compare free pressing with pressing only lit cells. On a grid with both sides at least 2 and at least one self-flipping cell, any change possible by free pressing is possible by lit-only pressing, unless the start is all dark or the target is exactly the set of self-flipping cells lit (Theorem 21). If no cell flips itself, lit-only pressing can always get within two lit cells of what free pressing leaves (Theorem 25).
- read: theorems
- gives: In ordinary Lights Out on a grid, where every press flips the cell itself, allowing only lit buttons removes no solvable start. The ordinary linear test still decides solvability.
- limits: Nothing on how many more presses the lit-only rule costs. That count would have to be measured.
- use: Let a button be pushed only while it stands up. The old test still tells which starts are solvable, but now the order of presses matters, so the same board gives a second challenge.
- for: bound example
- where: research/background/reconfiguration.md

### three_neighbour_sets
- cite: Dukes, Noel, Romer, Extremal bounds for 3-neighbor bootstrap percolation in dimensions two and three, SIAM Journal on Discrete Mathematics 37, 2023, 2088-2125, https://arxiv.org/abs/2209.07594
- says: A cell turns on for good once three neighbours are on. In an a by b by c box with all sides at least 11, the smallest start that fills the box has exactly (ab+bc+ca)/3 cells, rounded up (Theorem 1.6). In an n by n square the smallest number is known for every n (Corollary 1.9). It is (n^2+2n)/3 when n is one less than a power of two, and (n^2+2n+4)/3 rounded up when n is even.
- read: theorems
- gives: A placement puzzle with a proved best score at every square size, for example 5 cells on a 3 by 3 board and 21 on a 7 by 7 board.
- limits: Smaller boxes are only conjectured to follow the same formula. The order of turning on never matters, so the whole challenge lies in the first placement.
- use: Give a 7 by 7 board of latching pegs and 21 starters. Each peg drops once three neighbours are down. The goal is to bring down the whole board, and the count is proved least.
- for: bound cost example
- where: research/background/reconfiguration.md

### dollar_game
- cite: Baker, Norine, Riemann-Roch and Abel-Jacobi theory on a finite graph, Advances in Mathematics, 2007, https://arxiv.org/abs/math/0608360
- says: Each vertex of a connected graph, parallel edges allowed and no loops, holds a whole number of dollars, possibly negative. In a move a vertex gives one dollar along each of its edges, or takes one along each. The goal is no debt. Let g be the number of edges minus the number of vertices plus one. If the total is at least g, every start can be won. For every total at most g-1 some start cannot be won (Theorem 1.9).
- read: theorems
- gives: A sharp count that guarantees every start is solvable, read from the graph alone. Moves can be undone and never change the total.
- limits: No bound on the number of moves. The rank in their Riemann-Roch formula (Theorem 1.12) is NP-hard to compute, https://arxiv.org/abs/1407.6958.
- use: Draw a small network of dials where turning one moves each neighbour by one and itself back by its number of neighbours. Set the total to g so any start can be solved. With g at least 1, total g-1 mixes solvable and unsolvable starts.
- for: bound example
- where: research/background/reconfiguration.md

### tile_tray_scramble
- cite: Morris, Raymer, Mixing time of the fifteen puzzle, Electronic Journal of Probability 22, 2017, https://arxiv.org/abs/1307.7137 with Chu, Hough, Solution of the 15 puzzle problem, preprint, 2019, https://arxiv.org/abs/1908.07106
- says: Numbered tiles slide on an n by n board whose opposite edges are joined, with random moves. Mixing the whole board takes order n⁴ log n moves. The first version of Morris and Raymer proves this up to one more log factor, for a walk that rests half the time. A single tile already needs order n⁴ moves to spread out. The number of tiles at home settles to its final law exactly when the moves outgrow n⁴ (Theorems 1, 2 and 4 of Chu and Hough).
- read: theorems of the preprints, abstract of the journal paper
- gives: Random sliding is a slow scramble. Its length grows faster than the longest shortest solution, which is of order n³ on the ordinary board.
- limits: Joined edges only. No constant is given for small boards. When n is even and the walk never rests, each count of moves reaches only half of the positions.
- use: Do not tell players to slide at random. Lift the tiles and lay them out at random. On an ordinary board, swap two tiles if the layout has the wrong parity. Or print a start drawn evenly by program.
- for: bound cost
- where: research/background/reconfiguration.md

### swap_scramble_rate
- cite: Caputo, Liggett, Richthammer, Proof of Aldous' spectral gap conjecture, Journal of the American Mathematical Society 23, 2010, 831 to 851, https://arxiv.org/abs/0906.1238 with Wilson, Mixing times of lozenge tiling and card shuffling Markov chains, Annals of Applied Probability 14, 2004, https://arxiv.org/abs/math/0102193
- says: Different tiles fill the n places of a graph. Each link swaps its two tiles at random times, at its own rate. For every choice of rates, the spectral gap of the whole arrangement equals that of one tile walking alone (Theorem 1.1). The same holds when tiles share colours (Section 4.1). For a row of n tiles, with one random neighbour pair swapped half the time, order n³ log n steps are needed and enough (Theorem 6 of Wilson).
- read: theorems
- gives: The slowest scrambling rate of a swap puzzle comes from a graph with n points, not from all its arrangements.
- limits: Any two neighbours must be free to swap. Boards with one blank or with forbidden pairs are not covered. The gap alone fixes the scramble length only up to a factor of about n log n.
- use: Compare board shapes for a swap puzzle by this small number. Long thin boards scramble slowly. Add one shortcut link and compute the gain.
- for: bound cost
- where: research/background/algebra.md

### half_diameter_average
- cite: Herman, Pakianathan, On the distribution of distances in homogeneous compact metric spaces, Topology and its Applications, 2015, https://arxiv.org/abs/1407.5607
- says: Take a finite connected graph with n points that looks the same from every point, with greatest distance D. The average distance between two points, each point with itself included, lies between D/2 and (1-1/n)D (Theorem 1.1). It equals D/2 only when every point has one opposite point such that each other point lies on a shortest path between them (Theorem 1.3). Cubes of any dimension attain it.
- read: theorems
- gives: In a puzzle whose free moves form a group and can each be undone in one move, an even random start needs on average at least half the moves of the hardest start.
- limits: Nothing for puzzles with blocked or one way moves. There the longest solution can be far above the average.
- use: If a group puzzle feels too short, a search for rare hard starts can at most double the average length. To get long rare solutions, add moves that depend on the position.
- for: bound limit
- where: research/background/algebra.md

### aimless_solving_time
- cite: Levin, Peres, with Wilmer, Markov Chains and Mixing Times, second edition, 2017, https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf
- says: A player picks evenly among the legal moves of a connected state graph with n positions and m links. Every move can be undone. The mean time to go from a to b and back is 2m times the electrical resistance between a and b, with each link a unit resistor (Proposition 10.7). With no loops or double links it is at most 2nm (Proposition 10.16). In the long run each position is visited in proportion to its number of legal moves (Example 1.12).
- read: theorems and proofs
- gives: An exact number for aimless play, found from one linear system. Dead end branches raise it in step with their links, while the shortest solution stays the same.
- limits: It is the round trip, not one way. Real players do not move at random, and nothing here links the number to felt difficulty.
- use: Report this number next to the shortest solution when ranking layouts. Two layouts with equal shortest solutions can differ greatly in it. It needs no sampling.
- for: bound cost
- where: research/background/human.md

### random_colour_rules
- cite: Anastos, Frieze, On the connectivity threshold for colorings of random graphs and hypergraphs, APPROX/RANDOM 2019 (title there begins On a Connectivity Threshold), https://arxiv.org/abs/1803.05246
- says: Draw random groups of k points, each point in d groups on average, with d a large constant. No group may be all one colour. Put a = ((k-1)d/(ln d - 5(k-1) ln ln d))^(1/(k-1)) and b = 3(ln d)^(3k). With at least a+b+1 colours, with high probability every legal colouring reaches every other by recolouring one point at a time. With at least a+2b+1 colours, order n recolourings are enough (Theorem 1.1).
- read: theorems
- gives: With this many colours, random rules seal off no position, and with the larger number no solution is long in order of growth. Such a draw gives no barrier to solve.
- limits: Only for large d. For ordinary graphs with fewer than about d/ln d colours there is no giant joined region (Molloy, as cited there).
- use: When drawing random colour rules, avoid numbers of colours this large if the puzzle must have walls. Fewer colours do not promise walls, so measure the joined regions with a solver.
- for: bound
- where: research/background/reconfiguration.md

### random_clause_paths
- cite: Wang, Yin, Yu, Zhang, Single-Variable Connectivity in Random k-SAT, preprint, 2026, https://arxiv.org/abs/2611.05981
- says: Random rules on n switches, each banning one setting of k of them, with k large and fixed. Up to a density near (2^k/k)(ln k + ln ln k + 0.871), almost all solutions are joined by legal single flips, and a fast method finds paths of order n flips (Theorem 1.1). From about (2^k/k)(ln k + ln ln k + 0.962) until shortly before solutions vanish, the solutions split into tiny regions far apart. Any single flip path between regions passes settings that break order n rules (Theorem 1.4).
- read: theorems
- gives: A narrow band of rule density where a random switch puzzle turns from open to shattered, while solutions still exist.
- limits: Not for small k such as 3. Below the first mark it says almost all solutions, not all. What happens between the two marks is open. Not yet reviewed.
- use: As a guide only, raise the number of random rules step by step and measure the largest joined region with a solver. Try layouts just before it breaks up. Past that point choose start and goal inside one region.
- for: bound example
- where: research/background/reconfiguration.md

### refusing_neighbours_long
- cite: Jeong, On the diameters of friends-and-strangers graphs, Combinatorial Theory 4(2) (2024), https://arxiv.org/abs/2201.00665, with Akella, Li, Diameter bounds for friends-and-strangers graphs, 2026 (preprint), https://arxiv.org/abs/2509.23511
- says: Neighbours on a full board swap only if they are friends. For every n of at least 2 some board and friendship graph on n places have two connected arrangements exp(c n) swaps apart (Jeong, Theorem 1.3). On a path the distance is at most the number of friend pairs (Theorem 3.3), on a ring at most of order n^4 (Theorem 3.9). If both graphs are connected and their least degrees add to at least 3n/2, every order is reached in at most 3n(n-1)/2 swaps (Akella and Li, Theorem 1.4).
- read: theorems and the construction
- gives: A reversible swap puzzle on a full board can have a shortest solution exponential in its size. Paths and rings never can.
- limits: The construction uses 58L + 2 places for L layers, so long examples are large. Whether a board on which every order is reachable can need more than polynomially many swaps is open.
- use: For long solutions, nest layers so that an outer layer advances only after an inner one has run. For short solutions use a path, a ring or few refusing pairs.
- for: cost bound limit
- where: research/background/reconfiguration.md

### pebble_length
- cite: Nakamigawa, Sakuma, A Structural Characterization of Cubic Complexity in Pebble Motion, 2026 (preprint, version 11), https://arxiv.org/abs/2503.20550
- says: Labelled pieces slide on a graph with N vertices, at least two of them empty, and every arrangement is reachable. The worst shortest solution has order N^3 exactly when the number of gaps is bounded and the graph is one ring of order N with boundedly many bounded graphs added, each touching the rest only within a bounded stretch of the ring (Theorem 47). Trees need at most order N^2 log N (Theorem 1). With boundedly many gaps, two rings of order N meeting at one vertex need exactly that order (Theorem 43).
- read: theorems
- gives: The board map decides the order of the worst solution length. With boundedly many gaps, n pieces need at most order n C D, where D is the diameter and C the longest shortest ring through a place (Theorem 4). Square grids: at most N^(3/2).
- limits: Constants for small boards are not given. One gap is not covered. The bounds are for the worst pair, not for one given pair.
- use: For the longest solutions take one long ring with a small attachment and two gaps. A second long ring or long shortcuts lower the order. For short solutions use short rings or more gaps.
- for: cost bound
- where: research/background/reconfiguration.md

### tiles_that_turn
- cite: Garcia, Hanson, Jensen, Owen, Sliding Block Puzzles with a Twist: On Segerman's 15+4 Puzzle, 2022 (preprint), https://arxiv.org/abs/2210.16930
- says: One gap, and a tile turns by a fixed multiple of 1/m turn when it slides along a given edge. The graph is 2-connected, loopless, not a cycle or one of two small exceptions (Theorem 3), and turns along closed routes give every amount. With the gap home (Theorem 2): on a bipartite graph exactly the even orders are reached, with any turns. If m is even and every cycle has an even number of even-labelled edges, the sign of the order must match the parity of the total turn. Otherwise everything is reached.
- read: theorems
- gives: A solvability test for sliding tiles that also rotate. In the 15+4 puzzle one tile turned by a quarter cannot be fixed, while a swap of two tiles plus one quarter turn can.
- limits: One gap only, and no count of moves.
- use: Give tiles arrows and put hinged or curved cells in the board. Choose labels for the second case, so that half of the states are out of reach and the link between turn and swap is the invariant to discover.
- for: M example bound
- where: research/background/reconfiguration.md

### rim_turn_swap
- cite: Yu, Rus, Pebble Motion on Graphs with Rotations: Efficient Feasibility Tests and Planning Algorithms, Algorithmic Foundations of Robotics XI, Springer 2015, https://arxiv.org/abs/1205.5263
- says: The board is full, and the pieces on any simple ring of the graph may step one place round together. If the graph is 2-connected and not a single ring, every order is reached in O(n^2) turns (Theorem 5). Turning two rings that share a path, then their outer ring back, swaps two neighbours. If the graph has a cut vertex and every edge lies on exactly one ring, all even orders are reached in O(n^2), and all orders exactly when some ring is even (Theorem 2 and the text after it).
- read: theorems and proof of Theorem 5
- gives: Letting the outer rim turn removes the special cases of two faces. Our own listing for two squares that share an edge finds 120 orders without the rim and all 720 with it, each within 7 turns.
- limits: Every ring of the graph must be able to turn. If only chosen faces turn, use turning_faces.
- use: Add a rim turn to two rings that share one path to make every mix solvable and give the player a three-turn swap. Leave it out to keep a hidden invariant.
- for: M cost bound example
- where: research/background/reconfiguration.md

### pebble_growth_rate
- cite: Yokoyama, The exact growth rate of space-optimal reversible pebbling on chains, preprint, 2026, https://arxiv.org/abs/2609.15062
- says: A pebble on place i of a row may be added or removed when i = 1 or place i-1 holds one, with a cap on pebbles in use. Theorems 1.1 and 1.2: to leave one pebble on place n = 2^(p-1) with the smallest possible cap p, the fewest moves are n^(a+o(1)) with a = 1.33174 to five places. Theorem 1.3: for every n with its smallest cap, the same exponent holds for plays that start and end empty and fill every place at some time.
- read: theorems and proof outline
- gives: The true growth of the shortest solution at the tightest cap. The standard recursive method, with exponent log2 3, is not the shortest for long rows.
- limits: A preprint. Its author reports a Lean check of the three theorems. Nothing is claimed here for looser caps.
- use: For a row of latches with the fewest loose pegs, solve short rows exactly and use the exponent to predict longer ones. Do not grade difficulty by the textbook method.
- for: cost bound
- where: research/bars/long_plays.md

### orientation_lattice
- cite: J. Propp, Lattice structure for orientations of graphs, Electronic Journal of Combinatorics 32(4), 2025, first circulated in 1993, https://doi.org/10.37236/9474, https://arxiv.org/abs/math/0209005
- says: Take a finite connected graph and fix, for every closed walk, how many more edges point forward than backward. These orientations form a distributive lattice (Theorem 1). A step reverses all edges at a vertex to which they all point. One vertex is held still, and vertices on forced directed cycles move as one class. With none held still, N(N-1)/2 downward steps suffice for N vertices, which is best possible (Propositions 24 and 25). The spanning trees of a connected graph on the sphere also form a distributive lattice (Theorem 3).
- read: theorems and the historical survey
- gives: One source for many puzzles with a lattice of positions, among them domino flips. That single steps in a finite distributive lattice form a median graph is a standard fact, not taken from this paper.
- limits: Flip distance can be hard in related models. The survey reports that for orientations with fixed indegrees it is NP-complete to tell whether two flips are enough (Aichholzer et al. 2019, not read).
- use: Feed these graphs to a builder that turns median graphs into bars. By `corner_contacts` each has a machine of bars whose contacts block only corners, so they give test inputs with known shortest plays.
- for: M cost bound
- where: research/background/reconfiguration.md

### domino_flips
- cite: N. C. Saldanha and C. Tomei, An overview of domino and lozenge tilings, Resenhas IME-USP 2(2), 1995, 239-252, https://arxiv.org/abs/math/9801111, after N. C. Saldanha, C. Tomei, M. A. Casarin Jr. and D. Romualdo, Spaces of domino tilings, Discrete and Computational Geometry 14, 1995, 207-233, https://doi.org/10.1007/BF02570703
- says: A flip turns two dominoes that fill a 2 by 2 square. On a simply connected region of squares flips join all domino tilings (Theorem 3.1). The fewest flips between two tilings is the sum over vertices of the height difference, divided by 4, or by 3 for lozenges (Theorem 3.2). With independent flips filled in as cubes, the space is contractible (Theorem 3.3). In a planar region with holes, tilings are joined exactly when their flow across every cut agrees, and the distance formula still holds (Theorem 3.4).
- read: theorems of the overview. The 1995 paper in Discrete and Computational Geometry could not be opened.
- gives: The exact length of a shortest play and a test for solvability, both computed from height functions and flows without a search.
- limits: One flip at a time in the plane or on a surface. A flip needs room above the tray or a turning part. Space is different, see `domino_twist`.
- use: In a tray with a hole, a start and a goal with different flow give a pair that cannot be joined. With equal flow the generator can print the exact number of flips without a search.
- for: cost example limit
- where: research/background/reconfiguration.md

### domino_twist
- cite: J. Freire, C. J. Klivans, P. H. Milet, N. C. Saldanha, On the connectivity of spaces of three-dimensional domino tilings, Transactions of the American Mathematical Society 375(3), 2022, 1579-1605, https://arxiv.org/abs/1702.00798 and N. C. Saldanha, Domino tilings of cylinders: the domino group and connected components under flips, Indiana University Mathematics Journal 71(3), 2022, 965-1002, https://arxiv.org/abs/1912.12102
- says: For 1 by 1 by 2 bricks, flips keep a number, the twist, and a class, the flux. A trit moves three bricks inside a 2 by 2 by 2 cube and changes the twist by one. After enough subdivisions of every cube into 5 by 5 by 5, flips alone join two tilings exactly when flux and twist agree (first paper, Theorem 1). In a box over an L by M base, LM even, equal twist suffices once extra height is added, exactly when both sides are at least 3 (second paper, Theorem 1).
- read: theorems
- gives: A number that proves two brick fillings of a box cannot be joined by flips, and a local move that changes it.
- limits: Without subdivision or extra height, equal twist is not enough. A 3 by 3 by 2 box has a filling that allows no flip. Over a 2 by M base, M at least 3, two random fillings of equal twist are almost never joined as height grows.
- use: Ask the player to turn one filled box into another by turning pairs of bricks, with three-brick moves as a costly extra. The twist difference is a lower bound on the number of three-brick moves.
- for: limit example
- where: research/background/reconfiguration.md

### crease_face_flips
- cite: Akitaya, Dujmovic, Eppstein, Hull, Jain, Lubiw, Face flips in origami tessellations, Journal of Computational Geometry, 2020, https://arxiv.org/abs/1910.05667
- says: A move swaps mountain and valley on all creases around one face and must leave every vertex locally foldable. Square grid: every flip is legal and all states are connected (Theorems 3.1, 3.4). Huffman grid: no flip is legal (Theorem 3.5). Miura pattern: all states are connected (Theorem 4.2) and a shortest play is found in polynomial time (Theorem 4.3). On n faces of the triangle lattice 2n flips reach one fixed state (Theorem 5.3), but asking for at most m flips between two states is NP-complete (Theorem 5.4).
- read: theorems
- gives: A family with one move and four behaviours: free, frozen, easy to play best, and easy to finish but hard to play best.
- limits: Only local foldability at each vertex is kept. The whole sheet may still be unable to lie flat. The move is a rule on paper and not a motion of parts.
- use: A tile puzzle on a triangle board where every start can be solved and the challenge is the fewest flips. The Miura case equals recolouring grid squares with three colours.
- for: cost bound
- where: research/background/reconfiguration.md

### turning_gourds
- cite: Hamersma, van Kreveld, Uno, van der Zanden, Gourds: a sliding-block puzzle with turning, 2020, https://arxiv.org/abs/2011.00968
- says: A board of 2n+1 hexagons holds n two-cell pieces that slide, turn or pivot into the one empty cell. Call a board without holes proper if no single cell cuts it and it is not the 13-cell Star of David. On a proper board any two arrangements of the same numbered or colored pieces are joined by O(n^2) moves, and the worst case needs that order (Theorem 9). Finding a placement that matches a colored board is NP-complete with unboundedly many colors (Theorem 1), and randomized polynomial for a fixed number (Theorem 2).
- read: theorems
- gives: A complete rule for which boards without holes are always solvable, for one piece shape and one gap. Unlike the 15 puzzle there is no parity trap.
- limits: Boards with holes have no full answer, and some fail. Finding the shortest solution is left open.
- use: On a proper tray every placement of the same pieces can be reached, so a generator that starts from a real placement needs no solvability test. The authors built one with nine pieces, three colors and 19 cells.
- for: M bound cost example
- where: research/background/reconfiguration.md

### pivoting_robots
- cite: Akitaya, Demaine, Gonczi, Hendrickson, Hesterberg, Korman, Korten, Lynch, Parada, Sacristán, Characterizing Universal Reconfigurability of Modular Pivoting Robots, SoCG 2021, https://arxiv.org/abs/2012.07556 and Akitaya, Arkin, Damian, Demaine, Dujmović, Flatland, Korman, Palop, Parada, van Renssen, Sacristán, Universal Reconfiguration of Facet-Connected Modular Robots by Pivots: The O(1) Musketeers, 2019, https://arxiv.org/abs/1908.07880
- says: Equal hexagons or squares in the plane stay joined by edges and turn one at a time about a shared corner. With the richest turns, hexagons pass between any two connected shapes in O(n^3) moves (Theorem 3 of the first). With restricted turns the move graph can have exponentially many parts (Proposition 1) and reachability is PSPACE-hard (Theorem 4). For squares it is PSPACE-hard under all three sets of turns (Theorems 6 and 7). With the richest turns, at most five extra squares let any shape become a strip in O(n^2) moves, which is worst-case optimal (Theorem 20 of the second).
- read: theorems
- gives: A sharp change caused by the allowed turn or by a few spare pieces. The same shapes go from possibly locked to always solvable.
- limits: Flat shapes of equal units that cling to each other. Five spares are shown to suffice for squares with the richest turns only.
- use: Make a few spare pieces, or one extra kind of turn, the key to a puzzle.
- for: M limit bound example
- where: research/background/reconfiguration.md

### one_rod_many_moves
- cite: Ke, O'Rourke, Lower Bounds on Moving a Ladder in Two and Three Dimensions, Discrete & Computational Geometry 3, 1988, https://doi.org/10.1007/BF02187908
- says: One straight rod without thickness moves among fixed obstacles with n corners in total. In the plane some layouts need order n² simple moves. Among polyhedra in space some layouts need order n⁴. A simple move follows an algebraic curve of fixed degree in the space of poses. The paper quotes algorithms with O(n² log n) and O(n⁵ log n) moves as the best upper bounds then known.
- read: abstract, definitions and part of the proof in space
- gives: Long forced solutions for one loose rod in a fixed cage. In these layouts the way from start to goal is one long chain without shortcuts.
- limits: Growth is polynomial only. Constants are not worked out for printing. A rod with thickness is not treated, although the layouts have slack.
- use: A rod in a fixed cage that must visit many pockets in order. It shows how much length one free body can give before more bodies or moving gates are needed.
- for: bound cost example
- where: research/background/motion.md research/universal/free_plate.md

### short_range_forced_wins
- cite: Bolan, Tsevas, Universality of Infinite Chess, 2026 (preprint), https://arxiv.org/abs/2602.14277
- says: Chess on the whole square grid, infinitely many pieces allowed, where no piece moves more than seven squares in a turn (Definition 5). If Black may also pass, every position White can force has a finite win length (Theorem 3). A win in k then depends on a finite set of squares: any position that agrees there, with the same or smaller fifty move count, is won within k (Lemma 4). Without passing, kings and pawns alone realize every countable ordinal as a win length (Theorem 2).
- read: theorems, and the proof of Theorem 3
- gives: With short moves and a free pass for the defender, a forced win has a fixed length and rests on finitely many squares. In this setting only being forced to move makes endless delay possible (Corollary 4).
- limits: No size is given for the finite set. Stated for chess on a board with no edge, so a cropped board with real edges needs its own check.
- use: For a two player kit cut from an endless board, let the defender pass and keep moves short. Each forced win then rests on a finite region. Check again that the edge does not change who wins.
- for: limit bound
- where: research/background/games.md

### stone_games_local
- cite: Hamkins, Leonessi, Infinite Hex is a draw, Integers 23 (2023) G6, https://arxiv.org/abs/2201.06475
- says: Two players place stones that never move or leave, and each wants to fill one of its own winning sets. Assume no winning set of one is disjoint from a winning set of the other. If a player can force a win in finitely many moves, then that player can win by playing and answering only inside one finite part of the board. So the win length is bounded by about half the size of that part (Theorem 19). Infinite Hex from an empty board is a draw (Theorem 6).
- read: theorems, and the proof of Theorem 18 that Theorem 19 repeats
- gives: On an endless board of this kind, a win that can be forced in finitely many moves can be forced on a finite piece of it.
- limits: Does not cover Go, Gomoku, tic tac toe or Othello. The theorem does not find the finite part, and the paper adds that no procedure can decide in general which positions have one.
- use: Design a placing game on an endless pattern and print only the region that carries the win. Blocking games where both sides cannot succeed qualify.
- for: limit bound
- where: research/background/games.md

### solitaire_army_infinite
- cite: Tatham, Taylor, Reaching Row Five in Solitaire Army, undated manuscript, https://tartarus.org/gareth/maths/stuff/solarmy.pdf
- says: Pegs fill every grid point on and below a line. Finitely many jumps reach row 4, never row 5 (Conway). Now allow infinitely many jumps at distinct real times, with one fixed limit on uses of any point. Then row 5 is reached, using every peg, and no higher row can be. Every such solution has endless increasing and endless decreasing runs of move times (Theorem 2). If each point is used finitely often but with no common limit, a peg can appear from nothing (Section 4).
- read: full
- gives: A clean example where infinite play reaches exactly one row that no finite play does.
- limits: Row 5 needs all the pegs, so no finite army gets there. Jumps are along rows and columns only.
- use: With straight jumps and the army on or below the line, row 4 is the top of any printed board. Row 5 can be shown as an unreachable target, with the weight count as proof.
- for: limit bound example
- where: research/background/reconfiguration.md

### peg_growth_bound
- cite: Vito, Peg solitaire and Conway's soldiers on infinite graphs, 2021, revised (preprint), https://arxiv.org/abs/2109.11128
- says: Peg solitaire on a connected infinite graph, finitely many neighbors at every place. Jumps follow any path of three places, bent or straight. Let d(n) count the places at distance n from a goal. If d(n) is O(g^(en)) with g the golden ratio and some e below 1, then for some n, pegs all starting at distance n or more cannot reach the goal in finitely many jumps (Theorem 2.1). This can fail for e equal to 1. Play through countable infinite stages can be redone as one endless list (Theorem 3.1).
- read: theorems
- gives: A growth test for an unreachable zone on any board, not just the square grid. It also covers boards that allow only straight jumps.
- limits: The ordered stages here exclude the unordered play that reaches row 5. Deciding the exact distance is a separate count for each board.
- use: Measure how fast a board branches. Slow growth means some distance past which no supply of pegs helps. Fast growth alone does not promise that a far goal can be reached.
- for: limit bound
- where: research/background/reconfiguration.md

### clone_escape_bound
- cite: Eriksson, Pebblings, Electronic Journal of Combinatorics 2 (1995) R7, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1r7
- says: One pebble sits in the corner of a quarter plane grid. A move removes a pebble and puts one on the cell above and one on the cell to the right, if both are empty. The ten cells within three steps of the corner can never all be emptied (Kontsevich). If a set whose farthest cell is k steps out can be emptied, clearing it level by level ends by level 2k (Theorem 13). A position is fixed by how often each cell was used (Proposition 14).
- read: theorems
- gives: A finite triangle decides whether a fence can be emptied on the endless board, with its size known in advance.
- limits: This move only, which adds one pebble each time. The first sentence of Theorem 13 looks misprinted, so only its second part is used.
- use: A small board with few pebbles and a fenced corner to empty. Whether the fence can be emptied is settled by a finite check of about 2k levels.
- for: limit bound example
- where: research/background/reconfiguration.md

### lights_out_infinite
- cite: Gonçalves, Gonçalves, Infinite Symmetric Matrices over Z2 and the Lights Out Problem, 2013 (preprint), https://arxiv.org/abs/1306.5007
- says: Take an infinite countable graph where each place has finitely many neighbors. Pressing a place flips its neighbors, and flips itself only if it is marked. Starting from all off, some set of presses, possibly infinite, lights exactly the marked places (Corollary 3.2). In matrix words, an infinite symmetric table of zeros and ones modulo 2 with finitely many ones in each row has its diagonal in its range (Theorem 3.1).
- read: full
- gives: The finite all lights theorem survives on every endless board of this kind, through a choice of agreeing finite blocks.
- limits: Existence only, no pattern and no count of presses. Needs the flips to be mutual. Order of presses plays no role here.
- use: Cut a printed window from the endless answer. Inner cells come out right, and cells on the edge may need presses from outside. Give the edge its own fixed states, or solve the finite board anew.
- for: limit example
- where: research/background/algebra.md

### labelled_discs_room
- cite: Farhana, Filtser, Goldshtein, Unlabeled Multi-Robot Motion Planning with Improved Separation Trade-offs, SoCG 2026, https://arxiv.org/abs/2603.19502
- says: Labelled unit discs move in a polygonal room, holes allowed. If all start and target centres are at least 2 from the walls and at least 2 from each other, a plan exists whenever each disc has its start and target in one component of free space (remark after Theorem 21). The wall distance cannot be lowered: below 2, two discs in a strip may be unable to swap, however far apart the places are (Lemma 23). Without labels, wall distance below 1.5 can already fail (Lemma 22).
- read: theorems and both counterexamples, arXiv version 2
- gives: A simple sufficient condition under which loose discs in a room can never block each other for good.
- limits: For unlabelled discs with centres only 2 apart, the least wall distance is open between 1.5 and 2. Polygonal walls make the question PSPACE-hard for unit discs when no room is guaranteed (Theorem 4 and Corollary 5 in the paper of `sliding_squares`).
- use: Keep every start and goal centre at least one disc diameter from the walls and from all the others, and the tray is always solvable. A tray meant to be a puzzle must break one of these conditions.
- for: M T bound
- where: research/background/motion.md

### six_empty_places
- cite: González, Kahle, Wawrykow, The 15 Puzzle and homological stability in the space direction, 2026 (preprint), https://arxiv.org/abs/2602.21300
- says: n labelled unit squares slide without turning in a w by h rectangle with whole sides. If both sides are at least 3 and at least six unit places are empty, the loops in the position space, counted by first homology, are exactly those of n points in the plane (Theorem 1.5). For k-dimensional holes the sides must be at least k+2 and the empty area at least the larger of (k+1)(k+2) and hk+2, where h is the shorter side (Theorem 1.3).
- read: theorems
- gives: With six empty places and sides of at least 3, the walls and the crowding add no loop class in first homology, whatever the size of the tray.
- limits: First homology, not the fundamental group. Equal squares only. With fewer empty places the theorem says nothing.
- use: In such a tray, first homology holds only the windings of points in the plane. Look for extra stored loops in trays with fewer empty places or a side of 2.
- for: M O bound
- where: research/background/reconfiguration.md

### full_tray_rotations
- cite: Fekete, Kosfeld, Kramer, Neutzner, Rieck, Scheffer, Coordinated Motion Planning: Multi-Agent Path Finding in a Densely Packed, Bounded Domain, ISAAC 2024, https://arxiv.org/abs/2409.06486
- says: Every cell of a polyomino without holes holds one labelled piece. A step turns any disjoint cycles of at least four cells by one place, and two neighbours cannot trade places directly. With two or more covering squares, every order can be reached exactly when 2 by 2 squares cover the board and their overlap graph is connected. A number of parallel steps linear in the number of cells then suffices (Theorem 1, Lemma 2).
- read: proofs of Lemma 2 and Theorem 1, otherwise the statements
- gives: A full board with no empty place can still reach every order, and its outline decides it.
- limits: Theorem 1 does not exclude a single 2 by 2 board, which reaches only 4 of 24 orders. Quarter turns of 2 by 2 blocks alone can reach less: a direct count gives 120 of 720 orders on a 2 by 3 board, all on 2 by 4.
- use: Design a full tray of round turntables. Count the orders when only 2 by 2 windows turn, since the theorem also uses longer loops. A bridge one cell wide divides the puzzle.
- for: M example bound
- where: research/background/reconfiguration.md

### coins_on_square_grid
- cite: Galliot, Gravier, Sivignon, An update on the coin-moving game on the square grid, Games of No Chance 6, 2025, https://arxiv.org/abs/2307.06767
- says: A coin on a square grid may move only to a place beside two others. The span, every place that unlimited added coins could fill, never grows. Pattern A can become pattern B with as many coins if the spans agree, A has two extra coins (the rest still span B) and B two redundant ones (Theorem 3.1). If the span of A is larger, any number of both can fail (Corollary 4.4), but two of each suffice when each component spanned by the rest of A holds at most one component of the span of B (Theorem 3.3).
- read: theorems and the published version
- gives: The span is a visible quantity that only shrinks. It can prove that a picture cannot be reached.
- limits: Theorem 2 of Demaine, Demaine and Verrill, https://arxiv.org/abs/cs/0204002, asks only for containment, which is false. Theorems 3.1 and 3.3 are sufficient, not necessary. Theorem 4.8 adds a case where the span of A is one rectangle and there are enough coins.
- use: Build traps where a careless move shrinks the span and ends the play.
- for: example limit
- where: research/background/reconfiguration.md

### twelve_ball_shuffle
- cite: R. Kusner, W. Kusner, Lagarias, Shlosman, Configuration Spaces of Equal Spheres Touching a Given Sphere: The Twelve Spheres Problem, New Trends in Intuitive Geometry, 2018, https://arxiv.org/abs/1611.10297
- says: Twelve labelled unit balls touch a central unit ball, placed at the corners of an icosahedron. They can be moved, always touching the centre and never overlapping, back to the same twelve places with the labels in any order (Theorem 6.1). For balls slightly larger than the core, every even permutation is still possible (Theorem 6.2).
- read: proofs of Theorems 6.1 and 6.2
- gives: A shuffle puzzle on a sphere with twelve pieces, all held against one core, that reaches every order.
- limits: Whether every arrangement of twelve touching balls is connected is a conjecture (6.4). The move used for odd orders puts six balls around the equator, so it needs balls no larger than the core. That larger balls never allow an odd order is also a conjecture (6.7).
- use: Hold twelve numbered balls on a round core by a cage or magnets. Make them slightly smaller than the core, because at equal size the odd move has no clearance. Slightly larger balls may leave only the even orders.
- for: T example
- where: research/background/precedents.md

### lift_and_place
- cite: Bereg, Dumitrescu, The Lifting Model for Reconfiguration, Discrete and Computational Geometry 2006, https://doi.org/10.1007/s00454-006-1239-x
- says: A move lifts one disc and sets it down in any free spot of an unbounded table. Between two patterns of n equal, interchangeable discs n + O(n^(2/3)) moves always suffice, and some pairs need n + Omega(n^(1/2)) (Theorem 1). For discs of any sizes 9n/5 moves suffice, and some pairs with all sizes different need floor(5n/3) (Theorem 4).
- read: theorems and the proof of Theorem 4
- gives: A baseline for the cost of overlap alone, when nothing blocks the way.
- use: Compare the shortest play of a tray with the count when pieces may be lifted. The difference is the part of the difficulty that comes from being trapped.
- for: cost bound
- where: research/background/reconfiguration.md

### three_layer_table_moves
- cite: De Loera, Onn, Markov bases of three-way tables are arbitrarily complicated, J. Symbolic Computation 41 (2006) 173-181, https://doi.org/10.1016/j.jsc.2005.04.010
- says: A Markov basis is a set of moves that joins all nonnegative integer tables with the same line sums, for every choice of sums. For r by c by 3 tables and any nonnegative integer vector d there are r and c for which every Markov basis has a move that contains d among its entries (Theorem 1.2). For any finite set D of nonnegative integers some line sums let one chosen cell take exactly the values in D (Theorem 1.1).
- read: theorems
- gives: With three layers no bound on the size of a move works for all block sizes and totals. Flat tables differ: moves with entries 0, 1 and -1 are enough.
- limits: The tables grow with d and D. Cells are not limited to 0 and 1.
- use: A cell that can show only chosen values. Suitable totals in a three layer block let one cell hold only 0 or 2, never 1, as the 6 by 4 by 3 example shows.
- for: M limit example
- where: research/background/reconfiguration.md

### ryser_interchanges
- cite: Ryser, Combinatorial properties of matrices of zeros and ones, Canadian J. Math. 9 (1957) 371-377, https://doi.org/10.4153/CJM-1957-044-3
- says: Give the number of filled cells in every row and column. Push all cells of each row to the left and count the columns. A filling exists exactly when the wanted column counts are majorized by these (Theorem 2.1). Any two fillings with the same counts are joined by interchanges, each changing a two by two minor from one diagonal pair to the other (Theorem 3.1). Gale found the existence condition independently.
- read: proof
- gives: An exact test for existence and a connected solution graph. A filling is the only one with its counts exactly when it contains no two by two swap, in rows and columns that need not be adjacent.
- limits: Two states per cell and two directions. Nothing is said about the least number of swaps.
- use: A peg board with row and column counts. All fillings are reachable by one kind of four hole move. Check uniqueness by looking for a swap.
- for: M bound
- where: research/background/reconfiguration.md

### three_shadow_volume
- cite: Balister, Bollobás, Projections, entropy and sumsets, Combinatorica 32 (2012) 125-141, https://doi.org/10.1007/s00493-012-2453-1, https://arxiv.org/abs/0711.1151
- says: The Loomis-Whitney inequality, restated here: for a body in n dimensions, its volume to the power n - 1 is at most the product of its n shadows along the axes. The Box Theorem of Bollobás and Thomason, also restated, gives a box of the same volume whose every coordinate shadow is no larger than that of the body.
- read: theorems
- gives: A machine whose legal positions are fixed by three mazes with A, B and C open cells has at most the square root of ABC positions. This follows by drawing each position as a unit cube.
- limits: A bound on the number of positions, not on distance or connectedness. Corridor mazes may stay far below it.
- use: A quick size check for a rod cube: a wanted puzzle with N positions needs three mazes whose open cell counts multiply to at least N².
- for: M bound cost
- where: research/universal/hole_free.md

### exact_grid_snakes
- cite: Niu, The maximum area of a snake polyomino in a 12 by n rectangle, preprint 2026, https://arxiv.org/abs/2611.26640 and Blondin Massé, Goupil, Snake Polyominoes of Maximal Area in a Rectangle, EPTCS 445, 2026, https://arxiv.org/abs/2606.13155
- says: T(m,n) is the largest number of cells of a path in the m by n grid in which only consecutive cells share a side. For every height m up to 12, T is known for all n, as a linear part plus a repeating correction from some length on (Niu, Theorem 2 and Tables 1 to 3). Squares with sides 3 to 12 give 7, 11, 17, 24, 33, 42, 53, 64, 77, 92. Heights 1 to 5 were settled first (Blondin Massé and Goupil, Theorem 2).
- read: theorems and tables
- gives: Our remark: the longest shortest play of two bars with k places each is T(k,k) - 1. Poses are grid cells and any cell can be forbidden. For k = 3 to 12: 6, 10, 16, 23, 32, 41, 52, 63, 76, 91.
- limits: Heights 6 to 12 rest on a computer calculation, checked by two programs, in a preprint. For sides 13 to 17 OEIS A331968 lists computed values 107, 123, 142, 162, 182. Beyond that only the rate in `grid_snakes` is known. Three bars are not covered.
- use: Choose the size of a two-slider puzzle from the table. A 7 by 7 contact plate can force 32 moves and never more. The same numbers bound a single groove on a tile board that never touches itself.
- for: cost bound example
- where: research/bars/long_plays.md

### smallest_chase_boards
- cite: Turcotte, Yvon, 4-cop-win graphs have at least 19 vertices, Discrete Applied Mathematics 301, 2021, https://arxiv.org/abs/2006.02998 and Baird and six others, On the minimum order of k-cop-win graphs, Contributions to Discrete Mathematics 9, 2014, https://arxiv.org/abs/1308.2841 and Sullivan, Townsend, Werzanski, The 3x3 rooks graph is the unique smallest graph with lazy cop number 3, preprint 2016, https://arxiv.org/abs/1606.08485
- says: Chasers and one runner take turns on a connected board, and all see everything. Every board with at most 9 stops falls to two chasers. With 10 stops only the Petersen graph needs three (Baird, Theorems 1 and 2). The smallest board that needs four has 19 stops (Turcotte and Yvon, Corollary 7.2). If only one chaser may move per turn, every board with at most 8 stops falls to two, and with 9 stops only the 3 by 3 rook board needs three (Sullivan, Theorems 2.4 and 3.1).
- read: theorems
- gives: The least boards on which a team of two or three must fail. On the n by n rook board exactly n chasers are needed when one moves per turn (Sullivan, Theorem 2.3).
- limits: For 19 stops the Robertson graph is not proved to be the only board. Parts of the proofs are computer searches.
- use: Print nine stops in three rows and three columns, where a move goes anywhere in the same row or column. Two chasers who share one move per turn cannot force a win, three can. One more pawn decides it.
- for: bound example
- where: research/background/games.md

### slowest_lone_chaser
- cite: Offner, Ojakian, Capture-time extremal cop-win graphs, Discussiones Mathematicae Graph Theory 41, 2021, https://arxiv.org/abs/1703.04427 and Kinnersley, Bounds on the length of a game of Cops and Robbers, Discrete Mathematics 341, 2018, https://arxiv.org/abs/1706.08379
- says: Take boards with n stops on which one chaser always catches one runner, both with full sight. With two-way lines the longest forced chase takes exactly n - 4 rounds for every n from 7 on (known before), and for n from 9 on all boards that reach it are described (Offner and Ojakian, Theorem 4.3). With one-way lines, where every stop can still be reached from every other, the longest forced chase grows like n^2 (Kinnersley, Theorem 5.1).
- read: theorems
- gives: A clear gap between two-way and one-way lines. One-way lines allow a chase of quadratic length where two-way lines allow only a linear one.
- limits: The quadratic bound has no exact constant. Both results assume best play by both sides.
- use: A chase for one hunter needs one-way steps if it must be long on a small board. With two-way lines a hunter who may choose the first stop is done after at most n - 4 rounds.
- for: cost bound example
- where: research/background/games.md

### two_chasers_grid
- cite: Mehrabian, The capture time of grids, Discrete Mathematics 311, 2011, https://arxiv.org/abs/1008.4424
- says: Two chasers, who may both move in each turn, hunt one visible runner. On the m by n square grid they need exactly floor((m+n)/2) - 1 rounds under best play (Corollary 3). More generally, on the product of any two trees the number is half the longest distance, rounded down (Theorem 2).
- read: theorems
- gives: An exact move count for the most natural chase board, and for every board whose state is a pair of places in two tree mazes.
- limits: Both chasers may choose their starting stops. Products of three trees are not timed.
- use: Set the par of a printed chase on squares. On 8 by 8 it is 7 rounds. Against a runner who plays well, a challenge that asks for fewer cannot be met.
- for: cost bound example
- where: research/background/games.md

### longest_chases
- cite: Brandt, Emek, Uitto, Wattenhofer, A Tight Lower Bound for the Capture Time of the Cops and Robbers Game, ICALP 2017, https://doi.org/10.4230/LIPIcs.ICALP.2017.82 and Kinnersley, Bounds on the length of a game of Cops and Robbers, Discrete Mathematics 341, 2018, https://doi.org/10.1016/j.disc.2018.05.025 and Kinnersley, Cops and Robbers is EXPTIME-complete, Journal of Combinatorial Theory B 111, 2015, https://arxiv.org/abs/1309.5405
- says: Fix a number k of chasers, at least 2. Among two-way boards with n stops on which k chasers win and fewer do not, the longest forced chase grows like n^(k+1) (Kinnersley, Theorem 4.6). Brandt and others prove the lower bound independently with an explicit form: for some constant a, infinitely many such boards need at least (n/(ak))^(k+1) rounds (Theorem 1). If the board and k are both given, deciding whether k chasers can win is EXPTIME-complete. For each fixed k it is polynomial.
- read: theorems
- gives: The general upper bound counts all placements of the pieces, and this shows that the bound has the right power. For each fixed k a chase can last for a fixed share of all positions.
- limits: The constants are small, so the boards are large. Nothing is said about planar boards.
- use: A few identical pieces on one plain graph, with one free opponent, already give very long forced play. Compare this with machines in which each part has its own track.
- for: cost limit bound
- where: research/background/games.md

### chasers_must_approach
- cite: Offner, Ojakian, Comparing the power of cops to zombies in pursuit-evasion games, Discrete Applied Mathematics 271, 2019, https://arxiv.org/abs/1809.03049 and Bartier and four others, A note on deterministic zombies, Discrete Applied Mathematics 301, 2021, https://arxiv.org/abs/2008.03587
- says: Every chaser must move in every turn and must get closer to the visible runner. Only the choice between shortest routes is free. For all m at least k at least 1 some board needs k free chasers but m forced ones (Offner and Ojakian, Theorem 3.4). The n-cube needs exactly 2n/3 forced chasers, rounded up (Theorem 4.1). For a product of two boards the sum of their numbers is enough (Bartier and others, Theorem 1.3).
- read: theorems
- gives: One added rule, always approach, can make a winning team useless by any factor. On the 5-cube four forced chasers are needed where three free ones are enough.
- limits: The boards of Theorem 3.4 are built for the proof, and nothing is said about the smallest ones. Bartier and others (Theorem 1.4) get large forced teams from rings that share one stop. The chasers pick their starting stops.
- use: A solo puzzle where the player runs and the pawns obey one printed line. On a ring of five or more stops, pawns standing together never catch a runner who keeps two stops ahead. The puzzle is to bring them together first.
- for: bound example
- where: research/background/games.md

### sweep_without_return
- cite: Bertschinger, Meghana M. Reddy, Mann, Lions and Contamination: Monotone Clearings, SWAT 2022, https://doi.org/10.4230/LIPIcs.SWAT.2022.17
- says: All stops without a guard start dirty. In each round the guards step at once, and dirt spreads to every unprotected neighbour, except along a line a guard is using. To clean the n by n grid so that no clean stop gets dirty again, n guards are needed (Theorem 2.4), and n are enough. For every k at least 2 some board can be cleaned by k guards only if clean stops are given up again (Theorem 2.5). Clearing without losses also works moving one guard at a time (Theorem 3.3).
- read: theorems
- gives: A natural search for an unseen runner in which going backwards is sometimes required. The paper contrasts this with classical graph searching, where it never saves a searcher.
- limits: Whether fewer than n guards can clean the n by n grid with losses is open. The boards of Theorem 2.5 are glued from grids.
- use: A hidden runner puzzle with two-sided tiles, dirty and clean. Boards of the second kind look stuck to a player who will not let clean tiles turn back.
- for: B bound example
- where: research/background/hidden_state.md

### fast_runner_grid
- cite: Kinnersley, Townsend, Catching an infinitely fast robber on a grid, Discrete Applied Mathematics 320, 2022, https://arxiv.org/abs/2107.14193
- says: The runner is visible and may run any distance along stops that hold no chaser. Chasers move one step. On the n by n grid exactly n - 1 chasers are needed for odd n from 3 on, and n - 1 or n for even n from 4 on (Theorem 2.4).
- read: theorems
- gives: With ordinary speed two chasers are enough on every grid (`two_chasers_grid`). Free running alone raises the number from two to about the side of the board.
- limits: The even case is not decided. For the n by n by n grid and large n only bounds are known, above 0.7172 n^2 (Theorem 3.6) and about 0.75 n^2 (Theorem 3.1).
- use: A runner that may slide any free distance needs a wall of chasers. On 5 by 5 use four pawns, since three always fail.
- for: bound example
- where: research/background/games.md

### chain_three_stations
- cite: Domshlak, Dinitz, Multi-Agent Off-Line Coordination: Structure and Complexity, European Conference on Planning 2001, https://aitopics.org/doc/conferences:F3A973EC
- says: Parts stand in a row. Each move changes the value of one part and may ask only for values of that part and of the part just before it. With three values per part there are solvable cases whose shortest plans are exponentially long in the number of parts.
- read: secondary
- gives: Three stations per part are enough for exponentially long plays in a row with one-way influence. With two stations each of n parts needs at most n moves, see `unary_graph_shapes`.
- limits: Read only as reported by Giménez and Jonsson (2009), see `chain_five_places`. Whether a plan exists was still open there for three and four values.
- use: For a long play from a row of bars, give each bar three stations and gate the passages between them by the bar before. With two stations, a long play needs a part that influences another along more than one route.
- for: M cost limit bound
- where: research/bars/long_plays.md

### hanoi_move_graphs
- cite: Berend, Sapir, Exponential vs. Subexponential Tower of Hanoi Variants, J. Graph Algorithms Appl. 20(2), 2016, https://doi.org/10.7155/jgaa.00403
- says: The pegs are points of a strongly connected directed graph with at least three points, and disks move only along arrows. The moves needed in the worst case grow slower than every exponential in the number of disks exactly when, after taking away some one peg, at least three others can still all reach each other (Theorem 2). So three pegs are always exponential. With four or more, the exponential graphs are one directed cycle through all pegs, with or without some reversed arrows, no two adjacent (Proposition 2).
- read: theorems
- gives: A test by eye for which one-way layouts of posts keep a stacking puzzle long, for any number of posts.
- limits: It sorts growth rates and gives no exact counts for a given graph.
- use: Put channels with one-way gates between posts. A ring of four posts with one-way channels stays exponential. A further post beside three that reach each other makes long towers much cheaper. Choose the layout by the theorem, then count with the solver.
- for: M cost bound example
- where: research/background/reconfiguration.md

### four_peg_hanoi
- cite: Bousch, La quatrième tour de Hanoï, Bull. Belg. Math. Soc. Simon Stevin 21(5), 2014, https://doi.org/10.36045/bbms/1420071861 and Bousch, La Tour de Stockmeyer, Sém. Lothar. Combin. 77, 2017, B77d, https://www.mat.univie.ac.at/~slc/wpapers/s77bousch.pdf
- says: With four pegs, moving N disks from one peg to another takes at least the sum over k from 0 to N-1 of 2^t(k), where t(k) is the largest p with p(p+1)/2 at most k. The known method reaches this, so the count is exact. In the star, where each move must start or end on the middle peg, moving N disks between two outer pegs takes exactly twice the sum of the N smallest numbers of the form 2^a 3^b.
- read: introduction of the 2017 paper, which also reports the 2014 result
- gives: Exact counts for two four-post layouts. Eight disks need 33 moves with free moves, and four disks on the star need 20.
- limits: Only whole towers from one peg to another. Five or more pegs are not settled by these papers.
- use: A star of three outer posts and one middle post forces a visit to the middle by its channels alone. The printed sheet can state the exact fewest moves for each number of disks.
- for: cost example
- where: research/background/reconfiguration.md

### inglenook_shunting
- cite: Blackburn, Inglenook Shunting Puzzles, Electron. J. Combin. 26(2), 2019, P2.8, https://arxiv.org/abs/1810.07970
- says: There are w different wagons, s dead-end sidings with room m_1 to m_s, and an engine track with room for h. A move shifts a block of end wagons between the engine track and one siding. For w, s and h above 1, every arrangement can be reached exactly when (h-1) + m_1 + ... + m_s is at least w plus the largest of h-1, m_1, ..., m_s (Theorem 1). Then 2w^2 + 12w - 10 moves are enough. In one family with h = 1 some starts need at least (w^2-1)/2 (Theorem 7).
- read: theorems
- gives: An exact rule for how much free room a sorting yard needs, with worst cases of order w squared. In the classic yard with eight wagons, sidings of 3, 3, 5 and h = 3, some starts need 18 moves to line up five chosen wagons.
- limits: The figure of 18 is stated without proof and allows starts with wagons on the engine track. Wagons do not turn, and no siding is open at both ends.
- use: Sliding pieces in three blind channels off one shared channel. Choose channel lengths at equality, so that everything can be reached with no spare room, and let the goal picture be an order.
- for: M cost limit bound example
- where: research/puzzles/puzzle_ideas_sliding.md

### lit_only_classes
- cite: Huang, Lit-only sigma-game on nondegenerate graphs, J. Algebraic Combin. 41, 2015, 385-395, https://doi.org/10.1007/s10801-014-0540-7 , read at https://arxiv.org/abs/1209.1233
- says: Lights sit on the points of a connected graph. Pressing a lit point flips its neighbors and not itself. Unlit points cannot be pressed. Suppose the neighbor matrix is invertible mod 2 and the graph is not a line graph. Then patterns fall into exactly three classes that cannot be left: all dark, and two more told apart by a quadratic form mod 2 (Theorem 3.1). Every pattern can be brought down to at most two lights (Theorem 3.2).
- read: theorems
- gives: One bit decides which lit patterns reach each other, for any layout of buttons that meets the two conditions. If the graph is also bipartite and some point has an even number of neighbors, one light is always enough (Corollary 3.3).
- limits: No count of presses. Line graphs are treated in other papers, and graphs with a singular matrix are left open here.
- use: Draw a button layout, check both conditions, and compute the bit for start and goal, neither all dark. If the bits agree, the goal can be reached. If they differ, it is proved impossible.
- for: M limit example
- where: research/background/algebra.md

### hanoi_one_way
- cite: Azriel, Berend, On a question of Leiss regarding the Hanoi Tower problem, Theoret. Comput. Sci. 369, 2006, https://doi.org/10.1016/j.tcs.2006.09.019
- says: Disks move only along the arrows of a directed graph on n pegs, from a start peg to a goal peg. For some graphs any number of disks can be moved. For the others there is a largest number. Let g(n) be the biggest of these largest numbers over all such graphs with n pegs and all choices of start and goal. Then g(n) is at most C n^((1/2) log2 n), and for each e > 0 it is at least C_e n^((1/2 - e) log2 n).
- read: abstract
- gives: One-way layouts where play is possible up to a fixed number of disks and impossible with one more. That number can grow faster than every power of n.
- limits: No exact g(n) for small n was seen. The test for graphs that take any number of disks is due to Leiss and is not stated here.
- use: With one-way gates in the channels, the number of disks alone can turn a solvable kit into an impossible one. Find the limit for a small layout by search before printing.
- for: M limit bound
- where: research/background/reconfiguration.md

### hanoi_first_choice
- cite: Romik, Shortest Paths in the Tower of Hanoi Graph and Finite Automata, SIAM J. Discrete Math. 20, 2006, https://arxiv.org/abs/math/0310109
- says: Take three pegs and any two arrangements of the same disks. On a shortest play the largest disk that must move does so once or twice. A machine with finitely many states that reads the pegs of the disks in both arrangements, from that disk down, decides which, or finds a tie. For random arrangements the average number of disks it has to read tends to 63/38 from below (Theorem 3).
- read: theorems
- gives: A quick rule for the main choice in a shortest play between any two arrangements. On average fewer than two disks must be read to settle it.
- limits: Three pegs with free moves only.
- use: Challenge cards with odd starts and goals instead of full towers. Pick pairs where the machine must read many disks before it decides, since there the small disks settle which way the largest should go.
- for: cost example
- where: research/background/human.md

### nary_without_long_key
- cite: Goh, The Design of N-ary Mechanical Puzzles, designer's article, updated 2014, https://puzzles.schwandtner.info/compendium/extras/Design%20of%20N-ary%20Mechanical%20Puzzles%2015122014.pdf
- says: Designs with m similar stages of n states whose move count grows like n^m, without a key piece that grows with m. The Power Tower burr, by Krijnen and Goh, uses one piece per stage, in two mirrored shapes. Bases may differ between stages, with a recursion for the count. Slots and Pins, two states per stage, takes 5, 13, 29 and 61 moves for one to four stages. Without short stops at the track ends many designs grow only like m^2.
- read: full text, figures not seen
- gives: Physical forms for long forced play. The Slots and Pins counts are those of our five-place chain, 4(2^n-1), plus one. Only the counts were compared, not the slots with the chain's five places.
- limits: Formulas come with designs and computer solutions, not proofs. Clearances are not given.
- use: Model one Slots and Pins stage as a table of allowed place pairs and compare it with the chain. If they match, its pieces are a tested layout for the chain.
- for: M cost example
- where: research/bars/long_plays.md

### chinese_rings_forms
- cite: Schwandtner, Compendium of Chinese-Rings-Like Puzzles, online catalogue, https://puzzles.schwandtner.info/compendium/definition.html
- says: A puzzle is in the class if it has m similar pieces with n places each, at least two, extends to other m, and follows one uniform rule: a piece changes place only when the others stand in certain places. The number of places does not fix the growth. Crazy Elephant Dance has three places and is listed with 3(2^m-1)-2m moves. Listed growth runs from a square in m, through powers of the golden ratio, to 2*15^(m-1) and (m-2)!.
- read: definition page and the printed list searched for lengths
- gives: One checklist for naming such a puzzle, and many built forms to compare, among them rings, mazes, sliders, burrs and boxes.
- limits: A catalogue without proofs. Some lengths are only growth rates guessed by analogy. In the (m-2)! design the number of places grows with m.
- use: Look up a new recursive design here before calling it new. State places per part and growth of the solution as two separate numbers.
- for: cost example
- where: research/bars/long_plays.md research/background/precedents.md

### panex_counts
- cite: Manasse, Sleator, Wei, Baxter, The Panex Puzzle, written 1983, in A Tribute to a Mathemagician, A K Peters, 2004, https://mail.puzzleworld.org/SlidingBlockPuzzles/panex/panex5.pdf
- says: Two towers of n tiles in side tracks trade places through a middle track. Tile i can sink only to depth i. Moving one tower to the middle needs exactly T(n) moves for n at least 3, which grows like (1+sqrt 2)^n. For n at least 5 a swap needs at least 4(T(n)+T(n-1)-2) moves, and a given method takes U(n). For ten tiles these are 27,564 and 31,537. Search shows U(n) is best for n from 5 to 8.
- read: full
- gives: A plain start and goal where hidden tongues enforce the rule, and a lower bound from positions that no play can avoid.
- limits: U(n) is not proved best for every n. The puzzle's web page (https://www.baxterweb.com/puzzles/panex/) reports later searches that confirm it for nine to thirteen tiles.
- use: Stops of different depth enforce order by shape alone. Small versions with three or four tiles need 42 and 128 moves. Use unavoidable positions to prove lower bounds for stacked sliders.
- for: bound cost example
- where: research/bars/long_plays.md

### helpers_keep_memory
- cite: Sethna, Dahmen, Kartha, Krumhansl, Roberts, Shore, Hysteresis and hierarchies: dynamics of disorder-driven first-order phase transformations, Physical Review Letters 70, 3347 (1993), https://arxiv.org/abs/cond-mat/9210018
- says: Two-state parts share one slow push, and a part that switches up only ever makes the others easier to switch up. Then order is kept: a lower state under a lower push stays lower (Middleton's no passing rule). It follows that a trip from push A to push B that never leaves the range between them ends in a state that depends only on B, not on the route. Returning to a turning point restores the state it had.
- read: proof
- gives: Such a box tells no stroke from one, but cannot count repeats of the same stroke. Any counter on one knob needs a part that hinders another.
- limits: Enough, not necessary. Computed chains of parts that hinder each other also return exactly from the fully switched state ([Deutsch, Dhar and Narayan](https://arxiv.org/abs/cond-mat/0310484)).
- use: Check a one-knob latch design by signs. If every snap helps its neighbours, wiggling inside a range is harmless and one full stroke resets it. Add a hindering link only where repeats should matter.
- for: limit O
- where: research/background/physics.md research/travel/claw_ring.md

### loops_make_trees
- cite: Mungan, Terzi, The structure of state transition graphs in systems with return point memory: I. General theory, Annales Henri Poincaré 20, 2819 to 2872 (2019), https://arxiv.org/abs/1802.03096
- says: Finitely many states, one knob. Suppose that within every loop, coming back to an end of the loop restores the state there. Then each loop splits into two or at most three separate smaller loops, so loops nest as an ordered tree (Theorem 3.12). The states reachable inside a loop form a planar graph (3.14). If parts also keep order, as in `helpers_keep_memory`, periodic turning is caught in a loop by the end of its first period (5.9).
- read: theorems
- gives: A shape test. A map whose loops do not nest this way cannot come from parts that only help each other.
- limits: It does not say how separate loops join, or which trees real springs realize. Without kept order the lead-in can be as long as one likes and the response can take several periods to repeat.
- use: Draw the wanted map of a one-knob lock first. If its loops cross, or the part inside a loop cannot be drawn flat, plan a hindering part from the start.
- for: limit bound O
- where: research/background/folding.md research/background/physics.md

### states_from_return_order
- cite: Terzi, Mungan, State transition graph of the Preisach model and the role of return-point memory, Physical Review E 102, 012122 (2020), https://arxiv.org/abs/2001.08486
- says: n independent two-threshold parts share one knob, all thresholds different. Number them in the order they switch on and list the order in which they switch off. That list fixes the graph of states reachable from all off, and the graph gives back the list, so there are n! graphs. The number of reachable states is the number of increasing subsequences of the list, the empty one included. For a random list its mean grows like exp(2 sqrt(n)) / n^(1/4), up to a constant.
- read: theorems
- gives: An exact count. It runs from n + 1 states when the last part on is the first off, to 2^n when the first on is the first off.
- limits: Independent parts only. That the length of the subsequence counts the needed reversals is used here and proved in another paper.
- use: Choose the release order of n detents on one knob to set how many positions a solver can meet and how many turns back the deepest one needs.
- for: bound cost word
- where: research/background/folding.md research/travel/claw_ring.md

### two_snap_graphs
- cite: van Hecke, Profusion of transition pathways for interacting hysterons, Physical Review E 104, 054608 (2021), https://arxiv.org/abs/2107.06556
- says: Two parts with an on and an off threshold share one knob, and the state of each shifts the thresholds of the other by fixed amounts. Exactly 11 response graphs occur when only the resting ends of a cascade count, and Table I gives exact inequalities for each. Without the shifts there are two. With three parts, sampling found more than 15,000 graphs against six, and over 62 percent break return memory.
- read: theorems and main text
- gives: The full menu for two coupled snaps, each with a recipe for its thresholds.
- limits: The figures for three parts are computed and still growing. The model gives no answer when two parts are ready at once or a cascade never ends. It does not say which shifts real springs can make.
- use: Pick one of the 11 graphs as a small one-knob lock, read off its inequalities, and cut two coupled detents with the widest margins.
- for: bound limit example
- where: research/background/physics.md research/tracks/detents.md

### springs_line_or_plane
- cite: Shohat, van Hecke, Geometric control and memory in networks of hysteretic elements, Physical Review Letters 134, 188201 (2025), https://arxiv.org/abs/2409.07804
- says: Springs that snap between two branches share one slow pull. In a row they hinder each other. Side by side, with one shared spring, they help each other (formulas 3 and 4, for springs equally stiff on both branches). Both layouts fix the order of thresholds, so no state needs several pull cycles to return. Three such springs meeting at a free point in the plane can need two cycles. For small jumps the sign and size of each link there follow from the angles between springs and to the pull (5).
- read: main text, not the supplement
- gives: A way to choose the sign and strength of a link by layout alone.
- limits: The two-cycle hub is simulated. A [random search](https://arxiv.org/abs/2101.01240) found no such repeat with two parts, none with three whose links are equal both ways, and repeats of up to five cycles with up to nine. No general bound was found.
- use: Put snaps in a row where one should delay another, side by side where one should trigger the next. Use a three-armed hub for a lock that opens on every second pull.
- for: example limit
- where: research/background/folding.md research/background/physics.md

### lower_bound_certificates
- cite: Dold, Helmert, Nordström, Röger, Schindler, Pseudo-Boolean Proof Logging for Optimal Classical Planning, ICAPS 2025, https://arxiv.org/abs/2504.18443, and Traytel, Lower_Bound_Certificates_Planning, Archive of Formal Proofs, 2026, https://www.isa-afp.org/entries/Lower_Bound_Certificates_Planning.html
- says: A planner can write a certificate that every plan costs at least B. With no bound on cost, the same method certifies that no plan exists. A separate checker tests it with linear inequalities over yes or no variables and never sees the planner. The Isabelle theory proves that a valid certificate implies the bound. It also proves that a suitable record of a finished A* search, with pattern database or max heuristics, gives a valid certificate.
- read: abstract of the paper, description of the formal theory
- gives: A way to show that a stated shortest solution is shortest without trusting the solver. The checker and the encoding of the puzzle must still be trusted.
- limits: For plans with yes or no facts and action costs, one agent, full information. The certificate from A* grows with the number of settings searched. We found no such certificate for a hidden state puzzle.
- use: Ship each puzzle with its solution and a certificate that no shorter one exists. Our own check then replaces a second full search.
- for: E cost
- where: research/background/verification.md

### hanoi_rocq
- cite: Théry, Proof Pearl: Playing with the Tower of Hanoi Formally, ITP 2021, https://doi.org/10.4230/LIPIcs.ITP.2021.31, with Rocq code at https://github.com/thery/hanoi
- says: Rocq checks exact shortest counts between two full towers. With four pegs and n discs the count is the sum over i from 0 to n-1 of 2^t(i), where t(i) is the largest m with m(m+1)/2 at most i. The proof follows Bousch. A second file gives the exact count with four pegs when every move must start or end at one centre peg, between two outer pegs. Three pegs in a row are also treated.
- read: theorem statements in the code for the results with four pegs and with three in a row, README, parts of the paper
- gives: The machine check of Bousch's two theorems, lower bound included. It is a model of an optimality proof for every size at once.
- limits: Full towers on single pegs. Five or more pegs are not settled by these files. The lower bound needs a special potential, not a general method.
- use: Use the two formulas as tests of our shortest path solvers. Copy the pattern of a potential on settings when a family needs an exact count for all sizes.
- for: cost example
- where: research/background/verification.md

### empty_hexagon_lean
- cite: Subercaseaux, Nawrocki, Gallicchio, Codel, Carneiro, Heule, Formal Verification of the Empty Hexagon Number, ITP 2024, https://doi.org/10.4230/LIPIcs.ITP.2024.35
- says: Any 30 points in the plane with no three on a line include six that form a convex hexagon with no other point inside. Lean proves this from one stated premise: a certain yes or no formula has no solution. The Lean part covers the step from points to signs of turns and the removal of symmetric cases. The authors refuted the formula that Lean produced in about 25,900 processor hours, and a verified checker tested each part.
- read: introduction, sections on symmetry and on the solver run, and the theorem statement in the Lean code
- gives: A clean split of a geometric claim into a proved translation and a solver run.
- limits: The solver result enters Lean as an axiom, so Lean alone does not prove the theorem. Only the upper bound of 30 is covered. Nothing about motion.
- use: Prove in Lean that the legal plays of a board up to N moves satisfy a formula. Then a solver with a checked refutation can rule out shorter solutions or unwanted shortcuts.
- for: bound example
- where: research/background/verification.md

### covering_lifts_lean
- cite: Mathlib community, Mathlib.Topology.Homotopy.Lifting, Lean 4 library, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Homotopy/Lifting.html
- says: For a covering map, every path below lifts to exactly one path above once its start is chosen. Every homotopy lifts too. Two paths with the same ends that can be deformed into each other lift to paths with the same end. Loops therefore permute the points above the base point. A map from a simply connected and locally path connected space lifts uniquely once one point is chosen.
- read: theorem list and statements in the library documentation
- gives: The continuous form of the lifting that `StepGraphs.lean` proves for discrete walks.
- limits: The page read does not state the full classification of covering spaces. It gives no test that a motion space of solids is a covering.
- use: A hidden counter that records how a loop was travelled is a lift. Cite these theorems for the continuous motion, and prove only that the printed tracks form a covering.
- for: M O
- where: research/background/topology.md research/universal/unwind.md

### any_resting_graph
- cite: Domokos, Lángi, Szabó, A topological classification of convex bodies, Geometriae Dedicata 182, 2016, https://arxiv.org/abs/1204.5494; Lángi, Várkonyi, Centroids and equilibrium points of convex bodies, survey preprint, 2024, https://arxiv.org/abs/2407.19177
- says: Mark on a convex solid its steady rests, the saddles between them, and its peaks. Theorem 1: every pattern of this kind that topology allows on the sphere comes from a smooth convex solid of one material. In the survey's short form the pattern is a planar graph, loops and repeated edges allowed, with steady rests as vertices and saddles as edges. Euler's formula then gives the number of peaks.
- read: theorems
- gives: A plain solid of one material can have any connected planar graph as its map of rests and lowest tips.
- limits: The solid is built by many tiny cuts, so some rests may be very shallow. No size, depth or print tolerance is given.
- use: Design a tumbling puzzle from the graph. Draw the state map first, then look for a solid whose rests are the states and whose tips are the moves. Check the depth of each rest before printing.
- for: example M T
- where: research/background/physics.md research/background/motion.md

### tips_from_any_polyhedron
- cite: Domokos, Kovács, Lángi, Regős, Varga, Balancing polyhedra, Ars Mathematica Contemporanea 19, 2020, https://arxiv.org/abs/1810.05382; Lángi, Centering Koebe polyhedra via Möbius transformations, Groups, Geometry, and Dynamics 15, 2021, https://arxiv.org/abs/1804.07572
- says: Every convex polyhedron type has a version, with a suitably placed centre of mass, that can balance on each face, each edge and each vertex (first paper, Section 5.1). All its edges touch one sphere and the centre of mass is the sphere's centre. The second paper, Theorem 3, shows that this centre can also be the centre of mass of equal points at the vertices, of a uniform wire frame, or of a uniform thin skin. For a uniform full solid the question is left open there.
- read: theorems
- gives: Each face is a steady rest and each edge is one direct tip between two rests, so the tipping graph is the face graph of the polyhedron.
- limits: The full solid needs ballast. The skin result is for a vanishing wall thickness, so a real wall shifts the balance a little. Depth of the rests is not bounded.
- use: Choose a planar graph of states that cannot be cut by removing two vertices. Take the edge-tangent polyhedron whose faces are those states and build it as a thin hollow shell or with ballast. Its direct tips are the graph's edges.
- for: example M
- where: research/puzzles/rolling_mission.md research/background/physics.md

### tower_parity
- cite: Zwick, Jenga, 13th ACM-SIAM Symposium on Discrete Algorithms, 2002, https://www.cs.tau.ac.il/~zwick/papers/jenga-SODA.pdf; Carvalho, Neto, Santos, Combinatorics of jenga, Australasian Journal of Combinatorics 76, 2020, https://ajc-new.maths.uq.edu.au/pdf/76/ajc_v76_p087.pdf
- says: Players take a block from below the highest full level and put it on top. Whoever topples the tower loses. Assume blocks move without disturbing the rest. With three blocks to a level and n full levels at the start, the first player wins exactly when n = 2, or n is at least 4 and leaves remainder 1 or 2 on division by 3. The second paper computes the value of a tower inside a sum of several towers.
- read: theorems
- gives: Balance reduces to a few allowed patterns in each level, and the game becomes small counting.
- limits: Perfect hands and equal blocks. Real friction and block errors are ignored. Even widths are a second player win. Odd widths of five or more are left open.
- use: A model for a removal puzzle where the fall rule is local. A direct calculation for 1 to 39 levels agreed with the rule. The usual 18 levels are a second player win.
- for: example word
- where: research/background/games.md

## How hard puzzles are for a computer

### narrow_constraint_logic
- cite: van der Zanden, Parameterized complexity of graph constraint logic, IPEC 2015, https://arxiv.org/abs/1509.02683
- says: Constraint logic is PSPACE-complete on planar AND/OR graphs of bounded bandwidth, also between two given configurations (Theorems 9 and 10). Rush Hour stays so on boards of bounded height (19). With one turn per edge it is tractable in treewidth and degree (12).
- read: statement and start of the proof of Theorem 9, otherwise statements
- gives: Hard machines may be long and thin. Our three-position bars replace each vertex and edge by a bounded number of bars, so they stay hard at bounded bandwidth.
- use: Long narrow boxes keep the full difficulty and print in segments. Use the treewidth solver for puzzles in which each part moves once.
- for: M limit
- where: research/background/reconfiguration.md

### gadget_reset_hardness
- cite: Ani, Demaine, Diomidova, Hendrickson, Lynch, Traversability, reconfiguration, and reachability in the gadget framework, WALCOM 2022, https://arxiv.org/abs/2204.00600
- says: Reaching a full configuration is PSPACE-complete whenever reaching a place is (Theorem 4.1), and even for some parts whose states never change the passages (Corollary 4.3). For some parts the reset is easier (4.10).
- read: theorems
- gives: Solving and resetting have separate difficulty.
- use: Measure the reset of every kit on its own.
- for: M B limit
- where: research/background/complexity.md

### checkable_gadgets
- cite: Ani, Chung, Demaine, Diomidova, Hendrickson, Lynch, Pushing blocks via checkable gadgets, 2024, https://arxiv.org/abs/2412.20079
- says: A small piece of a hardness proof may be allowed to break, if a later required passage through it is possible only when it was used properly (Definitions 5.1 and 5.2, Theorem 5.3). This gives PSPACE-completeness of Push-1F, where one block can be pushed at a time and some blocks are fixed, and of two versions of Block Dude.
- read: theorem statements
- gives: A way to prove that a puzzle is hard without making every small piece foolproof. The player can still enter broken states, so the map of moves differs from that of the source puzzle. The exact boxes of `universal_puzzle_lean` may not use this shortcut.
- use: Try it first when a push puzzle has a gadget that works in all but a few misused states.
- for: limit
- where: research/background/complexity.md

### few_rectangles
- cite: Kanj, Parsa, On the parameterized complexity of motion planning for rectangular robots, SoCG 2024, https://arxiv.org/abs/2402.17846
- says: If k rectangles in a box can be rearranged at all, 2k * 5^(k(k-1)) straight moves suffice (Proposition 4), and the shortest play is tractable for fixed k (Theorem 11).
- read: theorems
- gives: A stopping bound that depends on the number of pieces and not on the grid.
- use: End an exhaustive search for a tray with few rectangles with a proof.
- for: cost bound
- where: research/background/motion.md

### unit_robots
- cite: Solovey, Halperin, On the hardness of unlabeled multi-robot motion planning, https://arxiv.org/abs/1408.2260 and Brocken, van der Heijden, Kostitsyna, Lo-Wong, Surtel, Multi-robot motion planning of k-colored discs is PSPACE-hard, https://arxiv.org/abs/2004.12144
- says: Equal unit squares among polygonal walls are PSPACE-hard to rearrange, with and without labels (Theorems 12 and 13 of the first). So are colored discs of two sizes (Theorems 6 and 7 of the second).
- read: theorems
- gives: One tile shape suffices when the tray carries the variety.
- use: Print many equal tiles and a new tray for each puzzle.
- for: M bound
- where: research/universal/compact_machine_prior.md

### smallest_blocks
- cite: Tromp, Cilibrasi, Limits of Rush Hour logic complexity, 2005, https://arxiv.org/abs/cs/0502068 and Holzer, Jakobi, On the complexity of rolling block and Alice mazes, 2012, https://jlupub.ub.uni-giessen.de/bitstream/jlupub/7581/1/Ifig_report1202.pdf
- says: Rush Hour with cars of length two is PSPACE-complete. With unit cars and one hole, a 5 by 5 board needs 199 moves and a 5 by 7 board 699. Rolling 2 by 1 by 1 blocks is PSPACE-complete without forbidden squares. Rolling unlabeled cubes is trivial (Theorem 3 of the second).
- read: theorems and tables
- gives: Ready boards with very long solutions. Cubes whose faces matter are left, see `never_stuck`.
- use: Print the 5 by 5 board with 199 moves as a small hard kit.
- for: example limit
- where: research/background/complexity.md

### tilt_many_tiles
- cite: Avila-Jimenez and others, General computation using slidable tiles with deterministic global forces, ITCS 2026, https://arxiv.org/abs/2512.06574 and Balanza-Martinez and others, Hierarchical shape construction and complexity for slidable polyominoes under uniform external forces, https://par.nsf.gov/servlets/purl/10179110
- says: Repeating the same four tilts with many unit tiles simulates a space-bounded Turing machine (Theorem 1 of the first). Free tilts with unit tiles alone are PSPACE-complete.
- read: theorems
- gives: Our tilt puzzles with one bead are in the easy range. The hardness comes from many tiles.
- use: A tray with a crank that repeats one cycle computes by itself.
- for: M example
- where: research/background/precedents.md

### tilt_gathering
- cite: Fekete, Friemel, Kramer, Reinhardt, Rieck, Scheffer, Tilt automata: gathering particles with uniform external control, 2026, https://arxiv.org/abs/2603.02796; Fekete, Kramer, Reinhardt, Rieck, Scheffer, Drainability and fillability of polyominoes in diverse models of global control, 2025, https://arxiv.org/abs/2504.16762
- says: When each tilt slides every piece to a wall, gathering all pieces is finding a reset word of an automaton (Lemma 7). Whether it can be done is decided in quadratic time from the number of corners (Corollary 9), and some boards without holes need about n^2 tilts (Theorem 11). Every automaton with two commands is simulated by such a tray (Theorems 15 and 16). Gathering only a chosen set is PSPACE-complete (Corollary 19). In the second paper, a board can be emptied into given holes exactly when each single cell can reach a hole (Theorem 1). Choosing k walls to add so that it drains is NP-hard (Theorem 6).
- read: theorem statements
- gives: Reset scripts for tilt trays without looking. Both papers assume that every tilt is carried out. `BlindTilt` and `BeaconRate` ask for scripts that still work after some tilts are lost, which the theorems read here do not cover.
- use: Check drain and reset cell by cell or pair by pair before any search over whole positions.
- for: A cost limit
- where: research/tilt/tilt_beacon.md; research/tilt/tilt_corner.md

### tilt_one_step
- cite: Caballero, Cantu, Gomez, Luchsinger, Schweller, Wylie, Relocating units in robot swarms with uniform control signals is PSPACE-complete, CCCG 2020, https://par.nsf.gov/servlets/purl/10262145
- says: When every tile moves one step per tilt, bringing a chosen unit tile to a place is PSPACE-complete, and bringing any tile there is polynomial. For dominoes both are hard (Theorem 4, Corollary 5).
- read: theorem for the tray, abstract for unit tiles
- gives: One mark on one tile changes the difficulty class.
- use: Mark one tile as the target.
- for: B limit
- where: research/background/precedents.md

### masterkey_hardness
- cite: Espelage, Wanke, The combinatorial complexity of masterkeying, Math. Methods Oper. Res. 52 (2000) 325-348, https://doi.org/10.1007/s001860000084
- says: Deciding whether a table of keys and cylinders can be realized is NP-complete, even in very restricted cases.
- read: abstract
- gives: A sign that the fewest studs for a given rule are hard to find in general.
- use: Use integer programming or SAT for small locks. The full paper may supply the reduction.
- for: cost limit
- where: research/bars/two_fit.md

### friction_machines
- cite: Reif, Sun, On frictional mechanical systems and their computational power, SIAM J. Comput. 32 (2003) 1449-1474
- says: A bounded number of rigid parts with friction simulates a universal Turing machine.
- read: secondary
- gives: A bound that follows from the number of parts alone needs finitely many positions and no clamping by friction.
- use: State both assumptions, and give every part fixed stations or detents.
- for: limit T
- where: research/universal/guided_robustness.md

### shortest_words
- cite: Jerrum, The complexity of finding minimum-length generator sequences, Theor. Comput. Sci. 36 (1985) 265-289 and Demaine, Eisenstat, Rudoy, Solving the Rubik's Cube optimally is NP-complete, https://arxiv.org/abs/1706.06708
- says: A shortest word over given permutations is PSPACE-complete to find. Optimal solution of the n by n by n cube is NP-complete.
- read: secondary for the first, abstract for the second
- gives: No efficient exact solver works from a short list of button permutations alone.
- use: Certify the shortest solution by the construction.
- for: cost limit
- where: research/background/reconfiguration.md

### wiping_out
- cite: Mayergoyz, Mathematical Models of Hysteresis, Physical Review Letters 56, 1518 (1986), https://doi.org/10.1103/PhysRevLett.56.1518
- says: When many relays follow one input on a line and each remembers which of its two thresholds was passed last, a larger swing erases every trace of the smaller swings before it. With equal minor loops this characterizes the Preisach model.
- read: secondary
- gives: The memory of such relays is a shrinking list of turning points. It does not say how many turns a chosen state needs.
- use: A ring that switches several claws is such a system on a circle. The bound on reversals in `claw_ring` starts from this fact.
- for: example cost
- where: research/travel/claw_ring.md

### cyclic_shifts
- cite: Sai, Uehara, Viglietta, Cyclic shift problems on graphs, WALCOM 2021, https://arxiv.org/abs/2009.10981
- says: Two rings that share one place generate all even permutations when both lengths are odd, and otherwise all permutations (Theorem 1). Larger connected arrangements follow the same parity rule (Theorem 3). Two 4-rings that share two adjacent places give only 120 of the 720 orders of six tokens (Theorem 2). Shortest two-color solutions are NP-hard (Theorem 4).
- read: theorems
- gives: The exact reachable set of interlocking ring puzzles.
- use: A ring generator decides solvability from the ring lengths. The six-token exception is a small puzzle with a surprising unreachable set.
- for: example word limit
- where: research/background/reconfiguration.md

### cast_puzzle_machines
- cite: Iwamoto, Sasaki, Nishio, Morita, NP-Hard and k-EXPSPACE-Hard Cast Puzzles, IEICE Transactions on Information and Systems E93-D, 2010, https://doi.org/10.1587/transinf.E93.D.2995
- says: A cast puzzle is a finite set of rigid simple polyhedra in space, one of them the target to be freed. For every k ≥ 0, a Turing machine with k-exponential space and its input become, in polynomial time, a cast puzzle of k-exponential size that is solvable iff the machine accepts (Theorem 1). Repeated pieces share one description. The problem at that size is k-EXPSPACE-hard (Corollary 1). Satisfiability with n variables also reduces to a cast puzzle whose solution has n guesses in n + 1 steps (Theorem 2).
- read: theorems
- gives: A published route from a machine to loose solid parts. The case k = 0 uses polynomial space and size.
- limits: Only hardness is proved. For k ≥ 1 it is measured against the short description, not the number of pieces. Only solvability is kept, not the solution graph, hidden play or distances. Pieces may touch without friction, and tolerance is not treated.
- use: Compare its flanged poles, which slide through boards with holes and channels, with our plates and rods before claiming a first compiler into solids. The n guesses in n + 1 steps suit a disentanglement kit with one dial per variable.
- for: M limit example
- where: research/background/complexity.md research/background/motion.md

### string_puzzles_hard
- cite: Iwamoto, Sasaki, Morita, A Polynomial-Time Reduction from the 3SAT Problem to the Generalized String Puzzle Problem, Algorithms 5, 2012, https://www.mdpi.com/1999-4893/5/2/261
- says: A board with holes carries looped strings, and one marked string has to come free. Strings are closed loops without thickness that bend but do not stretch. A formula with three literals per clause becomes such a puzzle in polynomial time, and the string comes free iff the formula is satisfiable (Theorem 1). So the problem is NP-hard (Corollary 1).
- read: theorems
- gives: Hardness for flexible loops through holes, from slack and passing alone, without rigid moving parts.
- limits: It is not known to lie in NP. The authors only conjecture that it is harder. The paper proves no PSPACE bound. Cord thickness and friction are ignored.
- use: Its clause and variable gadgets, made of holes and cord, give a family of string boards with a small formula behind each one.
- for: example limit
- where: research/background/complexity.md research/puzzles/hand_thread.md

### few_moves_untangle
- cite: de Mesmay, Rieck, Sedgwick, Tancer, The Unbearable Hardness of Unknotting, Advances in Mathematics 381, 2021, https://arxiv.org/abs/1810.03502; Hass, Nowik, Unknot Diagrams Requiring a Quadratic Number of Reidemeister Moves to Untangle, Discrete and Computational Geometry 44, 2010, https://arxiv.org/abs/0711.2350
- says: Given a diagram of an unknotted loop and a number k, it is NP-complete to decide whether k Reidemeister moves suffice to untangle it (Theorem 1, first paper). It is NP-complete to decide whether some k loops of a link form an unlink by themselves (Theorem 4). Some unknotted diagrams with 7n − 1 crossings need at least 2n² + 3n − 2 moves, and 2n² + 3n suffice (Theorem 2.1, second paper).
- read: theorems
- gives: Shortest untangling is hard, and some tangles of a plain loop need quadratically many moves.
- limits: Moves are counted in a flat drawing, not as hand motion in space. Lackenby (https://arxiv.org/abs/2602.09923, preprint) bounds the moves between two diagrams of one link type by a polynomial that depends on the type.
- use: Flat cord puzzles with a move budget. Grade them by solver counts, since no fast exact rule is expected. The quadratic family gives a graded series with known near exact lengths.
- for: cost limit example
- where: research/background/topology.md research/puzzles/loop_game.md

### braid_moves_undecidable
- cite: Ko, Potapov, Composition Problems for Braids: Membership, Identity and Freeness, preprint, 2017, https://arxiv.org/abs/1707.08389
- says: A finite list of braids is given, and products may use them in any order and number. An inverse is available only if it is on the list. With three strands it is NP-complete to decide whether a given braid is such a product (Theorem 1). With five strands no algorithm decides whether some nonempty product is the trivial braid, or whether the products form a group (Theorem 3). Whether different products always give different braids is also undecidable with five strands (Theorem 4).
- read: theorems
- gives: Undecidable play from five strands and a finite menu of one-way twists that comes with each puzzle.
- limits: Four strands are not settled there. The menu is part of the input, so no single fixed menu is shown undecidable. Strands are ideal and the number of turns is unbounded. With all inverses on the list the trivial braid is always a product.
- use: A frame with five cords and a few ratcheted twist moves, where the player must return to plain. Print only instances with a known short solution.
- for: limit word
- where: research/words/braid_window.md research/background/universal_limits.md

### one_tile_packing
- cite: Horiyama, Ito, Nakatsuka, Suzuki, Uehara, Packing Trominoes is NP-Complete, #P-Complete and ASP-Complete, CCCG 2012, http://2012.cccg.ca/papers/paper67.pdf and Abrahamsen, Stade, Hardness of Packing, Covering and Partitioning Simple Polygons with Unit Squares, FOCS 2024, 1355-1371, and SIAM Journal on Computing, 2025, https://arxiv.org/abs/2404.09835
- says: Given a number k and a region of grid cells, which may have holes, it is NP-complete to decide whether k L-trominoes fit without overlap (Theorem 2). The same holds for k straight trominoes (Theorem 3). Counting the packings is #P-complete, and finding another packing when one is given is ASP-complete. In the second paper, packing k upright 2 by 2 squares is NP-hard even in a grid region without holes that every row and column meets in one run (Theorem 1). Dominoes are easy, by matching.
- read: theorems
- gives: One kind of piece with three or four cells already gives hard packing. All the variety sits in the tray.
- limits: The pieces need not fill the region: the question is whether k of them fit. The tromino regions may have holes. Hardness is for large boards and does not say that a small tray is difficult for a person.
- use: Print many copies of one tromino and change only the tray. Check each tray for a second solution by computer, since having one solution in hand gives no general shortcut to a proof that it is unique.
- for: M bound
- where: research/background/packing.md

### fixed_tile_regions
- cite: Pak, Yang, Tiling simply connected regions with rectangles, J. Combin. Theory A 120, 2013, 1804-1816, https://arxiv.org/abs/1305.2796 and Yang, Zhang, NP-completeness of Tiling Finite Simply Connected Regions with a Fixed Set of Wang Tiles, preprint, 2024, https://arxiv.org/abs/2405.01017 and Pak, Yang, The complexity of generalized domino tilings, Electronic Journal of Combinatorics 20(4), 2013, https://arxiv.org/abs/1305.2154
- says: Some fixed set of at most 10^6 rectangles makes it NP-complete to decide whether a flat region without holes can be tiled exactly, with each rectangle used as often as wanted but never turned (Theorem 1.1 of the first). Counting the tilings is #P-complete (Theorem 1.2). The second paper needs 23 Wang tiles (Theorem 3) and from them 111 rectangles. In space one tile is enough. Exact tiling by 2 by 2 by 1 slabs is NP-complete even for contractible regions (Theorem 1.2 of the third).
- read: theorems
- gives: A fixed set of plain rectangles can carry any problem in NP through the outline alone. No hole or inner wall is needed. In space one slab shape does it.
- limits: The third paper leaves open whether one flat tile can be hard on regions without holes. One rectangle there takes polynomial time. Copies are unlimited, and the flat rectangles may not be turned.
- use: Keep one printed set of slabs and change only the hollow of the solid tray. Nothing here says that the slabs can be pushed in one by one.
- for: M bound
- where: research/background/packing.md

### edge_matching_strip
- cite: Bosboom, Demaine, Demaine, Hesterberg, Manurangsi, Yodpinyanee, Even 1 x n Edge-Matching and Jigsaw Puzzles are Really Hard, Journal of Information Processing 25, 2017, 682-694, https://arxiv.org/abs/1701.00146 and Bosboom and others, Edge Matching with Inequalities, Triangles, Unknown Shape, and Two Players, Journal of Information Processing 28, 2020, 987-1007, https://arxiv.org/abs/2002.03887 and Ebbesen, Fischer, Witt, Edge-matching Problems with Rotations, preprint, 2017, https://arxiv.org/abs/1703.09421
- says: Square tiles with coloured edges go in one row and may be turned. Filling the row is NP-hard, and so is getting within some constant factor of the best count (Theorem 1 of the first). With the left border colour given, it is ASP-complete and #P-complete, with plain or signed colours (Theorem 3.3 of the second). If each tile keeps its place and only turns, one row takes linear time (Theorem 2.1 of the third). With swaps and turns, one row is fixed-parameter tractable in the number of colours (Corollary 4.2).
- read: theorems
- gives: The line between easy and hard for the simplest matching puzzle. One row is hard when tiles may both change places and turn and the number of colours is not fixed. Turning alone is easy. So is moving alone (an Euler path).
- limits: The last remark is a standard fact and not one of the cited theorems. With a fixed number of colours and a fixed number of rows, turning in place is polynomial too (Theorem 4.3 of the third).
- use: A row of turning dials with matching edges has a quick solver, so do not count on it for depth. For a hard strip let tiles both swap places and turn, and use many edge shapes.
- for: M bound
- where: research/background/packing.md research/puzzles/comb_puzzle.md

### drop_in_packing
- cite: MIT Hardness Group, Brunner, Demaine, Hendrickson, Li, Tetris is Hard with Just One Piece Type, FUN 2026, https://arxiv.org/abs/2603.09958 and MIT Hardness Group, Demaine, Hall, Li, Tetris with Few Piece Types, FUN 2024 and Theoretical Computer Science 1059, 2026, https://arxiv.org/abs/2404.10712
- says: Tetris with a known piece list, a given board and the Super Rotation System. Clearing the board is NP-hard when every piece is the same tetromino, for each of I, J, L, T, S and Z (Theorems 5.1, 6.1, 7.1, 8.1 of the first). Surviving the list is NP-hard for the same six (Theorem 9.1). The square is left out. With an endless supply of dominoes and another turning rule, clearing takes polynomial time (Theorem 3.6). With any two of the seven types, clearing is NP-hard and counting is #P-hard (Theorem 4.11 of the second).
- read: theorems
- gives: A packing model in which each piece must travel in from above and turn past the others. One piece shape is enough for hardness there.
- limits: Full rows vanish, and the turning rule makes pieces jump and even climb, which the one-piece proofs use. A solid piece in a slot does neither, so no result for real parts follows directly.
- use: A starting point for a flat window where equal pieces are dropped through a top slot. Its gadgets must be rebuilt with honest turning and without vanishing rows.
- for: M bound
- where: research/background/packing.md

### packing_time_bound
- cite: Bodlaender, van der Zanden, On the exact complexity of polyomino packing, Theoretical Computer Science 839, 2020, 13-20, https://cris.maastrichtuniversity.nl/ws/portalfiles/portal/141064349/Zanden_2020_On_the_exact_complexity_of.pdf
- says: Polyomino packing into a target of area n takes time 2^O(n/log n), whether pieces are fixed, may turn, or may also flip (Theorem 4). Unless the Exponential Time Hypothesis fails, no algorithm takes time 2^o(n/log n), even for filling a 3 by n box exactly with pieces that each fit in a 2 by O(log n) box (Corollary 1). A full 2 by n rectangle is easier and takes 2^O(n^(3/4) log n) (Theorem 3). A target with an uneven outline inside a 2 by n box is not easier (Corollary 2).
- read: theorems
- gives: Matching upper and lower limits on the work of any packing solver. A box only three cells high is already as hard as any target of the same area, up to the constant in the exponent.
- limits: The lower bound rests on an unproved hypothesis and speaks of large n. The pieces differ from each other.
- use: A long thin tray with three rows loses nothing in possible hardness, and it prints flat. Two full rows do lose something, but two rows with an uneven outline do not.
- for: M bound
- where: research/background/packing.md

### symmetric_assembly
- cite: Demaine, Korman, Ku, Mitchell, Otachi, van Renssen, Roeloffzen, Uehara, Uno, Symmetric Assembly Puzzles are Hard, Beyond a Few Pieces, Computational Geometry 90, 2020, https://arxiv.org/abs/1703.02671
- says: Given some polygons, place them without overlap so that together they form one simple polygon with a mirror line. This is strongly NP-complete even when every piece is a polyomino with at most six corners and area bounded by a polynomial (Theorem 1), and also for convex quadrilaterals (Theorem 3). For a constant number of pieces it takes polynomial time in the total number of corners (Theorem 5).
- read: theorems
- gives: A puzzle with a very short goal, no tray and no picture of the answer, with known hardness and a known method for few pieces.
- limits: The degree of the polynomial grows with the number of pieces. Right triangles are left as a conjecture, and targets with holes are open. The theorem decides whether a mirror shape exists. It does not count them, and there may be infinitely many.
- use: Three to five flat pieces and one sentence of rules. For so few pieces a program can in principle decide whether a mirror shape exists. That the intended one is the only one needs its own proof.
- for: bound example
- where: research/background/packing.md

### fewest_piece_dissection
- cite: Bosboom, Demaine, Demaine, Lynch, Manurangsi, Rudoy, Yodpinyanee, Dissection with the Fewest Pieces is Hard, Even to Approximate, JCDCGG 2015, LNCS, 2016, 37-48, https://arxiv.org/abs/1512.06706 and Demaine, Kamata, Uehara, Dudeney's Dissection is Optimal, ITCS 2026, https://arxiv.org/abs/2412.03865
- says: Given two polygons of equal area and a number k, it is NP-hard to decide whether one can be cut into k pieces that form the other (Theorem 1). The least number of pieces is NP-hard to approximate within some constant factor above 1 (Theorem 2). In the second paper, an equilateral triangle and a square of equal area have no common dissection into three or fewer polygonal pieces when pieces may slide and turn but not flip. So the known four pieces are the fewest.
- read: theorems
- gives: A rare proof that a famous dissection is the best possible, with a method that lists the finitely many ways the cuts can meet.
- limits: It is unknown whether the first problem lies in NP, or whether any program can decide it when pieces may have any number of corners. Hardness for convex polygons is open. For triangle and square, flipped pieces and curved cuts remain open.
- use: Do not promise a least piece count for a two-shape kit without its own proof. A case list of how cuts meet can settle two or three pieces.
- for: cost bound example
- where: research/background/packing.md

### fewest_clues
- cite: Demaine, Ma, Schvartzman, Waingarten, Aaronson, The Fewest Clues Problem, FUN 2016, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2016.12
- says: Given a puzzle instance, ask whether k added clues can leave exactly one solution. This is complete for the second level of the polynomial hierarchy (Σ2P) for Sudoku, Shakashaka, Akari, 3SAT and several other problems. For 2SAT it is NP-complete.
- read: abstract, theorems
- gives: Under the usual assumptions, finding a smallest clue set can be harder than solving the puzzle.
- limits: A worst case about growing sizes. It does not forbid exact answers on small boards.
- use: Do not promise the fewest clues for a large kit. Remove clues one at a time until none can go. That gives a set with no spare clue, which need not be the smallest.
- for: limit
- where: research/background/complexity.md

### one_token_places
- cite: Cheng, Esparza, Palsberg, Complexity results for 1-safe nets, Theoretical Computer Science 147, 1995, 117-136, http://web.cs.ucla.edu/~palsberg/paper/tcs95.pdf
- says: Places hold at most one token, and a move takes tokens from some places and puts them on others. Reaching a given position (Theorem 6), getting stuck (7) and keeping every move possible forever (4) are PSPACE-complete. The first two stay so if the number of tokens never changes (Fact 8). Without directed cycles reaching is NP-complete. If every place with several exits gets its token back from each, reaching is polynomial. If moves that share a place need nothing else, reaching stays PSPACE-complete, but getting stuck is NP-complete (14).
- read: theorems
- gives: A table of which restrictions make peg and token puzzles easy, for many common questions at once.
- limits: Nothing about planar boards. Moves need not be undoable. Some table rows are quoted from earlier papers. Reaching is PSPACE-complete even when at most one move is ever possible, so hard does not mean many choices.
- use: Write a peg, marble or lock puzzle as such a net first. If no place has two exits that use up its token, large boards stay easy to solve. Keep such a place and a cycle.
- for: limit
- where: research/background/complexity.md

### two_blocked_counters
- cite: Blondin, Finkel, Göller, Haase, McKenzie, Reachability in two-dimensional vector addition systems with states is PSPACE-complete, LICS 2015, https://arxiv.org/abs/1412.4259; journal version with Englert, Lazić, Totzke, J. ACM 68(5), 2021, https://doi.org/10.1145/3464794
- says: A machine with finitely many states adds fixed whole-number steps to two counters. A step is blocked if a counter would drop below zero, and the machine cannot test for zero. Reaching a given state with given counts is PSPACE-complete when the steps are written in binary (Theorem 2), and NL-complete in unary (journal version). Some run between reachable positions always follows one of finitely many patterns of paths and loops of bounded length (Theorem 1).
- read: theorems for the first, abstract for the journal version
- gives: With two unbounded sliders that only block at one end, the goal stays decidable. An answer is a short list of loops and how often to repeat each.
- limits: Two counters only. For more see `counter_reachability`, where the cost rises steeply. The patterns concern existence, not the shortest play.
- use: If a design needs a rule that fires only when a slider is at its end, count that as a separate part. Without it, search for repeated loops to solve or grade the puzzle.
- for: limit bound
- where: research/background/universal_limits.md

### carried_blocks
- cite: Chavrimootoo, Youn, Carrying is hard, accepted at RP 2026, https://arxiv.org/abs/2601.08057 and Chavrimootoo, Defying gravity and gadget numerosity, Information Processing Letters 187 (2025) 106520, https://arxiv.org/abs/2205.03400 and Crabtree, Mitsou, Complexity of Jelly-No and Hanano games with various constraints, preprint, https://arxiv.org/abs/2501.12282
- says: In Hanano, blocks slide, fall, and grow on touching a flower of their color. It is PSPACE-complete even with one color and only upward growth (Theorem 3.9 of the second), or one color and no plain movable blocks (Theorem 3.1 of the first). If movable blocks keep width 1, also after growing, it is NP-complete (Theorem 4.1 of the first). For each fixed number of movable blocks, Hanano and Jelly-No are polynomial (Theorems 4.6 and 4.7 of the first). Jelly-No is PSPACE-complete with one color plus jellies that never merge (Theorems 2.2 and 2.3 of the third).
- read: theorems, in the arXiv versions
- gives: In Hanano with width 1 only, polynomially many moves are enough. The authors argue that wide blocks carrying others cause the harder case.
- limits: Screen rules. Growth and merging need snaps or magnets, and two Hanano blocks may swap places in one step. Whether Jelly-No with two colors and no plain jellies is PSPACE-complete is open.
- use: In an upright tray try a piece of width two that can carry others when a long solution is wanted, and narrow pieces when a short one is. Measure both with a solver.
- for: cost limit
- where: research/background/complexity.md

### switch_trains
- cite: Dohrau, Gartner, Kohler, Matousek, Welzl, ARRIVAL: a zero-player graph game in NP and coNP, https://arxiv.org/abs/1605.03546 and Gartner, Haslebacher, Hoang, A subexponential algorithm for ARRIVAL, ICALP 2021, https://arxiv.org/abs/2102.06427
- says: One ball runs on a finite directed graph, and a switch at each vertex sends it alternately along two exits. Deciding arrival is in NP and coNP (Theorems 2 and 3 of the first). A run that arrives uses an edge whose head is at distance k from the goal at most 2^(k+1) - 1 times (Lemma 2). The second paper decides arrival in 2^O(sqrt(n) log n) time (Theorem 11), and in polynomial time if a bounded number of vertices meets every directed cycle (Theorem 12). With many balls the final edge counts do not depend on the order of moves (Theorem 6).
- read: theorems
- gives: A short certificate for a run that may take exponentially many steps. Edge counts that conserve flow, with the first exit used as often as the second or once more, prove arrival (Lemma 1 of the first).
- limits: Such counts can exceed the true ones. Whether arrival is decidable in polynomial time was open in these papers.
- use: A marble board with flip-flops where the player sets the switches and predicts the exit. A long run needs a distant exit, but distance alone does not ensure one, so simulate.
- for: cost bound
- where: research/travel/rotor_prior.md

### turning_pipe_tiles
- cite: Král, Majerech, Sgall, Tichý, Woeginger, It is tough to be a plumber, Theoretical Computer Science 313 (2004) 473-484, https://doi.org/10.1016/j.tcs.2002.12.002
- says: Square tiles turn in place on a rectangle. Touching sides must be both open or both closed, and the border is closed. Tiles are empty, dead end, straight, curve, T and cross. All six are NP-complete (Theorem 1), as are curve and straight with dead ends or with Ts (8). Without straights it is polynomial, and solutions match perfect matchings of a bipartite graph one to one (2). Empty, curve, straight and cross take linear time (3). Without curves, sets with straights and dead ends stayed open, all equally hard (9).
- read: proof
- gives: The smallest sets of turning tiles that make a hard static board, and the families with a fast exact solver.
- limits: The pipes need not form one connected piece. A 2026 preprint (`planar_orientation_gadgets`, Corollary 4.2) puts the case without curves in P. Together this settles all sets of these six tiles.
- use: Tiles that lift, turn and drop into seats. Each side has a tab beside a notch, tab left if open, right if closed, so only like sides fit. Leave out straights if the generator must test for a single solution fast.
- for: M limit example
- where: research/background/complexity.md

### planar_two_value_rules
- cite: Kazda, Kolmogorov, Rolínek, Even Delta-Matroids and the Complexity of Planar Boolean CSPs, ACM Transactions on Algorithms 15(2), article 22, https://doi.org/10.1145/3230649, https://arxiv.org/abs/1602.03124
- says: Variables have two values and rules come from a fixed finite stock, drawn in the plane without crossings. Finding a solution is polynomial if the stock is already easy without planarity, or if every rule survives flipping all its values and its pattern of changes between cyclic neighbours is an even delta-matroid. Otherwise it is NP-hard (Theorem 16). The proof gives a polynomial algorithm when each variable lies in exactly two rules and every rule is an even delta-matroid (8).
- read: theorems
- gives: A complete table of easy and hard stocks for flat boards with two-position parts. Planar "not all equal" is easy although it is hard with crossings.
- limits: Two values, static settings and existence only. Nothing about moves between settings, counting or uniqueness. Stocks with each variable in two rules are not fully classified.
- use: Before building a one-layer board of two-position parts, look up its contact rules here. "Exactly one of three" stays hard. "Not all equal" on a flat board needs crossings or another rule to become hard.
- for: M limit
- where: research/background/logic.md

### witness_clue_types
- cite: Abel, Bosboom, Coulombe, Demaine, Hamilton, Hesterberg, Kopinsky, Lynch, Rudoy, Thielen, Who witnesses The Witness? Finding witnesses in The Witness is hard and sometimes impossible, Theoretical Computer Science 839 (2020) 41-102, https://doi.org/10.1016/j.tcs.2020.05.031, https://arxiv.org/abs/1804.10193
- says: One simple path runs along grid lines from start to end and must obey clues in the cells or on the lines. A single kind of clue is already NP-complete: edges that must be visited (Theorem 3.4), cells that count exactly one, exactly two or exactly three path sides (6.1 to 6.3), or squares of two colours to be separated (4.2). Polynomial are missing edges with must-visit points, start and end all on the border (3.6), and missing edges with single-square region clues (7.1).
- read: theorems
- gives: A clue-by-clue table for one path on a board. Counting the touched sides of a tile is enough for hardness.
- limits: Must-visit points alone and stars of a bounded number of colours are open (Open Problems 1 and 2). The path is static. Threading a real cord is not modelled.
- use: A cord in the grooves between square tiles. A number on each tile says how many of its four sides the cord must touch. Using only one number, and blank tiles, already allows hard boards.
- for: M limit example
- where: research/background/complexity.md

### half_turn_regions
- cite: Demaine, Löffler, Schmidt, Rectangular Spiral Galaxies are Still Hard, Computational Geometry 110 (2023) 101949, https://doi.org/10.1016/j.comgeo.2022.101949, https://arxiv.org/abs/2110.00058
- says: A grid is cut into regions so that each region holds exactly one marked centre and is unchanged by a half turn about it. Finding a solution is NP-complete, counting is #P-complete, and finding a second solution when one is given is NP-complete. This holds when all regions must be rectangles (Theorem 1), and even when only 1 by 1, 1 by 3 and 3 by 1 are allowed (2). Choosing the fewest centres whose regions exactly fill a given shape is NP-complete (3).
- read: theorems
- gives: Hard boards, with hard uniqueness, from unit squares and straight trominoes placed by their middles.
- limits: Centres may lie on cells, edges or corners in the general puzzle. The board is static and has no order of placing.
- use: A board with pegs at the centres and bars of length one and three with a middle hole. Each peg takes one piece, which lies along a row or a column, and every cell must be covered.
- for: M limit example
- where: research/background/packing.md

### planar_solution_counts
- cite: Cai, Fu, Holographic Algorithm with Matchgates Is Universal for Planar #CSP Over Boolean Domain, SIAM Journal on Computing 51(2) (2022) STOC17-50 to STOC17-151, https://doi.org/10.1137/17M1131672, https://arxiv.org/abs/1603.07046
- says: Fix a finite set of rules on two-valued variables, where rules may also carry complex weights. Counting weighted solutions falls in one of three classes (Theorem 1.1). It is polynomial on all instances, or polynomial on planar instances and #P-hard in general, or #P-hard even on planar instances. The middle class is exactly what a change of basis turns into counting perfect matchings of planar graphs.
- read: theorems
- gives: Says for which flat two-position boards an exact count of solutions is fast. With unweighted rules, a fast count settles uniqueness too.
- limits: Two values and static settings only. A hard count does not prove that testing for one solution is hard.
- use: For a flat generator, choose contact rules from the first two classes. Then each candidate board can be counted exactly. If clues fix parts in place, add those fixing rules to the stock before checking its class, since they can make it hard.
- for: limit
- where: research/background/logic.md

### two_player_gadgets
- cite: Ani, Coulombe, Demaine, Diomidova, Gomez, Hendrickson, Lynch, Complexity of Motion Planning of Arbitrarily Many Robots: Gadgets, Petri Nets, and Counter Machines, SAND 2023, https://arxiv.org/abs/2306.01193 and Demaine, Hendrickson, Lynch, Toward a General Complexity Theory of Motion Planning: Characterizing Which Gadgets Make Games Hard, ITCS 2020, https://doi.org/10.4230/LIPIcs.ITCS.2020.62
- says: Take a reversible deterministic gadget made of tunnels in which some passage changes another tunnel. Two players each move an own piece, one passage per turn, seeing everything. Deciding who can force reaching the own goal first is EXPTIME-complete (second paper, Theorem 13). With any tunnel gadget that has a passage and can change only finitely often it is PSPACE-complete (Corollary 28). With one shared piece, where the gadget just used is barred and a stuck player loses, it is EXPTIME-complete for the first class (first paper, Lemma 5.1 and Theorem 5.3).
- read: theorems
- gives: Gadgets that make one-player mazes hard also make two-player games hard. With two pieces, even single-use passages give PSPACE-completeness.
- limits: The two-player networks are not shown to be planar. Two players with only plain one-way toggles are left open. The one-player part of the second paper is under `interacting_tunnels`.
- use: Turn a maze of locking toggles into a game on the same board by adding a second piece, or keep one piece and add a marker that blocks the gadget just used.
- for: M limit example
- where: research/background/games.md

### stacked_token_walk
- cite: Tennenhouse, Yoshiwatari, The computational complexity of Undirected Vertex Geography with maximum height 3, preprint, 2026, https://arxiv.org/abs/2611.24709 and Fox, Geissler, On the Computational Complexities of Various Geography Variants, Discrete Applied Mathematics 314 (2022), https://arxiv.org/abs/2108.09367
- says: Two players take turns moving one token on a graph without arrows. Each place holds a stack. Leaving it removes one layer, and an empty place is gone. From height h the token may not go to a place lower than h - 1. A stuck player loses. Finding the winner is PSPACE-complete for heights up to 3, even on planar graphs of degree at most 3 (first paper, Theorem 1), and polynomial for heights up to 2. At height 1 the player to move wins exactly when every largest matching covers the token's place.
- read: theorems for heights 3 and 4, secondary for heights 1 and 2
- gives: Three layers are enough for a hard game on a flat board without one-way parts. With two layers it stays easy.
- limits: The first paper is a preprint. The hard boards start with chosen heights, not all full.
- use: Use stacked chips in place of one-way gates. At height 1, for a board where the second player always wins, join all places but the start in pairs along edges and always answer inside the pair.
- for: M limit example
- where: research/background/games.md

### two_easy_boards
- cite: Burke, Ferland, Teng, Winning the War by (Strategically) Losing Battles: Settling the Complexity of Grundy-Values in Undirected Geography, FOCS 2021, https://arxiv.org/abs/2106.02114
- says: One token moves on a graph without arrows, used places disappear, and a stuck player loses. The winner on one board is found in polynomial time. Put two such boards side by side and let each turn use one of them. Then finding the winner is PSPACE-complete (Theorem 4.3), even when the second board is a single edge. The full Grundy value is PSPACE-hard at degree 4, also for planar bipartite graphs, and polynomial at degree at most 3 (Theorem 3.3). Sums of boards of degree at most 3 stay polynomial (Corollary 4.2).
- read: theorems
- gives: Two easy games can form a hard one with no physical link between them.
- limits: Hardness is about growing boards. It does not say that a small pair is hard for people.
- use: Add a second board, or one spare move that either player may take once, and let each turn use either. Keep degree at most 3 when a generator must rate every position.
- for: limit example
- where: research/background/games.md

### lines_of_three_or_four
- cite: Galliot, Gravier, Sivignon, Maker-Breaker is solved in polynomial time on hypergraphs of rank 3, preprint, 2022, https://arxiv.org/abs/2209.12819 and Galliot, 4-uniform Maker-Breaker and Maker-Maker games are PSPACE-complete, preprint, 2025, https://arxiv.org/abs/2509.13819
- says: Players take places in turn. Maker wants all places of one listed set, and Breaker wants to prevent it. With sets of at most three places the winner is found in polynomial time (first paper, Theorem 3.24). If Maker wins with f free places, f at least 6, she needs at most 3 + ceil(log2(f - 5)) rounds (3.25). With sets of four places the problem is PSPACE-complete (second paper, Theorem 3.1). So is the race to complete a set first (4.1). Both hold with each place in at most 12 sets.
- read: theorems
- gives: The exact step from easy to hard by the size of the winning sets.
- limits: Both are preprints. The case where both players want a set of three is open.
- use: A claim-the-places game with triples can be generated and rated exactly, but Maker needs only few rounds when she wins. For sets of four no fast general test is expected, so rate each board by search.
- for: limit bound
- where: research/background/games.md

### heap_rules_undecidable
- cite: Larsson, Wästlund, From heaps of matches to the limits of computability, Electronic Journal of Combinatorics 20(3) (2013), P41, https://arxiv.org/abs/1202.0664
- says: A position is d heaps of matches. A finite list of integer vectors gives the legal moves, the same in every position. A move may add to some heaps if the total falls. The last player to move wins. No algorithm decides, from d and two such lists, whether the two games have the same losing positions (Theorem 1). The proof lets heap games imitate cellular automata.
- read: theorems
- gives: Finite move lists on counters can carry arbitrary computation in their pattern of lost positions, though every play ends.
- limits: The number of heaps is part of the input, so nothing is proved for a fixed number. Each single position is still decidable by search.
- use: A few counters and one printed table of moves make a complete game. Do not hope for a general test that two tables play alike. Compare them up to a fixed size.
- for: limit word
- where: research/background/universal_limits.md

### one_gap_links
- cite: Aichholzer, Brenner, Dorfer, Hoang, Perz, Rieck, Verciani, Flipping odd matchings in geometric and combinatorial settings, Graph Drawing 2025, https://arxiv.org/abs/2508.18457
- says: Links pair up all vertices of a graph but one. A move swings one end of a link to the free vertex. All are connected exactly when every edge lies in all or no positions, or leaves a full pairing after one of its ends is removed (Theorem 3). This holds on every grid with both sides odd (Remark 5) and is tested in time O(n^4.5) (Theorem 6). Distances are O(n) whenever a play exists (Theorem 10). Deciding whether l moves suffice is NP-complete, even on rectangular grids (Theorem 23).
- read: theorems
- gives: A family with one simple rule, moves that can always be undone, linear plays and shortest solutions that are hard to find.
- limits: The links are alike. Labelled links are not covered. A stiff domino in a full tray cannot make the quarter turn, so the links must lift or bend (our remark).
- use: A peg board with one free peg and loops that join neighbouring pegs. With both sides odd every goal can be reached, and the challenge is the fewest moves.
- for: cost example
- where: research/background/complexity.md research/background/synthesis.md

### longest_solution_hardness
- cite: Dorfer, Higher hardness results for the reconfiguration of odd matchings, STACS 2026, https://arxiv.org/abs/2602.09573 and Wulf, Computing the polytope diameter is even harder than NP-hard, FOCS 2025, https://arxiv.org/abs/2502.16398
- says: For links on a graph with one free vertex, deciding whether every two positions are within k moves is complete for the class Pi-2-p, and deciding whether some position is within k moves of all others is complete for Sigma-3-p (Dorfer, Theorems 1 and 2). The fewest moves are log-APX-hard to approximate (Theorem 3). The diameter of the polytope of perfect matchings of a bipartite graph is also Pi-2-p-complete to decide and NP-hard to approximate within some factor 1 + e (Wulf, Theorems 1 and 2).
- read: theorems
- gives: Finding the hardest pair of start and goal can be harder than NP even when all plays are short.
- limits: The first results are for general graphs and the last for bipartite ones. They say nothing about a given small board.
- use: Do not expect a short certificate that a start is the farthest one. Report a full flood of the states for small boards, and only a found length for large ones.
- for: cost limit
- where: research/background/complexity.md research/background/synthesis.md

### counting_shortest_plays
- cite: Dittmer, Pak, Counting linear extensions of restricted posets, Electronic J. Combin. 27(4), 2020, https://arxiv.org/abs/1802.06312
- says: A linear extension lists the elements of a partial order so that each comes after all that lie below it. Counting them is #P-complete even for orders with two levels (Theorem 1.1) and for orders of dimension two (Theorem 1.3). Brightwell and Winkler proved it for general orders in 1991.
- read: theorems for the first, secondary for Brightwell and Winkler
- gives: Our remark: take one switch per element and "b may be in only if a is in" for each relation. The shortest plays from all out to all in are exactly the linear extensions. Counting them is #P-complete with contacts that block only corners (`corner_contacts`).
- limits: It concerns exact counts. Finding one shortest play stays easy there.
- use: Do not promise the number of shortest solutions of a large switch puzzle as a difficulty score. To force a single shortest solution with such contacts, make the order a chain.
- for: cost limit
- where: research/bars/three_positions.md research/background/human.md

### one_curved_contact
- cite: Miltzow, Schmiermann, On classifying continuous constraint satisfaction problems, TheoretiCS, 2024, https://arxiv.org/abs/2106.02397
- says: All solutions are promised to lie in [-d,d]. Theorem 1.11: allow x+y=z, x at least 0, x=d and one relation f(x,y)=0. If f is three times continuously differentiable near the origin, zero there, with rational first and second derivatives, nonzero gradient and nonzero curvature, deciding solvability is hard for the existential theory of the reals. It is complete if f is also suitably algebraic. Theorem 1.13 replaces f=0 by two inequalities, one curved outward and one inward. Packing convex polygons into a square with turning is then complete (proof in https://arxiv.org/abs/2004.07558).
- read: theorems
- gives: A small stock of continuous parts that is enough for full hardness: an adder, a stop, a fixed length, and any one bent contact.
- limits: A statement about deciding, not about the shape of solution spaces. It does not count parts or allow for clearance.
- use: For a compiler of continuous rules, print one differential slide and one curved cam. The cam profile need not be an exact circle or hyperbola. A bulging contact paired with a hollow one also works.
- for: M A
- where: research/background/complexity.md

### map_simple_folds
- cite: Arkin, Bender, Demaine, Demaine, Mitchell, Sethia, Skiena, When can you fold a map?, Computational Geometry 29 (2004), https://arxiv.org/abs/cs/0011026
- says: A simple fold turns the sheet by half a turn about one line. Each crease is marked mountain or valley. A marked strip folds flat in some way exactly when it folds by simple folds of one layer at a time (Corollary 3.6), tested in linear time (Theorem 3.7). For a rectangle with creases parallel to its sides, simple folds of some layers are also decided in linear time (Theorem 5.2). For general right-angled outlines, or squares with added 45 degree creases, the question is weakly NP-complete (Theorems 6.3, 6.4).
- read: theorems
- gives: A fast checker for map puzzles in which each move folds along one line, and two small extensions for which no fast checker is expected.
- limits: Flat paper without thickness. Folds that tuck one layer into another are not simple folds. The paper does not settle map folding by all motions. Weak hardness leaves room for fast checks when lengths are small whole numbers.
- use: Generate printed map challenges as rectangles with marked creases and check them in linear time. Stepped outlines or 45 degree creases leave that fast case, but this alone does not make one sheet hard for a person.
- for: limit
- where: research/background/folding.md

### rush_hour_few_cars
- cite: Fernau, Hagerup, Nishimura, Ragde, Reinhardt, On the parameterized complexity of a generalized Rush Hour puzzle, CCCG 2003, https://web.cs.dal.ca/~cccg/papers/22.pdf
- says: Cars are axis-parallel rectangles in the plane. Each slides only along its own line or is fixed, and has a list of goal intervals. Let k bound the number of cars and of intervals per car. If t moves suffice, then at most kt moves suffice with every car kept to at most 2k^3 places (Lemma 3). So the puzzle takes time (2k^3)^(2k) times a polynomial. It is also tractable for a fixed number m of moves, with at most 3^m cars that matter.
- read: full
- gives: With few bars on straight tracks, real-number positions add nothing. A finite list of stops per bar decides the puzzle, whatever the lengths.
- limits: The move count may grow by a factor k. For polygons moving in any directions no such result was found for the number of cars, only for the number of moves.
- use: Certify a printed tray of three or four sliders with exact real sizes: list the 2k^3 stops of each bar and search those only. It is a check that loose positions open no hidden play in this model.
- for: limit bound T
- where: research/background/complexity.md

### robots_few_destinations
- cite: Eiben, Ganian, Kanj, Ramanujan, A minor-testing approach for coordinated motion planning with sliding robots, SoCG 2025, https://arxiv.org/abs/2502.21175
- says: k robots, blockers included, stand on vertices of a graph. A move takes one robot along a free path of any length. Some robots have destinations and the rest only need to get out of the way. Finding a play of at most L moves is tractable for fixed k (Theorem 14). It is NP-complete on planar graphs even when only one robot has a destination (Theorem 15), and that planar case is tractable for fixed L (Theorem 24).
- read: introduction and theorem statements
- gives: With few pieces in all, blockers counted, the size of the board is not what makes the shortest play hard to find.
- limits: Robots are points on vertices, one at a time. Blocks with width are not covered. The bounds in k are far too large to run as written. Grids with straight moves only are left open.
- use: Keep the total number of pieces small and let the board grow. That side can be certified in principle. A single marked piece among many blockers can still be hard.
- for: limit bound E
- where: research/background/complexity.md

### reversible_causal_graphs
- cite: Chen, Giménez, Causal graphs and structurally restricted planning, ICAPS 2008, https://cdn.aaai.org/ICAPS/2008/ICAPS08-005.pdf
- says: Draw an arrow from part x to part y when a move of y asks where x stands, or one move changes both. Fix a class of such graphs, with no bound on the places of a part. If connected pieces have bounded size, plans are found in polynomial time. If not, deciding whether a plan exists is not polynomial, unless W[1] lies in nonuniform FPT (Theorem 4). If every reachable state leads back to the start, the same split holds for strongly connected pieces, with plans written in short form (Theorem 23).
- read: theorems
- gives: When every play can be undone, only circles of mutual dependence make a class of graphs hard. Dependence that runs one way does not, however many parts there are.
- limits: The hard side needs parts with more and more places. Short form means the play itself can still be exponentially long. It says nothing about the shortest play.
- use: When every play can be undone, chains and trees of one-way gates can give long plays that a generator still solves fast. Bars that block each other give arrows both ways, so they can form large circles, where no such promise holds.
- for: M limit cost
- where: research/background/planning.md

### always_solvable_order
- cite: A. Jonsson, P. Jonsson, Lööw, Limitations of acyclic causal graphs for planning, Artif. Intell. 2014, https://www.ida.liu.se/~petjo00/Research/Papers/Journal/J42/J42.pdf
- says: This adds three results to the entry `unary_planning`. Let the arrows of dependence have no circle, and let each part taken alone have a route of moves from any of its places to any other. Then a plan exists from every state to every goal (Lemma 17). Asking for a plan of at most a given length is still PSPACE-complete there (Theorem 3). With two places per part and no circle, where each part either never returns or can reverse each move under the same outside conditions, plan existence is NP-complete (Proposition 16).
- read: theorems
- gives: A test on the drawing that certifies a puzzle can always be solved and never gets stuck, with no search. The same puzzles can hide a shortest solution that is very hard to find.
- limits: It needs dependence without circles, so parts that block each other are outside it.
- use: Give each part a path it can travel both ways and let each gate depend only on earlier parts. Every scramble is then a fair start, and the kit needs no reset key.
- for: M limit bound
- where: research/background/planning.md

### single_release_place
- cite: Bäckström, Nebel, Complexity results for SAS+ planning, IJCAI 1993, https://ijcai.org/proceedings/1993/0198.pdf and Bylander, Complexity results for planning, IJCAI 1991, https://ijcai.org/proceedings/1991/0041.pdf
- says: Each move changes one part. Call the rules single-valued when all moves that ask about a part without moving it ask for the same place of it. Then a solvable puzzle has a plan of polynomial length (Theorem 4.2), found in polynomial time (Theorem 6.1), while deciding whether a plan of given length exists is NP-complete (Theorem 4.3). Without that rule, m two-place parts can need 2^m - 1 moves (Theorem 5.1). Bylander, for true or false facts: one change per move is PSPACE-complete (Theorem 3), but polynomial if all conditions are positive (Theorem 7).
- read: theorems
- gives: A solution longer than polynomial, with one part moving at a time, needs some part that others want in two different places.
- limits: The condition "not in place q" counts as one move for each other place. So it is single-valued only when one other place is left.
- use: A quick filter before any search. For each part, list the places that other parts ask for. If every list has at most one place, the solution is at most polynomially long and the design can be dropped.
- for: M limit bound
- where: research/background/complexity.md

### chain_five_places
- cite: Giménez, A. Jonsson, Planning over chain causal graphs for variables with domains of size 5 is NP-hard, JAIR 2009, https://arxiv.org/abs/1401.3467
- says: Put the parts in a line. Each move changes one part and asks only about the part just before it. With at most five places per part, plan existence is NP-hard (Proposition 5.5). With two places it is polynomial, a result of Brafman and Domshlak from 2003. The paper leaves three and four places open.
- read: theorems
- gives: Even the plainest line of influence is hard once parts have five places.
- limits: Influence runs one way along the line, and a step need not have a reverse. So it does not settle chains of bars that touch and block each other both ways.
- use: A line of five-place parts with directed steps, such as ratchets, is rich enough for hard puzzles. With two-way steps in every part, `always_solvable_order` says that a plan always exists, so the challenge moves to its length.
- for: M limit
- where: research/bars/long_plays.md

### macro_solutions
- cite: A. Jonsson, The role of macros in tractable planning, JAIR 2009, https://arxiv.org/abs/1401.3486
- says: Let dependence have no circle and let each move change one part. Call a part reversible if, from every state it can reach together with all the parts it depends on, its start can be reached again (Definitions 4.5 and 4.6). If all parts are reversible, an algorithm returns a plan exactly when one exists (Theorem 4.8), in time polynomial in parts, places and moves (Theorem 4.9). The plan is a list of nested sequences and can be exponentially long when written out. One special family also gets shortest plans in polynomial time (Theorem 3.6).
- read: theorems
- gives: Short written solutions for very long plays, built without a search of the states.
- limits: The plan is not shortest in general.
- use: Print the solution sheet as nested steps, such as "do A, turn part 4, undo A". The same form lets a checker replay a solution part by part.
- for: cost example
- where: research/background/synthesis.md

### short_solution_hardness
- cite: Bäckström, P. Jonsson, Ordyniak, Szeider, A complete parameterized complexity analysis of bounded planning, J. Comput. Syst. Sci. 2015, https://arxiv.org/abs/1310.7828
- says: The parameter is k, the number of moves allowed. In general the question is W[2]-complete (Theorems 1 and 4). With one change per move it is in W[1] (Theorem 5). It stays W[1]-hard with two places, single-valued conditions, and at most one condition and one change per move (Theorem 2). It is fixed-parameter tractable when each place of each part is reached by at most one move (Theorem 6), and when moves have no conditions and at most two changes (Theorem 7).
- read: theorems
- gives: A short solution among many parts is still hard to find, even under very plain rules. One limit that helps is a single way into each place.
- limits: Theorem numbers are from the 2013 preprint. This is worst case over all rule sets. It does not say that a given small puzzle is hard for people.
- use: Hide a solution of ten moves among many similar parts instead of stretching the play. To keep the solver fast, give each place of each part only one way in.
- for: limit cost
- where: research/background/complexity.md

### thin_gadget_boards
- cite: MIT Gadgets Group (Demaine, Diomidova, Gomez, Hecher, Lynch), Hardness of Traversing Gadget Systems with Small Bandwidth, SAND 2025, LIPIcs 330, paper 11, https://doi.org/10.4230/LIPIcs.SAND.2025.11
- says: One walker in a long row of small parts is PSPACE-complete for one kind of part with 8 ports and 4 states at bandwidth 7 (Theorem 1), and for doors with branching passages at bandwidth 214 (Corollary 2). In the plane, locking 2-toggles with branching passages suffice at some constant bandwidth (8). Boards of constant height stay hard for tilting single cells and dominoes (13) and for pushing and pulling one block among fixed blocks (14). If every part changes only finitely often, the problem is fixed-parameter tractable in states per part plus treewidth (10).
- read: theorems
- gives: A strip of fixed height with repeated modules can hold a growing memory, and only the length grows. It is the walker's version of `narrow_constraint_logic`.
- limits: The constants are too large to build. Whether some part is still hard below bandwidth 7 is open.
- use: Plan a long puzzle as printed modules repeated along a rail beside a fixed number of tracks. Use parts that can be set back. By Theorem 10, parts that wear out leave a narrow strip easy to compute.
- for: M limit
- where: research/universal/lane_plate.md

### two_door_buttons
- cite: van der Zanden, Bodlaender, PSPACE-completeness of Bloxorz and of Games with 2-Buttons, CIAC 2015, https://arxiv.org/abs/1411.5951
- says: Reaching an exit past doors is PSPACE-hard when each button acts on two doors (Theorem 5). The proof has each door obey two buttons. If each door obeys one button, the problem is in NP. Rolling a 1 by 1 by 2 block over switches and trapdoors is PSPACE-complete (2), also with all trapdoors first open or all first closed (3, 4). With tiles that break after one use but no switches, the block is NP-complete and a single cube polynomial (7). A cube with switches and trapdoors is polynomial (8).
- read: theorems
- gives: Small links between levers and gates give full hardness. A rolling block's orientation lets two routes cross on one flat board.
- limits: The links from buttons to doors must be built or hidden. All doors first open is easy. All first closed is hard by Theorem 6, which needs doors obeying three buttons and omits its construction.
- use: Let one slider open a gate and close another, and let two sliders act on each gate. For a crossing without a bridge, let the block arrive upright on one route and lying on the other.
- for: M limit
- where: research/background/complexity.md

### unit_rush_hour
- cite: Brunner, Chung, Demaine, Hendrickson, Hesterberg, Suhl, Zeff, 1 x 1 Rush Hour with Fixed Blocks is PSPACE-complete, FUN 2021 (published 2020), https://arxiv.org/abs/2003.09914
- says: A square board is full of unit blocks except for one empty cell. Each block slides only sideways, only up and down, or not at all. Bringing a given block to the left edge is PSPACE-complete. The source problem moves one gap on a flat graph with two colours of directed edges, at most three at a vertex, where each edge turns round after use (Theorem 3.1). Without fixed blocks, the cells one gap can reach form a rectangle (5.1).
- read: theorems
- gives: Equal small cubes, each with a fixed direction, are enough. No long cars are needed.
- limits: Hardness without fixed blocks is open. Theorem 5.1 covers only one gap.
- use: Print one cube with a straight key underneath, and a tray with crossing grooves. Turning the cube before play sets its direction. Add fixed cubes. One kit then serves every layout of its size.
- for: M limit
- where: research/background/reconfiguration.md

### pulling_blocks
- cite: Ani, Asif, Demaine, Diomidova, Hendrickson, Lynch, Scheffler, Suhl, PSPACE-completeness of Pulling Blocks to Reach a Goal, Journal of Information Processing 28 (2020), https://arxiv.org/abs/2006.04337 and Demaine, Grosof, Lynch, Push-Pull Block Puzzles are Hard, CIAC 2017, https://arxiv.org/abs/1709.01241
- says: A walker on a grid pulls up to k blocks and must reach a cell. With fixed blocks or thin walls this is PSPACE-complete for every k and for no limit, with optional or forced pulls (first paper, Theorem 2.4, Corollary 2.5). Under gravity with fixed blocks it holds for optional pulls with k at least 2 and forced pulls with k at least 1 (3.3, 3.5). In space, pushing and pulling the same number k is PSPACE-complete for k above 1 with fixed blocks and for k = 1 with thin walls (second paper, 3.1, 3.2).
- read: theorems
- gives: In the second paper every move can be taken back, and the puzzle is still hard.
- limits: All results need fixed blocks or walls. In the plane the second paper proves only NP-hardness. One optional pull under gravity with fixed blocks is known only to be NP-hard. The goal is a place, not a pattern of blocks.
- use: A magnet or hook that drags one block behind a slider is enough as the working part. If dead ends should be impossible, let the slider both push and pull the same number of blocks.
- for: M limit
- where: research/background/complexity.md

### counter_gadgets
- cite: MIT Hardness Group (Demaine, Hall, Layers, Ruiz, Venkat), You Can't Solve These Super Mario Bros. Levels: Undecidable Mario Games, FUN 2024, revised preprint 2026, https://arxiv.org/abs/2405.10546
- says: One kind of part holds a number without upper limit. A walker can add one, subtract one unless it is zero, or pass only if it is zero. Whether the walker can reach the exit of a finite network of such parts is RE-complete, so undecidable (Corollary 2.3). It stays so in the plane for every flat arrangement of the three passages (Theorem 2.4). It stays RE-hard if the player picks each added or taken amount within fixed limits whose lower ends are above zero (2.5).
- read: theorems
- gives: One flat part that leads from finite puzzles to undecidable ones, without an added crossing and without exact counting.
- limits: The number must be unbounded, so no finite print realizes it. With a limit on the number the problem is decidable.
- use: Read the part as a column of beads with a feeler that passes only when the column is empty. A finite column is the buildable version, and an endless one is the model for the abstract case.
- for: C limit
- where: research/background/universal_limits.md

### spawning_robots
- cite: Ani, Coulombe, Demaine, Diomidova, Gomez, Hendrickson, Lynch, Complexity of Motion Planning of Arbitrarily Many Robots: Gadgets, Petri Nets, and Counter Machines, SAND 2023, https://arxiv.org/abs/2306.01193
- says: A source supplies any number of equal walkers, moved one at a time by one player. The parts are doors with two passages, where using the open one closes it and opens the other. Whether some walker can reach a place is EXPSPACE-complete (Theorem 4.6). Reaching one exact final arrangement is PSPACE-complete with a source alone (4.9), and ACKERMANN-complete if a sink may also remove walkers (4.8). If walkers run by fixed rules without a player, reaching a place is RE-hard for a stated set of four parts (3.2).
- read: theorems
- gives: A translation between walkers in gadgets and Petri nets. It shows what an unlimited supply of equal loose parts adds.
- limits: The supply must be unlimited. With a fixed number of walkers and one player both questions are in PSPACE.
- use: Model a marble puzzle with a hopper and a drain as a Petri net before building it. Known Petri net methods can then test which patterns occur. Without a drain, an exact goal pattern fixes the number of marbles released.
- for: M limit
- where: research/background/universal_limits.md

### grid_search_meaning
- cite: Wang, Chiang, Yap, On soft predicates in subdivision motion planning, Computational Geometry 48 (2015), https://cs.nyu.edu/~exact/doc/CGTA-final-Journal2015.pdf
- says: A planner splits position space into square boxes down to size eps. For a disc robot in the plane with exact box tests, if a path of clearance sqrt(2) eps exists, it returns a path of clearance eps/4. If no grid path of essential clearance eps/4 exists, it reports no path. Both constants are sharp for this planner (Theorem A). In between, either answer may come. With approximate box tests of quality s, eps/4 becomes s eps/4 in both parts (Theorem B). Essential clearance ignores the short end pieces. Section 6 treats a turning triangle.
- read: theorems
- gives: The meaning of yes and no from a grid search with gaps. Yes gives a path, with clearance at least eps/4 apart from its end pieces. No means only that no path of clearance sqrt(2) eps exists.
- limits: One moving body in the plane. The constants belong to this planner. It gives no proof about tight passages.
- use: State each grid result on a kit with two clearances, the one a found path has and the one a negative answer excludes. Choose printed gaps outside the band between them.
- for: T E
- where: research/background/planning.md

### steady_stack_hard
- cite: Palmer, Computational complexity of motion and stability of polygons, PhD thesis, Cornell University (1987), https://hdl.handle.net/1813/6804, with Baraff, Mattikalli, Khosla, Minimal fixturing of frictionless assemblies, report CMU-RI-TR-94-08 (1994), https://www.ri.cmu.edu/pub_files/pub1/baraff_david_1994_1/baraff_david_1994_1.pdf
- says: For touching polygons with mass, deciding whether the arrangement is at rest is NP-hard, with and without friction. Deciding whether any polygon can move without overlap is NP-hard too, and NP-complete for translations. The 1994 report notes that the frictionless hardness needs contacts with no clear normal, such as corner on corner. When every contact has a well-defined normal and there is no friction, one linear program decides whether the assembly stays put under a given load. With friction, a force balance is necessary and not sufficient, as a later thesis reports (https://arxiv.org/abs/2103.06252).
- read: abstract of the thesis, the relevant parts of the 1994 report, secondary for the friction remark
- gives: No fast general test for a steady or a jammed arrangement is expected. A force balance does not certify that a loose assembly with friction stays put.
- limits: The thesis itself was not seen, so its exact input form and theorem numbers are missing. A later source calls the stability problem co-NP-complete, which its abstract does not say.
- use: If a puzzle must hold a state by its own weight, give it a stop that works without friction and avoid corner on corner contacts. Then the linear test is enough for that load.
- for: T limit
- where: research/background/physics.md

### swap_two_letters
- cite: Mouawad, Nishimura, Raman, Wrochna, Reconfiguration over tree decompositions, IPEC 2014, LNCS, 246-257, https://arxiv.org/abs/1405.2447
- says: There is one fixed finite alphabet and one fixed list of reversible rules, each trading two neighbouring letters for two others. Deciding whether one word can become another is PSPACE-complete (Lemma 3, a variant of work by Bauer and Otto). The list can be chosen so that every rule changes only one letter of the pair (Claim 1 in the appendix).
- read: proof
- gives: A hard puzzle that is one row of identical dials with one kind of contact between neighbours. Only the length and the two pictures change.
- limits: The alphabet comes from a Turing machine and its size is not given. The row must grow for hardness. A row of fixed length has a fixed finite graph.
- use: Put n equal dials in a row. Shape the contacts so that a dial can turn between two marks only while its left or its right neighbour shows a given mark. Every move can be undone.
- for: M word limit
- where: research/background/complexity.md research/background/reconfiguration.md

### four_pair_matching
- cite: Halava and Salo, The Post Correspondence Problem with Four Pairs, 2026 preprint, https://arxiv.org/abs/2612.09469
- says: A tile carries one word above another. The question is whether some nonempty row of tiles, with repeats, reads the same above and below. No algorithm decides this for four distinct pairs of nonempty binary words (Theorem 1). Neary's published proof, cited in `two_letter_tags`, needs five pairs.
- read: theorems
- gives: The smallest known number of tile kinds for an undecidable one-row matching puzzle.
- limits: Two pairs are decidable and three are open. The tile supply must be unlimited, and the construction gives enormous words. The preprint reports a Lean formalization.
- use: Make four kinds of two-track strip whose upper and lower edges have different lengths. The player lays a row that ends flush with equal tracks. A limited supply gives a finite puzzle.
- for: limit example
- where: research/background/complexity.md

### counter_reachability
- cite: Leroux, The reachability problem for Petri nets is not primitive recursive, FOCS 2021, https://arxiv.org/abs/2104.12695; Czerwiński and Orlikowski, Reachability in vector addition systems is Ackermann-complete, FOCS 2021, https://arxiv.org/abs/2104.13866; Czerwiński, Jecker, Lasota, Leroux, Orlikowski, New lower bounds for reachability in vector addition systems, FSTTCS 2023, https://arxiv.org/abs/2310.09008
- says: Each move adds a fixed whole-number vector to some piles, and no pile may go below zero. Deciding whether one exact position leads to another is Ackermann-complete when the number of piles is part of the input. The upper bound is by Leroux and Schmitz (2019), and the first two papers prove the lower bound. With a finite control state, 2k+3 piles already give hardness for level k of the fast-growing hierarchy, for k at least 3 (third paper, Theorem 1). Level 3 is a tower of exponentials.
- read: theorems
- gives: The exact difficulty of one-way exchange puzzles with loose tokens and no test for an empty pile.
- limits: Piles are unlimited and moves are one-way. With a cap on every pile the problem is finite. For two piles see `two_blocked_counters`.
- use: Model trading puzzles with jars of tokens this way. To keep a design tractable, make each exchange reversible as in `reversible_counters`, or cap the jars.
- for: limit cost
- where: research/gates/two_integer.md research/background/complexity.md

### reversible_counters
- cite: Mayr and Meyer, The complexity of the word problems for commutative semigroups and polynomial ideals, Adv. Math. 46 (1982) 305-329, https://doi.org/10.1016/0001-8708(82)90048-2 and Leroux, Vector addition system reversible reachability problem, LMCS 9(1:5) 2013, https://arxiv.org/abs/1301.4874
- says: If every exchange of tokens between piles can be undone, deciding whether two positions are connected takes exponential space, and that much is needed (Mayr and Meyer). With one-way exchanges, deciding whether two positions reach each other is EXPSPACE-complete (Leroux, Theorem 10.7). If they do, runs of length at most 17d²x^(15d^(d+2)) exist both ways. Here d is the number of piles and x is (1+2a)(1+2m), for the largest absolute entry a of a move and m of the two positions (Corollary 10.6).
- read: abstract for the first, theorems for the second
- gives: An explicit limit on solution length for reversible exchange puzzles. Undoing moves lowers the difficulty from Ackermann growth to exponential space.
- limits: The length bound is an upper bound and far too large for search. Piles are unlimited.
- use: For a puzzle with d kinds of loose token and reversible trades, quote the bound as proof that a search can stop. Compare measured shortest plays with it.
- for: bound limit cost
- where: research/gates/two_integer.md research/background/complexity.md

### automaton_group_words
- cite: Wächter and Weiß, An automaton group with PSPACE-complete word problem, Theory Comput. Syst. 67, 178-218 (online 2022), https://arxiv.org/abs/1906.03424 and Bartholdi and Mitrofanov, The word and order problems for self-similar and automata groups, Groups Geom. Dyn. 14 (2020) 705-728, https://arxiv.org/abs/1710.10109
- says: A finite invertible machine reads a row of marks and rewrites it mark by mark. Stacking its states and their inverses gives a group. For one fixed machine on two marks, deciding whether a stack changes no row at all is PSPACE-complete (first paper, Theorem 10). For another fixed machine with states s and t, no algorithm decides for which n some number of repeats of the stack s t^n changes no row of any length (second paper, Theorem B2).
- read: theorems
- gives: Hard questions about a stack of copies of one reversible part, rather than about a choice of moves.
- limits: The question ranges over rows of every length. It does not say that one given row is hard.
- use: Pass a row of flip tabs through a stack of identical reading discs, each set to its own start state. Ask the player for a row that comes out changed. The stack order is the instance.
- for: word limit
- where: research/background/complexity.md research/words/run_universal.md

### moves_versus_time
- cite: Birget, Ol'shanskii, Rips, Sapir, Isoperimetric functions of groups and computational complexity of the word problem, Ann. of Math. 156 (2002) 467-518, https://arxiv.org/abs/math/9811106
- says: Let a nondeterministic machine solve the word problem of a finitely generated group in time at most T(n), with T^4 superadditive. Then the group embeds, with bounded distortion of lengths, in a finitely presented group whose isoperimetric function is equivalent to n²T(n²)^4 (Theorem 1.1). So the word problem is in NP exactly when the group lies in a finitely presented group where polynomially many relator moves suffice.
- read: theorems
- gives: Fewest moves and guessing time agree up to a polynomial, once extra generators are allowed.
- limits: The larger group is not small or explicit here. Within one given group, fewest moves can be far larger than solving time, as in `hydra_words`.
- use: When a compiled loop puzzle has exponential solutions, ask whether extra loops and discs could shorten them. This theorem says when such helpers exist for groups.
- for: word cost bound
- where: research/background/complexity.md research/universal/solution_size.md

### complexes_in_three_space
- cite: Matousek, Sedgwick, Tancer and Wagner, Embeddability in the 3-sphere is decidable, J. ACM 65 (2018), https://arxiv.org/abs/1402.0815, and de Mesmay, Rieck, Sedgwick and Tancer, Embeddability in R^3 is NP-hard, https://arxiv.org/abs/1708.07734
- says: An algorithm decides whether a given 2-complex embeds in three-space (first paper, Theorem 1.1), and also a given 3-complex (Corollary 1.2). Piecewise linear and topological embedding agree here. The same problems are NP-hard (second paper, Theorem 1.1), even for connected orientable manifolds of dimension three whose boundary is made of tori.
- read: theorems
- gives: Whether a wanted free space fits exactly in three sliding coordinates can be decided, but no fast general test should be expected.
- limits: The running time bound that the authors get is larger than an iterated exponential tower. Membership in NP was left open. The question up to homotopy type is a different one.
- use: Choose target shapes from families with a known placement in space, or simply connected ones, instead of testing arbitrary complexes.
- for: limit C M
- where: research/background/complexity.md research/universal/planar_part.md

### embedding_by_dimension
- cite: Matousek, Tancer and Wagner, Hardness of embedding simplicial complexes in R^d, J. Eur. Math. Soc. 13 (2011) 259-295, https://arxiv.org/abs/0807.0336
- says: The question is whether a k-complex has a piecewise linear embedding in dimension d, with k and d fixed. For d at least 2k+1 the answer is always yes. It is undecidable for k = d-1 and k = d when d is at least 5 (Theorem 1.1). It is NP-hard when d is at least 4 and k is from (2d-2)/3 to d (Theorem 1.3), which includes 2-complexes in dimension 4. For k at least 3 and d = 2k it takes polynomial time.
- read: theorems
- gives: Exact dimension conditions: 2-complexes always fit in five coordinates and are NP-hard to place in four. No algorithm decides which complexes of dimension four fit in five coordinates.
- limits: Exact embedding only, not up to homotopy. A later claim of undecidability in other dimensions has a reported gap (Skopenkov, https://arxiv.org/abs/2008.00492).
- use: A general construction should take an already placed polyhedron as input, or have 2k+1 coordinates for a k-complex, and not search for the placement itself.
- for: limit M A cost
- where: research/universal/one_body_three.md research/background/complexity.md

### any_order_freezing
- cite: Goles, Maldonado, Montealegre, Ríos-Wilson, On the complexity of asynchronous freezing cellular automata, Information and Computation 281, 2021, 104764, https://arxiv.org/abs/1910.10882
- says: Cells turn on once and never go back. They are updated one at a time, and the question is whether some order changes a given cell. On the square grid with four neighbours, let a cell turn on only when exactly two neighbours are on. The question is then NP-complete (Theorem 6). For every other rule that turns a cell on when the count lies in a fixed interval, on triangular and square grids, it has a fast parallel algorithm. For every one-dimensional freezing rule it is in NL (Theorem 1).
- read: theorems
- gives: One identical one-way rule in every cell already makes the player's order a hard choice. "At least two" is easy and "exactly two" is hard.
- limits: Worst case over starting patterns. Sets of counts that form no interval, such as one or four, are not all settled. Nothing is said about typical boards or reset.
- use: Make a board of pegs where each peg may drop only when exactly two neighbours are down, with one marked peg as the goal. A wrong order blocks it. Generate boards by search and keep those with few winning orders.
- for: limit example
- where: research/background/complexity.md

### backward_step_hard
- cite: Salo, Törmä, Structure and computability of preimages in the Game of Life, Theoretical Computer Science 1042, 2025, 115237, https://arxiv.org/abs/2308.10198; Goles, Montealegre, Ríos-Wilson, Theyssier, On the impact of treewidth in the computational complexity of freezing dynamics, 2020, https://arxiv.org/abs/2005.11758
- says: In the Game of Life, deciding whether a pattern with finitely many live cells has a predecessor is NP-complete (Theorem 5). Deciding whether a finite patch can never appear after a step is coNP-complete (Theorem 6). For a periodic pattern, whether a predecessor exists is undecidable (Theorem 8). For freezing rules, Goles and coauthors show that finding predecessors, predicting and reaching a state in any order all have fast parallel algorithms when the number of states, the degree and the treewidth of the network are bounded (Theorem 25).
- read: theorems
- gives: Running one local step backward is a hard puzzle even for a fixed two-state rule. Long narrow boards of one-way cells stay easy.
- limits: Hardness needs large boards. The treewidth result is for freezing rules only, and a hardness result says it should not scale well with the width (Corollary 29).
- use: Show a finished pattern and ask for the pattern one step earlier, with the rule built into the board so it checks the answer. Keep the board about as wide as it is long if it should be hard.
- for: limit
- where: research/background/complexity.md

### chip_rotor_reach
- cite: Tóthmérész, Rotor-routing reachability is easy, chip-firing reachability is hard, European Journal of Combinatorics 101, 2022, 103466, https://arxiv.org/abs/2102.11970
- says: Whether one rotor position with chips can be reached from another is decidable in polynomial time, even with many parallel edges (Theorem 3.1), by a simple test (Theorem 3.4). For chip firing on strongly connected directed graphs with parallel edges there is no polynomial algorithm unless the polynomial hierarchy collapses to NP (Theorem 2.3). An algorithm runs in time polynomial in the input size and the period length, so graph classes with polynomial period length, such as Eulerian digraphs, are easy (Theorem 2.2).
- read: theorems
- gives: Two rules that look alike differ sharply. A switch that turns at each pass keeps reachability easy, while a threshold that releases many at once can make it hard.
- limits: The hardness is proved for edge multiplicities written in binary. A 2026 preprint claims that deciding whether firing ever stops is NP-complete on simple digraphs too, https://arxiv.org/abs/2610.23523.
- use: Use turning switches in parts whose state must be checked quickly, such as counters and resets. Look for hard play in parts that release several balls at a threshold along one-way channels.
- for: limit cost
- where: research/background/complexity.md

### sandpile_by_dimension
- cite: Formenti, Perrot, How hard is it to predict sandpiles on lattices? A survey, Fundamenta Informaticae 171, 2020, https://arxiv.org/abs/1909.12150; Cairns, Some halting problems for abelian sandpiles are undecidable in dimension three, SIAM Journal on Discrete Mathematics 32, 2018, https://arxiv.org/abs/1508.00161
- says: In a fixed dimension a finite pile settles in polynomially many steps (survey, Theorem 1). With nearest neighbours, prediction is fast in parallel on a line (Theorem 2) and P-complete from three dimensions up, even for one added grain (Theorem 5). On the plane it is open, and two independent runs of topplings cannot cross (Theorem 6). For a periodic pile plus finitely many grains, whether it ever stops is undecidable in three dimensions (Cairns, Theorem 3). Cairns remarks that the methods also work three layers thick.
- read: theorems
- gives: One toppling rule computes once there are three layers. Flat boards with nearest neighbours lack the crossing that the known constructions need.
- limits: The plane with nearest neighbours is neither proved easy nor proved P-complete. Wider neighbourhoods do allow crossings on the plane (Theorems 7 and 8).
- use: Give a cascade machine made of identical tipping cups three layers, or a special crossing piece. Do not expect crossing signals from a single flat layer of cups that tip to their nearest neighbours.
- for: limit bound
- where: research/background/physics.md

### blocked_moves_hard
- cite: Fleischer, Stober, Thumm, Weiß, Membership and Conjugacy in Inverse Semigroups, ICALP 2025, https://arxiv.org/abs/2502.10103
- says: Each move is a partial one-to-one map on a list of points, so it can be undone but is blocked where undefined. The question is whether a given map is a product of the moves. Take a variety (closed under finite products, inverse subsystems and quotients). If all its members are strict inverse semigroups, the question is in NC; otherwise it is PSPACE-complete (Theorem B). In the strict case the domains of products cut each orbit into disjoint blocks (Lemma 33). Whether two-state reversible machines, each with one accepting state, accept a common word is PSPACE-complete (Theorem 59).
- read: theorems and the hardness proof
- gives: An exact border, for whole varieties, between blocking that is easy and blocking that can be PSPACE-hard. Parts with two states and moves that can be undone are enough for hardness.
- limits: One chosen puzzle with partly overlapping domains can still be easy. Membership asks for an exact map, not for one position. Shape, planarity and the number of moves are not treated.
- use: List the states each move and its reverse accept. If these sets are equal or disjoint inside each orbit, the system is strict (a short argument, not in the paper). For hard puzzles let them overlap in part, for example with two-position sliders.
- for: M limit
- where: research/background/algebra.md

### pinned_discs_hard
- cite: Yamada, van der Zanden, Uehara, Puzzles are hard enough just by rotations, CCCG 2025, pages 211 to 215, https://cccg-wads-2025.eecs.yorku.ca/cccg-papers/5B3.pdf
- says: Equal flat discs with bites turn about fixed pins in one plane, one at a time. Deciding whether one arrangement can be turned into another is PSPACE-complete (Theorem 2, outline). Choosing which disc goes on which pin so that all fit is NP-complete (Theorem 1, outline). With equally spaced pins on a line, and discs with no bite, one bite or two opposite bites, fitting takes linear time (Theorem 3). Removing discs one by one, when each may only turn about its own centre, is decided in polynomial time (Lemma 4).
- read: full
- gives: One flat layer of pinned discs can carry wires, AND and OR, with no sliding parts and no second layer.
- limits: The bites are exact curves with no play, so clearance is not treated. The result is about hardness, not about keeping the solution graph.
- use: Discs on a pegboard are a second way to build gate rules next to sliding plates. Test the AND, OR and wire discs with real clearance before relying on them.
- for: M limit example
- where: research/background/rotations.md

### refusing_neighbours_hard
- cite: Yang, Zhang, Friends-and-strangers is PSPACE-complete, Information Processing Letters 190 (2025) 106573, https://arxiv.org/abs/2402.03685
- says: A board is full, and two neighbours may swap only if a second graph calls them friends. Deciding whether one arrangement can become another is PSPACE-complete, even on planar boards where each place has at most three neighbours (Theorem 1). The construction uses eight kinds of pieces. The authors remark, without a written proof, that asking whether one piece can reach one place is equally hard.
- read: theorem and proof
- gives: Swaps with a fixed list of pairs that refuse can be PSPACE-hard, with no gap and no moving walls.
- limits: The friendship rule is a condition on pairs of kinds. The paper gives no physical form for it.
- use: Give the pieces at most eight edge types and a table of pairs that may pass. Use a path or ring when a readable invariant is wanted (see swap_if_friends), and a branching board when difficulty is wanted.
- for: M limit
- where: research/background/complexity.md

### god_number_hardness
- cite: Lohrey, Thumm, Word Length and Diameter in Permutation Groups, 2026 (preprint), https://arxiv.org/abs/2609.26307, with Lohrey, The parameterized diameter problem for permutation groups, 2026 (preprint), https://arxiv.org/abs/2612.04549
- says: Every move is an always allowed permutation. Deciding whether k moves are enough for every position is PSPACE-complete for k in binary (Theorem 1.1), already for solvable groups of derived length at most three (Corollary 1.4). For k in unary it is complete for the second level of the polynomial hierarchy, even when the moves generate every order (Theorem 1.5). With k as parameter the complement is A[2]-complete, already for independent two-way toggles (second paper, Theorem 1.1). One permutation with cycles of the first n prime lengths has diameter exp(c n log n).
- read: theorems and introductions
- gives: No fast general method for the worst-case number of moves is expected, even for light-switch boards. Always allowed moves can give very long shortest solutions when pieces split into separate orbits.
- limits: These are worst cases over growing puzzles. Small kits can be searched in full.
- use: State a worst-case move count only after a full search or a proof for that family. For a long solution with one simple motion, drive several rings of coprime lengths together.
- for: cost limit bound
- where: research/background/algebra.md

### stack_sidings
- cite: König, Lübbecke, Sorting with Complete Networks of Stacks, ISAAC 2008, https://www.or.rwth-aachen.de/files/research/publications/stack-sorting.pdf, with Felsner, Pergel, The Complexity of Sorting with Networks of Stacks and Queues, ESA 2008, https://page.math.tu-berlin.de/~felsner/Paper/sqsort.pdf
- says: Numbered pieces enter k stacks in a given order, may move between them, and must leave sorted. If some pieces may not sit directly on some others, solvability is PSPACE-complete for every fixed k of at least 3 (Theorem 4, outline). Without conflicts every order can be sorted, but for fixed k of at least 4 roughly approximating the fewest stack-to-stack moves is NP-hard (Theorem 2). The worst case is order n log n for fixed k of at least 3, and at least order n^(2-e) for two stacks, for every e above 0 (Felsner and Pergel, Theorems 1 to 3).
- read: theorems
- gives: Three posts and a rule about who may sit on whom can be PSPACE-hard. Without such a rule, a third post drops the worst case from nearly quadratic to n log n.
- limits: The PSPACE proof uses arbitrary conflict lists and a growing number of pieces. The papers leave open how hard the fewest moves are for two or three stacks.
- use: A train yard or three-post puzzle with shaped tops and undersides, so that wrong pairs will not seat. Without conflicts, two posts can need far more moves than three.
- for: M cost limit bound
- where: research/background/complexity.md

### stacked_prism_colours
- cite: E. Demaine, M. Demaine, Eisenstat, Morgan, Uehara, Variations on Instant Insanity, LNCS 8066, 2013, https://erikdemaine.org/papers/InstantInsanity_Ianfest2013/
- says: Stack coloured pieces so that no visible side shows a colour twice. Regular triangular prisms that turn and flip take polynomial time (Theorem 2). Square prisms with the same freedom are NP-complete (Theorem 3). On a rod, where pieces turn but do not flip, regular k-sided pieces are NP-complete for every k of at least 3 (Theorem 4). If each piece has just two placements, the same two for all, polynomial time is enough (Theorem 5). The same holds for boxes with a base that is not square (Theorem 7).
- read: theorems
- gives: The symmetry of one piece decides easy or hard. Taking the flip away from triangles makes them hard.
- limits: n and the number of colours grow. The rule is that colours differ along a side, not that edges match. Small stacks are easy to search.
- use: For levels that can grow hard, thread many triangular or square rings on a rod that stops flips. For an easy first level, use flat bricks or parts with two placements, which a quick exact solver handles.
- for: M limit
- where: research/background/complexity.md

### matching_rule_variants
- cite: Bosboom and others, Edge Matching with Inequalities, Triangles, Unknown Shape, and Two Players, Journal of Information Processing 28, 2020, https://arxiv.org/abs/2002.03887
- says: Square tiles carry a number on each side and may be turned. At each joint the left or upper number must be at most the other. Every m by n board is then solvable, in O(mn log mn) time (Theorem 2.1). With strict inequality one row is NP-complete (Theorem 2.6), but any board is solvable if all numbers differ (Corollary 2.2). With equal colours, one row of equilateral triangles is NP-complete (Theorem 4.1). One row of right isosceles triangles joined by their legs takes linear time (Theorem 4.9).
- read: theorems
- gives: A map of which small change of joint rule or tile shape makes matching hard or always solvable.
- limits: Hardness is for growing numbers of tiles and colours. One row of squares with equal colours is in the entry `edge_matching_strip`.
- use: Number the tile sides, all different, and ask for rising numbers to the right and downward. Any tiles then have a solution that sorting finds, so this suits beginners. Repeated numbers with strict rise allow hard cases.
- for: M bound
- where: research/background/complexity.md research/puzzles/comb_puzzle.md

### domino_chain_players
- cite: Demaine, Ma, Waingarten, Playing Dominoes Is Hard, Except by Yourself, FUN 2014, LNCS 8496, https://erikdemaine.org/papers/Dominoes_FUN2014/
- says: Dominoes may carry any symbols, all are face up, a player adds one to either end of the chain, and nobody may pass. One player alone can decide in polynomial time whether all dominoes fit in one chain, since it is an Eulerian path (Theorem 3). With any fixed number of at least two players, it is NP-complete whether all together can help the first player empty a hand (Corollary 2). Whether the first player can force a win against the others is PSPACE-complete (Corollary 6).
- read: theorems
- gives: A chain of two-ended parts is easy to check. The depth comes from whose turn it is and from fixed hands.
- limits: Hardness needs growing sets of symbols. Chains only, with no branches at doubles.
- use: For parts with two typed ends, check a closed ring by parity: each end type must occur an even number of times and all types must be linked. An open chain may have two odd types. Divide parts into hands played in turn for depth.
- for: bound example
- where: research/background/games.md

### undo_without_history
- cite: Lange, McKenzie, Tapp, Reversible space equals deterministic space, Journal of Computer and System Sciences 60, 354-367, 2000, https://doi.org/10.1006/jcss.1999.1672 ; Buhrman, Tromp, Vitányi, Time and space bounds for reversible simulation, 2001, https://arxiv.org/abs/quant-ph/0101133
- says: The first paper: every deterministic computation in space S can be done reversibly in space of the same order, by cycling through the tree of its configurations, at the cost of exponential time. The second, Theorem 1: a run of time T and space S can be done reversibly in time 3^k 2^O(T/2^k) S and space S(1+O(k)), for any k from 0 to log T.
- read: secondary for the first, theorems and proof sketch for the second
- gives: A forced one-way process can be replaced by an undoable one with no added order of memory, at the price of longer plays.
- limits: Deterministic processes only. A puzzle where the player chooses among one-way moves is not covered, and lengths are not kept.
- use: Where a machine part must run a fixed one-way routine, plain blocking parts can imitate it without a latch and without a growing record.
- for: M cost limit
- where: research/universal/compact_compiler.md

### analyser_curve_length
- cite: Bournez, Graça, Pouly, Polynomial time corresponds to solutions of polynomial ordinary differential equations of polynomial length, ICALP 2016, https://doi.org/10.4230/LIPIcs.ICALP.2016.109 ; journal version, Journal of the ACM 64(6), 2017, https://doi.org/10.1145/3127496
- says: Consider systems y' = p(y) with p polynomial, the ideal form of a wheel-and-disc analyser. Theorem 1: a real function on an interval with polynomial-time computable ends is computable in polynomial time exactly when such a system reaches its value within e^-m, and stays there, once its curve has length polynomial in m and the input size. The length must grow at least linearly with time. Theorem 2 says the same for decision problems in P. Theorem 5 treats exponential time.
- read: theorems
- gives: Travel along the curve is the fair price of a continuous machine. Time alone can be shortened by running faster.
- limits: Exact integrators without slip, slack or noise, and a curve that only has to converge.
- use: When dials and cams do part of the work, charge the total travel of all parts instead of turns of the handle.
- for: cost limit
- where: research/background/physics.md

### flat_monotone_circuits
- cite: Limaye, Mahajan, Sarma, Evaluating monotone circuits on cylinders, planes and tori, ECCC TR06-009, 2006, https://eccc.weizmann.ac.il/report/2006/009/ ; journal version, Upper bounds for monotone planar circuit value and variants, Computational Complexity 18, 377-412, 2009, https://doi.org/10.1007/s00037-009-0265-5
- says: Theorem 17: a circuit of AND and OR gates drawn in the plane without crossings can be evaluated in SAC2, a class inside NC of problems that parallel machines solve fast. Theorem 20 gives the same for a drawing on a torus that is supplied with the circuit. The paper recalls Goldschlager's result that evaluation is P-complete for planar circuits with NOT, and for AND and OR circuits that may cross.
- read: theorems
- gives: Our own step, not in the paper: no flat AND and OR circuit, of any size, swaps two signals. A true path and a false path would have to share a gate. Two wires per bit, kept side by side, also fail in every layout.
- limits: Wires carry signals one way. The paper treats one evaluation of a circuit, so flat puzzles with parts that move back and forth are not limited by it.
- use: A single-layer push mechanism of this kind, read in one stroke, needs a second layer or a part that reverses a signal to cross two signals. A second track per bit does not help.
- for: limit M
- where: research/background/complexity.md

### chain_through_maze
- cite: Alt, Knauer, Rote, Whitesides, On the complexity of the linkage reconfiguration problem, Contemporary Mathematics 342 (2004), https://doi.org/10.1090/conm/342/06126, https://www.cs.mcgill.ca/~sue/papers/unfolding.pdf
- says: Given two noncrossing positions of a linkage with fixed bar lengths, decide whether a continuous motion without crossings joins them. Theorem 1: this is in PSPACE in any fixed dimension. Theorem 2: it is PSPACE-hard for trees in the plane. Theorem 3: it is PSPACE-hard for chains in space. In the plane one chain carries the tape as small bar switches and is pushed through a nearly rigid maze of tunnels that read and reset them.
- read: proof
- gives: A whole machine in which the only moving memory is one chain. Boxes in the tunnel walls check a clause, and dead ends with bays let chosen switches flip.
- limits: Coordinates must be fine and tunnels very narrow. The proof for space is a sketch. A single chain in the plane without walls can always be straightened, see flat_bar_chains_open.
- use: Build one tunnel that passes a short chain only when one of two links is flipped, and one dead end that can flip it. Joined by a corridor they could make a small chain-in-maze lock.
- for: M A
- where: research/background/complexity.md

### tromino_completion
- cite: MIT-ULB CompGeom Group (Z. Abel, H. A. Akitaya, L. Chung, E. D. Demaine, J. Diomidova, D. Hendrickson, S. Langerman, J. Lynch), Undecidability of Tiling with a Tromino, preprint, 2025, https://arxiv.org/abs/2509.07906
- says: No algorithm decides whether copies of one tromino, L or I, tile a given periodic set of cells in the plane. In an endless periodic strip of bounded width this is PSPACE-complete (Theorem 5.1). Both hold when the region is everything outside a periodic set of placed trominoes (Theorem 5.7). With finitely many trominoes placed in the plane the question is NP-complete (Theorem 5.9). If dominoes tile a periodic region of any dimension, they do so with the same period (Theorem 5.10), and this is decidable in polynomial time (Corollary 5.12).
- read: theorems
- gives: A sharp line for the smallest pieces. Two cells are easy in every dimension, and three cells are undecidable already in the plane.
- limits: A preprint. Undecidability and PSPACE-completeness need an endless periodic region. Any finite tray can be searched.
- use: A generator can check domino trays fast at any size. For trays with one harder piece shape, start with a few trominoes fixed in place and let the player complete the filling.
- for: limit
- where: research/background/packing.md

### some_rectangle_undecidable
- cite: J. Yang, Rectangular tileability and complementary tileability are undecidable, European Journal of Combinatorics 41, 2014, 20-34, https://doi.org/10.1016/j.ejc.2014.03.008, https://arxiv.org/abs/1212.3380
- says: No algorithm decides whether a given finite set of simply connected polyominoes, moved by translation only, tiles some rectangle (Theorem 1.2). This holds already for sets of 19 pieces (Theorem 3.5). There is a fixed set of pieces for which no algorithm decides whether the plane outside a given finite region can be tiled (Theorem 1.1). If the pieces are rectangles that question is decidable (Theorem 1.4). The largest minimum area of a tileable rectangle, over sets of total area n that tile one, grows faster than every computable function (Corollary 7.3).
- read: theorems and part of the proofs of the arXiv version
- gives: Proof that no computable bound on the tray size follows from the pieces alone.
- limits: For a rectangle of given size the question is decidable by search. For a single polyomino the paper reports no known proof that it is decidable.
- use: A program that looks for any box a piece set fills must be given a largest size, and its failure proves nothing beyond that size. Choosing the tray first avoids the problem.
- for: limit bound
- where: research/background/packing.md

### one_polycube_tiling
- cite: E. D. Demaine and S. Langerman, Tiling 3D Space by (Translates of) a Single Polycube is Undecidable, preprint, 2026, https://arxiv.org/abs/2610.12392
- says: For every fixed dimension of at least three, deciding whether translated copies of one given connected polycube fill space is co-RE-complete. The same is true if rotations, reflections or both are allowed (Theorem 1.1).
- read: full preprint, which gives an overview of the proof. The Lean code and the longer article were not read.
- gives: One solid shape is enough to encode an unlimited computation. If a shape does not fill space, a finite search shows it. If it does, no general method confirms it.
- limits: A preprint. The full proof is Lean code at https://github.com/edemaine/translation-tiling-paper, not checked here. In the plane, translates of one tile are decidable, and one tile with rotations is open. The paper gives no moves.
- use: Do not promise a test that tells whether any given solid fills space. For a kit with one repeated solid, state the box and check that box.
- for: limit
- where: research/background/universal_limits.md

### size_only_input
- cite: D. Gottesman and S. Irani, The Quantum and Classical Complexity of Translationally Invariant Tiling and Hamiltonian Problems, Theory of Computing 9, 2013, 31-116, https://doi.org/10.4086/toc.2013.v009a002, https://arxiv.org/abs/0905.2419
- says: There is a fixed set of square tiles with fixed rules for left-right and up-down neighbours such that the only input is the side N of a square tray, written in binary. One named tile must lie in all four corners. Deciding whether the tray can be filled is NEXP-complete (Theorem 2.2). If only one corner is prescribed, all sizes below a threshold, possibly infinite, work and none from there on, but the threshold cannot be computed from the tiles and rules (Theorem 4.1). In one dimension the question takes polynomial time (Theorem 4.6).
- read: theorems of the arXiv version
- gives: A bounded form of the domino problem in which the tile set never changes.
- limits: Hardness is measured in the number of digits of N. The hard set is not given as a small kit, and tiles may not be turned. Reflection symmetry of the rules makes the unweighted question easy (Theorem 4.10).
- use: Print one tile set with a frame of adjustable size. The frame size and the four corner tiles are then the whole challenge sheet. A solver has to grade each size, since the theorem promises no hard small ones.
- for: limit
- where: research/background/complexity.md

### flaps_and_flips
- cite: Eppstein, Computational complexities of folding, Journal of Information Processing 33, 2025, https://arxiv.org/abs/2410.07666
- says: Equal square flaps are each hinged along a full edge to a flat tabletop. A move turns one flap over when the result is a valid flat folding. It is PSPACE-complete to decide whether two states are connected, and also whether all states are connected, even with bounded treewidth (Theorem 4). Counting the states is #P-complete (Theorem 5). One fixed infinite crease pattern exists for which it is undecidable whether fold choices at finitely many boundary creases extend to a flat folding (Theorem 6).
- read: theorems and the flap construction
- gives: A reversible PSPACE-complete puzzle from one kind of part, a hinged square. Wires are chains of overlapping flaps and the two vertex types are small groups of them. One edge reversal of planar constraint logic takes several flips (Lemma 11).
- limits: Paper with no thickness. Only the state after a flip must be a valid flat folding, so a partly covered flap may turn where a rigid thick flap would be stuck.
- use: A board of hinged tiles where the player must turn one marked tile over. First check which flips survive with thick rigid tiles. If only an uncovered tile may turn, the proof no longer applies and must be redone.
- for: M limit
- where: research/background/folding.md

### rigid_folding_logic
- cite: Akitaya, Demaine, Horiyama, Hull, Ku, Tachi, Rigid foldability is NP-hard, Journal of Computational Geometry 11(1), 2020, https://erikdemaine.org/papers/RigidOrigamiHard_JoCG/paper.pdf
- says: Panels are rigid and turn only at creases, starting from the flat sheet. If creases may stay unused, deciding whether the sheet can move at all is strongly NP-hard, from exactly one true in three (Theorem 4.1). If every crease must move and every vertex has four creases and folds flat, the finite precision version is weakly NP-complete, from Partition (Theorem 3.1). Each such vertex folds rigidly with one freedom (Theorem 2.5) and has four mountain and valley choices in two modes (Lemma 2.8).
- read: theorems and gadget lemmas, numbered as in the journal (arXiv 1812.01160 numbers them differently)
- gives: Logic in plates and hinges alone. A wire is four parallel creases, folded or not. There are splitters, a crossover whose two signals are independent (Lemma 4.6) and a clause that folds only when exactly one of three inputs folds (Lemma 4.7).
- limits: Lower bounds only for the general case. The hardness is about a small first motion, where panels cannot collide. It gives no long play and no PSPACE result. Zero thickness.
- use: A panel puzzle whose question is whether the sheet can start to move, with the creases that fold as the answer. The gadgets are a first stock for compiling a one-shot condition into hinged plates.
- for: M limit
- where: research/background/folding.md

### marble_toggle_boards
- cite: Johnson, Turing Tumble is P(SPACE)-complete, CIAC 2019, https://doi.org/10.1007/978-3-030-17402-6_23
- says: On a finite Turing Tumble board, predicting whether any marble reaches a given interceptor is P-complete, and PSPACE-complete with exponentially many marbles. Gears let toggles turn each other, which a board of independent toggles lacks. For endlessly long boards see marble_machines.
- read: secondary, as stated by Pitt (the paper in marble_machines) and others
- gives: A small list of cheap moulded parts, known to play, whose outcome is as hard to predict as any computation with polynomial memory.
- limits: The player sets the board and then only watches. Friction and jams are not treated. The paper itself was not seen.
- use: Borrow the part list for a marble checker. The player sets a few toggles and one marble run tells whether the setting is right. Keep the gear coupling, since independent toggles are weaker with exponentially many marbles unless P = PSPACE (see toggles_without_copying).
- for: M limit example
- where: research/background/complexity.md

### toggles_without_copying
- cite: Aaronson, The power of the Digi-Comp II, 2014 (essay with proofs), https://scottaaronson.blog/?p=1902
- says: Balls fall one by one through a board without loops. Each toggle sends the ball one way and then flips, and toggles do not touch each other. With polynomially many balls, prediction is complete for comparator circuits, a class between NL and P. With exponentially many balls it stays in P. Taking away one ball changes one output pile by one ball and leaves the others alone.
- read: full
- gives: A clean reason why independent flip-flops are weak. Nothing can copy a signal. With a copying part the board would be circuit universal.
- limits: Whether comparator circuits are weaker than P is open, so the gap is not proved. Loops and linked toggles are excluded.
- use: A test for a proposed part list. If each event moves one body and bodies do not act on each other, look for the copying part first. The essay suggests balls on ledges that a passing ball knocks loose, which must be reset by hand.
- for: M limit
- where: research/background/complexity.md

### push_switch_tracks
- cite: Aaronson, The computational expressiveness of a model train set, 2021 (essay with proof, credits Chalcraft and Greene 1994 for the main result), https://scottaaronson.blog/?p=5402
- says: Track has Y junctions with a loose flap. A train from either arm pushes the flap its way, and a train from the stem follows the flap and leaves it. On finite track with one train, after linear time the train is in a loop in which at most two flaps still change. Bridges are allowed.
- read: full for the essay, the 1994 article not seen
- gives: An exact limit for passive memory. A flap that only remembers the last pass from behind cannot run a machine.
- limits: One train and junctions of three tracks. Other switches are not covered. A switch that the train can set both ways from separate one-way tracks is PSPACE-hard (see input_output_gadgets).
- use: Do not build a marble or train machine from push-through flaps alone. Add separate tracks that set a switch. A plain toggle that flips at each pass is not known to be enough. Any flap-only layout settles soon, a fair prediction puzzle.
- for: M limit
- where: research/background/complexity.md

### billiard_machine
- cite: Miranda, Ramos, Two-dimensional billiards are Turing complete, 2025 (preprint, to appear in Proceedings of the National Academy of Sciences), https://arxiv.org/abs/2512.19156
- says: For every reversible Turing machine there is an explicit bounded flat table with fixed walls, smooth except at finitely many points, on which one ball follows the machine (Theorem 2). On one fixed table it is undecidable whether the path from a computable start is periodic (Corollary 2), and whether the path from a given start reaches a given open set (Corollary 3).
- read: theorems
- gives: One moving body and no moving walls are enough when the start is known with unlimited precision.
- limits: The whole tape sits in the digits of the launch point, so no real table does this. Point ball, perfect bounces.
- use: A warning for counts of bodies. A claim that few moving parts cannot hold a large machine must fix the precision or the size of coordinates.
- for: T limit
- where: research/background/physics.md

### wrong_folding_branches
- cite: Stern, Pinson, Murugan, The complexity of folding self-folding origami, Physical Review X 7, 041070, 2017, https://arxiv.org/abs/1703.04161
- says: Sheets of four-sided plates designed with one folding motion were studied by computer. At the flat state many other low energy branches meet the right one. Their number grows exponentially with the boundary length of the sheet in the cases tried. Reaching the right branch needs torques of the right sign on many creases. On one random pattern, 18 of 60 creases gave success half of the time.
- read: main results and figures
- gives: A measured reason why a flat sheet of hinged plates is hard to start by hand.
- limits: Numbers and an energy argument, not a theorem. Creases have some give.
- use: Hand the player a plate kit already partly folded, or add stops that block the wrong branches. Or make finding the right branch the puzzle, and keep the sheet small.
- for: T limit
- where: research/background/folding.md

### snake_cube_hardness
- cite: Abel, Demaine, Demaine, Eisenstat, Lynch, Schardl, Finding a Hamiltonian Path in a Cube with Specified Turns is Hard, Journal of Information Processing 21 (2013), https://erikdemaine.org/papers/HamPath_JIP/paper.pdf and MIT Hardness Group and others, Complexity of 2D Snake Cube Puzzles, 2024, https://arxiv.org/abs/2407.10323
- says: A chain of unit cubes lists which cubes turn and which go straight. Deciding whether it can fill an N by N by N cube is NP-complete (Corollary 17 of the first). A chain of 64r cubes that turns at every cube fills every connected shape of r blocks of size 4 by 4 by 4 joined by faces, from any start (Theorem 12). Filling a 2 by H by W box is NP-complete (Theorem 6.1 of the second). Height one is NP-hard if some cubes may do either (Theorem 5.1).
- read: theorems
- gives: One chain that fills every thick shape, and hardness of the classic goal. The first paper cites a count of 11,487 possible 3 by 3 by 3 chains, of which 3,658 have one solution.
- limits: Only the filled shape is treated. Whether the chain can always be folded there without crossing itself is left open. So is the height one box with every turn fixed and no empty cells.
- use: Print one chain that turns at every cube and give many goal shapes built from 4 by 4 by 4 blocks. Each has a folded state by proof. Check the folding motion separately.
- for: M limit bound example
- where: research/background/folding.md

### minesweeper_inference
- cite: MIT Hardness Group (Hendrickson, Tockman), Complexity of Planar Graph Orientation Consistency, Promise-Inference, and Uniqueness, with Applications to Minesweeper Variants, FUN 2024, https://arxiv.org/abs/2404.14519
- says: Minesweeper holds three questions. Whether a partly opened board can occur is NP-complete, as was known. Whether some closed cell is provably safe is coNP-complete, and the authors repair a gap in earlier proofs. Whether a given full board can be won without guessing is coNP-complete, which is new. The tool is a flat network of edge directions with four parts: a fanout, fixed ends, free ends, and a vertex with exactly one of three edges pointing in. Its three matching questions are NP-hard, coNP-hard and coNP-hard (Corollary 30).
- read: theorems
- gives: Four flat parts, with no crossing, that prove a deduction puzzle hard in all three senses (Corollaries 37 and 38 state what the tiles must satisfy).
- limits: Worst case only. Small boards can still be checked by search.
- use: When generating a deduction puzzle, test at every step that some safe move is forced. A check that the final solution is unique does not show this.
- for: B limit
- where: research/background/complexity.md

### free_one_disk
- cite: Goldwasser, Motwani, Intractability of Assembly Sequencing: Unit Disks in the Plane, Workshop on Algorithms and Data Structures, 1997, https://cs.slu.edu/~goldwasser/publications/WADS1997_Abstract.html
- says: Equal disks lie in the plane. One step slides one disk straight to infinity without a collision. The goal is to free one marked disk in the fewest steps. For every γ above 0 it is quasi-NP-hard to come within a factor of 2^(log^(1-γ) n) of the fewest steps (Theorem 2). This holds with only two directions, on a grid of polynomial size, and for equal squares with parallel sides. With one direction the problem is easy.
- read: proof in part
- gives: A plain blocking puzzle whose shortest solution can encode nested choices of and and or.
- limits: Some solution is always easy to find, since convex parts in the plane leave one at a time in any direction. Only the count is hard. Removed disks never return.
- use: Coins in a tray with two exits. A disk with one free exit waits for all its blockers, and a disk with two exits needs only one side cleared. Grade such trays by the exact least count.
- for: cost limit
- where: research/background/complexity.md research/puzzles/assembly_budget.md

### mate_in_n_decidable
- cite: Brumleve, Hamkins, Schlicht, The mate-in-n problem of infinite chess is decidable, How the World Computes (CiE 2012), LNCS 7318, 78-88, https://arxiv.org/abs/1201.5597
- says: Finitely many chess pieces stand on a square grid with no edge, without promotion, castling or en passant. There is one procedure that takes a position and a number n and decides whether a player can force mate in at most n moves, even though a rook or bishop has infinitely many choices (Main Theorem 1). It also gives a computable best strategy. The same holds in every fixed dimension k (Corollary 1).
- read: theorems
- gives: A fixed number of moves by long sliders on an endless grid can be checked exactly. For a fixed set of pieces, the positions and moves can be written in arithmetic with addition only.
- limits: The number of moves must be given. Whether a win with no stated length can be decided is left open. No useful running time. Finite boards differ: two rooks can mate a lone king on any large board but not on the endless one.
- use: Check a slider puzzle with few pieces and a stated number of moves on the endless grid. Check the printed board separately, since its edge can create wins.
- for: limit
- where: research/background/complexity.md

### each_piece_moves_once
- cite: Geft, Halperin, Nakar, Tractability Frontiers in Multi-Robot Coordination and Geometric Reconfiguration, WAFR 2024, https://arxiv.org/abs/2104.07011 and van der Horst, Löffler, Ophelders, Peters, Reconfiguration of Squares Using a Constant Number of Moves Each, 2026 (preprint), https://arxiv.org/abs/2603.05203
- says: Labelled equal squares on a grid go to their own targets one at a time, each in a single trip. Deciding whether an order exists is NP-hard even in an empty tray three rows high (first paper, Theorem 1). An order always exists when starts and targets are disjoint, the other cells are connected, and starts and targets each split into full binary trees whose leaves touch other cells (Theorem 3). For interchangeable unit squares in a grid room, such a plan is found in polynomial time if there is one (second paper, Theorem 2).
- read: theorems
- gives: A puzzle that is purely about order, with no back and forth, is already hard in general with the plainest parts.
- limits: Hardness concerns trays of growing length. It does not make a given small tray hard.
- use: Make a tray three rows high where each numbered tile may be slid once. The order is the whole solution and is easy to check. Avoid layouts that meet Theorem 3, since they always have an order.
- for: example bound
- where: research/background/complexity.md

### polyomino_from_counts
- cite: Woeginger, The reconstruction of polyominoes from their orthogonal projections, Information Processing Letters 77 (2001) 225-229, https://www.ii.uni.wroc.pl/~lorys/IPL/article77-5-1.pdf, and Dürr, Guíñez, Matamala, Reconstructing 3-colored grids from horizontal and vertical projections is NP-hard: a solution to the 2-atom problem in discrete tomography, SIAM J. Discrete Math. 26 (2012) 330-352, https://arxiv.org/abs/0904.3169
- says: Row and column counts of filled cells are given. Deciding whether a pattern exists is NP-complete if it must be connected. It is also NP-complete if every row and every column must be one unbroken run but the pattern may be disconnected. With both demands it is polynomial, and with neither too (Woeginger, partly citing others). With counts for each of three colors, blank included, it is NP-hard, and with two colors polynomial (Dürr and others).
- read: theorems and abstract
- gives: The line between easy and hard count puzzles. One more color or a connectedness rule is enough.
- limits: Worst case in the board size. Uniqueness is not treated in these statements.
- use: A single polyomino tile to be found from edge counts. Ask for unbroken rows and columns to keep checking easy, drop that rule for hard boards.
- for: limit
- where: research/background/complexity.md

### mirror_maze_computation
- cite: Reif, Tygar, Yoshida, Computability and complexity of ray tracing, Discrete Comput. Geom. 11 (1994) 265-288, https://doi.org/10.1007/BF02574009, and Eppstein, Reflections in an octagonal mirror maze, CCCG 2022, https://arxiv.org/abs/2206.11413
- says: Does a light ray in space reach a given point? This is undecidable for mirrors or lenses with rational quadratic surfaces (Theorem 5.1) and for flat rational refracting and reflecting bodies (Theorem 5.2). With rational flat mirrors, all parallel or perpendicular, it is in PSPACE (Theorem 5.6). In the plane, with integer mirror ends, start and direction, and mirrors along the axes or at 45 degrees, the ray's fate is found in polynomial time, even after exponentially many bounces (Eppstein, Theorem 7).
- read: theorems
- gives: Flat rational mirrors at free angles already make the question PSPACE-hard (Theorem 5.5). On flat boards with 45 degree mirrors it stays easy.
- limits: The undecidable cases need perfect precision. Neither paper treats the player's task of placing mirrors.
- use: Keep mirrors at 45 degree steps on a flat grid, so a checker can always decide where the beam ends. Long bouncing paths remain possible.
- for: limit T
- where: research/universal/ray_hardware.md

### rule_word_mazes
- cite: Martens, Niewerth, Popp, A Trichotomy for Regular Trail Queries, Logical Methods in Computer Science 19(4), 2023, https://arxiv.org/abs/1903.00226 and Bagan, Bonifati, Groz, A trichotomy for regular simple path queries on graphs, PODS 2013, later in J. Comput. Syst. Sci. 108, 2020, https://arxiv.org/abs/1212.6857
- says: Passages are one-way and carry letters. A fixed finite automaton says which words are allowed. Is there a walk from start to goal that spells an allowed word and uses no passage twice? The question is in AC0, NL-complete or NP-complete, and a condition on the language decides which (Martens and others, Theorem 4.1). Exactly one b among any number of a is NP-complete. Repeating ab is easy. If no stop may be visited twice, there is a similar split, but repeating ab becomes hard (Bagan and others).
- read: theorems of the first, introduction of the second
- gives: If passages may be reused, every such rule is easy, because maze and automaton multiply to one plain maze. Without a rule, passages used once are easy too. The hardness needs both.
- limits: The rule is fixed and the board grows. Planar boards are not treated for passages used once. For stops used once, Bagan and others quote NP-completeness on grids for some fixed rule (Barrett and others). Nothing is said about the length of solutions.
- use: A maze of one-way bridges that break after use, where exactly one red bridge must be crossed. The rule fits on one line and the search is hard in general. Alternating colours with breaking bridges stays easy.
- for: word limit
- where: research/background/complexity.md

### forbidden_turns
- cite: Bellitto, Li, Okrasa, Pilipczuk, Sorge, The Complexity of Connectivity Problems in Forbidden-Transition Graphs and Edge-Colored Graphs, 2020, later with a changed title in Algorithmica 85, https://arxiv.org/abs/2009.12892 and Kanté, Moataz, Momège, Nisse, Finding Paths in Grids with Forbidden Transitions, WG 2015, https://doi.org/10.1007/978-3-662-53174-7_12
- says: At each stop some pairs of passages may not be used one after the other. Finding a path that visits no stop twice and makes no forbidden turn is NP-complete (Szeider 2003, quoted by both), even on square grids. It is polynomial for each bound on the treewidth (both Kanté and others), but W[1]-hard with treewidth as the parameter (Bellitto and others). If each passage has a colour and only equal colours in a row are forbidden, the path can be found in polynomial time (quoted by Bellitto and others).
- read: statements of the first, abstract of the second
- gives: Walks that may return to a stop are easy, since a state is a stop with the last passage. Turn rules become hard only when stops are used up.
- limits: The proof for grids was not read, so its board sizes and kinds of turns are not recorded here.
- use: Small posts at the crossings of a flat grid maze forbid single turns. Add pegs that fall when a crossing is used, and a plain grid carries hard instances. Without such pegs the maze stays easy to solve by computer.
- for: M limit
- where: research/background/complexity.md

### timed_door_chase
- cite: Morawietz, Wolf, A Timecop's Chase Around the Table, MFCS 2021, https://arxiv.org/abs/2104.08616
- says: Each passage opens and closes by its own repeating pattern, known to both sides. One chaser hunts one runner. Deciding whether the chaser can win is NP-hard even on a one-way or two-way ring (Theorem 1), and in PSPACE on every board (Theorem 3). On a two-way ring the runner wins from 2cL stops on, where L is the least common multiple of the pattern lengths and c is 1 or 2 (earlier work, quoted). For both values of c the chaser wins on some rings with 2cL - 1 stops (Theorem 2).
- read: theorems
- gives: The simplest possible board becomes hard through clocks alone. The period of all doors together can be exponential in the size of the description.
- limits: The factor c is 1 if L is at least twice the longest pattern, and 2 otherwise. Membership in NP and PSPACE-hardness are not shown for these boards.
- use: A ring track with toothed discs as doors. All discs advance one tooth per turn, and discs with different tooth counts give a long common period from few parts.
- for: cost limit example
- where: research/background/complexity.md

### river_boat_size
- cite: Csorba, Hurkens, Woeginger, The Alcuin Number of a Graph and Its Connections to the Vertex Cover Number, SIAM J. Discrete Math. 24(3), 2010, https://doi.org/10.1137/080736661 and Balachandran, Dargad, Larsson, Misra, Shankar, Ferry Cover with Connectivity Constraints, FUN 2026, https://doi.org/10.4230/LIPIcs.FUN.2026.6
- says: Some pairs of items may not be left together without the ferryman. The smallest boat that works holds the vertex cover number of the graph of bad pairs, or one more. A boat of size b works exactly when five sets of items with simple conditions exist (2010, Theorem 3.1). If instead both banks must stay connected in a given connected graph, a boat for one works exactly when the block-cut tree is a path (2026, Theorem 27), checked in linear time.
- read: theorems of the 2026 paper, which quotes the 2010 theorem
- gives: Solvability from a small certificate, with no search over states, for a whole family of pair bans with a shared carrier.
- limits: The smallest boat is NP-hard to find, so finding the certificate can be slow. Fewest trips are not given.
- use: A carrier with b seats moves pieces between two trays. The lid of a tray closes only if no banned pair is inside, and both lids must be shut while the carrier travels. Pick the bans, then the theorem gives the fewest seats.
- for: M limit example
- where: research/background/planning.md

### peg_row_language
- cite: Moore, Eppstein, One-Dimensional Peg Solitaire, and Duotaire, in More Games of No Chance, MSRI Publ. 42, 2002, https://arxiv.org/abs/math/0008172
- says: In a single row with an empty hole at each end, the peg solitaire positions that can be brought down to one peg form an explicit regular language, so a machine with finitely many states reading the row from left to right decides them (Theorem 1). For any such row a plan that leaves the fewest pegs is found in linear time (Theorem 2). In two or more dimensions the game is NP-complete, a result the paper quotes from Uehara and Iwata.
- read: theorems
- gives: An exact list of solvable starts for every length of a one-row jumping puzzle.
- limits: The paper leaves the fewest pegs open for strips of fixed width above two.
- use: Make challenge cards for a one-row jumping board straight from the regular expression. Every card can then be brought down to one peg, without a search.
- for: limit example
- where: research/background/complexity.md

### solitaire_clobber
- cite: E. Demaine, M. Demaine, Fleischer, Solitaire Clobber, Theoret. Comput. Sci. 313, 2004, 325-338, https://arxiv.org/abs/cs/0204017
- says: Black and white stones fill a board. A move puts a stone on a neighboring stone of the other color and removes that one. Colors take turns. On a row of n stones with alternating colors the fewest left is n/4 rounded up, plus one if n leaves remainder 3 on division by 4 (Theorems 1 and 2). On a checkerboard filling with both sides at least 2, the fewest is two if 3 divides the number of squares and one otherwise (Theorem 5). Reaching one stone is NP-complete in general (Theorem 6).
- read: theorems
- gives: Exact best results for every rectangle, with a mod 3 invariant as the reason (Theorem 3).
- limits: Captured stones leave the board, so this is a game with removal and not a reversible mechanism.
- use: A tray of two-color stones where each captured stone is lifted out. Use sizes not divisible by 3 and ask for a single stone. A size divisible by 3 gives a proved impossible twin.
- for: limit example
- where: research/background/complexity.md

### rolling_labelled_die
- cite: Buchin, Buchin, Demaine, Demaine, El-Khechen, Fekete, Knauer, Schulz, Taslakian, On Rolling Cube Puzzles, CCCG 2007, https://erikdemaine.org/papers/DiceRolling_CCCG2007/paper.pdf
- says: A die tips over its edges on a square board. On a labelled cell the top face must match the label. Blocked cells are closed and free cells accept any face. If labelled cells may be visited again, the puzzle is solved in polynomial time (Proposition 1). If every labelled cell must be visited exactly once, deciding is NP-complete, with free and blocked cells (Theorem 2) and with free cells alone (Theorem 3).
- read: theorems
- gives: With free cells, the exact visit count makes the puzzle hard, not the rolling. A die can never return to a cell turned by a quarter.
- limits: The case without free cells was left open. The visit rule needs a record that the die does not keep.
- use: For a physical version let each visited cell change, by a peg or flap the die pushes down. Without such a record a search of die states solves it quickly.
- for: limit example
- where: research/puzzles/rolling_mission.md

### slow_settling
- cite: Haken, Luby, Steepest descent can take exponential time for symmetric connection networks, Complex Systems 2, 191 to 196 (1988), https://content.wolfram.com/sites/13/2018/02/02-2-3.pdf
- says: Two-state parts act on each other in pairs, equally both ways. The unhappy part under the strongest influence always flips next. Every run settles, but a chain of k modules with a given start takes more than 2^k flips. Its strengths grow exponentially with k. With whole strengths of polynomial size this rule settles in polynomial time. If each unhappy part is equally likely to flip next, the same family settles in expected polynomial time.
- read: proof
- gives: One touch can start an exponentially long cascade, but only with very unequal strengths and the right order of flips.
- limits: No real magnets or springs are built. Finding some resting state is polynomial for links without crossings (Theorem 3.1) and PLS-complete with at most three links per part (4.2), by [Parberry and Tseng](https://proceedings.neurips.cc/paper_files/paper/1996/file/68a83eeb494a308fe5295da69428a507-Paper.pdf).
- use: Keep the pair strengths of a magnet or flipper toy within a narrow range to rule out very long cascades. Chain unequal modules to show a self-running counter.
- for: cost bound limit
- where: research/background/physics.md

### constraint_logic_lean
- cite: Peng, Constraint logic and self-closing doors in CSLib Frontier, Lean 4 library, 2026, https://github.com/cslib-community/cslib-frontier
- says: Lean checks that constraint logic on finite graphs of AND and OR vertices is PSPACE-complete in three forms: reach a given full configuration from another, reverse a given edge from a given configuration, and get from some configuration with one edge set to one with another edge set. The same three hold for planar graphs, both as graphs and as drawings coded as words. Also PSPACE-complete: one player reaching a place in a network of directed symmetric self-closing doors, with given starting states and free final states. That network need not be planar.
- read: theorem statements and file headers for the graph, plane and door versions, not the proofs
- gives: The hard starting problems that our gadget proofs quote are now checked. Main names: `AndOrNCL_pspaceComplete`, `PlaneWordAndOrNCL_pspaceComplete` and, for doors, `Reachability_pspaceComplete`.
- limits: Needs Mathlib, while our files use core Lean only. No planar door network and no solid parts. Planar crossings for one player still need their own proof.
- use: To prove a printed puzzle family hard in Lean, build its AND and OR parts, prove what each part does, and reduce from the plane version. Only the gadget step remains ours.
- for: M limit
- where: research/background/complexity.md research/universal/universal_puzzle_prior.md

### push_puzzles_lean
- cite: Peng, Push and PushPush Puzzles Are PSPACE-Complete, Theorems 1 and 2, Hexagon preprint, November 2026, https://hexagonmath.org/2611.01244v1, with Lean 4 proofs at https://github.com/Galuisss/push-puzzles-lean
- says: A walker on a grid pushes a line of at most k boxes, one cell at a time (Push) or until they stop (PushPush). A star means no limit on k. Filling a given set of target cells, as many as there are boxes, is PSPACE-complete for every fixed k from 1 on and for star, in both versions, with or without fixed walls. Only reaching a cell is PSPACE-complete for Push-star and PushPush-star without walls, and for PushPush-star with walls.
- read: abstract, introduction, theorem list and the README of the Lean code
- gives: Hardness with no fixed walls even when the walker may push any number of boxes. The repository states that its Lean proofs use only the three standard axioms.
- limits: A preprint without peer review. Its page says most of the text was written by AI. Boxes are never pulled. It counts no moves and gives no distances.
- use: A tray of loose square blocks and one pusher needs no fixed walls to be hard. For short puzzles, use the gadgets as rooms and measure difficulty by search.
- for: M limit example
- where: research/background/complexity.md

### undecidability_library
- cite: Forster, Larchey-Wendling, Dudenhefner, Heiter, Kirst, Kunze, Smolka, Spies, Wehr, Wuttke, A Coq Library of Undecidable Problems, CoqPL 2020, https://github.com/uds-psl/coq-library-undecidability
- says: A Rocq library with checked reductions from Turing machine halting to many problems. Among them are Post correspondence, halting of counter machines with two counters, string rewriting in one and both directions, stack machines and integer equations. Undecidable means here that a decider would let one list the machines that never halt. It also checks that some neighbours are decidable. One is halting of two-counter machines in which no setting is reached from two different ones.
- read: README and problem list of the Rocq 9.2 branch, workshop page
- gives: Checked starting problems for unbounded puzzles, and a checked warning that two counters do not suffice when each setting has at most one predecessor.
- limits: No tiling problem and no word problem for groups in its list. Rocq proofs do not load in Lean.
- use: Before claiming that an endless puzzle is undecidable, match it to one listed problem. If each setting can arise in only one way, do not start from two counters.
- for: limit word
- where: research/background/universal_limits.md research/background/verification.md

### domino_problem_lean
- cite: Demaine, Langerman and others, lean-wang, two Lean 4 proofs that the domino problem is undecidable, 2026, https://github.com/edemaine/lean-wang
- says: No algorithm decides whether a finite set of square tiles with coloured edges, never turned, covers the whole plane with equal colours touching. Lean checks this in two independent ways, one built on a self-similar frame of 104 tiles and one by affine maps of numbers. The sets that do cover the plane are also co-r.e. complete. A short file states the result for readers.
- read: README, and the statement file of the version in CSLib Frontier
- gives: A checked starting point for undecidability of layouts that must fill an unbounded board. Main name: `LeanWang.domino_problem_undecidable`.
- limits: Says nothing about a finite tray, where the question is decidable. The version in CSLib Frontier asserts neither an aperiodic set nor co-r.e. completeness.
- use: For a modular kit that can be extended forever, turn each square tile into a plate with matching edges, keyed so that it cannot be turned. If plates can copy every tile set, no general test tells whether a set can fill an endless board.
- for: limit
- where: research/background/universal_limits.md research/background/packing.md

### unload_in_order
- cite: Fekete, von Höveling, Mitchell, Rieck, Scheffer, Schmidt, Zuber, Don't Rock the Boat: Algorithms for Balanced Dynamic Loading and Unloading, LATIN 2018, https://arxiv.org/abs/1712.06498
- says: Equal unit-length items at given places on a line are removed one at a time. The order must keep the centre of gravity inside a span of given length. Deciding this is NP-complete (Theorem 4 and Corollary 5). A fast method gets within 2.7 times the best span (Corollary 14). If the places are free and at most m items may be stacked on one spot, loading can keep the centre within a span of 1/(1 + m), and this is best for more than m items (Theorems 16 and 17).
- read: theorems
- gives: Ordering is hard even with equal weights on one line. Reversing the order gives the same fact for loading at given places.
- limits: The plank's own weight is not part of the model. Only the span is scored. Hardness is for long lists and says nothing about a small board.
- use: A plank on a flat-topped post that must never tip while its equal pegs are pulled one by one. Count the safe orders by search to choose the peg places.
- for: limit bound example
- where: research/background/complexity.md research/background/planning.md

### weights_on_a_rim
- cite: Barba, Cheong, Dobbins, Fleischer, Kawamura, Korman, Okamoto, Pach, Tang, Tokuyama, Verdonschot, Weight balancing on boundaries, Journal of Computational Geometry 13, 2022, https://arxiv.org/abs/1511.04123
- says: Given weights must be placed on the edge of a flat plate so that they balance over a marked point of it. Theorem 1: if the heaviest weight is no more than all others together, a placement exists for every polygon or closed bounded shape that contains the point. For a disc with the point at its centre the condition is also necessary. If the heaviest weight exceeds the rest, deciding is NP-hard, already for one fixed six-sided plate that is not convex (Proposition 1).
- read: theorems
- gives: One inequality that guarantees a solution whatever the plate's shape, and a fast way to find a placement on a polygon. Failing it does not rule a solution out.
- limits: The plate itself must balance at the point. Weights are points, may share a spot and may sit anywhere on the edge. Slots or pegs at set places are not covered.
- use: Check the one inequality to promise a solution for any plate outline. For a harder version try one overweight piece on a waisted plate, and check by search.
- for: example limit
- where: research/background/physics.md research/background/complexity.md

### mobile_hardness
- cite: Popa, Popa, Strong NP-Completeness of Unrestricted Balanced Mobiles, preprint, 2026, https://arxiv.org/abs/2609.24654
- says: Hang given whole-number weights from a mobile in which every rod has two arms. Each rod is charged the difference between the weights on its two sides. Choosing both the shape of the mobile and the places of the weights so that the total charge is at most K is strongly NP-complete (Theorem 1). The paper cites Ardevol Martinez, Rizzi and Sikora for strong NP-hardness when the shape is given and only the weights are placed.
- read: theorems, secondary for the fixed shape
- gives: Hanging mobiles are hard to optimise even when the weights are not huge numbers, with the shape free or fixed.
- limits: A preprint. Arms are equal. The charge is a sum of differences. Asking for charge zero is easy: each weight must then be the total halved once per level above it.
- use: A mobile with set rods and loose weights, scored by the total charge. All rods level is easy to see but makes an easy puzzle, so a hard one needs a charge the player can read.
- for: limit example
- where: research/background/complexity.md

### mixed_block_stacks
- cite: Gmeiner, Schulz, Block Stacking, Airplane Refueling, and Robust Appointment Scheduling, preprint, 2026, https://arxiv.org/abs/2602.11366
- says: Blocks have their own widths and weights, one block per level. The order and shifts are free and the goal is the greatest reach past the table edge. With blocks used as counterweights, finding the best stack is NP-hard (Theorem 8). Without counterweights the task is the same as the Airplane Refueling Problem (Theorem 9). It can be solved as closely as wished in polynomial time (Corollary 10), and its exact difficulty is open.
- read: theorems
- gives: Unequal blocks turn the classic stack into an ordering puzzle. Once the order and the protruding block are chosen, the best shifts follow (Theorem 1).
- limits: A preprint. Side view, one block per level. The hardness comes from number partition, so it is shown only for weights with large numbers.
- use: Give a few blocks of different width and weight and a reach line to pass. The player finds the order and which blocks serve as counterweights.
- for: limit example
- where: research/background/complexity.md research/background/physics.md

### safe_unstacking
- cite: Gordon, Lezberg, Williams, Unstacking Slabs Safely in Megalit is NP-Hard, Canadian Conference on Computational Geometry, 2022, https://www.ryerson.ca/content/dam/canadian-conference-computational-geometry-2022/papers/CCCG2022_paper_61.pdf
- says: A pile of long slabs is seen from the side on a grid. A walker climbs on it and pulls out one slab at a time. No slab may fall two or more cells, and all must end on the floor. Deciding whether this can be done is NP-hard (Theorem 1). Every pile has at least one slab with a free path out that holds up no other slab (Lemma 2). If enough extra slabs surround the pile, it can always be flattened (Theorem 3).
- read: theorems
- gives: The difficulty is in reaching the slabs. Without that limit a simple order always works.
- limits: A slab counts as held if anything lies under any of its cells, which is not true balance. Membership in NP is left open.
- use: In a take-down puzzle, limit which pieces the hand can reach. In this model, free access from above and the side always leaves a safe next piece.
- for: limit
- where: research/background/complexity.md research/puzzles/assembly_budget.md

## Shapes made by mechanisms

### linkage_universality
- cite: Kapovich and Millson, Universality theorems for configuration spaces of planar linkages, https://arxiv.org/abs/math/9803150
- says: Every compact real algebraic set is, up to finitely many copies, the space of a planar linkage.
- gives: Universal topology for hinged linkages. Every component of one linkage's space can trace a whole compact connected semialgebraic set (`one_piece_tracing`). Ideal cables remove the extra copies (`cabled_linkage_spaces`). Loose rigid bodies, a single copy with bars alone, and exact commands still need their own proof. See also https://arxiv.org/abs/math/9807023 and https://doi.org/10.1007/PL00009462.
- for: A M
- where: research/universal/unified_prior.md

### scene_groups
- cite: Sellen, On the topological structure of configuration spaces, LNCS 737 (1993), https://doi.org/10.1007/3-540-57322-4_3, and Annals of Mathematics and Artificial Intelligence 19 (1997), https://doi.org/10.1023/A:1018963923924
- says: For every finitely presented group there is a plane scene of rigid objects that move independently whose configuration space has that fundamental group. Only the abstracts were read.
- gives: The closest earlier theorem to one_body. It concerns the group only and does not say how many objects move.
- for: M A
- where: research/universal/one_body_review.md; research/universal/planar_part.md

### stallings_embedding
- cite: Stallings, The embedding of homotopy types into manifolds (1965), with a short proof in Dranišnikov and Repovš, Embedding up to homotopy type in Euclidean space, Bull. Austral. Math. Soc. 47 (1993) 145-148, https://doi.org/10.1017/S0004972700012338
- says: Every finite complex of dimension n is homotopy equivalent to a polyhedron in Euclidean space of dimension 2n.
- read: abstract
- gives: With `four_space_body` a second proof that one body serves every finite complex of dimension two. For n = 3 the target has all six dimensions of pose space, which contacts cannot cut out freely (`screw_trap`). Nothing is said about rules between pairs of parts, which `planar_part` adds.
- for: M A
- where: research/universal/one_body_three.md; research/universal/planar_part.md

### action_dimension
- cite: Bestvina, Kapovich and Kleiner, Van Kampen's embedding obstruction for discrete groups, https://arxiv.org/abs/math/0010141
- says: A group of obstructor dimension m cannot act properly discontinuously on a contractible manifold of dimension below m. The product of n nonabelian free groups needs dimension 2n.
- read: abstract, Theorem 1 with its example
- gives: The lower bound mover_dimension.
- for: A limit
- where: research/universal/one_body_three.md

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

### three_page_books
- cite: Enomoto, Miyauchi, Embedding graphs into a three page book with O(M log N) crossings of edges over the spine, SIAM J. Discrete Math. 1999. Grid drawings: Biedl, Thiele, Wood, https://users.monash.edu/~davidwo/papers/BTW-Algo06.pdf
- says: Every graph fits in a book of three pages when edges may cross the spine, with about log N crossings for each edge. Every graph also has a grid drawing with parallel lines for vertices, one plane for each edge and three bends (Theorem 6 of the second paper).
- read: secondary for the books, theorem for the drawings
- gives: Possibly shorter boards than `three_mazes`, whose size grows with the product of positions and moves.
- for: M cost
- where: research/universal/universal_puzzle_prior.md

### partly_commuting_words
- cite: Wrathall, The word problem for free partially commutative groups, Journal of Symbolic Computation (1988), https://doi.org/10.1016/S0747-7171(88)80024-5, and Crisp, Godelle, Wiest, The conjugacy problem in right-angled Artin groups and their subgroups, https://arxiv.org/abs/0802.1771
- says: In a group where some generators commute, reduced words are unique up to exchanges (Lemma 1 of the second paper, from Servatius), stacks of beads give a normal form, and the word and conjugacy problems take linear time for a fixed group.
- gives: The procedure behind `unwind`. Legality of plays and a cost in terms of the machine are not treated. The conjugacy algorithm alone does not answer when two closed plays slide into each other, because the connecting word has to be a legal play.
- for: A M cost
- where: research/universal/unwind.md

### partly_commuting_series
- cite: Wade, The lower central series of a right-angled Artin group, https://arxiv.org/abs/1109.1722
- says: Sending a generator g to 1+X is injective from such a group into power series whose variables commute when the generators do (Corollary 4.8). The source is Droms, who derived that these groups are residually torsion-free nilpotent.
- gives: `pattern_counts` is the version with squares of variables set to zero. A two-sided order follows, and with it parts of `no_flips`.
- for: O
- where: research/universal/unwind.md

### artin_surfaces
- cite: Crisp and Wiest, Embeddings of graph braid and surface groups in right-angled Artin groups and braid groups, https://arxiv.org/abs/math/0303217
- says: Closed surface groups embed in right-angled Artin groups except those of the projective plane, the Klein bottle and the nonorientable surface of genus three. Theorem 1 states the link criterion for cube complexes.
- gives: Shapes that no machine with one coordinate per part can have. The Klein bottle does not occur in a rule without a corner, see root_walls.
- for: M limit
- where: research/universal/guide_limit.md; research/universal/curvature_rule.md

### coxeter_complexes
- cite: Davis, Exotic aspherical manifolds, https://people.math.osu.edu/davis.12/exotic.pdf, and Ilyasova, https://arxiv.org/abs/1909.01879
- says: For a simplicial complex L the union of the faces of a cube parallel to simplices of L has L as the link of every vertex. It is a manifold when L is a sphere, aspherical exactly when L is a flag complex, and its fundamental group is the commutator subgroup of the right-angled Coxeter group of L. Its homology is the sum of the homology of all induced parts of L. In every dimension from four on, filling homology spheres gives closed aspherical manifolds not covered by Euclidean space.
- gives: Everything in halfway_rule except the machine. It says nothing on how few coordinates a given manifold needs when tracks may be longer.
- for: M
- where: research/universal/manifold_bars.md

### three_manifold_words
- cite: Aschenbrenner, Friedl, Wilton, Decision problems for 3-manifolds and their fundamental groups, https://arxiv.org/abs/1405.6274
- says: Theorem 4.1, the word problem is uniformly solvable for fundamental groups of manifolds of dimension three. Theorem 4.2, these groups are residually finite, by geometrization and Hempel.
- gives: The decidable side of planar_border, for one plate with one part on an unbranched track or one part with three coordinates.
- for: M limit
- where: research/universal/planar_part.md

### curve_shadows
- cite: Dobbins, Kim, Montejano, Roldán-Pensado, Shadows of a closed curve, https://arxiv.org/abs/1706.02355. Three dimensions first: Bose and others, The shadows of a cycle cannot all be paths, https://arxiv.org/abs/1507.02355 (Theorem 5)
- says: Of the coordinate shadows of a simple closed curve in space, at most two are simple paths (Theorem 1).
- read: theorem
- gives: A limit for `knot_cube`. A cube that carries a loop has a branching face.
- use: A quick test. If all three faces of a cube are mazes without branches, it has no loop.
- for: M limit example
- where: research/universal/knot_cube.md

### tree_shadow_knots
- cite: Kawamura, Construction of a lattice knot whose three shadows are all trees, J. Knot Theory Ramifications 20 (2011) 775-785, https://doi.org/10.1142/S0218216511008978
- says: Every two-bridge torus knot and link has a position in which all three coordinate shadows are trees.
- read: abstract
- gives: Stronger than `knot_cube` for that family. All knots, and deformation alone, are ours as far as we found.
- use: Read the full text before publishing `knot_cube`.
- for: example bound
- where: research/universal/knot_cube.md

### arc_index
- cite: Lee, No, Oh, Arc index of spatial graphs, https://arxiv.org/abs/1711.08116
- says: A prime link with c crossings has arc index at most c+2 (Theorem 1, after Bae and Park). A similar bound holds for graphs in space (Theorem 2).
- read: theorems
- gives: Cube sizes in terms of crossings. With `hole_free` they come to about 2c+7, 4c+7 and 3c+5 positions.
- use: State the printed size of a knot cube from its crossing number.
- for: bound example
- where: research/universal/knot_cube.md

### simple_curve_linkages
- cite: Gallet, Koutschan, Li, Regensburger, Schicho, Villamizar, Planar linkages following a prescribed motion, https://arxiv.org/abs/1502.05623
- says: A bounded rational plane motion is factored into turns and becomes a linkage. When the denominator of the parametrization has degree d and no real root, 3d+2 links suffice (Proposition 7.10). For general curves they credit Abbott and Barton with a best possible bound of order d squared joints. An ellipse needs 8 links and 10 joints, where an unimproved Kempe construction has 158 links. Section 8 shows how to realize these linkages so that the bars do not collide.
- read: abstract and introduction
- gives: Small hinged machines that draw a chosen curve. Curves with no rational parametrization are left out.
- use: Generate a drawing linkage from a parametric curve, then thicken it with the collision test of Section 8.
- for: M bound
- where: research/background/folding.md

### linkage_in_a_room
- cite: Depian, Haase, Nöllenburg, Schulz, Realizing planar linkages in polygonal domains, https://arxiv.org/abs/2604.05786
- says: Placing a unit-link chain with fixed ends in a polygon with holes, without crossings, is NP-hard (Theorem 3). For general linkages the problem is hard even when the number of joints is the parameter (Theorem 2). Three bars in a convex room take O(n log n) time (Theorem 4).
- read: theorems
- gives: A plain chain in a tray with posts is already a hard placement puzzle.
- use: Try a tray with posts and one chain. The goal is a picture of both ends.
- for: M cost
- where: research/background/folding.md

### common_hinged_dissection
- cite: Abbott, Abel, Charlton, Demaine, Demaine, Kominers, Hinged dissections exist, https://arxiv.org/abs/0712.2094
- says: Any finite set of polygons of equal area has one hinged chain of pieces that folds into each of them without the pieces crossing (Theorem 1). Two polyhedra with equal volume and equal Dehn invariant also share one (Theorem 2).
- read: theorems
- gives: One connected object with several chosen outlines. The number of pieces can be very large.
- use: Search small hinged dissections by computer. The theorem says one exists, not that it is small.
- for: M limit
- where: research/background/folding.md

### guard_spaces
- cite: Stade, Tucker-Foltz, Topological universality of the art gallery problem, SoCG 2023, https://doi.org/10.4230/LIPIcs.SoCG.2023.58, https://arxiv.org/abs/2202.11076, and Bertschinger, El Maalouly, Miltzow, Schnider, Weber, Topological art in simple galleries, SOSA 2022, https://doi.org/10.1137/1.9781611977066.8, https://arxiv.org/abs/2108.04007
- says: Take every smallest set of guards that sees a whole polygon, with Hausdorff distance between sets. First paper, Theorem 1.1: every nonempty compact semialgebraic set is homeomorphic to this space for some polygon, built as one rectangular room with slits cut into its sides. Theorem 3.1: each closed surface of genus g, orientable or not, needs O(g) corners. Second paper, Theorem 1.1: every such set up to homotopy equivalence. Its Theorem 1.2 gives small galleries for spheres, the torus and the double torus up to homeomorphism.
- read: theorems
- gives: A solution space of any compact semialgebraic shape from one flat room, up to homeomorphism and not only homotopy.
- limits: Guards are points that see. They have no size and never collide. The paper says its construction gives no obvious bound on corners in general.
- use: A sight-line or light-and-slit puzzle can have winning positions that form a chosen shape. The slit that forces two guards to hold the same value is a pattern for copying a continuous setting across a flat board.
- for: A M O
- where: research/background/topology.md

### polytope_shapes
- cite: Richter-Gebert, Ziegler, Realization spaces of 4-polytopes are universal, Bulletin of the AMS 32, 1995, https://arxiv.org/abs/math/9510217, and Adiprasito, Padrol, The universality theorem for neighborly polytopes, Combinatorica 37, 2017, https://arxiv.org/abs/1402.7207
- says: Fix a convex solid's face pattern and take all shapes up to affine maps. In dimension 3 they form an open ball of dimension e minus 6 for e edges, and whole-number corners exist. In dimension 4 (Main Theorem) every primary semialgebraic set over the integers is stably equivalent to such a space. Some of these solids have no rational corners. Others need whole numbers of doubly exponential size. The second paper gets every open such set from neighborly polytopes of growing dimension (Theorem 2) and restates Mnëv's theorem on plane point orders.
- read: theorems
- gives: The dividing line between tame and universal shape spaces: face patterns in space are tame, point orders in the plane are universal.
- limits: Shapes of one solid, not motions of bodies. A later survey, https://arxiv.org/abs/2407.18006, reports that the notion of stable equivalence used for dimension 4 needed a repair. The repair was not read.
- use: The shapes of one convex part with a fixed face pattern never split into separate families, apart from mirror images. A flat layout given only by the turning direction of each three points can encode any system of equations and strict inequalities with whole-number coefficients.
- for: limit A
- where: research/spaces/face_prior.md

### convex_body_orders
- cite: Dobbins, Holmsen, Hubard, Realization spaces of arrangements of convex bodies, Discrete & Computational Geometry 58, 2017, https://arxiv.org/abs/1412.0371
- says: The type of a family of convex bodies in the plane is the pattern in which their support curves cross. Theorem 2.4: for a type that is not layered, every simple point order included, the space of arrangements by any convex bodies, up to admissible projective maps, is contractible. Theorem 2.5: if the bodies must be polygons with at most k corners, then for each k and each primary semialgebraic set some type has a space homotopy equivalent to it.
- read: theorems
- gives: One clean contrast. For these types free outlines leave no holes in the solution space. A fixed limit on corners brings every such homotopy type back.
- limits: Homotopy only. Bodies may overlap, so nothing here is a collision-free motion.
- use: If a puzzle fixes only how flat outlines cross, a cap on corners can split its solutions into separate islands. With free convex outlines these types have none. This says nothing about other design rules.
- for: limit A
- where: research/universal/compact_machine_prior.md

### stressed_frames
- cite: Panina, A universality theorem for stressable graphs in the plane, Ars Mathematica Contemporanea 18, 2020, https://doi.org/10.26493/1855-3974.641.e06, https://arxiv.org/abs/1902.07212
- says: Draw a graph in the plane with straight edges and record which sign patterns of balanced pushes and pulls it can carry. Theorem 1: every set given by strict polynomial inequalities with rational coefficients is stably equivalent to the space of drawings of some graph with one fixed record, up to affine maps. Theorem 2: every connected such set is stably equivalent to one stratum in the tensegrity stratification of some graph.
- read: theorems
- gives: The joint positions that share one pattern of string and strut roles can form a space as complicated as any system of strict inequalities.
- limits: Stable equivalence keeps homotopy type, not exact shape. Edges may cross and joints may coincide. It concerns balance of forces, not motion or collision.
- use: In a string and stick puzzle, check every position for which members may be strings by direct calculation. A puzzle may also use the change itself: move one joint and a string must become a strut.
- for: limit A
- where: research/background/motion.md

### unit_bar_distances
- cite: Maehara, Distances in a rigid unit-distance graph in the plane, Discrete Applied Mathematics 31, 1991, https://doi.org/10.1016/0166-218X(91)90070-D, and Solymosi, White, On rigidity of unit-bar frameworks, Graphs and Combinatorics 35, 2019, https://arxiv.org/abs/1808.04005
- says: Maehara, as later papers report: the distances between joints of rigid plane frames of equal bars are exactly the positive real algebraic numbers. Solymosi and White: frames of equal bars that are infinitesimally rigid and have two-colorable joints exist in every dimension from 2 up (Theorem 9). The knight's moves on a 5 by 5 board give one (Theorem 2). Computer trials gave plane frames with no cycle shorter than 12, checked by numerical rank. An earlier rigid frame without triangles used 22 joints and 41 bars.
- read: secondary for the first, theorems for the second
- gives: One bar length is enough to hold any algebraic spacing exactly.
- limits: Lines without thickness. Bars may cross, so a printed frame needs layers. Maehara's bar count was not seen. Slack at the joints is not treated.
- use: A kit with a single kind of bar whose goal is to hold two pins at a shown distance. A 5 by 5 peg board with bars one knight's move long is a ready stiff frame.
- for: M cost example
- where: research/background/motion.md

### polygon_turning_curves
- cite: Rochera, Curves That Allow the Motion of a Regular Polygon, Aequationes Mathematicae 99 (2025) 377-395, https://doi.org/10.1007/s00010-024-01054-4
- says: A regular n-gon of fixed size turns k full times, always forward, with all its corners on a closed curve, where k and n are coprime. Every such curve is a closed path of centers plus a steadily turning arm of fixed length, and the center goes round its path n times (Theorem 3). A smooth such curve whose perimeter the corners always cut equally is a circle (Theorem 4). The signed areas of a smooth curve and its center path differ by k times the area of the corner circle (Theorem 5).
- read: theorems
- gives: A full recipe for chambers in which a triangle or square keeps every corner on the wall. Circular center paths give the known rotary engine housings.
- limits: The curve may cross itself, so check each choice. Corners are points, and contact by gears or force is not treated.
- use: Pick a path for the center of a dial, such as a small loop that touches stops, and read off the wall. Then test by search whether the wall alone holds the dial, since the theorem gives contact and not guidance.
- for: M example
- where: research/travel/rotor_prior.md research/background/rotations.md

### body_for_a_path
- cite: Várkonyi, All Paths Admit Trajectoids, 2024, https://arxiv.org/abs/2403.05392 and Eckmann, Sobolev, Tlusty, Tumbling Downhill along a Given Curve, Notices of the American Mathematical Society 71 (2024), https://arxiv.org/abs/2406.16336
- says: Take a plane path that repeats by translation and is twice differentiable. For every large enough n there is a convex body that rolls along it without slipping or spinning and is back in its first orientation after n periods (Várkonyi, Theorem 3). The second paper also proves that some finite n always works, and for every j builds paths that need more than j periods (Theorems 1 and 2).
- read: theorems
- gives: A solid whose shape stores a chosen path.
- limits: The first is a preprint. The body is a shaved ball with its weight at the center, and the number of periods can be large. Inertia is ignored. The second paper shows a printed one and its small deviations.
- use: Print several shaved balls, each with a hidden path, and ask which one runs down a ramp into the cup. The ball replaces a groove in the ramp.
- for: M example
- where: research/background/physics.md research/background/rotations.md

### tile_loop_invariants
- cite: Paolini, Exploring the "Rubik's Magic" universe, 2014, revised 2016 (preprint), https://arxiv.org/abs/1401.3699
- says: Eight square tiles in a closed loop are joined by strings that let a hinge jump from one side of a tile to another. Each reachable shape has two numbers equal to zero: a signed length of the ribbon that follows the strings (Theorem 5.1), and the linking number of its two edges (Theorem 6.1). A shape is reachable exactly when its mirror image is (Theorem 2.1). With all tiles parallel to coordinate planes and none stacked, 460 configurations pass both tests, and the author built every one.
- read: theorems
- gives: Two quick tests that rule out target shapes of a hinged loop. For one natural class a full list of reachable shapes exists, found by listing and building.
- limits: The tests are necessary only. Of 25 flat shapes with all tiles face up that pass, five have not been built. Whether the tests are enough in general is open. The model gives the tiles no thickness, and real thickness can block a shape.
- use: For a loop of hinged or strung tiles, follow a ribbon through the joints. Compute its length defect and linking number for each goal picture. Reject goals with a nonzero value before any search.
- for: M limit example
- where: research/background/folding.md

### sheet_into_cube
- cite: Aichholzer, Lehner, Lindorfer, Folding polyominoes into cubes, 2024 (preprint), https://arxiv.org/abs/2402.14965; Aichholzer, Akitaya, Cheung, Demaine, Demaine, Fekete, Kleist, Kostitsyna, Löffler, Masárová, Mundilova, Schmidt, Folding polyominoes with holes into a cube, Computational Geometry 93 (2021), https://arxiv.org/abs/1910.09917
- says: A sheet of unit squares folds on grid lines onto a unit cube, and layers may stack. Any hole outside five basic small kinds makes it possible (2021, Theorem 1). A rectangle with no hole, or with one basic hole only, never works (2021, Corollary 2; 2024, Theorem 5.1). If all holes are unit squares, a rectangle works exactly when two holes lie in the same or adjacent rows with an odd number of columns between them, or likewise with rows and columns exchanged (2024, Theorem 6.2).
- read: theorems
- gives: Fair fold-to-a-cube puzzles with a proof of yes or no. Tree-shaped sheets with a box of at least 4 by 5 also work (2024, Theorem 7.6). A folded state can be reached without tearing exactly when the edges of the sheet form an unlink (2024, Theorem 3.4).
- limits: Paper has no thickness. Testing whether a given folded state can be reached is as hard as unlink recognition, up to polynomial time (2024, Theorem 3.5). Any sheet can be decided in principle, but no fast method is known. Which mixtures of basic holes work is open.
- use: Print a grid of hinged squares with a few missing. Place two unit holes in one row with an odd number of columns between them for a solvable sheet. Move one hole one column farther away for an impossible twin.
- for: limit example
- where: research/background/folding.md

### solids_without_nets
- cite: Barish, Durer-Counterexample-Lean4, formal proof and description, 2026, https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4; Demaine and others, Ununfoldable Convex Polyhedra: More Counterexamples to Dürer's Conjecture, 2026, https://github.com/edemaine/ununfoldable-convex; Kamata, Shiota, Uehara, The smallest ununfoldable polyhedra have five vertices and five faces, 2026 (preprint), https://arxiv.org/abs/2612.42907
- says: Dürer's question has the answer no. The first source gives a convex solid with 276 vertices and 548 triangles. After a strong enough flattening, every way of cutting along edges to one flat piece makes that piece overlap itself. The second gives smaller examples, down to 70 vertices, and printable meshes with 220. The third gives a pyramid with five vertices and five faces, not convex, whose edge unfoldings all overlap (Theorem 10). No solid without a net has fewer vertices or fewer faces (Theorem 9).
- read: theorems of the third source, and the descriptions of the two repositories
- gives: No proof that every convex solid has a net can exist. A generator of nets must test for overlap and be allowed to fail.
- limits: The formal proofs were not run here, and the full paper on the first solid was not yet public. Cuts through faces are outside the result. The third source reports a convex example with 60 vertices and 66 faces, which was not checked.
- use: When a kit turns a solid into a flat hinged sheet, check the sheet for overlap and allow a second piece or a cut through a face. Do not promise a one-piece net.
- for: limit example
- where: research/background/folding.md

### opening_a_net
- cite: Demaine, Demaine, Hart, Iacono, Langerman, O'Rourke, Continuous blooming of convex polyhedra, Graphs and Combinatorics 27 (2011), https://arxiv.org/abs/0906.2461
- says: The flat piece is cut from a convex solid, and its faces stay rigid and turn about shared edges. If the faces form a single chain, it opens from solid to flat with no crossing (Theorem 2). Any unfolding can be turned into such a chain by a number of extra cuts proportional to the number of faces (Corollary 3). The source unfolding, cut along the points with more than one shortest path to a chosen point, also opens with no crossing (Theorem 10).
- read: theorems
- gives: A hinged chain of plates that closes into a convex solid, and lies flat without overlap, can be assembled by hinge turns alone. In the stated order nothing blocks the way.
- limits: Plates have no thickness. Turning the hinges strictly one after another can make faces touch, and the full proof adjusts the motion to avoid this. Other branched unfoldings are not covered. For a solid that is not convex, some cannot open at all.
- use: For a print-flat shell, join the faces in one chain, which may need cuts through faces. Fold in the reverse order. Add a joint clearance for the places where faces touch.
- for: M
- where: research/background/folding.md

### no_common_unfolding
- cite: Demaine, Kamata, Almost all pairs of convex polyhedra have no common unfolding, 2026 (preprint), https://arxiv.org/abs/2612.05415
- says: A common unfolding is one simple polygon that folds to both solids. Cuts may cross faces. Theorem 2.5 gives two conditions on the vertex curvatures under which a pair has none. One forbids a split of the vertices into three nonempty groups, each with a curvature difference that is a multiple of pi. The other is algebraic. For fixed vertex numbers of at least three, both hold for all curvatures outside a set of measure zero (Corollary 2.6). One example is the two-sided equilateral triangle and regular pentagon of equal area.
- read: theorems
- gives: A sheet that makes two different solids is a rare accident. Equal area is far from enough.
- limits: Every pair with a Platonic solid fails the conditions, so the theorem says nothing there. The cube with the regular tetrahedron is still open.
- use: For a one-sheet, two-solids puzzle, start from solids with related angles, such as boxes on one grid. Do not search random pairs.
- for: limit
- where: research/background/folding.md

### two_step_refolding
- cite: Chung, Demaine, Diomidova, Kamata, Lynch, Uehara, Zhang, All polyhedral manifolds are connected by a 2-step refolding, 2024, revised 2025 (preprint), https://arxiv.org/abs/2412.02174
- says: One step cuts a closed surface to one flat piece and folds that piece to another surface. For any finite list of polyhedral surfaces with the same area, one middle surface is one step from each (Theorem 3.1). So two steps join any two (Corollary 3.2). Two solids made of n unit cubes joined in a tree are joined by at most order n squared steps, with cuts and folds on the grid and only such tree solids on the way (Theorem 5.1).
- read: theorems
- gives: With a middle stage, no numerical invariant other than area separates two surfaces. This complements `no_common_unfolding`.
- limits: The flat piece may overlap itself. The middle surface may be complicated. In Theorem 5.1 the middle solids may pass through themselves, unless the two given solids have no slits and do not cross themselves.
- use: If two goal solids share no net, plan a puzzle with a middle solid. For cube clusters use grid hinges and search for short grid routes by computer.
- for: example
- where: research/background/folding.md

### smallest_flexing_shell
- cite: Gallet, Grasegger, Legerský, Schicho, Pentagonal bipyramids lead to the smallest flexible embedded polyhedron, 2024 (preprint), https://arxiv.org/abs/2410.13811
- says: Theorem 4.6 gives explicit coordinates for a closed triangulated surface with eight vertices that bends at its edges while every face stays rigid and no faces cross. It is a pentagonal double pyramid with one face replaced by three. With earlier results by others, eight is the fewest possible. The well-known example of Steffen has nine.
- read: theorems
- gives: The simplest closed shell of rigid hinged plates that still moves. Its volume stays fixed by `no_bellows`.
- limits: Faces have no thickness. The size of the motion and the gaps between faces are not given as a design guide, so a printed version needs its own check.
- use: Use it as a curious object or a hidden joint: a closed shell that looks rigid and gives a little. First compute the range of motion with thick plates.
- for: example bound
- where: research/background/folding.md

### pseudomanifold_thickening
- cite: Jankiewicz and Schreve, Embedding complexes into pseudomanifolds, preprint, May 2026, https://arxiv.org/abs/2605.02887
- says: For d at least 2, every finite simplicial complex of dimension d is a deformation retract of an orientable pseudomanifold with boundary of dimension 2d-1 whose singularities are isolated points (Theorem 1.1). Every finite CW complex of dimension d is homotopy equivalent to such a space (Corollary 1.2). Each such simplicial complex is also a retract of a closed pseudomanifold of that kind (Theorem 1.3). The model is a manifold in space of dimension 2d-1 with cones added over disjoint pieces of its boundary.
- read: theorems and the idea of the proof
- gives: Complexes of dimension three get a model of dimension five, one less than Stallings needs, if isolated bad points are allowed. Complexes of dimension two get a model of dimension three.
- limits: A preprint. The model with its cones need not fit in flat space of dimension 2d-1, so it gives no body by itself. The case d = 1 fails.
- use: It splits the open dimension three step in two: a body for a manifold in five coordinates, which is not known either, and contacts that close chosen boundary pieces to one point each.
- for: A limit T
- where: research/universal/one_body_three.md

### three_manifolds_in_five
- cite: Wall, All 3-manifolds imbed in 5-space, Bull. Amer. Math. Soc. 71 (1965) 564-567, https://www.ams.org/bull/1965-71-03/S0002-9904-1965-11332-5/
- says: Every compact manifold of dimension three embeds smoothly in the sphere of dimension five. So a closed one other than the three-sphere has least embedding dimension four or five.
- read: secondary, as stated in the introduction of Budney and Burton and the preface of Hillman
- gives: The classical statement that `one_body_three.md` uses and says it did not recheck. Six pose coordinates have room for every closed manifold of dimension three.
- limits: The paper itself could not be opened. Room is not a body: the known construction stops at polyhedra in four-space.
- use: If the four-space construction is ever extended to compact polyhedra of dimension three in five coordinates, this theorem gives each closed manifold of dimension three a loose body of its own.
- for: A M
- where: research/universal/one_body_three.md

### three_manifolds_in_four
- cite: Budney and Burton, Embeddings of 3-manifolds in S^4 from the point of view of the 11-tetrahedron census, Experimental Math. (2020), https://arxiv.org/abs/0810.2346, and Hillman, Locally flat embeddings of 3-manifolds in S^4, Cambridge (2026), https://arxiv.org/abs/2408.10535
- says: If a closed orientable manifold of dimension three embeds in the four-sphere, the torsion of its first homology is a double A + A (Hantzsche), so its order is a square, and the linking form is hyperbolic (Kawauchi and Kojima). No closed nonorientable one embeds. Of 13766 prime closed manifolds with at most 11 tetrahedra, 13400 are orientable and 149 of these pass the linking form test. Of the 149, 41 embed, 4 embed in homotopy four-spheres, 67 do not and 37 were left open.
- read: theorems and tables
- gives: Examples of closed manifolds of dimension three that fit in four coordinates, where a one-body construction already works, and a quick test that rules out most others.
- limits: The test is about the closed manifold itself, not about other spaces of its homotopy type. Hillman treats locally flat embeddings, which need not be smooth or polyhedral.
- use: Pick a showpiece from the 41 and feed a polyhedral placement of it to the four-space construction. Lens spaces with finite loop group do not embed there, so they are natural tests for five coordinates.
- for: A M example limit
- where: research/universal/one_body_three.md

### convex_nerves
- cite: Tancer, Intersection patterns of convex sets via simplicial complexes, a survey (2011), https://arxiv.org/abs/1102.0417
- says: The nerve of a family of sets records which of them share a point. Every finite complex of dimension d is the nerve of convex sets in space of dimension 2d+1 (Theorem 3.1, Wegner and Perelman). Some need that many (Wegner for d = 1, Tancer in general). If convex sets in dimension n meet in the same pattern as the simplices of K do, taken as vertex sets, then K embeds with straight simplices in dimension n (Proposition 3.2).
- read: theorems, with the sketch of proof that the survey gives because its author could not check the two original sources
- gives: With the nerve theorem, a union of convex cells in five coordinates has the homotopy type of any given complex of dimension two, one cell for each vertex. Dimension three takes seven coordinates this way.
- limits: The cells are general convex sets in flat space, not slots that a body makes by contact. Dimension 2d+1 is needed for exact intersection patterns, not for homotopy type.
- use: A plan for a free space: one convex room per vertex, rooms overlapping exactly along the simplices. Two parts that only translate give six coordinates. The contacts that leave these rooms must still be designed.
- for: M A bound
- where: research/universal/one_body.md

### embedding_fineness
- cite: Freedman and Krushkal, Geometric complexity of embeddings in R^d, Geom. Funct. Anal. 24 (2014) 1406-1430, https://arxiv.org/abs/1311.2667
- says: For each n at least 2 there are n-complexes with m simplices, each meeting boundedly many others, that embed in dimension 2n, but every embedding in the unit ball has thickness at most c^(-m) and every piecewise linear one needs more than C^m simplices, with c, C > 1 depending on n (Theorem 1.4). For n > 2, an n-complex with N simplices that embeds in dimension 2n has a piecewise linear embedding with O(e^(N^(4+eps))) simplices (Theorem 1.2).
- read: theorems
- gives: Placing a given 2-complex exactly in four coordinates can force exponentially small thickness and exponentially many pieces.
- limits: It bounds embeddings of the complex itself. Another complex of the same homotopy type may avoid the cost, and dimension 2n+1 needs only polynomial size.
- use: Do not feed an arbitrary embedded 2-complex to the four-space construction when clearance matters. First look for a complex of the same homotopy type with a coarse placement.
- for: cost limit M
- where: research/universal/one_body_three.md

### closed_formula_holes
- cite: Gabrielov and Vorobjov, Approximation of definable sets by compact families, and upper bounds on homotopy and homology, J. London Math. Soc. 80 (2009) 35-54, https://arxiv.org/abs/0710.3028
- says: Take a set in n coordinates given by any and, or, not formula in s different polynomials of degree at most d. Its k-th Betti number is at most O(v s d)^n with v = min(k+1, n-k, s) (Theorem 6.3). If only strict or only non-strict inequalities occur, without negation, all Betti numbers together are at most O(s d)^n (Theorem 6.2, Basu). If r coordinates are then forgotten by projection, the k-th is at most ((k+1) s d)^(O(n + k r)) (Theorem 6.4).
- read: theorems
- gives: A least number of polynomial contact conditions for a wanted number of holes. With n pose coordinates and degree both fixed, h holes need on the order of h^(1/n) conditions at least.
- limits: These are upper bounds on holes with unstated constants. They are exponential in the number of coordinates, so they allow many holes when parts are added freely.
- use: Compare families of designs: with the parts fixed, see how fast contact surfaces must grow with the promised rooms and loops. The projection bound covers what a player sees when some parts are hidden.
- for: bound M cost
- where: research/departure/surface_prior.md research/background/motion.md

### fox_reembedding
- cite: Scharlemann and Thompson, Surfaces, submanifolds, and aligned Fox reimbedding in non-Haken 3-manifolds, Proc. Amer. Math. Soc. 133 (2005) 1573-1580, https://arxiv.org/abs/math/0308011, and Nakamura, Fox reimbedding and Bing submanifolds, Trans. Amer. Math. Soc. 367 (2015), https://arxiv.org/abs/1202.4062
- says: Fox (1948): every compact connected submanifold of dimension three in the three-sphere can be placed there again so that what is outside it is a union of handlebodies, that is, thickened graphs. Scharlemann and Thompson: in a closed orientable irreducible non-Haken manifold N, a connected compact submanifold with boundary can be placed again so that its complement is handlebodies, or N connected sum handlebodies (Theorem 7).
- read: theorems
- gives: A compact connected region of three-space bounded by surfaces is, up to homeomorphism, what remains outside thick wire frames in the three-sphere. In ordinary space the frame through infinity becomes an outer shell.
- limits: The new placement can look very different, and no size bound was found in the parts read. Separate inner frames float and need a support that the theorem does not give.
- use: For a small part that only slides, one shell with bars bent inward and separate bar frames give every such free region up to homeomorphism. Inner plates and closed chambers are not needed.
- for: M A
- where: research/universal/planar_part.md research/universal/guide_limit.md

### excluded_space_minors
- cite: Carmesin, Embedding simply connected 2-complexes in 3-space, preprint (2023), https://arxiv.org/abs/2309.15504
- says: Take a simply connected 2-complex in which the small graph around every vertex is 3-connected. It embeds in three-space exactly when it has none of nine space minors: the cones over K5 and K3,3, five combined cones and two Moebius obstructions (Theorem 1 with Lemma 1.4.13). Without the 3-connected condition there is a longer list with an extra infinite family and an extra operation (Theorem 3.2.2). For simply connected 2-complexes a quadratic algorithm tests embedding (Section 3.7).
- read: theorems
- gives: A version of the planar graph test for surfaces glued in space, and a fast test in a case of a problem that is NP-hard in general.
- limits: A preprint. The input must be known to be simply connected, which no algorithm can decide in general. It concerns exact embedding, not homotopy type.
- use: Test whether a simply connected target shape fits in three sliding coordinates. Or a puzzle of flexible sheets joined along edges, where the player decides whether they can be assembled without crossing.
- for: example limit M
- where: research/universal/planar_part.md

### holes_of_translates
- cite: Aronov, Cheong, Dobbins and Goaoc, The number of holes in the union of translates of a convex set in three dimensions, Discrete Comput. Geom. 57 (2017) 104-124, https://arxiv.org/abs/1502.01779
- says: The union of n translates of a compact convex body in three-space has at most on the order of n^3 holes, meaning components of the complement, and some convex body reaches that order (Theorem 1). So a convex body that only slides among n point obstacles can have on the order of n^3 separate free regions (Corollary 2). In the plane the number grows only linearly.
- read: theorems
- gives: The exact order of the largest number of separate rooms that n point obstacles can cut out for one convex sliding part.
- limits: The extreme body is special. For a convex polytope with k facets the paper cites a bound of order k n^2. Obstacles are points, not long pins. Components are counted, not loops.
- use: A convex knob among small beads can have far more trapped pockets than beads. For a box-shaped knob pockets grow at most like n^2, which limits how many separate starting pockets such a board can offer.
- for: bound M C
- where: research/background/motion.md

### covering_type
- cite: Govc, Marzantowicz and Pavesic, Estimates of covering type and the number of vertices of minimal triangulations, Discrete Comput. Geom. (2020), https://arxiv.org/abs/1710.03333, and Borghini and Minian, The covering type of closed surfaces and minimal triangulations, J. Combin. Theory A (2019), https://arxiv.org/abs/1712.02833
- says: The covering type of X is the least number of sets in a good cover of some space homotopy equivalent to X. For X of the homotopy type of a finite polyhedron it equals the least number of vertices of a simplicial complex of that type (first paper, Theorem 1.2). A wedge of n circles needs the ceiling of (3 + sqrt(1 + 8n))/2, projective n-space at least (n+1)(n+2)/2 (Corollary 3.6). Closed surfaces need the vertices of a smallest triangulation, except orientable genus 2, which needs 9 and not 10.
- read: theorems
- gives: If a free space is a finite union of closed convex cells, the nerve theorem says that it needs at least this many cells.
- limits: The cells must be convex in the pose coordinates, which is natural for parts that slide without turning. The bound counts cells, not obstacles or contact faces.
- use: The fewest convex slots or rooms for a wanted shape: 3 for one loop, 4 for two or three loops, 7 for a torus. A design that claims fewer is wrong.
- for: bound cost M
- where: research/spaces/atlas_prior.md research/boards/station_gap.md

### one_piece_tracing
- cite: King, Connected projections of configuration spaces of linkages, 2018 (preprint), https://arxiv.org/abs/1812.10370
- says: Theorem 1. Let K be a compact connected set in R^m given by polynomial equations and inequalities, and let n be at least 2. Then some linkage of plain bars in R^n has a compact space of positions and m chosen coordinates such that every connected piece of that space projects exactly onto K. So one assembled linkage reaches all of K without being taken apart. Bars may cross.
- read: full
- gives: Kempe's theorem without a change of assembly. For a traced set it settles the question about one connected piece left by linkage_universality.
- limits: The space of positions may still have several pieces, and need not be a copy of K. There is no bound on the number of bars. Crossing bars and bar thickness are not treated.
- use: Specify an allowed region for a handle as equations and inequalities. One assembly then reaches every point of it. A physical version still needs layers, as in noncrossing_linkages.
- for: M A
- where: research/universal/unified_prior.md

### cabled_linkage_spaces
- cite: King, Configuration spaces of linkages in R^n, 1998 (preprint), https://arxiv.org/abs/math/9811138
- says: For n at least 2. Theorem 1.2: if some links only limit the distance from above, like ideal cables, every compact set given by finitely many polynomial equations and weak inequalities is isomorphic to the full space of positions of a linkage, without extra copies. Theorem 1.1: with bars only, a compact real algebraic set appears as finitely many copies, if every piece has a fixed joint. Theorem 1.3: with some joint fixed, the sets that chosen joints of bar linkages reach are exactly the compact semialgebraic sets.
- read: theorems
- gives: Cables remove the spare copies that bars leave. Our own remark, not in the paper: any finite simple graph is such a set, drawn as edges of a cyclic polytope in four dimensions, so it is an exact space of positions.
- limits: Links may cross. Cables are ideal and have no thickness. No part count is given.
- use: Use strings or telescoping links as one-sided limits when a rule graph must appear once, with no second hidden assembly. Count the spare copies if only bars are used.
- for: A M
- where: research/background/folding.md

### closed_bar_loops
- cite: Farber and Schütz, Homology of planar polygon spaces, Geometriae Dedicata 125 (2007), https://arxiv.org/abs/math/0609140; Cruickshank and McLaughlin, Series parallel linkages, Publicacions Matemàtiques 55 (2011), https://doi.org/10.5565/PUBLMAT_55211_05, https://arxiv.org/abs/0911.5293
- says: Take a closed loop of n bars hinged in the plane, up to turning and sliding, with bars free to cross. It closes iff no bar exceeds half the total length. When no bar reaches half, the space of shapes has two pieces iff the second and third longest bars together exceed half, and otherwise one. Theorem 1 of the first paper gives every Betti number from the lengths. Theorems 17 and 19 of the second give reduction steps that decide connectedness for loops joined in series and parallel.
- read: theorems
- gives: A test on lengths alone for whether a hinged loop can be closed in two ways that no motion joins. A triangle and its mirror image are the smallest case.
- limits: Plane only. Crossing bars, thickness, joint stops and walls are ignored. Any of them can split the space further.
- use: Pick bar lengths so that a loop closes in two unjoined shapes and only one fits the goal. Or keep those two bars at or under half, so that lengths alone never split the shapes.
- for: A example
- where: research/travel/fold_budget.md

### few_bar_space_curves
- cite: Li, Schicho, Schröcker, Kempe's universality theorem for rational space curves, Foundations of Computational Mathematics 18 (2018), https://doi.org/10.1007/s10208-017-9348-x, https://arxiv.org/abs/1509.08690
- says: Theorem 1: every bounded rational curve in space of degree d and circularity c is exactly the path of a point on a linkage with turning joints only and one freedom. At most 3d - 4c + 2 links and 9d/2 - 6c + 1 joints are needed. Corollary 1: the axes can be chosen so that the linkage has no other branch of motion. Corollary 3: curves on a sphere need at most d + 2 links and 3d/2 + 1 joints.
- read: theorems
- gives: Small explicit linkages in place of Kempe's large ones. The formula gives at most 8 links and 10 joints for an ellipse.
- limits: Rational bounded curves only. Collisions between links are not treated. Linkages kept planar or spherical do have other branches of motion.
- use: Guide a key or cover along one curved path with a handful of hinged links and no slot. Check the swept links for collisions before printing.
- for: M cost
- where: research/background/motion.md

### hinged_plate_machines
- cite: Miranda, Universality of polyhedral linkages, Beiträge zur Algebra und Geometrie 67 (2025 online), https://doi.org/10.1007/s13366-025-00813-x, https://arxiv.org/abs/2502.16855
- says: Polyhedral linkages are rigid flat faces hinged along edges. Theorem 1.1: for a polynomial map on a bounded open set of R^3 there is such a linkage that computes it while its faces keep disjoint interiors. Corollary 1.2: the same holds for the part of an algebraic set in a bounded open set. Theorem 3.1: two faces can stay parallel while their distance runs over any interval (a,b), inside a cylinder as thin as wanted.
- read: theorems
- gives: Universality without parts that pass through each other. The extender is a slider made only of hinges.
- limits: Faces have no thickness. The chosen assembly avoids itself, others may not. There is no bound on the number of faces.
- use: Replace a sliding guide by a hinged extender where a groove would jam or show. Treat the theorem as support for hinged compilers, not as a print plan.
- for: M
- where: research/departure/surface_prior.md

### no_bellows
- cite: Gaifullin, Flexible polyhedra and their volumes (survey), European Congress of Mathematics 2016, EMS (2018), https://doi.org/10.4171/176-1/2, https://arxiv.org/abs/1605.09316
- says: Theorem 4.3, credited there to Sabitov for n = 3 and to Gaifullin for larger n: for a closed oriented surface of fixed simplicial type in R^n, n at least 3, the enclosed oriented volume is a root of a monic polynomial whose coefficients depend only on the edge lengths. Corollary 4.4: the volume of a flexible polyhedron stays constant while it flexes. Theorem 5.2: constancy fails in open hemispheres.
- read: theorems
- gives: A closed shell of rigid hinged plates never changes the volume it encloses, even if it can move.
- limits: Plates must stay rigid and the shell closed. Shells with a missing plate, bending plates or sliding plates are outside the theorem.
- use: Do not design a closed hinged box that swells, pumps or squeezes its contents by volume. Leave a face open or use sliding walls. Shape can still change, so a hidden piece may gain or lose room to turn.
- for: limit
- where: research/background/folding.md

### strip_folds_any_surface
- cite: Benbernou, Demaine, Demaine, Lubiw, Universal hinge patterns for folding strips efficiently into any grid polyhedron, Computational Geometry, 2020, https://arxiv.org/abs/1611.03187
- says: A strip one square wide has hinges at the grid lines and one diagonal in each square, all in the same direction. Length 4N folds to any connected surface of N grid squares, in at most 8 layers (Proposition 1). For a grid polyhedron without handles, length 2N and two layers suffice (Corollary 9). A zig-zag strip with grid hinges only needs length 4N and four layers there (Corollary 11). If that polyhedron has feature size at least 2, a rigid motion without collisions folds it (Section 5).
- read: theorems and the motion section
- gives: One hinged strip that makes every small blocky surface, with a short length bound and a real motion.
- limits: Zero thickness. The part of the strip not yet used is kept as an accordion of many layers, so the thickness of a real strip adds up. Finding a good fold is part of the problem and no difficulty is claimed.
- use: One printed chain of hinged plates with a book of target shapes. Only the picture changes from challenge to challenge. Keep targets small, because layers and the accordion take up real thickness.
- for: M bound example
- where: research/background/folding.md

### pop_up_shapes
- cite: Abel, Demaine, Demaine, Eisenstat, Lubiw, Schulz, Souvaine, Viglietta, Winslow, Algorithms for designing pop-up cards, STACS 2013, https://erikdemaine.org/papers/Popups_STACS2013/paper.pdf
- says: Rigid bars between two covers move with one freedom and without crossing, and close flat. Every orthogonal polygon with n corners is the open shape of such a card at 90, 180, 270 or 360 degrees, with O(n) bars (Theorems 1 to 3). Every simple polygon works, at any opening angle up to 360 degrees, with O(n^2) bars (Theorem 5). In space, every orthogonal polyhedron works at 90 degrees with complexity O(n^3) (Theorem 6). Larger multiples of 90 degrees are left to the full version.
- read: theorems in the conference version, which leaves some proofs to a full version
- gives: A compiler from a wanted outline to a hinged linkage that closes flat and has exactly one motion. Its reflector gadget makes two neighbouring parts shear as mirror images.
- limits: Zero thickness, so a closed stack has no height in the proof. General polyhedra are left open.
- use: The win display of a box. When the last lock frees the lid, opening it raises the goal shape. The reflector gadget also links two shearing parts without gears.
- for: M T example
- where: research/background/motion.md

### plates_with_many_folds
- cite: Dieleman, Vasmel, Waitukaitis, van Hecke, Jigsaw puzzle design of pluripotent origami, Nature Physics, 2020, https://doi.org/10.1038/s41567-019-0677-3
- says: One generic vertex with four creases and its mirror and supplement forms are placed at the corners of a four-sided plate. Of 65536 placements 544 fold rigidly, which gives exactly 140 tiles up to rotation, each with 2, 4 or 6 folding branches. Such tiles join by matching rules, like jigsaw pieces, into larger rigidly folding sheets with an exact count of branches. One class has 2 at every size. The Mars pattern has 2^(m+1) + 2^(n+1) - 2 on m by n tiles.
- read: main text and methods, author copy
- gives: Matching rules that fix in advance how many different ways a printed sheet can fold.
- limits: The branch counts need a vertex with no two creases in line, so the standard Miura pattern is not covered. The count is of branches from the flat state, not of difficulty.
- use: A sheet of printed plates that folds into several shapes, with one target picture for each challenge. The authors folded all 14 branches of a printed 3 by 3 sheet and designed a sheet with two chosen targets.
- for: M bound example
- where: research/background/folding.md

### slender_chains
- cite: Connelly, Demaine, Demaine, Fekete, Langerman, Mitchell, Ribó, Rote, Locked and Unlocked Chains of Planar Shapes, Discrete & Computational Geometry 44 (2010), https://arxiv.org/abs/cs/0604022
- says: Flat shapes are hinged in a row. A shape is slender when, along each of its two sides from hinge to hinge, the distance to each hinge only rises or only falls. If the line of hinges does not touch itself, a chain of slender shapes can be straightened, or made convex when closed, without overlap (Corollary 4). Any two states of such an open chain are joined (Corollary 5). Other shapes can lock: nine isosceles triangles with apex angle below 90 degrees, packed closely enough (Corollary 12), or seven equilateral triangles of slightly different sizes (Theorem 13).
- read: theorems
- gives: A test on one piece at a time that rules out every dead end of an open flat chain, and explicit small locked chains.
- limits: Planar motion without walls or joint stops. Corollary 5 covers open chains only.
- use: Check each link outline with the distance test. Slender links make an open chain that always resets. Links that fail the test may lock, but need not.
- for: M limit bound example
- where: research/background/folding.md

### foldable_strings
- cite: Cheung, Demaine, Bachrach, Griffith, Programmable Assembly With Universally Foldable Strings (Moteins), IEEE Transactions on Robotics 27 (2011), https://erikdemaine.org/papers/Moteins_TRO/paper.pdf
- says: Cut each square of a connected grid shape into 4, or each cube into 8. A closed path then visits all small cells by going around a spanning tree. So one chain of 4n or 8n equal units that turn or go straight fills every connected shape of n cells. For discs or balls that each pivot about the center of the one before, within stated joint limits, the authors argue that any two grid states are joined by a motion in which the chain does not cross itself.
- read: full for the construction and the motion argument, which has no numbered theorem
- gives: Many goals from one part, with a folding motion for round units. For balls it addresses the motion question that `snake_cube_hardness` leaves open for cubes.
- limits: The authors say their printed cube module meets only part of what the motion argument needs.
- use: String equal balls on a chain with joint stops and print only goal cards. The spanning tree gives each goal card a solution at once.
- for: M example
- where: research/background/folding.md

### full_tilt_shapes
- cite: Balanza-Martinez, Caballero, Cantu, Garcia, Gomez, Luchsinger, Reyes, Schweller, Wylie, Full Tilt: Universal Constructors for General Shapes with Uniform External Forces, SODA 2019, https://arxiv.org/abs/1907.06741
- says: Each tilt moves all tiles as far as they go among fixed walls, and some tiles stick on contact. One board of size O(hw) makes every h by w pattern of two labels (Theorem 3.1) and every connected shape of that size (Theorem 3.3), under a relaxed meaning of assembly that allows loose filler. One of size O(h^2 w), h the longer side, makes every shape that can be built by dropping tiles (Theorem 4.1). With unit tiles and one 2 by 2 tile, moving a chosen tile to a place and reaching a full arrangement are PSPACE-complete (Theorems 5.8 and 5.11).
- read: theorems
- gives: One fixed tray whose tilt sequence chooses the product. The tray depends only on the height and width of the goal.
- limits: Building needs sticking tiles and exact full tilts. The entry `tilt_many_tiles` has later hardness for unit tiles alone.
- use: Make one tray with magnetic or clipping tiles and many goal cards. The card asks for a pattern and the tilts are the solution.
- for: M A example limit
- where: research/background/physics.md

### cam_groove_path
- cite: Cheng, Sun, Song, Liu, Spatial-Temporal Motion Control via Composite Cam-follower Mechanisms, ACM Transactions on Graphics 40 (6), article 270, 2021, https://sutd-cgl.github.io/supp/Publication/papers/2021-SIGAsia-3DCamMech.pdf
- says: A turning cam with a swept groove guides a ball on a follower. Six classes of follower motion are treated, with one or two freedoms to slide or turn. The tip of a two-freedom follower follows a given closed smooth curve on a plane, cylinder or sphere, with given times at key points. In the ideal model the match is exact, provided the groove path is closed, smooth, does not cross itself and surrounds the cam axis. Cam pose and size are found by a numerical search.
- read: method, fabrication and results
- gives: A direct construction from a drawing with timing to a cam, a follower and a support. Printed gaps were 0.25 mm at the moving joints and 0.06 mm at tight ones. One tracked print was within 2.2% of the curve's size.
- limits: Friction and play are not in the model. Parts were printed apart and then assembled. Finer detail needs a larger cam. No theorem says which curves and sizes give a usable groove.
- use: Turn a solved order of pushes into one groove on a drum, as in a cam bank. Use 0.25 mm as a first test gap for a ball in a printed groove.
- for: M word T example
- where: research/puzzles/cam_bank.md research/background/embodiments.md

### cam_linkage_path
- cite: Cheng, Song, Lu, Chew, Liu, Exact 3D Path Generation via 3D Cam-Linkage Mechanisms, ACM Transactions on Graphics 41 (6), article 225, 2022, https://doi.org/10.1145/3550454.3555431
- says: Two cams on one shaft and five links, driven by one turning input, trace a given continuous curve in space, open or closed, with finitely many corners. The tip stops at each corner. The curve must fit, after scaling and moving, in a part of the reach of the linkage with no singular position and no collision. The cams then follow from inverse kinematics. This is a construction with a numerical check, not a stated theorem.
- read: method, fabrication and results
- gives: A seven-part machine with exact ideal motion, tested in software on 20 curves of growing complexity. Three prototypes were made. One was printed with cams and links already jointed, with gaps of 0.5 mm between links and 0.3 mm at the cams.
- limits: The reach condition is checked numerically. Friction, load and play are not modelled, and the authors warn that play could make it stick. Printing needs support material. The gaps come from one plastic and one printer.
- use: Get a chosen tool path, corners included, from one knob. Use the two gaps as first test values for joints printed already assembled.
- for: M word T example
- where: research/puzzles/cam_bank.md research/background/embodiments.md

### triplet_validity
- cite: Keiren, van Walderveen, Wolff, Constructability of trip-lets, EuroCG 2009, https://www1.pub.informatik.uni-wuerzburg.de/pub/wolff/pub/kww-ct-EuroCG09.pdf
- says: Push three flat shapes through space along three perpendicular axes and intersect the prisms. The body shows all three shapes as shadows exactly when each shape lies inside the shadow of the other two prisms' intersection. For shapes with axis-parallel edges and n vertices in total this is decided in O(n² log n) time (Theorem 4). Shadows and connectedness together take O((n² + k) log n), where k is the size of the body, at most of order n³ (Theorem 5).
- read: theorems
- gives: A test for three wanted silhouettes. The intersection is the largest body with shadows inside the three shapes, so if it fails, every body fails.
- limits: Proofs are omitted in this short paper. Whether connected bodies always have O(n²) vertices is left as Conjecture 1.
- use: Test three face mazes before building a rod cube: every open cell of each maze should be used by some position. Or make a solid that shows three letters.
- for: M cost bound
- where: research/universal/hole_free.md

### snap_through_shaky
- cite: Nawratil, Snappability and singularity-distance of pin-jointed body-bar frameworks, Mechanism and Machine Theory 167, 104510 (2022), https://arxiv.org/abs/2101.02490
- says: Pinned bodies and bars may stretch, with one chosen elastic energy. A cheapest snap out of a stable shape passes a shape that holds stress without load (Theorem 2). If the frame is minimally rigid and has bars only, that shape is shaky: it has an infinitesimal motion (Corollary 1). With bodies and no spare bars it is shaky or a body is flattened (4). Also with no spare bars, if the start is not shaky, the snap measure is at most the distance to the nearest shaky shape (5).
- read: proof
- gives: Snapping between assemblies is tied to a geometric distance that can be computed.
- limits: No joint play, contact or friction. The distance depends on the chosen energy. Bodies are taken to deform evenly. The preprint was read.
- use: Before printing a frame, find its nearest shaky shape. Close by, a small force may snap it into a wrong assembly. That can be a flaw to design out or the trick of the puzzle.
- for: T limit
- where: research/background/physics.md research/background/motion.md

## Turning parts and finite maps of rigid motion

### two_disc_jumbling
- cite: Hearn, Kretschmer, Rokicki, Streeter, Vergo, Two-disk compound symmetry groups, Bridges 2023, https://arxiv.org/abs/2302.12950
- says: A twisty puzzle jumbles when no finite set of cuts keeps every turn open. Two overlapping discs turn by 1/n and 1/m of a circle. Some radius gives infinitely many pieces exactly when the least common multiple of n and m is not 2, 3, 4 or 6 (Theorem 1, proved there in one direction). Orbits only grow with the radius, so each pair has one critical radius. For two fivefold discs one unit from each center it is infinite at the square root of 3 plus the golden ratio, about 2.149 (Theorem 2).
- read: full
- gives: The only theorem found that says when a twisty puzzle needs infinitely many pieces. `discrete_turns` supplies the other direction.
- limits: Most critical radii in its table are computed and not proved. Whether an infinite group needs a point with an infinite orbit, and whether the critical radius is always algebraic, are open there. Theorem 1 fails for three discs. Wu (TU Delft thesis, 2025) treats three and more discs and was read as an abstract.
- use: Choose turns with least common multiple 2, 3, 4 or 6, or keep the radius below the critical one.
- for: example limit
- where: research/background/rotations.md

### jumbling_solids
- cite: A graph theory approach to permutation puzzle design, https://twistypuzzles.com, and talk notes by Charlton, https://www.stevencharlton.net
- says: Designers find that cuts meeting at more than one angle tend to jumble. The Helicopter Cube has one angle and still jumbles.
- read: secondary
- gives: Words and examples. We found no published theorem that decides jumbling for solid twisty puzzles.
- limits: A design guide without proofs.
- for: example
- where: research/background/rotations.md

### two_axis_rotations
- cite: Radin and Sadun, Subgroups of SO(3) associated with tilings, https://arxiv.org/abs/math/9601202, and On 2-generator subgroups of SO(3), https://arxiv.org/abs/math/9706203
- says: Take turns of finite order about two axes that meet at a rational multiple of a half circle. Their group is known exactly. For perpendicular axes and orders p and q it is a free product exactly when both are odd and at least 3 (Theorem 1 and Corollary 1 of the first paper). The second paper gives every other angle (Theorems 3 and 5).
- read: theorems
- gives: Which pairs of turns return to finitely many positions. Apart from small cases such as the turns of a cube the group is infinite.
- limits: The turns move the whole body. With shallow cuts a piece can leave a cut region, so an infinite group does not prove jumbling.
- use: Check the group first. A finite group never jumbles, by `discrete_turns`.
- for: example word
- where: research/background/rotations.md

### hemisphere_shuffling
- cite: Smith, Umbanhowar, Lueptow, Ottino, The geometry of cutting and shuffling, Physics Reports 802 (2019) 1-22, and https://arxiv.org/abs/1810.05283 and https://arxiv.org/abs/1906.02807
- says: A hemisphere is cut and turned about two axes again and again. The cuts can fill part of the surface and leave round cells that never get cut.
- read: abstract
- gives: The closest studied model of a deep-cut twisty ball.
- limits: Mostly computed.
- for: example
- where: research/background/rotations.md

### finite_motion_map
- cite: Schwartz and Sharir, On the piano movers' problem II, Advances in Applied Mathematics 4 (1983) 298-351, https://www.math.tau.ac.il/~michas/ss2.pdf
- says: The legal positions of finitely many algebraic bodies, turning included, split into finitely many cells on which every test keeps its sign (Theorem 1, after Collins). With well-placed cells this is a regular cell complex (2) and its holes can be computed (3). For fixed degrees of freedom the movers' problem takes time polynomial in the number of tests (Theorem A).
- read: theorems
- gives: Every puzzle of finitely many rigid parts has a finite map, also when parts turn. Do not prove this again.
- limits: The number of cells is doubly exponential in the degrees of freedom. The cells say nothing about the fewest hand moves.
- use: Cite it whenever a proof needs finitely many cells or a path between cells.
- for: M limit
- where: research/background/motion.md

### motion_map_size
- cite: Basu, Algorithms in real algebraic geometry, a survey, https://arxiv.org/abs/1409.1534
- says: For s polynomials of degree d in k variables a roadmap joins all points of each component in s^(k+1) d^O(k^2) steps (Theorem 3.6). The numbers of holes of all dimensions add up to at most (O(skd))^k (3.1). Whole coefficients of t bits give a ball of radius 2^(t d^O(k)) that meets every component (2.20).
- read: theorems
- gives: Bounds for paths and holes that are singly exponential in the number of bodies and polynomial when that number is fixed.
- limits: A triangulation, a stratification and all the hole numbers in singly exponential time are open there. Only the first few hole numbers are known to be that cheap (3.20).
- use: `few_bodies_easy` uses 3.6.
- for: M limit
- where: research/background/motion.md

### finitely_many_maps
- cite: Hardt, Semi-algebraic local-triviality in semi-algebraic mappings, American Journal of Mathematics 102 (1980) 291-302. Stated as Theorem 2.15 in https://arxiv.org/abs/0709.3283
- says: A continuous semialgebraic map cuts its target into finitely many pieces. Over each piece all fibers have one shape, up to homeomorphism. Basu and Vorobjov (https://arxiv.org/abs/math/0605517) bound the number of homotopy types of the fibers by a singly exponential number.
- read: secondary for Hardt, abstract for Basu and Vorobjov
- gives: `small_gap_type`. A family of puzzles with real dimensions has finitely many different motion maps, and every small enough gap gives the same one.
- limits: It gives no usable size for a small enough gap. Gap zero can differ from all positive gaps.
- use: Prove a claim for a sequence of gaps going to zero and get it for every small gap.
- for: T M
- where: research/background/motion.md

### marked_families
- cite: Basu, Combinatorial complexity in o-minimal geometry, Theorem 3.2, https://arxiv.org/pdf/math/0612050#page=12. Kettner, Algorithmic and topological aspects of semi-algebraic sets defined by quadratic polynomials, Theorem 2.14, https://arxiv.org/pdf/0709.3283#page=34. Basu, Algorithms in real algebraic geometry, section 2.1, https://arxiv.org/pdf/1409.1534#page=5
- says: Hardt trivializations of semialgebraic families can simultaneously mark finitely many subsets. A compact semialgebraic space has a triangulation respecting any given finite semialgebraic list. Quantification over real numbers is effective for rational semialgebraic data.
- read: Theorem statements, definitions of compatibility and the discussion of effective quantifier elimination
- gives: Transport between fibers can keep a distinguished subset and closed tests. A triangulated neighborhood can then retract to that subset. The statements alone do not identify a positive fiber with the zero fiber.
- use: `independent_gaps` chooses a nested arc in each piece that approaches zero and stops transport at a time depending on the pose. `plate_turn_gaps` applies it to independently trimmed rigid solids.
- for: M T
- where: research/universal/plate_turns.md

### small_sublevels
- cite: Ji and Meng, Euler Characteristics and Homotopy Types of Definable Sublevel Sets, with Applications to Topological Data Analysis, Theorem 4.1 and Lemma 4.3, https://arxiv.org/pdf/2309.03142#page=13
- says: For a continuous definable function on a compact definable domain, sufficiently small increases of a level preserve the sublevel homotopy type. A closed definable subset of a compact definable set has a neighborhood that strongly deformation retracts onto it.
- read: Sublevel argument and neighborhood lemma
- gives: The scalar clearance construction in `loose_path.md` has this structure. Independent inward face trims need control when the ratios of the trims vary all the way to zero.
- for: M T
- where: research/universal/loose_path.md; research/universal/plate_turns.md

### small_complex_of_a_set
- cite: Basu and Karisani, Efficient simplicial replacement of semi-algebraic sets, https://arxiv.org/abs/2009.13365
- says: From a description by closed tests one can build a simplicial complex that agrees with the set up to dimension l. For fixed l its size is singly exponential in the number of variables (Theorems 1 and 1').
- read: theorems
- gives: A finite model of a motion space that keeps components, loops and low holes.
- for: M
- where: research/background/motion.md

### path_length_in_a_set
- cite: D'Acunto and Kurdyka, Bounds for gradient trajectories and geodesic diameter of real algebraic sets, Bulletin of the London Mathematical Society 38 (2006) 951-965
- says: Two points of one component of a real algebraic set in a ball of radius r are joined by a path of length at most r times a bound in the degree and the dimension.
- read: abstract
- gives: A bound on travel that depends only on sizes.
- limits: Equations only. Motion spaces also need inequalities.
- for: A- bound
- where: research/background/motion.md

### movers_pspace
- cite: Reif, Complexity of the mover's problem and generalizations, FOCS 1979, and Canny, Some algebraic and geometric computations in PSPACE, STOC 1988
- says: Moving linked polyhedra past obstacles is PSPACE-hard when the number of links grows (Reif). The general problem is in PSPACE (Canny).
- read: abstract
- gives: Turning makes no puzzle of finitely many rigid polyhedra harder than PSPACE. With `few_bodies_easy` the hardness needs a growing number of bodies.
- for: limit
- where: research/background/motion.md

### motion_cells_of_assemblies
- cite: Halperin, Latombe, Wilson, A general framework for assembly planning, the motion space approach, Algorithmica 26 (2000) 577-601, https://doi.org/10.1007/s004539910025
- says: The space of motions splits into cells on which the same part blocks the same part. For one shift, a few shifts or a tiny turn all ways to take a subset out are found in polynomial time.
- read: abstract
- gives: A full test for the first move of an assembly, also for tiny turns.
- limits: A test on tiny motions does not settle a real turn.
- for: T limit
- where: research/background/motion.md

### stay_in_contact
- cite: Hopcroft and Wilfong, Motion of objects in contact, International Journal of Robotics Research 4 (1986) 32-46, https://doi.org/10.1177/027836498600400403
- says: If two touching objects can move to another touching position then they can get there without losing contact. Turning is allowed.
- read: abstract
- gives: A search may stay on the contact surface for two bodies, which saves one dimension.
- limits: The paper treats two objects.
- for: limit
- where: research/background/motion.md

### one_polygon_turning
- cite: Halperin and Sharir, Discrete and Computational Geometry 16 (1996), and Agarwal, Aronov, Sharir, Motion planning for a convex polygon in a polygonal environment, Discrete and Computational Geometry 22 (1999)
- says: One polygon that slides and turns among polygons has a component of legal positions of nearly quadratic size. For a convex polygon the whole space is that small.
- read: abstract
- gives: A fast exact solver is possible for a flat puzzle with one loose turning piece.
- for: bound
- where: research/background/motion.md

### points_that_hold
- cite: Czyzowicz, Stojmenovic, Urrutia, Immobilizing a shape, https://www.matem.unam.mx/~urrutia/online_papers/IMMOB.pdf
- says: Three points on the edges hold any polygon that has no parallel edges (Theorem 2.5). Four always suffice (3.2). Theorem 2.3 tests three given points exactly.
- read: theorems
- gives: How few contacts stop a flat part from sliding and turning. Cheong, van der Stappen, Goldberg, Overmars and Rimon hold a chain of n hinged polygons with n+2 or n+3 points, apart from one open case. Rimon and Burdick (IEEE Transactions on Robotics and Automation, 1998) give a second-order test for solids. Both were read as abstracts.
- limits: Exact contact. With a gap the part can rattle.
- use: Stops for plates and rods that could tilt.
- for: T bound
- where: research/background/motion.md

### turned_packing
- cite: Abrahamsen, Miltzow, Seiferth, Framework for existential-R-completeness of two-dimensional packing problems, https://arxiv.org/abs/2004.07558
- says: Packing convex polygons with at most seven corners into a square is as hard as solving polynomial inequalities over the reals once the pieces may turn.
- read: abstract
- gives: Packing puzzles with free turning can force positions with awkward coordinates. No short list of angles is enough in general.
- for: limit cost
- where: research/background/motion.md

### many_hands
- cite: Ten problems in geobotics, https://arxiv.org/abs/2408.12657
- says: Convex parts, and even star-shaped ones, always come apart when every part has its own hand and all slide at once. Among at most five convex parts one can always slide out alone.
- read: the relevant section
- gives: Interlocking of convex parts needs a limit on hands.
- limits: Open there: fewer than 30 convex parts that resist two hands with all rigid motions, and how many hands n parts can need.
- use: See `two_hands_fail`.
- for: limit
- where: research/background/motion.md

### tree_shadows
- cite: Bose, De Carufel, Dobbins, Kim and Viglietta, The shadows of a cycle cannot all be paths, https://arxiv.org/abs/1507.02355
- says: A closed curve in space can have three shadows that are trees, found by John R. Rickard, but the three shadows cannot all be paths. They also build spheres with contractible shadows.
- gives: The loop of three flat mazes in one piece. It does not treat general graphs or knots.
- for: example
- where: research/universal/hole_free.md

### arc_presentations
- cite: Henrich and Kauffman, Unknotting unknots, https://arxiv.org/abs/1006.4176
- says: Every knot has a diagram of horizontal and vertical segments in which the vertical ones pass over, credited to Dynnikov.
- gives: The table of marks from which knot_cube is cut.
- for: example
- where: research/universal/knot_cube.md

### polyhedral_products
- cite: Bahri, Bendersky and Cohen, Polyhedral products and features of their homotopy theory, https://arxiv.org/abs/1903.04114
- says: Unions of products of pairs of spaces indexed by a simplicial complex. For circles and points such a union is aspherical exactly when the complex is determined by its edges, and its group then has one generator per vertex with the edges commuting.
- gives: The name and the standard facts for the spaces in attached_walls.
- for: M
- where: research/universal/hole_free_bars.md

### interlock_pin
- cite: US patent 4856362, Transmission shift rail interlock, https://patents.google.com/patent/US4856362
- says: Tapered pins between three parallel shift rails let only one rail leave neutral. Earlier pins and balls for the same purpose are cited there.
- gives: A working part that does what the hidden slider does when both sets are everything except neutral.
- for: T
- where: research/universal/hole_free_bars.md

### loaded_bodies
- cite: Almadi, Dawson, Domokos, Building a monostable tetrahedron, International Journal of Solids and Structures 338 (2026) 114068, https://arxiv.org/abs/2506.19244 and Almadi, Domokos, Building monostable Platonic solids, preprint 2026, https://arxiv.org/abs/2612.06550 and Langi, A solution to some problems of Conway and Guy on monostable polyhedra, Bulletin of the London Mathematical Society 54 (2022) 501-516, https://arxiv.org/abs/2008.02090
- says: A convex body on a flat table can tip over an edge by itself only if the dihedral angle there is obtuse. A tetrahedron can be weighted to rest on one face only exactly when three obtuse edges form a path. A regular tetrahedron or cube rests on every face for any weighting. The regular octahedron, icosahedron and dodecahedron can be made to rest on one, with least density ratios 4128, 442 and 36660. Homogeneous polyhedra with one stable face exist with n-fold symmetry for every n at least 3, arbitrarily close to a ball (Theorem 1 of the third).
- read: theorem for the third, main statements for the first two, which cite the existence results from earlier papers
- gives: One-way tips from weight alone. The place of the weight selects the falling order, and the possible tips form a directed graph.
- limits: The first two ratios are numerical and the third is cited from an unpublished manuscript. The built models are light open frames with a heavy core, and the tetrahedron needed a ratio of 2074. A hand can always turn the body back.
- use: Look for a less regular body with many obtuse edges that needs only a modest density ratio. Compute that ratio and the tipping graph before printing.
- for: M example bound
- where: research/background/physics.md

### rolling_bodies
- cite: Bicchi, Chitour, Marigo, Reachability and steering of rolling polyhedra: a case study in discrete nonholonomy, IEEE Trans. Automatic Control 49 (2004) 710-726, https://doi.org/10.1109/TAC.2004.826727 and Baes, E. Demaine, M. Demaine, Hartung, Langerman, O'Rourke, Uehara, Uno, Williams, Rolling polyhedra on tessellations, FUN 2022, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2022.6
- says: A convex polyhedron rolls over its edges on a free plane. If some angle defect is an irrational multiple of pi, the reachable poses are dense. Otherwise finitely many directions occur, and the positions are dense or discrete. Discrete needs a smallest common turn of 2 pi/p with p = 2, 3, 4 or 6 (Theorem 1 of the first). In the second paper each resting face must match a tile. A polynomial time method finds whether a body covers a periodic tiling, leaves holes, or stays in a band or bounded part. Of 129 regular-faced polyhedra, 87 cover none of 131 tilings.
- read: theorems in the 2002 submitted version of the first, main results of the second
- gives: A test for which bodies return exactly to a grid, and a ready table of bodies with boards.
- limits: For p = 3, 4 or 6 the edge lengths must also meet a rationality condition (Proposition 8 of the first). The region can depend on the start, and the table gives the largest. Labelled cells are in `rolling_labelled_die`.
- use: Pick a pair from the table whose region is a band or is bounded, so that the tiling itself is the obstacle and no walls are needed.
- for: example limit
- where: research/puzzles/rolling_mission.md

### doubled_walks
- cite: Eckmann, Tlusty, Walks in rotation spaces return home when doubled and scaled, Physical Review Letters 2025, https://arxiv.org/abs/2502.14367
- says: Take a sequence of rotations in three dimensions and multiply all its angles by one positive factor. Unless the angles consist only of pairs of equal angles, some factor makes the sequence done twice equal to no rotation at all (the Theorem). At that factor one round is a half turn. Done once, a scaled sequence returns only in exceptional cases (the Lemma).
- read: theorem and main steps of the proof
- gives: A way to make a turning sequence undo itself after two rounds by tuning one size.
- limits: The factor in the proof can be very large, and no useful bound is given. Slip is not treated. In four or more dimensions two rounds are not expected to be enough.
- use: Scale a rolling path for a ball so that two laps restore its marking and one lap does not. Search for a small factor by computer first.
- for: C example
- where: research/background/rotations.md

### twist_through_a_window
- cite: Halperin, Sharir, Yehuda, Throwing a Sofa Through the Window, Discrete & Computational Geometry 70 (2023) 1169-1220, https://arxiv.org/abs/2102.04262
- says: Some long tetrahedron passes a square window in a thin wall only if it turns on the way (Lemma 6.1). A unit regular tetrahedron slides straight through a round window of diameter 1. Below that it needs a bent translation down to about 0.9014, then turning down to about 0.8956, and below that it cannot pass (Theorem 7.1). A convex polytope that passes a gap between parallel lines at all can slide straight through (Theorem 3.1). For a rectangular window, any translation can be replaced by one straight slide (Corollary 5.2).
- read: theorems, and the proof of Lemma 6.1, in the arXiv version, whose numbers are used here
- gives: Proved cases where turning in the middle is necessary, and one kind of opening, the gap between parallel lines, where it never is.
- limits: Thin windows and convex bodies. The length h in Lemma 6.1 is only called sufficiently large.
- use: Make a long tetrahedron that leaves a box only by turning on the way. Its corners are (0,0,0), (1,3,0), (1,0,h), (0,3,h) and the square window has side √5. First compute a long enough h.
- for: example limit T
- where: research/puzzles/puzzle_ideas_turning.md research/background/motion.md

### turn_inside_a_box
- cite: Janzer, Rotation Inside Convex Kakeya Sets, Discrete & Computational Geometry 73 (2025) 149-176, https://doi.org/10.1007/s00454-024-00639-9
- says: A compact convex container holds a copy of a body in every orientation. In the plane its position can then be chosen continuously over all orientations (Theorem 1.4, first proved by Bae and others). A segment can be turned between any two of its placements in every dimension (Theorem 1.2). In space a continuous choice over all directions can fail even for a segment (Theorem 1.5). From dimension 4 on, a convex body can fit in every orientation while no motion joins two of its placements (Theorem 1.3).
- read: theorems and the closing questions
- gives: In a convex planar tray a part that fits at every angle can be turned through all of them.
- limits: Whether a convex pair in three dimensions can fit every way and still be stuck is asked as Question 5.1. Containers that are not convex are not covered.
- use: For a flat dial or key in a convex pocket, testing that it fits at each angle is enough. To trap a flat part that fits every way, use a pocket that is not convex, or a second part.
- for: limit M T
- where: research/background/motion.md research/universal/planar_part.md

### sofa_at_any_angle
- cite: Anunrojwong, The Moving Sofa Problem in Angled Hallways, 2026, https://arxiv.org/abs/2612.17938 and Baek, Optimality of Gerver's Sofa, 2024, https://arxiv.org/abs/2411.19826
- says: The largest compact connected planar shape that passes a corner is found for every angle by which a corridor of width 1 can turn. At a right angle it is Gerver's shape, area 2.2195 (Baek, Theorem 1.1.1). The largest area is smallest, 1.8674, at about 136.67 degrees. Below that angle the best shape turns with the corridor. Above it the best is a convex teardrop that turns the opposite way and comes out back first. Only at that angle are there two best shapes.
- read: main theorem and introduction of the first paper, main theorem of the second
- gives: Exact ceilings for one piece at one bend, and the bends where the largest piece turns against the corridor.
- limits: Both are preprints. The first says its numbered results are verified in Lean and cites separate Lean proofs of Baek's theorem. None were checked here. One corner, equal widths, planar motion.
- use: Cut a tray with a hairpin that turns by 150 degrees, and the teardrop of area 2.641. The full size piece gets through by turning 30 degrees the other way and backing out. A real piece must be a little smaller, which may allow other motions.
- for: bound example
- where: research/puzzles/puzzle_ideas_turning.md research/background/motion.md

### rectangle_round_a_corner
- cite: Mushkarov, Nikolov, Moving Rectangular Sofas in Planar and Spatial Corridors, 2026, https://arxiv.org/abs/2604.01174
- says: Corridor widths are a and b, and a rectangle has sides c ≥ d. It passes an L bend exactly when c ≤ max(a,b) and d ≤ min(a,b), or d ≤ a sin t + b cos t - c sin t cos t for all t from 0 to a quarter turn (Proposition 8). It leaves a channel of width a by a side door of width b exactly when d ≤ min(a,b) and cd ≤ ab (Proposition 7). The longest stick in an L bend of height e has squared length (a^(2/3)+b^(2/3))^3 + e^2 (Corollary 5).
- read: theorems and part of the proofs
- gives: Exact pass or stop tests for a bar at a corner or a side door, turning either way.
- limits: Preprint. Sharp corners and one open rectangle, so equality means contact without clearance. Walls of finite thickness at the door are not treated.
- use: Set bar lengths from the formula, so that one bar passes a corner and a slightly longer one never does. Keep the print error well below the difference. The side door test cd ≤ ab is easy to put in a generator.
- for: bound T
- where: research/puzzles/puzzle_ideas_turning.md research/background/motion.md

### slots_of_no_area
- cite: Csörnyei, Héra, Laczkovich, Closed Sets with the Kakeya Property, Mathematika 63 (2017) 184-195, https://arxiv.org/abs/1802.00286
- says: A closed connected plane set can be moved to some other position through arbitrarily small area only if it is a segment, half line, line, circular arc, circle or point (Theorem 1.1). If every target position must be reachable that way, only a segment, a circular arc or a point is possible (Theorem 1.2).
- read: theorems
- gives: Thin rigid parts that travel in slots of almost no area are straight or round.
- limits: Arcs short enough are known to reach every position. Whether every arc short of a full circle does is left open. Parts with thickness and parts in several pieces need other statements.
- use: Choose thin sliding keys as straight blades or circular arcs. For a thin connected key of any other outline, each new position costs at least some fixed area, so its slot must open up somewhere.
- for: limit
- where: research/background/motion.md

### wire_through_a_point
- cite: O'Rourke, Rogers, Threadable Curves, 2018, https://arxiv.org/abs/1801.08003
- says: A rigid open curve in the plane that does not cross itself passes through a point hole in a line, touching the line nowhere else, exactly when at each of its points some line crosses it there and meets it nowhere else (Lemmas 1 and 2). For a chain of n edges this is decided in time proportional to n, with the motion. For a chain in space and a hole in a plane, the yes or no answer takes expected time about n times a power of log n.
- read: theorems and algorithm outline
- gives: A fast exact test for bent wires and hooks at a small hole. In the plane it also gives the sequence of turns.
- limits: Preprint. Ideal wire and ideal hole. Room for the swinging ends and the smallest hole for a wire that fails are left open. In space the algorithm is sketched, and giving the motion equally fast is open.
- use: Generate random bent wires, keep those that thread and need many turns, and pair each with a close cousin that fails the test. The failing point shows where it sticks.
- for: example bound
- where: research/puzzles/puzzle_ideas_turning.md research/background/motion.md

### rod_end_travel
- cite: Asano, Kirkpatrick, Yap, Minimizing the Endpoint Trace Length of Rod Motions amidst Polygonal Obstacles is NP-hard, Canadian Conference on Computational Geometry 2003, https://web.cs.dal.ca/~cccg/papers/54.pdf
- says: A rod moves in the plane among polygonal walls between two given positions. Deciding whether a chosen end can do it within a given path length is NP-hard (Theorem 1). The authors' earlier paper has the same for a marked point inside the rod.
- read: theorem and outline of the construction
- gives: With a travel meter on one moving point, even one rod among fixed walls is hard.
- limits: Extended abstract. Only hardness is claimed, not membership in NP. It grows with the number of walls and says nothing about a fixed small board.
- use: A budget puzzle with one stick and a string or counter on one end can be hard with no other moving part. Their basic gadget offers a choice between going straight on and turning off.
- for: C cost
- where: research/background/motion.md research/travel/price_limits.md

### two_way_sofa
- cite: Romik, Differential Equations and Exact Solutions in the Moving Sofa Problem, Experimental Mathematics 27 (2018) 316-330, https://arxiv.org/abs/1606.08111
- says: One explicit planar shape passes right-angled corners both to the left and to the right in a corridor of width 1 (Theorem 5). Its area is X + arctan Y, about 1.645, where X^2(X+3) = 8 and Y(4Y^2+3) = 1. Its outline is made of algebraic pieces in closed form.
- read: theorem and abstract
- gives: A ready piece for corridors with bends of both hands.
- limits: It meets necessary conditions for the largest area. That it is the largest is not proved there.
- use: A single travelling piece for a maze of corridors of width 1 with right-angled corners far enough apart. Compare it with Gerver's shape, which has more area and is built for one hand of corner only.
- for: example bound
- where: research/puzzles/puzzle_ideas_turning.md

### kaleidocycle_clearance
- cite: Kociemba, Necessary and sufficient criteria for the realizability of kaleidocycles composed of six congruent isosceles tetrahedra, 2026 (preprint), https://arxiv.org/abs/2610.13961
- says: Three tetrahedra whose opposite edges are equal, with lengths a, b and c, alternate with their three mirror images in a ring. The hinges are edges of length a, and the ring keeps threefold symmetry. It turns all the way round without blocking exactly when -5a^6 + 2a^4(b^2+c^2) + 11a^2(b^2-c^2)^2 - 8(b^2-c^2)^2(b^2+c^2) is at least 0 (Theorem 8). Equality means that faces touch. For b = c this says b is at least a times sqrt(5)/2 (Corollary 1).
- read: theorems
- gives: An exact clearance test for a ring that turns inside out. It also shows that the classical paper model has zero clearance.
- limits: Hinges are ideal lines. The ring has no puzzle of its own. Rings with more parts or other tetrahedra are not covered.
- use: For a printed ring with b = c, make the hinge edge shorter than 2b/sqrt(5) by a margin for play and hinge thickness. The ring can then carry pictures or stops as a part of a puzzle.
- for: T example
- where: research/background/folding.md

### shrunken_core_test
- cite: Varava, Carvalho, Kragic, Pokorny, Free space of rigid objects: caging, path non-existence, and narrow passage detection, International Journal of Robotics Research 40 (2021), https://arxiv.org/abs/2002.02715
- says: One rigid body moves among fixed obstacles in the plane or space, both finite unions of balls. Its core is the set of points at depth at least eps. Sample orientations so densely that turning to the nearest moves each body point less than eps. If sliding the core at these orientations, with switches between neighbouring ones, does not join two free poses, no motion of the body does, turning included (Proposition 2). Conversely, separated poses are found separated for the body grown by any delta, once eps is small enough (Proposition 3).
- read: theorems and proof
- gives: A finite proof that a part cannot pass, with every tilt counted. A turn by angle a about the centre moves a body point by at most 2 R sin(a/2), where R is the largest distance from the centre.
- limits: One moving body only. A failed test does not prove that a path exists. Flat parts must first be replaced by balls lying inside them.
- use: Shrink a loose bar by eps and check it against a stop at finitely many leans. If no slide passes, the real bar cannot lean past the stop.
- for: T M
- where: research/universal/punched_card.md

### section_through_hole
- cite: Basch, Guibas, Hsu, Nguyen, Disconnection proofs for motion planning, IEEE ICRA 2001, https://geometry.stanford.edu/lgl_2024/papers/bghn-dpmp-2001/bghn-dpmp-2001.pdf
- says: When a rigid polyhedron passes a polygonal hole in a flat wall of no thickness, at some moment half its volume, or any chosen share, is through. The cross-section there must fit. Shrink the body by eps. If its section across direction d at that share does not fit, no such section of the full body fits for directions less than eps/w radians from d, w being the diameter of its projection along d (Lemma 4.1). So finitely many directions can prove that no passage exists, turns included.
- read: proof
- gives: A short certificate that a part cannot be worked through an opening in any way.
- limits: It is a sufficient test and can stay silent though the body cannot pass. For the authors' snake shape it succeeds only well beyond the true size limit.
- use: Check that a key, ring or plate cannot leave through a window of the case at the largest printed window size. Keep the list of directions as the certificate.
- for: T M
- where: research/background/motion.md

### ball_size_windows
- cite: Chazal, Lieutier, Stability and computation of topological invariants of solids in R^n, Discrete and Computational Geometry 37 (2007), https://doi.org/10.1007/s00454-007-1309-8
- says: Let O be a bounded open set and R(x) the distance from x to its outside. If R has no critical value from a to b, with a above 0, the sets R > a and R > b are homeomorphic (Proposition 3.4, an older lemma). Piecewise analytic walls give finitely many critical values (Proposition 3.6). If two bounded open sets have complements less than eps apart in Hausdorff distance, and both have lowest critical value above 2 eps, they have the same homotopy type (Theorem 3.3). The factor 2 is sharp.
- read: theorems, with the proof of Theorem 3.3
- gives: For one ball in a fixed cavity with such walls, the space of positions changes type at finitely many radii only. Between them a looser ball changes nothing of that type. Theorem 3.3 adds an allowance for wall error.
- limits: One ball or disc. It does not treat several bodies, or parts that turn.
- use: For a ball maze, list the critical radii of the channel and choose a ball radius in the middle of a window. With exact walls, the distance to the nearest critical radius is the tolerance on the ball.
- for: T
- where: research/background/topology.md

### almost_rigid_frames
- cite: Holmes-Cerfon, Theran, Gortler, Almost-rigidity of frameworks, Communications on Pure and Applied Mathematics 74 (2021), https://arxiv.org/abs/1908.03802
- says: For bars joined at points, a computable condition gives a radius no length-preserving motion leaves (Theorem I) and a gap before the next placement with equal lengths (Theorem II). Under a slightly stronger condition, crossing needs a stated change e in the vector of squared lengths (Theorem III). For a first-order rigid frame this is about 0.528 s^2/(2 sqrt z), s being the least nonzero singular value of its rigidity matrix with rigid motions removed, z the most bars at a joint (Corollary 3.4). Below it, an uncrossed frame moves at most sqrt(3) e/(2s) (Corollary 3.5).
- read: theorems
- gives: Numbers for how far a stuck linkage drifts when its bars are slightly wrong, and how much error it takes to snap into another state.
- limits: Bars and point joints may cross each other. Contact between solid parts is not treated. Frames that are only prestress stable drift like the square root of the error.
- use: Turn hinge play into an error in each squared bar length. Keep the total below the stated amount, and play cannot carry one state of a linkage into another. Avoid locks that are only prestress stable. Small play can move them far.
- for: T E
- where: research/background/physics.md

### loosen_a_cage
- cite: Rodriguez, Mason, Ferry, From Caging to Grasping, Robotics: Science and Systems VII, 2011, https://roboticsproceedings.org/rss07/p37.html
- says: Points surround a body without holes (a topological ball) so that it cannot escape while they keep their formation. If two points hold it in this way, at least one of two things is true: it stays held while they move but never further apart than now, or while they move but never closer than now (Theorem 1, known before for planar polygons). For n points the same is true of any semialgebraic measure of the formation, if the cage holds while that measure is kept fixed (Theorem 2).
- read: theorems
- gives: A loose cage of this kind can be closed, or else opened, in one direction without ever letting the body go.
- limits: The points move and nothing else blocks the body. One figure shows a cage of three points that cannot close to a grasp without letting go. No clearance is computed.
- use: Two pins on one slider that trap a loose plate. An end stop on the proper side of the slider keeps it trapped for good. The theorem has points, so grow the plate by the pin radius and check that it still has no holes.
- for: T C
- where: research/universal/free_plate.md research/background/precedents.md

### fingers_that_hold
- cite: Markenscoff, Ni, Papadimitriou, The Geometry of Grasping, International Journal of Robotics Research 9(1), 1990, https://doi.org/10.1177/027836499000900102
- says: Point contacts without friction hold a body. In the plane four contacts suffice for every bounded shape with a piecewise smooth edge, except a circle. In space twelve suffice exactly when the body has no rotational symmetry. For bodies without rotational symmetry seven suffice under very general conditions.
- read: abstract
- gives: An upper count of point stops needed to fix a part against all small motions without friction.
- limits: The precise conditions for seven contacts were not checked. Contacts are exact points, so real play needs its own argument.
- use: Count stops in a tray or a lock. A plate with a piecewise smooth edge that is not a circle needs at most four well placed pins to stay fixed in its plane. A round part needs a flat or a key.
- for: bound T
- where: research/background/precedents.md

### pegboard_fixtures
- cite: Brost, Goldberg, A Complete Algorithm for Designing Planar Fixtures Using Modular Components, IEEE Transactions on Robotics and Automation 12(1), 1996, https://goldberg.berkeley.edu/pubs/modular-fixturing-brost-goldberg.pdf
- says: A polygon is to be held on a square grid of holes by three round pegs at grid points and one clamp that slides along a grid line, without friction. The algorithm lists every such fixture that fixes the polygon. Its time is linear in the number of designs found, which is at most polynomial in the number of edges and in the size of the polygon measured in grid steps. It finds a fixture whenever one exists.
- read: abstract and introduction, secondary for the last limit
- gives: A complete search for peg positions that hold a given flat piece.
- limits: Planar only. Parts much smaller than the grid step have none. The paper cites Zhuang, Goldberg and Wong for polygons of any size that no such fixture holds.
- use: A peg board puzzle: lock this plate with three pegs and one slider. The list gives every answer, so a maker can look for a plate with exactly one.
- for: example bound
- where: research/background/search_design.md

### cycle_shadow_leaves
- cite: Pejó, Földvári, Leaves and branch points in the shadows of a cycle, preprint, December 2026, https://arxiv.org/abs/2612.46944
- says: Take a simple closed curve in space whose three coordinate shadows all contain no cycle. If one is a path, another has at least four leaves (Theorem 1.1). If two are paths, the third has at least four leaves (Corollary 1.2). Leaf counts a ≤ b ≤ c, each at least 2 or infinite, occur exactly when they are 3, 3, 3 or c is at least 4 (Theorem 1.3). Finite triples occur for lattice cycles. Every triple of branch point counts occurs except 0, 0, 0 (Corollary 5.2).
- read: theorems
- gives: The exact leaf counts for three tree mazes that guide one closed loop. Lattice loops are listed: 46 and 54 steps with two path shadows, and 28 steps with three leaves in each.
- limits: Only one closed curve is treated. Other positions allowed by the same three mazes are not controlled. The paper of `tree_shadows` has a Theorem 9, printed without proof, that the 46 step loop refutes.
- use: Choose the three flat mazes of a rod cube with one loop. Two can be single corridors without side branches, and the third then needs at least four dead ends.
- for: M limit example
- where: research/universal/hole_free_small.md

### one_way_push
- cite: Coulais, Sounas, Alù, Static non-reciprocity in mechanical metamaterials, Nature 542, 461 to 464 (2017), https://arxiv.org/abs/1704.03305
- says: By the theorem of Maxwell and Betti, in an elastic body whose response is proportional to load, a steady push at A moves B as far as the same push at B moves A, however lopsided the body is. Passing motion better one way needs a lopsided shape and a response that is not proportional. Cast rubber strips do it, most strongly when a push from one end makes the strip snap. For small pushes the difference grows as the square of the force.
- read: main text, not the supplement
- gives: A limit for one-way parts made by gentle bending, and two ingredients that get past it.
- limits: Measured and simulated samples. The strip passes less motion one way. It is not shown to forbid a move, so it is no latch.
- use: Two handles on one soft strip, where the left one moves the right one but hardly the reverse. Use snaps or large rotations, since small bending cannot do it.
- for: limit example
- where: research/background/physics.md

### loose_end_count
- cite: Kane, Lubensky, Topological boundary modes in isostatic lattices, Nature Physics 10, 39 (2014), https://arxiv.org/abs/1308.0554
- says: Points joined by springs, small motions only. In d dimensions, free motions, moves of the whole frame included, minus independent self stresses equals d times the points minus the springs (1). In a repeating frame where the counts match and the inside has no free motion, the same difference for an edge region is a local count plus a whole number set by the repeating pattern (3). A chain of leaning rotors has one free motion. Which end it sits at depends on which way the rotors lean.
- read: theorems, not the proof in the supplement
- gives: Which end of a repeating chain is loose follows from a whole number, so small errors in size do not change it while every lever still leans the same way.
- limits: First order motions of repeating frames. It does not describe how far a real chain moves.
- use: A row of linked levers that feels stiff at one end and loose at the other. Lean all levers the other way to swap the ends.
- for: limit example
- where: research/travel/lever_prior.md research/background/motion.md

### real_elimination_proved
- cite: Vermande, Cylindrical Algebraic Decomposition in Coq/Rocq, CPP 2026, https://doi.org/10.1145/3779031.3779100, and Kosaian, Tan, Platzer, A First Complete Algorithm for Real Quantifier Elimination in Isabelle/HOL, CPP 2023, https://doi.org/10.1145/3573105.3575672
- says: Rocq: for every finite set of polynomials in n variables over a real closed field there is a cylindrical decomposition of the space into cells on which each polynomial keeps its sign. Finitely many sample points then decide whether some point makes all of them positive. Isabelle: an algorithm turns every first-order formula of real arithmetic into an equivalent one without quantifiers, in any number of variables.
- read: abstracts, and the theorem statements in the Rocq code at https://github.com/math-comp/cad
- gives: Checked foundations for every exact question about solids described by polynomials, with turns coded by rational or algebraic coordinates.
- limits: Cost grows doubly exponentially with the number of variables for the decomposition. Neither is meant for large contact problems. Our Lean files have no counterpart.
- use: Settle one small clearance question exactly, such as one turning bar and one stop, where sampling leaves doubt. Keep to two or three variables.
- for: T E
- where: research/background/motion.md research/background/verification.md

### noperthedron_lean
- cite: Reed, Renshaw and others, Noperthedron, Lean 4 proof, 2026, https://github.com/jcreedcmu/Noperthedron, and Murphy, noperts, Lean proofs and printable models, 2026, https://github.com/tom7/noperts
- says: Lean checks the theorem of Steininger and Yurkevich: some convex polyhedron has no straight tunnel through which an equal copy passes. The proof splits pairs of orientations, reduced by symmetry, into boxes, 86,088 in one run. Exact integer arithmetic rules out a tunnel in each box or shows the box is not needed. The second repository proves that the snub cube, the snub dodecahedron, two Catalan solids and a solid with seven vertices have no such tunnel. Every convex polyhedron with at most six vertices has one.
- read: both READMEs, not the proof files
- gives: The best checked example of a claim about every rotation of a real solid, closed by finitely many boxes in exact arithmetic.
- limits: Straight passage without turning on the way. Exact shapes, so no allowance for print error is stated. The READMEs say the proofs are complete, and we did not rebuild them.
- use: Prove that a leaning bar cannot pass a stop the same way: split angles and offsets into boxes, give each box one separating inequality, and let Lean check the list.
- for: T limit example
- where: research/background/rotations.md research/background/verification.md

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

### tree_distortion
- cite: Rabinovich, Raz, Lower bounds on the distortion of embedding finite metric spaces in graphs, Discrete Comput. Geom. 19 (1998) 79-94, https://doi.org/10.1007/PL00009336
- says: A cycle of length g embeds in no tree without stretching some distance by a factor of at least about g/3.
- read: secondary, as quoted in later papers
- gives: The order of growth in `one_reading_ratio`. We found no source for the exact constant.
- use: Cite it beside the exact constant.
- for: A- bound
- where: research/universal/one_dial_review.md

### flat_foldings
- cite: Petrunin, Intrinsic isometries in Euclidean space, https://arxiv.org/abs/1003.5621
- says: Every compact d-dimensional space built from Euclidean pieces has a piecewise linear map to Euclidean d-space that keeps all lengths of paths (Theorem 1.3, Corollary 1.4).
- read: theorems
- gives: The flat folding step of `folded_maps` in every dimension.
- use: Fold any flat reading space into readings on straight dials with the same path lengths.
- for: A- C
- where: research/universal/one_dial_review.md

### orientable_sequences
- cite: Mitchell, Wild, Constructing orientable and negative orientable sequences with asymptotically optimal period, Discrete Applied Mathematics 400, 2027, 150-168, https://doi.org/10.1016/j.dam.2026.12.015, https://arxiv.org/abs/2603.18646
- says: A periodic sequence over k symbols is orientable of order n when each window of n symbols occurs at most once in a period, counting both reading directions. Its period is at most (k^n - k^((n+1)/2))/2 for odd n and (k^n - k^(n/2))/2 for even n (Lemma 5.7). For k at least 3 a recursive construction comes asymptotically close to this bound as n or k grows (Theorems 5.6 and 5.8). With three symbols it gives periods of at least 30, 93 and 303 for n = 4, 5 and 6 (Table 3).
- read: theorems
- gives: Long marked rings on which one short window tells both the place and the way round, with an upper bound they nearly reach for large n or k.
- limits: The window holds n neighbouring marks seen at once. Two symbols need other constructions, and no binary sequence exists for n below 5 (Mitchell and Wild, https://arxiv.org/abs/2108.03069).
- use: Cut three notch depths around a ring and let four neighbouring feelers read it. Thirty stations are told apart even if the ring is put in upside down, so no keyed shaft is needed.
- for: O bound
- where: research/travel/reader_bound.md

### single_track_codes
- cite: Etzion, Optimal Non-Binary Single-Track Gray Code, 2026 preprint, https://arxiv.org/abs/2607.13588 and Dzoba, Optimal single-track Gray codes from Gray-ordered necklaces, 2026 preprint, https://arxiv.org/abs/2610.24758
- says: In a single-track Gray code one symbol changes per step, and all n readers share one cyclic track. With two symbols no such code has all 2^n words unless n = 2. For odd prime n the period is at most 2^n - 2, and this is reached for every odd prime up to 47 (Dzoba, Theorem B). Over p symbols, codes with all words exist for length p^t, t at least 2, when p is 3 or 5. For a larger prime, a suitable code at t = 2 yields all larger t (Etzion).
- read: theorems
- gives: Absolute reading of a turned ring from one groove and n feelers, with one feeler moving per step. For odd primes n up to 47 no such code has more positions.
- limits: Whether every prime reaches 2^n - 2 is open. Dzoba proves it for primes from 7 up if certain ordered necklace lists exist (Theorem A). For 41, 43 and 47 programs checked those lists, not the full codes.
- use: One cam ring with five feelers can show 30 positions, each step moving one pin. One groove replaces five stacked tracks, which saves height in a printed dial.
- for: O bound example
- where: research/background/control.md

### window_ring_maps
- cite: Stelldinger, On de Bruijn Rings and Families of Almost Perfect Maps, J. Combin. Theory Ser. A 214, 2025, 106030, https://doi.org/10.1016/j.jcta.2025.106030, https://arxiv.org/abs/2405.03309
- says: Take k symbols and a pattern that repeats in both directions, with m rows per period, m at least 2. Each window of m rows and n columns, from any starting row, may occur at most once per period. The greatest number of columns in a period is (1/m) Σ μ(m/d) k^(nd) over the divisors d of m, and a construction reaches it (Theorem 1). The windows that occur are exactly those changed by every shorter cyclic shift of their rows. Two symbols and a 2 by 2 window give 6 columns.
- read: theorems
- gives: An exact best size for a round pattern whose patches all differ, for every alphabet and window, with a way to build it.
- limits: The window must span all m rows, and its direction must be known. For square tori that contain every window exactly once, square windows of side 3, 5 and 7 with an even alphabet are still open, as the paper reports.
- use: A bumpy rod slides and turns in a sleeve with m by n feelers, which tell how far it is in and how it is turned. Two heights, two rows and two columns give 12 distinct poses. A straight rod needs n - 1 extra columns.
- for: O bound
- where: research/observation/ring_observer.md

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
- where: research/universal/one_machine.md; research/universal/planar_part.md

### tietze_moves
- cite: Tietze (1908), Über die topologischen Invarianten mehrdimensionaler Mannigfaltigkeiten, Monatshefte für Mathematik und Physik 19, 1-118, https://doi.org/10.1007/BF01736688, and the overview https://en.wikipedia.org/wiki/Tietze_transformations
- says: Two finite presentations give the same group exactly when finitely many moves turn one into the other. A move adds or drops a relation that follows from the others, or a generator together with a relation that defines it.
- gives: The method of rooms_and_pages, which adds a generator for the inverse of each generator and one for each letter of a relation.
- for: A
- where: proofs/RoomsAndPages.lean
- read: secondary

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

### reset_words
- cite: Volkov, Synchronizing automata and the Černý conjecture, LATA 2008, https://nicolas.markey.fr/cnrs/PDF/Papers/lata2008-Vol.pdf
- says: A list of commands that brings every state to one state exists exactly when every pair of states can be merged (Proposition 1). For n states the conjectured worst length is (n-1)^2, and the survey gives (n^3-n)/6 as the best proved bound at its date. Deciding whether a word of a given length exists is NP-hard. It recounts sensor-free part feeders in which fixed obstacles turn every part the same way.
- read: theorem statements
- gives: The pair test and a length bound for blind resets. Commands that only permute the states never merge two of them, so a blind reset needs something that loses information, such as a wall or a fall. Lost commands, as in `BlindTilt`, are not part of these statements.
- use: Run the pair test before looking for a blind reset script.
- for: A cost bound
- where: research/tilt/tilt_corner.md; research/tilt/tilt_beacon.md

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

### blind_counters
- cite: Korsky, Permutations of counters on a table, https://arxiv.org/abs/2112.04965
- says: A player who sees nothing can set n counters modulo m to zero while the table is turned unseen exactly when n = 1, m = 1 or both are powers of the same prime (Theorem 1.1). At least m^n - 1 moves are needed (5.1).
- read: theorems, through a digest
- gives: The exact solvable cases and lengths of one family with hidden state.
- use: A sealed dial puzzle with two or four dials and two, four or eight positions.
- for: B bound example
- where: research/universal/hidden_parts.md

### blind_bartender
- cite: Ehrenborg, Skinner, The blind bartender's problem, J. Combin. Theory Ser. A 70 (1995) 249-266, https://www.ms.uky.edu/~jrge/Papers/BBP.pdf
- says: Finds the fewest glasses a player must touch per round when the table turns under a given group (Theorem 1), and when the player wins without feeling anything (Theorem 2).
- read: theorems
- gives: What touch adds to blind play, as an exact count.
- use: The number of finger holes a sealed puzzle needs.
- for: B O bound
- where: research/universal/hidden_parts.md

### adaptive_synchronizing
- cite: Larsen, Laursen, Srba, Synchronizing strategies under partial observability, CONCUR 2014, https://homes.cs.aau.dk/~srba/files/LLS:CONCUR:14.pdf
- says: Bringing an unknown state to a known one with feedback is NL-complete when every command always works, PSPACE-complete when commands can jam and EXPTIME-complete when they can branch (Theorems 2, 4, 5 and 7). In the first case checking pairs suffices and (n-1)n^2 steps are enough (5). Two different observations suffice for hardness (8).
- read: statements and the proofs of 4 and 5
- gives: The polynomial-space argument used in `hidden_games` for commands that can jam. Reversible commands and whole fibers are left.
- use: Test a hidden-start puzzle whose commands never jam on pairs of states alone. A flag with two colors is enough feedback.
- for: B word bound
- where: research/universal/hidden_start_games.md

### long_blind_words
- cite: Ryzhikov, Careful synchronisation and the diameter of transformation semigroups with few generators, 2025, https://arxiv.org/abs/2506.13962
- says: With three buttons the shortest safe blind reset of n states can need about 4^(n/5) presses (Theorem 2), and with two buttons about 2^(n/3) (Theorem 3).
- read: theorems. The exponents were recovered from extracted text, so check them in the paper.
- gives: Explicit growth with two and three buttons, where `careful_words` allows many.
- use: A blind reset puzzle with two buttons and an exponentially long shortest solution. Its moves merge states, so they need the slots of `research/boards/branch_slots.md`.
- for: B word bound example
- where: research/boards/branch_slots.md

### blind_orienting
- cite: Goldberg, Orienting polygonal parts without sensors, Algorithmica 10 (1993) 201-225, https://doi.org/10.1007/BF01891840
- says: Two parallel jaws squeeze a flat polygonal part. Friction is zero and both jaws touch at the same moment. For every polygon a fixed sequence of squeeze angles brings any unknown start to one orientation, up to the symmetry of its squeeze function (Theorem 2). That always leaves at least two poses 180 degrees apart. The method finds a shortest plan in O(n^2 log n) time, of length O(n^2) (Theorems 1 and 3). The paper reports a later proof by Chen and Ierardi that the length is O(n).
- read: theorems
- gives: A blind way to fix the angle of a loose polygonal part, up to a half turn.
- limits: Only the convex hull matters. The position along the jaws is not fixed. Removing the half turn needs a push before the squeeze (Section 8), and fails for parts with rotational symmetry.
- use: A turning tray with two sliding walls that lines up a loose piece without looking. Add a stop for its position, and make both half-turn poses acceptable.
- for: B bound
- where: research/background/hidden_state.md

### reset_sequences
- cite: Eppstein, Falmagne, Algorithms for media, Discrete Applied Math. 156(8), 2008, https://arxiv.org/abs/cs/0206033
- says: A medium is a system of states and commands whose state graph lies in a hypercube with exact distances. Each command sets one coordinate to one value, or does nothing where that is not possible. For n states and m effective transitions, one fixed list of at most n - 1 commands that brings every state to a chosen state is found in time O(m) (Theorem 1). All distances, with a first step for each pair, take time O(n^2) (Theorem 2).
- read: theorems, and the proof of Theorem 1
- gives: A length bound for the list in the Lean theorem `one_list` (BlindPlay) when every blocked push leaves the state unchanged and the state graph is of this kind.
- limits: The bound counts states, which can be exponentially many in the number of parts. The commands must be reversible and certain.
- use: A closed box of switches with an unknown start. The maker computes the list of pushes that always ends at the exit pose. It can be printed as the solution.
- for: B word bound
- where: research/background/hidden_state.md

### spinning_switches
- cite: Kagey, Spinning Switches on a Wreath Product, J. Combin. Theory Ser. A 200, 2023, 105795, https://doi.org/10.1016/j.jcta.2023.105795, https://arxiv.org/abs/2210.09408
- says: Each place in a set Ω holds a copy of a finite group G. The player changes copies unseen, and a group H moves the places between turns. A blind plan through every state needs at least |G|^|Ω| - 1 moves (Proposition 11). It exists when H is a p-group acting faithfully and |G| is a power of the same p (Theorem 22). For G abelian, H faithful and both nontrivial, this is also necessary (Theorem 23). It exists for two swapped copies of any finite G generated by involutions (Theorem 26).
- read: theorems
- gives: A test for blind solvability when each place holds any finite abelian group, and a sufficient one for some other groups. `blind_counters` treats counters only. The length is a lower bound.
- limits: Which finite wreath products have a plan is open (Open Question 31). If H is a 2-group acting faithfully and G is generated by involutions, a plan is conjectured (Conjecture 32).
- use: Two identical boxes may be swapped unseen. Each has self-inverse moves that are always available and generate its states as a group. Theorem 26 gives a blind solution if the win shows itself. Three two-way switches turned in a ring have none.
- for: B bound limit example
- where: research/universal/hidden_parts.md

### covering_arrays
- cite: Lawrence, Kacker, Lei, Kuhn, Forbes, A Survey of Binary Covering Arrays, Electronic J. Combin. 18(1), 2011, P84, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p84
- says: A list of settings of k two-way switches has strength t when every t switches show all 2^t patterns somewhere in the list. With n settings and strength 2, the largest k is C(n-1, ⌈n/2⌉), a result of several authors (section 3.2.1). One row of zeros and all columns of weight ⌈n/2⌉ on the other rows reach it. For fixed t the least number of settings grows like log k (section 4.3). For t = k - 2 it is exactly ⌊2^k/3⌋ (section 3.2.2).
- read: theorems
- gives: Exact counts of how few settings try every pair of switches. Six settings serve ten switches.
- limits: Two-way switches. Exact sizes for strength 3 and more are known only in special cases. The settings are fixed in advance and no feedback is used.
- use: A puzzle that reacts when two unknown switches stand in an unknown pattern is always triggered by a short fixed list. Use the formula to set the par. Use the same list to test every pair of parts in a printed kit.
- for: B cost bound
- where: research/background/search_design.md

### evasive_legal_sets
- cite: Miller, Evasiveness of Graph Properties and Topological Fixed-Point Theorems, Foundations and Trends in Theoretical Computer Science 7(4), 2013, https://arxiv.org/abs/1306.0110 and Jonsson, Optimal Decision Trees on Simplicial Complexes, Electronic Journal of Combinatorics 12 (2005) R3, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r3
- says: Hidden switches are on or off. A question tests one. Turning a switch off keeps a legal setting legal. Under any plan, at least as many legal settings of i+1 on switches force a test of every switch as the i-th reduced Betti number of the complex of legal settings, over any field (Jonsson, from Forman). For graphs on a prime power number of points, every nontrivial property that ignores labels and survives deleting edges needs all edges tested in the worst case (Kahn, Saks, Sturtevant, in Miller, Theorem 5.1).
- read: theorems
- gives: A hole in the space of legal settings proves that no clever order of tests can always skip one.
- limits: A complex without holes proves nothing here. For graphs on other numbers of points the full claim is a conjecture of Karp. The cost counts tests, not hand moves between them.
- use: Four posts with six covered slots, each with or without a link. Decide whether the links join all four posts. Since 4 is a prime power, every plan meets some filling that forces all six covers open.
- for: B limit bound
- where: research/background/topology.md research/observation/sensor_bounds.md

### wire_identification
- cite: Knuth, The Knowlton-Graham Partition Problem, Journal of Combinatorial Theory A 73 (1996), https://arxiv.org/abs/math/9502237
- says: The ends of n identical wires must be matched through a long cable. Join wires in groups at one end and read the group of each wire at the other. Then join new groups there and read them back at the first end. Group sizes alone can name every wire exactly when n is not 2, 5 or 9 (Graham). The largest group can have m wires exactly when m(m+1)/2 ≤ n ≤ the sum of j⌊m/j⌋ for j from 1 to m (Theorem 1 by Graham, Theorem 2 by Knuth).
- read: theorems
- gives: Two rounds of joining match any number of hidden strands except 2, 5 and 9, with the exact range for the largest group.
- limits: It assumes that each reading shows which wires are joined. It does not count single tests inside a round.
- use: Strings through a closed tube. Clip strings together at one end, tug at the other to find which move together, then do the same in reverse. With 6 strings one trip each way is enough.
- for: B example bound
- where: research/background/information.md research/observation/diagnosis.md

### lock_key_matching
- cite: Mande, Sanyal, Zamaraev, Complexity of learning matchings and half graphs via edge queries, 2025 preprint, https://arxiv.org/abs/2507.03151
- says: Each of n keys fits exactly one of n locks. A test tells only whether one key fits one lock. Exactly n(n-1)/2 tests are needed and enough in the worst case for plans without chance, and random plans that may err with chance 1/3 still need order n^2 (Theorem 1.1). If the locks stand in known size order and a test tells whether a key reaches that size, order n log n tests are needed and enough (Theorem 1.2).
- read: theorems
- gives: The exact price of fits or does not fit, and the gain when a test also shows a direction.
- limits: The key and lock of each test are chosen freely. The authors note that the exact count was known for a very similar setting. Theorem 1.2 has no exact constant.
- use: Six plugs and six blind sockets take 15 tries at worst if a plug only goes in or not. Use sockets that stop a plug by width, in size order, to shorten the search.
- for: B cost bound
- where: research/boards/dock_probe.md

### local_permutation_mastermind
- cite: Subercaseaux, Price of Locality in Permutation Mastermind, FUN 2026, LIPIcs 366, paper 39, https://doi.org/10.4230/LIPIcs.FUN.2026.39, full version https://arxiv.org/abs/2601.19161
- says: A hidden order of n items is sought. Each guess is an order, and the answer is the number of items in the right place. If consecutive guesses differ in at most k places, at least (n^2-3n)/(2k) guesses are needed, and (1+o(1)) n^2 log2(n)/k are enough (Theorem 1). Without that rule order n log n guesses are enough. Deciding whether any order fits all answers is NP-hard when consecutive guesses differ in at most 3 places, and takes randomized polynomial time for 2 (Theorem 4).
- read: theorems
- gives: A price for hand moves in a guessing puzzle where the setting changes only a little between readings.
- limits: The two bounds differ by about a factor of 2 log2(n). Only the number of right places is shown. Other move sets are left as future work.
- use: A tray of sliding pins over a hidden order, with one pointer that counts right pins. If only swaps of two pins are possible, 12 pins need at least 27 readings in the worst case.
- for: B cost bound limit
- where: research/background/information.md research/puzzles/puzzle_dead_ends.md

### fixed_coin_schedules
- cite: Nguyen, Optimal non-adaptive solutions for the counterfeit coin problem, 2015 preprint, https://arxiv.org/abs/1502.04896
- says: One coin of n is odd, and k weighings on a two-pan balance are written down in advance. If it is known to be heavy, the most coins is 3^k. If it may be heavy or light, the most is (3^k-3)/2 when the kind must be told and (3^k-1)/2 when not. One extra genuine coin raises each of these two by 1. Twelve versions are solved. Fixed plans match free plans in all, except that one size fails when the kind is known but the odd coin may be absent.
- read: theorems
- gives: Exact sizes for every usual version, with fixed plans that reach them.
- limits: One odd coin and an honest balance only. The case of 12 coins and 3 weighings is already in our note. The failing size is 3^k-2 coins.
- use: Print the plan as a card that says which tokens go left and right. With 4 weighings, 39 tokens hide one of unknown kind, and the solver must name it and its kind.
- for: B bound example
- where: research/background/information.md

### parallel_scales
- cite: Khovanova, Parallel Weighings of Coins, The Mathematics of Various Entertaining Subjects, 2015, preprint Parallel Weighings at https://arxiv.org/abs/1310.7268
- says: One coin is odd, and k balances can be used at once in each of n rounds. If the odd coin is known to be heavy, the most coins is (2k+1)^n. If it may be heavy or light and no genuine coin is at hand, the most is ((2k+1)^n+1)/2 - k to find it, and one less to find it and tell its kind (Theorem 6). Two coins alone are impossible. With two scales and five rounds the most is 1561 coins (Section 7).
- read: theorems
- gives: The exact gain from tests that run side by side, for every number of scales and rounds.
- limits: All balances are honest and every coin sits in one place per round. Broken or lying scales are not covered.
- use: A tray with two small balances that tip together when it is set down. Two rounds then find one odd token among 11, where one balance needs three rounds.
- for: B bound example
- where: research/background/information.md

### one_liar_exact
- cite: Osthus, Watkinson, A simple solution to Ulam's liar game with one lie, Elemente der Mathematik 63 (2008), https://arxiv.org/abs/0705.1220 and Pelc, Searching games with errors: fifty years of coping with liars, Theoretical Computer Science 270 (2002), https://doi.org/10.1016/S0304-3975(01)00303-6
- says: Find a number from 1 to n by yes or no questions when at most one answer is false. For even n the least number of questions is the least q with n(q+1) ≤ 2^q. For odd n it is the least q with n(q+1) ≤ 2^q - q + 1 (Pelc, quoted as Theorem 1 of the first paper, which gives a short proof for many n only). A plan fixed in advance needs at most one more (Niven, in the survey), first at n = 21.
- read: theorems, secondary for Niven
- gives: The exact price of one wrong reading for every n.
- limits: Any subset may be asked about, which a simple probe may not allow. The error must occur at most once in the whole game.
- use: A box with 16 hidden states and seven probes, one of which may read wrongly. Probes placed by the Hamming code still name the state, and six readings never can. Each probe must split the 16 states in a chosen way.
- for: B T bound
- where: research/background/information.md research/observation/active_probe.md

### pooled_test_cutoff
- cite: Shangguan, Ge, New bounds on the number of tests for disjunct matrices, IEEE Transactions on Information Theory 62(12), 2016, https://arxiv.org/abs/1501.03566 and Scheidweiler, Triesch, Upper and Lower Bounds for Competitive Group Testing, Discrete Applied Mathematics, 2023, https://arxiv.org/abs/2012.02630
- says: A pooled test tells whether a chosen group holds a marked item. Take a fixed plan where, for any item and any d others, some test holds the item and none of the d. If it uses fewer than n tests, it has at least (15+√33)/24 d^2 tests, about 0.86 d^2 (Theorem I.2 of the first). With exactly d marked items and free choice of tests, n-1 single tests are best when n/d ≤ 21/8 (Du and Hwang, in the second). This is conjectured up to n/d = 3.
- read: theorems, secondary for the free plans
- gives: When checking many pins at once cannot save a test.
- limits: The true cutoff for fixed plans is open. It is conjectured to be at least (d+1)^2, and plans of that size exist when d+1 is a prime power. A fixed plan that names up to d marked items need only meet the condition for d-1.
- use: A comb pushed over hidden pins stops if any pin under it is raised. If the number of raised pins is known and at least 8/21 of all, poking them singly is as good. Raise fewer if the comb should help.
- for: B limit bound
- where: research/background/information.md research/observation/sensor_bounds.md

### few_peg_fixed_plans
- cite: Jäger, Drewes, Optimal Strategies for Static Black-Peg AB Game With Two and Three Pegs, Discrete Mathematics, Algorithms and Applications 16(4), online 2023, https://arxiv.org/abs/2210.04652
- says: A secret puts p different colors out of c on p pegs. All questions are placed at once, each a possible secret, and each answer is the number of right pegs. Then one final guess must be right. Counting that guess, the least total is ⌈4c/3⌉-1 for two pegs and c at least 2, and ⌊(3c-1)/2⌋ for three pegs and c at least 4.
- read: theorems
- gives: Exact sizes of fixed question sets that tell all secrets apart.
- limits: Two and three pegs only, and only the count is shown. A plan that waits for answers may need fewer questions.
- use: A lock with three different pins of six depths and a printed sheet of test keys. Seven test keys with their counts fix the secret, and six never do.
- for: B bound example
- where: research/background/information.md research/observation/box_readings.md

### shape_point_probes
- cite: Arkin, Meijer, Mitchell, Rappaport, Skiena, Decision Trees for Geometric Models, International Journal of Computational Geometry and Applications 8(3) (1998), https://doi.org/10.1142/S0218195998000175
- says: One of k known polygons lies hidden in its fixed place. A probe tells whether a chosen point is covered. If no two polygons share boundary and all have a common point, ⌈log2 k⌉ probes always suffice. If either condition is dropped, finding a plan of least worst-case length is NP-complete. A greedy plan is always within a factor ⌈log2 k⌉ of the best.
- read: abstract
- gives: A condition on a set of shapes under which pin probes work as well as any yes or no questions.
- limits: The place and turn of the shape are known in advance. Probes are exact points, so a real pin needs room around each boundary.
- use: Eight flat shapes all cover one common spot, and their outlines cross but never run along each other. Three pokes through a lid name the shape inside, if each poke is chosen after the last answer.
- for: B bound limit
- where: research/observation/active_probe.md research/boards/discriminators.md

### grid_position_codes
- cite: Hudry, Junnila, Lobstein, On Iiro Honkala's contributions to identifying codes, Fundamenta Informaticae 191 (2024), https://arxiv.org/abs/2402.08264
- says: Some cells of an endless square grid hold sensors, and a sensor notes an object in its own or a near cell. The set of noting sensors must name every cell and never be empty. With the four side neighbors as near cells, the least share of sensor cells is exactly 7/20 (Theorem 4.1). With king moves it is 2/9 for reach 1 and 1/(4r) for reach r above 1 (Theorem 4.5).
- read: theorems, in the survey
- gives: The fewest feelers per area that locate one hidden piece in a single reading.
- limits: Endless grids and one object only. A finite tray needs its own count because edges change the neighbor sets.
- use: A closed tray with one hidden magnet and a few needles on the lid. Start from the repeating pattern and repair its edges by a small search.
- for: B O bound
- where: research/observation/box_readings.md research/observation/sensor_bounds.md

### blindfold_game_classes
- cite: Reif, The complexity of two-player games of incomplete information, Journal of Computer and System Sciences 29(2) (1984), https://doi.org/10.1016/0022-0000(84)90034-5
- says: Two players move on positions that are partly private. Deciding the outcome is complete for doubly exponential time for the universal games of this kind that Reif defines. In blindfold games the second player never changes the part of the position that both see. Various blindfold games, as hard as any reasonable game of that kind, are complete for exponential space.
- read: abstract
- gives: Exact classes for two-player hidden position games, with and without visible replies.
- limits: The definitions and the size measure were not read in full. The result concerns his special games, not every board with hidden pieces.
- use: Treat a general solver for two-player boxes with hidden parts as out of reach. Keep the number of hidden states small enough to list, and check each box by that list.
- for: B limit
- where: research/background/games.md research/background/complexity.md

### windows_fix_pattern
- cite: Ding, Liu, Shotgun assembly threshold for lattice labeling model, Probability Theory and Related Fields 187, 2023, https://arxiv.org/abs/2205.01327
- says: Give each cell of a d-dimensional box of side n one of q labels, independently and uniformly. You get all windows of side r without positions. Fix e > 0. With probability tending to 1, for d of at least 2 they determine the pattern if r^d is at least d(1+e) log n / log q, and do not if it is at most d(1-e) log n / log q. For d = 1 the threshold is r = 2 log n / log q. Above it, recovery is polynomial (Theorem 1.1).
- read: theorems
- gives: The size of peephole that is enough to put a picture together from its views. In the plane a window needs about 2 log n / log q cells.
- limits: Random labels and large n. All windows are given, overlaps included. Windows keep their orientation in the theorem. Section 4 sketches the same threshold for turned or mirrored windows, with the pattern then known up to such a move.
- use: To hide a pattern behind a sliding peephole, choose the window below this size when views should stay ambiguous, and above it when the player should be able to work out the map. Check the actual pattern by search.
- for: O bound
- where: research/background/information.md

### part_orienting_words
- cite: Eppstein, Reset sequences for monotonic automata, SIAM J. Comput. 19(3), 1990, https://ics.uci.edu/~eppstein/pubs/Epp-SJC-90.pdf
- says: A part has n poses, and each of k tilts sends every pose to a known pose and keeps their cyclic order. A shortest list of tilts that brings a given set of possible poses to one pose, if any exists, is found in O(kn^2) time (Theorem 1). Its length is at most n^2 - 2n + 1 (Theorem 2). Two tilts reach that length for every n when all poses are possible (Theorem 3). Without the order condition, asking for a list of at most m tilts is NP-complete (Theorem 8).
- read: theorems
- gives: An exact worst length and a fast exact solver for bringing one unseen turned part home blind.
- limits: Every tilt must have a certain, known outcome. Nothing is said about finding a shape with a wanted table of tilts.
- use: A closed tray with one unseen block. Compute its table of tilts, run the solver, and keep blocks whose shortest blind solution is long. The two tilts of Theorem 3 are a target for a shape search.
- for: B word bound example
- where: research/background/hidden_state.md

### unseen_evader
- cite: Britnell, Wildon, Finding a princess in a palace: a pursuit-evasion problem, Electronic J. Combin. 20(1), 2013, P25, https://arxiv.org/abs/1204.5490
- says: An unseen evader moves to a neighbouring room every night. The searcher checks one room a day. On a finite connected graph a catch can be guaranteed exactly when the graph is a tree without the spider of three legs of three edges (Theorem 1). Let m be the number of rooms left after repeatedly removing leaves next to a room with at least three neighbours. For m at least 3 the worst case is exactly 2m - 4 days (Theorem 5). Seventeen rooms in a row take 30.
- read: full
- gives: An exact shortest solution for a one-line rule, and the smallest tree on which it is impossible.
- limits: One room a day. The least number of rooms searched at once is NP-hard to find even on bipartite graphs (Ben-Ameur, Gahlawat, Maddaloni, https://arxiv.org/abs/2502.15982, Theorem 4.3).
- use: A board of holes with a marker in every room she could be in. Each turn clears one hole and then spreads the markers. This makes a visible solitaire with a proved shortest solution. The ten-room spider is the impossible board.
- for: B cost bound limit example
- where: research/background/games.md

### two_pebbles_maze
- cite: Blum, Kozen, On the power of the compass (or, why mazes are easier to search than graphs), FOCS 1978, https://www2.eecs.berkeley.edu/Pubs/TechRpts/1978/28401.html
- says: A walker with fixed finite memory who always knows north must visit every open cell of any finite grid maze. Two markers that can be dropped and picked up are enough. So are two walkers, or one walker with a counter (Theorem 3.1 and its corollaries). Without the compass, even three walkers together cannot search every finite planar graph of degree three (Theorem 6.1).
- read: theorems
- gives: The price in markers of exploring an unknown flat maze. It is exact, since one marker is not enough (Hoffmann, FCT 1981, https://link.springer.com/chapter/10.1007/3-540-10854-8_47, read as an abstract).
- limits: Flat grid mazes with a compass. General graphs on n vertices need more: with constant memory, O(log log n) markers are enough and that order is needed (Disser, Hackfeld, Klimm, https://arxiv.org/abs/1805.03476, Corollaries 9 and 25).
- use: A covered maze probed by a stylus, with two pegs to leave behind. One fixed routine works for every flat insert, so inserts can be swapped freely. With one peg, no routine works for all.
- for: B O bound limit
- where: research/observation/active_probe.md

### one_word_all_mazes
- cite: Funke, Nusser, Storandt, The Simultaneous Maze Solving Problem, AAAI 2017, https://ojs.aaai.org/index.php/AAAI/article/view/10656
- says: One list of steps up, down, left and right visits the bottom right cell of every solvable n by m grid maze from the top left, where a step into a wall does nothing. A list of length O((nm)^3) exists (Theorem 6), and about nm/2 steps are needed. For a given set of mazes, asking for k steps is NP-complete. Shortest lengths by search are 3 for 2 by 2, 11 for 3 by 3 and 17 for 3 by 4. For 4 by 4 it lies between 27 and 29.
- read: full
- gives: One list beats every arrangement of hidden walls, with exact values for small boards.
- limits: The walker may pass through the goal and leave it. Theorem 5 gives a list that ends there, with no good length. The complexity for all mazes of one size is open.
- use: A 3 by 3 tray with swappable wall cards. The challenge is one list of eleven steps that beats all 51 solvable mazes. A smaller stack makes an easier round.
- for: B word bound example
- where: research/background/hidden_state.md

### box_without_reset
- cite: Rivest, Schapire, Inference of finite automata using homing sequences, STOC 1989, https://people.csail.mit.edu/rivest/pubs/RS89.pdf
- says: A closed machine has n states, no two behave alike, and each can be reached from every other. Some fixed list of at most n^2 inputs always tells from its outputs which state the machine ended in. A learner who is given a counterexample to each wrong model finds the machine with probability at least 1 - d, without restarting it, in time polynomial in n, the number of inputs, the longest counterexample and 1/d (Theorem 1). If every input permutes the states, no counterexamples are needed (Theorems 3 and 4).
- read: theorems, in the extended abstract
- gives: A reversible closed box can be worked out from outside by play alone, with high probability.
- limits: Polynomial, not short. Without reversibility or counterexamples it can take exponential time (Angluin, cited there).
- use: A closed box with one window whose knobs all act reversibly. The player draws the whole map from outside. No start button or hint card is needed in principle, but keep n very small.
- for: B O bound
- where: research/observation/diagnosis.md

### adaptive_identification
- cite: Lee, Yannakakis, Testing finite-state machines: state identification and verification, IEEE Trans. Comput. 43(3), 1994, https://doi.org/10.1109/12.272431
- says: A known machine with n states starts in an unknown one. Whether a fixed list of inputs reveals the starting state is PSPACE-complete, and such a list can have to be exponentially long. If each input may depend on the outputs so far, existence is decided in polynomial time, and a strategy of at most n(n-1)/2 inputs is built whenever one exists. That length is best possible. Whether a fixed list tells one given state from all others is PSPACE-complete.
- read: abstract, and secondary for the exponential length
- gives: An exact worst length for finding where a hidden part started, and a sharp gap between watching and not watching.
- limits: Some machines have no strategy, since an input can merge two states before they are told apart. The machine must be known and its moves certain.
- use: Grade a hidden start puzzle by the longest branch of its adaptive strategy. In a hard mode the player writes down all moves before looking.
- for: B O bound limit
- where: research/boards/context_models.md

### cerny_bound
- cite: Szykuła, Synchronizing Automata: Open Problems, EPTCS 451, 2026, https://arxiv.org/abs/2608.24245
- says: A survey of words that bring every state of a finite machine to one state. Černý conjectured that (n-1)^2 letters are enough whenever such a word exists. This is open. His own machines with two letters need that many for every n. The best proved bound is 0.1654 n^3 + o(n^3), by Shitov. Merging one chosen pair needs at most n(n-1)/2 letters, which is tight. Whether a word exists is decided in time of order n^2 per letter. For a chosen subset of states the question is PSPACE-complete.
- read: theorems
- gives: The state of the question for blind resets that must work from every start, and a family with two moves that needs (n-1)^2.
- limits: Every command must be allowed in every state. For blocked commands see `careful_words` and `long_blind_words`.
- use: Build Černý's family as a ring of n stops with one turn and one merge. Its shortest blind solution is (n-1)^2 moves, so the number of stops sets the length.
- for: B word bound example
- where: research/boards/branch_slots.md

### card_proof_of_moves
- cite: Ruangwises, Physical Zero-Knowledge Proof for Ball Sort Puzzle, CiE 2023, https://arxiv.org/abs/2302.07251
- says: With face-down cards and two kinds of shuffle, a person proves that they know a solution with t moves for a ball sort puzzle and reveals nothing else about it. Each move is checked as legal without showing the colour or the bins. Someone with a solution always passes, someone without one always fails, and nothing leaks (Lemmas 1 to 3). For n colours, h balls of each and m empty bins it uses order hn(n + m) cards.
- read: full
- gives: A check of legal moves on hidden positions with plain cards. For a filled grid, three cards per cell catch a false Sudoku solution with probability at least 8/9 (Gradwohl, Naor, Pinkas, Rothblum, 2009, https://doi.org/10.1007/s00224-008-9119-9, Protocol 3).
- limits: The number of moves is revealed. It is slow by hand and needs honest shuffles.
- use: A two-player challenge in which the maker proves that a start is solvable without giving the route away. The cyclic shuffle of whole columns could be a closed turning drum.
- for: O example
- where: research/background/verification.md

### mastermind_linear
- cite: Martinsson, Su, Mastermind with a linear number of queries, Combin. Probab. Comput. 33(2), 2024, https://arxiv.org/abs/2011.05921
- says: With n positions and n colours, and only the number of exact matches reported, a randomized strategy finds the code in O(n) guesses with high probability and in polynomial time. This is best up to a constant (Theorem 1.1). For k colours the randomized order is n log k / log n + k with exact matches only, and n log k / log n + k/n when misplaced colours are reported too (Theorem 1.2).
- read: theorems
- gives: How many readings of a single count a hidden setting costs, up to a constant.
- limits: Orders of growth for strategies that use chance. The authors expect the same without chance but do not prove it. No exact counts for small boards.
- use: A lock whose bar drops by the number of correct dials. With n dials of n marks the trials needed grow in proportion to n. Check first that turning one dial at a time does not win (`research/puzzles/puzzle_dead_ends.md`).
- for: B O cost bound
- where: research/background/information.md

### battleship_misses
- cite: Crombez, da Fonseca, Gerard, Efficient Algorithms for Battleship, FUN 2021, https://arxiv.org/abs/2004.07354
- says: A ship of n cells and known shape lies shifted, not turned, on a grid. One cell has been hit, and it is unknown which. In the worst case n - 1 misses are always enough to find it. They are needed if no offset between two cells occurs twice (Theorem 1). O(log n) misses are enough for a connected shape whose rows and columns are unbroken (Theorem 4), and O(log log n) for all the grid points of a convex region (Theorem 10).
- read: theorems
- gives: The shape of a hidden part alone can decide how hard it is to locate by touch.
- limits: One part, shifts only, and a free first hit. Theorem 1 says polyomino, but a connected shape with no repeated offset has at most three cells. Larger examples are scattered cells.
- use: A covered plate with n raised spots and a probe pin. Scattered spots with no repeated offset make a hard round. A solid convex patch of the same size makes an easy one.
- for: B O cost bound example
- where: research/observation/active_probe.md

### hats_one_way
- cite: Lietz, Winkel, Infinite Hat Problems and Large Cardinals, 2024 (preprint), https://arxiv.org/abs/2411.06002
- says: Each player wears a hat in one of k colors, looks at finitely many other hats, then names one color. All win if at least one player names the own color. With n players a sure plan exists exactly when k is at most n. With infinitely many players it exists exactly when k is finite (Theorem A). If sight runs one way along a partial order, no plan is sure for two or more colors, even with infinitely many players (Theorem B).
- read: theorems, and the proof of Theorem B for finitely many guesses
- gives: With one guess each, one way sight never makes a right guess certain, at any size. Mutual sight makes one certain when there are at least as many players as colors.
- limits: Players may choose whom to look at, and nobody hears another guess. If each may list any finite number of colors, the answer for infinitely many players and colors depends on large cardinals.
- use: Make n viewing slots and n colors, with each slot seeing all others, so one guess is always right. A line that only looks forward fails, since some setting defeats every plan.
- for: B limit
- where: research/background/information.md

### tomography_ghosts
- cite: Hajdu, Tijdeman, Algebraic aspects of discrete tomography, J. reine angew. Math. 534 (2001) 119-128, author copy https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf
- says: Numbers stand on an m by n grid. Sums are read along all lines in finitely many coprime directions (a, b), a ≥ 0. Let M be the sum of the a and N the sum of the |b|, with M < m and N < n. The fillings with all sums zero are exactly the combinations of (m - M)(n - N) shifted copies of one fixed pattern (Theorem 1). Values on one suitable block of that size are free and force the rest (Corollary 1).
- read: theorems
- gives: The exact freedom left by line readings. If M is at least m or N at least n, nothing is left and the sums fix the filling, as the divisibility lemma implies.
- limits: Cells hold integers or field elements. With only 0 and 1 allowed fewer fillings remain, and uniqueness can hold earlier.
- use: Choose the sight lines of a hidden number plate so that the sums alone fix it, or so that revealing a known number of chosen cells completes it.
- for: B C bound
- where: research/background/information.md

### xray_directions
- cite: Gritzmann, On the reconstruction of finite lattice sets from their X-rays, DGCI 1997, https://doi.org/10.1007/BFb0024827, and Gardner, Gritzmann, Discrete tomography: determination of finite sets by X-rays, Trans. AMS 349 (1997) 2271-2295, https://doi.org/10.1090/S0002-9947-97-01741-8
- says: An X-ray counts the points of a finite lattice set on each line in one direction. Convex lattice sets in the plane are determined by certain four directions, such as (1,0), (1,1), (1,2), (1,5), and by any seven nonparallel lattice directions. General sets are determined by two X-rays if the second direction is chosen after seeing the first. For any three or more fixed directions it is NP-complete to decide whether a set exists, or whether a given one has a rival. For two directions both are polynomial.
- read: secondary, results as stated in the 1997 survey, which cites other work for the hardness
- gives: A sharp change between two and three directions, and a fixed list of four readings that is enough for convex shapes.
- limits: Convex means equal to the lattice points of its convex hull. The adaptive second direction can be very steep.
- use: A hidden convex set of pegs, with the number of pegs on each line printed along four fixed directions. These counts identify it, whatever its size.
- for: B O limit
- where: research/background/information.md

### visual_secret_sharing
- cite: Naor, Shamir, Visual cryptography, EUROCRYPT 1994, https://doi.org/10.1007/BFb0053419
- says: A black and white picture is split over n transparent sheets. Stacking any k of them shows the picture, and fewer than k give no information about it. Each picture point becomes m small cells, and stacking can only add black. Schemes exist for all k and n. For k = n, m = 2^(k-1) cells are enough, with contrast 1/2^(k-1), and both values are best possible (Theorem 4).
- read: theorems
- gives: Perfect hiding by stacking alone, with the exact price in cells per point when all sheets are needed.
- limits: The stacked picture is grey and noisy. Secrecy needs fresh random choices for every point and correct alignment.
- use: Two perforated plates, each random to look at. Stacked in the right position they show the goal picture, with two cells per point.
- for: B O cost
- where: research/puzzles/overlays.md

### one_sided_memory
- cite: Lindeman, Jalowiec, Keim, Generalizing multiple memories from a single drive: the hysteron latch, Science Advances 11, eadr5933 (2025), https://arxiv.org/abs/2306.07177
- says: Parts with return memory that are always pushed from zero and let back to zero remember only the largest push. Two parts that hinder each other, with thresholds that satisfy the listed inequalities (Eq. 2 and supplement), can also keep a later and smaller push. In simulation such pairs appear to cause most of the effect in groups of up to nine parts, and many different pairs together hold a falling list of pushes.
- read: main text and part of the supplement
- gives: A two-part memory that tells the latest push from the deepest one when the knob can only be pushed.
- limits: Simulated, not built. Several pushes are shown to be kept only when each is smaller than the one before.
- use: A push-only dial with two hidden hindering snaps. The solver finds the last setting by pushing slowly and feeling where the response changes.
- for: O limit example
- where: research/background/hidden_state.md research/background/physics.md

## Readings of surfaces by hidden bodies

### transverse_maps
- cite: del Pino, Shin, Microflexiblity and local integrability of horizontal curves, https://arxiv.org/abs/2009.14518 and Bhowmick, The h-principle for maps transverse to bracket-generating distributions, Pacific J. Math. 330 (2024), https://arxiv.org/abs/2205.04323
- says: In enough dimensions a map transverse to a bracket-generating plane field exists as soon as its formal version does, near any given map (Theorem 3 of the first, Theorems 4.1 and 4.3 of the second).
- read: theorems
- gives: Turns the search for surfaces that bodies can follow into a question about vector bundles. Whether its conditions hold for our plane fields needs a written proof.
- use: The proposed proof that two free bodies read every closed orientable 3-manifold, see the open questions.
- for: B example
- where: research/universal/tracking_fibers.md

### transverse_knots
- cite: Martínez-Aguinaga, del Pino, Classification of tangent and transverse knots in bracket-generating distributions, https://arxiv.org/abs/2210.00582
- says: In dimension at least four, transverse and horizontal knots are classified by smooth and formal data (Theorems 1.4 and 1.8).
- read: theorems
- gives: The main step of Theorem 5 in the note when the group has dimension at least four.
- use: Shorten that proof by citation.
- for: B
- where: research/universal/tracking_fibers.md

### three_manifold_framings
- cite: Bais, Zuddas, On Stiefel's parallelizability of 3-manifolds, https://arxiv.org/abs/2207.12881
- says: Every closed orientable 3-manifold has three independent tangent fields.
- read: abstract
- gives: The bundle condition in dimension three.
- for: B example
- where: research/universal/tracking_fibers.md

### sphere_tangent_fibrations
- cite: Milnor, Spanier, Two remarks on fiber homotopy type, Pacific J. Math. 10 (1960) 585-590, https://msp.org/pjm/1960/10-2/pjm-v10-n2-p17-p.pdf
- says: The sphere bundle of tangent directions of the n-sphere is a product up to fiber homotopy only for n = 1, 3 and 7.
- read: theorem
- gives: A possible strengthening of `euler_obstruction` to odd spheres when the pose bundle has a section.
- use: See the open questions.
- for: B limit
- where: research/universal/tracking_fibers.md

### evaluation_euler
- cite: Gottlieb, Fibre bundles and the Euler characteristic, J. Differential Geom. 10 (1975) 39-48, https://doi.org/10.4310/jdg/1214432674
- says: The Euler characteristic of a closed manifold annihilates the map in cohomology that comes from evaluating a group action at a point.
- read: secondary
- gives: An earlier relative of `euler_obstruction`.
- use: Cite it in section 9 of the note after reading it.
- for: B limit
- where: research/universal/tracking_fibers.md

### immersion_dimension
- cite: Cohen, The immersion conjecture for differentiable manifolds, Ann. of Math. 122 (1985) 237-328, as stated in Davis and Wilson, https://arxiv.org/abs/2011.00974
- says: Every closed d-manifold immerses in Euclidean space of dimension 2d minus the number of ones in the binary form of d.
- read: secondary
- gives: Fewer dimensions than 2d-1 in `surface_readings` for most d.
- use: Replace 2d-1 by the sharper number when the argument of Theorem 4(a) is rewritten.
- for: B example
- where: research/universal/tracking_fibers.md

## Words, permutations and losses

### universal_sequences
- cite: Galvin, Generating countable sets of permutations, J. London Math. Soc. 51 (1995) 230-242, https://doi.org/10.1112/jlms/51.2.230 and Hyde, Jonušas, Mitchell, Péresse, Sets of universal sequences for the symmetric group and analogous semigroups, Proc. AMS 2020, https://arxiv.org/abs/1803.01377
- says: One fixed infinite list of words in a and b takes any prescribed list of permutations of an infinite set as its values for suitable a and b.
- read: introduction and Theorem 2.1 of the second. The first is secondary.
- gives: The infinite-set form of `power_tape`. Finite hosts with a slot count, periodic tables, one power formula and restored slots are ours.
- use: Cite it first in `power_tape`. The version for partial bijections suggests reading a list of partial moves with two command names.
- for: word
- where: research/words/power_tape.md

### virtual_haken
- cite: Agol, The virtual Haken conjecture, Doc. Math. 18 (2013), https://arxiv.org/abs/1204.2810
- says: A hyperbolic group acting properly and cocompactly on a CAT(0) cube complex has a finite-index subgroup that acts specially (Theorem 1.1). It is then linear and residually finite (Corollary 1.2).
- read: theorems
- gives: A way from an infinite negatively curved host to a finite permutation host. A square complex of this kind is built in `one_pass_every_group`, which turns it into a finite kit without a bound on its size.
- use: Build a square complex without flat planes, then quote this theorem to get a finite host.
- for: word
- where: research/words/pass_gap.md; research/words/every_group.md

### improper_actions
- cite: Groves, Manning, Hyperbolic groups acting improperly, https://arxiv.org/abs/1808.02325
- says: The conclusion of `virtual_haken` holds for cocompact actions whose cell stabilizers are quasiconvex and virtually special (Theorem D).
- read: theorem
- gives: Drops the condition that the action is proper.
- use: Allows infinite cyclic control groups as stabilizers.
- for: word
- where: research/words/power_relations.md

### special_quotients
- cite: Agol, Groves, Manning, An alternate proof of Wise's malnormal special quotient theorem, https://arxiv.org/abs/1405.0726 and Lubotzky, Manning, Wilton, Generalized triangle groups, expanders, and a problem of Agol and Wise, https://arxiv.org/abs/1702.08200
- says: Adding deep enough relations to a virtually special hyperbolic group keeps it so (Corollary 2.8 of the first). Long relations alone do not guarantee this (second paper).
- read: theorems
- gives: Our statement for prefixes of `power_tape` covers every normal subgroup of finite index and is stronger for those words.
- use: A fallback when deep kernels are enough. Never claim a finite host from hyperbolicity alone.
- for: word limit
- where: research/words/power_tape.md

### cep_words
- cite: Sapir, Residual properties of 1-relator groups, https://arxiv.org/abs/1001.2829, Theorem 3.2, after Olshanskii 1995
- says: Two-letter words with small overlaps, C'(1/12), generate a free subgroup in which every normal subgroup comes from the whole group.
- read: theorem
- gives: Free subgroups of this kind were known. Our power words have long common blocks and do not meet the condition.
- use: A second source of universal words when no common exponent is needed.
- for: word
- where: research/words/power_tape.md

### universal_profinite
- cite: Lubotzky, Wilson, An embedding theorem for profinite groups, Arch. Math. 42 (1984) 397-399, https://doi.org/10.1007/BF01190687 and Reid, On a construction of A. Lucchini, https://arxiv.org/abs/1106.4423
- says: One pro-p group with two generators contains every countably based pro-p group. One profinite group with two generators contains every countably based profinite group.
- read: theorem for Reid, and for a restatement of the first in https://arxiv.org/abs/math/9802092. The 1984 paper is secondary.
- gives: The existence of one host for all groups. That one formula takes prescribed values in it is ours.
- use: Credit it in `power_range` and `power_prime`.
- for: word
- where: research/words/power_prime.md

### power_word_maps
- cite: Guralnick, Liebeck, O'Brien, Shalev, Tiep, Surjective word maps and Burnside's p^a q^b theorem, Invent. Math. 2018, https://arxiv.org/abs/1505.00718
- says: When N has at most two prime factors, every element of a finite nonabelian simple group is a product of two N-th powers (Theorem 1).
- read: theorem
- gives: Related to `pass_gap` alone. There the two elements are fixed and the exponent varies.
- use: Single addresses are always met in a simple host, so a search has to test several at once.
- for: word
- where: research/words/pass_gap.md

### constant_words
- cite: Schneider, Thom, Word maps with constants on symmetric groups, https://arxiv.org/abs/2206.11956 and Horváth, Nehaniv, Length of polynomials over finite groups, J. Comput. Syst. Sci. 2015, https://doi.org/10.1016/j.jcss.2015.05.002
- says: A finite nonabelian group is simple exactly when every map of it to itself is a word with constants, of bounded length (Theorem 2 of the first). Over a fixed nilpotent group such words stay short and express less (Theorem 12 of the second).
- read: theorems
- gives: The general reason why the 60 rotations of the icosahedron can compute.
- use: Write any finite table as one fixed script over those 60 rotations. The display of a hidden-setting puzzle then changes only at the end.
- for: B O word cost
- where: research/words/finite_scans.md

### temporal_menger
- cite: Mertzios, Michail, Spirakis, Temporal network optimization subject to connectivity constraints, https://arxiv.org/abs/1502.04382
- says: In a network whose links are open at given times, the largest number of independent journeys from s to v equals the fewest departure times whose loss separates them (Theorem 3).
- read: start of the proof
- gives: The nearest relative of the extraction theorem behind `spoke_faults`. That theorem treats a whole subspace under ordered averaging moves.
- use: A fast robustness test for schedules that carry one token.
- for: word bound
- where: research/puzzles/hand_spokes.md

### static_network_codes
- cite: Koetter, Médard, An algebraic approach to network coding, IEEE/ACM Trans. Netw. 2003, https://www.mit.edu/~medard/01019253.pdf
- says: For one sender and many receivers one fixed linear code works under every set of failures that leaves the task possible (Theorem 7).
- read: theorem
- gives: The opposite direction to `spoke_faults`.
- use: Look for one gear assignment that survives the loss of any one wheel. Test a small case first.
- for: T bound
- where: research/puzzles/hand_spokes.md

### cycle_gives_everything
- cite: Jones, Primitive permutation groups containing a cycle, https://arxiv.org/abs/1209.5169
- says: If the moves preserve no grouping of the n pieces and some sequence moves one cycle while three or more pieces stay fixed, then every even order can be reached (Corollary 1.3). Theorem 1.2 lists the exceptions with fewer fixed pieces.
- read: theorems
- gives: A quick proof that a turning or sliding puzzle reaches everything, without a group program.
- use: Test a generator for block systems, find one such cycle, and the position count follows from parity.
- for: M word
- where: research/background/algebra.md

### group_diameters
- cite: Eberhard, Maini, Sabatini, Tracey, Diameter bounds for arbitrary finite groups, https://arxiv.org/abs/2604.15303
- says: For a soluble group acting transitively on n pieces, every position is within n to the fifth moves, whatever generators are chosen (Theorem 1.7). A polynomial bound for all transitive groups holds exactly if it holds for the alternating groups and for the simple classical groups (Corollary 1.5).
- read: theorems
- gives: Puzzles with a soluble group that can carry any piece to any place never have exponentially long shortest solutions in the number of pieces.
- use: For exponential length use restricted moves or one-way parts. Free buttons with such a group cannot give it.
- for: bound word limit
- where: research/background/algebra.md

### projective_plane_puzzle
- cite: Conway, Elkies, Martin, The Mathieu group M12 and its pseudogroup extension M13, https://arxiv.org/abs/math/0508630
- says: Twelve counters and one hole on the 13 points of the projective plane of order 3. Each move fills the hole and swaps two more counters on the same line. Returning the hole to its place gives exactly the Mathieu group M12.
- read: abstract
- gives: A puzzle with a small, rare and highly symmetric set of positions.
- use: Look for a printed form of the swap along a line of four points.
- for: example word
- where: research/background/algebra.md

### picture_hanging
- cite: Demaine, Demaine, Minsky, Mitchell, Rivest, Pătraşcu, Picture-Hanging Puzzles, Theory of Computing Systems 54, 2014, https://arxiv.org/abs/1203.3602; Wästlund, Faulty Picture-Hanging Improved, preprint, 2021, https://arxiv.org/abs/2102.00984
- says: A cord on n nails is a word in a free group, and pulling a nail deletes a letter. Every monotone release rule is realized, if pulling all nails releases the picture (Theorem 3). Circuits of logarithmic depth give polynomial length. Almost all monotone rules need length of order at least 2^n/(√n log n) (Theorem 6). It is NP-complete to decide whether some k nails release a given picture (Theorem 8). Release by any k of n can be done with length O(n^c) with c about 7.004 (Theorem 4, second paper).
- read: theorems
- gives: A compiler from monotone logic into one cord, with size bounds.
- limits: Only monotone rules in the ideal model. Wästlund notes that a stiff wire that cannot pass itself may hold although its word is trivial. Friction is ignored.
- use: One cord and removable pegs as a lock whose opening sets are any chosen monotone rule. Keep to rules with shallow formulas.
- for: word bound limit
- where: research/words/hand_gap.md research/words/rope_station.md

### shortest_hangings
- cite: Gartside, Greenwood, Brunnian Links, Fundamenta Mathematicae 193, 2007, https://doi.org/10.4064/fm193-3-3; Verhoeff, The k-out-of-n Picture-Hanging Puzzle: Shorter Solutions for Small k and n-k, preprint, 2026, https://arxiv.org/abs/2605.27617
- says: Consider nontrivial words in n letters that cancel when any one letter is deleted. For n = 2^m + k with k < 2^m the shortest has length exactly 2^m(3k + 2^m), which is n² at powers of two (Theorem 7, first paper). Every shortest word is built from nested commutators (Theorem 8). If the cord must fall when any n − 1 nails are pulled but not with fewer, the minimum is 2n (Proposition 2, second paper).
- read: theorems
- gives: Exact shortest cords for the release by any one nail, and the full list of their forms.
- limits: Exact lengths for release by any k nails are open in general. The second paper finds 16 for any two of four by exhaustive search. Word length counts windings, not rope or hand travel.
- use: The four-nail cord with 16 windings is a shortest one and can be printed as a thread card. The exact count proves that no shorter card does the same.
- for: bound word cost
- where: research/words/hand_gap.md research/words/peg_orders.md

### region_switch_knots
- cite: Shimizu, Region Crossing Change Is an Unknotting Operation, Journal of the Mathematical Society of Japan 66, 2014, https://arxiv.org/abs/1011.6304
- says: Pressing a region of a knot diagram swaps over and under at every crossing on its border. On a diagram with one component any single crossing can be swapped alone by pressing a suitable set of regions (Theorem 1.1). So every knot diagram can be turned into an unknotted one (Corollary 1.2). Each knot with crossing number c has a diagram with c crossings that needs at most c/2 + 1 presses (Theorem 1.4).
- read: theorems
- gives: A light switching puzzle on a knot drawing in which every setting of the crossings can be reached.
- limits: The single crossing result is for knots, not for all links. Presses do not model a motion of rope.
- use: A flat plate with one two-sided tile per crossing and one button per region. Every start has a solution, and linear algebra over two values finds it.
- for: example cost
- where: research/background/algebra.md research/background/topology.md

### line_pushes
- cite: Akitaya, Loffler, Viglietta, Pushing blocks by sweeping lines, FUN 2022, https://arxiv.org/abs/2202.12045
- says: A straight bar pushes the outermost row or column of unit tokens one step in, with all they push. Pushes on compact arrangements can be undone (Corollary 2). Core tokens never move relative to each other (Observation 12). The others get no permutation if the bounding box is full, one cycle if one cell is empty, Alt(5) for 6 tokens and 2 empty cells, and otherwise all even ones (Theorem 18). Every sparse arrangement of ab tokens, no two in a line, can fill an a by b box exactly when a or b is at most 2, or a = b = 3 (Theorem 8).
- read: theorems, in the arXiv version
- gives: A full account of which rearrangements four pushing walls can make. All are even (Theorem 11).
- limits: Unit square tokens without fixed posts. How hard it is to decide whether a sparse arrangement reaches a given compact shape is open.
- use: A tray with four sliding bars and numbered tiles. In the general case two tiles of one color outside the core remove the parity trap, and all different tiles set it.
- for: O example limit
- where: research/background/reconfiguration.md

### same_orders_meet
- cite: Pelc, Yadav, Using Time to Break Symmetry: Universal Deterministic Anonymous Rendezvous, SPAA 2019, 85 to 92, theorem numbers from the preprint https://arxiv.org/abs/1810.03120
- says: Two identical walkers start at different places of a connected graph where only the exits at each place are numbered. Both follow one fixed program in equal steps without communicating. If the starts look different in the graph, they can always meet. If they look alike, they can meet exactly when one begins at least s steps later. Here s is the least distance the two can reach by following the same exit sequence (Corollary 3.1). One program serves all solvable cases, but it needs time exponential in the starting distance on some graphs (Theorem 4.1).
- read: theorems
- gives: An exact test for when equal instructions can bring two pieces together.
- limits: Meeting means being at one place at the same step. Passing inside an edge does not count. The walkers may remember any amount.
- use: Drive two pieces by one control from starts that look alike. They can meet only with a head start of at least s steps, so the puzzle is to find s and then the word.
- for: word limit example
- where: research/background/games.md

### one_spare_part
- cite: Bridoux, Castillo-Ramirez, Gadouleau, Complete simulation of automata networks, Journal of Computer and System Sciences 109, 2020, 1-21, https://arxiv.org/abs/1504.00169
- says: Each of m dials with q places has one fixed rule, which sets it from the state of all dials. The only choice is which dial to update next. With m = n no rules produce every map of the settings of n dials (Corollary 1). With m = n+1 some do, for all n and all q from 2 on (Theorem 2). Performing any sequence of maps in turn needs at least 2n dials (Theorem 6). Then 2n+2 suffice for q above 2, and 2n+3 for q = 2 (Theorem 7).
- read: theorems
- gives: The exact price, one extra dial, of a control panel with one button per dial that can do everything.
- limits: Most maps lose information, so parts whose moves can be undone cannot do them. For rearrangements alone, n dials with one reversible rule each suffice when n is at least 2, except for two dials with two places (cited there).
- use: A row of three or more dials with one key each, where a key rearranges its dial in a way the other dials fix. With suitable rules every rearrangement of the settings is some order of key presses.
- for: M bound cost
- where: research/puzzles/hand_switch.md research/background/algebra.md

### no_spare_part
- cite: Burckel, Gioan, Thomé, Computation with no memory, and rearrangeable multicast networks, DMTCS 16(1), 2014, https://arxiv.org/abs/1310.5380 and Cameron, Fairbairn, Gadouleau, Computing in matrix groups without memory, Chicago J. Theoretical Computer Science, 2014, article 8, https://arxiv.org/abs/1310.6009
- says: Every rearrangement of the settings of n dials is a product of 2n-1 steps, each changing one dial by a rule that reads the others. The dials are used in the order 1 to n and back to 1 (Theorem 3). Any map at all takes at most 4n-3 steps (Theorem 13). Permuting the dials with f fixed dials and c other cycles takes at least n-f+c steps (Proposition 2). Linear maps over a finite field need at most 3n/2 linear steps, rounded down, and this is best possible.
- read: theorems
- gives: A short, fixed pattern of visits for a change of all parts at once, with no helper part.
- limits: One step may read every other dial, so its rule is wide. Cutting it into rules on few parts costs more pieces.
- use: To replace a move that shifts many parts at once, visit the parts once up and once down. Swapping two dials takes three steps, which makes a small teaching puzzle.
- for: word bound cost
- where: research/puzzles/hand_switch.md research/background/algebra.md

### resets_and_groups
- cite: Margolis, Rhodes, Schilling, Complexity of finite semigroups: history and decidability, Semigroup Forum 111, 2025, 331-350, https://arxiv.org/abs/2501.00770 and Decidability of Krohn-Rhodes complexity for all finite semigroups and automata, preprint, 2024, https://arxiv.org/abs/2406.18477
- says: Every finite machine is covered by a one-directional chain of two-state resets and simple groups, each a quotient of a group inside the machine (Theorem 1.2, Krohn and Rhodes). Its complexity is the least number of group layers. All maps of k points have complexity k-1. Partial moves that can be undone need at most one group layer (from Theorem 3.6, McAlister and Reilly). The 2024 preprint claims that the complexity can always be computed.
- read: theorems of the survey, abstract and introduction of the preprint
- gives: A standard form for splitting a rule table into levels in which each level steers only the later ones. For puzzles with undoable moves one layer of groups suffices, beside layers without groups.
- limits: Covering allows extra states and several states for one position. Solids whose moves can be undone cannot perform a reset. The theorems as we read them do not bound the length of the chain.
- use: Design a display or a one-way puzzle in levels, turning parts for the groups and latches or falling pawls for the resets.
- for: M limit
- where: research/background/algebra.md research/universal/levels.md

### tree_of_parts
- cite: Adsul, Gastin, Sarkar, Weil, Asynchronous wreath product and cascade decompositions for concurrent behaviours, Logical Methods in Computer Science 18(2), 2022, paper 22, https://arxiv.org/abs/2105.10897
- says: Several parts each have moves, and each move names the parts that take part. Moves without a common part commute. Any finite rule table respecting this can be simulated by local memories, where a move reads and changes only the memories of its own parts (Theorem 3.33, after Zielonka). If the graph of parts that share moves has no cycle, so no move joins three parts, a one-directional chain of two-state resets and simple groups, each acting on one part, suffices (Theorem 4.2).
- read: theorems
- gives: A guarantee that local rules suffice whenever distant moves commute. On tree layouts each building block sits on one part.
- limits: Resets cannot be undone. Theorem 4.2 is not known for every layout with cycles. The theorems as we read them give no useful bound on memory size.
- use: Lay the bars of a puzzle out as a tree, with moves only between neighbours. Any commuting rule table can then be tracked by gadgets that each sit on one bar.
- for: M
- where: research/universal/compact_machine_prior.md research/background/synthesis.md

### plait_with_tied_ends
- cite: Stoytchev, A note on topologically-trivial braids, 2009 (preprint), https://arxiv.org/abs/0907.2318
- says: Strands are joined at both ends, as in a leather strip with slits. Take a braid that returns each strand to its place. Pass the braid through itself along the last strand until that strand is straight. By Proposition 2, the braid can be undone with both ends still joined exactly when the other n - 1 strands then form a whole number of full twists. So every such three-strand braid can be undone. The classes of braids match the pure braid group on n - 1 strands modulo its centre.
- read: theorems
- gives: A test that decides which plaits can be made in a closed strip. The same test decides whether two plaits can be changed into each other.
- limits: The paper calls it a plausible conjecture that its list of moves is complete, and it only sketches one step of the proof. Thickness, stretch and number of moves are ignored. An older method by Shepperd (1962) was not read.
- use: For a strap or a slit strip puzzle, run the test on the goal plait first. A plait that fails cannot be made by the listed moves, so it can serve as an impossible twin. Use at least four strands if some goals must be impossible.
- for: word example
- where: research/words/tangles.md

### seven_relation_semigroup
- cite: Nyberg-Brodda, G. S. Tseytin's seven-relation semigroup with undecidable word problem, 2024 preprint, https://arxiv.org/abs/2401.11757, presenting Tseytin (1958) and Matiyasevich (1967)
- says: A word in a, b, c, d, e may trade ac with ca, ad with da, bc with cb, bd with db, eca with ce, edb with de, and cca with ccae, both ways anywhere. No algorithm decides whether two words are connected. A nine-rule variant replaces the last rule by cdca with cdcae and adds caaa with aaa and daaa with aaa. There even the fixed goal aaa is undecidable. Two letters and three rules also suffice, but one rule joins words of 304 and 608 letters.
- read: theorems for the statements, secondary for the 1958 and 1967 proofs
- gives: A short and fully explicit list of reversible local moves with no general solver. Four of the seven rules only swap neighbours.
- limits: Words have no length limit, so no finite print is undecidable. The cases of two rules and one rule are open.
- use: Lay tiles of five shapes in a row, with a supply of a, b and e tiles and one exchange template for each rule. For the abstract construction, take these seven rules as the fixed rule list.
- for: word example limit
- where: research/universal/one_machine.md research/words/run_universal.md

### nine_relator_group
- cite: Kegel, Li, Ren, Small undecidable groups and unrecognizable 4-manifolds, 2026 preprint, https://arxiv.org/abs/2609.10461
- says: Some group with three generators and nine relators has an unsolvable word problem (Theorem 1.1). No algorithm decides which members of a certain family with four generators and eleven relators are trivial (1.3). The same holds for a family with two generators and ten relators (1.4). The fewest relators known before was twelve, by Borisov in 1969.
- read: theorems
- gives: The fewest discs known for a fixed two-dimensional complex in which no algorithm tests whether a loop contracts.
- limits: Some relators are very long words, so few discs does not mean few cells. The authors report Lean 4 proofs of all three theorems, at https://github.com/32805433/Adian-Rabin.
- use: Where a universal model needs one fixed group with unsolvable word problem, start from three loops and nine discs. Count cells before claiming a smaller kit.
- for: word M limit
- where: research/universal/loop_space.md research/universal/one_machine.md

### few_rewriting_rules
- cite: Matiyasevich and Sénizergues, Decision problems for semi-Thue systems with a few rules, LICS 1996, https://lics.siglog.org/1996/Snizergues-DecisionProblemsfor.html and Halava, Matiyasevich, Niskanen, Small semi-Thue system universal with respect to the termination problem, Fund. Inform. 154 (2017) 177-184, https://doi.org/10.3233/FI-2017-1559
- says: Rules replace one piece of a word by another, in one direction only. With three rules it is undecidable in general whether play must stop, and whether one word leads to another (first paper). One fixed system with 24 rules on eight letters, all rule words of length at most five, is universal for the question whether play stops (second paper).
- read: abstract
- gives: Two ends of a trade. Three rules suffice with long patterns, and 24 rules suffice with patterns of at most five letters.
- limits: Whether play with one rule stops is an open decision problem. A survey (https://arxiv.org/abs/2608.19397) credits Bertrand (1994) with a sharp limit of n²/4 steps for one length-preserving rule that stops.
- use: For one-way gates on a row of tokens, budget 24 gate shapes that each look at five places or fewer. Three gates are possible in theory, but the known patterns are very long.
- for: word limit bound
- where: research/words/run_universal.md research/words/finite_scans.md

### hydra_words
- cite: Dison and Riley, Hydra groups, Comment. Math. Helv. 88 (2013) 507-540, https://arxiv.org/abs/1002.1945 and Dison, Einstein, Riley, Taming the hydra: the word problem and extreme integer compression, Internat. J. Algebra Comput. 28 (2018) 1299-1381, https://arxiv.org/abs/1509.02557
- says: Each strike removes the first letter of a word. Every remaining letter i above 1 then gains a letter i-1 behind it. Play always ends (Proposition 1.1). It takes 2^n-1 strikes from n letters 2, and 3·2^46-2 from four letters 3. For letter k the count grows like level k of Ackermann's function (1.2). For k at least 2, a group with k+2 generators and 2k relators has a Dehn function of that growth (1.4). Its word problem is still polynomial for each k (second paper, Theorem 2).
- read: theorems
- gives: Tiny rules with a huge exact count of moves, and proof that a huge shortest solution need not make the yes or no question hard.
- limits: From n letters 2 the row reaches 2^(n-1) letters, so a finite kit shows only small cases. The strikes offer no choice.
- use: Print the cases with two letters as a counting toy with 2^n-1 strikes. Cite it when a claim moves from long solutions to hard decisions.
- for: word cost example
- where: research/universal/solution_size.md research/bars/long_plays.md

### chip_sorting
- cite: Hopkins, McConville, Propp, Sorting via chip-firing, Electronic Journal of Combinatorics 24, 2017, P3.13, https://arxiv.org/abs/1612.06816
- says: Put n numbered chips at one point of an endless line. A move takes any two chips at the same place and sends the smaller one step left and the larger one step right. If n is even, every order of moves ends with the chips in sorted order at the same places (Theorem 13). The number of moves that pair a chip numbered at most k with a larger one is also fixed (Corollary 17). If n is odd and at least 3 the final order is not forced.
- read: theorems
- gives: A local rule on labelled parts that sorts for an even count whatever the player chooses. One more chip turns it into a game of choices.
- limits: The line must be long enough for all n chips. Two chips must be compared at each move. The proof is for this rule and a few named variants.
- use: Play it with numbered rings on a row of posts. With an even number it always sorts itself. With an odd number, ask the player for a chosen final order, such as a given ring in the middle.
- for: word example bound
- where: research/puzzles/puzzle_ideas_sliding.md

### random_button_reset
- cite: Chapuy, Perarnau, Short Synchronizing Words for Random Automata, ACM Transactions on Algorithms, 2025, https://arxiv.org/abs/2207.14108 with Martinsson, Synchronizing random automata through repeated 'a' inputs, preprint, 2023, https://arxiv.org/abs/2306.09040
- says: A machine has n states and two buttons. Each button sends each state to a state chosen evenly and independently. With high probability one fixed sequence of order √n log n presses brings every state to the same one (Theorem 1.1). No sequence shorter than n^(1/3-e) does so, for any fixed e above 0 (Theorem 1.4). Martinsson improves the first bound to order √(n log n)/e with chance at least 1-e (Corollary 1.4).
- read: theorems
- gives: A random machine whose buttons merge states is easy to reset without looking. Long blind solutions must be designed, since random drawing will almost never give them.
- limits: The buttons must merge states. Buttons that can be undone never reset blind. Tilts of a random board are not a machine of this kind.
- use: For a blind reset puzzle, do not draw the button table at random if the reset should be long. Start from a known long family and vary it. For a kit that must reset easily, a random table works.
- for: B word bound
- where: research/background/hidden_state.md

### turning_faces
- cite: Scherphuis, Rotation Puzzles on Graphs, Gathering 4 Gardner, https://www.jaapsch.net/g4g/files/g4g7-puzgraph.pdf, with more detail at https://www.jaapsch.net/puzzles/graphpuzz.htm
- says: Pieces sit on the vertices of a graph, and a move turns one marked face by one step. Two faces share one unbroken section, with x pieces only on the first, y shared and z only on the second. Every even order is reached except for (2,2,2) and (1,3,2), which give only 120 of 720 orders. A further face that overlaps and brings new places keeps all even orders, and it also removes both exceptions. All orders are then reached when some face has an even number of pieces.
- read: full (a talk paper, some proofs omitted)
- gives: The count of positions for many flat turning puzzles without a group program. It adds shared sections of any length and the case (1,3,2) to cyclic_shifts. An extra vertex in the shared section turns the puzzle into an equivalent sliding puzzle with one gap.
- limits: Puzzles whose neighbouring faces always share more than one section, such as rings that cross twice, are not settled. One example with three four-piece faces has only 24 positions.
- use: Choose face sizes and overlap from (x,y,z). Pick (2,2,2) or (1,3,2) when a small puzzle should hide unreachable orders. Build the same rules as a sliding board when turning parts are hard to print.
- for: M example word
- where: research/background/reconfiguration.md

### any_buttons_short
- cite: Helfgott, Seress, On the diameter of permutation groups, Annals of Mathematics 179 (2014), https://arxiv.org/abs/1109.3550, with Bamberg, Gill, Hayes, Helfgott, Seress, Spiga, Bounds on the diameter of Cayley graphs of the symmetric group, J. Algebraic Combinatorics 40 (2014) 1-22, https://arxiv.org/abs/1205.1596
- says: If always allowed moves generate all orders, or all even orders, of n pieces, every position is within exp(C (log n)^4 log log n) moves (Main Theorem). The same bound holds for every transitive group (Corollary 1.2). If the moves generate all or all even orders and one of them leaves at least 37 percent of the pieces still, the bound is a fixed power of n (Bamberg and others, Theorem 1.3, exponent 78 from their argument). Driscoll and Furst showed that moves that are cycles of bounded length give O(n^2).
- read: theorems; Driscoll and Furst secondary
- gives: Free buttons that can bring any piece to any place never give shortest solutions exponential in the number of pieces. The entry group_diameters has a stronger bound for soluble groups.
- limits: The powers are far from practical. The first bound uses the classification of finite simple groups. Groups with several separate orbits are not covered and can be much longer (see god_number_hardness).
- use: For very long solutions use blocked moves or separate orbits, not cleverer free buttons. To guarantee a polynomial bound, include one button that moves only a few pieces.
- for: cost bound limit
- where: research/background/algebra.md

### short_words_in_practice
- cite: Minkwitz, An algorithm for solving the factorization problem in permutation groups, J. Symbolic Computation 26 (1998) 89-95, review at https://portal.mardi4nfdi.de/wiki/Item:Q1264436
- says: The usual method fixes the places of a permutation puzzle one after another and stores one move sequence for each place a piece can come from. Those sequences can become very long. This method fills the table by searching through short sequences until every entry has one. Solutions put together from the table then tend to be shorter. Some entries can still need long sequences, for example when the moves are swaps of neighbours in a row.
- read: secondary (published review only)
- gives: A practical solver and hint maker for button puzzles too large for a full search.
- limits: The solutions need not be shortest, and the review states no bound on length. It needs moves that are always allowed.
- use: Store one short sequence for each place in the order the player would fix them. Print the table as a solution sheet, or give one row as a hint.
- for: cost word
- where: research/background/algebra.md

### tilt_permutations
- cite: Becker, Demaine, Fekete, Lonsford, Morris-Wright, Particle Computation: Complexity, Algorithms, and Logic, 2017, https://arxiv.org/abs/1712.01197
- says: Labelled unit particles among fixed obstacles all move as far as they can at each tilt. Any one rearrangement of a block of N particles is done by a suitable set of 4N+1 obstacles in four tilts (Theorem 2). A set of O(N^2) obstacles gives every rearrangement in O(N log N) tilts (Theorem 8), and any set that gives them all needs at least that order (Theorem 9). Finding a shortest tilt sequence between labelled arrangements is PSPACE-complete (Theorem 10). Unit particles alone cannot copy a bit drawn as a pair of tracks (Theorem 14). Adding 2 by 1 pieces allows it.
- read: theorems
- gives: Matching upper and lower orders for tilts when one tray must sort everything, and a reason to add a domino to a tray of balls.
- limits: Exact full tilts and equal unit particles. Theorem 14 assumes that no particle is created or lost.
- use: Print a tray where four tilts turn a scrambled picture into the goal. A tray that sorts every scramble needs order N log N tilts for the worst one.
- for: M word cost bound
- where: research/tilt/tilt_router.md

### infinitary_cube
- cite: Tisdell, Solving infinitary Rubik's cubes, 2025 (preprint), https://arxiv.org/abs/2502.01650
- says: A cube with infinitely many layers is turned through an endless list of moves. A cell has a color at a limit only if its color stops changing. On the cube with edges, a list from the solved state that ends with every cell colored uses each twist finitely often (Lemmas 3 and 9). Each such scramble has a solution, at most a fixed finite multiple of its own length (Theorem 10). On the countable cube without edges, at most omega squared moves solve every reachable state (Corollary 17).
- read: theorems
- gives: On the cube without edges, any one group of 24 matching cells off the center can be solved in finitely many moves that leave all others alone (Lemma 14). The author notes this also holds for finite cubes.
- limits: The bound for the cube with edges needs the scramble to be known. Whether omega squared is least is open, and so is solving uncountable cubes without edges.
- use: For layered twisty puzzles of growing size, teach a small set of words that fix one group of cells at a time. The same words, with layers renamed, serve every size.
- for: word bound
- where: research/background/algebra.md

### hanoi_infinite_word
- cite: Allouche, Shallit, The Tower of Hanoi and Finite Automata, 2009, revised 2021 (survey, preprint), https://arxiv.org/abs/0905.0015
- says: One endless list of moves holds the best solution for every number of disks. Its first 2^N minus 1 moves carry N disks to the second peg for odd N and the third for even N. The list comes from a fixed rule that replaces each of six move letters by two (Theorem 1). So a machine with fixed memory finds move j from the binary digits of j. The five versions by allowed directions, the classical one included, all have lists from replacement rules (Theorem 3).
- read: theorems
- gives: A family of puzzles of every size whose solutions are all starts of one word.
- limits: Three pegs and the standard start. The target peg changes with the parity of N. The digit rule is for the classical and lazy versions, and the cyclic version is known to have none.
- use: Print one cam strip or move card with the endless pattern cut at the longest size. Every smaller kit uses its beginning. The digit rule makes a short solution sheet for all sizes.
- for: word example
- where: research/background/algebra.md

### rubik_lean
- cite: vihdzp, rubik-lean4, Lean 4 proof, 2024 to 2025, https://github.com/vihdzp/rubik-lean4
- says: A sticker arrangement of the 3 by 3 by 3 cube, built from real pieces, can be solved by face turns iff three totals vanish: the flips of the edges, the twists of the corners, and the combined parity of edge and corner permutations. So exactly 43,252,003,274,489,856,000 arrangements can be reached from the solved one. Lean states both as theorems.
- read: README with the main theorem names, not the proof files
- gives: A checked example of the full pattern for a twisty puzzle: totals that no turn changes, and a proof that nothing else stands in the way. Main name: `PRubik.isSolvable_iff_isValid`.
- limits: Fixed centres without orientation. No shortest counts and no other sizes.
- use: Follow the same two halves for our turning puzzles: name each total that turns preserve, then show that turns reach everything those totals allow. The result tells which reassemblies can be solved.
- for: M example
- where: research/background/rotations.md

### load_without_tipping
- cite: Bárány, On the power of linear dependencies, survey, https://users.renyi.hu/~barany/cikkek/steinitz.pdf; Ambrus, Heck, A note on the Steinitz Lemma, Mathematika 72, 2026, https://arxiv.org/abs/2505.09465
- says: Take any finite list of vectors in d dimensions, each of length at most 1, with sum zero. They can be put in an order in which every partial sum has length at most d. This holds for every norm. In the ordinary plane the best constant is √5/2, about 1.12. In ordinary d-dimensional space some lists need at least half the square root of d + 3. Growth like the square root of d is conjectured.
- read: proof, secondary for the plane constant
- gives: A safe order exists however many pieces there are. In a given dimension the limit depends on the largest piece only.
- limits: The full load must balance. Both papers cite the plane value: the survey credits Bergström, the newer paper credits Banaszczyk and gives Bergström only (1 + √5)/2.
- use: Put weights at fixed places on a plate centred on a round post. A safe loading order exists if the post radius is at least 1.12 times the largest weight times distance, divided by the plate's own weight.
- for: bound T
- where: research/background/physics.md research/background/planning.md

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

### single_translation_assembly
- cite: Schweikard, Wilson, Assembly sequences for polyhedra, Algorithmica 13, 539-552, 1995, https://doi.org/10.1007/BF01189068; Kavraki, Kolountzakis, Partitioning a planar assembly into two connected parts is NP-complete, Information Processing Letters 55, 159-165, 1995, https://doi.org/10.1016/0020-0190(95)00083-O
- says: If a group of polyhedra must leave in one straight move, a direction and a group are found in polynomial time, or it is shown that none exists. If both halves must also be connected, the planar problem is NP-complete.
- read: abstract of the first, secondary for the second through the paper in `connected_partition`
- gives: One straight move for a whole group is an easy check for the last step of a kit. Needing both halves to hold together makes it hard, and `connected_partition` shows this already for one translation of unit squares. Neither covers sequences in which several parts shift before one comes free.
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
- gives: Exact exponential counts for a family that exists as burrs. The physical shape is not part of the proof. A physical example of exponential length with contacts along a line, compare `contact_chain`.
- use: Known answers for testing a solver, and a baseline before calling a puzzle deep.
- for: bound example
- where: research/background/precedents.md; research/bars/long_plays.md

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
- gives: Sliding gaps of 0.3 to 0.4 mm per side are loose on a printer like these. A bar needs more than twice the face error on each side, so 0.5 mm is safer when faces can be 0.2 mm off. Each study used one printer. No measured study of flat sliding fits was found.
- use: State every fit as per side or on the diameter. Offer a tighter calibrated setting. Print the gauge from `lab/fit_test.js`, with square and round fits from 0.1 to 0.5 mm, to answer what the papers do not. See guides/print_fit.md.
- for: T
- where: research/puzzles/comb_fit.md

### fdm_pin_test
- cite: Kickstarter and Autodesk, FDM printer assessment (2018), https://github.com/kickstarter/kickstarter-autodesk-3d/tree/master/FDM-protocol
- says: A free test print under the Apache 2.0 license. Five loose pins are printed in their holes, and the score is how many come out by hand. Bambu Studio and OrcaSlicer include it.
- read: the instructions, the license and the STL. We measured the gaps on the STL.
- gives: The pins have 0.2, 0.3, 0.4, 0.5 and 0.6 mm of air on each side. A result is a working gap to within 0.1 mm for round parts 15 mm long. It says nothing about flat faces or wear.
- use: Ask for the number of pins that came out and set every gap 0.1 mm above the smallest that worked. `docs/print-fit.js` does this and `test_print_fit.js` measures the built parts.
- for: T
- where: guides/print_fit.md

### nonassembly_review
- cite: Review of mechanisms printed without assembly, Additive Manufacturing (2018), https://doi.org/10.1016/j.addma.2018.02.004
- says: Smallest working gaps by process: resin 0.3 mm flat and 0.5 mm round, sintered nylon 0.3 mm, material jetting 0.1 to 0.2 mm, hobby filament printers about 0.3 mm.
- read: body
- gives: The only resin figures found in a journal, from older machines.
- use: Drum-shaped pins where play must be small, tight in the middle and open at the ends.
- for: T
- where: research/puzzles/comb_fit.md

### pair_spaces
- cite: Joskowicz, Sacks, Computational kinematics, Artif. Intell. 51 (1991) 381-416, https://doi.org/10.1016/0004-3702(91)90115-z and Parametric kinematic tolerance analysis of general planar systems, 1998, https://doi.org/10.1016/s0010-4485(98)00024-4
- says: The position space of a mechanism is computed by combining the spaces of its interacting pairs of parts. The 1998 method gives each pair a model of how part tolerances change its motion, combines them by linear programming and detects blocking and undercutting.
- read: abstracts and digests
- gives: Earlier work for analysing a machine pair by pair. Our pair machines ask which puzzles can be made that way.
- use: A worst-case clearance check for a finished kit, one contact pair at a time.
- for: M T
- where: research/bars/three_mazes_lean.md

### tolerance_topology
- cite: Baryshnikov, Bubenik, Kahle, Min-type Morse theory for configuration spaces of hard spheres, IMRN 2014, https://arxiv.org/abs/1108.3061
- says: If at a given clearance some direction increases every gap that is at its limit, the shape of the position space does not change there (Lemma 3.2, Corollary 3.4). Critical positions of discs are balanced stress graphs (Theorem 4.2).
- read: lemma and theorems
- gives: A rule for how much play a mechanism may have before new moves or new traps appear.
- use: For every clearance between nominal and printed size, test by a linear program whether such a direction exists. If it always does, the printed puzzle has the topology of the ideal one.
- for: T
- where: research/background/precedents.md

### chained_gate_error
- cite: Seet, Ouldridge, Doye, Simulation of reversible molecular mechanical logic gates and circuits, https://arxiv.org/abs/2205.01563
- says: In simulation, chains of two and three mechanical gates give errors of 4.6% and 12.9%, and stiffness falls with length.
- read: section on chaining
- gives: Evidence at the scale of molecules, not a law for prints.
- use: Put a detent at every stage of a relay, so that play does not add up.
- for: T
- where: research/universal/guided_robustness.md

### kinematic_tolerance
- cite: Davis, Kinematic tolerance and the topology of configuration space, 2007, https://cs.nyu.edu/~davise/papers/path.pdf
- says: For some positive tolerance slightly smaller shapes keep a nearby configuration space and nearby paths, also for tight fits (Theorems 2.3 and 3.2). For semialgebraic shapes such a tolerance can be computed (2.4 and 3.3). Uniformly shrunk and grown shapes bound the rest, and small bumps can cut off islands.
- read: statements of the theorems
- gives: Nearby paths need not imply a homotopy equivalence. For the sliding box `plate_trim` gives an explicit size bound under controlled trimming and an example of arbitrarily small tabs adding loops.
- use: Shrink and grow the drawn parts by the print error.
- for: T
- where: research/universal/crossbar_tolerance.md; research/universal/plate_paths.md

### two_corner_friction
- cite: Classical. Zhang and others, 2019, https://doi.org/10.1098/rsos.190476, crediting Simunovic and Whitney, and the 2 to 1 rule, https://pbclinear.com/Blog/2012/February/Cantilevered-Loads-and-the-2-1-Ratio
- says: A stiff slide pushed at distance a from its middle line can lock when its guided length is less than 2a times the friction number.
- read: secondary sources. A short proof is in the note.
- gives: A friction check for sliding parts. Weight and springs are not covered.
- use: Keep guided length over width well above the friction number.
- for: T
- where: research/universal/crossbar_tolerance.md

### tied_ring_menagerie
- cite: Melvin, A Topological Menagerie, American Mathematical Monthly 113, 2006, https://arxiv.org/abs/math/0412486
- says: A wire has two unlinked round ends joined by an arc of any shape, and a flexible loop sits around the arc. The loop can slip off iff the arc is isotopic, with the ends kept fixed, to a plain one. The proof bands the ends into a knot and uses a theorem of Scharlemann. The arc also gives a word in two letters x and y. If it is not a power of x followed by a power of y, there is no solution.
- read: proof
- gives: A complete answer for a whole family of string and ring puzzles, and a one-line test for impossible ones.
- limits: The word test only proves impossibility: a wire with word xy and no solution is shown. Recognizing a plain arc is called difficult. Sizes are ignored, so a topologically free loop may still be stuck.
- use: Check every two-loop wire design with the word before drawing it. The classic solvable puzzle (word xy) and Coffin's impossible one (word yx) look alike and make a good pair.
- for: word limit example
- where: research/background/topology.md research/puzzles/wire_projection.md

### hoop_size_locks
- cite: Galve Mauricio, On Some Impossible Disentanglement Puzzles, preprint, 2012, https://arxiv.org/abs/1208.6545
- says: (A) A pole of height 1 holds a rigid unit circle, and a rope tied to the table at both ends runs through it. A hoop on the rope with radius from 1 to below 2 cannot pass the circle (Theorem 1.3). (B) A hoop on a rope between two rigid circles at least its size cannot come off (Theorem 2.1). (C) Two equal tangled pairs of hoop and rope loop cannot part if each rope is at most as long as the hoop radius (Theorem 3.2).
- read: theorems
- gives: Size conditions under which rigid hoops lock, even though the rope may deform freely in (A) and (B).
- limits: Short unreviewed proofs with small steps left to the reader. Only impossibility is proved, not that other sizes open. Parts have no thickness. In (C) the author conjectures the true limit at 8/3 of the radius.
- use: One kit with exchangeable hoops a little smaller and a little larger than the end circles. By (B) the smaller hoop is locked. Test separately that the larger one comes off.
- for: limit T example
- where: research/background/topology.md research/puzzles/cage_tolerance.md

### stuck_unlinks
- cite: Ayala, Hass, Gordian Unlinks, Revista Matemática Iberoamericana, 2026, https://arxiv.org/abs/2502.08499
- says: Two closed ropes keep unit radius and their lengths. There is a pair, both unknotted and topologically unlinked, that no motion can separate (Theorem 3.3). The short ring has length 8 + 4π and surrounds four strands of the other rope. An infinite family L(m, n) with m and n nonzero has the same property (Corollary 3.4). Stacked copies of the short ring give stuck unlinks with any number of components from two on.
- read: theorems
- gives: Ropes that are free in every topological sense but locked by thickness and length alone.
- limits: A single unknotted thick rope that is stuck is still not proved in this standard model. Ayala claims one for a thinner model (https://arxiv.org/abs/2506.04442, preprint, with a numerical step). Stretch of real rope is ignored.
- use: A thick cord with a printed ring whose length decides the lock. No knot or word test can certify it, so a solver needs lengths.
- for: limit T example
- where: research/background/topology.md

### borromean_any_loops
- cite: Howards, Forming the Borromean Rings out of Arbitrary Polygonal Unknots, Journal of Knot Theory and Its Ramifications 22, 2013, https://arxiv.org/abs/1406.3370
- says: Any three unknotted closed polygons can be placed as Borromean rings by rigid motions and a change of scale for each (Theorem 2.5). If at least two of them are flat, no scaling is needed (Theorem 2.6). This covers polygons as close as wanted to three circles, although three true circles can never form Borromean rings.
- read: theorems
- gives: Free choice of outline for three rigid rings that hold together while no two are linked.
- limits: Rings have no thickness, and near-circular ones may leave almost no room. No assembly path is given, since rigid closed rings have to be printed or closed in place.
- use: Three flat printed outlines, each with a hidden gate, that fall apart when any one gate opens. Check thickness before choosing near-round shapes.
- for: example T
- where: research/background/topology.md

### boundary_word_test
- cite: Conway, Lagarias, Tiling with polyominoes and combinatorial group theory, J. Combin. Theory A 53, 1990, 183-208, https://www.komal.hu/kep/abra/2c/1f/39/43dca0a5f04ffc973681258f4/conway-lagarias.pdf
- says: Read the outline of a region without holes as a word. If tiles fill the region, that word lies in the group generated by the tile outlines (Theorem 2.1). A triangle of hexagons with side N splits into triangles of three hexagons exactly when N is 0, 2, 9 or 11 mod 12 (Theorem 1.1). It never splits into three hexagons in line (Theorem 1.2). Tilings that may also subtract tiles exist for more N (Theorems 1.3 and 1.4), so no generalized colouring argument can prove these facts (Theorem 1.5).
- read: theorems
- gives: A test for impossible packings that is strictly stronger than every colouring count, with two families where colouring must fail.
- limits: The condition is necessary and not sufficient. Membership in the tile group seems in general no easier to decide than the tiling. Holes need extra care.
- use: Make a tray that passes every colour count and still cannot be filled, or prove a wrong setup impossible from its outline alone. After side 2 the next hexagon triangle that works has side 9.
- for: word limit example
- where: research/background/packing.md

### brick_box_filling
- cite: de Bruijn, Filling boxes with bricks, American Mathematical Monthly 76, 1969, 37-40, https://www.math.uni-bielefeld.de/~sillke/POLYCUBE/PROOF/deBruijn/filling-boxes-with-bricks.pdf and Reid, Asymptotically Optimal Box Packing Theorems, Electronic Journal of Combinatorics 15, 2008, R78, https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r78/pdf
- says: If equal bricks with whole-number sides fill a box, each brick side divides some box side (Theorem 1). If each brick side divides the next, as in 1, 2, 4, a box that can be filled can be filled with all bricks parallel (Theorem 2). Every other brick fills some box that parallel bricks cannot, as 1 by 2 by 3 does 1 by 5 by 6 (Theorem 3). For a finite set of polyominoes in any dimension, finitely many divisibility conditions decide which large enough boxes can be packed (Barnes, Theorem 3.3 of Reid).
- read: theorems
- gives: A one-line impossibility test for brick boxes, and the exact brick shapes for which mixed directions are ever forced.
- limits: Barnes's theorem does not say how large is large enough. Small boxes still need a search.
- use: Use bricks whose sides are not a divisor chain, and a box where no parallel filling works, so the solver must mix directions. Six cubed has the volume of 27 bricks of 1 by 2 by 4 but cannot be filled.
- for: limit bound example
- where: research/background/packing.md

### hinged_polyomino_chain
- cite: Demaine, Demaine, Eppstein, Frederickson, Friedman, Hinged Dissection of Polyominoes and Polyforms, Computational Geometry 31, 2005, 237-262, https://arxiv.org/abs/cs/9907018
- says: A closed ring of 2n equal right isosceles triangles, hinged at corners, can be laid out as every polyomino of n cells (Theorem 5). For n at least 2, 2n - 2 hinged pieces are enough (Corollary 6). Similar chains serve shapes made of n equal regular k-gons, with n times k/2 rounded up pieces in a ring (Theorems 7 and 9). Five equal squares hinged together cannot make all the pentominoes (Theorem 4).
- read: theorems
- gives: One explicit chain that makes every shape of a class, with a count that is linear in the area. The general hinged theorem gives no such small count.
- limits: Only the final layouts are proved. Whether the chain can move from one to another without overlap is posed as open there.
- use: One ring of ten triangles and a deck with the twelve pentomino outlines. Check by computer that each target can be reached with real thickness at the hinges.
- for: M bound example
- where: research/background/folding.md

### box_dimension
- cite: Scott and Wood, Better bounds for poset dimension and boxicity, Trans. Amer. Math. Soc. 373 (2020) 2157-2172, https://arxiv.org/abs/1804.03271; Groenland, Montgomery, Nenadov, Sauermann, Poset dimension and maximum comparability degree, preprint, 2026, https://arxiv.org/abs/2609.17344
- says: The boxicity of a graph is the least d for which its points can be parallel boxes in d dimensions that meet exactly when joined. It is at most n/2 for n points (Roberts) and 3 for planar graphs (Thomassen), both cited there. With at most D links per point it is at most D log^(1+o(1)) D as D grows (Theorem 14). For surfaces of Euler genus g the largest value has order (g log g)^(1/2). The preprint bounds poset dimension by 50 d log d (Theorem 1), which gives boxicity O(D log D).
- read: theorems of the first, main theorem of the second
- gives: The number of independent directions needed when a rule is told only by whether boxes overlap. Few partners per piece means few directions.
- limits: Overlap of boxes is a static relation. It counts directions, not hidden parts or moves. The second paper is an unreviewed preprint.
- use: If pieces are blocks in space that clash exactly when a rule says so, the rule must have boxicity at most 3. Every planar clash pattern passes.
- for: M bound
- where: research/background/packing.md

### short_bar_crossings
- cite: Chaplick, Felsner, Hoffmann, Wiechert, Grid intersection graphs and order dimension, Order 35 (2018) 363-391, https://arxiv.org/abs/1512.02482
- says: Take horizontal and vertical segments in the plane where parallel ones never meet, and join two when they cross. Read as an order with one family below the other, such a pattern has dimension at most 4 (Proposition 6). The pattern of points and links of a graph can be drawn this way exactly when the graph is planar (Proposition 9). Recognizing these patterns is NP-complete, cited there from Kratochvil.
- read: statements and definitions
- gives: A limit for flat boards of short bars on which every crossing is a contact.
- limits: It does not bind boards where long bars cross everywhere and posts pick the contacts, since those carry every pattern between two families.
- use: A test in a builder of bar puzzles. A contact list of dimension above 4 needs long bars with chosen posts, extra layers or relay bars.
- for: M limit
- where: research/bars/weave_board.md

### stacked_plate_sight
- cite: Bose, Everett, Fekete, Houle, Lubiw, Meijer, Romanik, Rote, Shermer, Whitesides, Zelle, A visibility representation for graphs in three dimensions, J. Graph Algorithms Appl. 2 (1998), https://www.cs.umd.edu/~gasarch/TOPICS/ramsey/visrep.pdf; Fekete and Meijer, Rectangle and box visibility graphs in 3D, Int. J. Comput. Geom. Appl. 9 (1999) 1-27, https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/1999-Rectangle_and_Box_Visibility_Graphs_in_3D.pdf
- says: Stack level rectangles with parallel sides and join two when a vertical line of sight runs between them. All planar graphs and all complete two-sided graphs arise. So does the complete graph on 22 plates, but none on 56 or more (Theorem 2.4 of Bose and others). With solid boxes that may see each other along any of the three axes, 56 can be pairwise joined and 184 cannot. With unit cubes 8 can and 10 cannot (Theorems 16 and 25 of Fekete and Meijer).
- read: theorem statements and abstracts
- gives: A hard cap on plates that all act on each other directly through straight pins in clear space.
- limits: Plates have no holes or slots here. Pins that pass through slots in other plates escape the bound.
- use: In a stack of more than 55 plain plates some pair cannot touch through a straight pin. Plan slots or relay rods from the start when a rule ties many plates together.
- for: M limit bound
- where: research/universal/crossbar.md

### touching_plates
- cite: Evans, Rzazewski, Saeedi, Shin, Wolff, Representing graphs and hypergraphs by touching polygons in 3D, Graph Drawing 2019, https://arxiv.org/abs/1908.08273; Bremner, Evans, Frati, Heyer, Kobourov, Lenhart, Liotta, Rappaport, Whitesides, On representing graphs by touching cuboids, Graph Drawing 2012, https://www.cs.ubc.ca/~will/papers/cuboids.pdf
- says: Any number n of flat convex plates can be placed so that every two touch without overlap, each with at most n-1 corners (Theorem 2.3 of Evans and others). Graphs with exactly three links at every point arise from touching triangles on a grid 3n/2 by 3n/2 by n/2 (Theorem 2.10). Every planar graph arises from boxes with face contact (Thomassen, reproved as Theorem 6 of Bremner and others). A unit cube touches at most 14 others over a nonzero area (Theorem 1), and deciding whether unit cubes can show a graph is NP-complete.
- read: theorems
- gives: Direct contact between free shapes sets no limit on which parts are neighbors. Equal cubes do set one.
- limits: Placement only, with no word on motion, assembly or strength. Flat plates touch only at corners. The construction for general graphs needs at least exponential volume on a grid.
- use: A source of neighbor patterns for assembly puzzles whose goal is a picture of who touches whom. Use boxes for planar patterns.
- for: limit example
- where: research/background/packing.md

### huge_coordinates
- cite: McDiarmid, Müller, Integer realizations of disk and segment graphs, Journal of Combinatorial Theory B 103, 2013, https://arxiv.org/abs/1111.2931
- says: Draw a graph on n vertices as discs, equal discs or segments in the plane so that two overlap exactly when joined. Theorems 1.1 to 1.3: with whole-number coordinates the worst graph needs a grid of side two to the power two to the power of order n, in all three cases, and this size is always enough. So some drawings need exponentially many bits (Corollaries 1.4 to 1.6). The proof forces two distances whose ratio is doubly exponential with linearly many extra points.
- read: theorems
- gives: A matching upper and lower bound on the precision that a pattern of overlaps can force.
- limits: Worst case. Overlap patterns of flat shapes, not motion of solid parts.
- use: Do not accept a layout step that only promises who overlaps whom. Fix the printing grid first, then place the parts. Demands on size can outgrow any printer as discs are added. The constants were not worked out.
- for: limit bound T
- where: research/universal/crossbar_tolerance.md

### neighborly_solids
- cite: Erickson, Kim, Arbitrarily large neighborly families of congruent symmetric convex 3-polytopes, in Discrete Geometry (ed. Bezdek), 2003, https://doi.org/10.1201/9780203911211.ch19, https://arxiv.org/abs/math/0106095
- says: For every n there are n equal convex solids in space, every two of them sharing a piece of face with positive area. They are the cells of nearest points for evenly spaced points on a helix, cut off by one flat cut each. Theorem 3: the solids can also be chosen with a mirror plane, a half-turn axis and a center of symmetry. The largest earlier published family had eight triangular prisms. In the plane no five connected regions can all touch one another along edges.
- read: proof
- gives: No limit on how many identical convex pieces can all touch each other.
- limits: Placement only. No order of assembly, holding force or clearance. The family looks like fanned playing cards, so expect thin pieces for large n.
- use: A kit of five or more identical solids with the goal that every piece touches every other. The goal is one short sentence and all pieces are the same. Printability of the contacts must be measured first.
- for: example limit
- where: research/background/packing.md

### side_touching_faces
- cite: Arseneva, Kleist, Klemz, Löffler, Schulz, Vogtenhuber, Wolff, Adjacency graphs of polyhedral surfaces, Discrete & Computational Geometry 71, 2024, https://doi.org/10.1007/s00454-023-00537-6, https://arxiv.org/abs/2103.09803
- says: Flat polygons in space meet along whole shared sides. Proposition 1: every graph is such a pattern if polygons may be comb shaped, with at most 6m corners in all for m edges (Corollary 2). For strictly convex polygons every planar graph works (Proposition 4), and any graph works once each edge gets at least one extra polygon (Theorem 7). No pattern containing five mutually joined polygons works (Proposition 6, due to Thomassen), nor one containing K5,81 (Theorem 10). At most O(n^(9/5)) contacts are possible (Corollary 17).
- read: theorems
- gives: Firm limits on which hinge patterns flat convex plates can have in one position. No full description is known.
- limits: Placement in one position only. It does not say that the hinges can move or that plates have thickness.
- use: In a hinged plate kit, do not ask for five convex plates all hinged to each other. Use comb-shaped plates, or put one narrow strip in each hinge.
- for: limit bound
- where: research/background/folding.md

### box_tunnels_every_way
- cite: Bezdek, Guan, Hujter, Joós, Cubes and Boxes Have Rupert's Passages in Every Nontrivial Direction, American Mathematical Monthly 128 (2021) 534-542, https://arxiv.org/abs/2111.03817
- says: Any rectangular box can be tunnelled so that an equal box passes straight through, in every direction not parallel to a face (Theorem 1). For edges a ≤ b ≤ c, the largest scaled copy that passes by translation has the scale of the largest a by b face that fits inside the box (Theorem 2). For the cube this is 3√2/4, about 1.0607.
- read: theorems, in the arXiv version
- gives: The direction of a Rupert tunnel is free apart from directions parallel to a face, and the best margin for a given box is one small fitting problem.
- limits: Straight passages only. How thin the walls get in each direction is not given.
- use: A cube that passes through its equal at 1 to 1 has at most 6 percent of size to share between gap and walls. Use Theorem 2 to choose box proportions with more room before printing.
- for: bound T example
- where: research/puzzles/cage_tolerance.md research/puzzles/puzzle_ideas_turning.md

### dual_tunnels
- cite: Satheeskumar, Benoit, On Nieuwland Numbers and Polar Duality, 2026, https://arxiv.org/abs/2608.14912 and Steininger, Yurkevich, The Nieuwland Number of the Octahedron, 2026, https://arxiv.org/abs/2609.10788
- says: The largest octahedron that passes straight through a unit octahedron has scale 3√2/4, about 1.0607, the same as for the cube (Theorem 14 of the first, Theorem 1 of the second). The first paper turns a passage of P through Q into one of the polar body of Q through the polar body of P, under a condition on the certificate (Theorem 10). It also shows that the best scale of a convex polytope through itself can be found in polynomial time (Theorem 18).
- read: theorems
- gives: An exact upper limit for the print margin of the octahedron, and a finite method for other solids.
- limits: Both are preprints. Straight passages only. Duality needs its condition and is not proved for every pair. The polynomial bound rests on quantifier elimination, which the authors call very slow.
- use: Offer cube and octahedron tunnels as a matched pair with the same margin, about 6 percent of size for walls and gap together. For other solids use numerical search, since the algorithm is a proof of principle.
- for: bound T example
- where: research/puzzles/cage_tolerance.md research/background/precedents.md

### stable_not_uniform
- cite: Bezdek, Bezdek, Connelly, Finite and uniform stability of sphere packings, Discrete and Computational Geometry 20 (1998), https://link.springer.com/article/10.1007/PL00009374
- says: In the cubic lattice packing of equal balls in dimension at least 2, every finite set of balls is held fixed by the others (Corollary 4.1). Yet for every eps some finite set can be rearranged with every ball moving less than eps (Theorem 3.1). So no single eps works for all sizes. The packings D_d and A_d for d at least 3 do have one such eps (Theorem 2.9.1), and so does the triangular disc packing with one disc removed (Theorem 2.8.1, first proved by Bárány and Dolbilin).
- read: theorems and the proof of Theorem 3.1
- gives: Exactly stuck at every size does not imply one safe looseness for every size. Whether it does depends on the pattern.
- limits: Balls, not blocks or bars. Eps measures how far balls move, not a printed gap. The method gives no explicit eps by itself (Remark 2.7.2).
- use: When a grid design is enlarged, check the allowed gap again at the new size. Before promising one printed gap for a whole family, prove a bound that does not depend on size.
- for: T bound example
- where: research/background/precedents.md

### connector_capacity
- cite: Huntley, Murugan, Brenner, Information capacity of specific interactions, PNAS 113, 2016, https://arxiv.org/abs/1602.05649
- says: Locks and keys bind in a mixture at equilibrium. Capacity is the largest information between a lock and the key bound to it. With random codes, adding pairs past some number lowers the information. Codes of 10 sites in 4 colours reach 5.5 bits near 146 pairs, which act like about 44 independent ones. Profiles of 10 bars reach 7.8 bits at similar strength. Capacity of colour codes grows in proportion to length. Capacity of profiles falls fast once the reach of the attraction exceeds the feature size.
- read: abstract and main results
- gives: In this model shape profiles tell partners apart better than colour codes of equal length and strength. A wrong profile typically touches in one place, while a wrong colour code touches everywhere.
- limits: Computed from a model of sticky particles with thermal motion, not proved, and not about rigid printed parts pushed by hand. Numbers depend on the chosen energies.
- use: As a rule of thumb to test, when many connectors must each fit one partner, make the teeth taller than the clearance and lengthen the profile before adding pairs. For exact counts of rigid teeth use the comb fit results.
- for: T bound
- where: research/puzzles/comb_fit.md

### interlocked_polygon_logic
- cite: Demaine, Demaine, Uehara, Any monotone function is realized by interlocked polygons, Algorithms 5 (2012), https://doi.org/10.3390/a5010148
- says: Theorem 1: for every monotone Boolean function f of n variables there are O(n) simple polygons in the plane, interlocked as a set, with one polygon for each variable. Removing some of these n frees all the remaining ones iff f is true for the removed set. Deciding whether given polygons are interlocked is PSPACE-complete, even if all but one are rectangles. Sets of convex polygons are never interlocked.
- read: theorems
- gives: Flat pieces that fall apart exactly when a chosen rule on removed keys holds. The gadgets are wire, and, or, split, turn and crossing.
- limits: Removal means lifting a piece out of the plane. The other pieces are helpers, and removing those is not covered. Making every piece a variable is open. No clearance is treated.
- use: Make a flat tray under a clear lid, with holes over a few keys that lift out. Any two of three keys, or another chosen rule, lets the rest slide apart. The authors draw small sets freed by any one, two or three pieces.
- for: M example
- where: research/universal/compact_machine_prior.md

### interlocked_open_rods
- cite: Demaine, Langerman, O'Rourke, Snoeyink, Interlocked open linkages with few joints, SoCG 2002, https://doi.org/10.1145/513400.513424; Glass, Langerman, O'Rourke, Snoeyink, Zhong, A 2-chain can interlock with a k-chain, 2004 (preprint), https://arxiv.org/abs/cs/0410052
- says: A k-chain is an open chain of k thin bars in space. With free ball joints, two 3-chains or one 4-chain always separate, even with any finite number of 2-chains (Theorems 1 and 2). Three 3-chains can interlock (Theorem 9), and so can a 3-chain with a 4-chain (Theorem 11). If each joint keeps its angle, two 3-chains can (Corollary 21). The second paper interlocks a free 2-chain with a 16-chain.
- read: theorems
- gives: The smallest tangles of open rods that cannot come apart without any closed ring. With free joints the total number of middle bars decides. Fewer than three always separate, and three or more can interlock when the end bars are long.
- limits: Bars have no thickness. The least number of bars that holds a free 2-chain is open there. The first paper expects it to lie between 6 and 11.
- use: Link three zigzag rods with ball joints for a tangle with no loops. The proof makes end bars at least three times the middle bars. An interlocked set has no solution, so shorten one end bar until search finds an escape.
- for: bound example
- where: research/background/topology.md

### locked_with_slack
- cite: Connelly, Demaine, Rote, Infinitesimally locked self-touching linkages with applications to locked trees, Physical Knots, AMS (2002), https://erikdemaine.org/papers/InfinitesimallyLocked_LasVegas/
- says: Plane linkages whose bars touch but do not cross. Theorem 8.1: if the touching position is rigid, it is strongly locked. That means for every ε there is a δ such that every linkage within δ of it stays within ε of its start. Infinitesimal rigidity implies rigidity (Lemma 6.1), and linear programming can test it (Lemma 7.2). Under that stronger condition the proof of Theorem A.1 makes δ computable. For one tree, δ = 3·10^-8 keeps it within 0.0001.
- read: theorems
- gives: A test on the ideal touching design that carries over to some real looseness in position and bar length.
- limits: Plane bars of zero thickness, not solids. The general formula gives a δ far too small for printing. The authors state without proof that the same tree is locked at 0.00005 and open at 0.001. Failing the test does not prove that a linkage opens.
- use: Model a flat lock at zero clearance, run the linear program, then look for the true slack by search. The same plan of touching model, rigidity and bound could be tried for solid bars.
- for: T
- where: research/universal/guided_robustness.md

### flat_bar_chains_open
- cite: Connelly, Demaine, Rote, Straightening polygonal arcs and convexifying polygonal cycles, Discrete and Computational Geometry 30 (2003), https://doi.org/10.1007/s00454-003-0006-7
- says: Take finitely many disjoint chains of bars in the plane, open or closed, with none inside a closed one. Theorem 1: one motion without crossings makes every open chain straight and every closed chain convex. Until the chains have moved apart, no distance between two joints ever shrinks.
- read: theorems
- gives: A flat hinged bar chain, alone in the plane, has no dead end. Any trap must come from something else.
- limits: Bars have no width. No walls, branches, pins or joint stops. Trees in the plane can lock. For chains with wide links see `slender_chains`.
- use: Do not search for a lock in a plain flat chain. Add a frame, a branch or wide links first, and look for the trap there.
- for: limit
- where: research/background/folding.md

### locked_space_chains
- cite: Biedl, Demaine, Demaine, Lazard, Lubiw, O'Rourke, Overmars, Robbins, Streinu, Toussaint, Whitesides, Locked and unlocked polygonal chains in three dimensions, Discrete and Computational Geometry 26 (2001), https://doi.org/10.1007/s00454-001-0038-7, https://arxiv.org/abs/cs/9910009; Demaine, Demaine, Langerman, Vervier, Locked thick chains, EuroCG 2009, https://erikdemaine.org/papers/ThickChain_EuroCG2009/
- says: Bars joined by ball joints in space. An open chain with a simple orthogonal projection straightens in O(n) moves (Theorem 2.1). An open chain of five bars with long end bars can be locked, and so can an unknotted closed chain. A simple closed chain lying in a plane can be made convex through space (Theorem 5.1). In the second paper every simple chain of four thick bars straightens (Theorem 2), while thick chains of five can lock with longest to shortest ratio below 3 (Theorem 5).
- read: theorems
- gives: Five bars are the fewest for an open chain that locks by itself. Thick bars lock with shorter end bars than the thin example.
- limits: Ideal ball joints. Whether an open chain of equal bars can lock is open in both papers. The first also leaves open how hard the decision is.
- use: Five rods on ball joints make a tangle that looks like a loose knot. Print the end bars as telescopes, so that shortening one could be the key. Search for the length at which it opens, since the papers only bound it.
- for: bound example T
- where: research/background/topology.md

### aperiodic_monotile
- cite: D. Smith, J. S. Myers, C. S. Kaplan, C. Goodman-Strauss, An aperiodic monotile, Combinatorial Theory 4(1), 2024, https://arxiv.org/abs/2303.10798 and A chiral aperiodic monotile, Combinatorial Theory 4(2), 2024, https://arxiv.org/abs/2305.17743
- says: The hat is a flat piece made of eight kites. Copies of it fill the plane, and no filling repeats by a shift (first paper, Theorem 1.1). No colours or extra rules are needed, but fillings use mirrored copies. The Spectre is a family of shapes with changed edges. It fills the plane without mirrored copies, never with a repeating pattern, and every tile lies in a unique endless hierarchy of larger clusters (second paper, Theorem 2.2).
- read: abstracts and main theorems
- gives: One shape whose outline alone forces a hierarchy of clusters at every scale.
- limits: The theorems are about the whole plane. They give no number of ways to fill a finite frame and no measure of difficulty. Both proofs of the hierarchy use computer case checks.
- use: Print one kind of piece and a frame cut from a large cluster. The Spectre suits pieces with a top and a bottom face, because no piece has to be turned over.
- for: example
- where: research/background/precedents.md

### tilt_assembly
- cite: Becker, Fekete, Keldenich, Krupke, Rieck, Scheffer, Schmidt, Tilt Assembly: Algorithms for Micro-Factories That Build Objects with Uniform External Forces, ISAAC 2017, full version https://arxiv.org/abs/1709.06299
- says: Unit tiles arrive one by one along straight grid lines and stick to the growing shape. A flat shape can be built exactly when it can be taken apart by straight single removals that keep the rest connected (Theorem 2). Without holes this is decided in O(N log N) time (Theorem 5). A fixed maze then makes D copies in O(N + D) unit steps (Theorem 6). Finding the largest buildable part is polyAPX-hard, even for tree shapes (Theorem 8). For shapes of cubes, deciding buildability is NP-hard from above and four sides (Theorem 15) or from any direction (Theorem 16).
- read: theorems
- gives: A greedy test with no search for flat shapes without holes. In space there is no polynomial test unless P = NP.
- limits: Single tiles only. Pieces of several cells are not covered.
- use: Run the greedy test to see whether a flat picture without holes can be filled by pushing sticking tiles in from the edge.
- for: M limit cost
- where: research/background/physics.md

### rings_that_hold
- cite: Bárány, Zamfirescu, Holding Circles and Fixing Frames, Discrete & Computational Geometry 50, 2013, https://doi.org/10.1007/s00454-013-9549-2, and Bárány, Maehara, Tokushige, Tetrahedra Passing through a Triangular Hole, and Tetrahedra Fixed by a Planar Frame, Computational Geometry 45, 2012, https://doi.org/10.1016/j.comgeo.2011.07.004
- says: A rigid flat ring without thickness holds a convex solid if it cannot be moved off it without cutting in. A triangular ring can always slip off. Every other convex ring fixes some tetrahedron in its plane (Theorems 1 and 4, 2012). Circles of diameter from 1/√2 to just below 0.896 hold a regular tetrahedron of edge 1. For some solids the sizes of holding circles form infinitely many separate ranges (2013). A solid passes a triangular hole exactly when it fits the straight prism over it (Theorem 2, 2012).
- read: theorems
- gives: Exact facts on which ring shapes can trap a convex solid, and that a larger ring can hold where a smaller one does not.
- limits: Rings have no thickness. Counts of moves to get a ring off are not studied. Fruchard (https://arxiv.org/abs/1004.5255) shows that the diameter of a holding circle is always more than 2/3 of the width of the solid, and that 2/3 is best possible.
- use: A ring trapped on a plain convex solid, with the ring size as the only secret. Avoid triangular rings for traps. Search ring sizes for a solid with several separate holding ranges.
- for: bound example T
- where: research/background/topology.md research/background/precedents.md

### rope_length_locks
- cite: Coward, Hass, Topological and Physical Link Theory Are Distinct, Pacific Journal of Mathematics 276, 2015, https://arxiv.org/abs/1203.4019
- says: Two closed ropes of radius 1 keep their thickness and their lengths. There is a pair that comes apart when rope may stretch but never when lengths are fixed (Theorem 1.1). In the example one rope is an unknotted ring of length 4π+4 and the other is knotted. Any motion that separates the pair needs that ring to be at least 4π+6 long (Theorem 1.2).
- read: theorems
- gives: A proof that size alone can lock two ropes that are not linked, with an explicit length for one of them.
- limits: It is not shown that a ring of 4π+6 comes off. The knotted rope has no stated length. Kusner and Kusner (https://arxiv.org/abs/1908.05610, preprint) give two forms of one link, both of least total length, with no thick motion between them even if the ropes may trade length.
- use: A rope puzzle whose lock is the length of a loop. A kit could offer a short ring and a clearly long one and ask which comes off. Topology tests alone cannot certify such a puzzle.
- for: limit example T
- where: research/background/topology.md

### all_parts_at_once
- cite: Lu, Chen, Liu, Song, Computational Design of Coordinate-Motion Assemblies, SIGGRAPH Conference Papers, 2026, https://doi.org/10.1145/3799902.3811068
- says: Solid parts with flat contacts should come apart only by all moving at once. With one part held, there is exactly one starting motion, up to speed, when three things hold: no contact blocks the motion, at least one contact opens, and the contacts that slide block every motion at right angles to it in the space of joint velocities (Proposition 3.3). The parts must also all move differently. Linear programs test this. A search then shapes parts for a given outer form and given directions.
- read: theorems
- gives: An exact first-order test for one and only one way to begin opening a kit. Five printed kits opened as planned.
- limits: First order only. The motion may stop being unique after a finite step, and the finished solids must be checked again. No play is modelled.
- use: A burst puzzle where nothing starts to move until every part is pulled together. The same test can certify that a guide leaves exactly one joint motion at the start.
- for: T M example
- where: research/puzzles/false_twin.md research/background/motion.md

### platonic_layers_lock
- cite: Kanel-Belov, Dyskin, Estrin, Pasternak, Ivanov-Pogodaev, Interlocking of Convex Polyhedra: towards a Geometric Theory of Fragmented Solids, Moscow Mathematical Journal 10, 2010, https://arxiv.org/abs/0812.5089
- says: Convex blocks fill a layer and no single block can move while the others stay. For a layer built by translations of finitely many polyhedra, each block is locked against sliding exactly when the polygon cut by its contact planes shrinks to nothing both upward and downward (Theorem 1). Sliding locks also stop turning if one ball inside the block touches the faces that stop it going up and another touches those that stop it going down (Theorem 2). Such layers exist for all five regular solids.
- read: proof
- gives: A flat drawing test for interlocking walls of equal convex blocks.
- limits: One block moves at a time and the edge of the layer must be held. Groups and gaps are not treated. Whether sliding locks always stop turning is left open.
- use: A tray of equal tetrahedra or cubes where no single block leaves until the frame opens. Check groups of blocks separately. Goertzen (https://arxiv.org/abs/2405.15080, preprint) makes more candidate blocks from wallpaper patterns.
- for: example T
- where: research/puzzles/cage_tolerance.md

### through_its_own_hole
- cite: Steininger, Yurkevich, A Convex Polyhedron without Rupert's Property, preprint, 2025, https://arxiv.org/abs/2508.18475
- says: A solid has the property of Rupert if a straight tunnel can be cut through it that lets an equal copy pass. The cube has it, and so do the other regular solids. The paper gives an explicit convex polyhedron without it (Theorem 1), by a computer search with error bounds.
- read: theorems
- gives: A counterexample: not every convex polyhedron can pass through itself. It is a preprint, and the proof rests on computation.
- limits: Straight passage only. De Oliveira, Khovanova and Shpilman (https://arxiv.org/abs/2606.26135, preprint) treat pairs of convex solids: a solid has no partner such that each can pass through the other exactly when it has constant width.
- use: Pairs of solids where each fits through the other make a surprising kit. Every convex solid not of constant width has a long thin flat bar as partner. The width of the bar must lie between the least and greatest widths of the solid.
- for: example limit
- where: research/background/motion.md

### loose_squares_sizes
- cite: Plachta, Configuration spaces of squares in a rectangle, Algebraic and Geometric Topology 21 (2021) 1445-1478, https://doi.org/10.2140/agt.2021.21.1445
- says: n labelled equal squares slide without turning in an a by b rectangle. As they grow, the shape of the position space can change only at sides a/k or b/l with k and l at most n (Corollary 15). Between two such sizes one space retracts onto the other (Theorem 16, Corollary 17). With a at most b, side a/n is a true change if b > a(2n-1)/n (Theorem 19). If two more squares would fit and the side is at most a/2, every order is reachable (Proposition 21).
- read: theorems
- gives: `tolerance_topology` for flat faced parts in the simplest case, with the full list of sizes at which play matters.
- limits: Equal squares in a rectangle, no turning.
- use: Print the squares a little under nominal. The space keeps its shape unless the printed size, or one between it and nominal, fits k squares exactly across a side for some k up to n.
- for: T bound
- where: research/background/precedents.md

### jamming_test
- cite: Donev, Torquato, Stillinger, Connelly, Jamming in Hard Sphere and Disk Packings, Journal of Applied Physics 95, 989, 2004, https://www.math.utah.edu/~golden/resources/theo/Jamming_LP.JAP.pdf
- says: Defines three strengths of jamming for discs and balls: no single body can move, no finite group can move together, and no group can move even if the boundary deforms without gaining volume. The test puts a random force on every body and solves a linear program with linearised contact limits. If nothing moves, the force is reversed and the test repeated. A second version handles packings with gaps. In their computed samples, disordered equal discs at density about 0.83 could still move in groups.
- read: definitions, method and results
- gives: A method for deciding whether many loose parts are stuck together when no single part can move.
- limits: The densities are numerical, for periodic samples. Discs and balls only. Bodies rattling in a cage are removed first. The full algorithm is in https://arxiv.org/abs/cond-mat/0208502, of which only the abstract was read.
- use: Test a tray of discs for a hidden group move, or for a start that is truly locked.
- for: T example
- where: research/background/packing.md

### two_block_interlock
- cite: Zhang, Koga, Balkcom, Interlocking Block Assembly With Robots, IEEE Transactions on Automation Science and Engineering 18 (3), 2021, https://doi.org/10.1109/TASE.2021.3069742, open copy https://par.nsf.gov/servlets/purl/10316181
- says: A layout algorithm fills a voxel model, each voxel first split into eight, with two block shapes: a cube and a post two units high. Tenons, dovetails and two-way joints connect them, and straight axis moves assemble them. The result is k-interlocked: with k key blocks fixed to a neighbour, no split into two groups can separate. Here k counts the connected layer pieces with nothing directly above. This is argued by construction, not stated as a numbered theorem. Theorem 1 concerns time only: a solid cube of N squares can be built in parallel in O(N^(1/3)) steps.
- read: full, except the robot control part
- gives: Two part shapes whose interlock holds at any size, with no test of every group of parts. Planned: a bunny of 7337 blocks and a chair of 472. Built: a simplified chair of 406 blocks by hand, and 48 blocks by two robot arms.
- limits: Rigid blocks and axis translations only, so turning is not excluded by the proof. The printed chair legs were loose. Tongues were slightly smaller than slots, with no value stated, and friction let blocks turn a little and jam.
- use: Hold a large machine frame together with two printed block types and one key at the top. Reuse the staged argument: show that a small group acts as one solid while its key stays, then treat it as one part.
- for: M bound example
- where: research/background/synthesis.md research/background/precedents.md

### recursive_interlock_rule
- cite: Song, Fu, Cohen-Or, Recursive Interlocking Puzzles, ACM Transactions on Graphics 31 (6), article 128, 2012, https://sutd-cgl.github.io/supp/Publication/papers/2012-SIGAsia-InterlockPuzzle.pdf
- says: Peel pieces P1, P2 and so on from a voxel solid, and let Ri be what is left after Pi. P1 must leave by one straight move, in exactly one direction. For each later i, among the three bodies P(i-1), Pi and Ri, Pi must be unable to move, and so must P(i-1) with Pi together. Once P(i-1) is gone, Pi must come out of Ri. Pieces and rests stay connected. Then the whole set interlocks with P1 as its only key, and so does each later stage. The proof is by induction (Appendix B, Lemmas 1 to 3).
- read: full, with the proof
- gives: The rule and proof behind `interlocking_tests`. A check on three bodies at each step replaces a check of every subset of pieces.
- limits: Translations along the three axes only. Turning is not considered. The rule is sufficient, not necessary, and does not say how many pieces a given shape allows.
- use: When a generator carves a case or a stack of plates, test the newest piece with the one before and the rest, and keep the induction as the certificate. The order of taking apart is then forced.
- for: M bound
- where: research/background/synthesis.md research/background/motion.md

### motion_cone_joint
- cite: Wang, Song, Pauly, MOCCA: Modeling and Optimizing Cone-joints for Complex Assemblies, ACM Transactions on Graphics 40 (4), article 181, 2021, https://sutd-cgl.github.io/supp/Publication/papers/2021-SIGGRAPH-ConeJoint.pdf
- says: The small motions a joint allows form the dual cone of its contact normals, each extended by its turning moment. This cone is convex even for curved contact faces (from Theorem 3.1). If only some contact points are sampled, the cone found contains the true one (Theorem 3.2), so a motion blocked by the sample is blocked by the full joint. The allowed motions lie inside a chosen closed convex cone exactly when the dual of that cone lies inside the cone of contact normals (from Lemma 3.3).
- read: theorems and the sections that use them
- gives: A way from a list of allowed directions to the contact faces a joint needs, and a one-sided check for curved faces that errs on the safe side. The theorems are standard convexity facts applied to joints.
- limits: First-order, rigid and without friction. The sampled check can allow a motion that the real joint blocks. The search that shapes a whole assembly is numerical and may fail.
- use: Specify a key or a lid by the cone of directions in which it may leave, then place faces whose normals span the dual cone. Check curved stops and round pins with a few sampled points.
- for: M A bound
- where: research/background/motion.md research/background/synthesis.md

### round_slide_fits
- cite: Passeraub, Allen, Clark, Miles, Berns, Pearson, Allred, Brooks, Hugon, A Study of Fit and Friction Force as a Function of the Printing Process for FFF 3D-Printed Piston-Cylinder Assembly, Journal of Manufacturing and Materials Processing 8, 249, 2024, https://doi.org/10.3390/jmmp8060249, with Sojoodi Farimani, de Rooij, Hekman, Misra, Frictional characteristics of Fusion Deposition Modeling (FDM) manufactured surfaces, Rapid Prototyping Journal 26, 2020, https://doi.org/10.1108/RPJ-06-2019-0171
- says: The first paper slid printed PLA pistons in cylinders of 20 mm bore, layers 0.20 mm. For computed diameter clearances of 0.014, 0.065, 0.105, 0.128 and 0.160 mm, the largest steady friction was 31.2, 12.8, 6.6, 1.4 and 0.8 N. A fitted line reaches zero near 0.207 mm. Turning the piston by 45 or 90 degrees changed friction by 67% to 670%. Its average relative spread was 86% across bed positions and 48% at one fixed position. In the second paper, friction between flat printed faces grew with load, fell with speed and had no steady trend with area.
- read: first paper full text with tables, second paper abstract only
- gives: Measured numbers for one printed sliding pair. Friction falls fast between 0.10 and 0.16 mm on the diameter, and rises and falls as layer ridges pass.
- limits: One plastic, one printer and round parts for the five fits. Measured clearances scattered widely, some below zero, so the computed ones are estimates. Thinner layers loosened the fit only at some bed positions. Flat bars need their own test.
- use: Keep a printed pin from turning while it slides, and test it at the bed position of the final print. Start a round pin near 0.2 mm on the diameter, then confirm on the real printer.
- for: T example
- where: guides/print_fit.md research/background/physics.md

### steady_dissection
- cite: Tang, Song, Wang, Deng, Fu, Liu, Computational Design of Steady 3D Dissection Puzzles, Computer Graphics Forum 38 (2), 2019, https://sutd-cgl.github.io/supp/Publication/papers/2019-EG-3DDissection.pdf
- says: One set of pieces builds two voxel shapes, and both stay together. The paper weakens interlocking. Apart from one or a few keys, every piece and every group may be free along at most one axis direction, and friction is assumed to hold that one. Rules on the newest piece, its neighbours and the rest are stated to be enough for this in the whole assembly, with the proof in a supplement.
- read: full, without the supplement that holds the proof
- gives: A local test for a weaker lock that leaves enough freedom for pieces to serve two shapes. Inputs were usually 8 to 35 voxels on a side, cut into 10 to 30 pieces. Several printed puzzles survived shaking and an 80 cm drop onto a blanket.
- limits: Axis translations only. Friction is assumed, not modelled. The method may change the input shapes, so it is no dissection theorem for given shapes. The gap between parts is called small and not stated.
- use: Make a kit whose parts build two different solid goals. Allow one free direction per piece when a full lock leaves no design.
- for: M example
- where: research/background/precedents.md research/background/packing.md

### physics_disassembly
- cite: Tian and others, Assemble Them All: Physics-Based Planning for Generalizable Assembly by Disassembly, ACM Transactions on Graphics 41 (6), article 278, 2022, https://arxiv.org/abs/2211.03977, and Lei, Lipovetzky, Ehinger, State-Based Disassembly Planning, AAAI 2025, extended version https://arxiv.org/abs/2501.05156
- says: The first planner pushes and turns parts in a rigid-body simulator and searches the reached positions breadth first. Within 300 seconds each it freed 99.8% of a large set of two-part assemblies, against 84.5% to 97.8% for other planners. On 24 assemblies that need turning, with 600 seconds each, it freed 70.8%. The second planner stores the reached states. With two hours each it took apart 4135 of 4196 assemblies of three or more parts, against 3976 for the first planner.
- read: sections on method, results and limits
- gives: Success rates for a search by simulation that includes turning. No proof is given.
- limits: A failure proves nothing. A success needs a second exact check, since the second paper saw wrong collision tests and paths through solid. Both leave out gravity and friction. They move one part at a time, except in a small three-part example.
- use: Look for an unwanted escape that turns or tips, where a grid search is blind. Replay any path found in an exact checker. Never use its silence as proof that a part is caged.
- for: bound example
- where: research/background/verification.md research/background/search_design.md

### interlock_free_packing
- cite: Cui, Rong, Chen, Matusik, Dense, Interlocking-Free and Scalable Spectral Packing of Generic 3D Objects, ACM Transactions on Graphics 42 (4), article 141, 2023, https://doi.org/10.1145/3592126
- says: Objects are placed on a voxel grid with a fast Fourier transform. Ray casts and then a flood fill ask whether an object can travel out past the others by translations. Objects that can leave are removed, and the test repeats. If none can leave, the smallest are taken out, and put back later only where the flood fill reaches. The finished packing therefore comes with an order of removal.
- read: method and results
- gives: 6596 shapes packed into one block at 35.77% density, against 40.28% without the check. On smaller sets the check cost 0.03 to 1.9 points of density. A printed tray at 34.25% was taken apart.
- limits: Translations only, and the flood fill moves one object at a time. A failed check does not prove that objects are locked, since turning or joint moves might free them. Dense packing is a heuristic with no bound.
- use: Fill a print tray with a whole kit and know that the parts can be lifted out. The same flood fill is a fast translation-only escape test for one loose part inside a case.
- for: cost example
- where: research/background/packing.md research/background/verification.md

### imaginary_cubes
- cite: Tsuiki, Imaginary cubes: objects with three square projection images, Bridges 2010, 159-166, https://www.i.h.kyoto-u.ac.jp/users/tsuiki/papers/Bridges-tsuiki.pdf, and the puzzle's solution page, https://www.i.h.kyoto-u.ac.jp/users/tsuiki/3H6T/solution-e.html
- says: A convex body shows the same three square shadows as a cube exactly when it lies in the cube and touches all 12 edges. The smallest such bodies fall into 16 classes up to rotation, 15 if mirror images count as equal. Every n by n Latin square gives n² small cubes with three full square shadows. Three hexagonal bipyramids and six triangular antiprismoids of this kind go into a box of twice the cube's side, with no gaps between pieces, in one way up to rotation.
- read: proof for the classes, secondary for the packing, which the author's page states without proof
- gives: An exact test for three square shadows, and a sold packing puzzle built on it.
- limits: With gaps allowed the nine pieces fit in many other ways.
- use: Solids that look wrong but sit snugly in a clear cube. Finding the pose is the puzzle and the three square views confirm it.
- for: example
- where: research/background/precedents.md

### joint_opening_cone
- cite: Bell, An Initial Attempt at a Mathematical Treatment of Translational Coordinate-Motion Puzzles, Bridges 2024, https://archive.bridgesmathart.org/2024/bridges2024-187.pdf
- says: Give each part a fixed direction and speed. Parts that open with at least three different velocities move in coordinate motion. If joint openings can be added, all of them form a cone, and its number of independent parameters D counts the ways to start. The Platonic solids, cut as in the paper, have D=1 except the octahedron, which has D=3. The Maze Pennyhedron has four parts and D=2. A pin in a maze on its faces turns opening into a walk in a plane.
- read: full
- gives: A built solid whose joint opening has two free parameters, with a hidden maze choosing the route through them.
- limits: Translations only, no numbered theorems. That openings add up must be checked for each puzzle and fails for one shown. First order uniqueness is in the related entry `all_parts_at_once`.
- use: Put a small planar map from our library into the opening plane of a four-part solid. The parts show the opening, and the hidden pin decides the route.
- for: M D example
- where: research/background/motion.md research/puzzles/false_twin.md

### fewest_pieces_no_slide
- cite: Amano, Nakano, Yamazaki, Anti-Slide, Journal of Information Processing 23(3), 2015, 252-257, https://www.jstage.jst.go.jp/article/ipsjjip/23/3/23_252/_pdf
- says: Pieces of 2 by 2 by 1 cells lie on the grid in a box so that no single piece can slide along an axis, without friction. The fewest are 12 in a 4 by 4 by 4 box, 24 in 5 by 5 by 5 and 12 in 6 by 6 by 2. As cubic boxes grow, the least filling is at most 2/3 (Theorem 2) and at least 0.288 (Theorem 4). Large boxes cannot have an empty inner block of 5 by 5 by 2 (Lemma 3).
- read: full
- gives: A goal that hands can test: shake the box and nothing moves. A box one quarter empty can still hold every piece.
- limits: Small cases and lower bounds rest on integer programs. Each piece is tested alone, so groups might still slide together. Pieces off the grid and real gaps are not treated.
- use: Give twelve equal slabs and a clear 4 by 4 by 4 box. The win is silence when shaken. Check joint slides of groups before printing.
- for: bound example T
- where: research/background/packing.md

### ribs_of_120_cell
- cite: Schleimer, Segerman, Puzzling the 120-cell, long version of Notices Amer. Math. Soc. 62(11), 2015, 1309-1316, https://arxiv.org/abs/1310.3549
- says: Curved ribs are cut from a projection of the 120-cell, a four-dimensional body, and joined into burrs. Any such puzzle uses at most six inner ribs, at most six outer ribs and at most ten of both (Theorem 7.3). Listed examples reach the bounds. The proof counts the equal cells in each layer, since cells of different layers are not congruent.
- read: theorems, construction and catalogue
- gives: One set of a few rib shapes builds many different burrs, and a counting bound limits the search for more.
- limits: No theorem says which sets can be put together. One plastic puzzle seems to need slight bending, and the authors could not solve a similar one in metal.
- use: Offer one box of ribs with several goal pictures. Sizes by layer act as a built-in key for where a rib belongs. Test fit in the printing material.
- for: limit example T
- where: research/puzzles/cage_tolerance.md

### six_piece_burr_counts
- cite: Cutler, A Computer Analysis of All 6-Piece Burrs, 1994, https://billcutlerpuzzles.com/docs/CA6PB/index.html
- says: A computer count of all six-piece burrs cut from standard sticks. There are 837 pieces and 35,657,131,235 assemblies up to symmetry, of which about 5.95 billion come at least partly apart. The level is the number of moves until the first part comes off. It is at most 12, and at most 10 if the assembly is the only solution for its pieces. With the 59 pieces that simple notches can make, these limits are 10 and 5, and 139 burrs have level 5 and one solution.
- read: main tables and parts of the text
- gives: A finished count for the best known interlocking form, with a ceiling on its level.
- limits: A computer result, not a proof. Only straight moves of cube-built sticks count. Full disassembly was checked only for high levels and samples.
- use: Spend design time on other frames or on burrs with a goal beyond taking apart. Use the level limits as a yardstick for Interlocks.
- for: limit example
- where: research/background/precedents.md

### cell_decomposition_rocq
- cite: Bertot, Portet, Formally Verifying a Vertical Cell Decomposition Algorithm, ITP 2025, https://doi.org/10.4230/LIPIcs.ITP.2025.24
- says: A point moves in a box among straight segments. None is vertical, and they meet only at their ends. Rocq checks a program that cuts the free space into triangles and trapezoids with openings on the sides. No segment meets the inside of a cell or an opening, and each cell contains its chosen centre. Positions in special alignment are handled. The result holds over every ordered field of the needed kind, so exact fractions suffice.
- read: full, apart from the details of the longer lemmas
- gives: A checked safe map of rooms and openings for a flat motion, from exact coordinates.
- limits: Not proved: that the cells cover all free space, or that neighbours with a safe passage share an opening. So a missing route proves nothing. A point only, with no turning. We found no formal proof for the swept area of a turning part.
- use: Shrink a sliding pin to a point and widen the walls to outlines with straight sides, none vertical. The map then certifies each route that the solution uses. Closed routes need a separate argument.
- for: M T
- where: research/background/motion.md research/background/planning.md

### woven_stick_frames
- cite: Millar, Schulze, Theran, On weavings, grillages, tensegrities, and frameworks, preprint, 2026, https://arxiv.org/abs/2606.02397
- says: Straight sticks cross in a plane with a fixed over and under pattern. It is flat if no small lifting keeps the pattern, other than moving the whole plane. Theorem 4.6: this holds exactly when no lifting exists with the sticks joined at the crossings, and some balanced set of contact forces presses at every crossing. Theorem 4.8 turns this into stiffness of a matching cable and strut frame. A flat weave of n sticks needs at least 2n - 2 crossings. Theorem 4.9: flatness survives small changes.
- read: theorems
- gives: A linear test for whether bare sticks lock each other flat. At exactly 2n - 2 crossings no single crossing can be spared, by the count.
- limits: A preprint. Ideal straight lines and small liftings. Sliding along the sticks is not treated.
- use: Start from a crossing pattern that is flat when joined and has 2n - 2 crossings. If its one force balance is nonzero at every crossing, its signs give the over and under pattern. The frame locks flat only when the last crossing is right.
- for: example bound T
- where: research/puzzles/weave_puzzle.md research/bars/weave_board.md

### brick_overhang
- cite: Paterson, Zwick, Overhang, American Mathematical Monthly 116, 2009, https://arxiv.org/abs/0710.2357; Paterson, Peres, Thorup, Winkler, Zwick, Maximum Overhang, American Mathematical Monthly 116, 2009, https://arxiv.org/abs/0707.0093
- says: Equal bricks of length 1 lie flat in side view, without friction. A balanced stack of n bricks reaches at most 6 times the cube root of n past the edge (second paper, Theorem 2.3). Some stack reaches at least the cube root of 3n/16, less 1/4 (first paper, Theorem 4.4). If a single column carries the top brick, the reach is below ln n + 1, even with counterweights (Corollary 3.7). Whether a given stack balances is a linear system of size proportional to n (Theorem 2.2).
- read: theorems
- gives: The right growth of the reach, and a fast exact balance test. Best reach found by numerical search for 3, 4, 5 and 10 bricks: 1, 1.168, 1.305 and 1.787. A stack of 111 bricks reaches 3.
- limits: Side view only. Balanced does not mean steady against a push. The laying order is a separate matter, and the best shapes need small changes to be laid one by one.
- use: Run the linear test after each placement in a block building puzzle. To force two bricks onto one level, ask for a reach above half of 1 + 1/2 + ... + 1/n, the best with one brick per level. Three bricks reaching 1 is the smallest case.
- for: bound cost
- where: research/background/physics.md research/puzzles/puzzle_ranking.md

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

### jigsaw_uniqueness
- cite: Martinsson, A linear threshold for uniqueness of solutions to random jigsaw puzzles, Combinatorics, Probability and Computing 28, 2019, 287-302, https://arxiv.org/abs/1701.04813
- says: Cut an n by n jigsaw and give each edge one of q shapes at random, independently and with equal chance. Border edges get shapes too. Pieces may turn but not flip. With probability tending to 1 as n grows, there are at least two truly different solutions when q is between 2 and (2/sqrt(e))n. When q is at least a fixed factor above 2n, all solutions agree up to turning the whole puzzle, swapping equal pieces and turning symmetric ones. When q/n tends to infinity only turning the whole puzzle remains (Theorem 1.1).
- read: theorems
- gives: How many edge shapes a random square puzzle needs before shape alone fixes the answer. The number grows with the side and not with the number of pieces.
- limits: The constant between 2/sqrt(e) and 2 is not settled by it. It is a statement about large random puzzles. It says nothing about a designed puzzle.
- use: A random generator for a large n by n matching puzzle should use clearly more than 2n edge shapes, or test for second solutions. Far fewer shapes leave many accidental answers.
- for: bound
- where: research/background/search_design.md research/background/packing.md

### rules_in_the_parts
- cite: Zhang, Norman, Representations in Distributed Cognitive Tasks, Cognitive Science 18, 1994, 87 to 122, https://pages.ucsd.edu/~scoulson/203/zhang.pdf
- says: Measured on people. Three-object versions of the Tower of Hanoi kept the same states and moves. Some rules were only told, others were enforced by the objects. With 18 students and the same three rules, all rules told was clearly worse in time, steps and errors than two enforced. Against one enforced, only the gap in errors was firm. One and two enforced did not differ significantly. Every error broke a told rule. With 24 other students and one told rule, nobody made an error.
- read: experiments 1A, 1B and 2, discussion
- gives: Difficulty is not a function of the state graph alone. Who enforces the rules also counts.
- limits: Small groups and tiny puzzles, with shortest solutions of at most 8 steps. In the coffee cup version one enforced rule rested on not wanting to spill, not on a physical block.
- use: Let the solid parts block illegal moves where they can, so that fewer rules must be told. Do not compare solver numbers between a printed puzzle and a version with written rules.
- for: M example
- where: research/background/human.md

### wire_puzzle_practice
- cite: Ruger, The Psychology of Efficiency, Archives of Psychology 15, 1910, https://archive.org/details/psychologyOfEfficiency
- says: Measured on people with real mechanical puzzles, mostly wire ones. There were 27 adults and boys, and nine did long series on six or more puzzles. On one wire puzzle 6 of 9 first solutions were graded accidental, and first times ran from 43 to 13,532 seconds. Later trials were sometimes slower than the first. Over 128 practice curves about 70 per cent of the drops in time came with a change of method the person reported.
- read: parts, in scanned text
- gives: A first solve of a wire puzzle can be luck. The next few solves show whether the person understood it.
- limits: Few people, mixed puzzles, grading by the author, who calls the percentages approximate. No solver measure was compared.
- use: In player tests record the median of trials 2 to 6 beside the first time, and ask for a reset and a second solve.
- for: example
- where: research/background/human.md

### effort_makes_care
- cite: Zenkri, Bolenz, Pachur, Brock, Human Exploration in Complex Problem-Solving Tasks: More Effortful Interaction Leads to Higher Efficiency, Adaptive Behavior 33, 2025, 321 to 332, https://doi.org/10.1177/10597123251364738
- says: Measured on 263 people, 249 of them analysed. They opened an on-screen lockbox of six sliders that block one another in ways not shown. One group used a plain mouse, one a mouse that froze for 2.5 seconds after each try, and one a device they had to grasp and push against a simulated force. In the two costlier conditions people went back to failed positions less often and became efficient sooner, most of all with the device. All three groups ended at about the same level.
- read: full manuscript (preprint version)
- gives: A human study of sliders that lock one another. Results from clicking need not carry over to hands.
- limits: The lockbox was virtual. Many of the device group came from an earlier study, so people were not all assigned at random. No significance tests or effect sizes are given. Effort and the feel of force cannot be told apart.
- use: Do not grade a printed slider puzzle from clicks in the web version alone. Test the printed parts, and count repeated failed tries.
- for: B example
- where: research/background/human.md

### costly_moves_planning
- cite: Waldron, Patrick, Howes, Duggan, Planning with Information Access Costs in Mind, Proceedings of the Cognitive Science Society 28, 2006, https://escholarship.org/uc/item/6tb2h8k7
- says: Measured on 72 students in six groups with 12 trials each. They slid ten coloured blocks on a 4 by 4 grid to match a picture. Moves that took about 2.5 seconds longer to enter cut the mean count from 44.6 to 35.8 moves. They also cut wrong claims of being finished from 0.16 to 0.09 per trial. Covering the goal picture, with a 2.5 second wait to see it, raised the count from 38.0 to 42.4 and wrong claims from 0.06 to 0.19.
- read: full
- gives: The cost of a move and the sight of the goal change how people play on one and the same state graph.
- limits: On screen only. Matching a picture with loose blocks is planning work, not a hard puzzle.
- use: Keep the goal picture in view while playing. In player tests note how long a move takes, since slow moves may cut the move count.
- for: O example
- where: research/background/human.md

### tools_and_narrow_gaps
- cite: Levit, Baradarantohidi, Allan, Pachur, Toussaint, Strategy Discovery for Long-Horizon Physical Manipulation Puzzles, Proceedings of the Cognitive Science Society 48, 2026, https://escholarship.org/uc/item/4b21h13c
- says: Measured on 38 people with 28 simulated physics puzzles, of whom 35 finished both runs. The median time was 65.4 seconds on tool puzzles and 21.4 on the others. The tool puzzles where the tool must be built took 127.7. The hardest ones joined tool making, pushing and narrow passages. Time and rated difficulty correlated at 0.94. Some puzzles with many short retries were not rated hard.
- read: full
- gives: In this set, puzzles that needed one object as a tool for another took longest. Time tracked felt difficulty better than the number of tries did in some puzzles.
- limits: Simulated, in a fixed order, with ratings given on the second run. The groups differ in more than one way, so no single cause is isolated.
- use: Try a design where one freed part pushes or opens another. Record both time and a rating from 1 to 5 in player tests.
- for: example
- where: research/background/human.md

### misleading_first_moves
- cite: Ormerod, MacGregor, Chronicle, Dynamics and constraints in insight problem solving, Journal of Experimental Psychology: Learning, Memory, and Cognition 28, 2002, 791 to 799, https://eprints.lancs.ac.uk/id/eprint/3613/
- says: Measured on people with the eight-coin problem. Fewer people solved it when the start allowed moves that seem to make progress but cannot lead to the solution. Failing to use a visual hint at the right first move also went with having such moves.
- read: abstract
- gives: Attractive wrong first moves can make a puzzle harder.
- limits: One insight puzzle. Group sizes and solution rates were not seen, nor whether the starts had equally long solutions.
- use: Count the first moves that look closer to the goal by a simple measure but lead into a dead end. Make easy and hard starts of one kit by removing or adding them.
- for: example
- where: research/background/human.md

### surprise_by_search_depth
- cite: Feng, Veeriah, Chiam and others, Generating Creative Chess Puzzles, NeurIPS 2025, https://arxiv.org/abs/2510.23881
- says: A move counts as surprising mainly when an engine needs deep search before its value settles. On 41 hand-labelled test positions the average precision was 0.74, but the best setting was picked on those same positions. About 2.1 per cent of Lichess puzzles with one clear best move pass. A trained generator rose from 0.22 to 2.5 per cent, with a filter against repeats. Eight strong players rated ten puzzles per source for fun from 0 to 3: top-scored generated 1.96, Lichess 1.49, a book 2.22, a hand-picked booklet 2.56.
- read: first half
- gives: A working recipe of three tests: one solution, surprise, and difference from earlier puzzles.
- limits: Chess only, two players, eight raters, and no significance test seen. The hand-picked booklet had the highest mean.
- use: For each state on the solution, find the search depth at which a bounded solver first ranks the right move best. Keep puzzles with one late switch, then discard near copies.
- for: example
- where: research/background/search_design.md

### hard_near_half_solvable
- cite: Cohen, Beck, Cost-Based Heuristics and Node Re-Expansions across the Phase Transition, Symposium on Combinatorial Search, 2017, https://tidel.mie.utoronto.ca/pubs/pt_cost_socs2017.pdf
- says: Experiments with a solver, not with people. Cells of a 500 by 500 grid were blocked at random, with random start and goal and 1000 instances at each setting. The share of solvable instances changes quickly with the blocking rate. The median work of a greedy search, including proofs that no path exists, peaks close to the rate where half are solvable.
- read: abstract, sections 1 to 3, the grid part of section 4, conclusion
- gives: A place to look for hard random instances: where about half are solvable.
- limits: No theorem and no human data. The rare hardest single instances lie where more boards are solvable. The abstract of the authors' AAAI 2017 paper says the sliding tile puzzle deviates from the pattern.
- use: Sweep the number of walls or blockers in a random board generator, find where half the boards are solvable, and sample there before ranking by other measures.
- for: example
- where: research/background/search_design.md

### nonogram_fill_threshold
- cite: Foote, Krizanc, Nonogram: Complexity of Inference and Phase Transition Behavior, preprint, 2025, https://arxiv.org/abs/2507.07283
- says: Given a nonogram that has a solution, deciding whether some cell has the same value in every solution is coNP-complete (Theorem 1). In experiments on random pictures of side 15, 20 and 25, with 250 per density, the share of filled cells that are forced jumps to almost one between densities 0.39 and 0.42. The jump is sharper on larger boards, and solver work peaks near it.
- read: abstract, section 3 and conclusion
- gives: A simple rule for clue puzzles: below a density of about 0.4 a random picture leaves much undecided, above it nearly everything follows.
- limits: Preprint. The threshold is observed, not proved. Solver work is not human difficulty: a 2026 preprint with 67 people and six 10 by 10 nonograms found no significant link (https://arxiv.org/abs/2608.23300).
- use: When a printed tray is set by row and column clues, fill clearly more than 0.42 of the cells for boards that can be reasoned out, and test forcedness cell by cell.
- for: example
- where: research/background/logic.md

### one_area_deduction
- cite: Provan, Sudoku: Strategy Versus Structure, American Mathematical Monthly 116(8) (2009) 702-707, https://doi.org/10.4169/193009709X460822 and Gabor, Woeginger, How not to solve a Sudoku, Operations Research Letters 38 (2010) 582-584, https://doi.org/10.1016/j.orl.2010.09.001
- says: Each area has as many cells as symbols and uses each symbol once. Everything one area implies about its candidates follows from one rule: if k cells have only k candidates in all, remove those elsewhere in the area (Provan, Theorem 1). If these steps solve the whole puzzle, its linear relaxation has that solution as its only point (2). With two overlapping areas, deciding whether one candidate is still possible is NP-complete (Gabor and Woeginger, 1), even when another completion is given (4).
- read: full
- gives: A sharp border between deductions inside one area, which a matching finds fast, and deductions from two areas at once.
- limits: Provan proves only this direction of the link to linear equations, though the second paper quotes it as an equivalence. He asks which rules would match it exactly. Worst-case cost is not a measure of how hard people find a step.
- use: Grade a kit by the largest k needed. Areas can be plates with n holes for n different pegs. Call a puzzle gentle if one-area steps finish it, and check that by matching.
- for: limit cost
- where: research/background/human.md

### pinned_domino_tiling
- cite: Pachter, Kim, Forcing matchings on square grids, Discrete Mathematics 190 (1998) 287-294, https://doi.org/10.1016/S0012-365X(97)00266-5 and Aliyev, Gladkov, A lower bound on forcing numbers based on height functions, Annals of Combinatorics 30(4) (2026) 1219-1231, https://doi.org/10.1007/s00026-025-00802-w, https://arxiv.org/abs/2410.23621
- says: The forcing number of a domino tiling is the fewest of its dominoes that, once fixed, leave no other tiling. On a 2n by 2n square it lies between n and n^2 for every tiling, and both ends occur (Pachter and Kim). For a simply connected region it is at least a quarter of the largest gap, over all points, between the highest and lowest height function there (Aliyev and Gladkov, Theorem 1.1). For lozenges it is a third (1.2). These bounds take polynomial time.
- read: abstract of the first, theorems of the second
- gives: How many fixed pieces a domino tray needs at least before its filling is unique. On a square tray n always are needed.
- limits: All dominoes are alike. Pictures or bumps on dominoes can force uniqueness with fewer fixed pieces. Regions with holes are not covered.
- use: Glue or draw the forcing dominoes as the start of a tray challenge. A 6 by 6 tray needs at least three. Compare tilings by this number to vary how much is given.
- for: bound example
- where: research/background/packing.md

### unique_cord_filling
- cite: Adler, Krause, A lower bound on the tree-width of graphs with irrelevant vertices, Journal of Combinatorial Theory B 137 (2019) 126-136, https://doi.org/10.1016/j.jctb.2018.12.008, https://arxiv.org/abs/1901.04325 and Adler, Kolliopoulos, Krause, Lokshtanov, Saurabh, Thilikos, Irrelevant Vertices for the Planar Disjoint Paths Problem, Journal of Combinatorial Theory B 122 (2017) 815-843, https://doi.org/10.1016/j.jctb.2016.10.001, https://arxiv.org/abs/1310.2378
- says: Join k given pairs of points in a graph by disjoint paths. For every k there is a planar graph where this works in exactly one way, the paths use every vertex, and the graph contains a square grid of side 2^k - 1 (first paper, Theorems 3 and 4, Remark 1). In the other direction, a planar graph of treewidth at least 82 k^(3/2) 2^k always has a vertex that the paths can avoid (second paper, Theorem 1).
- read: theorems
- gives: A few cords can have one forced filling on a planar peg board containing a grid whose side grows exponentially in their number, and not much faster.
- limits: The graph contains a grid but is not itself a plain grid board. The theorem gives no measure of how hard the filling is to find.
- use: Cords between paired pegs that must cover every peg. With k cords a unique filling of a square board has side below 82 k^(3/2) 2^k (our deduction). The construction is a source of long forced routes.
- for: bound limit
- where: research/background/search_design.md

### pairing_defence
- cite: Csernenszky, Martin, Pluhár, On the complexity of Chooser-Picker positional games, Integers 11 (2011), G2, https://arxiv.org/abs/1605.05430
- says: Breaker stops Maker if disjoint pairs of places exist such that every winning set contains a pair, since he answers in the same pair. Pairs exist if every finite family of winning sets covers at least twice as many places as it has sets (Theorem 4, from Hales and Jewett). When two sets share at most one place, this is exact and polynomial to test. In general, finding whether pairs exist is NP-complete (Theorem 6), even for sets of at most 6 places. It is polynomial for at most 3.
- read: theorems and the proof of Theorem 6
- gives: A certificate that Breaker always wins, even moving second, and the cost of finding one.
- limits: Breaker can also win without pairs. The paper leaves sets of at most 4 or 5 places open.
- use: Link the two places of each pair under the board by a rocker, so that pressing one raises the other. The toy then blocks every attack without any memory.
- for: example bound limit
- where: research/background/games.md

### two_trees_switching
- cite: Lehman, A Solution of the Shannon Switching Game, Journal of the Society for Industrial and Applied Mathematics 12 (1964), 687 to 725, read through Day, Falgas-Ravry, Maker-Breaker Percolation Games I: Crossing Grids, Combinatorics, Probability and Computing 30 (2021), 200 to 227, https://arxiv.org/abs/1810.05190
- says: Two places of a graph are marked. Cut moves first and deletes an edge. Join then secures an edge, and so on. Join wins if secured edges connect the marked places. She has a winning strategy exactly when some subgraph contains both places and has two edge-disjoint connected spanning subgraphs of itself. When Cut breaks one of the two, Join secures an edge of the other that mends it (Proposition 2.7 there). With k + 1 such subgraphs Join still wins when each player takes k edges per turn (2.8).
- read: secondary, with the proof that two subgraphs suffice
- gives: An exact design rule for connection games won by the second player, with an explicit reply.
- limits: The proof that the condition is necessary was not read. The proof for k edges per turn is left to the reader there.
- use: Draw two spanning trees on the same pegs in two colours and print their union. The result is a bridge-cutting game with a known winner and a reply that a solver can compute at once.
- for: example bound
- where: research/background/games.md

### winner_known_move_hidden
- cite: Bodwin, Grossman, Strategy-Stealing Is Non-Constructive, ITCS 2020, https://arxiv.org/abs/1911.06907
- says: In some games a short argument shows that the first player can win but names no move. Let two players claim places, each racing to complete a winning set from one shared family. Finding a best first move is PSPACE-hard, even when no draw is possible (Theorem 1.5). Here the family is given by a circuit, not as a list. Finding a winning move is also PSPACE-hard on a partial order with a least element, where a move removes one element and everything below it and a stuck player loses (Theorem 1.8).
- read: theorems
- gives: Knowing who wins can be free while the winning move stays hard to find.
- limits: This concerns general families of boards. It proves nothing about Hex or rectangular Chomp themselves.
- use: On a draw-free board of the first kind, or an order with a least element, state on the sheet that the first player can win and ask for the move. Only the answer needs a solver.
- for: limit example
- where: research/background/games.md

### keys_by_depth
- cite: Bouyssou, Marchant, Pirlot, The size of the maximum antichains in products of linear orders, TOP 29, 2021, 648-659, https://doi.org/10.1007/s11750-020-00587-6, https://arxiv.org/abs/1903.07569
- says: Each piece has n places, place i cut to depth 1 to m_i. Call a set of pieces independent when no piece is at least as deep as another at every place. A largest independent set is formed by all pieces whose depths add up to h = ⌊(n + Σ m_i)/2⌋, and Theorem 1 counts it. For equal m it has m pieces at n = 2, and 3m^2/4 or (3m^2+1)/4 at n = 3 for m even or odd (Corollary 1). For fixed n it grows like a constant times m^(n-1) (Theorem 3).
- read: proof
- gives: The exact largest set of pieces of which none can do the job of another, and an explicit choice that reaches it.
- limits: The sum in the printed Theorem 1 runs over m_I < h - n, while its proof has m_I ≤ h - n. The second is right, as small cases show. Substitution by several pieces together is not covered.
- use: For pegs or plates with five places and four depths, cut all 155 pieces whose depths add up to 12. Any further piece is then comparable with one of these, so the fixed sum is also a quick check of a printed set.
- for: bound example
- where: research/spaces/loop_panel.md

### three_boxes_one_sheet
- cite: Qian, Wang, Subercaseaux, Heule, Unfolding boxes with local constraints, CADE 2025, https://arxiv.org/abs/2506.01079
- says: One flat piece of unit squares folds on grid lines to different boxes with whole number sides. Two boxes are possible from area 22, with sides 1, 1, 5 and 1, 2, 3. The authors show by computer search with a logic solver that no piece of area 58 or less folds to three different boxes (Theorem 1). This refutes an earlier guess of 46. The best known piece for three boxes has area 532, a result of Shirakawa and Uehara.
- read: theorems
- gives: A search method with local rules that finds sheets for two boxes past area 150, and a proof that small sheets for three boxes do not exist.
- limits: Folds on lines between grid lines are not allowed. The result rests on a large computer search. The smallest area for three boxes lies between 60 and 532. For four or more boxes it is not known whether any such sheet exists.
- use: Make a two-box puzzle from a sheet of 22 squares: fold the same sheet to each box. Do not search for a hand-size sheet that makes three boxes on the grid.
- for: bound example
- where: research/background/packing.md

### unsolvable_certificates
- cite: Eriksson, Röger, Helmert, Inductive certificates of unsolvability for domain-independent planning, IJCAI 2018, https://www.ijcai.org/proceedings/2018/0730.pdf
- says: In a finite puzzle given by yes or no facts and moves, a certificate is a set of positions that holds the start, holds no goal, and is left by no move. One exists exactly when the puzzle has no solution (Corollary 1). If the set is written as a binary decision diagram, a Horn formula or a formula with two literals per clause, checking takes polynomial time in the size of the formula and puzzle (Corollary 2).
- read: full
- gives: A short object that proves a start is unsolvable and can be checked without trusting the solver. Sets can also be split so that only a few pieces are checked at a time.
- limits: The certificate may be huge. In the tests one method showed 223 puzzles unsolvable, wrote 191 certificates, and 155 of those were checked within the limits. Unions of many diagrams have no fast check unless P = NP.
- use: When a generator claims that removing a wall or changing one piece kills every solution, save the closed set with the design. A separate small program can then check it.
- for: limit bound
- where: research/background/verification.md

### safe_move_pruning
- cite: Wehrle, Helmert, Efficient stubborn sets: generalized algorithms and selection strategies, ICAPS 2014, https://cdn.aaai.org/ojs/13638/13638-40-17156-1-2-20201228.pdf
- says: At each position a solver may try only part of the legal moves and still find a shortest solution. The part must meet conditions on which moves disturb each other and which must come first (Definition 8). Then the lowest cost from every position is unchanged (Theorem 1). Moves may have any cost of zero or more. In the tests 814 tasks were solved, against 763 without this pruning.
- read: definitions, Theorem 1 with proof, and the coverage results
- gives: A proved rule for skipping different orders of moves that do not affect each other.
- limits: It keeps the lowest cost, not the whole set of positions. Do not use it to count positions, count solutions or find the farthest start. In the tests the gain came from 10 kinds of task.
- use: In puzzles where several bars or trays move independently, search one order of independent moves only, and still report the true shortest count.
- for: cost
- where: research/background/search_design.md

### checked_symmetry_breaking
- cite: Bogaerts, Gocht, McCreesh, Nordström, Certified dominance and symmetry breaking for combinatorial optimisation, Journal of Artificial Intelligence Research 77 (2023) 1539 to 1589, https://arxiv.org/abs/2203.12275
- says: Gives a proof system in which a solver may keep only one of each group of mirror or swapped solutions and still write a proof that a separate program checks. A finished proof shows that no solution exists, or that none beats the stated value (Theorems 2 and 3). On 1089 test formulas with symmetry, the symmetry step was checked for 1058. Of 721 then solved, 671 were checked in full.
- read: abstract, main theorems and the satisfiability experiments
- gives: Packing and tiling results that use symmetry can carry a proof that does not rest on a hand argument about mirror images.
- limits: Checking is slower than solving: 95 percent of the symmetry checks took up to 20 times as long as the symmetry step. The translation from the puzzle to the formula still has to be right.
- use: Encode "these pieces fit in no other way" with the known solution and all its turned and mirrored copies forbidden. Let the solver break rotations and reflections, and keep the checked proof.
- for: bound limit
- where: research/background/packing.md

### count_all_tilings
- cite: Nishino, Yasuda, Minato, Nagata, Dancing with decision diagrams: a combined approach to exact cover, AAAI 2017, https://cdn.aaai.org/ojs/10662/10662-13-14190-1-2-20201228.pdf
- says: Adds a memory of solved subproblems to Knuth's dancing links and returns all exact covers as one decision diagram. It counts the 258,584,046,368 domino tilings of a 10 by 10 board with a diagram of 13,550 nodes in under 0.01 seconds. Plain dancing links took 24,282 seconds. For 8 by 8 with tetrominoes it finds 19,077,209,438 tilings in 42.62 seconds, or 0.88 with cells taken in a fixed order.
- read: method, Table 1 and discussion
- gives: The exact number of solutions of a packing puzzle, and all of them in one small structure that can be searched further.
- limits: These are test times, not a proved bound. The gain comes when the same gap shape returns often, so it can vanish for sets of all different pieces. A 2026 preprint, https://arxiv.org/abs/2604.14627, reports a faster parallel version.
- use: Count all packings of a tray, then keep only those that fit a clue or a fixed piece, until one is left. Use it to choose the fewest clues for a unique solution.
- for: cost example
- where: research/background/packing.md

### planning_width
- cite: Lipovetzky, Geffner, Width and serialization of classical planning problems, ECAI 2012, https://gwern.net/doc/reinforcement-learning/model/2012-lipovetzky.pdf and Bonet, Geffner, General policies, serializations, and planning width, AAAI 2021, https://arxiv.org/abs/2012.08033
- says: The width is the least k for which a chain of fact groups, each of at most k facts, leads from start to goal, where every shortest plan for one group extends by one move to a shortest plan for the next. Then breadth-first search that keeps only states showing a new group of at most k facts finds a shortest plan, expanding at most N^k states for N facts (2021, Theorem 2). For one-fact goals, block stacking and the sliding-tile puzzle have bounded width (2012, Theorem 5, proof omitted).
- read: theorems
- gives: A cheap number for each puzzle, the least k for which the pruned search succeeds. It counts how many facts must be tracked together, not how long the play is.
- limits: No link to human difficulty is shown. A goal with many facts can have large width even when each fact alone is easy. The pruned search can succeed below the true width, with a plan that is not shortest.
- use: Report the least k next to move count and dead ends when grading a batch. Look for puzzles with a short play and a large k.
- for: cost example
- where: research/background/human.md

### disturbed_parts
- cite: Chen, Giménez, On-the-fly macros, WoLLIC 2009, https://arxiv.org/abs/0810.1186
- says: States are lists of facts, such as what each disc lies on. Take reachable states that differ from the start only in goal facts, with no new wrong ones. The width is at most k if from each one, found sequences, counted as single steps, correct one more goal fact, end with the correct ones intact, and stay within k facts of it between sequences (Definition 21). For bounded k, nested plans are found in polynomial time (Theorem 22). Block stacking has width at most 10 (Theorem 23), Tower of Hanoi at most 7 (Theorem 25).
- read: theorems
- gives: A measure for puzzles where solved parts must be disturbed and put back, once known sequences count as single steps.
- limits: Inside a sequence many more than k facts may change. The count depends on how the state is described. The widths 7 and 10 are upper bounds from sketched proofs. No test on people is reported.
- use: Treat each learned sequence as one step, then count the most facts out of place between steps while one more is fixed. A low count with a very long play marks a puzzle solved by nested routines.
- for: cost example
- where: research/background/human.md

### loop_cell_framework
- cite: MIT Hardness Group (Brunner, Chung, Demaine, Diomidova, Hendrickson, Tockman), ASP-Completeness of Hamiltonicity in Grid Graphs, with Applications to Loop Puzzles, FUN 2024, revised preprint 2026, https://arxiv.org/abs/2405.08377
- says: A T-cell is a square tile with exits on three sides. The loop may use any two, and it must visit every tile. Given a rectangle of such tiles in fixed orientations, finding the loop is ASP-complete: every NP search problem reduces to it with solutions matched one to one (Corollary 5.1, with directed and forced exits in 5.2 to 5.4). So finding another solution is NP-complete, and counting them is #P-complete. The same holds for grid graphs with at most three neighbours per cell (Theorems 4.10, 4.11). The paper treats 38 loop puzzles.
- read: theorems
- gives: One working tile, usable in every rotation and reflection, can prove a loop puzzle hard and carry uniqueness of the solution along.
- limits: It concerns finished loops, not motion. A full rectangle with all undirected steps allowed is easy (4.5). Uniqueness carries over only if each tile passes the loop in exactly one way per pair of exits.
- use: Design one square tile with three cord or track exits and fill a tray with copies in chosen orientations. Find a layout with one loop by solver. Each tile then keeps that solution single.
- for: M limit
- where: research/background/search_design.md

### state_graph_scramble
- cite: Levin, Peres, with Wilmer, Markov Chains and Mixing Times, second edition, 2017, https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf
- says: Take a finite connected graph that looks the same from every position, with d moves at each and greatest distance D. For a walk choosing moves evenly, the inverse spectral gap is at most 2dD² (Theorem 13.26). A reversible irreducible walk is within e of its long run law after at most its relaxation time times ln(1/(ep)), where p is the smallest long run weight (Theorem 12.4). Any irreducible aperiodic walk needs at least D/2 steps for e below 1/2 (Section 7.1.2).
- read: theorems, proof of Theorem 13.26
- gives: Our own step, stated in neither theorem: rest with chance one half each time. All eigenvalues are then at least 0 and the gap halves. With N positions, 4dD² ln(N/e) steps are enough and D/2 are needed. It held on 19 small graphs we computed.
- limits: The d moves must be distinct and include the undoing of each. Without rests the relaxation time can be larger or infinite. The upper bound is often far too long. Puzzles with blocked moves need not look the same from every position.
- use: Bound the scramble of a turning puzzle from its longest solution. With blocked moves, draw from one fixed list holding each move and its undoing, and count a blocked draw as a rest. Picking evenly among legal moves favours positions with more of them.
- for: bound cost
- where: research/background/algebra.md

### scramble_length_test
- cite: Qu, Rokicki, Yang, Rubik's Cube Scrambling Requires at Least 26 Random Moves, preprint, 2024, https://arxiv.org/abs/2410.20630
- says: Each step picks one of the 18 face turns evenly, half turns included. After 25 steps the spread of shortest solution lengths differs from that of uniform positions by about 0.286 in total variation. This is above the usual mark of 1/4, so at least 26 steps are needed. For the mark 1/10 at least 30 are needed. One million samples of each kind were solved.
- read: full
- gives: A test for any puzzle with an exact solver. Compare solution lengths after k random moves with those of uniform positions. A clear difference shows that k is too small.
- limits: The evidence is statistical. A match does not show that the scramble is long enough. Distance to another fixed position, the superflip, is already within the 1/4 mark after 3 moves.
- use: Before printing a scramble rule on a challenge sheet, run this test with the kit's solver. Choose the distance to the solved position, since it was the slowest reading tried here.
- for: bound example
- where: research/background/algebra.md

### uniform_with_solver
- cite: Chakraborty, Meel, Vardi, Balancing Scalability and Uniformity in SAT Witness Generator, DAC 2014, https://www.cs.toronto.edu/~meel/Papers/DAC2014.pdf
- says: Given rules written as yes or no clauses, a tolerance e above 1.71, and a set of variables whose values fix all the others. Each of the R solutions comes out with chance between 1/((1+e)(R-1)) and (1+e)/(R-1) (Theorem 1). A run succeeds with chance at least 0.62. It adds random parity rules until few solutions remain, then picks among those with an ordinary clause solver.
- read: theorems
- gives: Near even samples of puzzles that meet many demands at once, with only an approximate count and without a walk that might get stuck.
- limits: Having only one solution is a demand about all answers, so it is not easily written as plain clauses. The promise is a factor of 1+e, not exact evenness.
- use: Write the layout rules, part limits and required features of a puzzle as clauses. Sample layouts this way, then keep those that the puzzle solver accepts. Among kept layouts, no chance exceeds another by more than a factor (1+e)².
- for: cost
- where: research/background/logic.md

### planted_locked_rules
- cite: Zdeborová, Krzakala, Quiet Planting in the Locked Constraint Satisfaction Problems, SIAM Journal on Discrete Mathematics 25, 2011, 750 to 770, https://arxiv.org/abs/0902.4185
- says: A rule is locked if changing one variable of a satisfied rule always breaks it. Every variable is in at least two rules. Plant a typical solution, then draw random rules it obeys. For families where all places look alike to message passing, three densities matter. Solutions are easy to find below the first and above the third, and believed hard between. Above the second, unplanted rules have no solution and the planted one is typically alone, or has one mirror image.
- read: theorems and main claims
- gives: A recipe for hard puzzles with one known solution: locked rules with density between the second and third marks.
- limits: Mostly heuristic physics and conjecture. Single solutions are argued only for exactly R of K on equal degrees, given computed moment curves. Hard means no fast method is known for typical large cases. Small puzzles are not covered.
- use: Try clues of the kind exactly one of these four bars is in, each bar in three clues. Table 3.2 puts that inside the band. One of three with equal degrees has no whole degree inside it. Confirm the single solution with a solver.
- for: example cost
- where: research/background/synthesis.md

### exact_tiling_samples
- cite: Propp, Wilson, Exact sampling with coupled Markov chains and applications to statistical mechanics, Random Structures and Algorithms 9, 1996, 223 to 252, described by the same authors in chapter 25 of https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf with Wilson, Mixing times of lozenge tiling and card shuffling Markov chains, 2004, https://arxiv.org/abs/math/0102193
- says: Suppose each random step keeps the order of any two ordered states. Start the least and greatest states in the past and give both the same steps. If they have met by now, that state follows the exact long run law. Otherwise start earlier and reuse the recent steps. The work is at most of order the mixing time times the log of the longest chain. For lozenge tilings of a side L hexagon, one known walk takes order L⁴ log L steps (Theorems 7 and 8 of Wilson).
- read: the 1996 paper only through that chapter (secondary), theorems of Wilson
- gives: Exactly even random tray fillings, with no count of fillings and no guess at a run length.
- limits: It needs an order that the steps respect. Regions with holes can split into classes that the moves do not join.
- use: Make random goal pictures for a lozenge tray, then set the start from a second sample. Always run from the past up to now. Running forward and stopping when the extreme fillings meet gives a biased sample.
- for: cost example
- where: research/background/packing.md

### hardest_edge_colours
- cite: Ansótegui, Béjar, Fernández, Mateu, How Hard is a Commercial Puzzle: the Eternity II Challenge, Frontiers in Artificial Intelligence and Applications 184, 2008, https://repositori.udl.cat/server/api/core/bitstreams/0b6533fe-54e5-4070-85fe-80f7d35837d8/content
- says: Framed n by n boards of square pieces that may be turned. Joints inside the frame ring use cf colours and all other joints use cm colours. For randomly made pieces the mean number of solutions is 4! (4(n-2))! 4^((n-2)^2) ((n-2)^2)! / (cf^(4(n-1)) cm^(2(n-1)(n-2))) (Equation 1). In tests with several solvers, run time changes by orders of magnitude with cm. It peaks near the cm where this mean passes from many to few. Separate frame colours are harder than one shared set.
- read: full
- gives: A closed formula that predicts the hardest number of edge shapes for a board size. For n = 16 and cf = 5 it gives cm = 17, the numbers of Eternity II.
- limits: The peak is measured, not proved, and it is about computer solvers on boards of side 6 to 8. The mean is for pieces made at random, while a real puzzle with a planted solution always has at least one.
- use: Put the board size into the formula, choose cf and cm where the mean is near one, make several puzzles there and grade them with the solver. Move cm up for easier sets of the same size.
- for: bound example
- where: research/background/search_design.md research/background/packing.md

### many_shapes_easy_jigsaw
- cite: Bordenave, Feige, Mossel, Shotgun assembly of random jigsaw puzzles, Random Structures & Algorithms 56, 2020, https://arxiv.org/abs/1605.03086
- says: Cut an n by n jigsaw and give every joint one of q shapes, independently and uniformly. Fix e > 0 and let q be at least n^(1+e). With probability tending to 1 as n grows, only one assembly exists, and a method with running time n^O(1/e) finds it (Theorem 1.1, pieces not turned). Section 6 says the same proof covers turned pieces. The method lists all feasible fillings of a window around each piece. With a radius depending only on e, a wrong neighbour beside the centre is unlikely (Theorem 2.1).
- read: theorems
- gives: With far more shapes than the side length, checks on small windows settle every neighbour. Wrong fits die early.
- limits: Large n and random joints. It does not show that fewer shapes are slow to solve. For when a random jigsaw is unique, the entry `jigsaw_uniqueness` is sharper.
- use: For a kit that should go together easily, use many more connector shapes than the side length. When looking for a jigsaw in which wrong joins last long, start with fewer, near the side length, and test uniqueness by solver.
- for: bound limit
- where: research/background/packing.md

### eight_block_counts
- cite: Johnson, Roldán, Solution numbers for Eight Blocks to Madness, preprint, 2024, https://arxiv.org/abs/2407.13208
- says: There are 30 cubes that carry six given colours once each. Eight different ones form a 2 by 2 by 2 cube coloured like a chosen target. Touching inner faces need not match. For one target, 133680 sets of eight work, each in 2 to 16 ways. 81 sets reach 16, and 93000 have 2 (Theorem 1). A set of eight can build at most five targets (Theorem 2). At least ten sets of 12 cubes build all 30 targets (Theorem 3). No smaller set does (Haraguchi, cited there).
- read: theorems
- gives: A full grading of a small classic cube puzzle, and one kit of 12 cubes that serves 30 goals.
- limits: Number of solutions is not the same as difficulty for a person. Whether the ten known sets of 12 are all of them is a conjecture.
- use: Print one set of 12 cubes and 30 goal cards. Order the cards by the number of ways the kit can reach each goal. The same graph method counts ways for any chosen eight.
- for: example bound
- where: research/background/packing.md

### any_cubes_build
- cite: Berkove, Cervantes Nava, Condon, Katz, Automorphisms of S6 and the color cubes puzzle, Australasian Journal of Combinatorics 68, 2017, https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p071.pdf
- says: Every cube carries the same six colours, one per face, in any arrangement. Repeats are allowed. For n > 2, any n^3 such cubes stack into an n by n by n cube with six faces of one colour each (Theorem 1.1, quoted from earlier work). For the corners and edges alone, any 24 cubes are enough when n is 2 or 3, and 24 is least (Theorem A). For n of at least 4, any 12n - 16 cubes are enough, the number the frame uses (Theorem B).
- read: theorems
- gives: A matching puzzle that can never be unsolvable, whatever pieces are in the bag.
- limits: Touching inner faces need not match. Nothing is said about how hard the stacking is to find. Part of the proof for n = 2 is a computer search.
- use: A kit of 27 such cubes stays solvable when pieces are lost and replaced or mixed between kits. Let the player draw cubes at random and still promise a solution.
- for: bound example
- where: research/background/packing.md

### two_colour_cubes
- cite: Berkove, Schettler, The corner poset with an application to an n-dimensional hypercube stacking puzzle, Australasian Journal of Combinatorics 84, 2022, https://ajc.maths.uq.edu.au/pdf/84/ajc_v84_p086.pdf
- says: Each facet of an n-dimensional cube has one of two colours. From a collection, choose 2^n cubes and stack them to side 2 so that each outer facet has one colour. Bipartite matching decides this in time polynomial in 2^n and the number of cubes (Proposition 5.1). For n of at least 3, the largest collection with no solution has between floor((n+2)/2)(2^n - 1) and (n+1)((3/4)2^n - 1) + 2^(n-2) cubes (Theorem 6.5). For ordinary cubes it has exactly 19, by computer search (Table 1).
- read: theorems
- gives: A quick exact test, and a guarantee that any 20 two-coloured cubes hold a solution.
- limits: Inner facets need not match. The value 19 comes from an exhaustive computer search. The general formula leaves a gap, 14 to 22 for ordinary cubes.
- use: Use the matching test inside a generator, so that each bag of cubes is known to be solvable or not at once. Ask the player to prove that a bag is hopeless.
- for: bound
- where: research/background/packing.md

### picture_mazes
- cite: Okamoto, Uehara, How to make a picturesque maze, CCCG 2009, https://cccg.ca/proceedings/2009/cccg09_36.pdf
- says: Given a black and white picture whose black cells are connected through sides, a maze can be built in polynomial time whose only solution path, once coloured in, shows exactly the picture. Each picture cell is split into 2 by 2 cells. The path runs around a random spanning tree of the black cells and so visits all of them. A random tree fills the rest. Without the split one needs a Hamiltonian path in a grid graph, and deciding whether one exists is NP-complete when holes are allowed.
- read: full
- gives: A maze with one prescribed solution and no search at all. The doubling trick replaces a hard question by a tree, which is always there.
- limits: Entrance and exit end up next to each other and cannot be chosen freely. All passages lie in one plane.
- use: Generate a groove plate whose solved route draws a picture, so the player recognizes success at a glance. Use the same doubling to lead a groove past every cell of any connected region.
- for: example
- where: research/background/synthesis.md

### puzzle_class_list
- cite: Dalgety, Hordern, Classification of Mechanical Puzzles and Physical Objects Related to Puzzles, 1999, https://www.woodpuzzles.com/puzzles_class_dalgety.html
- says: Fourteen main classes: dexterity, route finding, tangles, opening, interlocking, jigsaw, loose assembly, pattern, folding and hinged, sequential movement, jugs and vessels, other (such as balance and measuring), ambiguous pictures and puzzling objects, and printed matter that is no puzzle. Most classes have finer groups. A puzzle is placed by the problem its designer meant the solver to meet.
- read: class definitions and group names, in a copy on another site
- gives: A map to check our families against. A word search found no family here for jugs and vessels or for folding springy wire.
- limits: A way to sort objects, not a theory of what a puzzle does. No group is named for boxes solved with tools found inside.
- use: Before a design round, pick one class we lack and ask which theorem it could show.
- for: example
- where: research/background/manifestations.md

### overlooked_removal
- cite: Adams, Converse, Hales, Klotz, People systematically overlook subtractive changes, Nature 592, 2021, 258 to 261, https://doi.org/10.1038/s41586-021-03380-y
- says: Measured on people. In one experiment 197 people had to steady a roof of toy bricks for a bonus that shrank with each brick added. Taking away the one support was free and best. 41 per cent did it, and 61 per cent when told that removing bricks is free. In a grid puzzle with 299 people, three practice grids without feedback raised the better removing answer from 49 to 63 per cent. Extra mental load lowered it slightly over three more experiments with 1,153 people (g = 0.18).
- read: main text and tables, not the supplement
- gives: Taking something away is a step people often fail to think of, even when it is allowed, cheap and in plain view.
- limits: Mostly samples from the USA. A smaller study in Germany and Japan pointed the same way. Most tasks were design tasks with many answers, not puzzles with one goal.
- use: To hide a key step, make it a removal or an emptying, not an added piece. To make the same puzzle easier, say on the sheet that pieces may be taken out.
- for: example
- where: research/background/human.md

### unseen_tower_state
- cite: Fansher, Shah, Helie, The effect of mode of presentation on Tower of Hanoi problem solving, Cognition 224, 2022, 105041, https://doi.org/10.1016/j.cognition.2022.105041
- says: Measured on people with 15 minutes for each tower. With five disks, 93 per cent finished when the screen showed the disks and 63 per cent when they had to keep them in mind (129 students). A planned repeat with 371 people gave 87 and 55 per cent. Those who finished from memory used fewer moves. They also waited longer between moves, about 14 seconds against 5 in the repeat.
- read: both experiments, in full
- gives: The same moves and states become much harder when the position is out of sight, and people plan more before each move.
- limits: Screen against memory, with no wooden tower. The memory groups could ask to see the position. Moves were counted only for those who finished. Doing the first tower from memory raised later completion in the repeat (p = 0.049), not in the first experiment.
- use: Treat hiding the position as a difficulty setting of its own. Start hidden puzzles at a smaller size than open ones, and give a way to look again.
- for: cost example
- where: research/background/hidden_state.md

### movable_sticks_no_gain
- cite: Spiridonov, Erofeeva, Klowait, Morozov, Ardislamov, The modulating role of sources of difficulty in interactive matchstick algebra, Frontiers in Psychology 16, 2026, 1691864, https://doi.org/10.3389/fpsyg.2025.1691864
- says: Measured on people with matchstick sums, 5 minutes each. A 2011 study had found success 2.5 times as high on the hardest type when sticks could be moved. Here 105 people, who first laid out each sum themselves, showed no clear gain on any type. Two later experiments had 88 and 73 people. With sums laid out for them, only the type where X must become V gained clearly, 100 against 83 per cent on paper and 96 against 82 in virtual reality. Laying out the sum first gave no clear gain.
- read: full
- gives: A large claimed benefit of handling the parts did not repeat. The one clear gain came where a symbol that reads as one shape had to be broken up, and only when the sum was handed over ready laid.
- limits: A conceptual repeat, not an exact copy. The authors say their data do not prove a zero effect. People moved the sticks little, so solving by hand was hardly tested.
- use: Do not expect loose parts alone to make an insight easier. If the key step is to split something that looks whole, parts that visibly come apart may help. Test that step with loose and with fixed parts.
- for: example
- where: research/fun/solving_and_quitting.md

### nine_dot_practice
- cite: Kershaw, Ohlsson, Training for Insight: The Case of the Nine-Dot Problem, Proceedings of the Cognitive Science Society 23, 2001, https://conferences.inf.ed.ac.uk/cogsci2001/pdf-files/0489.pdf
- says: Measured on 90 students, 30 in each group, with 4 minutes for a variant of the nine dots. Six short exercises needed a turn where there is no dot, and six needed crossing lines through inner dots. After them 63 per cent solved it, against 37 per cent without exercises. After exercises that taught the unhelpful habit 27 per cent did, not significantly below no exercises. Of those who missed at most four of the twelve helpful exercises, 17 of 19 solved the puzzle, against 2 of the other 11.
- read: full
- gives: An impasse can be opened by practising the missing kinds of move in tiny puzzles first.
- limits: One variant, one session. The split by exercise score was not random, so it may reflect ability.
- use: When a puzzle turns on an unusual move, put a few tiny puzzles before it that cannot be solved without that move, and check that players solve them. Leave them out for the expert version.
- for: example
- where: research/background/human.md

### easier_played_longer
- cite: Lomas, Patel, Forlizzi, Koedinger, Optimizing Challenge in an Educational Game Using Large-Scale Design Experiments, Proceedings of CHI, 2013, 89 to 98, https://doi.org/10.1145/2470654.2470668
- says: Measured on 10,478 and then 69,642 sessions of a free online number game with settings given at random. The idea that middling difficulty holds people longest was not borne out. In the first experiment the largest targets were hit 63 per cent of the time and the smallest 29 per cent, and the largest led to 34 per cent more tries and 18 per cent more time. In the second, easier settings were also played longer in almost all cases. Players with large targets learned more slowly.
- read: full
- gives: Assigned difficulty showed no sweet spot for staying with a game. The easiest targets were best for staying and not for learning.
- limits: A number game of many short tries, not a puzzle with one long solution. Sessions were counted, not people. Learning was compared only among those who passed 30 tries. The authors say the game may never have been easy enough to show a peak.
- use: Open a set with easy instances and give many different ones, not repeats. Do not judge how well a set teaches by how long people play.
- for: example
- where: research/fun/difficulty_levels.md

### knot_strength_guesses
- cite: Croom, Firestone, Tangled Physics: Knots Strain Intuitive Physical Reasoning, Open Mind 8, 2024, 1170 to 1190, https://doi.org/10.1162/opmi_a_00159
- says: Measured on people online, who picked the stronger of two knots from four that look alike. Guessing gives 50 per cent. They scored 42 per cent from photographs (49 people), 45 from drawn models (50), 50 from videos that turned the knot (84) and 37 when a line diagram was added (96). All but the video score were significantly below guessing. Another 79 people matched the same photographs to the right diagram 92.5 per cent of the time, where guessing gives 25.
- read: full
- gives: People can see how a cord runs and still not foresee what it will do when pulled.
- limits: Nobody handled a cord. Only four small knots were used, and the study was not registered in advance.
- use: In cord puzzles let the player pull and find out. Do not expect a picture to tell them which knot holds, and use that gap when a surprise is wanted.
- for: example
- where: research/background/human.md

### unasked_help
- cite: Sierksma, Brummelman, "Here, Let Me Do It for You": Psychological Consequences of Receiving Direct and Indirect Help in Childhood, Child Development 96, 2025, 1660 to 1674, https://doi.org/10.1111/cdev.14259
- says: Measured on 619 children aged 7 to 9 in three studies with missing piece puzzles. Some were given the answer, some a hint and some nothing, without asking. Over all three, both the answer (B = 0.32) and the hint (B = 0.29) lowered how able they felt at the task. Only the answer clearly lowered liking for it. In the third study both kinds of help made children choose easier puzzles next. Time spent on a puzzle with no solution did not change significantly.
- read: results and discussion
- gives: A hint nobody asked for lowered a child's confidence about as much as being told the answer.
- limits: The help was never requested, so this says nothing against hints a player opens by choice. Effects were modest. The second study, held online, did not repeat them, and the third did not repeat the drop in felt ability at the task.
- use: Keep hints folded or behind a button that only the player opens. Offer a nudge before the answer, and never show help on a timer.
- for: example
- where: research/background/human.md

### unfinished_task_pull
- cite: Ghibellini, Meier, Interruption, recall and resumption: a meta-analysis of the Zeigarnik and Ovsiankina effects, Humanities and Social Sciences Communications 12, 2025, 962, https://doi.org/10.1057/s41599-025-05000-w
- says: A joint analysis of 59 publications on interrupted tasks. The well known claim that unfinished tasks are remembered better did not hold. Over 38 publications the ratio of unfinished to finished tasks recalled was 0.99. The claim that people go back to unfinished tasks fared better. They took them up again about 67 per cent of the time over 21 publications.
- read: results and discussion
- gives: An unsolved puzzle is not kept in mind by itself, but people tend to return to one they were stopped in.
- limits: Most studies are old and their methods differ a lot. The authors take 50 per cent as the chance rate, which is a rough yardstick. Being interrupted is not the same as giving up.
- use: Let a puzzle rest safely in the middle of a solution, so it can be left on a table and taken up again. Do not force a reset when play stops.
- for: example
- where: research/background/human.md

### five_lock_birds
- cite: Auersperg, Kacelnik, von Bayern, Explorative Learning and Functional Inferences on a Five-Step Means-Means-End Problem in Goffin's Cockatoos (Cacatua goffini), PLOS ONE 8, 2013, e68979, https://doi.org/10.1371/journal.pone.0068979
- says: Measured on ten cockatoos with a food box shut by five different locks, each blocking the next. One bird opened all five without help within 100 minutes. Five more managed it, each after both adding locks step by step and watching another bird. Once a bird had opened a lock, it failed on that lock later in only 7 of 32 cases, and the second opening was much faster. With one lock taken out, birds touched the right remaining lock first more often than by chance.
- read: full
- gives: In a chain of different locks the time goes into the first opening of each one. Later openings are much quicker.
- limits: Ten birds in four small groups. The effects of watching, adding locks and extra time cannot be told apart. Several later tests were not significant, among them the one with all five locks in the usual order.
- use: To lengthen a chain of locks, try a new kind of lock before another copy. For teaching, make a version where locks can be added one at a time.
- for: example
- where: research/background/human.md

### finger_span_lengths
- cite: Durlach, Delhorne, Wong, Ko, Rabinowitz, Hollerbach, Manual discrimination and identification of length by the finger-span method, Perception and Psychophysics 46, 1989, 29 to 38, https://doi.org/10.3758/bf03208071
- says: Measured on people holding objects between thumb and forefinger. For lengths of 10 to 20 mm the smallest difference they noticed was about 1 mm, and it grew with length. Naming which length of a set is in the hand was much harder than comparing two. A set spread over 90 mm carried about 2 bits, and a set spread over 18 mm about 1 bit.
- read: abstract
- gives: Two bits is what naming four sizes without error would carry, and one bit is two sizes. So a pinch alone names few sizes, even over a wide range.
- limits: The number of people was not seen. Pinch only. The step from bits to a count of sizes is ours.
- use: In a kit sorted by feel, use at most four lengths over a 90 mm range, or two over 18 mm. Keep the steps well above 1 mm, and add a notch if more kinds are needed.
- for: example
- where: research/puzzles/tactile.md

### child_fingertip_gaps
- cite: Peters, Goldreich, Tactile Spatial Acuity in Childhood: Effects of Age and Fingertip Size, PLOS ONE 8, 2013, e84650, https://doi.org/10.1371/journal.pone.0084650
- says: Measured on children aged 6 to 16, with 116 tested and 100 analysed. They felt which way a pattern of grooves ran under a still index finger. The groove width they could just tell averaged 1.45 or 1.63 mm, depending on the test. At a given age, larger fingertips did slightly worse (r = 0.21). Acuity did not change significantly with age.
- read: results and discussion
- gives: An average for the finest groove pattern whose direction a child can feel with a resting finger.
- limits: Fine grooves pressed on a still finger. Children varied a good deal (standard deviation 0.5 to 0.6 mm). A moving finger can notice much finer texture, and printed layers add texture of their own.
- use: Start with ridges and gaps of any felt mark at least 3 mm wide, about twice the measured average, and test them. Use coarse direction or count as the code, not fine texture.
- for: example
- where: research/puzzles/tactile.md

### tablet_to_wooden_tower
- cite: Tarasuik, Demaria, Kaufman, Transfer of Problem Solving Skills from Touchscreen to 3D Model by 3- to 6-Year-Olds, Frontiers in Psychology 8, 2017, 1586, https://doi.org/10.3389/fpsyg.2017.01586
- says: Measured on 49 children in Croatia aged 3 to 6, with four tries at a three disk tower set five moves from its goal. One group used only the wooden tower. Two practised on a tablet and ended on the wooden one. The kind of practice made no detectable difference to the number of moves. The older half (4.6 to 6.5 years) improved (d = 0.80). The younger half (3.1 to 4.4 years) did not. This agrees with an earlier Australian study of children aged 4 to 6.
- read: results and discussion
- gives: For a very small puzzle, practice on a screen carried over to the real object from about age four and a half.
- limits: Groups of 16 or 17, so a modest difference could be missed. Children who practised on wood gained more speed per move. The tower has no fiddly hand motion, and the tablet kept the same rules.
- use: A web version may serve as practice for a printed one when the moves are plain placements. Do not assume it for puzzles with tight or hidden motion, and do not aim a three disk tower at 3 year olds.
- for: example
- where: research/background/human.md

## Puzzles on sale or on screen that are close to ours

One entry for each known puzzle, with what is the same and what it leaves open. An empty search is no proof that nothing exists, so the entries also say what was not found or could not be opened.

### iwahara_drawers
- cite: Hiroshi Iwahara, Visible 5-Ary Drawer, Karakuri group, 2018, entry CR200 in https://puzzles.schwandtner.info/compendium/printview.html
- says: Two patterned plates under a clear top block three drawers. Other plates make another puzzle.
- read: the entry. Not found or not opened: how the plates are shaped, the shop pages for drawers by Oskar van Deventer, a matching patent.
- gives: The closest known puzzle to our Drawers. It leaves open bars that the player pulls, a sequence that is not a regular count, a prize inside a blocked drawer, and a generator. No generator for drawers locked by pins and windows was found.
- use: Keep the top clear, so that the player sees what blocks.
- for: example
- where: lab/flush-drawers/README.md

### bin_laden_too
- cite: Rik van Grol, Bin Laden Too, exchange puzzle at IPP 35, 2015, https://smallpuzzlecollection.blogspot.com/2017/03/bin-laden-too.html
- says: Five drawers with several stops and two sliding panels block each other. The player takes a die out of every drawer and closes them all again.
- read: a review
- gives: Drawers and panels that block each other, as in our Drawers, but with everything hidden. The reviewer could not open the bottom drawer again to put the last die back.
- use: A player must be able to find the reset and repeat it.
- for: example
- where: lab/flush-drawers/README.md

### stickman_three
- cite: Robert Yarger, Stickman No. 3, 2005, https://cubicdissection.com/products/stickman-no-3
- says: Three drawers depend on each other through gears and levers. The solution takes 106 moves.
- read: the shop page
- gives: One fixed puzzle with a hidden mechanism. It leaves open visible bars and new puzzles from a seed.
- for: example
- where: lab/flush-drawers/README.md

### thinkfun_tilt
- cite: Vesa Timonen and Timo Jokitalo, Tilt, ThinkFun, 2010, https://mypuzzlecollection.blogspot.com/2013/04/tilt.html
- says: Tip a tray and every slider runs to the far side. Green sliders must fall through the hole in the middle and blue ones must not. Fixed blockers are set up from 40 cards.
- read: a review. Not found or not opened: the maker's rule sheet, a physical tray with crossing bars and a captive coin, a matching patent.
- gives: The closest known puzzle to our Landslide. It leaves open bars that keep to one direction and stay in the tray, a reset without a card, and a generator. None was found for trays with sliding bars.
- use: Its base forces full tips. Players who lift the tray make illegal moves and drop pieces, so Landslide must survive any handling.
- for: example
- where: lab/landslide/README.md

### tilt_block_mazes
- cite: Andrea Gilbert, Magnetic blocks, 2001, https://clickmazes.com/magb/new-magb.htm and Synchronised-tilt mazes, 1998, https://clickmazes.com/newtilt/new-ixtilt.htm
- says: On screen, one tilt moves all blocks at once. The first asks to join colors, the second to bring two blocks to their targets together.
- read: both pages
- gives: One tilt for all pieces is an old idea. It leaves open a physical box, and bars that block each other in crossing lanes.
- for: example
- where: lab/landslide/README.md

### tilt_random_play
- cite: Do, Richeson, Tesman, A mathematical analysis of Tilt, Recreational Mathematics Magazine 12 (2025), https://reference-global.com/article/10.2478/rmm-2025-0007
- says: Rates the 40 cards of the game Tilt by the graph of positions and by random play as a Markov chain that ends at the goal.
- read: abstract
- gives: A published measure close to our test against blind shaking. It treats fixed blockers and one tilt at a time.
- use: Compare the expected number of random tips with the share of shakers that free the coin.
- for: cost example
- where: lab/landslide/README.md

### sensorless_tray
- cite: Erdmann, Mason, An exploration of sensorless manipulation, IEEE Journal of Robotics and Automation 4 (1988), https://publications.ri.cmu.edu/an-exploration-of-sensorless-manipulation and Eppstein, Reset sequences for monotonic automata, SIAM Journal on Computing 19 (1990), https://ics.uci.edu/~eppstein/pubs/par.html
- says: A fixed series of tray tilts can turn a flat part to one known orientation from any start, and a planner finds the series. On a real tray the programs worked only sometimes. When the moves keep a cyclic order of the states, a shortest reset series is found quickly.
- read: abstracts
- gives: The nearest idea to the reset of Landslide, where eight tips bring all bars to one place. It leaves open bars that slide lengthwise and block each other. `tilt_gathering` covers many loose particles.
- use: Try the series on a print before trusting it.
- for: example limit
- where: lab/landslide/README.md

### kugellager
- cite: Jean-Claude Constantin, Kugellager, 2009, entry CR051 in https://puzzles.schwandtner.info/compendium/printview.html
- says: Four balls move only across the direction of a slider, each through its own maze in that one plate. The mazes repeat and the solution takes 1250 moves.
- read: the entry. Not found or not opened: the text of the paper on it, and a slider with exchangeable plates, except a printed "Joystick Labyrinth" seen only in search results.
- gives: The closest known puzzle to our Loom. It leaves open irregular mazes, a plate that comes out as the goal, and a generator. Generators were found only for ordinary mazes.
- for: example
- where: lab/loom/loom.js

### black_jack_slider
- cite: Jean-Claude Constantin, Black Jack, year not found, https://mypuzzlecollection.blogspot.com/2016/06
- says: Two sliding plates with irregular mazes hold two balls. A plate moves only if every ball has room.
- read: a review. Not found or not opened: the shop page, which refused three times.
- gives: Irregular mazes in sliding plates exist. The review says that the balls leave. A shop text says that the panel comes free, which would be the goal of Loom. There is no easy reset.
- use: Settle what leaves before calling the goal of Loom new.
- for: example
- where: lab/loom/loom.js

### minotaurus
- cite: Jürgen Reiche, Minotaurus, Siebenstein, reviewed 2013, https://mypuzzlecollection.blogspot.com/2013/11/minotaurus.html
- says: Two screws run in two mazes of one slider and block each other. Both must reach a marked place.
- read: a review
- gives: Two pieces coupled by one slider. It leaves open a plate that comes out and new mazes from a seed. The reviewer praised the clear start and disliked many dead ends and a route too long to remember.
- use: Mark the start. Keep dead ends few.
- for: example
- where: lab/loom/loom.js

### maze_burr
- cite: Kagen Schaefer (now Sound), Maze Burr, winner of the IPP design competition 2006, https://allardspuzzlingtimes.blogspot.com/2011/06/cocobolo-maze-burr.html
- says: Each face of a cube holds a plate with a maze and a plate with a pin, which slide at right angles. Neighbors block each other. Set-ups take 7 to 116 moves, and spare maze plates are stored inside.
- read: a review. Not found or not opened: readable text of the paper on Rune Cube, its relative at https://puzzleworld.org/runecube.pdf, and Rob Stegmann's pages on mazes.
- gives: The closest known puzzle to our Flush Cube whose page opened. It leaves open three plates instead of six faces, and a goal that is a shape instead of taking plates off. No puzzle was found whose goal is to make every face flat, which is no proof that none exists. No generator was found for three crossed plates.
- use: Store spare plates inside. Cork pads keep its plates quiet and the pins engaged.
- for: example
- where: lab/flush-cube/README.md

### oskars_cube
- cite: Oskar van Deventer, Oskar's Cube, 1984, seen as the screen version Oskar's Maze, https://ayelis.itch.io/oskars-maze
- says: Three crossed sticks in one piece travel through a cube with a maze on each side. Each maze limits two of the three directions.
- read: the page of the screen version. Not found or not opened: the designer's own shop page.
- gives: Three bars that block each other in pairs have exactly the positions of such a cube, so the mazes of Flush Cube are not new. New are one bar for each direction and a shape as the goal. No generator was found for it.
- for: example
- where: lab/flush-cube/README.md

### slidebox
- cite: Stephan Baumegger, Slidebox, 2023, entry CR249 in https://puzzles.schwandtner.info/compendium/printview.html
- says: Brass pins on six panels run in the grooves of the next panel. The box opens after 353 moves.
- read: the entry
- gives: The same coupling of neighbors as in Flush Cube. It leaves open visible mazes, three plates and a shape as the goal.
- for: example
- where: lab/flush-cube/README.md

### stud_channel_patent
- cite: Stephen Winter, Interlocking solid puzzles with sliding movement control mechanisms, US 6,241,248 B1, 2001, https://patents.google.com/patent/US6241248B1/en
- says: Studs on one block run in channels of the block that touches it. The channels fix the order of moves and may hold false paths. The goal is to take the puzzle apart.
- read: the description, not the claims
- gives: Pins and mazes between touching blocks were described in 2001. What the patent claims was not checked.
- for: example
- where: lab/flush-cube/README.md

### exact_level_graph
- cite: Chen, Wang, Song, Bickel, Computational Design of High-level Interlocking Puzzles, ACM Transactions on Graphics 41 (4), article 150, 2022, https://doi.org/10.1145/3528223.3530071, code https://github.com/Linsanity81/High-LevelPuzzle
- says: The level of a burr is the fewest moves that take out the first piece or group. A group moving together in one direction counts as one move. The program builds the graph of all positions reached by grid translations up to the first removal, so the level it reports is exact in that model. A convex voxel shape can only have level 1, so holes must be added. The generator guarantees connected pieces, piece sizes in range and a full way to take the puzzle apart. It does not guarantee the requested level.
- read: full
- gives: An exact first-removal count and a generator. Examples have up to 8 pieces and levels from 4 to 30, such as a five-piece cube of side 6 with level 27. Five puzzles were printed.
- limits: Translations only. A plan found is valid, but failing to find one proves nothing, and its total number of moves need not be least. The paper states no print gap. The entry `interlocking_user_study` covers the play study.
- use: Score generated burrs and cases by the exact level of their first removal. Reject a convex solid at once when more than one move is wanted. Add empty voxels where a piece needs room for a middle move.
- for: cost bound example
- where: research/background/search_design.md research/background/precedents.md research/puzzles/false_twin.md
