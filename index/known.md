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
- gives: Puzzles with a soluble group never have exponentially long shortest solutions in the number of pieces.
- use: For exponential length use restricted moves or one-way parts. Free buttons with a soluble group cannot give it.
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
