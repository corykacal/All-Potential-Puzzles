# Entries for index/known.md, section "Taking parts apart, and how they fit"

### burr_antimatroid
- cite: Eppstein, Parts assembly and the burr puzzle antimatroid, 2008, https://11011110.github.io/blog/2008/12/02/parts-assembly-and.html
- says: A real six-piece burr has 24 states and 36 orders. No partial order describes them. The sets of removed pieces form an antimatroid, because a piece that can be removed stays removable.
- read: body and comments
- gives: The earliest link found between burrs and families closed under union. It is worked out for one puzzle. It leaves out puzzles where other pieces must first shuffle, and pieces that leave together.
- use: Cite it for the law of out-sets. Record a burr by its family of out-sets in place of a list of orders.
- for: M example
- where: research/apart/take_apart_prior.md

### no_false_dead_ends
- cite: Goldwasser, Motwani, Complexity measures for assembly sequences, International Journal of Computational Geometry and Applications 9 (1999), https://cs.slu.edu/~goldwasser/publications/IJCGA1999.pdf
- says: Removing parts only reduces blocking, so taking apart greedily never meets a false dead end (Section 3.1, Observation 2). Finding a sequence with few steps is hard even to approximate, also for unit discs on a grid (Theorems 13 and 17).
- read: theorem, through a page reader, without the last pages
- gives: The law of no dead ends when each step takes a group straight off. Shuffling inside the assembly is not covered.
- use: A greedy solver is enough to decide whether straight removals suffice. It does not find a short solution.
- for: M limit
- where: research/apart/take_apart_prior.md

### interlocked_polygons
- cite: Demaine, Demaine, Uehara, Any monotone Boolean function can be realized by interlocked polygons, Algorithms 5 (2012) 148-157, https://core.ac.uk/download/20024908.pdf
- says: For every monotone rule on n marked polygons there is a flat set of O(n) polygons in which the rest comes apart exactly when the removed marked ones satisfy the rule (Theorem 1). Sets of rectangles always come apart, and one part that is not a rectangle already makes the question PSPACE-complete (Theorem 4).
- read: theorem, through a page reader
- gives: The nearest earlier construction of a prescribed take-apart rule. The marked parts are lifted out from outside, and helper parts are used. Whether helpers are needed is open there.
- use: Compare any claim that every rule occurs. State whether helpers are used and whether parts leave by play.
- for: M limit
- where: research/apart/take_apart_prior.md

### high_level_burrs
- cite: Chen, Wang, Song, Bickel, Computational design of high-level interlocking puzzles, ACM Transactions on Graphics 41 (2022), https://infoscience.epfl.ch/record/296639/files/high-level_interlocking_puzzles.pdf
- says: A program grows burrs along a graph of configurations joined by moves. It reports a cube of 6 by 6 by 6 with five pieces that needs 27 moves for the first piece. For a convex voxel shape without added holes only one move is possible.
- read: body, through a page reader. The remark on convex shapes has no numbered proof.
- gives: A benchmark and the remark that hollow space is needed. No rule for which graphs of configurations occur.
- use: Cite it where filled shapes are shown to open in one move. Compare levels with equal piece count and size.
- for: example bound
- where: research/apart/take_apart_prior.md

### blocking_graphs
- cite: Wilson, Latombe, Geometric reasoning about mechanical assembly, Artificial Intelligence 71 (1994); restated in Latombe, Wilson, Assembly sequencing with toleranced parts, 1995, https://digital.library.unt.edu/ark:/67531/metadc792498/
- says: Draw an arrow from a part to each part that blocks it in a direction. The assembly splits in that direction exactly when the graph is not strongly connected, and the strong components give all splits.
- read: definition and use in the 1995 report. The 1994 paper was not read.
- gives: The first step of every assembly is a question about one graph per direction. Nothing was found on which graphs occur for connected parts.
- use: Compute three graphs for unit-cube parts, one per axis, and read off every first step.
- for: M T
- where: research/apart/take_apart_prior.md

### horn_rule_families
- cite: Yoshikawa, Hirai, Makino, A representation of antimatroids by Horn rules, https://arxiv.org/abs/1508.05465
- says: Families closed under union are described by rules "if q is in the set then so is some member of A". Inside each such family the sets that can be built one element at a time form its largest antimatroid (Theorem 1.1).
- read: theorem
- gives: Plain set theory for out-sets. It contains no geometry.
- use: Turn a family of out-sets into a list of locks, one lock for each rule.
- for: M
- where: research/apart/take_apart_prior.md

### building_sets
- cite: Postnikov, Permutohedra, associahedra, and beyond, https://arxiv.org/abs/math/0507163
- says: A building set holds every single element and the union of any two members that meet (Definition 7.1). Its largest members are disjoint and cover the ground set. The connected vertex sets of a graph are an example.
- read: definition and the remarks after it
- gives: The form of the clumps that cannot be split. No source was found that applies it to solids.
- use: Describe the final clumps of an assembly, and of each of its subsets, by one building set.
- for: M
- where: research/apart/take_apart_prior.md

### straight_removal_orders
- cite: Rival, Urrutia, Representing orders on the plane by translating convex figures, Order 4 (1988), https://www.matem.unam.mx/~urrutia/online_papers/RepOrdTraConv.pdf; Rival, Urrutia, Representing orders by moving figures in space (1992), https://doi.org/10.1016/0012-365X(92)90295-Q; Díaz-Báñez and others, Separability, boxicity, and partial orders, Order 40 (2023), https://www.cs.du.edu/~paulhorn/pap/sep.pdf
- says: Which orders arise as "must leave before" when convex figures all slide off in one direction. In the plane exactly the truncated planar lattices (1988, Theorem 1). In four dimensions every order. In space not every order, neither for convex sets nor for boxes (2023, Theorems 4.1, 6.1 and 6.4).
- read: theorem statements of the first and third, a review of the second
- gives: Convex parts in space cannot show every blocking pattern even in one direction. Bent parts, cycles of blocking and several directions at once are not treated.
- use: Cite it beside any claim that every pattern of first steps occurs, and say that the parts there are not convex.
- for: M limit
- where: research/apart/take_apart_prior.md

### blocks_in_a_row
- cite: Guibas, Yao, On translating a set of rectangles, STOC 1980, as stated in García, Huemer, Hurtado, Tejel, Moving rectangles, https://core.ac.uk/download/41761512.pdf; Snoeyink, Stolfi, Objects that cannot be taken apart with two hands, https://www.cs.ubc.ca/sites/default/files/tr/1993/TR-93-31_0.pdf, which credits de Bruijn 1954 and Dawson 1984
- says: Rectangles in the plane can be moved away in any given direction one at a time in some order. Star-shaped parts in any dimension all move apart at once when each has its own hand. Among five convex solids one can always leave alone (Theorem 7), and twelve tetrahedra exist of which none can move alone (Theorem 12).
- read: secondary for the first and the star-shaped result, theorem for the last two
- gives: Loose rectangular blocks never lock. In space this also has a one-line proof along an axis, given in the note. It does not extend to all convex solids.
- use: A kit of plain blocks needs a frame before it can be a puzzle.
- for: M limit
- where: research/apart/take_apart_prior.md

### hanging_by_rule
- cite: Demaine and others, Picture-hanging puzzles, https://arxiv.org/abs/1203.3602
- says: Every monotone rule on n nails is the rule by which some hanging of a picture on a rope falls when nails are removed (Theorem 3). For "any k of n" the rope has polynomial length (Theorem 7).
- read: theorem
- gives: The string counterpart of a take-apart puzzle with a prescribed rule. The nails are pulled from outside and only one event, the fall, is described.
- use: Compare it with boxes whose parts leave by play. A rope and a box can show the same rule.
- for: M O
- where: research/apart/take_apart_prior.md

### places_between
- cite: Wilson, On geometric assembly planning, thesis, Stanford 1992, https://scispace.com/pdf/on-geometric-assembly-planning-yk826gscfn.pdf
- says: For every m there is an assembly of m+1 parts that two hands can put together, but that m hands cannot when each part must go straight to its final place (Theorem 2.5).
- read: theorem statement. Later chapters were not reached.
- gives: Plans without resting places lose real solutions. A test with straight removals only is not a proof that a puzzle is locked.
- use: Let a checker search states with parts shifted inside, as the definitions of steps and out-sets do.
- for: M limit
- where: research/apart/take_apart_prior.md

### fits_but_unreachable
- cite: Cutler, Programmer's Nightmare, 1989, described at https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzz6PieceNSLev7ProgNM.html
- says: Six notched sticks have 102 arrangements that fit in the finished shape. Only one can be reached from separate pieces, and it needs a quarter turn of one piece.
- read: a collector's page that reports Cutler's computer search
- gives: A real puzzle where fitting and reaching differ, and where a proof for sliding alone gives the wrong answer.
- use: A test case for a solver that adds turns. An example for the question what can be put together.
- for: example limit
- where: research/apart/take_apart_prior.md

### six_piece_burrs
- cite: Cutler, A computer analysis of all 6-piece burrs, 1994, as reported at https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzCutlerBooks.html and https://en.wikipedia.org/wiki/Burr_puzzle
- says: There are 35,657,131,235 assemblies of standard six-piece burrs. The highest level is 12, no assembly has level 11, and level 5 is the best with notchable pieces and one solution. The 119,979 burrs without hollow space all have level 1.
- read: secondary, two reports that agree
- gives: A complete census of one shape. The solid ones agree with the rule that a filled box opens in one move.
- use: Known answers for testing a burr solver.
- for: example bound
- where: research/apart/take_apart_prior.md

### burr_level_records
- cite: Schwandtner, burrs with 18 pieces, https://puzzles.schwandtner.info/group_burrs18.html; Crowell Designs list, https://docs.google.com/spreadsheets/d/1JvvOs7HVr8Td94maFpIM5UmJ1YjXtrK2cobPjWWhTUc
- says: Moves until the first piece is off. Eighteen pieces: 188 for Twinkle by Krijnen (2024), before that 184 for Nemesis and 166 for Supernova. Four pieces: 43 planned for Chamburr with a shortcut of 25, and 38 for Cyburr.
- read: the pages, which are kept by collectors and a designer
- gives: Found records for fixed shapes, with no proof that they are best. Families of growing length are in `ziggu_moves`.
- use: Compare piece count and size before calling a level high.
- for: example bound
- where: research/apart/take_apart_prior.md

### locking_groups
- cite: Fu, Song, Yan, Yang, Jayaraman, Cohen-Or, Computational interlocking furniture assembly, ACM Transactions on Graphics 34 (2015), https://sutd-cgl.github.io/supp/Publication/papers/2015-SIGGRAPH-InterlockFurniture.pdf
- says: Cover the parts by overlapping groups of three or four that each lock with one key, and let each later group share at least two parts, its key included, with an earlier one. Then the whole assembly locks with one key. The appendix proves it by induction on the number of groups.
- read: body, through a page reader
- gives: Locking of many parts from small checks. Straight joints and sliding only.
- use: Grow a large kit group by group in place of testing every set of parts.
- for: T M
- where: research/apart/take_apart_prior.md

### locked_and_loaded
- cite: Wang, Song, Isvoranu, Pauly, Design and structural optimization of topological interlocking assemblies, ACM Transactions on Graphics 38 (2019), https://infoscience.epfl.ch/record/273213/files/paper.pdf
- says: With a fixed frame, blocks have no first-order motion exactly when they stay in balance under every outside force and torque. It follows from Farkas' lemma.
- read: body, through a page reader
- gives: Two views of one linear test, in exact contact and without friction. A gap needs its own argument.
- use: One linear program certifies both that nothing starts to move and that the structure carries any load.
- for: T
- where: research/apart/take_apart_prior.md

### two_block_kinds
- cite: Zhang, Koga, Balkcom, Interlocking block assembly with robots, IEEE Transactions on Automation Science and Engineering 18 (2021), https://par.nsf.gov/servlets/purl/10316181
- says: Large voxel shapes are built from two kinds of jointed blocks, a cube and a post, so that a few keys lock each layer. A cube of N squares can be built in parallel in time of order the cube root of N (Theorem 1).
- read: body, through a page reader
- gives: Locked structures of any size from two kinds of parts. The locking is argued for the construction and is not a numbered theorem.
- use: A kit that builds many locked shapes from two part types.
- for: example T
- where: research/apart/take_apart_prior.md

### unique_jigsaw
- cite: Martinsson, A linear threshold for uniqueness of solutions to random jigsaw puzzles, https://arxiv.org/abs/1701.04813
- says: An n by n jigsaw gets q edge shapes at random. With high probability it has two really different solutions when q is at most (2/sqrt(e))n. When q is at least (2+eps)n all solutions are alike up to swapping equal pieces.
- read: abstract
- gives: How many edge shapes a large jigsaw needs for one solution. Only fitting is counted, not reaching the finished picture.
- use: Choose the number of edge shapes when a flat assembly kit should have one answer.
- for: bound
- where: research/apart/take_apart_prior.md

### union_closed_share
- cite: Alweiss, Huang, Sellke, Improved lower bound for Frankl's union-closed sets conjecture, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v31i3p35
- says: In every family closed under union, other than the one with only the empty set, some element lies in at least (3-sqrt(5))/2, about 0.38, of the sets. One half is conjectured.
- read: abstract
- gives: With the law of out-sets, some part of every puzzle that opens is gone in at least 38 percent of its out-sets.
- use: A curious fact for a page. Any box built from a family is also a physical test case for the conjecture.
- for: M
- where: research/apart/take_apart_prior.md

# Corrections to existing entries of index/known.md

- `interlocking_tests`: change `read` to "the test as restated in full in Ma and others, https://arxiv.org/abs/2611.20401". The test needs at least three parts, and the single part that splits off must be the same one on every axis. The 2012 paper reports 8 pieces in a 4 by 4 by 4 cube and 13 in a 5 by 5 by 5 cube (https://www.cse.cuhk.edu.hk/~cwfu/papers/recurpuzzle/index.htm).
- `interlocking_foundations`: change `read` to "theorem statements". Proposition 3.10 is as written. Add that the converse for translations holds for one family of periodic assemblies (Theorem 4.7).
- `two_hands_fail`: add that Theorem 7 (among five convex solids one can always leave alone) makes six the smallest number for the first example.
- `many_hands`: add the origin of the first statement, de Bruijn 1954 and Dawson 1984, as credited by Snoeyink and Stolfi.
- `ziggu_moves`: now also published at FUN 2026, https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.html
- `motion_cells_of_assemblies` is the general form of `blocking_graphs`. Let each entry name the other.

# Entries for research/open_questions.md

- Which building sets come from assemblies of connected solids? A building set lists the clumps that cannot be split (Postnikov, Definition 7.1). Three parts that separate in pairs but not all together would already give one that is no graph's. No source was found that asks this.
- Which families of out-sets need helper parts? The flat version of this question is open in Demaine, Demaine and Uehara (2012).
- How many lanes does a family of out-sets need? For families where parts leave one at a time the least number of removal orders that generate it is the width of its order of paths (Eppstein, Learning sequences, https://arxiv.org/abs/0803.4030). Nobody was found who asks for the smallest box.
