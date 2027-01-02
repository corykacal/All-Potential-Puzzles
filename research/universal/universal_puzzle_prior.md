# Earlier work on the machine theorems

Status: literature check, 2 January 2027. It is a targeted search and not an exhaustive one. It builds on [compact_machine_prior.md](compact_machine_prior.md) and [unified_prior.md](unified_prior.md).

**Reading levels.** [T] = the source was read at the numbered statement, in extracts. Wording must be checked before quoting. [C] = the source's own table or summary cites the theorem, and its statement and proof were not seen. [S] = seen through another paper's citation. [I] = an inference or proof made here.

| Theorem | Verdict |
|---|---|
| 1. machine_iff_undoable, one_box | **Partly known**: a few lines from published lemmas, and a much smaller box follows |
| 1. small_machine (linear in a circuit for the edge relation) | **No source found** |
| 2. every_puzzle | **Known** (GKMP Lemma 3.5 and Definition 3.1) |
| 2. two_copies, compact_machine, circuit_machine (linear size) | **No source found** for the size; property and ideas known |
| 3. one_maze, three_mazes | **No source found**; ingredients known |
| 4. one rigid body, any finite 2-complex | **No source found**; known for linkages |
| 5a. 2-literal rules, parity | **Partly known**: short corollary, and a stronger theorem follows |
| 5b. log_w n hidden flips | **No source found**; elementary |
| 5c. N(N-1)/2 switches | **No source found** in this form; the lower bound is a one-line count |

## 1. UniversalPuzzle.lean

### 1.1 The most useful finding: the two size-free theorems are a corollary of published lemmas

**Published ingredient A.** Gopalan, Kolaitis, Maneva, Papadimitriou (GKMP), https://arxiv.org/abs/cs/0609072 (v2) [T].
* Definition 3.1, faithful expressibility: R(a) iff some witness y satisfies phi(a,y); the witnesses of each a form a connected set; two members of R that differ
  in one coordinate have a common witness. This is exactly the structure `Faithful` (fit, fill, joined, shared) in CompactMachine.lean.
* Lemma 3.2: paths project without getting longer, and connected solutions lift between *any* two witnesses of the ends. Schwerdtfeger,
  https://arxiv.org/abs/1312.4524, Section 3.1, corrects it: variables inside one constraint must be distinct.
* Lemma 3.5: every relation is faithfully expressible by 3-clauses. A long clause (x1 or ... or xk) becomes (x1 or x2 or y) and (not y or x3 or ... or xk).

**Published ingredient B.** The simplex graph: vertices are the cliques of G, and cliques that differ in one vertex are joined. Without the empty clique this is the
token addition/removal graph TAR(1) of cliques. Ito, Ono, Otachi, *Reconfiguration of cliques in a graph*, https://www.arxiv.org/pdf/1412.3976, Theorem 1(a) [T]:
a token sliding instance equals a TAR instance and distances are exactly doubled. For a single token, sliding is walking on G itself.
See also https://arxiv.org/pdf/2506.07821 [T] (TAR, simplex graphs, Proposition 25: these are median graphs). None of these papers says "every graph is a contraction of a solution graph".

**Corollary [I], with proof.** Let G be any graph on 1..N. Take pieces x_1..x_N and these rules:
* for each pair u < v: (not x_u or not x_v or s_uv), where the switch s_uv says "u and v are joined";
* one rule (x_1 or ... or x_N), split by Lemma 3.5 with N-3 chain pieces;
* reading = the least u with x_u on.

*Proof.* Legal states are nonempty cliques of G. A clique with least member u shrinks to {u} without changing the reading, so the states with one reading are connected. If one flip
changes the reading from u to v, both lie in the larger of the two cliques, so uv is an edge. If uv is an edge with u < v, the state {u,v} reads u, and switching u off gives {v}. The chain
pieces are harmless because their settings for a fixed clique are connected, and a setting that fits the smaller clique also fits the larger one. So from every hidden state there is a play with exactly k
changes of the reading iff G has a walk with exactly k steps.

*Computed.* I enumerated all graphs on N <= 5 labelled vertices (1024 for N = 5), with the chain pieces: every fibre is nonempty and connected and the quotient graph is exactly G. No failure. Script: `lab/clique_box_check.py`.

| | one_box in the file | this box, N >= 4 |
|---|---|---|
| switches | N^2 | N(N-1)/2, which is optimal by 5c |
| other pieces | 12N^2 + 28N + 4 | **2N - 3** |
| rules with 3 literals | 28N^2 + 66N + 3 | **N(N-1)/2 + N - 2** |

(For N = 1, 2, 3 there are N pieces and N(N-1)/2 + 1 rules.) A balanced split of the long rule instead of a chain should give O(log N) hidden moves for that part; I did not check this.

**Consequence.** `machine_iff_undoable` and `one_box` are correct but should not be presented as new deep theorems. I recommend the clique box as the main construction, with citations to GKMP Lemma 3.5
and the simplex graph. It is easier to prove in Lean and easier to build. I found nobody who states the combined sentence "every finite graph is played exactly by 3-literal rules".

### 1.2 The gizmo framework, compared exactly

*Gadgets and Gizmos*, https://arxiv.org/abs/2612.10147, preprint of December 2026.
* Theorem 5.8 [T]: the door is universal for regular prefix-closed gizmos. An automaton with k states, all accepting, and m transitions takes k + 2m doors.
* Definition 3.6 [T]: a gizmo is a *set of traversal sequences* on a set of locations, closed under joining a->b, b->c into a->c and under inserting a->a.
* Definition 3.15 [T]: simulation = tensor product of gizmos, quotient of locations, restriction to some locations, up to isomorphism. So it is equality of two languages of traversal sequences.
* Definition 4.5 [T]: a regular gizmo is reversible if a reversible NFA with one starting state recognises it (each transition a->b: s->s' comes with b->a: s'->s). Definition 4.14 and Theorem 4.13 [T]: equivalently XYZ => XYY^-1YZ and XZ,Y => XX^-1Y.
* Corollary 4.15 [T]: reversible gizmos are closed under arbitrary simulation. Corollary 4.10 [T] is the same for finite unions of reversible gizmos. Theorem 4.9 and 4.13 are characterisations, not simulation results.
* Theorem 5.10 [T]: the 2-toggle is universal for regular reversible prefix-closed gizmos. Corollary 5.11 [T]: so is the tripwire-lock.
* *Walking through Doors is Hard*, https://arxiv.org/abs/2006.01256 [T], Section 1.1 (simulation by legal traversal sequences) and Theorem 2.4: self-closing doors simulate every gadget, with one door per state and two tunnels per transition. Doors are not reversible.

| | gizmos | UniversalPuzzle |
|---|---|---|
| who moves | one agent walking through a network; its walk selects the gadget change | free flips of any piece |
| what is kept | the set of possible traversal sequences | exact number of visible moves between any two states |
| every hidden state | not promised: a nondeterministic automaton may have got stuck and the language does not show it [I] | yes, no hidden state is a dead end |
| length | not kept; no discussion of timing found | kept exactly |
| size | finite; k + 2m doors (Theorem 5.8) | explicit |
| local rule | 2-toggle: 2 states, 4 locations | clauses on 3 binary variables |
| same idea | reversible in, reversible out (Cor 4.15), and one reversible gadget generates all reversible behaviour (Thm 5.10) | undoable iff machine |

The "only if" direction (a machine is undoable) is the same easy observation as Corollary 4.15.

### 1.3 Reconfiguration literature
* GKMP Lemma 3.6 [T]: PSPACE-completeness of st-connectivity for 3-CNF from a space-bounded Turing machine. It encodes the configuration graph of one machine with connectivity only. It is not about arbitrary graphs or exact lengths.
* *Using contracted solution graphs*, https://arxiv.org/pdf/1509.06357 [T]: defines contracted solution graphs (Section 3). No statement that every graph occurs. This is the right existing name for the quotient used here.
* Succinct graphs: Hirahara and Ohsaka, https://arxiv.org/abs/2401.00474, Section 5.2 (read for the earlier note): the edge relation is a circuit, two encoded vertices, one is blanked and rewritten while the other holds. **Same mechanism as `small_machine`**, but only start-to-goal reachability and gaps, not exact moves from every hidden state.
* Hypercube minors: every graph with at most c 2^d/d edges and no isolated vertices is a minor of Q_d, and this is tight; Hogan et al., https://arxiv.org/pdf/2502.06629, Theorems 2.2 and 3.1 [T]. Minors allow edge deletion, which a machine cannot do for free, and there is no locality.
* Ghrist and Peterson, *The geometry and topology of reconfiguration*, https://www2.math.upenn.edu/%7Eghrist/preprints/statecpx.pdf [T]: every finite CAT(0) cube complex is a state complex (Cor 5.14), not every nonpositively curved one is (Cor 5.6). No hidden variables and no bound on the size of local rules.

**Verdict.** Partly known (machine_iff_undoable, one_box). No source found for small_machine: closest GKMP Lemmas 3.5 and 3.6 and Hirahara-Ohsaka Section 5.2.

## 2. TwoCopy.lean and CompactMachine.lean

* `every_puzzle` (any R in {0,1}^n, no size): **known**. It is GKMP Lemma 3.5 with Definition 3.1. Exact visible length follows from Lemma 3.2 and conditions (ii) and (iii). The file should cite it.
* `two_copies`, `compact_machine`, `circuit_machine`: **no source found** for "m rules with h possibly jamming hidden variables, or a circuit with g gates, become a faithful 3-CNF with O(n+h+m) or O(n+g) variables and clauses".
  Closest: GKMP Definition 3.1 and Lemma 3.5 (same property, but starting from a CNF of R without jamming witnesses, so possibly exponential), and Hirahara-Ohsaka Section 5.2 (same exchange of two copies, reachability only).
* Differences to claim: linear size from a circuit or from any 3-CNF with hidden variables; repair of jamming witnesses; visible single flips.
* *Can the size be improved?* For one circuit-recognised set no better bound than linear should be expected. For the worst set R the count gives about 2^n/n 3-clauses, and circuits of size O(2^n/n) exist for every function (Shannon, Lupanov),
  so `circuit_machine` is optimal up to a constant for the hardest puzzles [I]. This gives a matching pair of bounds if the circuit theorem is cited.
* Counting source for SwitchCount Part 2: *The CNF Encoding Complexity of Boolean Functions*, https://arxiv.org/pdf/2611.05614 [T]. Lemma 34: at most 3^((n+q)q)+1 functions of n inputs have encodings with q clauses. Theorem 6 and the text after it: with clauses of *unbounded* width every function has an encoding with O(2^(n/2)) clauses, and this is optimal.
  The text notes that encodings of bounded width obey a stronger count. Proposition 30: a minimal encoding has fewer hidden variables than clauses. **So the bound 2^n/n needs the width limit 3; say so.** These encodings do not keep connectivity.

## 3. OneMaze.lean and three_mazes_lean.md

**Closest source.** Bose and coauthors, *The Shadows of a Cycle Cannot All Be Paths*, https://arxiv.org/pdf/1507.02355 [T]. It starts from Oskar's maze: three orthogonal rods, three face mazes.
It reports Lenstra's question whether a closed curve can have three shadows without cycles, and Rickard's positive example. Theorem 5: the three shadows of a cycle cannot all be paths. Theorem 9, printed without proof, says that if all three shadows are free of cycles and one is a path, another has at least two branch points. This is false as stated. A lattice cycle of 46 steps has two path shadows and a third with a single branch point, of degree four (Pejó and Földvári, Proposition 4.1). It becomes true if a branch point of degree k counts k - 2 times (their Theorem 1.1). Do not use Theorem 9. It notes that for three given projections there is a unique largest compatible set, which is the legal set of our machine.
*Differs:* one curve at a time, no arbitrary graphs, no statement that the full preimage of the three mazes is controlled, no fixed comb.
* Follow-up: Pejó, Földvári, *Leaves and branch points in the shadows of a cycle*, https://arxiv.org/abs/2612.46944 (preprint, December 2026) [T]. If all three shadows are free of cycles and one is a path, another has at least four leaves (Theorem 1.1). If two are paths, the third has at least four leaves (Corollary 1.2). Theorem 1.3 lists all possible leaf counts. It also refutes Conjecture 1 of Bose and others. It treats one curve at a time. See `cycle_shadow_leaves` in the index.

**Ingredients.**
* Three pages: every graph embeds in a three-page book if edges may cross the spine (Atneosen 1968; Enomoto and Miyauchi 1999: O(log n) crossings per edge; Enomoto, Miyauchi, Ota 1999: needed for some graphs). Read only in https://en.wikipedia.org/wiki/Book_embedding [S].
  `three_mazes` is a grid version with four pages on two planes. Using the logarithmic construction may shorten its boards, whose size is now about 4mn [I].
* Grid drawings: Biedl, Thiele, Wood, https://users.monash.edu/~davidwo/papers/BTW-Algo06.pdf, Theorem 6 [T]: every graph has a drawing with vertices as parallel lines, one plane per edge, three bends per edge. `one_maze` is flatter: avenues on one level, streets on another, vias at incidences. This is two-layer wiring as in chip layout. I found no numbered theorem for it.
* Oskar's cube pages: https://questrel.com/puzzles/competition/games/oskars.cube.html (a cell is open iff it is open in all three projections) and https://blog.doingsciencetostuff.com/2020/11/29/a-mazing-cubes/ (random generation; no theorem) [T].

**What is new as far as I can see:** the legal set is *exactly* the intersection of three cylinders, so no extra passages appear; two of the three rules are one fixed comb for all graphs; the third bar needs exactly three positions; one play for each walk.
**Verdict.** No source found. Searched: book embeddings, orthogonal 3D drawings, two-layer wiring, Oskar's cube, hypermazes, three projections, subgraphs of products of paths.

## 4. one_body.md

**Closest sources.**
* Linkages: Jordan and Steiner 1999, and Kapovich and Millson 2002, as Theorems 4.1 and 4.2 in Farber's survey, https://math.uchicago.edu/~shmuel/AAT-readings/Robotics/Farber%20robotics%20survey.pdf [T]: every compact real algebraic variety is homeomorphic to a union of components of a linkage configuration space; every compact smooth manifold occurs up to disjoint copies.
  King, https://arxiv.org/abs/math/9807023, Theorem 3: cabled linkages without copies (read for the earlier note). *Differs:* many bodies, ideal joints, bars may cross; but full homeomorphism type and every dimension.
* The same survey treats the piano mover and SO(3) but states no realization result for one free body. LaValle, *Planning Algorithms*, Chapter 4, http://robotics.caltech.edu/~jwb/courses/ME132/LaValleBook/Cspace-CH4.pdf [T, first part]: none either.
* Hard discs and squares: particular spaces are computed (Carlsson et al. https://arxiv.org/abs/1108.5719, Alpert et al. https://arxiv.org/abs/2010.14480 [S]). No universality theorem found.

**Easy part, worth stating [I].** A tiny body that only translates gives every polyhedral domain of R^3 up to homotopy. So the content of the theorem is complexes that do not fit in R^3, such as the projective plane, and groups that are not 3-manifold groups. Pose space has dimension 6 and every finite 2-complex embeds in R^5, so nothing in the dimension count forbids it.
**What is new as far as I can see:** one rigid body, full six-dimensional pose space, every finite 2-complex including every finite group presentation, both parts connected.
Consequences to cite instead of prove [I]: by the unsolvable word problem (Novikov, Boone) there is one fixed body and room for which no program decides whether a given closed trip contracts; by Adian and Rabin no program decides, over all bodies of this family, whether every closed trip contracts. Both need the construction to be computable.
**Verdict.** No source found. Searched: free space of one rigid body, obstacles in configuration space, six degrees of freedom, caging, hard spheres, linkages, robotics surveys.

## 5. Limits

### 5a. Two-literal rules
**Known ingredients.**
* 2-clause relations are exactly the majority-closed ones, and each component is majority closed: GKMP Section 2 and Lemma 4.2(1) [T]. Lemma 4.3 [T]: inside a component the distance is the number of differing variables. **This is `shortest_play` of `PuzzleLimits.lean`, which should cite it.** See also https://arxiv.org/pdf/1907.10398, Propositions 7.3 and 7.4 [T] (2-SAT solution sets and median graphs).
* Median graphs are exactly the graphs whose cube complex is simply connected and satisfies the cube condition: Chalopin, Chepoi, Hirai, Osajda, https://arxiv.org/pdf/1409.3892, Theorem 2.7 [T]. The triangle-square complex of a weakly modular graph, median graphs included, is simply connected: Lemma 2.28 [T].

**Stronger theorem that follows at once [I].** *If Z is played by 2-literal rules under any reading, then the complex obtained from Z by filling every 3-cycle and every 4-cycle has simply connected components.*
Proof: components of the legal states are median graphs, so every closed play is a product of conjugates of squares. States with one reading are connected by still moves, so every closed walk in Z lifts to a closed play. Each legal square reads as a closed walk with at most four steps, which is filled in Z. Done.
This contains 5a, because without triangles all closed walks are then generated by 4-cycles and are even. It excludes more: **every ring with at least five positions, even rings such as the hexagon included.** The group in question is the discrete fundamental group A_1:
Barcelo, Kramer, Laubenbacher, Weaver, Adv. Appl. Math. 26 (2001), Proposition 5.12, quoted in https://arxiv.org/pdf/math/0403146 [S]. So the statement is: two-literal machines have trivial A_1. The converse holds too. `two_piece_iff` in `PuzzleLimits.lean` proves both directions in Lean: a finite puzzle has a machine with rules on at most two pieces exactly when its moves can be undone and every closed solution shrinks through triangles and squares.
**Verdict.** Partly known: I did not find the statement, but it is a short corollary of these theorems.

### 5b. Hidden work at least log_w n
Searched for auxiliary variables of long clauses, encodings of OR, local certification, bounded fan-in. Nearest: the splitting in GKMP Lemma 3.5 (upper bound, linear chain), *CNF Encodings of Parity*, https://arxiv.org/pdf/2203.01082 [S] (numbers of hidden variables and clauses, not of flips), and 2611.05614 above.
The proof is the usual count that a tree with w branches needs depth log_w n to reach n leaves. A balanced split should match it up to a constant; to be checked.
**Verdict.** No source found; elementary.

### 5c. Exactly N(N-1)/2 switches
Lower bound: 2^(N(N-1)/2) labelled graphs need that many settings, as in Shannon's count. Upper bound: the clique box of 1.1, with each switch in exactly one rule.
**Verdict.** No source found in this form. The count is folklore, so present it as a remark.

## Published results to use instead of proving again
1. GKMP Lemma 3.5 with the simplex graph: replace the one_box construction (2N-3 pieces).
2. GKMP Lemma 4.3 and Chalopin et al. Theorem 2.7: simple-connectivity obstruction, which excludes all rings of length at least five for 2-literal rules.
3. Lupanov's circuits: matching upper bound for the counting theorem on worst puzzles (classical; not opened here).
4. Hypercube minors, Theorem 2.2 of 2502.06629: suggests that rules of unbounded width need only about log2 of the number of moves in pieces. Needs a check because of edge deletion.
5. Enomoto-Miyauchi three-page embeddings: shorter mazes.
6. Shadows of a cycle, Theorem 5: no reversible loop on Oskar's cube if all three face mazes are simple paths.

## Limits of this check
* https://arxiv.org/pdf/1409.3892 and 2611.05614 were read only in part.
* "No source found" means only what the searches listed above returned.
