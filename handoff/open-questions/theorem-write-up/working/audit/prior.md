# Which parts of the universal puzzle theorem come from earlier papers

Repository state: commit 912ffad.

**Reading marks.** [S] I asked for the numbered statement at the source. The fetch tool returns extracts and paraphrases, so compare the wording with the PDF before quoting. [L] library note only. [I] inference made here or in the library, not stated by the source and not reviewed. "No source" always means: no earlier source found in a targeted search.

## Two size-free statements that follow from published lemmas

1. **Reversible puzzles with exact lengths.** The clique construction in `universal_puzzle_prior.md` 1.1 is a correct short deduction from GKMP Definition 3.1 and Lemma 3.5.
2. **Exact loops too (new remark, [I]).** Take one piece per position. Legal: one piece on, or the two ends of a move on. Read the first piece that is on. The legal states form the graph with every edge cut in two, so there are no extra loops. This needs rules "not both" for unjoined pairs, "not all three" for triples, and one long rule. Schnider and Weber split the long rule without changing the shape (proof of Lemma 2.5, all point preimages are cubes). So the bare `exact_iff_undoable` also follows in a few lines. I checked all 1099 labelled graphs on 1 to 5 positions by computer (`prior_edge_box.py` beside this file): readings, connected fibers and Betti numbers 0 to 2 agree. Nobody has written this out. It uses about N^3/6 rules, so the size bounds of `NoIdleLoops.lean` are untouched.

## Part by part

### 1. Rules on three pieces make every reversible puzzle
- **Published:** Gopalan, Kolaitis, Maneva, Papadimitriou (GKMP), cs/0609072 [S]. Definition 3.1: each legal setting has a hidden setting, its hidden settings are connected, and neighbours share one. Lemma 3.5 is itself the long-clause lemma: every relation has this with 3-clauses, by (x1 or x2 or y) and (not y or x3 or ... or xk). Schwerdtfeger 1312.4524, Section 3.1 [S]: composition needs distinct variables in each rule.
- **Leaves open:** relations whose moves flip one variable, not arbitrary graphs. Solution graphs merged by reading are defined by Bonsma and Paulusma 1509.06357, Section 3 [S], who do not say which graphs occur. Reversible in, reversible out is Corollary 4.15 of Gadgets and Gizmos 2612.10147 [S].
- **Wording:** "The bare statement follows from Lemma 3.5 of GKMP in a few lines. Lean checks it."

### 2. Exact lengths
- **Published:** GKMP Lemma 3.2 [S] says only "at most d" in one direction and "connected" in the other. Exactly k visible moves from every hidden state follows from conditions (ii) and (iii) [I].
- **Wording:** "follows from Definition 3.1 of GKMP; not stated there."

### 3. Size follows a circuit
- **Published:** GKMP Lemma 3.6 [S], a Turing machine's configuration graph, reachability only. Hirahara and Ohsaka 2401.00474, Section 5.2 [S]: two encoded vertices and a proof, one copy blanked and rewritten. The same exchange, for reachability only.
- **Leaves open:** linear size from a circuit, exact lengths, all hidden states.
- **Wording:** "No source for the statement. The exchange of two copies is known."

### 4. One box for all puzzles
- **Published:** Valiant's universal circuits, 1976 [L, and the library did not open the original either].
- **Leaves open:** one list of short rules with switches and exact play. The N-position box is the clique box with switches, again a short deduction [I]. `SlimBox.lean` combines a universal circuit with `small_machine`.
- **Wording:** "follows from parts 1 and 3 with a universal circuit; the combined statement has no earlier source we found."

### 5. Solid boxes of blocks
- **Published:** Hearn and Demaine cs/0205005, Theorem 15 and Corollary 16 [S]: sliding blocks are PSPACE-hard even for 1 by 2 blocks. Nothing on lengths or arbitrary graphs. Abrahamsen et al. 2412.21017, Theorem 2 [S]: 8 by 8 squares, reachability. Vergis, Steiglitz, Dickinson 1986, Section 7 [S]: a proposed "3-SAT Machine" of gears, differentials and smooth cams that looks for a downhill direction. No theorem about legal positions or moves. Kapovich and Millson math/9803150, Theorem B [S]: linkages realize every compact real algebraic set, **up to finitely many copies**.
- **Practice:** Drexler's rod logic (crossing rods whose knobs block each other, read in Freitas 1999, 10.2.1 [S]) and railway lever frames (Tuttle [S], secondary). Neither comes with a theorem about all rule lists.
- **Leaves open:** loose solids for every rule list, exact lengths, a linear number of parts, assembly.
- **Wording:** "No earlier source found. Rods that block each other are an old idea."

### 6. Continuous sliding equals whole steps
- **Published:** Alpert et al. 2010.14480, Theorem 3.5 [S]: for labelled unit squares in a rectangle, touching allowed, the complex of whole placements is a deformation retract. **Stronger** than `GridMotion.lean` in that case. Wawrykow 2504.10406, Theorem 1.4 [S]: certain surfaces, at most n squares. Abrahamsen et al., proof of Lemma 13 [S]: rounding for equal squares in a grid polygon with whole start and target.
- **Leaves open:** other shapes, mixed sizes, more axes, hooked groups, gaps.
- **Wording:** "extends known results for equal squares; the rounding idea is known."

### 7. Exact loops
- **Published:** Schnider and Weber 2307.03446, Lemma 2.5 [S], with a Smale-type mapping theorem quoted as Lemma 2.4.
- **Leaves open:** size from a circuit (`small_exact`), rods with four places (`LoopsKept.lean`), solids (`PlateHomotopy.lean`, `PlatePaths.lean`).
- **Wording:** "Without a size bound this follows from Lemma 2.5 (short deduction, not reviewed). No source for the size or for solids."

### 8. One latch for one-way moves
- **Published:** Bosboom et al. 2006.01256, Theorem 2.4 [S]: any self-closing door simulates every gadget. One many-tunnel door per state, two tunnels per transition, lengths not discussed, doors called not reversible. Corollary 4.15 of 2612.10147 [S] is the published analogue of "reversible parts give only reversible behaviour".
- **Leaves open:** a fixed number of irreversible parts, exact lengths, solids. The Gizmos text that I could open stops inside Definition 5.3, so Theorems 5.8 to 5.11 are **unread**. The authors' Table 2 says: door 5.8, self-closing door 5.9, 2-toggle for reversible gizmos 5.10. All for regular prefix-closed gizmos. A person must read Section 5 before publication.
- **Wording:** "No earlier source found for one latch in all. The latch is an assumed rule."

### 9. Rules on two pieces are too weak
- **Published:** majority closure, Schaefer 1978 in GKMP Section 2. GKMP Lemmas 4.2 and 4.3 [S]: components stay closed, distance is the number of differing variables. This is `shortest_play`. Dechter 1990, Theorem 2 [S]: two-valued hidden variables never help pair rules. Cohen, Jeavons, Živný 2008, Theorems 22 and 25 [S]: with two values, pairs are weaker than triples. With three or more, pairs suffice. Meyer and Opršal 2409.12627, Corollary 5.1 [S]: contractible components for templates with a Taylor polymorphism; that this covers 2-SAT is [I].
- **Exact criterion:** "every closed solution shrinks" is triviality of the discrete fundamental group, Lutz 2005.13557, Proposition 2.2 [S]. That the condition is **necessary** is a short corollary of known facts. That it is **sufficient** has no source.
- **Wording:** exactly these two sentences.

### 10. Number of switches and rules
- **Published:** counting in the style of Shannon and Riordan [L]. Krapivin, Przybocki, Subercaseaux 2611.05614 [S]: the hardest sets need about 2^(n/2) rules of any length.
- **Wording:** "The lower bounds are the usual count. The matching box has no source we found." Give this as a remark. N(N-1)/2 is for reversible puzzles, N(N-1) with one-way moves, both for a reading fixed by the setting (`FreeLabels.lean`). The least hidden work (`hidden_work_iff`): no source, elementary.

### 11. Hidden information
- **Published:** Larsen, Laursen, Srba 2014, Theorems 2, 4, 5, 7, 8 [S], complexity of reaching a known state. Mahadev et al. 1701.00441, Theorems 1 and 3 [S]: merging particles pair by pair with shared commands, the method behind `solve_blind`. Strategy transfer: Reissig et al. [L].
- **Leaves open:** a program for every solution that works from all hidden states (`BlindPlay.lean`). Equal strategy cost in a mechanism (`opaque_box`, reviewed, ideal guides).
- **Wording:** "No earlier source found." Only one search was made here, so this is the weakest of the negative findings.

### 12. Shapes of solution spaces
- **Published:** Schnider and Weber [S]. Lemma 2.1: every closed bounded semialgebraic set is homeomorphic to an induced cubical complex. Lemma 2.5: 3-SAT reaches all homotopy types. Lemma 2.7 and Theorem 1.13: p-positive-n-negative-k-SAT does so exactly in the NP-complete cases. Corollary 3.10: no higher homology for 2-SAT. **No size bound.** Dochtermann math/0702471 [S, abstract]: Hom complexes reach every finite complex. Linkages: see part 5.
- **Leaves open:** polynomial size (`compact_topology`, written), solids (`plate_equivalence`, Lean; `plate_complex`, written).
- **Wording:** "Universality of shapes is known. What is added is the size and the solids."

## Wrong numbers, over-claims and stale sentences

1. **Reversed bound.** `known.md` `unary_planning`: "Shortest plans **reach at least** 3 * 2^(n-2) steps". Theorem 1 of 2602.08708 says **at most**, for n at least 16 and "good" instances. The authors even suspect polynomial length. So "ready families with the longest known solutions" is also wrong.
2. `known.md` `motion_gadgets`: "The closest published result to UniversalPuzzle.lean". GKMP Lemma 3.5 is closer.
3. `known.md` `finite_motion_map`: Schwartz and Sharir **forbid contact** (they remove a closed forbidden set), so Theorem A does not cover tight boxes as stated. Theorem 3 is about real algebraic varieties. Cells for closed contact sets come from Theorem 1 (Collins) [I]. `subtheorems.md`, "Finitely many rigid parts always have a finite map", needs "with semialgebraic shapes", as `motion.md` says.
4. `known.md` `analog_machines`: "The nearest earlier machine for such rules" is too strong, see part 5.
5. `known.md` `encoding_counts`: Theorem 6 counts sparse functions. The general statement is Proposition 36 with Lemma 34, as `SwitchCount.lean` cites.
6. `known.md` `clique_reconfiguration`: Theorem 1 is right, but the paper never says "simplex graph".
7. `known.md` `door_gadgets`: "smallest base". The paper says "simplest", in quotation marks, and proves no minimality.
8. `known.md` `adaptive_synchronizing`: the proof of Theorem 5 gives (n-1)n^2/2. The library gives twice that.
9. `subtheorems.md`, "Is the theorem new?": Kapovich and Millson need "up to finitely many copies". "No source" for two-piece rules should be split as in part 9.
10. `LoopsKept.lean`, "We know of no earlier proof of `every_puzzle_keeps_loops`": true for rods, but the version with rules on three pieces is Schnider and Weber Lemma 2.5.
11. `every_puzzle` names different theorems in `CompactMachine.lean` and `OneLatch.lean`. Always give the file.

The numbers given in the task for GKMP, Schnider and Weber, Bosboom et al. and `hard_squares` are correct.

## Not checked
arXiv downloads were blocked, so everything went through the fetch tool. Not opened: Valiant, Quillen, Walsh, Barcelo et al., Lupanov, Chalopin et al., King, and 2612.46944 (shadows of a cycle).
