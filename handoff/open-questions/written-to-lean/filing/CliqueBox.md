# Filing: CliqueBox

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 10 seconds to compile. Imports: UniversalPuzzle and SwitchCount. `proofs/SwitchCount.lean` has no import line of its own ("Prepend `UniversalPuzzle.lean`"), so to import it, compile it with the line `import UniversalPuzzle` in front.

File: `proofs/CliqueBox.lean`.

## Row for index/lean.csv

```csv
CliqueBox,clique_box exact_plays fibers reading_is_least balanced_box chain_slow no_fewer_switches small_boxes,"One box with N(N-1)/2 switches and 2N-3 other pieces and N(N-1)/2+N-2 rules on at most three pieces is every undoable puzzle on N positions for N at least 3; with the long rule split as a balanced tree a move needs at most 2 log2 N + 2 piece moves between clean states, and as a chain it can need N-1; no box has fewer switches",UniversalPuzzle SwitchCount,M bound
```

## Changed entry for index/theorems.md

```markdown
### clique_box
- status: lean
- where: proofs/CliqueBox.lean `clique_box` `exact_plays` `fibers` `balanced_box` `chain_slow` `no_fewer_switches` `small_boxes`; research/universal/universal_puzzle_prior.md; lab/clique_box_check.py
- says: For N at least three, one list of rules on at most three pieces serves every puzzle on N positions whose moves can be undone. It has a switch for each pair of positions and 2N-3 other pieces, in N(N-1)/2 + N-2 rules. Two positions may be on together only when their switch allows it, at least one is on, and the reading is the least one that is on. From every hidden state a play with k changes of the reading exists exactly when the puzzle has a play with k moves, and the states with one reading are connected. Every puzzle has exactly one setting, and no box uses fewer switches. With the long rule split as a balanced tree, k moves need at most k(2 log2 N + 2) moves of pieces between clean states, and at most 2(2N-3) more between any two states. Split as a chain, one move can need N-1.
- limits: Logic only, no solid parts. The logarithm counts from clean states, where one position piece and only the helpers above it are on. Clearing any other state can take up to 2N-3 moves, once at each end. Nobody has shown that 2N-3 other pieces or the number of rules are least. The switch bound needs one fixed reading for each setting (`FreeLabels.lean` treats free labels).
- for: M bound
- needs: universal_puzzle_lean
```

## Sentences to change in research/universal/universal_puzzle_prior.md

1. In 1.1, replace
   "*Computed.* I enumerated all graphs on N <= 5 labelled vertices"
   by
   "*In Lean.* [CliqueBox.lean](../../proofs/CliqueBox.lean) proves this for every N: `clique_box`, `exact_plays`, `fibers`.

   *Computed.* I enumerated all graphs on N <= 5 labelled vertices"
2. In the table of 1.1, replace
   "this box, N >= 4"
   by
   "this box, N >= 3"
3. Below the table, replace
   "(For N = 1, 2, 3 there are N pieces and N(N-1)/2 + 1 rules.) A balanced split of the long rule instead of a chain should give O(log N) hidden moves for that part; I did not check this."
   by
   "(For N = 1, 2, 3 there are N pieces and N(N-1)/2 + 1 rules, `small_boxes`.) A balanced split of the long rule instead of a chain keeps all these numbers. Call a state clean when one position piece and only the helpers above it are on. Then k moves of the puzzle need at most k(2 log2 N + 2) moves of pieces between clean states, and at most 2(2N-3) more between any two states (`balanced_box`). In the chain one move can need N-1 moves of pieces, also between clean states (`chain_slow`)."
4. In 1.1, replace
   "It is easier to prove in Lean and easier to build."
   by
   "It is proved in Lean and easier to build."
5. In 5b, replace
   "A balanced split should match it up to a constant; to be checked."
   by
   "A balanced split matches it up to a constant between clean states: at most 2 log2 N helpers move (`balanced_box` in CliqueBox.lean)."
6. In 5c, replace
   "Upper bound: the clique box of 1.1, with each switch in exactly one rule."
   by
   "Upper bound: the clique box of 1.1, with each switch in exactly one rule. Lean has both: `no_fewer_switches` and `clique_box` in CliqueBox.lean."

Row `clique_box` of research/families.csv: replace "logic only and not in Lean with a program check through five positions" by "logic only" and set its evidence to `lean`, its find to `theorem clique_box` and its note to `../proofs/CliqueBox.lean`, as in the rows of other Lean results.

## Errors or gaps in the note

No error. Two remarks.

* The counts 2N-3 and N(N-1)/2 + N-2 hold from N = 3 on, not only from N = 4.
* The expected O(log N) for the balanced split is true between clean states. It is not true from every hidden state, because up to N-3 helpers and N-1 position pieces that are on for no need may have to be cleared first. This is paid at the two ends of a play and not for each move.
