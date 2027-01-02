# Filing WeaveBoard

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 30 seconds to compile. Imports PairBoard (which imports PairGates).

2. Row for `index/lean.csv`

```
WeaveBoard,full_distance full_number board_number board_number_one weave_exact corridor_seven every_puzzle one_each,With posts at the missing moves inside the rows too states at distance d are exactly 4d changes apart in every graph and the board of a graph without triangles is exact for it and new states on the moves give such a board for every puzzle,PairGates PairBoard,M cost
```

3. Entries for `index/theorems.md`

New entry, after `missing_moves`:

```
### missing_moves_exact
- status: lean
- where: proofs/WeaveBoard.lean `full_distance` `full_number` `board_number` `board_number_one` `weave_exact` `corridor_seven` `every_puzzle` `one_each`; research/bars/weave_board.md
- says: With posts at the missing moves inside the two sides as well, states at distance d are exactly 4d changes apart in every graph. Without triangles there are 6^d shortest plays for each shortest walk, and the board is an exact machine for the graph with one setting per state and seven per move. For every puzzle, also with loops and parallel moves, one new state on each move and three on each loop give such a board. One new state on every move makes the price 8d, or 4d+2 with posts between the sides alone. On that board the shortest plays are 6 for neighbors and twice the shortest walks for d at least 2.
- limits: The player keeps one bar in on each side. Single changes are counted, not travel. The shape of the space of settings is not covered.
- for: M cost
- needs: missing_moves
```

Changed entry:

```
### missing_moves_shape
- status: written
- where: research/bars/weave_board.md; proofs/WeaveBoard.lean `full_distance` `weave_exact`
- says: With posts inside the two sides as well, states at distance d are exactly 4d changes apart. The space of the board keeps the shape of the graph exactly when short cycles are absent.
- limits: Lean covers the price 4d and, without triangles, the stations, corridors and plays (`missing_moves_exact`). The sentence about the shape is a written proof.
- for: M cost
- needs: missing_moves
```

4. Sentences of research/bars/weave_board.md to change. The note has no line that says it lacks a Lean proof.

* Replace "The theorems are proved here for all finite graphs." by "The theorems are proved here for all finite graphs. [PairBoard.lean](../../proofs/PairBoard.lean) contains the price in Theorem 1. [WeaveBoard.lean](../../proofs/WeaveBoard.lean) contains both numbers of shortest plays in Theorem 1, all of Theorem 2, Theorem 4 without the sentence that $|P|$ collapses to $G$, and Theorem 5 with its two prices. Theorem 3 has no Lean proof."
* In Theorem 5, after "use the board of the new graph." one may add "With posts within each side one new state on every move and three on every loop are enough, also when there are parallel moves." This is `every_puzzle`.
* In research/families.csv the row `weave_board` can name WeaveBoard.lean for 4d. The row `weave_shape` stays a written proof.

5. Errors or gaps found in the note: none. Two readings that Lean makes exact: the price 4d+2 in Theorem 5 is for two different states, as in Theorem 1. For the board with crossings only, Theorem 5 is proved in Lean as a statement on distances. That this board has the shape of the new graph rests on Theorem 3.
