# The right statement of the universal puzzle theorem

**Status: short summary, the theorems are in Lean.** Points 3 to 6 are accepted by Lean in [StatementCore.lean](../../proofs/StatementCore.lean): `same_counts`, `implements_iff_branching`, `every_housing`, `every_housing_states`, `Implements.glue`, `Exact.glue`, `start_counts_not_kept` and `hidden_pin_jams`. The file treats machines with states and steps, not solids. In point 5 the parts of a glued machine can't disturb each other by definition. Points 1 and 2 are explanations. The long note that compares this with published notions is not written.

## Main points worked out so far

1. "Every finite puzzle is a mechanism" has almost no content. A ball in a maze with one room for each position and one tunnel for each move is every reversible puzzle with one moving part. A statement that only keeps "can the goal be reached" has no content either, because a small mechanism can compute the answer inside and open a door.
2. An abstract puzzle is an interface. A physical object is an implementation. The object has states, steps and a reading. A step is shown when the reading changes and hidden otherwise.
3. The right notion of "the object is the puzzle" is the one that survives when the object is built into any larger object. Claim: the following are equivalent for a machine and a puzzle.
   * In every housing, the same readings can be reached from every hidden state.
   * From every hidden state and for every k, the same readings can be reached with exactly k shown moves.
   * The reading is a branching bisimulation.
4. The stronger notion, exact counts between every two full states, is equivalent to the previous one plus "hidden moves join any two states with the same reading", and it is the answer to the same question in every housing about full states.
5. Both notions are kept when two machines share parts, if the pose of the shared parts is part of both readings and the private parts of the two machines never touch. Exact counts from the start alone are not kept.
6. If the shared part is hidden, two correct machines can jam each other.
