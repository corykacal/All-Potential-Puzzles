# The right statement of the universal puzzle theorem

**Status: early draft.** Claims below are written down before their proofs are checked. Nothing here is accepted by Lean yet.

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
