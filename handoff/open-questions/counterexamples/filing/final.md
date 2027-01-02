# Can all clauses of the puzzle theorem hold at the same time?

Claim: the theorem at the top of `research/universal/subtheorems.md`.

Early record, written before the searches are finished.

- The box of `proofs/OneLatch.lean` does not have exact loops in the sense of item 3 and of `NoIdleLoops.lean`. Two positions with a
  move each way are enough. The play that goes over and comes straight back shows a move that is taken back at once. It cannot be
  shrunk, because each change of the view is a click of the latch, a click that changes the view is never legal backward, and
  exchanging steps keeps the number of such clicks.
- `every_puzzle` of `OneLatch.lean` gives the box |P| + 3 position plates for a puzzle with |P| positions. So one position always has
  four plates. Going from one of these plates to another and back is an idle closed play that cannot be shrunk.
- With the stricter rule `Wheel`, latch in, button in, latch out, button out is an idle closed play that cannot be shrunk.
- No impossibility is known so far. A box with a free pointer for moves that can be reversed and the latch for one-way moves is a
  candidate that keeps every clause.
