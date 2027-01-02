# Unfinished work on the universal theorem

Partial results are kept here so that nothing is lost. Finished results are in [subtheorems.md](subtheorems.md). Every Lean file below is accepted by Lean as far as it goes, with the three standard axioms, unless the table says otherwise.

| Question | What is done | What is missing |
|---|---|---|
| Which contacts of any kind make every puzzle? | [RodKindsAll.lean](../../proofs/RodKindsAll.lean). If a collection of rod kinds is safely tight, every closed solution shrinks, and a ring of five positions is out of reach | Every other collection makes all reversible puzzles. The known theorem on solution spaces says so, but it is not in Lean |
| Is one kind of rod enough? | The rod "never all three alike", which may also touch a wall, replaces blockers and three-way rods. The small gadgets were checked by a program | The Lean proof for whole puzzles is in pieces that do not fit together yet |
| How much hidden work does a one-way puzzle need, and can it be played with closed eyes? | [BlindLatch.lean](../../proofs/BlindLatch.lean). Eight pushes for each move and no fewer, one fixed list of pushes for each goal, and a form with one crank that never turns back. All for plates | The same for the solid box, where the rods have to be pushed too |
| Does smooth sliding add ways around? | A [written proof](smooth_loops.md) that it does not, for all boxes of unit-cube solids | The Lean file has three errors in its last part |
| The simplest box for all reversible puzzles on N positions: one slider for each position, and two may be in together only if the puzzle has the move | Counted as N^2 + 2 N - 5 solid parts. The logic is proved in Lean | The solid box and its loops. A one-way version |
| The smallest boxes with long solutions | [LongSolutions.lean](../../proofs/LongSolutions.lean) for the Chinese rings | A search for shorter boxes, and the same for one-way puzzles |
| Endless puzzles that a program lists | [EndlessRails.lean](../../proofs/EndlessRails.lean). Three endless rails are enough | Whether two rails are enough here. Without the program they are |
