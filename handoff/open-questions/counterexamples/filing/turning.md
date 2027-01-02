# Parts that turn: the box of plates and rods and the box for every puzzle

Early record, written before the proof of the repaired statement is finished.

Claim: item 2 of `research/universal/subtheorems.md`.

- With any gap width that does not depend on the size of the box the claim is BROKEN, for `PlatesOnRods.lean` and for `UniversalBox.lean`.
- The gap width of `GridMotion.lean` (one gap for each moving part and one more add up to less than a cube) is also too large.
  Two plates a, b and two rods with the rules (a or b), (not b or not a) join a=0, b=1 to a=1, b=0 at gap 0.0844, where sliding is
  safe below 0.2. The long plate leans in its chamber. It is right for the left rod and wrong for the right rod at once.
- `UniversalBox.lean` with n = 2 and allowed positions 00 and 11 joins the two at gap 0.18 and less. The key leans out of the plates.
- At gap zero, and for a gap that shrinks with the size, the claim appears true.

## Exact confirmation

`partial/turning/exact.py` checks the smallest case with exact fractions: two plates, the two rules above, gap 1/10. Sliding alone is safe for every gap below 1/5. The long plate leans by about 0.058 radians. Five arrangements were tested: plate b in, halfway and out, the left rod at either of its choices, and the right rod at its other choice. In all five no two parts touch. So b can be pushed from in to out while the leaning plate satisfies the left rule for one rod and the right rule for the other. The path between the five arrangements was checked with floating-point numbers and a clearance bound only, for M = 2, 3, 4 and 6 and beyond (`partial/raw_output/turning_t3.py.log`).

The gap at which the lean works shrinks as the box grows (0.1 for two plates, 0.033 for six), so no gap is right for every size of the box as drawn in `PlatesOnRods.lean`.

Next step: compare with the repaired box whose housing guides the parts (`proofs/PlateTilt.lean`, `proofs/PlateTurns.lean`, `proofs/PrintedBox.lean`). A statement for the original box needs a gap that shrinks with its size. The leaning key of `UniversalBox.lean` has only the floating-point run in `partial/turning/`.

Caution on the second box. The line "at gap 0.18 and less" above says too much for what was kept. Saved output shows a path at gap 0.15 that just misses the clearance margin of the test, and a collision at 0.135 (`partial/raw/`). The run at 0.18 left a path file and no printed result. So the break of `UniversalBox.lean` is unconfirmed. The break of `PlatesOnRods.lean` does not depend on it.
