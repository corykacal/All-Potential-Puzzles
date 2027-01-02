# Parts that turn: the box of plates and rods and the box for every puzzle

Early record, written before the proof of the repaired statement is finished.

Claim: item 2 of `research/universal/subtheorems.md`.

- With any gap width that does not depend on the size of the box the claim is BROKEN, for `PlatesOnRods.lean` and for `UniversalBox.lean`.
- The gap width of `GridMotion.lean` (one gap for each moving part and one more add up to less than a cube) is also too large.
  Two plates a, b and two rods with the rules (a or b), (not b or not a) join a=0, b=1 to a=1, b=0 at gap 0.0844, where sliding is
  safe below 0.2. The long plate leans in its chamber. It is right for the left rod and wrong for the right rod at once.
- `UniversalBox.lean` with n = 2 and allowed positions 00 and 11 joins the two at gap 0.18 and less. The key leans out of the plates.
- At gap zero, and for a gap that shrinks with the size, the claim appears true.
