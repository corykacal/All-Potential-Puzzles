# Filing: OnePlate

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 30 seconds to compile. Imports: PairGates, StepGraphs.

File: `proofs/OnePlate.lean`. This is the state without Theorem 1 of the note (2n+1 bars). See "Left".

## Row for index/lean.csv

```csv
OnePlate,longest_bar poses_needed long_bars many_bars plate_plays plate_any posts_to_set Marked.part_twin plain,"With nothing to set, the longest of N bars whose closed parts are all puzzles on n named states needs l places with 2^m <= l^N <= (4n^2)^N 2^m and m = n(n-1)/2, for every N from 3 on; with one post to set for each pair of states two bars with 3n-1 places, a latch and a pin are every puzzle",PairGates StepGraphs,M bound
```

## Changed entry for index/theorems.md

```markdown
### one_plate
- status: lean
- where: research/bars/one_plate.md; proofs/OnePlate.lean `longest_bar` `poses_needed` `many_bars` `plate_plays` `plate_any` `Marked.part_twin`
- says: Two bars, a latch, a pin and 28 settable posts play all puzzles on eight states. If nothing can be set, a board with N bars, N at least 3, that contains all puzzles on n states needs a longest bar of about 2^(n(n-1)/(2N)) places within a factor 4n^2.
- limits: The machine with 2n+1 bars that is right within a factor 12 and the map of ten cities are proved or checked in the note only. Real shapes are not treated.
- for: M bound
- needs: pair_relay
```

## Left

Theorem 1 of the note (2n+1 bars with at most 6*2^floor((n+2)/4)-1 places) has no Lean proof yet.
