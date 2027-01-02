# Filing: OnePlate

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 60 seconds to compile. Imports: PairGates, StepGraphs.

File: `proofs/OnePlate.lean`, 0 warnings. It covers Theorem 1, Theorem 2, the Lemma and the plate with posts of `research/bars/one_plate.md`.

## Row for index/lean.csv

```csv
OnePlate,longest_bar poses_needed long_bars many_bars short_bars twelfth plate_plays plate_any posts_to_set Marked.part_twin plain,"With nothing to set, the longest of N bars whose closed parts are all puzzles on n named states needs l places with 2^m <= l^N <= (4n^2)^N 2^m and m = n(n-1)/2, for every N from 3 on; 2n+1 bars with at most 6*2^((n+2)/4)-1 places do it and are right within a factor 12; with one post to set for each pair of states two bars with 3n-1 places, a latch and a pin are every puzzle",PairGates StepGraphs,M bound
```

## Changed entry for index/theorems.md

```markdown
### one_plate
- status: lean
- where: research/bars/one_plate.md; proofs/OnePlate.lean `longest_bar` `poses_needed` `many_bars` `short_bars` `twelfth` `plate_plays` `plate_any` `Marked.part_twin`
- says: Two bars, a latch, a pin and 28 settable posts play all puzzles on eight states. If nothing can be set, a board with N bars, N at least 3, that contains all puzzles on n named states needs a longest bar of about 2^(n(n-1)/(2N)) places within a factor 4n^2. With 2n+1 bars at most 6*2^((n+2)/4)-1 places are enough, exponent rounded down, and this is right within a factor 12.
- limits: Parts are bars at whole places with contacts between pairs. The pin is the pair of places of the two bars. Real shapes and the sizes in millimetres are not in Lean. The map of ten cities is a finite check in lab/test_one_plate.py. Puzzles that differ only by names are counted separately.
- for: M bound
- needs: pair_relay
```

`needs` keeps only what Lean uses. `PairGates.Machine` is the only shared definition.

## Sentences to change in research/bars/one_plate.md

The note has no line that says it lacks a Lean proof.

1. In the opening, replace "and for every $N$ from 3 to $n(n-1)/2+2$ this is right up to a factor $4n^2$." by "and for every $N$ from 3 on this is right up to a factor $4n^2$."
2. Replace "**Lemma.** Mark some contacts" by "**Lemma** (`Marked.part_twin`). Mark some contacts".
3. Replace "**Theorem 1.** For $n\ge3$ there is a machine" by "**Theorem 1** (`short_bars`, `twelfth`). For $n\ge2$ there is a machine".
4. Replace "**Theorem 2.** Let $n\ge2$ and $3\le N\le n(n-1)/2+2$." by "**Theorem 2** (`longest_bar`). Let $n\ge2$ and $N\ge3$."
5. In the proof of Theorem 2, replace the last paragraph, from "Cut $u$ into $N-2$ pieces" to the end of the proof, by "Keep $u$ in one piece and add $N-3$ flags with two places each. At latch 1 every flag must be up. A flag that is up may exclude $u$ from the places l that it is responsible for. So the pose with l, which is the corridor, can be closed by each of the $N$ bars. By $u$ or the latch through l and latch 1, by $v$ through l and the marks k of $v$, and by a flag through l and its upper place. At latch 0 and 2 a flag can always go down, so the stations stay without holes. Give the corridor number $x$ to the bar $x$ modulo $N$. Then every bar has at most $q=\lceil m/N\rceil$ marked contacts. With its closed place, one copy has $4m$ places on $u$, $3n$ on $v$, 4 on the latch and 3 on a flag. All are at most $2n^2$. So $\ell\le2n^2\,2^q-1<4n^2\,2^{m/N}$. ∎" This is the proof in Lean. It is shorter and needs no upper bound on $N$. The old construction was not checked in Lean.
6. Before "## One map for all", add "The count can be made a little sharper (`poses_needed`). Each puzzle needs a pose for each state and each move. So $\ell^N\ge2^m(n+m/2)$."
7. In Three parts and a box of posts, replace "Then the legal poses are the puzzle by Theorem 1 of [that note](relay_bars.md)." by "Then the legal poses are the puzzle by Theorem 1 of [that note](relay_bars.md) (`plate_plays`, and `plate_any` for any posts)."
8. In Reproduce, add "[Lean](../../proofs/OnePlate.lean) proves both theorems, the lemma and the plate at whole places, with `PairGates.lean` and `StepGraphs.lean`. It contains no unproved assumptions."
9. In Scope, replace "The layout is a calculation." by "Lean proves the statements about places and contacts. The sizes in millimetres are a calculation, and the map of ten cities is a check by computer."

## Other places

* `research/families.csv`, row `plate_fixed`: `proof` becomes `lean`, and "for every N from 3 to n(n-1)/2+2" becomes "for every N from 3 on". The rows `plate_kit` (layout in millimetres) and `plate_map` stay.
* Overlap with two files of the same folder, which treat `research/bars/relay_bars.md` in full: `RulersAndLatch.lean` (`three_bars`) has the plate with posts for puzzles without doubled moves, and `RelayCut.lean` has the cut of any bar into pieces. OnePlate.lean proves the special cases that it needs on its own (`plate_plays`, `relay_twin`), so it does not depend on them. New here are `plate_any` and everything about machines with nothing to set. File relay_bars.md from those two files.

## Errors or gaps in the note

None found. Two conditions are not needed: $n\ge3$ in Theorem 1 (n = 2 works) and $N\le n(n-1)/2+2$ in Theorem 2.
