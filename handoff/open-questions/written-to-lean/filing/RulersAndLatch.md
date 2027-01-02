# Filing RulersAndLatch.lean

## 1. Check
Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 50 seconds to compile. Imports: PairGates, StepGraphs, RelayCut (which imports BranchedTracks, StandIn and StraightBars). File `proofs/RelayCut.lean` first.

It does not repeat `proofs/BarsTimesPlaces.lean` (handoff/overlooked/bars), which has the lower bound for one reading without labels and a machine with 3n, 3n and 3 places.

## 2. Row for index/lean.csv
```
RulersAndLatch,three_bars many_bars bars_times_places_upper three_places label_law label_law_bits,"Two rulers with 3n-1 places and a latch with three are every puzzle with n named states, with simply connected stations and corridors; for every N from 3 to 6n-1 there are N bars with one reading for all puzzles and N times the places of the longest bar at most 24n; with A labels printed anew for each puzzle 2^(n-1) is at most A 2^(N l)",PairGates StepGraphs StandIn StraightBars BranchedTracks RelayCut,M bound
```

## 3. Entries for index/theorems.md

New, after `bars_times_places`:

### short_bars_every_puzzle
- status: lean
- where: research/bars/relay_bars.md; proofs/RulersAndLatch.lean `three_bars` `many_bars` `bars_times_places_upper` `three_places` `label_law`
- says: Two rulers with 3n-1 places and a latch with three are any given puzzle on n named states. For every number N of bars from 3 to 6n-1 there are N bars with fixed tracks and one reading that become every puzzle by a change of the contacts between pairs, with N times the places of the longest bar at most 24n, and at most 12n+8 if N is at most 2n+2. For N = 6n-1 no bar has more than three places. If each place carries one of A labels printed anew for each puzzle and a fixed rule reads the state from them, then 2^(n-1) is at most A times 2^(Nl) for N bars with at most l places.
- limits: Puzzles without loops and parallel moves. Stations and corridors are connected and every loop of moves in them contracts over legal squares. The topological space of all filled cubes is not treated. The machine with 4n+7 places is on paper. Ideal contacts at whole-number places, no solid parts.
- for: M bound
- needs: bars_take_turns

Changed (whole entry; it assumes that the entry `places_per_state` of BarsTimesPlaces.lean is filed, otherwise leave out its name):

### bars_times_places
- status: written
- where: research/bars/relay_bars.md; proofs/RulersAndLatch.lean `bars_times_places_upper` `label_law`
- says: To play every graph on n named states the number of bars times the places of the longest bar is at least n (`places_per_state`), and 24n suffices for every number of bars from 3 to 6n-1 (`short_bars_every_puzzle`). Two bars give only planar puzzles and bars with two places give only contractible pieces. So do bars of any length when every contact blocks only a corner (`corner_contacts`).
- limits: Lean covers both bounds on bars times places. That two bars give only planar puzzles and that two places give only contractible pieces are not covered by these files.
- for: M bound

In research/families.csv, rows `relay_rulers` and `relay_law`: replace the evidence `proof` by `lean`. For `relay_law` this also needs BarsTimesPlaces.lean.

## 4. Sentences to change

The note has no line that says it lacks a Lean proof. In research/bars/relay_bars.md:
- After the proof of Theorem 1 add: "[Lean](../../proofs/RulersAndLatch.lean) checks this theorem (`three_bars`): stations and corridors are connected, loops of moves in them contract, and no legal square leaves them."
- After the proof of Theorem 3 add: "Lean checks the first form in [BarsTimesPlaces.lean](../../proofs/BarsTimesPlaces.lean) and the form with labels in [RulersAndLatch.lean](../../proofs/RulersAndLatch.lean) (`label_law`), there as $2^{n-1}\le A\,2^{N\ell}$."
- After the proof of the corollary add: "Lean checks it for every $N$ (`bars_times_places_upper`), also that $6n-1$ bars with three places each are enough (`three_places`)."
- Replace "Suppose that $N$ bars with at most $\ell$ places each" by "Suppose that $N\ge1$ bars with at most $\ell$ places each".

## 5. Errors or gaps
Only one edge case. Without bars there is one pose, which is the puzzle with one state. So for N = 0 and n = 1 the inequality N l >= n fails, and Theorem 3 needs at least one bar. The bound with labels holds without this condition. Everything else in Theorems 1 and 3 and in the corollary is right as written.
