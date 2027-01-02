# Filing RelayCut.lean

## 1. Check
Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 30 seconds to compile. Imports: PairGates, BranchedTracks (which imports StandIn and StraightBars).

## 2. Row for index/lean.csv
```
RelayCut,relay_subdivides box_halved relay_same neighbors_enough three_places graphs_three_places,"Cutting a bar into bars that take turns only adds half steps to the filled cubes and keeps all plays and kinds of plays; three places per bar suffice for every machine of straight bars and for every machine of parts on finite graphs",PairGates StandIn StraightBars BranchedTracks,M
```

## 3. Entries for index/theorems.md

New, before `bars_times_places` (there is no entry for this claim yet):

### bars_take_turns
- status: lean
- where: research/bars/relay_bars.md; proofs/RelayCut.lean `relay_subdivides` `box_halved` `stops_count` `relay_same` `on_duty` `neighbors_enough` `three_places` `graphs_three_places`
- says: Cut the track of a bar into k pieces and replace the bar by k bars that take turns, each with a waiting and a done place. The filled cubes of every dimension are the old ones with each step across a cut divided in two, and all plays and kinds of plays stay. So three places per bar suffice for every machine of straight bars with rules between pairs. A bar with t+1 places becomes t-1 bars, or one bar if t is at most 2. They also suffice for parts on finite graphs with conditions on single parts and on pairs, at two bars for every vertex and every edge, or two for every vertex if the graph has no triangle.
- limits: Filled cubes are given by their corners. The step from them to the topological space and its homotopy type is on paper. Each crossing of a cut costs one more step, which the stand-in counts as silent. Ideal contacts at whole-number places, no solid parts.
- for: M
- needs: straight_bars stand_in_part

In `straight_bars`, append to `limits`: "Three places per bar also suffice, with twice as many bars (`bars_take_turns`)."

`bars_times_places` is not touched by this file.

In research/families.csv, row `relay_bars`: replace the evidence `proof` by `lean`.

In research/open_questions.md: remove the row "Three places per bar". `graphs_three_places` answers it with yes. What can stay open is the number of bars: is the factor two needed?

## 4. Sentences to change

research/bars/relay_bars.md
- The note does not say that Theorem 2 has no Lean proof. After the proof of Theorem 2 add: "[Lean](../../proofs/RelayCut.lean) checks this theorem for every machine, every bar and every cut (`relay_subdivides`, `box_halved`), and also that all plays and kinds of plays stay (`relay_same`)."
- Replace "If each new bar has at least two places of its own, the first rule follows from the second" by "If each new bar except the first and the last has at least two places of its own, the first rule follows from the second".
- Replace "Cut at every place and no bar has more than three." by "Cut at every place and no bar has more than three. It is enough to cut a track with $n\ge4$ places into $n-2$ pieces, two places at each end and one place in every other piece."

research/universal/branched_tracks.md
- Replace "So bars with more than four places are never needed either." by "So bars with more than four places are never needed either. Three places suffice as well, with twice as many bars ([Lean](../../proofs/RelayCut.lean), `graphs_three_places`)."
- Replace "Also open: whether three places per bar always suffice. Two do not." by "Three places per bar always suffice (`graphs_three_places` in RelayCut.lean). Two do not."

## 5. Errors or gaps
None in Theorem 2. Its last claim needs two places only for the pieces between the first and the last. Cutting at every place uses two more bars than needed.

"Exact up to subdivision" and `Same` are different statements, and both are proved. The first is about all filled cubes and counts the half steps. The second is about plays and their kinds and leaves the half steps out.
