# BellClock

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 3 seconds to compile. No imports.

2. Row for `index/lean.csv`:

```
BellClock,ordinary_iff early_iff ordinary_clock early_clock ordinary_solvable early_solvable more_slides five_ring,"On every finite simple graph with a periodic order of calls r laps can be played with m slides of the mute exactly when a closed walk with m steps and r descents exists, and with at least r descents if early slides are allowed, so the fewest slides are the shortest such walk; five keys in a ring take six slides or five for three laps",,cost
```

3. New entry for `index/theorems.md`, in "Lengths and examples":

```
### bell_clock_lean
- status: lean
- where: proofs/BellClock.lean `ordinary_iff` `early_iff` `ordinary_clock` `early_clock` `five_ring`; research/puzzles/hand_resume.md
- says: A mute sits on one key of a finite simple graph. A score calls every key once per lap, and the muted key has to be cleared by a slide along one link before its call. The fewest slides that play r laps and bring the mute back are the length of the shortest closed walk with exactly r descents in the order of the score. If slides are allowed before any call, exactly r is replaced by at least r. Not only the minimum agrees: m slides are possible exactly when such a walk has m steps. With a link the minimum exists, lies above r and is at most 2r.
- limits: Discrete rules that the player enforces. Programs are not counted in Lean. No slide follows the last tap.
- for: cost
```

In `research/families.csv`, row `bell_clock`, the evidence can change from `proof` to `lean`.

4. Sentences of `research/puzzles/hand_resume.md` to change:

* After "For the early game replace exactly by **at least**." add "Lean checks both rules for every finite simple graph, every score and every number of laps, in [BellClock.lean](../../proofs/BellClock.lean). It also shows that $m$ slides are possible exactly when such a walk has $m$ steps, so more than the minimum agrees."
* After "In early play the four-descent lap suffices, costing five." add "Lean has this example too (`five_ring`)."
* In "Evidence and prior work", replace "These are mathematical and computational checks." by "The clock rule is checked by Lean. The rest are written proofs and computational checks."

5. Errors and gaps in the note:

* None in the statement. One step is short. "Cut it just before the first call of a lap to obtain a legal starting position" needs the walk turned so that it starts with a key whose next call lies in the new lap. The Lean proof starts the walk right after one of its descents, and then the cut falls exactly at the start of a lap.
* The graph need not be undirected for the clock rule. Without loops it holds for directed links too. Undirected links are used only for the bound 2r.
