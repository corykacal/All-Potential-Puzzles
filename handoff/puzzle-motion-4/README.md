# Motion, loops and hidden pieces

Files at their places in the library. `filing/` holds index entries that are not merged yet, `index_changes.patch` the ones already written.

| Lean file | What it proves |
|---|---|
| `OneHandle` | Every puzzle whose pieces do not look at each other is one handle and one dial per piece. No two dials have a rule. |
| `ThreeRooms` | Every finite list of generators and relations is the group of closed plays of one plate and one slider, in whole steps. |
| `ThreeCopies` | A machine the size of a circuit keeps every loop of the legal settings. |
| `LongestPlays`, `ShortPlays` | With three stops per bar the longest shortest play has exactly 2(2^n - 1) steps. |
| `RidingPieces` | The least number of hidden pieces when they may ride on switches. |
| `IdleLoop`, `IdleLoopBars` | Forbidding exactly one of eight settings of three switches always leaves a hidden loop. |
| `DoubleCrossing`, `DoubleCrossingBars` | A second cause of hidden loops, with an exact example on seven switches. |
| `CornerContacts`, `MedianGraphs` | Bars that only meet at corners always give puzzles without dead ends, and their graphs are the finite median graphs. |
| `HoleFreeBars` | Loose walls can be replaced by hidden sliders. |
| `BarGroups` | The algebra behind machines up to finite covers. |
| `ManyHands` | Fewest steps and fewest rounds are reached together among plays of one kind. |
| `SeparateWorlds` | Two-place bars split into at most 2^(n/2) separate puzzles, rounded down. |
| `SolvingRules` | One steady solving rule exists exactly when every closed play shrinks. |
| `EndlessBars` | One endless bar per counter plus a branched dial follows every counter program. |

Written, without a second reading: the shape of a solution space from a circuit that checks single positions (`research/universal/shape_from_circuit.md`), twisty solids with endless cuts (`research/departure/turning_stops.md`).

Partial: closed surfaces with four and five crosscaps, symmetric machines and one loose part in dimension three are not in this folder yet.
