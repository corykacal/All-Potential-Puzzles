# Written proofs turned into Lean

Each theorem here had a written proof in the library and no Lean proof.

| Folder | Holds |
| --- | --- |
| `proofs/` | **Finished.** Lean 4.12.0 accepts each file, without `sorry` and with the three standard axioms only |
| `filing/` | For each finished file the row for `index/lean.csv`, the entry for `index/theorems.md`, the sentences of the note to change, and every error found in the note |
| `unfinished/` | **Partial.** Not results yet. The first lines of each file say how many steps are missing and which. What stands above them compiles |

`filing/NAME.md` belongs to `proofs/NAME.lean`. File both in the same commit, then delete them here. Files in `unfinished/` go to `research/open_questions.md` as unfinished work if nobody completes them.

## Finished

| File | What Lean proves | Imports |
| --- | --- | --- |
| CliqueBox | One list of short rules with N(N-1)/2 switches and 2N-3 other pieces plays every reversible puzzle on N positions with exact counts, and no box has fewer switches | UniversalPuzzle, SwitchCount |
| RelayCut | A long bar can be cut into short ones. Three places per bar are enough for every machine of bars, and for parts on any tracks. This answers the open question "Three places per bar" | BranchedTracks, StandIn, PairGates |
| DialBars | Bars that stand in for a dial number at least half its positions, and a ring of four needs exactly two | BranchedTracks |
| FourContacts | With four contacts per bar 2n-2 bars have a shortest play of exactly 3*2^n-2n-2 moves. Also the product rule for long plays and two families with many dead ends | LongPlays |
| WeaveBoard | States at distance d are exactly 4d changes apart on the woven board, which plays every puzzle. Shortest plays are counted | PairBoard |
| SwitchRing | The halfway rule on a ring of n switches gives a closed surface with Euler number 2^(n-2)(4-n). The test for plays that flip every switch twice | PairGates, StepGraphs |
| DirectedPrice | Prices read from one dial obey the four-point rule of a tree wherever the region has no hole, also with different rates up and down | ScalarMeter |
| HiddenStarts | When a player can win without knowing the hidden start. Corrects one sentence of the index | none |

## Partial on 2 January

| File | Claim |
| --- | --- |
| BoxPieces | Into how many pieces a box cuts the poses (`box_pieces`) |
| GenusBars | Five bars form every closed surface from genus two on (`five_bars_every_genus`) |
| OnePlate | One fixed board that holds all puzzles of a size (`one_plate`) |
| RailsBoard | The board without exchangeable moves (`bars_without_names`) |
| RulersAndLatch | Two rulers with 3n-1 places and a latch, and the bound with labels printed anew (`bars_times_places`) |
