# Sentences that say more, or something else, than the proof

Found while comparing the notes and the index with the Lean statements and the papers. No Lean proof is affected. Some entries of `index/theorems.md` were rewritten in the meantime, so compare with the present text first. The reasons are in `working/audit/`.

## Wrong as written

| Where | It says | It should say |
| --- | --- | --- |
| theorems.md `directed_price` | Directed prices obey the same four-point limit | The symmetric part does. Counterexample for the directed price: four states on a line, price 1 up and 0 down |
| theorems.md `opaque_limits` | The three limits without a condition | They hold for one display. With more than one display Theorem 4 of `hidden_parts.md` is false |
| theorems.md `hidden_games` | Winning from a pose set reduces to whole fibers | Not from one known reading. There the question is EXPTIME-complete |
| theorems.md `euler_obstruction` | The class must vanish on the pose space | On the pose bundle |
| theorems.md `minimum_travel` | Every meter at its exact minimum | Add the three conditions: linear meters, independent meters, straight-line minimum. Without them it is false |
| theorems.md `clause_splitting` | For every long clause | Only for clauses without opposite literals |
| theorems.md `compact_circuit`, `compact_topology` | O(n + size of C) | Only if each gate has a bounded number of inputs |
| theorems.md `exact_projection` | Connected fibers are enough | For the statement about deforming, each place must also have no loop of its own, and no legal square may join different corridors. `homotopy` has the exact conditions |
| theorems.md `plates_on_rods`, limits | A rod has room to tilt in its windows | At exact size a rod can only roll. With gaps it can tilt |
| theorems.md `one_key` and lean.csv `OneKey` | Five plates on two axes are enough, also for groups | Five plates only if parts move one at a time. Seven for groups |
| lean.csv `GridMotion` and the table in `puzzles.md` | Small gaps change nothing | Parts with small gaps that slide without turning reach the same whole arrangements. Gaps can add loops, and with turning new positions |
| lean.csv `PuzzleLimits` | Hidden pieces that never have to move can be removed | Only if the shown positions are joined |
| lean.csv `SlimBox` | The box needs about N log N switches, pieces and rules | It has that many. A lower bound is proved only for the switches, and only for the whole family |
| lean.csv `TwoCopy`, `CompactMachine` | For any rule | State the conditions: `two_copies` needs three, and `compact_machine` needs `Clean` |
| known.md `unary_planning` | Shortest plans reach at least 3 · 2^(n−2) steps | At most, for good instances with n at least 16. So "the longest known solutions" is wrong too |
| known.md `finite_motion_map` | Covers bodies that touch | Schwartz and Sharir forbid contact. Cells for closed sets come from Theorem 1, after Collins. The shapes must be semialgebraic |
| known.md `encoding_counts` | Theorem 6 is the general count | Theorem 6 is about sparse functions. The general one is Proposition 36 with Lemma 34 |
| known.md `solution_graphs` | `every_puzzle` of TwoCopy.lean | `every_puzzle` of CompactMachine.lean |

## Too short or out of date

- subtheorems.md: CompactMachine stands under "a circuit that checks one move". Its circuit checks a position.
- subtheorems.md: "Most puzzles are not small" has to be "Some puzzles are not small", which is what Lean has.
- subtheorems.md: "The number of switches is exact" holds for one fixed table that reads the box. `free_labels` needs fewer.
- subtheorems.md: the row about loops joins two meanings of "loop" (`exact_iff_undoable` and `LoopsKept`).
- subtheorems.md: blind play is proved for a different machine than the other rows. So the table doesn't describe one common box.
- theorems.md: `all_at_once` is marked reviewed and needs a result marked draft.
- theorems.md had no entries for OneLatch, PuzzleLimits, BlindPlay and SlideBlind. `SamePuzzle` is missing as a condition in `plates_on_rods`.
- known.md `motion_gadgets`: "the closest published result" is Lemma 3.5 of Gopalan and others, which stands in `solution_graphs`.
- known.md `door_gadgets`: the paper calls its base "simplest" and proves no minimality.
- known.md `adaptive_synchronizing`: the proof gives (n − 1)n²/2 steps, half of the number in the entry.
- Kapovich and Millson realize every shape up to finitely many copies. Keep these words when it is cited.
- PlatesOnRods.lean mentions continuous sliding in the header of `steps_route`. The theorem with this statement is `glide_route` in JoinedBoxes.lean.

## The same work twice

`proofs/LongPuzzles.lean` (unfinished) and `LongSolutions.lean` (finished) treat the Chinese rings with the same 8n − 14 plates and rods. `rule_box` and `rings_lengths` in LongSolutions prove the lengths that LongPuzzles lists as missing.
