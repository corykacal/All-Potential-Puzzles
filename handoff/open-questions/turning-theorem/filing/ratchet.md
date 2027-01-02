# Filing note: one ratchet for all one-way moves

Files: `proofs/OneRatchet.lean` (stands alone), `proofs/RatchetShafts.lean`, `research/universal/one_ratchet.md`, `lab/one_ratchet.py`, `lab/test_one_ratchet.py`. Link the note from `research/README.md` and from `research/universal/crossed_shafts.md`.
To check RatchetShafts.lean, join `proofs/GridMotion.lean`, `proofs/UniversalPuzzle.lean`, `proofs/CrossedShafts.lean`, `proofs/OneRatchet.lean` and `proofs/RatchetShafts.lean` in this order and run Lean on the result. It takes about one minute. OneRatchet.lean alone takes about 15 seconds.

Both Lean files are complete. Written only: that a wheel with one tooth and a springy pawl obey the law `Pawl`, and the degrees for a clutch with play. Computed only: the clutch machine with fewer blank stops than play fails, for a play of one to three stops.

## For index/theorems.md

### one_ratchet
- status: lean
- where: proofs/RatchetShafts.lean `every_puzzle` `real_puzzle` `motion_iff_play` `observer_exists` `always_seen` `solids_iff_play`; proofs/OneRatchet.lean `one_ratchet` `element_plays` `free_element_plays` `ratchet_shafts`; research/universal/one_ratchet.md; lab/one_ratchet.py
- says: Every finite puzzle, one-way moves included, is a box of straight shafts that only turn in fixed bearings, if one shaft has a ratchet with one tooth. Between any two poses that fit there is a continuous motion of all shafts at once that obeys the pawl and changes the picture exactly k times exactly when the puzzle has a solution with k moves. The ratcheted shaft has three places and holds at one angle only. With n bits for a position and a circuit of g gates that tells which moves exist there are 10n+5g+6 shafts. If the pawl is lifted for good, the same box is the puzzle with every move made reversible.
- limits: In Lean the pawl is a law for the angle of one shaft: once past the step, never below it again. That a wheel with one tooth and a springy pawl obey it and touch nothing else is written. Fans have the four listed properties of `crossed_shafts` and need not be rigid in Lean. Poses with the step exactly at the pawl are left out. A late pawl, friction and play in the bearings together with the pawl are not covered. Hidden turns are not counted. The number k belongs to an observer's record, as in `crossed_shafts`. That the lifted pawl gives the reversible puzzle is in Lean for places and clicks, and for turning it follows with `crossed_shafts`. Nothing was printed.
- for: M T
- needs: crossed_shafts universal_puzzle_lean

### enough_one_way
- status: lean
- where: proofs/OneRatchet.lean `enough_iff` `one_step_plays` `two_stops_fail` `snaps_fail`; research/universal/one_ratchet.md
- says: Give a machine of two-position pieces with rules of at most three choices one further part with stops and any steps between them. This part is enough for every finite puzzle exactly when it has a step from d to e that it can't take back directly, but some walk leads from e back to d. So two stops are never enough, three are, and no number of snaps that work once is enough.
- limits: The further part is seen by the rules through its stops. All other pieces can move both ways. Parts that move by themselves are not covered.
- for: M limit

### round_trip_moves
- status: lean
- where: proofs/OneRatchet.lean `round_trips` `one_way_needed`; research/universal/one_ratchet.md
- says: Take any machine in which only one part has one-way steps, whatever the other parts do. If this part can take back each of its steps that lies on a round trip of the part, then each move of the puzzle that lies on a round trip can be reversed. All parts that work once together count as one such part.
- limits: The machine shows a position in all states that are looked at. `single_use` counts how many parts that work once are needed, and `only_falling` is the case of weights.
- for: M limit

### loose_ratchet
- status: lean
- where: proofs/OneRatchet.lean `loose_ratchet` `loose_fails` `play_spoils`; lab/one_ratchet.py; research/universal/one_ratchet.md
- says: A clutch catches anywhere and can slip back by s stops from the furthest stop that it has reached. If every state shows a position, it gives only reversible puzzles, for every such clutch and all rules. With s blank stops, at which nothing is shown, and three more it plays every finite puzzle. Play behind teeth that are fixed on the shaft does no harm.
- limits: The statement in degrees is written. That fewer than s blank stops fail is computed for this machine and s up to 3. Play of a full turn or more is open.
- for: M T limit

## For index/lean.csv

OneRatchet,one_ratchet enough_iff element_plays free_element_plays one_step_plays snaps_fail two_stops_fail round_trips one_way_needed loose_ratchet loose_fails ratchet_shafts every_puzzle,"One ratchet with three stops that holds at one gap and two-position pieces with rules of at most three choices play every finite puzzle with exact solution lengths; an element is enough exactly when it has a step that can't be taken back directly but lies on a round trip; snaps and two stops never are; a clutch with play needs blank stops; the same for places of shafts with 10n+5g+6 shafts; continuous turning is in RatchetShafts",,M T limit
RatchetShafts,every_puzzle real_puzzle motion_iff_play solids_iff_play observer_exists always_seen plan_possible,"Every finite puzzle with one-way moves or not is a box of straight shafts that only turn, one of them with a pawl; continuous motion of all shafts at once that obeys the pawl has exactly the solutions of the puzzle with the same number of changes of the picture; the pawl is a law for one angle and the solid tooth and pawl are written only",GridMotion UniversalPuzzle CrossedShafts OneRatchet,M T

## For research/families.csv

one_ratchet,One ratchet for all one-way moves,universal/one_ratchet.md,The box,motion,one shaft per piece and one crossing shaft per rule and one ratcheted shaft,turn any shafts at once and the ratchet only forward past its tooth,places shown by the shafts,any legal setting,changes of the picture,lean,every finite puzzle is a box of turning shafts with one ratchet and the same solution lengths,the solid tooth and pawl are written and friction and prints are open,crossed_shafts cam_bank

## For index/known.md

### irreversible_cycles
- cite: Gorban and Yablonsky, Extended detailed balance for systems with irreversible reactions, Chemical Engineering Science 66 (2011) 5388-5399, https://arxiv.org/abs/1101.5280
- says: Take a system of reactions that is a limit of reversible systems with detailed balance. Then the reversible part has detailed balance, and no irreversible reaction lies on an oriented cycle.
- read: abstract
- gives: The price of a one-way step on a round trip: it can't come from a system at rest that is only pushed to a limit. In a ratchet the hand pays when the tooth lifts the pawl.
- limits: Chemistry with rates. Nothing on puzzles, on solution lengths or on one irreversible part among reversible ones.
- use: Cite it when a one-way move on a closed loop is claimed for a part that gets no work.
- for: M limit
- where: research/universal/one_ratchet.md

Add to `motion_gadgets`: reversible gadgets build only reversible ones (Corollary 4.15), and the 2-toggle builds all reversible ones (Theorem 5.10). These two statements were read in summaries. Whether one copy of a one-way gadget is enough next to reversible ones is not asked there. Add research/universal/one_ratchet.md to its `where` line.

Add to `door_gadgets`: many copies of the door are used. `one_ratchet` needs one one-way part, for one box with many parts instead of one walker. Add research/universal/one_ratchet.md to its `where` line.

Searched without an earlier result: one irreversible part next to reversible ones in motion planning with gadgets, reversible computing, mechanical computing with links and locks, and mechanical metamaterials.

## For index/dead_ends.md

### many_snaps
- tried: Replace the ratchet by many parts that snap shut once.
- why: All snaps together never come back to an earlier state. So every move on a round trip could be reversed. The ring of three positions already fails.
- where: proofs/OneRatchet.lean `snaps_fail` `round_trips`
- instead: one_ratchet
- for: M limit

### two_stop_ratchet
- tried: A one-way part with two stops.
- why: A step that can't be taken back directly has no other way back when there are only two stops.
- where: proofs/OneRatchet.lean `two_stops_fail`
- instead: Three stops, as in `one_ratchet`.
- for: M limit

### clutch_without_blanks
- tried: A roller clutch without teeth in place of the ratchet, with a position shown in every state.
- why: The smallest slip takes back the step that was just made. So every move can be reversed.
- where: proofs/OneRatchet.lean `loose_fails` `play_spoils`
- instead: Blank places at least as long as the slip (`loose_ratchet`), or teeth fixed on the shaft.
- for: M T limit

Change in `one_way_moves`: the line `instead` can now say: one ratchet on one shaft (`one_ratchet`), or the latch of `one_latch`.

## For research/open_questions.md

Row to change, "Moves that cannot be undone". Add to what has been established: "For parts that turn one ratcheted shaft is enough, and its pawl is the only part with a spring (`one_ratchet`). Which one-way parts are enough is settled (`enough_one_way`)." The join of the falling latch with the sliding plates stays open.

New rows:

| [A solid tooth and pawl](universal/one_ratchet.md) | One shaft with a pawl makes all one-way moves (`one_ratchet`). Lean takes the pawl as a law for one angle. A spiral wheel with one tooth and a springy pawl at the end of the shaft is written. | (M T) Describe wheel and pawl as solids, with the angle of the pawl as a function of the angle of the wheel, and prove the law `Pawl` in Lean. Then allow a pawl that drops up to 25 degrees late. |
| [A clutch with a long slip](universal/one_ratchet.md) | Blank places at least as long as the slip are enough below one full turn (`loose_ratchet`). | (T limit) Decide whether a clutch that slips a full turn or more can work with shafts that count turns. First test two stops per turn and one counting shaft by program. |
| [A ratchet in loose bearings](universal/one_ratchet.md) | Shaking bearings are fine without the pawl (`shaking_iff_walk`), and the pawl is fine in exact bearings. | (T) Let the angle of the step wander by a few degrees over time and prove `motion_iff_play` between poses at rest. |

## For index/plain_words.md

Add `one_ratchet` to the lines "turn, twist, rotate, dial, wheel, roll, spin" and "lock, locked, key, keys, latch, unlock". Add a line "ratchet, pawl, clutch, snap, one-way, click: one_ratchet enough_one_way loose_ratchet one_latch falling_latch".
