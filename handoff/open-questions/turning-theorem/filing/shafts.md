# Filing note: shafts that only turn

Files: `proofs/CrossedShafts.lean`, `research/universal/crossed_shafts.md`, `lab/crossed_shafts.py`, `lab/test_crossed_shafts.py`.
To check the Lean file, join `proofs/GridMotion.lean`, `proofs/UniversalPuzzle.lean` and `proofs/CrossedShafts.lean` in this order and run Lean on the result. It takes about 20 seconds.

## For index/theorems.md

### crossed_shafts
- status: lean
- where: proofs/CrossedShafts.lean `motion_iff_walk` `solids_iff_walk` `shafts_play` `shafts_iff_undoable` `real_shafts` `undoable_of_turning` `observer_exists` `shaking_iff_walk` `Shapes.fits_iff` `free_above` `lifts`; research/universal/crossed_shafts.md; lab/crossed_shafts.py
- says: A finite puzzle is a box in which every part is a straight shaft with flat fans that only turns in its own fixed bearing exactly when each of its moves can be reversed. There is one shaft for every switch and one crossing shaft for every rule of one to three wishes, so 14n+10g+7 shafts for pictures of n bits and a circuit of g gates that tells which are joined. Between any two poses that fit there is a continuous motion of all shafts at once with a right record that changes the picture exactly k times exactly when the puzzle has a solution with k moves. One motion can have several right records, and none has fewer changes than a shortest solution. Shafts can stop anywhere, and no pose is a dead end. A switch can also have any number of places around the circle. Only the two fans of one crossing can ever meet, and in every pose that fits the upper shafts can be lifted straight up.
- limits: Lean takes four properties of the outline of a turned fan as given, and a fifth for lifting. It does not ask that a fan is one rigid outline that turns, and the only instance in the file is not rigid. That rigid sectors of a disc have the properties is written (Lemmas 1 and 2 of the note), and so is the bound for play in the bearings and angle errors (Theorem 3, 23.5 degrees at each fan edge with 0.25 mm of play). The player turns the rule shafts too. The picture is a table over the switch settings, and no part draws it. Bearings and walls, friction and bending are not modeled. Hidden turns are not counted. The box has idle loops, as it must by `idle_loop`. Nothing was printed.
- for: M T
- needs: universal_puzzle_lean grid_motion

## For index/lean.csv

CrossedShafts,motion_iff_walk solids_iff_walk shafts_play shafts_iff_undoable real_shafts undoable_of_turning observer_exists shaking_iff_walk free_above lifts,"A finite puzzle is a box of straight shafts with flat fans that only turn in fixed bearings exactly when its moves can be reversed; one shaft for each switch and one for each rule; continuous motion of all shafts at once has exactly the plays of the rules with the same number of changes of the picture, from every pose to every other, also for dials with more than two places; only the two fans of one crossing can meet; fans are outlines with four listed properties and need not be rigid; that rigid disc sectors have them is written only",UniversalPuzzle GridMotion,M T

## For research/families.csv

crossed_shafts,Shafts that only turn,universal/crossed_shafts.md,Every play is a motion,motion,one shaft per switch and one crossing shaft per rule,turn any shafts at once,places shown by the switch shafts,any legal setting,changes of the picture,lean,every finite puzzle with reversible moves is a box of turning shafts with the same solution lengths,sector outlines and bearing play are written and friction and prints are open,cam_bank crossbar_retract

## For index/known.md

### movement_linkages
- cite: Hopcroft, Joseph and Whitesides, Movement problems for 2-dimensional linkages, SIAM Journal on Computing 13 (1984) 610-629, https://epubs.siam.org/doi/abs/10.1137/0213038
- says: It is PSPACE-hard to tell whether a flat linkage of hinged bars can be moved so that a chosen joint reaches a given point. A linkage can also be kept inside a region with straight walls by a polynomial number of further bars.
- read: summary
- gives: The earliest found hardness result for parts that only turn about hinges. The hinges move with the bars. Parts with fixed axles of their own, exact plays and solution lengths are left.
- use: Cite it when hardness is claimed for mechanisms of hinged or turning parts.
- for: M limit
- where: research/universal/crossed_shafts.md

`analog_machines` is in known.md already (Vergis, Steiglitz and Dickinson). Don't add a second entry. Add to its `gives`: the machine is made of turning shafts, gears and smooth cams, and its claim rests on the authors' Downhill Principle. It asks only whether one shaft moves. Add research/universal/crossed_shafts.md to its `where` line, and to that of `logic_engine`.

`links_only_logic` and `conditional_locking` are in known.md already. Add research/universal/crossed_shafts.md to their `where` line.
Addition to `conditional_locking`: the same page describes locking by turning parts that meet sliding bars, the gridirons of about 1874 and the twisted bars of the Great Western Railway.

## For index/dead_ends.md

### straight_rule_slider
- tried: Replace each turning rule shaft by a slider with three places in a row, one for every wish.
- why: To go from the first wish to the third it has to pass the second, which may be unmet. Places that touch each other in all pairs need a circle, or two directions as for the rods of `plates_on_rods`.
- where: research/universal/crossed_shafts.md, Lemma 6
- instead: crossed_shafts
- for: M

## For research/open_questions.md

Row to change, "Solid parts for the small machine": add that parts that only turn are settled too. Every list of rules is a box of shafts in fixed bearings (`crossed_shafts`).

New rows:

| [A printed box of turning shafts](universal/crossed_shafts.md) | Every finite reversible puzzle is a box of shafts that only turn (`crossed_shafts`). With fans of 12 mm and 0.25 mm of play every fan edge may be off by 23.5 degrees. Bending, friction and prints are open. | (T) Print "not all three on" with three switch shafts and one rule shaft from `lab/crossed_shafts.py --puzzle not_all --parts`, and find the length at which a shaft needs a further bearing. |
| [Sectors of a disc in Lean](universal/crossed_shafts.md) | Lean proves the box for all fans whose outlines have four listed properties (`Shapes`). That disc sectors have them is a short written proof. | (M) Give a turn by a unit vector (c, s) in place of an angle, and prove the four properties for sectors by algebra. |

## For research/universal/subtheorems.md, item 2 (parts that turn)

It says that every mechanism of finitely many rigid parts is a finite reversible puzzle. Add the other direction: every finite reversible puzzle is a mechanism whose parts only turn on fixed axles (`crossed_shafts`). So parts that only turn and parts that only slide play the same finite puzzles.

## For index/plain_words.md

Add `crossed_shafts` to the lines "turn, twist, rotate, dial, wheel, roll, spin" and "lock, locked, key, keys, latch, unlock".
