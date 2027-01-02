# One-way moves: what holds, what does not, and better wording

Checkers: `lab/test_falling_latch_box.py` (about 8 seconds), `lab/test_one_way_moves.py` (about 30 seconds of computing). Lean: `proofs/LatchNeeds.lean`, stands alone, no `sorry`. The theorems of `OneLatch.lean` and `FallingLatch.lean` are not in doubt. Everything below is about sentences that say more than these theorems, or about steps that are still open.

Words used here. The bolt is the arm of the latch plate, the pawl is the part that falls, the lifter is the part that raises the pawl.

## 1. "The falling latch can be joined to the plates of the solid box"

Claim: `research/open_questions.md`, row "Moves that cannot be undone", and `index/theorems.md` `falling_latch`, limits.

**Verdict: SURVIVED for a direct join. BROKEN if a rod of the box stands between the latch plate and the pawl.**

**The join that works.** The latch plate has an arm that reaches out of its chamber and lies under the pawl. The button plate has an arm that stops the lifter while the button is out. The lifter stands under a foot of the pawl. Pawl and lifter are higher than every chamber, so they fit nowhere else. This adds two parts, so the box of `one_latch` gets 3N^2 + 4N - 6 parts.

Searched with whole cubes: the shapes of `PlatesOnRods.lean` for three plates (latch, button, one more) with the rule lists "button out or X in", "latch out or button out or X in", and the pair "button out or X in", "latch in or X out". Every whole shift of every part was allowed. A push takes along any group of parts that is not the pawl alone, and then the pawl falls. There are 26, 28 and 60 arrangements that fit, and 18, 22 and 33 at rest. In all three boxes:

- the plates keep their two places and show exactly the legal positions,
- single plates move exactly as the rule `Latch` of `OneLatch.lean` allows, and no push takes the latch out while the button is out,
- arrangements at rest that show the same position are joined by hidden turns.

Searched with rules: the whole machine of `OneLatch.lean` for all 64 puzzles on three named positions, 56 of them with a one-way move, together with lifter and pawl. For every pair of arrangements at rest and 0 to 5 moves the plays are exactly the solutions. So a fall in the middle of the copying does no harm. The pawl touches the latch plate and the lifter and nothing else.

**The join that fails.** Let the pawl be one more plate, and let rods carry its rules "pawl up or latch in" and "pawl up or button out". A rod stays where the hand leaves it. If it is left in the place for "pawl up", it holds the pawl up for ever. With three plates and two rods the play is: latch in, latch out, and the button is never touched. The places of latch, button, pawl and the two rods are (0,0,0) (0,0,0) (0,1,0) (0,0,0) (1,0,0) at the start, then the latch plate goes to (0,1,0), then back. One such rod is enough. In the machine for three positions, with a lifter that touches the pawl and one rod for "pawl up or latch in", all 64 puzzles become the puzzle with every move made reversible.

Confirmed twice, once with whole cubes and once with rules. Nothing in Lean depends on it. It is a warning for the open step.

**Three conditions that the statement needs.**

1. *The lifter has to carry the pawl.* `PlatesOnRods.lean` lets one part slide at a time. With that rule a fallen pawl stays down for ever, so the latch never comes out again. The pushes of groups in `FallingLatch.lean` are needed.
2. *Only the pawl may fall.* A rod has two heights. If the rods have weight too and nothing holds them, then the box breaks even for reversible puzzles. Smallest case: three plates, the one rule "a or b or c", one rod. Upright only 6 of the 7 legal positions can be reached from some arrangements, and upside down only 4 of 7. Confirmed with rules and with whole cubes. Plates would fall as well if the box stood on its end. So the hand has to hold the other parts, or they need friction, or the pawl needs a spring in place of weight.
3. *The box must stay upright.* With the weight in any of the five other directions there is a push that takes the latch out while the button is out. Upside down the pawl is always up, and the box is the puzzle with every move made reversible (`free_box`), as long as only the pawl falls. This is also an answer to the question about the reset: turn the box over, go back by the way you came, and turn it upright again.

**New text** for the last cell of the row in `research/open_questions.md`:

Old: "(M limit) Join the falling latch to the plates of that box with one hidden lifter that only the button plate releases, and prove the whole box with one falling part. Then say how the puzzle is reset."

New: "(M limit) Prove the box with one falling part. The latch plate carries the bolt, the pawl rests directly on the bolt and on one lifter, and the button plate stops the lifter while it is out. No rod may stand between them, because a rod that is left in place holds the pawl up and cancels the latch. This adds two parts, 3N^2 + 4N - 6 in all. Searches with whole cubes and three plates, and with rules for all 64 puzzles on three positions, agree (`lab/test_falling_latch_box.py`). Only the pawl may fall. Upside down the same box is reversible, which also gives a reset."

**Add** to the limits of `falling_latch` in `index/theorems.md`: "The pawl has to touch the bolt itself. If a loose rod passes the message on, the player can leave the rod in place and cancel the latch. Weight also acts on the rods of the box, and rods that fall lose legal positions. So the other parts have to be held, or the pawl needs a spring."

**Statement for a proof.** Take `latchBox n` with the two arms, the lifter and the pawl. Call an arrangement at rest if it fits and the pawl cannot go down. A turn is a push of a group that contains a part other than the pawl, followed by the fall. Then for every puzzle with at most n + 3 positions there is a setting of the switches such that for all arrangements a, b at rest and all k: turns lead from a to b with exactly k changes of the shown position if and only if the puzzle has a solution with k moves. Two lemmas are enough. First, a turn from a to b that takes the latch plate out has the button plate in. Second, every step that `Latch` allows can be made from every arrangement at rest, after hidden turns. Then the step from law to puzzle is `latch_box`.

## 2. "The theorem says how much is needed: one"

Claim: `research/universal/subtheorems.md`, item 1, "Why it is needed" and "Beyond puzzles".

**Verdict: WRONGLY STATED.** One is right for a latch that has a release button, when the rods decide at what time the button may go in. Both conditions are needed.

- *No release.* A latch that goes in once and never comes out is good for one one-way move. `LatchNeeds.one_time`: if every step can be taken back unless it uses up one of d such latches, then no way through the puzzle has more than d one-way moves. `LatchNeeds.no_ring`: if a one-way move lies on a way back to its start, then no finite number is enough. The smallest example is the ring of three positions that turns one way. Two one-way moves in a row, p to q to r, need two such latches.
- *The other direction, searched only.* If no one-way move lies on a way back to its start, then d latches are enough, where d is the greatest number of one-way moves on a way. This was checked for all 1688 such puzzles on four named positions with 0 to 5 moves, for a machine in which the number of latches that are in is tied to the position. The other 2408 of the 4096 puzzles need a release. Plates and rods for this machine are not written out.
- *A button that may be pressed at any time.* `LatchNeeds.free_button`: if no rule names the button, then every play can be run backward with the same number of changes. So a latch of this kind is worth nothing, and by the same argument several of them are worth nothing. In `OneLatch.lean` the rule `home` ties the button to the two rows. Without this rule all 64 puzzles on three positions become reversible.

**New text** in `research/universal/subtheorems.md`:

Old: "Every motion of loose solids can be run backward, so one-way moves need something that is not a plain solid. The theorem says how much is needed."

New: "If the hand can move every loose part in both directions, then every motion can be run backward. So one-way moves need something else. One latch with a release button is enough, if the rods decide when the button may go in. A button that can be pressed at any time makes the latch useless (`LatchNeeds.lean` `free_button`). Latches without a release are used up, one for every one-way move on a way through the puzzle, and a one-way ring needs more than any finite number (`one_time`, `no_ring`)."

Old: "It says how many irreversible elements a finite machine needs, and the answer is one."

New: "It says how many irreversible elements a finite machine needs. None if its moves can be reversed, and otherwise one, if this element can be released and the machine controls the release."

Two other lines of the item are out of date. "Lean has the half that says a latch is necessary (`undoable_of_box`). The other half is not finished." should read "Done. `OneLatch.lean` `one_latch`, `every_puzzle` and `one_way_needed` have both halves for a latch that is a house rule. A solid latch is still to be joined to the box." The row "Reversible and one-way together | 0" should then be 1, and the sum and the percentage below the table change with it. `index/theorems.md` has no entry for `OneLatch.lean`.

## 3. "Without the latch no box can play a one-way move" and "every motion of loose solids can be run backward"

Claim: `research/universal/subtheorems.md`, item 1, and "Solids alone are reversible. No box of loose solids plays a one-way move" in the limits. Also the first sentence of the row in `research/open_questions.md`.

**Verdict: WRONGLY STATED.** The Lean theorems `undoable_of_box` and `one_way_needed` are right, and they say less. The hand may slide every loose part in both directions, no part moves by itself, and the plays are compared for all arrangements and for the exact number of moves. Each of these conditions is needed.

| Escape | Smallest example | Range searched |
|---|---|---|
| None: the hand may take every cube | There is none | All 414 boxes of unit cubes in flat hollows with at most 5 places |
| The hand holds one cube and can only push the others | A row of three places with two cubes. Push the held cube, and the second cube goes to the end. Pull the held cube back, and the second cube stays. No weight and no latch | 3 places are the least |
| Parts fall, and the hand lets go after each push | A ledge, the place beside it and the place below that one, with one cube | 3 places are the least |
| Play ends at the goal | Two positions and a one-way move from start to goal. A reversible box has the same plays | All 132 puzzles with start, goal and 2 or 3 positions |
| Only solvability and the shortest solution count | The reversible puzzle whose positions are the ways from the start. It has no dead ends | 12,420 puzzles with 2 to 4 positions |

The second row is the one that is easy to miss. Push without pull is a one-way rule of the hand and not of the solids. Seen from the hand nothing is one-way, because the held cube can always go back. Only the cube that is not held shows it.

The fourth row has an exact form. Fix a start and a goal, and let play end at the goal. If some one-way move leads from a position that can be reached to a position that is not the goal, then no reversible box has the same plays. The box could step back at once, and the puzzle cannot. If there is no such move, then the puzzle has the same plays as a reversible puzzle. The search agrees.

Three ideas do not give an escape. A part that leaves the box can be put back by the same way. A motion that needs two hands can be run backward with two hands, and `push_back` covers groups of parts that move together. Hidden arrangements that are not connected do not help either, because `one_way_needed` compares every pair of arrangements that is looked at.

**New text** in `research/universal/subtheorems.md`:

Old: "Without the latch no box can play a one-way move."

New: "Without the latch, and if the hand can slide every part in both directions and no part moves by itself, no box can play a one-way move."

Old: "**Solids alone are reversible.** No box of loose solids plays a one-way move (`undoable_of_box`)."

New: "**Solids alone are reversible.** No box of loose solids plays a one-way move if the hand can slide every part in both directions (`undoable_of_box`). Parts that fall, and parts that the hand can push but not pull, are outside this theorem and do make one-way moves."

**New text** for the first sentence of the row in `research/open_questions.md`:

Old: "Solid parts that only block each other never make a one-way move."

New: "Solid parts that only block each other, and that the hand can slide both ways, never make a one-way move."

**Statement for a proof.** Let the hand move the parts in a set H, and let a push move the smallest group that contains the pushed part and is free to go. If H holds all parts, then every arrangement can be taken back. If H leaves out a part, then there is a box with two cubes and three places in which the left out part makes a one-way move.
