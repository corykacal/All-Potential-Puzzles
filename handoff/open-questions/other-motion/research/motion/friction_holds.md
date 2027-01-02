# A hand that only pushes needs no latch, only one loose part that it can't touch

**Status:** Lean for the five numbered statements. Read a second time, see the end. **Unfinished:** the smallest tile. How the loose plate compares with a weight, a pawl, a magnet and a ratchet is in [one_way_parts.md](one_way_parts.md).

Solid parts that slide can always slide back. Until now a one-way move needed a latch, and the latch needed a spring or a weight. It also works with friction alone. Let the hand push and never pull, and let every part that is not pushed stay where it is. Then a fixed board, one peg for the hand and one loose plate are enough for every finite puzzle, with any one-way moves. The plate has to be out of the hand's reach. If the hand can push every part, every play can be taken back.

## The theorem

Proof file: `proofs/FrictionHolds.lean`. Parts are solids made of unit cubes, of any shape and number, in a hollow of any shape. The hand holds a part and goes one step in one of six directions. What is in the way is pushed ahead, and so is what is in the way of that. If something would go into a wall, the push fails. Nothing is pulled, and what is not pushed stays.

1. **A hand that touches everything loses nothing** (Lean, `touch_all`). One finger that can touch every part can take back every play. This holds although it can't pull.
2. **With both hands one push is enough** (Lean, `hands_fair`). If the hands can hold all the parts that moved, one push takes one push back.
3. **One loose plate is enough** (Lean, `one_loose_plate`, `every_puzzle`). For every number N of positions there is one hollow and one peg. For every puzzle with these positions there is a plate such that the box is this puzzle. Plays with k changes of the shown position are the solutions with k moves. The hand touches only the peg. The groove measures 5N by 4N cells, and the plate has one step of room.
4. **A part out of reach is needed** (Lean, `out_of_reach_needed`). If a box of any solids is a puzzle and one finger can touch every part, then every move of the puzzle can be taken back by some row of moves. In the board of point 3 this happens as soon as the finger can push the plate too (`plate_in_reach`).
5. **Gaps close for good** (Lean, `ends_iff`, `gaps_close`). Blocks stand in a channel and are pushed only from its two ends. Exactly two things can happen. All places are clipped to an interval, or all blocks are pushed together and move as one. No gap ever grows.

So two moving parts are the least for a puzzle with a move of no return. A box with one moving part either has it in reach, and then point 4 applies, or it never moves.

Point 4 does not forbid every one-way move. Two blocks in a row can go ahead with one push and need two pushes to come back. A puzzle that counts this has a one-way shortcut, but nothing in it is ever lost.

## Why it works

**Taking back.** After a push some parts are one step ahead. Push one of them back. It can only meet parts that are ahead as well, because the old arrangement had room for all the others. So fewer parts are ahead than before. Go on until none is.

**The board.** Tiles lie in N rows and N columns. Take care with the words: here the tiles of one **row** lie one behind the other from south to north, and the tiles of one **column** lie side by side from west to east. Here is one tile, with north at the top and the plate in the west:

```
 A r . o o
 o r . C .
 . r o o .
 D r M . .
```

`r` and `o` are groove, and `.` is solid board. A, C, D and M are bumps of the plate. A, C and M hang over groove, and D hangs over solid board.

- Plate in the west: C and A close the way to the next tile of the column. The peg can walk along the line `r` through its row. The row is the position.
- Plate in the east: every bump is one cell further east. A now closes the line `r`, and C is out of the way. The peg can walk through its column. The column is the position.
- M is there only if the puzzle has a move from this row to this column. The peg pushes it east and takes the whole plate along.
- D is there only in the tiles where row and column have the same number. With the plate in the east it lies on `r`, next to the groove cell marked M. From that cell the peg pushes the plate back to the west.

After a move the bump M lies ahead of the peg, so the peg can't bring the plate back in that tile. A puller could. The only way on is the tile with D, and there the row has the same number as the column.

A program (`lab/push_plate.py`) plays the board cube by cube. It agrees with the puzzle for all 1, 4 and 64 puzzles with one, two and three positions (`lab/test_push_plate.py`) and for six random ones with four.

## What was known

- [Culberson, Sokoban is PSPACE-complete](https://era.library.ualberta.ca/files/zw12z681d/TR97-02.pdf) has a passage that a pusher can use in one direction as often as it likes, with one box that stays there. So a walker with one box for each one-way move was known. Here one pushed part serves all moves.
- [Walking through doors is hard, even without staircases](https://arxiv.org/abs/2006.01256) shows that doors which close behind a walker simulate every finite gadget.
- `proofs/OneLatch.lean` has one box for all puzzles with N positions, with many solid parts and one latch.
- A wedge or a screw holds by itself when its slope is smaller than what friction can hold. This is classical.
- When an off-center push locks a slide is classical too. See [crossbar_tolerance.md](../universal/crossbar_tolerance.md).

A short search found no earlier statement that one pushed part in all is enough, and none with exact move counts. Several searches failed for technical reasons, so this says little.

## What is not covered

- Friction enters only as the rule that parts stay. Without it a loose plate could drift back by itself or be shaken back, and then nothing here holds. How strong it has to be, tilting and jamming are not treated.
- Parts are whole cubes and never turn. Gaps are not treated.
- The hollow is closed. How the hand holds the peg is not solved by the proof. A magnet under the board could do it.
- To change the puzzle the lid comes off and another plate goes in.
- The steps of the peg between two moves are not counted.
- The proof starts with the peg at the home of a position and the plate in the west. With the plate in the west the peg could also be put into the northern dead end of a tile. From there it could make a wrong move. It never gets there by play.
- Nothing is built.

## For a designer

**The building block.** A loose plate that the player can see but not grab is a memory with one bit, and it makes moves one-way. It needs no spring, no pawl and no weight. A bump with open groove behind it can be pushed in one direction only. Put a second bump somewhere else to bring the plate back.

**What counts as out of reach.** The plate need not be hidden. It is enough that the hand can't drive it directly. A slide behind a self-locking screw or a shallow wedge is such a part: pushing the slide itself does nothing.

**A combination to try.** A steel ball between two grooved boards, moved by a magnet from below. The upper board is the loose plate. With four positions the groove has 20 by 16 cells. Exchange the upper board and it is another puzzle.

**A warning.** Blocks that are pushed only from the ends of a channel are single-use. Each closed gap is lost. To get a gap back, something has to reach between the blocks.

## Open

- **How small can a tile be?** The tile here has 20 cells. First step: search all tiles with 4 by 4 cells by computer, with the same two rules for M and D.
- **Does the plate survive a real print?** A push at the rim turns the plate a little. First step: take the rule for off-center pushes in `crossbar_tolerance.md` and find the guide length for a board with four positions.

## Second reading

Every definition and every main statement was read against this note. The Lean file and the program with its test were run again. The picture of the tile was compared cell by cell with the groove and the bumps in Lean.

| Claim | Verdict |
|---|---|
| 1, 2, taking back | Right. One push may need several pushes to be taken back |
| 3, one loose plate | Right. It is a machine of its own and not the box with the latch |
| 4, a part out of reach is needed | Right. It gives a way back by some row of moves, not by one move. The note says so |
| 5, gaps close | Right |
| "Two moving parts are the least" | Right, by point 4 |
| The picture | Right, but "row" and "column" read the wrong way round for anyone who looks at it. Repaired |
| Groove of 5N by 4N cells, 20 by 16 for four positions | Right |
| "No latch" | Right as a count of parts. The plate does what a latch does: it remembers, and the hand can't take it back in place |

The model is fair for slow pushes with friction that is larger than any tilt or shake. Two things are assumed: nothing pulls, and the peg doesn't drag the plate by rubbing on it. The second one was not said in this note before. In a print, leave a gap between peg and plate except at the bumps. Checked: the passage in the report of 1997, in a machine summary. Not checked: its proof.
