# Latchkey

**Get the key out.** A chunky yellow key is stuck in a slot that winds through a plate. It has one arm
in front of the plate and one behind it, both pointing the same way. Low walls stand on both faces. The
only way out is the keyhole in the yellow dock, which has the key's own picture cut into it.

**Status: checked by computer. Nothing has been printed or played.**

## How to play

1. Slide the key along the slot, turn it a quarter, push it in or pull it out.
2. Pushed in, the front arm must fit between the front walls and the back arm floats clear.
3. Pulled out, the back arm must fit between the back walls and the front arm floats clear.
4. Win: park the key in the dock, with both arms along the keyhole, and it lifts out into your hand.

So a wall on one face is passed by working on the other. Every move can be undone, and nothing can
get lost or stuck. To set it again, drop the key in and work it back between the two arrowheads.

## The exact rule

The plate is N x N squares of 10 mm, N odd. The slot joins all stops but one into a tree. A position is
the square of the shaft, one of four ways to point, and in or out. The arms cover the next square in the
way they point. A slide of one square needs the arm's new square free. A quarter turn needs the corner
square and the new square free. A push or pull needs the arm's square free on the other face. Free means
no wall on the face being worked on. The keyhole covers a stop K0 and the next square K1, and points at
the one stop without slot. The dock counts as front wall on both sides of K1 and on the three squares
behind it. The key leaves from K0 pointing at K1, or from K1 pointing at K0. One move is one slide of any
length, one quarter turn, one push or pull, or the final lift.

## Where it comes from

- **Gap rule for rigid parts** (`research/background/motion.md`, `research/puzzles/cage_tolerance.md`): two
  walls on the same square make the plate 16 mm thick, and the gap between the arms is 11.8 mm. That square
  is shut, however the key is held. A wall on one side only leaves 11 mm, which fits. That one sum is the
  whole puzzle.
- **Trees and cuts** (`research/puzzles/wire_projection.md`): a slot may branch but never close a loop, or a
  piece of the plate would fall out. So the slot is always a tree, and the plate stays in one piece. The
  keyhole nearly closes a loop, so the stop behind it is left solid. Otherwise the piece inside would hang
  on a strip 2 mm wide, which could snap, and the key could hook round it and swing out.

## Print and build

Eight parts, PLA, no supports. At 3 x 3 stops the plate is 73 x 73 mm and all parts fit in 150 x 132 mm.
At 4 x 4 stops the plate is 93 x 93 mm and all parts fit in 190 x 152 mm. Print the key and the dock in
one colour and the plates in another. One colour for everything also works, because the dock is the only
raised frame and carries the picture of the key.

1. Two plates, flat side down, walls up. One key, lying down. One dock, face down with its three pegs up.
   Four hexagonal pegs, standing.
2. Press the four pegs into the corner posts of the back plate.
3. Press the front plate on from above, flat sides together. The pegs are hidden and hold by friction.
4. Press the dock into its three holes from the front. Its pegs go through both plates.
5. Drop the key in through the keyhole. The back arm passes, the ring does not. Turn or slide it and it
   is captive. No need ever to open the plate.

**Pegs.** Holes are 6 mm across the flats and peg bodies 5.66 mm, so 0.17 mm loose on each side. Three thin
ribs overlap the hole by 0.1 mm and crush to fit. The ribs start 1.2 mm from each end with a 0.5 mm ramp.

**Start mark.** Two small arrowheads are cut 0.6 mm into the front of the plate. At the start the key is
pushed in, its front arm lies between them and points the way they point. Working the key back to them is
the same puzzle in reverse.

The shaft between the arms prints as a 12 mm bridge, 6 mm thick. A new puzzle needs two new plates. The
key, the dock and the pegs fit every puzzle of the same gap.

## Levels

| Level | Stops | Fewest moves | Positions | Puzzles dealt | Aimless player, middle of 41 |
|---|---|---|---|---|---|
| 0 | 3 x 3 | 7 to 9 | 99 to 114 | 22 | 66 to 199 moves |
| 1 | 3 x 3 | 14 to 15 | 99 to 108 | 12 | 106 to 309 moves |
| 2 | 3 x 3 | 19 to 22 | 99 to 100 | 10 | 196 to 313 moves |
| 3 | 4 x 4 | 31 to 32 | 185 to 185 | 6 | 1013 to 1709 moves |

The last column lets 41 players move at random without ever undoing their last move, unless they must. An easier level
also uses nearer starts on the harder plates with 3 stops a side.

## Only plates that passed are dealt

A computer solves the rule, but a loose key can also lean. `lean.js` lets a key with the loosest gap, 0.6 mm,
shift, lift, roll, pitch and turn all at once over a whole plate, from the keyhole to everywhere it can go.
A plate passes when the key reaches every position the rule allows, none that it forbids, and none in fewer
single steps than the rule needs, so the answer covers every start on that plate. That takes up to a minute
and a half for each plate, so a page cannot do it. `passed.js` did it beforehand, and `latchkey.js` holds
the list of plates that passed. The seed picks a plate, its mirror image and one of up to three starts.

So far 14 whole plates were searched to the end: 1 of level 0, 1 of level 1, 7 of level 2, 5 of level 3.
**8 passed, and 6 of them are in the list** (two passed too late for the final checks). On no plate, passed or
failed, did the key reach a position the rule forbids. On the 6 that failed it reached some position in fewer
single steps than the rule needs. From the start to the keyhole it saved one step on two plates and two on one.

What failed taught two things. Walls of 4 mm let the key duck an arm under a wall, so they are 5 mm. And the
keyhole is wide enough to slide and turn at once: with a wall on both corners the key slips between them
and saves a step. The function `wobbles` spots such a plate at once, and none is in the list.

Do not print looser than 0.6. A key with a gap of 1 mm does cheat, 16 steps for 27.

## Checked by computer

- `check.js` (seed 42, level 1): yes on every line. It prints without supports and goes together, 34 legal moves are
  free and 60 of 60 blocked moves are stopped, also with a gap of 0.2 and 0.55 mm. The weakest stop is lifting the key
  out where it points along the slot: 1 mm a side, 0.8 mm at the loose gap. Run with the same shapes, before the last
  three plates joined the list.
- `check.js --many 5`: levels 0, 1 and 2 are 15 of 15 good. Level 3 was not finished.
- `test.js` passes: a second solver agrees on every puzzle that can be dealt, every turn on one whole plate is swept
  exactly, and half-way positions need as many single steps as the rule on four puzzles. Arms 2.2 mm too thin are caught.
- `pictures.js` draws `start.png` and `win.png` from one camera.

## Not checked

- Nothing has been printed. The feel, the bridge under the shaft and the grip of the ribs are unknown.
- Leaning was tested on a grid of 0.5 mm, 5 degrees of turn and 4 degrees of lean. A trick finer than that
  could be missed.
- The key has no click between in and out. Gravity or the hand decides which.

## Relatives

Oskar van Deventer's Hysteresis Key, Keymaze and Free the Key, and Hanayama's Cast Laby and Cast Keyhole.
Cast Laby also has a maze on both sides. Here either side will do, and the player picks which one to use.
