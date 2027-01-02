# Latchkey

**Get the key out.** A chunky key is stuck in a slot that winds through a plate. It has one arm in
front of the plate and one behind it, both pointing the same way. Low walls stand on both faces.
It comes out only through the wide keyhole.

**Status: checked by computer. Nothing has been printed or played.**

## How to play

1. Slide the key along the slot, turn it a quarter, push it in or pull it out.
2. Pushed in, the front arm must fit between the front walls and the back arm floats clear.
3. Pulled out, the back arm must fit between the back walls and the front arm floats clear.
4. Win: with both arms along the keyhole, the key lifts out into your hand.

So a wall on one face is passed by working on the other. Every move can be undone, and nothing can
get lost or stuck. To set it again, push the key back in and wander.

## The exact rule

The plate is N x N squares of 10 mm, N odd. The slot joins all stops but one into a tree. The keyhole points at that one. A position is the
square of the shaft, one of four ways to point, and in or out. The arms cover the next square in the
way they point. A slide of one square needs the arm's new square free. A quarter turn needs the
corner square and the new square free. A push or pull needs the arm's square free on the other
face. Free means no wall on the face being worked on. The keyhole covers its own stop K0 and the
next square K1. The key leaves from K0 pointing at K1, or from K1 pointing at K0. One move is one
slide of any length, one quarter turn, one push or pull, or the final lift.

## Where it comes from

- **Gap rule for rigid parts** (`research/background/motion.md`, `research/puzzles/cage_tolerance.md`): two walls on the same
  square make the plate 14 mm thick, and the gap between the arms is 11 mm. That square is shut, however
  the key is held. A wall on one side only leaves 10 mm, which fits. That one sum is the whole puzzle.
- **Trees and cuts** (`research/puzzles/wire_projection.md`): a slot may branch but never close a loop, or a piece
  of the plate would fall out. So the slot is always a tree, and the plate stays in one piece. The keyhole
  nearly closes a loop, so the stop behind it is left solid. Otherwise the piece inside would hang on
  a strip 2 mm wide, which could snap, and the key could hook round it and swing out.

## Print and build

Seven parts, PLA, no supports, one colour is enough. At 3 x 3 stops the plate is 73 x 73 mm and all
parts fit in 150 x 129 mm. At 4 x 4 stops the plate is 93 x 93 mm.

1. Two plates, flat side down, walls up. One key, lying down. Four hexagonal pegs, standing.
2. Press the pegs into the corner posts of the back plate.
3. Press the front plate on from above, flat sides together. The pegs are hidden and hold by friction.
4. Drop the key in through the keyhole. The back arm passes, the ring does not. Turn or slide it and it
   is captive. This is also how any start is reached: no need to open the plate.

The shaft between the arms prints as an 11 mm bridge. A new puzzle needs two new plates. The key
and the pegs fit every puzzle of the same gap.

## Levels

| Level | Stops | Fewest moves | Positions | Aimless player, middle of 101 |
|---|---|---|---|---|
| 0 | 3 x 3 | 8 | about 115 | about 75 moves |
| 1 | 3 x 3 | 15 | about 110 | 100 to 160 moves |
| 2 | 3 x 3 | 22 | about 105 | 440 to 1,000 moves |
| 3 | 4 x 4 | 32 | about 190 | not measured |

The last column was measured on two puzzles a level, before the solid stop was added, so take it as a
rough guide. A player who mostly heads for the keyhole did no better at level 2. Walls that stop nothing a
player can reach are taken away by the generator.

## Checked by computer

- `check.js`: prints without supports, goes together, legal moves free and every blocked move stopped,
  also with a gap of 0.2 and of 0.55 mm. The weakest stop is the lift along the slot, 1.2 mm a side.
- `test.js`: a second solver agrees on 13 puzzles. Every turn and lift on the route of one puzzle is swept exactly.
  Half-way positions: the real outlines, moved 1 mm and 5 degrees at a time, need exactly as many single
  steps as the rule on four puzzles. Arms 2.2 mm too thin are caught.
- Leaning: a key free to shift, lift, roll, pitch and yaw at once tries to slide from a front wall
  straight to a back wall. It gets 3 of 10 mm at the normal gap and is still stopped at 0.75 mm a side.
  It gets across at 0.95 mm, so print the key no thinner than drawn.
  The same test for a quarter turn is stopped at 39 of 90 degrees.

## Not checked

- Nothing has been printed. The feel, the bridge under the shaft and the grip of the pegs are unknown.
- Leaning was tested on single crossings in steps of 0.5 mm and 2.5 degrees, not on a whole plate.
- The key has no click between in and out. Gravity or the hand decides which.

## Relatives

Oskar van Deventer's Hysteresis Key, Keymaze and Free the Key, and Hanayama's Cast Laby and Cast Keyhole.
Cast Laby also has a maze on both sides. Here either side will do, and the player picks which one to use.
