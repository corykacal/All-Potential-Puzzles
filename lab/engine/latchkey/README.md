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
get lost or stuck. To set it again, push the key back in and wander.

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
At 4 x 4 stops the plate is 93 x 93 mm. Print the key and the dock in one colour and the plates in
another. One colour for everything also works, because the dock is the only raised frame and carries the
picture of the key.

1. Two plates, flat side down, walls up. One key, lying down. One dock, face down with its three pegs up.
   Four hexagonal pegs, standing.
2. Press the four pegs into the corner posts of the back plate.
3. Press the front plate on from above, flat sides together. The pegs are hidden and hold by friction.
4. Press the dock into its three holes from the front. Its pegs go through both plates.
5. Drop the key in through the keyhole. The back arm passes, the ring does not. Turn or slide it and it
   is captive. This is also how any start is reached: no need to open the plate.

The shaft between the arms prints as a 12 mm bridge, 6 mm thick. A new puzzle needs two new plates. The
key, the dock and the pegs fit every puzzle of the same gap.

## Levels

| Level | Stops | Fewest moves | Positions | Aimless player, middle of 101 |
|---|---|---|---|---|
| 0 | 3 x 3 | 8 | about 115 | 70 to 100 moves |
| 1 | 3 x 3 | 15 | about 110 | 150 to 290 moves |
| 2 | 3 x 3 | 20 to 22 | about 100 | 400 to 680 moves |
| 3 | 4 x 4 | 32 | about 190 | about 1,300 moves |

The last column comes from two puzzles a level, and one at level 3. A player who mostly heads for the
keyhole needs 90 to 280 moves at level 1, 410 to 820 at level 2, and 920 at level 3. Walls that stop
nothing a player can reach are taken away.

## Checked by computer

- `check.js` (seed 42, level 1): prints without supports, goes together, 191 legal moves free and 209 of 209
  blocked moves stopped. Also yes with a gap of 0.2 and of 0.55 mm. The weakest stop is lifting the key out
  where it points along the slot: 1 mm a side, and 0.8 mm at the loose gap.
- `check.js --many 5`: 20 of 20 puzzles good, five different ones at each level.
- `test.js`: a second solver agrees on 13 puzzles. Every turn on one whole plate is swept exactly. Half-way
  positions: the outlines, moved 1 mm and 5 degrees at a time, need exactly as many single steps as the
  rule on four puzzles. Arms 2.2 mm too thin are caught.
- `lean.js`: a loose key free to shift, lift, roll, pitch and turn all at once wanders over a whole level 2
  plate at the loosest gap, 0.6 mm. On two plates (seeds 42 and 0) it reaches all 100 positions the rule
  allows, none the rule forbids, and none in fewer single steps than the rule needs. Away from the keyhole
  its middle never rises more than 6.2 mm, so it cannot slip out. With walls of 4 mm instead of 5 the same test found a trick that
  saved two steps, which is why the walls are 5 mm. A key with a gap of 1 mm does cheat, 16 steps for 27,
  so do not print it looser than 0.6.
- `pictures.js` draws `start.png` and `win.png` from one camera.

## Not checked

- Nothing has been printed. The feel, the bridge under the shaft and the grip of the pegs are unknown.
- Leaning was tested on a grid of 0.5 mm, 5 degrees of turn and 4 degrees of lean. A trick finer than that
  could be missed. It covers two level 2 plates, not every seed or level.
- The key has no click between in and out. Gravity or the hand decides which.

## Relatives

Oskar van Deventer's Hysteresis Key, Keymaze and Free the Key, and Hanayama's Cast Laby and Cast Keyhole.
Cast Laby also has a maze on both sides. Here either side will do, and the player picks which one to use.
