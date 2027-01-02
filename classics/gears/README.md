# Gear Maze

![Gear Maze at the start](picture.png)

Three to five meshed gears sit in a tray with two doorways. A yellow puck rides in
the notches around their rims. Turn one gear and they all turn. Where two gears
touch, the puck can change gear only if both have a notch there. Otherwise the
rim stops the puck, and the puck stops the whole train.

## How to play

1. Put the yellow puck in a doorway. Turn the gears until a notch faces it, then push it in.
2. Push the puck or turn any gear. Everything moves together.
3. When two notches meet, push the puck across or let it ride on.
4. Bring the puck out of the other doorway to win.

Both doorways are alike, so there is nothing to set up. To play again, go back the other way.
You may also leave by the doorway you used and try again from another turn of the gears.
The computer counts that freedom when it looks for the shortest route.

Every move can be undone. The puzzle is finding which meetings to take. The
gears have different tooth counts, so a full turn brings different notches together.

To build it, drop in the wheels with their lines joined, press each disc onto the
only wheel it fits, then drop in each pin and give it a quarter turn with a coin.

## How hard it is

A seed picks the layout, tooth counts, notches and doorways. Each new maze is a new print.
Middle value and range over seeds 1 to 12:

| Level | Gears | Changes of gear | Teeth turned | Separate rides | Wrong turnings on the route | Random player's moves |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 3 | 2 | 20 (14-27) | 18 (14-38) | 6 (2-7) | 37 (6-64) |
| 1 | 4 | 3 | 27 (22-35) | 40 (25-52) | 9 (9-11) | 97 (22-173) |
| 2 | 5 | 4 | 38 (27-51) | 79 (63-109) | 14 (12-39) | 346 (68-822) |
| 3 | 5 | 6 | 60 (52-88) | 102 (67-134) | 19 (13-24) | 1467 (447-4580) |

A ride is everything the puck can reach without changing gear. Most rides lead
nowhere new. Every seed from 1 to 12 gave a maze at every level. Level 3 takes up to
about 30 seconds to generate on a busy computer.

## Checked by computer

`node --test classics/gears/test.js` takes about two minutes. On sample kits it checks:

- A second solver, written another way, agrees on solvable and unsolvable mazes.
- The involute teeth mesh through a full pitch without touching, and cannot slip 0.3 mm further.
- The real puck shape follows the solution from doorway to doorway. Closed rims stop it.
- A puck 1.5 mm too small in radius still cannot pass notches one tooth out of step.
- With all play pushed one way, two notches miss by at most 0.85 mm. The puck still crosses at 1.15 mm. That leaves 0.3 mm for printing error. Only the two meeting gears count, so a longer train adds nothing.
- A wheel one tooth out breaks a line by more than 5 mm. This matters, since 30 to 45 percent of such mistakes make the maze impossible.
- Parts drop in one at a time. Locked pins, discs, wheels and the puck cannot lift out.
- Shuffled, unnamed solids rebuild the same maze.
- Every part of seed 42 slices in Bambu Studio for a Bambu A1 at 0.2 mm, without errors or supports.
  The line grooves changed after that, and one changed disc was sliced again.
- Each part is a closed solid within 212 mm. A kit needs more than one plate on a 220 mm bed.

`node classics/gears/check.js 42` steps the real parts through the solution and through random
moves, as the website does. It also passes with the gap set to 0.65 and 1.0 mm.
`node classics/gears/check.js many 1` repeats a shorter check on one new seed at each level. All four pass.

## Only a print can show

- Whether the puck crosses smoothly. Print one pair of gears first.
- Whether five gears turn easily by hand, and whether the pins stay locked.
- Whether the lines are easy to see in one colour.
- Whether people enjoy it. Nobody has played it yet.

The puck can slide out of a doorway when a notch faces it, so keep the tray level there.

## Earlier puzzles

- [Tomy Great Gears](https://toytales.ca/great-gears-from-tomy-1982/) (1982) passes balls between notched gears. It is the closest match found.
- Gear puzzle patents: [US4589663](https://patents.google.com/patent/US4589663), [US5100142](https://patents.google.com/patent/US5100142), [US4869506](https://patents.google.com/patent/US4869506).
- [Gearo](https://i.materialise.com/en/shop/item/gearo) by Oskar van Deventer and [Gear8](https://www.vat19.com/item/play-a-maze-gear8-puzzles) are other gear mazes.

We found no earlier puzzle where one puck locks a train of unequal gears. That is
only what our search turned up. No model files were copied.
