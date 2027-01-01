# Gear Maze

> The rules and the fit changed on January 1. The text, table and picture below still describe the older version.

![Gear Maze at the start](picture.png)

Three to five meshed gears sit in a tray with two doorways. A gold puck rides in
the notches around their rims. Turn one gear and they all turn. Where two gears
touch, the puck can change gear only if both have a notch there. Otherwise the
rim stops the puck, and the puck stops the whole train.

## How to play

1. Turn the gears until every line joins across its neighbour. Slide the gold puck into the open doorway.
2. Push the puck or turn any gear. Everything moves together.
3. When two notches meet, push the puck across or let it ride on.
4. Bring the puck out of the other doorway to win.

Every move can be undone. The puzzle is finding which meetings to take. The
gears have different tooth counts, so a full turn brings different notches together.

To build it, drop in the wheels with their lines joined, press each disc onto the
only wheel it fits, then drop in each pin and give it a quarter turn with a coin.

## How hard it is

A seed picks the layout, tooth counts, notches and doorways. Each new maze is a new print.
Middle value and range over seeds 1 to 12:

| Level | Gears | Changes of gear | Teeth turned | Separate rides | Wrong turnings on the route | Random player's moves |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 3 | 2 | 32 (15-82) | 10 (7-15) | 4.5 (3-6) | 12 (6-23) |
| 1 | 4 | 4 (3-4) | 52 (27-78) | 23 (11-54) | 8 (4-12) | 34 (20-75) |
| 2 | 5 | 5 (5-7) | 79 (58-158) | 40 (19-77) | 17 (9-28) | 146 (43-528) |
| 3 | 5 | 9 (8-13) | 162 (105-280) | 66 (31-154) | 22 (11-29) | 331 (181-1253) |

A ride is everything the puck can reach without changing gear. Rides offer about
two exits each, and roughly half are dead ends. Level 0 is a warm-up that careless
turning soon solves. Level 3 can need 280 teeth of turning, which may feel long.

## Checked by computer

`node --test classics/gears/test.js` takes about two minutes. On sample kits it checks:

- A second solver, written another way, agrees on solvable and unsolvable mazes.
- The involute teeth mesh through a full pitch without touching, and cannot slip 0.3 mm further.
- The real puck shape follows the solution from doorway to doorway. Closed rims stop it.
- A puck 1.5 mm too small in radius still cannot pass notches one tooth out of step.
- With all play pushed one way, two notches miss by at most 0.86 mm. The puck crosses at 0.86 mm and sticks at 1.0 mm. Only the two meeting gears count, so a longer train adds nothing.
- A wheel one tooth out breaks a line by more than 5 mm. This matters, since 30 to 45 percent of such mistakes make the maze impossible.
- Parts drop in one at a time. Locked pins, discs, wheels and the puck cannot lift out.
- Shuffled, unnamed solids rebuild the same maze.
- Each part is a closed solid within 212 mm. A kit needs more than one plate on a 220 mm bed.

## Only a print can show

- Whether the puck crosses smoothly. The 0.86 mm allowance is close to the limit, so print one pair of gears first.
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
