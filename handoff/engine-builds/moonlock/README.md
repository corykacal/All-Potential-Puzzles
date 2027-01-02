# Moonlock
**Partial.** The lid was just changed to a window with claws. The checks on it are not finished. Next step: full check, pictures and this page.


A round box with a gem in it. The lid is mostly window, so the gem shows. It is loose too, but six bitten moons lean over its edge. Red lines every bite. **What red hugs on every side is free.**

| Start | Solved |
|---|---|
| ![Start](start.png) | ![Solved](win.png) |

Seventeen parts, 112 mm across, 42 mm tall with the handle. The gem is 26 mm wide and sits in a nest.

## How to play

1. Turn a moon at its rim with a fingertip. Every moon clicks six times a round.
2. Red marks a bite. A moon turns only while red hugs it from **both** sides. Otherwise rim meets rim.
3. Turn moons until red hugs the lid from all six sides. Lift it by the middle of its handle and tip the gem into your hand.
4. To set it again, put the gem in its nest, drop the lid in and turn moons at random, or follow the solution backwards.

## The theory in it

Moonlock comes from the [Crossbar theorem](../../../research/universal/crossbar.md): any table of forbidden pairs can be built in plastic. Here a pair is forbidden when neither of two neighbours shows the other a bite, and the overlapping rims are the table. As in the [Cam Bank](../../../research/puzzles/cam_bank.md), one condition of each pair stays true at every moment, even during a turn. [Half positions open no new route](../../../research/universal/crossbar_retract.md), so the clicks are the whole puzzle. Two more results, both in [the theorem index](../../../index/theorems.md) or next to this page:

- `corner_contacts`: where every contact blocks only a corner, every legal step toward the goal is safe. Moons that never show both neighbours a bite are parts of this easy kind. So the depth comes from the moons that do, and you can see which those are.
- [A ring of n moons needs at most 4n - 5 turns](limit.md). That tells how hard the box can get before any search.

## Levels

A seed picks the bites. The start is always one of the hardest positions of its set.

| Level | Shortest solution | A simulated player who grabs visible progress |
|---|---|---|
| 0 | 10 to 12 turns | about 170 turns |
| 1 | 15 or 16 | about 580 |
| 2 | 17 | about 710 |
| 3 | 18 or 19 | about 620 |

One turn is any number of clicks of one moon. At levels 0 to 2 two and a half to three of the six moons are free at each step of the shortest way, at level 3 about two. So level 3 is longer but offers fewer choices. The last column is the middle of five seeds.

With one to five bites on each moon there are 253,034 different sets, if turning or mirroring the ring does not count. All were solved. 111,740 of them can open, and the deepest needs **19 turns**. That is the limit 4 x 6 - 5. More turns take more moons: 25 would need eight, in a box 135 mm wide. Twelve click places instead of six did not get past 19, and neither did 408,529 sets with bites of any pattern.

## Printing

PLA, 0.2 mm layers, no supports. One colour is enough.

- **Plate 1**, 197 x 216 mm: box, top plate, latch ring.
- **Plate 2**, about 157 x 165 mm: six moons, their six red edges, lid and gem. A new seed needs only new moons and edges.

Together the parts are too large for one 220 mm bed. Moons, top plate and gem print face down. Everything else prints as it stands. Red for the edges and the lid makes the rule visible. A clear filament suits the gem.

## The lid

The opening is 28 mm wide. Four claws reach in over the gem like the setting of a ring, and the two wide ones carry the handle. The gem is too big to slip out between them: `test.js` tries its outline against the opening at many tilts and turns. So the lid works as it is, with nothing clear in it.

If you want it closed, add the **clear pane**. It lies in a step 0.8 mm deep around the opening. Print `pane.stl` in clear plastic, or cut `pane.svg` from 0.8 mm clear sheet (19.2 x 29.4 mm). Its two flat sides let it slide in under the handle. A dot of glue at each end holds it. `node pane.js` writes both files again.

## Building

![From below, and the box](inside.png)

1. Press each red edge into the back of its moon. It fits only where the bites match. Lay the moons face down in a ring, each with a bite to the middle. The dots on the edges count one to six. Seen from above, moon one goes right of the star and the rest follow clockwise.
2. Lower the top plate over the six shafts, face down.
3. Drop the latch ring over the shafts. Turn it 13 degrees until its arms meet the round posts. Its forks now hold every shaft.
4. Press the box on. Six pegs go into six sockets, and six posts in the box stop the ring from turning back. Each peg has 0.18 mm of room on every side and three thin ribs that crush as it goes in.
5. Turn the toy over, put the gem in its nest and drop the lid in.

Each fork does two jobs. It catches the foot of a shaft, and low bumps on its two fingers click into hollows of the six-sided neck. The top plate keeps the red edges in, so nothing is glued.

## Friction

Dry printed plastic slides with friction of about 0.5, and 0.6 at worst. Above its critical friction a move jams however hard you push.

| Move | Where it is pushed | Critical friction |
|---|---|---|
| Turn a moon | at the rim, 20 mm from a 6.4 mm shaft | 3.1 |
| A late neighbour is pushed back into place | by the rim of the turning moon | 0.70 |
| Lift the lid | under the middle of the handle | 1.7 |
| Lift the lid | at one leg of the handle | 0.60 |
| Lift the lid | at the very end of the handle | 0.53 |
| The gem in its nest | straight up | none, the walls lean out by 47 degrees |

- **Late neighbours.** A moon may stand 2.35 degrees off its click before a turning neighbour touches it, 1.75 with a gap of 0.2 mm and 3.15 with 0.55. The bites were widened for this. They touch at the tip of a horn, where the push turns the late moon home.
- **The click.** It pulls a moon home from 5.5 degrees at friction 0.5 and from 3.5 at 0.6, so a moon that is let go near its click ends inside that window. Plain flat sides, as in the first design, pull from 3.2 degrees at 0.5 and not at all at 0.6. Turning past a click takes about 3.5 newtons at the rim. That is a beam estimate, not a measurement.
- **The lid** is the weakest move. Its skirt was made 4.5 mm longer, or the end of the handle would lock it at 0.36. Lift it by the middle. Half-way out, a pull at one leg can still tip and hold it.
- After printing, scrape the first-layer lip and turn every moon twenty times. That removes blobs. It does not lower the friction, but candle wax on the six necks does.

## Checked by computer

The kit's `check.js` says yes on every line for seed 42, level 1. Every part prints without supports, the longest ceiling is 10.6 mm, and the box goes together in sixteen steps. 106 legal moves run free and all 294 blocked moves are stopped. The weakest stop is 1.3 mm, where a moon is pulled out of its fork. The blocked moves include wrong turns, lifting a moon out, turning two moons at once, starting from a half-turned moon, pulling, shifting or tipping the lid, and taking the gem while the lid is in. All of this also holds with gaps of 0.2 and 0.55 mm.

MANYLINE

`test.js` adds these:

- A second solver, written from the rules above, agrees on the number of turns.
- Two moons turned at once, at any speed, open nothing new. In every free pair of angles one of the two neighbours is within 24 degrees of its bite, so rounding to the nearest click is always a legal position.
- No set of four moons needs more than 11 turns, and most turns go with exactly two moons that can show both neighbours a bite.
- The pull of the click and the push on a late neighbour, as in the table above.
- The gem cannot pass between the claws. Without the claws the same search finds a way out.
- The lid cannot be tipped or shifted out while even one moon leans on it. Every pose it can reach was searched, with the normal gap of 0.35 mm and a loose one of 0.55 mm, and with the window and the handle taken as empty space. It lifts and wobbles by about 4 mm and the moon still holds it by 4 mm.

## Not checked

Nothing has been printed.

A test print of one moon with its edge, the top plate and the latch ring will show whether the click feels right. "Click strength" in the settings changes it. Also open: how well the six pegs hold, how the horns take a fall, whether a hard pull on a half-turned moon can spread its fork, and the friction of your own filament. The pane has not been tried for fit, and the thinnest claw tips are 0.85 mm thick. With the lid in, the gem has just under 1 mm of room above it.

## Relatives

The locking rule is a relative of the SpinOut, William Keister's [locking disc puzzle](https://patents.google.com/patent/US3637215), where a row of discs frees a slide. See [Jaap's page](https://www.jaapsch.net/puzzles/spinout.htm). Moonlock closes the row into a ring, bites every moon differently and puts a lid in the middle.
