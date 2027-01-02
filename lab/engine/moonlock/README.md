# Moonlock

A round box with a gem in it. You can see the gem through the lid, and the lid is loose, but six bitten moons lean over its edge.

| Start | Solved |
|---|---|
| ![Start](start.png) | ![Solved](win.png) |

Eleven parts, 112 mm across, 42 mm tall with the handle. The gem is 25 mm wide and sits in a nest. A coin up to 30 mm wide fits on the nest in its place.

## How to play

1. Put a fingertip in a crater and turn. Every moon clicks six times a round.
2. A moon turns only while **both** neighbours show it a bite. Otherwise rim meets rim.
3. Turn moons until all six show a bite to the lid. Lift it off and tip the gem into your hand.
4. To set it again, put the gem in its nest, drop the lid in and turn moons at random, or follow the solution backwards.

## The theorem

Moonlock comes from the [Crossbar theorem](../../../research/universal/crossbar.md): any table of forbidden pairs can be built in plastic. Here a pair is forbidden when neither of two neighbours shows the other a bite, and the overlapping rims are the table. As in the [Cam Bank](../../../research/puzzles/cam_bank.md), one condition of each pair stays true at every moment, even during a turn. [Half positions open no new route](../../../research/universal/crossbar_retract.md), so the clicks are the whole puzzle.

## Levels

A seed picks the bites. The start is always one of the hardest positions of its set.

| Level | Shortest solution | A simulated player who grabs visible progress |
|---|---|---|
| 0 | 7 or 8 turns | about 40 turns |
| 1 | 10 to 12 | about 170 |
| 2 | 13 to 15 | about 330 |
| 3 | 16 to 19 | about 540 |

One turn is any number of clicks of one moon. At levels 0 to 2 about three of the six moons are free at each step of the shortest way, at level 3 two to two and a half. The last column is the middle of five seeds.

With one to five bites on each moon there are 253,034 different sets, if turning or mirroring the ring does not count. All were solved. 111,740 of them can open, and the deepest needs **19 turns**. The settings go that far.

### Why not more than 19

Rings of 4, 5 and 6 moons, all solved, need at most 11, 15 and 19 turns. That is 4n - 5 for n moons. A climbing search found 23 for seven moons and 27 for eight, so 25 turns take eight moons and a box 135 mm wide. Twelve click places instead of six did not get past 19, and neither did 408,529 sets with bites of any pattern.

The reason in short: a moon that can never show both neighbours a bite at once can only pass a gap along. A row of n - 2 such moons holds exactly one gap, and each turn moves it one place. The deepest sets send it along the row four times, while the two other moons turn three times: 4(n - 2) + 3. The searches show that four trips are always enough. That part is not proved here.

## Printing

PLA, 0.2 mm layers, no supports. One colour is enough.

- **Plate 1**, 198 x 216 mm: box, top plate, latch ring.
- **Plate 2**, about 121 x 128 mm: six moons, lid and gem. A new seed needs only six new moons.

Together the parts need up to 218 x 246 mm, which is more than a 220 mm bed. Moons, top plate and gem print face down. Everything else prints as it stands. A bright or clear filament suits the gem.

## Building

![From below, and the box](inside.png)

1. Lay the six moons face down in a ring, each with a bite to the middle. The dots underneath count one to six. Seen from above, moon one goes right of the star and the rest follow clockwise.
2. Lower the top plate over the six shafts, face down.
3. Drop the latch ring over the shafts. Turn it 13 degrees until its arms meet the round posts. Its forks now hold every shaft.
4. Press the box on. Six pegs go into six sockets, and six posts in the box stop the ring from turning back. Each peg has 0.18 mm of room on every side and three thin ribs that crush as it goes in.
5. Turn the toy over, put the gem in its nest and drop the lid in.

Each fork does two jobs. It catches the foot of a shaft, and its two fingers click on the flats of the six-sided neck.

## Checked by computer

The kit's `check.js` says yes on every line for seed 42, level 1. Every part prints without supports, the longest ceiling is 19.4 mm, and the box goes together in ten steps. 126 legal moves run free and all 274 blocked moves are stopped, the weakest by 1.6 mm. They include wrong turns, lifting a moon out, turning two moons at once, starting from a half-turned moon, pulling, shifting or tipping the lid, and taking the gem while the lid is in. All of this also holds with gaps of 0.2 and 0.55 mm.

Five seeds at every level, twenty in all, were also built, checked for printing, swept with up to 40 moves each and replayed to the win. None had a fault.

`test.js` adds these:

- A second solver, written from the rules above, agrees on the number of turns.
- Two moons turned at once, at any speed, open nothing new. In every free pair of angles one of the two neighbours is within 24 degrees of its bite, so rounding to the nearest click is always a legal position.
- No set of four moons needs more than 11 turns.
- The lid cannot be tipped or shifted out while even one moon leans on it. Every pose it can reach was searched, with the normal gap of 0.35 mm and a loose one of 0.55 mm, and with the windows and the handle taken as empty space. It lifts and wobbles by about 4 mm and the moon still holds it by 4 mm.

## Not checked

Nothing has been printed.

A test print of one moon, the top plate and the latch ring will show whether the click feels right. An estimate gives about 1 newton at the fingertip. "Click strength" in the settings changes it. Also open: how well the six pegs hold, how the thin horns take a fall, and whether the gem rattles too much. With the lid in, the gem has 1 mm of room above it, and its nest is 4 mm deep.

## Relatives

The locking rule is a relative of the SpinOut, William Keister's [locking disc puzzle](https://patents.google.com/patent/US3637215), where a row of discs frees a slide. See [Jaap's page](https://www.jaapsch.net/puzzles/spinout.htm). Moonlock closes the row into a ring, bites every moon differently and puts a lid in the middle.
