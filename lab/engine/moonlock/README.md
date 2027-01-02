# Moonlock

A round box with a loose lid that will not come out. Six bitten moons lie round it and lean over its edge.

![Start](start.png)

Ten parts, 112 mm across, 41 mm tall with the knob. There is a treasure space under the lid, about 31 mm wide and 16 mm high.

## How to play

1. Put a fingertip in a crater and turn. Every moon clicks six times a round.
2. A moon turns only while **both** neighbours show it a bite. Otherwise rim meets rim.
3. Turn moons until all six show a bite to the lid. Then it lifts out.
4. To set it again, drop the lid in and turn moons at random, or follow the solution backwards.

## The theorem

Moonlock comes from the [Crossbar theorem](../../../research/universal/crossbar.md): any table of forbidden pairs can be built in plastic. Here a pair is forbidden when neither of two neighbours shows the other a bite, and the overlapping rims are the table. As in the [Cam Bank](../../../research/puzzles/cam_bank.md), one condition of each pair stays true at every moment, even during a turn. [Half positions open no new route](../../../research/universal/crossbar_retract.md), so the clicks are the whole puzzle.

## Levels

A seed picks the bites. The start is always one of the hardest positions of its set.

| Level | Shortest solution | A simulated player who grabs visible progress |
|---|---|---|
| 0 | 5 or 6 turns | about 20 turns |
| 1 | 7 or 8 | about 50 |
| 2 | 11 or 12 | about 300 |
| 3 | 15 to 17 | about 350 |

One turn is any number of clicks of one moon. Even at level 3 two or three moons are free most of the time. The last column is the middle of five seeds.

With one to five bites on each moon there are 253,034 different sets, if turning or mirroring the ring does not count. All were solved. 111,740 of them can open, and the deepest needs 19 turns. The settings go that far.

## Printing

PLA, 0.2 mm layers, no supports. One colour is enough.

- **Plate 1**, 198 x 216 mm: box, top plate, latch ring.
- **Plate 2**, 121 x 128 mm: six moons and the lid. A new seed needs only six new moons.

Moons and top plate print face down. Everything else prints as it stands.

## Building

![From below, and the box](inside.png)

1. Lay the six moons face down in a ring, each with a bite to the middle. The dots underneath count one to six. Seen from above, moon one goes right of the star and the rest follow clockwise.
2. Lower the top plate over the six shafts, face down.
3. Drop the latch ring over the shafts. Turn it 13 degrees until its arms meet the round posts. Its forks now hold every shaft.
4. Press the box on. Six pegs go into six sockets, and six posts in the box stop the ring from turning back.
5. Turn the toy over and drop the lid in.

Each fork does two jobs. It catches the foot of a shaft, and its two fingers click on the flats of the six-sided neck.

## Checked by computer

The kit's `check.js` says yes on every line for seed 42, level 1. Every part prints without supports, the longest ceiling is 19.4 mm, and the box goes together in nine steps. 138 legal moves run free and all 262 blocked moves are stopped, the weakest by 1.6 mm. They include wrong turns, lifting a moon out, turning two moons at once, starting from a half-turned moon, and pulling, shifting or tipping the lid. All of this also holds with gaps of 0.2 and 0.55 mm. Seed 42 was also swept at the other three levels, with about 40 moves each and no fault.

`test.js` adds these:

- A second solver, written from the rules above, agrees on the number of turns.
- Two moons turned at once, at any speed, open nothing new. In every free pair of angles one of the two neighbours is within 24 degrees of its bite, so rounding to the nearest click is always a legal position.
- The lid cannot be tipped or shifted out while even one moon leans on it. Every pose it can reach was searched, with the normal gap of 0.35 mm and a loose one of 0.55 mm. It lifts and wobbles by about 4 mm and the moon still holds it by 4 mm.

## Not checked

Nothing has been printed. On the final shapes only seed 42 was swept at each level. An earlier version, before edges on the bed were bevelled, passed with five seeds at every level.

A test print of one moon, the top plate and the latch ring will show whether the click feels right. An estimate gives about 1 newton at the fingertip. "Click strength" in the settings changes it. Also open: how well the six pegs hold, and how the thin horns take a fall.

## Relatives

The locking rule is a relative of the SpinOut, William Keister's [locking disc puzzle](https://patents.google.com/patent/US3637215), where a row of discs frees a slide. See [Jaap's page](https://www.jaapsch.net/puzzles/spinout.htm). Moonlock closes the row into a ring, bites every moon differently and puts a lid in the middle.
