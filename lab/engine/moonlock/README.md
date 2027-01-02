# Moonlock

A round box with a loose lid that will not come out. Six bitten moons lie round it and lean over its edge.

**Ten parts, 112 mm across, 41 mm tall with the knob.** There is a small treasure space under the lid: 31 mm wide and 16 mm high in the middle.

## How to play

1. Put a fingertip in a crater and turn. Every moon clicks six times a round.
2. A moon turns only while **both** neighbours show it a bite. Otherwise rim meets rim.
3. Turn moons until all six show a bite to the lid.
4. Lift the lid out. To set it again, put the lid back and turn moons at random, or follow the solution backwards.

## The theorem

Moonlock comes from the [Crossbar theorem](../../../research/crossbar.md): any table of forbidden pairs can be built in plastic. Here the forbidden pairs are those where neither of two neighbours shows the other a bite, and the overlapping rims are the table. As in the [Cam Bank](../../../research/cam_bank.md), one condition of each pair stays true at every moment, even during a turn. [Half positions open no new route](../../../research/crossbar_retract.md), so the clicks are the whole puzzle.

## Printing and building

PLA, 0.2 mm layers, no supports. Moons and top plate print face down. Lid, latch ring and box print as they stand.

1. Lay the six moons face down in a ring, all with a bite to the middle. The dots underneath count one to six. Seen from above, moon one goes right of the star and the rest follow clockwise.
2. Lower the top plate over the six shafts, face down.
3. Drop the latch ring over the shafts. Turn it 13 degrees until its arms meet the round posts. Its forks now hold every shaft.
4. Press the box on. Six pegs go into six sockets, and six posts in the box stop the ring from turning back.
5. Turn the toy over, drop the lid in, and turn the moons.

The fork does two jobs: it catches the foot of the shaft, and its two fingers click on the flats of the six-sided neck.

## Difficulty

A seed picks the bites. The start is always the hardest position of that set.

| Level | Shortest solution | A simulated player who only grabs visible progress |
|---|---|---|
| 0 | 4 to 6 turns | about 13 to 31 turns |
| 1 | 7 or 8 | 25 to 50 |
| 2 | 10 or 11 | 140 to 490 |
| 3 | 13 to 15 | 460 to 720 |

The last column comes from three seeds per level. That player turns a bite to the lid whenever a free moon can, and otherwise turns any free moon.

One turn is any number of clicks of one moon. There are usually 10 to 14 turns to choose from.

## Checked by computer

`test.js` holds a second solver written from the rules above, replays the solution, and tests neighbouring moons at every pair of angles in steps of 6 degrees. The kit's print, assembly and motion checks were run on seed 42, level 1: every part prints without supports and the box goes together. 41 legal moves ran free and all 69 blocked moves were stopped, the weakest by 1.5 mm. They include wrong turns, lifting a moon, pulling or tipping the lid, and starting from a half-turned moon.

Still to run on the final shapes: the motion check after the spring fingers were made thicker (1.7 to 2.1 mm), the fatter and thinner builds, and five seeds at every level.

## Not checked

Nothing has been printed. The strength of the click, the feel of the craters and the grip of the pegs need a test print. Two moons and the latch ring are enough to judge the click.

## Relatives

The locking rule is a relative of the SpinOut, William Keister's [locking disc puzzle](https://patents.google.com/patent/US3637215), where a row of discs frees a slide. See [Jaap's page](https://www.jaapsch.net/puzzles/spinout.htm). Moonlock closes the row into a ring, bites every moon differently and puts a lid in the middle.
