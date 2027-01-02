# Tumble

A picture frame whose tiles you can see but not touch. Turn the frame until the ring is whole.

## Play
1. Hold the frame upright and give it a quarter turn, left or right.
2. On its side, the bar slides down and carries the tiles in its two open bays. The block with the cross is shut.
3. On its foot or on its head, the tiles fall down their two shafts.
4. You win when the frame stands on its foot and the ring is unbroken.

The exact rule, enough to write a solver: two shafts hold 2 tiles under the bar and 1 over it
(3 and 1 on level 3). The bar covers three cells: bay, bay, block. Left side down, the bar goes left: the second bay
faces the left shaft, the block shuts the right shaft, and the first bay stands aside with its tile. Right side down,
both bays face the shafts. Standing up, each open shaft drops all its tiles towards the ground, through the bar.

## Theorem in the plastic
- `research/travel/three_clocks.md`: one tilt moves every tray at once. Here one turn moves both shafts at once.
- `research/departure/handoff.md`: two mechanisms that keep resetting each other. Here the fall decides what the bar
  carries, and the bar decides where it falls next.

## Levels
| Level | Tiles | Positions | Turns to finish | Worst start |
|---|---|---:|---:|---:|
| 0 | 4 | 816 | 8 to 16 | 38 |
| 1 | 4 | 816 | 24 to 38 | 38 |
| 2 | 4 and a blank | 3,360 | 36 to 56 | 56 |
| 3 | 6, a long ring | 27,360 | 50 to 74 | 74 |

Turns are quarter turns on the shortest way home. Positions include the frame lying on its side. Every position can
be finished, so turning it can never spoil it. Mix it by turning it: each seed gives new mixing turns for the same
plastic, and the mixing turns are in the setup text.

Lazy play, simulated. Random turning needs about 800 quarter turns on level 0, 1,200 on level 1, 2,900 on level 2 and
40,000 on level 3 (medians). A player who always keeps the most tiles at home gets through 42% of level 0 starts, in
about 24 turns, and at most 2% of the starts on levels 1 to 3. There you have to break the ring to mend it.

## Print and build
PLA, 0.4 mm nozzle, 0.2 mm layers, no supports, every part flat as laid out. Levels 0 and 1 are the same seven parts:
back, bar, four tiles, front. About 101 x 88 x 16 mm (level 3: 101 x 106 mm). Level 2 adds
one blank tile. Level 3 needs its own taller back and front. Optional: change filament for the last
0.8 mm of the front, and the fixed pieces of the ring and the border get their own colour.

1. Lay the back down, pegs up.
2. Drop the bar into the wide track, plate down, block to the right.
3. Drop the tiles into the shafts under the bar, picture up, so that the ring is whole. A blank goes into a bay.
4. Press the front straight down on the six pegs. It holds everything in. No glue, nothing else moves.

The long shallow shoulders on the tiles matter. They let the bar push a tile up or down by a millimetre instead of
wedging. Do not make them steeper.

## Checked by computer
- `check.js`: parts print without supports, go together from the front, every slide runs free, and plastic stops every
  listed cheat: tiles through the front, the back, the shaft walls and the block, the bar past its stops or with a tile
  half in, and tiles past a bar left half-way. The same holds with every gap 0.15 mm smaller and 0.2 mm larger.
- `test.js`: a second solver, written from the rule above, finds the same shortest lengths and the same number of
  positions. A bar without its block, and a solution with one turn left out, both fail as they must.
- Jams: a flat rigid-body simulation of the four-tile board at 0.25 to 1 s per quarter turn. With these
  sizes 1,014 moves out of 1,014 ended where the solver says, at friction 0.3, 0.4 and 0.5, with no jam. Steeper tile
  corners and wider mouths jammed. At friction 0.6, which is rough plastic, close relatives of this shape jammed in
  2 to 6 of about 60 moves.
- Leaning: by a hand calculation a tile climbs the small step behind it while the frame leans back up to 42 degrees at
  friction 0.3, or 29 degrees at friction 0.5.

## Not checked
- **Nothing has been printed.** How the slides feel and sound, and how well the six pegs hold, is unknown.
- The simulation is flat. Leaning the frame forward could tip a tile towards the window as the bar carries it. A wide
  pad and a sloped edge behind the middle bar are there to lead it back. That part was worked out, not simulated.
- Levels 2 and 3 were not simulated, only solved and swept.
- Someone who lays the frame flat and lines tiles up by hand needs fewer moves: at most 6 slides of the bar with four
  tiles, 9 with the blank, 14 with six tiles.

## Similar objects
[Atomic Chaos](https://www.jaapsch.net/puzzles/chaos.htm) pours balls between tubes, but you twist it by hand.
[Clockwiser](https://obscuritory.com/puzzle/clockwiser/) is a computer puzzle with falling blocks. A short search found
no frame of falling tiles like this one. That does not mean there is none.
