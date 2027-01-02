# Stopper: one box, 17 challenges

**One box and a shared pool of blocks. Each challenge names some of the blocks. Only one way to fill the box can really be built.** Checked by computer only. Nothing was printed.

Box: 3 x 3 x 3 cubes inside, lid one cube thick, as in `stopper.js`. Hole, front row first (O is open): `OOO / OO# / ###`. Cubes of 16 mm.

| Block | Cubes | Layers as it prints, floor first |
|---|---|---|
| A | 6 | `##/#./##`  then  `#./../..` (has a mirror twin, not in the pool) |
| B | 5 | `##/#./#.`  then  `.#/../..` (has a mirror twin, not in the pool) |
| C | 7 | `##/##/#.`  then  `##/../..` (has a mirror twin, not in the pool) |
| D | 6 | `##/##/#.`  then  `#./../..` (has a mirror twin, not in the pool) |
| E | 5 | `#./#./##`  then  `#./../..` (has a mirror twin, not in the pool) |
| F | 7 | `##/#./##`  then  `.#/#./..` (has a mirror twin, not in the pool) |
| G | 4 | `#/#/#/#` |
| H | 5 | `#../###/.#.` |

## The ladder

| Step | Blocks | Fewest slides | False boxes | Dead ends | Guided player, steps | Tip only / off centre |
|---|---|---|---|---|---|---|
| 1 | A D E F G | 9 | 5 | 10 | 188 | 0 / 0 |
| 2 | A C E F H | 8 | 7 | 23 | 917 | 0 / 0 |
| 3 | A C E F G | 8 | 17 | 26 | 960 | 0 / 0 |
| 4 | B D E F G | 9 | 80 | 64 | 763 | 0 / 0 |
| 5 | A C F G H | 8 | 16 | 24 | 1,510 | 0 / 0 |
| 6 | C D F G H | 8 | 16 | 27 | 1,857 | 0 / 0 |
| 7 | A B D F G | 9 | 41 | 38 | 1,301 | 0 / 0 |
| 8 | A B E F G | 9 | 94 | 68 | 1,098 | 0 / 0 |
| 9 | A E F G H | 9 | 35 | 48 | 1,511 | 1 / 0 |
| 10 | C D E F H | 8 | 22 | 53 | 2,614 | 0 / 0 |
| 11 | B C D F H | 8 | 49 | 80 | 2,783 | 0 / 0 |
| 12 | A D F G H | 9 | 37 | 52 | 3,183 | 0 / 0 |
| 13 | D E F G H | 9 | 50 | 57 | 3,044 | 1 / 0 |
| 14 | B C F G H | 8 | 82 | 72 | 8,400 | 0 / 0 |
| 15 | A B C F H | 8 | 50 | 69 | 9,933 | 0 / 0 |
| 16 | B C E F H | 8 | 87 | 139 | 11,197 | 0 / 0 |
| 17 | A B E F H | 8 | 221 | 218 | 29,268 | 0 / 0 |

- **Slides:** fewest single-block slides to fill the box. Lowering a block into the hole counts.
- **False boxes:** other ways to fill the box that fit on paper and can never be built, even with several blocks pushed at once or a block turned a quarter inside.
- **Dead ends:** part-filled boxes a player can reach where the rest still fits on paper, but no block can go to its place.
- **Guided player:** takes any block that can go to a place where the rest would still fit, chosen at random, and empties the box when stuck. The number is the expected count of blocks put in and taken out. It gives an order, not a time.
- **Tip only / off centre:** slides in the stored solution that no finger reaches (through the hole or a wall window), and slides whose best push is so far off centre that they jam below friction 0.6.

## What was searched

- **Blocks:** all 704 face-joined blocks of 3 to 7 cubes that fit the room and print without supports. Mirror twins count as different and never share a pool.
- **Holes:** all 7 joined holes of 3 to 5 cells with no symmetry, so no finished box has a turned or mirrored double. Every one gave at least one unique set, and a pool of 8 with 10 or more in six of them.
- **Pools:** a climb that swaps one or two blocks at a time. On this hole it solved 194,861 block sets, from roughly 5,000 pools out of about 10^18. So a better pool may well exist.
- **Inside one pool the count is complete:** every choice of 3 to 5 blocks that leaves 0 to 6 empty cells, every way to fill the box, every one tried by exact search. Eighteen of them have exactly one buildable box and at least two false ones.

## What was checked

- **Second solver.** `check.js` runs the solver text of `test.js` unchanged. It agrees on the number of paper boxes, on the false ones all staying shut, and replays every stored solution. The fewest-slide numbers come from one program only so far.
- **Two blocks at once and quarter turns.** Every false box was tried with group pushes and with quarter turns, by two programs (`stopper_sets`, and `turn5`, made from the older `turn1.cpp`). Cubes were shrunk to 0.45 of a cell, so turns are allowed too easily.
- **Steady.** In every finished box each block stands on the floor or on another block, so the plug cannot sink.

## Not checked

- Free tilting at real gaps (`tilt4.cpp`) on these sets. Run it on the false boxes before printing. A tilt can only add a second way to win.
- Only one shortest solution per challenge was graded for pushing. Another may be easier on the fingers.
- Play by people. The order of the ladder is a guess from the numbers.
