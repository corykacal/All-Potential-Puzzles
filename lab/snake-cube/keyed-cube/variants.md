# Keyed cube: variants, scored

**Verdict. Do not ship the base puzzle as the headline. Build "Fill the cube": roll an empty shape sorter around the board until all six shapes are inside it.** The goal is then the object itself. A cube with no holes left is solved.

Everything below marked *computed* is exact search or digital geometry. Nothing has been printed or played.

## What is wrong with the base

- **It is a corridor in disguise (computed).** The longest 4x4 board found takes 58 rolls, but the cube can only ever reach 106 states and has on average 1.00 way onward besides going back. Random rolling that never immediately reverses solves it within 300 rolls 57% of the time. Large roll counts here measure tedium, not thought.
- **The star does not explain itself.** "Star hole down on the star peg" hides the win under the cube, so the player must be told. The finish looks like any other legal stop.
- **Nothing accumulates.** Six different shapes promise a shape sorter, then the pegs only act as walls.
- **Cheating is trivial.** Rocking across a wrong peg, sliding, or lifting all work. A 3 mm peg objects but cannot prevent them.
- **The good part** is the feel: right hole drops flat, wrong hole rocks. Keep that.

## How the numbers were made

Same hill climb for every variant (4 s each, one core), maximising the exact BFS shortest solution. These are the best boards *found*, not proven maxima. *Onward* is mean legal moves per reachable state minus one. *Walk* is the chance that 300 random moves solve it without stepping straight back to the previous state unless forced. Lower is harder to blunder through.

| Variant | Board | Shortest | States reached | Onward | Walk | Dead ends |
|---|---|---:|---:|---:|---:|---:|
| Base | 4x4 | 58 | 106 | 1.00 | .57 | 0 |
| Base | 5x5 | 79 | 163 | 1.06 | .30 | 0 |
| 1 Nested pegs | 5x5 | 88 | 152 | 0.99 | .13 | 0 |
| 2 Yaw-keyed pegs | 5x5 | 91 | 184 | 1.03 | .13 | 0 |
| 3 Press every peg once (8 pegs) | 4x4 | 41 | 8247 | 1.61 | .43 | 0 |
| 4 Two cubes, two stars | 4x3 | 52 | 2221 | 2.41 | .003 | 0 |
| 5 Outside of a 2x2x2 block | 24 cells | 70 | 135 | 1.09 | .10 | 0 |
| 5 Outside of a 3x3x3 block | 54 cells | 117 | 261 | 1.08 | .001 | 0 |
| 6 Domino block | 6x6 | 83 | 207 | 1.00 | .03 | 0 |
| 7 Captive in a cage | as base | 58 | 106 | 1.00 | .57 | 0 |
| **8 Fill the cube**, no posts | 3x3 | 21-23 | 1296-1419 | 1.41 | .98 | 0 |
| **8 Fill the cube**, no posts | 4x4 | 23 | 4641-4752 | 1.70 | .71-.83 | 0 |
| **8 Fill the cube**, 3 posts | 4x4 | 41-43 | 1545-1602 | 1.28 | .29-.38 | 0 |
| **8 Fill the cube**, 4 posts | 4x4 | 53-57 | 684 | 1.23 | .11-.12 | 0 |

Ranges in row 8 cover the four ways to set the cube down. Row 8 climbs ran 30 s and maximised the *worst* of the four. The 3-post search also required at least 8 workable pickup orders. Row 3 counts a board of 8 pegs in which shapes may repeat. Variants have different goals, so compare rows loosely.

Base rolls are reversible, so zero dead ends there is automatic. It also holds for filling: a pickup only turns a restricted cell into a free one, so every earlier roll can still be undone. If a board is solvable at the start, it stays solvable. The player can get lost but never stuck.

## Scores, 0 to 5

| | Goal from object | First move | Feel | Depth | Cheat resistance | Printable | Novelty | Sum |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Base | 2 | 3 | 4 | 1 | 1 | 5 | 3 | 19 |
| 1 Nested | 2 | 3 | 2 | 2 | 1 | 5 | 3 | 18 |
| 2 Yaw-keyed | 2 | 2 | 3 | 2 | 1 | 5 | 3 | 18 |
| 3 Press all | 4 | 3 | 4 | 3 | 1 | 1 | 3 | 19 |
| 4 Two cubes | 3 | 3 | 4 | 5 | 1 | 5 | 3 | 24 |
| 5 Closed block | 2 | 2 | 2 | 3 | 1 | 2 | 4 | 16 |
| 6 Domino | 2 | 3 | 3 | 2 | 1 | 4 | 1 | 16 |
| 7 Captive | 3 | 2 | 2 | 1 | 2 | 2 | 3 | 15 |
| **8 Fill** | **5** | **4** | **5** | **3** | **2** | **3** | **3** | **25** |

These are design judgements, except depth, which follows the table above. The one-point lead over two cubes is not evidence. The reason to choose filling is the goal column.

1. **Nested pegs.** A small disc enters several holes. This adds no real choice and destroys the clean signal: a loose fit now means "allowed", so the player cannot tell fit from slop.
2. **Yaw-keyed pegs.** Non-symmetric shapes such as an arrow need the right twist too. Longer but still a corridor. A hole that has the right shape yet refuses to drop reads as a bad print.
3. **Press every peg once.** Each peg latches down. Flat board means solved, which is clear. It needs 8 latches and a reset mechanism.
4. **Two cubes.** Best search structure of all, and the only other one worth a prototype. But the 52 rolls include much shuffling out of the way, and "a star each" still needs saying.
5. **Closed block.** Going around a corner takes three steps, so the flat-board parity rule disappears, which is interesting mathematics. In the hand it is poor: gravity only helps on top, and each edge needs a 180 degree swing in mid-air.
6. **Domino.** This is Bloxorz with keyed feet. Longer block, same corridor.
7. **Captive cage. The cheat-proof claim fails.** A 34 mm cube needs 48.1 mm of height to tip, leaving 14.1 mm of lift over a 3 mm peg. Inside the cage it can hover, slide and twist. Ignoring pegs turns the 58-roll board into 4 rolls. The cage also blocks fingers, and a cube-sized exit window cannot tell which face is down. No benefit for the plastic.

## Novelty

- **Against `docs/roll.js`:** there, bridges fix the route and only one face matters. Here the floor is open, all six faces matter, and the board and the cube both change at each pickup. The progress is visible.
- **Known relative, be candid:** the software puzzle [Cube](https://www.chiark.greenend.org.uk/~sgtatham/puzzles/doc/cube.html) in Simon Tatham's collection rolls a cube to gather six blue squares. Its manual says the touching face and square swap colours on every roll, so any face collects and a collected square can be lost again. Keying each face to one shape, so an uncollected piece is also a wall, and doing it by physical fit are the changes.
- Two quick web searches found no physical version. That is weak evidence, not a novelty claim.

## Build this: Fill the cube

**Rule:** *Set the cube on the star. Roll it. Never lift. Fill every hole.*

**Start:** star hole over the star peg, any of four twists. All four are solvable. **Win:** the cube is whole and the pegs are gone from the board. **First move** is the toddler's move: put a shape in its hole.

| Part | Count | Spec (mm) |
|---|---:|---|
| Cube | 1 | Pitch 40.0, body 39.7. Corners cut back 4.5 along each edge. Six pockets 4.2 deep, outline grown by 0.45. Pry scoop beside each pocket for reset, not modelled |
| Pegs | 6 | 4.0 thick. Square socket in the base, 6.5 wide and 1.2 deep |
| Blocker posts | 3 | At least 20 tall, domed, under 36 wide, same socket. Obviously not a shape for any hole |
| Board | 1 | 4x4 cells, 160 square plus rim. Square nub 6.0 wide, 1.0 tall on every cell. Small pyramids at grid corners, 4.8 wide and 2.2 tall, stop the cube creeping |
| Disc magnets 6x2 | 28 | 6 cube, 6 pegs, 16 board. All poles facing the same way through a seated stack |

Peg outlines, all unchanged by a quarter turn, so twist never matters:

- **Star:** 4 points, radius 15 on the diagonals, valleys 6.4.
- **Disc:** radius 10.8. **Square:** side 18.8.
- **Plus:** span 25.6, arm 8.6.
- **Clover:** four radius 4.6 discs centred at (±6.9, ±6.9), joined by two 19 x 5.2 diagonal bars.
- **Flower:** radius 8.2 disc plus eight radius 2.5 petals at radius 9.9, first at 22.5 degrees.

Cube faces with the star **down**, seen from above: north flower, south disc, east square, west plus, up clover.

**Magnets do the picking up, and they are the main risk.** One magnet sits 0.4 under each pocket floor, one 0.4 under each peg top, and one in the board 2.2 below the peg's magnet. Ideal coaxial N35 estimates:

| Pull on a peg | Gap | Force |
|---|---:|---:|
| Matching pocket | 1.0 | 3.1 N |
| Board | 2.2 | about 1.5 N |
| Wrong pocket resting on top | 5.0 | 0.39 N |

So the right pocket should steal the peg and a wrong one should leave it. Without board magnets, 0.39 N would lift a peg of a few grams into the wrong face. Do not omit them. Print the board in halves or pause it to insert magnets. Build the cube from six mitred plates around a core so each pocket prints upward.

### Example board

Top row is north. `*` star and start, `F` flower, `D` disc, `S` square, `P` plus, `C` clover, `#` post.

```text
C . . D
* . . .
. # # #
F . S P
```

Solver form: `5..2/0.../.###/1.34` with ids star 0, flower 1, disc 2, square 3, plus 4, clover 5.

| Facing north at start | Shortest | One solution, pickups in brackets |
|---|---:|---|
| Flower | 41 | EENWSWSS (F) NNEENWSWN (C) EEE (D) WSWWSSEE (S) WWNNNESWSSEEE (P) |
| Square | 43 | EENWSEEN (D) WSENWWW (C) SSS (F) NNENESWWSSEE (S) WWNNNESWSSEEE (P) |
| Disc | 41 | EEEN (D) WSWWN (C) SENESWWSS (F) NNNESWSSEE (S) WWNNNESWSSEEE (P) |
| Plus | 41 | EENE (D) WWSENWSWN (C) SSS (F) NNENESWWSSEE (S) WWNNNESWSSEEE (P) |

"Facing north" names the face pointing north when the cube first sits down. The set has 8 to 18 workable pickup orders per starting twist, out of 120. Square must come before plus, because it stands in front of it. Always going for the nearest available shape costs 41 to 45, so **this board tests finding a route more than planning the order**. Four posts give longer puzzles, but the best one found has exactly one pickup order.

Fixed parts, movable pegs and posts: one print serves every challenge card. Start with 3x3 or no posts for easy cards.

### Checked by computer

- A separate Python solver, sharing no tables with the C++ search, gives the same four lengths and state counts.
- All 30 wrong peg and pocket pairs fail to fit over a sampled search of twist (3 degrees) and shift (0.75 mm steps to 1.5 mm). The tightest, square into flower, misses by 0.83 mm.
- Tipping onto each peg in all four twists, sampled every 2.5 degrees, overlaps the peg by at most 0.0005 mm3 and the corner pyramids by 0.02 mm3. The peg check used one tipping direction; quarter-turn symmetry covers the others.
- The cube with six pockets is one watertight solid, 52.7 cm3, and no pockets meet.

Not modelled: magnet cavities, nub and socket, scoops, mitred plates and the post shape.

### Only a print can show

- Whether pegs transfer cleanly every time, including the first star, and stay in when rolled.
- Whether a 0.83 mm miss feels like a clear "no" with worn or soft edges.
- Whether the scoop makes reset easy against about 3 N.
- Whether people need to be told "never lift". Hardware does not enforce it. Lifting is only as tempting as peeling stickers.

**Test first:** one cube face, star and square pegs, two board cells, six magnets. If the transfer fails 1 time in 50, change the magnets before printing anything else. If magnets prove unworkable, prototype two cubes next.

Code: `variants_code/` (`v.cpp`, `f.cpp`, `g.cpp` searches; `check.py` solver check; `geo2.py` fit, tip and force).
