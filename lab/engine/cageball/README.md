# Cageball

A cage with a round window in every face, and a broken ball inside. Tip the cage and the chunks
clack from cell to cell. Get all eight home and every round window fills with ball.

![start](start.png) ![win](win.png)

## How to play
1. Tip the cage onto any of its six sides. Chunks in line with the empty cell slide into it and stop.
2. Chunks never turn. A chunk's round corner always points to the cell where it belongs.
3. A flat wall with rings is the inside of the ball. It means that this chunk is not at home.
4. You win when every window shows round ball and the porch is empty.

On harder cages some ways between two cells are shut by a rib. The bar outside is thicker there.

## The theorem, and where it is in the plastic
`research/background/rotations.md`: separate the shape from what the shape carries. A move has a domain, a destination
and a transport rule. Here the shape is the place of the empty cell, and the chunks are what its tour carries.
Sliding carries places and never attitudes, so the way a chunk points is its address, fixed for good.
The transport also keeps a parity: with two chunks swapped the ball can never be made. That is why it is
always built whole and scrambled by tipping. `research/background/packing.md` adds why the ball holds: each chunk
fills its own cell, and the walls and its neighbours leave it nowhere to go.

## Numbers
| Shut ways | Cages | Arrangements | Average tips home | Furthest |
|---|---:|---:|---:|---:|
| 0 | 1 | 22,680 | 14 | 20 |
| 1 | 7 | 22,680 | 17 to 18 | 26 to 28 |
| 2 | 15 | 22,680 | 22 to 26 | 36 to 41 |
| 3 | 5 | 22,680 | 40 to 48 | 64 to 70 |

Levels 0 to 3 start 6, 14, 24 and 42 tips from home. Tipping cannot be undone in every position,
but from each of these arrangements there is a way home, so no start is a trap.

## Print and build
Ten parts, PLA, no supports: cage standing on its floor, lid flat, eight equal chunks on a flat ringed wall.
1. Set chunks in from above, lower four first. Turn each so that its round corner points to the middle of the box.
2. Leave the porch empty.
3. Slide the lid in from the porch side until it clicks over the low ridge. Rails on three sides hold it down.
4. Tip it about to scramble. Nothing comes apart again. To open it, push the lid back over the ridge.

## Checked by computer
- Two separately written solvers agree on the fewest tips. The setup tips and the solution are replayed.
- Every tip is swept as the slides it causes inside the cage. Every chunk is also pushed every way it must
  not go: into walls, windows, ribs and other chunks. Two chunks racing for one cell, and a chunk following
  one that is stuck half-way, are stopped too.
- On the real shapes at the loosest gap, with random leans of up to 6 degrees, a chunk has room half-way
  through an open way and none of 780 tries gets past a rib.

## Not checked
Nothing has been printed. A chunk half-way across can lean at least 6 degrees in a loose print. Leans beyond
that, and whether a leaning chunk snags, were not tested. Friction, sound, and eight loose chunks moving at once were not simulated. If you
tip slowly, a second chunk can slide before you have finished. That is a legal move, but it is one you may
not have wanted.

## Relatives
The [Minus Cube](https://en.wikipedia.org/wiki/Minus_Cube) and the
[Varikon Box](https://www.jaapsch.net/puzzles/varikon2.htm) slide cubes in a box by tipping and ask for a colour pattern.
Here the goal is a shape, the pieces are all alike, and ribs make a family of cages.
