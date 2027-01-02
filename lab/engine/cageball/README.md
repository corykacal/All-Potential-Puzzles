# Cageball

An open cage with a broken yellow ball inside. Tip the cage and the chunks slide from cell to cell.
Get all eight home and one whole round ball hangs in the cage.

![start](start.png) ![win](win.png)

Status: nothing has been printed. The fit, move and solver checks pass on the computer. In a simulation of
leaning chunks a few slides stopped part of the way, see below.

## How to play
1. Tip the cage onto any of its six sides. Chunks in line with the empty cell slide into it and stop.
2. Chunks never turn. A chunk's round side always points away from the middle of the ball it belongs to.
3. A flat face with deep rings is the inside of the ball. If you see one, a chunk is not at home.
4. You win when you see only smooth round ball and the porch is empty.

## The theorem, and where it is in the plastic
`research/background/rotations.md`: separate the shape from what the shape carries. A move has a domain, a destination
and a transport rule. Here the shape is the place of the empty cell, and the chunks are what its tour carries.
Sliding carries places and never attitudes, so the way a chunk points is its address, fixed for good.
The transport also keeps a parity: with two chunks swapped the ball can never be made. That is why it is
always built whole and scrambled by tipping. `research/background/packing.md` adds why the ball holds: each chunk
fills its own cell, and the walls and its neighbours leave it nowhere to go.

## Numbers
One cage plays every start. It has 22,680 arrangements. The average is 14.1 tips from home and the
furthest is 20. Levels 0 to 3 start 6, 11, 15 and 18 tips from home. Not every tip can be undone by the
opposite tip, but there is a way home from every arrangement, so no start is a trap.

## Print and build
Ten parts, PLA, no supports: the cage standing on its floor, the lid flat, eight equal chunks on a flat
ringed face. The cage is 86 x 60 x 60 mm and the ball is 52 mm across. One colour is enough. A bright ball
in a dark cage is easier to read.
1. Set chunks in from above, lower four first. Turn each so that its ringed faces meet in the middle of the box.
2. Leave the porch empty.
3. Slide the lid in from the porch side until it clicks over the low ridge. Rails on three sides hold it down.
4. Tip it about to scramble. Nothing comes apart again. To open it, push the lid back over the ridge.

## Checked by computer
- Two separately written solvers agree on the count of arrangements and on the fewest tips. The setup tips
  and the solution are replayed.
- Every tip is swept as the slides it causes inside the cage. Every chunk is also pushed every way it must
  not go: into walls, windows and other chunks. Two chunks racing for one cell, and a chunk following
  one that is stuck half-way, are stopped too.
- A falling chunk that is free to lean was simulated between two cells inside the box, on a simplified model of the
  cage, with its neighbours turned at random. At the normal gap of 0.35 mm a side, 2,044 of 2,048
  slides got home. At 0.55 mm it was 1,604 of 1,618, and the most a chunk leaned was 6.1 degrees.

## Not checked, and weak points
- Nothing has been printed.
- The cage still covers part of the ball. In the solved picture about half of the ball's disc shows.
- In the simulation a few slides stopped part of the way, so a chunk may sometimes need a shake. It has no
  friction, moves one chunk at a time, and does not cover the way into the porch. That doorway is tighter: at the
  loosest gap 4 to 7 of 72 leaning poses fit there, against 11 of 72 inside the box. Try it first on a real print.
- Sound and eight loose chunks moving at once were not simulated.
- If you tip slowly, a second chunk can slide before you have finished. That is a legal move, but it is one
  you may not have wanted.

## Relatives
The [Minus Cube](https://en.wikipedia.org/wiki/Minus_Cube) and the
[Varikon Box](https://www.jaapsch.net/puzzles/varikon2.htm) slide cubes in a box by tipping and ask for a colour pattern.
Here the goal is a shape and the pieces are all alike.
