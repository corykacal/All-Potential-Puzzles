# Cageball

A smiling ball has fallen to pieces in its box. Tip the box and the pieces slide from cell to cell.
Get all eight home and the face is whole again.

![start](start.png) ![win](win.png)

Status: nothing has been printed. The pictures show the real shapes, seen through the clear lid, with the eyes and
the mouth painted black. `look.js` with `--tilt 64 --yaw 9` draws the same view without the paint.

## How to play
1. Look down through the clear lid.
2. Tip the box all the way onto any of its six sides. Chunks in line with the empty cell slide into it and stop.
3. Chunks never turn. A piece of the face always looks up, and its round side always points the same way.
4. A flat side with deep rings belongs inside the ball. If you see one from above, a chunk is not at home.
5. You win when the face is whole and the porch is empty.

## The theorem, and where it is in the plastic
The [note on rotations](../../../research/background/rotations.md): separate the shape from what the shape carries. Here the shape is the place of
the empty cell, and the chunks are what its tour carries. Sliding carries places and never attitudes, so the way a
chunk points is its address, fixed for good. The transport also keeps a parity: with two chunks swapped the ball
can never be made. That is why it is always built whole and scrambled by tipping.
The [note on packing](../../../research/background/packing.md) adds why the ball holds: each chunk fills its own cell, and the walls and its
neighbours leave it nowhere to go.

## Numbers
One box plays every start. It has 22,680 arrangements. The average is 14.1 tips from home and the furthest is 20.
Levels 0 to 3 start 6, 11, 15 and 18 tips from home. The maker only takes starts that show a broken face from above,
which leaves 10, 113, 21 and 4 of them. Not every tip can be undone by the opposite tip, but there is
a way home from every arrangement, so no start is a trap.

## Print and build
Nine printed parts in PLA, no supports: the cage standing on its floor and eight chunks on a flat ringed face.
Four chunks are equal and four carry an eye or half of the mouth. The lid is the tenth part: a plain rectangle,
55.6 x 56.3 mm, cut from 2 mm clear sheet. It can also be printed in clear plastic, but then the view is cloudy.
The cage is 86 x 60 x 61 mm and the ball is 52 mm across.
1. Paint the eyes and the mouth black. They are cut 1.3 mm deep, so they also show in one colour.
2. Set chunks in from above, lower four first. Turn each so that its ringed faces meet in the middle of the box.
3. Leave the porch empty and slide the lid in from the porch side until it clicks over the low ridge.
4. Tip it about to scramble. To open it, push the lid back over the ridge.

## Friction
Worked out by hand for dry PLA on PLA, 0.5, and for a bad print, 0.6. Nothing was measured on this puzzle.
`friction.js` on seed 42 agrees: every sideways slide starts at 28 degrees at friction 0.5, and none locks.

| What happens in a tip | Friction 0.5 | Friction 0.6 |
|---|---|---|
| A chunk alone starts to slide at | 27 degrees | 31 degrees |
| A chunk with another on its back starts at | 56 degrees | 61 degrees |
| A chunk above can drop in behind it, a second slide in one tip, until | 63 degrees | 59 degrees, so never |
| Two chunks start for the same cell when the tip is off line by | 27 to 63 degrees | 31 to 59 degrees |

- **Weakest move:** two chunks that reach one empty cell together. Their edges are cut at 45 degrees, and such cuts
  lock above friction 0.41. It takes a tip over a corner. Roll the box over one bottom edge on a table, a full
  quarter turn, and only one line starts. If two do lock, tip back the way you came.
- **Quarter turns are enough:** a tip followed by the opposite tip ends where the second tip alone would have ended, so
  a shortest solution never asks you to turn the box right over between two tips.
- **Leaning:** a chunk tips onto its front edge before it slides only above friction 0.63. Its weight sits 2.1 mm off
  the middle and 23 mm of it touches the wall, so its own weight cannot lock it between two walls.
  A chunk pushed on one corner by the weight of the chunk behind it locks at 1.0.
- **Gap:** two chunks in a row share three gaps, 1.05 mm in all at the normal 0.35 mm a side, so no chunk is held by
  two faces at once.
- **Not done yet:** round the chunk edges to 2 mm in place of the 45 degree cuts. Then two chunks can lock only when
  both are in by 0.8 to 1.6 mm at friction 0.5. In every other case one pushes the other back.
- After printing, scrape the first layer, slide each chunk back and forth twenty times and rub candle wax on faces
  that drag.

## Checked by computer
- `check.js` for seed 42 says yes on every line at gaps 0.2, 0.35 and 0.55 mm. Every tip is swept as the slides it
  causes. Every chunk is also pushed every way it must not go: into walls, windows, the lid and other chunks. Two
  chunks racing for one cell, and a chunk following one that is stuck half-way, are stopped too.
- `check.js --many 5`: 20 of 20 puzzles good, five at each level.
- `test.js`: two separately written solvers agree on the count of arrangements and on the fewest tips, the setup tips
  and the solutions are replayed, and a ball with two chunks swapped is refused.
- A falling chunk that is free to lean was simulated between two cells inside the box, without friction, before the
  face was cut in. At 0.35 mm 2,044 of 2,048 slides got home, at 0.55 mm 1,604 of 1,618.

## Not checked, and weak points
- Nothing has been printed, and no slide was simulated with friction.
- The way into the porch is tighter than the ways inside the box. At the loosest gap 4 to 7 of 72 leaning poses fit
  there, against 11 of 72 inside. Try it first on a real print.
- The mouth has a 3 mm gap where its two halves meet.
- On a screen that cannot draw clear parts the lid hides the face. Hide the lid there.

## Relatives
The [Minus Cube](https://en.wikipedia.org/wiki/Minus_Cube) and the
[Varikon Box](https://www.jaapsch.net/puzzles/varikon2.htm) slide cubes in a box by tipping and ask for a colour pattern.
Here the goal is a shape and a face.
