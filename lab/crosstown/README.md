# Crosstown

![Crosstown](start.png)

**A finished study. The puzzle works, but it is not obvious or inviting enough for the workshop.**

Four small mazes, a peg in each, and four bars. Every bar carries two pegs. Bring all pegs to their stars.

## Rule

A row bar slides left and right and carries every peg in its row. A column bar slides front and back and carries every peg in its column. A wall in any one maze stops the whole bar. Start with every bar pulled out. Win when every peg stands on its star.

The maze tiles are square. They lift out, turn and swap, so one set of tiles makes many puzzles. The dots on a tile show which one it is and which way it lies. `layout.cards` lists up to eight layouts from short to long. This writes them as a page to print:

~~~sh
node lab/crosstown/sheet.js 42
~~~

## The theory behind it

In the [crossed bars theorem](../../research/universal/crossbar.md) a puzzle is a set of bars with stops, and every rule concerns two bars. Here each rule can be seen. The maze where row bar $r$ and column bar $c$ cross is their table of allowed moves, and the peg is their pair of stops. With $k$ bars each way and $n$ cells across a maze there are $n^{2k}$ places. Every cell is open, so every pair of stops is legal and the walls stand only between stops. That is why any tile fits any place in any turn.

The idea started from `OneMaze.lean`, where one flat maze between two bars, with a third bar, plays every finite map. Crosstown does not use that construction. One maze alone has only 25 places and is solved by eye. Nothing here claims that Crosstown can play every map.

## Sizes

| Size | Bars | Cells | Places | Pushes at the four levels |
|---|---:|---:|---:|---|
| 0 | 2 and 2 | 3 by 3 | 81 | 6, 10, 15, 20 |
| 1 | 2 and 2 | 5 by 5 | 625 | 8, 14, 22, 35 |
| 2 | 3 and 3 | 5 by 5 | 15625 | 10, 16, 24, 36 |

One push slides one bar any distance. The generator changes a few walls at a time until the shortest solution has the wanted length, then joins lone posts to a wall wherever the length stays the same. Lengths up to about 110 exist at size 1, but a very long solution is mostly a forced corridor.

## Parts

From the bottom up: a tray, the tiles, one half of the deck, the column bars, the row bars, and the other half of the deck. Both halves are the same part. A peg comes up from below through a slot of each bar, and a cap is pressed on top. So the deck with its bars and pegs is one piece that lifts off like a lid.

| Height (mm) | Part |
|---|---|
| 0 to 2 | Tray floor, its colour shows through the star |
| 2 to 6.8 | Tile, with walls 3.2 mm high |
| 7 to 13 | Lower half of the deck and the column bars |
| 13 to 19 | Row bars and upper half of the deck |

Print everything flat, as placed, without supports. A change of filament at 1.6 mm gives a tile light floors and dark walls. Each bar has two springy fingers that click at every stop.

## Checked by computer

~~~sh
node lab/crosstown/test.js
node lab/engine/check.js lab/crosstown 42
~~~

- The shortest solution is found by two separate solvers, which agree on twelve puzzles and on every listed layout.
- Sizes 0 and 1 with seed 42 at level 1 pass the whole checker: no supports, straight assembly, legal moves free, blocked moves stopped. This holds for gaps of 0.2, 0.35 and 0.55 mm.
- Size 2 with seed 42 at level 0 passes with the normal gap only.
- Two more seeds at each level of sizes 0 and 1 pass a shorter test of the tiles, pegs and bars.
- The weakest stop is a peg pulled straight up. Its collar meets the lower bar with 1.1 mm of overlap, so the peg stays in the maze.

## Not checked

Nothing has been printed or played by hand. Open points for a first print are the strength of the 5.4 mm pegs, the press fit of the caps and of the deck halves, the force of the clicks, and whether a wide bar twists when it is pushed at one corner. The deck only rests in the tray, so the puzzle has to lie on a table.

## What the study showed

Simulated first-time players saw one picture and no text. They worked out the bars, the walls and the stars. They scored this version 5 or 6 out of 10 for being obvious and 4 or 5 for wanting it, with the Rubik's Cube as 10.

A second design hid the bars inside the frame, so that you push the balls themselves. It is smaller and shows more of each maze, but it scored lower: 4 or 5 for being obvious and 4 for wanting it. Without handles the players expected to tilt the box, and nothing showed that the balls are linked.

So the handles should stay. What links two mazes is the whole idea, and it cannot be seen until something moves.

## Related puzzles

[Oskar's Cube](https://i.materialise.com/en/shop/item/oskar-s-cube-3-5x3-5x3) moves three joined rods through three pairs of mazes, and the [Tandem Maze](https://i.materialise.com/en/shop/item/tandem-maze) is another by the same designer. A short search found no puzzle with crossed bars over a grid of turning tiles. We claim no priority.
