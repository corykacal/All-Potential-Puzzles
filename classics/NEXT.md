# Where this work stands

Nothing here has been printed or played, and nothing is on the website yet.

| Puzzle | State |
| --- | --- |
| [Bridges](bridges/README.md) | Built. **Do not print yet.** It may jam, see below. |
| [Gear Maze](gears/README.md) | Rules and fit changed on January 1. For part of that day half of its tests failed while this file said they passed. All 12 pass now. The readme numbers and the picture still show the old version. |
| Tilt cube (`tiltcube/`) | Rules, generator and solver only. No parts, tests or readme. |

## Bridges

The fresh checks were stopped halfway, so treat these as leads to confirm.

1. **Rings jam.** In a flat contact simulation of random play, 95 to 100 percent of ring
   turns were given up after 12 pushes, with perfect parts and friction 0.2 to 0.4.
   Resizing the pucks to 9.3 / 8.5 mm with a 0.45 mm gap helped, but 40 to 91 percent still failed.
   Confirm with a second method. If it holds, redesign the pucks or drop the puzzle.
2. **A possible missing move.** The same kind of simulation pushed 18 pucks around the outside
   of both rings together. The solver does not know that move. Block it or add it.
3. A separately written model agreed with the solver on 48 generated puzzles.
   The table of averages in the readme had not been rechecked.

## Gear Maze

The first version had these open points.

1. Check that notches still meet with 0.1 to 0.2 mm of printing error. The margin is only about 0.04 mm.
2. Sliding the puck out of a doorway and back in at another gear position skips most of the maze. Allow it in the rules and search for mazes that stay hard.
3. See whether one set of wheels with swappable discs can give many mazes. Each maze is a new print today.
4. Change the part colors: tray `PuzzleLab.dark`, disc `colors[1]`, wheel `colors[2]`. Give the engine a `title`.

## Tilt cube

1. Measure the best plan that brings the balls home one at a time. If it is nearly as short
   as the shortest solution, the three mazes barely interact, so drop the puzzle.
2. Prefer boards whose solution needs no light lean (12 to 18 degrees).
3. Then build the parts, ball loading, covers, tests and readme.

## All three

- Slice the parts in Bambu Studio, then render new pictures. Both pictures here use the old metal look.
  `node classics/lib/render.js <folder>` now draws the matte toy style.
- `PuzzleLab.generate` in `docs/core.js` appears to hang when an engine returns no parts.
