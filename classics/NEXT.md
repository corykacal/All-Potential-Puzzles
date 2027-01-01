# Where this work stands

Nothing here has been printed or played, and nothing is on the website yet.

| Puzzle | State |
| --- | --- |
| [Bridges](bridges/README.md) | Built. **Do not print yet.** It may jam, see below. |
| [Gear Maze](gears/README.md) | Built. All 12 tests pass and seed 42 slices. Ready for the website. A print is the next step. |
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

1. Print one pair of gears and the puck to check the fit and the feel.
2. See whether one set of wheels with swappable discs can give many mazes. Each maze is a new print today.

## Tilt cube

No parts exist yet. The generator's cubes are not good enough to build as they are.

1. Of 95 generated cubes, only 9 force a ball to leave home again. In the rest the balls can
   come home and stay, so the three mazes interact weakly.
2. All 95 shown solutions use a light lean (12 to 18 degrees), which is delicate by hand.
3. Of 5,336 random cubes needing five or more moves, 42 had a solution that avoids light leans
   and ends the same at any ordinary speed. None of those 42 also forced a ball to leave home.
4. Next: aim the hill climb at both conditions at once. If that finds nothing, try another
   home cell or a 5 by 5 maze, or drop the puzzle.
