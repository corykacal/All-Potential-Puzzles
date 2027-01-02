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

The generator is ready. Parts, tests and a readme come next.

1. Every cube now needs at least one ball to leave its target again. The whole graph is searched to show it.
2. Every shown solution uses only tips and deep leans that end the same at any ordinary speed.
   It finishes with the three mazes in view. It can be up to four moves longer than the shortest one.
3. All 60 test seeds (lengths 7 to 12) gave different cubes. Lengths 8 to 11 took 0.6 to 11 seconds each.
4. `search.js` finds the starting cubes. The generator walks away from them one wall at a time.
