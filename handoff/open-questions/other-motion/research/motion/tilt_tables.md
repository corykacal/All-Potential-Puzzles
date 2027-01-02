# Which tables of tilts one ball in a maze can have

Status: the theorem is accepted by Lean. The counts are computed. The section on other mazes is written or unchecked, as marked. Read a second time, see the last section.

A ball lies in a flat maze on a square grid. Tilt it left, right, up or down, and the ball rolls until the next wall. Write down for each resting place where each tilt leads. This is the **tilt table**. Which tables are possible? There is an exact answer with three conditions that are easy to check, and a small program turns every table that passes into a maze. So a designer can draw the map of moves first and get the maze afterwards.

## The theorem

Let S be a finite set with four maps L, R, U, D from S to itself. The table is played by a flat maze if the members of S can be different cells of the grid and each tilt from each of these cells ends where the table says. Every tilt counts, also a useless one. A member of S may be a place that no tilt leads to, such as a start.

**Exactly these tables are mazes** (Lean, `tilt_table`).

1. **Opposite tilts.** L after R is L, and R after L is R. U after D is U, and D after U is D. So L after L is L and so on. The places split into rows, each with a left end and a right end, and into columns in the same way.
2. **No circle.** In each row the left end lies left of all its other places and the right end lies right of them. A column is vertical, so each such demand says that one column is left of another one. Taken for all rows together these demands must not run in a circle. The same holds for rows and "below".
3. **Apart.** Two different places are never in the same row and in the same column.

If every place is the end of some tilt, condition 3 follows from the first two (Lean, `apart_of_ends`). It only matters for places that nothing rolls into.

**Size** (Lean, `maze_of_good`). A table with n places has a maze in n by n cells. The construction uses one column of cells for each column of the table and one row of cells for each row (written and in the program).

**Levels add nothing** (Lean, `levels_add_nothing`). Stack any number of flat mazes, with starts on different levels. Four tilts give no further table.

**Two balls are one ball** (Lean, `two_balls`, `two_ghosts`). Put two balls in two separate mazes on the same board, so that each tilt moves both. The table of the pair is again the table of one ball in one flat maze. The same holds for two balls in one maze that pass through each other. By repeating the step it holds for any number of balls.

**The twisted band** (Lean, `twisted_band`). Take rows a b and c d, read from left to right, and columns a over d and b over c. The laws and condition 3 hold. But the column of a must be left of the column of b, and the other way around. So there is no maze.

## Why it works

*Every maze satisfies the conditions.* If the ball rolled right and then rolls left, it comes back over its start and goes on as if it had rolled left at once. Tilts up and down keep the distance to the right, so this number belongs to a whole column. A tilt to the left that moves the ball makes the number smaller. Numbers can't get smaller all the way around a circle. Two places in the same row and column would be one cell.

*Every such table is a maze.* Demands without a circle can be sorted. This gives each column a number and each row a number, all different. Put a place at (number of its column, number of its row). Put walls only at the two ends of each row and each column. A row has its line for itself, so the ball meets no wall before the end. It rolls straight through crossings and over places that are not ends.

## Small tables

The [program](../../lab/tilt_table.py) was compared with a search that does not use the theorem. It covers all mazes of n by n cells for n up to 3, and all positions of n places for n up to 4. Both agree. Numbers for named places (computed):

| Places | Laws hold | A maze exists | A maze exists and every place can be reached from every other one |
| --- | --- | --- | --- |
| 1 | 1 | 1 | 1 |
| 2 | 25 | 5 | 4 |
| 3 | 484 | 49 | 24 |
| 4 | 15625 | 745 | 216 |
| 5 | 698896 | 15921 | 2880 |

The smallest tables with condition 1 that fail condition 2 have two places. There a row with two places has the same left and right end, which is silly. If the two ends of every longer row and column differ and condition 3 holds, the smallest circle needs four places (computed, and clear by hand, since two rows with two places each are needed). All examples with four places are two rows and two columns with two places each. There are 96 ways to name the ends and only 24 are mazes. These 24 are one single table with its places renamed, the plain square. The other 72 are twisted.

## Other mazes

- **Three dimensions, only four tilts.** No gain. Those tilts keep the level, so the theorem on levels applies. Bridges without a slope only let corridors cross, and the ball passes crossings straight anyway.
- **Three dimensions, six tilts** (written). Call two places alike for left and right if tilts along the other two axes join them. This gives flat sheets, and the left-right demands are now between sheets. A sheet is larger than a column, so this condition is stronger. It is not enough. Two rows can be forced onto one line, when they share both of their other sheets. Then they must lie one after the other. The exact condition is: the sheets of each axis can be numbered so that all demands hold, different places get different cells, and two rows on one line don't overlap. Necessity is clear. For sufficiency put walls only at the ends of the rows. If the third pair of tilts does nothing, this is again the flat theorem.
- **Tunnels that drop the ball elsewhere** (written). If a one-way tunnel may start at any side of a place and sets the ball down at rest in any other place, every quadruple of maps is possible, also without condition 1. Put the places far apart and give each side of each place a wall or its tunnel.
- **Slanted or round walls** (unchecked). Such a wall turns a tilt to the left into a motion that also goes up, so the distance to the right no longer belongs to a column and the proof of condition 2 breaks. Which tables appear depends on the model of the ball.

## Connection to other notes

A table is a finite mechanism in the sense of `proofs/Motion.lean`, with a step for every tilt. So one ball in a maze adds no new puzzle to sliding solids with one latch. It saves parts: one ball and fixed walls. [One ball](one_ball.md) treats the converse, where extra resting places are allowed and every finite puzzle can be played. The present note says which puzzles need no extra place. [Shared tilt](shared_tilt.md) treats many balls in separate mazes that share any number of commands. By `two_balls` such a herd is again one ball in one maze when the commands are the four tilts. Balls that block each other are treated in neither note.

## What was known

- [Tilt Automata](https://arxiv.org/abs/2603.02796) (2026) note in section 2 that a tilt repeated is the same tilt and that L after R is L. They build mazes that simulate any automaton with two letters by several tilts for each letter. A machine summary of the first 100,000 characters was read, not the proofs. It contains no list of the possible tables.
- [Ice sliding games](https://arxiv.org/abs/1507.00559) counts the blocks that let a sliding robot reach every cell. A machine summary was read. It has no answer to our question either.
- In algebra, maps with "L after R is L" and "R after L is R" form a left or right zero band. That words in these maps collapse is standard.

No earlier result with the exact conditions was found in the repository or in six web searches on tilt puzzles, ice puzzles, automata of tilts and bands of maps.

## What is not covered

Speed, friction, a tilt that is changed while the ball still rolls, diagonal tilts, balls that block each other, and the thickness of walls. A ball that is stopped on a crossing can leave its row, and then the table no longer holds. The box of n by n cells is not claimed to be the smallest. That a real round ball with some play follows such a table is not shown here. For mazes in space there are [cells of a suitable shape](../tilt/tilt_solid.md), also for [slow turns between the tilts](../tilt/tilt_turn.md), without friction and momentum.

## For a designer

**The building block** is a maze made from a map. Draw the places, give each row its two ends and each column its two ends, and run

```
python3 -B lab/tilt_table.py my_table.json
```

with a line such as `"a": ["a", "b", "a", "c"]` for each place, in the order left, right, up, down. The program prints the maze or names the condition that fails, with the circle if there is one. To get a hard puzzle, choose the map at random among tables that pass and keep those with a long shortest solution.

**To try.** Two balls on one board, each in its own small maze, must reach their goals at the same moment. By `two_balls` a single maze with up to n times m places has the same solutions. So two mazes of 5 by 5 cells stand for one maze with up to 625 places.

## Open

- How few cells does a table need? First step: let two rows share a line when their columns allow it, and compare with a search for four places.
- Is the condition for six tilts easy to check? The choice which of two rows comes first on a line looks like a scheduling problem. First step: search for small tables where the demands have no circle but every choice fails.
- Which tables do walls at 45 degrees give, if the ball turns by a right angle there? First step: list all tables of boards with 3 by 3 cells and look for a broken law.

## Second reading

| Claim | Verdict |
| --- | --- |
| `tilt_table`, `maze_of_good` | Right. Every tilt from every listed place has to end at the listed place, so the statement can fail, as `twisted_band` shows. |
| `levels_add_nothing`, `two_balls`, `two_ghosts` | Right. Lean has two balls. More balls follow by repeating the step (written). |
| `apart_of_ends`, `twisted_band` | Right. |
| Numbers of tables up to 5 places, 72 twisted ones | The program and its test were run again and give the same numbers. |
| Six tilts in space, tunnels | The written arguments were followed and hold. |
| Link to the note on shared tilts | Wrong, that note has no balls that block each other. Corrected. |
| No earlier exact answer | One more web search found none. Tilt Automata was asked again: it has the two laws and no list of possible tables. |

The model is fair for a ball that fills its corridor and for tilts that are held until it rests. The Lean file is unchanged, was run again and uses only the three usual axioms.
