# Index rows for the tilt tables

## index/theorems.md

### tilt_table
- status: lean
- where: proofs/TiltTables.lean `tilt_table` `maze_of_good` `apart_of_ends`; research/motion/tilt_tables.md; lab/tilt_table.py
- says: Four maps L, R, U, D of a finite set are the tilt table of one ball in a flat maze exactly when L after R is L, R after L is R and the same for U and D, the demands "this column is left of that one" from all rows have no circle and neither do the demands "this row is below that one", and no two places share both row and column. With n places n by n cells are enough.
- limits: Square grid, one ball, and every tilt is held until the ball rests. No friction, slanted walls or tunnels. Extra resting places are not allowed here.
- for: M limit example

### tilt_levels
- status: lean
- where: proofs/TiltTables.lean `levels_add_nothing`; research/motion/tilt_tables.md
- says: Many flat mazes on top of each other have no further tables of four tilts.
- limits: The ball never changes the level.
- for: M limit
- needs: tilt_table

### tilt_two_balls
- status: lean
- where: proofs/TiltTables.lean `two_balls` `two_ghosts`; research/motion/tilt_tables.md
- says: Two balls in two separate mazes under the same tilts are one ball in one flat maze, and so are two balls in one maze that pass through each other.
- limits: Balls that block each other are not covered. The third maze has one place for each pair.
- for: M example
- needs: tilt_table

### tilt_twisted_band
- status: lean
- where: proofs/TiltTables.lean `twisted_band`; research/motion/tilt_tables.md; lab/test_tilt_table.py
- says: Two rows and two columns of two places each, joined with one twist, satisfy all laws but are no flat maze. Four places are the least for a circle between different columns (computed).
- limits: Rows with two places but equal ends already fail with two places.
- for: M limit
- needs: tilt_table

## index/lean.csv

TiltTables,tilt_table maze_of_good levels_add_nothing two_balls twisted_band,Exactly which four maps of a finite set are the tilts of one ball in a flat maze; levels add nothing and two balls in separate mazes are one ball in one maze,,M limit example

## index/known.md

### tilt_automata
- cite: Tilt Automata: Gathering Particles With Uniform External Control (the group of S. Fekete, SoCG 2026), https://arxiv.org/abs/2603.02796
- says: The full tilts of one particle form an automaton in which a repeated tilt and a tilt after its opposite collapse (section 2). Any automaton with two letters is simulated by a maze with several tilts for each letter (Theorems 15 and 16).
- read: machine summary of most of the text, not the proofs
- gives: The laws that every tilt table satisfies. No list of all possible tables.
- use: Gathering all balls of a maze with one script of tilts.
- for: M example
- where: research/motion/tilt_tables.md

### ice_sliding
- cite: Ice sliding games, https://arxiv.org/abs/1507.00559
- says: Exact or near exact least numbers of blocks or walls that let a sliding robot pass or stop on every cell of a grid.
- read: machine summary
- gives: Few walls are enough for a board where every cell is reached.
- use: A lower bound on walls for boards where every cell is a goal.
- for: bound example
- where: research/motion/tilt_tables.md

## index/dead_ends.md

### tilt_bridges
- tried: Escape the order of the columns in a tilt maze by bridges or by a second level.
- why: A tilt up or down keeps the distance to the right on every level, so the same circle stays. Crossings cost nothing even without bridges.
- where: research/motion/tilt_tables.md; proofs/TiltTables.lean `levels_add_nothing`
- instead: Use tunnels or slanted walls, which change the column.
- for: M limit

## research/open_questions.md

| Question | What has been established | Next test |
| --- | --- | --- |
| [Six tilts in three dimensions](motion/tilt_tables.md) | For four tilts the possible tables are known exactly (`tilt_table`). With six, rows that are forced onto one line must also not overlap, which leaves choices. | (limit) Search for small tables where the demands have no circle but every choice fails. |
| [The smallest maze for a tilt table](motion/tilt_tables.md) | n places fit in n by n cells (`tilt_table`). | (bound) Let rows share a line and compare with a search for four places. |

## index/plain_words.md

- tilt, ball, roll, marble, labyrinth, maze: tilt_table tilt_two_balls tilt_twisted_band tilt_levels tilt_automata ice_sliding
- map, draw, design, generator: tilt_table
