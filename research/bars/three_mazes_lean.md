# One flat maze and one comb used twice can play any map

**Take any finite map of rooms and two-way passages. Loops and several passages between the same rooms are allowed. Three sliding bars can play this map although every contact rule concerns only two bars. One rule is a flat maze made for the map. The other two rules are one fixed comb, used twice, and the third bar has three positions. With two positions some maps are impossible. In our machine two bars can never move at the same time. For every walk that never turns back in a passage there is exactly one play between two chosen poses that never undoes a step.**

Lean 4.12 checks this for whole-number positions and for all finite maps at once. It also checks a second machine with two free mazes and one fixed gate. Nothing has been printed or played.

## Try a map with three rooms

Rooms A, B and C form a triangle. Bars $x$ and $y$ have positions 0 to 12 and bar $z$ has positions 0 to 2. A dot marks an allowed pair $(x,y)$.

~~~
 y
12  #.###.###.###
11  #.###.###..##
10  #.#.#.###.###
 9  .............   street CA
 8  #.###.###.###
 7  #.###..##.###
 6  #.###.###.#.#
 5  .............   street BC
 4  #.###.###.###
 3  #..##.###.###
 2  #.###.#.#.###
 1  .............   street AB
 0  #.###.###.###
 x  0123456789012
~~~

The other two rules are the same for every map. The column for $x$ is the column for $y$ upside down, so one comb serves twice.

| Level | Allowed $x$ | Allowed $y$ |
|---|---|---|
| low, $z=0$ | all except multiples of 4 | all |
| middle, $z=1$ | remainder 2 or 3 modulo 4 | remainder 2 or 3 modulo 4 |
| high, $z=2$ | all | all except multiples of 4 |

The columns $x=1,5,9$ of the board are avenues for A, B and C. Each passage is a street. You can drive along a whole avenue at the low level and along a whole street at the high level. The six single dots are the only places to change level. Start on the avenue of A with $(1,0,0)$. Slide $y$ to 3, $x$ to 2, $z$ to 2, $x$ to 1, $y$ to 1, $x$ to 7, $y$ to 2, $z$ to 0, $y$ to 1 and $x$ to 5. You are on the avenue of B. Now go home through C. Where an avenue crosses a street the middle level is closed. This is the gap under a bridge.

## Machines and readings

A pose is a triple of whole numbers. A step changes one of them by one. Three sets $R_{xy}$, $R_{xz}$ and $R_{yz}$ list the allowed pairs, and a pose is legal when its three pairs are allowed. A map is a finite graph with $n$ rooms and $m$ passages.

A **reading** of a machine by a graph puts every legal pose at one place. A place is a room, called a station, or the inside of a passage, called a corridor. At each end of a passage exactly one step joins the corridor to the station of the correct room. No other step changes the place. The two ends of a loop are different steps.

The reading is **sharp** if every place is a tree of poses and no four legal poses form a unit square. Then two moves of different bars can never be exchanged.

## One free board and one comb used twice

**Theorem 1** ([`one_maze`](../../proofs/OneMaze.lean)). For every graph there is a flat maze $R_{xy}$ with $0\le x\le 4n$ and $0\le y\le 4m$ for which the machine with the two rules of the table has a sharp reading by the graph.

*Proof.* Room $v$ owns the avenue $x=4v+1$. Passage $e$ owns the street $y=4e+1$. If $e$ leads from $a$ to $b$, add the single cells $(4a+2,4e+3)$ and $(4b+3,4e+2)$. The low poses with $4v<x<4v+4$ form the station of $v$. The middle and high poses with $4e<y<4e+4$ form the corridor of $e$. Low poses skip the multiples of four in $x$, so two stations never touch. Middle and high poses skip them in $y$, so two corridors never touch. Avenues and streets have remainder 1, so the middle poses are exactly the single cells, and no two of these are neighbours. Hence each single cell gives exactly one step between its corridor and its station.

In a station every pose except $(4v+1,0,0)$ has exactly one neighbour with a smaller sum $x+y$. It lies below on the avenue and at a cell $(4v+3,4e+2)$, and to the left on a street and at a cell $(4v+2,4e+3)$. So the station is a tree. A corridor is a tree for the same reason, with $x+y-z$ and the root $(0,4e+1,2)$. A legal square inside one place would be a cycle in a tree. A square with a step between the low and the middle level would contain two neighbouring single cells. Neither exists. $\square$

The board is the incidence table of the graph, drawn as a fixed street map with two open cells for each passage. A plate with plugs at all $2nm$ possible cells could be set to any map with $n$ rooms and $m$ passages. There are $12nm+n+7m$ legal poses, which makes 132 for the triangle. A related [construction](../../lab/three_mazes.py) has one free board too. Its boards are smaller and contain legal squares.

## Two positions are not enough

**Theorem 2** ([`three_needed`](../../proofs/TwoPositions.lean)). A machine in which one bar has only two positions cannot play three houses joined to three wells, whatever its rules are. Here places only have to be connected. A passage may touch its two rooms in several steps, and there may be further legal poses.

*Proof.* Forget this bar and call what is left of a pose its shadow. Two legal poses with the same shadow are neighbours, so a bridge has no gap. Hence two different places share a shadow point only if they are a room and one of its own passages. The shadows of the rooms are disjoint connected sets of grid points, and the shadows of the passages are disjoint too. The shadow of a passage contains a path between its two rooms that avoids all other shadows. This draws the graph in the plane without crossings. Three houses joined to three wells have no such drawing. $\square$

The last step is classical, and Lean proves it for grid points by a parity count. So three is the least number of positions of the third bar that serves every map. A single flat maze fails too.

## One fixed gate and two free mazes

The gate allows $(y,z)$ when exactly one of the two numbers is zero. It also allows $(1,1)$, $(1,-1)$ and $(-1,1)$.

**Theorem 3** ([`three_mazes`](../../proofs/ThreeMazes.lean)). For every graph there are flat mazes $R_{xy}$ and $R_{xz}$ with $0\le x\le 2(2m+1)n-2$, $|y|\le 2n+1$ and $0\le z\le 3$ for which the machine with the gate has a sharp reading by the graph.

*Proof.* Put points $p=0,1,2,\dots$ at $x=2p$ and join them by arcs on four pages. The upper and lower pages are $y>0$ and $y<0$ in $R_{xy}$, and the front and back pages are $z>0$ and $z<0$ in $R_{xz}$. An arc of height $h\ge3$ has two legs at its ends and a beam at distance $h$ from the line. It is at least two higher than every arc of its page that ends strictly under it, so arcs of one page never cross. Arcs of one page with the same ends also differ by at least two. The lines $y=0$ and $z=0$ are open, and every point has a door at distance one on each page that is used.

At a point, every pose except $(1,1)$ has exactly one neighbour with a smaller value of $|y-1|+|z-1|$, so the station is a tree. A beam is a path, and the height rule keeps it two units away from everything except its own legs. So the points and arcs give a reading. A step that changes $y$ or $z$ needs an even $x$, and no four allowed pairs of the gate form a square. So there is no legal square.

It remains to draw the graph. Take $2m+1$ blocks of $n$ points. Each room owns one point in every block, and the order of the rooms is reversed from each block to the next. Join the points of one room by arcs, alternately on the upper and the lower page. These arcs are nested. Passage $e$ is one arc of height three on the front page, from its first room in block $2e$ to its second room in block $2e+1$. Nothing crosses. A room is now a chain of trees in which neighbours are joined by one step, so it is a tree. $\square$

The first two paragraphs work for every drawing without crossings. Three houses and three wells need only six points and nine arcs, which gives 129 legal poses.

## Plays are walks

The following holds for every sharp reading. The names are theorems in [StepGraphs](../../proofs/StepGraphs.lean).

* Every play traces a walk (`project`), and every walk is traced by a play between any two chosen poses at its ends (`lift`).
* From every pose of a room the player reaches every exit without leaving the room, and can cross the passage to the correct room (`exits`).
* A player gets from one room to another without entering a third exactly when the rooms are equal or joined by a passage (`neighbours`).
* Call two plays equivalent if inserting and deleting steps that are undone at once turns one into the other. Two plays with the same ends are equivalent exactly when their walks are, with passages in place of steps (`homotopy`).
* Between two chosen poses in rooms, every walk that never turns back in a passage is traced by exactly one play that never undoes the step before (`unique_play`).

*Proof.* Attach each corridor to the station at its first end. It hangs on one step there, so the result is a larger tree. The remaining steps pass the second ends of passages, and they spell the walk of a play. Cut the play there. Inside a tree, two plays with the same ends are equal once undone steps are deleted. $\square$

Lean proves the first four facts also for places with legal squares, if every legal square stays in one place and closed plays inside a place contract.

## What Lean checks

Lean checks the three theorems and the facts about plays for all finite graphs. The statements `one_maze_plain` and `three_mazes_plain` avoid the word reading, and `threshold` joins Theorems 1 and 2. Theorem 2 is stated for the third bar, and renaming the bars gives the other cases. The following stays outside.

* **Solid parts.** We assume three bars on perpendicular tracks and, for each pair, a thin peg of one bar in a groove of the other. The board needs a floor, because its $(n-1)(m-1)$ islands would fall out of an open window. Thickness, clearance and strength are not modelled.
* **Continuous motion.** Let the peg be a point and let each groove contain exactly the unit segments and unit squares whose corners are allowed pairs. Then a continuous position is legal exactly when all corners of the smallest whole-number box around it are legal, because this can be checked pair by pair. So a sharp machine is a graph of straight slots, one bar moves at a time, and shrinking the trees gives the map. This argument is written here only.
* **Size.** Neither machine is claimed to be small.

## Reproduce

~~~sh
python -B lab/three_mazes_lean.py 3 01 12 20
python -B lab/test_three_mazes_lean.py
~~~

The first command prints the board and the comb above. Give any other number of rooms and list of passages. The tests build both machines for 49 maps, among them five mutually joined rooms, the Petersen graph and 40 random maps with loops and repeated passages. They cut each machine at its single cells or front beams, flood the rest and compare the pieces with the map. They also list all plays of at most 150 steps without undone steps between two poses of the triangle machine and find a different walk for each. The [proof checker](../../lab/check_station.py) checks the Lean files.

## Limits and earlier work

It is classical that every graph can be drawn on three pages when edges may cross the line between the pages. The [Wikipedia article on book embeddings](https://en.wikipedia.org/wiki/Book_embedding) cites Atneosen in 1968 and Enomoto and Miyauchi in 1999 for this. Three joined rods in a hollow cube with mazes on its faces are Oskar van Deventer's puzzle from 1983. [Bose and coauthors](https://arxiv.org/pdf/1507.02355) study it and show that the three shadows of a closed curve cannot all be paths. We opened these two sources. Computing the positions of a mechanism from the positions of each pair of parts is known from Joskowicz and Sacks ([1991](https://doi.org/10.1016/0004-3702(91)90115-z), read from the abstract). The theorem here asks the reverse, which puzzles such pairs can make. We did not find a machine-checked theorem of this kind in a targeted search.

The [limit for one-dimensional guides](../universal/guide_limit.md) shows that pair rules cannot create higher holes. The machines here show that every finite graph does occur. The [shared plate](../universal/lane_plate.md) and [two loose parts](../universal/free_plate.md) realize command tables with solid parts under other assumptions.
