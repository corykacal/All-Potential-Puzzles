# Mazes that do not fall apart

Three rods joined at one point slide inside a box. Each rod pokes through a flat maze cut in the faces of the box. This is the mechanism of Oskar van Deventer's cube maze. A slot cut **through** a thin face must never run around a piece of wall, because that piece would drop out. So each face has to be a tree of corridors and rooms. Can the three rods together still go around in circles?

**Every finite graph is the map of moves of such a cube with all three faces in one piece.** For a simple graph with $n$ vertices the three coordinates need $2n+3$, $4n-1$ and $3n-1$ positions. Two of the faces depend only on $n$. The third is a table with one pocket for each edge.

## A ring to cut today

Cut the first two drawings as slots (o) in a plate (#). The rim around every drawing is solid. The third face is one open square.

~~~
x down, y right     x down, z right     y down, z right
ooo                 o#o                 ooo
o#o                 ooo                 ooo
                                        ooo
~~~

Start at $x=y=z=0$. Move two steps in y, one in x, two in z and one back in x. Then undo the y moves, take x forward, undo the z moves and take x back. After these twelve steps you are home and have visited every legal position once. You never turned around, although no face contains a circle. This is the [smallest cube with a loop](hole_free_small.md).

Longer combs solve a classic. Use five positions of y and z and the lines `ooooo` and `o#o#o`. Three rows at $x=0$ then meet three columns at $x=1$ in nine single steps, so three houses are joined to three wells. No drawing in the plane does this without a crossing, yet all three faces are flat and in one piece. Cutting a staircase from one corner of the third face gives every complete graph $K_n$ with $2\times(2n-3)\times(2n-3)$ positions.

## The model

The faces are sets $R_{xy},R_{xz},R_{yz}$ of open cells. A position $(x,y,z)$ is **legal** when its three shadows are open, and a step changes one coordinate by one. Let $P$ be the set of legal positions and $|P|$ the union of all unit cubes, squares and edges whose corners are all legal. Rods are straight, rigid and thinner than a cell.

A face is **in one piece** when its open region is connected and every closed cell can reach the rim through closed cells that share sides. In particular the open region has no holes.

The cube **realizes** a graph $G$ when there are disjoint connected sets of positions, called stations, one for each vertex, such that the remaining positions split into connected corridors, one for each edge, each touching exactly the stations at its ends, and $|P|$ collapses to $G$ in this way. Every position of a station then has access to all its exits. In the combs above an edge is one bare step. Repeat the line `o#o#o` once in both drawings and every corridor gets a position of its own.

## The pocket cube

Take a table with $p$ columns, $q$ rows and any set $M$ of marked entries $(i,j)$, where $0\le i<p$ and $0\le j<q$.

**Theorem.** A cube with $2p+3$, $4p-1$ and $3q-1$ positions, all faces in one piece, realizes the graph that has one vertex for every row and column and one edge for every mark.

Put $e_i=2p+1-2i$, so that $e_0>e_1>\dots>e_{p-1}=3$.

* **xy face.** Line $x=0$ is open for $0\le y\le2p-2$. In each line $x\ge1$ **tooth** $i$ is open at $y=2i$ if $x<e_i$, for $2i\le y\le2i+2p$ if $x=e_i$, and at $y=2i+2p$ if $x>e_i$.
* **xz face.** **Finger** $j$ is open at $z=3j,3j+1$ if $x\in\{0,2\}$, at $z=3j+1$ if $x=1$, and at $z=3j$ if $3\le x\le2p+1$. Line $x=2p+2$ is open for $0\le z\le3q-3$.
* **yz face.** For $y<2p$ each lane $z=3j$ is open, together with the **pocket** $(2i,3j+1)$ for each mark. For $2p\le y\le4p-2$ the whole room $0\le z\le3q-3$ is open.

Here are the faces for $p=q=2$ with three marks. The pocket of the unmarked pair would be at the star.

~~~
x down, y right     x down, z right     y down, z right
ooo####             oo#oo               oo#oo
o#o####             #o##o               o##o#
o#o####             oo#oo               o*#oo
o#ooooo             o##o#               o##o#
o#####o             o##o#               oooo#
ooooo#o             o##o#               oooo#
####o#o             oooo#               oooo#
~~~

**The faces are in one piece.** Let $i<i'$. In two equal or adjacent lines $x\ge1$ every open cell of tooth $i$ has smaller $y$ than every open cell of tooth $i'$, because tooth $i'$ moves over first. The extreme values compared are all even, so a wall cell lies between the teeth, and the wall between them runs to the rim at the last line. Closed cells outside the outer teeth reach the rim along their own line. The xy face is a bar with $p$ disjoint paths attached. In the xz face the lines $z=3j+2$ are closed up to the rim at $x=0$, and every other closed cell touches one of them or the rim. This face is a bar with $q$ paths attached. In the yz face the lines $z=3j+2$ are closed from the rim at $y=0$ to the room, and every other closed cell touches one of them or the rim. The open region is a rectangle with $q$ lanes attached.

**The positions form the table.** Consider $1\le x\le2p+1$. Then $y$ belongs to one tooth $i$ and $z$ to one finger $j$. A step inside this range cannot change them, because teeth never touch and neither do fingers. So these positions split into **strands** $(i,j)$. Strand $(i,j)$ is the path

$$(1,2i,3j{+}1),\ (2,2i,3j{+}1),\ (2,2i,3j),\ \dots,\ (e_i,2i,3j),\ \dots,\ (e_i,2i{+}2p,3j),\ \dots,\ (2p{+}1,2i{+}2p,3j).$$

Its first two positions lie over the pocket and are legal exactly for marked pairs. All the others lie over a lane or the room and are always legal.

At $x=0$ row $j$ consists of the positions $(0,y,3j)$ with $0\le y\le2p-2$ and a stub $(0,2i,3j+1)$ for every mark. At $x=2p+2$ column $i$ consists of the positions $(2p+2,2i+2p,z)$ with $0\le z\le3q-3$. Rows do not touch each other, nor do columns. Strand $(i,j)$ meets column $i$ in one step at its end. It meets row $j$ in one step at its first position if the pair is marked, and not at all otherwise.

Rows, columns and strands are trees, so there is no square of legal positions, and $|P|$ is a graph. Let the position $(1,2i,3j+1)$ be the corridor of the mark $(i,j)$. Row $j$ is a station, and so is column $i$ with the rest of its strands. Unmarked strands are dead ends of their column. $\square$

Counting gives $4p^2q+5pq-2p-q+3|M|$ legal positions.

**Every graph.** Put a new vertex in the middle of every parallel edge after the second, and replace every loop by two edges to a new vertex. Use one column and one row per vertex. The marks $(v,v)$ join them into one station. Mark $(u,v)$ for an edge with $u<v$, and $(v,u)$ for a second parallel edge. A new vertex and its two corridors form one corridor.

It is enough to give columns to the $p$ vertices of a vertex cover and rows to all $n$ vertices. The Petersen graph then needs $15\times23\times29$ positions. A second design, in which the lanes enter a central room from both sides, needs only $2\lceil p/2\rceil+4$ positions of x. It is in the [constructor](../../lab/hole_free.py) and the checker covers it.

## What the attached walls cost

If loose walls are allowed, three positions of x suffice. Let $y$ and $z$ have $3p-1$ and $3q-1$ positions. Modulo three, open all $y$ at $x=0$, only $y\equiv1$ at $x=1$, and $y\equiv0,1$ at $x=2$. Open $z$ in the same way with the order of x reversed. Close the cell $(3i+1,3j+1)$ of the yz face for each unmarked pair. Rows and columns are strips of width two and each mark is a passage at $x=1$. The closed cells are islands, except along the last row and column.

For a simple graph with $n$ vertices the three faces together have $9n^2+12n-5$ cells in that version and $26n^2+10n-5$ in the pocket cube. The travel of x grows from a constant to $2n+3$. We do not know whether it has to grow. With at most $n-1$ [hidden sliders](hole_free_bars.md#how-many-sliders) three positions of x are enough again.

The quadratic area is necessary. Among graphs with $n$ vertices and $m=\lfloor\frac19\binom n2\rfloor$ edges, all but a vanishing fraction need at least $(\frac12\log_2\frac98-o(1))n^2\approx0.085\,n^2$ cells in every cube without a legal square, loose walls included. To see this, remove the dead ends from one part of $|P|$. A graph of minimum degree three is recovered by choosing which of at most $3(m-n)$ routes between branch points lie inside stations. So $S$ cells give at most $2^{S+3(m-n)}$ graphs up to a factor polynomial in $S$. There are at least $\binom{\binom n2}{m}/n!$ graphs. The bound follows by taking logarithms, and the density $\frac19$ makes it largest.

## Nothing but graphs

**If just one face has no hole, $|P|$ is homotopy equivalent to a graph.** Say it is the yz face. Each layer of constant $x$ is the intersection of that face with full rectangles, and so is the set of steps to the next layer. Each part of such an intersection is contractible, since a loop in it bounds only cells that belong to both. Shrinking all parts gives a graph. So three bars with attached walls give exactly the graphs, and [more bars](hole_free_bars.md) give more. The loops themselves may be [knotted in any way](knot_cube.md).

## Other ways to hold an island

* **A thin wall across one corridor cell** closes that cell for every value of the third coordinate, so three rods cannot use it as a bridge. [One hidden slider](hole_free_bars.md) with two positions repairs this exactly.
* **A post between two opposite faces** is hit by the other two rods.
* **A floor, a clear plate or an arch over the slot** must stay clear of the rod tip. The tip moves in and out with the third coordinate. If that travel is $T$, a groove needs depth at least $T/2$ to keep one end of the rod engaged at all times and at least $T$ for both ends. An opaque floor hides the tip. A clear plate keeps the view, but the rods can no longer stick out as handles.

With faces in one piece the rods may pass right through, and the player sees every wall and every tip. The price is long fingers of wall held at one end. Nothing has been printed, and we have not tested how far such fingers bend.

## Reproduce

~~~sh
python -B lab/hole_free.py petersen
python -B lab/test_hole_free.py
~~~

The [checker](../../lab/test_hole_free.py) reads only the printed drawings. It floods walls from the rim, counts holes by Euler characteristic, lists all legal positions, and verifies stations, corridors and the absence of squares. It covers every table with at most six entries and sides up to three, random tables up to $6\times6$, random graphs with loops and parallel edges, $K_5$, $K_{3,3}$ and the Petersen graph, in both designs.

## Scope and prior work

The theorem concerns ideal rods and exact cells. It does not claim that the sizes are minimal. The third face contains one open room. The complete graph $K_4$ also has three faces made only of [corridors](hole_free_small.md#corridors-only), and we do not know whether every graph does.

[Bose, De Carufel, Dobbins, Kim and Viglietta](https://arxiv.org/abs/1507.02355) describe the cube and observe that its mazes cannot contain cycles. They report the closed curve with three tree shadows found by John R. Rickard, prove that the three shadows cannot all be paths, and build spheres with contractible shadows. We opened this paper. A targeted search found no treatment of general graphs, and we make no claim of priority.
