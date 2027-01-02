# The only way round is a knot

A cube maze has a single closed route. You steer three joined rods through three flat slots, one pair of coordinates per slot. No slot runs around a piece of wall. If you could draw the path of the joint in space, it would be a knotted curve that cannot be untied.

**Every knot and every link occurs in this way.** More generally take any finite graph drawn in space, with any knots and tangles, and draw every vertex out to a short segment. The result is the space of positions of a cube with [all three faces in one piece](hole_free.md), up to dead ends and a deformation of space.

## A trefoil

Mark a five by five table in column $i$ at the rows $i$ and $i+2$ modulo five.

~~~
row 4   . . X . X
row 3   . X . X .
row 2   X . X . .
row 1   . X . . X
row 0   X . . X .
~~~

Join the two marks of each column by a vertical line and the two marks of each row by a horizontal line. Let every vertical line pass over every horizontal line. The result is a trefoil. The cube for this table has $13\times19\times14$ positions, of which 640 are legal. Print its three faces with

~~~sh
python -B lab/hole_free.py trefoil
~~~

Remove dead ends from its position space and one loop remains. It is a trefoil.

## Why the picture is exact

Use the pocket cube of a table with $p$ columns and $q$ rows from [the construction](hole_free.md#the-pocket-cube). Its legal positions are points of space, and its steps are unit segments. Row $j$ lies in the plane $x=0$ and runs in direction y. Column $i$ lies in the plane $x=2p+2$ and runs in direction z. A strand for each pair runs between these planes.

**Theorem.** A deformation of space carries the position space, after removal of dead ends, to the following figure. Row $j$ is a segment at height $j$ in the plane $x=0$. Column $i$ is a segment at $y=i$ in the plane $x=1$. Every mark $(i,j)$ is a straight segment from row $j$ to column $i$.

*Proof.* Remove the strands of unmarked pairs, which are dead ends. In every plane with $x$ constant between 0 and $2p+2$ the strand $(i,j)$ has a value of $y$ given by tooth $i$ and a value of $z$ given by finger $j$. While a strand runs along a stretch of its tooth, let it advance slightly in x as well, so that each plane meets it in one point. Teeth never change their order in y, and fingers never change their order in z. So at each $x$ there are numbers $y_0<\dots<y_{p-1}$ and $z_0<\dots<z_{q-1}$, depending continuously on $x$, with strand $(i,j)$ at $(y_i,z_j)$. Move each $y_i$ linearly to $i$ and each $z_j$ linearly to $j$, and extend linearly between these values. The order is kept all the time, so this is a deformation of each plane through homeomorphisms, continuous in $x$. It straightens all strands at once. The stubs at the rows shrink into the rows, and the ends of rows and columns beyond their last marks are dead ends. $\square$

Seen from large $x$ the columns are in front of the rows. So the figure is the drawing in which vertical segments pass over horizontal ones.

**Every link has such a drawing.** Draw any diagram with horizontal and vertical segments. Where a horizontal segment passes over a vertical one, turn a small disc around the crossing by a quarter turn and let the four strands follow in a thin ring around it. They turn together and do not cross. In the disc the upper strand is now vertical. Redraw the ring with horizontal and vertical segments and shift segments until no two share a line. Every vertical segment is now a column, every horizontal one a row, and every corner a mark. For a graph in space, use a horizontal segment for every vertex and attach the edges to it. The same turn works. In the position space each vertex is then a segment, and shrinking it gives the graph.

These are the grid diagrams, or arc presentations, of knot theory. That every knot has one is [Proposition 1 of Henrich and Kauffman](https://arxiv.org/abs/1006.4176), who credit Dynnikov and use the same convention that vertical lines pass over. A knot with a $k\times k$ grid needs a cube with $2k+3$, $4k-1$ and $3k-1$ positions.

## Three shadows without holes

The pocket cube has one open room in its yz face, and its legal positions do not cover all of that room. Add two more lines of x. The first is open only at $y=2p$ and $z=0$. The second is open for all $y$ and $z$ of the room. The new positions form a full sheet on a stalk, which shrinks away. Now every open cell of every face is the shadow of a legal position, provided each row and column has a mark.

**Corollary.** Every finite graph is homotopy equivalent to a compact set in space whose three axis-parallel shadows are all contractible.

We do not know whether every graph itself, with no sheet added, can be placed in space with three contractible shadows. For $K_4$ the large part of the [corridor cube](hole_free_small.md#corridors-only) is such a placement, because its shadows are connected pieces of trees.

## Reproduce

~~~sh
python -B lab/test_hole_free.py
~~~

The [checker](../../lab/test_hole_free.py) builds five torus knots from tables with sides 2, 5, 7 and 9. It removes dead ends from the legal positions, walks the remaining loop and computes the determinant of the knot from the crossings of a generic shadow, in exact arithmetic. The results are 1, 3, 5, 7 and 3, as expected for the unknot, the trefoil and the torus knots $T(2,5)$, $T(2,7)$ and $T(3,4)$. It also checks the order of teeth and fingers in every line and, in thirty random cases, that shadows and faces agree after the sheet is added.

## Scope and prior work

The statement is about the set of positions of ideal rods. A player feels the knot only as a long route without shortcuts. We have not built one.

[Adam Goucher's trefoil and linked rings](https://cp4space.hatsya.com/2012/12/12/treefoil/) already have three tree shadows, inside a $9\times9\times9$ box for the trefoil. That is stronger than our result for this one knot, because its shadows contain no room. [Bose, De Carufel, Dobbins, Kim and Viglietta](https://arxiv.org/abs/1507.02355) survey the question of tree shadows and prove which combinations of paths are impossible. We opened both. [Kawamura (2011)](https://doi.org/10.1142/S0218216511008978) places every two-bridge torus knot and link with three tree shadows, which is stronger than our result for that family. We read only the abstract. A targeted search found no statement about all knots, and we claim no priority.
