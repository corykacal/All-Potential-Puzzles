# The smallest cubes that let you walk in a circle

Three joined rods move through three flat mazes, and no maze may contain a circle, because [its middle would fall out](hole_free.md). How small can the cube be if the rods together can still go round?

**The smallest box with a loop has $2\times3\times3$ positions, every box with a loop has room for it, and its faces are unique up to symmetry.** Two independent loops need $2\times3\times5$ or $3\times4\times4$. The complete graph $K_4$ and the first nonplanar graph both need a box of 50 positions, and $2\times5\times5$ suffices for each. If the mazes may contain no open two by two room, $K_4$ still exists, in a box of $13\times11\times13$.

| Wanted map | Smallest box | Legal positions | Status of the lower bound |
| --- | --- | ---: | --- |
| One loop | $2\times3\times3$ | 12 | proved |
| Two loops, three routes between two places | $2\times3\times5$ and $3\times4\times4$ | 19 and 21 | proved for two positions of x, computed for $3\times3\times4$ |
| $K_4$ | volume 50, $2\times5\times5$ | 26 | proved for two positions of x, computed for the other boxes |
| $K_{3,3}$, or any nonplanar map | volume 50, $2\times5\times5$ | 30 | the same |

The ring cube is drawn in [the main note](hole_free.md#a-ring-to-cut-today). The next cube has two loops. Start at $(0,1,1)$ and reach $(2,1,1)$. There are exactly three routes, without a dead end, and together they use all twenty-one legal positions.

~~~
x down, y right     x down, z right     y down, z right
oooo                oooo                #ooo
#ooo                #ooo                oo#o
oooo                oooo                o###
                                        oo##
~~~

## What is counted

A position $(x,y,z)$ is legal when its three shadows are open cells. Steps change one coordinate by one, and $|P|$ is the union of all unit cubes, squares and edges with legal corners. For the lower bounds a face is called **hole-free** if every closed cell reaches the rim through closed cells sharing sides or corners. This is the weakest reasonable rule, so the bounds also hold when walls must share sides. All cubes in the table satisfy the strong rule. Loops are counted by the rank of the first homology of one connected part of $|P|$. A box $a\times b\times c$ gives the numbers of positions of the three coordinates.

## Two positions of x

**Theorem.** If x has two positions and y, z have $b$ and $c$, then hole-free faces allow at most
$$\Big\lfloor\frac{b-1}2\Big\rfloor\Big\lfloor\frac{c-1}2\Big\rfloor$$
independent loops, even when all parts are counted together. Two combs attain this for all $b,c$.

*Proof.* Let $\alpha(y)$ and $\beta(z)$ be the sets of $x\in\{0,1\}$ open with $y$ in the xy face and with $z$ in the xz face. The layers $x=0$ and $x=1$ are two flat complexes joined along their common part. So $|P|$ is homotopy equivalent to their union $K$ in the yz plane, and the number of loops is the number of bounded gaps of $K$. Since the yz face has no hole, every gap lies inside its open region.

Every gap contains a missing lattice point. Suppose first that $(y,z)$ and $(y+1,z)$ are present and the edge between them is missing. Then $\alpha(y)\cap\beta(z)$ and $\alpha(y+1)\cap\beta(z)$ are nonempty, while $\alpha(y)\cap\alpha(y+1)\cap\beta(z)$ is empty. This forces $\alpha(y)$ and $\alpha(y+1)$ to be $\{0\}$ and $\{1\}$ in some order. So no edge at all joins these two lines, and the strip between them belongs to the outside. The same holds with y and z exchanged. Hence a gap without a missing lattice point would consist of empty squares with all four sides present. Then $A=\alpha(y)\cap\alpha(y+1)$ meets $\beta(z)$ and $\beta(z+1)$. The square is empty, so $A$ and $B=\beta(z)\cap\beta(z+1)$ are disjoint and nonempty, say $A=\{0\}$. But then $0$ lies in $\beta(z)$ and $\beta(z+1)$, hence in $B$. This is a contradiction.

A missing point on the border belongs to the outside. Missing points that are neighbors, even diagonally, lie in one gap. Cut the $(b-2)(c-2)$ interior points into blocks of at most two by two. Each block meets at most one gap in a missing point, which gives the bound. In [two combs](hole_free.md#a-ring-to-cut-today) the points with both $y$ and $z$ odd are missing and everything around them is present. $\square$

A box with one position in some direction is flat and has no loop, and $2\times2\times c$ has none by the theorem. So a loop needs sides at least 2, 3 and 3.

**The ring cube is unique.** In $2\times3\times3$ the gap contains only the point $(1,1)$. So $\alpha(1)=\{t\}$ and $\beta(1)=\{s\}$ with $s\ne t$. All sides of the square ring around the gap are present. The side from $(0,0)$ to $(1,0)$ needs $t$ in $\alpha(0)$ and $\beta(0)$, and the side from $(0,0)$ to $(0,1)$ needs $s$ in both. In the same way $\alpha(2)$ and $\beta(2)$ are full. The yz face contains the ring and has no hole, so it is fully open. The choice of $t$ is a reflection in x.

**No $K_4$ in $2\times3\times c$.** Each gap contains a point $(1,z)$. Here $\alpha(1)$ and $\beta(z)$ are single and different, and $(0,z)$ and $(2,z)$ are present. So the layer with this $z$ has just two legal positions, each with at most two neighbors. Cut the box at the layers of all gaps. Suppose a part of $|P|$ collapses to a subdivided $K_4$. No branch point lies in a cutting layer. If a cutting layer had branch points on both sides, at least three routes would pass through it, which is impossible. So all four branch points lie in one slab between such layers. The slab touches at most four positions of these layers, and a route that leaves must come back, so at most two of the six routes leave. The other four contain a loop inside the slab. There is no gap in the slab, so the loop is contractible, although $|P|$ collapses to a graph that contains it. This is a contradiction. $\square$

## Three and four positions of x

The remaining small boxes were decided by a sweep over **all** triples of hole-free faces in which every layer of constant x is joined to the next by a step. Each connected part of a position space fills such a box. For each yz face up to symmetry the program moves along x. It remembers which y and z are open at the current x, how the pieces of the current layer are joined through earlier layers, and whether a piece of wall still waits to reach the rim. It keeps the largest number of loops for each such state. The maxima are as follows.

| y and z positions | $x=2$ | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $2\times2$ | 0 | 0 | 0 | 0 | 0 | 0 |
| $2\times3$ | 0 | 1 | 1 | 2 | 2 | 3 |
| $3\times3$ | 1 | 1 | 1 | 2 | 2 | |
| $3\times4$ | 1 | 1 | 2 | | | |

So two loops need a box that contains $2\times3\times5$ or $3\times4\times4$. Below volume 50 the only boxes with three loops are $2\times3\times7$ and $2\times3\times8$, and they contain no $K_4$. Four loops do not occur below 50. A nonplanar graph contains a subdivision of $K_5$ or $K_{3,3}$, by Kuratowski's theorem, and so has at least four.

A second enumeration, which is not part of the checker, listed all connected hole-free faces and tested every triple in the boxes $3\times3\times3$, $3\times3\times4$, $3\times3\times5$ and $3\times4\times4$. It gave the same maxima. Up to symmetries of the yz face it found 22 examples in $3\times4\times4$ with two loops, and each is three routes between two places.

## Corridors only

A face may be hole-free and still contain a room, which is an open two by two block. If every face consists of corridors only, each connected face is a tree in the strict sense. Then loops need more space. The same sweep shows that no cube with $3\times3$ positions of y and z and up to nine of x has a loop, and none with $3\times4$ and up to eight.

There is one in $5\times5\times5$. Use the same face three times, as xy, yz and zx.

~~~
o#ooo
o###o
ooooo
o###o
ooo#o
~~~

Forty-eight legal positions form a single ring, and three more are isolated. John Rickard's cycle has this size. We found ours by a search over faces that are used three times and have not compared the two step by step. Turned copies of this ring can be glued together. Two copies give three corridor faces in a $7\times9\times9$ box with three routes between two places. **Three copies give the complete graph $K_4$.** Its box has $13\times11\times13$ positions.

~~~
x down, y right   x down, z right   y down, z right
######o#ooo       ####ooooo####     ####o###ooooo
######o###o       ######o#o####     ####o#######o
##o#ooooooo       ooooo#o#o####     o#ooo#######o
##o###o###o       ##o#o#o######     o###o#######o
o#ooooooo#o       o#o#ooooooooo     ooooooooooooo
o#o###o#o##       o#o#####o###o     o###o#######o
o#ooo#o#o##       ooooo###o###o     ooo#o#ooo###o
o#######o##       ########o###o     ####o###o###o
ooooooooo##       ####o###o###o     ####ooooo###o
o#######o##       ####o###o####     ####o###o####
o#######o##       ####o###o####     ####ooo#o####
o#######o##       ####o###o####
ooooo###o##       ####ooooooooo
~~~

One part has 192 legal positions. Remove its dead ends and it is $K_4$ with subdivided edges. Fourteen more positions are isolated. The third copy joins an inner place of one route of the two-copy cube to an inner place of another. We do not claim that the box is the smallest, and we do not know whether every finite graph has corridor-only faces.

## Reproduce

~~~sh
python -B lab/test_hole_free_small.py
python -B lab/test_hole_free_small.py census
~~~

The first command takes about ten seconds and covers everything except the last line of the table and the $3\times4$ corridor search. The second adds these and takes about four minutes. Random cubes, the bound for two positions, and the uniqueness of the ring cube are also tested directly.

## Scope and prior work

The sizes count positions, not cells of the faces or lengths of routes. We have not searched for the smallest box for $K_5$, where the construction gives $2\times7\times7$, or for larger graphs. Nothing was printed.

[A page of animations](https://tartarus.org/~simon/z3cycles/) shows Rickard's cycle, which it calls minimal, and an asymmetric one by Dan Simms. [Adam Goucher](https://cp4space.hatsya.com/2012/12/12/treefoil/) gives the length 24 for Rickard's cycle, which is 48 of our half steps. The general question is in [Bose and coauthors](https://arxiv.org/abs/1507.02355). We opened these pages. None of them treats faces with rooms, several loops or smallest boxes for graphs.
