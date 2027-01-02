# What two dials can do that two sliders cannot

**Seven rooms, and from every room you can go straight to each of the other six. No machine whose state is two sliding parts can play this, whatever its rules are and however its window is labeled. Two dials play it with four clicks on one and six on the other.**

Two sliders have a rectangle of joint positions. A slider and a dial have a ring. Two dials have a torus, the surface of a doughnut. Rules between the parts block some joint positions. So the question "what can the machine be" becomes "what can be drawn on this surface".

| Freedom of the machine | Joint positions | One place for each name | Names may repeat in the window | Largest puzzle with every two rooms joined |
|---|---|---|---|---|
| one slider, or one screw | a line | paths | paths | 2 rooms |
| one dial | a circle | paths and single cycles | paths and single cycles | 3 rooms |
| two sliders, a slider and a dial, or a ring that slides and turns on a post | a rectangle or a ring | exactly the planar graphs | exactly the graphs with a finite planar emulator | 4 rooms, with repeats 6 |
| two dials | a torus | exactly the graphs that fit on a torus | exactly the graphs with a finite emulator on a torus | 7 rooms, also with repeats |
| three freedoms or more | | every graph | every graph | no limit |

## Status

| Result | Status |
|---|---|
| Seven rooms are impossible for two sliders and for a dial and a slider, on click tables of every size, with every rule and every window | lean, `seven_rooms_need_two_dials` |
| Two dials with four and six clicks play seven rooms, with one place for each name | lean, `seven_rooms_on_two_dials` |
| Eight rooms are impossible for two dials in the same sense | lean, `eight_rooms_need_more` |
| The same for every puzzle in which each position has at least six, or seven, neighbors | lean, `no_slider_machine`, `no_two_part_machine` |
| Two sliders play four rooms, and six rooms with a window that repeats names | lean, `four_rooms_on_two_sliders`, `six_rooms_on_two_sliders` |
| Theorem 1, one place for each name, any rules at all | written |
| Theorem 2, the window and emulators, any rules with finitely many places | written |
| Theorem 3, the six joints | written |
| Theorem 4, two solid shafts for any table | written |
| The sizes of the smallest tables | computed |

Lean: `proofs/TwoDials.lean`. Program: `lab/two_dials.py` with `lab/test_two_dials.py`.

## Unfinished

The main statement is finished. Three things are left.

* **From solids to tables in Lean.** That two shafts with fingers give any click table, and that motions round to single steps, is a written proof (Theorem 4). Next step: state the blocked angles of one pair of fingers as an interval condition and repeat the rounding of `proofs/GridMotion.lean` on a circle.
* **Theorem 1 in Lean.** The Lean file counts touching pairs. It does not build a drawing of the graph on the torus. Next step: show that a click table with one place for each name is a minor of the torus grid, which is a matter of definitions, and keep the topology in the written proof.
* **The smallest window table for six rooms on two sliders.** The 6 by 8 table works. No lower bound is proved.

## Words

**Joint position.** One position for each part. The set of all of them is called $S$. Here $S$ is a closed rectangle, a closed ring (slider and dial), or a torus.

**Rules and window.** A rule forbids joint positions. What is left is the legal set $P$. It may be any subset of $S$. A window shows a name at every legal position. The same name may appear at many positions.

**Play.** A continuous motion inside $P$ along which the name changes only finitely often.

**Place.** All legal positions with one name that can be reached from each other without a change of the name. Two places **touch** if some play goes from one directly to the other.

**The machine plays a graph.** The graph $G$ is finite and connected and has no loops and no double edges. Its vertices are the names. The machine with a given start plays $G$ if after every play both of these hold.

1. The name only changes along edges of $G$.
2. For every edge from the present name to a name $w$, the player can go on without any other change of name until the name becomes $w$.

**One place for each name** means that the positions with one name that can be reached form a single place.

Condition 2 is the sentence "every legal move of the puzzle is available after every play".

## Theorem 1. One place for each name

*Two dials play $G$ with one place for each name exactly when $G$ can be drawn on a torus without crossings. Two sliders, one slider and one dial, and one ring that slides and turns on a post play exactly the planar graphs in this way.*

Nothing is assumed about the rules. They need not be polygons and the legal set need not be open or closed.

**From a machine to a drawing.** Let $R_1,\dots,R_n$ be the places. They are disjoint and path connected. Let $E$ be the finite set of touching pairs. We show that the graph of touching pairs can be drawn on $S$. This is true for any number of disjoint path connected subsets of any compact surface.

1. Pick a point $p_i$ in each $R_i$. For a touching pair $e=\{i,j\}$ there is a path $\gamma_e$ from $p_i$ to $p_j$ that changes its name once, at a time $t$. The point $x_e=\gamma_e(t)$ belongs to one of the two places. Call this place the owner and let it be $R_i$. Then $\gamma_e$ is in $R_i$ up to and including time $t$ and in $R_j$ after $t$.
2. Choose a small $\eta>0$. The **gap** of $e$ is the piece of $\gamma_e$ from time $t$ to time $t+\eta$. Except for its first point $x_e$ it lies in $R_j$. Let $K_i$ be the union of all pieces of these paths inside $R_i$ that are not in a gap, with the points $x_e$ that $R_i$ owns. Each $K_i$ is compact and connected, and $K_1,\dots,K_n$ are disjoint.
3. Two gaps meet at most in a common first point. If their first points differ, a small $\eta$ makes them disjoint, since each gap is close to its first point. If their first points agree, both have the same owner and the rest of the gaps lies in two different places. A gap of $\{i,j\}$ misses every other $K_k$, since it lies in $R_i\cup R_j$.
4. Replace each gap by a simple arc inside it that runs from $x_e$ to the first point where it meets $K_j$. The arc meets $K_i$ only in $x_e$.
5. Now everything is compact. Choose disjoint thin connected neighborhoods $N_i$ of the $K_i$ with polygonal boundary, so thin that the parts of the arcs outside all $N_i$ are disjoint arcs, one for each touching pair, from $N_i$ to $N_j$. Inside $N_i$ join one interior point to the ends of these arcs by simple arcs that meet only in the interior point. This is possible in every connected surface with boundary, because it can be cut open to a disc without touching the chosen boundary points. The result is a drawing without crossings.

A rectangle and a ring are parts of the plane, so there the graph is planar. By conditions 1 and 2 the touching pairs of reached places are exactly the edges of $G$.

**From a drawing to a machine.** Take a drawing by polygonal lines. Let the legal set be a small disc around each vertex and a thin strip along each edge. Give each half of a strip the name of its vertex. Then all conditions hold. ∎

*A second proof.* Draw the edge $\{i,j\}$ inside $R_i\cup R_j$. Two edges without a common end then lie in disjoint compact sets, and a small change makes them polygonal. The strong Hanani and Tutte theorem says that a graph that can be drawn so that edges without a common end never cross, or cross evenly, can be drawn without crossings. It is classical for the plane and was proved for the torus by [Fulek, Pelsmajer and Schaefer](https://arxiv.org/abs/2009.01683). It fails on some surfaces of higher genus, while the proof above works on all of them.

**Click tables.** Let one part have $A$ clicks and the other $B$, and let one move turn one part by one click. If blocked clicks and blocked single steps are both allowed, two dials play $G$ with one place for each name exactly when $G$ is a minor of the torus grid $C_A\times C_B$. Two sliders do so exactly when $G$ is a minor of the flat grid. This is the definition of a minor: disjoint connected sets of cells, one for each vertex, with a step for each edge.

## Theorem 2. The window

A finite graph $H$ with a map onto $G$ is an **emulator** of $G$ if neighbors go to neighbors and the neighbors of each vertex $x$ of $H$ go onto all neighbors of its image. If they go there one to one, $H$ is a **cover**.

*Suppose that only finitely many places can be reached. Two sliders, a slider and a dial, or a ring on a post play $G$ exactly when $G$ has a finite planar emulator. Two dials play $G$ exactly when $G$ has a finite emulator that fits on a torus. The machine gives a cover exactly when each reached place touches only one place of each neighboring name.*

*Proof.* Let $H$ be the graph of touching pairs of reached places. By the first half of the proof of Theorem 1 it can be drawn on $S$. Send each place to its name. Two different places with the same name never touch, since they would be one place. By condition 1 neighbors go to neighbors. Take a reached place $R$ with name $v$ and an edge $vw$. By condition 2 the player can go from $R$ directly to a place with name $w$. So the neighbors of $R$ go onto the neighbors of $v$. For the converse take a drawing of a connected component of $H$ and build the machine of Theorem 1 for it. Show at each place the name of its image. ∎

Condition 2 alone gives an emulator and not a cover. A place may touch two places with the same name. The difference is real. [Rieck and Yamashita](https://arxiv.org/abs/0812.3700) found planar emulators of two graphs that have no planar cover or are not known to have one. Negami's conjecture says that the graphs with a finite planar cover are those that fit on the projective plane. It is open. So no complete list of the puzzles that two sliders can play with a window is known.

**How finiteness can fail.** Cut the plane into hexagons and name them periodically with seven names, so that each hexagon has six neighbors with the six other names. This is the seven-color map of the torus, unrolled. Squeeze the plane into an open square. Now two sliders with the single rule "keep off the frame" play the seven rooms after all. The windows get finer without end toward the frame. So some condition is necessary. It is enough that the parts click, or that rules and names are given by finitely many polygons, or that every place contains a disc of one fixed size.

**Corollary 1. Seven rooms.** *Let finitely many places be reached. With two sliders or a slider and a dial some reached place touches at most five others. So they never play a graph in which every vertex has at least six neighbors, such as seven rooms joined two by two.*

*Proof.* The graph $H$ is finite, planar and without loops or double edges. With at least three vertices it has at most $3|H|-6$ edges, so some vertex has at most five neighbors. In an emulator of $G$ the vertex above $v$ has at least as many neighbors as $v$. ∎

**Corollary 2. Eight rooms.** *With two dials some reached place touches at most six others. So eight rooms joined two by two are impossible, with any window.* On a torus a graph without loops and double edges has at most $3|H|$ edges. ∎

For click tables both corollaries are in Lean, with a proof that needs no drawing. It counts pieces of the grid that are cut out by trees inside the places and one door for each touching pair. Every piece has at least three doors on its boundary and every door lies on at most two pieces.

**Corollary 3. Two groups.** *If $G$ has no triangle, two sliders need a vertex with at most three neighbors, and two dials a vertex with at most four.* An emulator of a graph without triangles has no triangles, because a triangle goes to three joined vertices. Planar graphs without triangles have at most $2|H|-4$ edges, on the torus at most $2|H|$. So eight places in two groups of four, each joined to all four of the other group, also separate two dials from two sliders. This graph fits on a torus.

**Seven is the right number.** Two sliders with a window do play six rooms joined two by two. The twelve corners of the icosahedron form a planar graph, and opposite corners get the same name. Then each corner touches one corner of each other name. So for complete graphs the limits are four rooms for two sliders with one place for each name, six with a window, and seven for two dials with and without a window.

**What the window adds for two dials.** Every finite cover of a torus is a torus, and the Klein bottle has the torus as a double cover. So two dials with a window play every graph that fits on a torus, a projective plane or a Klein bottle. No list of all of them is known here.

## Theorem 3. The six joints

Six kinds of joint hold one solid on another along a whole surface: slide, turn, screw, ring on a post (cylinder joint), flat contact on a table, and ball joint. Let one moving part be held by one of them, with fixed obstacles around it and a window that may repeat names. "Plays" is meant as above, with finitely many reached places.

| Joint | Joint positions | Puzzles it plays | Are they built from solids? |
|---|---|---|---|
| slide with end stops | interval | exactly the paths | yes, a marked bar without any obstacle |
| screw with end stops | interval, since the angle fixes the height | exactly the paths | yes |
| turn | circle | exactly the paths and single cycles | yes, a marked dial without any obstacle |
| ring that slides and turns on a post | interval times circle | one place for each name: exactly the planar graphs. With repeats: exactly the graphs with a finite planar emulator | yes, one peg inside the ring and a maze cut into the post |
| flat contact: slide and turn on a table | plane times circle | every finite graph | yes, a plate with three pegs in three small flat mazes |
| ball joint | all rotations | every finite graph | yes, a ball with three pegs in three small mazes |

*Slide, screw, turn.* A place is an interval and touches at most one place at each end. On a line there is no cycle. So the graph $H$ of reached places is a path or, on a circle, a path or a single cycle. If $H$ is an emulator of $G$, then no vertex of $G$ has more than two neighbors. So $G$ is a path or a cycle. A path cannot be an emulator of a cycle, because its end has only one neighbor. Names printed on the bar or dial give all of these. ∎

*Ring on a post.* Theorems 1 and 2. The peg is a point that moves on the unrolled surface of the post. ∎

*Flat contact and ball joint.* By `one_maze` (proofs/OneMaze.lean) every finite graph is played by three bars $a_1,a_2,a_3$ with whole-number places, one step of one bar at a time, where each rule concerns two of the bars. All stations and corridors lie in a finite box, and we block everything outside. So it is enough to build three coordinates with any given rules on pairs.

**The plate.** Put three pegs under a plate at the corners $p_1,p_2,p_3$ of a triangle, all at distance about $L$ from the origin. Shift the plate by $c$ and turn it by a small angle $t$. Peg $i$ moves by $c+tJp_i$ up to an error of at most $|p_i|t^2/2$. Here $J$ is the quarter turn. Define three numbers by $t=t_1+t_2+t_3$ and $c=-J(t_1p_1+t_2p_2+t_3p_3)$. Since the three corners do not lie on a line, they are determined by $c$ and $t$. To first order $t_i$ is the angle of a turn around $p_i$, and such a turn leaves peg $i$ where it is. So, up to the error above, peg $i$ moves by
$$\sum_{j\ne i}t_j\,J(p_i-p_j),$$
which depends only on the other two numbers, and the two vectors in this sum are independent. **So each peg sees exactly two of three independent coordinates.** Around peg $i$ cut a small maze into the table on the slanted grid with these two directions. It blocks the cells of the pairs $(t_j,t_k)$ that the rule forbids, and all cells outside the finite range.

Let one step of each coordinate be $t_j=1/L$. Then the cells keep a fixed size while $L$ grows. The mazes keep each peg within a fixed distance $D$ of its start. So the plate turns by at most a constant times $D/L$, and the error is at most a constant times $D^2/L$. Take $L$ so large that the error is less than $\delta$, and let the walls and the pegs be such that the center of peg $i$ is blocked exactly in the $\varepsilon$-neighborhood of the closed blocked cells. Here $\delta<\varepsilon$ and $\varepsilon+\delta$ is less than half the width of a cell.

* *Every step can be made.* On the straight motion between two neighboring legal whole positions the pegs stay half a cell away from every blocked cell, up to $\delta$. So they are free.
* *Nothing else can happen.* At a free pose round $(t_1,t_2,t_3)$ to a nearest whole position. If the rounding is not unique, take all of them. They form a box of two, four or eight neighboring positions. Each of their pairs is the pair of a closed cell that contains the point $(t_j,t_k)$. That cell is not blocked, since otherwise the peg would be within $\delta<\varepsilon$ of it. So all these positions are legal. During a motion the set of nearest positions changes only by growing at some moments and shrinking after them. So the whole positions along the motion are joined by single legal steps.

So the plate reaches from one whole position to another exactly when the three bars do, through the same sequence of stations and corridors. ∎

**The ball.** Let three pegs stick out of the ball in directions $p_1,p_2,p_3$ that do not lie in a plane. A small rotation with vector $\omega=t_1p_1+t_2p_2+t_3p_3$ moves peg $i$ by $\omega\times p_i$ up to an error of at most $|\omega|^2/2$. The turn around peg $i$ itself drops out. So peg $i$ again sees only the other two numbers. Engrave three small mazes in a shell around the ball. With mazes of size $s$ the error is of order $s^2$ and the cells are of order $s$, so small mazes work. The rest is the same. Directions at right angles give square mazes. ∎

So turning is not needed for its own sake here. Three freedoms in one solid are three coordinates, and three pegs read them in pairs.

**Several parts.** Add the freedoms of all joints.

* *Total one.* Paths, and single cycles for a dial.
* *Total two.* Either one ring on a post, or two parts with one freedom each. A screw counts like a slider. So the joint positions form a rectangle, a ring or a torus, and a torus occurs only for two dials. Theorems 1 and 2 give the complete answer.
* *Total three or more.* Every finite graph. If any set of joint positions may be blocked this is clear, since every graph can be drawn in a box of dimension three and thickened. Solids are known to produce the needed rules in these cases: three sliders with rules on pairs (`one_maze`, `whole_faces`), one plate, one ball, three parallel dials, and a ring on a post together with a parallel dial. Further parts may stand idle. Other mixtures were not worked out.

*Three parallel dials.* Put the axles at the corners of a triangle with sides of length 2 and use the layers of Theorem 4 for each pair. In a layer for two of the shafts the third one has only its thin core, which no finger reaches. So every rule on pairs can be built, up to small changes of the shape, and rounding works as above. ∎

*Ring and dial.* Let the ring be a rod that slides by $x$ in a short range of length $d$ and turns by $u$. Let the dial be a parallel shaft with angle $z$ at distance 2. Use separate sections along the rod, so far apart that they never mix.

* A rule on $(u,z)$: the layers of Theorem 4, with fingers on the rod that are $3d$ long in the direction of the rod. They face the finger of the dial at every $x$.
* A rule on $(x,z)$: the rod carries a full round flange of radius $1+w$, the dial a drum with raised walls of radius 1. The flange reaches the drum only near the line between the axles, and turning the rod does not change it. So it is a small peg that moves on the unrolled drum, and the walls are any maze.
* A rule on $(x,u)$: a peg on the rod in a fixed sleeve with a maze. ∎

## Theorem 4. Two solid shafts

Two parallel axles have distance 2. Each shaft is a round core of radius $1/4$ with one finger in every layer. A finger is the set of all points at distance at most $w$ from a segment of length 1 that starts on the axis. The layers have different heights, so fingers of different layers never meet. A finger reaches $1+w$, and the other core starts at distance $7/4$. So for $w<1/8$ only the two fingers of one layer can ever touch. Each shaft is one connected solid, and the two axles turn in plain holes of a frame.

Let $\theta$ and $\varphi$ be the angles of the two fingers of one layer, measured from the line between the axles, each toward the other shaft.

**One layer blocks one small patch.** *The blocked set is connected, contains all angles with $|\theta|,|\varphi|\le w/2$, and lies in $|\theta|,|\varphi|\le\pi\sqrt w$.*

*Proof.* The ends of the two segments are $(\cos\theta,\sin\theta)$ and $(2-\cos\varphi,\sin\varphi)$. For $|\theta|,|\varphi|\le w/2$ they differ by at most $(\theta^2+\varphi^2)/2\le w^2/4$ in the first coordinate and by at most $w$ in the second. So the fingers, each of half-width $w$, overlap. Conversely let the fingers meet. Then there are points $s$ and $t$ on the two segments with $|s-t|\le2w$. The point $t$ has distance at most 1 from the second axis, so its first coordinate is at least 1, and that of $s$ is at least $1-2w$. Since $s$ has distance at most 1 from the first axis, $\cos\theta\ge1-2w$, so $\sin(|\theta|/2)\le\sqrt w$ and $|\theta|\le\pi\sqrt w$. The same holds for $\varphi$. For connectedness turn both fingers of a touching pair evenly toward angle zero. At a common point $q$ of both fingers let $q$ move straight to the middle between the axles and let each finger turn with the direction to $q$. The distances of $q$ to both axes stay at most $1+w$, because balls are convex, and a finger whose middle line points at $q$ contains it. First turn each finger until its middle line points at $q$. It contains $q$ all the time. ∎

**Any pattern of patches.** *Let $K$ be a closed subset of the torus and $U$ an open set that contains it. Then there are two such shafts whose blocked set contains $K$ and lies in $U$.*

*Proof.* Let $\rho$ be the distance from $K$ to the complement of $U$, and choose $w$ with $2\pi\sqrt w<\rho$. Cover $K$ by finitely many squares with centers in $K$ and half side $w/2$. Give each square with center $(\alpha,\beta)$ a layer. Mount its fingers so that they point at each other when the dials stand at $\alpha$ and $\beta$. ∎

So no condition on the pattern is needed. Every closed set can be blocked as exactly as wanted. An exact copy of a given set is not claimed.

**Click tables from solids.** *Take any table with $A$ by $B$ clicks, with any settings and any single steps forbidden. There are two such shafts that can be turned from one click setting to another exactly when single legal steps of the table join them, and every motion passes through the same settings as some sequence of legal steps.*

*Proof.* Cut the torus into $AB$ closed boxes around the click settings. Let $K$ be the union of the blocked boxes and of the common sides of boxes between which a step is forbidden. Let $U$ be its $\varepsilon$-neighborhood, where $\varepsilon$ is less than half a box. Turning one dial by one legal step stays half a box away from $K$. At a free position all boxes that contain it are legal, and so are all steps between them across sides that contain it. So rounding to the nearest setting turns a motion into legal steps as for the plate. ∎

Two sliders work in the same way with two crossed bars, one tab on each in every layer. Two tabs at $(s_1+x,t_1)$ and $(s_2,t_2+y)$ meet only near $x=s_2-s_1$ and $y=t_1-t_2$. A spine above or beside the layers joins the tabs of each bar. This is the usual pattern of studs and is not needed below.

## The seven-room machine

Rows are the four clicks of dial one, columns the six clicks of dial two. Both directions wrap around.

~~~
        0  1  2  3  4  5
   0    0  1  1  2  2  0
   1    3  3  2  2  4  4
   2    5  6  6  4  4  5
   3    0  0  1  1  5  5
~~~

Each name forms one connected place, and every two of the seven places share a side. This is checked by `seven_rooms_on_two_dials` in Lean and by the program. Nothing has to be blocked. All 24 settings are legal, and both dials turn freely. In particular stopping halfway between clicks does no harm, since every change of name is a legal move.

No table with fewer settings works, even if settings may stay blocked. With one or two clicks on one dial the neighbor graph is planar. That leaves 3 by 3 to 3 by 7, 4 by 4 and 4 by 5. The program rules them out with a SAT solver, and 3 by 8 as well. For comparison, with the smallest number of settings found by the same search:

| Puzzle | Two sliders | A slider and a dial | Two dials |
|---|---|---|---|
| four rooms, every two joined | 9 settings, 3 by 3 | 6 settings, 3 clicks by 2 places | 6 settings, 2 by 3 |
| five rooms | impossible, with a window 24 settings, 4 by 6 | impossible without repeats | 9 settings, 3 by 3 |
| six rooms | impossible, with a window 48 settings suffice, 6 by 8 | impossible without repeats | 16 settings, 4 by 4 |
| seven rooms | impossible with every window | impossible with every window | 24 settings, 4 by 6 |
| eight rooms | impossible | impossible | impossible with every window |

The smallest table for four rooms on two sliders is

~~~
   2 2 0
   2 3 0
   2 1 1
~~~

The table for six rooms on two sliders repeats every name once. The twelve places are the corners of the icosahedron.

~~~
   0 1 1 1 1 2 2 0
   0 5 3 3 4 4 2 0
   0 5 2 0 0 5 2 0
   0 5 2 1 1 5 3 0
   0 5 4 4 3 3 3 0
   0 0 0 0 0 0 0 0
~~~

For five names on two sliders, tables with one or two rows cannot work. The graph of touching places is then a minor of a ladder and has a place with at most two neighbors. The program rules out the other tables with fewer than 24 settings.

**As an object.** Put both dials on one axle, one behind the other, behind a cover with one narrow slot that runs from the middle to the rim. The back dial carries the table: four rings, one for each row, with six numbers on each. The front dial has four small holes at four distances from the middle. Click $i$ of the front dial brings hole $i$ under the slot, and through it the player sees ring $i$ of the back dial at its present click. So exactly one number shows. This prints any table, and it needs only a cover and two paper discs. A player sees a number from 1 to 7 and two knobs. From any number each of the other six can be reached without passing a third one. Sometimes one has to turn the knobs while the number stays the same, to get to the right door. The surprise is that the same toy with two straight sliders cannot exist, however finely it is divided and however often numbers are repeated. For a harder puzzle put the dials on two parallel axles and block some steps with fingers as in Theorem 4. Then the player walks through a maze on a torus.

## Earlier work

* Seven regions of a torus can touch two by two, and seven is the most ([Heawood 1890](https://en.wikipedia.org/wiki/Heawood_conjecture)). The [Szilassi polyhedron](https://en.wikipedia.org/wiki/Szilassi_polyhedron) does it with seven flat faces. Here the same map is a machine with two dials.
* Planar covers and emulators: Negami's conjecture, Fellows' conjecture and the counterexamples of [Rieck and Yamashita](https://arxiv.org/abs/0812.3700), and the list of [Chimani, Derka, Hliněný and Klusáček](https://arxiv.org/abs/1107.0176). These papers count neighbors for graphs. The link to plays of a two-part machine was not found there.
* Two-part mechanisms and their joint positions: [Joskowicz and Sacks](https://www.cs.princeton.edu/research/techreps/123) compute the blocked regions of pairs with two freedoms. They analyze given parts and do not ask which graphs occur.
* Complete graphs as minors of products of graphs: [Wood](https://arxiv.org/abs/0711.1189), seen as a search result and not read. It may contain sizes for torus grids.
* In this library `bars_times_places` already says that two bars with one place for each name play only planar puzzles, `three_needed` that a third bar with two places does not help for three houses and three wells, and `five_regions` that five regions of the plane grid cannot be joined two by two. The window, dials and the joints are added here.

Searches for a theorem that matches puzzle graphs to dials, or that separates two dials from two sliders, found no earlier result.

## What is not covered

Gaps between parts, tilting axles and friction. For plates and rods that tilt and turn within their gaps see [plate turns](plate_turns.md). For two shafts that cross and turn by quarter steps see [crossed shafts](crossed_shafts.md). A complete list of the graphs that two sliders or two dials can play with a window. Total freedom three for mixtures of joints other than the listed ones, as solids.
