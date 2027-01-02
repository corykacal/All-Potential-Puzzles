# One sliding plate is the border

**Take one plate that slides in a plane without turning, and let every other part move on a track. Suppose the plate has a single partner, a slider on a Y-shaped track, or two partners, both straight bars. Then every nonempty finite complex of dimension at most two is the whole position space of such a machine up to homotopy, with rules on pairs of parts only. So every finitely presented group is the group of closed motions, and one fixed machine has no algorithm that tells which closed motions shrink. If the plate has one partner on a track without a branch, the projective plane is already impossible, and for rules given by compact rational polyhedra the loop question is decidable. If there is no plate at all, the [guide limit](guide_limit.md) applies, and the loop question is the subject of [unwinding a play](unwind.md).**

A rule between two parts is any closed set of allowed pairs of positions. The position space counts every legal pose, not only those reachable from a start. The branch in the Y, or the second bar, is exactly where the change happens. Two parts with three coordinates in total are the least that reach every such complex. Three parts with one coordinate each fail, and so does a single part whose free positions form a manifold of dimension three.

Three straight bars instead of two have a further merit. Each contact of the plate is then a plain pin over a stepped relief, and all solids keep a fixed clearance. This version is given with solid parts below.

**What this adds to one loose part.** [One body](one_body.md) reaches the same complexes with a single loose part, which slides and turns in space and so has six coordinates, and with a long list of contacts. Here the plate slides in a plane and never turns, and its partner is one guided slider. That makes three coordinates in all and a single rule between two parts. The whole play can be made in whole steps on a board, as in the next section. Three coordinates are the least possible by Theorem 3. The price is the guides, which one loose body does not need. Both parts can be connected solids, if the slider may tilt as its track prescribes ([two solids](#two-solids)).

The arguments are complete written proofs. A [second reading](planar_part_review.md) confirmed them, and its repairs are part of this note. The finite parts are also checked by a program. There is no physical trial.

## Three rooms to try by hand

Play a token $X$ on the points of a five by five board. A, B and C are rooms.

```
home          page AB       page AC       page BC
. . . . .                   o o o         o o o o o
. C . . .                   o C o         o C . . o
. . . . .     o o o o o     o . o         o o o . o
. A . B .     o A . B o     o A o             o B o
. . . . .     o o o o o     o o o             o o o
```

* At home $X$ steps to any neighboring point that is not a room.
* When $X$ stands on a point o of a page you may turn to that page. This takes two steps of the page slider, and $X$ stays on the outline until the page is fully turned.
* On a turned page $X$ steps to any point shown there, rooms included. Turn back from a point o.

Two closed plays count as the same when one changes into the other by these two rules. Delete or insert a step that is taken back at once. Replace two sides of a legal unit square by the other two sides. A unit square is made of two horizontal and two vertical steps of $X$, or of two equal steps of $X$ and two equal steps of the page slider.

Walk once around A at home. **This lap can never be shrunk to standing still. Two laps around A can.**

*Two laps shrink.* On page AB the whole outline shrinks. At home the outline is a lap around A followed by a lap around B. So a lap around A equals a lap around B run backward. Page BC turns that into a lap around C, and page AC turns it into a lap around A run backward. A lap equals its own reverse, so two laps cancel.

*One lap does not.* At home color three steps of the rim red, the one between $(0,0)$ and $(1,0)$ below A, the one between $(3,0)$ and $(4,0)$ below B and the one between $(0,3)$ and $(0,4)$ beside C. These steps stay red on the pages, and the outline of every page contains exactly two of them. On each turned page draw a red line inside the page that joins them and color the steps it crosses. Every legal square then has an even number of red sides. So the parity of red steps never changes, and one lap has one red step.

There are 113 poses, 224 steps and 112 legal squares. Every step is a side of exactly two squares, and the squares around each pose form one ring. The space is connected and $113-224+112=1$. So the position space of this puzzle is a projective plane with nothing attached. A lap cuts it open into one disc, so two laps shrink in exactly 112 changes that use each legal square once.

## The machine

**Plan.** A plan is a rectangular board $B$ of unit squares with the following drawn on it.

* Rooms, which are single grid points off the rim, no two of them neighbors even diagonally. The hall $F$ consists of the closed unit cells that have no room at a corner. So $F$ is $B$ without an open square of side two around each room.
* Three families of discs. Each disc is a union of closed unit squares, its outline is a simple closed curve in $F$, and two discs of one family never come closer than two steps, measured by the larger of the two coordinate differences. Discs of different families may cross. Write $\Omega_a$ for the union of family $a$ and $\partial\Omega_a$ for the union of its outlines, $a=1,2,3$.

We also ask that the grid sees these sets correctly. A unit cell lies in $F$, in $\Omega_a$ or in $\partial\Omega_a$ exactly when all its corners do. For unions of rectangles with sides at least two, whose gaps and arms are also at least two wide, this is clear.

**Slider on a Y.** The track has a center and three arms, each of length two. The rule between the plate point $X$ and the slider $H$ is

* $X\in F$ when $H$ is at the center,
* $X\in\partial\Omega_a$ when $H$ is strictly between the center and the end of arm $a$,
* $X\in\Omega_a$ when $H$ is at the end of arm $a$.

The legal poses form a closed polyhedron
$$P=F\times\{\text{center}\}\ \cup\ \bigcup_{a=1}^3\big(\partial\Omega_a\times\text{arm}_a\ \cup\ \Omega_a\times\{\text{end}_a\}\big).$$

**Grid form.** Let $X$ stand on grid points and $H$ on the seven points of the track at whole distances. A move shifts one part by one step. Fill every unit cell whose corners are all legal. The result is exactly $P$, because the cells over the center have their corners in $F$, those over an edge or a middle point of arm $a$ have their corners in $\partial\Omega_a$, and those over the end have their corners in $\Omega_a$.

Each disc $D$ of family $a$ contributes $\partial D\times\text{arm}_a\cup D\times\text{end}_a$. This is a disc glued to $F$ along $\partial D$, and different discs meet only in $F$. So **$P$ is the hall with one disc attached along each outline**.

## Every two-dimensional complex occurs

**Theorem 1.** For every connected finite complex $K$ of dimension at most two there is a plan for which $P$ is homotopy equivalent to $K$. For a presentation with $s$ generators and $t$ relators of total length $L$ a board with $8(L+t)+11$ by $4s+5$ points is large enough.

Shrink a spanning tree of $K$. What remains is the complex of a presentation $\langle x_1,\dots,x_s\mid w_1,\dots,w_t\rangle$, with one circle per generator and one disc per word. Words may be empty or unreduced. We build the plan for this presentation.

**Rooms.** Row $i$ belongs to $x_i$. It contains rooms $r_{i,0},r_{i,1},\dots,r_{i,N-1}$ at horizontal distance four, with the same columns in all rows. If there are no words take $N=1$. Otherwise let $N=2M+2$, where $M$ is the number of letters in all words, with every empty word counted as one letter. Rows lie at vertical distance four, row one on top. A strip above all rows is called the bus. The gap between the columns $k-1$ and $k$ is a free lane, called gap $k$. Gap 0 is left of all rooms.

**Families one and two.** For each row and each $k<N-1$ take the rectangle around the two rooms $r_{i,k}$ and $r_{i,k+1}$, with sides six and two. Even $k$ goes to family one, odd $k$ to family two. Two rectangles of one family are at least two steps apart.

**Family three.** Number all letters of all words in one list $k=1,2,\dots$. The disc of a word is a comb. Its back is a piece of the bus. For its letter number $k$ a tooth of width two comes down through the gap $2k$, passes between the rooms of the rows above, and ends in row $i$ around one room. For the letter $x_i$ this is the room to the right, $r_{i,2k}$. For $x_i^{-1}$ it is the room to the left, $r_{i,2k-1}$. An empty word uses up one number and gets a square of side two in the bus. Different combs are disjoint and at least two steps apart.

*Proof.* Let $z$ be the point where gap 0 meets the bus. Go from $z$ down gap 0 to the corridor just above row $i$, along the corridor to column $k$, once counterclockwise around $r_{i,k}$, and back the same way. Call this loop $\rho_{i,k}$. The gap, the corridors and the short legs form a tree that reaches every room once. So $F$ shrinks onto this tree with one circle around each room, and the $\rho_{i,k}$ are a free basis of its group.

*Pairs.* The rectangle around $r_{i,k},r_{i,k+1}$ hangs under the corridor and contains only these two rooms. Joined to $z$ along the corridor and gap 0, its outline is $\rho_{i,k}\rho_{i,k+1}$. In $F$ with the discs of families one and two, the generator $\rho_{i,N-1}$ occurs once in one disc and nowhere else, so this pair can be removed. Then $\rho_{i,N-2}$ can be removed, and so on. Hence the inclusion of the wedge of the circles $x_i=\rho_{i,0}$ into
$$A=F\cup\text{(discs of families one and two)}$$
is a homotopy equivalence, and $\rho_{i,k}=x_i$ for even $k$ and $x_i^{-1}$ for odd $k$.

*Lanes.* Compare two ways from $z$ to the corridor above row $i$ at gap $2k$. One goes along the bus and down gap $2k$. The other goes down gap 0 and along the corridor. Together they bound a rectangle. In each row above $i$ it contains exactly the rooms $0,\dots,2k-1$, and these fall into pairs $2j,2j+1$ whose rectangles of family one lie inside. So its outline is a product of conjugates of outlines that bound discs in $A$, and the two ways are homotopic in $A$.

*Words.* The outline of the comb of $w$, run counterclockwise, passes its teeth from left to right. It is the product of the loops that go along the bus, down one tooth, around its room and back. By the comparison of lanes, the loop of a tooth for $x_i$ is $\rho_{i,2k}=x_i$ and that of a tooth for $x_i^{-1}$ is $\rho_{i,2k-1}=x_i^{-1}$ in $A$. So the outline is freely homotopic to $w$ in $A\simeq\bigvee x_i$. Attaching discs along homotopic curves gives the same homotopy type, also after replacing $A$ by the wedge. Therefore $P$ is homotopy equivalent to the presentation complex. $\square$

**Several components.** Put one plan for each component into one large rectangle, with at least one row or column of grid points between any two of them, and use the same three arms. Grid points outside the plans are never allowed. The position space is the disjoint union of theirs. So every nonempty finite complex of dimension at most two occurs, connected or not. In the solid versions below, a column of full height blocks such a grid point at every station.

**Three families are needed.** With two arms the track is a straight line, and then the projective plane is impossible by Theorem 3. No plan with fewer than 25 points gives a projective plane, as the [second reading](planar_part_review.md#3-the-board-with-three-rooms-rebuilt) shows. So the three-room board is as small as possible.

## Straight bars in place of the Y

Let the controller be any number of straight bars with whole stations. Each station $k$ of each bar $b$ may ask for one of the conditions $X\in F$, $X\in\Omega_a$, $X\in\partial\Omega_a$, or for nothing. Pairs of bars have lists of allowed station pairs. So all rules concern pairs of parts. A pose $(X,c)$ is legal when $c$ is an allowed tuple and $X$ satisfies what $c$ asks. Fill all unit cells with legal corners and call the result $Q$.

**Fiber lemma.** For a cell $\sigma$ of the board let $C_\sigma$ be the complex of bar settings that are legal over all of $\sigma$. Its cells are the unit cells whose corners are all such settings. Suppose there are settings $h$ (home) and $e_1,e_2,e_3$ (turned pages) such that for every $\sigma$

* $h\in C_\sigma$ exactly when $\sigma\subset F$, and $e_a\in C_\sigma$ exactly when $\sigma\subset\Omega_a$,
* every component of $C_\sigma$ is contractible and contains one of these settings,
* $h$ and $e_a$ lie in one component exactly when $\sigma\subset\partial\Omega_a$, and two turned pages lie in one component only if both are joined to $h$.

Then $Q$ is homotopy equivalent to $P$.

*Proof.* $Q$ is the union of all $\sigma\times C_\sigma$, and $C_\sigma\subset C_\tau$ for a face $\tau$ of $\sigma$. Shrink every component of every fiber to a point. Going up in the dimension of $\sigma$, each stage glues $\sigma\times C_\sigma$ along $\partial\sigma\times C_\sigma$, before and after shrinking, and $C_\sigma$ is equivalent to its set of components. By the gluing lemma the quotient map is a homotopy equivalence. The quotient is $F$ with one copy of each $\Omega_a$ glued on along $\partial\Omega_a$, whatever the bars are. The slider on the Y has the same property with its center and its three ends, and gives the same quotient. $\square$

The complex $C_\sigma$ depends only on whether $\sigma$ lies in $F$, and for each page on whether it lies outside, inside or on the outline. That leaves $27+8=35$ cases, since outlines lie in the hall.

**Theorem 2.** Two straight bars are enough, and so are three straight bars for which every $X$ allows each bar a single interval of stations. In both cases $Q\simeq P$ for every plan.

*Two bars.* Let $s\in\{-2,\dots,3\}$ and $t\in\{0,1,2,3\}$ with the following demands on $X$.

| $s$ | $-2$ | $-1$ | $0$ | $1$ | $2$ | $3$ |
|---|---|---|---|---|---|---|
| | $\Omega_2$ | $\partial\Omega_2$ | $F$ | none | $\partial\Omega_1$ | $\Omega_1$ |

| $t$ | $0$ | $1$ | $2$ | $3$ |
|---|---|---|---|---|
| | $F$ | none | $\partial\Omega_3$ | $\Omega_3$ |

Allow only these twelve pairs $(s,t)$, a flat maze with three arms from $(0,0)$.

```
t=3   .  .  #  #  .  .
t=2   .  .  #  .  .  .
t=1   #  .  #  .  .  #
t=0   #  #  #  #  #  #
 s=  -2 -1  0  1  2  3
```

Arm one runs $(0,0),(1,0),(2,0),(3,0),(3,1)$. Combining both demands, $X$ must lie in $F$, $F$, $\partial\Omega_1$, $F\cap\Omega_1$, $\Omega_1$. Arm two runs $(-1,0),(-2,0),(-2,1)$ with $\partial\Omega_2$, $F\cap\Omega_2$, $\Omega_2$. Arm three runs $(0,1),(0,2),(0,3),(1,3)$ with $F$, $\partial\Omega_3$, $F\cap\Omega_3$, $\Omega_3$. So over each $X$ the allowed pairs form a part near $(0,0)$ when $X\in F$, a part at the end of arm $a$ when $X\in\Omega_a$, and these join exactly when $X\in\partial\Omega_a$. All parts are trees. The fiber lemma applies.

*Three bars.* Let $s\in\{-2,\dots,2\}$, $t\in\{0,1,2\}$ and $u\in\{0,1,2,3\}$ with these demands on $X$.

| bar | stations and demands |
|---|---|
| $s$ | $-2:\partial\Omega_2$, $\ -1:\Omega_2$, $\ 0:$ none, $\ 1:\Omega_1$, $\ 2:\partial\Omega_1$ |
| $t$ | $0:F$, $\ 1:F$, $\ 2:$ none |
| $u$ | $0:$ none, $\ 1:$ none, $\ 2:\Omega_3$, $\ 3:\partial\Omega_3$ |

The pairs of bars obey three rules. If $t=1$ then $s\in\{-2,0,2\}$ and $u\in\{0,3\}$. If $t=2$ then $u\ne1$. Finally $u=0$ needs $s\ne0$, and $u\ge2$ needs $s=0$. Twenty triples $(s,t,u)$ remain. Home is $(0,0,1)$. Page one is fully turned at $(1,2,0)$, page two at $(-1,2,0)$ and page three at $(0,2,2)$. The ways between them are
$$(0,0,1),(1,0,1),(2,0,1),(2,0,0),(2,1,0),(2,2,0),(1,2,0),$$
its mirror image with $-s$, and
$$(0,0,1),(0,0,2),(0,0,3),(0,1,3),(0,2,3),(0,2,2).$$
The only triples not listed are $(\pm1,0,0)$, which fill a square next to the first two ways. Passing $t=1$ needs $s=\pm2$ or $u=3$, which puts $X$ on the outline of page one, two or three. A room forces $t=2$, where only the turned pages are left. Again every part is contractible and the fiber lemma applies. For a given $X$ the bar $s$ may use an interval around 0, the bar $t$ an interval up to 2 and the bar $u$ an interval from 0. $\square$

## Nothing less will do

**Theorem 3.** Suppose the position space $S$ has the homotopy type of a connected finite complex $Y$.

1. If every part is on a track and contacts concern pairs, $Y$ is not the sphere, the projective plane or the Klein bottle.
2. If the plate slides in its plane and the only other part is on a track without a branch, or if there is no other part, then $H_1(Y)$ has no torsion. So $Y$ is not the projective plane or the Klein bottle. The same holds for a single solid that moves in space without turning and for a single plate that slides and turns.
3. Suppose that the free positions of all parts together, before any contact is imposed, form a manifold of dimension at most three. Examples are one solid that slides in space, one plate that slides and turns, and a plate beside a part on a track without a branch. Then the group of $Y$ is residually finite, whatever the rules are. So $Y$ is not the complex of $\langle a,t\mid ta^2t^{-1}=a^3\rangle$.
4. If a single plate slides in a plane and nothing else moves, $H_2(Y)=0$. So the sphere is impossible too.

*Proof.* Part 1 is the [guide limit](guide_limit.md). In the other parts $S$ is a subset of a manifold $M$ of dimension at most three, made of all positions before the contacts are imposed. Take $f:Y\to S$ and $h:S\to Y$ with $hf$ homotopic to the identity. The set $f(Y)$ is compact, and $h$ restricted to it extends to an open neighborhood in $M$, because a finite complex is a neighborhood retract. Choose a compact manifold $N$ of full dimension with boundary between $f(Y)$ and this neighborhood. Then the identity of $Y$ factors through $N$ up to homotopy. So $H_1(Y)$ and $H_2(Y)$ are direct summands of those of $N$, and the group of $Y$ is a subgroup of the group of $N$.

In part 2 the manifold $M$ is $\mathbb R^2$, $\mathbb R^3$, $\mathbb R^2\times[0,1]$ or $\mathbb R^2\times S^1$. The last one is an open solid torus, so all of them lie in $\mathbb R^3$, and we may take $N\subset\mathbb R^3$. By Alexander duality $H^2(N)$ is the reduced group $\tilde H_0(S^3\setminus N)$, which is free. The torsion of $H_1(N)$ equals the torsion of $H^2(N)$, so there is none. In part 3 the group of $N$ is residually finite by geometrization and a theorem of Hempel, and subgroups inherit this. The group in the statement is not residually finite by Baumslag and Solitar. In part 4 a compact surface with boundary in the plane has $H_2(N)=0$. $\square$

**Corollary (the border).** Consider machines with exactly one plate that slides in a plane, all other parts on tracks, static obstacles and rules on pairs.

* With no further part, or with one on a track without a branch, the projective plane is impossible.
* With one further part on a branched track, or with two on tracks of any kind that let them move, every finite complex of dimension two occurs.

For the second item use three arms at a branch point, or an interval on each of two tracks. Static obstacles block the rest of the tracks and hold all other parts in place.

**The least number of coordinates.** Consider machines whose parts are plates in a plane with two coordinates, sliders on tracks with one coordinate, and parts whose free positions form a manifold of dimension three. Rules concern single parts and pairs. If such machines of one type reach every finite complex of dimension two, they have at least three coordinates in all. If they have exactly three, they consist of one plate and one slider on a track with a branch. With tracks that have no branch the least number is four, one plate and two bars. Indeed, sliders alone fail by part 1, a plate with at most one track without a branch fails by part 2, and one part with a manifold of positions fails by part 3.

Both restrictions are needed. A part whose guide is shaped like a plane times a Y has three coordinates too, and by Theorem 1 it reaches everything. And three sliders reach everything if one rule may concern all three at once, because every compact polyhedron of dimension two embeds in a product of two trees and an interval ([Melikhov and Zając](https://arxiv.org/abs/1102.0696), Theorem 1.2).

## Which closed motions shrink

**Every group.** The group of closed motions of these machines, based at a pose and up to deformation through legal poses, can be any finitely presented group. Generator $x_i$ is the motion at home in which $X$ goes down gap 0, once around the first room of row $i$, and back.

**One fixed machine without an algorithm.** Take a finite presentation with unsolvable word problem, as found by Novikov and Boone. Its plan is one fixed machine. A word becomes a closed walk of $X$ at home, made of the fixed walks for the generators. It shrinks exactly when the word is trivial. So no algorithm decides, for a given closed walk in this machine, whether it shrinks. This holds for the slider on the Y, for two bars and for three bars. With three bars the machine can be four solids by Theorem 4 below, and the plate with the slider can be two solids by Theorem 5.

**No algorithm for the machine as a whole.** No algorithm decides from the plan whether every closed motion shrinks, because triviality of a presented group is undecidable by Adian and Rabin.

**On the other side of the border the question is decidable.** Let one plate and one part on an interval or a ring have a rule given by finitely many compact rational polyhedra. A regular neighborhood of the legal poses is a compact manifold of dimension three with the same groups. These groups are residually finite. So two searches that run side by side always come to an end, one for a proof that the given word is trivial and one for a map to a finite group in which it is not. Theorems 4.1 and 4.2 in the survey of [Aschenbrenner, Friedl and Wilton](https://arxiv.org/abs/1405.6274) state both facts for all manifolds of dimension three. So one algorithm takes the machine and a closed motion and tells whether the motion shrinks. With no plate at all see [unwinding a play](unwind.md).

## Solid parts

**Theorem 4.** For every plan there are four connected polyhedral solids, a plate that slides in a plane and three bars that slide on straight rails, with the following properties. Nothing turns. Seven places of contact carry all rules, four between the plate and a bar and three between two bars. The space of all poses without overlap shrinks onto the grid complex $Q$ of the three bars by a strong deformation retraction. At every pose of $Q$ the solids are at least $(1-\alpha)/\sqrt2$ steps apart, where $\alpha<1$ is the width of a pin. So every nonempty finite complex of dimension at most two is, up to homotopy, the whole position space of four such solids.

**Steps and pins.** Fix $\alpha$ with $\tfrac12<\alpha<1$, in units of one step. Let the plate move by $(x,y,0)$. Let the bars move by $s\,e_s$, $t\,e_t$, $u\,e_u$ with
$$e_s=(0,0,1),\qquad e_t=(1,0,1),\qquad e_u=(-1,0,1).$$
For the grid point $(i,j)$ let $[\,\mathrm{lo}_b(i,j),\mathrm{hi}_b(i,j)\,]$ be the interval of stations that bar $b$ may use. By Theorem 2 these are intervals. Only four of the six bounds ever bind, both bounds of $s$, the lower bound of $t$ and the upper bound of $u$.

*Plate against bar.* Let $e=(\varepsilon,0,1)$ be the direction of the bar. Describe a point $p$ by $(\xi,\eta,\zeta)=(p_1-\varepsilon p_3,\,p_2,\,p_3)$. In these coordinates the plate moves by $(x,y,0)$ and the bar by $(0,0,b)$. For a lower bound the plate carries a relief made of the columns
$$|\xi+i|\le\tfrac\alpha2,\quad|\eta+j|\le\tfrac\alpha2,\quad-T\le\zeta\le\mathrm{lo}_b(i,j)-1+\alpha$$
over all $(i,j)$ for which $\mathrm{lo}_b(i,j)$ is above the lowest station. The bar carries one pin $|\xi|\le\frac\alpha2,\ |\eta|\le\frac\alpha2,\ 0\le\zeta\le T$. The pin and a column overlap exactly when
$$|x-i|<\alpha,\qquad|y-j|<\alpha,\qquad b<\mathrm{lo}_b(i,j)-1+\alpha .$$
Inside the travel of the bar this is the union of the open boxes of half width $\alpha$ around the forbidden stations $(i,j,k)$ with $k<\mathrm{lo}_b(i,j)$, since neighboring boxes overlap. The columns stand on a slab of the plate below $-T$, and the pin hangs from an arm of the bar above $T$. With $T=10$ slab and arm never reach the other side. For an upper bound turn the picture upside down. So **the plate is a stepped relief map for each bar, and the bar feels it with one pin.**

*Bar against bar.* The directions of two bars $b,c$ lie in the plane of the first and third axis and are independent. Let $\Pi=\{\lambda e_b+\mu e_c:|\lambda|,|\mu|<\alpha\}$. Bar $b$ carries a peg with cross-section $\frac12\Pi$ along the second axis. Bar $c$ carries for each forbidden pair $(k,l)$ a peg with cross-section $k e_b-l e_c+\frac12\Pi$. They overlap exactly when $|b-k|<\alpha$ and $|c-l|<\alpha$. The pegs of $b$ stand on a panel on one side and those of $c$ on a panel on the other side, so nothing else meets. All pegs of $c$ together form one flat maze.

*Joining.* Seven such places are needed. At each place of contact the two solids lie on opposite sides. For a plate and a bar these sides are below and above, for two bars they are the two ends of the second axis. Let one rod leave the place on each side, straight away from the other solid. Choose seven points in space and for each of the four solids a polygonal tree that ends at the points of its places, with the directions just described. Different trees meet in these points only. Magnify points and trees by a factor $\lambda$, put the places of contact at the magnified points without magnifying them, and replace the trees by rods of thickness one. All parts of the solids move by less than a fixed amount, which does not depend on $\lambda$. At distance $r$ from a place different trees are farther apart than a multiple of $r$, as long as $r$ is at most a multiple of $\lambda$, and near the place the two rods are on opposite sides. So for large $\lambda$ nothing meets except the pieces of one place. The rails and their end stops are ideal and are not built.

*Proof.* The legal poses are the product of the travels without the open boxes of half width $\alpha$ around all forbidden grid points, one box for each forbidden triple $(i,j,k)$ of plate and bar and each forbidden pair of two bars. Each box contains the closed box of half width $\frac12$, lies in the open box of half width one, and meets every unit cell in a box. These are the hypotheses of the [grid theorem](crossbar_retract.md#theorem-with-general-collision-shapes) with midpoints as pivots. It gives the strong deformation retraction onto the cells with legal corners, which is $Q$. Now use Theorems 1 and 2. At a point of $Q$ every forbidden box has a coordinate at distance at least one from its center, so the clearance in that coordinate is at least $1-\alpha$. Each slanted coordinate changes by at most $\sqrt2$ times the distance moved, so the solids are at least $(1-\alpha)/\sqrt2$ steps apart. Forbidding contact as well changes the boxes to closed ones and the same theorem applies. $\square$

**Tolerance.** With $\alpha=\tfrac34$ the conclusion stays true when the two faces that meet at a contact are together off by less than a quarter step, for instance each of them by less than an eighth. They may also be tilted or rounded. It is enough that every pin, column and peg is a convex solid which contains the ideal one for some $\alpha_1>\tfrac12$ and lies inside the ideal one for some $\alpha_2<1$. Indeed two convex solids that only slide block a convex set of displacements, and this set grows with the solids. So for a column and a pin it lies between the ideal sets for $\alpha_1$ and $\alpha_2$. Cut it at each station $k$ below the bound to the part with $k-1<b<k+1$. Each piece is convex, contains the closed box of half width $\tfrac12$ and lies in the open box of half width one. These are the conditions of the grid theorem. For two pegs no cut is needed. Errors have to be fixed. Play in the guides is not covered.

**Why not two bars.** In the version with two bars take a room on page two. The pair of plate and bar $s$ forbids it at $s=0$ and $s=-1$ and allows it at $s=1$ and $s=-2$. Between $s=-2$ and $s=1$ the outline of the page is legal and closes it off at the sides. So this forbidden region is surrounded by legal displacements, while other displacements are forbidden elsewhere. Two connected solids that only translate overlap in a connected set of displacements. So this rule is a legitimate rule for a pair but not that of one pair of such solids.

## Two solids

Theorem 1 gives a rule between the plate and the slider on the Y. A pin over a stepped relief cannot carry this rule alone. It leaves one interval of heights at each point, but a point inside a page is allowed at home and on the turned page and not in between. A slider that tilts can do it.

**Theorem 5.** For every plan there are two connected polyhedral solids with the following properties. The plate slides in a rectangle and never turns. The other solid is a stool with three feet. It follows a track with three arms of four steps, which prescribes its lift and its tilt. The space of all poses in which the two do not overlap is homotopy equivalent to $P$. So every nonempty finite complex of dimension at most two is, up to homotopy, the whole position space of two connected solids on ideal guides with three coordinates in all.

Each step of the track lifts or lowers one foot by one. With the heights $(s,t,u)$ of the three feet, arm one runs $(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0)$. Arm two is its mirror image with $-s$, and arm three runs $(0,0,0),(0,0,1),(0,0,2),(0,1,2),(0,1,1)$. The first foot feels pages one and two, the third foot feels page three, and the second foot blocks the rooms while it is down. The proof is in the [second reading](planar_part_review.md#5-two-true-solids-with-three-coordinates). It has not been read by anyone else so far.

## Reproduce

Run **python -B lab/planar_part.py** for the three-room board and a table of examples, and **python -B lab/test_planar_part.py** for the [checks](../../lab/test_planar_part.py). They take about ten seconds and use the standard library only.

* The [program](../../lab/planar_part.py) builds the plan from a presentation, lists all poses, fills all cells with legal corners, and reads a presentation of the group from the list of poses alone.
* The grid conditions on the plan are tested point by point for every example.
* All 35 fiber cases of the fiber lemma are checked for all three controllers by removing free faces until single points are left.
* Components, Euler characteristic and homology over the fields with 2, 3 and 5 elements agree with the given presentation. So does the number of homomorphisms to the symmetric groups on three and four letters. This is done with the Y for all examples and a few random presentations, and with two and three bars for the examples with at most one relator.
* For the group of order six every word of length at most five in the two laps dies in the machine exactly when it dies in the group.
* On the three-room board every step is a side of exactly two squares, the squares at each pose form one ring, and the red coloring is even on every square.
* For the three-room board the seven places of contact are built as true parallelepipeds in exact fractions, with sheets and panels. At 900 poses, legal, nearly legal and random, some two solids overlap exactly when the pose lies in a box around a forbidden grid point.

| Input | Board | Rooms | Outlines | Poses with the Y | Group read from the poses |
|---|---:|---:|---:|---:|---|
| three rooms | 5 by 5 | 3 | 3 | 113 | order two |
| no generator, one empty word, sphere | 11 by 5 | 0 | 1 | 72 | trivial |
| $aa$, projective plane | 19 by 9 | 4 | 4 | 395 | order two |
| $aa\bar a$, dunce hat | 27 by 9 | 6 | 6 | 609 | trivial |
| $ab\bar a\bar b$, torus | 35 by 13 | 16 | 15 | 1,254 | one commutator |
| $aba\bar b$, Klein bottle | 35 by 13 | 16 | 15 | 1,254 | $a b b a$ |
| $aa,bb,ababab$, order six | 83 by 13 | 40 | 41 | 3,176 | order six |

The three-room machine has 202 poses with two bars and 288 with three.

## Limits

* Homotopy type is controlled, not travel, number of moves or what a player can feel. Turning a page is part of the play.
* The solids need ideal guides. The plate and the bars must not turn, and the stool must follow its track exactly. Loose parts are treated in [one body](one_body.md), where one free body with six coordinates does the same.
* Open. Can two straight bars and a plate be made from connected solids? Can the slider on the Y do without tilting? Can one free part with four or five coordinates reach every two-dimensional complex? Which complexes of dimension three occur with a plate and a few bars?

## Prior work

* The hall, the rooms and the pages come from [one body](one_body.md). There one page was used per disc. Here three arms serve all discs, because discs that do not meet can share an arm.
* [Ghrist and LaValle](https://www2.math.upenn.edu/~ghrist/preprints/pareto.pdf) study parts on graphs with contacts between pairs and show that such spaces are nonpositively curved. This is the easy side of the border.
* Sellen ([1993](https://doi.org/10.1007/3-540-57322-4_3), [1997](https://doi.org/10.1023/A:1018963923924)) states that every finitely presented group belongs to some plane scene of independently moving rigid objects. Only the abstracts were available. They give no count of parts or coordinates and speak of groups, not of homotopy types.
* [Hopcroft, Joseph and Whitesides](https://doi.org/10.1137/0213038) show that it is PSPACE-hard to decide whether a joint of a planar linkage can reach a given point. [Kapovich and Millson](https://arxiv.org/abs/math/9803150) show that planar linkages realize real algebraic sets and smooth manifolds, up to several copies. Neither bounds the number of parts.
* [Dranišnikov and Repovš](https://doi.org/10.1017/S0004972700012338) give a short proof of Stallings' theorem that every finite complex of dimension $n$ is homotopy equivalent to a subcomplex of $\mathbb R^{2n}$. So four coordinates suffice in dimension two, for instance two plates with one rule between them. The point here is that two of the four can belong to straight bars with rules on pairs only, or that three coordinates suffice once a track branches.
* Melikhov and Zając ([Theorem 1.2](https://arxiv.org/abs/1102.0696)) embed every compact polyhedron of dimension $n$ in a product of $n$ trees and an interval. Theorem 1 is a statement of the same kind up to homotopy, for the product of a rectangle and a Y.
* Residual finiteness of the groups of manifolds of dimension three, and the algorithm it gives, are Theorems 4.1 and 4.2 in [Aschenbrenner, Friedl and Wilton](https://arxiv.org/abs/1405.6274).

These were found by a short search.
