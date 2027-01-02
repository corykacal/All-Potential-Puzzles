# Crossed bars have no half moves

**Mathematical result.** In the window-and-pin mechanism below, continuous motion with any number of bars moving together joins two integer positions exactly when legal one-bar unit steps do. The minimum number of one-bar pushes is also exact. Stopping a bar between stations never saves a push.

Two things are not preserved. Distance traveled can be smaller off the grid. Two hands moving two bars at once can finish in fewer strokes than the push count.

The [tests](../../lab/test_crossbar_windows.py) compare the grid solver with the rectangles actually cut. Nothing here reports a print or a trial by hand.

## The model

There are $n_x$ bars sliding in x and $n_y$ sliding in y, with stations $0,\ldots,m-1$ and $m\ge2$. At a tested crossing $(i,j)$ the y bar's pin may stand on a set $A_{ij}$ of integer cells. Shrink the pin to a point. The opening $O_{ij}$ is the union of

* the closed square of half-width $e$ about each free cell,
* the segment between each two adjacent free cells, thickened by $e$,
* the full square spanned by each free $2\times2$ block.

Assume $0<e<1/2$. Coordinates lie in $[-e,m-1+e]$. The frame of any window enforces this. A bar with no pin at any crossing needs its own stops. A crossing with no pin imposes nothing, so treat it as $A_{ij}$ equal to all cells. Touching is allowed, and bars only translate along their own axes.

The first [Flush and Drawers](../../lab/flush-drawers/README.md) parts have pitch 8 mm, lane 6 mm and pin 4.6 mm, so $e=0.7/8=0.0875$. The next ones have pitch 9 mm, lane 7 mm and pin 5.4 mm, so $e=0.8/9\approx0.089$.

## What one position says about the grid

Call a coordinate $x$ **seated** at $i$ if $|x-i|\le e$, and then put $S(x)=\{i\}$. Otherwise it is **in transit**, strictly between $i+e$ and $i+1-e$, and $S(x)=\{i,i+1\}$. Seats are disjoint because $e<1/2$. At the ends $S(x)$ is $\{0\}$ or $\{m-1\}$.

**Lemma 1.** $(x,y)\in O_A$ exactly when $S(x)\times S(y)\subseteq A$.

*Proof.* Take the cases in turn.

* *Both seated, at $i$ and $j$.* If $(i,j)$ is free, its square contains the point. Conversely, a piece containing the point has $(i,j)$ among its own free cells, since a piece reaches no seat other than those of its cells.
* *x in transit, y seated at $j$.* Only a thickened segment from $(i,j)$ to $(i+1,j)$, or a block containing both cells, can contain the point. Either one needs both cells free. If both are free, the segment contains it.
* *Both in transit.* Squares and thickened segments keep some coordinate seated, so only the block on all four cells contains the point. ∎

The last case settles two crossing bars that are both between stations. They can be there only if all four roundings are legal.

For a whole configuration $z$ put $N(z)=\prod_k S(z_k)$. Every rule involves two bars, so $z$ is legal **exactly when every integer position in $N(z)$ is legal**. In particular $N(z)$ is the vertex set of a cube of legal positions, connected by unit steps.

**The same obstacle as a stud.** An integer $i$ belongs to $S(x)$ exactly when $|x-i|<1-e$. Thus $O_A$ is the travel box minus the open squares of half-width $\alpha=1-e$ about the forbidden cells. This is precisely the collision rule of the [crossbar](crossbar.md), whose continuous range is $1/2<\alpha<1$. Lemma 1 therefore says that the windows and the studs have *the same* configuration space.

## Reachability

**Theorem 1.** Two legal integer positions are joined by a continuous legal motion, with any number of bars moving at once, exactly when they are joined by legal one-bar unit steps.

*Proof.* If two legal integer positions differ by one step of one bar, every intermediate $z$ has $N(z)$ contained in those two positions. The straight motion is legal.

Conversely take a legal motion $z(t)$. Give each time the grid component containing $N(z(t))$. Transit intervals are open and seats are disjoint closed sets, so near any $x$ every $x'$ has $S(x')\supseteq S(x)$. Hence $N(z(t'))\supseteq N(z(t))$ for $t'$ near $t$, and the label is locally constant. The time interval is connected, so the label is constant. At an integer position $N$ is that position alone. ∎

No order of events is needed. Several bars may leave or reach their seats at the same instant, infinitely often, and the argument is unchanged.

The [retraction theorem](crossbar_retract.md) gives more. First clamp any overtravel into $[0,m-1]$, which leaves every $S$ unchanged. Then apply that theorem with common radius $1-e$. The configuration space deforms onto the cubes with legal corners, so loops agree as well as components.

## Push counts

A **push** moves one bar along a legal path, any distance, and may stop it anywhere. The grid solver counts pushes that stop on stations.

**Theorem 2.** Between legal integer positions, the least number of pushes is the same with and without stops off the grid.

*Proof.* Fix one rounding for all time. Let $r(x)$ be the seat of a seated $x$, and the lower station when $x$ is in transit. Then $r$ is nondecreasing and $r(x)\in S(x)$. Round every position between pushes. The ends do not change, and consecutive rounded positions differ in at most the pushed bar.

It remains to see that the rounded slide is legal. Suppose the bar goes from $a$ to $b$, say $a<b$, and let $r(a)\le c\le r(b)$ be an integer. If $c=r(a)$ then $c\in S(a)$. Otherwise $a<c$. If $b\ge c$, the bar passes $x=c$. If $b<c$, then $r(b)\ge c$ forces $b$ to be seated at $c$. In every case some $x$ on the slide has $c\in S(x)$, and the other bars stand at $z_l$ with $r(z_l)\in S(z_l)$. That configuration is legal, so by Lemma 1 its rounding with the pushed bar at $c$ is legal. Each push becomes one grid push or none. The case $a>b$ is the same with the roles of $a$ and $b$ exchanged. ∎

Three consequences matter for a puzzle.

* A shortest off-grid solution rounds to a shortest grid solution. None of its pushes can round away.
* The farthest integer position, and its distance, are exact.
* Suppose the goal is to bring one bar to station $m-1$. The count is still exact if the goal counts as reached anywhere beyond the seat of $m-2$. Use upper rounding for that bar and lower rounding for the others. It fails only if the prize comes free while the bar is still at or before the seat of $m-2$.

## A small example

One bar in each direction, $m=3$. A dot is free, and $v$ increases upward.

~~~text
v=2   # # .
v=1   # . .
v=0   . . #
  u=  0 1 2
~~~

From $(0,0)$ to $(2,2)$ the grid needs four pushes, $u,v,u,v$. With $u=1/2$ we have $S(u)=\{0,1\}$. Cell $(0,1)$ is a wall, so $v$ must stay seated at 0. Theorem 2 says no clever stopping place helps.

**Two hands.** Move both bars at once through these corners, in straight segments:

$$(0,0),\ (1-e,e),\ (1+e,1-e),\ (2-e,1+e),\ (2,2).$$

This is legal. On each segment one bar stays inside a seat while the other crosses. Both coordinates increase throughout, so each bar makes *one* uninterrupted stroke. Two strokes replace four pushes. The advertised number must therefore say that one bar is moved at a time.

**Travel.** On a $3\times3$ table with only the center forbidden, go from $(0,1)$ to $(2,1)$. Unit steps cost four. The route along $v=e$ costs $4-2e$. This is the example in the [retraction note](crossbar_retract.md) with $\alpha=1-e$, where it is shown optimal. Fewest pushes and least travel are separate claims.

## Where the hypotheses are used

**Slack below half a pitch.** Let $m=2$ and $A=\{(0,0),(1,1)\}$. At $e=1/2$ the two closed squares touch at $(1/2,1/2)$. The path $(0,0),(1/2,0),(1/2,1),(1,1)$ is legal and uses three one-bar pushes. The grid has no route. So the bound $e<1/2$ is sharp for both theorems.

**Filling the block.** Without the third kind of piece, both theorems hold with the same proofs. Two crossing bars could then never both be in transit. The fill is needed for printing, because a square post would stay loose in the middle of the four lanes.

**Chamfered pins and side play.** The first printed pin has its corners cut, so its true opening is slightly larger than $O_A$. The conclusions survive. Assume only this about the obstacle of each forbidden cell $(i,j)$:

* it contains the closed square $|x-i|\le1/2,\ |y-j|\le1/2$,
* it lies inside the open square $|x-i|<1,\ |y-j|<1$.

Replace $S(x)$ by the set of stations within $1/2$ of $x$. Every position in the new $N(z)$ is legal by the first condition, and unit steps are passable by the second. Near $x$ the new sets can only shrink, which serves Theorem 1 equally well. For Theorem 2 round to the nearest station, with ties going down. An integer strictly after $r(a)$ and up to $r(b)$ is either passed or lies within $1/2$ of $b$.

For those parts a lone wall has half-width 5 mm. The pin contains a square of half-width $0.72\times2.3$ mm. Their sum contains a square of half-width 0.832 pitch, which leaves 0.332 pitch, about 2.6 mm, above the required half. The guides allow 0.35 mm of side play in each direction. Play at that level cannot create a shortcut, even if it varies during the motion. Bending, lifting and large rotations are outside the model.

A chamfer can also nudge a partner bar when one bar is pushed. In the frictionless model this happens only while the partner is within 0.27 pitch of a station, and it moves the partner toward that station. Nearest rounding does not change, so the push count stands.

**Round pins and rounded walls.** The same two conditions cover them. At pitch 9 mm and lane 7 mm a lone wall has half-width 5.5 mm. Round it all the way to a disc and use a round pin of radius 2.7 mm. The pin's center then stays out of a disc of radius 8.2 mm. That disc contains the square of half-width 4.5 mm, whose corners are 6.4 mm from the center, and lies inside the open square of half-width 9 mm. Any smaller corner radius leaves more wall and still fits in that open square. Fillets inside a lane corner never touch a round pin while their radius is below the pin's.

## Which tables print as one piece

[Crossbar](crossbar.md) realizes **every** table. Each stud hangs from a deck, so studs need not touch. A through window has no deck above it. Its walls must hold together in the plane of the plate.

**Theorem 3.** Let the lane have half-width $\lambda<1/2$ in pitch units and let the window frame be connected. The plate around a window is one piece exactly when every forbidden cell is joined to a forbidden cell on the border of the table by king moves through forbidden cells.

*Proof.* Lemma 1 with $\lambda$ in place of $e$ shows that the material inside the frame is the union of open squares of half-width $1-\lambda$ about the forbidden cells, clipped to the window box. Since $1/2<1-\lambda<1$, two such squares overlap exactly when their cells are neighbors by a king move. A square reaches past the window edge, which is at $-\lambda$ or $m-1+\lambda$, exactly when its cell is on the border. ∎

Two walls meeting only at a diagonal overlap in a square of side $1-2\lambda$. Here that is 2 mm, so the throat is $2\sqrt2\approx2.8$ mm wide.

**The same condition in terms of motion.** Consider the legal complex of this one pair of bars. The number of plate pieces is one plus its number of independent loops, by planar duality. A table can be cut as a one-piece window exactly when that complex has no loop. In words, no closed tour of the two bars goes around a wall.

* For $m=2$ all 16 tables pass. For $m=3$ exactly 511 of 512 do. The exception is a lone forbidden center. For $m=4$ it is 64943 of 65536.
* All four tables of Crossbar 78 pass. That puzzle can be made with one-piece windows at the same reachability, and it needs 57 pushes. Its published 78 counts unit steps.
* A second pin for the same two bars does not help. The combined walls are the union of the walls of each window. If each set is anchored, so is the union.

To realize a table with a loop, leave a roof over the lanes, cutting a blind pocket instead of a window. Every wall then hangs from the roof. This is the stud construction again and costs plate thickness. Two connected solids can also trace general tracks by the method in [exact rods](exact_rods.md), but that construction uses many contact fields and carries no manufacturing claim.

## What was checked

The tests never use Lemma 1 on the physical side. They split each axis at all edges $i\pm e$. Membership in the cut rectangles is constant on each product of edge points and open intervals, so a search over those products decides continuous motion exactly. Faces of every dimension count as neighbors, which covers simultaneous motion.

* Random tables with two to four bars give the same components and the same push counts as the grid solver.
* The chamfered pin is tested on a uniform grid of 1/20 pitch with diagonal steps. This part is a sampled check, and the argument above is the proof.
* The three designs of the first version keep their counts with stops allowed anywhere. They are 45 pushes to the farthest position, and 24 and 30 to open a drawer.
* A deliberately wrong cut joining diagonal cells is detected.

~~~console
python -B -m unittest lab.test_crossbar_windows
~~~

Theorems 1 and 2 are elementary consequences of rounding. No historical priority is claimed. The proofs have not been formalized.
