# Half positions are useless for bitten discs

Two wheels overlap. Each has round bites in its rim, and a wheel can pass its neighbour only where a bite lets it. Both click. Can a player gain anything by stopping between clicks?

**No, if there are at least four clicks and the bites on neighbouring clicks stay separate at the rim.** Then whole clicks reach the same positions in the same number of turns. This holds for any number of equal discs in any layout. [Elbow Room](../puzzles/puzzle_ideas_turning.md#elbow-room) passes with room to spare: its bites are 54.2 degrees wide at the rim and a click is 60. The same discs with ten clicks fail. Four of them, locked on whole clicks, can turn through together.

| Result | Status |
|---|---|
| [Free set of two discs](#the-free-set) with one bite each, in closed form | written, tested |
| [Theorem A](#theorem-a-positions-and-turns), positions and number of turns | the step from the watched point to whole clicks is lean, the geometry is written |
| [Theorem B](#theorem-b-loops), loops | **draft, one step of the proof is wrong as stated** |
| [Theorem C](#theorem-c-the-exact-limit), the sneaky path | written, the example is computed |
| Theorem C, no sneaky path between $d^*$ and $m+r$ | draft, same gap as Theorem B |
| [Waiting rings](#the-rule-these-discs-play) never free themselves on whole clicks | lean |
| [Deciding a board](#how-hard-such-boards-are) is PSPACE-complete | written |

Nothing here was printed. No earlier result on half positions of such discs was found.

## The design numbers

All discs have radius $R$. Touching discs have axles $D$ apart, $R<D<2R$. A bite is a circle of radius $R+e$ whose centre lies $D$ from the axle, so $e$ is the clearance. When the bite faces the neighbour, the bite is the neighbour's own circle grown by $e$, and the neighbour turns freely. One click is the angle $d$.

| Angle | Meaning | Formula | Elbow Room |
|---|---|---|---:|
| $f$ | half the overlap, seen from an axle | $\cos f=D/2R$ | 25.01° |
| $m$ | half the width of a bite at its own rim | $\cos m=\dfrac{R^2+D^2-(R+e)^2}{2RD}$ | 27.09° |
| $r$ | how far a bite can turn away and still clear the nearest rim point of the neighbour | $\sin^2\dfrac r2=\dfrac{2Re+e^2}{4D(D-R)}$ | 11.39° |

Elbow Room has $R=28$, $D=50.75$, $e=0.8$ mm. Without clearance $m=f$ and $r=0$. The **offset** of a disc towards a neighbour is the angle from its nearest bite to facing that neighbour. Every angle at which a bite faces a neighbour is a click.

## The watched point

Look at the point $P$ on the rim of disc 2 that faces axle 1. It lies $D-R$ from axle 1, inside disc 1.

- Disc 2 has material at $P$ when its offset is above $m$. This is the definition of $m$.
- Disc 1 has material at $P$ when its offset is above $r$. A bite turned away by $a$ has its centre at squared distance $(D-R)^2+D^2-2D(D-R)\cos a=R^2+4D(D-R)\sin^2(a/2)$ from $P$, and this exceeds $(R+e)^2$ exactly when $a>r$.

So **offsets above $r$ and above $m$ collide**, in either order. This is all that Theorem A uses. Other shapes of bite work too. Then $m$ and $r$ are the half widths over which the rim and the circle of radius $D-R$ are missing. They may differ from disc to disc.

If $D^2\ge R^2+(R+e)^2$ then $r<m$. At radius $x$ a bite has half width $\beta(x)$ with $\cos\beta(x)=\frac{1}{2D}\left(x+\frac{D^2-(R+e)^2}{x}\right)$. This width grows with $x$ as long as $x^2\le D^2-(R+e)^2$, and $r=\beta(D-R)$, $m=\beta(R)$.

## Theorem A. Positions and turns

Let any number of discs touch in any pattern. Suppose every disc satisfies

$$r<d/2,\qquad m+r<d .$$

If a disc has bites on two neighbouring clicks for the same neighbour, let the material between them be cut away to a slot, or let $m<d/2$. Then every continuous motion from one whole position to another, with any discs turning at once, can be replaced by single whole clicks. If the motion consists of turns of one disc at a time, the same discs in the same order do it, so no turn is saved. The numbers may differ from disc to disc.

On whole clicks, of every touching pair at least one disc shows a bite. A disc clicks only if every neighbour shows it a bite. A neighbour that looks into a slot all the way is excused. Elbow Room has the same rule without slots.

**Proof, rounding with memory.** Choose $A$ a little above $r$, with $m+A<d$ and $A<d/2$. For a disc with a horn between two bites on neighbouring clicks choose also $A>m$. Each disc remembers a click. It changes its memory when it comes within $A$ of another click. At that moment its offset is at least $A>r$ towards everyone outside a slot. If the new click is closed towards a neighbour, or if a horn stands between the old and the new click, its offset there exceeds $m$. A disc whose remembered click is closed towards a neighbour has offset above $A>r$ there.

Suppose disc $i$ changes its memory outside a slot and the remembered click of disc $j$ shows it no bite. Then the offset of $j$ exceeds $r$. By the watched point the offset of $i$ is at most $m$. So $i$ goes neither to a closed click nor over a horn. It comes from a closed click. But then both remembered clicks were closed towards each other, and by induction this never happens. Hence each change is a legal click. Several discs may change at once, and the clicks can then be made in any order, as the Lean proof shows. At a whole position the memory is the position. ∎

[`BittenDiscs.lean`](../../proofs/BittenDiscs.lean) checks this for motions in small steps on a fine scale (`whole_clicks`, `turns_kept`) and the converse (`glide_iff_whole`). Only the sampled positions have to be legal. A continuous motion of finitely many discs is uniformly continuous, so it has samples with steps as small as wanted. Rounding the samples to a fine scale adds one unit to $m$ and $r$. The strict inequalities leave room for both.

## The free set

This section treats one bite on each disc. Let disc 1 be $a\ge0$ and disc 2 be $b\ge0$ off their bites, both turned in the same sense. Put $k=D/R$, $q=(2Re+e^2)/(4RD)$ and

$$g(a)=m+\frac a2+\arcsin\left(\frac{q}{\sin(a/2)}-k\sin\frac a2\right).$$

If the argument exceeds 1, take the arcsine as a right angle. Below −1 the bite of disc 1 covers nothing of the rim of disc 2.

- **Same sense.** The discs are apart exactly when $b\le g(a)$ and $a\le g(b)$, or one offset is at most $m-f$.
- **Opposite sense.** They are apart exactly when one offset is at most $m-f$. In Elbow Room this is 2.08°, the allowed click error.

**Why.** Disc material meets when part of the lens of overlap lies outside both bites. If such a part exists, its convex hull has a corner on the edge of the lens, because the arcs of two bites give it at most two corners elsewhere. So it is enough that the two rim arcs of the lens are covered. On the rim of disc 2 write a point as an angle $\psi$ from $P$. The own bite covers $[b-m,b+m]$. The bite of disc 1 covers $\psi\le g(a)-m$. They cover the arc $[-f,f]$ together exactly when $b-m\le g(a)-m$, or one alone covers it. ∎

Both discs can be off by at most $s$ at once, where

$$\tan\frac s2=\frac{\sin m+\sqrt{\sin^2m+12q(\cos f-q)}}{6(\cos f-q)},\qquad\text{without clearance}\quad \tan\frac s2=\frac{\tan f}{3}.$$

For Elbow Room $s=20.97°$. This explains the earlier test on a 2 degree grid, in which one disc of each pair was within 30 degrees of a bite. No shape of bite gives less than the value without clearance, because a bite must at least remove the overlap.

## Theorem B. Loops

**This is a draft with a known gap.** The step "two different pairs of bites cannot share the work" below is false in general. Take two discs that both have bites on neighbouring clicks for each other. One pair of bites can clear the rim of one disc while the other pair clears the rim of the other disc. A computation found such free positions which the formula for single bites calls collisions, for example $f=35°$, $d=90°$, no clearance, offsets $25.5°$ and $27°$ in the same sense. So the free set is larger than the proof assumes, and the star shape is not proved there. The collisions that Theorem A needs are not affected, since they come from the watched point.

What the rest still gives without the gap: inner coverage and outer exclusion hold, and the last formula of the [retraction](crossbar_retract.md) uses only these two. It maps the legal space onto the click complex and fixes the complex. So distinct loops of the complex stay distinct. Only extra loops or pockets are not excluded.

The statement and proof as drafted:

**Let equal discs with equal clicks have at least four clicks a turn, and let $m<d/2$.** Slots are allowed. Then the legal space of any board strongly deformation retracts onto the cubes whose corners are legal whole and half clicks. A half click counts as closed, except inside a slot. So components, loops and all higher shape agree.

### The three conditions

The [retraction](crossbar_retract.md) asks for inner coverage, outer exclusion and convexity inside cells. Here the first two hold and the third fails. The boundary of the collision set has an inward corner at $a=b=s$. But its proof uses convexity only to join a colliding point to the pivot of its face by a colliding segment. So it is enough that

3′. in every face of a cell, the collision set is **star-shaped about the pivot**.

In the proof, $p$ is the pivot of the face in which the motion currently runs and $z(u)$ lies on the segment from $p$ to $z(v)$. This is exactly 3′.

### Proof

With at least four clicks $m<45°$, so $f<45°$ and $k\cos m\ge 2\cos^2m>1$. Since $2k\cos m=1+k^2-(1+e/R)^2$, this gives $D^2\ge R^2+(R+e)^2$, hence $r<m<d/2$. Split each click into two cells at the half click and put the pivot at a distance $c$ from the whole click, a little less than $d/2$.

**Inner coverage.** Within the pivots around closed stations both offsets are at least $c>m>r$. The watched point collides.

**Outer exclusion.** At a whole click with a bite the offset is 0, and the pair is free.

**Two bites of one disc never cover the neighbour's rim together.** By the growth of $\beta$ two neighbouring bites are disjoint inside their disc. An arc cannot be covered by two disjoint closed sets that both meet it. So in the free set above one bite of each disc decides. **(Gap.)** Two different pairs of bites were thought not to share the work either. That would need $d-y\le g(x)$ and $d-x\le g(y)$ with offsets $x,y$ between $m-f$ and $r$, so $2d\le x+g(x)+y+g(y)$. Each of $x+g(x)$ is convex there (next step) and at most the larger of its end values $2m$ and $m+r$, which are below $d$. This overlooks the case $x\le g(d-y)$, $y\le g(d-x)$, in which each disc uses one near and one far bite.

**The slope.** Put $w=m-g$. Then $w(r)=0$, because $r$ is where the bite of disc 1 just reaches $P$. The function $g$ falls for all $a$: with $\sigma=\sin(a/2)$ this is $(k+q/\sigma^2)^2\ge1+4kq$, which follows from $k-q\ge1$. Between $m-f$ and $r$ the function $w$ is concave. To see this, write $q=\rho\sigma^2$ with $\rho\ge k-1$. If $\rho\ge k$ it is clear. Otherwise put $u=k-\rho\in(0,1]$, $v=k+\rho\ge1$ and $C=\cot^2(a/2)$. The sign of $w''$ is settled by $v+2\rho C\ge uv^2$. Here $r\le60°$, so $C\ge3$, and $2\rho=v-u$, so it suffices that $uv^2-4v+3u\le0$. This expression grows with $u$. For $v\le3$ use $u\le1$, which gives $(v-1)(v-3)\le0$. For $v>3$ use $u\le4-v$, since $k<2$, which gives $(4-v)(v^2+3)-4v$, zero at $v=3$ and falling.

Therefore, for $m-f\le a\le r$ and any $c\ge m$,

$$g(a)-c\le -w(a)=w(r)-w(a)\le w'(a)(r-a)\le|g'(a)|(c-a).$$

**Star shape.** This says that the tangent to the curve $b=g(a)$ at each of its points passes below the pivot $(c,c)$. Walking from a boundary point towards the pivot one therefore enters the collision set, so a segment that starts in it never leaves. For $r<a\le c$ the same holds because $g(a)\le m\le c$ and $g$ falls. For $a$ between $c$ and $d/2$ choose $c$ so near $d/2$ that the part of the segment near the curve stays above $g(c)<c$. The curve $a=g(b)$ is the mirror image, and a union of sets with this property about one pivot has it.

In a cell where the senses are opposite, the next bite of disc 2, at $d-b$ on the other side, takes part. There the free part is $d-b\le g(a)$. The second demand $a\le g(d-b)$ holds by itself. To see this let $b'=g(a)\ge m$, $\sigma=(a+b')/2$, $\delta=(b'-a)/2$. Subtracting the two distance conditions turns the claim into $\sin m\,(2\cos\delta-\cos\sigma)\ge\sin\sigma\,(k-\cos m)$. At $a=m-f$ there is equality. Along the curve $\delta$ falls, and $\sigma\le m$ by the convexity above. For $\sigma\le m$ the difference of the two sides does not fall when $\sigma$ falls, because $\tan m\le(k-\cos m)/\sin m$ is the same as $k\cos m\ge1$. The slope inequality with $c$ just below $d/2$ then gives the star shape in this cell, now with the distance to the pivot measured from $d-c\ge c$.

If one disc is closed at both ends of its cell, its offset stays at least $d/2$. The boundary is the same curve read from the other side, and its tangent passes the pivot on the same side. In faces with a fixed half click the collision set is an interval that ends at the half click and contains the pivot. If both discs are closed at both ends, the whole cell collides. ∎

**With printed clearance.** Suppose a print loses up to $\eta$ everywhere, or an axle has play $\eta$. The smallest solid that can be left is the disc of radius $R-\eta$ with bites of radius $R+e+\eta$. This is the same family with $R-\eta$ and $e+2\eta$. So Theorem A holds for any such print if it holds for these numbers, and if the bites still clear. One millimetre of loss changes Elbow Room to $m=28.14°$ and $r=20.93°$, still below 30°. This also covers horn tips rounded with radius 1 mm.

## Theorem C. The exact limit

Equal discs, $D^2\ge R^2+(R+e)^2$, and no bites on neighbouring clicks for the same neighbour. Let

$$d^*=\min_a\big(a+g(a)\big),\qquad a\ge m-f .$$

**Whole clicks reach everything on every board exactly when $d>d^*$.** For $d>m+r$ this is Theorem A, for $d\le d^*$ it is the path below. Between $d^*$ and $m+r$ it is a draft, because the bites of one disc were treated one at a time. Here $d$ is large enough for the click rule itself, $d>s$. Always $d^*\le m+r$. Without clearance $d^*=f$.

**Above.** Take $a_0$ with $a_0+g(a_0)<d$. Since $g$ falls, offsets of at least $a_0$ and $d-a_0$ collide. Use $a_0$ for $A$ in the proof of Theorem A.

**Below, the sneaky path.** Take a closed ring with an even number of discs in which each touches the next and the one before. Give each disc a bite that faces the next disc, and another that is one click short of facing the disc before. Let neighbours click in opposite senses. Each disc now waits for the next one to show a bite, so no disc can click. Let all turn together by the angle $a$. Each pair has offsets $a$ and $d-a$ in the same sense, and both $d-a\le g(a)$ and $a\le g(d-a)$ hold because $d\le d^*$. So the ring turns through to the position in which every disc faces the one before. For an even number $n$ of clicks a regular ring of $n$ discs fits, otherwise one of $2n$. Discs that are not neighbours stay apart since $D\cos m\ge R$. ∎

With no clearance $a+g(a)$ is concave, is $f$ at $a=0$ and at least $f$ at $a=f$, so the minimum is $f$.

**An example to build.** Discs as in Elbow Room but with ten clicks of 36°. Axles at the corners of a rhombus with side 50.75 mm and angles 72° and 108°. Counted from the direction of the next disc, the discs at the 72° corners have their second bite at 108° and turn clockwise. Those at the 108° corners have it at 72° and turn counterclockwise. No disc can click alone. All four turn through together. [`test_bitten_discs.py`](../../lab/test_bitten_discs.py) checks the path with the closed form and again with points of every lens. Here $d^*=38.27°$.

| Clicks of the Elbow Room discs | Half positions |
|---|---|
| 4, 5, 6 | useless for positions and turns on every board |
| 7, 8, 9 | useless for positions and turns without a horn between neighbouring clicks |
| 10 or more | a locked even ring turns through |

A ring whose discs all turn the same way cannot pass like this, because then the senses at each contact are opposite. So an odd ring is safe from this path.

## The rule these discs play

Say that disc $i$ **waits** for $j$ if $j$ shows it no bite. Of two touching discs at most one waits for the other. A disc without slots clicks only when it waits for nobody. So discs that wait in a circle never move again, whatever the others do (`waiting_ring`). The sneaky path of Theorem C breaks exactly such a circle.

- **All or nothing.** If each click is open to all neighbours or closed to all, the closed discs form an independent set and the open ones a vertex cover. Every closed disc can open at once, so all positions are joined, with at most one turn for each closed disc at the start and at the end. The puzzle is easy. Independent sets become hard when their size has a floor or when tokens slide: [both are PSPACE-complete on planar graphs of degree three](https://arxiv.org/html/2510.24226v1) (survey in the introduction). These discs count nothing, so they need bites for single neighbours to be hard.
- **Two clicks for each disc.** Each pair rule is then a clause of two literals. Every move towards the goal is safe and the shortest play is easy to find, see [three positions](../bars/three_positions.md).
- **Keister's [locking disc puzzle](https://patents.google.com/patent/US3637215)** has discs with concave quarter cuts in a row on a slide. A disc turns only when its neighbours' cuts face it. It plays the Chinese rings.

## How hard such boards are

**Deciding whether one position of a board can be turned into another is PSPACE-complete, for equal discs with twelve clicks, each touching at most three others.** It stays so for continuous motion of the real outlines when $m<15°$.

Reduce from [constraint logic](https://arxiv.org/abs/cs/0205005) on planar graphs with AND and OR vertices. An edge points to one of its ends. An AND vertex needs its strong edge or both weak ones pointing in. An OR vertex needs one of three. One edge flips at a time.

- **Edge.** A chain of discs with one bite each. Each faces the disc before, or the disc after, or neither.
- **OR.** Neighbours at 0°, 120°, 240°. Twelve clicks numbered from 0, bites at 0 1, 3 4, 6 7, 9 10, each pair joined to a slot. At every click the disc is closed to exactly one neighbour. One click either way passes this to either of the other two, and the third looks into a slot meanwhile.
- **AND.** Neighbours at 0°, 90°, 180°, the strong edge at 90°. Two opposite bites. At every click the disc is closed to the strong edge or to both weak ones, and both cases occur.

Say that an edge points to its end $u$ if its first disc shows $u$ a bite, and otherwise to the other end. If the vertex disc at the far end is closed to the chain, the last disc of the chain faces it, so every disc faces that way, and the edge points there. So each disc position gives a legal orientation, and one click flips at most one edge. Conversely, let all discs of each chain face the end to which the edge points. Before an edge at $u$ flips, the other edges at $u$ suffice, so the disc of $u$ can first turn until it is open to this edge. Then the discs of the chain turn one after another, beginning at $u$. Each has both neighbours facing it at that time.

Draw the planar graph on the square lattice with room around each vertex. The OR disc has two arms at 120° and 240°. One goes back to the lattice by steps at 120°, 180°, 180°, 240°, the other by 240°, 270°, 270°, 180°, 180°, 120°. Discs that are not neighbours keep a distance above $1.1\,D$, which the program checks. With $m<15°$ the discs have $2R<1.1\,D$, and Theorem A applies. Membership in PSPACE is clear, since a position is a list of clicks. ∎

## What is not covered

- **The marble.** Elbow Room's marble jams two wheels while it crosses. That contact is not a disc contact, and a wheel with the marble in its mouth was not treated.
- **Loops.** Theorem B has a gap. Also for $m\ge d/2$ and $m+r<d$: There whole clicks reach all positions, but closed pockets of half positions may exist that no whole position reaches.
- **Discs of different size.** Theorem A covers them, Theorems B and C do not.
- **Separate bites only.** The hardness uses slots. Without slots every click needs a bite from all neighbours. How hard such boards are is open.

## Run

```
python lab/bitten_discs.py        the table for Elbow Room and its trimmed version
python lab/test_bitten_discs.py   all checks, a few seconds
```

The tests compare the closed form with points of the lens on 3,000 random pairs, the slope inequality and the swapped demand on 300,000 random designs, and the components and Euler number of 40 random pairs of discs on a fine grid with the click complex. Six clicks are checked in exact fractions.
