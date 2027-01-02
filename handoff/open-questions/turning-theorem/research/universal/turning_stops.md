# Where a partial turn can stop

**Result in plain words.** One layer of a twisty puzzle is turned partway. Another layer that reaches into it can turn
only if the turn has carried some present cut exactly onto the cut of that other layer. So both cuts have the same
depth and their axes the same distance from the axis that is turned, and the angle is the one between the two axes as
seen along the turned axis. The stops form a finite list. At the start the list can be read from the axes and depths
with a protractor, and every angle on it works. Later the same list is read from the cuts as they now lie, together
with the arcs on which pieces are apart.

## Unfinished, and what is certain

| Part | Status |
| --- | --- |
| The list in any position, the exact test, the exact list from the start, the count $2m^22^n$, pairs without effect, the Helicopter Cube (Theorems 1 to 3 for caps on a ball) | lean, [TurningStops.lean](../../proofs/TurningStops.lean) |
| The same for solid balls with planes, cones and other surfaces, for carved shapes and for several turns standing partway | written, complete |
| Every play is a walk between stops | lean, [StopLists.lean](../../proofs/StopLists.lean), see [stop_lists.md](stop_lists.md) |
| Two crossing caps cannot turn at the same moment (Theorem 4) | written, for two turns only |
| At most $(m-1)(m-2)+1$ stops for one turn, attained, and at most $2m^{5/2}+32m^2+m$ for all turns | written, the attained case also computed for $m=9$ |
| Table of the standard axis systems | computed exactly by [turning_stops.py](../../lab/turning_stops.py), with [tests](../../lab/test_turning_stops.py) |

Open, one line each:

- **Motions with more than two moving zones.** Show that every motion of the pieces of a full ball is a sequence of turns about
  circles that do not cross. Next step: at a corner of the moving zones compare the relative velocities, as in Theorem 4.
- **The total number of stops.** The bound $m^{5/2}$ is probably not sharp. Next step: count isosceles triangles on the sphere.
- **Lean for planes and cones.** Replace the three points by three points of a patch that are not on one line.

**Credit.** Designers list such stops for each axis system. See [Earlier work](#earlier-work). No earlier statement or proof
of the general rule was found.

## The model

- **Solid.** An open set $E$ around a center, for example a ball. Every turn goes around a line through the center.
- **Turn $i$.** A unit axis $a_i$ and an open region $C_i$ that every rotation about $a_i$ keeps in place. Its *cut* is
  the boundary $S_i$. Near every point of the cut there are points of $C_i$ and points outside its closure.
- **Typical cuts.** On the surface of a ball the cut is the circle $x\cdot a_i=h_i$ and the region is the cap
  $x\cdot a_i>h_i$. In a solid ball the cut is the plane $x\cdot a_i=h_i$ or the cone $x\cdot a_i=h_i|x|$. The number
  $h_i$ is the *depth*. The pairs $(a,h)$ and $(-a,-h)$ describe the same cut surface.
- **Walls.** The set $W$ of points where pieces are apart. It is closed in $E$. At the start it is the union of all
  cuts. Pieces are the connected parts of $E$ without $W$.
- **Open.** Turn $j$ is open if no piece has points both in $C_j$ and outside its closure.
- **After a turn.** If turn $i$ is open and goes by the angle $t$, let $R$ be that rotation. The walls inside $C_i$ move
  with $R$ and the others stay.

**Lemma 1. Turn $j$ is open exactly when its whole cut is wall.** *Proof.* If a point $p$ of $S_j$ is not a wall, a small
ball around $p$ lies in one piece and has points on both sides. If $S_j$ lies in $W$, a piece does not meet $S_j$. It is
connected, so it lies in $C_j$ or outside its closure. ∎

Pieces may be glued together. Then take away the walls inside a glued piece. The lemma still shows that an open turn has
all of its cut in $W$, and only this half is used for the finite list.

**Lemma 2. A patch of a cut remembers its axis.** Let $U$ be a smooth patch of surface that belongs to a surface of
revolution about $a$ and to one about $b$, both through the center. Then $a=\pm b$, or a part of $U$ lies on a sphere
about the center.

*Proof.* Let $a$ and $b$ be independent. At every $x$ in $U$ both $a\times x$ and $b\times x$ are tangent to $U$. Their
cross product is $(x\cdot(a\times b))\,x$. If $x$ is not in the plane spanned by $a$ and $b$, the tangent plane at $x$ is
therefore perpendicular to $x$. Not all $x$ near a point of $U$ lie in that plane: otherwise $U$ is part of it, and the
tangent vector $a\times x$, which is perpendicular to the plane, must vanish on an open part, so $x$ is parallel to $a$
there. That is impossible. So on some open part of $U$ the distance $|x|$ has derivative zero and is constant. ∎

For the typical cuts a patch fixes the depth too. On the surface of the ball three points are enough: the axis of a
circle through three different points $x,y,z$ is parallel to $(y-x)\times(z-x)$, which is not zero because a line meets a
sphere at most twice. Call a family of cuts *rigid* if two cuts that share a patch are equal. Circles on the ball are
rigid. So are planes and cones with their tip at the center, also together.

## The finite list

Turn $i$ **can block** turn $j$ if the cut $S_j$ enters the region $C_i$ and $a_j\ne\pm a_i$.

**Theorem 1. The list, in any position.** Let the walls be covered by finitely many closed sets, each inside a *present
cut* $S_q$: a surface of revolution about an axis $b_q$ which has no patch on a sphere about the center. Turn $i$ is open
and goes by the angle $t$. Turn $j$ can be blocked by $i$ and is now open. Then the rotation carries some $b_q$ to $a_j$
or $-a_j$, and the moved $S_q$ shares a patch with $S_j$. So

- $b_q$ and $\pm a_j$ have the same distance from $a_i$,
- $t$ is the angle from $b_q$ to $\pm a_j$ as seen along $a_i$,
- for a rigid family the depths agree, with the same sign.

In particular only finitely many angles are possible.

*Proof.* By Lemma 1 the whole of $S_j$ is wall. Its part inside $C_i$ is an open part of the surface, not empty, and
covered by the moved closed sets. Finitely many closed sets without inner points cannot cover it, so one of them contains
a patch of $S_j$. By Lemma 2 its axis $Rb_q$ is $\pm a_j$. Since $R$ keeps $a_i$, the distances to $a_i$ agree. Since
$a_j\ne\pm a_i$, the two axes have a direction seen along $a_i$, and this fixes $t$. ∎

With $d=a_i\cdot a_j$ and sign $e=\pm1$ with $a_i\cdot b_q=e\,d$ and $h_q=e\,h_j$, the angle is given by

$$(1-d^2)\cos t=e\,b_q\cdot a_j-d^2,\qquad (1-d^2)\sin t=e\,a_i\cdot(b_q\times a_j).$$

**Theorem 2. From the start the list is exact.** All cuts run through and form a rigid family. Let turn $i$ be able to
block turn $j$. Then turn $j$ is open after turn $i$ by $t$ **exactly when** the rotation carries some cut $S_k$ of the
puzzle onto $S_j$. No further condition on arcs is needed.

*Proof.* If $j$ is open use Theorem 1 with the cuts of the puzzle, and rigidity. Conversely let $RS_k=S_j$. Inside $C_i$
the cut $S_j$ is the moved part of $S_k$, which is wall. Outside $C_i$ it is the old $S_j$, which is wall. ∎

So every stop of turn $i$ comes from two axes at one distance from $a_i$ and with one depth. This needs no picture of the
pieces.

**Theorem 3. The exact test in any position.** The present cuts form a rigid family. Let turn $i$ be open and able to
block turn $j$. Then turn $j$ is open after turn $i$ by $t$ exactly when both hold:

1. the part of $S_j$ outside $C_i$ is wall already,
2. some present cut $S_q$ has $RS_q=S_j$, and its part inside $C_i$ is wall.

*Proof.* The new walls contain $S_j$ exactly when its outside part is wall before the turn, and its inside part, turned
back, is wall before the turn. The part turned back is the inside part of $R^{-1}S_j$. By Theorem 1 and rigidity
$R^{-1}S_j$ is a present cut. ∎

**The data that are needed.** A finite list of present cuts, each with its axis, its depth and the part of it that is
wall. On the surface of a ball that part is a finite set of arcs, stored by their end angles. A turn by any angle, also one
that stops nowhere special, splits every arc at most at the two points where its circle crosses the turned circle, and
replaces a cut by at most two. So after $n$ turns from the start a puzzle with $m$ turns has at most $m2^n$ present cuts.
Every position reached by any turns has a finite list of next stops, and the list is computed from these data.

## What a stop list does not depend on

For every pair exactly one case applies to turn $i$ and turn $j$.

| Case | Effect of turning $i$ on turn $j$ |
| --- | --- |
| $S_j$ does not enter $C_i$ | None. Turn $j$ is open afterwards exactly when it was open before, at every angle. |
| $a_j=\pm a_i$ | None, for the same reason. The cut $S_j$ is carried to itself. |
| otherwise | Finitely many angles, by Theorem 1. |

- **Regions inside each other.** If $C_i$ lies in $C_j$, the small turn never blocks the large one. The large one carries
  the small cut along, so the small turn has a finite list of angles of the large one.
- **Cuts through the center.** A cut with depth 0 equals its mirror image. So an axis may land on $-a_j$. This is the only
  place where the sign $e=-1$ gives something that is not seen for caps with positive depth.
- **Spheres about the center.** Every turn keeps them, so they block nothing. If the shared part of a cut consists only
  of such a sphere, turn $i$ does not affect turn $j$.
- **Carved shapes.** A cube-shaped puzzle is a ball with material removed. Ask for walls only where there is material.
  Theorem 1 holds as soon as the shared part has a patch in the material. A listed angle of the full ball still works,
  because carving removes only obstacles.
- **Flat puzzles.** Discs in a plane obey the same rule with centers in place of axes. See
  [flat_disc_stops.md](flat_disc_stops.md).

**Several turns that stand halfway at once.** Let turns $1,\dots,r$ have disjoint regions, all open, and let them go by
$t_1,\dots,t_r$. Turn $j$ is then open exactly when the part of $S_j$ outside all these regions was wall and, for every
$s$, the part of $S_j$ inside $C_s$ is wall after turn $s$ alone. The walls in $C_s$ depend on $t_s$ only. So the
conditions do not mix. From the start, turn $j$ is open exactly when each standing turn that can block it is at an angle
on its own list for $j$. Turns about one axis whose regions overlap act like separate layers, and the angle that counts is
the total angle of each layer.

## Every play is a walk between stops

Let every two regions be disjoint or such that each of the two turns can block the other. Equal caps are always of this
kind: circle $j$ enters cap $i$ exactly when the axes are closer than twice the radius. [StopLists.lean](../../proofs/StopLists.lean)
proves that any play by any angles leads to a position that is also reached as follows, in no more turns. First a walk in
which every turn stops where the part of some crossing cut inside its region is wall. Then some open turns with disjoint
regions, by any angles. Theorem 1 uses only that part of the cut. So it shows that the first walk has finitely many
choices at each step, and lists them.

Together: a jumbling puzzle of this kind is a graph in which every vertex has finitely many neighbors, and every other
position is a vertex with a few disjoint regions turned freely.

The assumption excludes regions inside one another about different axes. There a small region can rest at any angle while
a large one carries it away and other turns follow.

## Two turns that move at the same time

**Theorem 4.** Take two caps on a full ball whose circles cross in two points, both turns open. Suppose that no two walls
touch without crossing at these points. There is no motion in which, at all small times after the start, the pieces
outside both caps rest, those only in cap $i$ are turned by $i$, those only in cap $j$ are turned by $j$, both angles are
not zero, and the pieces in both caps move in any continuous way.

*Proof.* Pieces never overlap, and together they fill the ball because its volume does not change. Look at the surface.
Let $R_i,R_j$ be the two small rotations and $p$ a crossing point. Say that $i$ goes in at $p$ if $R_i^{-1}p$ lies outside
cap $j$, and goes out if it lies inside. Use the same words for $j$ and cap $i$. At the second crossing point both answers
change.

*Both go in at one of the points.* Call it $p$. A neighborhood of $p$ misses $R_iC_j$ and $R_jC_i$. Its points in
$C_i\cap C_j$ then belong to the moved part of cap $i$ alone and to the moved part of cap $j$ alone. So pieces overlap.

*Otherwise* $i$ goes in and $j$ goes out at one of the points, $p$. Near $p$ the points of $C_i$ are covered by the moved
part of cap $i$ alone, and the points outside both caps by resting pieces. The points in $C_j$ and outside $C_i$ are
covered by neither part, so pieces that started in both caps must cover them. There are finitely many pieces, so the
closure of one such piece $P$ contains $p$ and lies near $p$ in the corner outside $C_i$ and inside $C_j$. The piece $P$ has no corner of
angle zero near $p$. So there are fixed numbers, independent of the time, such that it contains a sector with tip $p$, a
fixed angle and a fixed radius. The middle ray of this sector leaves the circle $S_i$ at a fixed angle and ends at a fixed
distance from cap $i$. But at small times $P$ is as close as we like to its start, which lies in the closure of cap $i$. ∎

So turns that can block each other take place one after the other. Motions in which more than two zones have different
speeds are not covered.

## How many stops

Let the cuts be caps with positive depth and $m$ different axes.

- **One turn.** From the start turn $i$ has at most $(m-1)(m-2)+1$ stops, counting 0. Every ordered pair of other axes
  gives at most one angle. This is attained for every $m\ge3$: put all other axes at one distance from $a_i$, with equal
  depths and with directions around $a_i$ whose differences are all different, and make the caps wide enough to overlap.
- **All turns together.** At most $2m^{5/2}+32m^2+m$. So not every turn can have a list of full length.
- **Later.** With $q$ present cuts turn $i$ has at most $(m-1)q$ next stops. With cuts through the center double this.

*Proof of the second bound.* Let $n$ run over the numbers of axes on the circles around the axes. We bound the sum of
$n(n-1)$. Circles with $n\le2\sqrt m$ give at most $2\sqrt m$ times the sum of all $n$, which is at most $m^2$. Now take
$s\ge2\sqrt m$ and $N$ different circles with at least $s$ axes each. Keep $s'$ axes on each, where $s'$ is $s$ rounded up. Two circles share at most two points.
Counting pairs of circles at each axis gives $N^2s'^2/m\le Ns'+2N^2$, so $N\le2m/s'\le2m/s$. A circle has at most two of the axes as
centers. Circles with $s\le n<2s$ therefore give at most $2(2m/s)4s^2=16ms$. Sum over $s=2\sqrt m,4\sqrt m,\dots$ up to
$m$ to get $32m^2$. Add one stop 0 for each turn. ∎

## The standard axis systems

All cuts have the same depth. The list of turn $i$ uses each group of axes at one distance $D$ from $a_i$ separately.
The group counts as soon as the radius of the caps is larger than $D/2$. Stops at which the whole system of axes lies as
before are in the third column. Each stop also occurs with the other sign. Angles are in degrees.

| Axes | Number | Stops that keep the system | Group: distance, number of axes, needed radius | Further stops |
| --- | --- | --- | --- | --- |
| tetrahedron faces or corners | 4 | 120 | 109.47, 3, 54.74 | none |
| cube faces, octahedron corners, tetrahedron edges | 6 | 90, 180 | 90, 4, 45 | none |
| cube corners, octahedron faces | 8 | 120 | 70.53, 3, 35.26 and 109.47, 3, 54.74 | none |
| dodecahedron faces, icosahedron corners | 12 | 72, 144 | 63.43, 5, 31.72 and 116.57, 5, 58.28 | none |
| cube edges, octahedron edges (Helicopter Cube) | 12 | 180 | 60, 4, 30 and 120, 4, 60 | 70.53, 109.47 (cosines 1/3, -1/3) |
| | | | 90, 2, 45 | none |
| icosahedron faces, dodecahedron corners | 20 | 120 | 41.81, 3, 20.91 and 138.19, 3, 69.10 | none |
| | | | 70.53, 6, 35.26 and 109.47, 6, 54.74 | 44.48, 75.52, 164.48 (cosines (3√5-1)/8, 1/4, -(3√5+1)/8) |
| dodecahedron edges, icosahedron edges | 30 | 180 | 36, 72, 108, 144, 4 each, half of that | 63.43, 116.57 (cosines 1/√5, -1/√5) |
| | | | 60 and 120, 4 each, 30 and 60 | 41.81, 138.19 (cosines √5/3, -√5/3) |
| | | | 90, 4, 45 | 90 |

The Helicopter Cube list is therefore 0, ±70.53, ±109.47 and 180, at every depth at which neighbors overlap. The table is
computed exactly in numbers $p+q\sqrt5$. Systems with several kinds of axes need the same program with all axes in one
list. Only axes with equal depth are compared.

## What was checked by program

- The list of Theorem 2 against a scan of turn angles in steps of 0.1 degrees, for the Helicopter Cube and the faces of the
  octahedron, icosahedron and tetrahedron. The scan uses no circles. It takes points back through the history of turns.
- Theorem 3 on 24 random plays of seven turns of the Helicopter Cube, with stops and with arbitrary angles, at two depths,
  and on three later positions with a scan.
- The attained bound for nine axes: 57 stops.
- Published numbers. The Jumble Prism has the stops 0, ±82.8 and ±138.6 with cosines 1/8 and -3/4, as Galla lists them.
  The Hexapod has 7 stops on six axes and 6 on three, as its museum entry says. The first stop in between of the icosahedron with turning faces is
  44.477512 degrees, as in a public simulator.

## What the Lean file says about a puzzle

[TurningStops.lean](../../proofs/TurningStops.lean) is checked after `proofs/FourSelectors.lean`, which supplies ordered fields. It works in any ordered
field, so also for the real numbers. A puzzle is a list of circles on the unit sphere. A position is its set of walls. A
turn is open when its circle is wall. That this means the same as "no piece crosses the cut" is Lemma 1, written only.

- `stop_carries` and `next_stops` are Theorem 1, `start_read` is Theorem 2, `next_exact` is Theorem 3.
- `reach_stops` adds that after any $n$ turns by any angles all next stops belong to a list of $2m^22^n$ angles.
- `helicopter`: at every depth at which neighbors overlap, some edge layer that layer $(1,1,0)$ can block is open exactly
  when the cosine is 1, -1, 1/3 or -1/3, with both signs of the sine. `helicopter_overlap` gives the depth $8/7$ on an
  axis of length $\sqrt2$, a cap radius of about 36 degrees, as an example.
- `helicopter_matrix`: the turn by 70.53 degrees is a third of the matrix with rows $(2,1,2),(1,2,-2),(-2,2,1)$.

**From the surface to the solid.** Let a solid ball be cut by surfaces of any shape inside, as in real mechanisms. If turn
$j$ is open, the circle in which its cut meets the surface of the ball is wall. So the finite list of the Lean file holds
for the solid whenever these circles enter the caps on the surface. That a listed angle really opens the turn needs the
whole cut, and is Theorem 2 for planes and cones.

## Earlier work

| Source | What it has | What it leaves |
| --- | --- | --- |
| [Oskar van Deventer and Bram Cohen, Twisty Puzzles that Jumble, 2010](https://mail.twistypuzzles.com/articles/other-twistypuzzlesthatjumble) | The word jumble. Edges of the Helicopter Cube open a neighbor at 70.5 degrees. | No rule for the angle. |
| [Matt Galla, Jumble Prism: Shape Space Exploration and Puzzle Analysis, 2021](https://www.twistypuzzles.com/cgi-bin/link.cgi?link=4907) | The five stops of each turn with cosines 1, 1/8 and -3/4, and the graph of 495 shapes. | The angles are stated. No general rule. |
| [Tanner Frisby, A Graph Theory Approach to Permutation Puzzle Design](https://mail.twistypuzzles.com/articles/other-graphtheory-permutations/A%20Graph%20Theory%20Approach%20to%20Permutation%20Puzzle%20Design%20v1.pdf) | Axis systems as graphs of angles between neighboring axes. Defines a stop as a place where an axis may stop so that another may turn. | No proof, and no test for a given position. |
| [Museum entry of the Hexapod](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=6390) and [Bram Cohen's list of axis systems](https://gist.github.com/nathanielvirgo/c0200d4f855c891eff2cb03d02974021) | Numbers of stops for each axis. So designers compute stops from axes. | The method is not written there. |
| [Twisty-Lab](https://github.com/Mjx121418/Twisty-Lab), a simulator, with its [Helicopter Cube notes](https://github.com/Mjx121418/Twisty-Lab/blob/main/docs/helicopter-model.md) | The six stops and the fractional matrix of the Helicopter Cube, and 44.477512 degrees for the icosahedron. | No derivation. |
| [Wikipedia, Helicopter Cube](https://en.wikipedia.org/wiki/Helicopter_Cube) | After about 71 degrees the base of two groups of pieces lines up with the plane of another edge. | One puzzle. |
| [Hearn, Kretschmer, Rokicki, Streeter, Vergo, 2023](https://arxiv.org/abs/2302.12950) | Two discs with fixed turns: when infinitely many pieces arise. | Free stopping angles are not considered. |
| [Sun and Zheng, Computational Design of Twisty Joints and Puzzles, 2015](https://www.cs.columbia.edu/cg/twisty) | Joints that can turn without blocking, by symmetric turns. | The paper could not be opened here and was not read. |

[Jaap Scherphuis's page on the Helicopter Cube](https://www.jaapsch.net/puzzles/helicopter.htm) describes jumbling without angles. Searches covered stop angles,
jumbling, doctrinaire puzzles, axis systems, simulators and circles on a sphere. Forum threads were seen only as far as
they turned up in these searches.

## Related notes

- [whole_turn_axes.md](whole_turn_axes.md): in which axis systems stops partway never help.
- [stop_lists.md](stop_lists.md): all positions of a whole puzzle.
- [flat_disc_stops.md](flat_disc_stops.md): discs in the plane, with the smallest layouts in which stops matter.
- [rotations.md](../background/rotations.md): when turns need endless cuts.
