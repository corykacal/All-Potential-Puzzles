# When stopping partway never unlocks a turn

**In plain words.** On a Helicopter Cube a turn can stop at about 70.5 degrees, and then a neighboring edge turns. On a
Rubik's Cube no such stop exists. This note gives the exact test that tells the two kinds of twisty puzzles apart, and
the full list of the symmetric puzzles that pass it.

**Rule for designers.** Look straight down every axis and mark the cuts that run into that layer. If the cuts of each
kind stand evenly all the way around, and every kind has the same number of cuts, no stop in between ever helps.
Otherwise some stop in between opens another turn. Cuts are of one kind when they have the same depth and lean equally
far from the axis you look along. Count a cut through the center twice, once from each side. The rule is for puzzles in
which no turning cap lies inside a cap about another axis.

## Status

| Statement | Status |
| --- | --- |
| [Theorem 1](#the-test), the test with a protractor | written. Its use in the table was computed for about 32,000 systems |
| [Theorem 2](#stops-never-help), stops never help, and the condition is exact | Lean for every solid cut into pieces. The step from the test to the condition in Lean is written |
| [Theorem 3](#the-cube-in-full), the six face cuts of a cube at every real angle | Lean, from the ball to the result |
| Face, corner and edge axes of a cube in whole numbers | Lean |
| [Theorem 4](#the-list), the list of symmetric systems | written, with an exact table by program |
| [Systems without full symmetry](#closed-but-not-symmetric), [three caps](#a-stop-can-open-a-turn-and-still-lead-nowhere), [caps inside caps](#caps-inside-caps) | written examples, checked exactly by program |

Files: [proofs/WholeTurnAxes.lean](../../proofs/WholeTurnAxes.lean), [lab/whole_turn_axes.py](../../lab/whole_turn_axes.py),
[lab/test_whole_turn_axes.py](../../lab/test_whole_turn_axes.py). Which angles can be stops, and why the list is finite,
is the subject of [turning_stops](turning_stops.md).

**Unfinished.** No proof has had a second reading. Theorem 1, Theorem 4 and the passage from axes to Theorem 2 are not
in Lean. The next step there is the stop lemma for a ball with any finite list of cuts, which is in
[TurningStops.lean](../../proofs/TurningStops.lean) for circles, joined to `Closed` in WholeTurnAxes.lean. Caps inside
caps about another axis are not covered by the theorems.

## Setting

A ball is cut by finitely many circles on its surface, continued inward as planes or as cones from the center. A **cut**
has an axis, which is a ray from the center, and a depth. The part of the ball beyond the cut is its **cap**. A cap can
turn about its axis by any angle when no piece lies partly in it.

- No cap is larger than half the ball. A cut through the center bounds two caps. Enter it twice, once for each end of its
  axis.
- Several cuts may have the same axis. The cap then falls into layers, and "cap" below means a layer. A cut **crosses** a
  cap when its axis is on another line and its circle runs through the inside of the cap.
- **No nesting.** Two caps about different lines cross each other or have no inner point in common.
- Every cap of interest is crossed by at least one cut. Other caps turn freely and matter to nobody.
- The theorems are stated for the whole ball. A puzzle carved from it has the same axes and cuts. There a stop needs a
  match only where the cut runs through material, see [turning_stops](turning_stops.md).

**Stop lemma.** Turn one cap from the start. Another cut that crosses it is then free of pieces exactly when the turn
has carried some cut onto it. *Reason.* The arc inside the cap must be covered by finitely many turned arcs. Two
different circles meet at most twice, so one of the turned circles is the whole circle. The proof is in
[turning_stops](turning_stops.md), Theorem 2.

Fix cap $i$. Two cuts that cross it are of **one kind** when they have the same depth and the same distance from axis $i$.
By the lemma a stop of cap $i$ that opens another turn carries a crossing cut to a crossing cut of its kind.

- A turn of cap $i$ is **whole** when it carries the cuts inside the cap to cuts.
- The system is **closed** when, for every cap, each turn that carries a crossing cut to a crossing cut is whole.

## The test

**Theorem 1.** A system is closed exactly when every cap $i$ has a number $n_i$ such that each kind of crossing cut
consists of $n_i$ cuts whose axes are evenly spaced around axis $i$. The whole turns of cap $i$ are then the multiples of
$360/n_i$ degrees.

*Proof.* The axis of a crossing cut is not on the line of axis $i$, so a turn about axis $i$ is fixed by where it takes
one of them. Let $H$ be the set of whole turns. It is a group, and it is finite, because it acts on finitely many
crossing cuts and only the turn by nothing leaves one of their axes in place. So $H$ consists of the multiples of $360/n$
degrees. A whole turn keeps depth and distance, so it maps each kind to itself.

Let the system be closed. Any two cuts of a kind differ by a turn that carries one to the other. That turn is in $H$. So
each kind is a single ring of $n$ evenly spaced axes.

Now let every kind be a ring of $n_i$ evenly spaced axes. A turn that carries a crossing cut to a crossing cut stays
within its kind, so it is a multiple of $360/n_i$. Hence it maps every ring to itself and is whole. ∎

If $n_i=1$, the only whole turn is a full circle, and the cap is **idle**: while it stands anywhere else, all turns that
cross it are blocked. Call a cap **alive** when $n_i\ge2$.

## Stops never help

**Theorem 2.** Let the system be closed. Let turns stop at any angle, as long as no piece is in the way.

1. At every moment when two turns that cross are both open, the cuts inside both caps are exactly where they started.
2. Every position in which all cuts are in place is also reached by whole turns alone, in no more turns.
3. Every position is one reached by whole turns, followed by some caps without common points that stand partway.
4. With all cuts in place every turn is open. So no piece ever needs another cut, and the puzzle is an ordinary
   permutation puzzle with the whole turns as its moves.

The condition is exact. In a system that is not closed, one partial turn from the start opens a crossing turn while the
cuts have moved.

*Lean:* `closed_cuts_stay`, `whole_turns_suffice`, `normal_form`, `legal_of_home`, `closed_iff_cuts_stay`. They hold for
any solid cut into pieces with regions that turn. There "closed" means: if one region turns from the start and then a
turn of a region that meets it can be made, the first turn took the pieces inside its region to pieces.

*Idea of the proof.* A cap that stands partway blocks every cap that crosses it, because the system is closed. So nothing
that is done meanwhile touches it, and its partial turns can be added up. If the sum is a whole turn, count it as one
move at that moment. Everything else commutes with it.

**From the test to the condition in Lean (written).** The points of a piece are an open connected part of the ball
without the cuts. A point on a cut counts as a piece of its own, which never blocks anything.

*Closed by the test implies closed in Lean.* Let $s$ be a layer that was turned by $g$, and let a move turn some layer $t$
which meets $s$. Layers about one line do not meet, so $t$ has another line. Join $t$ with the neighboring layers that
make the same motion. If no edge of this union runs through $s$, then $s$ lies inside it, so inside a cap of at most half
the ball. That cap then contains circles around axis $s$, hence also everything these circles surround, and so the
whole cap of $s$. This is nesting, which is excluded. So some edge, on a cut $j$, runs through $s$. The motions on its two sides differ,
so the part of cut $j$ inside $s$ is free of pieces. By the stop lemma $g$ carried a cut onto cut $j$. So $g$ is whole, and it
takes the pieces inside $s$ to pieces.

*Closed in Lean implies closed by the test.* Let $g$ carry cut $k$ onto cut $j$, both crossing cap $s$. Then the cap of cut $j$
can turn after $g$. So $g$ takes pieces to pieces, and therefore cuts to cuts. ∎

**Two turns at once.** A move may turn several regions that do not meet, each by its own angle. Turns that can block
each other cannot go on together, see [turning_stops](turning_stops.md).

## The cube in full

**Theorem 3 (Lean, `cube_needs_no_stops`).** Take a ball of radius $\sqrt r$ with six plane cuts at distance $h>0$ from
the center, two across each of three perpendicular axes, with $r>2h^2$, so that neighboring cuts cross. Caps turn by every
angle, given by its cosine and sine in any ordered ring of numbers, such as the real numbers. Then the system is closed. The
whole turns are exactly the quarter turns. Every position with all cuts in place that stops at any angle reach is reached
by quarter turns, in no more moves.

Here the whole way from the solid to the result is in Lean. Only the fact that the real numbers obey the rules of arithmetic and order that
the file lists is not. The reason is easy to see: after a turn that is not a quarter turn, the line in
which a side cut meets the face layer touches the circle of radius $h$ around the axis at a point inside the middle piece of the
face.

For the axes alone Lean also has `faces_kept` and `corners_kept`: every rotation with rational entries about a face axis
of a cube that carries a face axis to a face axis keeps all six, and the same for the eight corner axes. And `edges_fail`: the turn about $(1,1,0)$ with
cosine $1/3$ carries the edge axis $(0,1,1)$ to $(1,0,1)$, but $(1,0,1)$ to $(4,-1,-1)/3$, which is no edge axis.

## The list

A system is **symmetric** when every whole turn of every cap carries the set of all cuts to itself. This holds by itself
for a closed system in which any two cuts on different lines cross: then cap $i$ sees all cuts except those on its own
line, and a turn about that line keeps those too.

**Theorem 4.** Let a closed system without nesting be symmetric, let every cap be crossed by a cut, and let every cap be
alive. Then its axes are axes of rotation of a prism, a tetrahedron, a cube or a dodecahedron, and the system is in this
table. Conversely every system in the table is closed. Write $D$ for the radius of a cap as an angle at the center, at
most 90 degrees.

| Symmetry | Axes | Whole turns | Closed exactly when |
| --- | --- | --- | --- |
| Cube | 6 faces, 8 corners, or both | 90, 120 | always |
| | with the 12 edges | edges 180 | $D_{edge}\le30$, so the edge caps do not meet, and $D_{edge}+D_{corner}\le90$ |
| Dodecahedron | 12 faces | 72 | always |
| | with or without faces, the 20 corners | corners 120 | $D_{corner}\le35.26$, so only the three nearest corner caps meet |
| | with the 30 edges | edges 180 | $D_{edge}\le18$, so the edge caps do not meet, $D_{edge}+D_{face}\le90$, and the corner rule |
| Tetrahedron | 4 corners, 4 faces, or both with different depths | 120 | always |
| | with the 6 edges | edges 180 | $D_{edge}\le45$, so the edge caps do not meet |
| Prism, $n\ge2$ | the 2 ends, rings of $n$ side axes at right angles to them, one or two rings | ends $360/n$, sides 180 | always, with the exception below |

- Corners and faces of a tetrahedron with equal depths are the eight corners of a cube. Its edges alone are the six faces of a cube. Two rings of $n$ with equal
  depths are one ring of $2n$.
- Different depths for different orbits are allowed, also several cuts on one axis. Then the conditions hold for every pair of depths that
  occur, and a rotation that fixes the axes must carry each depth along.
- **Exception for prisms.** Let an end cut have the same depth as a side cut at right angles to a side cap, and let both
  cross that cap. Then this cap sees four equal cuts a quarter turn apart. That is allowed only if no other side cut
  crosses it. The cube and the square prism are of this kind. So an octagonal prism with all ten cuts equal and $45<D$ fails, and
  with a slightly different depth of the ends it is closed.

So face-turning and corner-turning cubes, the Pyraminx and the Megaminx never profit from a stop, at any one depth. Face cuts
of a cube also do not with many layers. For other axes with several depths make sure that no cap lies inside a cap about another
axis. An edge-turning cube profits from stops as soon as neighboring edge caps overlap.

*Proof.* Let $G$ be the group generated by all whole turns. It permutes finitely many cuts. There are axes on two
different lines, and a rotation that fixes two such rays is the identity. So $G$ is finite. It contains rotations about
two different lines, because all caps are alive. By the classical list $G$ is the rotation group of a prism, a tetrahedron, a cube or a
dodecahedron. Each axis $i$ of a cut is fixed by some rotation in $G$ other than the identity. Let $m_i$ be the number of rotations in $G$ that fix it.
They keep cap $i$ and all cuts, so they are whole turns of cap $i$. The whole turns are in $G$. So $n_i=m_i$.

Therefore the cuts form full orbits of $G$, each with its own depth, and the axes are the rays that some rotation of $G$
fixes. For a prism these are the two ends and two rings. For the solids they are faces, corners and edges. Look from axis
$i$ at one orbit. The axes at one distance form a **shell**. The $m_i$ rotations about axis $i$ map the shell to itself
and move each of its axes, so the shell consists of full rings of $m_i$ axes. Call it even if it is just one ring. By
Theorem 1 the system is closed exactly when

1. no uneven shell crosses,
2. no two orbits with equal depth have crossing shells at the same distance.

Without nesting a shell at distance $d$ crosses exactly when $d<D_i+D_j$. So 1 says that $D_i+D_j$ is at most the
distance of the first uneven shell. These distances are in the next table. For the dodecahedron the conditions on corners
with corners and edges with edges already give $D_{corner}+D_{edge}\le53.3<54.7$. Condition 2 adds nothing for the cube and
the dodecahedron: two orbits have a shell at the same distance only at 90 degrees around a face or an edge
of a cube, or around an edge of a dodecahedron, and there condition 1 already keeps shells of equal depth from crossing. For the tetrahedron it happens exactly when corners and faces have one depth, and the symmetry is then that of a cube.

For a prism with $n$ sides the $2n$ side axes stand at equal steps of $180/n$ degrees. Around a side axis they come in opposite pairs, and so do the two ends. All shells are
even. Around an end each ring is one shell. So only condition 2 remains. Around an end the two rings have equal distance,
and equal depth makes them one ring of $2n$. Around a side axis an end and a side axis have equal distance only at 90
degrees, which is the exception. If nothing else crosses there, the four cuts are one even ring, and the
system is a cube or a square prism about another axis. ∎

**All shells**, exact in numbers $p+q\sqrt5$ and rounded here. Written as distance × number of axes. Uneven shells are in bold.
Opposite axes are left out.

| Around | Faces | Corners | Edges |
| --- | --- | --- | --- |
| Cube, face | 90×4 | 54.74×4, 125.26×4 | 45×4, 90×4, 135×4 |
| Cube, corner | 54.74×3, 125.26×3 | 70.53×3, 109.47×3 | 35.26×3, **90×6**, 144.74×3 |
| Cube, edge | 45×2, 90×2, 135×2 | 35.26×2, **90×4**, 144.74×2 | **60×4**, 90×2, **120×4** |
| Dodecahedron, face | 63.43×5, 116.57×5 | 37.38, 79.19, 100.81, 142.62, each ×5 | 31.72×5, 58.28×5, **90×10**, 121.72×5, 148.28×5 |
| Dodecahedron, corner | 37.38, 79.19, 100.81, 142.62, each ×3 | 41.81×3, **70.53×6**, **109.47×6**, 138.19×3 | 20.91×3, **54.74×6**, 69.09×3, **90×6**, 110.91×3, **125.26×6**, 159.09×3 |
| Dodecahedron, edge | 31.72×2, 58.28×2, **90×4**, 121.72×2, 148.28×2 | 20.91×2, **54.74×4**, 69.09×2, **90×4**, 110.91×2, **125.26×4**, 159.09×2 | **36, 60, 72, 90, 108, 120, 144, each ×4** |
| Tetrahedron, corner | 70.53×3 | 109.47×3 | 54.74×3, 125.26×3 |
| Tetrahedron, edge | 54.74×2, 125.26×2 | 54.74×2, 125.26×2 | **90×4** |

**What the program checked.** It tries the definition of closed directly, without the theorem, in exact arithmetic. For
each of the three solids it takes all combinations of depths 5, 10, ..., 90 degrees, rounded to thousandths of the radius,
with every subset of the orbits. For prisms with 2, 3, 4 and 6 sides it does the same. Without the cases of
caps inside caps this gives about 32,000 systems. The table was right in every connected one. In two cases with the axes of a
tetrahedron the system fell apart into the six cuts of a cube and four small caps that meet nothing.

## Few axes

- **Two lines at any angle.** Each cap sees cuts of one line only. Cuts on a line are of one kind only in opposite pairs, when the
  lines are perpendicular. So the system is closed, except when the lines are perpendicular and some of the crossing cuts of a line
  come in equal opposite pairs while others do not. All caps are alive only if the lines are perpendicular and all cuts
  come in equal opposite pairs. The whole turns are then half turns.
- **Three lines, equal cuts at both ends, all crossing.** By Theorem 4 all caps are alive in a closed system exactly if
  the lines are perpendicular, or if they lie in one plane at 60 degrees with equal depths. The program confirms it for
  all triples of 15 lines with equal and unequal depths.
- **Three single caps that cross.** Closed exactly if for each cap the other two differ in depth or distance, or lie
  opposite each other as seen along its axis.

## Closed but not symmetric

Theorem 4 needs the word symmetric. Closed systems in general have no finite list, since only neighbors matter.

- **A row.** Put four equal caps on a great circle, each 53.13 degrees after the last, with cosine $3/5$, and give them a radius of 31.8
  degrees. Only neighbors cross. The two inner caps see two opposite neighbors, so their whole turns are half turns. The
  end caps are idle. The system is closed. The two half turns together give a rotation by 106.26 degrees about the axis
  of the great circle. This is no rational part of a full turn, because $(3+4i)/5$ is no root of unity. So the whole turns generate an infinite group,
  while the pieces stay finite in number and no stop ever helps. Rows can have any length.
- **A network in which all caps are alive.** Take the six face axes of a cube and two more axes between each pair of
  neighbors, at steps of 30 degrees. Give all 30 caps a radius of 18.2 degrees. A face cap sees four neighbors a quarter
  turn apart. Every other cap sees two opposite neighbors. The system is closed, but a half turn about an axis in between
  moves other axes to places where no axis is.

So "closed" is a property of each cap and its neighbors. Chains of equal caps at equal steps that meet evenly at hubs are
closed if the caps are so small that only neighbors on a chain meet.

## A stop can open a turn and still lead nowhere

If a system is not closed, a stop that is no whole turn opens another turn at once, from the start. No condition on arcs is needed. But
this does not promise a new arrangement.

**Example.** Cut a ball only three times, by equal caps wider than 45 degrees about the axes $+x$, $+y$, $+z$ of a cube.
Cap $x$ sees two cuts a quarter turn apart, and not four. After a quarter turn of cap $x$ one of the other caps is open,
with the cut of the third in its place. When that cap turns, no other cut is in place until it is back. So the only way on is the way back. With quarter turns as units there are 28 positions, and the start is the only one
with all cuts in place.

*Why quarter turns are enough here.* All walls stay parts of the six circles around $\pm x,\pm y,\pm z$ as long as the
caps turn by quarter turns. A turn about $x$ that carries one of these circles to another is a quarter turn. At any other angle
the two crossing caps are blocked. ∎

For the Helicopter Cube the stops do lead to new arrangements. This is known from play.

## Caps inside caps

Without "no nesting" the theorem is false, even if every cap passes the test by itself and counts the cuts inside it too.

**Example.** A large cap about $(0,0,1)$ with radius 84.3 degrees contains a middle cap about $(3,0,4)/5$ with radius 31.8.
The middle cap contains a small cap about $(7,0,24)/25$ with radius 8.1. Turn the middle cap by 90 degrees and then the
large cap by the angle with cosine $-3/5$. The small cap has moved to an axis $w$ with rational coordinates. Put a fourth cap of
radius 8.1 at $w$. It lies in the large cap and meets neither of the other two. No single turn carries a cut to another cut, so each cap passes the test with $n=1$.
Yet the two stops together bring the small cap exactly to the place of the fourth, and the turn about $w$ is open although the
large cap stands at no whole turn. The program checks all of this with fractions.

So with caps inside caps one has to look at several stops together.

## Earlier work

| Source | What it has | What it leaves |
| --- | --- | --- |
| [Twisty puzzles that jumble](https://twistypuzzles.com/articles/other-twistypuzzlesthatjumble/), twistypuzzles.com, with a definition by Bram Cohen | The word *jumbles*: no finite number of extra cuts makes every turn always open. The word *doctrinaire* for puzzles that look the same after each turn | No test and no proof |
| [Glossary](https://hypercubing.xyz/glossary) and [grip theory](https://hypercubing.xyz/theory/grip-theory/slightly-wrong/), hypercubing.xyz | Doctrinaire means that every move is always accessible. The turns must permute the places that can be gripped, and an infinite group means jumbling | Turns are fixed in advance. Stops in between and shallow cuts are not treated. The row above has an infinite group and does not jumble |
| [A graph theory approach to permutation puzzle design](https://mail.twistypuzzles.com/articles/other-graphtheory-permutations/A%20Graph%20Theory%20Approach%20to%20Permutation%20Puzzle%20Design%20v1.pdf) | Puzzles with more than one angle between neighbors tend to jumble | A tendency. Theorem 1 replaces it. Face and corner cuts of one cube have several angles and are closed |
| Sun and Zheng, [Computational design of twisty joints and puzzles](https://www.cs.columbia.edu/cg/twisty/), 2015 | Builds puzzles from the rotational symmetry of a solid | The paper could not be opened, so its classification was not compared |
| The list of finite rotation groups, classical | Used in Theorem 4 | |
| [discrete_turns](../background/rotations.md#when-turns-need-endless-cuts) | A finite group never needs endless cuts | The turns are fixed in advance |

No earlier proof of the test, of the table or of the statement that stops never help was found. The search covered the
words jumbling, doctrinaire, fudged, axis system, partial turn and symmetry together with twisty puzzles.

## Open

- Closed systems in which every $n_i\ge3$ and which are not symmetric: none is known here.
- A test for caps inside caps about other axes.
- For a system that is not closed: when does a stop lead to a new arrangement with all cuts in place?
