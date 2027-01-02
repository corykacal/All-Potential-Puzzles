# The complete list of stops of a twisty puzzle

A turn of a twisty puzzle can stop at any angle. This note shows that only finitely many stops matter, how to list all of
them, and that the list loses nothing. With the list a puzzle with partial turns is a finite graph like any other. It can
be counted, solved and redesigned by the usual searches.

**In short.**

1. **Complete.** Any play with any partial turns, several at once too, is a play that stops only on the list. It needs no
   more turns, so shortest solutions survive.
2. **Finite.** The list is finite for every puzzle on a ball whose caps are not nested, with an explicit bound.
3. **The obvious rule is wrong.** It is not enough to stop where some other turn has just become open. On the Helicopter
   Cube that rule loses 78,528 of 118,401 branching shapes. A turn must stop wherever it clears its own part of another cut.
4. **Smallest.** The stops that no list can drop are the branches, the shapes in which two turns that cross are open.
5. **Counts.** The [program](../../lab/stop_lists.py) gives exactly the published 14,098 shapes of the Helicopter Cube and
   1,847 of the Jumble Prism. Those lists contain stops that help nothing. Without them 5,547 and 1,280 shapes remain, and no
   shape gets farther away.

## Unfinished, and what is certain

| Part | Status |
| --- | --- |
| Theorem 1, the list is complete and keeps shortest solutions | lean, [StopLists.lean](../../proofs/StopLists.lean) `stop_list_complete`, for pieces of any outline and any rigid turns |
| Where all other positions lie, turns made together, nothing happens between branches | lean, same file, `every_position`, `turns_together`, `quiet_step` |
| From a motion in time to a play (section 1) | written |
| Which angles have to be tried | lean and written in [turning_stops.md](turning_stops.md) |
| Theorem 2, the list is finite, with a bound | written. Its key step was tested on about 18,700 positions of seven puzzles |
| Theorem 3, which stops can be dropped | part 2 written with one step in Lean, part 1 written |
| All counts | computed in exact arithmetic by one program, complete searches |
| The list is complete for the two solid puzzles whose pieces stick out | Theorem 1 plus a numeric check, section 5 |

Next steps, one line each:

- **Finiteness in Lean.** Start with Lemma A for a finite set of arcs on circles. Theorem 2 then only counts trees.
- **Solids.** Replace the numeric check of section 5 by exact comparisons of the arc ends, which are roots of quadratics.
- **Nested caps.** Describe the endless families of shapes by finitely many circles of positions.
- **Three caps.** Prove that the list of three equal caps never depends on spacing or depth (section 6, computed for 62 cases).

## 1. The puzzle

A ball is filled by finitely many rigid pieces. Each of the $m\ge2$ turns $i$ has an axis through the center and a *cap*
$D_i$, the part that it moves. The edge of the cap is the *cut* $C_i$. On the surface of the ball, $D_i$ is a round cap and
$C_i$ a circle. Cuts go straight to the center like cones, so the surface tells everything. Solids with flat cuts follow in
section 5.

- A turn is **open** when no piece crosses its cut. An open turn can go by any angle. Everything in its cap moves along.
- Two turns are **apart** when their caps do not overlap. Touching in one point is allowed. Otherwise they **cross**: their
  circles meet in two points. We exclude all other cases, above all a small cap inside a larger one (section 4).
- A **position** says where each piece is. A **shape** forgets names and colors and keeps only which places are filled.
- A **play** is a row of single turns, each by any angle. A motion in time in which the set of turning caps changes finitely
  often is a play too. Caps that turn at the same moment are both open, so they are apart: a cap that is being turned by a
  small angle blocks every turn that crosses it. Turns that are apart can be made one after the other in any order with the
  same result (`turns_together`).

**Matches.** An open turn $i$ stands at a *match* when the pieces in its cap leave the cut of at least one turn that crosses
it free. That other turn may still be blocked by pieces elsewhere. The cut $C_j$ has an arc inside $D_i$. When the pieces there
leave it free, the edge of some piece lies on $C_j$. So at a match the turn has carried an edge onto another cut, and the
two cuts have equal depth and equal distance from axis $i$ ([turning_stops.md](turning_stops.md), Theorem 1). Every edge in the
cap gives at most one angle for each cut. All matches are found by trying these finitely many angles and testing each piece.

**The list** contains the start and every position reached from it by turns that end at a match.

## 2. Nothing is lost

**Theorem 1.** Take any play of $n$ turns. If each turn that is open at the end stands at a match, the same end is reached by
at most $n$ turns along the list. In general the end is a listed position in which some open turns, pairwise apart, were
turned further.

*Proof.* Follow the play with a second copy of the puzzle. The copy waits whenever a turn stops away from a match. Call such
a turn *parked*. A parked turn blocks every turn that crosses it. So while it is parked, nothing but itself can move pieces
in its cap, and all parked turns are apart. The copy differs from the original only in the angles of the parked caps.

Let the play go on with turn $i$. It is open, so it is apart from every other parked turn. Hence it is open in the copy too,
with the same pieces in its cap up to its own parked angle. If the turn ends at a match, let the copy turn $i$ once, by the
whole angle that is missing. This is a step in the list. If not, turn $i$ is now parked and the copy does nothing. The copy
makes at most one turn for each turn of the play. At the end no turn is parked, so both agree. ∎

Nothing in this proof uses round caps or the outline of pieces. The Lean version asks only that a turn is a rigid motion of its
cap, that angles can be added, and that two turns whose caps do not overlap do not touch each other's pieces.

**Breadth-first search.** Start with the start. From each listed position make every open turn by every match. By Theorem 1
this finds every position in which no turn is parked, at its true distance counted in single turns.

**Why a turn must also stop where nothing opens.** Turn $j$ may reach into two caps $i$ and $k$ that are apart. Both must be
turned before $j$ opens. After the first of them $j$ is still blocked. A search that stops a turn only where some turn that
crosses it is open at once never gets there by this route.

| Puzzle | Branches | Branches lost by the simple rule | Found, but too many turns away |
| --- | ---: | ---: | ---: |
| Jumble Prism (match list) | 5,269 | 1,560 | 0 |
| Jumble Prism cuts on a ball | 134,542 | 13,992 | 7,869 |
| Helicopter Cube | 118,401 | 78,528 | 5,880 |

A branch counts here when its two open turns cross on the ball.

## 3. The list is finite

That each position has finitely many next stops does not yet make the list finite. Known theorems give finitely many connected
families of positions ([`finite_motion_map`](../../index/known.md)). They leave open whether one family could be entered at
endlessly many points. The following proof excludes that and gives a bound.

**Words.** The *drawing* of a position is the union of the edges of all pieces. A turn is open exactly when its circle lies in the
drawing. A *corner* of a piece is a point where its edge changes from one circle to another. Two pieces **hang together** if they
have a corner at the same point and each has an edge there on one common circle. A piece **hangs on the frame** if it has a corner
where two cuts $C_i,C_j$ cross and an edge there on $C_i$. A rotation is known as soon as one point and one direction at it are
known. So two pieces with $c$ and $c'$ corners can hang together in at most $8cc'$ ways: choose a corner and one of its two edges
on each, and say if the edges run the same way or opposite ways.

**Lemma A.** Take an edge shared by two pieces. Extend it along its circle as far as the drawing goes. Then one of these holds.

1. All pieces that touch this run from either side are linked by chains of pieces that hang together.
2. The run is a full circle. The pieces that touch it from one side are linked by such chains, and so are those on the other
   side, but no piece of one side hangs together with a piece of the other. Call this a **loose circle**.

*Proof.* Stay on one side. Where the piece that touches the run changes, a further edge leaves the run. Both pieces have a corner
there, each with an edge on the run, so they hang together. If the run ends at a point, the last pieces on both sides have a corner
there with an edge on the run. They hang together or are one piece. ∎

At a point where two full circles of the drawing cross, all pieces have corners. So two loose circles never cross.

**Lemma B.** Let $D$ be a loose circle in a listed position. Then (a) a piece on one side and a piece on the other side, both
touching $D$, stand to each other as at the start, or (b) $D$ is the cut $C_i$ of a turn $i$, which is therefore open, and a piece
that touches it from inside the cap hangs on the frame.

*Proof.* The *ring* consists of all pieces that touch $D$ along an arc. If every step of the play moved the whole ring or nothing
of it, (a) holds. Otherwise look at the last step that moved only part of it, a turn $i$. Afterwards the ring has not changed in
itself, so right after that step its circle $D'$ lay in the drawing together with $C_i$. If $D'$ did not meet $C_i$ or only touched
it, the ring would lie on one side of $C_i$ and would have moved as a whole or not at all. If $D'$ crossed $C_i$, pieces on both
sides of $D'$ would hang together at the crossing point, and they still would. So $D'=C_i$. No later step moved the ring as a
whole, since a cap containing $C_i$ would be neither apart from $D_i$ nor crossing it. So $D=C_i$. Every turn that crosses $C_i$,
and turn $i$ itself, moves only part of the ring. So no such turn came later, and the pieces in $D_i$ have not moved since. That
step ended at a match: the pieces in $D_i$ leave some crossing cut $C_j$ free. So at a point where $C_j$ and $C_i$ cross, they have
corners with an edge on $C_i$. ∎

**Theorem 2.** Let the puzzle have $N$ pieces with at most $c$ corners each, and $m$ turns. Let $M$ be the larger of $c$ and
$m(m-1)$. Then the list has at most
$$(N+1)^{N-1}\,(8cM+1)^N$$
positions, names and directions of pieces included.

*Proof.* Take the $N$ pieces and the frame, the space in which the axes are fixed. Link two pieces if they hang together or stand to
each other as at the start. Link a piece to the frame if it hangs on the frame or is where it was at the start. We show that in
every listed position all are linked by chains.

Let $B$ be the set of turns whose cuts are loose circles of kind (b). Loose circles do not cross, so these caps are apart. Let $O$
be the rest of the ball outside all of them.

*Inside a cap $D_i$ with $i$ in $B$.* Any two pieces there are joined by a path that crosses edges inside $D_i$. By Lemma A and
case (a) of Lemma B the two sides of each such edge are linked. No cut of another turn in $B$ enters $D_i$. By case (b) one of the
pieces hangs on the frame.

*Inside $O$.* The same holds for a path that stays in $O$. A path that would enter a cap $D_i$ goes around it instead. The pieces that
touch $C_i$ from outside are linked by Lemma A. So all pieces of $O$ are linked, and one link to the frame is missing. Look at the last
step made by a turn $k$ not in $B$. If there is none, the pieces of $O$ never moved. Otherwise only turns in $B$ came later. They do not
touch pieces of $O$, and they neither open nor close a turn in $B$. So right after that step $C_k$ and all $C_i$ with $i$ in $B$ were in
the drawing. If $C_k$ crosses one of these $C_i$, a piece that touches $C_i$ from outside at the crossing point hangs on the frame. It lies
in $O$ and has not moved since. If $C_k$ crosses none of them, $D_k$ lies in $O$. The step ended at a match, so a piece in $D_k$ hangs
on the frame, and it has not moved since.

So the links contain a tree on the $N$ pieces and the frame. There are $(N+1)^{N-1}$ such trees (Cayley). A link between two pieces allows
at most $8c^2+1$ relative positions. A link to the frame allows at most $8c\,m(m-1)+1$: there are $2m(m-1)$ choices of a crossing
point with one of its two circles. The tree and its links determine the position. ∎

The bound is crude. Three caps have 7 pieces and 192 positions. What counts is that the search always ends.

## 4. Which stops can be dropped

A **branch** is a position in which two turns that cross are open.

**Theorem 3.**

1. *Branches cannot be dropped.* Near a branch with open turns $i$ and $j$ that cross, turn $i$ a little to get $x$, or $j$ a little
   instead to get $y$. Every play from $x$ to $y$ that stays near the branch passes through a position in which both stand exactly as
   in the branch.
2. *Everything else can, if several caps may turn in one move.* Let a play along the list lead from one branch to another and meet no
   branch in between. Then all its turns are apart from each other, and one move that turns all these caps at the same time does
   the same.

*Proof.* 1. Matches are finitely many angles for given pieces in a cap. So a small turn of $i$ away from the branch leaves no match for
$j$, and $j$ is blocked until $i$ is back. The same holds with $i$ and $j$ exchanged. At each moment at least one of the two stands as
in the branch. At first this is $j$, at the end it is $i$. So at some moment both do.

2. In a position that is no branch all open turns are apart. A turn from one such position to another leaves the same turns open
(`quiet_step`). So every turn between the two branches belongs to one set of turns that are apart. The first of them is made in the
first branch, where the others in the set are open too, since a turn that is apart changes nothing for them. ∎

So positions form a finite map even when caps turn together: points are the listed positions, and every other position lies in a
product of arcs, one for each parked turn. If all turns cross each other, a listed position that is no branch has only one open turn. It
is a dead end or a stop on the way and can be left out. The search still has to visit the stops in between to find the branches.

If only some goals matter, for example the cube shape, more can go: keep the positions that lie on a shortest play between two
goals. This is ordinary pruning of a finite graph.

**Nested caps.** Put two small caps of equal size, apart from each other, into one large cap on another axis, so that the large turn
carries the first small cap to the place of the second. The small turns are always open in both places. Turn the contents of one by
any angle and carry them over. Every angle gives another shape in which two turns are open. So there is no finite list, and the
program refuses such puzzles.

## 5. Real solids with flat cuts

The Helicopter Cube is a cube with flat cuts. A turned corner sticks out and can block a turn about an axis at a right angle, whose cut it
could not reach inside the ball. Theorem 1 holds for such solids as it stands, with *cross* read as *can block*. Two things must be
checked in addition.

- **Turns that never block each other** must be apart at every angle and not only at the stops.
- **All useful angles** must be known. A piece that sticks out may leave a far cut free for a whole range of angles, and then one
  stop in each range is needed.

The program computes, for every filling of a cap met in the search, the arcs of angles at which a corner is beyond a far cut
(`missed_gaps`). For both puzzles every free arc contains one of the fixed stops: 1,512 arcs for the Helicopter Cube, 930 for the
Jumble Prism. No place of a piece lies in two caps that are apart on the ball. In fact each
of these arcs is either the full circle or a single angle. It is the full circle for axes 120 degrees apart on the Helicopter Cube, so
those turns never block each other. The ends of the arcs are computed with ordinary
decimals and a margin of $10^{-9}$.

### The published counts

Matt Galla counted the shapes of both puzzles. [Jaap Scherphuis](https://www.jaapsch.net/puzzles/helicopter.htm) lists the Helicopter Cube
by symmetry, and the [Jumble Prism study](https://www.twistypuzzles.com/cgi-bin/link.cgi?link=4907) gives its stops and symmetry classes.
As far as we could read them, they do not say whether a stop is counted that frees nothing. The forum post with the Helicopter Cube
analysis itself was not readable for us. With the rule *each axis has its fixed stops, and a free turn may stop
at every one of them* the program gives all of their numbers.

| | Helicopter Cube | Jumble Prism |
| --- | ---: | ---: |
| Stops of each axis | 0, 70.5, 109.5, 180, 250.5, 289.5 degrees | 0, 82.8, 138.6, 221.4, 277.2 degrees |
| Shapes up to rotations and mirrors, published and computed | 14,098 | 1,847 |
| Mirror pairs counted twice, published and computed | 28,055 | 3,671 |
| All orientations, computed (published for the Helicopter Cube) | 654,117 | 21,985 |
| At least two turns open, computed | 13,579 | 495 (published too) |
| Farthest of these, in turns, computed | 28 | 21 (published too) |
| **Useful stops only**, up to rotations and mirrors | **5,547** | **1,280** |
| Mirror pairs counted twice | 10,997 | 2,537 |
| All orientations | 253,745 | 15,181 |
| Of these, branches | 126,741 | 5,761 |

The split by symmetry agrees as well. For the Helicopter Cube 1, 1, 8, 24, 888 and 13,176 shapes keep 48, 12, 6, 4, 2 and 1 symmetries.

*Useful only* means that each open turn leaves the cut of some turn free that it can block. The longer list has 400,372 positions in
which some turn stands where it helps nothing. Without them every remaining shape keeps its distance from the start. The 495 "essential"
shapes of the Jumble Prism are exactly its branches.

The body matters. The same cuts on a ball, where nothing sticks out, are much freer. The Jumble Prism cuts at cap radius 60 degrees then
have 268,618 shapes in all orientations, none farther than 18 turns. The Helicopter cuts have more than five million. That search was stopped.

## 6. Small puzzles

| Puzzle | Pieces | Shapes, all orientations | Up to rotations | Up to mirrors too | Branches | Farthest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2x2x2, 3x3x3, Skewb, Pyraminx without tips | 8, 26, 14, 11 | 1 | 1 | 1 | 1 | 0 |
| Three equal caps, no point in all three | 7 | 16 | 6 | 4 | 10 | 2 |
| Three equal caps with a common part | 8 | 13 | 5 | 3 | 7 | 2 |
| Jumble Prism, useful stops | 18 | 15,181 | 2,537 | 1,280 | 5,761 | 22 |

Pieces include fixed and inner ones. Ordinary puzzles stop only at their whole steps: quarter turns for the cubes, third turns for the
Skewb and the Pyraminx. As a further test the program finds the 29,160 positions of two neighboring faces of the 2x2x2, at most 14
quarter or half turns apart.

**Three equal caps.** Let any two of three axes make the same angle with cosine $h$. The first stop is the angle with cosine $h/(1+h)$:
70.5 degrees for axes 60 degrees apart, as on the Helicopter Cube, and 82.8 for the Jumble Prism. In all 62 cases tried, with $h$ from
$-1/3$ to $1/2$ and depths in steps of a tenth, the list was one of the two in the table, apart from half-ball cuts at right angles, which
give the 2x2x2. [partial_turn_puzzles.md](../puzzles/partial_turn_puzzles.md) has more small puzzles and a second, independent program that
agrees on three and four caps.

## 7. What the list is for: two worked examples

**Three caps.** Take axes 60 degrees apart and caps of about 35 degrees. Any two caps share a lens-shaped piece. Call the lenses 12, 13
and 23. Color their ends. The puzzle has 192 positions, none farther than 9 turns. Whole turns do nothing at all: without an in-between stop a
cap can only go all the way around. With stops, where each number is a turn in degrees about the axis named before it:

- **Move the three lenses around in a circle:** cap 1 by 70.5, cap 3 by 289.5, cap 1 by 289.5, cap 3 by 70.5. Four turns are least.
- **Turn two lenses end for end:** do this, and then the same with cap 1 by 289.5, cap 2 by 70.5, cap 1 by 70.5, cap 2 by 289.5.
  Eight turns are least.
- **Turn one lens alone:** impossible. Exactly 12 of the 192 positions have the starting shape, and in none of them is a single lens
  reversed.

**Helicopter Cube.** Name a turn by its edge, such as UR, and a face piece by the two turns that can move it. Half turns alone split the 24
face pieces into four families of six.

| Goal | Half turns only | With stops |
| --- | --- | --- |
| Swap BR DR with BL DL and DB DR with BL DB, all else in place | impossible, since BR DR and BL DL are in different families | 6 turns, least: DB 180, DR 289.5, BL 289.5, DB 180, BL 70.5, DR 70.5 |
| Swap FR UR with UB UR and DR FR with FR UF, all else in place | 8 turns, least: UF FR UR UF UR FR UF UR | 7 turns, least: UR 250.5, then FR, UR, FR, UR, FR by 180 each, UR 289.5 |

So stops reach more, and they also shorten what whole turns can do. Distances were found by complete searches from both ends, which the
[tests](../../lab/test_stop_lists.py) repeat.

## 8. Earlier work

- Published counts: see section 5. Galla's study lists five stops for each axis of the Jumble Prism and counts "essential" shapes with at least
  two turns open. We found no proof there, or elsewhere, that such a list is complete.
- [Van Deventer and Cohen](https://mail.twistypuzzles.com/articles/other-twistypuzzlesthatjumble) define jumbling and list puzzles.
  [Hearn and others](https://arxiv.org/abs/2302.12950) decide when two discs with fixed steps need endless cuts.
- Finitely many cells of positions: Schwartz and Sharir, entry `finite_motion_map`.
- We searched for a theorem that a finite list of partial turns suffices, for a count of the stops of jumbling puzzles, and for the title of
  the Jumble Prism study. No earlier result of this kind was found. That is the outcome of a search and not a proof of priority.

## 9. Use the program

`python -B lab/stop_lists.py` prints the tables in about a minute with 200 MB. `python -B lab/test_stop_lists.py all` runs all checks. A new
puzzle needs axes and depths:

```python
from stop_lists import *
p = equal_turns(F(1, 2), F(82, 100))       # or Puzzle(axes, depth, gram=..., extra=..., glue=...)
g = explore(p, labels=True)                # g.depth, g.path(position), g.ex.open_turns(position)
s = g.ex.play([(0, 70.53), (2, 289.47)])   # a position after a play
```

Whole numbers and fractions are enough for many puzzles: take the axes themselves as basis and give the table of their dot products.
For solids use `explore(p, stops='home')`, then `trim(g)` and `missed_gaps(g)`. Cuts that lack a part are made with `glue`. Two patches
that lie in exactly the same caps are not told apart. The program stops with a message in that case, unless they never move.
