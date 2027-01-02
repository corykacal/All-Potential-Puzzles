# Bars that stay level when they can turn

**Unfinished.** The box below, its program checks and a proof by hand are here. The
Lean proof is not written. Next step: prove the bound in
[How far a bar can turn](#how-far-a-bar-can-turn) in Lean for every rigid placement,
then the contact and the rounding.

The [box of plates and rods](../../proofs/PlatesOnRods.lean) plays every list of rules
with at most three pieces each, if its parts only slide. Real parts can also turn by a
little. This note shows that one leaning rod breaks that box. It then gives a box made
of straight bars in which one gap is small enough for every number of parts.

## A leaning rod breaks the older box

Take the rule "the first piece or the last piece" and the box of `PlatesOnRods.lean`.
Make every part smaller by the same trim on all sides and leave the walls exact. The
rod that guards the rule runs through windows two cells wide. It can lean so that it
stands on one side at the first plate and on the other side at the last plate. Then
both pieces can be wrong at the same time.

[The program](../../lab/level_rods.py) leans the rod and moves the last plate with exact
fractions. Between two sampled positions the free distance stays positive, because it
is larger than the distance any point moves.

| Trim, in cells | Plates | Free distance left |
| --- | --- | --- |
| 1/10 | 6 | 0.011 |
| 1/20 | 14 | 0.001 |

These are examples, not the least numbers of plates. A smaller trim needs a longer rod.
Long plates fail in the same way when they tilt ([proved](plate_turns.md#why-the-gap-must-depend-on-the-design)).

## Every part becomes a straight bar

Lengths are in units. A step is 20 units.

| Part of the box | Size |
| --- | --- |
| Bars | one for each piece and three hidden ones for each rule |
| Lower layer | flat channels along x, height 20, width 180, one bar in each |
| Upper layer | the same channels along y |
| Middle layer, height 20 | solid, with a square hole of 180 by 180 where two channels cross |
| Distance from one channel to the next | 200, so the wall between two channels is 20 thick |
| Channel with n crossings | length 200n + 160 |
| Bar with k steps of travel | a plank of length 200n + 160 - 20k, width 180, height 20 |
| Bump for a forbidden pair | a block of 20 by 20 that stands 40 high, so it fills the middle layer |

A bar can only move along its channel. Two bars meet only where they cross, and there
only their bumps can touch. Let the places of the two bars be p and q. To forbid the
pair (p, q), each bar gets one bump. It starts at 60p along the bar that has the place p
and at 80q across it, counted from the corner of the crossing when the bar is at place 0.
The bump of the other bar is made in the same way with p and q exchanged. At whole
places the two bumps fill the same cube when the places are p and q. At all other
places they are apart, and so are bumps that belong to different pairs.

The walls are exact. Every moving part is smaller than this drawing, by at most one unit
on each side. That is 1/20 of a step.

## How far a bar can turn

Let a bar have a rigid placement, and let u(a) be the distance vector from a point a of
the bar to its new place. The matrix entries of the turn are written xx, xy and so on.
The trimmed plank has the length L, the width W = 178 and the height H = 18, and L is at
least 318. Assume that the eight corners are in the channel of the bar.

1. Each wall bounds one side. At the two ends, the x part of u is at least -1 on the left
   and at most 20k + 1 on the right. Across the bar it is at least -1 on one side and at
   most 1 on the other. The same holds for the height.
2. The change of u from corner to corner gives the entries of the matrix. So
   L·\|yx\|, L·\|zx\| and W·\|zy\| are at most 2 plus a small term, which comes from the
   shortening 1 - yy or 1 - zz.
3. Rows and columns of a turn have length one. So 1 - zz is at most zx² + zy², and yz² is
   at most the same sum. Then 1 - yy is at most yx² + yz².
4. The first row and the first column have the same first entry and length one. So
   xy² + xz² = yx² + zx².

The result is that every corner is within 1.1 units of its place across the bar and in
height, and the travel is between -1.1 and 20k + 1.1. No trigonometry is used.

**Why rigid motion is needed.** A bound for all affine maps would be false. The map that
sends x to x + cy and keeps y and z leaves every corner of a long flat plate inside its
slot for a large c. It moves one side of the bar ahead of the other. Step 4 excludes
this for real parts.

## From a turned bar to a place

Read the travel s at one lower corner. For a point p of the box in the crossing, let a be
the point of the bar that is now at p. Then a differs from p - (s, 0, 0) by at most 1.5
along the bar, 4.5 across it and 6.5 in height. These bounds come from the matrix
entries, because p is at most L, 180 and 40 away from the corner.

Say that the bar is near the place n if s is within 10.5 of 20n. Let two bars be near a
forbidden pair (p, q). The point that lies on the middle level, and 3/8 of the way from the
middle of the other bump to the middle of the own bump in both directions, is inside both
trimmed bumps: across a bump it is off by at most 3.94 + 4.5 < 9, and along it by at most
6.57 + 1.5 < 9. So two bars are never near a forbidden pair.

Every s is near one or two places, and two such places are neighbors. During a continuous
motion the places that are near can be followed. They change one bar at a time, and every
list of near places is allowed. So a motion with turning reaches the same whole
arrangements as single steps. This holds for any number of bars, since every argument looks
at one bar or at two.

The bars also have to stay in their own channels. By the bound a legal bar is at least three
units away from any corner position that would leave its channel, so it cannot jump.

## The bars for one rule

Each rule (a or b or c) gets three hidden bars with the places 0, 1 and 2: u and w in the
upper layer and v in the lower layer. The pieces are bars of the lower layer with the places 0
and 1. A rule with fewer letters repeats one. A rule that contains a piece and its opposite is
always true and gets no bumps.

| Bars | Forbidden places |
| --- | --- |
| u and v | (1, 1) |
| v and w | (0, 1), (0, 2), (2, 0), (2, 1) |
| u at 2 | a wrong |
| u at 0 | c wrong |
| w at 2 | b wrong |
| w at 0 | c wrong |

If v is at 1, then u is at 0 or 2, so a or c is right. If v is at 0, then w is at 0 and c is right.
If v is at 2, then w is at 2 and b is right. So at least one of the three letters is right. In the
other direction, for every set of right letters that is not empty the hidden bars have a
connected set of positions, and two of these sets meet when one piece changes. So the
visible bars can be moved exactly as the puzzle allows.

## Checks

`python -B lab/level_rods.py` compares the routes of 24 random lists of rules with the routes of
the bars. It builds the solids and finds overlaps exactly at the forbidden places. It turns
random bars in their channels with exact rotations. The largest errors seen were 1.2, 1.1 and 1.0
units, below the bounds above. [The tests](../../lab/test_level_rods.py) also remove one
pair of bumps and see the rule fail.

## Not covered

- Parts that are put in turned over or end for end.
- How the box is closed. The layers can be stacked in order, but this is not proved.
- Handles or windows for the visible bars, friction, strength and a compact size.
- No part was printed.
