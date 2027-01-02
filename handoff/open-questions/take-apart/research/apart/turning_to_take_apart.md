# What turning adds to take-apart puzzles

Status: draft. Lean accepts the theorem that a group that can turn first in a filled box can also slide (`what_moves_slides`) and the ring of parts that must all move at once (`Hands.together`, `Hands.comes_apart`, `Hands.until_out`), both in [TurnApart.lean](../../proofs/TurnApart.lean). For other claims see their own marks.

Parts are made of unit cubes unless a section says otherwise. A turn moves a group of parts rigidly
about an axis. It is legal when no point of the group runs into another part on the way.

## 1. Laws that survive turning

**Law of out-sets (written).** Let parts move by any reversible motion, and let every motion stay legal
when some parts are taken away. Then the sets of parts that can be gone are closed under union.
Proof. Play the first solution, which takes off S. The parts outside S were never gone, so their share
of that play can be run backwards without S. They are back home. Now play the second solution with the
parts that are left. So taking apart has no dead end, also with turning, tilting and bending.
The same argument gives unique final clumps.

## 2. A filled box: what can turn can slide

**Theorem (written).** A box filled with parts made of cubes stands at home. If a group of parts can
start to turn about an axis parallel to an edge, by however small an angle, the same group can slide
straight off in a direction across the axis.

Proof. Let the axis be upright and the turn go from x towards y. Look at one layer. Take two
neighbouring cells, one in the group G and one outside it. Just after the start, a point at place
(x, y) seen from the axis moves in direction (-y, x). So:
* in a row that has points above the axis (y > 0), the left neighbour of a G cell is in G;
* in a row that has points below the axis, the right neighbour is in G;
* in a column with points right of the axis (x > 0), the upper neighbour is in G;
* in a column with points left of the axis, the lower neighbour is in G.
The complement C obeys the same four rules with the directions reversed.
If the box lies on one side of the axis, all rows obey the same rule, or all columns do. Then G slides
off that way. If not, the axis runs through the inside of the box. Suppose a layer has a G cell. Follow
its row to the left or right wall, then the wall down or up to a corner, then bottom row, right wall,
top row, left wall. All cells at the rim of this layer are in G. If the layer also has a C cell, the
reversed rules put the rim in C. That is impossible. So every layer is wholly in G or wholly in C, and
G slides off in any direction across the axis.

**Theorem (written, Lean `what_moves_slides`).** The same holds for every rigid motion. If a group G in a filled
box of cube-built parts can start any motion at all, turning about a slanted axis or screwing included,
then G itself can slide straight off along an edge direction.

Proof. The speed of the point (x, y, z) is
X = p + v z - w y along x, Y = q + w x - u z along y, Z = r + u y - v x along z.
So X is the same along a whole row in direction x. If X > 0 somewhere in the cross-section of a row of
cells, then in this row G contains with a cell all cells further up. If X < 0 somewhere, all cells
further down. The same for Y and Z. The complement obeys the rules of the opposite motion.

If X has one sign in the whole box and is not zero everywhere, G slides off along x. If X is zero
everywhere, the motion is the turn about an axis along x or a slide, which is done above. So let X, Y, Z
all change sign inside the box. Reflections of the box and exchanging G with its complement (and the
motion with its reverse) give u, v, w >= 0. Then X is largest at y = 0, z = top and smallest at
y = top, z = 0, and so on around. Name the corners of the box by 0 and 1. The signs give a closed tour
001 -> 101 -> 100 -> 110 -> 010 -> 011 -> 001. So these six corners are all in G or all outside.
Let S be the one of the two sets without them. From every cell of S the rules lead to a corner, along x,
then y, then z. So S contains 000 or 111. Say S = G, the other case is a mirror image.
If 000 is in S then X, Y, Z <= 0 near it, because its three neighbours are not in S. So p, q, r <= 0.
If 111 is in S then X(1,1), Y(1,1), Z(1,1) >= 0. With edge lengths a, b, c,
a X(1,1) + b Y(1,1) + c Z(1,1) = a p + b q + c r, since the turning terms cancel. So with both corners
p = q = r = 0, and then X > 0 somewhere near 000, a contradiction. So S has exactly one of them, say 000.
Suppose a cell of S has X > 0 in its row. Then the cell at the far wall x = 1 is in S. From there
direction z leads to z = 0 or z = 1, and then direction y to one of the corners 100, 110, 101, 111. None
of them is in S. So X <= 0 in every row that meets S, and S can slide off down x. Then the other set can
slide off up x. With 111 the directions are reversed. This proves the theorem.

So in a filled box cut along the grid turning never helps with the first move, about any axis.
A random search over boxes up to 5 by 5 by 5 and about 190,000 axes and screws, with a complete solver
for the cut, finds no exception (`lab/apart/turn_apart.py`).

## 3. Filled solids where turning is needed first

**Banana in a ball (written).** Cut a ball by two round cylinders about one axis outside the ball and by
two planes across this axis. The part between them is a curved bar. Its inner wall and its outer wall
both hold it, and the walls bend, so no straight direction is free. It turns out about the axis.

**Twist-lock in a ball (idea, to be checked).** A round peg with an arm under an overhang. The arm turns
out through the side, then the peg lifts.

**Filled solids made of cubes that are not boxes (to be computed).** Every line along an axis meets the
solid in an interval, nothing slides and something turns. The rim argument of section 2 fails when
the layers are not rectangles.

## 4. Stuck for sliding, free after quarter turns

**Cross in a housing (written).** A part has a long bar along x and, one level below, a short bar along
y. Each arm has a stop on its clockwise side. Floor and lid close the housing, and the lid has an
opening for the part after a quarter turn. The long bar is under the lid at home. The four stops block
the four level directions. The part turns by a quarter and lifts out. One body with n-1 such parts
gives n parts that are completely stuck for sliding and need exactly n-1 quarter turns.

**Key with one bump (written).** An upright shaft stands in a stack of plates whose slots alternate
between two directions. Without the bump the shaft slides out in one move. With the bump it needs
exactly t quarter turns when the slots change direction t times.

## 5. Parts that must all move at once

For parts made of cubes two hands are always enough for each step (`proofs/GridMotion.lean`).

**Theorem (written): n slanted parts that need n hands.** Take a hub and k = n-1 petals. Petal i has a
tongue in a straight slot of the hub along u_i, so it can only move by s_i u_i with s_i >= 0. Petal i
lies under a lip of petal i+1, and the face between them has a normal m_i with
m_i.u_i = m_i.u_(i+1) > 0. Then the contact says s_i <= s_(i+1). Around the ring
s_1 <= s_2 <= ... <= s_k <= s_1, so all s_i are equal. If no two of the u_i are equal and none is zero,
then either nothing moves or all n parts move with n different velocities.

A flat filled disc does it for k >= 3: k equal petals, the cut between neighbours runs outward, then
along a chord, then outward again. In space, rails with directions (1, i) and cross faces normal to
(1, 0) do it for every k >= 2, with whole numbers only.
