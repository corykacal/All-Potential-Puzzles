# When several parts have to move together

Status: Lean accepts Sections 1 to 4 in [FirstMoves.lean](../../proofs/FirstMoves.lean) and [ForcedPlans.lean](../../proofs/ForcedPlans.lean), apart from the bound 3*floor(n/k), the sentence on four parts with the forbidden pattern and the remark on two hands, which are written. In Section 5 Lean accepts only that five flat parts cannot all touch. The rest of Section 5 is a written draft.

Parts are connected solids made of unit cubes. They slide and never turn. There is no frame.

## 1. The law of the first step

Draw an arrow p -> q along an axis if a cube of p has a cube of q as its next neighbour in the plus
direction of this axis. A group S can step forward exactly when no arrow leaves S. If an arrow
p -> q leaves S, the cube of p would enter the cube of q. If two cubes meet after the step, one
of them moved and the other did not, so an arrow left S.

So the groups that can step forward along an axis are closed under union and intersection and
contain the empty group and the group of all parts. A group can step back exactly when the rest can
step forward. Say that p carries q if every group with p that steps forward contains q. This is a
preorder, and S can step forward exactly when S contains with p all parts that p carries.

Sliding without a break gives nothing else. A group can step exactly when it can slide by one cube.

## 2. Three layers are enough for everything

Theorem. For every n and any three sets X, Y, Z of arrows between n parts there are n connected
solids in a box of (3n-1) x (3n-1) x 3 cubes with exactly these arrows.

Part p is a low bar (x, 3p, 0), a high bar (3p+1, y, 2) and the cube (3p+1, 3p, 1) between them.
The low bar of p passes under the high bar of q with one empty cube between, for every ordered pair.
At this crossing put, for p /= q,
* for p -> q in Z the cube (3q+1, 3p, 1) of p,
* for p -> q in X the cubes (3q, 3p, 1) and (3q, 3p, 2) of p,
* for p -> q in Y the cubes (3q+1, 3p+1, 1) and (3q+1, 3p+1, 0) of q.
The crossings are three cubes apart, so cubes at different crossings never touch. At one crossing the
only contacts are the wanted ones.

Size. Part p has at most 2(3n-1)+1+5(n-1) cubes, so there are at most n(11n-6) cubes. At least
n(n-1) are needed when one of the sets has all arrows, since every cube gives at most one arrow
along this axis. So n^2 is the right order.

Three layers are needed from five parts on. With two layers and no arrow in Z no two parts lie
above each other. So the shadows of the parts are disjoint connected regions of the plane. Five such
regions cannot all touch each other.

Theorem. Let F be a family of groups of n parts. It is the family of all groups that can make one
step, in some direction, for some connected solids exactly when F is the union of three families
L1, L2, L3, each closed under union and intersection and with the empty and the full group, and of
the complements of their members. Given L, draw p -> q if every member with p has q. A group that no
arrow leaves is the union over its parts p of the least member with p, so it is in L.

## 3. What follows

Exactly one group. For every n and 0 < k < n there are n connected solids in which one group of k
parts and the other n-k parts can slide apart, and no other group can move. Let all arrows inside the
group and inside the rest be there and none between.

Four parts, every pair. Use the three ways to cut four parts into two pairs, one for each axis. Every
two parts can slide away from the other two, and no single part and no three parts can move.

The smallest groups of one axis never overlap. If S and T step along the same axis and share a part,
then the intersection, or the difference if they go opposite ways, can step too. So if no group of
fewer than k parts can move, then at most 3*floor(n/k) groups of k parts can move. For 2 <= k <= n/2
this is reached.

Two hands. Suppose parts at whole places can change their places against each other by any continuous
motion, by however little. Then some group can slide by a full cube while the rest stays at rest. For
convex parts with slanted faces this is false (Snoeyink and Stolfi).

## 4. Whole solutions: one free axis for each pair

Theorem. Colour every pair of n parts x or y, in any way, and name a length L. There are n connected
solids with these properties. Two parts p < q with colour x can slide apart only along x, q forward,
until they have moved by L, and for colour y only along y, p forward. Whatever set of parts is left,
these are the only rules that bind until then, and a group S of the parts that are left can slide off
along a colour if all pairs between S and the rest have this colour and S is the front side for all.

Solids. Part p is a post (4p, -4p, z). Each pair p < q has its own levels of z. For colour x both
send an arm in the plus x direction beyond all posts, p at y = -4p and q at y = -4q. There q turns
and goes up in y to the height y = -4p, and a rod of length L along x belongs to q and sits in a
sleeve of p. For colour y exchange the roles: both send arms in the plus y direction at their own x,
beyond all posts, and there p turns and goes to x = 4q and has the rod, and q has the sleeve.
Nothing is in the way. On every line along x that meets q and an r with colour x, the greater number is
in front, and on every line along y that meets two parts with colour y the smaller number is in front.

Every plan can be forced. Take any binary tree with the parts as leaves and colour a pair by the depth
of the node where the two parts get separated, x for even and y for odd depth. Let only the leaves of
a node be left. Let A and B be its two sides and x its colour. Any p in A can move against any q in B
only along x. So two parts of A move against each other only along x. If they are separated at the
next node, they also move against each other only along y, so not at all. If both lie on the same side
of the next node, compare both with a part of the other side. So A is one body, and B too. The only
thing that can happen is that A slides off B by L. Then the same holds for A and for B alone. So with
n = 2^j parts every solution halves every clump, from n down to 2.

Coming apart. The assembly comes apart completely exactly when there are no four parts a, b, c, d with
ab, bc, cd of one colour and ac, bd, ad of the other. (Seinsche 1974: a graph without this pattern, or
its complement, is disconnected.) The smallest locked pattern has four parts. No group can move, and
after any one part is taken away the other three come apart.

## 5. Flat parts

Two parts touch if they share an edge. Disjoint connected regions that touch draw a planar graph.

Theorem. Two sets X and Y of arrows on n parts belong to n connected flat parts exactly when the graph
with an edge for every pair that has an arrow in X or Y is planar.

Draw the planar graph with a horizontal bar for each part and a vertical segment for each edge that
meets no other bar (Tamassia and Tollis 1986, Rosenstiehl and Tarjan 1986). Make it large. In the
middle of each segment put one clasp in which each of the four kinds of contact can be switched on or
off.
