# Machines as symmetric as their puzzle

Good puzzles look the same from many sides. Can the machine of a puzzle always have every symmetry of the puzzle? **Yes, for every finite puzzle without one-way moves, with straight bars that touch only in pairs and with nothing hidden. A puzzle with $n$ states and no three states joined in a triangle needs just one bar for each state, and every symmetry of the puzzle simply renames the bars. The bars then have $n+1$ places, and no fully symmetric gate of this kind has fewer. A rotation alone costs only four places on every bar, and then the machine even keeps the shape of the puzzle.** In real space there is a hard limit. A solid mechanism shows a group of symmetries only if that group sits among the rotations and reflections of a ball.

## Everybody but one

Five people sit around a table. In front of each lies a strip with the places 0, 1, 2, 3, and a counter stands on place 2. Place 0 is home. One move pushes one counter by one place. There are two rules, the same for everybody.

* A counter may stand on 1 only while the counter of the left neighbor stands on 3.
* Two neighbors are never both on 3.

Bring all counters home but one. Fifteen moves are enough. Up to the choice of the one who stays out there is exactly one shortest play. You can never bring everybody home. It is a mistake to hurry: three of the five can be home in a way that nobody else can follow until one of them comes out again.

~~~
A to 3, B to 1, B to 0, A to 2,   E to 3, A to 1, A to 0, E to 2,
D to 3, E to 1, E to 0, D to 2,   C to 3, D to 1, D to 0
~~~

Here $B$ sits to the right of $A$, and so on around the table, and $A$ sits to the right of $E$.

**Theorem 1.** For every $k\ge3$ people the least number of moves is $4k-5$, and there are exactly $k$ shortest plays, one for each person who stays out. They are rotations of each other. No play brings everybody home.

*Proof.* To go home a counter passes from 2 to 1, and at that time its left neighbor is on 3, so not at home. The last counter to go home would have its left neighbor at home already. So somebody stays out.

Let $j$ stay out, and number the others so that $p+1$ sits to the right of $p$. Every other counter makes the moves 2 to 1 and 1 to 0. For each $p\ne j-1$ the counter $p+1$ goes home, so $p$ has to go from 2 to 3. If also $p\ne j$, then $p$ has to come back from 3 to 2. This makes at least $2(k-1)+(k-1)+(k-2)=4k-5$ moves.

In a play of this length each counter makes just these moves, once each. Let $p$ and $p+1$ both go to 3 at some time. While $p+1$ passes 1, $p$ is on 3, and $p$ leaves 3 only after $p+1$ has reached 0. By the second rule $p$ then came to 3 after $p+1$ had gone back from 3 to 2. So $p$ goes to 3 between two successive moves of $p+1$, from 3 to 2 and from 2 to 1. The counter $j-1$ never goes to 3. Hence the order is forced from the first move on: $j-2$ to 3, $j-1$ to 1 and to 0, $j-2$ to 2, then $j-3$ to 3, $j-2$ to 1 and to 0, $j-3$ to 2, and so on, until $j$ goes to 3 and $j+1$ goes home. This sequence obeys both rules. ∎

This is the best ring of its kind. **Computed.** Take five or six equal counters on straight strips of four places, one rule for a person and the right neighbor, all counters starting on one common place, and the goal that at least all but one stand on another common place. Among all $2^{16}$ rules with at most $2k$ shortest plays the longest is 15 moves for five and 19 for six. If in addition no counter at the goal ever has to leave it again, from any pose that can be reached, the longest plays have 9 and 11 moves. One such rule lets a counter stand on 1 also when the left neighbor is on 0. It is the gentle version of the puzzle, with $2k-1$ moves for $k=5$ and $k=6$.

## What a symmetric machine is

A machine has finitely many parts. Each moves step by step on its own finite graph, its track, and there are rules on single parts and on pairs of parts. A bar is a part whose track is a path. A pose is legal if it obeys all rules. $|P|$ is the set of legal poses with all squares and cubes filled whose corners are legal.

The puzzle is a finite simple graph $G$. Its vertices are states and its edges are moves. The machine shows a state or a move at every pose, as in [branched tracks are never needed](../universal/branched_tracks.md). It is *exact* if all poses that show the same thing form one connected piece, a step keeps what is shown or passes between a move and one of its two ends, and each such passage occurs. Then walks in $G$ and plays match.

A symmetry of a machine permutes the parts and sends the track of each part onto the track of its image, so that legal poses go to legal poses. The machine is *symmetric* for a group $A$ of symmetries of $G$ if every $a\in A$ is such a symmetry $\sigma_a$ with $\sigma_{ab}=\sigma_a\sigma_b$, and the image of a pose that shows $x$ shows $ax$.

If dials with branched tracks are allowed there is nothing to do. One part whose track is $G$ itself has all symmetries. The question is about straight bars. Replacing branched tracks by bars puts the places of each track in an order, and a symmetry that turns a track breaks this order.

A *jam* is a legal pose that shows nothing and from which no step leads to a pose that shows something. Whoever puts the machine together correctly never meets it. Machines without jams are treated in Theorems 6 and 7.

## The row in which one stays in

Everything rests on one demand: at least one of $k$ bars is in. The [arrow chain](or_bars.md#the-arrow-chain) enforces it, but it reads the bars from left to right. Here is a gate that treats all bars alike.

Each bar has the places $0,1,\dots,k$. It is in at 0 and out elsewhere. Every two bars obey the same rule.

* They are not both on 1, and not one on 1 and the other on 2.
* They are not both on the same place from 3 on.

So 2 is a yard with room for everybody, 1 is a gate that opens only when the yard is empty, and the places $3,\dots,k$ are $k-2$ single seats.

**Theorem 2.** For $k\ge2$ this row enforces "at least one bar is in" exactly, apart from jams. Every permutation of the bars is a symmetry. For each setting the poses fill up to a contractible space.

*Proof.* Let no bar be in. If one stands on 1, the other $k-1$ need different seats among $k-2$, which is impossible. So nobody stands on 1, and at least two bars are in the yard. None of them can step to 1. So every legal pose with no bar in is a jam.

Fix a nonempty set of bars that are in and look at the others. Let $\varphi$ be the sum of $|x-2|$ over their places $x$. If one of them stands on 1, nobody is on 2, and it can step to 2. If none does, the lowest bar on a seat can step down. So $\varphi$ can be lowered until all bars that are out are in the yard, and the poses are connected. Moreover all steps of different bars that lower $\varphi$ at a given pose can be made in any combination. Two bars lowered together end on different seats or both in the yard, and a bar on 1 and a bar on 3 never both have such a step. So in the order of $\varphi$ each new pose is glued on along the lower faces at one corner of a cube, which form a contractible set, and the whole space is contractible.

It remains to make a change. Let bar $v$ and another bar $u$ be in, and let $v$ be wanted out. At most $k-2$ other bars are out. Put them on different seats. Now $v$ can step to 1. The reverse step puts it in. ∎

**Theorem 3.** Let $k\ge3$ bars have $m$ places each, all with the same set of places that count as in. Let all pairs of bars obey one common symmetric rule. If the machine enforces "at least one bar is in" exactly, apart from jams, then $m\ge k+1$.

*Proof.* Look at a pose at which bar $v$ steps from $c$, out, to $d$, in, while only bar $u$ of the others is in. Let $T$ be the places of the other $k-2$ bars. Call a place $s$ double if two bars may both stand there.

No place $s$ in $T$ is double. Otherwise put $u$ on $s$. Every pair of places in the new pose occurs in the old one or is $(s,s)$, both before and after the step of $v$. So a pose with no bar in would be one step away from a pose with a bar in. Hence the $k-2$ places in $T$ are different. Also $c\notin T$, since $v$ stands on $c$ and $c$ would be double.

Now keep only $u$ in and let $a,b$ be two other bars. Exchanging them gives a legal pose with the same setting, so steps lead from one to the other. Their places differ by an amount that changes by one at a time and ends with the opposite sign. So at some time both stand on one place $s$, which is out and double. So $s\notin T$. If $s\ne c$, there are at least $k$ places out and one in.

Let $s=c$. Then $c$ and $d$ do not go together. Otherwise put $u$ on $c$ in the first pose and find the same contradiction. But $a$ and $b$ stood on $c$ while $u$ was in, so $u$ was on a place other than $d$. This gives two places in and at least $k-1$ out. ∎

## Every puzzle with all its symmetries

**Theorem 4.** Let $G$ have $n\ge2$ states, $m$ moves and no triangle. Take the row with one bar for each state, and add a post that keeps two bars from being both in when their states are not joined. This machine of $n$ straight bars with $n+1$ places is exact for $G$ apart from jams. It is symmetric for all symmetries of $G$. If $G$ has a triangle, first put a new state on every move. Then $n+m$ bars with $n+m+1$ places do.

*Proof.* The posts concern only places 0. So the settings that remain are the nonempty sets of states that are joined two by two. Without triangles these are the single states and the two ends of a move, and the machine shows a state $v$ when $v$ alone is in and a move $uv$ when $u$ and $v$ are in. Over each setting nothing has changed, so Theorem 2 gives connected pieces and all passages. A symmetry $a$ moves bar $v$ to bar $av$ and keeps places. The rule of the row is the same for all pairs and the posts are the missing moves, so legal poses stay legal. 

A graph with new states on its moves has no triangle, and symmetries of $G$ extend to it. There the machine shows the move $e$ whenever the bar $e$ is in. The settings $\{e,u\},\{e\},\{e,v\}$ hang together, so this is exact for $G$. ∎

Three houses and three wells have 72 symmetries, and the machine with six bars has them all. The bars are not ordered in any way.

**What it costs.** Let $v$ enter or leave while $u$ is in. Then the other $n-2$ bars fill all $n-2$ seats, and they cannot change places. So each half of a move has $(n-2)!$ separate passages. Going out through one and back through another is a loop that cannot be shrunk and that changes nothing visible. The space of good poses has the homotopy type of a graph with $n+m$ vertices and $2m(n-2)!$ edges. Full symmetry forces this.

**Corollary.** Let $G$ have $n\ge4$ states, a move and no triangle. Combine any gate with one common symmetric rule for all pairs of $n$ bars, as in Theorem 3, with posts between bars of states that are not joined. This machine has an idle loop.

*Proof.* Consider the poses at which $v$ steps from $c$ to $d$ while $u$ is in. By the proof of Theorem 3 no two of the other $n-2$ bars ever stand on one place at such a time. So they keep their order on the track, and by symmetry every order occurs. This gives at least $(n-2)!\ge2$ separate passages between the piece of $u$ and the piece of $uv$. No filled square contains two steps that change the setting, because three states are never in together. So a loop through one passage and back through another stays a loop when each piece is shrunk to a point. ∎

## Four places for a rotation

For a rotation there is a shorter gate without this fault. Let $k\ge2$ bars with places $0,1,2,3$ stand in a ring. Again 0 is in. There is one rule, for each bar and the next one.

* If a bar is on 1 or on 3, the next bar is on 0 or on 3.

**Theorem 5.** This ring enforces "at least one bar is in" exactly, with two jams, all on 2 and all on 3. The rotation of the ring is a symmetry. Over each setting the poses fill up to a contractible space, and so do the poses at which a given bar can go in or out. With one bar for each state and posts for the missing moves it is an exact machine for every graph $G$ without triangles on $n\ge2$ states. Its good poses have the homotopy type of $G$. It is symmetric for every cyclic group of symmetries of $G$ whose generator moves all states in cycles of one length.

*Proof.* Go around the ring from a bar that is in, and read the bars that are out up to the next bar that is in. After a 1 or a 3 only 3 can follow. So such a block reads $2\dots2\,3\dots3$ or $2\dots2\,1\,3\dots3$. The words of the first kind form a path, since the last 2 can step to 3. Each word with a 1 hangs on this path by one step, from 1 to 2. So a block is a tree, and the poses over a setting are a product of trees.

If no bar is in, the same rule around the whole ring leaves only all on 2 and all on 3. No bar can step there, because the next bar is not on 3 or the bar before is on 3.

A bar goes out from 0 to 1 while another is in. The block before it must be all on 2 and the block after it all on 3. This is possible, and it fixes these two blocks. They are different blocks since another bar is in. All other blocks are free. So these poses form a product of trees.

With posts every step that changes the setting goes between a state and a move, and no filled square contains two such steps of different bars, since three states never are in together and one always is. So the space consists of one contractible piece for each state and each move, joined by one contractible passage for each end of each move. This is $G$ with a point on each move, up to homotopy.

Let a symmetry $g$ move all states in cycles of length $r$, and let $x_1,\dots,x_q$ be one state of each cycle. Arrange the ring as $x_1,\dots,x_q,gx_1,\dots,gx_q,g^2x_1,\dots$. Then $g$ is the turn by $q$ places. ∎

This machine has no more bars than states, four places, nothing hidden, no idle loop that the puzzle does not have, and contacts of the gate only between neighbors in a ring.

## Without jams

A part put in wrongly can leave a machine jammed. If even the legal poses that nobody can reach are forbidden, symmetry costs more.

**Theorem 6.** Let three bars carry all the same track and let the rotation of the three be a symmetry. If nothing is hidden, they cannot enforce "at least one is in" exactly without jams, for any number of places and any set of places that count as in. Three hidden levers with three places can do it for three bars with two places, even with all six symmetries. Fewer than three hidden bars cannot.

*Proof.* Let $x_0,x_1,x_2$ be the places. A turn of order three cannot reverse a track, so the rule is the same for $(x_0,x_1)$, $(x_1,x_2)$ and $(x_2,x_0)$. If it allowed $(s,s)$ for a place $s$ that is out, the pose $(s,s,s)$ would be legal. So two bars that are out never stand on the same place. In the setting where only bar 0 is in, the sign of $x_1-x_2$ is therefore constant. Reverse the tracks if needed, so that $x_1>x_2$.

In the setting $\{0,1\}$ bar 2 stays in one interval $J$ of places that are out. Going over from $\{0\}$ and from $\{1\}$ it does not move. So it is in $J$ in both settings, and by rotation both bars that are out are in $J$ whenever just one is in. From $\{0\}$ bar 1 can go in. It leaves $J$ at the upper end, since $x_2<x_1$ blocks it from the lower one. Bar 2 can go in too, and it leaves $J$ at the lower end. Let $I$ be the interval of places in which bar 0 stands while it alone is in. In $\{0,1\}$, coming from $\{0\}$, bar 0 is in $I$ and bar 1 in the interval just above $J$. Coming from $\{1\}$, by rotation, bar 1 is in $I$ and bar 0 is just below $J$. Since these poses are connected, $I$ lies both above and below $J$, a contradiction.

*Levers.* Take a hidden lever for each two of the three switches. It stands at one of its two switches, which must then be in, or in the middle. Two levers are never both in the middle. If no switch is in, all three levers are in the middle, which is forbidden. If only one switch is in, its two levers point to it and the third is in the middle. If two or three are in, all levers can be swung one at a time. The program lists all poses. A permutation of the switches permutes the levers and may reverse them.

*Fewer.* The rotation moves hidden bars in cycles of three, or fixes them together with all their places. If all hidden bars are fixed, take a pose with only switch 0 in. A rule that lets switch 1 be out at the present place of a hidden bar lets switch 0 be out too. The pair of switches 1 and 2 may be out together, so by rotation every pair may. So switch 0 can go out, and no switch is in. This also excludes machines with jams. ∎

Without symmetry [two hidden bars](hidden_two_thirds.md) are enough, so here the price of symmetry is one bar. Four bars in a ring are luckier. Let each have the places 0, 1 and 2, in at 2. Neighbors are never both on 0 and opposite bars never both on 1. This is exact for "at least one of four" without jams, and all eight symmetries of the square keep it. If all were out, one of two opposite bars would be on 0. Then both its neighbors would be on 1, and they are opposite.

**Theorem 7.** Let $A$ be any group of symmetries of a graph $G$ with $n\ge2$ states and no triangle. There is an exact machine for $G$ with $|A|\,n$ straight bars of at most four places, no hidden part and no jam, which is symmetric for $A$ and whose poses have the homotopy type of $G$.

*Proof.* Number the states. Take one side for each $a\in A$, with one bar $(a,v)$ for each state. On side $a$ put the arrow chain in the order $a(1),a(2),\dots,a(n)$. Two bars, on one side or on two sides, may be in together only if their states are equal or joined. The symmetry $g$ moves $(a,v)$ to $(ga,gv)$. It takes the order of side $a$ to the order of side $ga$ and keeps the posts.

On each side at least one bar is in. So the states that are in on all sides together are one state or the two ends of a move, and this is what the machine shows. Over a fixed choice of bars that are in, the poses are the product of the poses of the chains, which are connected, and every change that the posts allow can be prepared. Any pose that shows $uv$ can be led to the setting in which $u$ and $v$ are in on all sides, by putting bars in. So the poses that show $uv$ are connected.

For one side let $A_v$ and $A_{uv}$ be the poses with only $v$ in, and with no bar in except $u$ or $v$. Both are contractible, by the proof for [the complete board](keep_one_in.md#the-complete-board). Every filled cube lies over the states of its corner with the most bars in, so in the product of the $A_{uv}$ over all sides, or of the $A_v$. Two such products for moves at $v$ meet in the product of the $A_v$. So the space is glued together like $G$ from contractible pieces. ∎

If $A$ contains a cyclic group $C$ as in Theorem 5 and jams are allowed, $|A|/|C|$ rings serve in place of $|A|$ chains, one for each coset. Then a pose shows something only if no ring is empty.

| Symmetry kept | Bars | Places | Jams | Shape of $G$ |
|---|---|---|---|---|
| All of them | $n$ | $n+1$, least for a row | yes | no, $(n-2)!$ passages for each half move |
| One free rotation | $n$ | 4 | two | yes |
| Any group $A$ | $\lvert A\rvert\,n$ | at most 4 | none | yes |
| None, one arrow chain | $n$ | at most 4 | none | yes |

## A pose that looks the same from all sides

Some states look the same from many sides, like the solved cube. Can the machine rest in such a state so that it looks as symmetric as the state?

**Theorem 8.** Let a machine with rules on single parts and pairs be symmetric for $A$. Let $v$ be a state, $H$ the group of all $a\in A$ with $av=v$, and suppose that the poses over $v$ are given by a set of allowed places for each part. Then one of two things holds.

1. There is a closed play over $v$ that cannot be shrunk.
2. Some pose over $v$, with a set of parts that stand halfway between two neighboring places and all others on places, is fixed by all of $H$. If all tracks are straight and no element of $H$ reverses one, all parts can be on places.

The same holds for $A$ and the whole space of poses, if it is connected, in place of $H$ and the poses over $v$.

*Proof.* Rules on pairs make the space of poses a cube complex of nonpositive curvature, as shown in [the loop that changes nothing](idle_loop.md#three-regions-that-meet-in-pairs). The same argument applies to the poses over $v$. They are connected. If every closed play can be shrunk, this complex is CAT(0), and a finite group acting on it fixes a point ([Bridson and Haefliger](https://link.springer.com/book/10.1007/978-3-662-12494-9), Corollary II.2.8). The point lies inside one cube, and $H$ permutes its corners, so the middle of the cube is fixed too. In this cube some bars are halfway. If no element of $H$ reverses a straight track, choose one of the two ends for one halfway part of each orbit, carry the choice around with $H$, and push each part to its end. This corner is a fixed pose. ∎

So without idle loops over $v$ the machine can be set up in $v$ with all the symmetry of $v$. In Theorem 2 this is the pose with all bars that are out in the yard, and in Theorem 7 each side takes the same position in its own order. If $G$ is a tree and the machine has no idle loop at all, some pose is fixed by every symmetry. Loops are forced in two ways that we know. One is the corollary of Theorem 4. The other needs no symmetry: by the [seven of eight theorem](idle_loop.md) the demand "at least one of three" alone forces an idle loop.

## What can be seen in space

A solid machine is a finite list of solid bodies and a set of placements in which their interiors are disjoint, each of which shows a state or a move. A symmetry in space is a rotation or reflection, possibly with a shift, that carries every allowed placement to an allowed placement, with bodies perhaps exchanged. Let $O(3)$ be the group of rotations and reflections about a point.

**Theorem 9.** Let $A$ be a finite group of symmetries of a puzzle. Suppose a solid machine for it has for each $a\in A$ a symmetry $\rho(a)$ in space that acts on what is shown as $a$ does, with $\rho(ab)=\rho(a)\rho(b)$. Then $A$ is isomorphic to a subgroup of $O(3)$. So $A$ is cyclic, dihedral, the rotation group of a tetrahedron, cube or dodecahedron, or a subgroup of such a group times a group of two elements.

*Proof.* The group $\rho(A)$ is finite, so the middle of the orbit of any point is fixed by all of it. So $\rho(A)$ lies in $O(3)$ about this point. If $\rho(a)$ moves no point, every placement goes to itself. So $a$ fixes every state that is shown, which means all states, and $a=1$. So $\rho$ is injective. The list of finite subgroups of $O(3)$ is classical. ∎

Three houses and three wells have 72 symmetries, and nine of them form a product of two groups of order three. No subgroup of $O(3)$ contains that. So six bars on paper show all symmetries, but no solid does. The positions of a Rubik's Cube form a group with more than $4\cdot10^{19}$ elements that acts on the map of all positions. No mechanism can show it, while the 48 symmetries of the cube itself can be seen.

**Theorem 10.** Let $A$ be a group of symmetries of a finite simple graph $G$ and let $\rho$ embed $A$ into the rotations of space about a point $o$. Suppose that only the identity fixes both ends of a move, and that for each state, and for the middle of each move, the group that fixes it is trivial or is exactly the group $\rho$ gives to some point of space other than $o$. Then there is a room in a solid block, with one loose ball in it, whose symmetries in space include $\rho(A)$ and which plays $G$ with all symmetries of $A$.

*Proof.* We draw $G$ in space so that $a\in A$ acts on the drawing as $\rho(a)$. For each orbit of states choose a state $v$. If only the identity fixes $v$, put it at a point off all axes. If a group $H$ fixes it, put it at a point of an axis that is fixed by exactly $\rho(H)$. There is a whole ray of such points, so different orbits get different points. Carry the choice around with $\rho(A)$. Do the same with the middles of the moves that some symmetry turns around. Choose one half or one whole move from each remaining orbit and join its ends by an arc that avoids all axes except perhaps at its ends. This is possible because space without finitely many lines is connected. Carry the arcs around. In the quotient of space by $\rho(A)$, away from the axes, this is a graph in a space of dimension three, and a small change removes all crossings. Two points of the drawing above the same point are then related by some $a$. If they coincide, $\rho(a)$ fixes a point off the axes, so $a=1$, and the two points of $G$ are equal. So the drawing has no crossings.

Cut out a round chamber around each state and a thin round tunnel along each move, both carried along by $\rho(A)$, and put in a ball that fits the tunnels with a little room. A block with the shape of a large ball around $o$ surrounds everything. The ball shows $v$ while its middle is in the chamber of $v$ and a move while it is in the tunnel. Each of these sets is connected for thin tunnels. A turn of the ball about its own middle shows nothing. ∎

Without the symmetry this is a ball maze as in [the two-deck construction](../universal/realization.md).

So a group that moves all states and all moves freely can be seen in a solid puzzle as soon as it is a group of rotations of a ball. Groups that need a mirror are not settled by this construction. A single ball cannot pass a mirror plane without standing on it, and the pose is then fixed by the mirror.

**What is not done.** The bars of Theorems 4, 5 and 7 are ideal. The box of [plates and rods](../../proofs/PlatesOnRods.lean) has one rod after another in a row, and this order breaks the symmetry. A version around an axis, for the ring of Theorem 5 whose gate touches only neighbors, looks possible but has not been laid out. The posts for missing moves join bars that are far apart in the ring and need several levels.

## Reproduce

~~~sh
python -B lab/test_symmetric_machines.py
python -B lab/symmetric_machines.py graph 5 01 12 23 34 40
python -B lab/symmetric_machines.py home 5
python -B lab/symmetric_machines.py search 5
~~~

The test floods all legal poses of the row for up to six bars, of the ring for up to seven, of the square and of the levers. It checks pieces, passages, jams and all permutations. It builds the machines of Theorem 4 for five graphs, among them the houses and wells with all 72 symmetries, and compares Euler characteristics with the count of passages in the row and with $n-m$ in the ring. It builds the machine of Theorem 7 for a path and a square. It tries all rotation rules for three bars with three places. It finds all shortest plays of the ring puzzle for three to seven people. The last command repeats the search among all rules for five counters. It takes about two minutes, and six counters take much longer.

## Limits

One bar moves at a time by one place, and friction, force and tilt are not treated. Theorem 3 is about bars that are only renamed. A group that also reverses tracks, or hidden bars, could need fewer places. The least number of bars without jams under a given group is open. For three switches under rotation it is settled by Theorem 6, for the full group of $k\ge4$ switches it is not. Nothing has been printed.

## Earlier work

That the symmetries of an abstract puzzle can be larger than those of any object in space is well known for graphs. Simon, [Flapan, Naimi and others](https://pages.pomona.edu/~elf04747/Research/tsg1.pdf) study which symmetries of a graph come from symmetries of space for some drawing of it. [Wang, Wang, Zhang and Zimmermann](https://arxiv.org/abs/1510.00822) find the largest groups that act on a graph in the three-sphere, as functions of its number of loops. Neither gives a condition for a given action that could be used in place of Theorem 10, which covers only the simplest case. The fixed point theorem and the curvature theorem are cited where they are used. A short search found no earlier form of the gates, of the bound $k+1$ or of the ring puzzle.
