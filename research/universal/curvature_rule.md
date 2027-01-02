# Two gates on one bridge

**Seven of eight is not the only cause of a hidden loop. There is a rule on seven switches, with 38 allowed settings, in which no three switches ever show exactly seven of their eight settings. Still every exact machine for it whose parts move in steps, have one coordinate each and collide only in pairs has a closed play that cannot be shrunk, although what it shows can be shrunk.** The cause is a pair of gates that fit together again only after a loop has been walked twice.

**If the allowed settings have no loop of their own, seven of eight is the only cause.** Then one hidden part per switch is enough, and all its positions and contacts can be written down.

## Try it

A token walks on a board with three by three places. A bridge of five more places joins the corners $B$ and $D$. A step leads to a neighboring place.

~~~
A  -  o  -  B          A 01100    B 00101
|     |     |          C 00011    D 01010
o  -  o  -  o          middle 01111
|     |     |
D  -  o  -  C          bridge  B, 10101 10100 10000 10010 11010, D
~~~

There are two gates. Gate $x$ can be open while the token is on the top row, on the bridge or on the bottom row. As long as it is open, the token has to stay there. Gate $y$ does the same for the left column, the bridge and the right column. On the bridge either gate may be open, but not both. Both may be open at $A$ and at $C$ only.

Start at $A$ with both gates open. The goal is $C$ with both gates open. You have to close one gate and walk with the other. With $x$ open you cross the bridge from $B$ to $D$. With $y$ open you cross it from $D$ to $B$. So going out with $x$ and coming home with $y$ is a round trip that crosses the bridge twice in the same direction. After two turns around the loop the gates fit together, after one turn they do not.

The fourteen places are settings of five switches, and neighboring places differ in one switch. The gates are two more switches. This gives $14+11+11+2=38$ settings.

## Words used here

A *rule* is a set $R$ of allowed settings of $n$ two-position switches, numbered from 0 and written from left to right. The *complex* $X(R)$ has the allowed settings as corners and contains every segment, square, cube and so on whose corners are all allowed. A *piece* is a connected component.

A *machine* has finitely many parts. Each part moves on its own track, a finite graph such as an interval or a circle, and a step takes one part to a neighboring position. A list says which positions of two parts collide. A pose without collision is legal. Let $P$ be the set of legal poses and $|P|$ the complex built from them in the same way, where the edges of one cube belong to different parts. Some parts are visible, one for each switch. The track of a visible part has an off side and an on side. The machine is *exact* for $R$ when

1. the legal poses show exactly the settings in $R$,
2. any two poses that show the same setting are joined by steps that keep this setting, and
3. every allowed change of one switch is made by one step from some pose.

Reading the switches gives a map $r:|P|\to X(R)$. The machine *hides a loop* when some closed play cannot be shrunk in $|P|$ although its reading can be shrunk in $X(R)$. Otherwise $r$ is a homotopy equivalence on every piece that has nonpositive curvature. Indeed (2) and (3) lift every walk, so $r$ matches the pieces and is onto for loops, and in nonpositive curvature the universal covers are contractible.

A *Borromean corner* consists of three switches and fixed values of all others such that exactly seven of the eight settings of the three are allowed. Every exact machine for such a rule hides a loop, see [the loop that changes nothing](../bars/idle_loop.md).

Take all settings at which switch $i$ can be changed, and join two of them when they differ in one switch. A connected component of this graph is called a *wall* of switch $i$. We picture it as a surface that cuts all its edges in direction $i$ in the middle. A setting is *next to* the wall when it belongs to the component. Two walls *cross* when some square has sides across both. They *touch* at a setting that is next to both but at which the two switches cannot be changed together.

## The corner is curvature

**Theorem 1.** A rule has no Borromean corner exactly when $X(R)$ has nonpositive curvature.

**Proof.** By Gromov's criterion, see [Crisp and Wiest, Theorem 1](https://arxiv.org/pdf/math/0303217), nonpositive curvature means the following at every allowed setting $v$. If every two switches of a set $S$ span a square at $v$, then $S$ spans a cube at $v$. A Borromean corner violates this at the setting opposite the missing one. Now assume that there is no such corner, and that every two switches of $S$ span a square at $v$. We show by induction on $|S|$ that changing all of $S$ at $v$ gives an allowed setting. This is clear for $|S|\le2$. Otherwise choose three switches in $S$ and let $w$ be the setting reached from $v$ by changing the others. By induction seven of the eight settings around $w$ are allowed, so the last one is allowed too. $\square$

The theorem is `flag_iff_no_corner` in [CurvatureRule.lean](../../proofs/CurvatureRule.lean).

The same argument has a useful consequence, `cross_fills`. Suppose two switches can be changed together at $v$, and after the change of a third switch each of the two can still be changed alone. Then they can still be changed together. So along a connected stretch of settings next to both, two walls either cross everywhere or touch everywhere. On the bridge the walls of the two gates touch everywhere.

From now on $R$ has no Borromean corner. We use these facts about a simply connected cube complex of nonpositive curvature, which is called CAT(0). A wall cuts it into two sides. A shortest edge path crosses each wall at most once. Finitely many walls separate two vertices. Convex subcomplexes that meet in pairs have a common vertex. Two disjoint convex subcomplexes are separated by a wall, and the first step of a shortest path between them crosses such a wall. If no wall separates two disjoint walls, some vertex is next to both.

## Rules without loops

Suppose that every piece of $X(R)$ is simply connected. Cut $X(R)$ along all walls of switch $i$. What remains falls into *regions*, and $x_i$ is constant on each. Let $T_i$ be the graph with a vertex for every region and an edge for every wall, which joins the regions on its two sides. Every wall cuts its piece in two, so $T_i$ is a tree over each piece.

**The machine.** Switch $i$ is a visible part $s_i$ with two positions. It gets one hidden part $t_i$ whose positions are the regions and the walls of $i$. This part moves along $T_i$, from a region to a wall beside it and on to the region behind it.

* When $t_i$ is at a region, $s_i$ has to show the value of this region. When $t_i$ is at a wall, $s_i$ is free.
* $t_i$ and $t_j$ collide unless their places have a common point in $X(R)$. So two walls have to cross, a wall needs an edge inside the region, and two regions need a common setting.

**Theorem 2.** Let $R$ have no Borromean corner, and let every piece of $X(R)$ be simply connected. Then this machine is exact and hides no loop. If there are $\kappa$ pieces and $w_i$ walls of switch $i$, it has $2n$ parts with

$$2n+\sum_i(2w_i+\kappa)$$

positions in all. Its legal poses correspond to the pairs of a cube of $X(R)$ and a corner of this cube.

**Proof.** *The hidden parts show a cube.* Let $t_1,\dots,t_n$ be places that meet in pairs. They lie in one piece, which is CAT(0). Subdivide it so that its cubes become vertices. Then regions and walls are convex subcomplexes, and since they meet in pairs they have a common vertex. This is a cube $c$ that crosses the walls among the $t_i$ and lies in the regions among them. There is only one such cube, because no wall of the subdivision separates two of them. Every cube arises in this way. When $t_i$ steps from a wall to a region, $c$ becomes its face on that side.

*Exactness.* The switches that are free are the directions of $c$. So a legal pose is a cube $c$ with a corner $v$, and it shows $v$. The cube can be shrunk to $v$ one direction at a time, which joins all poses that show $v$. An allowed change at $v$ can be made while $c$ is the edge in question.

*No hidden loop.* Let $d$ be a cube of $X(R)$. All switches of $d$ are free exactly when $c$ contains $d$. So the preimage of an inner point of $d$ has a vertex for every cube $c\supseteq d$ and a cube for every interval $a\subseteq c\subseteq b$ of them. This interval belongs to the larger one from $d$ to $b$. Hence straight lines shrink the preimage to the vertex $d$. A cellular map between finite complexes with contractible point preimages is a homotopy equivalence, by [Cohen's theorem as stated in Barmak, Theorem 5.1](https://mate.dm.uba.ar/~jbarmak/thmafinal.pdf#page=7). $\square$

*Fewer parts.* Let $X(R)$ be connected. A switch with at most one wall can take over the part of $t_i$ itself, and the proof stays the same. So only the switches with $w_i\ge2$ need a hidden part, each with $2w_i+1$ positions. This part is a straight bar when no region of $i$ has three walls, otherwise its track has a branch. For example, the rule

$$0000,\ 1000,\ 0100,\ 0010,\ 1001,\ 0101,\ 0011$$

needs one hidden part, for switch 3. Its seven positions form a track with three arms.

*No hidden part.* If a visible part may pass through off and on several times along its track, no hidden part is needed at all. Use only the $t_i$, with the regions as positions. By the same proof the legal poses are the settings in $R$, and $|P|=X(R)$.

### One bar for each wall

Let $X(R)$ be connected. Give every wall its own bar with two positions, one for each side. For two walls that do not cross, exactly one of the four combinations of sides contains no setting. Let the two bars collide there and nowhere else. Then the legal poses are the settings in $R$ again, and $|P|=X(R)$. This is the description of a CAT(0) cube complex by half spaces, or by a partial order with inconsistent pairs, see [Ardila, Owen and Sullivant, Theorem 2.5](https://arxiv.org/pdf/1101.2428). It needs $\sum_i w_i$ bars and one forbidden combination for every two walls that do not cross.

The switches are not visible on these bars. Switch $i$ shows whether the number of its walls that have been passed is even or odd. If $w_i=1$, the bar is the switch. If $w_i\ge2$, add $s_i$ and the hidden part $t_i$ from above. Then the bars of $i$ are no longer needed. A part with at least three positions cannot be avoided in this case.

**Proposition 3.** If all parts of an exact machine for $R$ have two positions, the hidden ones included, then $R$ is closed under majority and every switch has at most one wall in each piece of $X(R)$.

**Proof.** A condition on two parts with two positions each survives when three poses are replaced by their majority, part by part. So $P$ is closed under majority, and so is $R$. Let switch $i$ be changeable at two settings $u,v$ of one piece with $x_i=0$, and let $u',v'$ be the results. Let $u=u_0,u_1,\dots,u_k=v$ be a walk in $R$. Put $y_t=\operatorname{maj}(u_t,u,v)$. This is a walk in $R$ from $u$ to $v$, possibly with pauses, on which $x_i=0$. Also $\operatorname{maj}(y_t,u',v')$ is allowed. It is $y_t$ with switch $i$ changed, since $y_t$ agrees with $u$ and $v$ where these agree. So switch $i$ can be changed along the whole walk, and both changes belong to one wall. $\square$

## The double crossing

Let $\tilde X$ be the universal cover of a piece of $X(R)$ and $G$ its group of deck transformations. A **double crossing** consists of two walls $H$ and $K$ of $\tilde X$, an element $z$ of $G$ and integers $a<0<b$ such that $z^aK$ and $z^bK$ cross $H$, but $K$ does not.

For the board take a wall $H$ of gate $x$. It crosses one wall of gate $y$ over $A$ and another one over $C$. They differ by two turns around the loop. The wall of gate $y$ that lies one turn from each of them runs next to $H$ along a whole bridge and does not cross it.

**Theorem 4.** If a rule without Borromean corner has a double crossing, every exact machine for it hides a loop.

Suppose that an exact machine hides no loop. We work towards a contradiction. Let $\tilde P$ be the universal cover of the piece of $|P|$ that belongs to our piece of $X(R)$. Then $G$ acts on $\tilde P$ too, and $r$ lifts to a map $\tilde P\to\tilde X$ that commutes with $G$. Since conditions concern pairs, $|P|$ has nonpositive curvature, as shown in [the loop that changes nothing](../bars/idle_loop.md#three-regions-that-meet-in-pairs). So $\tilde P$ is CAT(0). All of this also holds for circular and branching tracks.

### Labels

Each step of $\tilde P$ moves one part along one edge of its track. Opposite sides of a square move the same part along the same edge. So every wall of $\tilde P$ has a *label*, which consists of a part and an edge of its track. The two ends of this edge tell the two sides of the wall apart. Elements of $G$ keep labels, and they never exchange the two sides of a wall.

**(L1)** Two different walls with the same label do not cross, and no vertex is next to both. For at each vertex there is at most one step with a given label.

**(L2)** If two walls do not cross and some vertex is next to both, then no wall with the label of the first crosses a wall with the label of the second. We call such labels *exclusive*. For suppose that two walls with these labels cross. Then the labels belong to different parts, and these two parts do not collide at any of the four combinations of ends. At the common vertex make both steps. The two parts do not collide, and every other pair of parts is also seen after at most one of the two steps. So the two steps span a square, and the two walls cross there.

### Powers

**Lemma 5.** Let $z\ne1$ be in $G$ and let $U$ be a wall of $\tilde P$ with $z^tU=U$ for some $t\ge1$. Then $zU=U$.

**Proof.** No power of $z$ other than 1 fixes a vertex. By [Haglund, Theorem 1.4](https://arxiv.org/pdf/0705.3386) there is an *axis* $\lambda$ of $z$. This is an infinite edge path that is shortest between any two of its vertices and along which $z$ moves everything forward. Let $C$ be its convex hull, the intersection of all sides of walls that contain $\lambda$. Every wall that separates two vertices of $C$ crosses $\lambda$.

*Claim.* Let $V$ be a wall with $z^tV=V$ that is next to some vertex of $C$. Then $zV=V$, and all vertices of $C$ are next to $V$.

The set $C_V$ of vertices of $C$ next to $V$ is convex, and $z^t$ maps it to itself. Suppose $C_V\ne C$. Then some wall $Z$ separates a vertex of $C$ from $C_V$, and $Z$ crosses $\lambda$ exactly once. Let $C_V$ lie on the side of $Z$ with the forward end of $\lambda$. The other case is the same with $z^{-t}$ in place of $z^t$. For every $s\ge0$ the set $C_V=z^{st}C_V$ lies on the forward side of $z^{st}Z$, and a vertex of $\lambda$ before $Z$ lies on the backward side. So infinitely many walls separate two vertices, which is impossible. Hence $C_V=C$. For a vertex $p$ of $C$ both $p$ and $z^{-1}p$ are next to $V$, so $p$ is next to $V$ and to $zV$. By (L1) these walls are equal. This proves the claim.

Choose $\lambda$ such that the distance from $C$ to the set of vertices next to $U$ is as small as possible. If it is zero, the claim gives $zU=U$. Otherwise the first step of a shortest path from $C$ to this set crosses a wall $V$ that separates $C$ from $U$. The walls with the label of $V$ that separate $C$ from $U$ are finitely many and disjoint, so they are ordered from $C$ to $U$. Since $z^t$ keeps this order, $z^tV=V$. By the claim $zV=V$, and all of $C$ is next to $V$. Push $\lambda$ across $V$. This is again an axis of $z$, and its hull is $C$ pushed across $V$, which is closer to $U$. This contradicts the choice of $\lambda$. $\square$

### Walls of the rule are walls of the machine

**Lemma 6.** The steps of $\tilde P$ that lie over a wall $H$ of $\tilde X$ form one wall of $\tilde P$. We call it $H$ again. Two walls of $\tilde X$ cross exactly when these walls of $\tilde P$ cross.

**Proof.** Two vertices of $\tilde P$ over the same vertex of $\tilde X$ are joined by steps that stay over it. Indeed (2) gives such steps in $P$. Their lift starts at the first vertex and ends at a translate of the second one by some $g\in G$. Then $g$ fixes a vertex of $\tilde X$, so $g=1$. With (3) it follows that the vertices over one side of $H$ are connected by steps that do not lie over $H$.

Opposite sides of a square of $\tilde P$ lie over the same wall of $\tilde X$, if over any. So a wall of $\tilde P$ with one step over $H$ consists of steps over $H$. Such a wall $W$ separates the two ends of its steps, and therefore it separates all vertices over one side of $H$ from all vertices over the other side. A second such wall would have a step between these two sets that does not cross $W$, which is impossible.

If $H$ and $K$ cross in $\tilde X$, all four combinations of sides occur. They also occur in $\tilde P$, so the walls cross there. Conversely a square across both walls of $\tilde P$ lies over a square across $H$ and $K$. $\square$

### A chain between the two walls

Let $H,K,z,a,b$ be a double crossing. In $\tilde P$ the walls $H$ and $K$ do not cross. But $H$ crosses $z^aK$, which has the label of $K$. By (L2) no vertex is next to both $H$ and $K$. So some wall separates them. Choose a longest chain of disjoint walls

$$H=U_0,\ U_1,\ \dots,\ U_m,\ U_{m+1}=K,$$

in which each wall separates those before it from those after it. Then $m\ge1$. No wall separates two neighbors in the chain, since it could be added. So some vertex is next to both of them, and their labels are exclusive.

For $1\le q\le m$ let $\alpha_q$ be the side of $U_q$ that contains $H$, and $\beta_q$ the side that contains $K$. Since $z^aK$ and $z^bK$ cross $H$,

$$z^{-a}H\ \text{ and }\ z^{-b}H\ \text{ cross } K. \tag{1}$$

If $z^{-a}\alpha_q$ were contained in $\alpha_q$, then $z^{-a}H$ would lie in $\alpha_q$ and could not cross $K$. The same holds for $b$. So

$$z^{-a}\alpha_q\not\subseteq\alpha_q,\qquad z^{-b}\alpha_q\not\subseteq\alpha_q. \tag{2}$$

Let $\lambda$ be an axis of $z$ in $\tilde P$.

**Step 1. The axis does not cross $U_q$.** Suppose it does. Then the walls $z^tU_q$ cross $\lambda$ at different edges, and by (L1) they are disjoint. If $\alpha_q$ contains the forward end of $\lambda$, then $z^t\alpha_q\subseteq\alpha_q$ for all $t\ge0$. This contradicts (2) for $t=-a$. If $\alpha_q$ contains the backward end, then $z^{-t}\alpha_q\subseteq\alpha_q$ for all $t\ge0$. This contradicts (2) for $t=b$.

**Step 2. The side without the axis is small.** Call a side *small* when its translates under different powers of $z$ are disjoint. We show that the side of $U_q$ that does not contain $\lambda$ is small. If $z^tU_q=U_q$ for some $t\ne0$, then $zU_q=U_q$ by Lemma 5, so $z\alpha_q=\alpha_q$, against (2). Hence the walls $z^tU_q$ are all different, and they are disjoint by (L1). Let $\sigma$ be the side without $\lambda$. Since $\lambda$ lies outside all translates of $\sigma$, two of them are disjoint or one contains the other. Suppose $\sigma\subseteq z^t\sigma$ for some $t\ne0$. Then $\sigma\subseteq z^t\sigma\subseteq z^{2t}\sigma\subseteq\cdots$, and infinitely many walls separate a vertex of $\sigma$ from a vertex of $\lambda$. This is impossible. So $\sigma$ is small. The other side contains $\lambda$ and is not small. Thus exactly one of $\alpha_q,\beta_q$ is small.

**Step 3. The small side changes.** The labels of $H$ and $U_1$ are exclusive. So $z^{-a}H$ and $z^{-b}H$ do not cross $U_1$, and by (1) they lie in $\beta_1$. Since $z^{-a}H=z^{b-a}(z^{-b}H)$, the sides $\beta_1$ and $z^{b-a}\beta_1$ meet. So $\beta_1$ is not small, and $\alpha_1$ is small. The labels of $U_m$ and $K$ are exclusive as well. So $z^aK$ and $z^bK$ do not cross $U_m$. They cross $H$, hence they lie in $\alpha_m$. Since $z^bK=z^{b-a}(z^aK)$, the sides $\alpha_m$ and $z^{b-a}\alpha_m$ meet. So $\alpha_m$ is not small, and $\beta_m$ is small. Consequently there is a $q$ with $1\le q<m$ such that $A=\alpha_q$ and $B=\beta_{q+1}$ are both small.

**Step 4. Contradiction.** Let $c$ be $a$ or $b$. The wall $H$ lies in $A$ and $z^cK$ lies in $z^cB$. These walls cross, so $A$ and $z^cB$ meet. The labels of $U_q$ and $U_{q+1}$ are exclusive, so $U_q$ and $z^cU_{q+1}$ do not cross. The axis lies outside $A$ and outside $z^cB$. Hence one of $A$ and $z^cB$ contains the other. If $A\subseteq z^aB$, then $A$ does not meet $z^bB$, because $B$ is small. This is false. In the same way $A\subseteq z^bB$ is false. So $z^aB\subseteq A$ and $z^bB\subseteq A$. But $z^bB=z^{b-a}(z^aB)\subseteq z^{b-a}A$. So $A$ meets $z^{b-a}A$, although $A$ is small. This proves Theorem 4. $\square$

## The rule on seven switches

Switches 0 to 4 give the place, switch 5 is gate $x$ and switch 6 is gate $y$.

* Gate $x$ can be open at the eleven places $A$, 01101, $B$, 10101, 10100, 10000, 10010, 11010, $D$, 01011, $C$.
* Gate $y$ can be open at the eleven places $A$, 01110, $D$, 11010, 10010, 10000, 10100, 10101, $B$, 00111, $C$.
* Both can be open at $A$ and at $C$.

**Theorem 7.** This rule has no Borromean corner, and every exact machine for it hides a loop.

**Proof.** The first statement is a finite check, `seven_allowed` in Lean. Closing both gates shrinks $X(R)$ to the board with the bridge, which shrinks to a circle. In the universal cover the boards are numbered by the integers, and bridge $k$ leads from $B$ on board $k$ to $D$ on board $k+1$. Let $z$ add one to all numbers. One wall $H$ of gate $x$ runs from $A$ over $B$ on board 0 along bridge 0 to $D$ and $C$ on board 1. One wall $K$ of gate $y$ runs from $C$ over $B$ on board 0 along the same bridge to $D$ and $A$ on board 1. These walls touch and do not cross. But $z^{-1}K$ ends at $A$ on board 0, where $H$ begins, and $zK$ begins at $C$ on board 1, where $H$ ends. Both gates may be open there. So $z^{-1}K$ and $zK$ cross $H$. This is a double crossing with $a=-1$ and $b=1$. $\square$

**Fewer switches.** Take a connected rule on four switches as base and add two gates without creating a Borromean corner. Let each gate be open on a connected set of base settings in which every closed walk can be shrunk in the base. Then the walls of the two gates never form a double crossing. This is a complete search over all bases, and 42 classes of them have a loop. A base with fewer switches is included, since a switch may be constant. So for rules made in this way seven switches are the least number. For other rules on five or six switches the question is open.

## Walls that cross and touch

By (L1) and (L2) the complex $|P|$ of every pair machine is special in the sense of [Haglund and Wise](https://www.imo.universite-paris-saclay.fr/~frederic.haglund/special(corrected).pdf). For $X(R)$ the only condition is that no two walls cross in one place and touch in another, since each wall belongs to one switch. If a rule violates it, hidden parts have to repair this, and Theorem 4 gives a case in which no repair exists. If $X(R)$ is special, it has no double crossing. For then (L1) and (L2) hold in $\tilde X$ with the walls of $X(R)$ as labels, and the proof of Theorem 4 applies to $\tilde X$ itself.

Through four switches no rule without Borromean corner has walls that both cross and touch. With five switches there are such rules. Here is one that can be repaired.

**Proposition 8.** Let $Y$ be a finite graph with a cube $F(y)$ of $X(R)$ for every vertex $y$. Suppose that for every cube $c$ of $X(R)$, single settings included, the vertices $y$ with $c\subseteq F(y)$ and the edges between them form a tree. Take $n$ switches with two positions and one hidden part on the track $Y$. Let switch $i$ collide with $y$ at a value that no setting in $F(y)$ has. This machine is exact and hides no loop.

**Proof.** A setting lies in a cube when each of its values occurs in the cube. So the legal poses are the pairs $(y,v)$ with $v\in F(y)$. The preimage of an inner point of a cube $c$ is the tree of all $y$ with $c\subseteq F(y)$. Trees are connected, which gives exactness, and contractible, which gives the homotopy equivalence. $\square$

**Example.** Let switches 2, 3, 4 run through the six settings

$$000,\ 100,\ 110,\ 111,\ 011,\ 001$$

in a circle. Let switch 0 be free at the first three of them. Let switch 1 be free at 110, 111, 011, 001 and 000. Both may be on only at 110. This rule has 15 settings and no Borromean corner. The walls of switches 0 and 1 cross at 110 and touch at 000. The complex consists of seven squares in a ring. Neighbors share an edge, except at 00000, where two of them share only this setting. One hidden part with seven places on a circle, one for each square, does everything.

## Klein bottles do not help

The loops of a special complex form a subgroup of a right-angled Artin group. So if a machine hides no loop, the loops of $X(R)$ form such a group too. The group of the Klein bottle is not of this kind. One could hope for a rule whose loops contain it. There is none.

**Proposition 9.** If $R$ has no Borromean corner and $p,q$ in $G$ satisfy $pqp^{-1}=q^{-1}$, then $q=1$.

**Proof.** In $\tilde X$ use the number of the switch as label. Then (L1) holds, elements of $G$ do not exchange the sides of a wall, and Lemma 5 is true for $\tilde X$ with the same proof. Suppose $q\ne1$. An axis of $q$ crosses a wall of some switch $i$. The walls of switch $i$ are disjoint, so they are the edges of a tree, and $q$ moves a line of this tree forward. Because of $pqp^{-1}=q^{-1}$ the element $p$ maps this line to itself and reverses it. It does not turn an edge around, so it fixes a vertex of the line and exchanges the two edges of the line there. These are walls $H_1\ne H_2$ with $pH_1=H_2$ and $p^2H_1=H_1$, against Lemma 5. $\square$

The rule on seven switches is not found by the [group test](guide_limit.md) either, since its loops form the group $\mathbb Z$.

## Reproduce

~~~console
python -B lab/curvature_rule.py
python -B lab/curvature_rule.py --allow 0000 1000 0100 0010 1001 0101 0011
python -B lab/test_curvature_rule.py
~~~

The first command prints the rule on seven switches. The second one prints all parts and collisions of the machine with three arms. The checker rebuilds all poses from the collisions. It treats every class of rules on at most four switches to which Theorem 2 applies and twelve random rules on five and six switches. For each it tests exactness, curvature, pieces and independent loops and compares the numbers of poses and positions with the theorem. For the rule on seven switches it follows the walls of both gates through the cover and finds their three meetings, of which the outer two are crossings. It repeats the search over all bases on four switches and tests the ring with seven places. It takes a few seconds.

## Evidence and scope

Theorem 1, `cross_fills` and the first statement of Theorem 7 are checked in Lean. The other theorems and propositions are proved here from the cited facts about CAT(0) cube complexes, and the proofs have not been reviewed. The statements about all rules on four switches are complete finite computations.

Theorem 4 is about machines that move in steps. For continuous motion one would have to cut a machine down to finitely many positions without losing exactness, and this is not done here. Parts with two degrees of freedom and contacts between three parts are not covered. For a switch whose tree $T_i$ has a branch, a version of Theorem 2 with straight bars only is not worked out. Nothing has been built.

Two questions are open. Is there a rule on five or six switches with a hidden loop that no Borromean corner explains? Does every rule whose complex is special have a machine without hidden loops? One hidden part for every family of disjoint walls is a natural candidate.

For the allowed settings alone every rule can be expressed by pairs as soon as hidden parts may have three or more positions, by [Cohen, Jeavons and Živný (2008), Theorem 25](https://repository.royalholloway.ac.uk/items/e6c5aeca-b5f7-6ecb-07a3-e11350f69a19/7/cjz08tcs_preprint.pdf), and hidden parts with two positions never help, by [Dechter (1990), Theorem 2](https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf). The machines here have to do more. Every allowed change has to be possible, the hidden poses over each setting have to be connected, and no hidden loop may remain.

The simply connected complexes of nonpositive curvature are exactly those of median graphs, by theorems of Chepoi and Roller, see [Theorem 3 here](https://arxiv.org/pdf/2310.04223). The checker uses this to recognize the rules of Theorem 2. Rules in which each piece is closed under majority appear in [Gopalan, Kolaitis, Maneva and Papadimitriou](https://arxiv.org/pdf/cs/0609072) as one of the kinds with easy connectivity questions. Lemma 5 is the counterpart for walls of the fact that roots are unique in right-angled Artin groups. The Helly property is stated in [Hagen, Remark 2.4](https://arxiv.org/pdf/2005.09536).
