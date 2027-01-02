# How many solving rules does a puzzle need?

**A solving rule answers every question "from this pose to that pose" with a motion, and nearby questions get nearby answers. Some puzzles need several rules, each for its own part of the questions. Take N straight bars that block each other only in pairs. Each connected piece of their positions needs at most N + 1 rules if N is even and at most N if N is odd. Both numbers are reached, and every smaller number occurs as well.**

**For N loose solid parts in a room that may turn freely, 10N + 1 rules always suffice, and some rooms need that many.** The reason for the 10 is that heights can always be dealt with by a straight line. The room that needs 11 rules for one part has walls in three pieces.

**Counting independent loops decides the first cases. A piece with no loop needs one rule, a piece with one loop needs two, and a piece with two or more independent loops needs at least three.** From the list of poses this is a quick count. From the list of contacts it is PSPACE-complete, even if one is promised that either one rule is enough or more than 99 percent of N rules are needed.

## Try it: two bars, two studs, three rules

Bar A has the places 0 to 4 and bar B has 0 to 2. Two studs forbid A1B1 and A3B1. Thirteen poses are left.

~~~
B=2   o - o - o - o - o
      |       |       |
B=1   R   x   o   x   R
      |       |       |
B=0   o - o - o - o - o
     A=0  1   2   3   4
~~~

Colour the two poses marked R red. They are A0B1 and A4B1.

1. **Neither start nor goal is red.** Walk without turning back and never enter a red pose. There is exactly one such way.
2. **Exactly one of them is red.** Connect the red pose with the pose below it (B = 0), and use rule 1 for the rest.
3. **Both are red.** If they are the same pose, stay. Otherwise leave the first downwards, use rule 1, and enter the second from below.

From A1B0 to A1B2 rule 1 goes 10 20 21 22 12. From A0B1 to A4B0 rule 2 goes 01 00 10 20 30 40.

Now watch a jump. Start at A0B0 and let the goal creep up the left side. While the goal is below the red pose the answer is to go straight up. As soon as it has passed the red pose, rule 1 sends you around the other way. Within one rule this never happens, because the red poses belong to rules 2 and 3. Can a cleverer plan do with two rules? No. Theorem 3 says that two loops always need three.

## What is counted

A machine has N parts. Each part moves on a track, a finite connected graph without loops and double edges. A straight bar is a path. A rule names the allowed places of one part or the allowed pairs of places of two parts. The space $|P|$ is the union of all segments, squares, cubes and so on with legal corners, and a *piece* $X$ is a connected component of it. [Bars whose positions form a closed surface](manifold_bars.md#bars-studs-and-the-space-of-poses) explains why this is also the shape of the continuous motion with clearance.

A *solving rule* on a set $D\subseteq X\times X$ of questions is a continuous map that sends $(s,g)\in D$ to a path from $s$ to $g$. The topological complexity $\mathrm{TC}(X)$ of [Farber](https://arxiv.org/abs/math/0111197) is the least $k$ such that $X\times X$ is covered by $k+1$ open sets with a solving rule on each. For polyhedra one may use $k+1$ disjoint locally compact pieces instead, as in the example. So **TC + 1 is the number of rules**. Farber counts the rules themselves, which gives numbers larger by one. We use these facts from his work.

* TC depends only on the homotopy type. It is 0 exactly when $X$ can be shrunk to a point.
* $\mathrm{TC}(X)\le\mathrm{cat}(X\times X)\le2\dim X$ and $\mathrm{TC}(X\times Y)\le\mathrm{TC}(X)+\mathrm{TC}(Y)$.
* For a cohomology class $z$ of $X$ over a field put $\bar z=z\otimes1-1\otimes z$. If a product $\bar z_1\cdots\bar z_k$ of classes of positive degree is not zero, then $\mathrm{TC}(X)\ge k$.

With one fixed start and all goals the count is $\mathrm{cat}(X)+1$, where cat is the category of Lusternik and Schnirelmann, and $\mathrm{cat}(X)\le\dim X$.

## Counting the steps down

**Lemma.** *Let F be the clique complex of a finite graph whose vertices have N colours, where equal colours are never joined and c colours are used more than once. Then F is empty, or can be shrunk to a point, or is homotopy equivalent to a complex of dimension at most* $\lfloor(N+c)/2\rfloor-1$.

**Proof.** Attaching a cone over a subcomplex $L$ does the following up to homotopy. If $L$ is empty it adds a point. If $L$ is contractible it changes nothing. If $L$ has the homotopy type of a complex of dimension $e$ it adds cells of dimension at most $e+1$.

*Case c = 0.* Then F has $n\le N$ vertices. If some vertex is joined to all others, F is a cone. If not and $n>0$, then $n\ge2$. Take any vertex $v$. Its link has at most $n-2$ vertices, and F arises from $F\setminus v$ by a cone over this link. By induction $F\setminus v$ is contractible or has dimension at most $\lfloor(n-1)/2\rfloor-1$, and the cone adds a point or cells of dimension at most $\lfloor(n-2)/2\rfloor=\lfloor n/2\rfloor-1$. As $n\ge2$ a point is allowed.

*Case c > 0.* Let $w_1,\dots,w_m$ be the vertices of a colour that is used more than once. No two of them are joined. So F arises from the rest $F'$ by one cone over each link of a $w_i$, and these links lie in $F'$. Both $F'$ and the links use at most $N-1$ colours, of which at most $c-1$ repeat. By induction they are empty, contractible, or of dimension at most $\lfloor(N+c)/2\rfloor-2$. The cones add points or cells of dimension at most $\lfloor(N+c)/2\rfloor-1$. Points are allowed since $N+c\ge2$. $\square$

**Theorem 1.** *Let N parts move on tracks, c of which contain a ring, with rules on single parts and pairs. Every piece X is homotopy equivalent to a finite complex of dimension at most* $\lfloor(N+c)/2\rfloor$. *Hence*
$$\mathrm{TC}(X)\le2\lfloor(N+c)/2\rfloor .$$
*For straight bars, and for branched tracks without rings, at most* $2\lfloor N/2\rfloor+1$ *rules are needed, and at most* $\lfloor N/2\rfloor+1$ *from a fixed start.*

**Proof.** Give the places of each track heights. On a tree take the distance from a chosen place. On a track with a ring take different whole numbers. Extend heights linearly along edges, and let $f$ be the sum of the heights of all parts. On every cube $f$ has a single highest corner.

Build $|P|$ by adding the poses in the order of $f$, each together with all cubes of which it is the highest corner. Adding a pose $v$ attaches a cone over its *descending link* $F$, up to homotopy ([Bestvina and Brady](https://people.math.osu.edu/davis.12/courses/8800-20/Bestvina-Brady.pdf), Lemma 2.5). The vertices of $F$ are the legal steps down from $v$, and the simplices are the cubes with highest corner $v$. Several steps of different parts span a legal cube as soon as every two of them span a legal square, because every pair of parts at a corner of the cube is seen at a corner of such a square. So $F$ is a clique complex. Colour each step by its part. Two steps of one part are never joined. On a tree each place has at most one lower neighbour, so at most c colours repeat.

By the Lemma each stage adds a point, or nothing, or cells of dimension at most $\lfloor(N+c)/2\rfloor$. There are finitely many stages. The bounds follow from $\mathrm{TC}\le2\dim$ and $\mathrm{cat}\le\dim$. $\square$

The cohomology bound in [Theorem 2 there](manifold_bars.md#half-as-many-dimensions-as-bars) concerns constant coefficients and does not give the dimension by itself. The theorem above does, and it does not use curvature.

## Every number up to the bound

**Theorem 2.** *For connected spaces of the following machines the values of TC are exactly these.*

| Machine | Values of TC |
|---|---|
| N straight bars | $0,1,\dots,2\lfloor N/2\rfloor$ |
| N parts, c of them on tracks with a ring, any graphs | $0,1,\dots,2\lfloor(N+c)/2\rfloor$ |
| N parts, $c<N$ on simple rings (dials), the others straight | $0,1,\dots,2\lfloor(N+c)/2\rfloor$ |
| N dials, $N\ge2$ | $0,1,\dots,2N-2$ |
| one dial | $0,1$ |

*So for straight bars the pairs (N, TC) that occur are those with* $TC\le2\lfloor N/2\rfloor$. *An odd number of bars never needs more than N rules.*

**Proof.** *First two rows.* The upper bounds are Theorem 1. Two bars with one stud in the middle of a 3 by 3 board have a circle as their space, and the two bars of the example have a graph $\Theta$ with two loops. A single part gives the same two shapes on a ring and on two rings joined at a place. Let $u$ units of the second kind and $s$ of the first stand side by side, and fix all other parts. The units need two bars or one part with a ring, so $u+s$ can be any number up to $\lfloor(N-c)/2\rfloor+c=\lfloor(N+c)/2\rfloor$. The circle has TC 1 and $\Theta$ has TC at most 2, so the product has TC at most $s+2u$. Conversely let $a$ be a generator of $H^1$ of a circle over the rationals and $x,y$ two independent classes of $H^1(\Theta)$. Then $\bar a\ne0$, and $\bar x\bar y=-x\otimes y+y\otimes x\neq0$, because $xy=0$. By the Künneth formula the product of all these factors is not zero. So $\mathrm{TC}=s+2u$. These are all numbers up to $2\lfloor(N+c)/2\rfloor$.

*Dials and bars, c < N.* Put $d=\lfloor(N+c)/2\rfloor$. Let $T^p$ be the $p$-dimensional torus and $1\le q\le p\le d$. We build a machine whose space is $T^p$ and $T^q$ joined by a segment. By [Dranishnikov and Sadykov, Corollary 4](https://arxiv.org/pdf/1710.04711), $\mathrm{TC}=p+q$. Together with the tori, which have $\mathrm{TC}(T^p)=p$, this gives all values up to $2d$.

Each dial has four places and the *base* 0. Group the straight bars into pairs, each with one stud in the middle of a 3 by 3 board and the base (0,0). If the number of straight bars is odd, the remaining bar $e$ is the gate, with places 0, 1, 2. At $e=1$ every dial and pair is at its base. At $e=0$ the first $p$ of them are free, at $e=2$ the first $q$, and the others stay at the base. These are pair rules with $e$. A step of $e$ is possible only with everything at the base, so the space is as claimed.

If the number of straight bars is even, one pair $(b,c)$ serves as the gate. Let $b$ have places 0 to 6 and $c$ places 0 to 2, and forbid $(1,1)$, $(5,1)$, $(3,1)$ and $(3,2)$. The poses of this pair form two rings, at $b\le2$ and at $b\ge4$, joined by the two steps through $(3,0)$. At $b=3$ all other units are at the base. At $b\le2$ the first $p-1$ of them are free, and at $b\ge4$ the first $q-1$.

*Only dials.* If $X$ is the whole torus, $\mathrm{TC}=N\le2N-2$ for $N\ge2$. Otherwise $X$ misses a cell of the torus. If it contains an $N$-cube, then some $N$-cube of $X$ shares a side with an $N$-cube that is not in $X$, since any two $N$-cubes of the torus are connected through common sides. This side is free in $X$, and the cube can be pushed in from there. After finitely many pushes the dimension is at most $N-1$, so $\mathrm{TC}\le2(N-1)$. For the values let one dial be the gate, kept on three places in a row, and use the other $N-1$ as above with $p,q\le N-1$. One dial has a circle or arcs as its space. $\square$

**Two halls and a corridor.** For straight bars $p=q=N/2$ gives a second machine with $\mathrm{TC}=N$. In each of its two halls all loops commute. What costs the many rules is that the start may be in one hall and the goal in the other.

## Count the loops

**Theorem 3.** *Let X be a piece of a machine as in Theorem 1, and let b be the rank of its first homology, the number of independent loops.*

* $b=0$ *exactly when* $\mathrm{TC}(X)=0$.
* $b=1$ *exactly when* $\mathrm{TC}(X)=1$.
* $b\ge2$ *exactly when* $\mathrm{TC}(X)\ge2$.

*For at most three straight bars* $\mathrm{TC}(X)=\min(b,2)$, *and b is one minus the number of poses plus the number of steps minus squares plus cubes.*

**Proof.** $X$ has nonpositive curvature, so its universal cover is contractible and only its group of loops $G$ matters. $G$ lies in a right-angled Artin group ([guide limit](guide_limit.md), [unwinding](unwind.md)). Those groups are residually torsion-free nilpotent, a theorem of Droms [quoted here](https://arxiv.org/abs/2410.19086), and the property passes to $G$.

Let $b\le1$ and let $Q$ be a torsion-free nilpotent quotient of $G$. Its abelianization has rank at most one. The second quotient $\gamma_2/\gamma_3$ of the lower central series is an image of the alternating square of the abelianization, so it is finite, and so are all later ones. Hence $[Q,Q]$ is finite and therefore trivial. So every such $Q$ is abelian. They separate the elements of $G$, hence $G$ is abelian. It is finitely generated without torsion, so $G\cong\mathbb Z^b$. Then $X$ is contractible or a circle up to homotopy, with TC equal to 0 or 1.

If $b\ge2$, take independent classes $x,y\in H^1(X;\mathbb Q)$. The part of $\bar x\bar y$ in $H^1\otimes H^1$ is $-x\otimes y+y\otimes x\ne0$, so $\mathrm{TC}\ge2$. This proves all three equivalences. For three bars $X$ is a graph up to homotopy by Theorem 1, so $\mathrm{TC}\le2$ and $b=1-\chi(X)$. $\square$

**Many rules from two families of plays.** For a closed play and a forbidden pair of places $(a,b)$ of two straight bars, count how often the shadow of the play in the plane of these bars winds around $(a,b)$. The list of all these winding numbers belongs to the play.

**Proposition.** *Let* $u_1,\dots,u_p$ *be closed plays from one pose that commute with each other up to deformation, and let* $v_1,\dots,v_q$ *be another such family. Suppose their* $p+q$ *lists of winding numbers are linearly independent. Then* $\mathrm{TC}(X)\ge p+q$.

**Proof.** Winding numbers add up when plays are joined, and they do not change under deformation or when the first pose is moved. The $u_i$ generate a commutative group $A$ on which the lists are faithful, so $A\cong\mathbb Z^p$, and the $v_j$ generate $B\cong\mathbb Z^q$. If $gag^{-1}=b$ with $a\in A$, $b\in B$, both have the same list, which is then zero, so $a=b=1$. [Grant, Lupton and Oprea, Theorem 1.1](https://arxiv.org/abs/1309.4192) give $\mathrm{TC}\ge\mathrm{cd}(A\times B)=p+q$. $\square$

In the example take one lap around each stud.

**Surfaces and lamps.** The closed orientable surfaces of genus at least two have TC 4 ([Farber](https://arxiv.org/abs/math/0111197)). [Five straight bars](manifold_bars.md#five-bars-for-every-genus) realize each of them, so they need five rules, the most that five bars can need. The closed surfaces without orientation, except the projective plane, have TC 4 too ([Cohen and Vandembroucq, Theorems 1 and 2](https://arxiv.org/abs/1612.03133), and Dranishnikov for five crosscaps or more). For a torsion-free hyperbolic group of dimension $n\ge2$ the value is $2n$ ([Dranishnikov](https://arxiv.org/abs/1904.06720)). So the [twelve lamps on a dodecahedron](manifold_bars.md#the-halfway-rule), whose space is a closed hyperbolic three-manifold, need exactly seven rules.

## Loose parts

Now let N rigid solids with polyhedral shape move in space among fixed polyhedral walls. They may not touch the walls or each other. Let $R$ be a connected component of the space of all such positions.

**Theorem 4.** *(a) For all k above the number below and all local coefficients* $H_k(R)=0$ *and* $H^k(R)=0$, *and TC is at most twice this number.*

| Parts | Coordinates | Homology ends at | TC at most |
|---|---|---|---|
| slide and turn in space | 6N | 5N | 10N |
| slide in space | 3N | 2N | 4N |
| slide and turn in the plane | 3N | 2N | 4N |
| slide in the plane | 2N | N | 2N |
| slide along one common direction | N | 0 | 0 |

*(b) The bound is reached in every row for every N, if the walls may consist of several pieces.*

**Proof of (a).** Let $z_i$ be the height of part $i$ and let $y$ collect all other coordinates. They run over a manifold $Y$ of dimension $m$, where $m$ is the number in the third column. Fix $y$. Whether part $i$ hits a wall depends only on $z_i$, and whether parts $i$ and $j$ hit each other depends only on $z_i-z_j$. So the allowed heights are the points $z\in\mathbb R^N$ for which every $z_i$ avoids a closed set $A_i$ and every $z_i-z_j$ avoids a closed set $A_{ij}$. Let $z$ be allowed, and let $C$ be the set of all $z'$ for which each $z_i'$ and each $z'_i-z'_j$ lies in the same open interval of the complement as before. $C$ is open and convex, consists of allowed heights, and contains every connected set of allowed heights through $z$. So the components of the allowed heights are open convex sets. Those that meet $R$ lie in $R$.

Let $M$ be a system of local coefficients on $R$. An open convex set in $\mathbb R^N$ has cohomology with compact supports only in degree $N$. So for the projection $R\to Y$ the Leray spectral sequence with compact supports has a single row, and $H^j_c(R;M)=0$ for $j<N$. Now $R$ is a manifold of dimension $m+N$. Poincaré duality, with $M$ twisted by the orientation if necessary, gives $H_k(R;M)\cong H_c^{m+N-k}(R;M)=0$ for $k>m$.

$R$ is described by finitely many polynomial equations and inequalities, so it is homotopy equivalent to a finite complex. Let $C_*$ be the cellular chains of its universal cover, a complex of finitely generated free modules, with top degree $t$. If $t>m$, then $C_t\to C_{t-1}$ stays injective after tensoring with any module. So its cokernel is flat and finitely presented, hence projective, and $C_t$ splits off. Repeating this, $C_*$ becomes a complex of projective modules of length $m$. Hence $H^k(R;M)=0$ for $k>m$.

If $m=0$ there is one part that slides along one line, or several with a common direction, and $R$ is convex. So let $m\ge1$. The chains of $R\times R$ are equivalent to a projective complex of length $2m$, so its cohomology vanishes above $2m$ for all local coefficients. By Schwarz's theorem (used in this way by [Farber](https://arxiv.org/abs/math/0111197)) $R\times R$ is covered by $2m+1$ open sets with solving rules exactly when a certain fibration over $R\times R$ has a section. Its fibre is the join of $2m+1$ copies of the loop space of $R$, which has no homotopy groups below degree $2m$. The obstructions to a section lie in $H^{i+1}(R\times R;\pi_i)$ with $i\ge2m$, and these groups vanish. So $\mathrm{TC}(R)\le2m$. $\square$

The last paragraph works for every finite complex. So the cohomological dimension alone gives $\mathrm{TC}\le2\,\mathrm{cd}$, and the open case of Eilenberg and Ganea in dimension two does no harm.

**Proof of (b), one part that turns in space.** The part is a box with sides 1, 2, 3. The room has two large halls. Each hall is the space between two nested solid rings, so it has the shape of a thick torus with a floating island. It is so wide that some torus parallel to the walls keeps more than the length of the box from all walls. A long straight tunnel with cross-section $1+\eta$ by $2+\eta$ joins the halls.

*In the tunnel the box cannot turn.* Let the tunnel run in direction $(u_1,u_2,u_3)$ as seen from the box. The shadow of the box along the tunnel has area $6|u_1|+3|u_2|+2|u_3|\ge2$, with equality only for $|u_3|=1$. For $\eta=0$ the shadow has to fit in area 2. So the long side points along the tunnel, and the 1 by 2 shadow fits in four ways. By compactness, for small $\eta$ every orientation in the tunnel is close to one of these four.

Let $R$ be the component of positions that contains the box in both halls. It is connected, since the box can slide through. Let $L$ consist of the positions in $R$ whose centre is left of the middle cross-section of the tunnel or less than a small $\varepsilon$ beyond it, and $L'$ likewise on the right. In $L\cap L'$ the whole box is inside the tunnel. We use cohomology over the field with two elements. The position of the centre and the orientation map $L$ to the left half of the room, a torus $T^2$ up to homotopy, and to the rotation group $SO(3)$, which is the projective space of dimension three. This gives classes $a_1,a_2,x\in H^1(L)$. The product $a_1a_2x^3$ is not zero, because $L$ contains $T^2\times SO(3)$, all positions of the box in the middle of the hall. On $L\cap L'$ the centre stays in a small block and each component of positions has its orientations in a small ball. So $a_1,a_2,x$ vanish there, and by the sequence of Mayer and Vietoris they extend to $R$ by zero on $L'$. In the same way we get $b_1,b_2,y\in H^1(R)$ that vanish on $L$, with $b_1b_2y^3\neq0$ on $L'$.

Consider the product of ten factors $\bar a_1\bar a_2\bar x^3\bar b_1\bar b_2\bar y^3$ and restrict it to $L\times L'$. There it is $a_1a_2x^3\otimes b_1b_2y^3\ne0$. So $\mathrm{TC}(R)\ge10$.

*The other rows.* If the part only slides, leave out $x$ and $y$. Any small box works, and the four factors $\bar a_1\bar a_2\bar b_1\bar b_2$ give 4. In the plane let a 1 by 2 rectangle move in two wide ring-shaped halls around an island each, joined by a corridor of width $1+\eta$. In the corridor it keeps close to one of two orientations. With the class $a$ of the ring and the class $x$ of the turning circle the product $\bar a\bar x\bar b\bar y$ gives 4. Without turning $\bar a\bar b$ gives 2.

*Several parts.* Give each part its own room. The positions form the product of the single spaces, and by the Künneth formula the products of factors multiply to a nonzero product of N times as many factors. $\square$

**What it says in the hand.** Parts that only slide along one common direction need a single rule, whatever their shapes: move all of them at constant speed along the straight line to the goal. This is always legal within a component. In general the N heights cost nothing, and every other coordinate can cost two rules.

**Walls in one piece.** A floating island has to be held by something. If the walls and the part are each connected solids, use halls in the shape of a thick ring without island. Each hall then gives $a$ and $x$ with $ax^3\ne0$, so a single part can need nine rules. For N parts this gives $8N\le\max\mathrm{TC}\le10N$.

Theorem 4 also covers [the bodies that carry every two-dimensional complex](one_body.md). There TC is at most 4, since the dimension is two, and 4 occurs, for example for two tori joined at a point. [Shapes from four-dimensional space](one_body_three.md) include two three-dimensional tori joined by a segment, which have TC 6.

## How hard it is to count

**Theorem 5.** *(a) For a piece given by the list of its poses one finds in polynomial time whether one, two, or at least three rules are needed.*

*(b) For a machine given by its tables of pair rules and a pose, deciding whether the piece of this pose needs only one rule is PSPACE-complete. The same holds for at most two rules. This is already true for straight bars with at most five places.*

*(c) For every* $\delta<1$ *the following is PSPACE-hard: given N straight bars with at most five places and the promise that the piece needs either one rule or more than* $\delta N$ *rules, say which.* By Theorem 1 it never needs more than $N+1$.

**Proof.** (a) is Theorem 3, since $b$ is computed from two matrix ranks.

*Membership in (b).* There are at most exponentially many poses, steps and squares. Membership of a pose in the piece is decided in polynomial space, and so is every entry of the two boundary matrices. The rank of a matrix of size $M$ can be found in space of order $(\log M)^2$, by the known fast parallel algorithms. So $b$ is found in polynomial space.

*Hardness.* Let a deterministic Turing machine with $S$ cells decide a PSPACE-complete problem. It stops on every input, in an accepting or a rejecting state, and never leaves its cells. We build a *head* and one part for every cell.

* A cell part has a place for each symbol and, for each pair of different symbols $a,b$, a place $ab$ joined to $a$ and $b$.
* The head has the places $(j,q)$: at cell $j$ in state $q$. For each instruction "in state $q$ on symbol $a$ write $b$, go to state $q'$ and to cell $j'$" it has three more places on a path
$$(j,q)-\text{read}-\text{write}-\text{done}-(j',q').$$
* With the head at *read* cell $j$ is at $a$. With the head at *write* it is at $a$, $ab$ or $b$. At *done* it is at $b$. All other cells, and all cells when the head is at a place $(j,q)$, stand at symbols.

These are pair rules between the head and single cells. Let a *configuration* be a legal pose with the head at a place $(j,q)$. Going forward from it only one way is open: read, write, change the cell, done, next configuration. A pose between two configurations has exactly two steps, one forward and one back, and it determines the symbol, the instruction and both configurations. No two steps of different parts span a square, since the only moving cell can move only while the head is at *write*, and the head leaves *write* only with the cell at $a$ or $b$, where the square would contain a forbidden pose. So a piece is a graph, with a path for every configuration $c$ that has a successor $c^+$.

Start from any configuration and follow successors. One arrives at a halting configuration or runs into a cycle, and all configurations of one piece arrive at the same place. So a piece with a halting configuration is a tree, and any other piece has exactly one loop.

Now add $K$ pairs of bars as in the example. While the head is at a place $(j,q)$ with $q$ accepting they move freely, and otherwise they stand at (0,0). Start with the input. The machine halts, so without the new pairs the piece is a tree with exactly one halting configuration. If the machine rejects, the new bars never move, the piece is a tree and one rule is enough. If it accepts, the piece is this tree with a copy of $\Theta^K$ attached at one pose. Its TC is $2K$ by the proof of Theorem 2.

The head and the cells are replaced by straight bars with at most four places without changing the shape ([tracks](branched_tracks.md), `tracks_same_shape`). This takes $n'$ bars, a number polynomial in the input. Altogether there are $N=n'+2K$ bars, and for $K$ large enough, still polynomial, $2K>\delta N$. This proves (c) and the hardness in (b). $\square$

Theorem 5 does not say how to compute TC beyond the first two cases. We do not know whether $\mathrm{TC}\le t$ is decidable for these machines when $t\ge2$ is part of the input.

## Rules made of steps

Poses are discrete, so here is the version with steps. A *step rule* on a set $D$ of questions gives each $(s,g)$ a play from $s$ to $g$. It is *steady* when it follows small changes: if the goal makes a step $a$ inside $D$, the new play is of the same kind as the old one followed by $a$, and if the start makes a step $a$ from $s$ to $s'$, the old play is of the same kind as $a$ followed by the new one. *Kinds* are those of [unwinding](unwind.md).

**Theorem 6.** *Let D be a subcomplex of X × X. There is a steady step rule on the corners of D exactly when there is a solving rule on D.*

**Proof.** Let $E$ be the set of triples $(s,g,\kappa)$ with a homotopy class $\kappa$ of paths from $s$ to $g$. It is a covering of $X\times X$. Sending a path to its class is a fibration over $E$. The universal cover of $X$ is contractible, so the paths in one class form a contractible space. Hence this fibration has a section, and a solving rule on $D$ is the same as a section of $E$ over $D$, up to this choice. A steady step rule is a section of $E$ over the corners and edges of $D$. It extends over each square and cube, because these are simply connected and lifts are unique. $\square$

So TC + 1 is the least number of steady step rules that cover all questions, after places have been added between the old ones and each edge, square and cube of questions lies completely in the domain of one rule. The last condition is needed. If one only sorts single questions into classes, two classes are always enough for straight bars: sort by whether the sum of all coordinates of $s$ and $g$ is even or odd. Then no two neighbouring questions are in one class and steadiness says nothing.

**Theorem 7** (`one_rule_iff`, `one_rule_shrinks`, checked in Lean). *One steady step rule answers all questions in the piece of a pose p exactly when every closed play from p can be shrunk to nothing. If just one steady rule answers all goals from the single start p, all closed plays from p can be shrunk.*

The proof of the second part is short. Let $r(g)$ be the answer for the goal $g$, and let $w$ be a closed play from $p$. Follow the goal along $w$. At the end the answer has become $r(p)$ followed by $w$, and by steadiness it is of the kind of $r(p)$. Cancel $r(p)$. This holds for any number of parts, any tracks and arbitrary rules on one or two parts.

## What it means for a person

Think of a way of thinking as a habit that reacts gently. If the goal moves a little, the plan changes a little. Theorem 2 says how many such habits a complete solver of a puzzle must own. For N bars N + 1 habits are always enough, and for some machines with N even fewer never are. Between two habits the plan changes at once, as in the example when the goal passes the red pose.

The habits also have to meet. In every complete plan there is a question at which at least TC + 1 of them come together ([Farber, Theorem 6.2](https://arxiv.org/pdf/cs/0205015)). However little one changes the start and goal there, one is sent to each of these habits. In the example both start and goal are then close to red poses. This is an unavoidable hard spot of the puzzle. For one box in the room of Theorem 4 eleven different plans meet at one question.

The number measures indecision and not length. A long maze without loops needs one habit. A tiny maze with two loops needs three.

## Reproduce

~~~console
python -B lab/solving_rules.py --example
python -B lab/solving_rules.py --dials 3 2
python -B lab/solving_rules.py --machine 01
python -B lab/test_solving_rules.py
~~~

The test floods all poses and computes homology from them. It checks the Lemma on all graphs with at most five vertices, and the bound of Theorem 1 and the links on 140 random machines with bars and dials. It compares the Betti numbers of the machines in Theorem 2 with those of two tori joined by a segment, and multiplies out the products of factors used in Theorems 2 and 4. For the example it checks all 169 questions and their steadiness inside each rule. For 24 random programs it checks that the piece of the head machine is a tree exactly when the program stops, with and without an added pair of bars.

[SolvingRules.lean](../../proofs/SolvingRules.lean) needs `Unwind.lean` in front of it.

## Limits

* Theorems 1 to 6 are written proofs without a second reading. Lean covers only Theorem 7.
* TC is counted for each connected piece. Between two pieces there is no motion and no rule.
* For four or more bars with at least two loops we have only the range from 2 to $2\lfloor N/2\rfloor$ and the lower bound of the Proposition, and no general formula.
* If rules involve three parts at once, Theorem 1 fails. Three bars that may not all be halfway give a sphere, which is not covered.
* In Theorem 4 the rooms are described by shape only. Nothing was built, and the clearance $\eta$ is not computed.

## Prior work

The number and its basic bounds are from [Farber](https://arxiv.org/abs/math/0111197). In [a second paper](https://arxiv.org/pdf/cs/0205015) he treats many robots and proves that rules must meet. His Theorem 11.1 bounds a point among polyhedral obstacles in space by five rules, sharply, and his Example 12.2 treats several points. This is the second row of Theorem 4 for points. Parts that turn or block each other are not treated there.

Right-angled Artin groups have TC equal to the largest number of vertices in two disjoint cliques. This is due to Cohen and Pruidze, see [Grant, Lupton and Oprea, Section 3](https://arxiv.org/abs/1309.4192), and it is extended to sequences of goals by González, Gutiérrez and Yuzvinsky, see [Theorem 2.3 here](https://arxiv.org/abs/2011.04742). The group of a puzzle is only a subgroup of such a group, and this formula does not bound subgroups. Upper bounds for aspherical spaces are in [Farber, Grant, Lupton and Oprea](https://arxiv.org/abs/1708.06732).

For tokens on a graph, TC was conjectured by Farber to be as large as possible. [Knudsen](https://arxiv.org/abs/2010.13530) proved it for planar graphs, and a [survey](https://arxiv.org/abs/2402.03022) covers the later work and open problems. Versions of TC for simplicial complexes and finite spaces are due to [Fernández-Ternero, Macías-Virgós, Minuz and Vilches](https://arxiv.org/abs/1706.02894) and [Tanaka](https://arxiv.org/abs/1605.06755). [Ghrist and Peterson](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf) introduced the cube complexes of local moves. A short search found no work that bounds TC by the number of parts of a puzzle with pair contacts, and none on the difficulty of computing it for such machines.
