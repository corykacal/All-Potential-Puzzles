# A hidden slider in place of a loose wall

Two bars steer a peg through a flat maze. A piece of wall that the corridors surround would drop out of the plate.

**One hidden slider with two positions can take the place of a loose wall cell, of all loose cells in one line, or of any set of rows crossed with a set of columns. The visible play stays exactly the same, and every plate is in one piece.** So each machine made of bars with rules between pairs has a twin without loose walls. The price is paid in bars. A torus of dimension $k$ takes $2k$ bars with loose walls and $3k$ bars without them, and neither number can be lowered.

## The street map

Three streets run across the map and three avenues run down. The four houses between them are loose.

~~~
y down, z right   slider down, y right     slider down, z right
ooooo             o#o#o                    ooooo
o#o#o             ooooo                    o#o#o
ooooo
o#o#o
ooooo
~~~

Throw the map away and leave the whole $5\times5$ square open. Add one slider $w$ with two positions. At $w=0$ the peg has to be on a street, where y is even. At $w=1$ it has to be on an avenue, where z is even. A house is on neither, so the peg never gets there. Between two crossings of a street the slider is held at 0, between two crossings of an avenue it is held at 1, and at a crossing it is free. The player finds the old map with its 21 places. Counting both settings at the nine crossings there are 30 positions.

Show the slider as well and this is the puzzle of three houses and three wells from [the main note](hole_free.md).

## The model

There are $N$ bars. Bar $i$ has positions $0,\dots,n_i-1$. Each pair of bars has a **face** $R_{ij}$, the set of open cells $(p_i,p_j)$. A position $p$ is legal when all its pairs are open. A step moves one bar by one. Let $P$ be the set of legal positions and $|P|$ the union of all edges, squares and cubes of any dimension whose corners are all legal.

A closed cell is **loose** when it cannot reach the rim of its face through closed cells that share sides. A face without loose cells can be cut as a slot through a plate that stays in one piece. It has no hole, which means that every loop in $|R_{ij}|$ can be contracted there. The converse is false. Close the two cells (0,0) and (1,1) of a 3 by 3 face. The cell (1,1) is loose, because it touches the other wall only at a corner, but the seven open cells form a path. A face has no hole exactly when every closed cell reaches the rim through closed cells that share sides or corners (`two_bars_loop`).

## The slider theorem

Choose product sets $A_k\times B_k$ of closed cells, for $k=1,\dots,r$. Here $A_k$ is any set of positions of a bar $i_k$ and $B_k$ any set of positions of another bar $j_k$. The sets may overlap and may lie in different faces. Open all these cells and add a slider $w_k\in\{0,1\}$ for each $k$ with two rules.

* At $w_k=0$ bar $i_k$ is not in $A_k$.
* At $w_k=1$ bar $j_k$ is not in $B_k$.

**Theorem 1.** Let $P'$ be the legal set of the new machine.

1. Forgetting the sliders maps $P'$ onto $P$, and no new visible position appears.
2. Every visible step is possible from every setting of the sliders after at most one move of each slider.
3. The map $|P'|\to|P|$ is a homotopy equivalence.
4. The faces of the sliders have no loose cells.

*Proof.* For a position $p$ let $W_k(p)$ be the set of allowed values of $w_k$. It is empty exactly when $p_{i_k}\in A_k$ and $p_{j_k}\in B_k$. Hence $p$ has a legal setting exactly when it was legal before, and its settings form the box $W(p)=\prod_kW_k(p)$. This is (1).

Let $c$ be a cube of $|P|$ and let $W_k(c)$ be the set of values of $w_k$ allowed at all its corners. Let $a$ be the set of values of bar $i_k$ on the corners of $c$, and $b$ the set of values of bar $j_k$. Every pair in $a\times b$ occurs at some corner. No corner lies in $A_k\times B_k$, so $a$ misses $A_k$ or $b$ misses $B_k$. In the first case $0\in W_k(c)$, in the second $1\in W_k(c)$. So $W(c)=\prod_kW_k(c)$ is a nonempty box of settings, the corner set of a face of $[0,1]^r$. Use this for an edge $c$ from $p$ to $q$. Starting from any setting in $W(p)$ move the sliders one at a time into $W(c)\subseteq W(p)$ and then make the step. This is (2).

The cubes of $|P'|$ are the pairs $(c,\sigma)$ with $c$ a cube of $|P|$ and $\sigma$ a face of $W(c)$. Fix $c$ and consider all pairs $(d,\tau)$ with $d\supseteq c$. Since $W(d)\subseteq W(c)$, the map $(d,\tau)\mapsto(c,\tau)$ is defined. It preserves order and lies below the identity, so it deforms this set of pairs to the faces of the single cube $W(c)$, which is contractible. By [Quillen's fibre lemma](https://doi.org/10.1016/0001-8708(78)90058-0) the projection of cubes is a homotopy equivalence. This is (3).

In the face of $w_k$ and $i_k$ one of the two lines is fully open. Each closed cell lies on the other line, and that line is part of the rim. The same holds for $w_k$ and $j_k$. This is (4). $\square$

[HoleFreeBars.lean](../../proofs/HoleFreeBars.lean) checks parts 1, 2 and 4 of Theorem 1, and of part 3 what concerns parts and loops: the settings over each place are connected, and two plays differ by exchanges of independent steps exactly when their visible plays do. It also checks the count in the next section, the machine for every simple graph, and the case k = 1 of Theorem 2. For two bars it gives the exact condition for a loop.

In the language of play, the least number of visible steps between two places is unchanged, two visible routes can be deformed into each other exactly when they could before, and no state of the sliders is a trap. With $A=\{a\}$ and $B=\{b\}$ one slider closes one corridor cell and nothing else.

## A pin between two bars

A pin across the gap between bars $i_k$ and $j_k$ can serve as the slider. It is a little longer than the gap, so it always sinks into a groove of one of them. The groove of bar $i_k$ leaves out the positions in $A_k$, and the groove of bar $j_k$ leaves out those in $B_k$. This is the interlock of a gearbox, where a pin between two shift rails lets only one of them leave neutral ([an example with tapered pins](https://patents.google.com/patent/US4856362)). The moving rail pushes the pin aside, so the driver never has to think of it.

## How many sliders

Let $L$ be the set of loose cells of a face. After opening all of $L$ no cell is loose, because every other closed cell reaches the rim along closed cells that are not loose. So it is enough to cover $L$ by product sets inside $L$. In each face

* one slider for each loose cell is enough,
* one slider for each line that contains loose cells is enough, or one for each such column, and
* lines with the same loose cells can share a slider, as in the street map.

The best number obtained in this way is the least number of product sets inside $L$ that cover $L$. We do not claim that every other hidden mechanism needs as many within one face. Over several faces the count can be forced. If each of $m$ separate pairs of bars goes around one post, then $m$ sliders are enough and Theorem 2 shows that $m$ additional bars are necessary.

**Graphs with short travel.** The main note has a cube with three positions of x for every graph, with loose cells in the yz face. They lie in at most $n-1$ lines for a simple graph with $n$ vertices. So three visible bars, one of which has only three positions, and at most $n-1$ hidden sliders play every simple graph with $n$ vertices, and all plates are in one piece. The pocket cube of the main note hides nothing but needs $2n+3$ positions of x.

## Beyond graphs

Say that the walls of a machine are attached when no face has a loose cell. Then two bars give only contractible parts and three bars give [exactly the graphs](hole_free.md#nothing-but-graphs). By Theorem 1 more bars give every shape that bars with loose walls give. The question is how many.

**Theorem 2.** Suppose $|P|$ has a hole of dimension $k\ge1$, that is $H_k(|P|)\ne0$. Then there are $k$ disjoint groups of bars, each of which is a pair whose face has a hole or consists of at least three bars. So $N\ge2k$, and $N\ge3k$ when no face has a hole. Both bounds are attained for every $k$.

*Proof.* If $H_k$ is nonzero over the integers it is nonzero over some field $F$. All chains below are cellular chains over $F$. Let $Q$ be the box of all positions, legal or not. A cube of $Q$ is a product $c=c_1\times\dots\times c_N$ of positions and unit intervals. Call the pair $ij$ **bad** for $c$ when some corner of $c_i\times c_j$ is closed. Then $c$ lies in $|P|$ exactly when it has no bad pair.

For a set $S$ of pairs let $D(S)$ be spanned by the cubes for which all pairs in $S$ are bad. It is a quotient complex of $C(Q)$, since a pair that is good for a cube is good for all its faces. Put $D^s=\bigoplus_{|S|=s}D(S)$. The signed sums of the quotient maps give a sequence of complexes

$$0\to C(|P|)\to D^0\to D^1\to D^2\to\cdots.$$

It is exact. To see this look at one cube $c$ at a time. If it has a nonempty set of bad pairs, its part of the sequence is the augmented cochain complex of the full simplex on that set. If it has none, its part is $F\to F$. Cut the sequence into short exact ones. Their long exact sequences show that a nonzero class in $H_k(|P|)$ forces $H_{k+s}(D(S))\ne0$ for some $s\ge0$ and some set $S$ of $s$ pairs.

The case $S=\varnothing$ is excluded because $D(\varnothing)=C(Q)$ and the box is contractible. Otherwise regard $S$ as a graph on the bars. Let its components with at least one edge have $v_1,\dots,v_t$ bars and $s_1,\dots,s_t$ edges. The condition for $D(S)$ concerns each component separately. So $D(S)$ is the tensor product of complexes $D_1,\dots,D_t$ for the components and the chains of intervals for the remaining bars, which have homology only in degree zero. By the Künneth formula $k+s=j_1+\dots+j_t$ with $H_{j_a}(D_a)\ne0$. Therefore

$$k=\sum_a(j_a-s_a),\qquad j_a\le v_a,\qquad s_a\ge v_a-1,$$

and each term of the sum is at most one. At least $k$ components have the term one. Suppose such a component is a pair $ij$. Then $s_a=1$ and $j_a=2$. Here $D_a$ is the chain complex of a rectangle relative to $|R_{ij}|$, so $H_2(D_a)\cong H_1(|R_{ij}|)$, and the face has a hole. All other components have at least three bars.

For the equality cases take $k$ machines side by side, with open faces between them. One bar pair around a post and one [ring cube](hole_free.md#a-ring-to-cut-today) of three bars both give a circle, so the product is a torus of dimension $k$ with $2k$ or $3k$ bars. $\square$

For four bars the same count gives more. Let $\beta_{ij}$ be the number of holes of a face. The dimension of $H_2(|P|)$ is at most $\beta_{12}\beta_{34}+\beta_{13}\beta_{24}+\beta_{14}\beta_{23}$. Four or five bars with attached walls have no hole of dimension two.

**Theorem 3.** Suppose no face has a hole and the fundamental group of a part of $|P|$ contains $\mathbb Z^m$. Then $N\ge3m$.

This also covers commuting loops whose torus leaves no trace in the homology of $|P|$. With loose walls the bound is [$2m$](guide_limit.md). The proof follows that one and uses shadows on pairs of bars in place of single bars.

*Proof.* Give the edge from $a$ to $a+1$ of bar $i$ the label $(i,a)$. Let $\Gamma$ join two labels of different bars $i,j$ when their square lies in $|R_{ij}|$. Let $A_\Gamma$ be the group generated by the labels in which joined labels commute. Reading the labels along a path maps the fundamental group of each part injectively into $A_\Gamma$. The [guide note](guide_limit.md#labels-commuting-moves-and-a-finite-cover) proves this.

For a set $J$ of bars let $\rho_J$ erase all labels of bars outside $J$. It is a homomorphism. For two bars $i,j$ the word $\rho_{ij}$ of a loop is read along its shadow in $|R_{ij}|$. The shadow contracts there, so the word is trivial. Let $K(\Gamma)$ be the set of elements of $A_\Gamma$ that are killed by $\rho_J$ for every $J$ with at most two bars. We show by induction on $N$ that $\mathbb Z^m\le K(\Gamma)$ implies $3m\le N$. For $m=0$ there is nothing to show.

Let $H\cong\mathbb Z^m$ be a subgroup of $K(\Gamma)$ with $m\ge1$. Since $K(\Gamma)$ is normal we may conjugate $H$ and assume that it contains an element $g\ne1$ that is cyclically reduced. Split the labels of $g$ into the components of the graph that joins labels which do not commute. This writes $g=g_1\cdots g_t$ with commuting factors, all nontrivial. Labels of the same bar never commute, so the factors use disjoint sets of bars $I_1,\dots,I_t$. Each $I_s$ has at least three bars. Otherwise $\rho_{I_s}(g)=g_s\ne1$.

By Servatius' centralizer theorem, cited in [the guide note](guide_limit.md#why-each-independent-loop-needs-two-interval-axes), the centralizer of $g$ is the product of $t$ infinite cyclic groups, one generated by a root of each $g_s$, and the group $A_\Delta$ of the labels that commute with every label of $g$. None of these labels belongs to a bar in $I_1\cup\dots\cup I_t$. The centralizer contains $H$. Projecting $H$ to $A_\Delta$ loses at most $t$ dimensions. The image lies in $K(\Delta)$, because $\rho_J$ for bars outside all $I_s$ erases the cyclic factors. At most $N-3t$ bars remain, so $3(m-t)\le N-3t$ by induction. $\square$

**Theorem 4.** Let $\Lambda$ be any graph on $d$ vertices. Take the group with one generator for each vertex in which two generators commute exactly when their vertices are joined. There is a machine with $3d$ bars of two or three positions and attached walls whose $|P|$ is homotopy equivalent to the standard complex of this group, also called its Salvetti complex. With loose posts [$2d$ bars](guide_limit.md#every-commutation-graph-on-a-crossbar) do the same.

*Proof.* Take one ring cube $C_i$ with coordinates $x_i,y_i,z_i$ for each vertex. Its twelve positions form one closed tour, and the five positions with $y_i=0$ form an arc $U_i$. For each pair of vertices that is not joined add the rule that $y_i=0$ or $y_j=0$. The closed cells of this rule are the square block $y_i,y_j\in\{1,2\}$ at a corner of the face, so they are attached. All other faces between different cubes are open.

For a cube of $|P|$ consider the vertices $i$ for which its part in $C_i$ leaves $U_i$. Any two of them are joined, since otherwise some corner would break their rule. So $|P|$ is the union, over all sets $\sigma$ of pairwise joined vertices, of $\prod_{i\in\sigma}|C_i|\times\prod_{i\notin\sigma}|U_i|$. Shrinking each arc $U_i$ to a point is a homotopy equivalence of pairs, and it induces one on this union. The result is the union of the tori $\prod_{i\in\sigma}S^1$ in $(S^1)^d$. This is the standard complex. $\square$

There are $\sum_\sigma7^{|\sigma|}5^{d-|\sigma|}$ positions. If all vertices are joined this is a torus of dimension $d$. If none are joined it is a bouquet of $d$ circles, which three bars can already do.

## Reproduce

~~~sh
python -B lab/test_hole_free_bars.py
~~~

The [program](../../lab/hole_free_bars.py) opens all loose cells and adds the sliders. The [test](../../lab/test_hole_free_bars.py) floods both legal sets, checks that the settings over each place form a box and that every visible step stays possible, and compares parts and Euler characteristics for random machines. It computes homology over the field with two elements for random machines with up to five bars and for the tori, and it compares all machines of Theorem 4 with at most three generators against the formulas.

## Limits

The bars are straight, rigid and ideal. Moves of a hidden slider are not counted as visible moves, although a player may feel them. Theorem 1 says that a slider in the way is always free to go. That tapered ends really push it there without jamming has not been tested. Nothing has been printed.

We do not know the least number of hidden sliders for a given maze, nor whether three visible bars with attached walls and without hidden parts can play every graph with a bounded travel of one bar.

## Prior work

For the rule alone the slider is a hidden variable with two values, and [Dechter (1990), Theorem 2](https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf) shows that such variables never let pair rules express anything new. Leaving the slider out gives back exactly the rule that closes $A\times B$. Theorem 1 adds that every visible step survives from every setting, that the settings over each place are connected, and that the shape stays the same. What the slider saves is the loose wall. The interlock pin is a standard part, and we use it here with arbitrary sets $A$ and $B$. Labels on moves and the bound for loose walls are in [the guide note](guide_limit.md), which builds on Ghrist and LaValle and on Crisp and Wiest. Unions of products as in Theorem 4 are known as polyhedral products. [Bahri, Bendersky and Cohen](https://arxiv.org/abs/1903.04114) survey them, including the case of circles and points. The criterion for a window in one piece is also in [the crossbar note](crossbar_windows.md). A targeted search found no source for Theorems 1 and 2 in this form, and we make no claim of priority.
