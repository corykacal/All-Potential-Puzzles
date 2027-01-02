# The price of a lap when branches share no edges of cycles

Repeat the same loop of successful motions. How much branching in the underlying puzzle complex is needed before the first contractible repetition can be **257**?

Make eight triangular loops meeting at home. Each of the first seven counts twice toward the next one. Twice the eighth followed by the first contracts. This gives the cyclic group of order $2^8+1=257$. There are **24 extra triangle incidences**, and that is optimal when each branch edge belongs to at most one simple cycle and the marked lap has that order in homology.

The argument gives the leading cost for that family and improves both bounds for unrestricted branch graphs. It also gives a lower bound on the number of triangular relations needed to specify a cycle of given odd order.

## What the player and the designer measure

Use the [marked loop model](../universal/loop_space.md#from-letters-to-a-finite-complex). The player varies a successful motion continuously until returning to the base motion. A win contracts a prescribed number of laps through based loops of successful motions, keeping the endpoint and travel rules throughout. The [flag construction](../universal/universal_layers.md) realizes the fundamental group of a finite two-complex with marked loops in this ideal setup. The number of readings, triangle count, clearance and amount of hand movement are separate resources.

Count **in the input complex** $X$ the excess

$$
s(X)=\sum_e\max(0,\deg(e)-2)
$$

where $\deg(e)$ counts triangles. The branch graph consists of the edges meeting at least three triangles and their endpoints. Call it a cactus if each of its edges belongs to at most one simple cycle. Different cycles may touch at a vertex. For odd $d\ge3$, minimize $s(X)$ with an element of exact order $d$ in $H_1(X;\mathbb Z)$. Write $b(d)$ for [the original minimum](../boards/branch_flows.md) and $b_C(d)$ for the cactus minimum. All logarithms are base two.

**Results.** With $\ell(d)$ the shortest addition chain length,

$$
\begin{aligned}
\frac{2\log d}{\log(8/3)} &\le b(d)\le b_C(d)\le 3(\ell(d)-1),\\
3\lfloor\log d\rfloor &\le b_C(d),\\
b_C(2^m+1)&=3m\qquad(m\ge1).
\end{aligned}
$$

Thus $b_C(d)/\log d\to3$. For unrestricted branch graphs the limiting lower and upper ratios are between approximately **1.413 and 3**. The unrestricted exact leading constant remains open. The addition-chain and cyclic doubling constructions have an actual marked lap of the claimed order in the fundamental group. An order in homology alone only forces a divisibility condition on contractible repetition counts.

## A relation bound using the exponent

For a finitely presented group $G$, Delzant's $T(G)$ is the minimum number of length-three relators in a presentation allowing any number of shorter ones and no longer ones. Equivalently, a relator of length $l$ costs $\max(0,l-2)$ if longer words are allowed, by introducing generators for successive partial products. See [Pervova and Petronio, Definition 1.2](https://arxiv.org/pdf/math/0412187#page=4). Their [Theorem 2.7](https://arxiv.org/pdf/math/0412187#page=9) bounds the odd part of the **size** of the torsion subgroup in the abelianization by $3^{T(G)}$. We use the **exponent**, the least common multiple of the element orders in that subgroup.

**Claim.** If the abelianization contains an element of odd order $d>1$, then

$$
d<2^{T(G)+1},\qquad T(G)\ge\lfloor\log d\rfloor.
$$

### Reduction to a square matrix

Abelianize a minimizing presentation. The relations become integer row vectors of norm at most three in the sum of absolute values. If their lattice is $L$, its saturation is the intersection of its rational span with the integer lattice. The torsion subgroup is the saturation modulo $L$. Project onto a set of coordinates injective on the rational span, with the number of coordinates equal to the rank. This embeds the torsion subgroup into the projected quotient. Retaining a basis of rows over the rationals makes the presentation square and nonsingular. Its quotient surjects onto the projected one, so its exponent is a multiple of $d$.

Work over $\mathbb Z[1/2]$, preserving the odd torsion. A row of norm one or two eliminates a variable or identifies two up to sign. Remove the row and that variable, substitute throughout, and repeat. A zero row cannot remain since the resulting square presentation still has finite quotient. Norms cannot increase. We reach $t$ rows of norm three on $t$ variables, with $t\le T(G)$.

### Separate the doubling relations

Rows with a repeated variable have the form $2x=\pm y$, allowing $x=y$ for a row of norm three on one variable. Draw their multigraph on the variables. Include isolated vertices. In each connected component of $r$ variables use a spanning tree to express them as

$$
\pm 2^{h_j}z,\qquad 0\le h_j\le r-1,
$$

with one generator $z$ for the component. Along each tree edge the heights differ by one. Normalize their minimum to zero, possible since two is a unit. A component has at most one extra edge, because two further rows on this one generator would violate rational independence. An extra edge gives a nonzero multiple of $z$ with odd part one or $2^a\pm1$ for $1\le a\le r$, by subtracting or adding two powers of two.

Call the components with an extra edge constrained, and let $R$ be their total number of original variables. The subgroup generated by their $z$'s has exponent dividing the least common multiple of those odd parts. That least common multiple is strictly below $2^{R+1}$. Indeed minus factors contribute at most $2^a$ each. Group plus factors by writing $a=2^j u$ for odd $u$. Within one group every factor is divisible by $2^{2^j}+1$. The first factor costs at most $2^a(1+2^{-2^j})$ in the least common multiple, and each later factor increases it by at most $2^a$ thanks to the common divisor. Over all groups the correction is strictly less than two, since

$$
\prod_{j=0}^J(1+2^{-2^j})=2(1-2^{-2^{J+1}}).
$$

Now quotient out the constrained generators. There is one remaining row per remaining component, meaning equal counts, since each tree removed one fewer row than its size and each extra edge supplied one more. All remaining rows originated as sums of three **distinct** signed variables. The resulting square matrix is nonsingular by finiteness.

Normalize each remaining column by dividing by $2^{r-1}$. If height $r-1$ occurs then the entire spanning tree is the path between the extreme heights, with one variable at each height. Otherwise every normalized variable has magnitude at most $1/2$. Consequently the contribution of any one, two or three distinct variables in a single component has absolute value at most $1,3/2,7/4$ respectively. The normalized row norm in Euclidean distance is at most two in every distribution of the three terms, including the split $2+1$ since $(3/2)^2+1<4$. Hadamard's inequality bounds the original determinant by

$$
\prod_{\text{remaining components}} 2\cdot 2^{r-1}=2^{t-R}.
$$

This also bounds the exponent of that quotient. The exponent of an extension divides the product of the two exponents, proving $d<2^{t+1}$. This argument does not give a base-two bound for the size of an arbitrary product of cyclic groups of order three.

## Why cactus costs are triple the presentation costs

In fact

$$
b_C(d)=3\min\{T(G):G\text{ finitely presented and }G_{\rm ab}\text{ has an element of order }d\}.
$$

Use the [flow characterization](../boards/branch_flows.md#a-characterization-by-integer-flows). It reduces any eligible complex to a matrix of integer circulations on a simple graph. The columns are rationally independent. Each edge carries a row $a_e$ of norm $L_e=\|a_e\|_1\ge3$. The group presented by these rows has exponent divisible by $d$, and $s=\sum_e(L_e-2)\le s(X)$. The surviving graph is a subgraph of the original branch graph, since the reduction only removes edges and never increases a degree or a row norm.

In a cactus every circulation is a sum of directed simple cycles with coefficients. The cycles are edge-disjoint, so all rows along one cycle agree up to sign. A bridge would have zero row. Retain one row per cycle. This preserves the presented abelian group and costs at most $s/3$ in relation length excess since cycles have at least three edges. Read each row as a word of length $L_e$ in the indicated letters and inverses. Its abelianization gives exactly that row. This proves one inequality.

Conversely apply the square reduction above to the minimizing group. For every retained norm-three row use a separate directed three-edge circle carrying that same vector on all three edges. This makes every column a circulation, with total cost $3t$. The [reverse triangulation](../boards/branch_flows.md#from-flows-to-triangles) realizes its odd torsion and introduces only degree-two edges off those circles. Components may be joined by uncharged edges if needed. Thus even requiring the branch circles to be disjoint gives the same homological minimum. Compare the homology presentations for regular multibranched surfaces in [Matsuzaki and Ozawa, Theorem 4.1](https://arxiv.org/pdf/1603.09041#page=12).

## A cyclic lap the player can actually contract

An addition chain starts with one and forms each next integer as the sum of two earlier ones, possibly equal, ending at $d$. Prune anything not needed for $d$. With $m$ additions there are $m+1$ generators, one per entry. At an addition $a+b=c$ impose the word $x_a x_b x_c^{-1}$ and at the end kill $x_d$. Each generator equals the corresponding power of $x_1$ and eliminating them leaves exactly $x_1^d=1$.

Apply the [presentation constructor](../../lab/loop_space.py) with a triangular petal per generator. The relator disks have private inner rings, so each petal edge has degree equal to its letter's total unsigned occurrence count. Every letter occurs at least twice by pruning, the initial doubling and the final single-letter relation. All new edges have degree two. This gives cactus cost

$$
3\big((3m+1)-2(m+1)\big)=3(m-1).
$$

For the leading estimate take $m_0=\lfloor\log d\rfloor$ and a block width $w$ near $\frac12\log m_0$. Precompute the positive digits below $2^w$ by successive additions of one. Read $d$ in that base from the leading digit, doubling $w$ times and adding the next digit when nonzero. Use existing entries when already available and prune. This takes at most $m_0+\lfloor m_0/w\rfloor+2^w$ additions for sufficiently large $d$. This is the classical asymptotic principle of [Brauer, *On addition chains*](https://wwwhomes.uni-bielefeld.de/achim/Brauer_on_addition_chains_1939.pdf). In particular the upper cost is $3\log d+O(\log d/\log\log d)$.

For $d=2^m+1$, use just $m$ triangular relators. Double along $m$ letters, then set the square of the last equal to the inverse of the first. Every letter occurs three times, so the cost is $3m$, attaining the cactus lower bound. The same argument proves $T(\mathbb Z/(2^m+1))=m$ and, more generally, $T(\mathbb Z/d)/\log d\to1$ along odd orders.

## Two different puzzles with fifteen on the label

For cyclic groups $C_d$ there is an extra relation to pay for just below a power of two. For $m\ge3$,

$$
T(C_{2^m-1})=m.
$$

Closing the doubling ring by setting the square of the last equal to the first gives the upper bound. Suppose $t=m-1$ triangles suffice, the only smaller possibility by our exponent bound. Use a minimizing presentation and freely and cyclically reduce. Eliminate length-one and length-two relations. A single letter kills that generator, mixed pairs identify two up to inversion, and a square kills its generator because the presented group is cyclic of odd order. In the last case we may add the single-letter consequence before eliminating. Repeat until every relator has length three, discarding empty relators. Minimality keeps all $t$ triangles. Each now has abelian norm three since an inverse pair would cancel cyclically.

The remaining generator count $g$ is at most $t$ by finite abelianization. If $g<t$, retain $g$ independent rows. The square argument gives $d<2^{g+1}\le 2^t$, impossible. Thus $g=t$, and we can apply the doubling graph argument to this actual presentation.

If a remaining three-distinct-variable row involves both constrained and unconstrained components, its normalized Euclidean norm after killing the constrained generators is at most $3/2$. Indeed at most two terms survive, contributing at most $3/2$ in one column or $\sqrt2$ across two columns. Hence $d<(3/4)2^{t+1}<2^{t+1}-1$ for $t\ge2$.

Otherwise no row mixes the two kinds of components. The number of three-distinct-variable rows equals the number of unconstrained components. Each such row must have an unconstrained term since the quotient matrix is nonsingular. Thus the actual presentation splits as a free product of the unconstrained part and the individual constrained components. At most one factor is nontrivial since alternating nonidentity elements of two distinct factors gives a word of infinite order. If that factor is the unconstrained part, its odd abelian order is at most $2^{t-R}$ by the normalized determinant calculation. Each constrained factor has odd abelian order at most $2^t+1$. Both are too small.

In fact the argument gives $d<3\cdot2^{T(C_d)-1}$ for every odd $d\ge5$. The reduction for $g<t$ already gives $d<2^t$, and in the split case $2^t+1<3\cdot2^{t-1}$ for $t\ge2$.

**Cost for cyclic presentations.** Any complex made by the triangular-petal presentation constructor for $C_d$ pays at least $3T(C_d)$. Kill singleton letters and substitute throughout, dropping empty words, which cannot increase total letter excess. If $W$ letters remain in $l$ relators on $g$ generators then $l\ge g$ by finite abelianization. Original branch cost is at least $3(W-2g)\ge3(W-2l)\ge3T(C_d)$. Thus $3m$ is optimal for $C_{2^m-1}$ in this constructor. This argument need not apply to arbitrary complexes with that fundamental group.

**Cost for homology alone.** For $m$ a power of two at least four,

$$
b_C(2^m-1)=3(m-1).
$$

Join rings of sizes $2^j$ for $0\le j<\log m$ only at home. Their cyclic orders $2^{2^j}+1$ are pairwise coprime since each exceeds the product of its predecessors by two. Their product telescopes to $2^m-1$. Total cost $3\sum_j2^j=3(m-1)$ attains the cactus lower bound. A lap concatenating the first generator from each ring has exact order $d=2^m-1$ in homology but infinite order in the fundamental group by free product normal form.

For **fifteen**, rings of orders three and five cost nine extra incidences. Homology suggests trying fifteen laps, yet no positive repetition of that concatenation wins. The four-letter doubling ring costs twelve and genuinely contracts for the first time at fifteen.

## A lower bound with arbitrary branch intersections

Return to the flow matrix without the cactus restriction. Let $e$ count edges and $k$ columns. Pick any $k$ independent rows. Their nonzero absolute determinant is divisible by $d$. We bound this minor by using the shapes of the original **columns**. For a column let $x$ be its full sum of absolute values and $p$ its sum on the selected rows. Put

$$
\alpha=\tfrac16\log(8/3),\qquad \rho=\tfrac12\log(9/8).
$$

Each column is a sum of directed simple cycles with no opposite uses of any edge. Consequently $x\ge3$ and each entry has absolute value at most $\lfloor x/3\rfloor$. A column with $x=3$ is a signed triangle. If a column is exactly twice a signed triangle, halve it in the minor. This preserves integrality and divisibility by the odd number $d$. Keep $x,p$ measured before halving.

### Nontriangle estimates

For every column with $x\ge4$ its restricted Euclidean norm after this adjustment is at most

$$
2^{\alpha x+(p-3)/10-\rho/2}.
$$

The following table bounds its squared norm $W$.

| $x$ | $4,5$ | $6$ | $7,8$ | $\ge9$ |
|---|---:|---:|---:|---:|
| Bound on $W$ | $p$ | $p+2$ | $2p$ | $xp/3$ |

Only six needs comment. A circulation of total six is a six-cycle or two triangles. Different triangles share at most one edge, so at most one entry has magnitude two, adding two over its contribution to $p$. Equal triangles were halved.

The numerical inequality is equivalent to

$$
W^{30}\le (8/3)^{10x}\,2^{6(p-3)}(8/9)^{15}.
$$

For $4\le x\le9$ this follows by substitution for $1\le p\le x$, checked in exact arithmetic below. For larger $x$ the ratio of the two sides using $W=xp/3$ decreases in $x$ since $(10/9)^{30}<(8/3)^{10}$. At fixed $x$ it is maximized at $p=7$ over positive integers, since $(7/6)^{30}>2^6>(8/7)^{30}$. Thus the table suffices.

### Charge the first triangle in each cluster

Order the $m$ triangle columns first. Cluster them by connectivity under sharing an edge **before** restricting rows. Within a cluster start with a triangle missing some edge in the selected minor if possible. Order the rest so each shares an edge with an earlier one.

Use Gram–Schmidt lengths, whose product is the absolute determinant. For each triangle the logarithm of its length is at most $3\alpha+(p-3)/10$, with a possible extra $\rho$ for the first triangle of a fully retained cluster.

* A triangle missing an edge has norm at most $\sqrt p$, enough for $p=1,2$.
* A fully retained triangle with an earlier neighbor has signed inner product $\pm1$ with that neighbor, since distinct independent triangles share at most one edge and the shared edge is present. Projection off that one neighbor already bounds the squared length by $3-1/3=8/3$.
* For a fully retained first triangle the bound with the extra $\rho$ gives exactly $\sqrt3$.

There are at most $(k-m)/2$ fully retained clusters. Indeed, different clusters use disjoint row sets. Each uses at least as many selected rows as its number of triangles by independence. A fully retained cluster uses at least **two more**. The independent columns there are circulations on a connected graph with at least three vertices, so the cycle-space dimension is at most the edge count minus two. Only $k$ selected rows are available.

Consequently the total extra charge is covered by the $-\rho/2$ terms from the other $k-m$ columns. The full column sums total $s+2e$. The selected sums total at most $s+2e-3(e-k)$, since every omitted row had norm at least three. Adding all bounds gives

$$
\log d\le \alpha(s+2e)+(s-e)/10
\le3\alpha s,
$$

using $e\le s$ and $2\alpha>1/10$. This proves the asserted unrestricted lower bound. The earlier [determinant estimate](../boards/branch_flows.md#the-cost-grows-logarithmically) also charges omitted spanning forest edges, which can help at small sizes.

## Sharing edges saves an unbounded additive amount

For each odd prime $p$ use two vertices joined by one direct edge and $p$ paths of length two with private interiors. Orient all paths alike. Along the long paths put the rows $2x_i-x_{i+1}$ cyclically on $p$ variables, and on the direct edge put $-\sum_i x_i$. This extends the [order-seven example](../boards/branch_flows.md). Each column balances. The direct row follows from all the others, and the group is cyclic of order $2^p-1$. The cost is $2p+(p-2)=3p-2$.

Take disjoint copies for $k$ distinct odd primes and put $D=\prod_p(2^p-1)$. The orders are pairwise coprime by the Euclidean algorithm on the exponents, so their sum of cyclic groups contains an element of order $D$. Also

$$
D/2^{\sum p}=\prod_p(1-2^{-p})\ge 1-\sum_{j\ge3}2^{-j}=3/4.
$$

Consequently $b_C(D)\ge3(\sum p-1)$ while $b(D)\le3\sum p-2k$. Thus an unrestricted design can save at least **$2k-3$ incidences** over every cactus design. The savings in this construction are sublinear in $\log D$, leaving the leading coefficient open.

## Checks and scope

Run `python -B lab/test_thread_bound.py`. The [checks](../../lab/test_thread_bound.py) read back the simplices of the actual presentation constructor, count branch incidences and compute integral first homology by independent unit pivots after choosing a spanning tree. They cover doubling rings of orders $2^m+1$ for $1\le m\le12$ and $2^m-1$ for $3\le m\le12$, the arithmetic of the split examples, and every odd target from 3 through 99. Other checks verify larger digit chains and the rational inequalities in the unrestricted proof.

The homology computations do not by themselves prove contractibility. For the cyclic examples the presentation proves exactly when a repetition contracts. No minimum triangle count, optimality outside the cactus case, Lean certification, historical priority or physical trial is claimed.
