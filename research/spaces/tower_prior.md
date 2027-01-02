# Exact capacity between the pair and triple towers

At six moves and fourteen states a puzzle can have **24** shortest solutions with the same action counts. If the states must be exactly the sets of completed tasks allowed by pairwise precedence constraints, the maximum falls to **22**. This gap repeats for every multiple of three moves at one state below the triple tower. In the rest of the range below, the two optima coincide.

This extends [the pair and triple bound](../words/word_resources.md) to every intermediate integer budget. The proof includes a short exact-arithmetic exhaustion of possible rank sizes, reproduced below. It concerns mathematical machines and set systems. It adds no physical trials or Lean proof.

## Theorem

Let $d\ge1$ and $0\le h\le\lfloor4d/3\rfloor$ be integers. Put $S=d+1+h$. Each of the following maxima has the same value $C$.

1. The number of distinct shortest winning words in a machine with at most $S$ states and shortest length $d$, under the [equal-price hypotheses](../words/word_resources.md#a-sharp-meter-condition) for **any fixed Sidon alphabet of at least three letters**. The designer chooses the common total price.
2. The number of full chains in at most $S$ subsets of a $d$-element ground set.
3. For any $n\ge3$ and $k\ge2$ with $d=n(k-1)$, the number of full chains in at most $S$ points of $[k]^n$. A step raises one coordinate by one.

Let $P$ be the maximum number of linear extensions of a $d$-element poset having at most $S$ antichains, including the empty antichain. Equivalently one counts full chains in its entire family of ideals.

For $2h\le d$, both answers are $2^h$. Otherwise write

$$
4d-3h=5l+r,\qquad 2h-d=5j+r,\qquad 0\le r\le4.
$$

The remainders agree because the difference is $5(d-h)$. Both quotients are nonnegative, and $d=2l+3j+r$, $h=l+4j+r$.

* If $l\ge1$, then $C=P=2^{l-1}6^j F_{r+3}$ with $F_1=F_2=1$ and the Fibonacci recurrence.
* If $l=0$, take the following entries, multiply by $6^j$, then round down.

| $r$ | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $C/6^j$ before rounding | 1 | 8/6 | 14/6 | 4 | 6 |
| $P/6^j$ before rounding | 1 | 8/6 | 14/6 | 22/6 | 6 |

Thus for $d=3t$ and $S=7t$ we have $C=4\cdot6^{t-1}$ and $P=\lfloor22\cdot6^{t-2}\rfloor$. The missing state changes which kind of rule is optimal. At $S=7t+1$ both allow $6^t$ orders.

**Exact price of an alternative prerequisite.** Give each task one irreversible move. Record only its completed status and allow all orders satisfying the prerequisites. At $d=3t$ and $S=7t$, exactly one two-way alternative is necessary and sufficient to attain $C$ if all other prerequisites are ordinary pairwise comparisons. In the first triple let C require *A or B*, then require completion of each triple before starting the next. The only excluded local subset is the singleton C. Every available subset lies on a win. This gives a concrete rule for a physical interlock with two possible releases. The lower bound counts states of completed tasks and assumes no auxiliary tasks. It says nothing about how many physical parts implement the release.

## Achieving the counts

Concatenate blocks by requiring every task of an earlier block to precede every task of each later block. This adds lengths and overheads $h$, and multiplies counts. Full antichains of size two and three give the familiar pair and triple blocks. For $2h\le d$ use $h$ pairs and the remaining singles.

On $m$ positions let $D_m$ require $i$ before $j$ exactly when $i+2\le j$. Its extensions are disjoint adjacent swaps of the original order. The first choice either uses position one, or uses position two followed by one. Iteration gives $F_{m+1}$ orders. Every interior rank of ideals has two choices, the initial segment or the same set with its last position replaced by the next one. Thus $h=m-1$. For $l\ge1$ concatenate $D_{r+2}$, $l-1$ pairs and $j$ triples.

For $l=0$ first consider $r=1,2,3$ and $j\ge1$. Take $D_r$ followed by a triple. Remove the single comparison between the last prefix task and the first task of the triple. This is a cover, so deletion preserves transitivity. Exactly one extra ideal becomes legal, containing the first $r-1$ prefix tasks and the first triple task. The new orders use that ideal, with $F_r$ prefixes before the crossing and two orders of the remaining pair afterward. In total the block has

$$
d=r+3,\qquad h=r+4,\qquad 6F_{r+1}+2F_r\in\{8,14,22\}
$$

orders. Append $j-1$ triples. For $r=3$ unrestricted families can instead take one triple with one singleton removed (four orders in seven states) followed by $j$ full triples. This works also at $j=0$, where the best poset is $D_3$. For $r=1,2$ at $j=0$ use a single task or a pair, leaving one spare state. For $r=0$ use $j$ triples. For $r=4$ use a single task and $j+1$ triples.

**Three controls suffice.** Number positions in the specified order across all blocks. Incomparable positions are at distance at most two. Color positions cyclically with any $n\ge3$ letters. Each color class forms a chain, so an ideal is determined by its vector of color counts. The deleted-singleton family is also a subfamily of ideals of its underlying triple construction. Color counts therefore embed the chosen family into a grid and preserve its distinct paths. When $n\mid d$ every coordinate takes exactly $d/n$ increments. This proves attainability on the stated grids. Using three letters as controls, each added position has its color's price, so every winning order has the same total. Invalid actions may restart. The upper bound on the control model applies to both kinds of grids by giving their increments distinct unit prices, with the one- and two-dimensional Boolean cases embedded by adding unused letters.

## Upper bound by rank sizes

Use [the prefix-price reduction](../words/word_resources.md#why-the-bound-holds), cutting at each singleton rank. In the ideal model there is no enlargement. Every ideal is on a full chain, and the interval between two fixed ideals is the lattice of ideals of the induced poset on their difference. For the other models merging states and adding compatible transitions can only help. Each remaining graph has at most two paths between fixed endpoints two steps apart. Two vertices in one rank share at most one neighbor on either adjacent rank. We count paths in this graph. The product-of-widths argument already proves the assertion when $2h\le d$.

Write $A=\sqrt{2/B}$, $B=(9/2)^{1/5}$ and define

$$
D(d,h)=(A^d B^h)^{10}=(64/9)^d(81/4)^h.
$$

For a segment with $N$ paths define its normalized score as $N^{10}/D(d,h)$ using its own length and overhead. Scores multiply at singleton cuts. We will bound the score by a function $T(q)$ of just $q=4d-3h$, including negative $q$ for an individual segment. Write $f(d,h,N)=N^{10}/D(d,h)$ and form the following vectors indexed from zero.

$$
\begin{aligned}
R&=(1,f(3,2,3),f(4,3,5),f(5,4,8),f(6,5,13)),\\
M&=f(4,5,8),\\
U&=(1,M,f(5,6,14),f(6,7,z),f(1,0,1)).
\end{aligned}
$$

Use $z=22$ for the ideal model and $24$ otherwise. Set $T(q)=M$ for $q\le-5$, $U_{q\bmod5}$ for $-4\le q<5$ and $R_{q\bmod5}$ for $q\ge5$.

The certificate below checks $M\le T(q)\le1$ and $T(x)T(y)\le T(x+y)$. It suffices to test $-5\le x,y\le9$. A term at or below $-5$ makes the product at most $M$, and replacing any larger positive argument above nine by its representative in $[5,9]$ leaves its factor unchanged and can only decrease the target since $U\le R$ entrywise. A spare or merged state contributes a factor $B^{-10}<M$ relative to the original budget. Consequently a segment bound proves the global bound even after trimming. Taking tenth roots gives the stated formulas because adding a pair or triple leaves the score unchanged. Round down at the end.

For length one the score is $U_4$. At length two both orders are present and the score is one. For length three, $h=2$ gives at most three paths by the forbidden rectangle. At $h=3$ there are at most four by the two-step condition. For ideals the underlying three-element poset has at least one comparison since a full antichain uses eight ideals. Thus there are at most three extensions, meeting the tighter bound. At $h=4$ the maximum is six. For $h\ge5$, interior widths $u,v$ give at most $2\min(u,v)\le h+2$ paths. At $h=5$ seven gives score $U_2$, and from $h=6$ onward even this linear bound has score below $M$ by the ratio of successive terms.

### Longer segments

Each end uses two transitions. If the first two widths after the singleton are $u,v$, the row of two-step counts has entries at most two. Each entry equal to two consumes a distinct pair of the $u$ parents by the shared-neighbor restriction. Its squared norm is at most

$$
E(u,v)=v+3\min(v,\tbinom{u}{2}).
$$

Use the reversed argument at the other end. At length four both vectors meet at the same middle rank.

For an interior transition orient the incidence matrix with $m\le n$ rows and columns respectively, $s=m+n$. The squared operator norm is at most

$$
J(m,n)=\max\left(s-2,\frac{s-1+\sqrt{(n-m+1)^2+4(m-1)}}{2}\right).
$$

With no full row this is the row-sum bound from the pair/triple proof. With a full first row the Gram matrix is entrywise bounded by a matrix with first diagonal entry $n$, all other entries one. Its largest eigenvalue is the second term, obtained on vectors constant off the first coordinate. The certificate rounds the square root upward.

Multiplying the two $E$ factors and the interior squared norms bounds $N^2$. Compare each individual bound to its squared allowance from the pair/triple proof, $4B^{2u+v-5}$ at an end and $2B^{s-3}$ internally. Every ratio is at most one. A ratio below $M^{1/5}$ suffices to discard the entire segment. The following bounds justify finite width limits, using $B>1.35$ and $M^{1/5}>0.65$.

* For $u\ge4$ the end ratio is at most $v/B^{v+3}$, largest at $v=3$. For $v\ge8$ and $u\ge3$ use $v/B^{v+1}$, and for $u=2$ use $(v+3)/(4B^{v-1})$. Both decrease there. All three bounds are below $0.65$ on their stated ranges.
* If an internal width is at least eight, $s\ge10$. Use $(s-1)/(2B^{s-3})$, below $0.65$ and decreasing. The remaining finite cases are checked directly.

### Reproducible certificate

Run the following self-contained Python with assertions enabled. A prefix of internal widths $w$ ends at $v$. It has used $\lvert w\rvert$ transitions, overhead $\sum(w_i-1)-(v-1)/2$ with half the last rank charged, and product $P$ of squared norm bounds. The pruning test compares its twentieth powers with $M^2$. The rounded internal ratios are strictly below one on a finite set, so recursion terminates. Reflection accounts for the orientation test. The only outputs are widths whose integer path ceiling from norms alone still exceeds the target, followed by the desired upper bound.

```python
from fractions import Fraction as F
from math import isqrt

def D(d, h):
    return F(64,9)**d * F(81,4)**h

def fee(d, h, n):
    return n**10 / D(d,h)

R = [1, fee(3,2,3), fee(4,3,5), fee(5,4,8), fee(6,5,13)]
M = fee(4,5,8)

def T(q):
    if q <= -5:
        return M
    return (R if q >= 5 else U)[q % 5]

def end(u, v):
    return v + 3*min(v, u*(u-1)//2)

def step(m, n):
    m, n = sorted((m,n))
    x = isqrt(10**8*((n-m+1)**2 + 4*(m-1))) + 1
    s = m+n
    return max(s-2, F(10000*(s-1)+x, 20000))

def visit(w, P):
    v = w[-1]
    h = sum(w)-len(w)
    d = len(w)+2
    if P**10 < M**2 * D(2*d-4, 2*h-v+1):
        return
    for u in (2,3):
        z = w+(u,)
        if z > z[::-1]:
            continue
        H = h+u-1
        cap = D(d,H) * T(4*d-3*H)
        bound = (P*end(u,v))**5
        if bound > cap:
            k = 0
            while (k+1)**10 <= cap:
                k += 1
            if bound >= (k+1)**10:
                print(z,k)
    for u in range(2,8):
        visit(w+(u,), P*step(v,u))

for poset in (False, True):
    print('ideals only', poset)
    U = [1, M, fee(5,6,14), fee(6,7,22 if poset else 24), fee(1,0,1)]
    assert min(R+U) == M and max(R+U) == 1
    assert all(u <= r for u, r in zip(U, R)) and F(4, 81) < M
    for i in range(-5,10):
        for j in range(-5,10):
            assert T(i)*T(j) <= T(i+j)
    for v in range(2,8):
        for u in range(2,8):
            assert step(v,u)**10 < D(2,v+u-2)
        for u in (2,3):
            assert end(u,v)**10 <= D(4,2*u+v-3)
            visit((u,v), end(u,v))
```

The unrestricted run leaves **222233** with target 36, where the digits give consecutive internal widths. The ideal run also leaves **22233** with target 22 and **333** with target 11.

* For the first two patterns take the last width-two rank. The sorted prefix counts there are componentwise at most $(5,3)$ and $(3,2)$ respectively. A step between two width-two ranks sends sorted counts $(a,b)$ to at most $(a+b,a)$ because a full rectangle is forbidden. Each of the two remaining source vertices reaches at most three next vertices and together they have at most four edges into that rank. Each neighbor has at most two suffixes. The sorted suffix counts are therefore bounded in largest entry by six and in sum by eight. The dot products are at most $5\cdot6+3\cdot2=36$ and $3\cdot6+2\cdot2=22$.
* For **333**, twelve paths would require all three middle sets to have two parents and two children. On four elements these middle sets must be all pairs from the three available singletons. Their required upper neighbors are then all four three-element sets. Only three are available. This proves the ideal bound.

As an independent check, [the shifted-family search](../../lab/word_resources.py) agrees through $d=6$. One can enumerate naturally labeled posets starting from the empty poset and adjoining each new largest label as a maximal element above any one existing ideal. The number of such posets for $d=1,\ldots,6$ was $1,2,7,40,357,4824$. Counting full chains of their ideal lattices gave the six-element maxima $1,2,4,8,10,13,18,22,36$ at $h=0,\ldots,8$.

For the alternative prerequisite, collect all vectors of A, B, C counts at all prefixes of the admitted orders, including the empty prefix. Give the origin count one. At each other vector add the counts of its available unit predecessors. For $t=1,2,3,4$ this direct grid check gave $7,14,21,28$ points with $4,24,144,864$ paths respectively. These enumerations are checks separate from the all-length certificate.

## Primary sources and limits

* [Johnson, Leader and Russell, pp. 3–5](https://arxiv.org/pdf/1309.4643#page=3) explicitly single out $t=3$ and $t=d/2$ in Conjecture 5, describe adjacent block sizes in Conjecture 6, and ask the poset question separately in Question 8. The pair case and fixed width-two ranks are prior observations. Count blocks from their definition since the parameter line immediately before Conjecture 6 uses $t-1,t$ while the blocks there have sizes $t,t+1$. The theorem here covers every budget up to the triple tower and distinguishes the poset and arbitrary-family answers even between tower sizes. Their Question 9 concerns dimension two. Our cyclic labeling requires at least three coordinates.
* [Dallant and Kozma, §4.2](https://arxiv.org/pdf/2604.05645#page=18) and [Jabal Ameli, Nederlof and Wang, v2, Theorem 3.4](https://arxiv.org/pdf/2604.05661v2#page=10) disprove unrestricted tower optimality. The latter gives an explicit size-34 ground set, so the distinction between small fixed blocks and two large blocks matters. A [separate scalar-price failure](../words/sidon_words.md) also sits beyond this theorem's budget.
* [Andoni, Dallant, Kozma and Yu, Theorem 1.1 and §3](https://arxiv.org/pdf/2607.11311#page=4) identify the optimal normalized chain density at bounded normalized size with an information-theoretic supremum. The supremum ranges over ground-set sizes. A precise way to see the difference is to take $d=3t$. At either $S=7t$ or $7t+1$, the normalized size $S^{1/d}$ tends to one. Dropping one state loses a factor of $2/3$ in the full-chain maximum, but the ratio of normalized chain densities is $(2/3)^{1/d}$, also tending to one. The exact finite gap and the extra ideal requirement need separate arguments.

The primary-source check did not locate a prior proof of the full integer-budget formulas. Historical priority remains unverified. No bound above $\lfloor4d/3\rfloor$ or classification of all intermediate maximizers is claimed.
