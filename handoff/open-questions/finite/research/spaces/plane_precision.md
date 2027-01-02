# How much precision does each extra row buy for many projective planes?

**A seventh row does not help, and the eighth does.** With six or seven additive rows the best uniform margin for $p$ planes shrinks like $1/p$. With eight rows it shrinks only like $1/\sqrt p$. In general, for a fixed number $r\ge6$ of rows the best margin has order $p^{-1/e}$ with
$$
e(r)=\lfloor 2r/3\rfloor-3 .
$$

| Rows $r$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|
| Exponent $e(r)$ | 1 | 1 | 2 | 3 | 3 | 4 | 5 | 5 | 6 | 7 |

Every third row is wasted, and the other two of each three add one dimension of room. This answers the question left by [the six-row note](plane_min.md#precision-with-six-rows), which asked whether the seventh row could permit a two-dimensional packing. It cannot. The packing appears one row later.

## A small example

Take 49 planes on one common triangle. The six explicit rows of the earlier note have margin about $1/400$ when every label weight is at most one. The eight rows below have margin exactly $1/100$. At 10000 planes the same two recipes give about $1/80000$ and at least $1/1600$.

Give plane number $7x+y$ the two digits $x,y$ from 0 to 6. Three of the eight rows reject a shared edge with the wrong private label. Two rows read $x$ and $y$ on the first private label. Two read $y$ and $x+6-y$ on the second. The last ones read $x+y$ and $6-y$ on the third. Two different planes then always have, in enough rows, an unequal reading with the direction needed.

## The model

The three shared labels are $s_0,s_1,s_2$ and plane $h$ has private labels $u_{h,0},u_{h,1},u_{h,2}$. Indices of labels count modulo three. The allowed triangles are $s_0s_1s_2$ and, for every $h$ and $i$,
$$
s_is_{i+1}u_{h,i+2},\qquad s_iu_{h,i}u_{h,i+1},\qquad s_iu_{h,i}u_{h,i+2}.
$$
These are the supports of [the shared-triangle complex](double_plane.md) with $2,3,5$ renamed. The smallest forbidden sets are, in each plane, six **anchor triples** $s_is_ku_{h,i}$ with $k\ne i$, three triples $s_iu_{h,i+1}u_{h,i+2}$ and the private triple, and all pairs of private labels from two planes.

A row has a weight in $[0,1]$ for every label and a cap. The rows have margin $\delta$ when every allowed set costs at most the cap minus $\delta$ in every row, and every forbidden set costs at least the cap plus $\delta$ in some row. Write $\delta_r(p)$ for the best margin of $r$ rows. Six rows are the least possible for $p\ge2$.

**Theorem.** For every $r\ge6$ and $p\ge1$, with $e=e(r)$,
$$
\frac1{8e\lceil p^{1/e}\rceil}\;\le\;\delta_r(p),\qquad\qquad p\le 6^r\Bigl(1+\frac1{2\delta_r(p)}\Bigr)^{e}.
$$
So $\delta_r(p)$ has order $p^{-1/e}$ for fixed $r$. Status: `written`. The lower bound was also checked by exact arithmetic on all forbidden pairs and triples for $6\le r\le15$ and up to 256 planes (`computed`).

## The rows

Put $m=\lceil p^{1/e}\rceil$, $a=\lceil e/2\rceil$ and $b=\lfloor e/2\rfloor$, so that $a+2(b+1)\le r-3$ and $b\le a\le b+1$. Give plane $h<m^e$ the digits $x_1,\dots,x_a,y_1,\dots,y_b$ of $h$ in base $m$. Let $X=\sum x_t$, $Y=\sum y_t$ and $M=b(m-1)$. Read $x_t$ as zero for $t>a$.

Three **anchor rows**, one for each $i$. Charge 2 on $s_i$, 1 on the other two shared labels, 3 on every $u_{h,i}$ and 0 elsewhere. The cap is 5. Allowed sets cost at most 5. The anchor triples $s_iu_{h,i}s_k$ cost 6 and so do the pairs $u_{h,i}u_{h',i}$.

The other rows are **free rows**. Each has a heavy label $i$ and a level $\ell(h)$ for every plane, between 0 and $e(m-1)$.

| Heavy label | Levels of its rows |
|---|---|
| 0 | $x_1,\dots,x_a$ |
| 1 | $y_1,\dots,y_b$ and $X+M-Y$ |
| 2 | $x_1+y_1,\dots,x_b+y_b$ and $X+M-\sum_{t\le b}(x_t+y_t)$ |

If a row is left over, give it heavy label 2 and level 0. With $B=4e(m-1)+4$ and $d_h=2\ell(h)+2$, a free row charges 1 on $s_{i+1}$, 0 on the other shared labels, and
$$
B-d_h,\quad d_h-1,\quad d_h\qquad\text{on}\qquad u_{h,i},\;u_{h,i+1},\;u_{h,i+2}.
$$
The cap is $B$. This is the row of the earlier note with a free choice of level.

**Every allowed set passes.** In a free row the heavy label with one light label and an allowed shared label costs at most $B$. Without the heavy label the cost is at most $2d_h\le B$. With two shared labels the cost is at most $1+B-d_h$ or $1+d_h$.

**Forbidden sets inside one plane.** The row with heavy label $i$ charges $B+1$ on $u_{h,i}u_{h,i+2}s_{i+1}$ and at least $B+1$ on the private triple. All three heavy labels occur, so the three triples are rejected.

**Two planes.** Let $h\ne h'$ and consider $u_{h,i}$ with $u_{h',k}$. For $i=k$ an anchor row rejects. For $i\ne k$ it is enough to have either a row with heavy label $i$ and $\ell(h)<\ell(h')$, since it charges at least $B-d_h+d_{h'}-1\ge B+1$, or a row with heavy label $k$ and $\ell(h')<\ell(h)$.

The levels of each heavy label add up to $X$ plus a constant that is the same for all planes. If $X(h)<X(h')$, then each heavy label has a row whose level goes up from $h$ to $h'$. If $X(h)>X(h')$, each has a row whose level goes down. Suppose $X(h)=X(h')$ and both conditions fail. Then no level of label $i$ goes up, and their sums agree, so all levels of label $i$ agree. In the same way all levels of label $k$ agree. Any two of the three groups of levels determine all digits. From groups 0 and 1 this is clear, and groups 0 and 2 give $x$ and then $y$ because $b\le a$. Groups 1 and 2 give $y$, then $x_1,\dots,x_b$, and then $x_{b+1}$ from $X$ when $a=b+1$. So $h=h'$, a contradiction.

All weights are at most $B-2<4em$ and every gap is one. Dividing each row by $4em$ and placing the cap in the middle of the gap gives margin $1/(8em)$. ∎

For $e=1$ these are six rows with margin at least $1/(8p)$, the value of the earlier note.

## Why no arrangement does better

Let $r$ rows have margin $\delta$.

**Anchored rows.** Call a row anchored on plane $h$ with label $i$ if an anchor triple containing $u_{h,i}$ costs more than the cap. Two anchor triples of one plane can cost more than the cap of one row only if they share two labels, since in all other cases the two triples split into two allowed ones. Among three of the six anchor triples some two share at most one label, because sharing two labels makes the six triples into a cycle of length six. So each row rejects at most two, and **at least three rows are anchored on every plane**.

If a row is anchored on $h$ with label $i$ through $s_is_ku_{h,i}$ and it rejects a pair $u_{h,v}u_{h',w}$ with $h'\ne h$, then $v=i$. Otherwise one of $s_iu_{h,i}u_{h,v}$ and $s_ku_{h,i}u_{h,v}$ is allowed. This allowed triple and the remaining shared label with $u_{h',w}$ contain the same labels as the two rejected sets, which is impossible.

**Heavy labels.** In a row with cap $c$ at most one private label of a plane weighs at least $(c+\delta)/2$, because two of them form an allowed pair. Call it heavy.

**Types.** For every plane record, in each row, whether the row is anchored on it, and a label. The label is one through which the row is anchored, or the heavy label of an unanchored row, or 0 if there is none. There are at most $6^r$ types. Let $H_j(h)$ be the weight in row $j$ of the recorded label of $h$.

Take two planes $h\ne h'$ of the same type and labels $i\ne k$. Some row $j$ rejects $u_{h,i}u_{h',k}$ with margin. It is not anchored, since an anchored row would have $i$ and also $k$ as its recorded label. One of the two labels is heavy. If it is $u_{h,i}$, then $i$ is the recorded label of row $j$ and $u_{h',i}u_{h',k}$ is allowed. Comparing with the rejected pair gives $H_j(h)\ge H_j(h')+2\delta$. In the other case $k$ is the recorded label and $H_j(h')\ge H_j(h)+2\delta$.

**Counting.** Fix a type. Let $J_i$ be the set of unanchored rows with label $i$. These three sets have at most $r-3$ elements together, so two of them, say $J_i$ and $J_k$, have at most $\lfloor2(r-3)/3\rfloor=e+1$ elements together. Leave out one row $j_0$ of $J_i\cup J_k$ and record $\lfloor H_j(h)/2\delta\rfloor$ for the at most $e$ others. Two planes of the type with the same record agree, because otherwise the pair $u_{h,i}u_{h',k}$ and the pair $u_{h,k}u_{h',i}$ would both have to be rejected by row $j_0$, and the two comparisons go in opposite directions. Each record entry takes at most $1+1/(2\delta)$ values, which gives the bound. ∎

The constant $6^r$ is not optimized. The two halves also give the cost of a margin that does not shrink at all. A fixed margin needs a number of rows of order $\log p$, and that many rows are enough.

## Best margins for few planes

The table lists exact values of $\delta_r(p)$ found by search, and lower bounds where the search was not finished. Status: `computed`.

| Planes | 6 rows | 7 rows | 8 rows | 9 rows |
|---:|---:|---:|---:|---:|
| 2 | 1/12 | 1/8 | 1/4 | 1/4 |
| 3 | 1/14 | 1/10 | 1/6 | 1/6 |
| 4 | 1/14 | at least 1/10 | | |
| 5 | 1/22 | at least 1/14 | | |
| 6 | at least 1/26 | | | |

One plane alone has best margin $1/4$, with five rows. For few planes the seventh row does improve the margin. Only the order in $p$ stays the same.

For a fixed assignment of forbidden sets to rows the best margin is a linear program. For a set $R$ of forbidden sets and the family of allowed sets its value is the largest $\delta$ with a weight vector in $[0,1]$. Linear duality bounds it by $\tfrac12\sum_x\max(0,\mu(x)-\lambda(x))$, where $\mu$ is the expected number of times label $x$ occurs in a random member of $R$ and $\lambda$ the same for a random allowed set. The program asks a satisfiability solver for an assignment, solves the linear program of each row, and turns every row that does not beat the best known margin into a forbidden combination with such a pair of distributions. Values and certificates are compared as exact fractions. The search ends when no assignment avoids all forbidden combinations.

## Scope and limits

The result is about the specified supports with real weights between zero and one. It does not count the horizontal travel limit of [the weighted construction](stable_diagrams.md#a-weighted-construction), and no physical trial is claimed. Constants are not sharp.
