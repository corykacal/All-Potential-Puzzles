# Five marks save a third of a lap

A wheel has **90 sites and five marks**. Feel the starting site, then turn the wheel one click at a time. Use each contact to plan the next move. Identify both the starting site and which way the wheel was inserted. Leave it exactly as found.

Put the marks at sites **0, 1, 30, 32, 60**, counting clockwise. A reader can always finish in **60 clicks**. No other five-mark layout can do better. Fix the movements before feeling anything and that same layout needs **90 clicks**. Even moving the five marks to the best possible places for preset reading costs **84 clicks**.

This answers the [returning reader](../boards/context_models.md#3-exact-time-with-three-or-four-marks) question about savings from more marks. We give exact optimum costs for five, and leading costs for both strategies for every fixed larger number of marks.

## Clock and answers

One known binary dial has $n$ sites and $k$ marks. At signed displacement $t$ the reader gets the bit at $x+\epsilon t\bmod n$, with unknown start $x$ and direction $\epsilon\in\{-1,1\}$. The initial bit is free. Each subsequent click costs one, reveals a bit and changes $t$ by one in either direction. The reader must restore the starting position before the housing asks a question. A lap resets the whole part. Exact identification is required. Readings and reversals are private and click costs include the return. We minimize the worst case, optimizing both the placement and the strategy.

Call the adaptive and preset minima $A_k(n)$ and $P_k(n)$. A preset strategy fixes every move in advance. Each quantity is at most $n$ whenever a layout with no dihedral symmetry exists, by reading a full lap.

**Adaptive theorem.** For all $n\ge15$,

$$
A_5(n)=2\lceil n/3\rceil .
$$

At $n=3h\ge15$ we characterize all optimal layouts. **Every one needs a full lap with preset moves.** For any fixed $k\ge5$ the general result is

$$
A_k(n)=\frac{2n}{\lfloor 2k/3\rfloor}+O(k).
$$

**Preset theorem.** For $n\ge15$, let $q$ be the smallest integer at least eight satisfying $n\le C(q)$, where

$$
\begin{aligned}
e&=\lfloor(q+1)/4\rfloor,\\
C_1(q)&=q-1+\lfloor(q-1)/2\rfloor+\lfloor(2q-1)/3\rfloor,\\
C_2(q)&=q-1+\lfloor q/2\rfloor+e+\lfloor(q-e)/2\rfloor,\\
C(q)&=\max(C_1(q),C_2(q)).
\end{aligned}
$$

Then

$$
P_5(n)=\min\{n,2(q-1)\}=12n/13+O(1).
$$

The two optimizations allow different layouts. The asymptotic expression follows since $C_1(q)=13q/6+O(1)$ and $C_2(q)=17q/8+O(1)$.

| Sites | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Adaptive minimum | 8 | 9 | 10 | 10 | 10 | 10 | 12 | 10 | 12 |
| Preset minimum | 8 | 9 | 10 | 11 | 12 | 12 | 14 | 14 | 14 |

The table has a finite minimax certificate below. With fewer than eight sites, five marks leave at most two blanks, forcing a reflection.

## A local constraint and a five-gap bound

A gap is the positive number of clicks between successive marks. Any route shorter than a lap has net displacement zero and even length. If its budget is $2h<n$, the visited interval of displacements has span at most $h$, because every edge of that interval must be traversed twice.

We use the [two local constraints](../boards/context_models.md#a-short-route-must-stay-inside-a-short-interval) with this span $h$. A gap $d$ with neighboring gaps $u\le v$ must satisfy

$$
d+u\le h+1,\qquad d+u=h+1\ \Longrightarrow\ d>v .
$$

The argument there works at any imposed span. In brief, answer blank until $d-1$ distinct sites are known, then marked at the next new site. The two orientations of the gap remain possible. They need another $u$ sites past that mark or $u+1$ on the other end. At equality there is no slack. When $d\le u$, one can instead start at a mark and place the other endpoint at whichever of $\pm d$ is reached first. No third mark can be seen within the span. When $u<d\le v$, the first construction forces all remaining extension past the seen mark. In the placement facing gap $v$ all $u$ replies are blank, agreeing with the placement having preceding gap $v$ and following gap $d$. This excludes equality in both cases.

Write five gaps cyclically as $(D,a,A,B,b)$ with $D$ largest. Then $D\le h$. For $a$ the smaller neighbor is $A$, and equality at $a+A=h+1$ would require $a>D$. Thus $a+A\le h$. Likewise $b+B\le h$. This proves $n\le3h$.

When $n=3h$ all three inequalities must be tight. One gap next to $D=h$ must be one. Starting there and choosing direction, the gaps are

$$
(1,h-1,b,c,h),\qquad b+c=h .
$$

The two inner gaps must differ. If $b=c$, exchanging directions at their common mark gives identical readings to distance at least $b+h-2$ on either side, which is at least $h$ for $h\ge5$. Also $b,c>1$. The case $c=1$ gives a reflection. When $b=1$, the middle unit gap is flanked by two gaps $h-1$. Answer marked initially and place that unit gap in the direction of the first click. Exchanging its ends gives two settings agreeing through displacement $h$ that way and $h-1$ the other way. The first click has made displacement $h$ the other way inaccessible. The reader fails.

## A sweep attaining the bound

The following entire family works, including every remaining equality case.

$$
(1,h-1,b,c,h),\qquad b,c>1,\quad b\ne c,\quad b+c\le h .
$$

All gaps are distinct. Put $p=\min(b,c)$ and $q=\max(b,c)$. Go right to the first mark at distance $t$, possibly zero. Call the nearest gaps around it $L,R$ from left to right. We know $L>t$. Identifying $L,R$ identifies both the mark and orientation, and subtracting the first $t$ clicks gives the start.

Use the first applicable row. Probe the right side progressively, then sweep left and return home. Measurements of both extents start at the first mark. Testing $R\le j$ just means seeing another mark within $j$ steps right.

| Stop extending right when | Right extent | Left extent |
|---|---:|---:|
| $R=1$ or $t\ge q$ | 1 | $h-1$ |
| $R\le p$ or $t\ge p$ | $p$ | $h-p$ |
| $R\le q$ or $t>0$ | $q$ | $h-q$ |
| Otherwise | $h-1$ | 1 |

The left extent always reaches the starting site and the two extents sum to $h$, giving exactly $2h$ clicks. To check the decisions, the cycle of gaps has a unit vertex adjacent to $h-1,h$. Each of $p,q$ has one of those two large neighbors and the other inner gap as its second neighbor.

1. For $R=1$, the left sweep separates $h-1$ and $h$. When $t\ge q$, only those two left gaps are possible, and knowing $L$ and whether $R=1$ identifies $R$.
2. Now $R>1$. If $R=p$, inspecting $q$ on the left separates the two possibilities. Otherwise the row requires $L,R>p$. The only remaining edge is between $q$ and its large neighbor. Inspect $q$ to the left to determine its orientation.
3. Now $R>p$ and $t<p$. For $R=q$, inspecting $p$ on the left suffices. Otherwise $R$ is one of the large gaps. The condition $t>0$ rules out $L=1$, so checking for $L=p$ distinguishes the two cases.
4. Here $R$ is large. The longer right sweep identifies it, and checking for $L=1$ finishes.

For $n\ge15$ take $h=\lceil n/3\rceil$, $b=2$, $c=n-2h-2$. Only $n=16$ gives a forbidden equality. There the minimax check certifies gaps $(1,3,2,4,6)$ at cost twelve. This proves the adaptive formula.

At equality $n=3h$, the proof also gives exactly $2(\lfloor(h-1)/2\rfloor-1)$ optimal bracelets up to reflection and rotation. The unique unit gap and its two distinct neighbors fix the representative above. Exchanging the ends of that unit gap leaves a common interval of span $1+2(h-2)=2h-3$. A preset sublap route sees span at most $\lfloor(3h-1)/2\rfloor$, no larger than that common span for $h\ge5$. Shift the indistinguishable interval onto the chosen route. This proves the full-lap claim.

## Any fixed larger number of marks

For every gap, select the edge to a smaller of its two neighbors in the cycle of gaps. Each selected edge has endpoint sum at most $h+1$. Thin to a minimal edge cover. Its components are single edges and paths of two edges, since an edge between two vertices of degree two would be redundant. A component with $j$ vertices has total length at most $(j-1)(h+1)$ by adding edge bounds. There are at least $\lceil k/3\rceil$ components. Therefore

$$
n\le\lfloor 2k/3\rfloor(h+1).
$$

For the converse put $s=\lceil k/3\rceil$, $r=k-s$. Choose short gaps $1,\ldots,s$ and $r$ distinct longer gaps totaling the rest as evenly as possible. Explicitly subtract $s(s+1)/2+r(r-1)/2$ from $n$, divide by $r$, and use $r$ consecutive integers starting at the quotient. Add one to the largest entries, as many as the remainder. For $n\ge2k^2$ all exceed $s$ and the largest $D$ is at most $n/r+r$. Put one or two long gaps between successive short ones. This is possible since $s\le r\le2s$.

Go right to the first mark at distance $t$. Probe $s$ farther right. If $R\le s$ or $t\ge s$, inspect $D$ on the left. This identifies $L$ and either gives $R$ directly or tells us both gaps are long. A long gap has at most one long neighbor. Otherwise $t<s$ and $R$ is long. Probe to $D$ right and inspect $s$ left. Now $R$ is known and there is at most one possible long $L$ if no short one appears. As before, the trip home fits a sweep of cost $2(D+s)$. Together with the lower bound, or a full lap when cheaper, this proves the general estimate.

## Preset readers with five marks

A fixed sublap inspection gets exactly a prescribed interval of bits. Conversely an interval of span $h$ costs $2h$ to read and restore. Two settings agreeing on any interval of span at least $h$ can be shifted to defeat any such inspection. Put $q=h+1$.

**Necessary inequalities.** For every gap $d$ between neighboring gaps $u,v$, and every pair of consecutive gaps $x,y$,

$$
d+2\min(u,v)\le q,\qquad 2\min(x,y)\le q .
$$

Indeed exchanging the ends of $d$ gives common span $d+2\min(u,v)-2$. Reversing direction about the common mark of $x,y$ gives common span at least $2\min(x,y)-2$.

Write the cycle $(a,c,e,b,D)$ with $D$ largest and $a\le b$. Then

$$
D+a\le q-1,\qquad b\le\lfloor q/2\rfloor,\qquad
c\le\lfloor(q-1)/2\rfloor,\qquad b+2e\le q.
$$

Use the two inequalities at $D$, the mark between $D,b$, gap $a$, and gap $b$, respectively.

* If $b\le c$, then $e+2b\le q$ also. Adding gives $3(b+e)\le2q$. Equality forces $b=e=q/3$. In that case reflection about their common mark agrees through both equal gaps and another $c-1$ sites on either side. Hence $2(b+c)\le q$, impossible since $c\ge b=q/3$. This gives $b+e\le\lfloor(2q-1)/3\rfloor$ and the bound $C_1$.
* If $c\le b$, then $e+2c\le q$. Consequently
  $$
  b+c+e\le\min(\lfloor q/2\rfloor,q-2e)+\lfloor(q-e)/2\rfloor+e .
  $$
  This increases weakly until $e=\lfloor(q+1)/4\rfloor$, the last integer where the first minimum can be $\lfloor q/2\rfloor$, and does not increase afterward. This gives $C_2$.

**Sufficient layouts.** For distinct gaps with just one gap above $q/2$, the first inequality $d+2\min(u,v)\le q$ for every gap suffices. An interval with three marks identifies an ordered pair of distinct successive gaps. With two marks the internal gap identifies the edge uniquely, leaving only reversal, ruled out by the inequality. With one mark, a common interval has span at most the sum of the smaller left and right gaps across the two settings minus two. Each smaller gap is at most $q/2$ unless the two settings have the same exceptional gap $D$ on that side. In that case the other smaller gap is the smaller neighbor of $D$, again sufficient. A blank interval has span at most $D-2$.

For the larger of the two capacities choose the following gaps, favoring $C_2$ at ties.

| Capacity | $a$ | $c$ | $e$ | $b$ | $D$ |
|---|---:|---:|---:|---:|---:|
| $C_1$, $t=\lfloor(2q-1)/3\rfloor$ | 1 | $\lfloor(q-1)/2\rfloor$ | $t-b$ | $\lfloor(t-1)/2\rfloor$ | $q-2$ |
| $C_2$, $e=\lfloor(q+1)/4\rfloor$ | 1 | $\lfloor(q-e)/2\rfloor$ | $e$ | $\lfloor q/2\rfloor$ | $q-2$ |

For $q\ge8$ the second row has $1<e<c<b<D$ and satisfies every required inequality by substitution. The first row is used only from $q=17$ onward, by checking eight through sixteen. There $1<b<e<c<D$ and $b+2e\le q$, $e+2b\le q$ by the three residues modulo three. The remaining tests follow immediately.

Both capacities are nondecreasing with increments at most three. In the second row, whenever $e$ increases the term $\lfloor(q-e)/2\rfloor$ stays fixed. Since $C(7)=13$, for $n\ge15$ choose the least qualifying $q\ge8$ and shorten $D$ by $C(q)-n\le2$. It still exceeds $q/2$ because at $q=8$ the reduction is at most one. This proves the preset formula.

## A finite formula for the preset leading term at any fixed mark count

There is also a way to compute the leading preset cost for larger $k$ without searching longer and longer wheels. Put nonnegative real gap variables $x_1,\ldots,x_k$ on a cycle. At each vertex take both ordered versions of its incident gap pair, giving $2k$ indexed pairs $(L_i,R_i)$. Keep both copies even if their values coincide. Let $B_k$ be the **maximum of $\sum_j x_j$** subject to

$$
\begin{aligned}
x_j+2\min(x_{j-1},x_{j+1}) &\le1 &&\text{for every gap},\\
\min(L_i,L_{i'})+\min(R_i,R_{i'}) &\le1 &&\text{for } i\ne i'.
\end{aligned}
$$

This is an exact finite recipe for a rational number. Enumerate permutations ordering the $k$ variables, allowing equality. Each minimum now selects a specified variable. Maximize the resulting linear objective at the vertices of each bounded rational polytope. Equivalently, intersect all choices of $k$ independent bounding planes and retain feasible intersections. The constant vector $1/3$ is feasible.

For fixed $k\ge5$,

$$
P_k(n)=\min\{n,2n/B_k\}+O(k).
$$

Indeed on any winning sublap reader of span $h$, divide each gap by $h+1$. The first constraints are the reflected two-mark tests. For the second, put both oriented settings at their respective central marks. Their common interval extends one less than the smaller gap to each side, so the second inequalities are necessary. This gives $n\le(h+1)B_k$. Conversely, when all the gaps are positive distinct integers, these two families with right side $h+1$ are sufficient by the same analysis of intervals with zero, one, two or at least three marks.

To turn a real maximizer into distinct integer gaps for $n\ge k(k+1)/2$, order its entries and let $r_j$ be their ranks from one through $k$, breaking ties arbitrarily. Take

$$
g_j=\left\lfloor \frac{n-k(k+1)/2}{B_k}\, x_j\right\rfloor+r_j.
$$

This keeps the entries positive and distinct. Add the shortfall to the unique largest entry. It is less than $k$, so each final gap is at most $(n/B_k)x_j+2k$. Both families of tests now hold with right side $\lceil n/B_k\rceil+6k$. This proves the estimate, using a lap when cheaper. Distinct gaps ensure asymmetry. In particular $B_5=13/6$ by the exact five-mark formula. The feasible vector $(0,1/2,1/3,1/3,1)$ also displays that limiting shape directly. The zero only describes a normalized limit.

**Exact fixed-$k$ variant.** To permit equal integer gaps, enumerate weak orders including their tie classes. At two distinct oriented marked settings, walk along their rightward gap lists to the first unequal entries. If none exist the entire readings coincide, so reject that order. Otherwise let $d_R$ be the sum of the common prefix plus the smaller of the unequal entries. Define $d_L$ from the leftward lists in the same way. These are the two first disagreement distances. Replace the two displayed test families by $d_L+d_R\le h+1$ for each pair and the blank-run tests $g_j\le h+1$. This is exact, since any common interval is either blank or can be aligned at one of its marks. Each weak order now gives only linear integer constraints, including positivity, the sum $n$ and the chosen equalities and strict inequalities. Minimizing $h$ and comparing with a lap recovers the exact preset answer. The number of variables and constraints depends on $k$ alone.

## Evidence and scope

Run `python -B lab/test_reader_bound.py` for the [checks](../../lab/test_reader_bound.py). The small exact minima enumerate asymmetric gap layouts modulo rotation and reflection. The minimax recurrence tracks the candidate settings, visited interval and current endpoint. It tries the two next unseen sites, charges travel to each and takes the worst of both possible replies. A singleton pays the return to zero. Any intervening movement over known bits can be shortened. A lap caps the answer, so zero displacement suffices in the search for improvements. The preset check instead sorts every oriented rotation and measures the longest common prefix.

Further tests verify the equality classification at 15, 18 and 21 sites, replay the sweep including restoration across all oriented starts of the stated sample families, compare preset optima through 22 sites, and check the ninety-site example. For larger $k$ the estimate leaves additive terms open.

The preset prefix criterion belongs to the theory of [orientable sequences](https://arxiv.org/abs/2108.03069), also studied through [long-period constructions](https://arxiv.org/abs/2401.14341). Those papers motivate recovering position and direction from a consecutive window. Here the number of marks is fixed, a physical return is charged, and a reader may choose reversals from previous contacts. The claims are mathematical and computational in this model. No historical priority, physical trials or measured usability are asserted.
