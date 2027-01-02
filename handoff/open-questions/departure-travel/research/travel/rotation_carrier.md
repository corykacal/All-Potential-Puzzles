# Five openings can carry a route rule that never repeats

The [six-opening design](two_sliders.md) has an optimal price difference that no repeating route attains. It leaves two questions. Can the cheaper device have only one slider, and do fewer than six openings suffice? **Neither is decided here.** What is proved is one half of a possible answer. A single device with two sliders and **five** openings already has the irrational balance built into its own bill: among all closed routes put together from two fixed loops, its bill per crossing comes arbitrarily close to 1 and never reaches it. What is missing is a second device, if possible with one slider, that makes every other route worse. It is also proved that with five or fewer openings at least one opening must be used at two different places for this mechanism to work.

Status:

* Theorem 1 (five openings on the dearer device, routes built from two loops): written, with exact finite checks.
* Proposition 2 (at most five matched poses give powers of one number only): written.
* Lemma 3 (bill formulas for both devices) and the necessary conditions in "What the cheaper device has to do": written.
* One slider on the cheaper device: unchecked. No example and no impossibility proof.
* Fewer than six openings for the complete problem: unchecked. [Three are necessary](price_gap.md).

The model is the one in [two sliders](two_sliders.md#model). $P(w)$ and $Q(w)$ are the least cyclic Manhattan travels of the dearer and the cheaper device on a lap $w$, each minimized separately. Rail travel cancels in the difference and is left out.

## Why the dearer device has to carry the rule

Suppose Q has one slider. By [theorem 2 of the earlier note](two_sliders.md#one-slider-is-not-enough-for-the-dearer-device), with the roles exchanged, the supremum of $(Q(w)-P(w))/|w|$ is attained by a lap of length at most $2(k-1)$ for $k$ openings. So only $P-Q$ can have an unattained maximum. In addition the bill of Q is then a sum of local charges that depend on three consecutive letters (Lemma 3). All long memory has to sit in the separate minimization of P. In the six-opening design it sits in Q.

**Lemma 3.** For a compact convex set $X$ put $\sigma_X(u)=\min_{x\in X}u\cdot x$. For a lap $w=X_1\dots X_n$ with indices read cyclically,
$$
P(w)=\max\Bigl\{\sum_i\sigma_{X_i}(p_{i-1}-p_i)\ :\ p_i\in[-1,1]^2\Bigr\} ,
$$
where $p_i$ belongs to the step from $X_i$ to $X_{i+1}$. At an optimum with poses $x_i$ one has $p_i\cdot(x_{i+1}-x_i)=\|x_{i+1}-x_i\|_1$, so $p_i$ lies on the boundary of the square. If Q has one slider with disjoint intervals $[l_X,r_X]$, its bill is the sum over all visits of $-2r_X$ if both neighbors are to the right of X, of $+2l_X$ if both are to the left, and of 0 otherwise.

*Proof.* The Manhattan length of $v$ is the maximum of $p\cdot v$ over the square. Exchange minimum and maximum, which is allowed for a bilinear function on compact convex sets, and collect the terms of $x_i$, which are $(p_{i-1}-p_i)\cdot x_i$. Openings are disjoint, so no step has length zero. For one slider the sign of every step is fixed by the two letters, and the best pose at each visit is independent of the others. ∎

The formula turns $P(w)-Q(w)$ into a single maximum over the vectors $p_i$ and the word. The vectors $p_i$ can therefore hold a reading, just as the poses of Q do in the six-opening design. If $X$ has an edge through a pose $x$, the value $\sigma_X(u)=u\cdot x$ is reached exactly when $u$ is normal to that edge with the right sign. So an edge of slope $s$ links two consecutive vectors.

## Five openings

Here are the openings of P. Multiply by a common denominator and translate to get nonnegative integer corners. This changes all bills by a common factor.

| Opening | Corners | Matched poses, with the slope of the edge through them |
|---|---|---|
| A | $(-\frac1{10},\frac1{10}),(\frac1{10},-\frac1{10})$ | $(0,0)$, slope $-1$ |
| B | $(-\frac1{10},-\frac65),(\frac13,-\frac13),(\frac{11}{10},\frac1{20})$ | $(1,0)$, slope $\frac12$, and $(0,-1)$, slope $2$ |
| C | $(\frac9{10},\frac{107}{100}),(\frac{11}{10},\frac{93}{100})$ | $(1,1)$, slope $-\frac7{10}$ |
| D | $(-\frac{11}{10},-\frac3{44}),(-\frac{35}{233},\frac{135}{233}),(\frac1{10},\frac{32}{25})$ | $(0,1)$, slope $\frac{14}5$, and $(-1,0)$, slope $\frac{15}{22}$ |
| E | $(-\frac{11}{10},-\frac{21}{22}),(-\frac9{10},-\frac{23}{22})$ | $(-1,-1)$, slope $-\frac5{11}$ |

B lies below both of its edges and D lies above both of its edges. The five sets are disjoint. C and E can be thickened to triangles on the side away from the origin. A is used from both sides and has to stay a segment in this design.

The two loops are **ABCD** and **ABED**. Both start with A, B and end with D. The matched poses walk around two unit squares that touch at the origin:

* ABCD visits $(0,0),(1,0),(1,1),(0,1)$.
* ABED visits $(0,0),(0,-1),(-1,-1),(-1,0)$.

So B and D are used at two different places, which the neighboring letter C or E decides.

**Theorem 1.** Let $w$ be a closed word made of $a$ loops ABCD and $b$ loops ABED in any order, $N=a+b\ge1$. Then $P(w)<4N$. For every $N$ there is such a word with $P(w)\ge4N-\frac25$.

*Proof of the first part.* Every step between consecutive matched poses has length 1, also in the joints between loops, because A is always at the origin. The matched poses are legal, so $P(w)\le4N$.

Suppose $P(w)=4N$. Then the matched poses $x_i$ are optimal for a convex problem. Hence there are vectors $p_i$ in the square with $p_i\cdot(x_{i+1}-x_i)=1$ and $(p_{i-1}-p_i)\cdot(x-x_i)\ge0$ for all $x\in X_i$. This is the optimality condition behind Lemma 3. The matched pose is an inner point of an edge, so $p_{i-1}-p_i$ is orthogonal to this edge. On a step to the right $p_i=(1,y)$, upward $(z,1)$, to the left $(-1,y)$, downward $(z,-1)$, always with the free entry in $[-1,1]$.

Let $\eta=\frac25$. At a visit to A give the vector of the step before it the reading $s=y+1+\eta$ if it is $(1,y)$, and $s=1+\eta-z$ if it is $(z,-1)$. Do the same for the step after it. These are the only two forms at A, since A is entered from above or from the left and left to the right or downward. In all cases $s\ge\eta>0$. The visit to A does not change the reading. If the route goes straight on, $p_{i-1}-p_i$ has one zero entry and is orthogonal to $(1,-1)$, so it is zero. If it turns, orthogonality to $(1,-1)$ gives $1-z=1+y$.

*Loop ABCD.* It leaves A with $(1,y)$, $y=s-1-\eta$. Write the next vectors as $(z_2,1),(-1,y_3),(z,-1)$. Orthogonality at B, C, D gives
$$
1-z_2=\tfrac12(1-y),\qquad 1+z_2=\tfrac7{10}(1-y_3),\qquad 1+z=\tfrac{14}5(1+y_3).
$$
Hence $1+z_2=2-\frac12(2+\eta-s)=\frac45+\frac s2$, then $1+y_3=2-\frac{10}7(\frac45+\frac s2)$, and $1+z=\frac{28}5-4(\frac45+\frac s2)=\frac{12}5-2s$. The new reading is $1+\eta-z=2s$.

*Loop ABED.* It leaves A with $(z,-1)$, $z=1+\eta-s$. Write the next vectors as $(-1,v),(t,1),(1,y)$. Orthogonality at B, E, D gives
$$
1+z=2(1+v),\qquad 1+t=\tfrac5{11}(1-v),\qquad 1-t=\tfrac{15}{22}(1-y).
$$
Hence $1-v=2-\frac12(\frac{12}5-s)=\frac45+\frac s2$, then $1-t=2-\frac5{11}(\frac45+\frac s2)=\frac{18}{11}-\frac{5s}{22}$, and $1-y=\frac{12}5-\frac s3$. The new reading is $y+1+\eta=\frac s3$.

After the whole lap the reading returns to itself, so $s=2^a3^{-b}s$ with $s>0$. This forces $2^a=3^b$ and $a=b=0$, a contradiction.

*Proof of the second part.* Start with $s=\eta$. If $s<3\eta$ append ABCD and replace $s$ by $2s$. Otherwise append ABED and replace $s$ by $s/3$. The reading stays in $[\eta,6\eta)=[\frac25,\frac{12}5)$. All free entries above stay in $[-1,1]$. For ABCD with $\frac25\le s\le\frac65$: $1+z_2\in[1,\frac75]$, so $1-y_3\in[\frac{10}7,2]$, and the new reading lies in $[\eta,2+\eta]$, which is the condition for $z$. For ABED with $\frac65\le s\le\frac{12}5$: $1+v=\frac12(\frac{12}5-s)\in[0,\frac35]$, $1+t=\frac5{11}(\frac45+\frac s2)\in[\frac7{11},\frac{10}{11}]$, and the new reading is at least $\eta$. All signs are right, that is, $p_{i-1}-p_i$ points to the side of the opening: at B it is $(+,-)$ and B lies below and to the right of its edges, at D it is $(-,+)$, at C $(+,+)$, at E $(-,-)$.

After $N$ loops close the word. The vectors give a lower bound for $P(w)$ by Lemma 3. At each visit except the closing visit to A the term is $(p_{i-1}-p_i)\cdot x_i$ with the matched pose. At the closing visit it is at least $-2\cdot2\cdot\frac1{10}=-\frac25$, and the matched pose there would give 0. The sum of the matched terms is $\sum p_i\cdot(x_{i+1}-x_i)=4N$. So $P(w)\ge4N-\frac25$. ∎

### Other choices of the slopes

The mechanism works for a whole family. Let $s_A,s_B,s_C,s_D,s_E$ be the absolute slopes at $(0,0),(1,0),(1,1),(0,1),(-1,-1)$ and $s_B',s_D'$ those at $(0,-1),(-1,0)$. A visit that turns from a horizontal to a vertical step multiplies the distance of the vector from the corner of the square by the slope, and a turn from vertical to horizontal divides by it. The two loops multiply the reading by
$$
M_1=\frac{s_Bs_D}{s_As_C},\qquad M_2=\frac{s_As_E}{s_B's_D'} .
$$
With $s_A=1$, $M_1=2$, $M_2=\frac13$ and any $0<\eta\le\frac25$, $0<s_B\le1\le s_B'$, both loops have the reading zero at the same place outside the square if
$$
s_D=\frac2{s_B}-1-\frac\eta2,\quad s_C=\frac{s_Bs_D}2,\quad s_D'=\frac3{2+\eta+s_B'},\quad s_E=\frac{s_B's_D'}3 .
$$
Loop ABCD is allowed for $\eta\le s\le1+\frac\eta2$ and loop ABED for $3\eta\le s\le2+\eta$ when $s_B=\frac12,s_B'=2$. The table uses $\eta=\frac25$, where the two ranges meet in one point. Smaller $\eta$ leaves an overlap. Since B must be convex and lies below its edges, $s_B\le s_B'$ is needed, and $s_D'\le s_D$ for D.

A six-opening version with two rectangles over the common side AB also works for P: loops ABCD and ABFG. Here $b,d,g$ are the absolute slopes at B, D, G and $a,c,f$ are the reciprocals of those at A, C, F. With $T=2+\eta/a$ and $Z=2-b(2+\eta)$ take
$$
d=\tfrac T2+\tfrac Z{ab},\quad c=\tfrac2{abd},\quad g=\tfrac T2+\tfrac Z{6ab},\quad f=\tfrac1{3abg}.
$$
For $a=b=1$ this is $d=1-\frac\eta2$, $c=\frac2{1-\eta/2}$, $g=1+\frac\eta3$, $f=\frac1{3+\eta}$, and the loops are allowed for $\eta\le s\le1+\frac\eta2$ and $3\eta\le s\le2+\eta$. This version is draft. Its maps were derived in the same way but not tested by program.

## Fewer places do not suffice

**Proposition 2.** Let a finite set $S$ of points in the plane be given, each with an edge direction of finite nonzero slope. Consider closed walks in $S$ in which consecutive points share exactly one coordinate. Let the multiplier of a walk be the product over its visits of $|s_x|$ for a turn from a horizontal to a vertical step at $x$, of $1/|s_x|$ for a turn from vertical to horizontal, and of 1 for all other visits. If $S$ has at most five points, there is one number $M$ such that every multiplier is an integer power of $M$.

*Proof.* Let $h(x)$ be the number of horizontal steps of the walk that arrive at $x$ minus the number that leave $x$. Visits that turn from horizontal to vertical count $+1$, the opposite turns $-1$, and all others 0. So the logarithm of the multiplier is $\sum_xh(x)\log|s_x|$. A horizontal step stays in its row, so $h$ has sum zero in every row. The walk is closed, so the same difference for vertical steps is $-h(x)$, and $h$ has sum zero in every column. Form the bipartite graph whose vertices are the rows and the columns that meet $S$ and whose edges are the points of $S$. With a suitable sign on rows and columns the functions $h$ are its integer cycles. A bipartite graph without double edges and with two independent cycles has at least six edges. So with at most five points the integer cycles are the multiples of one cycle, or only zero. ∎

With a matched pose fixed once for each opening, five openings therefore give only the powers of one number, and the contradiction $2^a=3^b$ is not available. Six points are enough, as the two rectangles show. The design of theorem 1 has five openings and seven points in three rows and three columns, with exactly two independent cycles. With at most three points there is no cycle at all and every multiplier is 1.

*Limits of this proposition.* It speaks about multipliers only. It does not exclude other mechanisms, such as steps that change both coordinates, edges that are axis-parallel, or aperiodicity without two independent multipliers.

**A merge that fails.** One cannot save another opening in theorem 1 by joining C and E. At $(1,1)$ the set must lie on the upper right of its edge, at $(-1,-1)$ on the lower left of its edge. A set that contains both points violates both conditions.

**Turning back.** If P goes back at a point with slope $\pm\mu$, with horizontal steps before and after it, the free entry of the vector is shifted by $2/\mu$, in the direction given by the sign of the slope. With vertical steps it is shifted by $2\mu$. Two visits with opposite shifts $\delta$ restore the reading and are possible only if there is room for $\delta$. This tests a lower or upper bound of the reading without changing it. Theorem 1 does not use it. It may help to build other examples.

## What the cheaper device has to do

To settle either question with the openings above one needs a device Q with the same five labels for which both loops have the same bill $4q$ and every other lap has a difference per crossing below $D=1-q$. Also $Q-P$ must stay below $D$ per crossing. For a two-letter lap this means
$$
\operatorname{dist}_P(X,Y)-D\le\operatorname{dist}_Q(X,Y)\le\operatorname{dist}_P(X,Y)+D ,\tag{1}
$$
with strict inequality on the left if the two-letter lap is not to be optimal.

Let Q have one slider and suppose its intervals are ordered E, D, A, B, C. Loop ABCD costs $2\operatorname{dist}_Q(D,C)$ and loop ABED costs $2\operatorname{dist}_Q(E,B)$, so both distances are $2q$. Their sum is $\operatorname{dist}_Q(E,C)+\operatorname{dist}_Q(D,B)$. With (1) this gives
$$
D\le2-\tfrac12\bigl(\operatorname{dist}_P(C,E)+\operatorname{dist}_P(B,D)\bigr),\qquad
D\le2-\operatorname{dist}_P(A,C),\qquad D\le2-\operatorname{dist}_P(A,E),
$$
the last two because $2q\ge\operatorname{dist}_Q(A,C)$ and $2q\ge\operatorname{dist}_Q(A,E)$. So P has to save travel on the pairs AC, AE, CE and BD. If all slopes were 1 and the openings tiny, the distances would be 2, 2, 4, 2 and no positive $D$ would be left. Three things help. Slopes different from 1 at C and E reduce the distance to A: the line through $(1,1)$ with slope $-c$ has Manhattan distance $(1+c)/\max(1,c)$ from the origin. B and D can nearly touch at the origin, where only A separates them. Long openings C and E can approach each other on the far side of D.

These conditions are necessary only. A first choice of Q with point intervals $E,D,A,B,C$ at $-1.15,-0.05,0,0.05,1.15$ and $D=0.4$, against a P with $\eta=0.3$ and short edges, fails for CE, with difference 1.618 per crossing, and for BD, with 1.307.

A numerical search over slopes, side lengths, edge lengths and intervals was started and not finished. Its penalty for leaving the order E, D, A, B, C had the wrong sign test. Both stored results left that order, so they say **nothing** about the question. The penalty is corrected in the saved program, which has not been run again. The program evaluates all routes at once: by Lemma 3 the largest mean of $P-Q$ is the largest mean cycle over pairs (two consecutive letters, a vector $p$ on the boundary of the square), and the vectors are put on a grid.

## What was checked

[test_rotation_carrier.py](../../lab/test_rotation_carrier.py) runs in a few seconds with exact fractions. It checks that the matched poses are inner points of the stated edges, that the openings are disjoint, that $P(w)<4N$ for all words of up to three loops, and the vectors of the second part for 300 loops, including the bound $4N-\frac25$. A floating point calculation with the slopes for $\eta=0.3$ covered all words of up to four loops. The bill per crossing rises from 0.9965 and 0.9981 for the single loops to 0.99969 for ABCDABCDABED.

The exploratory programs are in [partial/two_sliders](../../partial/two_sliders/): `core.py` (bills, laps and the grid evaluation), `carrier.py` (the family of slopes above), `fence_check.py` (one hand-made Q) and `fence_search.py` (the unfinished search). They need numpy and scipy.

## Open steps

1. Run the corrected search for a one-slider Q against the five openings of P. Require the order of the intervals, disjoint openings of P, and a fixed margin on every word that leaves the two loops. If it succeeds, round to rational numbers and turn the value function on the grid into a piecewise linear certificate, as in (4) of the [six-opening note](two_sliders.md#balancing-the-two-loops).
2. If it fails, look at the laps AC, CE, ACEC and BD first. They had the largest excess in the trials so far. An impossibility proof could start from the three bounds on $D$ above.
3. The same P with a Q that has two sliders would already show that five openings suffice.
4. For four openings look for at least six matched poses with two independent cycles in the graph of Proposition 2, distributed over four convex sets so that equal labels lie on the right sides of their edges.
5. The irrational version needs one more unit on one of the two loops, as in the six-opening note. Nothing was tried.
6. No Lean proof. The arithmetic of theorem 1 is the same as in `no_match` of [TwoSliders.lean](../../proofs/TwoSliders.lean), but the optimality condition would need either linear programming duality or an explicit improvement of the poses for every lap.

## Sources

The map that doubles below three and divides by three above is in [Siefken, Proposition 7](https://arxiv.org/pdf/1410.1572#page=8). No separate literature search was made for the one-slider question.
