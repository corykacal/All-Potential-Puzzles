# Three tetrahedra with infinitely many optimal return lengths

**Question.** Compare two puzzles by asking the player to use the same sequence of openings. What combinations of minimum travel per crossing can be maintained indefinitely? Even if the openings have only four corners each, the answer can have infinitely many corners.

**Theorem.** Two devices with three full-dimensional tetrahedral openings each, three sliders, integral vertices and unit prices have a joint [rate set](route_rates.md) that is **not semialgebraic**. For each positive even integer $j$, a rational linear objective on their two rates is uniquely maximized at the point obtained by putting exactly $j$ alternating crossings between visits to the third opening. Every one of these exposed points is attained periodically. This differs from the [irrational optimum](rate_prior.md), where no period suffices.

## The two devices

Use the same crossing model as in [joint travel rates](route_rates.md#what-is-being-measured). A player chooses a reduced string of A, B and R. Each device separately minimizes total Manhattan slider motion between positions in those openings, starting and finishing at zero. The rail costs one per visit plus two for a complete odd trial. All positions fit in $[0,5]^3$.

**P counts returns.** Number the labels $1,2,3$ in that order and let $c=(1,1,2)$. For label $i$ take the point $a_i=c_i e_i$ and the three additional vertices
$$
a_i+2e_i+e_j,\quad 1\le j\le3 .
$$
These are full tetrahedra. Between different labels projecting both points to their respective $a_i$ cannot increase travel. Indeed if the mass off the base point is $s$, the shift along the private axis adds $2s$ on each incident edge before the other perturbations, whose norm is only $s$. Thus the distance between different openings is positive and a cyclic optimum uses just the three base points.

**Q remembers the gap.** Use the following four vertices per label.

| Label | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| A | (5,5,1) | (3,5,1) | (3,4,1) | (5,5,0) |
| B | (5,5,3) | (5,3,3) | (4,3,3) | (5,5,4) |
| R | (1,1,2) | (0,1,2) | (1,0,2) | (0,0,3) |

Each has nonzero volume. A and B are separated by height and R by the first two coordinates. On a cycle, moving A up to height one and B down to height three never increases travel. This leaves their planar positions feasible. Project R to $(1,1,2)$. The horizontal saving on either incident edge is $2-x-y$ at the old point $(x,y,z)$ in R. The possible vertical loss is at most $z-2\le 2-x-y$, a linear inequality valid at all four corners.

## The price of one interval

Between consecutive R visits suppose $n\ge1$ letters alternate. Charge the run and one R, so the interval occupies $n+1$ letters. In P, each non-R contributes two slider units and R contributes four. In Q the height changes cost $2n$. Subtract $(1,1)$ from the planar coordinates and divide by two. Then R is the origin. A is
$$
(2-x,2-p),\quad 0\le x\le1,\quad 0\le p\le x/2,
$$
and B swaps the coordinates. This is the [folding calculation](../gates/two_passages.md#an-orbit-realized-by-two-openings) with one channel, offset two instead of three and $U_r=2^{-r}$. The offset enters only in the reset constant.

Restoring the factor two, Q's planar travel is $16-D_n$ where
$$
D_{2r+1}=6\cdot 2^{-r},\qquad
D_{2r+2}=4\cdot 2^{-r}\quad(r\ge0).
$$
Thus the vector of average bills, including rail, is
$$
v_n=\left(3+\frac{2}{n+1},\ 3+\frac{14-D_n}{n+1}\right).
$$
With no R both devices can alternate forever at rate $v_\infty=(3,3)$, taking $(5,5)$ for both planar poses in Q. Every periodic mean is a mixture of these vectors weighted by interval lengths. Conversely every $v_n$ comes from a single repeating interval. By [density of periodic means and convexity](route_rates.md#a-certified-approximation), the entire rate set is the convex hull of these points including their limit. The hull is closed by compactness in the plane.

## Exposing one return length at a time

The successive drops $D_n-D_{n+1}$ are
$$
2,\ 1,\ 1,\ 1/2,\ 1/2,\ 1/4,\ 1/4,\ldots
$$
Take any even $j\ge2$ and choose a rational $s$ strictly between the drops just before and after $j$. Put $c=(14-D_j-s(j+1))/2$. The line
$$
D_n\ge D_j-s(n-j)
$$
has equality only at $j$ by summing the drops. It follows that the objective
$$
(Q-3)-c(P-3)
$$
has maximum $s>0$ uniquely at $v_j$. The limiting point scores zero. Among periodic maximizers, **every interval must have length $j$**. The least possible period is $j+1$. Isolated errors of zero asymptotic density can still occur on nonperiodic maximizing streams.

Taking $s$ equal to a drop instead exposes a whole boundary segment connecting successive distinct points. These segments occupy infinitely many different supporting lines since their intercepts $s$ are different. A set given by a finite Boolean combination of polynomial inequalities can have boundary only where at least one of its nonzero polynomials vanishes. Their product would vanish on every segment and hence identically on each of those lines. A nonzero polynomial cannot have infinitely many distinct linear factors. This proves the claim.

For example the first three exposed even lengths give $(11/3,19/3)$, $(17/5,27/5)$ and $(23/7,34/7)$. With $j=4$ and $s=3/4$ choose $c=33/8$. One maximizing instruction is RABAB repeated indefinitely. Thus a rational change in the scoring rule can select arbitrarily long repeating patterns without changing either set of solids.

## Prior work and checks

[Ziemian](https://matwbn.icm.edu.pl/ksiazki/fm/fm146/fm14628.pdf) gives polyhedral rotation sets for a shift with a two-letter observable. [Kucherenko and Wolf](https://arxiv.org/abs/1210.0135) obtain arbitrary compact convex sets when the observable may be a general continuous function. Here the price comes from optimizing slider positions inside six explicit solid tetrahedra. The conclusion concerns behavior in a limit. Each fixed finite trial still has a rational linear program.

Run `python -B lab/test_rate_corners.py`. The [tests](../../lab/test_rate_corners.py) check nonzero volumes, compare cyclic LPs to the exact formula for all reduced laps of length two through five up to rotation and reversal, and check longer runs and rational supporting lines. The general argument is mathematical. There is no hardware or Lean validation of this example.
