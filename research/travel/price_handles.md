# An unattained optimum with three tetrahedra in three sliders

**Theorem.** Three sliders per device suffice for three disjoint **solid integral tetrahedra** to give an irrational maximum limiting price difference. A second choice gives a rational maximum. In both versions no periodic route attains it. The same conclusions hold with just the segment edges specified below.

Use [convex crossings](../gates/convex_words.md#model-and-test) with unit prices. The player moves a rail from zero to three, adjusting the sliders freely outside the open strip from one to two. Each traversal inside the strip must use its named opening. Sliders start and finish at zero. Observe a reduced word of crossings (adjacent labels distinct) and the minimum total variation bill on each device separately. Complete trials have odd length $n$ and include $n+2$ rail travel. Let $(p,q)$ range over the [joint limiting bill pairs](route_rates.md) per crossing.

Put $\theta=\log 2/\log 6$, $L=3+2\theta$. For $R=0$ or $2$ the pair

$$
(p_*,q_*)=(4129+(336+R)/L,\ 129+336/L)
$$

uniquely maximizes $p-q+tq$ for every $|t|\le1/1000$. The largest absolute bill difference divided by $n$ tends to $4000+R/L$ through all odd lengths. Since $\theta$ is irrational by unique factorization, the version with $R=2$ has irrational optimum.

This reduces the [three-label construction](price_gap.md) from ten and nine sliders to three on each side, including interior. The general minimum is now **two or three**. A single slider gives disjoint intervals. On each edge of a cyclic word the sign of the difference is then fixed. Each visit independently minimizes its contribution at an endpoint determined by its two neighbors. Thus a finite graph on ordered pairs, with transitions $(a,b)\to(b,c)$ charged by the middle visit, prices both devices. The extreme mean differences occur on cycles by cutting closed walks into simple cycles. Below we also rule out two sliders for one particular method of realizing the two transfers.

## Segment coordinates

Use the box $[0,5000]^3$. Set $M=800$ and $J=1432+R/2$. In P choose $s,t,u\in[0,M]$ afresh at each respective visit. In Q choose $1\le a\le 6$, $1/2\le x\le6$, $1\le y\le12$. **Add eight to every coordinate** after constructing all vertices. This common translation leaves cyclic costs unchanged.

| Opening | P | Q |
|---|---|---|
| A | $(0,s,0)$ | $(8a,48a,360-34a)$ |
| B | $(J+t,0,2128)$ | $(16x,48x,12x)$ |
| C | $(J+u,2800-u,800-u)$ | $(8y,4y,128-4y)$ |

The two endpoints of each row are integral. Use the following reference prices per edge, excluding rail.

| Edge | Reference | P above reference |
|---|---:|---|
| AB | 360 | $3200+R/2+t+s$ |
| AC | 232 | $3200+R/2+(M-u)+(M-s)$ |
| BC | 128 | $4000+\lvert t-u\rvert$ |

These follow by subtraction. The same coordinate that distinguishes B from C in P now charges a turn at A. No private label sliders are required.

## Paying for a mismatch

On Q the following are lower bounds on travel **above reference**. Orient the internal BC steps as indicated. Write $e$ for the listed error. All bounds are equalities at zero error.

| Edge | Error $e$ | Lower bound |
|---|---|---|
| AB | $\lvert a-x\rvert$ | $-28x-10a+2e$ |
| AC | $\lvert a-y\rvert$ | $4y+10a+2e$ |
| B to C | $\lvert 2x-y\rvert$ | $28x-4y+2e$ |
| C to B | $\lvert 12x-y\rvert$ | $4y-28x+2e$ |

Here is a certificate that also controls thickening the openings. To bound Manhattan travel below, dot the difference with a vector having entries in $[-1,1]$. For each row use both signs $z=\pm2$ and take the larger bound. Each vector yields the listed affine part plus $z$ times a signed error.

| Difference | Vector |
|---|---|
| B minus A | $(1,(-32+z)/48,-1)$ |
| C minus A | $((4+z)/8,-1,-1)$ |
| C minus B on B to C | $((4+z)/8,-1,1)$ |
| C minus B on C to B | $(1,z/4,1)$ |

For example, the first row gives $360-28x-10a+z(x-a)$. In the last two rows the matching coordinates are respectively the first and second. The third coordinate supplies the extra slope that makes **both** matches strict.

## Giving all six openings interior

From the lower parameter endpoint $v$ in each row add two vertices

$$
v+8d+e_j,\qquad j\ne i,
$$

where $e_j$ denotes coordinate vector $j$, $i$ is reserved and $d$ is the direction below. Then apply the common translation. Take the hull of these two vertices and the old endpoints.

| Opening | P $(i,d)$ | Q $(i,d)$ |
|---|---|---|
| A | $(2,-e_1)$ | $(1,e_3)$ |
| B | $(1,e_3)$ | $(1,-e_3)$ |
| C | $(1,e_2)$ | $(2,e_1)$ |

The two added directions span the unreserved plane and the segment varies along the reserved coordinate. Thus all six are solid tetrahedra. P separates A from both other openings on coordinate one and separates B from C on coordinate two. In Q the third-coordinate ranges before translation lie in $[156,335]$, $[-2,72]$, $[80,125]$ respectively.

Project any pose to the old segment by returning all added mass to $v$. Mass $w$ contributes a displacement $8wd$ plus a perturbation of norm at most $w$. For P, use a supporting sign vector giving the exact projected edge length. At each end it points outward along $d$ with coefficient one, since A is strictly lowest on coordinate one, B highest on three and C highest on two. Thus projection cannot increase cyclic travel. For Q, the **same displayed certificates** give at least $1/4$ outward coefficient at each end, including C on coordinate one. Each displaced endpoint therefore adds at least $(8/4-1)w$ to the certified lower bound. The mismatch bounds still hold using projected readings. This need not preserve every Q optimum. It preserves the lower estimates, and all the old routes remain feasible.

## Global estimate

Use the [cyclic gap accounting](price_gap.md#exact-accounting-on-a-circle). For a cyclically reduced lap of length $n$ let $k$ count visits to A. Between consecutive A visits the letters alternate B and C. Let $b_B,b_C$ count gaps starting and ending with B,B or C,C respectively, including single-letter gaps. Write $b=b_B+b_C$. Let $h$ count A visits with equal neighbors. These counts vanish when A is absent. The reference sum including rail is

$$
S=129n+336k+128(b_B-b_C)
$$

because AB and AC occur $k+b_B-b_C$ and $k-b_B+b_C$ times.

Write $p,q$ for the minimum cyclic means on this lap. The P variables at A cost $M(k-h)$ in total at minimum. Between visits to A the remaining variable charges are the variation of a chain anchored at zero for a B end and $M$ for a C end. The minimum is $M(k-b)$ in total, also valid for the free chain without A. Hence

$$
np=S+4000n+Rk-800(b+h).
$$

For Q read every gap with different ends from B to C, reversing its entire A-to-A traversal if necessary. Read other gaps in either direction. Without A orient the circle consistently. Let $E$ sum the errors in a minimizing Q tuple after projection. On a different-end gap all affine terms telescope except $10(a_{\rm end}-a_{\rm start})$. Group adjacent such gaps read in the same direction into chains. Each open chain loses at most 50, a closed chain loses zero, and there are at most $b+h$ open chains since each change of direction requires equal neighbors at A. A B,B gap leaves $-56x_{\rm last}-10(a_{\rm start}+a_{\rm end})\ge-456$. A C,C gap leaves $8y_{\rm first}+10(a_{\rm start}+a_{\rm end})\ge0$. On a circle without A all affine terms cancel. We have proved

$$
nq=S-506b-50h+W,\qquad W\ge2E .
$$

Also $p>q$ uniformly. P pays at least 3200 above reference per edge. Every original Q pose lies in a cube of side 360, so Q can pay at most 1080 per edge in total.

The [detour count](price_gap.md#counting-detours-despite-imperfect-transfers) uses only the reading intervals and the four errors, unchanged here. A gap $A\,B(CB)^r C\,A$ transfers $a$ to $2a/6^r$ up to log error at most twice its error sum. Telescoping over chains gives

$$
|n-Lk|\le6b+2h+4E/\log6,\qquad
|k-n/L|\le2b+h+2W/5
$$

since $L\log6>5$. Subtract $n(p_*-q_*+tq_*)$ from $n(p-q+tq)$. The result is

$$
(R+336t)(k-n/L)-800(b+h)+(1-t)(506b+50h-W)+128t(b_B-b_C).
$$

As $|R+336t|\le2.336$, this is at most $-288b-747h-0.06W$. Equality in the limiting objective forces $b,h,W=o(n)$ and $k/n\to1/L$, hence the asserted pair. Equality on a fixed lap is impossible because $k/n$ is rational.

## Achieving the corner

Start at A with $a=1$. When $a<3$, append B,C,A with readings $a,2a,2a$. Otherwise append B,C,B,C,A with readings $a,2a,a/6,a/3,a/3$. These segment poses give zero errors and the residual terms telescope to $10(a_{\rm final}-1)$ over complete gaps. The count of long gaps after $k$ gaps is $\lfloor k\theta\rfloor$, by taking logarithms base six. Thus $k/n\to1/L$. Close any prefix ending at A by a single B. This changes the error accounting by bounded amounts and witnesses $W=O(1)$ since Q minimizes. Both means approach the corner.

The [closing argument](route_rates.md#closing-a-route) changes bills by bounded amounts when inserting a closing letter or cutting the lap at reset. The partial last gap has bounded length too. Thus the result holds through every odd length, and no other limiting pair can do better. Averaging over copies of a fixed period in convex openings gives its exact cyclic minimum in the limit. An eventually periodic route therefore falls strictly short as well.

## A two-slider obstruction for this method

Suppose the B and C poses are affine functions of scalar readings $x,y$. Let $d(x,y)$ be their weighted Manhattan distance in two coordinates. Suppose there are two different positive slopes $\lambda<\mu$ and constants $c_1,c_2,u,v,\epsilon$ with $\epsilon>0$ such that

$$
d\ge c_1+ux+vy+\epsilon|y-\lambda x|,\qquad
d\ge c_2-ux-vy+\epsilon|y-\mu x|.
$$

Require equality in the first bound along an open interval of the first matching line and in the second along an open interval of the second line, both within the interior of the positive reading rectangle. **This is impossible.**

Each matching interval forces a kink in $y$ at every point, since an affine function cannot touch the vertex of a strictly positive absolute-value penalty from above. The distance is a sum of two absolute values of affine functions. After ignoring identically zero terms, a zero line must therefore coincide with each matching line. This exhausts the coordinates, giving $d=\beta|y-\lambda x|+\gamma|y-\mu x|$ with positive coefficients. Equality forces $c_1=c_2=0$ and

$$
u+\lambda v=(\mu-\lambda)\gamma,\qquad
-u-\mu v=(\mu-\lambda)\beta.
$$

Hence $v=-\beta-\gamma$, exactly the slope on the left of the first kink, contradicting its strict penalty. Three coordinates are thus necessary for **this pair of affine certificates**. This leaves other planar constructions open, including ones with more than one active edge of each polygon.

## Even nonlinear potentials cannot implement all four matches in the plane

For the specific four errors in the table, allow a stronger method. Keep the stated parameter intervals and suppose each of A, B and C is an affine segment parametrization in the plane. Assign each label an **arbitrary** real potential on its parameter interval. For each ordered transfer AB, BC, CB, CA allow its own constant. Require travel to be bounded below by that constant plus the source potential minus the target potential, with equality **exactly** at zero error on that edge. All four strict bounds together are impossible. This statement needs no continuity or uniform positive margin for potentials.

Indeed take two distinct matching pairs on one line. Summing travel on those pairs gives strictly less than summing travel after swapping their targets, because the potentials cancel and both crossed errors are nonzero. An affine distance on a small rectangle containing the four pairs would give equality. Thus every interior point of the matching line lies on a zero line of a nonconstant coordinate difference. Finitely many such lines can cover a matching interval only if one coincides with it.

For BC and CB this uses up both coordinates as above. After translating, reflecting and absorbing prices, up to exchanging axes we therefore have
$$
B(x)=(2\beta x,12\gamma x),\qquad C(y)=(\beta y,\gamma y)
$$
for positive $\beta,\gamma$. The AB match forces one A coordinate to equal the corresponding B coordinate at $x=a$. The CA match forces one to equal the corresponding C coordinate at $y=a$. They cannot use the same coordinate. Thus A is homogeneous in $a$ as well.

Consequently a perfectly matched short gap from $a$ to $2a$ costs $s a$, and a perfectly matched long gap from $a$ to $a/3$ costs $\ell a$, for fixed **positive** $s,\ell$. All readings scale with the initial reading. Start with $a=3$. The orders short then long and long then short are both valid and both end at 2. They use exactly the same multiset of transfers, so telescoping forces identical travel. Their actual costs are $3s+6\ell$ and $3\ell+s$, impossible. This obstruction is specific to the four matching relations and the requirement of strict edgewise certificates.

## Why the same orbit cannot simply be flattened

There is a stronger obstruction even **without assuming any certificate**. Keep P as above, or any device whose minimum cyclic bill on the directed graph
$$
A\longrightarrow B,\quad B\longrightarrow C,\quad C\longrightarrow B,\quad C\longrightarrow A
$$
is the sum of fixed edge charges $w_{ij}$. Our P has this property because $b=h=0$ on these laps. Use reference plus 4001 per edge and add $R$ on AB. In Q suppose the three designated sets of poses are affine segments with the same parameter ranges as above, possibly embedded in larger openings.

**Claim.** If following the specified rotation stream on those poses actually witnesses the maximum limiting difference $D$ of P minus Q, then either some periodic route attains $D$ or the poses require at least three coordinates. By witnessing we mean that summing the edge charges minus the actual Q travel and Q rail over this stream, divided by the number of steps, tends to $D$. The hypothesis concerns these particular poses, not just the letters. It holds in the displayed three-dimensional construction.

To prove it, suppose no periodic route attains $D$. Give a directed step between any two designated poses of allowed labels cost
$$
c(p,q)=1+\operatorname{dist}(p,q)-w_{ij}+D.
$$
Every nonempty closed walk has strictly positive cost, since optimizing Q on that lap can only decrease its bill. Define $H(p)$ as the infimum of costs of finite walks from $p$, allowing immediate termination at zero. This is finite. Any walk can be closed by at most three steps with bounded costs. It is also Lipschitz within each label, since changing the starting point only changes the first step. Thus
$$
c(p,q)-H(p)+H(q)\ge0
$$
is a continuous slack. Its mean along the specified stream tends to zero by telescoping.

Every relatively open subinterval of each matching interval occurs with positive lower frequency. Indeed the log-base-six readings at A rotate by $\theta$. Every open arc is visited with bounded gaps since its inverse translates cover the circle by density and finitely many suffice by compactness. Each branch has bounded length. On AB the inputs run densely over $[1,6]$. The outputs on CA do too. The B readings on BC cover $[1,6]$ from first visits and $[1/2,1]$ from second visits, the latter also supplying CB. Here endpoints are taken in the closure. Thus the slack vanishes on every match, including endpoints.

If distance were affine in a neighborhood of any interior matching pair, choose two occurrences of that edge inside a small rectangle there. Swapping targets preserves total distance, so both crossed slacks vanish too. The original walk from the earlier target to the later source, closed by the crossed edge from the later source back to the earlier target, would then have total cost zero. This contradicts strict positivity. Hence each matching interval again forces a coordinate equality line. The homogeneous-coordinate argument and the two orders from 3 to 2 now give exactly the same contradiction, using the tight matches alone.

This excludes keeping the same affine orbit while flattening the three-dimensional example, even if additional planar poses are allowed. A different optimizing orbit or a different P without the directed edge prices could evade this argument.

## Checks and prior work

[Polishchuk and Mitchell, §2](https://www.cccg.ca/proceedings/2005/78.pdf) formulate touring convex bodies in a specified order. [Siefken, Proposition 7](https://arxiv.org/pdf/1410.1572#page=8) records the rotation underlying the two multipliers. Potential inequalities and their equality sets also appear in [Garibaldi, Lopes and Thieullen on sub-actions](https://arxiv.org/pdf/math/0612593#page=1) for shifts of finite type. The argument here constructs its potential directly on continuous pose sets. The [three-slider corner family](rate_corners.md) has infinitely many periodically attained optima. The contribution here is a strict transfer certificate in the same three-dimensional setting, its extension to solid openings and its two-coordinate limitation. There is no priority claim.

Run `python -B lab/test_price_handles.py` for [exact checks](../../lab/test_price_handles.py). These verify the supporting vectors, tetrahedral volumes and added directions, solve both segment and solid versions for all 13 lap classes through five visits up to rotation and reversal, and replay 500 matched gaps. Both orders from 3 to 2 cost 1686 on Q without rail. The test also confirms that both forced planar arrangements fail that equality with unit axis coefficients. Closing **ABCABCBC** into a lap forces a mismatch. Independent optimization including cyclic rail gives 1706 on Q and $33704+2R$ on P, for both segments and solids.

This is a mathematical construction with finite rational tests. There is no Lean verification, enforcement mechanism, tolerance analysis or hands-on trial.
