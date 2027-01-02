# Two sliders can have an optimum that no repeating route attains

Two devices get the same sequence of openings, and each one moves its own sliders as little as it can. How large can the difference of their bills per crossing become, and does some repeating sequence reach the maximum? With three sliders per device there are examples where [no repeating sequence does](price_handles.md). **Two sliders per device are already enough**, with six triangular openings on each device, integer corners and unit prices. In one version the best difference is 100 per crossing, in another it is the irrational number 100 + log 2 / (2 log 6). Both are approached and never reached by repeating routes. The device with the larger bill cannot do with one slider, so for that device two is the exact minimum.

Status: for the version with maximum 100, the strict bound $P-Q<100n$ on all closed routes and the fact that 100 is approached are Lean-accepted, for rational poses ([TwoSliders.lean](../../proofs/TwoSliders.lean)). The rest of theorem 1 (the bound on $Q-P$, the passage to limits of all routes, the limiting bills and the whole irrational version) is reviewed. Theorem 2 (one slider on the device with the larger bill) is reviewed. The [second reading](two_sliders_review.md) lists what was checked.

## Model

This is the [convex crossing model](../gates/convex_words.md#model-and-test). A device has finitely many disjoint compact convex openings in the plane of its two slider positions, here within the square $[0,320]^2$. A route is a word of openings in which neighbors differ. For each crossing the device picks a pose in the prescribed opening and pays the Manhattan distance between consecutive poses, plus rail travel, which is the same on both devices and cancels. **Each device is minimized separately**, over all poses for the whole word.

A *lap* is a closed word, also with different first and last letter. Write $P(w)$ and $Q(w)$ for the least cyclic slider travel of the two devices on the lap $w$ of length $n$. By [the closing argument](route_rates.md#closing-a-route) repeating $w$ gives the limiting difference $(P(w)-Q(w))/n$, and the largest limiting difference over all routes is the supremum of these numbers over all laps.

## The two devices

Choose $r=0$ or $r=1$. All six openings are triangles given by their corners. Add 60 to every coordinate of P and 30 to every coordinate of Q to make them nonnegative. This changes no distance between openings.

| Opening | P, the dearer device | Q, the cheaper device |
|---|---|---|
| A | (80, 0), (120, 0), (100, −1) | (2, −2), (12, −12), (1, −3) |
| B | (200, 80), (200, 120), (201, 100) | (2, 102), (12, 112), (1, 103) |
| C | (80, 200), (120, 200), (100, 201) | (97, 102), (91, 106), (98, 103) |
| D | (0, 80), (0, 120), (−1, 100) | (97, −4), (91, −12), (98, −5) |
| F | (30, 250), (70, 250), (50, 251) | (196, 106), (192, 112), (197, 107) |
| G | (−50−r, 130), (−50−r, 170), (−51−r, 150) | (196, −2), (192, −4), (197, −3) |

Put $\theta=\log 2/\log 6$ and $D=100+r\theta/2$. The number $\theta$ is irrational, because $2^a=6^b$ with positive integers is impossible.

**Theorem 1.** For every lap $w$ of length $n$ we have $|P(w)-Q(w)|<nD$, and $D$ is the largest limiting difference. So no periodic or eventually periodic route attains it. Along every sequence of laps whose differences per crossing tend to $D$, the two bills per crossing (with rail) tend to $201+50\theta+r\theta/2$ and $101+50\theta$.

**The idea.** The word is meant to go around one of two loops, ABCD or ABFG, in this direction. On Q every segment carries a *reading* $x$. The cheapest step from one opening to the next keeps one of the two coordinates unchanged, and this copies the reading. Around ABCD the reading at A doubles, around ABFG it is divided by three. Readings at A stay between 1 and 6, so a good route must mix the loops in the irrational proportion that balances doubling and dividing by three. A closed route cannot do it exactly, since $2^a\ne3^b$. P punishes every other way of walking: it saves 40 whenever the route turns back.

The [planar obstruction](price_handles.md#why-the-same-orbit-cannot-simply-be-flattened) for the three-opening example does not apply. There the four matching conditions force all segments to lie on rays from one common point, so that travel is proportional to the reading. Here the six segments grow from six different points, the corners of two squares with a common side.

## Step prices

Call AB, BC, CD, DA, BF, FG, GA *forward* steps, their reverses *backward* steps and all other pairs *side* steps. Let $m_{XY}$ be the distance between the middles of the long sides of X and Y in P.

| Step | AB | BC | CD | DA | BF | FG | GA |
|---|---|---|---|---|---|---|---|
| $m$ | 200 | 200 | 200 | 200 | 300 | $200+r$ | $300+r$ |

**P.** Describe a point of the long side of an opening by a shift $t\in[-20,20]$ from its middle, counted to the right in A, upward in B, to the left in C and F, downward in D and G. Then

$$
\text{a forward step from shift } s \text{ to shift } t \text{ costs exactly } m_{XY}+t-s . \tag{1}
$$

This is read off the table: for each forward step the signs of both coordinate differences are the same for all poses. The third corner of each triangle points away from all openings that are neighbors in a forward step, so a pose off the long side costs at least as much as its projection to that side.

**Q.** Write a point of the opening as the point with reading $x$ on the long side plus $w$ times the outward vector, $0\le w\le1$.

| Opening | Long side | Outward | Readings | $\kappa$ |
|---|---|---|---|---:|
| A | $(2x,-2x)$ | $(-1,-1)$ | 1 to 6 | $-2$ |
| B | $(2x,100+2x)$ | $(-1,1)$ | 1 to 6 | $2$ |
| C | $(100-3x,100+2x)$ | $(1,1)$ | 1 to 3 | $-3$ |
| D | $(100-3x,-4x)$ | $(1,-1)$ | 1 to 3 | $3$ |
| F | $(200-\frac43x,100+2x)$ | $(1,1)$ | 3 to 6 | $-\frac43$ |
| G | $(200-\frac43x,-\frac23x)$ | $(1,-1)$ | 3 to 6 | $\frac43$ |

For a forward step from X with reading $x$ to Y with reading $y$, the distance in Q is at least

$$
m^0_{XY}-100+\kappa_Y y-\kappa_X x+e, \tag{2}
$$

where $m^0$ is $m$ for $r=0$ and the *error* $e$ is

| Step | AB | BC | CD | DA | BF | FG | GA |
|---|---|---|---|---|---|---|---|
| $e$ | $2\lvert y-x\rvert$ | $2\lvert y-x\rvert$ | $2\lvert y-x\rvert$ | $2\lvert y-2x\rvert$ | $2\lvert y-x\rvert$ | $\frac23\lvert y-x\rvert$ | $2\lvert y-\frac x3\rvert$ |
| vector | $(0,1)$ | $(1,0)$ | $(\frac13,-1)$ | $(-1,0)$ | $(1,0)$ | $(-\frac12,-1)$ | $(-1,0)$ |

Equality holds when $e=0$ and both poses lie on the long sides. For the proof take the vector $p$ in the last row. It has one entry $\pm1$ and one smaller entry $p_i$. Replace $p_i$ by $p_i+(1-|p_i|)$ or by $p_i-(1-|p_i|)$. The entries stay in $[-1,1]$, so the product of either vector with the difference of the poses is at most the Manhattan distance. On the long sides these two products are (2) with $e$ replaced by $\pm e$ without absolute value. An outward displacement does not lower either product. Both sides are affine in each pose, so it suffices to check corners, which is a finite list.

Reversing a step changes no distance. On a side step P pays $m_{XY}$ between the middles, and Q pays at least $m^0_{XY}-48$. Indeed the six points from which the segments of Q grow (reading 0) have distance exactly $m^0_{XY}$ for side steps, each pose of A or B is within 24 of its corner, and poses of C, D, F, G are within 15, 21, 20, 12.

Write $\ell$ for the logarithm of the reading. In all seven cases

$$
e\ge2\,|\text{error in }\ell| , \tag{3}
$$

where the error is the difference between $\ell$ after the step and the value prescribed by $e=0$. All numbers compared are at least 1, and at least 3 for FG.

## Balancing the two loops

Put $\beta=2r/\log 6$, so $\beta<1.12$. Let $\varphi_X(\ell)=\beta\ell+a_X$ with

$$
a_A=0,\quad a_B=\tfrac{r\theta}2,\quad a_C=a_F=r\theta,\quad a_D=\tfrac{3r\theta}2,\quad a_G=\tfrac{3r\theta}2-r .
$$

For a forward step with $e=0$ one finds

$$
(m_{XY}-m^0_{XY})-\tfrac{r\theta}2=\varphi_X(\ell)-\varphi_Y(\ell') .
$$

Six steps are immediate or use $\theta\log6=\log2$ (step DA, where $\ell'=\ell+\log 2$). In GA the right side is $\frac{3r\theta}2-r+\beta\log3$, and $\beta\log 3=2r(1-\theta)$. For $e>0$ the two sides differ by at most $\beta e/2$, by (3). Combine this with (1) and (2): with shifts $s,t$ in P, a forward step satisfies

$$
\operatorname{dist}_P-\operatorname{dist}_Q-D\le (t-\psi_Y)-(s-\psi_X)-\bigl(1-\tfrac\beta2\bigr)e,\qquad
\psi_X=\kappa_X x+\varphi_X(\ell)-r . \tag{4}
$$

The constant $-r$ cancels and only serves to keep $|\psi|\le13.6$: the part $\kappa_Xx$ is at most 12 in absolute value, and for $r=1$ the numbers $\varphi$ lie between $-0.42$ and $2.59$. For a backward step all signs of $s,t,\psi$ on the right change. For a side step between middles the left side is at most $48+r-100\le-51$.

## Proof of theorem 1

**Upper bound.** Take any lap and optimal poses of Q. Choose poses for P as follows. At a visit between a forward and a backward step use shift $-20$, between a backward and a forward step use $+20$, at all other visits use the middle. This is allowed since P minimizes, so its bill is at most the cost of these poses. Add (4) over all steps and collect terms by visits, giving half of the $-51$ of each side step to each of its ends.

* Between two forward steps, or two backward steps, the terms cancel.
* At a turn the contribution is at most $2\cdot13.6-40<0$.
* At a visit with at least one side step each side step end gives at most $-25.5$ and the other end at most $13.6$, so the sum is negative.

Hence $P(w)-Q(w)\le nD$. Equality would require that there are no turns and no side steps and that all errors vanish. Reverse the lap if it is backward. A forward closed lap consists of $a$ loops ABCD and $b$ loops ABFG with $a+b\ge1$, and with zero errors the reading at A returns multiplied by $2^a3^{-b}$. So $2^a=3^b$, which is impossible. This proves $P(w)-Q(w)<nD$.

In the other direction Q is never dearer by as much. Using middles of long sides as comparison, P pays at least $m_{XY}-40$ on each step and Q can choose poses with at most $m^0_{XY}+48$. The difference is at most 88 per step.

**The bound is approached.** Start at A with $x=1$. If $x<3$ go around ABCD and arrive at A with $2x$. Otherwise go around ABFG and arrive with $x/3$. The readings stay in $[1,6)$ and in the ranges of all openings, every error is zero, and by (2) a stretch of $a$ and $b$ loops costs Q exactly $400a+600b-2(x_{\rm end}-1)$. By (1) the shifts cancel on a forward lap, so P pays at least $800a+(1000+2r)b$ whatever it does, and exactly that on the long sides. Closing the stretch by jumping from the last pose at A to the first costs Q at most 20. Since $|a\log2-b\log3|\le\log6$, the fraction $b/(a+b)$ tends to $\theta$, and the difference per crossing tends to $100+2r\theta/4=D$.

**The limiting bills.** If the difference per crossing tends to $D$, the estimates above force the numbers of turns and side steps and the sum of errors to be $o(n)$. By (3) the loops of both kinds balance up to $o(n)$, so the fraction of loops ABFG tends to $\theta$. Adding the prices of steps gives $(400(1-\theta)+600\theta)/4=100+50\theta$ for Q and $D$ more for P. Rail adds one. ∎

## One slider is not enough for the dearer device

**Theorem 2.** Let P have one slider and $k$ disjoint intervals as openings, $k\ge2$. Let Q have any number of sliders, any compact convex openings with the same $k$ labels and any symmetric norm. Then the supremum of $(P(w)-Q(w))/|w|$ over all laps is attained by a lap of length at most $2(k-1)$. That lap walks along some openings in increasing order and returns the same way.

*Proof.* On a line the sign of every difference between two disjoint intervals is fixed. A visit with one neighbor on each side contributes nothing to the travel of P. A visit with both neighbors on the right contributes minus twice its position and is best at the right end of its interval, and symmetrically on the left. These choices are independent. Every lap has visits of these two kinds, call them turns. They cut the lap into monotone pieces $\gamma_1,\dots,\gamma_s$, and $P(w)=\sum_jv(\gamma_j)$, where $v(\gamma)$ is the gap between the first and the last interval of $\gamma$. Walking a piece forth and back is a lap $\gamma\bar\gamma$ with $P(\gamma\bar\gamma)=2v(\gamma)$. Take optimal poses of Q for $w$ and let $q_j$ be their cost along $\gamma_j$, so $\sum_jq_j=Q(w)$. The same poses used forth and back show $Q(\gamma_j\bar\gamma_j)\le2q_j$. Therefore

$$
\sum_j\bigl(P(\gamma_j\bar\gamma_j)-Q(\gamma_j\bar\gamma_j)\bigr)\ge2\bigl(P(w)-Q(w)\bigr),
$$

and the lengths of the laps on the left add up to $2|w|$. One of them has at least the mean difference of $w$. A monotone piece has at most $k-1$ steps and there are finitely many such pieces. ∎

With rational openings and prices this maximum is rational. So in every example of an irrational or unattained best difference the device with the larger bill at the optimum needs at least two sliders, and theorem 1 shows that two suffice.

## What was checked

[TwoSliders.lean](../../proofs/TwoSliders.lean) treats $r=0$ with the triangles of the table. `never` says that for every lap and every rational choice of poses in Q there are poses in P for which the difference is strictly below 100 per crossing. `nearly` says that there are arbitrarily long laps and poses of Q for which every rational choice in P leads to a difference of at least 100 per crossing minus 20 in total. `dear_apart` and `cheap_apart` say that the openings of each device are disjoint. Since the least travel on a lap is the value of a linear program with rational data, rational poses lose nothing. The bound $Q-P\le88n$, the passage from laps to limits of all routes, the limiting bills, the version $r=1$ and theorem 2 are not in Lean.

[test_two_sliders.py](../../lab/test_two_sliders.py) runs in about ten seconds with exact fractions. It checks the supporting vectors at all corners, the side steps, both separate minimizations on every lap with at most four crossings up to rotation and reversal, two longer one-way laps, 400 loops of the unattained route, and three small instances of theorem 2. A separate floating point run covered all 1972 laps with at most six crossings, all one-way laps with up to eight loops and 600 random laps with up to 24 crossings, without exception.

## What is open

* The cheaper device might do with one slider. Theorem 2 says nothing about it, because walking a piece forth and back can lower the bill of P. A [device with five openings](rotation_carrier.md) whose own bill carries the irrational balance is a possible half of an example.
* Six openings are not claimed to be minimal. [Three are necessary](price_gap.md), and three suffice with three sliders.
* No mechanism, tolerance or hands-on trial is claimed.

## Earlier results

The reading map, doubling below three and dividing by three above, is the one recorded in [Siefken, Proposition 7](https://arxiv.org/pdf/1410.1572#page=8) and used in the [three-opening example](price_gap.md). A search for planar or low-dimensional results on optimal long-run averages of this kind found general surveys of [ergodic optimization](https://cambridge.org/core/services/aop-cambridge-core/content/view/15A8F80886AACE1202C961788A08AECC/S0143385717001420a.pdf/ergodic-optimization-in-dynamical-systems.pdf) and work on [touring orthogonal polygons](https://arxiv.org/abs/2605.07882) in a given order, and no earlier result that settles the question about two sliders.
