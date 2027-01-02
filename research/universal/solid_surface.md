# Three ordinary travel limits can give a sphere of any dimension

Move one point through a **closed three-dimensional solid homeomorphic to a ball**. Give it fixed endpoints and count total travel along each of the three coordinate axes. All directions are legal. With five stages and limits **$(106,2,84)$**, the space of timed solutions has the homotopy type of $S^3$. Raising only the third limit to 86 makes that space contractible. Adding stages gives spheres of arbitrarily high dimension with the same three meter directions.

More generally, allow additional fixed linear projections. Every finite simplicial complex occurs, a single solid per vertex count can display all such complexes, and every finite diagram covered by the [finite diagram theorem](../spaces/filtration.md#the-finite-diagram-theorem) can be realized up to natural equivalence. The number of projections may grow for this general claim.

This answers the [flat panel construction's thickness question](projection_surface.md#reproduce-and-challenge). The point now has a region with connected interior. The proof allows backtracking in the direction along which the stages are laid out, including repeated crossings of a measuring section. It uses only the first two travel limits to force the stored choices.

## The solid

Use a continuous point path on $[0,1]$ with the uniform topology. Include boundary contact, waiting and reversals. Write $V_f$ for total variation of the indicated linear coordinate $f$ over the whole play. No meter resets.

Choose $n\ge1$ stages and $p\ge1$ groups $A_j\subseteq\{1,\ldots,n\}$. Put
$$
s_j=3j,\quad M=1+3p,\quad D=2\sum_j s_j,\quad H=4+2p,
\qquad \phi(y)=\min(1,(n+1)y).
$$
Start at $(0,0,0)$ and finish at $(nD,0,nH)$. Stage $i$ has local origin $((i-1)D,0,(i-1)H)$. In local coordinates it consists of an entrance, $p$ slots and an exit, each two units high. In any such piece write $t\in[0,2]$ for the height above its base and $d=\min(t,2-t)$.

**Entrance and exit.** Write $X=x$ for the entrance and $X=x-D$ for the exit. Use $a=\min(0,t-1)$ at the entrance and $a=\min(0,1-t)$ at the exit. The bounds are
$$
a\le y\le a+1,\qquad
\max\{-1,M-y-(M+2)(1-d)\}\le X\le (M+1)d .
$$
At the outside end of either piece the ranges are $-1\le y\le0$ and $-1\le X\le0$. At its peak $t=1$ the point must satisfy $X+y\ge M$. At the end next to a slot, $0\le y\le1$ and $-1\le X\le0$.

**Slot $j$.** Put $B_j=2\sum_{\ell<j}s_\ell$, $f_{ij}(y)=\phi(y)$ for $i\in A_j$ and zero otherwise. Use
$$
0\le y\le1,\qquad
\max\{-1,f_{ij}(y)-2(1-d)\}
 \le x-B_j-s_jt \le 2d .
$$
In particular the midpoint requires an extra rise of at least $f_{ij}(y)$ and both ends impose their nominal $x$ values as upper bounds.

**Thickness check.** For every height the $y$ interval has length one. For every allowed $(z,y)$ the $x$ interval has length at least one. On a ramp the difference between the upper bound and the second lower candidate is $2+y-d\ge1$. In a slot it is $2-f_{ij}(y)\ge1$. All endpoints agree across joins and depend continuously on their arguments. Taking fractional position in the $y$ interval and then in the $x$ interval gives an explicit homeomorphism with $[0,nH]\times[0,1]^2$. Strict fractional positions and interior heights describe the connected interior of the solid.

Split each piece at $t=1$, and active slots also at $y=1/(n+1)$. On each part every bound is an intersection of rational affine half-spaces. Every part has interior by the width check. This gives at most $n(4+4p)$ full-dimensional convex polytopes.

## The limits and a witness

Let
$$
L_x=n(D+4M)-4,\qquad
C_j=4(nM-1)+2n\sum_\ell |s_\ell-s_j|.
$$
Use the limits
$$
V_x\le L_x,\qquad V_y\le2,\qquad
V_{x-s_jz}\le C_j+2b_j \quad(1\le j\le p)
$$
for $b_j\ge0$. There is no separate $V_z$ test.

Take nonnegative weights $u_i$ with $\sum_i u_i=1$. In stage $i$, abbreviate $u_i=u$. At successive local heights $0,1,2$ take horizontal positions
$$
(0,0),\quad (M-u,u),\quad (0,u).
$$
Throughout slot $j$ keep $y=u$ and use $x=B_j+s_jt+d f_{ij}(u)$. Finish the stage from $(D,u)$ through $(D+M-u,u)$ to $(D,0)$ at the last two heights. Interpolate linearly between consecutive integer heights. This is legal by the inequalities above, or by checking both ends of each straight segment in its convex polytope.

The first two readings are $L_x,2$. The other readings are
$$
C_j+2\sum_{i\in A_j}\phi(u_i).
$$
Indeed each ramp pair of strokes contributes $2(M-u)$ in the projection because $M-u\ge s_j$. Every other slot $\ell$ is monotone in that projection, contributing $2|s_\ell-s_j|$. The selected slot contributes $2 f_{ij}(u)$. We prove next that these are simultaneous minima at the extracted settings even among motions that reverse in height.

## Why all visits agree

Call the stage boundaries **resets** of the position. The readings keep accumulating. In each stage choose ordered visits to the following heights:

| Name | Local height | Necessary condition |
| --- | ---: | --- |
| Starting reset | 0 | $x\le0,\ y\le0$ |
| First peak | 1 | $x\ge M-y$ |
| Valley | 2 | $x\le0$ |
| Second peak | $H-1$ | $x\ge D+M-y$ |
| Ending reset | $H$ | $x\le D,\ y\le0$ |

Use one visit per shared reset. Such an ordered sequence always exists by continuity. **Any prescribed visit to any one listed height can be included**, by choosing earlier heights before it and later heights after it. At the outermost heights the initial or final visit can be replaced by a later or earlier one, respectively.

Write $a_i,b'_i$ for the sampled peak $y$ values. Both lie in $[0,1]$. Net $x$ displacement is $nD$. Count twice the decreases from the first peak to the valley and from the second peak to the ending reset on top of that displacement. Sample the $y$ readings at both peaks and both resets. Then
$$
\begin{aligned}
V_x&\ge nD+2\sum_i(2M-a_i-b'_i),\\
V_y&\ge\sum_i(a_i+|a_i-b'_i|+b'_i),\\
V_x+2V_y&\ge n(D+4M)+2\sum_i|a_i-b'_i|.
\end{aligned}
$$
The first two caps give the opposite bound $V_x+2V_y\le n(D+4M)$. Thus **all inequalities are equalities**. Both caps are attained. All sampled horizontal positions equal the listed witness positions. In particular the valley has $y=a_i=b'_i$ since any intermediate change of $y$ would spend extra travel. Each internal reset has exactly $y=0$ and the maximal allowed $x$. For the outermost heights, any portion omitted by choosing a different reset visit has zero $y$ variation and no $x$ decrease. Its two ends must agree in $x$ by the reset bound and the fixed endpoints.

Every first peak visit can be paired with the **last** second peak visit of its stage. Every second peak visit can be paired with the **first** first peak visit. Therefore each stage has a single well-defined setting $u_i$. The $y$ reading gives $\sum_i u_i=1$. Along the four portions between successive sampled landmarks, $x$ is respectively nondecreasing, nonincreasing, nondecreasing and nonincreasing. The coordinate $y$ increases weakly to $u_i$, stays fixed between peaks and decreases weakly to zero. These conclusions hold for every ordered choice of the visits.

Extraction is continuous on paths satisfying the first two caps. Given a converging sequence of such paths, select any first-peak time in a fixed stage on each. Every convergent subsequence of times gives a first-peak visit on the limit path by uniform convergence. All those visits have the same reading, so the extracted coordinate converges.

### A lower bound independent of the other slots

For projection $w=x-s_jz$, sample, in order, the stage start, first peak, **start, middle and end of slot $j$**, second peak and stage end. The three slot times can be taken between the two peaks by continuity. Use the sum of the six successive signed differences of $w$ with signs
$$
+,\quad -,\quad +,\quad -,\quad +,\quad - .
$$
This never exceeds variation. Both slot ends have negative coefficients in the sum, and their $x$ values are bounded above by the witness values. The middle has a positive coefficient and its $x$ is bounded below by the witness value because $y=u_i$. All other samples agree with the witness. Consequently the signed sum is at least that of the witness. On the witness the six signs describe monotone portions, including all slots of lower slope on the way down and all of higher slope on the way up. Thus its entire reading is the lower bound. No assumption that a path follows the nominal slot boundaries is needed.

## Straightening through the solid

Let $P(t)$ be cumulative $x$ plus $y$ variation, with total $L=L_x+2$. Write $c_u:[0,L]\to\mathbb R^3$ for the witness parametrized by this horizontal travel. Each straight segment has strictly positive horizontal length since $s_j\ge3$ and $M-u_i\ge3$. The map $(u,l)\mapsto c_u(l)$ is continuous.

The clock $P$ varies continuously in uniform distance on admitted paths. At each time, variation of the prefix and variation of the suffix are lower semicontinuous by the partition definition. Their sum is fixed. Both are therefore continuous in the path. Each clock is continuous in time by continuity and finite variation of the horizontal motion. Pointwise convergence of nondecreasing clocks to a continuous clock on a compact interval implies uniform convergence, by partitioning the interval into small increments of the limit clock.

**Claim.** The entire straight segment from the current point $\gamma(t)$ to $c_u(P(t))$ lies inside the solid.

Each visit to a listed landmark has precisely the witness clock value there. This follows from the proven horizontal monotonicities on all intervals of an ordered sequence through that visit. Distinct successive landmarks have strictly increasing clock values. We have three cases.

1. At exactly a landmark clock value, the horizontal coordinates are constant throughout that clock level, a closed time interval. Some time in it visits the landmark height. The actual path on that interval supplies every intermediate vertical position by continuity.
2. Strictly between consecutive landmark clock values, the actual height lies strictly between their heights. Otherwise a visit to one of the two heights would occur at the wrong clock value. For the entrance ascent, entrance descent and final descent, both points are in the same convex half of a ramp. The joining segment is legal.
3. The remaining interval runs from the valley through **all slots and the rising half of the exit**. Here $y=u_i$ and $x$ increases weakly. Both points therefore have the same $x,y$ since the entire clock increment is the change in $x$. At this fixed $y$ both ends of the allowable $x$ interval are nondecreasing functions of height. In a slot their slopes are at least $s_j-2>0$ wherever defined. On the exit ascent the lower bound is a maximum of a constant and an increasing affine function, and the upper bound increases. The bounds agree at every seam. Hence at fixed $x,y$ the allowable heights in this whole portion form an interval. This proves the claim even if the point is on the other side of a slot boundary from its witness.

Interpolate pointwise along these segments. Every linear projection of the interpolated path has variation at most the interpolated variations, by the triangle inequality on each partition. The target $c_u\circ P$ has the witness readings already proved minimal, so **no cap is exceeded**. The same landmark times still attain their witness positions. Finally interpolate the clock from $P(t)$ to $Lt$, preserving every reading. The witness at constant horizontal speed stays fixed throughout.

This gives a strong deformation retraction to the canonical paths. In particular a path that spends a whole time interval reversing vertically at zero horizontal speed causes no trouble. The formulas are the same at all extra limits.

## From the weights to topology

The resulting space of weights is precisely
$$
U_b=\{u\ge0:\ \sum u_i=1,\quad \sum_{i\in A_j}\phi(u_i)\le b_j\text{ for every }j\}.
$$
It contains the geometric complex with allowed faces $F$ satisfying $|F\cap A_j|\le b_j$ for all $j$. Subtract $1/(n+1)$ from each weight, clip at zero and normalize. Some coordinate survives, and each survivor had already paid one in every group containing it. Thus the result lies in that complex. The straight interpolation stays affordable since small coordinates cannot increase and survivors were already charged the maximum. On the complex it stays in the original supporting face. This gives a natural homotopy equivalence with the complex.

The [group recipes](projection_surface.md#one-surface-for-many-complexes) now apply without change, using the new constants. Give each minimal nonface $A$ allowance $|A|-1$ to prescribe a complex. Use every nonempty subset as a group to change complexes on one fixed solid. For a finite diagram, use the [ordered grade and face construction](../spaces/filtration.md#the-finite-diagram-theorem) and its comparisons with the input diagram. No choice of homotopy or witness depends on the grade.

For $p=1$ and the single group of all $n\ge2$ stages, allowance $n-1$ yields the boundary of the $(n-1)$-simplex, hence $S^{n-2}$. Allowance $n$ fills it. To use **ordinary axis meters**, make the invertible rational linear change of the solid and both endpoints
$$
(X,Y,Z)=(x,y,x-3z).
$$
The three readings are now exactly $V_X,V_Y,V_Z$. For multiple groups the other projections become $(1-j)X+jZ$. The change preserves the full dimensionality of every polytope and the homeomorphism type of each solution space.

## Further constructions

* [Weighted slots](../spaces/face_meters.md) reduce the number of adjustable readings to the exact minimum for named trials. [Detents](../tracks/detents.md) quantify the required precision.
* [Six extremal tips](probe_tips.md) or a [different shape with two tips](../departure/opposite_tips.md) give the same center paths for a moving piece of positive volume in an expanded housing.
* A [second solid](../spaces/two_meter_sphere.md) realizes spheres with two ordinary axis readings over open ranges of limits.

## Checks and limits

Run **python -B lab/test_solid_surface.py**. The [rational constructor and tests](../../lab/test_solid_surface.py) give cells by affine inequalities, clip whole segments against them, check strict interior witnesses and reject a direct shortcut. They cover 55 settings of a three-slot example, all 31 nonempty supports in the five-stage sphere, and the translation of limits on three finite diagrams. A path with repeated peak crossings, a slot reversal and an early slot boundary displaced in $x$ is straightened in eight sampled steps. The proof covers the intervening homotopy.

[Ziemiański, Sections 5–6](https://arxiv.org/pdf/1502.04498#page=8) gives earlier realizations via directed paths and execution spaces. This construction uses an unrestricted moving point with memory in global travel readings. The housing has positive thickness, but the exact caps use boundary contact. No stability claim is made for slack in the first two caps, an arbitrary positive-radius token in the same housing, fabrication or human play. These are mathematical arguments and finite computations without a Lean verification.
