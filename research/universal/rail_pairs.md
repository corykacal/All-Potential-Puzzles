# How much of the bill can belong to the rail?

Five readings can predict every crossing bill and leave the unit price of the rail uncertain. With two rectangular openings the entire range of possible prices has a closed form. One meter needs at most two handles. With several meters the feasible prices can fill an open box and include **just one extra point**, its upper corner. Requiring positive width on every handle can leave that point as the only solution.

## What is observed

Use the [box calibration model](../observation/box_readings.md#exact-calibration-theorem). Two nonempty closed boxes are disjoint in a nonnegative orthant. Each excludes the all-zero reset. Handles may move freely in a large outer box. A carriage travels from 0 to 3. In the open middle unit it must keep the handles in the chosen opening. The rail and handles each have fixed strictly positive unit prices on every meter. Charge total variation, including handle reset at both ends. The opening names are visible. A reduced word here is an odd alternating string. We observe its minimum cost, attained simultaneously on all meters.

Use $A,B$ for the single-crossing bills of the corresponding openings and put

$$
X=T(ABA),\qquad Y=T(BAB),\qquad Z=T(ABABA).
$$

We seek every possible unit rail price $P$, allowing a different set of coordinates and handle prices for each proposed reconstruction. Point intervals are allowed unless all widths are explicitly required positive.

## Five numbers separate the costs

Compute quantities that do not depend on the candidate $P$.

$$
\alpha=(Z-Y)/2,\qquad \beta=(Z-2X+Y)/2,\qquad
\gamma=A+B-X+\alpha,
$$

$$
u=A-\gamma-\alpha,\qquad v=B-\gamma-\beta .
$$

For a proposed rail price the other three quantities are

$$
c=\gamma-2P,\qquad a=\alpha-P,\qquad b=\beta-P.
$$

To interpret them, cut each handle at all interval endpoints. On an open band between consecutive cuts a letter may force the handle high (H), allow either side (F), or force it low (L). Each band carries twice its length times the unit price. A round trip pays this much for each run of high letters after deleting free ones, by [interval projection](../observation/box_readings.md#why-a-slider-remembers-a-set). Sum the band weights according to their two states in order $A,B$.

| States | Weight | Contribution to a word |
|---|---:|---|
| HH | $c$ | once |
| HF | $u$ | once if A occurs |
| FH | $v$ | once if B occurs |
| HL | $a$ | once per A |
| LH | $b$ | once per B |

Bands with no H can be ignored. Consequently

$$
\begin{aligned}
A&=3P+c+u+a,& B&=3P+c+v+b,\\
X&=5P+c+u+v+2a+b,&Y&=5P+c+u+v+a+2b,\\
Z-X&=2P+a+b.
\end{aligned}
$$

Solving gives exactly the five weights above. Appending another alternating pair to any word of length at least three costs $Z-X$. Thus *no further reduced word* distinguishes feasible rail prices, consistent with the [virtual handle argument](../observation/box_readings.md#unknown-rail-price). A forced uncancelled backtrack is a different experiment.

## The exact one-meter interval

Reject if $u<0$ or $v<0$. Otherwise define

$$
M=\min(\gamma/2,\alpha,\beta),\qquad
D=\min(A/3,B/3,(\alpha+\beta)/2).
$$

The exact answer is

$$
\boxed{0<P\le M\quad\text{and}\quad P<D.}
$$

An empty interval rejects inconsistent readings. If nonempty, its supremum is $\min(M,D)$. The supremum is a maximum precisely when $M<D$.

The weak bounds make the five weights nonnegative. The strict bounds express three independent geometric requirements. The inequalities $A>3P$ and $B>3P$ exclude reset from the two boxes. The inequality $a+b>0$ means at least one handle has a strictly positive gap between the two closed intervals. Such a handle is necessary and sufficient for disjoint boxes. Merely touching at an endpoint costs no separation band.

**Explicit reconstruction.** With two unit-price handles use the following intervals.

| Handle | Opening A | Opening B |
|---|---|---|
| 1 | $[(c+u+a)/2,(c+u+a)/2+1]$ | $[c/2,(c+u)/2]$ |
| 2 | $[0,v/2]$ | $[(v+b)/2,(v+b)/2+1]$ |

The first handle carries HH, HF, HL in that order, skipping any zero bands. The second carries FH, LH. The strict bounds ensure the two required exclusions and separation. This proves sufficiency with no dimension search.

Exactly one handle suffices if and only if $(u+a)(v+b)=0$. Indeed, only one of the two openings on a handle can have the strictly higher lower endpoint. An HF or HL band puts A higher, while an FH or LH band puts B higher. With only one group present, place the HH band first on that same handle. If B is higher this gives $A=[c/2,(c+v)/2]$ and $B=[(c+v+b)/2,(c+v+b)/2+1]$. This is the two-letter case of the [general chain criterion](../travel/return_prior.md#a-minimum-handle-theorem).

## Positive width on every coordinate

For full-dimensional boxes impose two more tests.

$$
a>0\ \Longrightarrow\ u>0,\qquad
b>0\ \Longrightarrow\ v>0 .
$$

If A lies strictly above B on a handle, the whole interior of the B interval contributes HF before the gap HL. Positive width therefore forces a positive HF weight. Exchange the letters for the other implication. Conversely the displayed reconstruction already has positive widths on each used handle under these tests. Drop a missing group and place HH on the other handle as above.

When $u,v>0$ the interval is unchanged. If $u=0$, positive widths force $P=\alpha$ and this value must pass the other tests. Similarly $v=0$ forces $P=\beta$. Both zero would eliminate separation.

## Several meters on the same device

Now all quantities are vectors, computed componentwise. Write $w\gg0$ if **every** entry is positive. Each of $c,u,v,a,b$ must be either the zero vector or strictly positive on every meter. This follows because a band has the same physical length on all meters and every unit price is positive. Independent scalar fits alone can miss this condition.

First check the condition on $u,v$ and compute $M,D$ separately for each meter. Require $M\gg0$. The scalar strict bounds automatically hold on the open box $0<P_j<M_j$ since $A=2(\gamma/2)+\alpha+u$, $B=2(\gamma/2)+\beta+v$ and $D_j\ge M_j$.

* Every price vector inside this open box is feasible when point intervals are permitted.
* The only possible addition is $P=M$. Include it exactly when $M_j<D_j$ for every meter and the sets of minimizers among the three **named** bounds $\gamma_j/2,\alpha_j,\beta_j$ coincide across all meters, including ties.

Indeed touching one upper face makes some charged weight vanish in one meter. It must vanish everywhere. This forces every price coordinate to its upper bound. The common minimizer test then says exactly that the other weights have no partial zero. For positive widths apply the two implications above with strict positivity interpreted on every meter. If either $u$ or $v$ vanishes, only the upper corner can survive.

**Simultaneous reconstruction in at most five handles.** A positive HH vector $c$ uses both intervals $[1,2]$ and price vector $c/2$. To build the HF and HL group, if $a\gg0$ give a handle price $a/2$, put B at $[0,\varepsilon]$ and A at $[1+\varepsilon,2+\varepsilon]$. This supplies $a$ and spends $\varepsilon a$ of $u$. If $u\gg0$, choose $0<\varepsilon<\min_j u_j/a_j$. If $u=0$ use $\varepsilon=0$, allowed only for point intervals. When $a=0$ skip this handle and spend nothing. Put any remaining HF weight on a separate handle with A at $[1,2]$, B at $[0,2]$ and unit price vector half that remaining weight. Exchange A and B for the other group. Omit every zero-weight handle. This construction proves the claimed simultaneous sufficiency, including the positive-width version.

Five is sometimes necessary at a given rail price. Take five meters and use as $c,u,v,a,b$ the five columns of the identity matrix plus the all-ones matrix. They are strictly positive and independent, and the construction realizes them with positive widths at any chosen positive $P$. With that $P$ fixed, the readings force these five vectors. Each lies in the span of the handle price vectors, so fewer than five handles cannot work.

## Examples and endpoint traps

| Readings $(A,B,X,Y,Z)$ | $(\alpha,\beta,\gamma,u,v)$ | $(M,D)$ | Rail prices allowing points | Rail prices with positive widths |
|---|---|---|---|---|
| $(11,15,23,25,31)$ | $(3,5,6,2,4)$ | $(3,11/3)$ | $(0,3]$ | $(0,3]$ |
| $(8,8,12,12,16)$ | $(2,2,6,0,0)$ | $(2,2)$ | $(0,2)$ | none |
| $(5,7,9,10,12)$ | $(1,2,4,0,1)$ | $(1,3/2)$ | $(0,1]$ | $\{1\}$ |

In the first row, $P=3$ gives A the box $[1,2]\times[0,2]$ and B the box $[0,1]\times[3,4]$. The first intervals meet at one endpoint. The second intervals separate the boxes. At $P=1$ the same bills arise from A at $[4,5]\times[0,2]$ and B at $[2,3]\times[4,5]$.

In the second row both gaps disappear at $P=2$, so **there is no largest feasible price**. In the third row every $P<1$ requires two handles and a point interval. At $P=1$ one handle with A at $[1,3/2]$ and B at $[2,3]$ suffices. A promise of positive widths makes the rail price identifiable.

For a joint failure, pair the first row with a meter reporting $(6,7,10,11,13)$. Each meter separately attains its maximum, respectively three and one. The first has $c=a=0$ there while the second has $a=0$ and $c=2$. No common device attains $(3,1)$. Every strictly interior pair works with positive widths.

For a joint isolated solution, pair the third row with $(10,15,19,21,25)$. Both force $a=0$ if widths are positive. At $P=(1,2)$ the remaining positive weights are $c=(2,4)$, $v=(1,3)$ and $b=(1,2)$. The reconstruction applies. Their directions also show why one handle cannot realize both meters together even though each separate fit needs only one.

## What Lean checks

[RailPairs.lean](../../proofs/RailPairs.lean) starts from the five charged band weights. It proves the inverse equations, extrapolation, feasibility and endpoint tests, and the shared-support rule excluding mixed upper faces. Integer data require even $Z-Y$ for integer bands. Doubling the readings resolves half units, and common scaling handles rational inputs. The proof covers the band algebra with point intervals permitted. The geometric construction, the positive-width restrictions and the general real case use the mathematical arguments above.

## Replaying a fit

From the project root, run the following in Python with bytecode generation disabled. It uses the [projection routine](../../lab/box_readings.py) directly on intervals. The last bill is a sixth reading, predicted from the first five.

~~~python
from fractions import Fraction
from lab.box_readings import travel

words = ["A", "B", "ABA", "BAB", "ABABA", "BABAB"]
cases = [
    (3, [[(1, 2), (0, 2)], [(0, 1), (3, 4)]], [11, 15, 23, 25, 31]),
    (1, [[(4, 5), (0, 2)], [(2, 3), (4, 5)]], [11, 15, 23, 25, 31]),
    (1, [[(Fraction(5, 2), 3), (0, 0)], [(2, 2), (Fraction(1, 2), 1)]],
     [8, 8, 12, 12, 16]),
    (1, [[(1, Fraction(3, 2))], [(2, 3)]], [5, 7, 9, 10, 12]),
]
for rail, boxes, bills in cases:
    observed = [travel(tuple("AB".index(x) for x in w), boxes, rail) for w in words]
    assert observed == bills + [bills[3] + bills[4] - bills[2]]
~~~

The scope is exact minimum travel for two labelled rectangular openings. A different [convex window](../gates/long_returns.md) can invalidate extrapolation from short words. The examples are arithmetic checks on ideal devices. No measurement uncertainty, hardware trials or historical priority claim is included.
