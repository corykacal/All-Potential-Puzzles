# A four-opening comparison with a single movable simplex

**Four translations of one fixed 65-dimensional rational simplex suffice for undecidability of all-route price equivalence.** Three openings stay fixed. The variable input is a rational position of the fourth, and the comparison moves it by one fixed vector. The result also applies to equality of anonymous component counts at all integer budgets.

This is an upper bound for the [ideal gate experiment](orbit_gate.md). It uses one rail and unit prices for every coordinate. Each crossing may run in either direction. The handles start and finish at zero. A compact outer box allows free adjustment between contacts. For a reduced odd crossing word of length $N$ we ask for the minimum of $N+2$ plus the total Manhattan travel through its openings, including both resets. The question quantifies over all such words, with no language restriction.

Two changes from the [binary decoder](orbit_prior.md#five-openings-and-114-sliders-with-fixed-shapes) make the construction smaller. One opening both launches a calculation and accepts a previous result. Three routes through the other openings encode a ternary alphabet. Row sums equal to one permit two routes to share the same receiving opening without a separate switch.

## Inputs and routes

Use [Rote, MFCS 2025, Theorem 2(b)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf#page=3). For five fixed rational row-stochastic matrices $M_0,\ldots,M_4$ of size $n=6$ and a fixed starting row $\pi$, it is undecidable whether there is a string with

$$
 \pi M_{i_1}\cdots M_{i_m}s>0,\qquad
 s=f-\tfrac16\mathbf1,\qquad f\in[0,1]^n\cap\mathbb Q^n.
$$

Only $f$ varies. We can require a nonempty string because the empty case can be checked separately.

Use openings $A,B,C,R$. Reading away from $A$ the three paths to $R$ are

| Digit | Outbound path | Return and readout |
|---|---|---|
| 0 | $A,C,R$ | $R,A$ |
| 1 | $A,B,C,R$ | $R,A$ |
| 2 | $A,B,R$ | $R,A$ |

Their arrows orient every unordered pair exactly once. Orient adjacent *occurrences* according to those arrows even if the physical traversal order is reversed. These are dependencies in the minimization, never prohibitions on the player. An $R,A$ adjacency both transfers a state and reads its sign. An $A$ with no incoming arrow supplies a fresh start. It can launch two calculations at once if both neighbors point away from it.

## Coordinates of the four core faces

Set $\alpha=1/256$, $\mu=1/8$ and $t=\mathbf1/2+\mu s$. Each occurrence has a column $y=(y_0,y_1)$ of two $n$-blocks with $y\ge0$ and $\sum y_j\le4n$. Write $x_i=y_i-\mathbf1$ for $i=0,1$. At $A$ put

$$
 u=x_0+t-x_1/2,\qquad v=x_1.
$$

For an $n$-column $a$ define $F_0(a)=(M_0a,M_2a)$, $F_1(a)=(M_1a,M_3a)$ and $F_2(a,b)=(b,M_4a)$. Each arrow has its own block of handles. The tail displays $\mathbf1+\alpha H$ and the head displays the entries shown below. All other labels are zero on that block.

| Arrow | Width | $H$ at the tail | Head |
|---|---:|---|---|
| $R\to A$ | $2n$ | $(x_0+x_1/2,x_1)$ | $(y_0+t,y_1)$ |
| $A\to B$ | $2n$ | $(u,v)$ | $y$ |
| $A\to C$ | $n$ | $u$ | $y_0$ |
| $B\to C$ | $n$ | $x_0$ | $y_1$ |
| $B\to R$ | $2n$ | $F_2(x_0,x_1)$ | $y$ |
| $C\to R$ | $2n$ | $F_0(y_0)+F_1(y_1)-\mathbf1$ | $y$ |

One test slider has $z_R=1+\alpha\pi x_0$, $z_A=1$ in device zero or $1+24\alpha$ in device one, and $z_B=z_C=0$. One private slider per label, zero on all other labels, makes the total coordinate sum at each visit $K+\sum y_j/2$ with $K=128$. Thus the handle dimension is $d=10n+5=65$.

All entries are nonnegative. Indeed $3/8\le t_j\le5/8$, $-1\le x_j\le23$ componentwise, and the displayed $H$ values are bounded in magnitude by 36. Each receiving block has sum at most 28, each emitting block has sum below 14 and the test slider is below two. With at most two of each kind per label the private coordinate exceeds one. The incoming coordinates together recover $y$, so the affine images are simplices.

## Why every minimizing route computes the prescribed values

Expand each Manhattan distance into the endpoint coordinate sums minus twice the coordinatewise overlaps. In half the slider bill, an occurrence contributes $K+\sum y_j/2$, and each arrow subtracts the sum of the coordinatewise minima on its port. Each $R,A$ contact also subtracts $\min(z_R,z_A)$.

For one incoming arrow, take the target equal to its displayed payload with two adjustments.

* At $A$ subtract $t$ from the first incoming block. This is permissible since the payload there exceeds $t$. The common $t$ contributes only a constant to the overlap.
* At $C$ pad the unaddressed half by zeros.

With no incoming arrow the target is zero. Every resulting component lies in $[0,2)$, hence the target is feasible. In half the bill, the increase over the target $w$ from the unary term and incoming overlaps alone is $\|y-w\|_1/2$. In fact $a/2-\min(a,b)+b/2=|a-b|/2$ for each component.

A change in any one outgoing overlap is bounded by $12\alpha$ times the $\ell_1$ change in $y$. The largest absolute column sum of any linear part in the table is at most $2n$ by stochasticity and the formulas for $A,R$. A readout changes by at most an additional $\alpha$ times that change. Two incident edges therefore cost at most $26\alpha<1/2$ per unit. This proves exact copying at all occurrences with at most one input, including the zero target at a fresh start.

A two-input occurrence has no outgoing arrow. If this happens at $A$, a readout can also be present, but its $A$ side is independent of $y$. The coordinatewise maximum of the two targets is feasible and uniquely minimizes the local bill. On each coordinate the slope of the charge with the two overlap terms is negative up to the larger target and positive thereafter. The dependency graph is an orientation of a path and thus acyclic. These rules fix every optimal tuple, identically for both devices.

## Which contacts can save travel?

For any $R\to A$ edge the state at $R$ has at most one input. Follow that input backwards. Every predecessor has an outgoing arrow and thus also has at most one input. The chain ends at an occurrence with no input, even in an otherwise malformed word. In particular no two-input collision can feed a readout.

The key identities at $A$ are

$$
 \text{fresh start: }(u,v)=(\mu s,-\mathbf1),\qquad
 \text{after copying from }R:\ (u,v)=\alpha(x_{R,0},x_{R,1}).
$$

The first follows from $y=0$ and the second from the $R\to A$ row. The translation $t$ is present in the first case and cancels in the second. This use of the second block removes the need for a separate launch indicator.

For a path beginning at $A$ with effective state $(u,v)$ the signed state $(x_{R,0},x_{R,1})$ at the next $R$ is

| Digit | Result |
|---|---|
| 0 | $\alpha^2 F_0(u)$ |
| 1 | $\alpha^3 F_1(u)$ |
| 2 | $\alpha^2 F_2(u,v)$ |

For example digit 1 takes $(\alpha u,\alpha v)$ to $B$ and then $y_C=(0,\mathbf1+\alpha^2u)$ to $C$. The offset in $F_1(\mathbf1+\alpha^2u)$ cancels the subtracted ones because every $M_i$ is row-stochastic. This is why one final block $C\to R$ can serve both digits 0 and 1.

A chain beginning without input at $B$ or $R$ has signed state $(-\mathbf1,-\mathbf1)$. Starting at $C$ gives $y_C=0$ and a negative output. All continuations preserve nonpositivity of the effective states. These starts cannot contribute a positive readout.

Otherwise read the branch digits **backwards from the contact**. Start with block zero at the tested $R$. A zero or one in block zero emits matrix $M_0$ or $M_1$. A two moves to block one. From block one a zero, one or two emits $M_2,M_3,M_4$ respectively. Every emission returns to block zero. The prefix code for symbols $0,1,2,3,4$ is therefore $0,1,20,21,22$. If the digits end in block one the selected input is $-\mathbf1$. Otherwise at least one matrix has been emitted, and the test uses

$$
 \pi x_{R,0}=\alpha^e\mu\,\pi M_{i_1}\cdots M_{i_r}s ,
$$

where $e$ is the number of arrows from the launching $A$ to this $R$, excluding the readout edge. Reversing the digits of any complete encoded string and following the indicated paths produces this test. Earlier contacts on the route can also test strings.

Since $z_R\le 1+23\alpha$, the difference in minimum bills is exactly

$$
 T_0(w)-T_1(w)=2\alpha\sum_{R\to A\text{ occurrences}}\max(0,\pi x_{R,0}).
$$

Thus any strict saving gives a passing nonempty input. Conversely any passing input gives a strict saving. To repeat a successful route $W$ starting and ending in $A$, concatenate copies as $W\,B\,W\,B\cdots B\,W$. At every join $A\to B\leftarrow A$ the middle $B$ is a sink. The next $A$ has no incoming arrow and launches afresh. The terminal test of the previous copy is unaffected. Append $B$ if needed for odd parity. The copies accumulate the same saving without cancellation.

The [argument for integer budgets](orbit_gate.md#equivalence-and-integer-budgets) now applies. A strict gap can be made greater than one, and no word can change price in the opposite direction. At a suitable integer limit the cheaper device has more affordable reduced words. The [convex passage theorem](convex_words.md#reduction-to-the-convex-table) turns this into a difference in counts of components.

## Why four translations suffice

Take prototype cores with $s=0$ and the lower test setting. Changing $s$ or raising the test translates just $A$ since every affected expression changes by a constant independent of $y$. This includes the compensating private coordinate. The translation has coordinate sum zero and infinity norm below one. Indeed its absolute change on the private coordinate is at most $n\mu(1+2\alpha)+24\alpha<1$.

Use the [common simplex construction](../universal/congruent_orbit.md#building-the-common-simplex) with anchors $y=0$, the other vertices $y=4n e_j$, four private coordinates and outer shift two. The least prototype coordinate sum is $128$ for every label. The largest is at most $140$. Take lifting height $L>564$.

For the projection onto pivot coordinates use the first five port blocks in the table and the three private coordinates other than the one for $A$. The first five blocks give $8n$ coordinates. Their map on the $8n$ tangent directions of the four faces is invertible. To see this, write

$$
 P(a,b)=(a+b/2,b),\qquad Q(a,b)=(a-b/2,b).
$$

In the kernel, the first, second and fifth port equations on the perturbations are

$$
 h_A=-\alpha P h_R,\qquad h_B=-\alpha Q h_A,\qquad
 h_R=-\alpha F_2(h_{B,0},h_{B,1}).
$$

Since $QP$ is the identity and $F_2$ has infinity norm at most one, this forces $h_R=h_A=h_B=0$. The two other pivot ports then force both halves of $h_C$ to vanish.

After taking differences from the $A$ anchor, the three other lifted anchors contribute $-L I$ plus a constant matrix in the three private pivot rows. The tangent columns are independent of $L$. Hence the determinant is a degree-three polynomial with nonzero leading coefficient. At least one of $565,566,567,568$ works. Complete the simplex with the average lifted anchor plus one unit vector per nonpivot coordinate. The [travel comparison](../universal/congruent_orbit.md#exact-price-comparison) applies since private positions are strictly separated on the thin faces and their minimum coordinate sums agree. Every reduced word of length $N$ gains exactly $2L(N+4)+4d$ on both sides, including singletons.

All four openings are now translates of one rational simplex with nonempty interior. A fixed box $[0,4L]^d$ allows all translations in the construction and free adjustment between contacts. The two compared devices differ by the constant shift $24\alpha(e_{\rm test}-e_{p_A})$ on $A$.

**Unit travel ranges and a fixed clearance.** Divide all slider coordinates by $4L$, leaving the rail and all unit prices unchanged. The private coordinate of an opening is at least $(2L+2-1)/(4L)$ there and at most $(L+140+1+2+1)/(4L)$ on the other three openings. Thus every pair is separated by more than $1/6$ on some axis of the unit cube. Each slider bill and every gap are scaled by $1/(4L)$. The common rail charge cancels in comparisons, and repetition still makes any positive gap exceed one. The clearance bound concerns separation between openings. Accuracy within a contact remains a separate issue.

## Reproduction and limits

Run the [constructor and tests](../../lab/test_orbit_review.py) from the repository root.

~~~console
python -B lab/test_orbit_review.py
~~~

The checks cover the 66 vertices and full affine rank at $d=65$, a changed starting position of $A$, all 364 reduced odd words through length five on a two-state fixture, all 155 strings of up to three symbols on a six-state fixture, and direct barycentric reconstruction on repeated trips. The fixture uses cyclic permutations mixed equally with uniform transitions. Its $A,C,R,A,B$ challenge saves $5/805306368$ in total travel. These matrices exercise the geometry. The undecidability statement uses Rote's fixed matrices.

For an independent, slower check of full-dimensional travel use the following Python code. With one state and output one, the two exact LP bills differ by $5/402653184$.

~~~python
from fractions import Fraction
from lab.convex_words import Gate
from lab.test_orbit_review import FourGate, spell

game = FourGate([[[1]]]*5, [1], [1])
shape, L = game.template()
prices = []
for raised in (False, True):
    windows = [[tuple(x+y for x, y in zip(v, game.shift(i, L, raised)))
                for v in shape] for i in range(4)]
    gate = Gate(windows, [[1]*game.d], [1])
    w = spell((0,))
    bill = gate.solve([i+1 for i in w])['costs'][0]
    assert bill == game.price(w, L, raised)
    prices.append(bill)
assert prices[0]-prices[1] == Fraction(5, 402653184)
~~~

This is a mathematical reduction with finite exact tests. No Lean proof of the four-opening construction, experimental hardware validation or minimality of the dimension is claimed. The coordinate bounds and clearance do not imply any uniform lower bound on the individual price gaps. The integer-budget observation allows unlimited repetitions and rounds only the final decision threshold.
