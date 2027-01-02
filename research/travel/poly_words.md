# Four trapezoids force finer settings on every lap

One carriage, two sliders and four congruent openings suffice for an unlimited sequence of distinct, **forced** settings. Every opening has positive area. At slope $1/2$ the cheapest nine-crossing solution needs a thirty-second of a unit even though every corner lies on a half-unit grid. Each extra lap multiplies the required denominator by sixteen.

[Long returns](../gates/long_returns.md#no-uniform-trial-length) vary the geometry to delay a difference between two designs. Here the geometry, meter and direction around the openings all stay fixed. Each [single route](../spaces/meter_probes.md#what-linear-prices-recover-in-a-passage-network) still has a finite linear program. We ask whether **one finite collection of settings** can serve every route at its exact price.

## The nine-crossing challenge

The rail moves from $q=0$ to $q=3$. The sliders $(x,y)$ move in $[0,4]^2$ and start and finish at $(0,0)$. For $1<q<2$ they must stay in one of four closed regions. Elsewhere, including at $q=1,2$, they move freely. Count all travel of each of the three readings in both directions, including resets. Simultaneous movements and reversals are legal.

Choose a rational $0<\rho<1$. For each visit choose local readings $0\le u,v\le1$ with $v+\rho u\le1$. The world readings are

| Opening | $x$ | $y$ |
| --- | --- | --- |
| A | $1+u$ | $1+v$ |
| B | $4-v$ | $1+u$ |
| C | $4-u$ | $4-v$ |
| D | $1+v$ | $4-u$ |

The four unit squares occupied by these trapezoids are separated by gaps of at least one. The narrow edge of each trapezoid has length $1-\rho$.

Set $\rho=1/2$. Cross the strip in the order **A B C D A B C D A**, alternating forward and backward. Finish with a bill of at most $489/16$. As in the [convex crossing theorem](../gates/convex_words.md#model-and-test), cancel adjacent pairs of the same opening when recording the route.

**Solution.** Pair consecutive entries of

$$
0,\quad 1,\quad 1/2,\quad 3/4,\quad 5/8,\quad 11/16,\quad 21/32,\quad 0
$$

to get the seven local pairs $(u,v)$ for visits two through eight. Use local $(0,0)$ on both outside visits to A. Set the sliders at the rail boundaries and hold them through each traversal. The seventh crossing, in C, forces $y=4-21/32=107/32$. Even a sixteenth-unit grid fails.

## The proof for any number of laps

Take $r\ge1$ laps with word $(ABCD)^r A$ of length $n=4r+1$. One sample in each surviving crossing bounds the slider travel from below by the Manhattan distances between samples, including both reset legs. The rail costs at least $n+2$. Conversely boundary adjustments with constant sliders inside the strip attain the sampled bill. Hence it suffices to minimize over positions, and at the exact threshold **every** such sampling of a successful play has to minimize the bill.

Each internal transition has distance

$$
3-u_i-v_{i+1}+|v_i-u_{i+1}|.
$$

Indeed the A to B horizontal separation is $3-u_i-v_{i+1}$ and the vertical change is $u_{i+1}-v_i$. The other transitions rotate these axes. The reset legs at the two visits to A cost $2+u_i+v_i$ each. Set $m=n-3$, $t_0=0$, and

$$
t_j=\min(v_{j+1},u_{j+2}),\qquad 1\le j\le m.
$$

Collecting terms with $|a-b|=a+b-2\min(a,b)$ gives the total bill, where $h_+=\max(h,0)$,

$$
16r+7+2(v_1-u_2)_+ +2(u_n-v_{n-1})_+ -2\sum_{j=1}^m t_j.
$$

At visit $j+1$, $t_{j-1}\le u_{j+1}$ and $t_j\le v_{j+1}$. Thus

$$
0\le t_j,\qquad t_j+\rho t_{j-1}\le1.
$$

Conversely, for *any* such sequence append $t_{m+1}=0$. Use $(t_{i-2},t_{i-1})$ at visits $2\le i\le n-1$ and $(0,0)$ at both ends. Both penalties vanish and the shared minima are exactly the prescribed $t_j$.

The **unique** maximizing sequence for the sum is $s_0=0$, $s_j=1-\rho s_{j-1}$. To prove this, let $e_j=1-t_j-\rho t_{j-1}\ge0$. Iterating $s_j-t_j=e_j-\rho(s_{j-1}-t_{j-1})$ gives

$$
\sum_{j=1}^m(s_j-t_j)=
\sum_{j=1}^m e_j\sum_{k=0}^{m-j}(-\rho)^k.
$$

Every inner sum is strictly positive since $0<\rho<1$. Therefore equality forces every slack to vanish. In particular $t_j+\rho t_{j-1}=1$ saturates the trapezoid at visit $j+1$. Both coefficients are positive, forcing the actual pair $(u_{j+1},v_{j+1})=(s_{j-1},s_j)$ for $1\le j\le m$. This does not require uniqueness at the remaining visits.

## Exact denominators and limits of finite pricing

Sum the geometric series to get $s_j=(1-(-\rho)^j)/(1+\rho)$ and the minimum price

$$
T_r=16r+7-2\left(\frac{m}{1+\rho}+
\frac{\rho(1-(-\rho)^m)}{(1+\rho)^2}\right),\qquad m=4r-2.
$$

Write $\rho=a/b$ in lowest terms and put $d=b^{m-1}$. In $d s_m$ the final term $(-a)^{m-1}$ is coprime to $b$, while every earlier term is divisible by $b$. Each $d s_j$ for $j<m$ is also divisible by $b$. Consequently

* The last visit to C forces $v=s_m$ of reduced denominator $d$.
* The minimum bill has reduced denominator $d/\gcd(2,d)$.

At $\rho=1/2$ these denominators are $2^{4r-3}$ and $2^{4r-4}$. Doubling the slider coordinates makes all vertices integral. With unit prices unchanged, slider travel doubles, which loses at most one factor of two in the bill denominator. The required precision is still unbounded.

Two consequences apply already to this single family of routes.

1. No fixed finite list of crossing positions per opening suffices for exact optima, even if the list can use arbitrary real numbers. The forced settings in C alone are all distinct.
2. No finite weighted automaton with additive real tolls can price every route by a minimum over accepting walks. Include initial and final charges among the finitely many tolls. Every attained total is an integer combination of them. Choose a basis over the rationals for the span of the tolls and $1$, beginning with $1$. Clear the finitely many denominators of the coefficients along that first basis vector. This bounds the denominator of **every rational total**, contradicting the bills above.

The obstruction concerns attained exact prices. It permits computation with arithmetic registers, approximations and finite tables for bounded budgets. In particular it gives no undecidability conclusion by itself.

The two sloping constraints involve normals with absolute ratios $\rho$ and $1/\rho$. A common rescaling of the two axes cannot make both ratios one. Even $\rho$ arbitrarily close to one exhibits the obstruction. At $\rho=1$ the same slack proof gives nonnegative coefficients, some zero. The alternating sequence $1,0,1,0,\ldots$ then attains the optimum with integer positions. See [Offset](../tracks/half_detent.md) for a different mechanism in which a single half-step can be forced.

## Reproduce

Run `python -B lab/test_poly_words.py --full` from the repository root. The [test](../../lab/test_poly_words.py) checks direct travel, the closed formula and denominator claims for six lap counts through 50 at four slopes including the endpoint $\rho=1$. The independent [convex solver](../../lab/convex_words.py) receives only the four vertex lists, unit prices and the word. It checks the optimum and forced samples for one and two laps at slopes $1/2$ and $2/3$. Omit `--full` to skip the two-lap optimization.

These are continuous model results with exact boundary contact. Clearances, measuring precision and physical play have not been tested.
