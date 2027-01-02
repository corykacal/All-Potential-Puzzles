# Eight slots encode a whole route in its minimum travel

Move two sliders around four corners, choosing one of two slots at each corner. **One exact minimum price recovers every choice**, given the number of crossings and the rational slope. There are $2^n$ different prices on the indicated length-$n$ routes. Exponentially many fit inside a single interval of width $1/5$ on the example board.

A separate question is how many states a machine needs to estimate these prices while reading the route. With slope magnitude $\rho$ and additive charges, the answer for uniform error $\varepsilon$ is

$$
\Theta_\rho(\varepsilon^{-d}),\qquad
d=\min\left(1,\frac{\log 2}{\log(1/\rho)}\right).
$$

Thus a quarter slope gives square-root growth in inverse error. At half slope the growth reaches linear. A physical restriction to fixed crossing poses behaves differently. With any finite list the worst excess travel grows linearly in route length, even when an estimator can predict the price to fixed accuracy forever. These statements concern ideal motion.

## Five crossings

A pin moves along a rail $0\le q\le3$ with two slider coordinates $(x,y)\in[0,4]^2$. Start and finish with both sliders at zero. Take the pin from $q=0$ to $q=3$. For $1<q<2$ the sliders must lie in one of the eight closed openings below. Both faces $q=1,2$ allow free adjustment. Allow continuous simultaneous motion and reversals. The price counts total travel of all three coordinates, including resets. A complete traversal in either direction records a letter. Cancel consecutive equal pairs until the record is reduced.

With $\rho=1/4$ and budget $142/5$, which of these records can you make? They visit the same multiset of openings.

* $A_1 B_0 C_0 D_0 A_0$
* $A_0 B_0 C_0 D_0 A_1$

Only the first works. Alternate forward and backward crossings, using these slider positions in order and holding them through the strip.

$$
(3,15/4),\ (23/16,15/4),\ (23/16,105/64),\
(937/256,105/64),\ (937/256,3415/1024).
$$

The minimum bills are $14507/512$ and $7279/256$ respectively. The difference comes from when the upper choice is used. The optimization below rules out a cheaper second route even with extra reversals.

## The wall

Fix $0<\rho<1$ and set $\alpha=(1-\rho)/3$. Use local coordinates $(u,v)$ in the unit square. For each row make two openings indexed by $b=0,1$.

| Corner | World $(x,y)$ | $a$ | $e$ | $c$ | Boundary $f(u)$ |
| --- | --- | --- | --- | --- | --- |
| A | $(3+u,3+v)$ | $+1$ | $+1$ | $1/3$ | $1/3+\rho(2/3-u)+\alpha b$ |
| B | $(1+v,3+u)$ | $-1$ | $+1$ | $1/3$ | $1/3+\rho(u-1/3)+\alpha b$ |
| C | $(1+u,1+v)$ | $-1$ | $-1$ | $2/3$ | $2/3-\rho(u-1/3)-\alpha b$ |
| D | $(3+v,1+u)$ | $+1$ | $-1$ | $2/3$ | $2/3+\rho(u-2/3)-\alpha b$ |

The opening is $0\le u\le1$ and $0\le a(v-f(u))\le\alpha/2$. The boundary lies in $[\alpha,1-\alpha]$. The two strips at a corner are separated at every common $u$ by $\alpha/2$. Distinct corners have a coordinate gap of at least one. All eight parallelograms are congruent by translations, axis swaps and reflections. Each has area $\alpha/2$.

The prescribed family has $n=4r+1$ visits for $r\ge0$, following $(ABCD)^r A$ with a freely chosen bit $b_i$ at each visit. Index rows cyclically starting at $i=1$ and use the D row for index zero. Every such record is reduced. Other routes through the wall are allowed. The decoding and approximation results use this family only.

## Why the simple forward construction is optimal

By the [convex crossing theorem](../gates/convex_words.md#model-and-test) it suffices to sample one point from each visited parallelogram and minimize Manhattan travel through the samples, including the two reset legs and a rail charge $n+2$. This gives the exact threshold of a contractible component in the full play space.

The first and last legs each cost $6+u_i+v_i$. Consecutive samples cost

$$
2+a_{i+1}(v_{i+1}-u_i)+|v_i-u_{i+1}|.
$$

Indeed, the coordinate that changes corner contributes the first two terms, while the other coordinate measures a mismatch. Since $a_{i+2}=-a_i$, collecting terms gives the whole price

$$
3n+12+2\left[u_1+v_n+\sum_{i=1}^{n-1} H_{a_i}(v_i,u_{i+1})\right],
\quad
H_{+}(s,t)=\max(s,t),\quad H_{-}(s,t)=-\min(s,t).
$$

Let $F_i(u)$ be the minimum of the bracket from visit $i$ onward, omitting $u_1$, with $u_i=u$. The last row A gives $F_n=f_n$. Inductively $F_i$ is affine with slope of sign $-a_{i-1}$ and magnitude in $(0,\rho]$.

To see the induction, fix $v=v_i$. The next local input $t$ minimizes $H_{a_i}(v,t)+F_{i+1}(t)$. The slope of $F_{i+1}$ has sign $-a_i$ and magnitude below one. In either case the expression decreases strictly until $t=v$ and increases strictly afterwards. At this unique minimizer the remaining objective is $a_i v+F_{i+1}(v)$, of slope sign $a_i$. It uniquely selects $v=f_i(u)$. Substitution gives slope magnitude $\rho(1-|F'_{i+1}|)$ and sign $a_i\,\mathrm{sign}(f'_i)=-a_{i-1}$, as required.

Finally $u_1+F_1(u_1)$ is strictly increasing. The unique optimal samples and threshold are therefore

$$
t_0=0,\quad t_i=f_i(t_{i-1}),\quad
(u_i,v_i)=(t_{i-1},t_i),\qquad
T=3n+12+2\sum_{i=1}^n a_i t_i.
$$

Time schedules may differ. The forced samples explain how a sequence of optimal crossings carries information. Arbitrary motion at a higher price need not implement the same recurrence.

## Exact decoding for every rational slope

Write $t_i=c_i+e_i z_i$. Substitution in the four rows gives

$$
z_0=2/3,\quad z_i=\rho z_{i-1}+\alpha b_i,\quad
t_n=1/3+(2/3)\rho^n+\alpha\sum_{i=1}^n b_i\rho^{n-i}.
$$

Set $Q=\sum_i(-1)^{i+1}b_i$. Since $a_i e_i=(-1)^{i+1}$, summing $a_i t_i+\rho a_{i-1}t_{i-1}$ cancels all previous $z$ terms. The $a_i c_i$ terms sum to zero per lap. The final A and initial D leave

$$
T=3n+12+\frac{2}{1+\rho}\left(\frac{1+2\rho}{3}+\alpha Q+\rho t_n\right).
$$

Let $T_0$ be the all-zero price at the same length. Then

$$
R=\frac{(1+\rho)(T-T_0)}{2\alpha}
  =Q+\sum_{i=1}^n b_i\rho^{n-i+1}.
$$

**Injection and decoder.** For $\rho=p/q$ in lowest terms with $0<p<q$, form the integer

$$
Y=q^n R=q^n Q+\sum_{i=1}^n b_i p^{n-i+1} q^{i-1}.
$$

Reducing modulo $q$ leaves $b_1 p^n$. As $p$ is invertible modulo $q$, this uniquely reveals the first bit. Subtract its term, divide by $q$, and repeat with the next lower power of $p$. This recovers all $n$ bits even when the terms of the discounted sum overlap. The same argument on $t_n$ alone, multiplying its weighted digit sum by $q^{n-1}$, gives $2^n$ distinct final slider heights. Any fixed list of crossing poses preserving all these labelled optima must include at least that many final poses across the two A openings.

**Error radius.** The integer $Y$ is divisible by $p+q$. Indeed, substituting $p\equiv-q$ gives $q^n$ times $Q+\sum_i(-1)^i b_i=0$ since $n$ is odd. Hence prices lie on a lattice through $T_0$ of step $2\alpha/q^{n-1}$. Round to this lattice first to tolerate absolute error strictly below $\alpha/q^{n-1}$. If $p=1$ the step is the minimum gap. For $n\ge5$, changing the first two bits from 00 to 11 preserves $Q$ and adds exactly one step. For $n=1$ the two prices differ by one step directly. The midpoint is ambiguous. At $\rho=1/4$ the sharp radius is $4^{-n}$, and if $b_1=1$ the bill has reduced denominator $2^{2n-1}$. In fact the numerator of $4t_1$ is odd, subsequent $4^i t_i$ remain odd by the boundary formulas, and only the last term of $4^n\sum a_i t_i$ is odd.

**An irrational collision.** The rational hypothesis matters. At $\rho=(\sqrt5-1)/2$ the strings 110110000 and 001001000 have $Q=0$ and equal discounted sums. Each block 110 contributes the same as 001 since $\rho^2+\rho=1$. Both the last slider height and the price agree. The state estimate below still applies.

## Even anonymous price measurements detect the difference

At $\rho=1/4$, the price simplifies to $3n+12+(2/5)(2+Q+t_n)$ with $1/4\le t_n\le3/4$. Among the $2^n$ strings, exactly $\binom{n}{(n-1)/2}$ have $Q=0$, by complementing the bits at even positions and counting ones. Their distinct prices lie in an interval of width $1/5$.

Dropping the labels preserves each of these jumps in the number of affordable components. Every new reduced word adds a component without merging earlier ones. Only finitely many words are affordable at any fixed budget because the rail alone costs $n+2$.

This rules out reproducing the count at every budget by a model in which every jump must be an attained sum of a fixed finite list of nonnegative tolls. With $k$ positive tolls and smallest positive toll $h$, there are at most $(1+B/h)^k$ possible sums up to $B$. Free moves add no new sums. The gate has at least $2^n$ jumps by $B=5n+12$, since $|t_i|\le1$. In particular no finite set of fixed detents suffices. See [four trapezoids](../travel/poly_words.md#exact-denominators-and-limits-of-finite-pricing) for an obstruction using denominators even for signed real charges. The [delayed return example](../gates/long_returns.md) addresses how long two different walls can agree.

## A sharp price for finite memory

Fix any real $0<\rho<1$. A deterministic machine reads one letter at a time, paying a fixed charge for each transition and a final charge determined by its last state. Allow an initial charge and arbitrary real tolls. The accumulated price cannot be consulted during the run. Seek absolute error at most $\varepsilon$ on **every** cyclic route above, uniformly over lengths. The machine may behave arbitrarily on other inputs.

**Theorem.** The minimum number of states grows as $\Theta_\rho(\varepsilon^{-d})$ as $\varepsilon\downarrow0$, for the exponent $d$ at the start of this note.

**Upper bounds.** The price formula gives a constant initial charge, per-letter charge $3+2\alpha(-1)^{i+1}b_i/(1+\rho)$ and final charge $2\rho(1/3+z_n)/(1+\rho)$. A phase counter of size four suffices for the signs. The upper bounds use only nonnegative charges.

1. Store the last $m$ bits, retaining shorter strings until full. To estimate $z_n$, run the recurrence on the suffix starting from $1/3$, or from $2/3$ if shorter than $m$. Since all true $z_i$ are in $[0,2/3]$, the price error is at most $2\rho^{m+1}/(3(1+\rho))$. There are fewer than $4\cdot 2^{m+1}$ states. Choosing the least adequate $m$ gives $O_\rho(\varepsilon^{-\log 2/\log(1/\rho)})$.
2. Round $z$ to the nearest multiple of $1/(3M)$ after each update. The interval $[0,2/3]$ stays invariant and contains only $2M+1$ grid points. The error in $z$ is at most $\sum_{j\ge0}\rho^j/(6M)$, so the price error is at most $\rho/(3M(1-\rho^2))$. This gives $O_\rho(1/\varepsilon)$ states.

**Lower bound despite the running price.** Take two records $x,y$ of the same length ending in the same machine state. Their reported price difference cannot change if each is extended by $4k$ zero bits, following the same corners. The change in the true price difference has magnitude

$$
\left|\big[T(x0^{4k})-T(y0^{4k})\big]-[T(x)-T(y)]\right|
= \frac{2\rho}{1+\rho}(1-\rho^{4k})|z_x-z_y|.
$$

The additive parts cancel, including any difference in $Q$. Four approximation errors bound this by $4\varepsilon$. Sending $k$ to infinity shows that one state can hold only values $z$ within distance $D=2(1+\rho)\varepsilon/\rho$ of one another.

* If $\rho<1/2$, choose a common admissible length $n\ge m$, pad the start with zeros and use all $2^m$ suffixes of length $m$. For a pair whose last difference is $j$ positions back, the corresponding digit contributes $\alpha\rho^j$, while all earlier differences total at most $\alpha\rho^{j+1}/(1-\rho)$. The separation is at least $\alpha\rho^{m-1}(1-2\rho)/(1-\rho)$. Take the largest $m$ making this greater than $D$. All suffixes require different states, giving $\Omega_\rho(\varepsilon^{-\log 2/\log(1/\rho)})$.
* If $\rho\ge1/2$, the images of $I=[0,1/3]$ under $z\mapsto\rho z$ and $z\mapsto\rho z+\alpha$ cover $I$. For any $x\in I$, follow inverse choices $n$ times within $I$ and then run those maps forward from $z_0=2/3$. This reaches within $(2/3)\rho^n$ of $x$. Choose one common admissible length so that this error is below $D/2$. Points in $I$ spaced $3D$ apart then yield reachable values more than $D$ apart. They require $\Omega_\rho(1/\varepsilon)$ states.

The transition at $1/2$ comes from the gap closing between the two images of $I$. For example, $\rho=2/3$ still permits exact decoding of every finite bit string even though the limiting set is an interval. The proof concerns deterministic additive machines. A machine with an affine register can update $z$ exactly, provided unbounded precision is available.

## Price estimates versus physical detents

The machine just described can estimate the minimum price to constant absolute accuracy forever. Can a finite list of physical settings actually **achieve** that accuracy? No. The discrepancy can grow linearly even with perfect foresight.

A detent is a fixed pose in one of the openings. Restrict each crossing sample to a detent there. The list of at most $M$ poses is shared by all words. Let $E_M(n)$ be the best possible worst excess price over the $2^n$ cyclic words, optimizing the list as well as each route. For sufficiently large $M$ and admissible $n$,

$$
c_\rho\,n M^{-1/d}-C_\rho\ \le\ E_M(n)\ \le\ C_\rho\,n M^{-1/d}
$$

for positive constants depending only on slope. The upper list works simultaneously at all lengths. The lower bound allows a fresh list for each length. Thus at a quarter slope the worst excess per crossing scales as $M^{-2}$ on long routes.

**Why errors accumulate.** For any sample sequence of price $L$, let $h_i=|v_i-f_i(u_i)|$, $g_0=u_1$ and $g_i=|v_i-u_{i+1}|$ for $i<n$ with $i\ge1$. The slope magnitudes of the optimal suffixes above are between $\rho(1-\rho)$ and $\rho$. At each visit the excess over the optimum for the given input splits into the excess for choosing $v_i$, that for choosing the next input given $v_i$, and the excess of the remaining suffix. The first penalty in the bracket is at least $(1-\rho)h_i$. The second is at least $\rho(1-\rho)g_i$ by the two slopes around the mismatch minimum. At the final visit only $h_n$ occurs. Starting with $u_1$ costs at least $(1-\rho)g_0$. Summing gives

$$
L-T\ge2(1-\rho)\left(\sum_{i=1}^n h_i+\rho\sum_{i=0}^{n-1}g_i\right)
\ge 2(1-\rho)^2\sum_{i=1}^n |v_i-t_i|.
$$

The last step sums $|v_i-t_i|\le h_i+\rho g_{i-1}+\rho|v_{i-1}-t_{i-1}|$ with $v_0=t_0=0$.

**Upper list.** Approximate $z_{i-1}$ by the suffix or grid construction above. For every possible estimate $z$ and slot, include the boundary point at $u=c_{i-1}+e_{i-1}z$. An estimate error $\delta$ moves a sample by at most $(1+\rho)\delta$ in Manhattan distance. Each sample affects two legs. With $O_\rho(\delta^{-d})$ detents this gives excess at most $2n(1+\rho)\delta$, proving the upper bound.

**Lower list bound for separated images.** Pool all local $v$ readings of the detents into a set $S$ of size at most $M$, allowing even those in the wrong slots. For $\rho<1/2$, use independent fair bits and take $m=\lceil\log_2(2M)\rceil$. At each $i\ge m$, conditional on earlier bits, the last $m$ bits yield $2^m$ equally likely $t_i$ values separated by the suffix bound above, say $s$. At most $M$ are within $s/3$ of $S$. The expected distance to $S$ is at least $s/6$, of order $M^{-1/d}$. Omitting the first $m-1$ terms costs a bounded additive amount since $m\rho^{m-1}$ stays bounded.

**Lower list bound for touching or overlapping images.** Fair bits could give a highly uneven distribution. Instead set $\beta=1/\rho\in(1,2]$, choose $x_0$ uniformly on $[0,1)$ and iterate the [greedy base map](https://www.math.uu.nl/publications/preprints/1230.pdf#page=1) for $n$ steps. Write $d_j=\lfloor\beta x_j\rfloor$ and $x_{j+1}=\beta x_j-d_j$. Use its digits backwards, $b_i=d_{n-i}$. The sequence $z_i^*=(\alpha/\rho)x_{n-i}$ follows exactly the desired recurrence, with a different initial value. Thus $|z_i^*-z_i|\le(2/3)\rho^i$.

The densities of all $x_j$ are nonincreasing and uniformly bounded. Indeed, one iteration sends a density $f$ to

$$
\beta^{-1}\left[f(x/\beta)+\mathbf 1_{x<\beta-1}f((x+1)/\beta)\right]
$$

using the second term only where indicated. This preserves monotonicity. As $f(1/\beta)\le\beta$ for a nonincreasing probability density, the new supremum is at most the old one divided by $\beta$, plus one. Starting at density one gives the bound $\beta/(\beta-1)$. Consequently $c_i+e_i z_i^*$ has density bounded by a constant $K_\rho$. The chance of lying within $1/(4K_\rho M)$ of $S$ is at most one half. The expected distance of $t_i$ to $S$ is at least $1/(8K_\rho M)-(2/3)\rho^i$.

In either regime sum the expected distances. Some word does at least as badly as the mean. The travel inequality gives the lower bound for every detent list, even if the player chooses the best detents after seeing the entire word.

## Replay and scope

~~~console
python -B lab/infinite_detents.py --geometry
python -B lab/infinite_detents.py --bits 10000
python -B lab/infinite_detents.py --decode 5 14507/512
python -B lab/infinite_detents.py --rho 2/3 --bits 11001
python -B lab/test_infinite_detents.py
~~~

The [constructor](../../lab/infinite_detents.py) emits rational vertices, optimal samples and their direct travel bill. It implements both finite-memory estimates. The [tests](../../lab/test_infinite_detents.py) compare 11 words across five rational slopes with the independent [convex solver](../../lab/convex_words.py) using the vertices alone. They check every string at lengths 1, 5 and 9 on the quarter-slope board and all 32 length-five strings at each other slope. They also check strict error recovery, midpoint failure, quantization, the continuation test and the irrational collision. A separate dynamic program checks the travel inequality on all four-corner choices per visit for every five-bit record at three slopes. These are finite checks. The proofs above are mathematical arguments. There is no Lean verification, clearance model or hands-on trial here.

Ordered Manhattan tours of convex bodies are established in [Polishchuk and Mitchell](https://www.cccg.ca/proceedings/2005/78.pdf#page=1). The weighted digit term is a discounted sum read in reverse order. [Boker and Henzinger](https://arxiv.org/abs/1401.3957) study automata with discounting built into the valuation. [Monitoring Discounted Sum Properties](https://arxiv.org/pdf/2606.25979#page=13) studies verdicts and the number of affine registers for pending observations. Our cost model counts discrete states with a write-only additive output and compares numeric estimates on every completed route. The exponent coincides with the dimension of the limiting digit set by [Hutchinson's similarity theorem](https://maths-people.anu.edu.au/~john/Assets/Research%20Papers/fractals_self-similarity.pdf#page=18) in the separated regime and interval coverage otherwise. The proposed contribution is the gate realization, decoder and matching additive-state bounds together. Historical priority is unestablished.
