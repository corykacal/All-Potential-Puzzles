# How fast does the number of affordable routes grow?

Count connected components of the space of successful plays at travel budget $B$, forgetting every route name. For three or more separate convex openings and one meter, the count is within constant factors of $e^{hB}$. **For rational polytopes we can approximate $h$ to any prescribed error. No algorithm always decides whether two such rates are equal. Three openings and nine handles suffice, even with unit prices.** One or two openings always give rate zero.

A constructive distinction matters here. A fixed charge for picking up the puzzle can change the entire sequence of counts without changing $h$. A one-sided saving that grows without bound forces a strict rate gap. In the latter case **the counts differ at every sufficiently large integer budget**, with an exponentially growing ratio.

Several simultaneous meters also have a well-defined rate. It equals the worst rate over convex blends of their charges. Choosing just one meter at a time can miss an exponential loss.

## A small puzzle with a measurable difference

Use unit prices on three handles and the rail. Start and reset at zero. Both devices have point openings $A=(1,0,0)$ and $B=(0,1,0)$. Change just the third opening.

| Device | Opening C | Minimum bill for ACB | Growth rate in nats per budget unit |
|---|---|---:|---:|
| Point | $(1,1,0)$ | 9 | $[0.302479521,0.302479522]$ |
| Segment | $(x,1-x,1)$ for $0\le x\le1$ | 11 | $[0.265495630,0.265495631]$ |

**Every route using at most two labels has the same bill on both devices.** The reset distance to C is always two. Either neighbor can approach the segment within one unit by choosing the appropriate endpoint. But crossing C between A and B costs four in combined approach and departure, regardless of where along the segment one crosses. The point costs two. The extra bill is exactly two per occurrence of ACB or BCA, since C visits are isolated and the other poses are fixed. The two endpoints alone therefore give an exact finite pricing grid for this segment.

An independent calculation deletes C visits temporarily. Between consecutive retained letters there are three choices. Switch directly for cost three, revisit the same letter via C for four, or switch via C for $4+2i$ with $i=0,1$ respectively. The costs include one rail unit per new letter. Initial and final adjustments, including optional outer C visits, are bounded. Put $z=e^{-h}$. Summing over the number of retained letters gives a geometric series whose convergence boundary satisfies

$$
z^3+z^4+z^{4+2i}=1.
$$

The growth argument below justifies counting both parities to locate this boundary.

~~~console
python -B lab/price_entropy.py --bits 38
python -B lab/price_entropy.py --block 2
python -B lab/test_price_entropy.py
~~~

## From one meter to exponential counts

Use the [convex crossing model](../gates/convex_words.md#model-and-test). There are $k$ pairwise disjoint nonempty compact convex openings in a compact convex handle region containing zero. Move the rail from zero to three, starting and ending with handles at zero. For rail positions strictly between one and two the handles must lie in an opening. Charge total variation with positive rail price $P$ and positive handle prices defining a weighted Manhattan distance $d$. Arbitrary pauses, turns and simultaneous adjustments are allowed.

At budget $B$ write $N(B)$ for the number of components. The [continuous reduction](../gates/convex_words.md#reduction-to-the-convex-table) gives one contractible component per affordable odd reduced word. A reduced word has unequal neighbors. For bookkeeping allow both parities and put

$$
G(w)=nP+\min_{x_i\in C_{w_i}}\sum_{i=0}^n d(x_i,x_{i+1}),\quad
x_0=x_{n+1}=0,\qquad n=|w|.
$$

The empty word costs zero in this convention. A complete route costs $T(w)=G(w)+2P$. For $k=1$ there is eventually one component. For $k=2$ there are two alternating choices per odd length, giving linear growth.

Take $k\ge3$. Let $R$ bound the reset distance on every opening, $K=2R$ and $U=P+K$. Inserting a reset between legal consecutive blocks costs at most $K$. Dropping the final letter and using the triangle inequality saves at least $P$. Thus

$$
G(u)+G(v)-K\le G(uv)\le G(u)+G(v),\qquad
P\le G(ua)-G(u)\le U.
$$

Let $Z_n(t)=\sum_{|w|=n}\exp(-tG(w))$ over reduced words, $Z_0=1$, for $t\ge0$. For $n,m\ge1$,

$$
\frac{e^{-tK}}{k-1} Z_n Z_m\le Z_{n+m}\le e^{tK}Z_n Z_m.
$$

Indeed, insert one deterministic letter avoiding both neighboring letters. This gives distinct length $n+m+1$ words at extra cost at most $U$, while $Z_{n+m+1}\le(k-1)e^{-tP} Z_{n+m}$. The upper bound follows by cutting.

Consequently $p(t)=\lim_n n^{-1}\log Z_n(t)$ exists by subadditivity after adding $tK$ to the logarithms. Iterating the two bounds gives

$$
\frac{\log Z_n(t)-tK-\log(k-1)}{n}\le p(t)\le
\frac{\log Z_n(t)+tK}{n}.
$$

All secant slopes lie between $-U$ and $-P$. Since $p(0)=\log(k-1)$ there is a unique root $h$, in $[\log(k-1)/U,\log(k-1)/P]$. At the root, all $Z_n$ lie between $e^{-hK}$ and $(k-1)e^{hK}$.

**Counting at a budget.** For $x=B-2P\ge0$ take the finite frontier of first prefixes $v$ with $G(v)>x$. Their bills lie in $(x,x+U]$. The sum of $e^{-hG(v)}$ on the frontier is bounded above and below by positive constants independent of $x$. To see this, choose $n$ larger than every frontier depth plus one. Split the length-$n$ words by their unique frontier prefix. The contribution of $v$ is at most $e^{hK-hG(v)}Z_{n-|v|}(h)$. A bridging letter followed by an arbitrary tail gives at least $e^{-hU-hG(v)}Z_{n-|v|-1}(h)$. Use the uniform bounds on all the $Z$ terms.

The frontier therefore has size $\Theta(e^{hx})$. If $I$ counts nonempty affordable prefixes of both parities, the tree has $k+(k-2)I$ frontier vertices by counting children. Every nonempty even prefix has an odd parent, so $N(B)\le I\le kN(B)$. This proves

$$
N(B)=\Theta(e^{hB}),\qquad h=\lim_{B\to\infty}B^{-1}\log N(B).
$$

Integer budgets give the same limit. Also $\sum_n Z_n(t)$ converges exactly for $t>h$ by the pressure bounds.

## When one-sided savings force a strict rate gap

Let E and C use the same $k\ge3$ labels. Suppose $\Delta=G_E-G_C\ge-M$ on all reduced words for some $M\ge0$. It suffices to know a lower bound on the complete bill differences. Subtract the two fixed rail overheads and extend any even word by one letter, at extra expense at most $U_E$ on E.

**Claim.** $h_C\ge h_E$, with equality precisely when $\Delta$ is also bounded above. A single word $w$ with $d_*=\Delta(w)-2K_E-M>0$ certifies the quantitative lower bound

$$
h_C-h_E\ \ge\
\frac{h_E d_*}{L U_C}
\frac{\exp[-h_E(L(U_E-P_E)+2K_E)]}{k(k-1)^{L-1}},
\qquad L=|w|+2.
$$

The weak inequality and the bounded case follow by comparing the partition sums. For the strict case cut a length-$n$ word into $\lfloor n/L\rfloor$ aligned slots of length $L$ and a remainder. A hit means the slot has $w$ in the middle with one flanking letter on each side. With $j$ hits, cut out the $j$ central copies. Apply the lower concatenation bound on E and the upper bound on C to these copies and the $j+1$ gaps. This gives $\Delta\ge jd_*-M$.

Give words weight $e^{-tG_E}/Z_n^E(t)$. Given the letters outside one slot, some hitting filling is possible by the two available bridges. Replacing any filling by this one increases $G_E$ by at most $L(U_E-P_E)+2K_E$, by cutting twice. There are at most $k(k-1)^{L-1}$ fillings. Thus every slot has conditional hit probability at least the second fraction in the display with $t$ in place of $h_E$. Call it $\epsilon(t)$. Independence is unnecessary. Jensen's inequality gives

$$
\log Z_n^C(t)-\log Z_n^E(t)
=\log\mathbb E_E e^{t\Delta}
\ge t\big(d_*\epsilon(t)\lfloor n/L\rfloor-M\big).
$$

Divide by $n$, take the limit at $t=h_E$, and use the slope bound for C. This proves the claim.

**Most affordable words see the change.** For large $B$, all but an exponentially small fraction of the E components save at least $cB$ on C for some $c>0$. To check this, take $t=h_E$, $\epsilon=\epsilon(t)$ and $r=\lfloor n/L\rfloor$. Successively conditioning on all letters outside one slot gives $\mathbb E_E e^{-j}\le(1-\epsilon(1-e^{-1}))^r$. Hence $\Pr_E(j\le\epsilon r/2)\le\exp[-\epsilon(1/2-e^{-1})r]$. For $B/(2U_E)\le n\le B/P_E$, each affordable word has weight at least a constant times $e^{-h_E B}$. Sum over these $O(B)$ lengths and divide by $N_E(B)$. All shorter words already fit by budget $B/2+2P_E$. Outside these exceptional sets the lower bound $jd_*-M$ grows at least linearly, even after restoring the fixed rail overheads.

**Arbitrarily many labels can be essential.** For every odd $k\ge3$, the [parity boxes](../spaces/window_parity.md#packing-many-levels-on-one-slider) agree on every route omitting even one label. Between consecutive zeros only a gap containing all $k-1$ other labels changes the bill. It costs two more on the odd side. Repeating such gaps makes the saving unbounded. So all proper subalphabets together can miss a strict rate difference for full-dimensional boxes with positive widths.

## Exact comparison is undecidable

**Three openings, variable dimension.** Use the [two-passage counter construction](../gates/two_passages.md#reading-the-halt) and its [third opening](third_passage.md). Within a device the three full-dimensional rational polytopes are congruent. All prices are one. The source problem is [two-counter machine halting, Dudenhefner, Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=4).

The crucial feature is additivity across visits to the new opening R. For a word containing old letters, its handle bill is a common constant plus the sum of the old reset-to-reset handle bills of its nonempty alternating runs. The exception R alone has the old singleton A bill. With no halt, even as well as odd run bills agree by the common orbit. With a halt the tightened device never saves, and some odd run $u$ has strictly higher bill. Repeating $u$ with a single R between copies keeps odd length and multiplies this difference by the number of copies. The claim above therefore turns halting into a strict drop of $h$. This proves undecidability, with the minimum possible number of labels.

There is also a direct formula. Write $H(u)$ for an old alternating run's minimum handle bill including its own resets, and let $F(t)=\sum_u e^{-t(|u|+H(u))}$ over nonempty runs of both parities. Then

$$
e^{-h}F(h)=1.
$$

Indeed each further run costs its own price and one separating R. The fixed translation, optional endpoint R visits and R alone leave the convergence threshold unchanged. The series defining $F(t)$ is bounded above by $2/(e^t-1)$ for $t>0$, and tends to infinity at zero. A single strict run increase reduces the left hand side at the old root.

**Three openings, nine handles.** Substitute the [four-channel encoding](../gates/two_prior.md#four-positive-channels) for the counter construction. Its nonhalting case gives identical orbits, hence identical even and odd run prices by the same folding proof. A halt forces a strict odd run increase. The reset uses the same coordinatewise maximum $(3,\ldots,3,2)$ of the unshifted A, requiring no new handles. In this family the wall slopes are fixed, one rational bound encodes the input, and every opening gets the same extra restriction in its local coordinates. This is a bound on dimension, without a minimality claim.

**Five openings, one fixed simplex.** Alternatively use the [orbit comparison](../gates/orbit_gate.md#equivalence-and-integer-budgets) with [five translations of one fixed rational simplex in 174 handles](../universal/congruent_orbit.md#consequences-and-exact-checks), based on [Rote, Theorem 1d](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf#page=3). The alternative test setting never costs more. An accepted input admits repeated successful tests with unbounded total savings. With no accepted input every bill agrees. Translation into congruent openings adds identical length-dependent charges, preserving these premises. Thus even a fixed displacement of one opening in this family has undecidable strict rate effect.

**Four openings, one fixed simplex.** The [four-opening decoder](../gates/orbit_review.md#which-contacts-can-save-travel) improves this to 65 handles. Every successful test can be repeated with B between copies. The inserted B has no outgoing dependency, so the next copy starts afresh and every test still saves in the same direction. The [common simplex lift](../gates/orbit_review.md#why-four-translations-suffice) again preserves the price differences.

In all these reductions inequality is detectable by sufficiently accurate approximations. There can be no computable positive lower bound on nonzero gaps in terms of binary input length. Such a bound would turn the approximations into a decision algorithm.

## Several meters with a shared trajectory

Give meter $j$ cap $b_jB$ with $b_j>0$. Divide its positive rail and slider prices by $b_j$ so all caps now equal $B$. Require **one trajectory** satisfying every cap. For a probability vector $\lambda$ over meters, blend the normalized rail and slider coefficients linearly and write $h(\lambda)$ for the resulting one-meter rate. Minimize travel **after** blending.

**Theorem.** For the joint count $N_*(B)$,

$$
\lim_{B\to\infty} B^{-1}\log N_*(B)=\min_\lambda h(\lambda).
$$

Every joint solution satisfies each blended cap, giving the upper bound. Here is a matching construction. Take $k\ge3$, since smaller alphabets give zero directly. Let $P_*>0$ be the smallest normalized rail charge and $U_*$ the largest normalized $P_j+2R_j$.

For a fixed block length $n$, a reduced word $w$ and a feasible tuple $x$ of its visit positions, let $g(w,x)$ be its vector of normalized charges including both handle resets and excluding the two outer rail units. Write

$$
G_\lambda(w)=\min_x\lambda\cdot g(w,x),\qquad
Z_n^\lambda(t)=\sum_{|w|=n} e^{-tG_\lambda(w)}.
$$

For each word let $D_w$ be the convex hull of possible vectors $g(w,x)$. Every point in $D_w$ dominates a realizable vector by averaging the tuples, using convexity of the openings and distances. Choose probabilities $p_w$ over the words and vectors $y_w\in p_w D_w$. This joint domain is compact convex, including $y_w=0$ at zero mass. Put $H(p)=-\sum p_w\log p_w$ and $a=\max_j\sum_w y_{w,j}$. Then

$$
\max_{p,y}\left(H(p)-ta\right)
=\min_\lambda \log Z_n^\lambda(t).
$$

Indeed write $-ta$ as the minimum of $-t\lambda\cdot\sum_w y_w$ and apply [Sion's minimax theorem, 3.4](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf#page=5) to the continuous concave-linear payoff. For fixed $\lambda$, minimize each blended block charge separately. The maximizing probabilities are proportional to $e^{-tG_\lambda(w)}$, by nonnegativity of relative entropy.

Take any $0<t<\min_\lambda h(\lambda)$. The slopes and finite pressure bounds above give
$\log Z_n^\lambda(t)\ge nP_*(\min_\lambda h(\lambda)-t)-tU_*$ uniformly. Choose $n$ so the right side exceeds $tU_*$. The minimax identity gives $H(p)>t(a+U_*)$. For each positive-mass word choose one tuple with charges at most $y_w/p_w$. Approximate the proportions by rational ones while retaining the strict inequality with the actual maximum average cost $a'$.

Form all orderings of $m$ such blocks in those proportions for $m$ a multiple of a common denominator. Insert one legal bridging letter between consecutive blocks. The fixed offsets recover the ordering. If necessary append one letter to get odd length. The independent block choices and bridges give cost at most $m(a'+U_*)+2U_*$ on each meter by the triangle inequality. The multinomial count has log $mH(p')+o(m)$ for the rounded proportions $p'$. Taking the largest admissible multiple for each $B$ gives liminf at least $t$. This proves the theorem.

**Two individually identical readings, exponential joint loss.** Take three labels with disjoint triples of handle coordinates. Each meter charges one on the rail. On every triple the prices are $(1,1,3)$ and $(1,3,1)$. All coordinates outside the current label's triple are zero. One device uses the first unit vector of its triple. The other uses the segment joining the second and third unit vectors.

Successive supports are disjoint, so each visit contributes twice its weighted norm. For either meter alone both devices charge $3n+2$ on **every** word. Under simultaneous caps the first still charges $3n+2$. On the second the equally blended meter forces $5n+2$, attained on both by choosing midpoints. The joint rates are $\log(2)/3$ and $\log(2)/5$. Thus even the complete named minima of each separate meter can miss the effect.

## Computing bounds

The pressure inequalities give an algorithm whenever the block minima can be approximated effectively and suitable bounds on $P$ and $R$ are known. This includes rational polytopes with rational charges by linear programming. Compactness alone does not specify an effective input. On the root search interval the pressure uncertainty from truncation is $O(1/n)$ uniformly. Bisect using interval arithmetic. When a sign is ambiguous, divide an upper bound on $|p(t)|$ by $P$ to bound the distance to the root, refining precision and block length as needed.

For several meters the same proof is uniform. Each normalized cost of a fixed tuple is at most $nU_*$, so changing $\lambda$ by $\delta$ in the sum norm changes $G_\lambda(w)$ by at most $nU_*\delta$. At a fixed $t$ this changes pressure by at most $tU_*\delta$. Thus $h(\lambda)$ is Lipschitz with constant $U_*\log(k-1)/P_*^2$, establishing existence of the minimum and giving a finite mesh algorithm.

### Two scalar certificates

The [checker](../../lab/price_entropy.py) supports two methods.

* **Finite residuals.** Supply an exact pricing machine, for example from [signed openings](signed_gates.md). Use the reachable graph of [anonymous counts](residual_counts.md#a-finite-budget-test-for-arbitrary-finite-machines). Every word has a single path and every state can reach an accepting state. The bounded initial charges do not change the convergence threshold. For such rational machines even exact equality of rates is decidable. Clear denominators by a common $D$ and form the rational birth series from the graph with terms $z^{DT(w)}$. For $k\ge3$ its first positive pole is $e^{-h/D}$ since the series diverges there and converges below. Compare these algebraic roots by polynomial gcd and real root isolation.
* **Arbitrary rational hulls in the nonnegative orthant.** Give a one-meter [Gate](../../lab/convex_words.py) and length $n$. Each directed edge takes the previous letter $i$ to the final letter $b$ of a length-$n$ block $w$ whose first letter $a$ differs from $i$. Let $\ell_j,r_j$ be the minimum and maximum reset distances at vertices of opening $j$. Nonnegativity makes these bounds exact on the hull. For the internal block bill, with $n$ rail units and no resets, use
$$
\left[\max(nP,G(w)-r_a-r_b),\ G(w)-\ell_a-\ell_b\right].
$$
  Every tuple costs at least the lower endpoint. A reset-optimal tuple costs at most the upper endpoint internally. Add bounds on the seam from $i$ to $a$, using distance between enclosing coordinate boxes below and maximum vertex-pair distance above. The resulting two graphs bound the rate in reverse cost order.

For the second method, a path of $m$ blocks counts each length-$mn$ word $k-1$ times by a fictitious initial letter. The initial seam and the two missing resets affect the bounds by at most a constant independent of $m$. All true seams obey their bounds simultaneously, and the upper construction picks a separate reset-optimal tuple in every block. At each block the width is at most $4R$ including its seam. Hence the two pressures per letter differ by at most $4Rt/n$. The graphs are exact on points, and the rate brackets converge as $n$ increases. A particular next block size need not improve the bracket.

For either graph let $D$ clear its rational edge denominators. Form the nonnegative matrix $M(z)$ by summing $z^{Dc}$ for each edge of cost $c$ with its multiplicity. The graph series converges when $\rho(M)<1$. For $z>0$ every state contributes, so convergence is equivalent to convergence of the sum of all matrix powers. Test this by solving $(I-M)u=\mathbf1$. A convergent geometric series supplies a positive solution. Conversely such a solution gives $Mu<u$ and a strict contraction in the sup norm weighted by $u$. Singular systems therefore fail the test.

The program bisects in $z$ with exact fractions and encloses $-D\log z$ by a power series with geometric tail bound. The bits option controls each spectral root's contribution to rate uncertainty. The block approximation has additional geometric uncertainty. Large denominators, many states or long blocks can all be expensive. The code implements scalar bounds, leaving the meter mesh and exact pole comparison as mathematical algorithms.

## Prior results and limits

[Shannon, Theorem 1](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf#page=4) gives the classical finite-state variable-duration channel calculation. Here the total cost can require optimizing continuous choices over the entire word. The bounded error on joining two words makes the bill a quasimorphism on a mixing shift for $k\ge3$. [Cantrell, Carrasco, Corso and Rodríguez-Hertz, Theorems 2.2 and 2.3](https://arxiv.org/pdf/2610.26778#page=9) provide general pressure rigidity and exponential deviation estimates in that setting. The explicit slot bound above gives a direct finite-word certificate and handles the odd-length convention. The [worst discrepancy examples](rate_prior.md) concern extremal routes. The count here weights all affordable components equally.

The [tests](../../lab/test_price_entropy.py) check the through-trip surcharge through seven letters, continuous three-letter minima by exact linear programming, independent spectral equations, price rescaling, block bounds and opposing meter choices. The reductions and multimeter limit are mathematical arguments. No Lean verification of this growth theorem, physical tolerances or player trials are claimed.
