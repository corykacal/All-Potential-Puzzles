# Rational openings with an irrational worst travel rate

Two devices with four labelled openings, integral segment endpoints and unit prices can have **irrational worst discrepancy per crossing**. Every finite word has rational minimum prices. Even repeating an arbitrarily chosen finite route forever gives a rational rate. A single nonperiodic instruction stream approaches the optimum on every long prefix.

## The experiment

Use the [convex crossing rules](../gates/convex_words.md#model-and-test) with a nonnegative outer box, all coordinates initially and finally zero except the rail going from zero to three. Count total variation with unit coefficients. The player may adjust anywhere outside the open strip and must stay in an opening inside it. For each odd reduced word $w$ of length $n$ compare the two **minimum** bills, writing their signed difference as $D(w)=T_P(w)-T_Q(w)$. Define

$$
M_n=\max_{|w|=n}|D(w)|,\qquad
\theta=\frac{\log 2}{\log 6}.
$$

**Theorem.** The construction below has
$$
\sup_{n\ \mathrm{odd}}\frac{M_n}{n}
=\lim_{n\ \mathrm{odd}\to\infty}\frac{M_n}{n}
=28+\frac{2\theta}{3}.
$$
No finite word or eventually periodic reduced stream attains this rate. The same assertions hold with denominator $n+2$. A second version has the exact rational profile $M_n=28n-12$ and still has no maximizing periodic stream.

## Construction

Take phases $p$ modulo three. At each occurrence the local parameter is chosen afresh. The following table defines four labels and the maps used by device Q.

| Label | Phase | Range of $x$ | $f(x)$ |
|---|---|---|---|
| X | 0 | $[1,3]$ | $2x$ |
| Y | 0 | $[3,6]$ | $x/3$ |
| T | 1 | $[1,6]$ | $x$ |
| U | 2 | $[1,6]$ | $x$ |

* **P** has three handles indexed by phase. At phase $p$ set handle $p-1$ to 20, handle $p$ to any $t\in[0,20]$ and handle $p+1$ to zero.
* **Q** has three pairs of handles. Write $b(x)=(x,6-x)$. At phase $p$ put $b(x)$ on pair $p-1$, $b(f(x))$ on pair $p$ and zeros on pair $p+1$.
* Each device also has four private handles. Set the one for the current label to one and all others to zero. In P only, use **two** instead of one for Y. The second version omits this increase.

Each opening is the segment between its parameter endpoints. A box of side 21 suffices. Private handles separate the openings and contribute $2n$ to each bill, with a further $2N_Y$ to P in the first version, where $N_Y$ counts visits to Y. Rail charges cancel.

**A route to try.** Start with $x=1$. At phase zero use X if $x<3$ and Y otherwise. Follow with T and U. Pass the output of each row to the next input. The first three triples are XTU, XTU, YTU. At nine crossings Q uses $1,2,2,2,4,4,4,4/3,4/3$ as inputs. The price difference is $242$. The rule runs forever within the table.

## The cost of reversing direction

In the phase string let $r$ count steps that keep the same phase. Mark all other steps $+$ or $-$ for forward or backward modulo three. Let $v$ count consecutive $-,+$ pairs, with no intervening step. For Q take an optimal tuple. On an edge between different phases, oriented from $p$ to $p+1$ regardless of traversal direction, put $e=|f(x_p)-x_{p+1}|$ using the **two local occurrences**. Let $E$ sum these errors.

For P, taking every $t=0$ gives main handle cost $40(n-r)$ including resets. The cost of a forward edge is $40-t+t'$ and a backward edge costs $40+t-t'$. Setting $t=20$ at each $-,+$ center saves 40 apiece. Such centers cannot be adjacent. For Q each reset costs 12 and each different-phase edge costs $12+2e$, with all other contributions nonnegative. Therefore
$$
D(w)\le28n-12-28r-40v-2E+2N_Y. \tag{1}
$$
The reverse difference is at most $24n$ since every main Q pose has coordinate sum 12. On a wholly forward route following the map exactly, (1) is equality. In P the edge terms telescope and adding both resets leaves $40n+2t_{\rm last}$, minimized at $t_{\rm last}=0$. In Q every error vanishes.

## Why a different word cannot do better

Cut the phase string into disjoint monotone segments. First cut at the $r$ equal-phase steps. In each remaining run, mark the second edge of each pair of successive steps with opposite directions. Cut all marked edges at once. There is at most one more $+,-$ change than $-,+$ in each run. Thus at most $2r+2v+2$ segments suffice, counting singletons.

Read each segment forward, reversing it if necessary. With length $l$, let $m$ count its phase-zero letters and $y$ its Y letters. The sum of its log output-to-input ratios equals
$$
(m\theta-y)\log 6.
$$
It telescopes up to internal errors. The two end readings lie in $[1,6]$ and log is 1-Lipschitz there, so the absolute sum is at most $\log 6$ plus the segment's internal $e$ sum. Since $|m-l/3|\le2/3$, summing gives
$$
|N_Y-\theta n/3|\le 2(2r+2v+2)+E/\log 6.
$$
Write $L=28+2\theta/3$. Substituting in (1) yields $D(w)\le Ln-4$ since $2/\log 6<2$. The reverse bound $24n$ is smaller still. The prescribed forward stream uses one segment with $E=0$, giving $D(w)\ge Ln-16$ for every prefix. This proves both rate formulas. A rational $\theta=a/b$ would imply $2^b=6^a$, impossible by unique factorization.

**Which streams attain the limit?** A sequence of longer and longer words approaches the optimal absolute rate exactly when $r+v+E=o(n)$. Indeed the upper bound keeps strict deductions $20r+32v+(2-2/\log 6)E$ from $Ln-4$. Conversely, with $s$ monotone segments, P costs at least $40(n-s)-20s$ on the main handles by telescoping within each segment. Q costs at most $12n+12+2E+12r$ there. Thus sublinear defects suffice, and the letter frequencies are forced. The Y proportion tends to $\theta/3$, X to $(1-\theta)/3$, T and U to $1/3$ each.

In the second version delete $2N_Y$ from (1). The prescribed stream reaches $28n-12$. The reverse bound suffices for $n\ge3$. At $n=1$ the main bills are always 40 and 24, so the formula holds there too. The same characterization of optimal streams follows directly from (1) without the Y term and the same two lower and upper estimates.

## Periodic prices

For any bounded rational convex polytope gates with rational rates, fix a cyclically reduced period of length $d$. Its limiting price per letter is the rail rate plus
$$
\frac1d\min_{x_i\in C_{w_i}}\sum_{i=1}^{d}\operatorname{dist}(x_i,x_{i+1}),\qquad x_{d+1}=x_1.
$$
Indeed, close $k$ copies into a circle by replacing the two resets with one edge. This changes the minimum by at most twice the maximum distance to reset. Averaging the poses at each position over all copies stays feasible and cannot raise the average cyclic travel by convexity. Repetition gives equality in the reverse direction. A fixed initial word or an incomplete last period changes cost by a bounded amount, so taking only odd prefixes gives the same rate. The displayed minimum is a rational linear program. Thus periodic rates are rational, ruling them out in the first version.

For the second version the same circle argument rules out even a periodic rate of **28**. A same-phase step or a $-,+$ change on the circle gives a strict penalty in (1) per period. With neither, the circle runs uniformly forward or uniformly backward. Reverse the latter. To attain 28 all the errors must vanish in an optimal circular Q tuple. Its positive reading must return to itself, requiring $2^{N_X}=3^{N_Y}$ with $N_X+N_Y>0$. This is impossible.

**Solid openings.** The [simplex extension](../gates/orbit_gate.md#giving-every-opening-interior) preserves every difference with integral vertices. Increase every active private coordinate by one on both devices, adding the same $2n$ to both bills. In each segment reserve one coordinate varying along it. At one endpoint $a$ add vertices $a+2e_{\rm private}+e_j$ for every unreserved coordinate $j$. The new differences are independent on the unreserved coordinates, while the old segment has a nonzero reserved component. Other openings have at most one in this private coordinate. Projecting weight $s$ on these new vertices back to $a$ removes a private increase $2s$ and a perturbation of norm at most $s$. Along an edge the two private increases add in travel before perturbation, since the opposite original poses have zero there. This also holds at reset. Positive added mass strictly increases total travel. The resulting full-dimensional integral simplexes use seven and ten handles respectively.

## One shape for all openings

The same **single** full-dimensional integral simplex can serve both devices and both rates by translation. This variant preserves every price difference, including single crossings. Adapt the [common simplex construction](../universal/congruent_orbit.md#building-the-common-simplex) as follows.

Use 22 coordinates. Pad P's three main coordinates by zeros to the six used by Q. Give each of the eight device-label pairs $i$ its own private coordinate $p_i$ and auxiliary coordinate $a_i$. In a prototype $v_i$ keep the six main values as before. Let $s$ be the local parameter minus its lower endpoint. Let $b_i=8$ for P and zero for Q. Put $30-b_i-s$ on $p_i$, $s$ on $a_i$ and zero on the other private and auxiliary coordinates. Thus $\|v_i\|_1\le70$ and $30-b_i-s\ge2$.

Let $J$ be the indicator vector of all private coordinates and $B=512$. For each prototype endpoint form
$$
w_i=v_i+B(J-e_{p_i}).
$$
Take the average $q$ of the lower endpoints of the P prototypes for T and U **after** this lift. It is integral since both consist entirely of even entries. Use as common simplex the hull of all 16 lifted endpoints and seven extra vertices $q+e_j$, one for each main coordinate and one on the last private coordinate. For opening $i$ translate it by $(2B+b_i+\epsilon_i)e_{p_i}$, where only P's Y has $\epsilon_i=1$ in the first version. All other $\epsilon_i$ vanish, and all are zero in the second version. A nonnegative box of side 1600 suffices.

The 16 endpoints are affinely independent when projected onto the eight auxiliary coordinates and the first seven private ones. The auxiliary coordinates force each upper endpoint's coefficient in an affine dependence to vanish. The seven private coordinates then kill seven lower coefficients via the nonzero factors $30-b_i-B$, and the coefficient sum kills the last. The seven extra vertices project to the same point as $q$ and complete the independent directions. The translated shapes are disjoint since each one's own private reading exceeds $2B$ while the others have at most $B+1$ there.

Restricting each visit to its own segment adds $58n+2B(n+8)$ to the original bill in either device. The private and auxiliary mass totals $30+\epsilon_i$ per visit before the common offsets, with disjoint supports for consecutive labels. The offsets add $2B$ per internal edge and $9B$ per reset.

To see why optimizers stay on the segments for $n\ge2$, flatten the seven extra vertices to $q$ in each mixture and expand $q$. Let $z$ be the resulting weight of prototypes other than the visit's own. Flattening costs at most $2z$ in displacement because at least half of $q$ is foreign. Compare to the normalized own-segment mixture, using either endpoint if all weight is foreign. Mixing the $v_i$ changes the pose by at most $140z$. The remaining change in the $B$ offsets increases the visit's own private value by $Bz$ and decreases others by nonnegative amounts totaling $Bz$. This preserves reset norms and increases travel across an edge of distinct labels by at least $B$ times the sum of their foreign weights. Every visit has an internal edge, while all other changes can save at most $2(140+2)z$ per visit. Hence any positive foreign weight is strictly worse. For a singleton all translations change the minimum only through the sum of their entries. The deliberate $b_i$ shift therefore yields $2(8+\epsilon_i)$ for the P minus Q difference, exactly the original singleton bill difference.

## Prior results and scope

* The arithmetic mechanism comes from the Kari–Culik tilings. [Siefken, Proposition 7](https://arxiv.org/pdf/1410.1572#page=8) gives the conjugacy to rotation by $\theta$ on the circle. Our input interval is scaled by three, with both branches allowed at the shared endpoint. The additional argument prices arbitrary turns, same-phase steps and inaccurate transfers in a reversible mechanism.
* [Sellke, §3.1](https://arxiv.org/pdf/1905.11968#page=5) studies the offline work function of convex requests in an online chasing problem. Here we compare the offline optima of two devices. [Colcombet and Daviaud, Theorem 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol020-stacs2013/LIPIcs.STACS.2013.574/LIPIcs.STACS.2013.574.pdf#page=2) give multiplicative approximate comparison for finite distance automata. A [rational polytope gate](poly_words.md#exact-denominators-and-limits-of-finite-pricing) can already exceed finite min-plus representation.
* On the shift forbidding equal neighbors, extending the signed bill difference to prefixes of **both** parities gives an almost additive potential. Joining blocks saves at most twice the reset radius per device on handles, plus the fixed rail overhead. The potential is constant on each cylinder of the given length. [Cuneo, Theorem 1.2](https://arxiv.org/pdf/1909.08643#page=2) gives an equivalent continuous additive potential up to uniform sublinear error. [Holanda and Santana, Theorem 5](https://arxiv.org/pdf/2307.11322#page=4) already equate sublinear uniform growth with bounded differences in this setting. Numerical constants and effective finite tests require additional input.
* In joint spectral radius theory, [Hare, Morris, Sidorov and Theys, Theorem 1.1](https://arxiv.org/pdf/1006.2117#page=2) give an explicit matrix family where no periodic product attains maximal growth. The operation here is subtraction of two minimum travel bills. The example makes no assertion about the finiteness property for rational matrices.

Run `python -B lab/test_rate_prior.py --full` for [exact checks](../../lab/test_rate_prior.py). They include all seven-visit phase patterns, direct travel through 1,001 visits and independent rational optimization of the nine-crossing example and a failed eleven-crossing attempt. The construction is a mathematical example. Enforcing it mechanically and testing physical tolerances remain open.
