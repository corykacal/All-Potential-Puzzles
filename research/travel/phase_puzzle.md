# Three sliders, an integer budget and an irrational phase

A player chooses one of two openings at each turn. In the short challenge only **up, down, up** succeeds. On another dial setting, wins and losses alternate for the first sixteen challenges. The seventeenth breaks the pattern.

The board has eight full-dimensional polyhedral openings in three slider coordinates. A single parameter $\kappa$ sets the slopes of six of them. Every rational setting in the stated range gives a sequence of yes/no answers that **no finite-state machine can predict**, even with real additive tolls and a final budget check. At certain irrational settings a finite exact machine suffices.

Two rational dials can agree on **every integer budget and every permitted sequence** up to any specified length, then disagree on about $49.4\%$ of the longer challenges at a fixed budget rule. The disagreement remains positive with bounded whole-run measurement error.

## The five-crossing game

Slide a pin from rail position 0 to 3. Its three handles start and finish at zero and stay in $[0,15]^3$. For $1<q<2$ the handles must fit in an opening. At either face and elsewhere outside the strip adjust them freely. Pay one unit per unit of travel of the pin or any handle, counting both directions. Allow pauses, reversals and simultaneous motion. A complete traversal records the opening. Cancel adjacent equal pairs until none remain.

1. Set $\kappa=2$. Start through S. Then take three turns, choosing U or D at each. Take the turn openings in phases 1, 2, 0 in that order. Finish through F.
2. Alternate forward and backward crossings. Return the three handles to zero after passing the strip.
3. Finish with at most **88** travel units. Which three choices do you need?

For understanding the challenge, imagine carrying a number between 1 and 6. Start with 2. U doubles the number and D divides it by three. Stay in range and aim to finish with 3. You may pay to adjust the number between steps. Only $2/5$ unit is available for all adjustments combined. The slot design below makes this simpler rule exact for determining the cheapest play.

**Solution.** Double 2 to get 4. Divide by three. Pay $1/6$ to raise $4/3$ to $3/2$, then double to 3. Here are actual slider readings. Adjust at the strip faces and hold the readings through each crossing.

| Slot | Slider 0 | Slider 1 | Slider 2 |
| --- | ---: | ---: | ---: |
| S | 2 | $143/20$ | 2 |
| U in phase 1 | 2 | 4 | 11 |
| D in phase 2 | $32/3$ | 4 | $4/3$ |
| U in phase 0 | 3 | $41/4$ | $3/2$ |
| F | 3 | 3 | $133/20$ |

This costs $2633/30$. A first D or last D costs at least one adjustment unit since D starts at 3 or above and ends at 2 or below. Three doublings cannot work. They would send 2 to 16, and any adjustment is amplified by at most eight. In U D U the unadjusted result is $8/3$ and the largest amplification by a remaining suffix is two. Thus $1/6$ is optimal. Even with a final meter error of $\pm1/5$ the displayed solution and the exclusions still work.

## How the slots implement the arithmetic

Index phases $i$ modulo three. Local readings $(a,b,h)$ occupy the slider coordinates $i-1,i,i+1$ respectively. Use $1\le a,b\le6$. For each slot compute the slack $s$ below and require $0\le s\le1/4$. The dial is fixed for a play and $3/2\le\kappa\le3$.

| Slot | Phases | Slack $s$ | Other requirements |
| --- | --- | --- | --- |
| Start S | 0 | $2h+b-163/10$ | $\lvert b-2\rvert\le s$ |
| Up U | 0, 1, 2 | $2h-a-b-16$ | $a\le6/\kappa$, $\lvert b-\kappa a\rvert\le s$ |
| Down D | 0, 1, 2 | $2h-a-b-16$ | $a\ge6/\kappa$, $\lvert b-\kappa a/6\rvert\le s$ |
| Finish F | 1 | $2h+a-163/10$ | $\lvert a-3\rvert\le s$ |

All slots are compact convex polytopes. Strict interior choices are available by choosing the input inside its range, positive slack below the limit and zero signal error. The high slider $h$ always exceeds six and stays below fifteen. It distinguishes phases. At a common phase the start and finish bands lie below eight in $h$, while the computing bands start at nine. U and D can share an input only at the breakpoint, where the two ideal outputs are six and one. Thus even the closed slots are disjoint.

Challenge $r=0,1,\ldots$ has $m=6r+3$ choices and $n=m+2$ crossings. Start at S in phase zero, then use either U or D in each successive phase, ending at F in phase one. Use the integer budget $17n+3$. This protocol constrains the reduced crossing record. Other words through the geometry are possible and do not solve the named challenge.

**Price lemma.** Put $f_U(x)=\kappa x$ on $[1,6/\kappa]$ and $f_D(x)=\kappa x/6$ on $[6/\kappa,6]$. For any prescribed $m$ choices $c_i$, the minimum price is $17n+13/5$ plus

$$
\min_{x_i\in\operatorname{dom}(f_{c_i})}
|2-x_1|+\sum_{i=1}^{m-1}|f_{c_i}(x_i)-x_{i+1}|+
|f_{c_m}(x_m)-3|.
$$

Call the minimum surcharge over all choice strings $E_m$. Winning means $E_m\le2/5$.

**Proof.** The [convex passage theorem](../gates/convex_words.md#model-and-test) reduces actual continuous play to one sampled pose per surviving crossing, including all reset travel and $n+2$ rail units. Between successive phases the slider distance is

$$
|b_i-a_{i+1}|+(h_i-b_{i+1})+(h_{i+1}-a_i).
$$

Adding both reset legs leaves $2h+b$ at S, $2h+a$ at F and $2h-a-b$ at every intermediate slot in addition to the absolute mismatches. This is the stated baseline plus all slacks and mismatches. Replace the start output by 2, each intermediate output by $f_{c_i}(a_i)$ and the final input by 3. By the triangle inequality the increase in mismatches is at most the slacks removed. All these new poses can use slack zero with an adjusted high slider. Conversely any scalar choices in the formula give legal samples this way. This proves the lemma even with full-width slots and extra reversals.

## The minimum surcharge follows a rotation

Use natural logarithms. Put

$$
L=\log 6,\qquad \omega=\frac{\log\kappa}{L},\qquad
\phi=\frac{\log(3/2)}{L},\qquad
d_m=\|m\omega-\phi\|_{\mathbb R/\mathbb Z},
$$

where the norm means distance to the nearest integer. With zero adjustment, either allowed choice advances $\log x/L$ by $\omega$ modulo one. The two outputs at the breakpoint represent the same phase.

**Theorem.** Always $E_m\ge Ld_m$. If $\omega$ is irrational then for every $\delta>0$, at all sufficiently large admissible lengths,

$$
Ld_m\le E_m\le(1+\delta)Ld_m.
$$

The multiplicative estimate also covers an exact phase match. It comes from moving the planned adjustments to moments when the carried number is small.

For the lower bound, all multiplier steps together add $m\log\kappa-kL$ to the log reading, with $k$ down steps. The adjustments must account for the remaining change from $\log 2$ to $\log 3$. On $[1,6]$ absolute log change never exceeds linear travel. Summing gives the bound.

For the upper bound choose $0<u<1/6$. A signed phase correction of size $d_m$ suffices. Split it into at most $\lceil 1/(2u)\rceil$ pieces of magnitude at most $u$ and the same sign. Before applying each piece, let the uncorrected arithmetic run until the phase is in $(u,2u)$. Irrational rotation enters that interval in a bounded number of steps from **every** starting phase. Indeed, its backward translates cover the circle by density, and a finite subcover suffices by compactness. This bound applies afresh after each adjustment. Allow one multiplier step between corrections.

Both endpoints of each correction now lie in $[0,3u]$ in phase. Converting phase back to the number $6^x$ costs at most $L6^{3u}$ per unit of phase there. The total number of required steps is bounded independently of $m$. Fill the remaining steps without corrections. The final phase is exactly that of 3, which has only one representative in $[1,6]$. Thus $E_m\le L6^{3u}d_m$ at all sufficiently large lengths. Send $u$ down to zero.

There is a finite certificate for the waiting bound. If the largest circular gap among $0,\omega,\ldots,(q-1)\omega$ is strictly less than $u$, every translate of these $q$ points hits $(u,2u)$. Each correction then uses at most $q-1$ waiting steps and one multiplier. The upper estimate with factor $6^{3u}$ holds as soon as $m\ge q\lceil1/(2u)\rceil$.

### From analog motion to a yes/no sequence

For irrational $\omega$, the surcharges are asymptotically uniform on $[0,L/2]$. This holds even along any infinite arithmetic progression of the challenge index $r$. Indeed, $m=6r+3$ still gives a uniformly distributed phase on each such progression, by [Weyl's criterion](https://doi.org/10.1007/BF01475864). Every nonconstant Fourier average tends to zero by summing a geometric series. Folding the phase by distance to the nearest integer gives the stated uniform law after scaling. The theorem bounds the difference between $E_m$ and that folded value by a quantity tending to zero, so the limiting interval frequencies agree.

Consequently the winning frequency on **each** progression is

$$
p=\frac{4}{5\log 6}=0.4464885\ldots
$$

No eventual cycle can predict the answers. In fact every eventually periodic guesser makes errors on a fraction at least $p$ in the limit. On each residue it either always says yes, missing $1-p$, or always says no, missing $p$.

Every rational dial in the range has irrational $\omega$. If $\kappa^q=6^p$ for positive integers with $0<p<q$, the exponent of two in the rational number $\kappa$ would have to be $p/q$, impossible. In particular the irregular behavior occurs with rational polytope data and integer budget tests.

### The exact boundary for finite machines

A model may have finite control, arbitrary real additive charges and any nondeterministic choice of moves. It reads the length request as repeated identical rounds, using a finite graph of paths whose edges each consume a fixed nonnegative integer number of rounds. It accepts if **some** path of the requested length costs at most an affine function of that length. This includes choosing between finite alternatives for U and D at every turn. Under this convention the challenge has a finite implementation precisely when $\omega$ is rational.

For necessity, such a graph always gives ultimately periodic acceptance. The vectors of edge counts of accepting paths form a finite union of sets

$$
v_0+\sum_j\mathbb N v_j.
$$

This is the standard [semilinearity of counts in regular languages](https://arxiv.org/abs/1002.1464). It also follows directly from regular expressions. Union and addition preserve the form. For a star, choose which of the finitely many sets occur at least once. Include each chosen base once, then allow all their periods and arbitrary further copies of those bases.

Subtract the affine budget. In one such set, each period contributes a length and a real excess. If one has negative excess and positive length, every reachable residue modulo its length eventually accepts by repeating that period. A negative excess of zero length makes every reachable length affordable. Otherwise all period excesses are nonnegative. Positive ones can occur only boundedly often and zero ones generate additive sets of lengths. Any such finitely generated set is eventually periodic by taking the smallest reachable member of each residue modulo one positive generator, or is just zero. A finite union remains eventually periodic. The preceding frequency law excludes this even after restricting to $m=6r+3$.

For sufficiency, use the exact solver below. With rational $\omega$ its grid stays finite for all horizons. The machine stores the last output, charges the next mismatch and finally charges the gap to 3. This even realizes the minimum prices for every prescribed choice string. It may require irrational constants. In the irrational-phase case finite machines with arithmetic registers that inspect their accumulated real values fall outside the impossibility statement.

## Two ways to hide a dial change

**A clean alternation with a delayed break.** Tune $\kappa_*=6^{5/12}$. The phase advance over a challenge is $m\omega=r/2+1/4$ modulo one. Even $r$ wins. The unadjusted number $2\cdot6^{1/4}$ is within $0.14$ of 3. Odd $r$ loses since the log lower bound is $L/4+\log(3/2)>0.85$. Both answers withstand a quarter unit of meter error.

For any fixed choice string, changing the dial by $\Delta$ changes the optimal surcharge by at most $9m|\Delta|$. To see this, the branch boundary $6/\kappa$ moves by at most $(8/3)|\Delta|$. Hold the input fixed whenever possible. If it becomes illegal, move it to the new breakpoint. Its output then differs by at most $6|\Delta|$. Indeed the old input lies between the two breakpoints, the chosen boundary output is unchanged, and the output at the old input under the new formula overshoots that boundary. If the input stays legal the same output bound follows immediately. Each input and output occurs in only one mismatch term, proving even $(26/3)m|\Delta|$ by comparison in both directions.

Thus arbitrarily long finite alternations survive rational approximation to $\kappa_*$. But every rational approximation eventually disagrees with that alternation on a fraction exactly $1/2$ of challenges, by the two progression frequencies. At $\kappa=21/10$ the [exact checks](../../lab/test_phase_puzzle.py) give eight yes/no pairs before the first break, a loss at $m=99$ with surcharge between $0.430$ and $0.431$.

## Exact search with a finite grid per horizon

For a horizon $m$, take the phases of $1,2,3$ and rotate each forwards and backwards by up to $m$ steps of $\omega$. Convert back to $[1,6]$, including both representatives of phase zero. There are $O(m)$ grid values. For rational dials these are computed by multiplying or dividing by $\kappa$ and wrapping by six. No logarithms or rounding are needed.

Why is this enough? Fix a choice string and subdivide its product of input intervals at the signs of all mismatch terms in the price lemma. On each compact cell the price is affine and attains its minimum at a vertex. Active equations link neighboring inputs by $x_{i+1}=f_{c_i}(x_i)$ or anchor an input at a domain endpoint, the starting value 2 or a final output of 3. Every connected run of links must contain an anchor. Otherwise its first input could vary a little in either direction and propagate along the run, contradicting extremality. The domain endpoints are 1, 6 and $6/\kappa$, the last being one inverse rotation from 1. Transporting any anchor to any linked input therefore stays in the stated grid. If the rotation has finite order the union of the grids is finite.

Initialize $V_0(x)=|2-x|$ on the grid. Update for each step by

$$
V_{i+1}(y)=\min_{x,c}\{V_i(x)+|f_c(x)-y|\},
$$

using legal branches and grid inputs. The result is $V_m(3)$. With sorted outputs, a left sweep maintains the smallest $V_i(x)-f_c(x)$ up to $y$, and a right sweep the smallest $V_i(x)+f_c(x)$ from $y$ onward. This takes $O(m^2)$ arithmetic operations over the horizon after sorting. A price survey uses $O(m)$ numbers. Retaining predecessors for a witness uses $O(m^2)$. Bit lengths of individual numbers can grow with the horizon.

### Two rational settings indistinguishable by any short integer test

Fix any horizon $N\ge1$ and set

$$
\kappa_1=2,\qquad \kappa_2=2+6^{-(2N+5)}.
$$

On dial 2, every eligible word of at most $N$ choices has an optimum surcharge with denominator dividing $6^{N+1}$. Each grid step multiplies or divides by two or three. A final output needs at most one further step. The baseline $17n+13/5$ therefore keeps the bill at distance at least $1/(5\cdot 6^{N+1})$ from every integer. The perturbation bound gives a change at most $9N 6^{-(2N+5)}$, strictly smaller. This proves agreement at **every integer budget** on every prescribed challenge word through $N$, hence also on the best choice.

Yet the two angles and 1 are rationally independent. Clear denominators of a proposed relation and exponentiate to get a multiplicative relation between 6, 2 and $\kappa_2$. The numerator $2\cdot 6^{2N+5}+1$ has a prime factor outside 2 and 3. Its exponent forces the power of $\kappa_2$ to vanish, leaving only the trivial relation. The two phases are consequently equidistributed jointly on a square by the same Fourier argument in two dimensions. The surcharges become jointly uniform on $[0,L/2]^2$ in the sense of limiting frequencies.

At the standard budget the limiting disagreement frequency is

$$
2p(1-p)=0.4942730\ldots
$$

Even allowing adversarial meter error $\eta=1/10$ per complete bill, the two answers must differ whenever one true surcharge is below $2/5-\eta$ and the other above $2/5+\eta$. These challenges have limiting frequency

$$
2\,\frac{2/5-\eta}{L/2}
\left(1-\frac{2/5+\eta}{L/2}\right)=0.2959477\ldots
$$

This comparison fixes the two geometries exactly. It gives no lower bound on how accurately one can manufacture or set those dials. The delay can greatly exceed the guaranteed agreement horizon, and errors accumulating with each step require a separate noise model.

## Reproducing the evidence

~~~console
python -B lab/phase_puzzle.py
python -B lab/phase_puzzle.py --choices UUD
python -B lab/phase_puzzle.py --rounds 9
python -B lab/phase_puzzle.py --geometry
python -B lab/phase_puzzle.py --dial 21/10 --survey 17
python -B lab/test_phase_puzzle.py
~~~

The [constructor and solver](../../lab/phase_puzzle.py) output world poses, direct travel and the integer test result. The geometry output gives rows of coefficients and upper bounds for each named slot. The [checks](../../lab/test_phase_puzzle.py) also build a separate optimization in physical coordinates using the [rational simplex solver](../../lab/convex_words.py). They compare all eight three-choice records at each of two dials and the optimal nine-choice witness. All 512 nine-choice strings are checked against free choice. The close-dial test checks 520 strings for $N=9$. The first 100 challenges on dial 2 give 43 wins. These are finite checks. The frequency and comparison results use the proofs above.

**Prior work.** Multiplying by two or dividing by three to stay inside a bounded interval is classical in Kari–Culik tiling dynamics. See [Siefken, Proposition 3.7](https://dspace.library.uvic.ca/bitstream/1828/6437/4/Siefken_Jason_PhD_2015.pdf#page=50) for the logarithmic conjugacy, after a change of scale. The earlier [irrational worst-rate construction](rate_prior.md) here uses the same two multipliers to compare asymptotic prices on two devices. The [squaring gate](../universal/slot_dynamics.md) uses curved constraints and explicit resets. The contribution proposed here is the three-slider implementation of paid adjustment, the asymptotically optimal correction at small readings and the resulting classification and delayed disagreement under integer tests. These claims have no priority guarantee. There has been no Lean verification, fabrication or hands-on trial.
