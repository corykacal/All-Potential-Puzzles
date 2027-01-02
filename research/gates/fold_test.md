# A five-slider difference hidden from every whole-unit test

Choose when two gates first disagree by changing one stop. The gates in this family use two congruent openings each, five sliders and one rail. For every positive integer $N$ there is a pair with **identical optimal plays on every reduced word shorter than $2N+1$**. Both words at length $2N+1$ distinguish them. For $N\ge3$, *no whole-number budget at any route length* distinguishes their feasible words or numbers of solution components.

## The seven-crossing challenge

Use the [two-passage rules](two_passages.md#motion-price-and-folding). Move the rail from 0 to 3. Start and end with all five sliders at zero. Inside the open strip from 1 to 2, choose one of the following openings, using local pairs $x,p$.

| Opening | Slider readings |
|---|---|
| A | $(3-x_1,3-x_2,3-p_1,3-p_2,z)$ with $1\le z\le2$ |
| B | $(3-p_1,3-p_2,3-x_1,3-x_2,z)$ with $3\le z\le4$ |

The plain gate uses these rules in both openings.

$$
0\le x_1\le1,\qquad 0\le x_2\le2,\qquad
0\le p_1\le x_1/2,\qquad 0\le p_2\le(x_1+x_2)/4 .
$$

The second gate adds $5p_1\le2x_2$. Both designs have interior, for instance around $x=(1/2,1),p=(1/8,1/8)$ with the last slider in the middle of its band. Outside the strip all sliders are free in $[0,4]$. These are ideal linear guides, with no allowance for mechanical slack.

Cross in the order **B A B A B A B** at a total travel budget of $1415/32$. Each reading costs one per unit of total variation. The requested word is what remains after canceling adjacent pairs of the same opening. Pauses, reversals and concurrent adjustments are legal.

**Solution.** For the plain gate read consecutive pairs of entries in this list as $(x,p)$ at the first four visits. Then retrace the first three settings in reverse order.

$$
(1,2),\quad(1/2,3/4),\quad(1/4,5/16),\quad
(1/8,9/64),\quad(1/16,17/256).
$$

Use $z=3$ for B and $z=2$ for A. Change settings at the boundaries and hold them through traversals. The central setting requires $p_1=1/16$. The extra stop limits it to $9/160$. The price calculation below proves no other motion can close that gap.

| Starting opening, seven visits | Plain minimum | With stop |
|---|---:|---:|
| A | $5403/128$ | $27023/640$ |
| B | $5659/128$ | $28303/640$ |

The B challenge budget lies strictly between the two B minima.

## A tunable delay

For general $N\ge1$ let the extra stop be $p_1\le x_2/(2+4/2^N)$. Take $U_0=(1,2)$ and use the upper bounds on $p$ as the map $G(x)$ in the [orbit formula](two_passages.md#an-orbit-realized-by-two-openings). Each output is a minimum of linear forms with nonnegative coefficients. For each input coordinate sum the largest coefficients it has in each output. The maximum of these column sums bounds the Lipschitz constant in the sum norm, here by $3/4$. Both maps send $U_0$ below itself.

For the plain gate direct induction gives

$$
U_r=(2^{-r},2^{-r}+4^{-r}).
$$

At this input the plain first upper bound obeys the new stop exactly when $1+2^{-r}\ge1+2^{1-N}$. Thus the first $N$ updates agree, including equality at the last. At the next update only the first output decreases. The full cost at length $2r+1$ subtracts $2(|U_r|+|U_{r+1}|)$ from an integer independent of the extra stop. Hence the first price increase, at $r=N$, is

$$
2\left(\frac{2^{-N}}2-\frac{2^{-N}+4^{-N}}{2+4/2^N}\right)
=\frac{1}{2^N(2^N+2)}.
$$

At later updates the strict loss persists in the second coordinate, which uses a positive multiple of both inputs. The two prices remain different at every later length.

**Optimal motions before the split.** In the half-route proof the coefficient of the total forward excess is at least $1-L>0$. Equality forces every excess to vanish. Hence $x_i\le U_i$ and $p_i\le U_{i+1}$ along the half, with equality in both at its final visit to achieve the required terminal sum. Work backwards. If $x_{i+1}=U_{i+1}$ then $x_{i+1}\le p_i\le G(x_i)\le U_{i+1}$. The second row of $G$ is strictly increasing in both inputs, forcing $x_i=U_i$ as well. Apply this to each half. Thus the first four readings of every optimal record are forced at every visit.

Every optimal timed motion attains the rail lower bound, so it has no extra complete crossings or partial retreats. Sampling anywhere inside each passage gives an optimal record. Consequently the extra inequality holds throughout every old optimal play for $r<N$. Conversely the smaller openings only remove plays. This proves equality of the optimal plays, including any timing choices and all legal fifth-slider motions.

## Which meters can see the difference?

The plain correction below the common integer is

$$
2(|U_r|+|U_{r+1}|)=6\cdot 2^{-r}+\tfrac52\,4^{-r}.
$$

The tightened correction is positive and no larger. At $r=3$ the plain correction is already less than one. For every positive integer $d$, choose $N$ so the displayed correction at $r=N$ is strictly below $1/d$. Earlier prices agree, and all later prices round **up** to the same multiple of $1/d$. At every budget on this grid the feasible reduced words therefore agree. By the [convex-window classification](convex_words.md#model-and-test) their component counts agree too. This gives infinitely many different exact price profiles on five sliders for any one fixed meter resolution. Compare the [tilted pin](long_returns.md#no-uniform-trial-length), where a slope change delays the first observable cost.

## Independent full-route test

~~~console
python -B lab/two_folds.py --delay 3 --first B --lp --show poses
python -B lab/two_folds.py --counter 12
python -B lab/test_two_folds.py --full
~~~

The [program](../../lab/two_folds.py) computes one answer from the orbit, then independently optimizes the full list using the [exact simplex solver](../../lab/convex_words.py). Each visit receives its own variables. It imposes the original opening inequalities and expresses each world reading as a signed local variable plus an offset. To measure a slider starting and ending at zero, twice its initial extension plus twice the positive rises between visits gives its total variation. Bound each rise below by zero and by the signed increase. This prices arbitrary lists without identifying any opposing visits or fixing the central setting. The program recovers the optimized physical readings, checks all original inequalities and recomputes travel from absolute changes.

The [full tests](../../lab/test_two_folds.py) include 32 full odd-word programs under strict contraction, 12 even blocks between slider resets and six three-crossing programs testing the boundary below. Both starts are checked. Even blocks omit the rail charge because they occur as parts of other routes. The delay checks also use direct iteration through $N=40$. These are finite checks of the formulas.

**Checking a decrement.** The example selected by `--counter a` uses the [signed register construction](two_passages.md#encoding-without-negative-coefficients). Begin with counter $a$ and an active instruction. If the counter is positive, decrement it and loop. Otherwise halt. The map uses two counter pairs, two instruction pairs and one observer, so $m=9$. Adding the common sum gives maximum coefficient 3 and scaling factor $1/216$. The first halt is at step $a+1$. With a second untouched counter $b$ and $M=\max(1,a,b)$, the two prices first differ by

$$
\frac{2}{M\,216^{a+2}} \qquad\text{at length }2a+3.
$$

The tests decode every paired register at each checked step for six inputs up to $a=73$, including an untouched counter larger than $a$. Only the $a=b=0$ counter case is also sent through the full program. This is one simulated instruction, far short of a computational check of the general reduction.

## How sharp is the contraction condition?

The value argument still works when $L=1$, because $1+L\le2$ suffices. For the difference between value and uniqueness take $U_0=(1,1)$, $G(x)=(x_1/2,b x_1)$ with $1/2\le b\le1$. Its sum-norm Lipschitz constant is $1/2+b$.

For ABA and BAB start from the orbit table and change only the central local pair to $x=(1,b),p=(1/2,b)$. The following A-first values include the rail. B-first adds two to each entry.

| $b$ | Orbit cost | Changed cost | Full optimum |
|---|---:|---:|---:|
| $1/2$ | 32 | 32 | 32 |
| $1$ | $61/2$ | 30 | 30 |

For any such $b$, the first four sliders cost at least the following on a half-route from a reset through local $(x,p)$ to the central $(x',p')$.

$$
12-|x|-|p|+\|x-p'\|_1+\|p-x'\|_1
\ge12-(1/2+b)-(1/2+b)x'_1+(x'_1-1/2)_+
\ge23/2-2b.
$$

The first bound uses $|p|\le1/2+b$, $|p'|\le(1/2+b)x'_1$ and $p_1\le1/2$. The right side is minimized at $x'_1=1$. The changed table attains the bound. Including the rail and last slider gives $34-4b$ on ABA, while the orbit costs $67/2-3b$. At equality a different center ties. For **every** $L=1/2+b>1$ in this family the orbit overcharges by $L-1$. This includes a checked example at $L=1.001$. No physical trials or claims about achievable meter precision are involved.
