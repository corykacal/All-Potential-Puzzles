# A four-slot puzzle that squares a setting and resets through the same slot

The openings A, B, C and D include two parabolic edges. Walking around the four in order makes the cheapest slider setting change by repeated squaring. Visiting **C between two visits to A** instead resets the calculation. The same four openings serve both functions.

Three consequences follow in this ideal model.

* Two records can agree in the counts of **every short consecutive pattern** and differ in minimum travel by more than any fixed whole-run measurement error.
* On a stretch without resets, a few fixed settings give excellent accuracy for arbitrarily many laps. With resets, every fixed finite list eventually misses any given absolute tolerance.
* Even allowing arbitrary real coefficients, no fixed replacement by one convex polytope per label can approximate the named minimum prices with uniformly sublinear error. The obstruction comes from the sizes of exact rational numbers produced by the curve.

## Eleven crossings

A pin travels along $0\le q\le3$ and two sliders move in $[0,4]^2$. Start at $(q,x,y)=(0,0,0)$, finish at $(3,0,0)$ and pay the sum of total variations of all three readings. Allow continuous simultaneous motion, pauses and reversals. Between $q=1$ and $q=2$ the sliders must occupy an opening. The two faces themselves allow free adjustment. Record an opening for each complete crossing in either direction and cancel neighboring equal pairs.

Here are the four closed openings in local coordinates $0\le w,z\le1$.

| Opening | World position $(x,y)$ | Additional constraint |
| --- | --- | --- |
| A | $(4-w,3+z)$ | $4z\ge w^2$ |
| B | $(1+z,3+w)$ | $2z\le w$ |
| C | $(1+w,2-z)$ | $4z\ge w^2$ |
| D | $(4-z,2-w)$ | $2z\le w$ |

All have positive area. They are convex and separated by coordinate gaps of at least one. A and C are related by a half-turn, as are B and D.

**Challenge.** You have $369/8=46.125$ travel units. Which record can you complete? Both use the same letters and the same number of each ordered pair.

1. A B C D A **C** A B C D A
2. A **C** A B C D A B C D A

Only the first works. Cross forward and backward alternately. Use the following five positions for each A B C D A stretch, and $(2,7/4)$ for the bold C. Change the sliders at the strip faces.

$$
(3,13/4),\quad(9/8,13/4),\quad(9/8,511/256),\quad
(4,511/256),\quad(4,3).
$$

This costs $2945/64=46.015625$. The second record costs more than $46.25$ by the formula below. Both answers survive an error of $\pm1/10$ on the whole travel reading. This margin in the mathematical instance does not require reaching the exact optimum.

## What a lap computes

Write $W_r=(ABCD)^r A$ for a block with $r\ge0$ laps. Set $m=2r$ and $n=4r+1$. There are $m$ pairs of a parabolic opening and a triangular one, then a final parabolic visit. The [convex crossing theorem](../gates/convex_words.md#model-and-test) gives the exact threshold by sampling one point per surviving crossing. Add $n+2$ rail units to the Manhattan travel through those points from and back to zero. This covers all extra motion in a lower bound and a construction with fixed samples inside the strip attains the minimum.

**Block formula.** Start with $w=1$. At each visit choose $z=w^2/4$ in a parabolic opening or $z=w/2$ in a triangular opening, then pass $z$ to the next visit as its $w$. The resulting samples uniquely minimize the price. Their outputs at successive parabolic visits are

$$
a_0=\frac14,\qquad a_{j+1}=\frac{a_j^2}{16},\qquad
a_j=2^{4-6\cdot 2^j}.
$$

The triangular outputs are $b_j=a_j/2$. The minimum bill is

$$
T_r=12r+15+\sum_{j=0}^{2r-1}a_j+2a_{2r}.
$$

The final height is $3+a_{2r}$. The denominator of $T_r$ in lowest terms is exactly $2^{6\cdot 4^r-5}$ since the last term has a strictly larger power of two in the denominator than all earlier terms. The denominator needs exponentially many bits in the lap count even though the description of the wall stays fixed.

### Proof and stability under extra travel

At parabolic visit $j$ write the local pair as $(s_j,x_j)$ and at the following triangular visit as $(t_j,y_j)$, with no triangle at $j=m$. Put

$$
A_j=\max(x_j,t_j),\quad B_j=\min(y_j,s_{j+1})\quad (0\le j<m),\qquad A_m=x_m.
$$

The distance to the following triangle is $3-s_j-y_j+|x_j-t_j|$. The next leg costs $1+t_j+x_{j+1}+|y_j-s_{j+1}|$. Both endpoint visits are in A and their reset legs cost $7-s_j+x_j$. Summing gives the sampled price

$$
L=3n+12+2\left[1-s_0+\sum_{j<m}(A_j-B_j)+A_m\right].
$$

Write $g(u)=u^2/4$. Nonnegative slacks are

$$
u=1-s_0,\quad p_0=A_0-g(s_0),\quad
p_{j+1}=A_{j+1}-g(B_j),\quad q_j=A_j/2-B_j.
$$

Let $\Delta A_j=A_j-a_j$, $\Delta B_j=B_j-b_j$. Factoring the difference of squares yields

$$
\Delta A_0=p_0-hu,\quad
\Delta B_j=\Delta A_j/2-q_j,\quad
\Delta A_{j+1}=p_{j+1}+h_j\Delta B_j,
$$

where $h=(1+s_0)/4\le1/2$ and $h_j=(B_j+b_j)/4\le1/4$. Put $\lambda_m=1$ and $\lambda_j=(1+h_j\lambda_{j+1})/2$ backwards, so $1/2\le\lambda_j\le1$. Substitution gives

$$
\frac{L-T_r}{2}=(1-\lambda_0 h)u+
\sum_{j=0}^m \lambda_j p_j+
\sum_{j<m}(1-\lambda_{j+1}h_j)q_j.
$$

Every coefficient is at least $1/2$. The proposed samples make every slack zero. Conversely zero slacks force $s_0=1$ and all $A_j=a_j,B_j=b_j$. In the chains

$$
g(B_{j-1})\le g(s_j)\le x_j\le A_j,\qquad
B_j\le y_j\le t_j/2\le A_j/2,
$$

the extreme values then coincide wherever defined. The initial visit uses $g(s_0)\le x_0\le A_0$. Strict increase of $g$ gives the claimed uniqueness of the samples.

For any play costing at most $T_r+\varepsilon$, the sum of all slacks is at most $\varepsilon$. In particular

$$
|x_j-a_j|\le\varepsilon,\qquad |y_j-b_j|\le\varepsilon.
$$

Indeed the error recurrences use multipliers of magnitude at most one. For $x_j$ use the $\Delta A_j$ formula with $p_j$ replaced by a number between zero and $p_j$. For $y_j$ do the same in the $\Delta B_j$ formula with $q_j$. This bound controls actual outputs even though the parabolic slope approaches zero.

For $r\ge1$ there is a sharp observable consequence. If the player spends at most $T_r+e$, the difference between the first and last surviving A heights is at least $a_0-a_m-e/2$. In the slack identity, the $p_m$ coefficient is one. More directly, $x_0\ge a_0-hu$ while $x_m-a_m=\Delta A_m$. Subtracting $\Delta A_m$ from the left side of the identity amounts to starting the backward recursion at $\lambda_m=0$. The remaining coefficients stay nonnegative and the coefficient on $u$ is at least $1/2$. This proves the bound. Raising only the last output by $e/2$ attains equality for $0\le e\le2(1-a_m)$. On one lap at budget $55/2$, the least possible drop is $65/512$. Two independently perturbed readings certify its sign for errors strictly below $65/1024$ each. At equality a tie can be reported.

## Reset and amplification

Put a single C between successive blocks. Its neighbors are both in A and larger in both coordinates. To minimize travel through C, maximize its coordinate sum $3+w-z$. The unique choice is $w=1,z=1/4$, giving $(2,7/4)$ independently of both neighbors. Compared with two separate trips to zero, this saves $15/2$ slider units. Joining the rail trips saves one more unit. For arbitrary lap counts the exact price is therefore

$$
T(W_{r_1}C W_{r_2} C\cdots C W_{r_t})
=\sum_{i=1}^t T_{r_i}-\frac{17}{2}(t-1).
$$

**How should the laps be allocated?** Fix the number of blocks and the total number of laps. The cheapest records distribute the laps as evenly as possible. If the total is $pt+s$ with $0\le s<t$, exactly $\binom ts$ allocations minimize travel. Take $s$ blocks with $p+1$ laps and the rest with $p$ laps.

To prove it put $H_r=T_r-12r-15$. Then

$$
H_r-H_{r+1}=a_{2r}-a_{2r+1}-2a_{2r+2}.
$$

Since $a_{j+1}\le a_j/64$, the second difference for $r\ge1$ satisfies

$$
\frac{49}{50}a_{2r-2}<
\Delta_r=T_{r-1}+T_{r+1}-2T_r<a_{2r-2}.
$$

For the lower bound, the first difference at $r-1$ is at least $(1-1/64-2/64^2)a_{2r-2}$ and the one at $r$ is at most $a_{2r-2}/64^2$. Thus moving a lap from a block to another at least two laps shorter strictly decreases the bill. Iteration proves the claim. Reset positions are recognizable by the consecutive letters A C A.

### How much local history does the price require?

Compare the block patterns $(r,r)$ and $(r-1,r+1)$, each repeated $t$ times, with C between every pair of blocks. For any $r,t\ge1$ the resulting records agree in **all counts of consecutive strings through length $4r-2$**. They disagree at length $4r-1$, and the uneven record costs exactly $t\Delta_r$ more.

Here is the counting argument. The shortest block has $4r-3$ letters. At the stated matching lengths, a consecutive string can include at most one separator. Counts including a separator depend only on the common prefixes and suffixes of the surrounding blocks, each needed up to length $4r-3$. Within a block, counts of strings of each tested length are affine in the lap count. Adding a lap adds four consecutive possible starting positions, one per phase of the periodic sequence, even when the shortest block initially has zero starts. Summing gives equality. At length $4r-1$, a periodic segment starting in phase D occurs inside $W_{r+1}$ but cannot fit in $W_r$ starting that late. Such a segment cannot cross a separator, which would introduce AC or CA.

For adversarial error of at most $\eta$ in **one complete reading**, the least repeat count giving disjoint possible price readings is

$$
t=\left\lfloor\frac{2\eta}{\Delta_r}\right\rfloor+1.
$$

This is exact, including the tie at equality. No function of a fixed finite set of local pattern counts and bounded endpoint context can estimate the minimum to uniformly bounded additive error. Choose $r$ to hide all those patterns and endpoints, then raise $t$. At $r=2$ and $\eta=1/10$ this already takes 209,716 copies. Amplification has a steep length cost. It assumes a bound on the whole reading and does not cover errors accumulating at every crossing.

### What if the edges are imperfect?

**Unstructured changes.** Move each opening by at most $\delta$ in Manhattan Hausdorff distance, keeping the openings convex, compact and disjoint. For an $n$-letter word the minimum changes by at most $2n\delta$. Replace each optimal sample by a nearest pose in the new opening. Each replacement affects two legs. Apply the same argument in reverse. The coefficient is sharp across gates. Take the alternating odd word starting in the higher of two disjoint intervals on a nonnegative slider, with room to translate both. Move the higher interval up by $\delta$ and the lower one down by $\delta$. Each internal leg grows by $2\delta$ and each reset by $\delta$.

For the eleven-crossing challenge a nearby legal version of the displayed witness still wins and the other record still loses even with $\delta=1/256$ and measurement error $1/64$ together. Their total allowance is $22/256+1/64=26/256$, less than the smaller margin $28/256$. This is a bound on slider-space openings. Real tolerances on parts would need a separate conversion.

**Shared profile changes.** There is a stronger guarantee for comparing two records on the same wall. Replace both parabolic boundaries by $z\ge g(w)$ and both triangular ones by $z\le h(w)$. Allow any strictly increasing convex $g$ and strictly increasing concave $h$ mapping the unit interval to itself, each with Lipschitz constant below one, and assume $h(1)<1$. Then **even distribution of the laps is still optimal**. No calibration of the two boundary functions is needed to predict the winning order.

The same slack proof works with $a_0=g(1)$, $b_j=h(a_j)$ and $a_{j+1}=g(b_j)$. Use $q_j=h(A_j)-B_j$. Replace the difference-of-squares factors by secant slopes of $g$ and the half in the $\Delta B_j$ recursion by the secant slope $\beta_j$ of $h$. When the two arguments coincide, use any number in the corresponding slope range. The backward coefficients become $1-\beta_j+\beta_j h_j\lambda_{j+1}$ with $h_j$ the secant slope of $g$. They remain in $(0,1]$, giving strictly positive coefficients on all slacks. The reset saving is $9-2g(1)$ since $w-g(w)$ is increasing.

The new price beyond $12r+15$ is $2\big[\sum_{j<m}(a_j-b_j)+a_m\big]$. View this expression on all integer $m\ge0$ before taking $m=2r$. Its next increment is $d_m=2(g(b_m)-b_m)$. The sequence $a_m$ decreases strictly since $a_1<a_0$ and both maps are increasing, so $b_m$ decreases too. Thus $d_m$ increases strictly. Taking every second term preserves strict convexity and proves the claim.

For an explicit uniform signal, suppose further that $h(w)=\beta w$ with $1/3\le\beta\le2/3$, that $w^2/8\le g(w)\le w^2/3$, and that $g$ has Lipschitz constant at most $2/3$. For $j=2r-2$, the uneven pair now costs more by at least

$$
d_{j+1}-d_j\ \ge\ \tfrac23(b_j-b_{j+1})\ >\ a_j/5
\ \ge\ \tfrac{72}{5}\,576^{-2^j}.
$$

Indeed $a_{j+1}/a_j\le4/81$ and $a_{j+1}\ge a_j^2/72$ with $a_0\ge1/8$. This guarantee tolerates unknown shared curvature within those bounds. The two prices must be compared on the same device. A single fixed threshold need not work across that entire class.

## How many physical settings suffice?

A detent list assigns finitely many poses to the openings. Each sampled crossing must use a listed pose there. A player may plan ahead. Let $M(t,\varepsilon)$ be the minimum total number of poses needed to achieve excess at most $\varepsilon$ on every record of at most $t$ blocks with unlimited laps.

**Theorem.** As $t/\varepsilon$ tends to infinity,

$$
M(t,\varepsilon)=2\log_2\log_2(t/\varepsilon)+O(1).
$$

First take one block. In any sufficiently long block the ideal outputs are $a_0,b_0,a_1,b_1,\ldots$. For every $j$ with $a_j>8\varepsilon$, the two values $a_j,b_j$ are separated from each other and from the other selected values by more than $2\varepsilon$. Stability forces separate detents for all of them. The count of such indices is $\log_2\log_2(1/\varepsilon)+O(1)$.

For an upper list take the first $J$ with $a_J\le\varepsilon$. Follow the exact samples through parabolic visit $J$ or the end, whichever comes first. If a triangular visit follows $J$, enter it with $w=a_J$ and set $z=0$. Thereafter use local $(0,0)$ at every opening. This uses at most $2J+6$ poses across all lengths. For $m>J$ the truncated price replaces the tail $\sum_{j=J}^{m-1}a_j+2a_m$ by $2a_J$, so the excess is at most $a_J$.

Finally

$$
M(1,\varepsilon/t)\le M(t,\varepsilon)\le M(1,\varepsilon/t)+1.
$$

For the upper bound add the optimal reset pose. For the lower bound repeat one block $t$ times. Every separator saves at most $17/2$ compared with separate trips, regardless of which detents were chosen. Each separate trip costs at least its detent minimum. Thus the list must already achieve error $\varepsilon/t$ for every single block. This proves the theorem. Compare [eight slots](infinite_detents.md#price-estimates-versus-physical-detents), where one sequence of freely chosen slots can itself accumulate error.

## No fixed polyhedral gate can keep the named error sublinear

Now allow an arbitrary fixed number of sliders, one compact convex polytope per opening, arbitrary real coefficients and any fixed positive linear travel prices. Keep one meter, a positive rail price and the same meaning of a recorded label. Even if the player can slide continuously in the polytopes, some repeated block has error growing linearly with its number of copies. A separate conclusion rules out **exact** agreement in anonymous counts at all budgets.

### A size bound for flat openings

For any fixed polyhedral gate there is a constant $K>1$ such that every **rational** optimal bill on a length-$n$ record has reduced denominator at most $K^n$. This includes the cyclic variant that charges one rail unit per letter at the rail price and sums slider distances around the closed record, with no endpoint reset.

To prove this, introduce one pose per letter and variables for absolute coordinate differences, bounded by the fixed coordinate ranges. The objective minimizes total travel. The feasible set is a bounded polytope, so a vertex is optimal. There are $O(n)$ variables. Each constraint row has boundedly many nonzero entries. Every entry, right side and individual cost coefficient belongs to a fixed finite set of real constants. Rail cost can be included with one variable fixed to one per unit of rail travel. By Cramer's rule the price is a ratio of sums of at most exponentially many products of $O(n)$ such constants. Indeed, in each determinant there are only boundedly many choices per row, even after replacing a column by the right side.

If the data are rational, clearing fixed denominators proves the bound. The following argument also covers irrational data. Choose a maximal algebraically independent subset $u$ of the finite constants. The field they generate is a finite extension of $\mathbb Q(u)$, since the remaining finitely many generators are algebraic over it. In a fixed basis containing one, multiplication by each constant is a fixed matrix over $\mathbb Q(u)$. Clear the entries of **all** these matrices by one nonzero polynomial $D(u)$ with integer coefficients, including the identity matrix to pad short products. Apply the products to the coordinate vector of one. Clearing the same power $D^{O(n)}$ in numerator and denominator gives two vectors of integer polynomials. Each coefficient has magnitude at most $C^n$ for a fixed $C$. For example the sum of absolute coefficients is submultiplicative for products of polynomials, and the matrix dimension is fixed.

If the ratio is rational, the vectors are proportional by that rational number. Algebraic independence makes the proportionality an identity of polynomial coefficients. Choose a nonzero coefficient in the denominator vector. Its magnitude bounds the reduced denominator of the ratio. This establishes the claimed exponential bound without any computability requirement on the constants.

### Repeated copies force the right cyclic price

In any such comparison gate let $P_r$ be the cyclic optimum on $W_r C$. Consider $t$ copies ending just before the final separating C. Their minimum bill is

$$
tP_r+O(1).
$$

Use the [periodic averaging argument](../travel/rate_prior.md#periodic-prices). Close the record with the missing separator and replace the two reset legs by travel through that separator. The change is bounded in either direction by a constant from the bounded slider region and one rail unit. The closed $t$-copy optimum is exactly $tP_r$. Repeating one optimal cycle gives the upper bound. For the converse average the poses of each phase across all copies. Convexity keeps them in their openings. The triangle inequality bounds the averaged cycle by the mean cost, including the wrap to the next copy.

On the parabolic gate the exact price is $t(T_r-17/2)+17/2$. Sublinear error in record length would force $P_r=T_r-17/2$ for **every** $r$. For $r\ge1$ the required denominator remains $2^{6\cdot4^r-5}$, eventually larger than $K^{4r+2}$. Thus some fixed $r$ gives distinct cyclic prices, hence a nonzero limiting discrepancy per crossing. This comparison uses one convex opening per named label. It does not cover hidden choices among several unrelated openings carrying the same name.

Even if all labels are hidden, the parabolic gate has a component-count jump at every $T_r$ by the [convex crossing theorem](../gates/convex_words.md#model-and-test). The same price in a fixed polyhedral gate would have to come from some word of length $O(r+1)$ because its rail price is positive. The denominator bound rules that out for large $r$, regardless of its finite number of labels. This anonymous conclusion concerns exact jumps.

### An observable gap even at whole-unit budgets

A stronger conclusion holds for replacements that always raise the named prices, or always lower them. The [one-sided growth theorem](../travel/price_entropy.md#when-one-sided-savings-force-a-strict-rate-gap) applies to compact convex gates on the same four labels. The preceding repetition argument makes the one-sided difference unbounded. Therefore their anonymous component counts differ by an exponentially growing ratio at **every sufficiently large integer budget**. This includes every fixed inscribed or circumscribed polygonal approximation with disjoint openings and the same charges.

There is a constructive way to bracket the growth rate $h$ of this curved gate. Subdivide $[0,1]$ into $M$ equal intervals. In both parabolic openings use the chords of $g(w)=w^2/4$ for an inner approximation and the maximum of its knot tangents for an outer approximation. Write $h_{\rm in},h_{\rm out}$ for their rates. Then

$$
h_{\rm in}<h<h_{\rm out},\qquad
\frac{h_{\rm out}}{h_{\rm in}}\le 1+\frac{1}{4M^2}.
$$

On each interval $[a,b]$ the chord error is $(w-a)(b-w)/4$. The tangent error at the nearest knot $s$ is $(w-s)^2/4$. Each is at most $1/(16M^2)$. Hence the inner and outer openings are within $1/(8M^2)$ in Manhattan Hausdorff distance. The price of any word on the inner gate is at most its outer price plus $n/(4M^2)$. Since the outer price is at least $n$, rescaling the budget by the displayed factor proves the rate ratio bound. The two polygonal rates admit [computable bounds](../travel/price_entropy.md#computing-bounds). The gap can shrink to zero while every fixed approximation still gives the wrong eventual count growth.

For these explicit approximations one can even pick a witness without the denominator argument. Choose $r\ge1$ with final A input $0<b_{2r-1}<1/M$. The inner chord excludes that unique minimizing sample. The outer tangents let the player lower the last output strictly. Both approximations retain the same optimal reset through C, so each difference grows linearly under repetition.

## A transcendental limit of rational prices

The limiting correction to the linear price is

$$
\lim_{r\to\infty}(T_r-12r-15)=16 F(1/64),\qquad
F(x)=\sum_{j\ge0}x^{2^j}.
$$

Its transcendence is a classical consequence of [Mahler's method](https://ems.press/content/book-chapter-files/27400?nt=1#page=1). See also [Adamczewski and Faverjon on the Fredholm series](https://arxiv.org/pdf/2611.12396#page=9). This is a limit after subtracting the linear term. The price of each finite block is rational.

For completeness, $F$ satisfies no polynomial relation over $\mathbb Q(x)$. Along a radius to any root of unity of order a power of two, all but finitely many terms become positive real and their sum tends to infinity. In a polynomial relation the leading coefficient in $F$ would vanish at infinitely many such roots, by dividing by the largest power of $F$ and taking radial limits.

Suppose $\xi=F(1/64)$ has algebraic degree $d$. Take $N>2d$. A nonzero integer polynomial $P(x,y)$ of degree at most $N$ in each variable can make $P(x,F(x))$ vanish to order $M\ge(N+1)^2-1$ at zero. Cancel the first $(N+1)^2-1$ coefficients by homogeneous linear algebra. The series is not identically zero by the preceding argument.

Let $Q=64^{2^k}$ and write $F(1/Q)=\xi-S_k$, where $S_k$ is the sum of the first $k$ terms at $1/64$ and $QS_k$ is integral. Choose a positive integer $a$ making $a\xi$ an algebraic integer. For large $k$ the algebraic integer

$$
(aQ)^{2N}P(1/Q,\xi-S_k)
$$

is nonzero and $O(Q^{2N-M})$. Each other conjugate is $O(Q^{2N})$ since $S_k$ stays bounded. The absolute norm is a positive integer yet is $O(Q^{2Nd-M})$, tending to zero. This proves the stated transcendence.

## Replay and relation to prior work

~~~console
python -B lab/slot_dynamics.py --blocks 1 1 --cutoff 1
python -B lab/slot_dynamics.py --blocks 0 2
python -B lab/slot_dynamics.py --challenge 2 --error 1/10
python -B lab/test_slot_dynamics.py
~~~

The [constructor](../../lab/slot_dynamics.py) emits rational poses and checks direct travel. It reports a repeated challenge as block counts and a repeat count to avoid expanding the play. Decimal output is limited to short blocks because even one exact denominator grows so quickly.

The [tests](../../lab/test_slot_dynamics.py) use tangent lines to enlarge the curved openings to polygons. The [independent linear solver](../../lab/convex_words.py) then supplies lower bounds matching the true feasible samples for five records, including both eleven-crossing challenges. A separate grid search checks stability and the first-to-last height inequality. Three polygon meshes bracket the one-lap optimum strictly. Two narrowed profile pairs and six quadratic scales paired with triangular slopes test the balance inequalities. Tests also cover denominator sizes through six laps, six detent cutoffs, 336 allocations of two to four blocks, and consecutive-pattern counts through the first mismatch for four levels repeated one to three times.

Repeated squaring already produces large exact solutions in convex optimization. See the example attributed to Khachiyan in [Pataki and Touzov](https://optimization-online.org/wp-content/uploads/2021/02/8263.pdf#page=2). Equality of local counts is established terminology as [$k$-Abelian equivalence](https://arxiv.org/abs/1301.5104). The [four trapezoids](../travel/poly_words.md) here give exponential denominators, while a [curved track](../gates/curved_gate.md) separates polyhedral and curved models using two meters over continuously varying budgets. The proposed contribution here is how a bounded two-slider gate realizes the nonlinear recurrence at one fixed meter, uses one of the computing openings for reset, and turns the resulting growth into a discrepancy on repeated records. Historical priority is unestablished. These are mathematical arguments and finite numerical checks. No Lean proof, fabricated hardware or player trial is claimed.
