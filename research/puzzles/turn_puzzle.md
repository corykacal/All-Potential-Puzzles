# Two Stops

One crank turns a stack of four disks. One lever changes all four drive ratios. **Can you turn the last pointer upside down while every other pointer, the crank and the lever finish exactly where they started?**

With 180° of lever travel, two crank turns suffice. Clip turn counters to the lower shafts and ask for every counter back at zero. Now it takes **sixteen turns**. The same two controls suffice in both games. Add another disk and the ratio of the two prices doubles.

There is a second game after solving it. Keep spending the minimum crank travel but try to change one solution continuously into another. Each extra 90° of lever travel lets you fill the previous family of solutions and produces a higher-dimensional family that cannot yet be filled.

## Play with four disks

Set the lever upright at 90° on a semicircular scale running from 0° to 180°. Set all pointers to noon. You can move either control in either direction, pause or move both together. Each disk drives the next pointer through the same signed speed ratio, the cosine of the lever angle. At upright all pointers hold still as the crank turns. Passing through upright changes the sign of every ratio, so only the odd-numbered pointers reverse relative to the crank.

1. Get the last pointer to six o'clock. Bring all three intermediate pointers and the crank mark back to noon. Finish with the lever upright.
2. Count crank travel in turns and lever travel in degrees. Both meters count reversals positively. Try the challenge with two turns and 180° of lever travel.
3. Try again with the extra rule that the crank and intermediate pointers must also make **zero net turns**. Give yourself sixteen turns but keep the same lever allowance.

The disks themselves have no stops. Read only the marks at the finish, plus any extra counters required by the challenge. Reverse the whole motion for a reset.

**First solution.** Move the lever to 45°, crank one full turn forward, move to 135°, crank one more turn forward and return upright. The first and third pointers reverse their previous motion. The second makes two half turns, the fourth two quarter turns. Cranking twice at 45° alone gets the last pointer right but misses the first and third.

**Counter solution.** Travel from upright to 45°, move through the table in order, then return upright. Negative turns mean crank backwards.

| Lever angle | 45° | 60° | 90° | 120° | 135° |
|---|---:|---:|---:|---:|---:|
| Crank turns | 2 | −4 | 4 | −4 | 2 |

The four idle turns in the middle matter. They rewind only the crank. The exact net turns, starting with the crank, are $(0,0,0,0,1/2)$.

## A rolling drive and its assumptions

Turn a flat disk under a roller. Let the roller move along a diameter. A pin on a common selector arm drives a slotted yoke so every contact lies at signed radius $R\cos\alpha$. A tangentially driven roller of radius $a$ then spins at $R\cos\alpha/a$ times the disk rate. Use fixed gearing of magnitude $a/R$ with the appropriate sense to drive the next disk. Put a visible pointer on each driven shaft. Use a sliding shaft coupling for carriage motion. The last stage needs just its pointer.

This is the ideal tangential rolling constraint. Assume free radial motion, for example with a transverse free roller, and no tangential slip, backlash, loading error or unintended rotation from changing radius. An ordinary wheel dragged sideways on a plate would require its own traction analysis. The mechanism is a kinematic proposal. There is no clearance, torque, tolerance or hands-on validation here.

Write $\theta$ for the real crank position in turns, $x=\cos\alpha$, and $Y_j$ for the real lift of pointer $j$. All start at zero except the selector, which starts and finishes at $\pi/2$. With $n\ge3$ stages,

$$
Y_0=\theta,\qquad dY_j=x\,dY_{j-1}=x^j\,d\theta,\qquad
D_j=Y_j(1)=\int x^j\,d\theta.
$$

Take continuous controls of bounded variation on $[0,1]$. These are Stieltjes integrals. The crank charge is $T=\mathrm{Var}(\theta)$ and the selector charge $B=\mathrm{Var}(\alpha)$ in radians. A win needs $D_j\in\mathbb Z$ for $0\le j<n$ and $D_n\in\mathbb Z+1/2$. The counter challenge replaces every lower condition by $D_j=0$.

## The cheapest turn forces two stops

**Theorem.** With the marks alone the least possible crank charge is

$$
T_*=2^{n/2-1}.
$$

It requires at least $\pi$ selector travel. In every optimum the player spends half the crank travel at 45° and half at 135°, with no cranking elsewhere. Both strokes have the same direction for even $n$ and opposite directions for odd $n$. Splitting them into smaller visits is allowed.

**Attainment.** Put $s=1/\sqrt2$. At $x=s$ crank $T_*/2$ turns and at $x=-s$ crank $(-1)^nT_*/2$ turns. Then $D_j$ vanishes for parity opposite to $n$. For matching parity it equals $2^{(n-j)/2-1}$, an integer until the last pointer. Reversing both signs also works. This uses $\pi$ of selector travel.

**The lower bound must allow unknown revolutions.** For every degree $n$ integer polynomial $P$ with leading coefficient $1$ or $-1$, the net $\int P(x)\,d\theta$ is half an odd integer. Consequently

$$
\tfrac12\le \int |P(x)|\,|d\theta|.
$$

Use up to two of these inequalities together. Write $n=2r+\epsilon$ with $\epsilon=0$ or $1$. Let $a+\lambda=r/2-\epsilon/4$, with $a$ integral and $0\le\lambda<1$. Choose

$$
P_j(x)=x^{2j+\epsilon}(1-x^2)^{r-j},\qquad j=a,a+1.
$$

Weight their **absolute values** by $1-\lambda,\lambda$. For $y=x^2$ their weighted sum is

$$
F(y)=y^{a+\epsilon/2}(1-y)^{r-a-1}
       \big((1-\lambda)(1-y)+\lambda y\big).
$$

It has unique maximum $2^{-n/2}$ at $y=1/2$. Indeed the first exponent is positive and the second nonnegative. On the open interval the log is strictly concave and its derivative vanishes at $1/2$ by the choice of $a+\lambda$. Continuity gives the endpoint bounds. Thus $1/2\le 2^{-n/2}T$. For four disks this is just $x^2(1-x^2)\le1/4$.

**Rigidity.** Equality forces all crank variation onto $x=\pm s$. There $|D_n|\le s^n T_*=1/2$, so the last pointer travels monotonically through exactly half a turn. This fixes the direction of cranking at each stop. Now $|D_{n-1}|\le s^{n-1}T_*=1/\sqrt2<1$. Integrality forces zero and hence equal travel at the two stops. A closed selector motion from upright visiting both costs at least $\pi$.

### How closely must a player find the two stops?

Allow each final mark an error of $\delta$ turns on four disks. Then $|D_2-D_4|\ge1/2-2\delta$. Completing the square gives a quantitative test for the entire play,

$$
\int (x^2-1/2)^2\,|d\theta|\le(T-2)/4+2\delta.
$$

Thus $T\ge2-8\delta$. With a one-degree reading tolerance and a two-turn cap, at most $4/45$ of a crank turn can be spent outside the two angle bands 30° to 60° and 120° to 150°. Outside them the integrand is at least $1/16$. This controls all possible solutions at the stated allowance.

A separate check for the displayed two-turn play allows each actual drive ratio to differ from its intended value by at most $\eta$ while remaining in $[-1,1]$. Telescoping the product bounds its stage-$j$ error by $j\eta$ per crank turn. In this error model $\eta\le1/2880$ suffices for one-degree accuracy on all four pointers. This assumes no drift when the crank is stationary. It is a target for an experiment, with no measured assembly error.

## When averaging two tests beats every single test

There is an approximation result inside the puzzle. For degree $n\ge3$ take the smallest possible value of

$$
\max_{-1\le x\le1}\ \sum_i w_i |P_i(x)|,
$$

over finite mixtures of **monic integer** polynomials of degree $n$, $w_i\ge0$, $\sum_i w_i=1$. The answer is exactly $2^{-n/2}$. A single polynomial attains it **if and only if four divides $n$**.

The previous mixture proves the upper bound after flipping signs as needed to make the polynomials monic. For the lower bound integrate any mixture against the crank variation of the displayed winning play. Every summand gives at least $1/2$ and the total mass is $T_*$. When $4\mid n$ the constructed mixture already has one term.

For necessity suppose a single monic polynomial attains this norm. At both $s$ and $-s$ its absolute value must equal the norm since the winning play charges both points. Both derivatives vanish. Project onto its degree parity, giving $x^\epsilon Q(x^2)$ with $Q$ monic integral of degree $r$. This projection still has derivative zero at $s$. For even $n$ it requires $Q'(1/2)=0$, yet $2^{r-1}Q'(1/2)$ has parity $r$. For odd $n$ it requires $Q(1/2)+Q'(1/2)=0$, yet multiplying by $2^r$ gives an odd integer. These exclude all remaining degrees. At fixed degree the best single norm is attained because bounded norms bound the coefficients by interpolation and there are finitely many bounded integer lists.

This gives a discovery rule. Test integer combinations of the shaft readings that must still end half a turn from home. Weight the pointwise magnitudes, search for a small common upper bound, then try to satisfy the original dial conditions by cranking only at its maxima. Combining the signed polynomials first could lose the half-integer guarantee.

## The price of recording full turns

With zero net turns required below the last pointer, the exact minimum for a positive selector allowance $B$ is

$$
T_{\rm count}(B)=\frac{2^{n-2}}{h^n},
\qquad h=\sin\!\left(\frac{\min(B,2\pi)}4\right).
$$

At $B=\pi$ this costs $2^{n-1}$ times the ordinary optimum. Even allowing unlimited selector travel leaves a factor of $2^{n/2-1}$. A stationary upright lever cannot win.

**Proof.** The visited selector interval has length at most $\min(B/2,\pi)$ since the lever returns upright. Its cosine image has half-width at most $h$, with the widest image attained when centred about upright. For a visited cosine interval with centre $c$ and positive half-width $b$ use the Chebyshev polynomial $C_n((x-c)/b)$ with $C_n(\cos u)=\cos(nu)$. Its absolute value is at most one and the leading coefficient is $2^{n-1}/b^n$. All lower moments vanish, yielding

$$
T\ \ge\ \left|\int C_n((x-c)/b)\,d\theta\right|
=\frac{2^{n-1}}{b^n}|D_n|\ \ge\ \frac{2^{n-2}}{h^n}.
$$

Visit $x_i=h\cos(i\pi/n)$ in order from $i=0$ through $n$, starting and finishing upright. Use alternating crank amounts $(-1)^iT_{\rm count}/n$, halving the amounts at $i=0,n$. To check them, average $(-1)^i\cos^j(i\pi/n)$ over all $2n$ equally spaced angles. Pairing reflected angles gives precisely the half-endpoint convention. In the exponential expansion the frequencies before the sign shift are $j-2k$ with coefficients $2^{-j}\binom jk$. Only frequencies congruent to $n$ modulo $2n$ survive. None occur below $n$, and at $n$ their coefficients sum to $2^{1-n}$. Multiplication by $T_{\rm count} h^n$ gives $1/2$ as required. This also proves that the displayed strokes work for real-valued allowances.

## Five carriage clicks change the game

Give the carriage five equally spaced catches at $x=1,1/2,0,-1/2,-1$. Interlock the crank so it can turn only at a catch. The lever can travel freely while the crank is still. The corresponding lever angles are 0°, 60°, 90°, 120°, 180°. This four-stage game also admits a different mechanical implementation with fixed forward and reversing gear ratios, half-speed drives and a holding brake at zero. It requires shifting without changing any shaft reading.

**With marks alone the minimum crank travel jumps from eight turns to three at exactly 240° of lever travel.**

| Lever allowance | Minimum | Play, starting and ending upright |
|---|---:|---|
| Below 60° | Impossible | Only the centre catch is reachable and returnable. |
| 60° to below 240° | 8 | Turn eight times at 60°. |
| 240° or above | 3 | At 0° turn $1/3$, then at 120° turn $8/3$. |

The respective net readings are $(8,4,2,1,1/2)$ and $(3,-1,1,0,1/2)$. At the original 180° allowance the five-click version therefore costs four times as much as the continuous one.

**Proof.** Write $v$ for the combined signed crank turns at the two half-speed catches and $u$ for the combined signed turns at the outer catches. Then $D_2-D_4=3v/16$ is a half-integer, so $v$ is an odd multiple of $8/3$. Below 240° a returned play cannot visit both an outer catch and a half-speed catch of the opposite sign. If it uses no outer catch then $D_4=v/16$ forces $|v|\ge8$. If it uses an outer catch, all nonzero ratios it uses share a sign. The integer difference $D_1-D_2$ for positive ratios, or $-D_1-D_2$ for negative ones, equals $v/4$. Again $|v|\ge8$.

For any larger budget either $|v|\ge8$ already or $|v|=8/3$. In the latter case $D_2=u+v/4$ is integral, forcing $|u|\ge1/3$. Thus three turns are necessary even with unlimited lever travel.

## Changing one winning play into another

Return to the continuous selector. Keep the crank charge at its absolute minimum $T_*$ in the ordinary game. Fix the final half-turn sign $\sigma=2D_n=\pm1$. No continuous change of winning plays can flip it since the lift would have to pass through a forbidden reading.

Call the 45° stop P and the 135° stop Q. Ignore idle lever movement for a moment. Record the stop used for each fraction of **absolute crank travel**, normalized to $[0,1]$. Write $f=+1$ at P and $-1$ at Q. Two records are close when they disagree on little crank travel, using the $L^1$ metric. Each sign occupies half the record. Each switch costs $\pi/2$ of lever travel and the two ends together cost another $\pi/2$. Conversely every such finite record is attained at that cost by direct moves between stops. For $B\ge\pi$ the allowed number of switches is therefore

$$
r=\lfloor 2B/\pi\rfloor-1.
$$

Here $r$ counts switches independently of the degree index used earlier.

| Selector allowance | Records for one sign | What the player can try |
|---|---|---|
| 180° | two points | P then Q, or Q then P |
| 270° | circle | Split P around Q until their order reverses. Split Q around P to come back. |
| 360° | two-sphere | The previous loop fills. A sphere of solutions now resists filling. |
| $(r+1)90°$ | $S^{r-1}$ | The pattern continues with the same four disks. |

**Proof for the records.** Map a record to the vector of integrals of $t^j f(t)$ for $j=1,\ldots,r$. The record space is compact. Use all alternating words of length $r+1$ with nonnegative run lengths and equal totals, allowing zero runs and merging consecutive equal signs. These two compact parameter sets map continuously onto the records.

Let $K$ be the convex hull of their moment vectors. In any nonzero direction the linear objective is $\int p f$ for a nonconstant polynomial $p$ of degree at most $r$. Choose a median $m$ of $p$ on the unit interval. Its level set is finite, so $\operatorname{sign}(p-m)$ is balanced. It is admissible and uniquely maximizes the objective up to null sets by pointwise comparison after subtracting $m$. The maximum is positive. Symmetry and compactness therefore put zero in the interior of $K$.

Conversely each record maximizes such an objective. Use a polynomial with simple roots at exactly its switches and choose the overall sign to agree with the record. Dropping the constant does not change the objective on balanced records. Thus every record maps to an exposed boundary point. Every boundary point has a supporting direction with a unique maximizing record, giving bijectivity. The map is a homeomorphism by compactness. Radial projection identifies the boundary with $S^{r-1}$.

## A sphere survives even with idle motion visible

For one fixed sign let $X_B$ consist of the **actual** optimal plays including pauses, all lever detours and the timing of every motion, with the uniform topology on the lifted coordinates. For each $r\ge1$ at the allowance above there is a map $S^{r-1}\to X_B$ whose record has degree one up to orientation. For $r=1$ this means the two points have different records. Thus the specified family cannot be filled in $X_B$. The inclusion of $X_B$ into $X_{B+\pi/2}$ is nullhomotopic. These statements detect a sphere in the full motion space without assuming that records capture all its topology.

**Continuity of the record.** Write $u$ for the fraction of crank work completed, and $v=\int_0^u f(t)\,dt$. On an optimal play these are continuous readings. If $n$ is even then $(u,v)=\sigma(\theta,Y_1/s)/T_*$. If $n$ is odd, interchange the two entries. This follows from the forced signs and stops. Thus a converging sequence of plays gives converging parametrizations of the graphs of the primitives of their records. Any subsequence of records has a further $L^1$-converging subsequence by compactness. Its limit has the primitive of the limiting play since every $u\in[0,1]$ occurs. The primitive determines the record almost everywhere, proving continuity.

**Two ways to contract after another 90°.** Choose either side A, with opposite side C. Insert an idle lever trip from upright to A and back before the old play. Grow the excursion continuously from zero. Transfer a fraction $z$ of all the work at A to this first visit, leaving the work at C unchanged. In the old play multiply all A strokes by $1-z$. This is continuous even as a stroke disappears. Its two cumulative work fractions are $(u+v)/2$ and $(u-v)/2$, and the dial lifts are fixed linear combinations of them. The new trip costs just $\pi/2$ of lever travel, and no extra crank work.

At $z=1$ the old play cranks only at C. Include idle intervals before and after the old play. Interpolate its lever motion linearly to one that goes to C during the first idle interval, stays there throughout the old play, and returns during the last. Both lever paths equal C wherever the remaining crank turns. Lever variation cannot rise above the old allowance by convexity, since the old lever visited C. Finally interpolate the monotone remaining crank stroke to constant speed there. All timing pads can be inserted continuously by reparametrizing with pauses. This contracts to a fixed A-then-C play. The two choices of A start with the same identity map.

**Induction on switches.** Start with the two direct plays in opposite orders. Given a sphere at the previous allowance, take its suspension, using one contraction on each cone. Both agree at the equator. On records a cone operation adds an initial A run of length $z/2$, scales all old A runs by $1-z$ and leaves the other runs alone. Before and after this transfer the record stays fixed at the corresponding end.

Consider a target record with exactly $r$ switches and strictly positive runs. It can come only from the cone of its first sign, from an old record starting at the opposite stop with exactly $r-1$ switches. Twice the first run length recovers $z$ in $(0,1)$. Delete that run and divide the other A lengths by $1-z$ to reconstruct the old record. This inverse varies continuously on each open set of positive runs of fixed maximal length, where the run lengths give coordinates. By induction each such target has a unique preimage, with a local homeomorphism there. The resulting sphere map has degree $\pm1$ by local degree, proving the obstruction. The cone construction also gives an explicit way to fill it at the next allowance.

## Comparisons and reproducible checks

* The [Manchester Differential Analyser](https://collection.sciencemuseumgroup.org.uk/objects/co59975/manchester-university-differential-analyser) used disk and wheel integration. [Ulmann's account of the drive](https://api.pageplace.de/preview/DT0400.9783486755183_A22323119/preview-9783486755183_A22323119.pdf#page=31) discusses input position and torque amplification. In the project's [hidden revolution puzzle](../travel/rotor_interface.md) fixed angular ratios restrict the path lifts. Here the player selects the common rolling ratio throughout a play.
* [Borwein, Pinner and Pritsker](https://arxiv.org/abs/1307.5362) study the monic integer Chebyshev problem. Our finite-degree test permits a convex combination **after** taking absolute values. The zero-counter strokes use classical Chebyshev extrema and half endpoint weights, also described for coefficient estimation by [Bischoff and Miller, p. 6 of the PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-34/issue-4/Optimal-designs-which-are-efficient-for-lack-of-fit-tests/10.1214/009053606000000597.pdf#page=6).
* [Haddad and Halder](https://arxiv.org/abs/2109.00595) analyze integrator reach sets using support functions and their boundaries. Our record calculation is a balanced section of this type of moment geometry. [Three Chords](../travel/portal_cost.md) studies successive fillings for families of plays on several disks. Here one fixed stack has an unbounded sequence of obstructions at minimum crank travel. The extra step is realizing them continuously despite selector trips that are absent from a crank record.

These are proposed puzzle results with mathematical proofs. No historical priority or formal verification is claimed.

```text
python -B lab/turn_puzzle.py
python -B lab/turn_puzzle.py --clicks 240
python -B lab/turn_puzzle.py --stages 5 --negative --reverse-order
python -B lab/test_turn_puzzle.py
```

The [solver](../../lab/turn_puzzle.py) uses rational pairs for exact arithmetic with $\sqrt2$. The [checks](../../lab/test_turn_puzzle.py) replay the two four-stage solutions and a failure, verify both lift formulas through 32 stages, test the envelope derivative through 256 stages and exercise both cone directions. They independently enumerate all five-click output windings competitive with eight turns. Finite tests do not prove the claims for arbitrary paths.
