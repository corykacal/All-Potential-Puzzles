# Two pointers with unequal gains, and two sliders that remember a slip

A single straight winding can be cheaper than a tour assembled out of individually cheap windings. The obstruction here comes from **two visits to each crossing line**. A driver can evade the most obvious integer winding obstruction by reversing a hidden motion within the main loop. The proof charges the travel of that reversal against what it saves on the crossing loops.

This answers the [advance travel question](../open_questions.md) for an infinite family of asymmetric three-wheel devices, and the [hard stop question](#what-two-stopped-sliders-can-remember) for a separate model with a reset coupler. They are two different experiments.

## A three-wheel challenge

Turn three concealed handles through arbitrary simultaneous signed increments. Two visible pointers add these turns modulo one using
$$
 M=\begin{pmatrix}1&-1&0\\-m&0&r\end{pmatrix},
 \qquad r,m\ \text{positive coprime integers}.
$$
Ideal fixed-ratio transmissions and differentials are assumed. The player sees an entire rectifiable pointer route in advance and must trace it at the designated times. Every time both pointers revisit a previous setting, all three handles must return exactly to their corresponding angles then, modulo turns. The keeper scores only **total** Euclidean travel in unwrapped handle turns, divided by the minimum without resets. This score and the legal commands are independent of the three hidden starting angles. There is no feedback, joint limit or speed cap.

Here is the most interesting case. Set $r=1$ and take odd $m\ge3$. Write
$$
 D=m^2+2,\quad A=\sqrt{D/2},\quad H=\sqrt{1+D/2},\quad
 B=\sqrt{1+(D-m)^2/2},\quad K=H-1 .
$$

**Theorem 1.** For this case the sharp worst total travel factor is
$$
 R=\frac{H(B-A)+AK}{B-A+K}.
$$
It lies strictly between $A$ and $H$. Every straight closed route by itself costs at most $A$. A single integer linear rule chosen independently of the request has best possible worst factor $\sqrt D$. Choosing among just three such rules once the route is known attains $R$. Randomly choosing among the same three before seeing a fixed independent route gives the same optimal guarantee in expectation.

For $m=3$ the numbers are approximately $2.3452$ for straight windings, $2.4855$ for arbitrary routes known in advance and $3.3166$ for the best fixed program. A concrete challenge with **33 sloping loops and 50 crossing loops** forces a factor above $2.379$. The [causal travel theorem](../departure/hidden_control.md#the-price-of-resetting-at-every-return) also makes $\sqrt D$ the deterministic causal price without advance information.

### Two crossing directions

Use handles in the order of the matrix columns. Take
$$
 p=(1,-1,0),\quad z=(0,0,1),\quad v=(1,1,m).
$$
The invisible direction is $v$. Every motion in unwrapped handles is uniquely described by increments of
$$
 p x+z y+v t.
$$
The two visible coordinates are $(2x,y-mx)$. For a reading return the possible increments $(x,y)$ are the integer pairs and the pairs of half-integers with both fractional parts $1/2$. The handles return exactly when $t$ is integral in the first case and has fractional part $1/2$ in the second. This follows from the three entries $x+t,-x+t,y+mt$.

Write $\lambda=m/D$ and $J=D/\sqrt2$. The squared handle norm decomposes as
$$
 2x^2+y^2/A^2+D(t+\lambda y)^2.
$$
The first two terms give squared free travel on a straight segment. On general routes use the length of the path in that two-dimensional metric, since the linear rule $t=-\lambda y$ removes the last term on every increment. The following functions give the cost ratios on a unit $x$-segment at slope $s=dt/dx$ and a unit $y$-segment at slope $s=dt/dy$ respectively.
$$
 f(s)=\sqrt{1+A^2s^2},\qquad g(s)=\sqrt{1+J^2(s+\lambda)^2}.
$$
In particular $f(1)=H$, $g(0)=A$, $g(-1)=B$.

**Straight windings.** For integral $(x,y)$ use $t=0$ for a primitive return. For a half-integer pair choose the nearest half-integer to $-\lambda y$. To have price at most $A$ it suffices that
$$
 |t+\lambda y|\le \frac m{\sqrt D}\sqrt{x^2+y^2/D}.
$$
For $|y|\ge3/2$ the right side is at least $1/2$ by $m^2(1+9/D)\ge D$. For $|y|=1/2$ the chosen error is $(1-m/D)/2\le m/(2\sqrt D)$, using $D-m\le m\sqrt D$. A constant ratio program on the primitive return works through repeated traversals or reversals on that line. The unit $y$-loop forces cost $A$ since $t$ must be integral.

**Fixed programs.** A linear rule $t=\alpha x+\beta y$ resets on all returns exactly when $\alpha,\beta$ are integers of opposite parity. Its squared worst factor is $1+A^2\alpha^2+J^2(\beta+\lambda)^2$, by maximizing a linear functional on the free unit circle. For $\beta=0$ use $\alpha=\pm1$ to get $D$. Any nonzero $\beta$ costs at least $B^2>D$ in squared factor.

### Three programs are sufficient

Mix $t=x$ and $t=-x$ equally with combined probability $1-w$, and $t=-y$ with probability
$$
 w=\frac{H-A}{K+B-A}.
$$
On the two axes the mean ratios are $(1-w)H+w$ and $(1-w)A+wB$, both equal to $R$.

To play these programs directly, write $a_1,a_2$ for the pointer increments. Use the same one of the following three rows of handle turns for the entire route.
$$
\begin{array}{c|ccc}
&\text{first}&\text{second}&\text{third}\\\hline
t=x   &a_1&0&a_2+ma_1\\
t=-x  &0&-a_1&a_2\\
t=-y  &(1-m)a_1/2-a_2&-(1+m)a_1/2-a_2&(1-m)(a_2+ma_1/2)
\end{array}
$$
Compute the three lengths on the requested path and choose the least one. Integrality is visible in every row because $m$ is odd.

To check intermediate directions let $s\in[0,1]$ be the fraction of the squared free norm in the $y$ direction. Define $b=m/\sqrt2$ and $P=\sqrt{H^2-s}$. The first pair of choices has mean norm ratio
$$
 U=\tfrac12\sum_{\pm}\sqrt{1+(A\sqrt{1-s}\pm b\sqrt{s})^2},
$$
and the last has ratio $V=\sqrt{1+(B^2-1)s}$. The first mean loses enough in averaging the two signs to offset the curvature of both square roots. In detail
$$
 \begin{aligned}
 P-U&\ge \frac{A^2b^2}{2H^3}s(1-s),\\
 P-((1-s)H+sA)&\le\frac{(H-A)^2}{2A}s(1-s),\\
 V-((1-s)+sB)&\le\frac{(B-1)^2}{2}s(1-s).
 \end{aligned}
$$
For the first inequality square $U$ and use
$U^2=(P^2+\sqrt{P^4-4A^2b^2s(1-s)})/2$.
For the other two rationalize the differences. It therefore suffices that
$$
 \frac{A^2b^2}{H^3}\ge\frac{(H-A)^2}{A}
                   +(H-A)\frac{(B-1)^2}{B-A}.
$$
For $m=3$ the left side exceeds $1.49$ and the right is below $1.38$. For $m\ge5$ the left is at least $A(1-5/(2A^2))$ by the tangent bound for $(1+1/A^2)^{-3/2}$ and $b^2=A^2-1$. Also
$$
 \frac{(B-1)^2}{B-A}=B+A-2+\frac{(A-1)^2}{B-A}<J.
$$
Indeed $B\le J-b+1/(\sqrt2(D-m))$, $A-b<0.15$, and $B=A\sqrt{(m-1)^2+2}$ makes the last fraction at most $A/(m-2)\le1.23$. Since $H-A<1/(2A)$ the required right side is at most $1/(4A^3)+A/\sqrt2$, smaller than the left bound for $A^2\ge13.5$.

Thus every increment has mean ratio at most $R$. Summing on common refinements proves the same for total lengths. The cheapest program for an announced route costs at most its mean.

## The lower bound from two visits per crossing

Trace the unit $x$-loop at $y=0$. At $x=i/(2n)$, $i=0,\ldots,n-1$, insert one unit $y$-loop. Then repeat the $x$-loop without insertions until there have been $h_n$ horizontal traversals in total, where $h_n$ is a positive integer nearest to
$$
 n(B-A)/(K\sqrt D).
$$
In pointer coordinates this amounts to a sloping route of winding $(2,-m)$ and vertical circles of winding $(0,1)$. The vertical loop based at $x$ meets the sloping route again halfway round, at parameter $x+1/2$. Thus the two visits compare settings made at different times. The player can have arbitrary memory and know the entire tour.

Write $X$ for the first horizontal traversal's cost divided by $\sqrt2$, ignoring the inserted loops, and $Y_i$ for a vertical loop's cost divided by $1/A$. Repeatability makes the horizontal path of settings identical modulo turns on subsequent traversals. Insertions end at their own starting settings, so the horizontal pieces form a continuous path on the handle torus after omitting insertions. It is enough to prove
$$
 \frac{X-1}{K}+\frac1n\sum_{i=0}^{n-1}\frac{Y_i-A}{B-A}\ \ge\ 1-o(1).
 \tag{1}
$$
Indeed every $Y_i\ge A$, and the horizontal fraction of free length tends to $(B-A)/(B-A+K)$. Multiplying the two normalized contributions by their actual free length fractions makes the coefficients of the two excesses tend to the same positive number. This gives limiting factor at least $R$.

Straighten the unwrapped handle segments between consecutive sampled crossings on the horizontal loop, preserving their endpoint increments. This can only reduce $X$. We use that reduced $X$ from now on. Write $T(x)$ for the resulting piecewise linear $t$-coordinate along the loop. If its integer winding is nonzero then $X\ge H$ by convexity and (1) holds. Assume $X<H$, so $T$ is periodic, and form
$$
 W(u)=2(T((u+1)/2)-T(u/2)).
$$
Then $W(u+1)=-W(u)$. Let $F(s)=(f(s)-1)/K$. By convexity and evenness, pairing the two halves of the loop gives
$$
 \frac{X-1}{K}=\int_0^1 F(T'(x))dx\ge\int_0^1 F(W'(u)/2)du.
$$

At the halfway crossing of the $i$th vertical loop the shared coordinate increment $t$ differs from $W(i/n)/2$ by a half-integer with fractional part $1/2$. If that loop has nonzero integer winding in $t$ then $Y_i\ge B$. Otherwise its two half-loop mean slopes are opposite, with absolute value at least $(1-|W(i/n)|)_+$. Use convexity of $g$ on each half and monotonicity of the even convex average $[g(t)+g(-t)]/2$ for $t\ge0$. With
$$
 Q(a)=\min\left(1,\frac{[g(t)+g(-t)]/2-A}{B-A}\right),
 \qquad t=(1-a)_+,\quad a\ge0,
$$
we obtain $(Y_i-A)/(B-A)\ge Q(|W(i/n)|)$. This is also valid at $|W|>1$ because the right side then vanishes.

The sample mean differs from the integral by at most $2HJ/(A n(B-A))$. Indeed the Lipschitz constant of $Q$ is at most $J/(B-A)$ and $\int_0^1|W'|\le2\int_0^1|T'|\le2X/A$. This gives a uniform error even for programs changing with $n$. It remains to prove the following inequality for every such antiperiodic $W$.
$$
 \int_0^1\left(F(W'/2)+Q(|W|)\right)\,du\ \ge\ 1.
 \tag{2}
$$

In particular once (2) holds, let $E_n=2HJ/(A n(B-A))$ and $\eta=h_n\sqrt D/(h_n\sqrt D+n)$. The exact finite tour has price at least
$$
 \eta+(1-\eta)A+\min(\eta K,(1-\eta)(B-A))\max(0,1-E_n).
$$
This follows by multiplying (1) with error $E_n$ by the smaller excess coefficient. To reproduce the example use **crossing_tour(3, 50)** from the checker. Each returned pair is one straight visible increment, with both pointers starting at zero.

### Paying for the hidden reversal

For $z\ge0$ put
$$
 \Lambda(z)=\frac A K\sqrt{1-(1-Kz)_+^2}.
$$
The pointwise estimate $F(s)+z\ge\Lambda(z)|s|$ follows from the supporting lines of $\sqrt{1+A^2s^2}$, using intercept $(1-Kz)_+$. Let $p=\max|W|$. The continuous function $|W|$ has period one, takes value zero by antiperiodicity and travels between zero and $p$ at least twice per period. For **any** $0\le k\le Q(p)$ the left side of (2) is therefore at least
$$
 k+\int_0^p\Lambda(Q(a)-k)\,da. \tag{3}
$$
Indeed subtract $k$ in the integrand and apply the pointwise estimate to $W'/2$. Integrate along the two passages, with absolute speed. If $p\ge1$, total variation and Jensen alone give $\int F(W'/2)\ge F(p)\ge1$.

**A short scalar certificate for $m=3,5$.** Divide $[0,1]$ into 64 equal cells. If $(j-1)/64\le p\le j/64$, set $k=Q(j/64)$. Since $Q$ is nonincreasing, (3) is at least
$$
 k+\frac1{64}\sum_{i=1}^{j-1}\Lambda(Q(i/64)-k).
$$
For $k=1$ this is one. For $k<1$ the lower bounds exceed $1.05$ at $m=3$ and $1.008$ at $m=5$. The [rational certificate](../../lab/test_drive_opt.py) checks these finite inequalities with outward square-root bounds. This bounds every possible peak, including peaks between sample points.

**All odd $m\ge7$.** Use the simpler lower envelope
$$
 Q(a)\ge Q_0(a)=\min(1,(c-a)_+/\ell),\qquad
 c=1-1/\sqrt D,\quad \ell=(B-A)/J,\quad v_0=c-\ell=1-B/J.
$$
This follows from $[g(t)+g(-t)]/2\ge Jt$ and $A/J=1/\sqrt D$. Both $\ell,v_0$ are positive. Up to $p=v_0$ simply use $k=1$. From $v_0$ to $c$ put $s=(p-v_0)/\ell$ and $k=1-s$. For $p\ge c$ use $s=1,k=0$. In all cases left to check, (3) is at least one provided
$$
 v_0\Lambda(s)+\ell\int_0^s\Lambda(t)\,dt\ge s,\qquad 0<s\le1.
$$
For $s\le1/K$ use $\Lambda(t)\ge(A/K)\sqrt{Kt}$ on that interval. After division by $s$, the arithmetic-geometric mean bound gives a lower bound of $2A\sqrt{2 v_0\ell/(3K)}$. This exceeds one. Indeed $K<A$, $A v_0\ge(m-1)/\sqrt{2D}\ge6/\sqrt{102}$ and $\ell\ge1-2/m\ge5/7$.

Above $1/K$ the left side minus $s$ is affine since $\Lambda$ is constant there, so only $s=1$ remains. The quarter-circle integral gives the equivalent test
$$
 1-\frac1{\sqrt2}\ge \frac1{H+A}+\frac{A\ell}{K}(1-\pi/4).
$$
For $m=7,9$ direct substitution verifies it even with $\pi$ replaced by $3.14$. For $m\ge11$, $A v_0>1-1/\sqrt2$ gives $A\ell<K$, and $1/(H+A)\le1/\sqrt{246}$. This proves the last inequality, hence (2) and Theorem 1. The tour bound holds for every successful program, so random choice cannot improve the worst expectation against fixed requests.

## Completing the family of gear ratios

**Theorem 2.** Allow all positive coprime $r,m$. Set $D=2r^2+m^2$, $A=\sqrt{D/2}$, $H=\sqrt{1+D/2}$ and $J=D/\sqrt2$. Choose integers $s,h$ with $rh-ms=1$ and
$$
 \lambda=(2rs+mh)/D\in[-1/2,1/2].
$$
Adding $(r,m)$ to $(s,h)$ changes $\lambda$ by one, so such a choice is always possible. Set $G=\sqrt{1+J^2\lambda^2}$. Then the exact worst total factor with advance knowledge is as follows.

| Gear ratios | Advance factor |
|---|---:|
| $r=m=1$ | $(1+\sqrt2)/\sqrt3$ |
| $r=1$, odd $m\ge3$ | Theorem 1 |
| $r=1$, even $m$ | $H$ |
| $r\ge2$ | $G$ |

The first row is the [balanced shared drive theorem](../departure/advance_control.md#sharp-factor-for-every-number-of-pointers), since sign changes and permuting handles turn this device into two individual drives and one common drive.

For the remaining proof use $p=(1,-1,0)$, $z=(s,s,h)$ and $v=(r,r,m)$. The same representation $px+zy+vt$ gives the same visible pair $(2x,y-mx)$ and squared handle norm $2x^2+y^2/A^2+D(t+\lambda y)^2$. This follows by projection onto $v^\perp$ and the Bézout identity. The unit $y$-loop forces price at least $G$ since $t$ must be integral and $|\lambda|\le1/2$.

For even $m$ the reading lattice is generated by $(1/2,0)$ and $(0,1)$. On the first generator $t$ must have fractional part $1/2$, because $r$ is odd and $m$ even. This forces price at least $H$. Both $t=\pm x$ respect the resets. Their equal mixture has mean squared ratio at most $\max(H^2,G^2)$ since the two cross terms cancel. This bounds mean length ratio as well.

For odd $m$ the extra reading period is $(1/2,1/2)$ beyond integral pairs. Its required $t$ is $h/2$ modulo one, since $1+s+rh$ and $h+mh$ are even. Uniqueness modulo one follows from primitivity of $v$. If $h$ is even then $t=0$ works on all returns with factor $G$. Otherwise $t=\pm x$ both work and their equal mixture gives the same upper bound $\max(H,G)$ as before.

Finally, for $r=1$ choose $s=0,h=1$, giving $G=A$. For $r\ge2$ one has $s\ne0$ and
$$
 |\lambda|=\left|\frac{s}{r}+\frac{m}{rD}\right|\ge\frac{D-m}{rD}\ge\frac1{\sqrt D}.
$$
For the last step, $(D-m)^2-r^2D=D(r^2+m^2-2m)+m^2>0$. Thus $G\ge H$, proving every remaining entry. The same answers hold in expectation against fixed routes.

These devices also cover every integer two-by-three matrix onto the integer lattice with primitive invisible direction having two equal nonzero absolute entries and a third nonzero entry. After signs and permutations the direction is $(r,r,m)$. The two readout maps identify the same quotient lattice with the integer plane, so differ by a unimodular change of visible coordinates. It preserves the timing of all returns and the free denominator computed from the handles.

## What two stopped sliders can remember

The [one-slider obstruction](../departure/advance_control.md#a-single-hard-stop-assembly-erases-the-advantage) raises a different question. Can redundant hidden coordinates restore a whole continuum of starts after slipping? The timing and available coupling matter.

**A reset experiment.** Start two sliders at the same unknown position $b\in[0,1]$. Apply a common stroke $u(t)$ beginning and ending at zero. One slider follows $u$, the other $-u$. Both have stops at zero and one, with immediate inward motion on reversal and outward motion lost. Only the current two positions survive. At the end a single fixed coupling of the sliders is allowed to act, with no observation by the player.

For an explicit timed puzzle, drive a phase pointer once around a circle, reserving the last quarter to engage the coupler. A cam supplies the signed stroke on the first three quarters. The scored returns are **every** visible phase revisit. For one lap there is just the closing return. Repeating the same lap with the same program checks all intermediate revisits too. A keeper may inspect the hidden marks. There is no opportunity to correct an earlier return inside the stroke.

**Theorem 3.** A deterministic reset of both sliders for every $b$ is possible exactly for strokes staying entirely in $[0,1/2]$ or entirely in $[-1/2,0]$. The same continuous piecewise linear coupling works in both cases, independently of the turning points and amplitude. Its optimal worst amplification of Euclidean position errors as an endpoint reset map is exactly two. No number of additional identical unit-gain copies driven by either sign can raise the amplitude threshold.

**Proof.** Let $\max u=\beta\ge0$, $\min u=-\alpha\le0$. For $\alpha+\beta\le1$ the pre-coupling readings are
$$
 x=\operatorname{clip}(b,[\alpha,1-\beta]),\qquad
 y=\operatorname{clip}(b,[\beta,1-\alpha]).
$$
Indeed subtract the running displacement from the first slider. On each monotone interval the corrected value is clamped into $[-u,1-u]$. These intervals have a common intersection, so successive clamps equal the clamp onto their intersection. The second slider has the signs reversed. Polygonal approximation gives the same formula for continuous strokes under the scalar stop convention. If the span ever reaches one, both outputs have already lost their dependence on $b$ at that time, by the same calculation on the prefix.

When both extrema are nonzero and span is below one, every $b\in[0,\min(\alpha,\beta)]$ yields the same pair. When just one side is used, write its amplitude as $a$. Up to interchange the outputs are $\min(b,1-a)$ and $\max(b,a)$. For $a>1/2$ the interval $[1-a,a]$ is lost. Additional copies reproduce the same pair of observations, so no common operation on that state can restore every start.

For $a\le1/2$ the central interval $[a,1-a]$ retains both coordinates. Below it, both readings are at most $1/2$ and the smaller is correct. Above it, both are at least $1/2$ and the larger is correct. The continuous rule
$$
 R(x,y)=\operatorname{median}(x,y,x+y-1/2)
$$
therefore recovers $b$ in all cases. Move the pair linearly to $(R,R)$ during the final phase. On the reachable states $R$ stays constant throughout this correction since one slider is already correct and the other stays on the same side of the midpoint. This can be specified as an ideal follower rule with min, max and addition. It needs no stored copy of the start. The coupling is important. If it is omitted, neither independent clipped coordinate that has lost a range of starts can recover it by later common inputs alone.

The vector-valued reset is continuous and affine on finitely many regions. Its coordinate gradients come from $(1,0),(0,1),(1,1)$, so its global Lipschitz constant is at most two. At amplitude $1/2$, starts zero and one give pairs $(0,1/2)$ and $(1/2,1)$ for a positive stroke. They must be mapped to $(0,0)$ and $(1,1)$. This forces factor two even for a nonlinear rule.

This experiment has dissipative stops and a distinct reset phase. It does not authorize a hidden correction while a visible reading is held fixed, or prove feasibility for arbitrary looping pointer requests with repeated intermediate returns.

### Resetting at every intermediate reading

Here is a second, stronger challenge with a different coupling. Make the signed drive coordinate $u$ itself the visible reading. Start at $u=0$ with the same unknown pair $(b,b)$. Require **every** continuous request in $[-a,a]$ to return both sliders exactly on every revisit, including during a reversal. Outward strokes away from zero must still obey independent clipping. On inward strokes a passive latch may hold a slider at its end stop using the current drive and the opposite slider. The keeper sees both sliders. The player supplies only $u$ and receives no hidden measurement.

**Latch theorem.** The exact largest amplitude in this model is $a=1/2$. No separate reset phase or extra hidden memory is needed.

For $u=t\ge0$ the desired state is
$$
 (x,y)=(\min(1,b+t),\max(0,b-t)).
$$
Outward clipping already does this. On an inward stroke the mechanism uses only the following rules.

* At the upper stop $x=1$, keep $x$ there as long as $y+2t>1$.
* At the lower stop $y=0$, keep $y$ there as long as $x<2t$.
* Release on equality. A released slider follows its ordinary signed drive.

When $b+t>1$ the other slider is $y=b-t$ since $t\le1/2$, so the first latch holds exactly until $b+t=1$. When $b<t$ one has $x=b+t$, so the second latch holds until $b=t$. At the simultaneous corner $b=t=1/2$ both release immediately. The negative side uses $t=-u$ and exchanges slider roles. Crossing zero restores the common position. The formulas prove the rules first on finite monotone segments and then on arbitrary continuous requests by uniform polygonal approximation, since both slider coordinates are Lipschitz functions of $u$. All revisits agree. The drive need never pause to let the latches catch up in this idealized model.

For $a>1/2$ an outward stroke just beyond $1/2$ already sends an interval of starts to $(1,0)$. No deterministic continuation using only that pair and the common drive can restore them on returning to zero. This proves sharpness. The inward gates are extra mechanical assumptions. With ordinary unlatched stops a reversal generally loses the reading-to-pose correspondence.

## When does preview help for general integer gears?

There is a complete yes-or-no test even in many cases where the exact improved price is unknown.

**Theorem 4.** Take any full-row-rank integer mixing matrix $M$ onto the integer lattice. Write $P=M^\mathsf{T}(MM^\mathsf{T})^{-1}$ for the free lift. Choose an integer right inverse $S$ minimizing
$$
 C=\max_{\|Pw\|=1}\|Sw\|.
$$
The [finite tour theorem](../departure/hidden_control.md#the-price-of-resetting-at-every-return) identifies this with the deterministic causal worst total factor. If $C=1$ it is already optimal with preview. Suppose $C>1$ and the maximizing input direction is unique up to sign. Then the following are equivalent.

1. Knowing the entire route in advance gives no improvement.
2. The maximizing direction is a rational ray, and on its primitive integer vector $w$ the displacement $Sw$ is a shortest integer lift of $w$.
3. One straight closed route by itself forces cost $C$.

**Proof.** Condition 2 forces cost $C$ on that straight route by net displacement, giving 3 and hence 1. For the reverse implication, any competing integer right inverse $S'$ with smaller cost at the maximizing direction gives a strict improvement by a small mixture. On neighborhoods of both maximizers the new cost is strictly smaller than the old. On the compact remainder the old cost is uniformly below $C$, so a sufficiently small positive weight keeps the mean below $C$ there too. Choose the cheaper whole program after seeing the route, as in Theorem 1.

If the direction is rational, every integer lift of its primitive vector $w$ can be achieved by some such $S'$. Add to $S$ a kernel vector times an integer row whose dot product with $w$ is one. If the direction is irrational, the values of integer rows on a vector in that direction are dense in the real line. Indeed two nonzero coordinates have irrational ratio, so integer combinations give arbitrarily small positive numbers by pigeonholing fractional parts. Take a basis of the real kernel made of integer vectors. Add to $S$ a sum of their products with independently chosen integer rows. The resulting right inverse can send that direction arbitrarily close to the free lift, strictly improving its cost. This proves 1 implies 2.

**One-dimensional kernel in any number of wheels.** Let $v$ be its primitive integer generator, $D=v\cdot v$, and $a$ a shortest integer vector with $a\cdot v=1$. Put $h=a\cdot a$. When $Dh>1$ form the nonzero vector $u=a-hv$ and let $g$ be the greatest common divisor of its coordinates. The exact no-improvement criterion is
$$
 \boxed{gD\ \ge\ 2(hD-1).}
$$
In that case the advance price is $\sqrt{Dh}$. With strict reverse inequality a mixture of two programs already improves on the deterministic causal price. This test includes fully unequal gains.

Indeed every integer right inverse gives the projection $SM=I-va^\mathsf{T}$ for some integer Bézout vector $a$, and conversely. The difference from the identity has integer columns in the primitive kernel. Conversely the projection descends to the quotient by the kernel and is integer on the visible lattice by surjectivity. On free handle displacements $z\perp v$ the squared output is $\|z\|^2+D(a\cdot z)^2$. Its maximum ratio squared is $Dh$, achieved only along the projection of $a$ when $Dh>1$. Thus a shortest Bézout vector is optimal and the unique worst line corresponds to the output $u=a-hv$. The primitive input is $M(u/g)$ since $S$ and $M$ identify the visible integer lattice with the integer points of $a^\perp$. Compare $u/g$ with all translates by integer multiples of $v$. It is shortest exactly when $|(u/g)\cdot v|\le D/2$, giving the displayed criterion.

For example $v=(2,3,5)$ and $v=(2,3,4)$ both allow the shortest choice $a=(-1,1,0)$. In the first case $g=5$ so one straight loop forces $\sqrt{76}$. In the second $g=1$ and preview strictly improves on $\sqrt{58}$. This distinction uses only the primitive invisible motion and ordinary Euclidean wheel travel.

## Checks and prior work

Run **python -B -m unittest lab.test_drive_opt**. The small scalar comparisons use rational bounds. Additional tests exercise the winding coordinates, the inserted crossings, the formulas for the three programs, the integer preview test and positive and negative reset cases. They provide no physical validation.

[Repeatable generalized inverse control](https://mountainscholar.org/items/0873c47a-a65a-4f91-8cbf-9406f139a367) already treats a tradeoff between repeatability and local optimization for redundant manipulators. Our tests charge all travels on a single announced route and allow different commands on different requests. The lower bound uses a reversal inequality across sampled crossings. [Hubig, Suchandt and Adam](https://opg.optica.org/josaa/abstract.cfm?uri=josaa-19-1-64) discuss phase unwrapping costs in network flows. Here even the phase at each visited vertex can be chosen by the player.

The [scalar stop model](https://dml.cz/bitstream/handle/10338.dmlcz/134031/MathBohem_126-2001-2_10.pdf#page=4) is established hysteresis theory. The recovery questions here concern copying an unknown initial coordinate back into both sliders with a fixed endpoint coupling, or retaining the full response curve with two inward latches. No novelty claim, Lean proof, prototype or player test is supplied. For primitive kernels with three distinct nonzero absolute entries, Theorem 4 decides whether preview helps. The general value of the price when it does help remains open here.
