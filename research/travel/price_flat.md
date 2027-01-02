# A flat profile at equality

**The deformation survives the exact endpoint.** At the first budget that pays for a full backward traversal of the plateau, a continuous choice of the old cut time is impossible. But a continuous shortening of the motion *before* choosing that time resolves the obstruction. The shortening also works for unequal approach and exit lengths.

A [second sharp result](#any-number-of-mutually-exclusive-labels) concerns paid controls. For mutually exclusive ordinary controls with two cheapest prices $d_1,d_2$, a compatible apex of price at most $p+2d_1+d_2$ suffices through all budgets. Any larger price permits additional routes distinguished by winding.

## Closed budget theorem

Use the [flat suspension puzzle](../spaces/sublevel_prior.md#the-priced-motion). Let $K\subset\mathbb R^n$ be compact and nonempty with continuous $h:K\to(0,\infty)$ and $m=\min h$. Allow arbitrary $0<a<b<1$. Set
$$
w=b-a,\qquad c=(a+b)/2,\qquad
p(q)=\min\{q/a,\ 1,\ (1-q)/(1-b)\}.
$$
A pose is $(q,p(q)u,y)$ with $0\le q\le1$, $u\in K$ and $y=p(q)h(u)$. The player moves continuously from the first pole to the other, allowing pauses and reversals. The label $u$ is readable away from the poles. Pay total variation of progress and height only,
$$
C=\operatorname{Var}(q)+\operatorname{Var}(y).
$$
Observe the full timed play on $[0,1]$ with the uniform topology. For **every**
$$
B\le B_* =1+2m+2w
$$
the space of plays with $C\le B$ strongly deformation retracts onto the canonical plays $q(t)=t$ with constant label satisfying $1+2h(u)\le B$. A single homotopy works throughout the closed range. Each play's price is nonincreasing along it. With positive travel weights $P,Q$ on progress and height, divide by $P$ and rescale height by $Q/P$, giving cutoff $P(1+2w)+2Qm$.

For the symmetric profile the [tent example](../spaces/sublevel_prior.md#sharpness-of-the-flat-profile-guarantee) excludes a uniform positive extension over all heights. The new result is inclusion of the endpoint, with no regularity assumption on the unpriced motion beyond continuity.

## Why the old cut cannot be selected continuously

Write
$$
F(t)=\max_{s\le t}q(s),\qquad G(t)=\min_{s\ge t}q(s).
$$
The [earlier straightening](../spaces/sublevel_prior.md#an-exact-window-for-a-flat-profile) only needs $F(\tau)\le b$ and $G(\tau)\ge a$. But even these weak inequalities admit no continuous selector on the whole endpoint sublevel.

Fix a minimum label and take polygonal progress with readings $0,b,a,1$ at the four equally spaced times. For small $\varepsilon>0$ change the two internal readings to either of
$$
\left(b+\varepsilon,\ a+(1+m/(1-b))\varepsilon\right),
\qquad
\left(b-(1+m/a)\varepsilon,\ a-\varepsilon\right).
$$
In each case the saved progress exactly pays for the extra height variation. Both sequences cost $B_*$ and converge uniformly to the same play. The first forces any valid cut before time $1/3$. The second forces one after $2/3$.

## Finding the descending middle

Every play under consideration reaches the plateau. Thus $\operatorname{Var}(y)\ge2m$ and the total downward variation of progress is at most $w$. In particular $F-G\le w$ at each time. Write
$$
R=\min_t \max\{b-F(t),G(t)-a\}.
$$
This nonnegative continuous function vanishes exactly when the play reaches $b$ and later returns to $a$. Both envelopes are nondecreasing, and continuous in the path and in time.

Fix constants
$$
d=\min(a,1-b),\qquad M=m+w,\qquad
K_0=1+6M/d,\qquad
\eta=\min\{d/4,\ w/[32(K_0+1)]\}.
$$
When $R<\eta$, choose a time $T$ by the weighted mean of time with density
$$
(F-b+\eta)_+\,(a+\eta-G)_+\,(\eta-|q-c|)_+ ,
\qquad x_+=\max(x,0).
$$
The denominator is positive. Indeed there is a visit above $b-\eta$ followed by one below $a+\eta$. Between the two, a visit to $c$ has all three factors positive.

Put $f=F(T)$ and $g=G(T)$. Then
$$
|f-b|<\eta,\qquad |g-a|<\eta,\qquad |q(T)-c|\le3\eta .
$$
The first two factors stay positive throughout the interval spanned by positive-density times, by monotonicity. Use $F-G\le w$ for the opposite inequalities. For the third bound take positive-density times on either side of $T$. From a peak before the earlier time to a trough after the later one the net drop exceeds $w-2\eta$. Total upward variation between them is therefore at most $2\eta$. This bounds $q(T)$ from above by the earlier reading plus $2\eta$, and from below by the later one minus $2\eta$. The weighted mean depends continuously on the play.

No command uses the times of a maximum or minimum. Such times are used only in the proof.

## Two clips pay for one another

Let $A=(b-f)_+$ and $D=(g-a)_+$. In the neighborhood $R<\eta$ form the new progress
$$
\widehat q(t)=
\begin{cases}
\min(q(t),\,\min(f,b)-K_0 A),&t\le T,\\
\max(q(t),\,\max(g,a)+K_0 D),&t\ge T .
\end{cases}
$$
Both thresholds lie in the plateau. The bounds at $T$ ensure the two prescriptions agree there with $q(T)$. Let progress interpolate linearly to this new progress, retaining the original label at every time away from the poles. Poses near the poles are unchanged. At each time both progress readings lie in one affine piece of $p$, so the height interpolates linearly to the resulting $\widehat y$.

**Progress saving.** Each half uses a monotone clipping function. On every partition of that half the sums of absolute increments along the interpolation are linear in the interpolation parameter, since corresponding signed increments have the same weak sign. Taking common refinements shows the same for variation. The lost variation is at least
$$
\operatorname{Var}(q)-\operatorname{Var}(\widehat q)\ \ge\ 2K_0(A+D).
$$
Indeed the removed positive part on either half vanishes at both ends of that half and attains at least $K_0 A$ or $K_0 D$. Its variation adds exactly to the variation of the clipped path to give the old variation, again by the common signs.

**Height cost.** If $f\le b$ and $g\ge a$, height never changes. Otherwise only one side can cross a plateau boundary, since $f-g\le w$. Consider $f>b$. Then $g>a$ and $D\ge f-b$. On the first half set $Z=(q-b)_+$, extending it by zero on the second. It vanishes at both ends. Its variation is at most $2D$. Indeed the downward variation of $q$ splits between $\min(q,b)$ and $(q-b)_+$ by monotonicity. The first term drops at least $b-g$ from a time realizing $f$ to one realizing $g$. The second thus has downward variation at most $w-(b-g)=D$, also bounding the downward variation of the restricted $Z$.

Writing $\ell=1-b$ we have
$$
\widehat y-y=y\,\frac{Z}{\ell-Z}.
$$
The maximum of $y$ is at most $M$ and its variation at most $2M$, since progress costs at least one. On $[0,\eta]$ the function $x/(\ell-x)$ has derivative at most $4/d$ and value at most $2x/d$. The product variation estimate now gives
$$
\operatorname{Var}(\widehat y-y)\le
(2M)(2D/d)+M(4/d)(2D)=12MD/d .
$$
If $g<a$ the reversed, reflected progress $1-q(1-t)$ gives the same estimate with $A$ in place of $D$ and $\ell=a$. This proof works even for infinitely many oscillations. In particular it does not bound variation of the unpriced label near either pole.

Thus increasing the clipping fraction by $s$ costs at most $12Ms(A+D)/d$ in height and saves at least $2K_0s(A+D)$ in progress. Total price never increases.

## A single deformation through the endpoint

Use a continuous piecewise linear cutoff $\chi(R)$ equal to one up through $\eta/2$ and zero from $3\eta/4$ on, interpolating between those values. Run the preceding interpolation from zero to fraction $\chi(R)$, doing nothing outside its domain. All formulas are continuous in the uniform topology. The only time split is at the continuous $T$, where the formulas agree, and the motion near either pole is unchanged. Write $\bar q$ for the resulting progress.

* For $R\le\eta/2$, $T$ is a valid weak cut of $\bar q$ by construction.
* For $R>0$, the standard mean cut of $\bar q$ using density $(b-\bar F)_+(\bar G-a)_+$ exists, where the bars denote its envelopes. In fact a positive clipping fraction strictly decreases progress variation when $R>0$, because $A+D>0$ then. If no clipping occurs, $R>0$ excludes simultaneous $F=b,G=a$. In either case there is a time with $\bar F<b,\bar G>a$. To see this, when $\bar G$ leaves $a$, $\bar F$ is still strictly below $b$ by the drawdown bound and exclusion of equality. The density is positive on an interval, and its mean time is a strict cut.

Use $T$ alone through $\eta/4$, the standard cut alone from $\eta/2$ on, and interpolate linearly in $R$ between them. The acceptable times are an interval by monotonicity of the envelopes. Thus this is a continuous valid cut $\tau$ everywhere.

Finally, at deformation parameter $s\in[0,1]$ retain the portion from $s\tau$ to $1-s(1-\tau)$. Replace each outer portion by linear progress to or from the pole, holding the label at its cut fixed. A prefix ending at $(q,y)$ costs exactly $q+y$, a suffix starting there costs $1-q+y$, since the respective profile portions are monotone. The triangle inequality gives nonincreasing price as more is replaced. At a cut on its corresponding pole take the constant pole path. As a cut approaches that pole the entire replacement approaches the pole uniformly by boundedness of $K$ and $h$. This also handles vanishing time slots. At $s=1$ the common cut has plateau height and the label is fixed throughout. Interpolate monotone progress to $t$ at unchanged price.

For canonical inputs $R=w/2$, so there was no clipping and all later steps fix the path. This proves the strong deformation retraction at every budget including equality.

## A second endpoint for a compatible control

There is a related sharp answer for the [cone over two isolated labels](../universal/universal_sublevels.md#boundaries-and-checks). This time every slider is charged. Let progress cost $p>0$, the two incompatible ordinary controls each cost $d>0$, and the compatible apex cost $c_\star>0$. The canonical label diagram classifies all budgets by a **single strong deformation retraction exactly when**
$$
c_\star\le p+3d.
$$
This resolves the two-label cone test. The general bound for arbitrary complexes remains open.

Write $P=p/2$, $X=z_1-z_2$, $Y=2q-1$, $r=|X|+|Y|$. The ordinary controls are the positive and negative parts of $X$ and the apex is $1-r$. Thus the pose lies in the unit diamond. Plays run from $(0,-1)$ to $(0,1)$ with price
$$
E=d\,V(X)+P\,V(Y)+c_\star V(r)
$$
where $V$ denotes total variation. A canonical play $S(u)$, $-1\le u\le1$, has $Y=2t-1$, $X=u(1-|Y|)$. Its price is
$$
L(|u|)=2P+2d|u|+2c_\star(1-|u|).
$$
The budget convention here is that every intermediate play stays within the original price. This suffices for one strong deformation on every sublevel.

### Winding and the label

If a play hits the center, set $u=0$. Its price is at least $L(0)$. Otherwise lift its direction around the boundary of the diamond, starting at the bottom and counting one unit per quadrant, positive through the right side. Its endpoint is an odd multiple of two. Write $\rho_0=\min_t r(t)>0$.

For endpoint $2s$ with $s=\pm1$, set $u=s\rho_0$. The play hits $Y=0$ with $|X|\ge\rho_0$. Thus $V(X)\ge2\rho_0$, $V(Y)\ge2$ and $V(r)\ge2(1-\rho_0)$, giving $E\ge L(\rho_0)$. Any other endpoint forces at least three horizontal-axis hits with alternating signs, separated by two vertical-axis hits. Then $V(X)\ge6\rho_0$ and $V(Y)\ge2+4\rho_0$. Consequently
$$
E\ge L(0)+2\rho_0(3d+p-c_\star)\ge L(0).
$$
Set $u=0$ in this case too. These choices vary continuously because the lifted endpoint is locally constant away from center hits and $|u|\le\min r$. On canonical plays the chosen label is the original label.

If $c_\star>p+3d$, the [boundary traversal counterexample](../universal/universal_sublevels.md#boundaries-and-checks) applies. At price $3(p+2d)$ the center is inaccessible, yet lifted endpoints $2,-2,6,-6$ occur. Only the first two occur canonically. This proves the upper limit is necessary even for homotopy equivalence.

### Projecting to an inner diamond

First construct a budget-preserving homotopy $H$ to $S(u)$ fixing the central canonical play $S(0)$. A final local adjustment will fix every canonical play.

Put $\rho=|u|$. If $\rho>0$ project each pose to signed coordinates $(x,y)$ in the same quadrant on the diamond of radius $\rho$. Retain the original signs and set
$$
|x|=\frac{d\min(|X|,\rho)+P(\rho-\min(|Y|,\rho))}{d+P},\qquad
|y|=\rho-|x|.
$$
This respects both axes since $r\ge\rho$. For $\rho=0$ use $x=y=0$. The projected angular travel satisfies
$$
dV(x)+PV(y)\le dV(X)+P V(Y)-2P(1-\rho).
$$
Indeed on the inner diamond $V(x)=V(y)=V(|x|)$, since passing through zero whenever a sign changes preserves variation under absolute value. Apply the triangle inequality to the formula for $|x|$. Clipping $|Y|$ at $\rho$ removes at least $2(1-\rho)$ in variation, since it starts and ends at one and reaches zero. Monotone clipping and its excess split variation exactly.

Supply the two radial parts by the monotone functions
$$
A(t)=\left(\min_{s\le t}(-Y(s))-\rho\right)_+,\qquad
D(t)=\left(\min_{s\ge t}Y(s)-\rho\right)_+ .
$$
Move by pointwise linear interpolation to $(x,y-A+D)$. At each time the old and new poses lie in a common closed quadrant. Radius is affine there, so variation convexity controls all interpolants. The new radius is $\rho+A+D$. Both radial terms have variation $1-\rho$ and disjoint positive regions. Adding them costs at most $2P(1-\rho)$ on the second coordinate. Their radius cost is $2c_\star(1-\rho)$, at most the old radius cost for direct endpoints. If $\rho=0$ the total projected price is $L(0)$, already proved affordable even when the original radius stayed positive.

### Straightening the angular part

The remaining operations keep this same angular and radial bound. In the formulas below keep representing the motion as $(x,y-A+D)$ with radius $\rho+A+D$.

1. Write $A_*=(1-\rho-2t)_+$ and $D_*=(2t-1-\rho)_+$. Interpolate the radial terms to $\min(A,A_*)$ and $\min(D,D_*)$. Both stay monotone with their endpoint values, and their supports only shrink.
2. For $\rho>0$ move the angular path into the central time interval $[(1-\rho)/2,(1+\rho)/2]$ by precomposing with the clock that runs linearly from zero to one on that interval and is constant outside it. Interpolate the clocks linearly from the identity. If the initial radial term is positive, the clock only moves earlier, where $Y$ was negative throughout, so $y$ cannot oppose the radial term. The final term is symmetric. Angular variation is unchanged.
3. Within that interval interpolate the lifted angular coordinate to the straight traversal from zero to $2s$, measured in quadrant units with linear parametrization along each side. For any continuous lifted angle $\psi$ on this diamond, angular travel equals $(d+P)\rho V(\psi)$. This follows by subdividing into pieces with angle oscillation below one quadrant, inserting each intervening axis between sampled endpoints, and refining partitions. Convexity of scalar variation proves the bound. The lift has the stated endpoint since the original and projected directions lie in common quadrants, joined without passing through zero.
4. Interpolate the radial terms to $A_*,D_*$, now disjoint from the interior angular motion. For $\rho=0$ skip the angular steps, keeping the same radial rules. At $\rho\to0$ all angular coordinates have size at most $\rho$, so no uniform bound on angular speed or number of turns is needed.
5. The resulting path costs $L(\rho)$. Interpolate to $S(u)$ in the common quadrants, since both paths cross the horizontal axis at time $1/2$ and otherwise have the same weak signs. This preserves the price bound.

Every operation is continuous in the uniform topology. Away from zero radius, the lifted angles depend continuously on the path by the circle covering, and at zero the preceding size bound applies. The operations fix $S(0)$. For every canonical input $S(u)$ the **whole trace** of $H$ stays pointwise in the same closed quadrants as $S(u)$. In particular the clock compression respects both time halves and the canonical angular path passes the horizontal axis at the middle time.

### Fixing the canonical paths throughout

For completeness, the following local modification upgrades the preceding homotopy equivalence to a strong deformation retraction. For each sign $s$ put
$$
J=(sX)_+,\quad P_-(t)=\min_{v\le t}|Y(v)|,\quad
P_+(t)=\min_{v\ge t}|Y(v)|,\quad
m_s=\min_t(J(t)+P_-(t)+P_+(t)).
$$
At most one $m_s$ is positive. Positivity implies all horizontal-axis crossings have sign $s$, hence $u=s\rho\ne0$. In that open set put $m=m_s$ and form
$$
W(t)=\frac{
\min(m,\min_{v\ge t}(J(v)+P_+(v)))+
\min(m,\min_{v\le t}(J(v)+P_-(v)))-m}{m}.
$$
As in [the chamber compression](../universal/universal_sublevels.md#how-to-remove-reversals-without-exceeding-the-budget), $W$ rises from zero to one, stays there between the first and last zeros of $Y$, then falls to zero. Before the first zero the second minimum equals $m$ and the first is at most $J(t)$. After the last zero the roles reverse. Between the zeros both minima equal $m\le J(t)$. Thus $mW\le J$ throughout.

A local deformation $G$ interpolates the pose to
$$
(s\rho W,\ \operatorname{sign}(Y)(1-W)).
$$
This is continuous even at zeros of $Y$, remains in common quadrants with the input, and has price $L(\rho)$ since its second coordinate is nondecreasing and its first makes one excursion. Finish by interpolating the new second coordinate to $2t-1$ and setting the first to $u$ times one minus its absolute value. This keeps price $L(\rho)$. On $S(u)$ the formulas give $m=\rho$ and $W=1-|2t-1|$, so $G$ fixes these paths.

Put $m=\max(m_+,m_-)$, $e=\|\gamma-S(u)\|_\infty$ in diamond coordinates. For $m>0$ set $z=e/m^2$. Use continuous piecewise linear weights $\chi,\nu$ in $[0,1]$. Let $\chi=1$ up through $z=1$ and zero from $z=2$ on. Let $\nu=1$ at zero and zero from $z=1$ on. Interpolate across each transition. For $m=0$ set both weights to zero.

* First run $G$ to fraction $\chi$, skipping it when $\chi=0$. Denote the resulting path by $\beta$.
* Then at homotopy parameter $v$ use $(1-\nu)H(\beta,v)+\nu S(u)$. When $\nu>0$, $\beta=S(u)$, so the common-quadrant property for the canonical trace of $H$ guarantees the price bound. When $\nu=0$, simply run $H$ on $\beta$.

Where $m\to0$ with $\chi>0$, one has $e\le2m^2$. Running extrema are nonexpansive, so comparison with $S(u)$ gives $|m-\rho|\le3e$ and $W$ differs uniformly from $1-|2t-1|$ by $O(e/m)$ by the displayed formula. Thus the entire $G$ motion converges to $S(0)$, which $H$ fixes. This proves continuity across the only possible singularity. The two stages fix every canonical input, end canonically and respect every budget. This completes the two-label cone theorem.

## Any number of mutually exclusive labels

**Sharp price theorem.** Take $k\ge2$ mutually incompatible ordinary labels, priced $0<d_1\le d_2\le\cdots\le d_k$, and one compatible apex. The necessary and sufficient condition for a single strong deformation onto canonical plays through all budgets is
$$
\boxed{c_\star\le p+2d_1+d_2.}
$$
This includes unequal prices, even when some ordinary choices cost more than the apex.

Write $X_i=z_i$ for the ordinary coordinates and $X=\sum_i X_i$. At most one $X_i$ is positive. Set $Y=2q-1$ and $r=X+|Y|$, so the apex reading is $1-r$. A canonical play on branch $i$ with peak $\rho$ costs
$$
L_i(\rho)=2P+2d_i\rho+2c_\star(1-\rho),\qquad P=p/2 .
$$
All branches share $S(0)$ at $\rho=0$.

**Angular graph.** On a positive radius, the directions form a graph with two vertices, bottom and top, joined by $k$ distinct edges. Give edge $i$ length $2(d_i+P)$. On a diamond of radius $\rho$ use the same two straight sides as before in each branch. Angular travel has exactly $\rho$ times the graph length. Each side has travel $(d_i+P)\rho$ and transitions between different edges pass through a graph vertex. More explicitly the map from the graph into poses preserves the lengths of paths: on a small vertex star the distance between two different branches along the graph is the sum of their distances to the vertex. A partition crossing branches can be refined by inserting a time at that vertex. Use the analogous insertion at each side change in one branch. Uniform continuity gives a subdivision into finitely many such neighborhoods. Taking suprema proves the equality, including repeated reversals.

Away from the center lift the direction path to the universal covering tree from a chosen bottom vertex. It ends over the top. The unique simple joining path projects to an odd list of edges with consecutive indices different. Its length is a lower bound for lifted angular travel. The list is locally constant by covering theory. A one-edge list chooses that branch and $\rho=\min r$. For longer lists or a center hit choose $\rho=0$. The resulting peak vector is continuous as before.

**Weighted projection bound.** For this estimate only, first project at radius $R=\min r>0$, even for longer lists. Apply the inner diamond formula separately on each branch with $d=d_i$. At common vertices all projected ordinary readings are zero. The resulting path has the same lifted endpoint, by linear interpolation within the branches avoiding the center. Its angular travel costs at most
$$
\sum_i d_i V(X_i)+P V(Y)-2P(1-R).
$$
Indeed for a partition leg whose two readings are in branch $i$, the difference of projected ordinary magnitudes times $d_i+P$ is bounded by
$$
d_i|\Delta\min(X_i,R)|+P|\Delta\min(|Y|,R)|.
$$
This bounds the sampled angular charge when the signs of $Y$ agree weakly, since the projected vertical magnitude is $R$ minus the projected ordinary magnitude. Refine any partition into small neighborhoods of the **original** directions. In a vertex neighborhood $Y$ has fixed sign, so for different branches insert an intervening time on the common axis. Inside one edge the branch is fixed, so for opposite vertical signs insert an intervening zero of $Y$. These are finitely many insertions by uniform continuity. Summing and using clipping of $|Y|$ proves the estimate.

For a one-edge list this estimate and $V(r)\ge2(1-R)$ give $E\ge L_i(R)$. A longer list has at least three edges. Their prices sum to at least $2d_1+d_2$ because consecutive edges differ. Therefore
$$
E\ge 2P+2c_\star+2R(p+2d_1+d_2-c_\star).
$$
Under the proposed bound this pays for the central play. Conversely the three full arcs $1,2,1$ with radius one attain the corresponding cost $6P+2(2d_1+d_2)$. If the price bound fails, this lies strictly below center access and the lifted list cannot deform into any canonical play. Thus homotopy equivalence by inclusion already fails.

**Deforming the whole path.** Use the previously chosen $\rho$, which is zero on longer lists. Perform the inner projection, radial terms and clock compression just as for two labels. For $\rho=0$ the central price suffices. When $\rho>0$ there is just one edge in the reduced list. In the angular step interpolate on unique tree segments from the lifted path to the constant-speed simple joining path in the central time interval. Tree interpolation is continuous and its distances are bounded by the corresponding convex combination of the initial and final distances. For common starting point this follows from the shared initial segment of the two geodesics. For arbitrary pairs insert a third geodesic sharing the first starting point and the second endpoint, then apply the triangle inequality. Thus angular travel stays within the same bound after projecting down. Its endpoint path travels along the single chosen branch, crossing $Y=0$ at the middle time. Lifts of uniformly close paths are uniformly close, using finitely many evenly covered neighborhoods along the fixed path. For canonical input the angular interpolation stays on the original edge and respects the two time halves. These observations give precisely the preceding homotopy $H$ and its canonical-trace property.

In the local adjustment use $J=X_i$ and $m_i$ in place of the signed coordinate and $m_s$. A positive $m_i$ forces branch $i$ from first to last horizontal-axis crossing, by the minima formula. The earlier and later pieces stay respectively in the bottom and top stars of the graph, so the reduced list is that single edge. At most one $m_i$ can be positive. Assign $\rho W$ to this branch and zero to every other branch. Wherever it is positive the original branch is the same, hence the linear pose interpolation remains legal. All estimates and the cutoff argument carry over with $m=\max_i m_i$ and the ordinary peak vector in place of the signed label. This proves the stated sharp result. It does not decide cases allowing arbitrary faces among ordinary controls.

## All components even above the sharp apex price

For these same mutually exclusive controls, drop the price condition. Write $B_c=p+2c_\star$. At any budget $B<B_c$ there is **one contractible component for each odd list** of indices with unequal consecutive entries and
$$
\ell=\sum_{\text{entries }i}(p+2d_i)\le B.
$$
All these labels persist under inclusions below $B_c$. At $B\ge B_c$ the entire play space is contractible.

Indeed below center access the weighted projection bound gives $E\ge(1-R)B_c+R\ell$ for the full reduced list. Hence $\ell\le E$. Follow the angular and radial construction at $\rho=R$ regardless of list length, straightening in the tree to the full simple joining path. Up through the fourth angular step this never exceeds $E$. The resulting path consists of the two linear radial pieces with the reduced angular walk between them. Increase its radius continuously from $R$ to one, using the same central interval of width equal to the radius, with constant angular speed there. Its bill $(1-\rho)B_c+\rho\ell$ decreases to $\ell$. This contracts the entire locally constant class to a fixed boundary traversal. Each listed word occurs by this traversal. At or above $B_c$ simply use the zero-radius projection for every play. The projected price is $B_c$, the linear interpolation respects the budget, and the radial rules finish at $S(0)$.

## Prior work and exact checks

[Colding and Minicozzi, §1.2](https://msp.org/gt/2008/12-5/gt-v12-n5-p01-s.pdf#page=4) construct a curve-shortening operation for piecewise geodesic closed curves. [Ganor, §6](https://arxiv.org/pdf/2410.04572#page=42) studies fixed-endpoint Sobolev paths using a square-root energy filtration. The flat-profile proof instead uses only variation of the two priced readings, so uncharged labels need not be rectifiable. The [parallel slider argument](../departure/slider_escape.md#parallel-lanes-with-a-shared-terminal) already uses interpolation in a covering tree. Here the projection must also account for the travel lost in changing radius. These comparisons do not establish publication priority.

Run `python -B lab/test_price_flat.py` for [exact rational checks](../../lab/test_price_flat.py). The flat cases include 126 polygonal progress paths across three profiles, both orientations of small overhangs, multiple excursions and constant-height corrections. The checker integrates the two cut densities piecewise by polynomial arithmetic. It also checks 30 approaching paths forcing incompatible old cut times. In the compatible-control case it tests 477 short paths on the half grid plus six longer winding witnesses at three price pairs. The unequal-price checks enumerate reduced edge lists through length seven for three and four ordinary labels and test the projection bound on eighth-grid pairs.

These are finite tests. The continuous deformation and exact thresholds are mathematical proofs. No new Lean verification, mechanical realization or physical trials are claimed.
