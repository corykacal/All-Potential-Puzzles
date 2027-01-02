# Realizing an entire finite diagram with slack in every travel limit

A point moves through a closed three-dimensional solid. A fixed upper limit on $x$ travel and upper limits on travel along fixed projections of the $y,z$ plane select the solution space. **Every limit can move independently within an open interval**, including the one on $x$. No exact equality of travel is required. Backtracking in height is legal, and height has no separate meter.

**Theorem.** Take a finite diagram of finite simplicial complexes and strictly commuting simplicial maps over finitely many coordinatewise grades in $r\ge1$ coordinates. One fixed solid realizes the diagram up to natural equivalence of its full affordable timed path spaces. One adjustable limit per grade coordinate suffices. If the [grade and face poset](filtration.md#the-finite-diagram-theorem) has $n>0$ elements and longest chain of size $h$, the construction below needs at most $1+n-h$ permanent limits. There is also an exact realization with a translating piece of positive volume and fixed orientation.

Changing the limits independently within the stated neighborhoods preserves the comparison at each grade. For a diagram of inclusions, choose the perturbed vectors monotonically. For instance, share each dial setting across all grades having the same value of that coordinate, with disjoint intervals for different settings. The theorem concerns changes to meters on the **same geometry**. It makes no assertion about stability to wall errors.

## A weighted construction

Choose $n$ stages and $p\ge1$ rows of rational weights $0\le w_{ji}\le1$. Write
$$
\delta=1/(4n),\quad \phi(u)=\min(1,u/\delta),\quad
M=3n+3,\quad s_j=3j,\quad S=3p+3 .
$$
A path is any continuous position on $[0,1]$ including contact and pauses. Use uniform distance. Let $V_f$ denote total variation of $f$ on the whole path. Set
$$
C_j=2n\left(S-1+\sum_\ell|s_\ell-s_j|\right).
$$
The limits are
$$
V_x\le 2(nM-c),\qquad V_{y-s_jz}\le C_j+2b_j,\qquad
n\delta<c<1,\quad b_j\ge0.
$$

The result will be the geometric complex
$$
K_b=\left\{F\subseteq[n]:\sum_{i\in F}w_{ji}\le b_j\text{ for every }j\right\}.
$$
Its empty realization is allowed. The proof uses the [two-meter profile construction](two_meter_sphere.md#straightening-every-affordable-path) and a sliding maximum operation to straighten height while respecting all projected variations.

### Solid and motion

Stage height is $H=4+2p$. Put stages end to end in $z$ from 0 to $nH$. Start a continuous piecewise affine baseline $B(z)$ at zero. Each stage consists of an entrance of length two with slope 1, slots $j=1,\ldots,p$ of length two with slope $s_j$, then an exit of length two with slope $S$. The point starts at $(0,0,0)$ and finishes at $(0,B(nH),nH)$.

In a piece of length two take $0\le t\le2$ from its lower end. The following closed regions are united, so both descriptions are available at shared heights.

* **Entrance.** The $x$ interval is $[-1,0]$ on the first half and $[-1,M]$ on the second. Require $\kappa-1\le y-B(z)\le\kappa$ with $\kappa=1-t/2$.
* **Slot $j$ of stage $i$.** Here $M-1\le x\le M$. With $d=\min(t,2-t)$ require
  $$
  \max\{-1,w_{ji}\phi(M-x)-2(1-d)\}\le y-B(z)\le 2d.
  $$
* **Exit.** The $x$ interval is $[-1,M]$ on the first half and $[-1,0]$ on the second. Use the entrance inequality with $\kappa=t/2$ except on the last exit, where $\kappa=0$.

Thus the two $y$ bounds at each meeting of consecutive stages are $B$ and $B+1$. At either end of the complete slot strip they are $B-1$ and $B$. The $y$ width is everywhere at least one. Splitting each piece in half, and each positive-weight slot also at $x=M-\delta$, gives at most $n(4+4p)$ full-dimensional rational convex polytopes with connected total interior. At changes in the $x$ interval the neighboring sections overlap across a rectangle of positive area.

### Witnesses

For settings $u_i\in[0,1]$ use height $z=nHt$. Let $\lambda_i(z)$ equal one on the slots of stage $i$, fall linearly to zero over the adjacent unrestricted half-entrance and half-exit, and be zero elsewhere. The canonical position at height $z$ is
$$
x=\sum_i(M-u_i)\lambda_i(z),\qquad
y=B(z)+
\begin{cases}
d w_{ji}\phi(u_i)&\text{in slot }j\text{ of stage }i,\\
0&\text{elsewhere}.
\end{cases}
$$
The extra term satisfies the slot inequalities since $0\le w_{ji}\phi(u_i)\le1$. These paths spend
$$
2(nM-\textstyle\sum_i u_i),\qquad
C_j+2\sum_i w_{ji}\phi(u_i).
$$
For projection $j$, all earlier slots decrease in projection and all later ones increase. The slope gaps are three and the extra term has absolute slope at most one. The chosen slot rises and falls by its extra term. The two outer ramps contribute $2(s_j-1)+2(S-s_j)$ per stage.

## Extracting settings from every affordable play

Clamp $x$ below at zero by interpolation. This preserves legality, cannot increase $V_x$ and leaves the other readings fixed. Let $x_i(t)$ be the clamped $x$ during stage $i$ and zero elsewhere. It is continuous in time and in the path, since inside the height bands about stage joins it vanishes. Set
$$
X_i=\max_t x_i(t),\qquad u_i=M-X_i .
$$
Each stage is crossed, so $0\le u_i\le1$. The stage variations add, even with infinitely many retreats. To see this, refine finite sample partitions for all stages together, inserting a zero between samples in different stages by continuity of height. The increments of $x$ on the refinement then count the separate stage increments without cancellation. Taking suprema and using the triangle inequality gives equality. Therefore $V_x\ge 2\sum_i X_i$ and $\sum_i u_i\ge c$.

**Projection lower bounds.** For row $j$ choose visits in order to the stage start, start of slot $j$, midpoint of that slot, end of that slot and stage end. These visits exist in order across all stages regardless of height reversals. Use the signed successive differences of $y-s_jz$ with signs $-,+,-,+$. They sum to at most the variation. The two stage ends have positive coefficients, so their $y$ lower bounds $B$ suffice, using the fixed endpoint for the final one. Both slot ends have negative coefficients and $y\le B$ there. The midpoint has positive coefficient and $y\ge B+w_{ji}\phi(u_i)$ because $x\le X_i$. On the witness all these inequalities are tight and the projection is monotone on each of the four portions. This gives the claimed simultaneous lower bounds.

Consequently the exact setting space is
$$
U_{c,b}=\left\{u\in[0,1]^n:\ \sum_i u_i\ge c,\quad
\sum_i w_{ji}\phi(u_i)\le b_j\text{ for all }j\right\}.
$$
We must still prove that replacing a motion by its witness preserves the topology under these limits.

## A sliding maximum lemma

For a continuous function $f$ let
$$
T_a f(t)=\max_{\max(0,t-a)\le q\le t} f(q),\qquad 0\le a\le1.
$$
If $f$ and $g$ attain their respective maxima at time one, then
$$
V_{T_a f-T_a g}\le V_{f-g}.
$$

**Proof.** Take a finite partition and remove redundant samples until the sampled differences alternate strictly between peaks and valleys. If the variation sum is zero there is nothing to prove. Keep the two endpoints, where the original and transformed differences agree. For every interior peak choose a time achieving the maximum of $f$ in its window. At this chosen time $f-g$ is at least the sampled difference. For each interior valley choose a maximizer of $g$, getting the reverse inequality.

The chosen times are ordered. If adjacent interior choices were reversed, both would belong to both windows, since their left and right ends move forward. The valley window would then have an $f$ maximum at least as high as the peak's, and the peak window a $g$ maximum at least as high as the valley's. This contradicts strict alternation. Thus the original variation dominates the sampled sum. Take the supremum.

The operators vary continuously in the function and in $a$, by the uniform norm and uniform continuity of each input. The same argument works for any continuously advancing pair of window endpoints with the required endpoint readings.

[SlidingMaximum.lean](../../proofs/SlidingMaximum.lean) proves a stronger bound. Both ends of each window can advance arbitrarily and the maxima need only be attained. No endpoint matching is needed. For every sampled output, `Gauge.partition` constructs an ordered input sample with one extra point whose variation dominates it. At each step it keeps the unused difference to a selected extremum as credit. `Gauge.total_variation` transfers a common upper bound for all input partitions to the output. For finite trailing windows, `wider` also shows that widening can only decrease variation. Continuity and application to the housing remain mathematical arguments.

## A deformation that needs no tight caps

**First hold $x$ high across the slots.** Set $\alpha=2n+1,\ \beta=M-1$ and
$$
\theta_i(t)=\operatorname{clip}_{[0,1]}
\left(\frac{\min\{\max_{v\le t} x_i(v),\max_{v\ge t} x_i(v)\}-\alpha}{\beta-\alpha}\right).
$$
Each profile rises weakly to one and falls weakly to zero. It equals one on every visit to the open slot strip and between such visits. A positive profile requires $x_i(t)>0$. Indeed, two values above $\alpha$ with a zero between them would spend more than $2(X_i+\alpha)$ in this stage. The total excess available above $2\sum X_i$ is at most $2(\sum u_i-c)\le2n$. Thus distinct positive profiles do not overlap.

Interpolate $x$ to $\sum_iX_i\theta_i(t)$ keeping $y,z$ fixed. Inside the slots this only increases $x$, which relaxes the lower bound on $y$. In reset bands it stays zero. In the remaining rooms $x$ can vary freely. The new $x$ variation is $2\sum_i X_i$, and convexity of variation controls the interpolation.

**Next remove backtracking.** For the fixed extracted $u$, freeze $x=X_i$ in all slot inequalities and call the resulting lower and upper bounds on $y$ respectively $L(z),U(z)$. On the entire height range these are continuous nondecreasing functions. In a slot their slopes are at least $s_j-2$, and the entrance and exit slopes are positive. The seams agree. The original $y,z$ satisfy these bounds, and both reach their global maxima at time one since $U(nH)=B(nH)$.

Hold the new horizontal $x$ path fixed and move $(y,z)$ to $(T_a y,T_a z)$ as $a$ runs from zero to one. The lemma with $f=y$ and $g=s_jz$ controls every projection simultaneously. The bounds $L(T_a z)\le T_a y\le U(T_a z)$ follow by taking maxima on each window.

Here is why the unchanged $x$ fits all the intermediate heights. Each lies between $z(t)$ and the furthest height reached so far. Any interior slot-strip height in this interval was visited by time $t$ and will be visited again at or after $t$ by continuity and the final endpoint. Hence $\theta_i(t)=1$ there. If a profile is positive, the current height is already outside the open reset bands in its stage. The running maximum cannot have passed into the next open reset band. That would require the profile to have reached one in the slots and then zero in that reset, precluding any later positive value. Thus every intermediate reset height has $x=0$ whenever required. At a step in the bounds the larger section is legal.

**Finish at the canonical path.** Height is now nondecreasing. Interpolate $x$ to its witness formula at this height. Both paths agree where the narrow intervals require it and both have variation $2\sum X_i$. Now interpolate $y$ to its witness formula at this height. Sections are intervals and the new projected variations attain the lower bounds proved above. Finally interpolate the height clock to constant speed along the witness. Every step is continuous on timed paths and respects the original limits. Extraction after canonical realization is the identity. This proves the equivalence with $U_{c,b}$ using formulas independent of the caps.

## Why the comparison persists on open intervals

The simplex realization of $K_b$ lies in $U_{c,b}$. To return, subtract $\delta$ from every coordinate, keep the positive parts and normalize. At least one survives because $c>n\delta$. Each survivor already paid its full weight in every row. Straight interpolation stays feasible because small coordinates only decrease, the other charges cannot increase, and both endpoint sums are at least $c$. On the complex this interpolation stays in the original face. All comparison maps commute with inclusions.

For the [finite diagram theorem](filtration.md#the-finite-diagram-theorem), take the $n$ grade and face pairs as stages. A permitted support must be a chain and all its grades must be below or equal to the query grade. Here are rows with explicit margins.

* Choose one longest chain of size $h$. For each stage outside it, give that stage weight one, its incomparable stages weight $1/h$ and all others zero. Set $b_j=1+1/(2h)$. Every chain costs at most one. Every incomparable pair has a member outside the chosen chain, so at least one row charges it $1+1/h$.
* For grade coordinate $j$, sort the distinct values and index them $0,\ldots,L_j$. Give each stage of value $v$ the weight $a_j(v)=(h+1)^{\operatorname{rank}_j(v)-L_j}$. At query value $v$ set its allowance to $(h+1/2)a_j(v)$. An eligible chain costs at most $h a_j(v)$. A single ineligible stage costs at least $(h+1)a_j(v)$.
* Take $c=1/2$. If every level is empty, instead use one dummy stage permanently rejected by a single unit-weight row at allowance $1/2$. Give it zero in all adjustable rows.

In actual variation units an independent error of absolute value less than
$$
\min\{1/2,\ 1/h,\ \min_{j,v}a_j(v)\}
$$
in each limit preserves every required decision and keeps $n\delta<c<1$. Use $h=1$ for the dummy case. The grade and face projections and the natural comparison between subdivisions and input complexes in the diagram theorem finish the argument, including vertex mergers. Positive tolerance can be small when a coordinate has many levels.

For example, the [four-point square](../../lab/filtration.py) gives $n=9,h=3$, six permanent chain tests, two adjustable projections and the single $x$ limit. The constructor emits 288 full-dimensional cells. Every cap has tolerance at least $1/4$ with a strict error bound. In particular monotone changes throughout these ranges preserve both ways of merging the four initial points into two pairs.

### Keeping the witness off the walls

Every point of every displayed complex has a representative strictly inside the solid at **all intermediate times**. This is a statement about a family of witnesses for the diagram with the indicated margins. The endpoints remain fixed on the boundary.

Use a common small $\epsilon>0$ and replace each simplex coordinate $u_i$ in the witness formula by $\epsilon+(1-2\epsilon)u_i$. This places the high $x$ value strictly inside its interval. At every other integer height use $x=-\epsilon$ except at the fixed endpoints. Choose $y-B$ at the integer heights as follows:

* At internal stage joins take $+\epsilon$. At an entrance midpoint take zero.
* At slot ends take $-\epsilon$. At slot midpoints take the new weighted rise plus $\epsilon$.
* At exit midpoints take zero except at the last exit, where it is $-\epsilon$. Keep both outer endpoints unchanged.

Join linearly within each half. For $0<\epsilon<1/2$ the inequalities defining the actual walls are strict at the stated intermediate heights, including the narrower interval at each step. They stay strict on open segments by affine interpolation, since $x$ is constant in each slot. The path bills depend continuously on $\epsilon$ and the original simplex point. At $\epsilon=0$ all displayed simplex points have strict slack in every limit. Compactness and finitely many grades give a uniform positive perturbation preserving those limits. Varying the perturbation from zero gives a homotopy of the entire witness family. A compact time interval away from the two endpoints even gives uniform positive clearance on that family.

## Which stages can be partially active?

At a rational setting use $F=\{i:u_i>\delta\}$, $G=\{i:u_i\ge\delta\}$ and $H=\{i:u_i>0\}$. These are respectively the stages retained by normalization, charged at full price and active at all. With the strict margins above, **exactly** the patterns
$$
\varnothing\ne F\subseteq G\subseteq H,\qquad G\in K_b
$$
occur. Put the coordinates in $F$ at one, those in $G\setminus F$ at threshold and those in $H\setminus G$ at a sufficiently small positive rational, using zero elsewhere. Conversely mass forces $F$ nonempty and the full charges force $G$ affordable. In particular, a stage forbidden by itself may still move slightly. Each pattern cuts out a convex region, since the saturation function on each coordinate is affine there.

There is a useful segment test. Take two feasible rational endpoints $x,y$ with a common denominator $D$ for the coordinates of $y$. Put $m=(4n+1)D+1$. The entire half-open segment $[x,y)$ stays feasible with the pattern of $x$ exactly when $(x+my)/(1+m)$ has that pattern. A coordinate strictly on the wrong side of a boundary at $y$ misses it by at least $1/(4nD)$, so the probe catches the change. Otherwise the affine regions extend to the endpoint by continuity.

[StableRows.lean](../../proofs/StableRows.lean) proves these statements for rational data and rational interpolation, along with the observed charges, sharp grid margins and normalization segment. It takes finite samples of the visits as hypotheses. The geometric argument supplying them for arbitrary paths and the continuous homotopies are outside that proof.

## A moving solid

Write $R$ for the center region above. As in [the extremal tip method](../universal/probe_tips.md), replace the housing by $R+P$ and allow translation only. Take $P$ to be the convex hull of the rectangle $[-a,a]\times\{0\}\times[-d,d]$ and tips $(0,\pm K,0)$ with
$$
a>0,\qquad 0<d<1,\qquad K\ge 4na+(S+2)d .
$$
Its legal centers are exactly $R$. Membership in $R$ suffices by construction. For necessity the global $z,x$ bounds hold by comparing extrema. For an $x$ violation in a narrow height band, choose a height within $d$ of the proposed center height so that every source height within $d$ of the chosen one stays in that same band. For an internal band choose the point closest to its midpoint, since its length is at least two. For a clipped first or last reset use the outward extreme, ignoring source heights outside the global range. The corresponding rectangle edge at $x=\pm a$ cannot be covered from that band.

Finally extend the $y$ bounds to every $x\in[-1,M]$ by the same slot formula. They are continuous across seams, with absolute slopes bounded by $4n$ in $x$ and $S+2$ in $z$. If a proposed center violates the upper bound, consider its positive $y$ tip. Any covering source point at horizontal and height offsets $\Delta x,\Delta z$ would have a $y$ offset at least
$$
K\max(|\Delta x|/a,|\Delta z|/d)\ \ge\ 4n|\Delta x|+(S+2)|\Delta z|.
$$
This follows directly from the rectangular sections of $P$. It preserves the strict violation. The negative tip handles the lower bound. Thus all center trajectories and comparisons persist for this positive-volume piece.

## Reproduction and limits

Run **python -B lab/test_stable_diagrams.py**. The [rational code](../../lab/test_stable_diagrams.py) builds convex cells by affine inequalities. It checks 64 weighted witness paths by clipping complete segments, exercises a height reversal and checks 6,561 pairs of short sequences at four window lengths. It compares threshold windows against actual chain lists on the square, two maps of circles and an empty diagram. It also clips a perturbed square witness at $\epsilon=1/10000$ and verifies strict meter slack. The moving-piece statement is analytic.

The construction extends [weighted slots](face_meters.md) and [stable simplex skeletons](two_meter_sphere.md). The tests concern ideal geometry with boundary contact allowed. No physical trial or force model has been supplied. The continuous geometric argument is outside the Lean checks. To reduce the number of permanent limits, see [colored subdivisions](incidence_limits.md) and [graph switches](../universal/merger_slots.md).
