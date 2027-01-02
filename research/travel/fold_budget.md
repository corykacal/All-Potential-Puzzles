# The low bridge and the folding arm

Push an upright articulated arm under a low bridge, then stand it upright again. How much travel lets you replace one solution by another **continuously**, while every intermediate solution still clears the bridge?

Two settings of a four-link arm give exactly the same cheapest motions, including the full tip trajectory. At first the six ways to bend become connected. More travel produces a sphere of solutions in both settings. A longer last link lets the player shrink this entire sphere to one solution at an exact price. With the short link, **no amount of travel suffices**.

This note computes the homotopy type of the **whole** timed solution space throughout a specified budget range, including reversals. With $n$ moving links one ceiling can produce $2^n-1$ distinct changes in that range. These are mathematical puzzle designs with a nominal collision model. No prototype or player trial is claimed.

## A challenge with four links

Set the first three lengths to one. Use either a short final link $L=1/20$ or a long one $L=1/4$. Raise the short arm's base by $1/5$ so the two upright tips coincide. Both arms must lose $a=1/8$ in height to pass. Push the base six units along its rail. Add one unit of score for each radian turned by **each bar against the vertical**, in either direction. An angle can increase and decrease many times. Every turn counts.

Let $b$ set the score cap $6+2b$. Here is the answer up to $b=1.4$. Each row starts at the exact value defined below. The decimals are for orientation.

| Start of range | $b$ approximately | Short arm | Long arm |
|---|---:|---|---|
| $0$ | 0 | Empty | Empty |
| $\tau_1$ | 0.505361 | Six points | Six points |
| $\tau_2$ | 0.710842 | Seven circles | Seven circles |
| $\tau_3$ | 0.869061 | One 2-sphere | One 2-sphere |
| $\sigma_0$ | 1.047198 | Same | One 2-sphere and two isolated points |
| $\sigma_1$ | 1.152450 | Same | One 2-sphere and ten circles |
| $\sigma_2$ | 1.251148 | Same | Fifteen 2-spheres |
| $\sigma_3$ | 1.343944 | Same | One 3-sphere |

Joined circles and spheres share a basepoint up to homotopy. Each point in the six-point row represents a contractible component of timed motions. A circle represents a closed sequence of solutions that cannot yet be shrunk to a single solution.

For example, start with a cheapest bend on the first bar. Turn it gradually into a cheapest bend on the second bar. The least possible worst score is $6+2\tau_2$. To change a bend to its opposite, go via a different bar. Rotating directly through upright in the tunnel would hit the bridge. The same second threshold suffices.

## The carriage and the collision rule

The carriage translates along $x$ from $-D$ to $D$ and stays on that rail. In the transverse $yz$ plane the vector of bar $i$ is

$$
(\ell_i\sin\theta_i,\ \ell_i\cos\theta_i),\qquad \ell_i>0.
$$

All hinges have parallel axes along $x$ and turn freely. The first pivot is carried by the rail. The other pivots follow the preceding bar. Record the continuous angles from the upward vertical, lifting each turn from initial angle zero. These are absolute orientations. Charging the rotations relative to adjacent links would give a different puzzle. The player sees the carriage, the links and the score, with no private state.

A play is a continuous motion on $[0,1]$, upright at both ends, in the uniform topology. Pauses, simultaneous changes, reversals and revisiting an endpoint are allowed. The score is

$$
V=\operatorname{TV}(x)+\sum_i\operatorname{TV}(\theta_i).
$$

Write $P_b$ for the plays with $V\le 2D+2b$. Work first with $0\le b\le B<\min(C,\pi/2)$ and $D>C>0$. Since $\operatorname{TV}(x)\ge2D$, every final lifted angle is zero, as a full revolution would exceed the budget. Going to a pose and coming back in angular coordinates gives $\sum_i|\theta_i(t)|\le b$ at every time. Thus every bar rises strictly, without installing individual angle stops. The lifts depend continuously on the path by the local angle charts along a compact interval.

Define the shortening

$$
\Phi(\theta)=\sum_i\ell_i(1-\cos\theta_i).
$$

The collision rule throughout this window is

$$
|x|<C \quad\Longrightarrow\quad \Phi(\theta)\ge a
$$

for a positive required lowering $a$. Boundary contact is allowed. The exterior stations are clear at every pose in range.

Here is a finite-thickness geometry for that rule. Give each bar a capsule profile of radius $r$ in its own narrow axial layer inside $[x-w,x+w]$. Use disjoint layers in chain order, ideal pivot bearings and pins of radius at most $r$ connecting adjacent layers. The cylindrical end cap at the last tip spans the **whole** axial interval with transverse radius $r$. Take

$$
0<w<C,\qquad 2r<(\min_i\ell_i)\cos B.
$$

Consecutive joint heights differ by more than $2r$, separating nonincident parts in height. Adjacent bars have separate layers and meet at their shared bearing. Put the guide below the base pivot with only its bearing in the arm field. The top of the cap is as high as any moving part. Let the bridge occupy $|x_{\rm world}|<C-w$ above a horizontal underside at the upright cap top minus $a$, spanning the entire lateral reach. Choose its underside above the guide. The cap overlaps that slab axially exactly for $|x|<C$. Its highest point then tests the required lowering, and when clear the entire arm fits. For the example take

$$
D=3,\quad C=2,\quad B=1.4,\quad w=0.1,\quad r=0.003.
$$

The rail is captive. Out-of-plane tilting, removal of pins, deformation, friction, bearing play and the design of a physical travel meter are outside this model. At larger budgets additional contacts may occur. The tip still has to clear the bridge.

## Why a single pose describes every affordable motion

Let $U_b=\{\theta:\|\theta\|_1\le b,\ \Phi(\theta)\ge a\}$. The spaces $P_b$ and $U_b$ are homotopy equivalent, compatibly with increases of $b$ in the window. The thick bridge enables a continuous choice of one valid pose even if the player reverses often. This gives a geometric alternative to the recovery of designated families in [one slider](../spaces/slider_stack.md).

Fix $0<d<C-B$. For every play give time $t$ weight $w(t)=\max(0,d-|x(t)|)$ and take

$$
T=\frac{\int_0^1 t\,w(t)\,dt}{\int_0^1 w(t)\,dt}.
$$

The denominator is positive by continuity and passage through zero. The average is continuous in the play. Between the first and last visits to $[-d,d]$, reaching either end of the gate would cost at least $2(C-d)$ in excess translation. Indeed, the total backward travel is $(\operatorname{TV}(x)-2D)/2\le b$, and such an excursion requires at least $C-d$ backward. Hence the entire time interval containing the weighted samples and their mean lies inside $|x|<C$. Likewise the prefix through $T$ stays in $x<C$ and the suffix stays in $x>-C$. This argument includes long pauses outside the support of the weight.

Evaluation $R(p)=\theta(T)$ lands in $U_b$. Conversely $J(u)$ bends linearly to $u$ at $-D$, crosses at fixed $u$ and straightens at $D$, using equal thirds. Its cost is $2D+2\|u\|_1$ and $RJ$ is the identity.

To deform the original play to $JR$ use three continuous steps.

1. Insert a pause at $T$ throughout the middle third, rescaling prefix and suffix linearly onto the other thirds. Interpolate from the identity clock to this nondecreasing clock. Variation is unchanged.
2. Keeping angles fixed, interpolate the entire carriage path toward one that waits at $-D$, crosses linearly on the pause, then waits at $D$. On the prefix each occupied position only moves left. A formerly clear exterior pose stays outside, and an interior one already fits. The suffix works in reverse. The middle always uses the valid pose $R(p)$. Convexity of variation bounds the translation charge by the interpolated costs, hence by the old cost.
3. At each exterior station interpolate its angular path to the straight segment between its endpoints. The angular ball is convex and variation again cannot increase.

All maps are continuous for uniform paths, without assuming that variation is a continuous functional. The same maps work for all the stated budgets. The proof uses the thickness and a translation charge. A thin screen with costless returns would require a fresh argument.

**How thin can one safely make this bridge?** The [general rail theorem](../spaces/filtration.md) gives a sharper sufficient bound. For feasible budgets with $B<\pi/2$ one can replace $B<C$ by $B-b_{\min}<2C$, where $b_{\min}$ is the least total bend clearing the bridge. The biggest backward drop $M$ of $x$ is at most $B-b_{\min}$ because every play pays at least $2b_{\min}$ in angles. Set $F(t)=\max_{s\le t}x(s)$ and $G(t)=\min_{s\ge t}x(s)$. Since $F-G\le M$, the unique root of

$$
F(T)+G(T)+(2C-M)(T-1/2)=0
$$

has $F(T)<C$ and $G(T)>-C$. The left side is strictly increasing with opposite signs at the ends. Its root varies continuously as all three extrema vary continuously. The three deformation steps then apply unchanged. For our example $b_{\min}=\tau_1$, so even $C=0.45$ suffices, with the same $w$.

## Computing the exact critical prices from the lengths

Take the unit $\ell^1$ sphere in $\mathbb R^n$. Its simplices choose a nonempty support $I$ of bars and one sign for each chosen bar. A face point $y$ gives the fraction $|y_i|$ of total bending assigned to each, with $\sum |y_i|=1$. For $b>0$ write

$$
A_b=\{y:\|y\|_1=1,\ \Phi(by)\ge a\}.
$$

Taking directions is a homotopy equivalence $U_b\to A_b$. On each ray the shortening strictly increases with radius up to $B$, so the affordable radii form a closed interval. One can move to its upper endpoint $b$, or to its lower endpoint $\rho(y)$ defined by $\Phi(\rho(y)y)=a$. The latter is continuous on $A_B$ by strict monotonicity and compactness, and gives a section independent of budget. For $b=0$ all these spaces are empty.

Keep each closed simplex on which **every** point is in $A_b$, forming a subcomplex $K_b$. A single test decides this for support $I$, independent of signs. Compute

$$
m_I(b)=\min_{\substack{u_i\ge0,\ i\in I\\ \sum_{i\in I} u_i=b}}
\sum_{i\in I}\ell_i(1-\cos u_i).
$$

Keep the simplex exactly when $m_I(b)\ge a$. The objective is strictly convex in this range. For $b>0$ its unique minimizer has all coordinates positive. Moving a small amount from any positive coordinate to a zero coordinate would decrease the objective. Equating derivatives therefore gives

$$
\sum_{i\in I}\arcsin(h/\ell_i)=b,\qquad
m_I(b)=\sum_{i\in I}\big(\ell_i-\sqrt{\ell_i^2-h^2}\big).
$$

There is a unique solution $0<h<\min_{i\in I}\ell_i$ because the first sum increases from zero to at least $\pi/2$. Thus $m_I$ increases strictly. To get the critical budget $t_I$, solve the second sum equal to $a$ and read the first sum. If $m_I(B)<a$, that face stays out throughout the window. A proper enlargement of $I$ strictly lowers the minimum at any fixed $b>0$, by the same transfer to a zero coordinate. All faces of a newly admitted simplex arrived earlier.

**Why this tests the full solution type.** In a simplex failing the test, the minimizer lies in its relative interior and is unsafe. Radially push the safe portion away from it to the boundary. Convexity makes the shortening nondecreasing along each such outward ray. This deformation fixes the boundary, so the projections agree on shared faces. Process failing simplices from highest dimension down, skipping empty safe portions. No passing simplex contains a failing face. The result retracts $A_b$ onto $K_b$. This is the convex-complement argument of [Adiprasito and Björner, Proposition A.2.1 in this version](https://people.kth.se/~bjorner/files/Lefschetz.140119.pdf#page=20), here with explicit centers.

The maps

$$
P_b\xrightarrow{R} U_b \xrightarrow{\theta\mapsto\theta/\|\theta\|_1} A_b
\xleftarrow{\ \mathrm{inclusion}\ } K_b
$$

are levelwise homotopy equivalences commuting with budget inclusions. This is why the calculations below track old families as well as counting new ones. The face projections themselves need not commute. A point $y$ of the complex always gives the concrete play $J(\rho(y)y)$.

## A formula for every integral persistence interval

The lengths also predict **which families survive each increase**. Sort indices $1,\ldots,n$ by nonincreasing length, breaking ties once. Use $t_I=+\infty$ for a support absent throughout the window. For every nonempty proper support $I$, let $p$ be its first missing index. In reduced homology the rule is

$$
\boxed{\quad [t_I,t_{I\cup\{p\}})\quad
\text{in degree }|I|-1,\quad
\text{multiplicity }2^{|I|-p+1}.\quad}
$$

Intersect these intervals with the closed budget window. Omit empty intervals. For the full support add one generator in degree $n-1$ from its activation through the end of the window. An interval here means a copy of $\mathbb Z$ carried unchanged between any two budgets in it, with zero group outside. These summands give the entire reduced homology diagram in nonnegative degrees. For example, at $\sigma_2$ the three supports containing the last link and two unit links supply $2+4+8=14$ new sphere classes, all ending at $\sigma_3$.

**Proof.** If a support is present, replacing one index by a missing longer link preserves admission. For every bend allocation the replacement only increases the shortening. In combinatorial terms the unsigned supports form a shifted complex. Choosing a sign for each link is the two-color inflation of this complex. See [Kalai on shifting, §3.2](https://math.huji.ac.il/~kalai/japan.pdf#page=18) and [Björner, Wachs and Welker on inflation, §6](https://www.mathematik.uni-marburg.de/~welker/preprints/fiber.pdf#page=13) for these constructions. We can do one basis change valid across the entire filtration.

Use oriented simplices in index order, with the empty face in augmented degree $-1$. On each support $I$ replace its sign choices independently by two integral vectors at each index, the positive vertex $e_i$ and the difference $d_i$ of the negative and positive vertices. Expand products multilinearly as signed sums of simplices. This is a unimodular basis with elements $v(I,J)$ using differences on $J\subseteq I$ and positive vertices elsewhere. The boundary drops a positive factor with its usual sign. Dropping a difference cancels. Thus the differential preserves $J$.

For fixed $J$ other than the full set let $p$ be the first index outside $J$. On a basis element $v=v(I,J)$ lacking $p$, let $s$ prepend $e_p$, reordering with the orientation sign. Work formally in the full complex when necessary. Then

$$
\partial(sv)=v-s\partial v=:z.
$$

Every term of $s\partial v$ replaces a positive factor by the longer or equal link $p$. These terms are present as soon as $v$ is present, even if $sv$ itself is still absent. Hence the cycle $z$ is available at $t_I$. Replace each $v$ lacking $p$ by $z$, leaving the elements containing $p$ unchanged up to sign. This is triangular with unit diagonal up to sign at **every** budget. The only differential in each pair is $sv\mapsto z$, with $sv$ arriving at $t_{I\cup\{p\}}$. The empty support gives only a degree $-1$ interval. The all-difference element on the full set is unpaired.

For a given birth support $I$ we must have $p\notin I$ and all smaller indices in $J\subseteq I$. Consequently $p$ is the first missing index of $I$, leaving $|I|-p+1$ free choices of difference positions. This proves the multiplicity and the persistence maps, including simultaneous activations.

Each generator gives a tangible family. The boundary of the simplex of positive directions on $(I\setminus J)\cup\{p\}$ joins with the two-point sign sets on each index of $J$. This is a sphere carrying the cycle $z$, up to orientation. When $I=J$ just take the join of the sign sets. At the death price the full positive simplex joins with the same sign sets to give a filling ball. Sending its points through the canonical motions realizes the contraction. Before death the nonzero integral class forbids any contraction through affordable plays.

## Recovering the mechanism from connected components

Within this class the **births of ordinary connected components alone** determine the whole filtered homotopy type in the window, up to commuting zigzags of equivalences. One must track components as the budget grows, since a birth and an unrelated merger could coincide.

Every vertex is isolated at its admission. Strict increase of the threshold under support enlargement guarantees this even with tied lengths. A higher-dimensional face attaches to preexisting vertices, so cannot create a new component. Consequently the number of components at $b=t$ containing no solution from any smaller budget is exactly twice the number of links with singleton activation $t$. This includes the very first components. Equivalently, count births in ordinary degree-zero homology using the images from earlier budgets. The natural maps established above justify reading these events on the signed complex.

For each pair of births at $t$, recover a copy of

$$
\ell_i/a=\frac{1}{1-\cos t}.
$$

These normalized lengths determine every face test by division by $a$. Links whose singleton never appears contribute no face to any $K_b$ in the window. Their number and lengths are invisible to this invariant. Thus matching the birth lists gives a fixed relabeling of all active links, identifying the signed complexes at all budgets at once. This inverse conclusion uses the freely turning arm, the common score units, and the budget coordinate $b$ after subtracting the fixed rail travel. It does not apply to arbitrary [programmable gate diagrams](../spaces/filtration.md).

## Reading the four-link answer

For a support of $k$ unit links, equal sharing minimizes the shortening. The activation is

$$
\tau_k=k\arccos(1-a/k).
$$

The first three stages on those links are the six vertices, the twelve edges and the eight triangles of an octahedron. The connected graph has $12-6+1=7$ independent cycles. Its triangular completion is $S^2$.

**Identical cheapest plays.** At fixed total bend the strictly convex objective has its maximum only at a vertex, and only a longest link attains the largest value. At budget $\tau_1$ every interior crossing pose must therefore bend just one of the three unit links by $\pm\tau_1$. This exhausts the angular allowance for reaching that pose and returning. The carriage must move monotonically, the other angles stay zero, and the chosen angle turns monotonically out and back with a plateau throughout the bridge. Conversely every such schedule works. The two link settings consequently agree on every optimal timed control path in common coordinates, even if the observer records the tip location throughout. The change of base height cancels the change of last length while that last bar remains vertical.

The short link cannot pass alone since even turning it upside down loses only $2L<a$. No simplex involving it enters the window. In the long setting let $\sigma_j$ be the activation $t_I$ for the last link and $j$ unit links, $0\le j\le3$. Thus $\sigma_0=\pi/3$. The order

$$
\tau_1<\tau_2<\tau_3<\sigma_0<\sigma_1<\sigma_2<\sigma_3<1.4
$$

follows without rounding. Proper inclusions give the within-group inequalities. Since $\cos(1/3)<23/24$, we have $\tau_3<1<\pi/3$. In the last support take $h=0.18$. The second sum in the activation test exceeds $1/8$ by direct squaring, and the first is $\arcsin(0.72)+3\arcsin(0.18)<0.82+3(0.19)<1.4$, using $\sin u\ge u-u^3/6$.

At $\sigma_0$ two isolated vertices appear, one per sign of the last bend. At $\sigma_j$ for $j=1,2,3$ each of these vertices forms a cone on the $(j-1)$-skeleton of the octahedron. The two cone interiors are disjoint since the signs cannot coexist. For $j=1,2$ the attaching maps into $S^2$ are nullhomotopic, since their images omit a point. Attaching each cone therefore adds the suspension of its base by a wedge, retaining the original sphere. Six points suspend to five circles, and the seven-cycle graph suspends to seven 2-spheres. This gives the ten and fourteen extra families. For $j=3$ the two cones cover the whole sphere as their common base, giving its suspension $S^3$. The first 2-sphere now contracts through either cone.

## A family that survives arbitrary extra motion

Take the octahedral family $y\mapsto J(\rho(y)y)$ on the first three links with the last vertical. In both settings this is a sphere of actual solutions available at $\tau_3$. The preceding inclusions prove the exact contraction threshold $\sigma_3$ for the long arm.

For the short arm, even allowing unrestricted travel cannot contract it. On every legal timed path, whenever $|x|<C$, at least one of the first three lifted angles is nonzero. Otherwise the tip is too high even with the last bar inverted. Normalize the first three lifts by their $\ell^1$ norm there. Use this direction and suspension height $x/C$ to obtain a point of $\Sigma S^2$, collapsing the entire region $x\le-C$ to the south pole and $x\ge C$ to the north pole. This evaluation is continuous in the path and time, including at the poles. It only needs the necessary cap clearance, regardless of other contacts.

Applying the evaluation to our sphere of paths gives a map from the sphere of parameters times the time interval, with each end collapsed to its own pole, to $\Sigma S^2$. Both spaces are $S^3$. On the bridge its direction is exactly $y$ and the height goes monotonically from pole to pole. Interpolating the height with $2t-1$ gives the identity up to homotopy, hence degree one. A contraction through arbitrary legal paths would deform it to a map independent of $y$, factoring through an interval and of degree zero. This contradiction proves survival. The same proof, now normalizing all four angles, protects the long arm's final 3-sphere after $\sigma_3$. We leave other possible changes beyond the window open.

## Generating arbitrarily large contrasts

Use $m\ge2$ unit links and a last link of length $a/3$ or $2a$. Compensate by the base height and keep $B=1.4$. Choose $a$ sufficiently small for the fixed $m$, and scale the radius to preserve the stated strict separation. All $2m$ cheapest signed bends and all their timed schedules agree. The sphere on the first $m$ links is $S^{m-1}$ and arrives at $\tau_m$.

To verify the ordering, $\tau_m\to0$ as $a\to0$. The long final link appears at $\pi/3$. Its final mixed support activates at a budget tending to the same limit from above. Indeed set $h=2a q$ in the activation equation and divide by $a$. The result is

$$
2(1-\sqrt{1-q^2})+\frac{m}{a}(1-\sqrt{1-4a^2q^2})=1.
$$

The second term tends uniformly to zero for $0\le q\le1$ by rationalizing the difference. Thus $q\to\sqrt3/2$ and $\arcsin(q)+m\arcsin(2aq)\to\pi/3$. The two cones kill the original sphere exactly at this last activation. Before it, both cone bases lie in a proper skeleton of the sphere, so the old sphere remains a homotopy retract. The short arm retains it forever by the same degree argument.

## Exponentially many changes with one ceiling

For $n$ links there are at most $2^n-1$ distinct homotopy changes in the stated budget window, counting first feasibility. Sign choices of a support arrive together and no other change is possible by the natural equivalences. The bound is sharp.

Choose lengths $\ell_i=2^{-i}$ for $i=0,\ldots,n-1$ and take sufficiently small $a>0$ for fixed $n$. Taylor expansion at $h=0$ in the two activation formulas gives, with $S_I=\sum_{i\in I}1/\ell_i$,

$$
a=\tfrac12 h^2 S_I+O(h^4),\qquad
t_I=h S_I+O(h^3),\qquad
\lim_{a\downarrow0} t_I/\sqrt{2a}=\sqrt{S_I}.
$$

Distinct supports have distinct binary sums $S_I$. There are finitely many, so all activations are eventually separate and within the window. At $t_I$ exactly $2^{|I|}$ simplices of dimension $|I|-1$ enter. The Euler characteristic jumps by $(-1)^{|I|-1}2^{|I|}$, forcing a change of homotopy type at every step. The bound concerns this ceiling model and count of thresholds. It gives no lower bound on human solving time or on the spacing achievable with finite manufacturing tolerances.

## Evidence and prior work

Run `py -3 -B -m unittest lab.test_fold_budget` from the repository root. The [independent checks](../../lab/test_fold_budget.py) enumerate signed simplices, compute 2,768 inclusion ranks over the two-element field, bracket activations and exercise contact examples. The proofs above supply the continuous statements.

[Farber and Schütz](https://www.maths.dur.ac.uk/users/dirk.schuetz/d15.pdf) compute Betti numbers of planar polygon spaces from lengths. [Pierce](https://arxiv.org/abs/2402.00079) treats planar robot arms with endpoint constraints including a horizontal line. Their configuration-space questions motivate the ceiling test. The extra variable here is the travel allowance on complete timed motions. The face-deletion step has the prior convex-complement proof cited above. For cones, degree and suspension see [Hatcher, Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html). Related project methods include [recovering a family from repeated midpoint hits](../spaces/slider_persistence.md), [overlapping solution families](../spaces/slider_stack.md) and [the role of additional lanes](../departure/slider_escape.md). The proposed contribution is this mechanical and scoring rule, its exact budget filtration, the indistinguishable cheapest motions and the threshold count. No claim of priority or fabrication validation is made.
