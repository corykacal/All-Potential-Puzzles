# Different keys that tie on every weighted trip

A continuum of smooth strictly convex constant-width sections can share **every minimum weighted travel price on every directed route**, yet have pairwise different answers to simultaneous travel limits on each route. Even a single transition suffices. All keys turn freely about their own centroid. The housing stays fixed.

The construction also lets a designer prescribe the shape of a savings region. The [quarter ellipse](rotor.md#the-exact-quarter-ellipse) is one instance. A smooth key can give a polygon, an inward-curved tradeoff or even a staircase.

## From a drawing to a key

Draw a continuous path from $(1,0)$ to $(0,1)$ in the unit square, moving only left or up. Include vertical and horizontal sections when needed. Require symmetry of its **image** under swapping the axes. Assume a finite concatenation of $C^2$ parametrized pieces. Let $K$ be the closed set of nonnegative points dominated coordinatewise by this path. Write $f(s)=\max\{t:(s,t)\in K\}$. Then $f$ is nonincreasing with $f(0)=1$. The drawing can pass through the origin.

Traverse the drawing in the first quarter of a period. Extend the traversal $c(u)=(g(u),h(u))$ by $c(u+\pi/2)=(-h(u),g(u))$. To make the joins twice continuously differentiable, run each piece on its own interval with normalized clock $10z^3-15z^4+6z^5$, which has zero first and second derivatives at both ends. For polygonal paths one can even use an infinitely smooth clock by integrating and normalizing $\exp(-1/(z(1-z)))$ on $(0,1)$.

Use the [rotating prism](rotor.md#a-constant-width-counterexample) with the same vertical half-height and this horizontal support function about its axis
$$
H(\phi)=r+\epsilon g(3\phi),\qquad
0<\epsilon,\qquad
\epsilon\left\|g+9g''\right\|_\infty<r,\quad r+\epsilon<a/2.
$$
Here $a$ is the lane width. Also take $\epsilon<r$. Opposite values sum to $2r$ and $H+H''>0$, so the formula describes a strictly convex section of constant width. The threefold symmetry fixes its centroid. At orientation $\theta$, the midpoint of the tight horizontal box relative to the axis is
$$
\mu(\theta)=(H(-\theta)-r,H(\pi/2-\theta)-r)=\epsilon c(-3\theta).
$$
The factor three both centers the body intrinsically and puts the second coordinate in the required phase. Reflections into all four quadrants occur because of the drawing's interchange symmetry.

## Exact budget test

Use a directed record of $j\ge1$ transitions on the [three-meter board](../universal/round_compiler.md#translation-theorem). There are $n=4j$ rows and $m=n-1$ intermediate columns. The fixed tips, ordered shaft visits, freedom to reverse, contact convention and free vertical rotations are as in [the rotating key](rotor.md). Initial and final angles can be fixed arbitrarily, without a winding constraint. Let $(X,Y,Z)$ be the simultaneous minima for a centered circular prism of the same dimensions. The readings charge only total coordinate variations of the tracked point. Convert caps to normalized demands
$$
S=\frac{(X-b_x)_+}{2m\epsilon},\qquad
T=\frac{(Y-b_y)_+}{2n\epsilon}.
$$

**Theorem.** A play exists exactly when $b_z\ge Z$, $S\le1$, and there are numbers satisfying
$$
1\ge s_1\ge s_2\ge\cdots\ge s_m\ge0,\qquad
\sum_{i=1}^m s_i=mS,\qquad
nT\le f(s_1)+\sum_{i=1}^m f(s_i). \tag{1}
$$

**Necessity.** Sample one position in each mandatory shaft core, in order. Each high band costs at least the excursion to the larger of its two sampled axis readings, and each low band at least the excursion to the smaller. The separated bands keep these extrema alternating, even when the key is turned. Relative to the centered optimum, retain only the positive inward changes of those extrema and divide by $\epsilon$. Call these gains $s_i$ for columns in route order and $t_i$ for rows. Put $s_0=s_n=0$. As in the [rotor calculation](rotor.md#the-exact-quarter-ellipse), $\sum s_i\ge mS$, $\sum t_i\ge nT$ and vertical variation is at least $Z$.

At a shared shaft, each gain requires at least that much absolute midpoint shift on its axis in units of $\epsilon$. This holds for both sampled ends of each band, including zero gains. Thus
$$
t_i\le\min\{f(s_{i-1}),f(s_i)\}.
$$
Put $y_i=f(s_i)$. Since $y_0=y_n=1$, the sum of the right sides is
$$
1+\sum_{i=1}^m y_i-\tfrac12\sum_{i=1}^n|y_i-y_{i-1}|
\ \le\ \sum_{i=1}^m y_i+\min_{1\le i\le m}y_i.
$$
Sorting the $s_i$ decreasingly attains equality in this last bound. This reassigns gains to the fixed columns, with no change to the route. Scaling all gains $s_i$ down to the required sum can only improve the bound.

**Sufficiency.** Use the sorted columns with inward changes $\epsilon s_i$ and the rows with inward changes $\epsilon\min(y_{i-1},y_i)$. At the shaft shared with column $k$ choose shift magnitudes $\epsilon(s_k,y_k)$, with positive sign for a high band and negative sign for a low one. At the two exterior columns the axis stays centered in $x$. Keep each pose throughout the shaft.

For a row turn, connect the two shifts along their consecutive signed quarters via the vertical axis point. The signed vertical shift stays at least the required row gain. For an intermediate column connect the two shifts via the horizontal axis point, retaining at least its column gain. Monotonicity along each quarter proves these facts even with flat pieces. Use the parameter on the indicated quarter, including at retraced points, so the arcs concatenate and lift to a continuous angle. At a quarter endpoint use the incident quarter also when the relevant gain is zero. Turn midway along the broad direction of each room, keeping the tracked narrow coordinate fixed. The bound $2r+2\epsilon<a$ clears the opposite wall. Translate straight before and after the turn. At each exterior column carry the neighboring shaft pose to the tip, which allows a free spin to the specified angle. This realizes the stated savings with vertical cost $Z$.

## What longer routes can hide

Let $F_n(S)$ be the largest $T$ in (1), and $C(S)$ the top of the convex hull of $K$ at $S$. Both maxima exist by compactness, since $f$ is upper semicontinuous. Then
$$
 f(S)\le F_n(S)\le C(S),\qquad
 0\le C(S)-F_n(S)\le 2/n.
$$
Moreover **$F_n(S)=C(S)$ exactly where $f(S)=C(S)$**. No finite route repairs a missing point on the upper hull.

Equal columns give the first inequality. The right side of (1) divided by $n$ is at most the mean of $f(s_i)$, which is at most $C(S)$. Equality in the first averaging step requires every $f(s_i)$ equal, so monotonicity gives $f(S)$ equal to this same value. This proves the contact statement. In particular any convex region allowed by the drawing rule is realized exactly at every length. Every compact convex region in the unit square that is downward closed, symmetric under coordinate exchange and contains both axis endpoints can at least be approximated arbitrarily closely in normalized units. Take finite nets with both endpoints, close under exchange and take the convex hull with the origin. Each polygon has the required drawing. The physical scale $\epsilon$ may shrink with refinement.

For the error bound, an upper hull point lies on a segment between two points of $K$, by intersecting a supporting line with its compact convex hull. Use endpoints $(a,f(a)),(b,f(b))$, $a<b$, with weight $\lambda$ on $b$. The single-point case is immediate. Take $\lceil m\lambda\rceil$ columns at $b$ and the rest at $a$. This gives enough horizontal saving. The fraction of row heights charged at the smaller value $f(b)$ is at most $(\lceil m\lambda\rceil+1)/n\le\lambda+2/n$, proving the estimate.

**Sharp staircase.** Draw the two segments via the origin. Then $f(0)=1$ and $f(s)=0$ for $s>0$. For $S>0$ at least $\lceil mS\rceil$ columns must be positive and exactly this many suffice, so
$$
F_n(0)=1,\qquad
F_n(S)=\frac{n-1-\lceil(n-1)S\rceil}{n}\quad(0<S\le1).
$$
Here $C(S)=1-S$, so the gap tends to $2/n$ as $S$ decreases to zero from above. Even with a smooth strictly convex key the travel frontier can jump.

## A continuum indistinguishable by linear prices

Set
$$
p_\lambda(z)=(1-\lambda)z^3+\lambda z^5,\quad
c_\lambda(u)=(p_\lambda(\cos u),p_\lambda(\sin u)),\quad 0\le\lambda\le1.
$$
This already has the required quarter-turn rule. For $r>226\epsilon$ all the resulting sections are analytic with strictly positive curvature. Indeed the second derivative of $\cos^k(3\phi)$ has magnitude at most $9k^2$ for $k=3,5$.

Every first quarter lies in the triangle $s+t\le1$, since $p_\lambda(z)\le z^2$ on $[0,1]$. Both axis endpoints are attained. Thus for all nonnegative linear prices $a_x,a_y,a_z$ the minimum on the record is
$$
a_x X+a_y Y+a_z Z-2\epsilon\max(m a_x,n a_y).
$$
All $\lambda$ give the same answer. In contrast, at every $0<s<1$ increasing $\lambda$ strictly decreases $f_\lambda(s)$. At fixed angle both positive coordinates decrease strictly, and restoring the first coordinate requires moving toward the horizontal axis, decreasing the second still further. At $S=1/2$ every tuple in (1) has a fractional column because $m$ is odd. Evaluating an optimal tuple for the larger $\lambda$ at a smaller $\lambda$ gives a strictly higher row allowance. Thus a separate pair of limits distinguishes any two keys at every route length.

### A one-transition challenge

Give $b_x=X-3\epsilon$, $b_y=Y-9\epsilon/4$, $b_z=Z$. The normalized demands are $(1/2,9/32)$. With one available transition the height limit prevents any extra complete crossing.

* **Cubic key.** Use column gains $(1,64/125,0)$, with the middle shift from the unit circle point $(4/5,3/5)$. The column mean exceeds $1/2$, and the row mean is $(1+27/125)/4>9/32$.
* **Quintic key.** Now $f(s)=(1-s^{2/5})^{5/2}$ is convex, since it composes the convex nonnegative function $1-s^{2/5}$ with an increasing convex power. Maximize $2f(s_1)+f(s_2)+f(s_3)$ over the sorted triples summing to $3/2$. A convex maximum occurs at a vertex. At most one distinct interior value is possible there, as two different interior blocks could be perturbed against each other. The vertices are $(1,1/2,0),(1,1/4,1/4),(3/4,3/4,0),(1/2,1/2,1/2)$. Using $f(1/2)<1/32$ and $f(1/4)<1/4$ bounds every value strictly below $9/8$. The requested row mean is impossible.

Rotation itself is free. Limits on angular travel can invalidate the construction.

## Prior work and evidence

* [Bayen](https://epubs.siam.org/doi/10.1137/070705325) studies rotors maintaining contact with the sides of a regular polygon and the minimum-area problem. [Hynd, Proposition 2.1](https://arxiv.org/pdf/2303.04359#page=4) gives the support-function criterion. Here the square shafts have clearance. The designed quantity is the **axis travel saved** while the bounding box shifts.
* A shaped rotor can already trace an exact square with a chosen point, as in [Circle-Squaring, Fig. 3](https://stanwagon.com/public/circlesquaringamechanicalview.pdf#page=3). [Constant-breadth cam synthesis](https://www.sciencedirect.com/science/article/pii/S0094114X12002212) designs a follower displacement on part of a turn and obtains the rest from the width constraint. Here two orthogonal displacements come from one support function, and every shaft must share its pose with two adjacent lanes.
* [Chitsaz, O’Kane and LaValle, §§II–III](https://lavalle.pl/papers/ChiOkaLav06.pdf#page=2) compare separate arrival times of two robots on a roadmap. [Kim and de Weck, Fig. 3](https://web.mit.edu/deweck/www/PDF_archive/2%20Refereed%20Journal/2_7_SMO_AWS_biobjective.pdf#page=4) illustrate why weighted sums miss parts of a nonconvex frontier. In the [convex gate model](../spaces/meter_probes.md#what-linear-prices-recover-in-a-passage-network) the linear readings recover joint feasibility. The example here gives indistinguishable readings using a single rotating body with three measured translations.
* [Starr](https://econweb.ucsd.edu/~rstarr/ElementarySum.pdf#page=3) studies approximation of a convex hull by sums of independently chosen points. In this maze adjacent columns share a row, so the smaller of their two allowances binds. This dependence gives the additional minimum term in (1) and the sharp one-sided error above.

Run `python -B lab/test_rotor_prior.py` for [exact checks](../../lab/test_rotor_prior.py). They test sampled poses in generated housings, sorting against finite enumeration and the staircase. The continuous argument is mathematical. No claim about friction, fabrication tolerances, topology of the play spaces or Lean verification is made.
