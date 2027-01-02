# A flat middle section prevents a winding shortcut

A mechanism can charge the travel of a carriage and the height adjustment of a second handle, leaving the choice of route free. Can its affordable plays always be reduced to choosing one label and holding it throughout the stroke? **No.** Even with a single interval of labels, the first extra winding can be made arbitrarily cheap relative to minimum play. A flat section in the height profile gives a provable window where the answer is **yes**, simultaneously across all budgets in the window.

* [The flat profile](#an-exact-window-for-a-flat-profile) gives a strong deformation retraction, including reversals and pauses.
* [The winding experiment](#a-puzzle-with-two-four-six-then-eight-winding-values) computes exact costs for new families and for joining their chosen representatives.
* [The constant-height case](#constant-height-has-a-longer-sharp-window) has a larger window with a sharp endpoint even for connected labels.
* [Comparison with prior work](#what-earlier-results-cover) distinguishes these claims from abstract realizations of persistence.

## The priced motion

Let $K\subset\mathbb R^n$ be nonempty and compact, with continuous height $h:K\to(0,\infty)$. Write $m=\min h$ and $H=\max h$. Choose $0<a\le 1/2$, $b=1-a$, and set

$$
p(q)=\min(q/a,1,(1-q)/a),\qquad 0\le q\le1 .
$$

A position consists of $(q,z,y)=(q,p(q)u,p(q)h(u))$ for $u\in K$. At either pole $q=0,1$ all labels agree. Elsewhere recover $u=z/p(q)$. The resulting compact space is the unreduced suspension of $K$. The pointed profile is $a=b=1/2$. The flat profile has $a<b$.

Use continuous timed paths on $[0,1]$ from the first pole to the other, with the uniform topology in the displayed coordinates. Price them by

$$
C(\gamma)=\operatorname{Var}(q)+\operatorname{Var}(y).
$$

Allow simultaneous motion, reversals and pauses. The label coordinates $z$ are unpriced. Write $\mathcal P_B$ for the closed budget condition $C\le B$. A canonical play has $q(t)=t$ and a fixed label $u$. It costs $1+2h(u)$. Every play costs at least $1+2m$, since it passes the middle. Thus the affordable canonical plays are a copy of $K_B=\{u:1+2h(u)\le B\}$.

## An exact window for a flat profile

**Theorem.** For $a<b$ and

$$
B<1+2m+2(b-a),
$$

the whole $\mathcal P_B$ strongly deformation retracts to its canonical copy of $K_B$. The same maps and homotopy work throughout the window and never increase price. In particular if $H-m<b-a$, every label has appeared before the guarantee ends.

**Choose a time continuously.** The downward variation of $q$ is $(\operatorname{Var}(q)-1)/2$, strictly less than $b-a$ since $\operatorname{Var}(y)\ge2m$. Put

$$
F(t)=\max_{s\le t}q(s),\quad G(t)=\min_{s\ge t}q(s),\quad
\rho(t)=(b-F(t))_+(G(t)-a)_+ .
$$

Here $r_+=\max(r,0)$. Both envelopes are continuous and nondecreasing, and $F-G$ never exceeds the downward variation. Thus $\rho>0$ on a single nonempty open interval. For instance when $G$ first reaches $a$ one still has $F<b$, and the same strict inequality holds when $G$ is just above $a$ by the uniform gap. The mean

$$
\tau=\frac{\int_0^1 t\rho(t)\,dt}{\int_0^1 \rho(t)\,dt}
$$

lies in this interval. It depends continuously on the path since both envelopes are Lipschitz in the uniform norm. Every earlier progress value is below $b$ and every later one above $a$. In particular $p(q(\tau))=1$. Reading $u(\tau)$ therefore gives an affordable canonical label, without choosing an endpoint of a pause.

**Straighten from the ends.** For $s\in[0,1]$ cut the path at $l=s\tau$ and $r=1-s(1-\tau)$. Keep the portion $[l,r]$. Replace the prefix by linear progress from zero to $q(l)$ holding its cut label fixed. Replace the suffix by linear progress from $q(r)$ to one holding its own cut label fixed. A zero-length time slot needs no replacement. At a pole use the constant pole path.

The new prefix costs $q(l)+y(l)$ because the profile never drops before $b$. The suffix costs $1-q(r)+y(r)$ because the profile never rises after $a$. Each is at most the cost of the portion it replaces. Comparing two cut positions gives the same inequality by the triangle inequality, so price is nonincreasing throughout. The formulas are continuous even at pole cuts. A prefix cut approaching zero progress makes the entire new prefix uniformly close to the first pole by boundedness of the labels and heights. The other end is symmetric. Shrinking time slots satisfy the same estimate by continuity of the original path.

At $s=1$ the two cut labels coincide. The path now holds this label with monotone progress. Interpolate progress linearly to $q(t)=t$, still at the same price. A canonical play was fixed at every step. This proves the theorem and its compatibility with all budget inclusions in the window.

## A puzzle with two, four, six, then eight winding values

Take the pointed profile. Use $K=[0,1]$ and the tent

$$
h(u)=m+2\min(u,1-u),\qquad H=m+1 .
$$

For $m=3$ the minimum price is seven. Try making one more circuit around the expensive middle setting without taking either priced handle beyond the allowance.

| Budget | All possible winding values | Number of values |
|---|---|---:|
| $[7,7.5)$ | 0, 1 | 2 |
| $[7.5,8)$ | $-1$ through 2 | 4 |
| $[8,8.5)$ | $-2$ through 3 | 6 |
| $[8.5,9)$ | $-3$ through 4 | 8 |

At nine the middle setting itself becomes affordable. All the representatives constructed below can then deform into each other. The count is exact for winding values. It gives a lower bound on path components because it does not classify paths with identical winding.

**How to read a circuit.** Use planar coordinates $(X,Y)=(p(q)(2u-1),2q-1)$. These identify the suspension with a closed disk shaped like a diamond, also valid with a flat middle section where the disk has two additional sides. The poles are bottom and top. Reaching the origin requires price at least $1+2H$. Below this budget measure the continuous change of polar angle from the bottom, starting at $-\pi/2$. At the top the lifted angle is $-3\pi/2+2\pi w$ for an integer $w$. The left meridian has $w=0$, the right one $w=1$. Reflection exchanges $w$ with $1-w$. Winding is constant on each path component, and locally constant since each path avoiding the origin stays a positive distance from it.

**General formula.** For each integer $k\ge0$ with $k<H$, the least price for winding $-k$ or $k+1$ is

$$
B_k=1+2m+2k(1-m/H).
$$

No other winding occurs below $1+2H$. Here and below a minimum for a winding is asserted in the range where the origin is excluded.

**The lower bound.** A path of winding $-k$ must meet the upper vertical ray and then the lower one, in this order, at least $k$ disjoint times in succession. This follows by taking successive intermediate values of the lifted angle, beginning at $-3\pi/2,-5\pi/2$. At these hits $u=1/2$. Let $D=\max_t y(t)$, so $m\le D<H$ under the budget. An upper hit has $q\ge 1-D/(2H)$ and a lower one has $q\le D/(2H)$. Downward variation is at least $k(1-D/H)$, giving

$$
C\ge 1+2D+2k(1-D/H).
$$

For $k<H$ the right side is minimized at $D=m$. For $k\ge H$ it is at least $1+2H$. Reflection handles the other direction.

**How to play it.** Start with the left meridian and stop at its midpoint. To add one negative circuit, increase $u$ from zero to one while keeping $y=m$ and choosing $q=1-m/(2h(u))$. Return from one to zero with $q=m/(2h(u))$. These are the upper and lower tracks, meeting at the ends. Each circuit has downward variation $1-m/H$ and no height variation. After $k$ circuits finish up the left meridian. Reflect to get the other representatives.

**Exactly when these representatives merge.** Raise the chosen turning height from $D=m$ to $D=H$. Start and finish on the meridian of $u_-=(D-m)/2$, making each circuit between $u_-$ and $1-u_-$ by the same formulas with $D$ replacing $m$. Fixed time slots with linear interpolation in each label interval give a continuous family. Its cost is the lower-bound expression at $D$, never exceeding $1+2H$ for $k<H$. At $D=H$ the circuits are waits at the center, removable by interpolating the monotone progress to the identity. The reflected paths reach the same meridian. Below this threshold winding forbids every such merger.

For reduced degree-zero homology over any fixed coefficient ring these representatives give simultaneous interval summands. Use the left meridian as reference. Subtract its class from each other representative. Map back by the locally constant winding label into the discrete set of available integers and extract the corresponding coefficient. Use zero outside the lifetime. Before a birth that winding is absent and at death its difference from the reference vanishes. Thus there is one guaranteed summand on $[B_0,1+2H)$ and two on each $[B_k,1+2H)$ for $1\le k<H$. This is a statement about inclusions of **all** affordable plays.

### Sharpness of the flat-profile guarantee

Run the same tent with a flat section of width $b-a$. Set $c=2a=1-(b-a)$. An upper central-label hit avoiding the origin at height at most $D<H$ must have $q\ge1-aD/H$, and a lower one $q\le aD/H$. One negative winding therefore costs at least

$$
1+2D+2(1-cD/H)\ \ge\ 1+2m+2(1-cm/H).
$$

Attain it by taking the left meridian up to $q=b$, following $q=1-am/h(u)$ to the right, moving back along the plateau at the right label from $q=b$ to $a$, following $q=am/h(u)$ back to the left, then finishing the left meridian from $q=a$. Height remains $m$ during the circuit. The upper and lower arcs move monotonically on each half of the tent. Total downward variation is $1-cm/H$.

This price is strictly below $1+2H$. It exceeds the theorem's cutoff by just $2c/H$, which tends to zero as $m$ grows. Thus no fixed positive increment in the guaranteed allowance works uniformly over heights. For a pointed profile the cutoff equals the minimum, and the first extra winding can occur arbitrarily close to it. This argument leaves the exact equality case of the general flat-profile guarantee open.

**Numerical check.** An independent in-memory check summed consecutive absolute changes of $q,y$ and unwrapped planar angles on 1,200 representative paths. Use $m\in\{1/8,1,5/2,3,6,10\}$, widths $0,1/8,1/3,1/2,3/4$, every integer $0\le k<H$, both directions, and turning heights $D=m,m+1/4,m+1/2,m+3/4$. Sample each turning arc at 21 equally spaced labels between $u_-$ and $1-u_-$ in the appropriate direction. Include the poles and the midpoint of every plateau traverse, including the sole middle hit for zero circuits. All prices agreed with $1+2D+2k(1-cD/H)$ and the angle counts with $-k$ or $1+k$, within $10^{-7}$. These samples check the witnesses. The lower bounds use the continuous arguments above.

## Constant height has a longer sharp window

Let $h\equiv H$, $L=1+2H$, and allow either profile. For $L\le B<3L$ the affordable paths strongly deformation retract to the canonical $K$.

Use the increasing homeomorphism

$$
T(q)=\begin{cases}
(q+Hp(q))/L & q\le 1/2,\\
(q+H(2-p(q)))/L & q\ge1/2 .
\end{cases}
$$

Put $x=T(q)$. Then $C=L\operatorname{Var}(x)$. For each partition refine crossings of the middle by inserting a time where $q=1/2$ between endpoints on opposite sides. On intervals with endpoints on one side, the absolute changes of $q$ and $Hp$ add to the corresponding change of $LT$. Taking suprema, with common refinements for the two coordinate variations, proves the identity.

Below $3L$ there cannot be a visit to $x=1$ followed by one to $x=0$. Put

$$
A(t)=\min_{s\ge t}x(s),\quad D(t)=1-\max_{s\le t}x(s),\quad
R(t)=A(t)/(A(t)+D(t)).
$$

The denominator is positive. $R$ is nondecreasing, agrees at all pole hits and equals $x$ whenever $x$ is already nondecreasing. Interpolate $x$ to $R$ while retaining the labels at interior times and using $T^{-1}$ for progress. Convexity of variation bounds every intermediate price by the starting price. The homotopy is continuous at poles because transformed progress agrees there and all labels collapse uniformly.

With progress monotone, take the mean time $\tau$ with weight $x(1-x)$, which lies strictly inside the interval of interior times. At interior time $t$ use the old label at $(1-s)t+s\tau$, keeping progress fixed. This stays inside that interval, does not affect price, and is continuous at the ends by collapse of the label coordinates. Finish by interpolating monotone $q$ to $t$. All three operations fix canonical paths.

**Sharpness even for a connected label space.** For two discrete labels the suspension is a circle and three alternating traversals have a winding unavailable to either meridian. For $K=S^1$, the suspension is $S^2$. Write $P_u$ for the meridian at $u$, and choose a reference $o$. At price $3L$ there is a torus of plays

$$
(u,v)\ \longmapsto\ P_u\cdot P_o^{-1}\cdot P_v .
$$

Append $P_o^{-1}$ to obtain a map to the unrestricted based loop space. Collapse the reference meridian in the target sphere, identifying the suspension with the reduced one up to homotopy. The resulting loop is the product of the two generating meridians, up to waits. Its fundamental two-cycle is nonzero. Indeed the [James reduced product theorem, §§5–7](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/jamesred.pdf#page=15), also stated in [Hatcher, Theorem 4J.1](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=480), identifies the word map to the loop space up to weak equivalence. For a circle with one vertex and one open edge the reduced product has one cell in every dimension. In each word cube the opposite faces obtained by deleting a basepoint letter agree and their signs cancel. The torus maps once over the two-letter cell. The resulting class therefore survives already in the affordable path space and at every larger price. A single canonical circle has no second homology. This proves the strict endpoint is necessary.

## What earlier results cover

* [Goresky and Hingston, §14.9](https://www.math.ias.edu/~goresky/pdf/loops.pdf#page=48) study filtered based-loop cohomology for a class of Riemannian metrics. [Ganor, §6 and Theorem 6.2](https://arxiv.org/pdf/2410.04572#page=42) uses fixed-endpoint Sobolev paths filtered by square root of energy and relates their Morse persistence to wrapped Floer homology. Our paths carry the uniform topology and permit arbitrarily complicated unpriced label movement. Bounded price need not bound full path length.
* [Carlsson, de Silva, Kališnik and Morozov, Theorem 3.12](https://arxiv.org/pdf/1604.03596#page=19) relates parametrized homology to levelset zigzag persistence for Morse-type spaces. Interlevel sets of label readings arise directly in the [paid slider construction](slider_persistence.md). There the [overlapping families](slider_stack.md) give guaranteed summands. Here the flat-section homotopy controls the full path sublevels on a price window.
* [Lesnick, Proposition 5.8](https://arxiv.org/pdf/1106.5305#page=21) realizes interleaved persistence modules over a prime field in positive degree by sublevels on a CW complex. [Blumberg and Lesnick, Propositions 5.4, 5.7 and 5.8](https://arxiv.org/pdf/1705.01690#page=22) already lift interleaved diagrams of spaces to sublevel functions up to weak equivalence. [Kerber and Schreiber](https://arxiv.org/pdf/1701.02208#page=8) convert towers of simplicial maps into filtrations with the same barcode. These are direct antecedents for prescribing a sequence of changes, including maps that identify vertices.

The geometric issue here is enforcing the changes by **one fixed variation price on all timed plays**, with exact budget inclusions. In the [fully priced chamber](../universal/universal_sublevels.md), every label stroke counts and a suitably priced universal vertex controls all budgets. The [rail and gate construction](filtration.md#the-finite-diagram-theorem) combines a protected central region with separately priced label strokes to realize a finite diagram under simultaneous resource limits. The free lateral motions in this note give the winding strategy room to move. The estimates are specific to each scoring rule.

The deformation uses compactness and continuity. For a finite polyhedral $K$ and piecewise linear height, splitting by profile segment and label simplex makes the operating set a finite union of polytopes, compatible with the [ideal linkage argument](../boards/interface_prior.md#making-the-matching-set-the-space-of-optimal-motions). The linearly rising and falling tent is already such an example. No manufacturing tolerance or priority claim follows.
