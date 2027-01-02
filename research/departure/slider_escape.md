# When the slider accounts for every family of plays

For the [one-exit slider stack](../spaces/slider_stack.md), the prescribed wedge gives the **entire homotopy type of affordable timed plays for every extra allowance below three**. All prescribed births and deaths in that model occur by two. The equivalence respects increasing budgets, so there are no additional persistence intervals in this range.

At three, a player can reach the midpoint, return all the way to the slider, and try again. This is the sharp threshold for that maneuver. Every play at this threshold still deforms to the standard solution. The higher homotopy type from three onward is left open for a general stack.

A second lane ending at the **same** terminal changes the answer. Even with a bare slider and no cones, two more components appear every eight units of extra travel and survive forever. The last section proves this for the modified mechanism.

## A small challenge with two answers

Use the [paid variation rules](../spaces/slider_persistence.md#model-and-score) with one unit approach and preset $\theta=1$. Request two isolated points for the interval $[0,2)$. There are only three exit label vertices. Join the bottom of the slider to two separate top vertices, one on the slider and one private. Both tops have reading one.

* Complete the approach, choose either top vertex and finish with its label fixed. Each solution costs five.
* Try to change one solution continuously into the other. A budget of seven suffices. Slide the exit label down one branch to the common bottom and up the other, changing the initial adjustment to match. No budget below seven suffices.
* Try to touch the midpoint, withdraw to the slider and finish. Eight is necessary and sufficient. At exactly eight, go halfway with the private label, return, and go the whole way with the other label.

The first two solutions represent **exactly two contractible components** at every budget from five up to seven excluded. From seven to eight excluded the entire play space is contractible. At eight every individual play still connects to every other. These conclusions allow the controls to move simultaneously, with arbitrary pauses and reversals.

## The exact one-exit statement

Use the stack's label complex $F$, reading $f$, unit entrance $x$, slider $(h,k)$ and exit progress $q$ with label block $z$. At rest $h+k=1$. On the entrance $q=0$, $z=0$ and the reading is fixed at $\theta$. Off the entrance $x=0$. The exit satisfies

$$
w=2\min(q,1-q),\qquad p=\min(1,2(1-q)),\qquad
z=w u,\quad (h,k)=p(f(u),1-f(u))
$$

for $0<q<1$ and $u\in F$. At $q=0$ the whole slider is available. At $q=1$ the terminal is a single point. The label need not have a limit at either end. Start at $x=1$ and finish at $q=1$. Travel is the sum of total variations of all displayed moving coordinates, including every component of $z$. Use continuous paths on $[0,1]$ in the uniform topology.

Let $P_e$ be the sublevel of price $5+e$, for $e\ge0$. Let $U_e\subset P_e$ consist of plays that never visit $q=0$ **after** visiting $q=1/2$. Incomplete attempts before reaching halfway, repeated midpoint crossings, visits to the terminal followed by reversals, and entrance retracings are all permitted subject to this condition.

Put

$$
Y_e=\{u\in F: 2|f(u)-\theta|\le e\}.
$$

**Theorem.** The canonical map $S:Y_e\to U_e$ is a homotopy equivalence at every allowance. It uses three fixed time slots for a straight approach, a straight slide to $f(u)$ and an exit with constant label $u$. The inverse and homotopies can be chosen simultaneously at all allowances, keeping each original budget. For $0\le e<3$ one has $U_e=P_e$.

### A continuous cut before halfway

Write $Q(t)=\min(q(t),1/2)$ and let

$$
D=\max_{0\le s\le t\le1}(Q(s)-Q(t)).
$$

This is continuous in the uniform topology. Exactly the plays of $U_e$ have $D<1/2$. There is a useful quantitative bound

$$
\operatorname{price}(\gamma)\ \ge\ 5+6D .
$$

For $D>0$, write $D=r_0-m$ for a maximizing pair. In chronological order the path visits $q=0,r_0,m,1/2,1$ because it passes $r_0$ on the way up even if clipping occurred. The scalar $q$ travels at least $1+2D$. The sum of the $z$ coordinates visits $0,2r_0,2m,1,0$, so those coordinates together travel at least $2+4D$. The entrance and the slider contribute at least two. The same minimum at $D=0$ follows from a single midpoint. Every $D\in[0,1/2]$ attains this bound by a constant-label excursion from zero up to $D$ and back before a straight exit at the preset.

For a play in $U_e$ set $r=(D+1/2)/2$, so $D<r<1/2$. Use the running maximum $M(t)=\max_{s\le t}Q(s)$ to define a cut time

$$
c=\int_0^1 \max\left(0,\min\left(1,\frac{1/2-M(t)}{1/2-r}\right)\right)\,dt .
$$

Before the first visit to $r$ the integrand is one. After the first visit to $1/2$ it is zero. Consequently $c$ lies between those visits. The whole prefix has $q\le1/2$. On the whole suffix,

$$
q(t)\ge Q(t)\ge M(t)-D\ge r-D>0 .
$$

The cut is continuous even if either first visit jumps under a perturbation. It depends only on progress and does not use elapsed path length, which need not vary continuously. Read $R(\gamma)=z(c)/w(q(c))$. This is continuous since $0<q(c)\le1/2$.

### Replace the suffix by shortest completions

From any point of positive progress, a straight increase of $q$ to one holding the current label fixed is a shortest completion. Its cost is

$$
J(q)=\begin{cases}4-3q & 0<q\le1/2,\\
5(1-q)& 1/2\le q\le1 .
\end{cases}
$$

Below halfway the remaining $q$ travel is at least $1-q$, the label mass must rise from $2q$ to one then fall to zero, and the slider mass must fall by one. Above halfway only the endpoint differences are needed. The straight continuation attains every bound. At the terminal use the constant path. As $q\to1$, all of the completion stays at progress at least $q$, and both block masses are at most $2(1-q)$. Continuity follows even for arbitrarily oscillating labels.

Sweep a time $t$ backwards from one to $c$. Retain the path to time $t$ and append this completion. Every intermediate cost is bounded by the original cost, and there is no new return to zero. For precise schedules, place the retained path rescaled in the first half of the time interval, the completion in the second. At the start of the sweep this simply inserts a terminal wait. Reach that schedule by interpolating the identity clock with $s\mapsto\min(2s,1)$. Restriction to a moving closed interval followed by rescaling is continuous here by uniform convergence and uniform continuity of the limiting path.

### Straighten the prefix

At the end of the sweep put $q_*=q(c)$ and $u=R(\gamma)$. The remaining prefix is entirely in the lower half.

1. For $0\le\lambda\le1$, multiply $q,z$ on this prefix by $1-\lambda$, leaving $h,k,x$ fixed. The lower-half equations are homogeneous in $q,z$, including at zero. Extend the shortened endpoint radially along $u$ from $(1-\lambda)q_*$ to $q_*$ before the existing completion. This adds $3\lambda q_*$. The discarded variation of $q,z$ is at least that much by their endpoint differences. The motion still avoids a post-midpoint return to zero.
2. At $\lambda=1$ only the entrance and slider remain before the straight exit. Move the prefix reading linearly toward $\theta$, keeping the entrance coordinate fixed. This is legal even on repeated entrance visits because there the reading already equals $\theta$. Append the missing straight slide to $f(u)$. The slider variation removed is at least the amount appended.
3. With the prefix reading fixed at $\theta$, linearly interpolate its possibly reversing entrance coordinate to the straight unit approach. Convexity of total variation and the endpoint lower bound of one keep the cost within budget.

The appended pieces can always use fixed time slots by first inserting waits where they start at length zero. At the end the two radial portions can be combined into a single linear progress schedule by interpolating their nondecreasing clocks. These timing changes cost nothing extra. No normalized label is ever required at an early zero or at the terminal.

The result is $S(u)$ of cost $5+2|f(u)-\theta|$. Thus $R$ lands in $Y_e$. The readout of a canonical play is its own label, so $RS$ is identity. This proves the theorem. The constructions use the path itself, never the chosen budget.

### Consequences for the stack

For each allowance slide all labels of $Y_e$ down to reading $\ell=\max(0,\theta-e/2)$. A label at height $h_0$ takes the interpolated height $(1-t)h_0+t\ell$ along its old cone ray. Below its apex continue on the spine. A spine point uses the spine throughout. These formulas agree on glued edges and extend continuously at the apices. Use the [subdivided radial coordinates](../spaces/slider_stack.md#general-construction) when a ray spans multiple marks.

The remaining level consists precisely of the wedge of bases with $b_i<\ell\le a_i$, or a point if there are none. This is the section used in the stack proof. Moving between two such levels follows the surviving rays and collapses expired ones. Consequently the stack's summands exhaust reduced homology and its wedge gives the full homotopy type below three. The maps from label bands to timed plays commute with budget increases even before passing to homology.

At $e=3$, any path outside $U_3$ attains the drawdown bound with equality. Before its return to zero it cannot exceed progress $1/2$, since that would strictly increase $q$ travel. After that return it cannot reverse progress. Shrink $q,z$ on the entire prefix ending at that zero to zero, leaving the other coordinates alone. This homotopy stays in budget and reaches $U_3$, which is contractible since all cones have expired. This proves path connectedness. Choosing the return separately for each path does not supply a continuous choice on families.

## Parallel lanes with a shared terminal

A small change makes extra components unavoidable. Give the bare slider $m\ge1$ copies of its exit, **identifying their terminal poses**. Keep just one progress coordinate $q$ and the same $x,h,k$. Use a separate pair of label coordinates $z^j$ per lane. For $0<q<1$ exactly one pair is active. It sums to $w$, with label $u=(1-y,y)$ on an unsubdivided spine of endpoint readings zero and one, so $h=py$. All other pairs are zero. At $q=0,1$ all label coordinates vanish. Take $\theta=1$.

There is no lane register at either endpoint. At zero the player may choose any lane, and at one may return by a different lane. Finish means end the timed play at the terminal. Stopping automatically on first contact would remove the experiment. Separate exits with different terminal coordinates would also change it.

### Play the two-lane challenge

Use two tracks meeting at both ends. Pay one to approach the junction. A complete traversal of either track costs four at constant preset. Partial motion is allowed and paid proportionally to the marked distance below. Reach the far end for a total of at most thirteen. Find a play that **cannot** be continuously changed into either direct route. Go out left, back right, out left. Its mirror gives the fourth component. No smaller budget allows a third component.

### The entire component census

At total budget $5+e$, all components are contractible. They correspond to words of odd length $2j+1$ on the lane names with no equal adjacent letters, for $j\ge0$ and $8j\le e$. Each such word is the sequence of full crossings remaining after canceling returns along the same lane. The number of components is

$$
m+\sum_{1\le j\le\lfloor e/8\rfloor}m(m-1)^{2j}.
$$

Each component persists into all later budgets without merging. The one-lane bare slider is therefore contractible at every budget above or equal to five. Two lanes give two new components at each positive multiple of eight extra units. Three lanes first give three components and then twelve more.

**Reduction to a graph.** Keep $q,x$ fixed. In every lane with total mass $w_j$, interpolate its label block linearly toward $(0,w_j)$. At the same time interpolate $(h,k)$ toward $(p,0)$. This is legal because $p=h+k$, the spine is a single edge and the preset is one. It is continuous even when a lane ceases to be active. The variation of a sum is bounded by the sum of the variations, so the final block prices cannot exceed the original ones. Convexity keeps intermediate prices within budget. This step is specific to the bare unsubdivided spine.

The result is a graph with one approach edge of length one and $m$ parallel edges of length four. On a lane the distance from the near end is $3q$ below halfway and $5q-1$ above. These formulas account separately for progress, label mass and slider mass. Graph length agrees with coordinate variation. On each linear segment this follows from the slope. For a continuous path one may refine partitions at intervening vertices or bends to measure the intrinsic graph distance between consecutive samples. In the opposite direction a coordinate chord never costs more than an intrinsic connection.

**Why the list is exhaustive.** Lift the graph from the starting tip to its covering tree. Starting with the empty word at a near junction, extend by any lane except the previous one. Traveling along the previous lane instead goes back to the parent. Attach a unit approach edge to every even-depth junction. These local copies give the graph covering. Far endpoints are exactly the odd-depth vertices. Standard [path and homotopy lifting](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf#page=41) gives a unique lift and a fixed endpoint under any deformation of solutions. Lifting is continuous in the uniform topology. Subdivide a given timed path into finitely many pieces lying in evenly covered open stars, then use the same stars for sufficiently close paths and the same successive sheets. Length is unchanged by these local isometries.

At a fixed lifted endpoint, interpolate pointwise along the unique tree segments to the constant-speed shortest path. For tree segments the distance between interpolated points is bounded by the same convex combination of the endpoint distances. For a common initial point this follows by following the shared trunk until the paths split. For distinct initial points insert an intermediate segment sharing one endpoint with each and apply the triangle inequality. Summing over partitions proves the interpolation stays affordable. It is continuous and contracts the entire component. The unique shortest path in the tree costs $1+4(2j+1)$. The first lane gives $m$ choices and every subsequent lane gives $m-1$. This proves the formula. For two lanes the tree without approach edges is a line, and the far endpoints occur at signed positions $4n$ for odd $n$.

## Checks, precedents and limits

Run `py -3 -B lab/test_slider_escape.py` from the project root. The [independent checks](../../lab/test_slider_escape.py) use a 70-pose graph with 133 reversible edges for the two-point cone. A shortest-path search carrying the clipped peak and largest drop checks the five thresholds $5+6D$ for $D=0,1/8,1/4,3/8,1/2$. A reverse search checks radial completion prices. The lane tests enumerate full crossing sequences through nine traversals. The continuous statements, including arbitrary oscillations and uniform dependence on input paths, rely on the arguments above.

The neighboring [reversible chamber proof](../universal/universal_sublevels.md) supplies a different all-budget deformation with a compatible control and gives winding obstructions for a chamber without the paid slider. The [flat profile](../spaces/sublevel_prior.md) selects a continuous cut using two envelopes when changing the label is free. Here the cut uses a single running maximum, the lower half of a paid exit and the common terminal of its upper half. The parallel calculation uses classical graph covering theory. Continuous shortening through length bounds has broader precedents, for instance [Colding and Minicozzi, section 1.2](https://msp.org/gt/2008/12-5/gt-v12-n5-p01-s.pdf#page=4), in a different curve space. No historical priority is claimed.

These are reversible ideal constraints, with all listed variation charged and no time limit. The proof does not identify a shortest manufactured mechanism, show that a player can sense a path component or certify a physical build. The drawdown result concerns one paid exit. Parallel lanes are a deliberate change of configuration space.
