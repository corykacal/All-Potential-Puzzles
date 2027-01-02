# How much extra travel erases a family of solutions?

On the [paid sliding interval](../universal/universal_interfaces.md#one-paid-sliding-interval-realizes-every-finite-table), start at the entrance marked $\alpha_i$ and aim for exit $j$. The cheapest play costs five. Its space of solutions has the prescribed type $L_{ij}$. Suppose the player gets an additional allowance $\epsilon$, can reverse controls, can try other exits and can cross the target midpoint repeatedly.

Choose the canonical optimal plays that use a fixed schedule and a constant exit label. This copy of $|L_{ij}|$ represents the entire optimal play space up to homotopy. **The canonical copy is a retract of the space of affordable plays for**

$$
0\le\epsilon<2(\alpha_i-\beta_i).
$$

The inclusion of the entire optimal play space therefore has a left inverse up to homotopy in that range. **At equality the inclusion becomes nullhomotopic.** Here $\beta_i$ is the apex reading of the cone carrying $L_{ij}$. The cost bound is closed, so the contraction really is available at equality. The conclusion concerns the fate of this particular family. New features of the larger path space may persist or appear.

The proof also works for a slider preset anywhere between the marks. It gives a way to place entire prescribed solution types in separate price intervals. The key step is a continuous reading of a timed path that never chooses a first or last crossing.

## Model and score

Use the following [interval construction](../universal/universal_interfaces.md#one-paid-sliding-interval-realizes-every-finite-table). For each exit $j$, take a spine $[0,1]$ and disjoint closed segments $[\beta_i,\alpha_i]$ with $0\le\beta_i<\alpha_i<1$. Along each segment attach a cone on a nonempty finite complex $L_{ij}$, identifying one radial edge with the segment. The apex has reading $\beta_i$. Every vertex of the base has reading $\alpha_i$, including the chosen vertex on the spine. No other branch attaches inside that segment. Write $F_j$ for the resulting complex in a coordinate simplex and $f_j$ for its reading, extended linearly to weight vectors. Use the cone triangulation with one apex and the given base simplices.

The common slider has nonnegative coordinates $(h,k)$ with $h+k=1$ at rest. Preset it to $(\theta,1-\theta)$. One may either start there or start at the end of a unit entrance track holding that reading fixed. The latter requires a reading with such an entrance. All unused arms have their private coordinates zero. In exit $j$ the private progress $q=q_j$ runs from zero to one, and private nonnegative coordinates $z=z_j$ obey

$$
w(q)=2\min(q,1-q),\quad p(q)=\min(1,2(1-q)),\qquad
z\in w(q)F_j,\quad h+k=p(q),\quad w(q)h=p(q)f_j(z).
$$

At $q=1$ the exit is complete. At $q=1/2$ we have $u=z\in F_j$ and $(h,k)=(f_j(u),1-f_j(u))$. Charge the sum of total variations of all displayed coordinates, including $h,k$ throughout the trip. Assume continuous motion with arbitrary pauses, simultaneous changes, no speed limit and no other charge for entering, reversing or withdrawing. The space of paths uses the uniform topology.

Write $C=4$ from the preset itself and $C=5$ with the unit approach. Let $\mathcal P_\delta$ be the space of complete plays costing at most $C+2\delta$, where $\delta\ge0$. Thus $\epsilon=2\delta$. Paths with repeated midpoint hits, incomplete attempts and lateral detours are included. We work at a fixed starting pose and fixed target exit.

## Exactly which midpoint labels are affordable?

The minimum cost of **visiting a specified midpoint label $u$ and completing the trip** is

$$
C+2|f_j(u)-\theta|.
$$

Indeed the approach, if present, costs at least one and $q$ costs at least one. The coordinates of $z$ begin and end at zero and at the midpoint sum to one, so their total variation costs at least two. Traveling via the specified pair $(h,k)$ costs at least $2|f_j(u)-\theta|$ before the hit and one afterwards. These lower bounds apply to each hit separately.

Conversely finish the approach, move the slider along the interval to $f_j(u)$ and take the exit with constant label $u$, so $z=w u$. This realizes every bound simultaneously. Use fixed time slots, with waits for zero movements. This defines a continuous **canonical play** for every $u$, independent of the budget.

The exact set of midpoint labels occurring on affordable trips is therefore

$$
Y_\delta=f_j^{-1}\big([\theta-\delta,\theta+\delta]\cap[0,1]\big).
$$

Let $\ell=\theta-\delta$. If $\ell\in(\beta_i,\alpha_i]$, the space $Y_\delta$ has the homotopy type of $L_{ij}$. Otherwise it is contractible. To see this, a cone whose apex is in the band contributes a shorter or full cone attached along a radial segment. It retracts onto that segment. A cone meeting the band without its apex contributes a product of its base with a closed interval, possibly just a single copy of the base. Only the cone cut by the left boundary can do that. Its intersection with the spine is the chosen basepoint times that same interval. The residual spine contracts onto this attachment and the product retracts to a single level.

This argument determines the **set of possible readings**. Passing from that set to the topology of all timed plays requires a further step.

## A retraction without choosing a crossing time

Fix a cone with $\theta>\beta_i$. Write $L=L_{ij}$, $b=\beta_i$, $a=\alpha_i$, $d=a-b$. Its active interval in the variable $\delta$ is

$$
\boxed{\qquad \max(0,\theta-a)\le\delta<\theta-b .\qquad}
$$

Put $a_*=\min(\theta,a)$. For $v\in |L|$ use the point on its cone ray at reading $a_*$,

$$
u_*(v)=\left(1-\frac{a_*-b}{d}\right)e_{\rm apex}
       +\frac{a_*-b}{d}v .
$$

Let $S(v)$ be the canonical play through $u_*(v)$. Its price is $C+2\max(0,\theta-a)$. This is the copy of $|L|$ we will recover.

**Collect the relevant coordinates.** Define a nonnegative linear map $B$ into the coordinates of $L$ by its action on vertex vectors.

* Keep each base label of this cone unchanged.
* Send every vertex of reading strictly above $a$ to the chosen basepoint on the spine.
* Send the remaining vertices, including the apex and earlier labels, to zero.

The sum of the absolute coordinates cannot increase under $B$. For **every** $u\in F_j$ with $f_j(u)>b$, $Bu$ has nonempty support contained in a face of $L$, and

$$
\sum_c (Bu)_c = \min\left(1,\frac{f_j(u)-b}{d}\right).
$$

Between $b$ and $a$ the point is in this cone, including its attached spine segment. Removing the apex leaves only coordinates of one base simplex. At $a$ the point is in the base. Strictly to the right, all vertices of its supporting simplex either have greater reading or are the shared spine vertex at $a$. Thus the image is just that one basepoint, even if the point is in an entirely different cone. This uses the disjoint attachments and the subdivision of the spine at the attachment endpoints.

**Read all times at once.** For an affordable path $\gamma$ and each base label $c$, set

$$
V_c(\gamma)=\min_{0\le t\le1}\left((Bz(t))_c+|1-2q(t)|\right),\qquad
R(\gamma)=\frac{V(\gamma)}{\sum_c V_c(\gamma)} .
$$

Each minimum varies continuously in the uniform metric. At every midpoint $u$ we have $0\le V_c\le (Bu)_c$, so the support of $V$ belongs to **every** projected midpoint simplex. It remains to prove that at least one coordinate survives. This is where repeated attempts could otherwise defeat the construction.

**The variation bound.** For this proof alone use the first and last midpoint times $t_0,t_1$, which exist by compactness. Put

$$
r=\tfrac12\sum_s\operatorname{Var}(z_s)-1\ge0 .
$$

The earlier lower bound at each midpoint now reads

$$
r+|f_j(u)-\theta|\le\delta.
$$

In particular $f_j(u)\ge\theta-\delta+r>b+r$. Also $r\le\delta<\theta-b\le1$. Since $d\le1$, the projected mass at **each** hit is strictly greater than $r$.

Reaching the first midpoint consumes at least one unit of $z$ travel and leaving the last consumes at least one. Between them the total variation of $Bz$ is at most $2r$ by linearity and the coordinate-sum bound on $B$. For any real coordinate $y$ on this time interval,

$$
2\min_{[t_0,t_1]} y\ \ge\ y(t_0)+y(t_1)-\operatorname{Var}_{[t_0,t_1]}(y).
$$

Sum over the coordinates of $Bz$. The two end masses together exceed $2r$, so the sum of these minima is positive. Some coordinate is strictly positive at every midpoint. Outside the midpoint set the penalty $|1-2q|$ is strictly positive. By compactness the corresponding $V_c$ is positive. First and last hit times were used only in this inequality, never in the map $R$.

**The retraction.** On a canonical play with label $u_*$ the expression minimized on the exit is $w(Bu_*)_c+1-w$. Its minimum equals $(Bu_*)_c$, attained at the midpoint, and earlier stages give one. Normalizing therefore gives $R(S(v))=v$. The map $S R$ retracts the entire affordable path space onto the canonical copy of $|L|$ for every budget in the active interval. No small-width or minimum-spacing assumption beyond the disjoint segments was used.

## What dies at the endpoint

At $\delta=\theta-b$, contract $u_*(v)$ down its ray to the apex. Follow each intermediate label by its canonical play, adjusting the slider first. Its reading stays in $[b,a_*]$, hence every intermediate play is affordable. At the end all plays agree. The inclusion of the canonical family is therefore nullhomotopic at that budget and every larger one.

For a designated entrance $\theta=\alpha_i$ the [optimal-space deformation](../universal/universal_interfaces.md#one-paid-sliding-interval-realizes-every-finite-table) already retracts the exact optimum $\mathcal P_0$ onto this family up to homotopy. Consequently for $\delta<\alpha_i-\beta_i$ the inclusion $\mathcal P_0\hookrightarrow\mathcal P_\delta$ induces a split injection on homology and a split surjection on cohomology rings by restriction. For $\delta\ge\alpha_i-\beta_i$ that inclusion is nullhomotopic. All its maps on reduced homology and reduced cohomology vanish. This proves the exact threshold in the opening claim, including the closed boundary. For a contractible family the loss is vacuous.

For a general preset there may be several successive active intervals. A cone entirely to the right of the preset never contributes such a family. An earlier cone first becomes visible when the left edge reaches its base. It loses its family when that edge reaches the apex. A preset strictly inside a cone starts on a scaled base with lifetime $2(\theta-\beta_i)$ in extra cost. A preset on an apex starts with no such surviving family there.

### A statement across budgets

Take reduced homology with any fixed coefficients and the maps induced by increasing the allowance. For the chosen cone the constant group $\widetilde H_*(|L|)$ on its active interval, extended by zero outside it, is a **direct summand of this entire system**. This follows from the same $S$ and $R$ throughout the interval. The maps from this group into the affordable spaces commute across death because the family contracts at death. The maps back commute across birth because before birth all midpoint readings are strictly above $a$. Their images under $B$ are the same basepoint, so $R$ restricted to earlier plays is constant. Off the interval use zero maps. The summands for the disjoint active intervals can be taken together.

Thus any finite ordered collection of separated half-open allowance intervals can carry selected solution types in this sense. Place the preset at $\theta$ and use $a=\theta-\epsilon_{\rm birth}/2$, $b=\theta-\epsilon_{\rm death}/2$ for each. Choose $\theta<1$ larger than half the largest death allowance, rescaling all costs first if necessary. These are guaranteed summands. The proof gives no complete list of features in the larger sublevels.

## A distinction surviving beyond the optimum

Use the two links $X_0,X_1$ from [the gate product construction](gate_transport.md#what-the-product-still-records) as alternative bases with the same readings. Their integral homology agrees, while the dimensions of their mod-two cohomology quotients by positive-degree products differ. On the designated entrance, throughout the active interval the image

$$
\operatorname{im}\big(H^*(\mathcal P_\delta;\mathbb F_2)
       \longrightarrow H^*(\mathcal P_0;\mathbb F_2)\big)
$$

is the full original ring. Thus the product distinction survives as an invariant of the **inclusion into affordable plays**, even when the player has slack. At the death price its positive-degree image vanishes. This does not assert that the two enlarged spaces themselves have different rings or that the gate timing histograms transfer to slider motion. The registered gate puzzle and the slider use different observations.

## Checks and scope

For a finite example take a spine on vertices $0,1,2,3,4$ at readings $0,1/4,1/2,3/4,1$. Add one edge $05$ with vertex 5 at $1/4$. Add filled triangles $236,237,267$ with vertices 6 and 7 at $3/4$. The first base is two points. The second base is the hollow triangle $367$. From the preset $3/4$ the circle has extra-cost interval $[0,1/2)$ and the two-point family has interval $[1,3/2)$.

An in-memory check enumerated 47 label vectors supported in the simplices with weights in quarters. It compared sums of absolute coordinate changes at exit progress $0,1/4,1/2,3/4,1$, allowing consecutive interior labels in a common simplex and charging the initial slider adjustment. With a unit approach the minimum was five for all five spine presets. The minimizing midpoint sets had sizes $1,2,1,12,1$ in increasing preset order. These are exactly the sampled level sets.

The [independent slider checks](../../lab/test_slider_persistence.py) verify every sampled midpoint price, both cone collapses and 30 piecewise linear passages that reverse and cross the midpoint with different labels. Of these, 24 cost less than $11/2$ as required for the circle retraction. On the other six the formula still returns a label. At exactly $11/2$ the apex witness already makes its denominator zero. This illustrates the loss of a guarantee over **all** plays. A reversal on the far side of the midpoint spends additional travel on both $h$ and $k$. Run `python -B -m unittest lab.test_slider_persistence` from the project root. Finite samples do not prove the continuous claims.

The result uses summed variation, the exact simplex constraints and freedom to wait. An arrival deadline, friction, hardware play, hidden positioning costs or a different scoring rule could change the threshold. The proof requires no physical trials and establishes no manufacturing tolerances.
