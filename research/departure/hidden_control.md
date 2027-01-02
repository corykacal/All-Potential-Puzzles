# One motion for every hidden start

A visible pointer can be steered from every hidden setting by a different hand motion at each one. Can the player issue **one** motion knowing just the reading? For additive controls the answer has an exact geometric criterion. In particular **no bounded open arrangement of translation controls can track a nonconstant compact puzzle in this sense**, however many sliders we add. A free circular axis changes the answer. Even when a common motion is possible, keeping every return exact can require arbitrarily more travel.

## A two-handle experiment

Conceal the starting angles of two marked spindles behind a screen. Let the player add arbitrary signed turns to each using unmarked drive wheels. Gear a pointer so one positive full turn of the first drive contributes two positive turns of the pointer. One turn of the second contributes five. The sums can be modeled by ideal fixed ratios and a differential. Angles are modulo one turn. Assume independent continuous drives with no hard stops, lash or slip. A keeper can check the concealed starting marks. Equivalently play with turn counters and a pointer on paper.

* Trace one positive lap of the pointer, returning both spindles to their respective hidden starts. The shortest program turns the drives by $(-2,1)$ at constant ratio to the pointer. Indeed $2(-2)+5=1$. Its travel in the Euclidean metric on the two simultaneous turns is $\sqrt5$.
* Trace 29 positive laps with only a final reset check. Now $(2,5)$ suffices, with length $\sqrt{29}$. The Cauchy–Schwarz inequality shows optimality.
* If the keeper might check the concealed marks on **any** return, each lap must cost at least $\sqrt5$. On the same 29-lap request this is a factor of $\sqrt{145}$ over the cheapest final-check solution. This price persists with arbitrary memory.

This concerns an exact actuation rule and a specified metric, with no prototype or player test. The pointer never accepts a detour to learn a hidden angle.

## The common command test

Use the additive pose coordinates
$$
 G=\mathbb R^n\times\mathbb T^m,\qquad \mathbb T=\mathbb R/\mathbb Z.
$$
The first coordinates are translations along fixed axes and the others are independent angles. Use unit circles for the semialgebraic structure of the angles. Let $X\subseteq G$ be a connected open semialgebraic set of legal poses with compact closure. Seats may move simultaneously, and exact contact is excluded. Let $r:X\to K$ be a continuous semialgebraic surjection onto a connected finite polyhedron in a fixed semialgebraic model. Write $F_y=r^{-1}(y)$.

The **only** input is a continuous relative command $u(t)\in G$, starting at zero, moving every possible pose $p$ to $p+u(t)$. Actual travel must remain in $X$. No wall can push some poses back into line. There is no tactile report or hidden controller that selects a different translation according to the starting pose. The player knows the requested reading path $\gamma$ as it is revealed and sees the current reading. They must realize $\gamma(t)$ at every time from every pose of $F_{\gamma(0)}$. A causal rule gives identical commands on identical requested prefixes. Since successful readings are prescribed exactly, no observation on a successful prefix can distinguish the starting poses.

Pick $o\in K$. Write $F=F_o$ and let $H=\{a\in G:F+a=F\}$. This is the group of shifts preserving the hidden alternatives at the base.

**Theorem.** The following are equivalent.

1. Every requested continuous path can be tracked by one command for all compatible starts, even allowing advance knowledge of that whole path.
2. Every $F_y$ is a translate $F+a_y$, and the unique assignment $b(y)=a_y+H$ into $G/H$ is continuous.
3. One causal rule tracks every request from all compatible starts. At every time it maps the **entire** initial fiber onto the current fiber, so the reversed command is safe from every pose over its final reading.

**Proof.** A fiber is locally closed in $G$, since it is closed relative to the open $X$. Its missing boundary $\overline F\setminus F$ is compact. Its stabilizer is the intersection of the stabilizers of its closure and this boundary, hence closed. Compactness of the closure forces every stabilizing shift to have zero real coordinates, by repetition. Thus $H$ is a closed subgroup of the torus. It is semialgebraic by quantifying over $F$.

If a shift $a$ carries a nonempty fiber into itself, it carries it **onto** itself. Again the real coordinates vanish. A forward-invariant compact set for a torus translation is invariant both ways, since nonnegative multiples of the shift accumulate on its inverse or reach it exactly. Apply this first to the fiber closure, then to the missing boundary with the shift reversed.

Given 1, any two readings are joined by a request. Its final shift carries the first fiber into the second. A separate reverse request supplies a shift going back. Their sum carries the first fiber into itself and therefore onto itself. Both inclusions are equalities. The same holds at every intermediate time. Consequently $b\gamma$ is continuous along every path, since it equals $b(\gamma(0))+u(t)+H$. A failure of continuity of $b$ would produce a convergent sequence witnessing it. Pass to a subsequence in one simplex of the finite target triangulation and join the terms by segments with times tending to zero. This contradicts pathwise continuity.

For 2 implies 3 let $Q:G\to G/H$ be the quotient. In angular coordinates $Q$ is given, after a choice of bases, by a full-row-rank integer matrix. This is the usual closed subgroup description of a torus, or equivalently the character lattice of the quotient. The real coordinates are unchanged. Lift $b(\gamma(t))-b(\gamma(0))$ to its unique path in the real covering vector space starting at zero. Apply a fixed linear right inverse of the matrix of $Q$ and reduce angles modulo one. This command is continuous and depends only on prefixes by uniqueness of the lift. It gives the required fiber equalities. The last implication is immediate.

This criterion is decidable for rational semialgebraic input without constructing a basis of characters. Test the translate condition by quantifiers on the sets $F_y$. For continuity require that for each $y$ and each $\epsilon>0$, all sufficiently close $y'$ admit a shift of size below $\epsilon$ taking $F_y$ onto $F_{y'}$. Use chord distance to zero on the circle factors. This is precisely continuity in the quotient topology and is also a first-order real formula.

## Why sliders alone cannot do this

**Dimension bound.** Let $d=\dim K>0$. Any successful device in this model requires
$$m-\dim H\ \ge\ d.$$
More precisely $K$ admits a map of nonzero degree onto a $d$-torus. Thus even unlimited angular coordinates cannot solve this particular control problem for a two-sphere.

Pass to $G'=G/H$, $X'=Q(X)$ and $F'=Q(F)$. Every fiber is $H$-invariant by the common command test. The reading therefore descends to a continuous $r'$ on $X'$. The assignment $b$ is semialgebraic, since its graph is obtained by testing equality of translated fibers and then applying the quotient, a torus homomorphism with integer exponents. The map
$$
 K\times F'\to X',\qquad (y,f)\longmapsto b(y)+f
$$
is a semialgebraic homeomorphism, with inverse $(r'(x),x-b(r'(x)))$. Here $X'$ is open in the orientable abelian Lie group $G'$.

Choose a nonempty smooth open patch $B$ of the top dimension $k$ of $F'$, with an orientation. A point is allowed for $k=0$. Then $K\times B$ is an oriented open manifold of dimension $d+k$. In particular the triangulation of $K$ is pure and its top simplices can be oriented to give a closed integral cycle $[K]$. To see this, multiply the relative interior of each maximal simplex by $B$ and compare dimensions. At a ridge the normal model is a union of rays times Euclidean space. Its top local homology has rank the number of rays minus one, forcing two. The product orientation induces opposite boundary orientations there.

On the smooth pieces in the top simplices the derivative of addition has columns from $db_y$ and from the tangent space to $B$. Its signed volume in translation-invariant coordinates is always nonnegative with these orientations. At every full-rank point it is positive by local orientation of the homeomorphism. It has full rank somewhere because its image is open. Indeed stratify the graph into finitely many smooth semialgebraic pieces of constant rank. Lower-dimensional strata and deficient ranks alone cannot cover an open set.

Fix a successful point $(y_*,f_*)$ of full rank. Append the same positively oriented tangent basis of $B$ at $f_*$ to any $d$ test vectors in the Lie algebra of $G'$ and take the determinant. This gives a **constant** $d$-form $\beta$ on $G'$, using commutativity. The sign argument at $(y,f_*)$ for every smooth $y$ now gives
$$
 \int_{[K]} b^*\beta>0 .
$$
This integration can be read simplex by simplex on the smooth pieces of the semialgebraic map. The associated chains have finite mass, and the boundary identity is [Hardt, Lambrechts, Turchin and Volić, Theorem 3.5](https://palmer.wellesley.edu/~ivolic/pdf/Papers/RHTSAS-AGTFormat-Ismar-July-2011.pdf#page=12). In particular every exact form integrates to zero, since the simplex boundaries cancel.

Expand $\beta$ in the translation and unit-period angular coordinate forms. Any term containing a real coordinate differential is exact, using that coordinate times the wedge of the others as a primitive. Hence at least one wedge of $d$ angular forms integrates nontrivially. Projecting $b$ onto those circles gives nonzero degree on the cycle $[K]$. This proves both assertions. The degree statement also follows by counting signed preimages of a regular value in the torus, avoiding lower-dimensional strata.

The angular bound is sharp for every $d$ by using $d$ free dials with direct readings. If there are exactly $d$ angular axes and no translations, equality is rigid. The product forces $F'$ to have dimension zero and be connected, hence to be one point. Then $X'=b(K)$ is compact and open in the connected torus, so it is the whole torus. The decoder up to a change of reading coordinates is a quotient by a finite group of angle shifts.

Allowing a different command for each hidden start changes the conclusion dramatically. In the open annulus $1<\|x\|<2$ take two translation coordinates and report the unit direction of $x$. With the hidden radius known every timed circle path can be lifted, even with both endpoint radii prescribed. One translation cannot simultaneously turn an entire radial interval through a right angle. This also shows why the [individual lift theorem](departure.md) and the [section criterion](section_links.md) alone cannot imply common commands.

## When can the keeper demand a reset?

Assume the common command test passes. Let $H_0$ be the identity component of $H$ and factor $Q$ as
$$
 G\xrightarrow{P}G/H_0\xrightarrow{C}G/H .
$$
The second arrow is a finite covering with deck group $H/H_0$.

**Reset criterion.** The following three requirements are equivalent.

1. Every closed request based at $o$ individually admits some common command returning all poses exactly at the end.
2. Lifting $b$ along a generating set of loops of $K$ based at $o$ through $C$ always returns to the starting sheet.
3. There is a continuous function $s:K\to G$ such that the single causal rule $u(t)=s(\gamma(t))-s(\gamma(0))$ tracks every request. This resets on **all** revisits to any reading.

Indeed $b(o)=0$ and any successful command on a based loop must satisfy $Qu=b\gamma$. Thus $Pu$ is its unique intermediate lift starting at zero, proving 2 from 1. If the generators return, so do their inverses and products, and homotopic loops have the same final sheet. Lift $b$ along paths from $o$ to define a single-valued continuous lift through $C$ by the covering lifting criterion. The projection $P$ splits by a continuous homomorphism. In angular coordinates the integer matrix for $P$ has all Smith factors one, since any larger factor would give disconnected kernel. Composing with this splitting gives $s$ with $Qs=b$, as required for 3. The first condition follows immediately.

In particular in this model the keeper can test **feasibility** of universal repeatability by checking finitely many loops independently. The next example shows why the same shortcut can underestimate its **cost**.

## The price of resetting at every return

Take $m$ free handles and $d>0$ visible dials, with $r(p)=Mp$ modulo turns for a full-row-rank integer $d\times m$ matrix. Here the common command test always passes. As in the [calculation for circular controls](../universal/universal_interfaces.md#a-calculation-for-circular-controls), real and integer solvability play different roles.

Write $W(t)\in\mathbb R^d$ for the visible displacement with turns unwrapped, starting at zero. Any command unwraps to $U(t)\in\mathbb R^m$ starting at zero, with $MU=W$ by continuity. For rectifiable requests the least travel on each interval without any reset condition is the length there of
$$
 AW,\qquad A=M^\mathsf{T}(MM^\mathsf{T})^{-1}.
$$
Indeed $AM$ is orthogonal projection, so $AW=AMU$ cannot be longer than $U$.

Demand **repeatability** on the given request. Whenever $W(t)-W(s)$ is integral, $U(t)-U(s)$ must be integral too. The keeper may also pick any interval after play and check that the length of $U$ there is at most $R$ times that of $AW$ there. The keeper cannot require matching commands between different games.

**Theorem.** The smallest travel factor $R$ guaranteed on every rectifiable request is
$$
 R_*=\min_{\substack{S\in\mathbb Z^{m\times d}\\MS=I_d}}
       \ \sup_{x\ne0}\frac{\|Sx\|_2}{\|Ax\|_2}.
$$
The value is identical for causal play and for a separately optimized command with full advance knowledge of each request. Below this price a **single finite polygonal request** defeats every command. With an empty minimum some request forbids repeatability altogether.

**Proof.** An integer right inverse wins causally by setting $U=SW$. If a coordinate loop admits repeatability, its net handle displacement is an integer preimage of that coordinate vector. Thus if no integer right inverse exists already one coordinate loop is impossible. Otherwise an initial right inverse gives a finite upper bound, and only finitely many matrices can improve on it since each column has bounded norm. One can solve the integer equations by Smith normal form and compare squared factors by the largest generalized eigenvalues of $(S^\mathsf{T}S,A^\mathsf{T}A)$.

Fix $0<R<R_*$. Form the finite list of integer right inverses with $\|Se_j\|\le R\|Ae_j\|$ for every coordinate vector. For each listed $S$, select an integer $w\ne0$ with
$$\|Sw\|>R\|Aw\|.$$
Such a vector exists by continuity and scaling a rational witness. Use the straight coordinate loops and all the straight loops $tw$ modulo turns, based at zero, as part of the edges of a triangulation of the visible torus. This requires only finitely many pieces. Cut the unit cube along the rational segments and triangulate with compatible opposite faces. For example include rational hyperplanes defining the segments and their endpoints, repeat each plane by all integer translates, include a fine periodic coordinate grid and subdivide the resulting cells by barycenters. The plane families are locally finite by rationality. Refine enough that every triangle perimeter measured after $A$ is less than $1/R$.

Request a single walk that traverses every edge and also runs each specified loop from start to finish, using connecting edge paths as necessary. Suppose it passes. Repeatability assigns a well-defined handle position modulo turns to **each visited point**. It gives a continuous map on the whole finite graph by gluing the edge maps. The handle image of any triangular boundary has length strictly below one by applying the interval bound on each edge traversal. It has zero winding since any nonzero integer displacement has norm at least one.

Thus the winding homomorphism on integral graph cycles kills the triangular boundaries. It factors through the first homology of the visible torus, giving an integer matrix $S$ on winding vectors. Applying $M$ recovers the visible winding, so $MS=I_d$. Each coordinate loop was traversed in one pass, placing this $S$ on our list. Its selected loop must give displacement $Sw$ at a cost of at most $R\|Aw\|$, impossible. This argument works for $d=1$ with no triangle relations. A nonconstant request already defeats $R=0$.

**Causal corollary.** The exact same $R_*$ holds if the keeper checks travel **only at the very end** but still demands repeatability on all returns. Here the player sees the request only as it happens, with no speed bound and no prior announcement of total distance. Run the defeating walk in the first half of the allotted time. If it remains repeatable, there is a positive-length subpath on which its travel exceeds $R$ times the free travel. A stationary visible interval cannot incur excess since repeatability forces its handle path constant. Walk back along the prescribed route to the expensive subpath and oscillate over it enough times to exhaust any previous savings. Every point there has already been visited, so repeatability fixes the handle path modulo turns and hence its length in both directions. Causality fixes the command on the original walk irrespective of which continuation was chosen. This defeats every proposed causal rule below $R_*$. The witness may now depend on the rule.

In the opening experiment $M=(2,5)$. For the family $(2,n)$ with odd $n\ge3$ the shortest integer preimage of one is $(-(n-1)/2,1)$. The second entry must be odd, and among odd choices this minimizes both its absolute value and the absolute first entry. Hence
$$
 R_*=\sqrt{(n^2+4)(1+(n-1)^2/4)} .
$$
On $n^2+4$ positive laps the free optimum $(2,n)$ even resets at the end. The same unbounded separation therefore holds against **final-check** play on those requests.

### Three cheap loops that cannot all stay cheap

Gear three handles so their contributions to two pointers are $e_1,e_2,e_1+e_2$. A turn of the third handle advances both together. Each of the straight loops in those directions separately costs exactly one for a repeatable solution. Each costs $\sqrt{2/3}$ without resets, since
$$\|A(x,y)\|^2=2(x^2-xy+y^2)/3.$$
Yet a single tour can force factor $\sqrt3$ instead of $\sqrt{3/2}$.

Draw a five-by-five grid on the visible torus. Add the positive diagonal to each cell. Visit every edge and traverse the three loops based at the origin. A factor below $\sqrt3$ would send each little triangular boundary to a loop of length below $3\sqrt2/5<1$. Sum the lower half of the square's triangles. Their boundary makes the two coordinate windings add to the diagonal winding in the handles. But on each long loop the handle displacement has norm strictly below $\sqrt2$. The only possible integer displacements are the respective three unit vectors in three dimensions, contradicting addition. The factor $\sqrt3$ is attained by leaving the third handle still, since
$$
 3\|A(x,y)\|^2-(x^2+y^2)=(x-y)^2 .
$$
This gives a puzzle with two observable pointers, three independent drive wheels and a check on revisits. A challenge can prescribe the continuous route as an ordered sequence of grid edges. Checking only grid vertices would suffice for this lower bound.

**A strict price for missing the future.** Retain all the reset checks and score just the total travel. The causal corollary gives exact factor $\sqrt3$. With advance knowledge the player can guarantee at most $\sqrt2$ on **every** tour. Choose the cheapest for that tour of three integer right inverses
$$
 (x,y,0),\qquad (x-y,0,y),\qquad (0,y-x,x).
$$
Their mean squared norm is $2\|A(x,y)\|^2$, so the mean norm is at most $\sqrt2\|A(x,y)\|$. Apply this to the increments of $W$ on a common partition and sum. Partitions approaching the three lengths can be jointly refined since refinement never decreases polygonal length. The same inequality therefore holds for mean travel and at least one of the three programs attains that bound or better. Thus even choosing which one wheel to leave still, once before moving, can beat every causal rule in the worst case. This separation uses deterministic guarantees.

### An unbounded price for missing the future

Use $d$ pointers with individual drives and one shared drive advancing all pointers together. Thus $M=[I_d\mid\mathbf 1]$. Demand all resets and check total travel. Then

* The optimal deterministic causal factor is exactly $\sqrt{d+1}$.
* With advance knowledge the factor is at most $\sqrt2$ for every $d$, and exactly $\sqrt2$ for every odd $d$.

**Proof.** Put $N=d+1$ and $z=(x_1,\ldots,x_d,0)$. A command for displacement $x$ has form $(x-t\mathbf 1,t)$. Its squared norm is $\sum_{i=1}^N (z_i-t)^2$, minimized at $t=\bar z$ with value $\|Ax\|^2=\|x\|^2-(\sum_i x_i)^2/N$.

Leaving the shared wheel still gives factor $\sqrt N$ by Cauchy–Schwarz with equality along the all-ones vector. Any other integer right inverse uses a nonzero integer $t$ on some $e_j$, costing squared norm $1-2t+Nt^2\ge N-1$ versus free squared norm $(N-1)/N$. The causal corollary now proves the first statement.

For the second, consider the $N$ fixed programs $t=z_j$, one for each wheel we could leave still. Their mean squared norm at each increment equals $2\sum_i (z_i-\bar z)^2$ by expanding the squares. As above the cheapest whole program therefore costs at most $\sqrt2$ times free travel. When $N$ is even, request one straight loop with $N/2$ individual pointers turning once and the others stationary. An exact final reset requires integer $t$ at the end. The closest integers to $\bar z=1/2$ give squared displacement $N/2$ versus free squared travel $N/4$. This attains the bound.

Consequently on odd-dimensional members of this single geared family, seeing the route in advance improves the guaranteed total-travel factor by **exactly** $\sqrt{(d+1)/2}$. All runs use the same observations and reset conditions. The change is entirely in when the player learns the route.

If the route is fixed independently of the player and only **expected** travel matters, choosing the still wheel uniformly at random before seeing any route also guarantees $\sqrt2$ by the same mean calculation. For odd $d$ the half-turning loop above makes this sharp. A keeper allowed to react to the player's commands is a different experiment.

## Scope and prior work

[Repeatable robot controls](https://www.engr.colostate.edu/~aam/pdf/conferences/18.pdf#page=1) already address closed task paths and approximation to preferred inverse controls. [A repeatable motion scheme for redundant manipulators](https://pmc.ncbi.nlm.nih.gov/articles/PMC6769351/) studies returning joint angles to desired starting positions at the end under joint constraints. Here every subloop must close and we vary how much of the route is revealed. [Greenfield and Ji, Proposition 4.1](https://arxiv.org/pdf/1903.10655#page=6) give an affine optimum for a Lipschitz problem in a prescribed homotopy class of homeomorphisms of flat tori. Here the handle torus may have higher dimension. A rule need never define a map on the whole visible torus. The finite tour forces the relevant winding relations inside just one game. These are related precedents and no priority claim is made.

Run **python -B -m unittest lab.test_hidden_control** for the scalar costs, the finite grid obstruction and its matching upper bound on sampled directions. The general arguments above are mathematical proofs. They have no Lean verification here. The length ratio uses simultaneous Euclidean motion. This leaves open the general price of a single total-travel check **with advance knowledge** of the whole tour. Hard stops that affect poses differently, contact feedback and noncommuting rotations also require different models.
