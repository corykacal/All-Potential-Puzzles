# How much of the puzzle must admit a section?

There is an exact step from knowing a route to seeing it unfold. For repeatable tracking with unpriced hidden motion, advance knowledge of a rectifiable route requires a section on the **edges**. A deterministic causal strategy on all such routes requires a section on the **triangles** as well. This is sufficient in **every finite dimension**. A rule that assigns one setting to each reading in all games can demand strictly more.

This settles the two-skeleton question in [Knowing the whole route](advance_control.md#repeated-readings-in-two-dimensions). The proof uses a covering of the hidden choices. The player remembers a choice of sheet over earlier readings so a small part of the route can be extended over an entire chart without knowing what happens next.

## Three tests

Let $K$ be a connected finite polyhedron with the piecewise Euclidean metric. Fix any finite triangulation and write $K^{(j)}$ for the union of its simplices of dimension at most $j$. Let $p:E\to K$ be a locally trivial bundle with nonempty second-countable smooth manifold fiber, possibly disconnected. Transition functions need only be continuous. Write $E_y=p^{-1}(y)$.

The visible request is a timed continuous path $\gamma:[0,1]\to K$. Play consists of a continuous choice $e(t)\in E_{\gamma(t)}$. The player may choose the initial lift. A keeper requires $e(t)=e(s)$ whenever $\gamma(t)=\gamma(s)$. A causal player gives identical outputs on identical visible prefixes. Memory and computation are unrestricted. There is no continuity requirement **between** different games. Require finite visible length in the first two rows, with no bound on its size. Hidden length is unpriced and need not be finite.

**Skeleton theorem.** Each row gives an equivalence.

| What the player must do | Where a section of $p$ must exist |
|---|---|
| Solve each rectifiable request with advance knowledge | $K^{(1)}$ |
| Solve all rectifiable requests by one deterministic causal rule | $K^{(2)}$ |
| Solve every continuous request, even allowing advance knowledge | $K$ |

In the last row a single section works causally and independently of the history. In the middle row a causal rule can depend on the entire past even when one fixed section for all games is impossible. The results concern existence. They give no decision algorithm for unevaluated transition functions, or performance guarantees for a finite-memory player.

## What a trace can see

For a fixed request a repeatable lift descends to a continuous section on its trace. Indeed the continuous surjection from the compact time interval to that trace is a quotient map. Conversely a section on the trace solves the request.

A walk covering every edge proves necessity in the first row. For the last row a connected finite polyhedron is the continuous image of an interval by Hahn–Mazurkiewicz. That request forces a global section.

Here is a useful elementary fact for the upper bounds. For any compact subset $A$ of a rectifiable trace and any triangulation, the inclusion of $A$ into $K$ can be homotoped into the graph of that triangulation, with each point staying inside its original closed simplex. Choose a point missed by $A$ in the interior of each top simplex of dimension at least two. Project radially away from that point to the boundary and interpolate by straight segments. The projections fix common faces. The image of $A$ remains compact of finite one-dimensional Hausdorff measure, since the projection on each closed piece stays away from its center and is Lipschitz there. Repeat in descending dimensions until the graph is reached. The missed points exist because a set of finite length cannot contain any open patch of dimension at least two.

Apply this homotopy to a whole trace. A section over the graph supplies a lift at the deformed end. Lift the homotopy backward by the bundle homotopy lifting theorem. Here the trace need not be a cell complex. The base is compact metric so the bundle has a numerable trivializing cover and [the full homotopy lifting property](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/diecktop.pdf#page=340) applies. This gives the first upper bound. In particular the player need never traverse the graph itself.

## Why triangles are necessary

Suppose the bundle on $K^{(2)}$ has no section. Challenge a proposed rule first with the graph walk. Any successful prefix has now fixed a continuous section on the graph. At least one face has nonextendible boundary data, since independent fillings of all triangles would glue.

Reach this triangle along visited edges. Trace its midpoint subdivision, covering every edge including the boundary. One of the four children again has nonextendible boundary data. Reach and subdivide that child, and continue. Each stage uses boundedly many segments inside the parent, so the lengths sum geometrically. The nested triangles converge to a point and the route extends continuously at the finite accumulation time. The choices define one request against the particular rule, since future decisions cannot change completed prefixes.

Success would force the sections on late child boundaries into a single contractible coordinate ball of the fiber in a local bundle chart. Indeed each entire boundary is visited during its stage and the lift must converge at the endpoint. Such boundary data extend by a radial contraction, a contradiction. This is the [shrinking triangle argument](advance_control.md#repeated-readings-in-two-dimensions) with ordinary bundle charts in place of rotation coordinates. It also covers a lower-dimensional base, where the graph walk alone suffices.

## A bundle of remembered sheets

Assume now a section $\sigma$ on $K^{(2)}$. We construct a bundle $\widetilde E\to K$ with connected simply connected manifold fibers and a map $\widetilde E\to E$ over $K$. Its fiber maps cover the chosen components. The construction is the reason higher-dimensional faces need no extra compatibility test.

Use the open vertex stars $U_i$ in the given triangulation. Each nonempty intersection is contractible by contraction to the barycenter of the indicated face. Its intersection with $K^{(2)}$ is nonempty and contractible for one, two or three stars, by the same contraction. Trivialize the original bundle separately over each star. This uses only triviality over a contractible paracompact set.

In coordinates on $U_i$ the section gives a function $h_i$ on $U_i\cap K^{(2)}$ into one fiber component $F_i$. For each nonempty double overlap, the transition $g_{ij}(x,\cdot)$ from chart $j$ to chart $i$ sends $F_j$ onto $F_i$. It does so along the edge by agreement of the section. Connectedness of the overlap and continuity keep the component fixed.

Choose universal coverings $q_i:\widetilde F_i\to F_i$ and lift each $h_i$ to $\widetilde h_i$. On a double overlap lift the map
$$
 (x,z)\longmapsto g_{ij}(x,q_j(z))
$$
to $\widetilde F_i$. Its domain $(U_i\cap U_j)\times\widetilde F_j$ is simply connected. Choose the lift $\widetilde g_{ij}$ so that it takes $\widetilde h_j$ to $\widetilde h_i$ at the edge midpoint. Uniqueness of lifts gives the same agreement on the entire part of this overlap lying in $K^{(2)}$.

The lifted transitions are inverse in pairs by the same uniqueness, comparing the composite to the identity. On a triple overlap the two maps
$$
 \widetilde g_{ij}(x,\widetilde g_{jk}(x,z))
 \quad\text{and}\quad
 \widetilde g_{ik}(x,z)
$$
lift the same map. They agree at $z=\widetilde h_k(x)$ for $x$ the triangle barycenter. Their domain is connected, so they agree everywhere. This gives all gluing identities even when the base has arbitrarily high dimension. Glue the lifted charts to obtain $\widetilde E$. The maps $q_i$ project the new bundle to the old one.

## Extending the past over a whole chart

**Extension lemma.** Let $A$ be any compact subset of a rectifiable trace in $K$. Every continuous map $f:A\to Y$ into a connected simply connected smooth manifold extends to a continuous map on $K$.

For nonempty $A$, extend $f$ to a neighborhood $V$ first. A smooth manifold embeds as a closed submanifold in Euclidean space, so one can extend coordinates by Tietze and retract on a tubular neighborhood. Take a triangulation fine enough that all closed simplices meeting $A$ lie in $V$. The radial argument above homotopes $A$ into the graph inside the union of these simplices. Compose with the neighborhood extension. Every map from this finite subgraph into $Y$ is nullhomotopic, by connecting vertex values to one point and filling the resulting edge loops. Thus $f$ has a nullhomotopy on $A$.

To obtain an exact extension, prescribe this nullhomotopy on $A\times[0,1]$ and its constant end value on $K\times\{1\}$. Extend to a neighborhood in $K\times[0,1]$ as before. By compactness this includes $W\times[0,1]$ for a neighborhood $W$ of $A$. Evaluate at a continuous time equal to zero on $A$ and one outside $W$. The empty case is immediate.

**Causal rule.** Keep a continuous section of $\widetilde E$ on the compact past trace. Fix a finite chart cover with a common radius $\delta>0$ such that every closed ball of radius $\delta$ lies inside some chart. At the current reading take such a ball and the first suitable chart in a fixed order. The remembered assignments on the intersection of the ball with the past trace form a continuous map on a compact subset of that trace into a simply connected model fiber. The lemma extends it throughout the ball.

Follow the extension until reaching distance $\delta$ from the restart point or finishing the request. The remembered assignments and new assignments glue continuously on the union of old and newly visited closed sets. Retain only the values on visited points. At the start use an empty past. Fix choices of extensions once for each collection of prefix data, without any appeal to the future. Project through $\widetilde E\to E$ to play.

Every completed stage before termination uses at least $\delta$ of visible length. At most $1+\lfloor L/\delta\rfloor$ charts are used for length $L$. This uniform bound on the number of stages avoids accumulating changes of chart. The extension can be complicated when old visits are very close together, which is why the proof gives no travel estimate. This proves the middle upper bound.

## Three different travel guarantees

Use compact fibers and a metric on $E$ for which bundle charts are locally bi-Lipschitz in product coordinates. Score length in $E$ against visible length in $K$. A product metric includes travel of the visible component. For a bundle realized inside $K\times G$ one can also score just the $G$ component as discussed below.

**1. Finite travel per game.** The middle row above then guarantees finite hidden travel on every rectifiable request. Choose a finite system of smaller compact charts in the original bundle. The remembered covering has local charts over these after shrinking as necessary, obtained by lifting the original local trivializations to the universal covers of the selected fiber components. To see this, intersect an open star with an original chart and restrict to a contractible neighborhood. The change of trivialization lifts on its product with the universal cover by the same lifting argument as before. Changes among these smaller lifted charts are locally Lipschitz since the downstairs changes are and covering maps have smooth local inverses in fiber coordinates.

The extension lemma preserves Lipschitz data. Start from a continuous extension into a closed Euclidean embedding of the target. Approximate uniformly by a Lipschitz map, for instance by interpolation on a fine triangulation. Correct the small residual on $A$ by extending each residual coordinate with the McShane formula and clipping to its original range. For a sufficiently fine approximation the corrected map stays in a tubular neighborhood of the compact image. Retract smoothly. This gives exact Lipschitz extension, without promising to preserve the Lipschitz constant.

Use balls of radius $2\delta$ for extension but move only through the concentric ball of radius $\delta$. Inductively the remembered assignment is locally Lipschitz on the old trace in lifted charts. On the closed larger intersection compactness makes its coordinates Lipschitz. The extension agrees with old values throughout that intersection, leaving room around the entire new segment. Thus the glued assignment is still locally Lipschitz on the enlarged trace. After finitely many stages the projected assignment on the compact trace is Lipschitz, with a constant that can depend on the particular game.

**2. Uniform deterministic causal travel.** For a fixed constant $C$, one causal strategy with total length at most $C$ times visible length on every rectifiable request exists **exactly** when there is a global $C$-Lipschitz section. Only compactness of the fibers and a compatible metric are needed for this statement.

A Lipschitz section suffices. Conversely visit any finite set of points and traverse a shortest path between each pair, using connectors. The piecewise Euclidean metric is intrinsic and geodesic. Allow time after this finite prefix for an arbitrary continuation. If two assigned values were farther apart than $C$ times their base distance, return to that pair and oscillate on its shortest path. Repeatability enforces the same values at each endpoint. Enough repetitions defeat the total bound, whatever savings were made before. Causality fixes the prefix even though the choice of pair depends on its outcome.

Hence every finite set admits a $C$-Lipschitz assignment in the prescribed fibers. In the compact product of all fibers each pair inequality is closed, so the finite intersection property gives a simultaneous assignment. It is automatically a continuous section. The proof also works when scoring only a coordinate $u$ of a section $(y,u)$ in a subbundle of $K\times G$, using the metric on $G$ for each inequality. In particular one need not charge twice for visible travel.

**3. Uniform travel with advance knowledge.** In the compact locally bi-Lipschitz model, existence of a section on the graph already gives a finite uniform factor with advance knowledge. The same construction works in expectation for a randomized causal player against each fixed route, with success almost surely for that route.

First subdivide to trivialize over each closed simplex in a slightly larger Lipschitz chart. A section on the new graph exists by the first row already proved, applied to a walk covering this graph. Make it Lipschitz by keeping vertex values and joining the corresponding endpoint values in each edge chart by a piecewise smooth path in the same component.

Choose independently in each simplex of dimension at least two a random center uniformly in a small closed ball in its relative interior. In descending dimension $j$ project the $j$-skeleton radially to the $(j-1)$-skeleton away from these centers, fixing all lower faces. Denote the successive requested paths by $\gamma_j$, starting with the original request in the top skeleton.

Conditional on the path at level $j$, every new center misses its compact rectifiable trace almost surely. This conditioning is legitimate because only centers in higher dimensions have affected the incoming path. The projection then gives another rectifiable path. Moreover
$$
 \mathbb E[\operatorname{len}(\gamma_{j-1})\mid\gamma_j]
 \le B_j\operatorname{len}(\gamma_j)
$$
for a finite constant independent of the path. Indeed on each simplex the projection from $c$ has local Lipschitz bound $D/|x-c|$. The radial distance to the boundary as a function of direction is uniformly Lipschitz for centers in the chosen ball, by the finitely many supporting face equations and the positive distance from the boundary. Normalizing the direction accounts for the inverse distance. Its integral over the center ball is uniformly bounded in $x$ because $j\ge2$. Integrate along the incoming path parameterized by arc length and use Tonelli. On the closed set of times spent in lower faces the path is unchanged, hence the speeds agree almost everywhere there. One can check this in piecewise linear coordinates or by metric derivatives at density points.

Now lift the final graph path by the fixed graph section. In ascending dimension transport the lower lift back along each radial segment by keeping its fiber coordinate constant in the chart of that simplex. This agrees on shared faces because there the radial segments are constant. The resulting assignment depends only on the visible point and the chosen centers, so revisits agree. If $L_j$ denotes the length of the resulting lift at level $j$, compact chart bounds give
$$
 L_j\le D_j\bigl(\operatorname{len}(\gamma_j)+L_{j-1}\bigr).
$$
Indeed on an interval in a simplex interior use the Lipschitz dependence on the new base point and the preceding lift. On the remaining closed set of times the two lifts agree. To justify the length estimate across infinitely many intervals, split any finite partition at the entry and exit points of visited intervals containing partition endpoints. Across the intervening gaps with endpoints in the closed set, use the preceding lift's length there. All constants are uniform over the finitely many charts.

Combining the two estimates gives finite expected total length at most a constant times original length. Thus a suitable fixed choice exists for every known request. Drawing all centers before an independent route is revealed instead gives a causal strategy with the asserted probabilistic guarantee. It can fail on a route chosen after seeing the centers. The argument is a path-length use of the [radial deformation method](https://encyclopediaofmath.org/wiki/Federer-Fleming_deformation_theorem). Integer winding and singular frames can make the optimal constant a separate problem.

## Returning every hidden pose under a common command

Apply the theorem to the [compact group experiment](advance_control.md#common-controls-under-rotations). Assume its translate criterion passes, so the visible reading $y$ selects the coset $b(y)=a_y H$ of representatives sending the reference fiber $F$ onto the actual fiber. Write
$$
 N=\{g\in G:gp=p\ \text{for every }p\in F\}.
$$
This closed normal subgroup of $H$ is the pointwise stabilizer. For actual hidden resets use the pullback bundle
$$
 E=\{(y,aN):aH=b(y)\}\longrightarrow K.
$$
Its fiber is $H/N$. For resets of the command itself use the same construction with $N$ replaced by the trivial subgroup. Closed subgroups of the compact Lie group give the required manifold fibers and local trivializations.

Choose an initial representative $a_0$ sending $F$ to the starting fiber. A command $g(t)$ tracks exactly when $g(t)a_0H=b(\gamma(t))$. Two times over a common reading give identical poses from every compatible start precisely when the cosets $g(t)a_0N$ agree. Conversely a chosen repeatable lift in $E$ can be represented by a continuous $a(t)\in G$ using the local sections of $G\to G/N$. Start with any representative of the chosen initial value. The command $a(t)a(0)^{-1}$ works on every hidden start. Representative choices can be made causally by following local sections through overlapping charts, as in the compact group proof. This separates physical resets from the potentially stronger demand to restore every actuator.

## Strict examples

* The doubled dial $z\mapsto z^2$ fails the graph test. A full visible turn exchanges the two starts.
* The [globe](advance_control.md#the-globe-experiment) passes the graph test but fails on triangles. A route missing a point admits a frame. A global frame on the sphere contradicts the hairy ball theorem.
* Take $G=\mathrm{Sp}(2)$ acting on itself by left multiplication. Report the quaternionic line spanned by the first column, a point of $\mathbb H P^1=S^4$. The [classical homogeneous space description](https://arxiv.org/pdf/2008.08544#page=9) gives fiber $\mathrm{Sp}(1)\times\mathrm{Sp}(1)$. The two-skeleton misses a point, so the bundle there is trivial by restriction from a punctured sphere. A deterministic causal rule therefore handles every rectifiable request with exact resets. Yet a global section would give a unit first vector in each quaternionic line, a section of $S^7\to S^4$. This is impossible on fourth homology. Thus no finite uniform deterministic causal travel factor exists. This example uses ideal quaternionic transformations, with no claim of a built mechanism.
* Direct product bundles pass all three tests by choosing a fixed hidden setting.

For the quaternionic example use a smooth triangulation and the usual invariant rotation metric. Right translation by the initial frame preserves lengths, so the coordinate-only travel test applies directly to group commands. The randomized construction gives a finite expected factor against a route fixed independently. The sharp advance factor remains open here.

## Prior work and scope

[Roberts, section 4.1](https://arxiv.org/pdf/1411.5779#page=8) constructs fiberwise universal covers using coherent local splittings. [Neeb, Wagemann and Wockel](https://arxiv.org/abs/1108.5853) study obstruction classes for principal bundle lifts through central extensions. The local lifting mechanism above belongs to this established subject. The operational question here is how much compatibility is forced by a player seeing only a prefix, and how remembered sheets let the player extend a past trace. The proofs separate a known trace, a causal rule, and a single field of settings. No priority claim is made.

The topological arguments have no Lean verification, numerical experiment or physical validation here. [SpineTravel.lean](../../proofs/SpineTravel.lean) checks the combinatorial step of the second guarantee, the reduction to finite menus and the integer price criterion, with compactness and open failures as hypotheses. Local triviality matters. The [exit problem](exit_links.md) allows branching and degenerating fibers for which these chart arguments need separate justification. No part of this criterion allows a stop to erase distinctions between hidden starts.
