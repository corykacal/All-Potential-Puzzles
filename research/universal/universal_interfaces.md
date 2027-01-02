# When the same station is a different place

Put a dial between two roads. The first road leaves the dial at a mark and the second requires that same mark. If the dial locks while the player is stopped, there is one way to join them. If turning the dial while stopped is free, the player can wind it any integer number of times. The minimum price is unchanged. The space of cheapest plays now has infinitely many components.

The effect can escape every shorter test. In [a chain of arbitrary length](#every-shorter-chain-can-pass-the-wrong-test), locking and releasing the dials give equivalent spaces of solutions on every proper contiguous part tested with its cut ends open. Close both ends of the whole chain and only the free version has the winding classes.

This note extends the [common landing theorem](universal_realization.md#real-stations-where-a-player-chooses-the-next-road). It treats continuous timed plays with **no handoff times supplied**. There is an exact realization with [one priced coordinate per road](#a-finite-polynomial-realization) for arbitrary finite simplicial landing maps. It allows the road choices themselves to move during travel.

## What to retain at a station

A station $v$ has a compact metrizable space $H_v$ of internal poses. Road $e$ from $v$ to $w$ has a compact metrizable space $E_e$ of crossing choices with continuous maps

$$
H_v \ \xleftarrow{\ s_e\ }\ E_e\ \xrightarrow{\ t_e\ }\ H_w .
$$

For a reversible road exchange the maps when traveling backward. Use a finite graph with distinct endpoints on each road. Parallel roads are allowed. A self-returning road can be subdivided at a new station carrying its choice space, with identity maps there and **frozen** matching if exact retention is required. A direction restriction, if wanted, is an extra rule.

The operating space is made of all stations and cylinders $E_e\times[0,1]$. Identify $(u,0)$ with $s_e(u)$ and $(u,1)$ with $t_e(u)$. The road interiors remain disjoint. This is a compact metrizable quotient, since the equivalence relation identifying ends by their station images is closed. Projecting each station to its name and forgetting $u$ gives the ordinary graph with unit edge lengths. Use continuous paths on $[0,1]$ with fixed starting and finishing poses. Give them the uniform topology. There is no speed bound. Pauses and simultaneous movements of unpriced coordinates are permitted.

First suppose the road choice $u$ is **latched**. During every connected visit to an open cylinder it is constant. This follows automatically for discrete choices. For a continuous choice it is a constraint, for instance a selector locked while a carriage is off its docks. The [unlatched theorem](#free-motion-inside-a-road) treats another model. Charge the variation of longitudinal progress on each visit times $c_e(u)$, continuous and bounded below by a common positive number. A monotone crossing pays $c_e(u)$.

At a station specify what movement is permitted. The simplest rules are the following.

| Rule | Legal transition from $a$ to $b$ at the station | Data retained in a play |
|---|---|---|
| Frozen | Only $a=b$ | That exact pose |
| Free | Any continuous path in $H_v$ | The entire path, including winding |
| Partially locked | A path in one fiber of a fixed sensor $H_v\to B_v$ | Its common reading and the path in that fiber |
| Paid | A specified path with its own nonnegative cost | The path and its cost |

For the general rule use allowed station paths closed under pauses, increasing reparametrization by continuous nondecreasing surjections and concatenation. Allow constants at zero cost. Costs are reparametrization invariant and additive on concatenation. A failed road excursion back to the same end can be replaced by a wait because its latch is unchanged. Evaluate station legality and cost on the station trace with such excursions flattened to waits. This convention covers infinitely many small attempts without allowing a frozen quantity to drift on an accumulation set of times. Equivalently one may require finitely many attempts. A jam changing a latch, a clock, a stamp or another mission variable must be modeled as an actual transition.

## An exact classification for a fixed route

Let $e_1,\ldots,e_r$ run from station $v_0$ through $v_r$, with repetitions allowed. For each $j$ choose $u_j\in E_{e_j}$. Let $a_i$ be the arrival pose at $v_i$ and $b_i$ its departure pose. Use the prescribed start for $a_0$, the prescribed finish for $b_r$, and otherwise

$$
a_i=t_{e_i}(u_i),\qquad b_i=s_{e_{i+1}}(u_{i+1}).
$$

Choose a legal path $\eta_i$ in $H_{v_i}$ from $a_i$ to $b_i$. Call the space of these tuples $J$, with its subspace topology in the product of the choice spaces and uniform path spaces. Its cost is

$$
C(u,\eta)=\sum_{j=1}^r c_{e_j}(u_j)+\sum_{i=0}^r \ell_{v_i}(\eta_i).
$$

The empty word uses just a station path. A route is feasible at a budget exactly when such a tuple fits. One direction follows by executing the choices serially. In the other direction flatten failed attempts and straighten longitudinal reversals on completed crossings. Every nonconstant failed attempt and every actual reversal on a completed crossing costs strictly extra. A finite-cost path has only finitely many completed crossings. Flattening countably many failed attempts is continuous, since a continuous path on a compact interval is uniformly continuous and the diameters on disjoint shrinking intervals tend to zero.

**Optimal-space theorem.** Suppose the global minimum $D$ is attained and finite. The space of all minimizing timed plays has homotopy type

$$
\coprod_{\text{winning road words }w}\ \{(u,\eta)\in J_w:C(u,\eta)=D\}.
$$

Each summand is a separate open and closed part of the optimal space up to the equivalence proved below. No regular intersection hypothesis is needed. For a fixed scalar objective, the same result holds with additional restrictions on the complete road word. Nonnegative vector charges give the same existence test coordinatewise when erasing excursions cannot increase any charge. The topology claim concerns an attained scalar minimum with strictly positive road prices.

For frozen stations $J$ is a **strict fiber product**. Each consecutive pair must satisfy $t_{e_i}(u_i)=s_{e_{i+1}}(u_{i+1})$ exactly. For free stations the path variables give the standard [homotopy pullback](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mayponto.pdf#page=40) at each joint. At an intermediate station between two spaces $E,F$ with maps $f,g$ to $H$, the factor is

$$
E\times_H^h F=\{(x,\eta,y): \eta(0)=f(x),\ \eta(1)=g(y)\}.
$$

Use all the joints at once. The **same** road choice must be used in its two adjacent tests. The end conditions are joints with one-point spaces. If the first or last pose is unconstrained, specify whether its adjustment path is part of the play. For open subassemblies below we omit the outside joints.

### What a shortest-path algorithm can forget

* For finite frozen stations, unfold the graph to vertices $(v,h)$, one per pose. Between a specified pair of poses retain the least crossing price on each road and its **entire** minimizing choice space. Compute shortest paths on this graph. Each winning lifted route contributes the product of its retained spaces. Different lifts of one printed word can contribute different pieces. Positive prices rule out repetition of a full lifted vertex, even when the station name recurs. The [point-separator analysis](../boards/dock_separator.md) explains why a first crossing and a first touch can differ if one tries to infer such a decomposition from an unmarked physical layout.
* For free stations with finitely many closed path components, use $(v,\alpha)$ for a component instead. A road between two components costs the minimum of $c_e$ on the choices landing in those components. These are compact sets. Any two successive choices with matching components can be joined freely. This gives exact distances, including attainment. To recover the space of optimal motions, take the homotopy pullbacks of the minimizing choice spaces over the actual station components. Collapsing each component to a point can discard topology.
* For arbitrary compact frozen stations the product equalities are closed. If any route is feasible, one witness bounds the number of crossings worth considering. There are finitely many words below that bound and each has a compact tuple domain. This also gives attainment. For general free or paid rules attainment needs its own proof. Closed poses alone say little about limits of allowed paths.

For instance take two marked poses, red and blue, on a sliding interval. The first road may land at red for 1 or blue for 3. The second can depart red for 4 or blue for 1. A frozen handoff costs $\min(1+4,3+1)=4$. A free change of color gives 2. If red-to-blue change costs $p\ge0$ and the reverse also costs $p$, the exact answer is $\min(4,2+p)$. At the tie $p=2$ both choices occur. If color changes themselves have several distinct optimal motions, all those motions enter the tuple space.

## Unmarked motions with latched road choices

Here is why the tuple calculation describes continuous motions even when nobody records the time of a handoff. Counting marked concatenations without this step might count a pause many times.

**Separate the words.** A minimum has only monotone complete traversals and station motions. Its number of crossings is at most $D/\min c_e$. For a uniformly convergent sequence of optimal paths with one word, take a subsequence on which all finitely many crossing start and end times converge. Consecutive endpoints of a road are distinct graph vertices. Uniform convergence prevents that crossing interval from shrinking to a point. On each limit interval the projected traversal is monotone with the same endpoints, and any new endpoint pauses belong to the neighboring stations. Its word is unchanged. Thus each word is closed among optima, hence also open because there are finitely many.

Fix a word of $r$ crossings. Write $S(t)$ for the length traveled up to $t$ on the projected unit graph. It increases weakly from 0 to $r$ and equals $i$ at the $i$th station visit. This function varies continuously in the uniform topology. Length on each side of $t$ is lower semicontinuous by fixed finite partitions. The two lengths sum to the fixed $r$, so each converges pointwise. Monotonicity and continuity of the limit give uniform convergence. This is the [fixed-length argument](../spaces/face_length.md#splitting-continuously-without-picking-a-pause-endpoint) on the projection only. It would be wrong to declare the full physical path constant whenever $S$ is constant.

**Recover the choices and station motions.** For each road $j$ read its latched choice at any time with $j-1<S(t)<j$. Nearby plays use the same road at that time, so the choice varies continuously. Define the padded station path

$$
R_i(t)=
\begin{cases}
a_i&S(t)<i,\\
\gamma(t)&S(t)=i,\\
b_i&S(t)>i.
\end{cases}
$$

This records the whole motion at $i$ with extra waits. It is continuous in the play and time jointly. At a limit with $S(t)=i$ approached from below, the point in the previous open cylinder tends to its arrival endpoint because its label converges and its progress tends to one. Hence $\gamma(t)=a_i$ for that limit. The departure case is identical. On the level itself use continuity of evaluation. Compactness of the time interval gives continuity into the uniform path space. This construction does not choose the first or last time on a plateau.

**Move to fixed slots.** Use $2r+1$ stages, alternating station and crossing. Their original traces are $R_i(t)$ and the latched road with progress

$$
P_j(t)=\operatorname{clamp}(S(t)-j+1,0,1).
$$

For stage $k=0,\ldots,2r$ use the clock

$$
f_k(t)=(1-\lambda)t+\lambda\,\operatorname{clamp}((2r+1)t-k,0,1)
\quad(0\le\lambda\le1).
$$

At any time $f_0(t)\ge f_1(t)\ge\cdots\ge f_{2r}(t)$. Evaluate each stage on its own clock. The stage order is respected. In detail let $S'=\sum_j P_j(f_{2j-1}(t))$. All road progresses before a fractional one equal one and all after it equal zero. If $i<S'<i+1$, use the corresponding point of road $i+1$. If $S'=i$, use $R_i(f_{2i}(t))$. When the previous road is interior the station clock is no later than its clock, so the station trace still equals its arrival pose. When the next road is interior it already equals the departure pose. These equalities make the formulas agree in the limit at every joint, proving joint continuity. A nonconstant station segment is never skipped. Whenever the station clock runs inside its original level interval the new progress equals that integer.

At $\lambda=0$ this is the given path. At one, each stage occupies its own fixed slot. Interpolate each crossing's progress there to linear progress. This preserves monotonicity, the latched choices and every cost. The result is the fixed-slot execution of the extracted tuple. Starting in the other direction with a tuple, executing and extracting adds only waits to the station paths. Interpolate their clocks to the identity. These two homotopies prove the theorem, including its restriction to tied minimizers with the stated station tariffs.

## Free motion inside a road

Remove the latch. While the longitudinal coordinate lies strictly between the ends, allow **any** continuous choice $u(t)\in E_e$. It need not converge as the traveler reaches a collapsed end. Assume every station permits all its continuous motions for free, the longitudinal cost $c_e$ is constant per road, and lateral motion costs zero. The sole requirement at an end is continuity into the cylinder quotient.

**Theorem.** Inclusion of the latched optimal plays in these unlatched optimal plays is a homotopy equivalence, preserving the road word. Their minimum prices also agree.

A failed excursion can be replaced by the path obtained by projecting it back onto its own dock via $s_e$ or $t_e$. That projection is continuous on the cylinder away from its opposite end. For infinitely many same-end excursions of finite total variation the depths of the small ones tend to zero, so the replacements are collectively continuous. On a complete traverse hold any one interior choice constant and move its earlier and later changes to the two docks using the respective endpoint maps. Such moves are free. Thus each word costs at least its monotone latched version, and every optimum travels monotonically on the roads. A positive additional charge for nonconstant lateral motion forces all optima to be latched under these same free-station assumptions. Without free station motion that inference can fail.

**Continuity of the reduction.** The preceding choice of an interior time suffices for costs. A continuous deformation of *all* plays needs more care.

1. On each cylinder change progress $q$ to $\operatorname{clamp}((q-\delta)/(1-2\delta),0,1)$, increasing $\delta$ from zero to $1/4$. This descends to a continuous map of the glued space fixing each station. The portions that reach an end are now allowed station paths. Every full monotone traversal remains full and monotone.
2. Use the original progress $S$. On road $j$ choose a time $a$ with $S(a)-j+1$ strictly between $1/16$ and $1/8$, and $b$ with value strictly between $7/8$ and $15/16$. For continuous choices take the mean of time weighted by a continuous tent function of progress positive exactly inside the specified interval. The integral of each weight is positive. Monotonicity places its mean time inside that interval. These cuts depend continuously on the play. The old path on $[a,b]$ is strictly in the open cylinder, so its entire $E_e$ trace including both ends varies continuously. The new collapsed progress there starts at zero and ends at one. Between consecutive such intervals only station motion remains.
3. Move the resulting cuts to fixed slots by piecewise linear time reparametrization. All slots have positive original duration. Straighten the collapsed progress on each crossing slot to linear progress while keeping the old continuous label trace $u:[0,1]\to E_e$. Even if some initial subinterval was at the collapsed end, the chosen lift of its label came from the old interior. Thus there is no need to choose a lift of an arbitrary station path.
4. Insert short constant slots just before and after each road. For $0\le\lambda\le1$ put $\alpha=\lambda/2$. Use $u(\alpha+(1-2\alpha)t)$ during the crossing. In the preceding slot use the $s_e$ image of the prefix $u|_{[0,\alpha]}$, and in the following slot the $t_e$ image of the suffix $u|_{[1-\alpha,1]}$, both read in increasing order. At one only $u(1/2)$ travels the road.

All steps preserve costs and depend continuously on the input in the uniform topology. Each step keeps a latched play latched. The final map into the latched subspace is therefore a homotopy inverse to inclusion. This proves the claim even for repeated roads and for arbitrary noninjective landing maps.

**Failure when only the station is locked.** Let $H=E=[0,1]$ with the identity landing map. Start and finish at the same end of the road with respective hidden coordinates 0 and 1. Freeze motion at the dock but allow free lateral movement at every strictly positive road depth. Leave to depth $\epsilon$, change the setting and return. The infimum is zero and cannot be attained. Even charging lateral variation at a positive rate leaves a vanishing longitudinal surcharge. A latch, a common landing, and a finite clearance requirement are genuinely different specifications.

## How much of an interface can be erased?

Consider replacing an internal station $H$ by a point, leaving the adjacent choice spaces unchanged. Test this against **all** incident modules. The following table concerns the natural map forgetting the adjustment path. Take $H$ to be a nonempty finite CW complex and allow all its paths for free.

| Requirement for every surrounding pair | Exact condition on $H$ |
|---|---|
| Same feasibility and minimum cost for any road prices | Path connected |
| Also preserve the set of path components of the motion space | Simply connected |
| Also preserve every homotopy group through dimension $k\ge1$, at every basepoint | $(k+1)$-connected |
| Preserve the full homotopy type by the forgetful map | Contractible |

Indeed the endpoint evaluation $H^{[0,1]}\to H\times H$ is a fibration. Pull back along the two adjacent landing maps. The fiber over a pair is the space of paths between its images. If $H$ is path connected this has the homotopy type of the based loop space $\Omega H$ by concatenating a fixed path back. The [long exact sequence of a fibration](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=385) gives the claimed isomorphisms when the fiber has trivial groups through dimension $k$. Conversely use two point modules landing at arbitrary poses to test existence and at the same pose to expose $\Omega H$ itself. Here $\pi_j(\Omega H)=\pi_{j+1}(H)$, with components recording $\pi_1(H)$. For a finite CW complex vanishing of all these groups plus path connectedness implies contractibility by Whitehead's theorem.

If $H$ is contractible, contract to a fixed pose. A continuous section joins any pair by going to that pose and reversing the second contraction. To deform a given path to this choice, apply a fraction of the contraction to it pointwise and prepend and append the corresponding endpoint tracks. At the end the middle path is constant. Rescale the pauses. This homotopy works over the endpoint pair, so it works after **any** base change and at multiple joints at once. For frozen poses even universal feasibility requires that $H$ have only one point. Two distinct poses tested by constant arrivals and departures prove necessity.

### Exactly how many wedges may be out?

The [wedge assembly](../tilt/assembly_memory.md#what-continuity-adds) gives a physical interpretation of every row of the table. There are $r\ge1$ independent wedges with two seated poses apiece and a prescribed continuous track between them. Permit at most $e$ wedges away from their seats at a time. Under that experiment the station space $H$ is the $e$-skeleton of the $r$-cube. Charge nothing for motion within this station.

One vacancy suffices to forget the previous poses when only feasibility is tested. To forget the station and preserve components and all homotopy groups through degree $k\ge0$ for **all** neighboring modules requires exactly

$$
e_{\min}=\min(r,k+2).
$$

For $1\le e<r$ the skeleton is $(e-1)$-connected by [cellular approximation applied to the full cube and its skeleton](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=360). The boundary of any $(e+1)$-face supplies a nontrivial $e$-sphere. Its nonzero cellular cycle cannot bound because the skeleton has no $(e+1)$-cells. A road pair meeting the same seated vertex therefore detects the obstruction in $\Omega H$. At $e=0$ distinct vertices already disprove feasibility. At $e=r$ the entire cube is contractible.

On four wedges the outcomes for two fixed landings are particularly different.

| Vacancies | What the connecting paths remember |
|---:|---|
| 1 | Infinitely many components, corresponding to loops in a graph of rank 17 |
| 2 | One component with fundamental group $\mathbb Z^7$ |
| 3 | Simply connected with second homotopy group $\mathbb Z$ |
| 4 | Contractible |

At two vacancies there are $16-32+24=8$ units of Euler characteristic, so $H_2(H;\mathbb Z)=\mathbb Z^7$. This group is free since it is a subgroup of the cellular 2-chains. The [Hurewicz theorem](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=375) identifies it with $\pi_2(H)$. At three vacancies the boundary is a three-sphere. A finite check encoded cells as words on $0,1,*$ with one star per free coordinate. For $1\le r\le8$, eliminating the boundary columns over the field of two elements, replacing each star in turn by both endpoints, agreed at all 44 skeleton sizes with the predicted top reduced Betti number

$$
(-1)^e\left(\sum_{j=0}^e(-1)^j2^{r-j}\binom rj-1\right).
$$

This count tests the cubical model. The wedge identification assumes the specified tracks remain independent throughout the permitted motions.

### Exact matching, motion and tangency

For just one joint, if one of $f:E\to H$ and $g:F\to H$ is a Hurewicz fibration, strict matching includes into free matching by a homotopy equivalence. For instance lift the connecting path from the point of $E$. Advance along the lift while shortening the remaining path from the front. At the end the match is exact. The construction is continuous by the homotopy lifting property applied to the entire triple space. It keeps initially strict matches strict. This proof does not assume the landing map of an optimum is automatically a fibration. [Recio-Mitter, Remark 1.10](https://arxiv.org/pdf/2002.07693#page=3) gives a failure for ordinary geodesics.

Consider two sliders $x,y\in[-1,1]$ reporting points in $H=[-1,1]\times[-1,1]$ by

$$
f(x)=(x,0),\qquad g(y)=(y,(y^2-1/4)^2+\delta).
$$

At $\delta=0$ the two exact matches are tangencies. For $0<\delta<1/16$ there are none. For $-1/16<\delta<0$ there are four transverse matches. Yet the freely adjustable path space is contractible throughout by the table. Even transversality alone does not authorize changing the matching rule. The [folded dial comparison](../boards/interface_prior.md) treats a tolerance band as a third physical rule.

### Every shorter chain can pass the wrong test

Fix any nonempty path-connected finite complex $H$ and a mark $h$. Use $n\ge2$ internal copies of $H$ in a line. The two outer stations are points. The first and last road choices are singletons, landing at $h$ in the adjacent hidden stations. Each intervening road has choice space $H$ and reports its choice unchanged at both ends. Charge one per road.

With frozen station poses there is exactly one choice tuple on the full forward route. With free motion the tuple is a sequence of $n$ composable paths in $H$, beginning and ending at $h$, with their intermediate poses exactly the road choices. Concatenation on $n$ equal time intervals and restriction are inverse homeomorphisms to $\Omega(H,h)$. There is no cheaper route. Thus the cheapest play spaces have respective types a point and $\Omega H$.

Cut out **any proper contiguous subchain of roads**, leaving its cut ports unconstrained. If neither point road remains, strict choices form $H$. Free choices give a path in $H$ with neither endpoint constrained, or just $H$ for one road. The constant-path inclusion is a homotopy equivalence by shrinking the time parameter. If one point road remains, strict choices give a point and free choices give a path based at only one end, again contractible. The comparison passes every such test. It fails on the full chain whenever $\Omega H$ is noncontractible. A local deformation may have to move the road choice used by its neighbor. To apply the fibration argument globally one must control the simultaneous map of all the affected ports, or keep equivalences relative to the remaining interfaces.

For $H=S^1$ the full free space has one contractible component for every integer, seen by lifting angles to the real line. For $H=S^2$ it is connected with integral homology $\mathbb Z$ in every nonnegative dimension by the [loop-space calculation](https://pi.math.cornell.edu/~hatcher/AT/ATch5.pdf#page=12). This last space cannot have the homotopy type of any finite simplicial complex. The [polynomial realization](#a-finite-polynomial-realization) can nevertheless have a contractible whole configuration space. In [the winding puzzle](../words/rope_memory.md#a-station-that-retains-history) winding instead labels the components of stored poses, with contractible free adjustments inside each component.

## Counting components across several moving interfaces

For a fixed winning road word with free stations take a path component $C$ of the optimal choice tuples **before** inserting station motions. Include only tuples that admit all connections. Let $Y=\prod_i H_{v_i}$, with one factor per visit. The maps $A,B:C\to Y$ collect all arrivals and departures. Combining the station paths gives one path from $A(x)$ to $B(x)$ in $Y$.

Fix $x_0\in C$. Take the set of endpoint-fixed homotopy classes of paths $\omega:A(x_0)\leadsto B(x_0)$. The components of the full play space above $C$ correspond exactly to the orbits under

$$
[\omega]\longmapsto
[(A\lambda)^{-1}\cdot \omega\cdot B\lambda],
\qquad [\lambda]\in\pi_1(C,x_0).
$$

Here paths concatenate in written order and inverse means reverse traversal. To move the choice along any path in $C$, prepend the reversed arrival track and append the departure track up to the current instant. This brings every component over $x_0$ and realizes each orbit move. Conversely a deformation between two such representatives projects to a loop of choices. The square swept by their station paths has the two endpoint tracks as its other sides. Reading its boundary proves precisely the displayed relation. This argument uses a **single** loop of choices for both images. Permitting independent loops at the two ends of the same road would identify too many components.

### A calculation for circular controls

Write $\mathbb T=\mathbb R/\mathbb Z$. Suppose $C=\mathbb T^d$, $Y=\mathbb T^m$ and $B(x)-A(x)=Mx+b$ with an integer matrix $M$ and fixed offset $b$. The free solution space has one component per element of

$$
\mathbb Z^m/M\mathbb Z^d .
$$

Each has the homotopy type of a torus of dimension $d-\operatorname{rank} M$. Strict matching includes by a homotopy equivalence **exactly when $M$ has full row rank**.

To verify this, subtract the starting value from each connecting path and lift it to $\mathbb R^m$ beginning at zero. Straighten the lift to the segment to its final value $z$. This deformation is continuous by path lifting for the covering $\mathbb R^m\to\mathbb T^m$. The resulting space is

$$
\{(x,z)\in\mathbb T^d\times\mathbb R^m:z\bmod\mathbb Z^m=Mx+b\}.
$$

Using a real representative $u$ for $x$ and one for $b$, write $z=Mu+b+n$. Changing $u$ by an integer vector $a$ changes $n$ by $-Ma$. For one fixed orbit the space is therefore $\mathbb R^d/(\ker M\cap\mathbb Z^d)$, a torus times a Euclidean space since the integral kernel spans the real kernel. Strict choices are the subset $z=0$. With a real right inverse $R$ of $M$ use $(x,z)\mapsto(x-\lambda Rz,(1-\lambda)z)$ to retract onto that subset. Otherwise there is a nonzero integer row annihilating $M$. Its value on $z$ is constant along paths and takes infinitely many values as $n$ varies. Strict choices miss all nonzero values.

**Try a chain with gears.** Use $n\ge2$ internal dials and an independent circle choice on each of $n+1$ roads. The outside stations are points. The first and last road report $k$ times their choice at the internal end, with positive integer $k$. Each interior road copies its choice at both ends. Each proper open subchain matches on a single circle since one may propagate freely from the end of higher gain if present. On the full chain the $n$ difference rows have full row rank, as one sees by solving successively from the first dial. Strict and free matching therefore agree. The exact matches satisfy

$$
kx_0=x_1=\cdots=x_{n-1}=kx_n\pmod 1 .
$$

There are $k$ circles distinguished by $x_n-x_0=j/k$. In contrast, changing the end choices from circles to singleton marks gives the infinite winding example above. [Two geared arms with slack](../travel/rotor_interface.md#the-exact-path-test) illustrate a different experiment in which the entire moving hand trace must remain compatible.

## One dial versus arbitrarily many point docks

Give the machine $N$ entrances and $N$ exits, with a single circle of shared poses between them. Each entrance road has a circle of choices and reports $ix$ mod one for entrance $i=1,\ldots,N$. Each exit road likewise requires $jy$ mod one for exit $j$. Give each road unit cost and use point terminals outside. Additional road traversals cost strictly more. The preceding calculation shows that strict and free matching both give exactly

$$
G_{ij}=\gcd(i,j)
$$

circles on the two-road optimum. Indeed the difference row $(i,-j)$ is onto over the reals and its image on integer pairs is $\gcd(i,j)\mathbb Z$. These covering maps are simplicial on appropriately subdivided circles. Hence the free version has the exact physical realization below.

**Exactly $N$ point docks are needed to reproduce this table** in the [two-stage model](../boards/dock_rank.md#the-factorization-at-a-station), even allowing a common additive shift in costs. Suppose every optimum passes exactly one point dock and all legs splice at their common dock. For each dock $p$ use its least approach prices $a_{ip}$ and departure prices $b_{pj}$. Every finite sum is at least the common table price $C$. If two cells $(i,j),(k,l)$ achieve equality at $p$, the two cross sums total $2C$ and neither can be smaller than $C$. Both therefore equal $C$. Thus the winning cells for this dock form a rectangle.

On this rectangle the component count contributed by $p$ is the product of the two leg component counts. Put the approach counts and departure counts equal to zero off the respective rows and columns. The resulting matrix is one outer product. Different winning docks for the same cell contribute **disjoint** pieces and must all be counted. For instance the sets of paths hitting each of finitely many closed point docks are closed and partition the optimum under the unique-dock assumption. They are then also open. There is no assumption that a cell or an individual leg is connected. Summing these matrices gives $G$, so its rational rank bounds the number of docks from below.

Let $D_{id}=1$ if $d$ divides $i$ and zero otherwise. Then

$$
G=D\,\operatorname{diag}(\varphi(1),\ldots,\varphi(N))\,D^{\mathsf T}.
$$

Here $\varphi(d)$ counts reduced fractions with denominator $d$ in $(0,1]$. Grouping $1/m,\ldots,m/m$ by reduced denominator gives $\sum_{d\mid m}\varphi(d)=m$. This proves the factorization entrywise. The matrix $D$ is triangular with diagonal ones, so the rank is $N$. Conversely give each entrance its own point dock, with a contractible approach and an exit leg of the required union of circles for each exit. The [edge construction](universal_realization.md#real-stations-where-a-player-chooses-the-next-road) supplies those leg types at unit costs. This attains $N$.

The single continuous dial has infinitely many possible poses. This comparison measures the number of distinct point landings in a restricted replacement. It gives no saving in precision or total number of mechanical parts.

## One paid sliding interval realizes every finite table

**Theorem.** Prescribe any rectangular array of nonempty finite simplicial complexes $L_{ij}$. There is a single connected interval separating the entrances from the exits, with every optimum from entrance $i$ to exit $j$ costing five and having motion space of type $|L_{ij}|$. Each individual approach and departure has contractible optimal space when its end on the interval is free. All the displayed coordinates are charged by total variation. No mechanical latch or choice of a preferred optimizer is assumed.

**Make the level sets.** Choose distinct readings $0<\alpha_1<\cdots<\alpha_m<1$. For each exit $j$ begin with a copy of the interval as a spine. End disjoint short segments of the spine at the respective $\alpha_i$, beginning just to their left at $\beta_i$. Glue a cone on each $L_{ij}$ along one radial edge to that segment. The apex lies at $\beta_i$ and one chosen vertex of its base at $\alpha_i$. Map the whole base to $\alpha_i$ and extend linearly on the cone. Together with the identity on the spine this gives a map

$$
f_j:F_j\longrightarrow [0,1],\qquad f_j^{-1}(\alpha_i)=|L_{ij}|.
$$

The space $F_j$ is contractible. Each contractible cone retracts onto its radial edge relative to the edge by the subcomplex deformation-retraction criterion. Realize $F_j$ in a coordinate simplex and extend $f_j$ linearly to weight vectors using its vertex values. Its coefficients lie in $[0,1]$.

**The mechanism.** The common interval has two coordinates $h,k\ge0$ with $h+k=1$. Every other coordinate is zero there. All coordinates take values in $[0,1]$. The operating set is the union of the interval and these chambers, with coordinates of unused chambers zero.

* Entrance $i$ is one track $x_i\in[0,1]$ with $(h,k)=(\alpha_i,1-\alpha_i)$. Start at $x_i=1$. The track joins the interval at zero.
* For exit $j$ take progress $q=q_j$ from zero to one, and private coordinates $z=z_j$. Put $w=2\min(q,1-q)$ and $p=\min(1,2(1-q))$. Impose
  $$
  z\in w F_j,\qquad h+k=p,\qquad wh=p f_j(z).
  $$
  At zero this admits the whole interval. At one it gives a unique terminal pose. For $0<q<1$ write $u=z/w\in F_j$. Then $h=p f_j(u)$.

Thus exiting an approach always requires reaching the common interval. All arms are present on the same mechanism. The rules give a compact finite union of sets defined by polynomial equalities and weak inequalities, splitting at $q=1/2$ and using the simplices of each $F_j$. To encode a finite union by simultaneous polynomial tests, for each inequality $a\ge0$ introduce $v\ge0$ with $v^2=a^2$ and take its violation to be $(v-a)/2$. Sum these violations and squared equation errors within each piece, and set the product of the piece sums to zero. The added variables are unique continuous functions. The same ideal linkage theorem as below applies, with those bookkeeping coordinates uncharged.

**Cost forces matching.** Any trip pays at least one for $x_i$, one for $q_j$, one for lowering $h,k$ to zero, and two for $z_j$ since its sum rises from zero to one at $q=1/2$ and returns to zero. Hold any $u\in f_j^{-1}(\alpha_i)$ constant through the exit to attain five. At equality no unused arm moves. Both progress coordinates are monotone, $h,k$ never increase, and $z$ increases coordinatewise to the midpoint and decreases coordinatewise afterward. Thus $h,k$ stay fixed as long as their sum is one, including through the first half of the exit. In particular $u(1/2)$ lies in the prescribed level set. This realizes strict matching by optimality even though one can slide along the interval for an additional price.

**All minimizing motions.** Paid length is a valid parameter since every independent coordinate of the displayed model is charged. On the approach elapsed length is $1-x_i$. On the departure it is $1+3q$ for $q\le1/2$ and $5q$ for $q\ge1/2$. This follows by summing the changes just described. Use the [fixed-length schedule decomposition](../spaces/face_length.md#splitting-continuously-without-picking-a-pause-endpoint). The midpoint label $u_*=z(1/2)$ can now be read continuously at elapsed length $5/2$.

Every coordinate of $z$ rises to its midpoint value and falls from there. Thus the support of $z(q)$ always lies inside the **same simplex**, the support of $u_*$. At fixed $q$ interpolate the triple $(z,h,k)$ linearly to

$$
\big(wu_*,\ p f_j(u_*),\ p(1-f_j(u_*))\big).
$$

The scaled simplex is convex and the remaining constraints are linear at that $q$. Both paths start at the same reading and keep $h,k$ fixed through the midpoint. They have the same coordinate monotonicities and elapsed length at every $q$. The interpolation therefore stays optimal. It fixes the constant-label plays and retracts to the prescribed $|L_{ij}|$. The paired stroke technique relates to [the matched-dial construction](../boards/interface_prior.md#making-the-matching-set-the-space-of-optimal-motions).

More generally the exit alone at **any** preset reading $\alpha\in[0,1]$ costs four and has optimal space of type $f_j^{-1}(\alpha)$, since the spine covers every reading. With the initial reading free the same deformation retracts to the entire $F_j$. The entrance alone has a single geometric optimum. Thus even the combination of contractible individual optimal spaces, a contractible station and constant table prices places no restriction on the finite motion types in the table **when adjustment is paid**. This does not contradict the free-station criterion.

## Realizing strict matching by positive travel

The midpoint argument works along **any finite graph of simplicial landing maps**. Give every station its own nonnegative weight block $a_v$ and every road a private nonnegative block $z_e$. A station pose has $a_v\in |H_v|$ and all other blocks zero. Along road $e=vw$, with longitudinal progress $r$ from zero to one, impose

$$
\begin{aligned}
w&=2\min(r,1-r),&
p_v&=\min(1,2(1-r)),&
p_w&=\min(1,2r),\\
z_e&=w u,& a_v&=p_v s_e(u),&a_w&=p_w t_e(u),
\qquad u\in |E_e|.
\end{aligned}
$$

Here $|E_e|,|H_v|$ denote the weight realizations of the finite complexes. All other blocks vanish. Include the full stations. The marker is positive in total exactly in the open chamber, and $r=(1+\sum a_w-\sum a_v)/2$ there. Thus these are the intended cylinders. For a polynomial description require $z_e\in w|E_e|$, the station masses $p_v,p_w$, and the equations $w a_v=p_v s_e(z_e)$, $w a_w=p_w t_e(z_e)$ with the maps extended linearly to weights. At a zero marker require the occupied station block to be a legal station pose. The latter condition can be imposed throughout by requiring each block to vanish on nonface products. Split into half-chambers and encode the finite union as above.

Charge all displayed block coordinates by total variation. Every full crossing costs at least four. The two station blocks must each travel at least one and the road block must rise to mass one and return to zero. Equality forces the old station coordinates to decrease and the new ones to increase. Thus $r$ is monotone. The old block stays fixed through the first half, the new one through the second. The road block rises coordinatewise to its midpoint and falls afterward. Its midpoint label therefore has exactly the two end poses as its images. A station adjustment costs extra.

Take prescribed endpoint poses whose station names have finite graph distance $d$ in edges. Price $4d$ is attainable **exactly** when at least one graph-shortest route has a strict compatible tuple. An empty route requires identical poses. When attained, the whole optimal space has type the disjoint union of those strict tuple spaces. At equality the elapsed cost on each road is four times progress in the traversal direction, using $1-r$ in reverse. Thus the cuts at lengths $4,8,\ldots$ and midpoint evaluations are continuous in length parametrization. At a road midpoint its marker has mass one and every other marker is zero, so the route is locally constant. Interpolate all blocks to the displayed formulas with constant midpoint label. The road support stays inside the midpoint simplex. At fixed interior progress the station blocks are linear images of that label, and the endpoint poses stay fixed. This preserves all monotonicities and the length, separately on every road. Conversely constant labels give every strict tuple. If the lower bound fails, optimizing a paid adjustment or an alternative route is a separate problem.

## A finite polynomial realization

Assume finite simplicial station and choice spaces, with simplicial landing maps. Roads are reversible with arbitrary positive fixed prices. All station paths and all interior changes of road choice are free. The following ideal model uses one paid longitudinal indicator per road. No active latch or discrete clock is imposed.

Represent each station by a block of nonnegative coordinates $a_v$ summing to $y_v$, and set $\sum_v y_v=1$. Each road $e=vw$ carries a nonnegative block $m_e$ summing to $M_e$. In every block set the product of the coordinates of each minimal nonface to zero. Thus each nonzero block normalizes to a point of its complex. Include the polynomial conditions

$$
M_e M_f=0\quad(e\ne f),\qquad
\sum_e M_e=\sum_{v<w}y_vy_w,\qquad
M_e(1-y_v-y_w)=0\quad(e=vw).
$$

Write $s_e,t_e$ also for the linear maps of weight vectors induced by the simplicial maps. Impose, for each $e=vw$,

$$
M_e\big(y_w a_v-s_e(m_e)\big)=0,\qquad
M_e\big(y_v a_w-t_e(m_e)\big)=0 .
$$

If every marker is zero, exactly one station has mass one and its entire pose is available. Otherwise there is one positive marker. Put $r=y_w$. Then $0<r<1$, $y_v=1-r$ and for $u=m_e/M_e$ we have

$$
m_e=r(1-r)u,\quad a_v=(1-r)s_e(u),\quad a_w=r\,t_e(u).
$$

These formulas extend continuously to the ends with just the required identifications. They give a continuous bijection from the compact glued space to the polynomial set, hence a homeomorphism. Even noninjective maps and parallel roads are permitted.

Add a visible coordinate $p_e=4M_e$ for every road and charge $c_e\operatorname{Var}(p_e)/2$. A full traverse goes from zero to one and back, costing at least $c_e$. Equality holds exactly for monotone longitudinal motion, because $4r(1-r)$ is strictly increasing up to the midpoint and strictly decreasing thereafter. A failed excursion costs strictly more than a wait. Hence the minimizing paths are exactly those in the unlatched theorem. These pulse costs need not equal linear longitudinal variation on nonoptimal attempts.

This is a compact set given by simultaneous polynomial equations and weak inequalities. [King's cabled-linkage theorem, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3), with zero free Euclidean factors, realizes the whole set as the specified joint coordinates with additional single-valued continuous coordinates. Pair each scalar with a fixed second coordinate if planar joint blocks are needed. Pricing only the indicated coordinates preserves these timed plays. The [priced service handle](universal_realization.md#prescribe-the-whole-space-without-changing-optimal-travel) can make the whole space contractible by relaxing the equations only at full stroke. Give the service round trip a price strictly above a known operating solution. Every cheaper play projects to the old mechanism below full stroke and optimal plays never move the handle. With a further wedge one can instead choose any connected finite global type.

This uses ideal bar lengths and cable upper bounds. Motion of the unpriced coordinates can be arbitrarily complicated. Cable shapes, thickness, collisions other than the modeled constraints, finite access, minimum clearances, speeds and costs of hidden turns are outside this theorem. In a printed mechanism a tight fit or an additional stop can change the station rule. The [planning literature on mode transitions](https://motion.cs.illinois.edu/papers/Hauser-2007-MultiModal.pdf#page=4) supplies the shared-configuration requirement. The pullback construction is standard. The unmarked-motion comparison, the chain test and the pulse realization above are deductions for the stated rules, without a claim of historical priority.
