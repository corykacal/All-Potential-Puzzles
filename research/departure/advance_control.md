# Knowing the whole route

Two answers to the [common controls and advance notice questions](../open_questions.md), with one physical change that reverses the advantage.

* **One drive per pointer plus a shared wheel.** With exact repeatability and one final travel score the worst factor with advance notice is $(\sqrt k+\sqrt l)/\sqrt N$, where $N$ counts wheels and $k,l$ split them as evenly as possible. This settles even numbers of pointers too. A finite tour attains the bound. Adding one hidden slider with hard stops raises the factor to $\sqrt N$.
* **A steerable globe.** One command can track the pointer from every hidden roll angle. Every rectifiable route can reset all rolls on all returns if known in advance. No deterministic causal strategy guarantees those resets, even with unlimited travel. A nested sequence of shrinking triangles forces the failure in finite visible length.

These are ideal motion experiments. A common command is applied to every hidden start compatible with the visible reading. The player observes only the requested route so far, or the whole route for the advance version. On success the visible reading is exactly that request at each time. No other clues are available. Repeatability requires returning all hidden poses exactly whenever the reading revisits any earlier point. All strategies are deterministic unless stated otherwise.

## Sharp factor for every number of pointers

Use the [shared drive experiment](hidden_control.md#an-unbounded-price-for-missing-the-future). There are $d\ge1$ pointers. A turn of drive $i$ adds one turn to pointer $i$. The last wheel adds one turn to all of them. The drives are independent, unbounded and simultaneous. All angles are read modulo one turn. Score the Euclidean length of the unwrapped wheel motion, relative to its minimum without the repeatability requirement. Only the **whole length** is scored. Requests are arbitrary nonconstant rectifiable paths.

Put $N=d+1$, $k=\lfloor N/2\rfloor$, $l=N-k$.

**Theorem 1.** The smallest worst-case factor when the entire request is announced first is
$$
 C_N=\frac{\sqrt k+\sqrt l}{\sqrt N}.
$$
The same value holds in expected cost for a causal player facing a fixed route independent of the player's random choices. In particular two pointers cost $(1+\sqrt2)/\sqrt3$ and four cost $(\sqrt2+\sqrt3)/\sqrt5$. The [deterministic causal factor](hidden_control.md#the-price-of-resetting-at-every-return) is $\sqrt N$.

The strategy with advance notice only needs to choose which one wheel to leave still at the beginning. Its optimality here is a worst-case statement. A particular route might admit much cheaper play.

### The upper bound

For a visible unwrapped increment $x$, append zero to make $z=(x,0)$. A command with shared turn $t$ has squared norm $\sum_i(z_i-t)^2$. The free optimum uses the mean $\bar z$. It works on all increments by linearity. Its total length is minimal since every partition gives a lower bound on any other command.

Leaving wheel $j$ still means choosing $t=z_j$. This is an integer linear rule on the visible increments, so every integral visible increment gives an integral handle increment. For a nonzero increment put $\sigma^2=\sum_i(z_i-\bar z)^2/N$ and $u_i=(z_i-\bar z)/\sigma$. The ratio of command norm to free norm for choice $j$ is then $\sqrt{1+u_j^2}$.

**Moment lemma.** For $N\ge2$ real numbers with mean zero and mean square one,
$$
 \frac1N\sum_i\sqrt{1+u_i^2}\le C_N.
$$
Taking $k$ copies of $\sqrt{l/k}$ and $l$ copies of $-\sqrt{k/l}$ gives equality.

Apply this to each increment and sum on a common partition. Refinement never decreases polygonal length. Thus we may approach all $N$ lengths simultaneously, and their mean is at most $C_N$ times the free length. Choose the cheapest program for the announced route, or choose uniformly for the expected guarantee on a fixed route.

**Proof of the lemma.** For even $N$, Cauchy–Schwarz gives $\sqrt2$ immediately. For any $N$ a list with just two distinct values in multiplicities $a,b$ has mean score $(\sqrt a+\sqrt b)/\sqrt N$, largest at the most even split.

For $N=3$ put $f_i=\sqrt{1+u_i^2}$ and $S=\sum_i f_i$. Then $\sum f_i^2=6$ and $\sum_{i<j} f_i^2 f_j^2=45/4$ since $\sum u_i=0$ and $\sum_{i<j}u_i u_j=-3/2$. Squaring the pair sum of the $f_i$ gives
$$
 f_1f_2f_3=\frac{(S^2-6)^2-45}{8S}.
$$
This is strictly increasing in $S\ge\sqrt6$. Its square is $25/4+(u_1u_2u_3)^2$. The absolute product is maximized with two equal entries, since three distinct real roots of $x^3-3x/2-u_1u_2u_3$ remain distinct and real under small changes of its constant coefficient. This proves the three-entry case.

For odd $N\ge5$ take a maximizer, which exists by compactness. Write $f_i=\sqrt{1+u_i^2}$, use $E$ for the uniform mean and put $D=\sum_i(f_i-\sqrt2)^2$. The two-value example gives
$$
 D\le 2\sqrt2\,N(\sqrt2-C_N)<0.102.
$$
To check the last bound, $4-2(\sqrt{1-t}+\sqrt{1+t})$ is convex and vanishes at zero. Its ratio to $t$ is increasing on $0<t<1$. Set $t=1/N\le1/5$ and evaluate at $1/5$. In particular each $f_i>1.09$.

The two constraint gradients are independent. Lagrange multipliers give
$$
 \frac{u_i}{f_i}=\lambda u_i+\mu,\qquad
 \lambda=E(f_i-1/f_i),\qquad
 \mu=E(u_i/f_i).
$$
We have $0.68<\lambda<0.708$. Indeed $Ef_i=\sqrt2-D/(2\sqrt2 N)$, and
$$
 1/f_i=1/\sqrt2-(f_i-\sqrt2)/2+(f_i-\sqrt2)^2/(2f_i).
$$
Use $f_i\ge1$ and $D/N<0.0204$. Further
$$
 |\mu|=\left|E\frac{u_i(\sqrt2-f_i)}{\sqrt2 f_i}\right|
 \le\sqrt{D/(4N)}<0.072,
$$
since $E(u_i^2/f_i^2)=1-E(1/f_i^2)\le1/2$.

The function $h(x)=x/\sqrt{1+x^2}-\lambda x$ has derivative $(1+x^2)^{-3/2}-\lambda$. If three distinct entries solve $h(x)=\mu$, the middle one lies between the two turning points. There $f_i\le\lambda^{-1/3}<1.14$. This forces
$$
 |\mu|\ge\sqrt{1.09^2-1}\,(1/1.14-0.708)>0.072,
$$
a contradiction. There are at most two values. This finishes the lemma.

### The lower bound from a single finite walk

For even $N$ request one straight loop in which $N/2$ pointers each turn once and the others stay still. The free shared turn is $1/2$ but a reset needs an integer. This gives the matching factor $\sqrt2$.

For odd $N$ a loop that simple is insufficient. The following tour uses the same edges twice in the **proof** and just once in the request. One partition is into long straight loops, the other into short polygons. Trying to save travel on the long loops forces concentrated extra winding on the short polygons.

Set $m=2N$. In $N$ coordinates take the $N$ cyclic shifts $p_i$ of a block of $k$ ones followed by $l$ zeros. Project to $d$ coordinates by subtracting the last entry from each of the others, giving directions $v_i$. Their sum is zero. On the visible grid modulo turns use every directed edge of step $v_i/m$ from every grid point reachable from zero. Request an Euler circuit. This exists since every step has finite order and indegrees equal outdegrees. The circuit is finite even if very large. For two pointers it has 108 edges on a six-by-six grid.

A repeatable program assigns one handle setting modulo turns to each visited vertex. Write $T_e$ for the actual unwrapped shared increment on an edge of type $i$ and define
$$
 s_e=mT_e+p_{i,N},\qquad c(s)=\sqrt{k(1-s)^2+ls^2}.
$$
The edge costs at least $c(s_e)/m$ by displacement. Its free cost is $\sqrt{kl/N}/m$. Only vertex resets are used below. In particular we may assemble edges taken at different times into a closed walk. Their shared increments sum to an integer.

Write $a=\sqrt l-\sqrt k>0$. The tangents of $c$ at zero and one are $\sqrt k(1-s)$ and $\sqrt l\,s$. Define a nonnegative convex reserve
$$
 g(s)=
 \begin{cases}
 c(s)-\sqrt k(1-s)&s<0,\\
 0&s\ge0.
 \end{cases}
$$
Its derivatives match at zero. Subtracting $g$ from $c$ leaves a function above both tangents everywhere.

**Long loops.** Partition the edges of each type into straight loops of $m$ steps. On each, $\bar s=\sum_e s_e/m$ is integral, since the shared turn is integral and $p_{i,N}$ is fixed. At integers the greater of the two tangents dominates the chord $\sqrt k+a\bar s$. Therefore, summing first per loop then over the graph,
$$
 \sum_e c(s_e)\ge\sum_e\bigl(\sqrt k+a s_e+g(s_e)\bigr).
$$

**Short polygons.** Starting once at each vertex follow types $1,\ldots,N$ in that order. The sum of the steps is zero. These polygons partition all edges since translation by a fixed prefix permutes the reachable vertices. Each polygon has
$$
 \sum_e s_e=k+mr,\qquad r\in\mathbb Z .
$$
If $r\ge0$ its total $a s_e+g(s_e)$ is at least $ak$. If $r<0$ put $q=m|r|$. Jensen's inequality gives
$$
 \sum_e g(s_e)\ge N g((k-q)/N)
 =\sqrt{N(kl+q^2)}-\sqrt k(l+q)\ \ge\ a q .
$$
For the last inequality square the equivalent positive-sided comparison against $\sqrt k\,l+\sqrt l\,q$. It suffices that $q\ge\sqrt{l/k}(l+\sqrt N)$, since $l^2-k^2=N$. This holds for $q\ge2N$ by $l/k\le2$, $l/N\le2/3$ and $1/\sqrt N\le1/\sqrt3$. The same lower bound $ak$ follows.

Thus the mean scaled edge cost is at least $\sqrt k+ak/N=(l\sqrt k+k\sqrt l)/N$. Dividing by $\sqrt{kl/N}$ gives exactly $C_N$. The tour is fixed and defeats every cheaper program, proving the expected-cost lower bound too.

## A single hard stop assembly erases the advantage

Connect only the shared wheel to a hidden slider with end stops at 0 and 1 through an ideal slipping drive. The slider follows the signed unwrapped wheel motion one unit per turn until blocked at either stop. Outward motion there is lost, and any reversal pulls it back immediately. On monotone strokes this means add the stroke and clamp to $[0,1]$. For continuous inputs use the scalar [stop operator](https://dml.cz/bitstream/handle/10338.dmlcz/134031/MathBohem_126-2001-2_10.pdf#page=4), equivalently the limit under uniform polygonal approximation. The wheel still drives the pointers normally. Its torque gives the player no information. All initial slider positions are possible and a keeper checks the slider alongside the wheels. Score only wheel travel, as before.

**Theorem 2.** The worst total factor is now exactly $\sqrt N$ even with full advance knowledge.

Any nonconstant shared turn on a closed request loses information irreversibly. To see this, stop at the first time the shared displacement $T$ has absolute value $\delta$, with $0<\delta<1/4$. If $T=\delta$ then all initial positions $b\in[1-\delta,1]$ now coincide at 1. Before that time their trajectory is
$$
 b+T(t)-\max(0,b-1+\max_{s\le t}T(s)).
$$
It stays strictly above 0. The formula follows by successive clamping and persists under uniform limits. A negative first exit has the reflected effect. With identical later inputs and no other state keeping track of lost motion those starts cannot all be restored. Thus any successful closed request leaves the shared drive still throughout.

Forcing all pointers to turn once together then costs at least $\sqrt d$ versus free length $\sqrt{d/N}$. Conversely leaving the shared wheel still works on every request. Its factor is at most $\sqrt N$ by Cauchy–Schwarz applied to the mean subtraction formula. This proves the claim. Without resets the stop has no effect on visible reachability or optimal visible tracking. It is the universal hidden reset that makes even a short slip fatal.

## Common controls under rotations

Take a compact Lie group $G$ acting continuously on a compact metric pose space. Let $X$ be a locally closed set of legal poses and $r:X\to K$ a continuous surjection onto a connected finite polyhedron. A command is a continuous group path $g(t)$ starting at the identity, sending every possible initial pose $p$ to $g(t)p$. A request is any continuous path $\gamma$ in $K$. Require $g(t)p$ legal and reading $\gamma(t)$ at all times for all $p$ over $\gamma(0)$. This model excludes differential blocking by stops.

Fix one fiber $F$ and put $H=\{g:gF=F\}$. No normality of $H$ is assumed.

**Theorem 3.** Tracking every request with a common command, even one chosen separately with advance knowledge, is equivalent to all fibers being translates $F_y=a_y F$ with a continuous map $b:y\mapsto a_y H\in G/H$. If these conditions hold, a single causal rule tracks every request.

**Proof.** Fibers are locally closed, so their closures and missing boundaries are compact. The stabilizer $H$ is closed by stabilizing both compact sets. If $hF\subseteq F$, then $h\overline F\subseteq\overline F$ is equality since positive powers in a compact group approach or reach the inverse. Apply the same argument with $h^{-1}$ on the missing boundary to conclude $hF=F$. This applies equally to every fiber. Forward and reverse requests between two readings supply two inclusions whose composite is such a self-inclusion. Both are therefore equalities. The same reasoning works at each intermediate time. This gives all translates and
$$
 b(\gamma(t))=g(t)b(\gamma(0)).
$$
Continuity along all paths implies continuity on the finite polyhedron. Indeed any contradicting sequence has a subsequence in one simplex and can be visited along a path converging to its limit.

Conversely the projection $\pi:G\to G/H$ has local sections by the closed subgroup theorem and local product coordinates, obtained by exponentiating a complement of the Lie algebra of $H$. Lift $b\gamma$ to a path $a(t)$ from a fixed representative of its initial coset. This can be done causally. Choose a finite ordered chart cover and a common small radius such that every point has a closed ball of that radius in one chart. At a restart choose the first such chart. Follow its section, multiplied on the **right** by a constant in $H$ for continuity. Restart at radius exit. Uniform continuity gives only finitely many restarts per request. Now $g(t)=a(t)a(0)^{-1}$ has the required effect. This proves the equivalence and answers the compact rotation case of the [common instructions question](../open_questions.md).

## Repeated readings in two dimensions

For this part require the command itself to return to the same group element on every revisit. This is equivalent to resetting the actual hidden pose when the action is free. Continue to assume Theorem 3's translate condition.

**Theorem 4.** If $\dim K\le2$, there is a deterministic causal repeatable rule on every rectifiable request exactly when $b$ has a continuous lift $s:K\to G$ through $\pi$. The metric on $K$ is piecewise Euclidean. No continuity of a strategy across different requests is assumed.

A lift gives the rule $g(t)=s(\gamma(t))s(\gamma(0))^{-1}$. Conversely suppose there is no lift. Begin with a walk along the entire one-skeleton. Choose $a_0$ over the starting coset. The recorded values $g(t)a_0$ assign a continuous lift on the graph by repeatability and finite gluing. If this already fails we have our obstruction.

At least one closed triangle has boundary data that do not extend to a lift over its interior. Otherwise fill each triangle independently and glue to get a global lift. Move to this triangle on visited edges and trace its midpoint subdivision, covering every new edge. Again at least one of its four children has nonextendible boundary data. Choose that child and repeat. All choices so far are compatible with any continuation by causality.

Each stage takes only boundedly many edge traversals inside the current triangle, of total length bounded by a constant times its diameter. Diameters halve, so the accumulating route is rectifiable and converges to a point. Assign the stages successive time intervals tending to a finite endpoint. If the resulting command were continuous and repeatable, its lifts on the shrinking boundaries would converge uniformly to a single value since each full child boundary is traversed during that stage.

This is impossible. Near the limit use bundle coordinates with a local section over $b(y)$, writing each lift as that section times an element of $H$. The $H$-values on a sufficiently late boundary lie in one contractible coordinate ball. Extend them by contracting radially toward the center of the triangle and multiply back by the local section. This contradicts nonextendibility. The argument also gives necessity on the two-skeleton of any higher-dimensional finite complex.

### The globe experiment

Put a marked frame in a spherical rotor. The player sees only the direction of its north pole. A keeper sees the concealed equatorial mark and checks it on every return. Apply arbitrary simultaneous rotations in **world** coordinates, with no preferred roll, joint limits, slip or conditional dynamics. The pose group is $SO(3)$, acting on itself on the left, and $r(R)=R e_3$. The fiber over north consists of axial rotations. All fibers are translates and $G/H$ identifies with the unit sphere. Ordinary common tracking therefore works causally.

**With advance notice** every rectifiable request admits repeatable common tracking. The trace has zero area, so omit a point it misses. A continuous choice of frames on the punctured sphere is given by normalizing the first coordinate tangent in a stereographic chart and completing the frame with the cross product. For a requested direction $y(t)$ use the chosen frame at $y(t)$ times the inverse frame at $y(0)$. The frame field is smooth on a neighborhood of the compact trace, so this rule also has finite travel.

**With only the prefix** no deterministic rule succeeds on every rectifiable request. A continuous global frame would give a nowhere-zero tangent vector, violating the hairy ball theorem. Apply Theorem 4 to the boundary of an octahedron projected radially to the sphere. Projection and its inverse are Lipschitz there. A keeper may force failure with a finite-length route even if roll travel has no price.

The shrinking stages can even be revealed as a smooth request. Give stage $j$ a time proportional to $(j+1)^{-2}$ and use a fixed smooth easing flat at both ends for each of the boundedly many segments. Before radial projection every positive-order derivative of order $p$ is bounded on the tail by a constant times $2^{-j}(j+1)^{2p}$. The projected path thus extends smoothly with all derivatives zero at the accumulation point. This construction allows infinite subdivision. A finite polygonal trace known beforehand always has a repeatable solution.

### A finite comparison for the globe

Score travel by integrated angular speed in radians, so the distance of two rotations is the smaller rotation angle between them. The free minimum is the spherical route length $L$. A frame's angular velocity perpendicular to the pointer has magnitude equal to pointer speed. Rotation about the pointer adds a perpendicular cost component. Zero spin along a given arc-length parameterized route is attainable by integrating angular velocity $y\times y'$.

**Theorem 5.** Advance knowledge guarantees total travel at most $(\pi\sqrt3/4)L$. No finite factor works causally, even when every challenge is made of finitely many great-circle segments.

For the upper bound choose an axis uniformly on the sphere. Almost surely both poles miss the trace. Use the polar coordinate frame $(e_\theta,e_\phi,y)$ for this axis. Differentiating the frame along the route shows its spin about the pointer is $\cos\theta\,\phi'$, since $\partial_\phi e_\theta=\cos\theta\,e_\phi$. At unit visible speed the full speed is therefore
$$
 \sqrt{1+\cot^2\theta\, (y'\cdot e_\phi)^2}.
$$
At fixed position and unit tangent the random angle $\theta$ has density $\sin\theta/2$. Conditional on it, $e_\phi$ is uniform on the tangent circle. Thus the conditional mean square of the dot product is $1/2$. By concavity of the square root the expected speed is at most
$$
 \frac12\int_0^\pi\sqrt{\sin^2\theta+\tfrac12\cos^2\theta}\,d\theta
 \ \le\ \frac{\pi\sqrt3}{4}.
$$
Integrate the nonnegative speed over arc length. At least one axis gives the claimed bound. Each chosen frame field supplies a repeatable program. This also bounds expected travel if a causal player selects the axis randomly against a route fixed independently, with success almost surely for each such route.

For comparison, a latitude circle at $\theta=\pi/3$ costs exactly $2\pi$ for a reset versus free length $\pi\sqrt3$. Every returning frame differs from the polar frame by a roll whose net change is an integer multiple of $2\pi$. Hence the absolute integrated signed spin is at least $\pi$. The triangle inequality on the vector of pointer speed and signed spin gives length at least $\sqrt{L^2+\pi^2}$. The polar frame attains it.

For the causal lower bound use the shrinking octahedral triangles. After a fixed number of subdivisions every projected triangle has diameter below $\pi/2$. On a child with nonextendible boundary values choose the frame at one vertex as reference. At any other point of the child rotate that reference by the shortest rotation carrying the vertex direction there. This gives a continuous local section at distance below $\pi/2$ from the starting frame. The actual boundary frames differ from it by a circle of roll choices. These must attain the opposite roll somewhere, since missing that value would allow contraction and extension over the child. Thus some boundary frame is at distance at least $\pi/2$ from the starting frame. The complete boundary has length at least $\pi$. Traversing all its edges during that stage costs at least this much, even if interspersed with other edges.

For any prescribed finite factor choose enough stages in advance. Visible length stays bounded by the geometric sum while the required frame travel grows at least linearly with the number of late stages. Stop after that finite number. The precise route depends on the proposed causal rule. Every resulting challenge admits the uniform advance guarantee just proved. This is a finite experimental distinction independent of the accumulating path in Theorem 4.

## What the evidence covers

[Hubig, Suchandt and Adam](https://opg.optica.org/josaa/abstract.cfm?uri=josaa-19-1-64) discuss cost functions in phase unwrapping by network flows. The grid argument here uses integer circulation constraints too. Here the player chooses the hidden phases, and the two overlapping edge partitions certify a worst request against **all** such choices. The [earlier gear note](hidden_control.md#scope-and-prior-work) compares repeatable robot inverses and Lipschitz optimization on tori.

[Elias and Wen](https://arxiv.org/abs/2307.13122) study singularities in a redundant arm parameterization and locate one on a selectable half-line using stereographic coordinates. [Goldberg and Hollender](https://arxiv.org/abs/1902.07657) study the computational task of finding a zero of a tangent field on a sphere. The globe experiment instead asks whether a player with arbitrary memory can escape a global section obstruction by selecting frames only on the visited trace. The smooth adaptive route rules this out. These comparisons establish relevant precedents. Priority has not been established.

[Borrelli and Gil-Medrano](https://math.univ-lyon1.fr/~borrelli/Articles/Reine_Angew2009.pdf#page=1) optimize the surface area of unit fields under hypotheses on their closure. Our score is the length of a moving frame along a specified curve. Theorem 5 only bounds the optimal worst-case advance factor between $2/\sqrt3$ and $\pi\sqrt3/4$. Determining the exact value is open here.

Run **python -B -m unittest lab.test_advance_control**. The checks cover finite grid partitions and travel, scalar estimates, slider coalescence, finite subdivision geometry and numerical quadrature for the polar frame. To reproduce the two-pointer challenge call **challenge(3)** in the test module. Each returned pair records a grid vertex and the zero-based direction index in **blocks(3)**. The general arguments are mathematical proofs without Lean verification here. No physical trial or player test has been made. The offline total factor for arbitrary integer mixing matrices, the reset criterion above dimension two and a general theory for pose-dependent blocking remain open here.
