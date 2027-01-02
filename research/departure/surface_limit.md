# The last mover at a boundary

**Theorem.** Let $S$ be a compact connected PL surface with nonempty boundary, orientable or not. Require simultaneous exact-time lifts for compact metric parameter spaces of covering dimension at most $q$, a nonnegative integer. The minimum number of loose polyhedral movers in one connected enclosure is
$$
\boxed{\left\lceil\frac{q+3}{6}\right\rceil}.
$$
For $q=3$ one mover suffices. For $q=9$ two suffice. These were the first two [exceptional cases](surface_twist.md#the-extra-dimension-for-a-contraction). Requiring a contraction to the section through maps preserving every reading changes the answer to $\lceil(q+4)/6\rceil$. Exactly when $q\equiv3\pmod6$, that change costs one mover.

Take the entire contact-free component of an assembled start, with free simultaneous translations and rotations. The observation is a continuous semialgebraic decoder $D$ onto the target, with a continuous semialgebraic section. For a continuous family of visible paths $\gamma:A\times[0,1]\to S$, prescribe both hidden endpoint maps and any lifts already chosen on $A_0\times[0,1]$ for closed $A_0\subset A$. Require a continuous lift on the whole product, agreeing on those data, with the same visible clock. The data need only be continuous and mutually compatible. This is the [relative family problem](section_extension.md#scope). Goals and costs on the timed reading transfer. Reversing the motion resets a play. Hidden motion has no speed, cost or precision bound.

Two facts explain the difference in counts. Near a boundary we can keep a whole sphere of hidden directions, then discard most of it farther in. When $q\ge d$ and the source meets the dimension lower bound for a $d$-dimensional target, a [sphere up to homotopy](#what-equality-forces) is compulsory just inside the boundary, even over singular interior readings.

## A sphere near the rim, one open face elsewhere

The construction also works for a compact connected PL $d$-manifold $M$ with boundary. Start with a pose space of the following form over the **interior** of $M$. Over each point take an open $k$-cube $(-1,1)^k$ of hidden coordinates, with $k\ge q+1$. The cube charts may change signs on overlaps. Use a bundle defined over the whole of $M$, restricted to its interior. Work with a finite semialgebraic bundle description. In a collar use charts constant along the collar coordinate, so vectors can be moved along it without any ambiguity.

Take an inward collar $\partial M\times[0,1]$, coordinate $t$, boundary at zero. Put $h=t$ on the collar and $h=1$ elsewhere. To describe the new observation first form an auxiliary space. Add one trivial coordinate to the closed cube bundle and take its cubical sphere of directions
$$
\xi=(\xi_0,\xi'),\qquad \max(|\xi_0|,\|\xi'\|_\infty)=1 .
$$
Represent a pose above $p$ by $z=h(p)\xi$. At the boundary all directions coalesce into the single vector zero. Fix $0<a<1$. Keep every direction when $0<h(p)<a$. For $h(p)\ge a$ keep **only** the open face
$$
\xi_0=1,\qquad \|\xi'\|_\infty<1 .
$$
Read $p$ and take the section with direction $(1,0)$. This is an open subset of the [sphere construction](section_extension.md#sphere-directions-give-the-matching-extension). The restriction to one open face includes the equality $h=a$.

**This is exactly the original open pose space up to semialgebraic homeomorphism.** On the collar retain the boundary label. The vector $z=(s,y)$ determines the reading $t=\max(|s|,\|y\|_\infty)$. Its allowed range is precisely
$$
-a<s\le1,\qquad \|y\|_\infty<\max(a,s).
$$
Indeed below level $a$ we have the open cube of radius $a$. From level $a$ on we have $s=t$, $\|y\|_\infty<t$. Convert this union to the original interior collar with open cube fibers by
$$
\tau=\frac{s+a}{1+a},\qquad v=\frac{y}{\max(a,s)} .
$$
Here $0<\tau\le1$, $\|v\|_\infty<1$. The inverse uses $s=(1+a)\tau-a$ and $y=\max(a,s)v$. At $\tau=1$ the formulas agree with the open-face coordinates $v=\xi'$ off the collar. They commute with every sign change. In particular the apparent jump from sphere fibers to open cubes in the **reading** introduces no tear in the physical pose space.

## Extending a prescribed lift

Let $U$ be the open part of $A\times[0,1]$ where $h(\gamma)>0$. On the relatively closed prescribed data in $U$, divide the lifted vector by $h(\gamma)$ to get the directions. There are two extensions, in a necessary order.

1. On $C=\{h(\gamma)\ge a\}$ extend the prescribed directions in the open face. In those coordinates the fiber is $(-1,1)^k$. Apply $v_i\mapsto v_i/(1-|v_i|)$ and use Tietze extension in real coordinates on trivializing compact pieces, retaining previous values on overlaps.
2. In $U$ prescribe the directions now given on $C$ together with the original closed data there and elsewhere in $U$. Extend to all of $U$ in the full sphere. Its dimension is $k\ge q+1$, while $A\times[0,1]$ has covering dimension at most $q+1$. Use the [sphere characterization of covering dimension and the interval product bound](section_extension.md#sphere-directions-give-the-matching-extension).

For either extension, cover the domain by countably many compact pieces with interiors relative to the domain covering it, each within a trivializing chart of the pulled-back bundle. Such pieces exist by local compactness and second countability. Extend on them successively. The original prescribed subset and finitely many earlier pieces meet the current compact piece in closed subsets. Preserving those values makes the result consistent. The interior cover gives continuity even after infinitely many steps. In the second step the new prescribed union is relatively closed in $U$.

Multiply by $h(\gamma)$ and use zero off $U$. Bounded directions guarantee continuity there without any limit condition on their oscillations. This proves the relative family requirement, including paths visiting the boundary infinitely often.

## Exact physical counts

Use [one loose body over the interior of a bordered surface](surface_min.md#one-mover-for-every-surface-with-boundary). Its pose component is the product of three open intervals with the open interval bundle of the surface's orientation line over its interior. Include $N-1$ [independent loose cubes](collar_lift.md#six-real-controls-from-a-loose-cube), each giving six more open intervals, joining the fixed walls as in that construction. Thus $k=6N-2$. The line has transition signs and is trivial over each annular boundary collar. The new observation works whenever $6N-2\ge q+1$.

Conversely the [shrinking-sphere lower bound](section_extension.md#the-obstruction-at-a-boundary-ridge) requires pose dimension at least $d+q+1$. Each rigid mover supplies at most six. This proves the stated minimum and requires no lower bound on feature count. At a surface reading with $0<h<a$ a hidden fiber in the construction is a whole $S^{6N-2}$. No contraction to the section can preserve that reading. For a larger pose dimension one can change the observation to the [contracting collar](surface_twist.md#the-extra-dimension-for-a-contraction).

**Higher-dimensional consequence.** For a target $S\times[-1,1]^{d-2}$, $d\ge2$, the corresponding minimum is $\lceil(d+q+1)/6\rceil$. Allocate $d-2$ of the trivial coordinates to the interiors of the extra target intervals. This leaves $k=6N-d\ge q+1$ coordinates including the orientation line. The product with corners is a compact PL manifold with boundary. Use a PL collar of its whole boundary. The orientation line may twist around that boundary, but the signs can be transported along the interval of the collar. For instance orient locally in boundary charts and append the inward direction. The orientation line of the product agrees with the line pulled back from $S$ because the cube directions have a fixed orientation. Thus the construction applies without choosing one orientation on the entire boundary. For an interval target itself take $N$ independent cubes, using one real coordinate for the base interior. This includes closed balls of every positive dimension as targets by taking $S$ to be a disk for $d\ge2$.

## Products of surface readings

There is a second count where topology adds a genuine cost. For this result use ordered movers with poses in fixed rigid frames. Take $m\ge1$ compact connected surfaces with nonempty boundary, **$h$ of them nonorientable**, and let
$$
M=S_1\times\cdots\times S_m\times[-1,1]^b,\qquad d=2m+b .
$$
Retain the section and the full relative family condition. The minimum number of movers is
$$
\boxed{\left\lceil\frac{d+\max(h,q+1)}6\right\rceil}.
$$
Requiring a decoder-preserving deformation to the section replaces $q+1$ by $q+2$. For example two Möbius bands together need only one mover for $q=0$ or $1$ without that deformation. **Five Möbius bands need three movers even for one path**, while the dimension bound alone would allow two.

### Three planar graph tests on a single part

Write each surface as one disk with bands, absorbing a spanning tree in the [disk and strip presentation](collar_lift.md#two-colors-for-a-surface-with-boundary). It collapses onto a bouquet of circles in its interior. Use a center in the disk, spokes to the attachment centers and the band cores. The abstract graph is planar regardless of the attachment order in the surface. Draw it with rational polygonal loops in disjoint sectors meeting at the center. A disk uses just a point.

In the [finite-lever construction](surface_body.md#why-a-large-finite-lever-works) the translation and scaled rotation are $(x,y,z)$ and $\omega$. Use these three pairs of station coordinates:
$$
\begin{array}{c|c}
0 & (x,y)\\
e_x & (y+\omega_z,z-\omega_y)\\
e_z & (x+\omega_y,y-\omega_x)
\end{array}
$$
Together they give a linear isomorphism. The first and last recover $x,y,\omega_x,\omega_y$, then the second recovers $z,\omega_z$. Require each pair to lie on its assigned planar graph. In a station working box express each closed segment by plane inequalities in those two coordinates. For each choice of one strictly violated inequality per segment take the closure of their simultaneous strict solution set in a larger open box, omitting empty choices. These convex patches cover the forbidden displacements by their interiors. Sweep each patch along the unused third station direction. All strict violations still hold in the swept interior, so the opposed rod fields realize the graph test. Choose physical vertical generically and use the [separated local backings](surface_body.md#a-projective-plane-by-matching-two-polygons).

The exact limiting core is the graph product. The finite-lever proof supplies the interior of a regular neighborhood of this product in six-space. In the displayed coordinates another regular neighborhood is the product of small compact planar regular neighborhoods $P_i$ of the graphs. Indeed a free-face collapse times a finite complex is realized by removing the product pairs in descending order of the cells of the other factor. Regular neighborhood uniqueness gives the desired product of planar interiors. An unused graph slot takes a point, giving two free interval coordinates.

### Reusing one interval

For each surface $S_i$, the product $P_i\times[-1,1]$ is semialgebraically homeomorphic to the [orientation interval thickening](surface_min.md#one-mover-for-every-surface-with-boundary) of $S_i$. Both are orientable three-balls with the same number of solid one-handles attached. Here is a direct comparison. Present both base surfaces by disks with that many bands, taking the planar one with adjacent pairs of attachments. Use the [box permutation argument](surface_body.md#why-the-family-result-extends-beyond-planar-regions) in one dimension lower. Attachment rectangles in the boundary of the thickened disk lie in a plane chart after a cut along an unused gap. Give them equal sizes and move them into matching positions by shrinking, translating separately along disjoint-in-time paths, and expanding. Orientability of the thickenings means that any required sign reversal on an attaching arc is accompanied by a reversal on its interval. Such a half turn extends over a small surrounding annulus, fixed on its outer boundary. For example use concentric squares in scaled coordinates and interpolate the shift in the piecewise linear perimeter parameter from half a turn to zero. Cone the resulting boundary homeomorphism over the ball and match the handles by their product parametrizations.

Use $N$ independent three-graph modules, joining fixed outer walls and keeping disjoint closed boxes around the assemblies. Since $6N\ge d+\max(h,q+1)$, there are at least $m$ graph slots. After assigning $b$ ordinary coordinates to the extra target intervals, $k=6N-d\ge\max(h,1)$ open intervals remain. For each orientable factor the thickening is a product. Use the comparison to replace its planar interior by the desired surface interior, **returning the interval for the next factor**. Then use one interval permanently for each nonorientable factor. This produces the rank-$k$ sign bundle required above. Each sign comes from a double cover that transports along the collar interval. Equivalently pull the finite PL covers back along a PL collar and use their product descriptions over each contractible boundary chart times the interval. The open-face proof works for $k\ge q+1$. For the deformation variant use the [multi-coordinate contracting collar](surface_twist.md#the-extra-dimension-for-a-contraction) at $k\ge q+2$. Its norm and scaling commute with the signs, and the direction extension there is already chartwise.

### Why the orientation lines cannot all be saved

We prove the extra inequality $6N\ge d+h$ using only the continuous section. Assume $h>0$, since for $h=0$ the family bound suffices. In particular the proof never differentiates the decoder or its section.

Take one interior one-sided circle in each nonorientable surface, with a Möbius band neighborhood. Their product, fixing interior points in every other factor, is a torus $T$. The bundle $E$ of small displacements along $M$ at $T$ splits into $d-h$ trivial lines and $h$ real lines reversing once around their respective circles. This follows directly from the rectangle model of each Möbius band, with the longitudinal coordinate unchanged and the transverse one reversed at the seam.

For a unit vector of $E$ take the two nearby target points displaced by $\pm\epsilon$ times that vector. The rectangle charts make these points well defined, distinct and exchanged under negation for small fixed $\epsilon$. Map them by the section to poses $g_+,g_-$ in $SE(3)^N$. Their relative pose $g_-^{-1}g_+$ is nonidentity by injectivity. Uniformly on the compact sphere bundle it lies in a logarithm chart about the identity for small $\epsilon$. Negation exchanges the poses and inverts their difference. Normalizing the group logarithm therefore gives a continuous odd map
$$S(E)\longrightarrow S^{6N-1}.$$

Use cohomology over $\mathbb F_2$. On the projectivization $P(E)$ let $u$ be the first Stiefel–Whitney class of the tautological line. The odd map pulls back the standard double cover on $\mathbb{RP}^{6N-1}$ to the cover $S(E)\to P(E)$, so $u^{6N}=0$. On the other hand the [real projective bundle formula, Hatcher, proof of Theorem 3.1](https://pi.math.cornell.edu/~Hatcher/VBKT/VB.pdf#page=83) gives the free basis $1,u,\ldots,u^{d-1}$ over the cohomology of $T$ and the relation
$$
u^d+w_1(E)u^{d-1}+\cdots+w_d(E)=0.
$$
Writing $x_i$ for the class of circle $i$, we have $w(E)=\prod_i(1+x_i)$. In the basis expansion of $u^{d-1+j}$ the coefficients of $u^{d-1}$ start at one for $j=0$ and satisfy the recurrence from that relation. They are exactly the degree-$j$ terms of $1/w(E)$. Since $x_i^2=0$, this inverse equals $\prod_i(1+x_i)$ again. At $j=h$ its coefficient is $x_1\cdots x_h\ne0$. Thus $u^{d-1+h}\ne0$, proving $6N\ge d+h$. Combining with the respective family bounds proves the two minima.

## What equality forces

Here is a converse about the hidden motions in any decoder at the dimension limit. Use the semialgebraic charts and second-countable open pose manifold of the [family problem](section_extension.md#scope). Let the target be a compact PL $d$-manifold with nonempty boundary, $n=d+q+1$ the pose dimension, and write $F_p=D^{-1}(p)$. The following assertions need the endpoint family condition. Neither a section nor the relative condition has to be assumed.

1. Every boundary fiber is a single point. The decoder is proper over a neighborhood of the boundary.
2. If $q\ge d$, then **every** interior fiber sufficiently near the boundary is homotopy equivalent to $S^{q+1}$. This includes the physical surface cases $q=3,9,15,\ldots$.
3. If the source is noncompact, some interior fiber must be noncompact. This applies to components of loose rigid poses in ordinary space.

**Openness and the boundary.** Each fiber is path connected by lifting a constant visible path. Also $D$ is open. Otherwise some open pose neighborhood $B$ of $z$ would miss readings arbitrarily close to $D(z)$. Take such a sequence outside $D(B)$ converging to $D(z)$. Join its terms to $D(z)$ and back in successively smaller target charts, at times accumulating at zero. The resulting path cannot lift continuously from $z$. The same pose can serve as the prescribed final pose.

In boundary charts let $Z$ be the preimage of the flat side. In every source ball over that chart $\dim Z\le d-1$. Otherwise at a top-dimensional regular point the normal dimension $c$ satisfies $c-1\le q$, contradicting the [shrinking-sphere argument](section_extension.md#the-obstruction-at-a-boundary-ridge). If two poses lay over one boundary point, disjoint small coordinate balls about them would have images containing a common relative boundary neighborhood by openness. Every fiber over that neighborhood would have a nonisolated point in the first ball, by connectedness. These semialgebraic pieces would have dimension at least one, so [semialgebraic dimension](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=57) gives $\dim Z\ge(d-1)+1$ there. This proves uniqueness, using PL boundary charts also at corners.

At such a singleton take a small closed coordinate ball $B$ about the unique pose. Nearby fibers meet its interior by openness and miss $\partial B$ by compactness, so they lie entirely inside $B$ by connectedness. This gives properness on an open target neighborhood, and these neighborhoods cover the boundary. More generally any compact fiber has a relatively compact open neighborhood of the fiber with frontier disjoint from it. The same argument contains all nearby fibers in that neighborhood. If every fiber were compact, a finite cover of the compact target by such neighborhoods of readings would force the whole source compact. A nonempty open component of ordered rigid poses cannot be compact since it is open in the connected noncompact ambient product of rigid motion groups.

**Homology over a small interior ball.** Choose any interior $p$ near enough to the boundary that over a small closed target ball around $p$ all poses lie in the preceding coordinate ball. Write $V$ for the interior of this target ball and $W=D^{-1}(V)$. Suppose $q\ge d$. A section over $V$ follows already from the family condition. Use the closed target ball as parameter, travel in straight chart segments from its center to each parameter and back, and prescribe a single center pose at both ends. Evaluation at the turnaround gives the section $j$.

For $V'=V$ or $V'=V\setminus\{p\}$ put $W'=D^{-1}(V')$. The map $W'\to V'$ induces integral homology isomorphisms through degree $q$. It is split surjective by $j$. To see injectivity represent a class of degree $i\le q$ on a finite polyhedron of dimension at most $i$ mapping into $W'$. Indeed a singular cycle has compact support inside this open coordinate set. Cover the support by finitely many closed cubes lying inside it, triangulate their union and use simplicial homology on the $i$-skeleton. For the resulting map $f$ from that skeleton take the constant-in-time visible family $Df$ with endpoint maps $f$ and $jDf$. Its lift supplies a homotopy in $W'$ from $f$ to $jDf$. Thus $j_*D_*$ fixes the class.

The exact sequences of the pairs now give
$$
H_i(W,W\setminus F_p;\mathbb Z)
\ \cong\ H_i(V,V\setminus\{p\};\mathbb Z)
\quad (0\le i\le q).
$$
The right side is $\mathbb Z$ for $i=d$ and zero otherwise. The fiber is compact and semialgebraic in the pose chart, hence triangulable and locally contractible. View the chart inside $S^n$ and excise the complement of $W$. By [Alexander duality in relative form, Hatcher Theorem 3.44](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=70) the left side is $H^{n-i}(F_p;\mathbb Z)$. In particular $H^{q+1}(F_p)=\mathbb Z$ and every higher cohomology group vanishes.

Every sphere of dimension at most $q$ in $F_p$ contracts in $F_p$ by taking it as the initial endpoint map and a fixed point as final endpoint map of a constant visible family. Thus the fiber is $q$-connected. For $q\ge d\ge1$ it is simply connected. Hurewicz and the universal coefficient theorem for its finite complex give the integral homology of $S^{q+1}$. A representative of a generator in $\pi_{q+1}$ therefore gives a homology equivalence from the sphere and hence a [homotopy equivalence by Whitehead's theorem](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=188).

Thus for a constant reading in this collar and the same hidden start and finish, the solution space has homotopy type $\Omega S^{q+1}$. In particular its degree-$q$ homotopy group is $\mathbb Z$. The obstruction is visible in whole families of solutions even though any one loop in the hidden fiber contracts when $q\ge1$.

## The sphere survives small changes of reading

There is a stronger local conclusion when $q\ge d$. In the preceding interior ball $V$, **each inclusion $F_p\hookrightarrow D^{-1}(V)$ is a homotopy equivalence** for $p\in V$. Thus allowing all readings in a sufficiently small ball in that collar preserves the homotopy type detected at its center. Over a small relative half-ball centered on the boundary, the full preimage is contractible. We do not infer a bundle homeomorphism or a continuous path selection from this conclusion.

Take either such open set $V$, with $W=D^{-1}(V)$ contained in one coordinate ball as before. Use straight chart segments in the closed ball or half-ball to get the section. The skeleton argument actually gives the homology isomorphisms through $q$ over **every** open subset of $V$. It uses only openness of the preimage in the source chart. Therefore for every compact $K\subset V$ the map of pairs induces isomorphisms through degree $q$ between the relative homologies of $(W,W\setminus D^{-1}K)$ and $(V,V\setminus K)$. By the universal coefficient theorem this holds for cohomology as well. Properness makes the sets $D^{-1}K$ compact, and they are cofinal among compact subsets of $W$, by taking images of such subsets. Passing to direct limits gives
$$
D^*:H_c^i(V;\mathbb Z)\ \xrightarrow{\ \cong\ }\ H_c^i(W;\mathbb Z),\qquad i\le q .
$$
The source $W$ is open in Euclidean coordinates and orientable. By [Poincaré duality for open manifolds, Hatcher Theorem 3.35](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=61), this computes $H_{n-i}(W;\mathbb Z)$. Degrees $j>q$ correspond to $i=n-j\le d\le q$, and $j\le q$ was settled by ordinary homology. An interior ball has compactly supported cohomology $\mathbb Z$ in degree $d$ only. An open relative half-ball has zero compactly supported cohomology, as its one-point compactification is a closed ball. Thus $W$ has the homology of the indicated sphere or point. It is simply connected, since each loop deforms by a constant visible family to the section applied to its image, and $V$ is contractible.

For nested open interior balls $V'\subset V$, the extension map on compactly supported degree-$d$ cohomology is an isomorphism. It commutes with the proper pullbacks here, by excision on each compact support. Naturality of duality for open inclusions gives a homology isomorphism $D^{-1}(V')\to W$ in degree $q+1$, hence every degree. The compact semialgebraic fiber $F_p$ has an open neighborhood $O$ in $W$ deforming onto it, by triangulation and a sufficiently small open star. Properness permits choosing $V'$ about $p$ with $D^{-1}(V')\subset O$. Now
$$
F_p\subset D^{-1}(V')\subset O\subset W.
$$
The first inclusion is injective on homology because the composite into $O$ is an isomorphism. The map from $O$ to $W$ is surjective because the composite from $D^{-1}(V')$ is an isomorphism. Together these give a homology isomorphism from $F_p$ to $W$. Both are simply connected and have CW type, proving the stronger assertion. The same homology and simple connectivity argument gives contractibility over a half-ball.

## Checks and limits

Run **python -B lab/test_surface_limit.py** for [rational checks](../../lab/test_surface_limit.py) of the collar domain and inverse, the failure of the excluded rim and south pole at the transition, sign changes, repeated boundary returns, the three planar station pairs and the count formulas. The checker also reduces powers of $u$ by the projective relation over $\mathbb F_2$ through seven nonorientable factors. These are finite checks. The dimension, extension and homotopy conclusions rely on the proofs above.

These are mathematical results in the stated continuous rigid-motion model. They do not give a numerical calibration, mechanical display, fabrication trial, Lean proof or priority claim.
