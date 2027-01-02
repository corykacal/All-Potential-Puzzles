# A local test for exact motion on every finite four-complex

Let $K$ be a finite connected simplicial complex of dimension four. A player requests a continuous path in $|K|$ with its given clock. Every pose reading its initial point must be able to follow it. The stronger request also prescribes **any** final pose reading its last point. Reversal resets the motion. Hidden travel, speed and precision are unrestricted. There is no requirement of continuous registration or a continuous policy over different requests.

**The following are equivalent.**

1. Every requested path lifts from every prescribed start on some device in the [exit model](exit_links.md).
2. Every requested path lifts with both poses prescribed on some such device.
3. The both-end requirement can be realized by finitely many connected loose polyhedral movers in a connected stationary polyhedral enclosure, on the whole strict collision-free component of setup, with a continuous semialgebraic reading.
4. $K$ is pure. Every vertex link $L$ is a compact connected PL three-manifold, allowing boundary and allowing some projective-plane boundary components to be capped by cones. The manifold obtained from $L$ by deleting those cone tips has finite fundamental group.

The two abstract devices may be different. Their sources are second-countable manifolds without boundary with continuous readings semialgebraic in Euclidean charts. Noncompact sources are allowed. Physical motion in 3 permits simultaneous translations and rotations and forbids even touching. The observation can depend on the full calibrated pose.

**Six abstract pose dimensions and 14 polyhedral movers suffice**, independently of the size of the complex or the orders of the finite local fundamental groups. These are upper bounds in the two models, with no claim of minimality. Part complexity, scale and the number of pieces of the decoder can grow. There is no physical trial or printable kit here.

The issue in sufficiency is compatibility. Vertex models have their own sphere readings, distinct covering actions and different boundary behavior. We connect them using **one shared local chart per crossing region**, using one control both for joining lifts and for reaching passages. There is no need to identify the complete inverse images or to control the number of times the requested path returns to an overlap.

## Necessity

The [exit dimension and connectivity tests](exit_links.md#necessary-link-tests-in-every-dimension) force purity and connected vertex links. Applied to faces containing the vertex they give the [three-dimensional local types](exit_links.md#why-these-tests-settle-dimensions-two-and-three) in $L$. In particular its vertex links are spheres, disks or projective planes. Only finitely many projective-plane tips occur. The [deleted-link argument](cone_fold.md#the-example-fails-in-every-source-dimension) with these points deleted forces finiteness of the regular fundamental group. It applies inside an open star since it uses only radial paths and shrinking loops there. This proves $1\Rightarrow4$. Clearly $2\Rightarrow1$, and $3\Rightarrow2$ since a strict component is open in a product of rigid motion groups with semialgebraic local coordinates.

## Two kinds of charts in one sphere reading

Write $M=P_k$ for the three-sphere with $k$ disjoint open balls removed. As in the [cone proof](bridge_tip.md#a-transfer-through-open-passages), condition 4 gives each vertex link the form $M/G$. Cut off its projective-plane tips, take the finite universal cover and fill the lifted projective-plane ends with balls. Those lifted ends are spheres since the orientation character on each projective plane is nontrivial. The finite deck action extends by coning. Thus the projection $\pi:M\to L$ is locally a homeomorphism except over those tips, where its model is $\mathbb R^3\to\mathbb R^3/\{\pm1\}$. It lifts every path from every prescribed start by the [open finite-fiber lemma](cone_fold.md#building-the-cone-device).

Use a semialgebraic surjection $F:S^a\to M$ with departure from every pose. Here $a=4$ except for $k=0$, where $a=3$ and $F$ is the identity. A stratum means the interior or one particular wall. We use two properties.

* **Joining.** Each stratum meets a relatively open target patch over which the **whole** inverse image permits both prescribed ends. A definite fold $(u,w)\mapsto(u,|w|^2)$ with $w\in\mathbb R^2$ works. Interpolate the two prescribed unit directions in the circle, choosing either freely at a zero endpoint, and multiply by the requested square root. This works across infinitely many zeros. A wall patch supplies such an interior patch by restriction.
* **Crossing.** Each stratum meets a patch with an open source chart having a free interval coordinate $z$, called the tag. On the remaining variables the reading is the identity for interior patches, and $(u,w)\mapsto(u,w^2)$ with **one** real $w$ on wall patches. These charts need only describe some preimages. Either model permits departure holding the tag fixed, keeping the sign fixed at a fold and choosing either at zero.

For $k=0$ give the identity an extra independent real coordinate as tag, kept separate from the sphere. For $k\ge2$ take the [joined shells](shell_prior.md#making-a-disk-where-the-height-has-a-unique-maximum). Each wall retains a disk with the whole-preimage definite fold, choosing the finitely many top joins small enough. The bottom version follows by negating the two complex coordinates. To see the *other* fold, use the same note's phase coordinates $(p,t,\phi)$ in the disk $U$ outside the support of the threshold increase. Take $t$ near the maximum so $A>c_0^2$. Here height is $\cos\phi$. Near either extreme take the signed square root of distance from that extreme as $w$ and the free first phase as $z$. In circle coordinates these are semialgebraic, since the sign comes from the imaginary part. Choose the joins away from these charts. Restricting to one side away from $w=0$ supplies interior crossing charts too.

For $k=1$ a modification of the ball projection provides both folds. For $p\in\mathbb R^3$, $u,v\in\mathbb R$ put
$$
 c(p)=(1/2-p_3)_+,\qquad
 |p|^2+v^2+(|u|-c(p))_+^2=1,\qquad F(p,u,v)=p .
$$
The surface is semialgebraically homeomorphic to $S^4$ by radial projection. Along a ray with scale $s\ge0$ the positive-part term before squaring is
$\min(s|u|,(s(|u|+p_3)-1/2)_+)$, nondecreasing and strictly increasing where positive. The full expression reaches one exactly once, and the surface is compact. Near the north pole $c=0$ and we have the whole-preimage definite fold with height $1-|p|^2$. Near the south pole with $|u|<c(p)$ we have the one-variable fold in $v$ with tag $u$. For any prescribed path of $p$, write $h=1-|p|^2$. From $|u|\le c$ use $u=\mu c$, $v=\pm\sqrt h$ for fixed compatible $\mu\in[-1,1]$ and sign. From $|u|>c$ use
$$
 u=\pm(c+\beta\sqrt h),\qquad v=\gamma\sqrt h,\qquad
 \beta\ge0,\quad\beta^2+\gamma^2=1
$$
with fixed compatible constants. These formulas cover all starts, including $h=0$.

## Six coordinates and one control

For each vertex $i$ write $\lambda_i$ for its barycentric coordinate extended by zero. Use
$$ U_i=\{\lambda_i>0\},\qquad V_i=\{\lambda_i>1/6\}. $$
The $V_i$ cover because at most five coordinates are positive. The open star $U_i$ has cone radius $r=1-\lambda_i<1$ and directions $L_i=M/G$. Work in $V_i$ with $r<5/6$. The principal piece has coordinates

* the open ball of polar poses $(r,x)$ with $x\in S^a$ forgotten at $r=0$,
* the extra real tag only if $a=3$,
* one independent real $t$.

Thus the dimension is six. Write $T=rt$. At positive radius the direction **upstairs** is
$$ y=V(T) F(x)\in M . $$
Read radius $r$ and direction $\pi(y)$. At zero read the vertex. The family $V$ consists of stratum-preserving semialgebraic homeomorphisms with jointly continuous semialgebraic evaluation and inverse. It is the identity at zero. We use a finite list of constant intervals, called plateaus, with transitions through the identity. Indeed the [chart transports](cone_endpoints.md#constructing-the-controls-for-a-general-link) take a chosen point to any point in its stratum through such a family. Join their parameter values to zero by line segments in the control box. No choice depending continuously on the destination is required.

**Negative plateaus.** Take finitely many translates of the joining patches covering $M$, possible by transitivity on each stratum and compactness. Give each transport its own plateau in $T<0$. A path of positive radii with a specified upstairs direction path can be joined between any two compatible poses with $T=0$. Use a short middle interval mapping into one translated joining patch. On the two outer intervals change $T$ continuously to that plateau value from each end, keeping $T\le0$. Lift the inverse-adjusted direction through $F$ from the appropriate end. At the plateau both resulting poses must belong to the full inverse image of the patch, so fill the middle with the prescribed ends there. Interpolate the independent tag in the identity case. Since $r>0$, use $t=T/r$ throughout.

**Positive plateaus.** Reserve a separate plateau in $T>0$ for each end of each passage defined below, even if two transports agree. There are two kinds of passage.

1. Within the same star, for each $g\in G$ use finitely many neighborhoods covering $M$, matching directions $y$ at one end and $gy$ at the other. The visible reading agrees. At each point choose a translated crossing chart at both ends. The two directions have corresponding wall or interior types. Radii are unchanged.
2. Between $V_i,V_j$, cover their overlap by finitely many patches with matching crossing charts. For finiteness first cover the compact $\overline{V_i\cap V_j}\subset U_i\cap U_j$, then restrict. The verification follows below.

In each case the matching source variables besides the two free coordinates $T,z$ range over a common open set $Z\subset\mathbb R^4$. They include the radius. The common reading from $Z$ lifts from every prescribed start on a relatively open target patch. In case 1 this common path lifting is for the **upstairs** target with the second direction given by $g$. For prescribed passage endpoints with only the visible reading specified, first lift the direction by $\pi$ on a short interval, remaining in the chosen patch by continuity.

### The charts that meet across an edge

On $U_i\cap U_j$ the two vertices form an edge. Neither cone radius vanishes. The link of the edge is a sphere, disk or projective plane by condition 4. A projective-plane tip in either vertex link can occur on the overlap only in the direction of the other vertex. Away from such a singular edge the target is a manifold with possible boundary, with that status intrinsic by local homology. Choose any lifts of the two directions, then transport crossing charts to them. At ordinary points the projection from each chosen lift is a local homeomorphism. In the interior this gives the same four target coordinates on each side. At the boundary the model is
$$ (u,w)\longmapsto(u,w^2),\qquad u\in\mathbb R^3,\quad w\in\mathbb R . $$
A change of half-space coordinates $(u,h)\mapsto(A(u,h),B(u,h))$ preserving the wall lifts by using $A(u,w^2)$ and the signed square root of $B(u,w^2)$ with the old sign. This is continuous in both directions including zero. This argument also matches the fold charts in case 1.

On a singular edge use the interior crossing chart **before** the last orbit projection. Identify the edge link once with $\mathbb{RP}^2$ and use the same sphere double cover in both charts. The covering identifications are semialgebraic by lifting a finite triangulation. Let $|w|$ be the barycentric radius in the cone on this surface within the link of $i$, with $w\in\mathbb R^3$ before quotient. The residual mass away from $i,j$ is $r_i|w|$, and $\lambda_j=r_i(1-|w|)$. Thus the coordinate change lifts to
$$
 r_j=1-r_i(1-|w|),\qquad w'=\frac{r_i}{r_j}w .
$$
The inverse interchanges $i,j$. Both denominators stay positive, even at zero. The change commutes with the antipodal action. The common model $(s,w)\mapsto(s,[w])$ identifies only $w,-w$ and has departure by the finite-fiber lemma. For that lemma restrict to the compact image of the requested path and its compact full preimage. The restricted orbit map remains open since saturation is a union of the two signs. Take both signs in the common chart. No compatibility around cycles of singular edges is needed.

### Attaching across slits

Shrink the target patches before selecting finite covers. For each end the upstairs directions that it uses lie in a compact semialgebraic subset $C$ of a larger open crossing chart's target $W\subset M$. Take $C$ to contain a relative neighborhood of the used directions. This is possible also in the double cover model by taking a small closed ball upstairs. Normalize the tag so its available interval is $(-2,2)$ over $W$. Strictly inside its allocated positive plateau choose a closed nondegenerate interval $[A,B]$. Delete from the principal piece exactly the chart points with
$$
 y\in C,\qquad z=0,\qquad A\le T\le B .
$$
This deletion is closed there. The chart over $C$ at tag zero has compact direction coordinates, including both signs at a fold. Approaching $r=0$ with finite $t$ forces $T\to0$, excluding a limit at that radius.

For each passage insert the open chart
$$ Z\times(0,1)\times(-1,2),\qquad (q,b,\ell). $$
For $-1<\ell<0$ identify with the first end at $T=A+(B-A)b$, $z=-\ell$. For $1<\ell<2$ use the second end's own interval in the same formula, with $z=\ell-1$. Use the matching coordinates of $q$ in both cases. These are open embeddings with identical readings. Only the positive side of each slit is used. Distinct ends occupy distinct plateaus, so classes have size at most two. The equivalence relation is closed. In a limiting pair with both coordinates converging, $\ell=0,1$ would put the principal limit on a deleted slit. All other possible pairs agree by continuity, and no passage limit exists at its open chart edges. The quotient map is open, so the quotient is Hausdorff. The open images of the pieces give a second-countable manifold with finite semialgebraic atlas.

### Crossing the controls without losing a lift

The key check is that the slits do not block the control. Given a principal start at positive radius and an upstairs path, **one can reach $T=0$ in an arbitrarily short positive time**. Move toward zero through the finitely many plateaus. Between the obstructed intervals lift the inverse-adjusted direction by $F$. Traverse each obstructed interval in a window strictly within its plateau, beginning before entry into $[A,B]$ in the direction of travel, unless already inside it at the prescribed start. By shortening the window the upstairs path stays either outside $C$ or inside $W$, since these two open sets cover. Outside $C$ no care is needed.

Inside $W$, if the initial pose lies in the crossing chart with $|z|\le1$, use the chart lift, keeping the tag fixed if nonzero. If the tag is zero, either the window can stay outside $C$ or initially $T$ is outside $[A,B]$. In the latter case move the tag to $1/2$ while holding $T$ fixed before entering the obstructed interval. The requested path continues during this move. From outside this smaller chart, instead follow an ordinary $F$ lift until its first entry into the chart with $|z|\le1$, if any. The restricted chart is closed over the compact direction path inside $W$, since all fold signs are included. The entry must have $|z|=1$. From then on use the chart lift holding that tag. Thus no slit is encountered. In the identity case the independent tag obeys the same rule. Every window can be chosen after earlier lifts are known, using less than half the remaining available time. Hold $T=0$ over any leftover interval. This proves the check, also in reverse by reversing the request.

### The prescribed clock

For principal endpoints within one star, first suppose the radius stays positive. Lift the direction path upstairs from the first pose. A group element $g$ takes its final value to the prescribed final direction upstairs. At any interior time take a case 1 passage for that $g$ containing the lifted direction. Traverse it on a short window by lifting in $Z$, holding $b$ fixed and moving $\ell$ from $-1/2$ to $3/2$. On the suffix use $g$ applied to the original lifted direction. Now the two remaining intervals each have compatible prescribed principal poses upstairs. At each end of such an interval go rapidly to $T=0$ by the preceding check, then fill the positive-length gap by the negative plateaus.

If the request meets the vertex, use the rapid move from each endpoint of positive radius on a short interval avoiding zero, then keep $t=0$ toward the zeros. At a prescribed zero endpoint instead fade its finite $t$ continuously to zero on a short interval where $|rt|$ stays below the first positive plateau. Interpolate any surviving independent tag between the resulting prescriptions where no slit is present. Each remaining component of positive radius has at most one prescribed sphere pose. Lift by $\pi$, undo $V(T)$, then lift by $F$. Where neither end is prescribed, choose an interior time and proceed both ways on compact exhaustions. The sphere coordinate disappears at radius zero, giving continuity there even at infinitely many accumulating visits.

Finally a prescribed passage pose exits to a principal piece on an arbitrarily short initial interval by the common chart lift and moving $\ell$ to $-1/2$. Reverse this procedure at the final pose. Leave a nondegenerate middle interval. Partition it into finitely many closed intervals each mapped to one $V_i$, using the prescribed principal indices on short first and last intervals and a Lebesgue number on the rest. At every index change choose a case 2 passage patch and a short closed window around the change mapping into that patch. Use disjoint windows leaving positive-length gaps. Lift each window through its passage in the required direction as before, starting at any compatible chart pose. The two ends of every gap are now prescribed in a single star. The preceding argument fills every gap. No visible pause or finite crossing count is assumed. Since the target is path connected this also proves connectivity of the pose manifold and completes $4\Rightarrow2$.

## From the noncompact source to 14 loose movers

Here is a useful general transfer. A connected boundaryless manifold $X$ with a finite semialgebraic atlas and transition maps as above can itself be read with both endpoints from a compact PL manifold and a single open scalar.

First embed $X$ semialgebraically in Euclidean space. Bound each chart coordinate $q$ by the homeomorphism $q\mapsto q/\sqrt{1+|q|^2}$. On the resulting bounded open coordinate domain $O$ set $w(q)=\operatorname{dist}(q,\mathbb R^m\setminus O)$. Use the block $(w,wq)$ on the chart and zero elsewhere. This is continuous. Otherwise a sequence converging outside the chart would have a subsequence whose coordinates stay in a compact subset of $O$. Its inverse would converge within the chart, violating uniqueness of limits. Concatenate all blocks. A positive block recovers its chart coordinates continuously. Images and transitions are semialgebraic by finite chart descriptions. Thus $X$ is a definable $C^0$ manifold over the real field with the semialgebraic structure.

Apply [Shiota, Theorem 2](https://arxiv.org/pdf/1310.5489#page=3). There is a semialgebraic homeomorphism $X\cong\operatorname{int}N$ for a compact PL manifold $N$ of the same dimension, with boundary allowed. If there is boundary, give it an inward PL collar of depth $0\le h\le1$. On $N\times(0,1)$ with scalar $\alpha$ read the same collar point at depth
$$ y=\alpha+(1-\alpha)h . $$
Keep points outside the collar unchanged. This is onto the interior and lifts between arbitrary compatible endpoints. For a prescribed interior path let $y$ be its depth, extended by one outside the collar. Linearly interpolate the two prescribed scalars, then take the minimum with $y$ at every time. The result stays strictly between zero and one and retains the endpoint values. Invert by $h=(y-\alpha)/(1-\alpha)$ in the collar, joining the unchanged path continuously at depth one. If $N$ is closed ignore the scalar.

For $m=6$ implement $N$ by the [polyhedral manifold theorem](collar_lift.md) with the [shared controls](surface_min.md#higher-dimensions-and-limits). Its $3m-1=17$ movers supply $16m-7=89$ independent scalar slots, of which at most $m(m+1)+2=44$ are needed. Assign one unused slot to $\alpha$ by an affine rescaling of its open interval. It can follow the above path independently while the remaining coordinates implement the lift on $N$, including the required end poses. Equivalently keep this scalar separate as a product factor in the [clearance-coordinate splitting](surface_min.md#extracting-controls-from-the-clearance). Compose the lifts, using the intermediate endpoint readings of the actual poses at each step. This proves $4\Rightarrow3$ and the claimed equivalences. The bound is for calibrated geometry with strict clearance in the setup component. The proof supplies no universal positive lower bound on clearance along all commands.

### Saving three movers

The source $X$ above is noncompact. The function $\min(T,0)$ on each principal piece extends by zero on all passages, because every attachment has $T>0$. It is continuous and unbounded below, even holding a positive radius fixed. Thus the compactification $N$ has nonempty boundary.

Triangulate $N$. Its top-dimensional simplices have a connected dual graph by connectedness of the manifold, using a path avoiding the codimension-two skeleton. Root a spanning tree at a simplex with a boundary facet. Remove this simplex with that free facet. Proceed from parents to children, each time pairing the child simplex with its now free common facet with the parent. The result is a PL collapse to a complex $P$ of dimension at most five.

Use the [exact selector construction](../universal/fewer_selectors.md#higher-dimensions) for $P$ in dimension five. Fourteen loose movers supply an 84-dimensional strict component homeomorphic semialgebraically to the interior of a regular neighborhood of $P$ by the [clearance argument](surface_min.md#extracting-controls-from-the-clearance). We need this neighborhood to surround a copy of $N$ as well. Here are the embedding details.

First use the projection and PL shear of that argument to put $P$ in eleven coordinates. In thirteen disjoint coordinates embed $N$ by a general position PL embedding, which exists since $13=2\cdot6+1$. On the first copy of $P$ take the map to its copy in the embedded $N$, extending to the whole eleven-dimensional factor by triangulation and linear interpolation on a larger box. Add this function to the thirteen coordinates. Now subtract an extension of the inverse map from the eleven coordinates as a function of the thirteen. Both operations are ambient PL homeomorphisms. The two copies of $P$ now coincide.

A compact regular neighborhood of $N$ in the thirteen coordinates times a closed 71-cube collapses to $N$, then to the very same $P$. By regular neighborhood uniqueness it gives the same interior up to PL coordinates. The [normalized retraction and controls](surface_min.md#higher-dimensions-and-limits) now implement $N$ with 44 slots. One more slot supplies the open depth scalar. Since $45\le71$, the fourteen movers suffice. This uses a literal collapse of the compactification, so a homotopy equivalence alone would not justify the reduction.

## Decidability for a finite simplicial input

For a finite simplicial input the decision problem is **in NP**. Test purity and connectivity, including connectivity of each vertex link $L$. Inspect links of vertices in $L$. They must be connected triangulated surfaces of type sphere, disk or projective plane. These checks use local surface links, boundary and Euler characteristic. Cut off small disjoint neighborhoods of projective-plane vertices. The resulting compact three-manifold $W$ is a deformation retract of the regular part. The remaining question is finiteness of $\pi_1 W$.

Pass to the connected orientation cover if needed, preserving finiteness. Reject a boundary component of positive genus. Indeed a finite fundamental group gives a compact simply connected orientable universal cover with spherical boundary components by duality as in [many shells](many_shells.md#classification-and-sharpness). No sphere can finitely cover an orientable surface of positive genus. Otherwise cap all boundary spheres by balls, preserving the group. For a closed orientable three-manifold, finiteness is equivalent to ellipticity by geometrization. Apply [Lackenby and Schleimer, Theorem 1.1](https://arxiv.org/pdf/2205.08802#page=1). Our tests amount to a conjunction of polynomially many such recognition problems of polynomial size. In fixed dimension the cuts use bounded subdivision per simplex, the orientation cover at most doubles the size and the caps use one cone per boundary component. This proves the claim and hence decidability. In reverse, suspension of a triangulated closed connected orientable three-manifold gives a single test for ellipticity, since the other links are three-spheres. These bounds concern existence only, with no efficiency guarantee for finding the geometry.

## Two tests on actual complexes

The join of the six-vertex projective plane with a five-edge circle has 50 four-simplices. Its five circle edges have projective-plane links. All other edge links are spheres. A circle vertex has link the suspension of the projective plane, whose regular part has fundamental group of order two. A projective-plane vertex has link the join of two circles, a three-sphere. Thus the singular edges form an entire cycle and both prescribed endpoints are possible.

The suspension of a triangulated three-torus illustrates why a test on edges alone would give false positives. Its edge links are all spheres. But the two suspension points have link the three-torus, and an integral cocycle measuring one period evaluates to one around a grid circle. This gives a surjection of the link group onto the integers and rules out even arbitrary-start lifting.

Run `python -B lab/test_bridge_atlas.py` for the [six checks](../../lab/test_bridge_atlas.py). They compute the edge types and check the cocycle, 1,375 rational changes of singular coordinates including the branch axis, the scalar collar formula, both ball lift formulas and the two ends of a slit passage. They do not implement the general decision procedure or verify the manifold, gluing or physical realization proofs.
