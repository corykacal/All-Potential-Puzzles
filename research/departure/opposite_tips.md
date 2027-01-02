# When two opposite tips determine every legal position

The [six-tip construction](../universal/probe_tips.md) realizes any of the project's solid motion regions with a rigid object. A different shape needs only **two** contact tests. The other parts can be reshaped without affecting a single center trajectory. A necessary and sufficient condition explains when this works, even outside the puzzle family.

## Exact test at every scale

Fix linearly independent coordinate readings $R$ on $\mathbb R^d$, with $R$ invertible. Write $a\preceq b$ if $Ra\le Rb$ coordinatewise. Call $S$ order convex when
$$
a,b\in S,\quad a\preceq q\preceq b\quad\Longrightarrow\quad q\in S.
$$
There is no condition on incomparable pairs. Take $P_r=R^{-1}[-r,r]^d$, with opposite tips $\pm v_r= \pm R^{-1}(r,\ldots,r)$, and make the free region $H_r=S+P_r$.

**Theorem.** The equivalence
$$
q\in S\quad\Longleftrightarrow\quad q-v_r\in H_r\text{ and }q+v_r\in H_r
$$
holds at every $r>0$ precisely when $S$ is order convex. It suffices to test an unbounded sequence of scales.

In $R$ coordinates the negative tip fits exactly when there is $a\in S$ with $0\le R(q-a)\le2r$. The positive tip needs $b\in S$ with $0\le R(b-q)\le2r$. Together these give the required order interval. Conversely any missing intermediate $q$ between comparable points passes the tip test for all sufficiently large $r$.

At a fixed scale the same calculation gives a local failure test. For a missing $q$ find the nearest lower and upper points of $S$ separately in the $R$ maximum norm. If both distances are at most $2r$ the two tips fail to detect the missing point. This version assumes closed $S$ and uses infinite distance when one of the sets is empty. For example in ordinary coordinates take $S$ to consist of the two points $(0,0,0),(2,2,2)$. Their midpoint is missed by the exclusion test as soon as $r\ge1/2$.

For nonempty bounded $S$, one contact position alone cannot work for a housing of this form. The centers passing a single probe at offset $w$ form $S+(P_r-w)$, which would have to contain a translate of $S$ by a nonzero vector while equaling $S$. Iteration would contradict boundedness. Thus two tests attain the minimum in this experiment.

## Choosing a frame for the maze

Use the [nested Lipschitz bounds](../universal/probe_tips.md#six-tips) with constant $A$. Choose
$$
R(x,y,z)=(x-A(y+z),\ y-z,\ z).
$$
For an increasing displacement we have $\Delta z\ge0,\ \Delta y\ge\Delta z,\ \Delta x\ge A(\Delta y+\Delta z)$. Suppose $q$ lies between two legal points in this order. First it satisfies the height bounds. Comparing its $y$ with the lower point enforces the lower $y$ constraint since the difference covers any change of that bound. The upper point similarly enforces the upper constraint. Now apply both comparisons to $x$ using the Lipschitz constant $A$. This proves order convexity and hence the two-tip theorem for the [full dimensional solid](../universal/solid_surface.md).

The tips are $\pm r(1+3A,2,1)$. For each convex cell take its vertex sums with the eight corners of $P_r$, and form their convex hull. The union is the housing. A physical piece can be **any** compact subset of $P_r$ containing both tips, with its orientation fixed. At every admitted center even the largest such piece fits. At every excluded center at least one tip fails. In particular this works for a solid parallelepiped, a tapered spindle and shapes with internal cavities. The ordinary-axis version applies the same linear change to the piece and the housing.

## The possible extra motion

In three dimensions join the two tips to a small circular disk through the origin perpendicular to their common axis, taking the convex hull. A sufficiently small disk lies inside $P_r$, so this entire double cone fits inside it. Choose a rigid piece within the double cone containing both tips, for example the convex hull of the two tips and an asymmetric triangle in the disk.

If the axis is constrained but spin about it is free, every spin angle gives exactly the same center space. For distinguishable angles and fixed initial and final poses the play space is **literally a product** of the center plays and the allowed angular paths when angular limits are separate. Both projections and their joint inverse are continuous. Thus fixed end angles add winding components, or a fixed initial angle with free final spin leaves the homotopy type unchanged, as in the [orientation calculation](../travel/rotor.md#when-orientation-separates-from-travel). Permitting the axis to tilt needs a different analysis.

## Checks and scope

Run `python -B lab/test_opposite_tips.py`. The [constructor and tests](../../lab/test_opposite_tips.py) invert the frame, form the expanded hulls, compare their supporting inequalities, check single-tip failures at both endpoints, test near-boundary shifts and reproduce the missing midpoint. The proof uses the [dilation and erosion representation](https://pure.rug.nl/ws/portalfiles/portal/14632734/c2.pdf#page=11) for the clearance test. It establishes an equivalence for testing opposite corners in a specified family of housings. Exact contact and the orientation restriction are assumptions. The claims here are mathematical without Lean or physical verification.
