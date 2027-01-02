# Choosing both endpoint poses on every quotient of a spherical shell

Use the [cone model](cone_endpoints.md) with any continuous path on its prescribed clock. Both physical endpoint poses may be chosen independently over the requested endpoint readings. The pose manifold has no boundary, with a continuous decoder semialgebraic in Euclidean charts. Reversal resets the play. We impose no bound on hidden movement and require no continuous choice of lifts.

**Theorem.** In the [four-dimensional cone classification](many_shells.md#classification-and-sharpness), all links with $k=2$ permit both endpoint poses. The following list exhausts their PL types. Here $p\in S^2$, $h\in[-1,1]$ and $A$ is a half turn about a fixed axis. The indicated pose dimensions are upper bounds.

| Identification of $(p,h)$ | Link | Dimensions |
| --- | --- | ---: |
| None | Spherical shell | 8 |
| $(-p,h)$ | $\mathbb{RP}^2\times[-1,1]$ | 8 |
| $(-p,-h)$ | $\mathbb{RP}^3$ with one open ball removed | 8 |
| $(Ap,-h)$ | Suspension of $\mathbb{RP}^2$ with one ordinary open ball removed | 9 |

Each needs at least five dimensions even with a free final pose. No link in the table permits continuous registration with exact departure on its cone. The [section test](section_links.md#the-section-theorem) requires a 2-connected tip link, whereas the first has nonzero second homology, the next two have nontrivial fundamental group, and the last has smaller projective-plane links.

## Two independent sign changes

Let $x=(r,X_1,X_2)\in S^4$. Use the [one-turn reading](many_shells.md#a-shell-reading-with-one-phase-turn) $F(x)=(p(x),h(x))$. Its key identities here are
$$
 z=r+iY_1,\quad w=Y_2+iY_3,\quad
 Y_1+iY_3=2X_1\bar X_2/R,\quad Y_2=(|X_1|^2-|X_2|^2)/R,\quad R=|X|,
$$
$$
 p=(|z|^2-|w|^2,\operatorname{Re}(2z\bar w),\operatorname{Im}(2z\bar w)),
 \quad h=\operatorname{Re}Q/\max(1/4,|Q|),\quad Q=X_1/\sqrt R ,
$$
with $Y=Q=0$ when $R=0$. Write $C=\operatorname{diag}(1,1,-1)$ and $J=\operatorname{diag}(1,-1,-1)$. The following involutions commute.

| Operation on $x$ | Effect on $p$ | Effect on $h$ |
| --- | --- | --- |
| $D:(r,X_1,X_2)\mapsto(r,-X_1,-X_2)$ | $p$ | $-h$ |
| $E:(r,X_1,X_2)\mapsto(r,X_1,-X_2)$ | $Cp$ | $h$ |
| $B:(r,X_1,X_2)\mapsto(-r,\bar X_1,-\bar X_2)$ | $Jp$ | $h$ |

Indeed $D$ negates $Q$ while preserving both outer coordinates. $E$ conjugates both outer coordinates. $B$ negates $z$, preserves $w$ and conjugates $Q$.

With $g\in SO(3)$ read $(gp(x),h(x))$. This direction reading has lifts between any two compatible endpoint poses by the [height interpolation proof](cone_endpoints.md#eight-dimensions-for-a-shell). For clarity, set $Q=h\max(1/4,|v|)+iv\sqrt{1-h^2}$, $v\in[-1,1]$. This parametrizes all compatible $Q$. Then $r=t\sqrt{1-|Q|^4}$, $t\in[-1,1]$, $X_1=\sqrt R Q$ and $X_2=\zeta\sqrt{R(R-|Q|^2)}$ with $\zeta\in S^1$ parametrize all remaining choices. Join the endpoint parameters continuously. For any raw and desired vector paths, continuous frames over each exist along the interval. The rotations matching the frames up to rotation about the first axis allow the two prescribed $g$ values since this remaining circle is connected.

There is also an equivariance rule for **any** product isometry
$$
 (p,h)\mapsto(Tp,\delta h),\qquad T\in O(3),\quad \delta=\pm1.
$$
Write $\epsilon=1$ if $\det T=-1$ and zero otherwise, and $\nu=1$ if $\delta=-1$ and zero otherwise. On the direction pose use
$$
 x\mapsto E^\epsilon D^\nu x,\qquad g\mapsto T g C^\epsilon .
$$
The last matrix always has positive determinant. The formulas respect multiplication and the adjusted reading transforms by exactly $(T,\delta)$. Crucially the change of $g$ is independent of $x$, which disappears at the cone tip.

## The free quotient

Use $S^5\times SO(3)$, writing $S^5$ as the suspension of the pose $S^4$ with coordinate $s\in[-1,1]$. Read radius $1-|s|$ and the adjusted direction, forgetting direction at zero. Every deck operation above keeps $s$ fixed.

For the two antipodal rows the nontrivial deck operation acts on $g$ by right multiplication by $-C$. Use a second involution exchanging hemispheres,
$$
 (s,x,g)\mapsto(-s,Bx,gJ).
$$
It preserves the adjusted reading. The two involutions commute and generate a free action since $J,-C$ and $-CJ$ are distinct nonidentity rotations acting on the right. This remains true at the poles. For the unquotiented shell keep just the hemisphere involution.

In the last row the deck operation acts by $g\mapsto Ag$, which is free. Here append an independent circle and exchange hemispheres by negating $s$ and the circle coordinate together, fixing $x,g$. This makes the joint action free even at the equator. In all rows take the indicated finite quotient. Its charts come from open sets disjoint from their other translates, and the reading descends semialgebraically. The link quotient can be triangulated by an invariant octahedron and the divided interval, choosing coordinates along the rotation axis.

For both prescribed poses choose representatives in the upper hemisphere. If the requested path avoids the tip, lift its direction from the first representative to the shell by the [open finite-fiber lifting argument](cone_fold.md#building-the-cone-device). The direction quotient is open because saturating an open set uses a union of its translates. Use a deck transformation to put the final representative over the direction reached. Apply the adjusted two-end result and join any extra circle parameters freely. This works even for paths passing infinitely often through a fixed direction of the involution.

If the tip is visited, first join the endpoint $g$ values and any extra circle values by arbitrary continuous paths. Each positive-radius interval meets at most one clock endpoint. On each interval lift the direction to the shell using the prescribed end if present, work backwards if needed, and otherwise start at an interior time and exhaust both ways. Undo the prescribed $g$ path on that interval and apply [one-ended lifting through $F$](many_shells.md#lifting-the-clock) with the same convention. At visits to the tip only the independent control paths survive, and convergence in the suspension holds even at accumulations of visits. Project to the free quotient. This proves the endpoint assertion.

## Why the list is exhaustive

In the [classification](many_shells.md#classification-and-sharpness) the regular link has a finite universal cover. At a projective-plane end it lifts to sphere ends, since the orientation character is nontrivial on that end. Filling them by cone points gives the completed universal cover $P_k$. The deck group extends by coning the lifted triangulated end maps. Its action is PL and faithful, free except possibly at finitely many filled points in the interior.

Here is a justification that every such action for $k=2$ can be treated as a product action **in the PL category**. The distinction matters because a merely smooth conjugacy need not itself be semialgebraic.

* Double the shell along both walls. The result is $S^2\times S^1$. Act on both copies in the same way and include the involution exchanging copies. This is a finite PL action on a closed manifold. Apply [Lange's equivariant smoothing theorem](https://arxiv.org/pdf/1507.02395#page=1) and [Dinkelbach and Leeb, Theorem 5.6](https://arxiv.org/pdf/0801.0803#page=34) to obtain a compatible smooth action preserving a metric locally isometric to $S^2\times\mathbb R$. The smooth type in dimension three is unique.
* The universal Riemannian cover is the round product $S^2\times\mathbb R$ by completeness and simple connectivity. Its isometries preserve the two factors by the Ricci eigenspaces. Each seam sphere lifts to embedded compact spheres since it is simply connected. At a point of one such sphere choose the lift of the exchange involution fixing that point. It fixes the whole lifted sphere by path lifting and acts by reflection on the normal, since its fixed locus locally has dimension two. The only compact two-dimensional fixed component for a nonidentity product isometry is a horizontal sphere. Thus the preimages of the seams are horizontal spheres. A closed lift of the shell is a slab between consecutive ones, mapping diffeomorphically to the shell because the latter is simply connected. Lift each deck action to preserve this slab. In a centered, rescaled coordinate it acts as $(p,h)\mapsto(Tp,\delta h)$.
* Reflect this slab identification to the second copy. It is smooth across the seams because the metric near them is product and the exchange is normal reflection. This gives a smooth equivariant identification on the double. The product model has a compatible equivariant smooth triangulation using a radially normalized invariant convex polytope on the sphere and a subdivided circle with the two seam points marked, then subdividing product cells. For the polytope take the convex hull of finitely many group orbits including the signed coordinate basis. By [Illman's equivariant uniqueness for smooth triangulations](https://doi.org/10.1007/BF01405351), also discussed in [Lange's introduction](https://arxiv.org/pdf/1507.02395#page=1), the original and product PL models are equivariantly PL homeomorphic. Indeed both are piecewise smoothly embedded triangulations of the same smooth action, after common subdivision on the original side to make its finite action simplicial. The exchange fixed locus is preserved. Restrict to a closed chamber, exchanging chambers if necessary. Radial normalization on the sphere factor is semialgebraic, so this supplies the required coordinate change.

Consider elements with $\delta=1$. Each nonidentity one must act freely on $S^2$ because it preserves every height. Such an orthogonal matrix has determinant $-1$. Its square is orientation preserving and must therefore be the identity. With no fixed vector the matrix is $-I$. Now an element with $\delta=-1$ has square in this kernel, but the square has positive determinant on the sphere factor and hence is the identity. Its spherical involution has a fixed set of dimension at most zero, so it is either $-I$ or a half turn. Neither can coexist with the nontrivial kernel element. Multiplying by the latter would give either the identity on the middle sphere or a reflection fixing a circle there. This proves the list.

For the two wall swaps, cap both ends of the shell. The extension to $S^3\subset\mathbb R^3\times\mathbb R$ has matrix $\operatorname{diag}(T,-1)$. It is either the antipodal action or has a single positive eigenline with antipodal action on its three-dimensional orthogonal complement. These give respectively projective three-space and the suspension of the projective plane. The exchanged cap interiors account for one removed open ball in the ordinary locus. The description can equally be made by suspending the octahedral triangulation and truncating near its two cone vertices.

This settles the two-wall quotient case only. The construction supplies no sharp endpoint dimension, tracking guarantee for parameter families, or physical test. More than two walls allow permutations beyond this sign calculation.
