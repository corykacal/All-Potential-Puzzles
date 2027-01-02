# The False Twin family · recovering a hidden grid from a solid

**Four identical parts can have the same two fits even when more than two fifths of the material disappears.** One fit requires joining two pairs. The other is a rigid cage that cannot be reached from loose parts. A faceted lattice, a collection of rounded nodes and the original rectangular solid can carry this distinction.

The idea is to put a ball of a special radius inside every building block. The completed shape admits a ball of that size only at the intended grid centers. This gives a way to recover a discrete placement from an arbitrary rigid placement without requiring the player to align cells by rule.

The family and proofs below are proposed project results. The design has been checked mathematically and with in-memory arithmetic. It has not been printed. Historical priority is unknown.

## 1. The puzzle

Use unit pitch. A triple xyz denotes a cell **center** in integer coordinates. The four copies of the part have the same local center set

    000 010 020 120 001 121 131 231

Choose one cell body K as described below. At each indicated center translate a copy of K, with a common orientation, and fuse the eight copies into a rigid part. The desired object is the union of K at all 32 sites of the 4 × 4 × 2 grid starting at 000. **The open channels in this target are intentional.** Merely fitting four parts somewhere inside a rectangular box asks a different question.

Start with loose pieces. Work in open space with arbitrary continuous rigid translations and rotations, including simultaneous motions. Touching is allowed, interior overlap is forbidden. Match the target exactly up to common rigid motion. No mirrors, deformation or removal of internal joints.

These are the representatives of the two fits. Read x across, y down and z from the left layer to the right. Digits identify copies.

    A · accessible             B · isolated
    0112    0332                0111    0221
    0133    1132                0122    1123
    0023    1022                0032    1033
    1223    1003                3332    3002

For an external diagnostic, identify the center of the local +z pad on 001 with a flush mark. In A each broad side shows a diagonal pair of marks. In B all four marks lie on one broad side. The [packing note](../background/packing.md#why-the-four-dots-work) explains this test.

## 2. Two continua of cells

Set

$$
\tfrac14 < b < \tfrac{1}{2\sqrt2},\qquad
L=2b,\qquad c=L-\tfrac12,\qquad r=\sqrt2\,b .
$$

Within the cube $[-1/2,1/2]^3$ choose either of the following closed solids in coordinates relative to a cell center.

- **Faceted F.** Require $|x_i|+|x_j|\le L$ for all pairs of different axes. This clips a rhombic dodecahedron to give six square contact pads of side $2c$.
- **Rounded R.** Require $|x_i|+\sqrt{x_j^2+x_k^2}\le L$ for each choice of i and the two remaining axes j,k. The pads are disks of radius c.

On a coordinate face the bound normal to the face gives the stated pad. In F the remaining pair bound follows from $2c<L$. To check R on the +x face, write $y^2+z^2\le c^2$. Then $|y|+\sqrt{1/4+z^2}\le c+1/2$ because $(c+1/2-|y|)^2-(1/4+z^2)\ge(c-|y|)(1-2|y|)\ge0$. The z bound follows in the same way.

Both cells are convex and invariant under signed permutations of the axes. Both contain the closed ball of radius r by Cauchy–Schwarz. Both lie in the set X where at least two coordinates have absolute value at most b. For R first note that R is contained in F. A cell extends to its six neighbors through positive-area pads. Diagonal neighbors do not touch. The lower endpoint $b=1/4$ would shrink the joints to points. The strict upper bound leaves room between the critical ball and every coordinate face.

**Material.** The volume of F is $2L^3-8c^3$. Before clipping, the symmetry sector with $x\ge y\ge z\ge0$ has $0\le y\le L/2$, $y\le x\le L-y$ and $0\le z\le y$. Its volume multiplied by 48 gives $2L^3$. Each of the six removed caps has cross-sectional area $4(L-x)^2$ for $1/2\le x\le L$. The caps have disjoint interiors. At $b=1/3$ the resulting volume fraction is exactly $5/9$. R is contained in F, with strictly smaller volume. These compare solid volumes at fixed pitch. Slicer path length and filament use depend on wall and infill settings.

## 3. Recovering the sites and orientations

### The centers

Consider the larger infinite union of X at all integer sites, with X clipped to the unit cube. For a point y sort its three distances to the nearest coordinate integers as $d_1\ge d_2\ge d_3$. Each distance lies in $[0,1/2]$. In this infinite union a point is outside as soon as two of its distances exceed b. Moving the two largest just past b when needed shows

$$
\operatorname{dist}(y,\text{exterior})\le
\sqrt{(b-d_1)_+^2+(b-d_2)_+^2},\qquad a_+=\max(a,0).
$$

The right side is strictly below r unless y is an integer site. A finite target is contained in that union. An integer site absent from the target cannot belong to any of its closed unit boxes. Conversely, each selected site contains a whole radius-r ball. **The centers of radius-r balls contained in the target are exactly the selected sites.**

Every source cell carries such a ball, so any feasible final placement inside the target sends each center to a target site. Distinct centers within one part remain distinct. Centers on different parts cannot coincide because their ball interiors would overlap. Equal inventory and target counts force a bijection.

### The axes

For False Twin the piece contains unit steps in all three local coordinate directions. A unit difference between integer sites is a signed coordinate vector. A rigid rotation sends the three axes to distinct such vectors with positive determinant. Every final placement is therefore one of the original 24 lattice orientations followed by an integer translation. Conversely every original exact cover realizes the new target by the symmetry of K.

There is a stronger statement for F and R. Even single cells or straight sticks cannot twist to produce extra exact orientations. Around a registered center, distances below 1/2 meet only its own target cell. Consider the unit directions along which its radial extent is exactly r. A rotated source cell must stop at every such target direction. The target set of minimum directions is therefore contained in the rotated source set.

- For F the minimum directions are the 12 signed permutations of $(1,1,0)/\sqrt2$. Containment of equal finite sets gives equality. Normalizing the sums of orthogonal pairs in this set recovers exactly the six signed axes.
- For R the minimum directions are the six circles on the unit sphere defined by $u_i=\pm1/\sqrt2$. This follows from the equality cases of Cauchy–Schwarz. Distinct circles meet in at most two points. Each entire target circle must therefore coincide with a source circle. Their plane normals recover the same six signed axes.

Thus for either family **every finite polycube exact-cover problem** has the same registered fits after replacing all cells on both sides, allowing arbitrary rotations. Interchangeable copies and any decorated features must be counted consistently. This extension concerns exact filling by the same cell type. No general kinetic lock theorem for all polycubes follows.

### What motion survives

For integer-aligned configurations, disjoint occupied site sets are equivalent to disjoint part interiors. Shared sites force overlap by the balls. Otherwise the containing grid cubes suffice. A move translating any subset together by one axial pitch is legal exactly when its endpoints are legal. On each lattice line a unit step sweeps only its initial and final cube, with transverse boundaries allowed to touch. Thus **the entire graph of unit group translations** transfers, including costs specified by the moved pieces. A glide decomposes into such moves when it stays on one axis. This transfers a discrete model of the kind used in [Ferry](ferry.md), including when temporary vacancies occur.

## 4. The two fits stay different under unrestricted motion

The original [False Twin](false_twin.md) derivation provides the enumerated grids and contact certificates. For reproducibility the essentials are included here.

Rotate the eight addresses by the 24 proper signed permutations and translate into the target. Deduplicate by occupied sites. There are 16 placements. Cover the first uncovered site repeatedly with a disjoint placement. Each complete cover gives one labeling by first encounter in x-fast order. The two strings on each line below form one orbit under proper target rotations.

    A  01120133002312230332113210221003  01112100223033320001110312333222
    B  01110122003233320221112310333002  01123100332012230002110213221333

**A admits assembly.** In the displayed representative translate 2 and 3 together by four pitches in +x. Every shared x line has that pair ahead of the other pair. Separate 1 upward in +z relative to 0, and 2 upward relative to 3. The containing cube sweeps are legal, so these smaller shapes also clear. Reverse to assemble.

**The local constraints survive.** Every original face-neighbor contact retains a relatively open planar neighborhood of its center. Only those centers were used in the exact certificate. The following check uses doubled coordinates centered on the box. Fix piece 0. Scan cells v in x-fast order within rows and z layers. At each inspect +x,+y,+z in order. Skip missing neighbors or contacts within one piece. For the remaining 36 faces, let i be the lower piece, j the other, n the positive unit direction and

$$
p=2v+(1,1,1)+n-(4,4,2),\qquad h=(n,p\times n).
$$

Use a row of 18 entries with six columns for each of pieces 1,2,3 in that order, translation followed by angular velocity. Put $-h$ at i and $+h$ at j, omitting 0 and filling the rest with zeros. Write M for the resulting matrix. Nonpenetration gives the necessary first-order inequalities $Mu\ge0$.

The following integer checks use zero-based indexing. Each digit is one weight. Each row subset refers to the corresponding representative above, the first string of its class.

| Check | A | B |
| --- | --- | --- |
| Weights w | 110311210111110321011101310121203110 | 333133111133313311331373111717117331 |
| Rows of a minor | 0,1,3,4,5,6,7,9,10,11,13,15,16,17,19,21,24 | 0–13 inclusive,16,17,19,20 |
| Columns | All except 6 | All |
| Determinant | −1536 | 3072 |

In each case $w^\top M=0$. Every positive-weight row must annihilate u. For B all weights are positive and the minor forces $u=0$. A sequence of nearby distinct legal poses would contradict this. After fixing piece 0, divide all translations and rotation differences from identity by the largest of their norms and pass to a converging subsequence. At least one normalized component has norm one. Orthogonality makes the limiting rotation differences skew, giving angular velocities. Strictly negative normal separation at a face center would force interior overlap within its retained contact patch. Thus the nonzero limit must obey the inequalities. This proves isolation without assuming a differentiable departure.

For A let d translate 2 and 3 together along +x. The 28 positive-weight rows annihilate d, and each remaining row applied to d is 1. The minor forces the infinitesimal cone to be exactly the positive ray including zero. This also forces a finite initial segment of the pair split. If nearby legal poses depart from the line, subtract the pure pair translation with the same x displacement as piece 2. On this reference line the 28 selected contact patches still overlap over neighborhoods for sufficiently small shifts because relative motion is tangential or zero there. Normalize the nonzero residual as above, using contact points tending to the old centers. The limit satisfies these 28 inequalities with coordinate 6 zero, contradicting the minor. The other eight faces exclude a negative shift. This proves the initial coupling. It does not specify every later maneuver.

**A counterexample to stronger equivalence.** At a grid edge parallel to z, the transverse coordinates can both be half-integers. Any ball of radius strictly less than $1/2-b$ can travel along this line through the new target because two coordinate distances stay above b. Such a tunnel does not exist in the original full box. Introducing a probe, reusing an opening to pass a tool or counting continuous moves between arbitrary tilted poses can distinguish these objects. Preserving the stated puzzle leaves room to invent new missions.

## 5. Imperfect registration and finite-motion checks

### Approximate centers

The next estimate bounds final placement, independently of how it is reached. Suppose each part still contains a ball of radius $\rho=r-\epsilon$ at each ideal rigid center, and a candidate layout must be contained within the target expanded by $\eta$ in the coordinate maximum norm. Put $B=b+\eta$. Assume $B<1/2$ and $B<\rho\le\sqrt2 B$. Repeat the exterior argument with B. It implies

$$
d_1\le a=B-\sqrt{\rho^2-B^2}.
$$

Indeed the squared distance upper bound is at most $(B-d_1)_+^2+B^2$. If $a+\eta<1/2$ the nearest site must belong to the actual target. For False Twin take $a<(1-1/\sqrt2)/2$ and $\sqrt3 a<\rho$. Distinct pieces cannot round to the same site because the retained balls would overlap. Distinct centers in one part are at least one pitch apart and $2\sqrt3 a<1$. A unit step rounds to a unit step because a two-coordinate change would have length at least $\sqrt2(1-2a)>1$ before rounding. A change by two along one coordinate is likewise impossible.

Each occurrence of a local axis rounds to the same signed axis because $4a<1$. Orthogonal axes cannot round to the same axis up to sign because two rounded-equal vectors would differ by at most $4\sqrt3 a<\sqrt2$ after choosing signs. The resulting signed permutation differs from the original rotation by at most $6a<2$ in Frobenius norm. An improper one would differ by at least 2 because the relative orthogonal map would have eigenvalue −1. Consequently the rounded sites give an original proper cover. At 12 mm pitch with $b=1/3$ and $\epsilon=\eta=0.2/12$, the bound is under 0.717 mm per coordinate. This is a conditional test of fit against the shaped target. A rectangular tray alone does not supply the hypothesis.

### A thinner contact test for the locked grid

The original [finite cage certificate](cage_tolerance.md) assumed nearly whole cubes, which these cells lack. Here is a smaller sufficient set of retained solids for B at $b=1/3$. At each contacting face require a rectangular core on the material side, centered tangentially on the old face, spanning ±0.115 in both tangential coordinates and depths from 0.0005 to 0.20 inward. All such cores in a piece move rigidly together. The ideal R contains these cores because $\sqrt2(0.115)<1/6$ and its axial disk sections include the pad disk throughout these depths. F contains R.

Use the moving frame, displacement D, slope S and finite linear inequalities derived in [the cage note](cage_tolerance.md#reproducing-the-204-row-linear-program). Replace the sample offsets by ±0.060, the axial recession by $\delta=0.0005$, and the first-exit thresholds by $D_*=0.050$ and $S_*=0.010$. If the two transformed near faces reverse order, the same axial midpoint argument places each inverse point within $0.060+0.050=0.110<0.115$ of the tangential center per coordinate and at depth at most $2D_*+\delta=0.1005<0.20$. It is strictly inside both retained cores. Thus all 144 face inequalities still hold. The slope-square and summed cubic bounds are 0.0001 and 0.000008, and the sample right side is 0.001.

An in-memory run regenerated all 204 rows and tested the 240 signed objectives using the cage note’s integer residual procedure. Keeping its conservative residual coefficient 19 is valid since all variables still have magnitude below 0.19. With the same denominator $10^{15}$ the maximum D numerator was 21008304572000 and the maximum S numerator was 8245896108000. The resulting bounds 0.021008304572 and 0.008245896108 are strictly below the two thresholds. The first exit is therefore impossible from the collision-free registered B pose with these cores. This is a computational check using regenerated weights. There is no proof-assistant verification of this test.

At 12 mm pitch the permitted axial loss is only **0.006 mm** for that certificate. This is a mathematical robustness result. It should not be used as a printer tolerance recommendation. A trial at twice that loss with different thresholds did not certify a cage. Failure of a sufficient check gives no escape witness.

**Reproduction details.** Here are the required definitions so the smaller test can be reconstructed without a mesh. Use ordinary pitch coordinates, with box $[-2,2]^2\times[-1,1]$ and center of voxel v at $v+(1/2,1/2,1/2)-(2,2,1)$. Remove the common rotation given by the orthogonal polar factor of the sum of the four rotation matrices. Denote the resulting motions by $R_i x+t_i$. Their rotation sum is symmetric. For the kth normal $n=R_i e_k$ write

$$
q_{ik}=1/n_k-1,\quad s_{ikj}=-n_j/n_k\ (j\ne k),\quad
u_{ik}=n\cdot t_i/n_k,\qquad
f_{ik}(p)=u_{ik}+q_{ik}p_k+\sum_{j\ne k}s_{ikj}p_j.
$$

Subtract a common translation so that $\sum_i u_{ik}=0$. This is a linear solve whose matrix sums the four matrices of rows $n^\top/n_k$. It is strictly diagonally dominant up to first exit because $2S_*<1$. Let S be the largest absolute slope s and D the largest absolute f over all bodies, axes and box vertices. Affinity extends the latter bound to the box. The normal diagonals start positive and cannot vanish with bounded slopes. Unit length gives $0\le q\le S_*^2$. All normalized rotations stay within $\sqrt{3S_*^4+6S_*^2}<1$ of identity in Frobenius norm. Their average stays nonsingular, so the polar factor is continuous through a putative first exit.

For a shared face k of bodies i below j, sample p by offsetting the face center by all four tangential sign choices. On the line through p parallel to k, the transformed near plane of i lies at $p_k+f_{ik}(p)-\delta(1+q_{ik})$ and that of j at $p_k+f_{jk}(p)+\delta(1+q_{jk})$. At a world point y the kth inverse coordinate equals $y_k-f_{ik}(y)/(1+q_{ik})$. A midpoint of reversed planes stays in the box because its axial offset is at most $D_*+\delta$ and the face is internal. These identities justify the overlap test above.

The 48 unknowns are the three coefficients and constant of each f. Form $Cv\le h$ using the following rows, encoding an absolute bound or equality with both signs.

- Face tests $f_{ik}(p)-f_{jk}(p)-\delta(q_{ik}+q_{jk})\le2\delta$.
- Each q between zero and $S_*^2$.
- For each body and unordered axis pair k,j, $|s_{ikj}+s_{ijk}|\le S_*^2$ by orthogonality. The sum equals the product of the two slopes on the remaining axis.
- The three zero sums of u.
- For each unordered axis pair $|\sum_i(s_{ikj}-s_{ijk})|\le8S_*^3$. Symmetry of the rotation sum gives equality of the two sums when each slope is divided by its corresponding $1+q$. Removing eight denominators incurs this bound.

The objectives a are both signs of each f at each vertex and both signs of every slope. For each maximization obtain nonnegative dual candidate weights, here by negating the inequality marginals from minimizing $-a^\top v$ with all variables free. Scale C,h exactly by $F_0=10^6$ to integer $C',h'$. Round the weights times $G_0=10^7$ to nonnegative integers w. At a first exit $|v_j|\le0.19$ for every variable, since u is f at the origin and the slope and q bounds are smaller. Thus

$$
a^\top v\le
\frac{100w^\top h'+19\|F_0G_0a-(C')^\top w\|_1}{100F_0G_0}.
$$

The numerator is checked in integers, so exact optimality of a numerical solver is unnecessary. Different dual solutions can produce different valid upper bounds. An exit is excluded whenever both groups are bounded strictly below their thresholds. With these bounded displacements and slopes the translations remain bounded after removing the common motion, by diagonal dominance of each body's normal matrix. The raw weights were temporary. Reverification requires generating such weights again.

## 6. A low-support fabrication proposal

Start with F, $b=1/3$, pitch 12 mm, for an ideal 48 × 48 × 24 mm envelope. Each node has six 4 mm square pads. F can be constructed by intersecting the centered 12 mm cube with the 12 half-spaces $\pm x_i\pm x_j\le8$ mm for all unordered axis pairs and sign choices. Unite cells face-to-face and remove internal coincident faces. Keep the copies separate.

**Two flat builds make one rigid part.** Split only the intended bond between 120 and 121.

| Cluster | Cells | Bed orientation |
| --- | --- | --- |
| Foot | 000, 010, 020, 120, 001 | z upright. The four z=0 pads sit on the bed and 001 grows directly over 000. |
| Crown | 121, 131, 231 | Translate one pitch downward to put all three bottom pads on the bed. |

Each node starts on a flat pad. In F the nonvertical side facets facing the bed are inclined at 45°. The earliest square corners can extend by a layer height in each lateral direction together. Inspect the corner paths separately. Lower pads on different nodes start as islands on the bed and join higher up. R gives a gentler alternative at the corners. From the lower pole up to $|z|=b$ its cross-section is a disk of radius $L-|z|$ because z has greatest absolute coordinate there. Its lower profile expands at one horizontal unit per vertical unit. More generally the defining cone normals have vertical component at most $1/\sqrt2$ after normalization, except on the flat end pads.

Join the 120 top pad to the 121 bottom pad with their centers aligned and local axes unchanged. Use a temporary external alignment guide. The crown extends first in +y and then in +x. Keep bonding material inside the intended joint. Once rigid, the player has four indivisible parts. A detachable seam would make a different puzzle. Printing the whole part upright without the split puts 131 and 231 over empty space.

For a polygonal approximation to R, intersect the cube with planes of the form $\pm x_i+x_j\cos\theta+x_k\sin\theta\le L$, using the same equally spaced set of angles around every axis, with the number divisible by four. This produces a solid between R and F, keeps the required balls and patches, and preserves the False Twin proof by its three axis steps. The separate argument for isolated one-cell pieces would require checking the new directions.

Before a complete set, physically check pad adhesion, the 45° regions, seam strength, the face-to-face slide and clearance on one test pair. A small relief can improve sliding but may consume the entire finite cage margin. The geometry follows the orientation considerations in [Prusa’s design guidance](https://help.prusa3d.com/article/modeling-with-3d-printing-in-mind_164135). Neither support-free behavior nor measured fit is claimed.
