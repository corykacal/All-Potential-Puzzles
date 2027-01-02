# False Twin | A finite tolerance bound against arbitrary rigid motion

## What the bound certifies

The locked packing below cannot be disassembled by **any continuous combination of translations and rotations** of its four rigid pieces from the specified pose, provided each nominal unit voxel still contains its concentric axis-aligned cube of side 0.984 in its piece's reference frame. Contact is allowed. Interpenetration of these retained interiors is forbidden. The argument uses no confining box, friction, glue or fixed piece.

The guaranteed inward allowance per face is $\delta=0.008$ times the voxel pitch. At 20 mm pitch this permits 0.16 mm per face, or a combined 0.32 mm gap for two uniformly recessed neighboring faces. The assumption concerns an entire three-dimensional core in every voxel. A nominal slicer gap or an average measured dimension alone cannot establish it. At 12 mm pitch the allowance is 0.096 mm per face, which is a press fit on a filament printer, so the bound does not cover a freely sliding print of that size.

This is a **caging** result. Limited play inside the cage is allowed. By reversal of continuous rigid motions, a packing trapped this way is also inaccessible from separated pieces under the same assumptions. The locked arrangement is a decoy target for an assembly puzzle. It should not be advertised as a configuration the player can assemble normally.

Start from a collision-free pose. For hollow parts, the protected core must lie in the rigid collision envelope. An enclosed void can count only if the other pieces cannot enter it. This test makes no claim that a different packing of larger pieces remains assemblable. With 12 mm voxels the bound allows just 0.096 mm per face. The proposed 0.2 mm prototype inset and bed trim fall outside it.

## Identifying the packing and the comparison case

Each piece has voxel addresses $000,010,020,120,001,121,131,231$, with digits in x, y, z order. The two grids for each packing show piece labels, with x increasing rightward, y downward and z from the left grid to the right grid.

~~~text
Locked             Open
0111  0221         0112  0332
0122  1123         0133  1132
0032  1033         0023  1022
3332  3002         1223  1003
~~~

A separate exact-cover enumeration used the 24 determinant-positive signed coordinate permutations, integer translations that fit the box, and deduplication by occupied voxel set. It found 16 distinct placements and four unlabeled fixed-frame packings, forming two classes under box rotations. The cage proof needs only the locked grid above.

In the open grid, pieces 2 and 3 can translate together by four pitches in positive x. Along each row occupied by both pairs, every voxel of this pair has greater x than every voxel of the other pair. After this translation pieces 1 and 2 can each move away in positive z from their respective partners.

In the locked grid, along each coordinate axis one can find the cycle $0\to1\to2\to3\to0$ of positive-direction face adjacencies. At zero clearance a small translation preserves tangential overlap, so each cycle forces equality of that axis's translations. This elementary argument leaves rotations and positive gaps open. The following proof handles both through finite inequalities.

## A moving reference frame for the whole assembly

Place the nominal packing in $B=[-2,2]\times[-2,2]\times[-1,1]$. The voxel of integer address v has center $v+(1/2,1/2,1/2)-(2,2,1)$. Use indices $i=0,1,2,3$ for bodies and $k,\ell,m$ for coordinate axes.

Let the actual rigid motions be $x\mapsto\widehat R_i x+\widehat t_i$ from these common reference coordinates. All start at identity. Remove a common rotation Q by taking the orthogonal polar factor of $M=\sum_i\widehat R_i$. As long as M is nonsingular with positive determinant, $Q=M(M^\top M)^{-1/2}$ varies continuously and $\sum_iR_i=Q^\top M$ is symmetric for $R_i=Q^\top\widehat R_i$. The translated coordinates will be $t_i=Q^\top\widehat t_i-b$, where b is chosen below.

For the unit normal $n=R_i e_k$ assume $n_k>0$ near the starting pose and define

$$
q_{ik}=1/n_k-1,\qquad
s_{ik\ell}=-n_\ell/n_k\quad(\ell\ne k),\qquad
u_{ik}=n\cdot t_i/n_k .
$$

Let $G_i$ have kth row $n^\top/n_k$. Its diagonal is 1 and the other entries are $-s_{ik\ell}$. Choose b by solving

$$
\left(\sum_i G_i\right)b=\sum_i G_i Q^\top \widehat t_i.
$$

This makes $\sum_i u_{ik}=0$ for each k. Define the affine function

$$
f_{ik}(x)=u_{ik}+q_{ik}x_k+\sum_{\ell\ne k}s_{ik\ell}x_\ell .
$$

It has two exact geometric interpretations.

1. At given tangential coordinates, the transformed original plane $x_k=\xi$ lies at axial coordinate $\xi+f_{ik}(x)$, with $x_k=\xi$ in the evaluation.
2. At a world point y in the moving reference frame, its inverse body coordinate satisfies

$$
\big[R_i^\top(y-t_i)\big]_k=y_k-\frac{f_{ik}(y)}{1+q_{ik}} .
$$

No small-angle approximation has been made.

## First-exit bounds and regularity of the reference frame

Write

$$
S=\max_{i,k,\ell\ne k}|s_{ik\ell}|,\qquad
D=\max_{i,k,x\in B}|f_{ik}(x)|,\qquad
S_*=0.055,\quad D_*=0.190.
$$

Both start at zero. Suppose the motion reaches either threshold for the first time. Up to and including this point the inequalities $S\le S_*$ and $D\le D_*$ hold. Exact rotation identities give linear bounds on the variables within this region.

- Unit normal length gives $q_{ik}=\sqrt{1+\sum_{\ell\ne k}s_{ik\ell}^2}-1$, so $0\le q_{ik}\le S_*^2$.
- Orthogonality gives $s_{ik\ell}+s_{i\ell k}=s_{ikm}s_{i\ell m}$ for the remaining axis m. Its absolute value is at most $S_*^2$.
- Symmetry of $\sum_iR_i$ gives $\sum_i s_{ik\ell}/(1+q_{ik})=\sum_i s_{i\ell k}/(1+q_{i\ell})$. Dropping the denominators changes each of the eight terms by at most $S_*^3$. Hence $\left|\sum_i(s_{ik\ell}-s_{i\ell k})\right|\le 8S_*^3$.

There is no hidden singularity before this first exit. Each positive diagonal entry of $R_i$ is at least $1/(1+S_*^2)$. A diagonal sign change would first force unbounded slopes because the column is a unit vector. Also

$$
\|R_i-I\|_F\le\sqrt{3S_*^4+6S_*^2}<0.135.
$$

Thus the moving-frame average rotation matrix stays within operator norm 0.135 of identity, keeping M uniformly nonsingular. The matrix $\sum_iG_i$ is strictly diagonally dominant because $2S_*<1$. These bounds allow the moving frame to continue through any putative earlier endpoint.

## Nonpenetration at the inset face samples

For each pair of face-adjacent voxels belonging to different bodies, call the lower body i and the upper body j along their shared positive axis k. Let c be the nominal face center and $\xi=c_k$. Choose four points p on this face by adding all combinations of $\pm0.30$ on the two tangential axes. Each point lies 0.20 from the nearest edges.

On the axial line through p the transformed upper face of the lower retained cube and lower face of the upper retained cube lie respectively at

$$
L=\xi+f_{ik}(p)-\delta(1+q_{ik}),\qquad
U=\xi+f_{jk}(p)+\delta(1+q_{jk}).
$$

If $L>U$, let y lie on that line at the midpoint of L and U. Evaluating the two displaced planes at $p\mp\delta e_k$ shows $|y_k-\xi|\le D_*+\delta=0.198$. This keeps y in B since every shared plane is internal. Each inverse coordinate differs from the corresponding world coordinate by at most $D_*$. Thus both inverse tangential coordinates differ from the voxel center by at most $0.30+0.19=0.49<0.492$. In the axial direction each inverse point lies strictly beyond its near face by the reversed ordering and positive normals. Its distance from the original shared plane is at most $2D_*+\delta=0.388<1-\delta$, so it has not reached the opposite face. The midpoint is strictly inside both retained cubes, a contradiction.

Every such sample therefore satisfies the necessary linear inequality

$$
f_{ik}(p)-f_{jk}(p)-\delta(q_{ik}+q_{jk})\le 2\delta.
$$

This step is what turns a local contact calculation into a finite-motion argument. Samples are tested on world-space axial lines. Tracking the same material point on two independently rotating faces would not give this implication.

## Reproducing the 204-row linear program

The following specification reconstructs the calculation without a mesh or external puzzle data. All decimal input constants are exact terminating rationals.

Use a vector v of 48 unrestricted real variables. In order of body i and then axis k, use four entries consisting of the x, y, z coefficients of $f_{ik}$ followed by its constant $u_{ik}$. The kth coefficient is $q_{ik}$. The other two are slopes. Build $Cv\le b_{\rm LP}$ by the table below. Encode each absolute bound with both signs and each equality with both weak inequalities.

| Constraints | Number of rows |
| --- | ---: |
| Four samples per shared face of unlike labels, 14 x faces, 14 y faces and 8 z faces | 144 |
| Lower and upper bounds on the twelve q variables | 24 |
| Bounds on the sums of opposed slopes for each body and unordered axis pair | 24 |
| Zero sums of the four translations u along each axis | 6 |
| Bounds on summed slope differences for each unordered axis pair | 6 |
| Total | 204 |

For the sample rows iterate voxel addresses in lexicographic x, y, z order. For each address inspect only the three positive neighbors, in x, y, z order. Ignore an out-of-box neighbor or the same label. For the other two axes in ascending order take offset pairs in lexicographic order from $\{-0.30,+0.30\}^2$. Append the q bounds and opposed-slope bounds body by body, then the final two groups. For paired signs use minus before plus. The bounds are $S_*^2=0.003025$ and $8S_*^3=0.001331$. The sample right side is $2\delta=0.016$.

Maximize these 240 linear objectives separately over the same matrix.

- For D use both signs of $f_{ik}(x)$ at the eight vertices of B for all four bodies and three axes. Affine extrema on the box occur at vertices. This gives 192 objectives.
- For S use both signs of each of the 24 slopes. This gives 48 objectives.

The objective rows a are integer vectors. The program does not need extra rows limiting D or S. The assumed first-exit bounds are used for the geometric implications and for the residual check below.

## Exact verification of numerical dual candidates

For each maximization of $a^\top v$ obtain nonnegative dual weights. In the research run SciPy's HiGHS solver minimized $-a^\top v$ with all variables free. Negating the returned inequality marginals gave candidate weights. Floating-point optimality need not be trusted. The decisive test uses only integer sums and products.

1. Take $F=10^6$ and $G=10^7$. Construct integer $C'=FC$ and $b'=Fb_{\rm LP}$ exactly from the rational inputs.
2. Round G times each candidate weight to the nearest integer and replace any negative result with zero. Denote this integer vector by w.
3. Compute $z=FGa-(C')^\top w$ and

$$
N=100\,w^\top b'+19\sum_j|z_j|.
$$

4. Check $N<19FG$ for every D objective and $2N<11FG$ for every S objective. Use integer arithmetic with enough range for the intermediate products.

Indeed, at a first exit every component of v has absolute value at most 0.19. This follows from $|u_{ik}|=|f_{ik}(0)|\le D_*$ and the smaller bounds on q and s. Nonnegative w and the linear constraints then give

$$
a^\top v\le \frac{N}{100FG}.
$$

The residual term pays for any rounding or imperfect dual feasibility. The reported research run produced the following maxima.

| Objective group | Largest N | Certified upper bound with denominator $10^{15}$ | First-exit threshold |
| --- | ---: | ---: | ---: |
| D | 172435354335000 | 0.172435354335 | 0.190 |
| S | 52281555061000 | 0.052281555061 | 0.055 |

The 240 raw dual vectors were transient. Reproducing the audit requires regenerating weights and checking the integer inequalities above. Another solver or row order can yield different acceptable weights and slightly different bounds. The two strict threshold tests decide success. This note gives the reproduction recipe and results, with no claim of a Lean-checked certificate.

## Why the finite bound excludes an escape

At a first exit the inequalities force both D and S strictly below their respective thresholds. This is impossible. Thus the entire reachable component from the designated packing stays in the bounded neighborhood after a common rigid motion is removed. In particular $G_i t_i=u_i$ implies $\|t_i\|_\infty\le D_* /(1-2S_*)$ by diagonal dominance. Pieces cannot move arbitrarily far apart. The proof allows any number of pieces to rotate and translate simultaneously.

The same reasoning applies from any collision-free initial pose already strictly inside the stated neighborhood with the same consistent choice of moving frame. An arbitrary misassembled starting pose requires its own check.

## Reuse and limits

For another assembly choose a bounding box, identify the retained solids, choose inset samples and prove the midpoint overlap implication. Select trial bounds on displacement and slope. Make sure the moving frame stays regular, then test whether all dual bounds are strictly smaller than the trials. A failed certificate is inconclusive. It can indicate conservative bounds, an overlooked mode of motion or a genuinely removable piece.

The numerical allowance here is sufficient and has not been optimized. Deformation, broken joints, small-scale chamfers that cut into the guaranteed cores, missing material, anisotropic shrinkage and measurement error require separate checks. A loose set of shrunken voxels would not be the same mechanism. The retained cores of each piece must move together rigidly.

Related work on contact constraints and assembly design includes [Design and Structural Optimization of Topological Interlocking Assemblies](https://sutd-cgl.github.io/supp/Publication/papers/2019-SIGAsia-TopoInterlock.pdf) and [Computational Design of High-level Interlocking Puzzles](https://sutd-cgl.github.io/supp/Publication/papers/2022-SIGGRAPH-High-LevelPuzzle.pdf). The specific moving-frame argument, dimensions and numerical checks here concern the False Twin grid above.
