# Seven or Nine

Set three dials, latch them, and slide three markers down three cylindrical sleeves. Each marker must start and end inside its own pair of colored windows. A straight stroke is always possible, whatever the dial settings. Turn one window drive backward and **the number of connected families of shortest plays changes from seven to nine**.

Removing any one sleeve hides this difference. So does measuring the minimum travel for every possible setting of the dials. Allowing longer paths through the sleeves leaves the distinction intact. Opening just one window all the way around the sleeve erases it.

The point of the puzzle is to change one complete solution into another continuously. The dial settings may vary **between** plays. They must stay latched **during** each play. A solution includes the settings, both actual landing positions and the entire intervening motion. Small clearance can change what players can do at a common visible station. Whether an adjustment is recorded, charged, timed or ignored matters.

## Play on a cylinder

Use turns modulo one. Put a straight reference stripe down each sleeve at angle zero. Set the three dials to $x_1,x_2,x_3$. The windows lie at the two ends of a sleeve and include positions up to **0.26 turns on either side** of a center mark. Each colored arc spans 187.2 degrees. These are deliberately broad allowed sectors.

| Sleeve | Start center | Finish center |
|---|---:|---:|
| 1 | $2x_1$ | $x_2$ |
| 2 | $2x_2$ | $x_3$ |
| 3 | $2s x_3$ | $x_1$ |

Use $s=1$ for Seven and $s=-1$ for Nine. A marker is free to turn or backtrack along its sleeve. Its cost is the distance traced by its center. Allow 40 mm of axial travel and an inner running circumference of 60 mm. The three starts and finishes are marked stages. Each sleeve is used once. Count just the sum of the three tracer lengths.

Two sectors always intersect since their half-widths sum to 0.52 turns. Even the most opposed centers have a common bearing with 0.01 turn to spare on either side. Thus all settings admit three straight strokes totaling **120 mm**, the axial lower bound.

**Challenge on Seven.** Begin at the zero dials with all three markers moving straight down the reference stripes. Try to deform this into the centered straight solution at

$$
(x_1,x_2,x_3)=(1,2,4)/7.
$$

At the target the markers follow bearings $2/7,4/7,1/7$. Change the settings and the stroke curves by arbitrarily small continuous increments. Keep every intermediate play legal. Try the same task with any sleeve removed.

**Answer.** With all three sleeves it is impossible at any finite travel allowance. With any one deleted the change is possible using only straight strokes. On Nine the analogous second setting is $(1,2,4)/9$.

**Try the easier version first.** Let $N=7$ or 9, with $s=1$ or $-1$ respectively. Slowly increase $t$ from zero to one. Multiply the following three dial readings by $t/N$ and wrap each around the scale. Negative readings turn backward. At each setting use the center bearing for both ends of each remaining sleeve.

| Sleeve omitted | Dial 1 | Dial 2 | Dial 3 |
|---|---:|---:|---:|
| 1 | $8s$ | 2 | 4 |
| 2 | $8s$ | $16s$ | 4 |
| 3 | 1 | 2 | 4 |

The retained centers agree throughout. The final readings are identical in all three rows since $8s\equiv1\pmod N$. The obstruction appears only when the missing sleeve has to agree throughout the same change.

## The integer that a small adjustment cannot change

For sleeve $i$ write $D_i$ for unwrapped angular displacement, including all turns. Let $\alpha_i$ and $\beta_i$ be the actual signed start and finish offsets from the window centers. They belong to $[-0.26,0.26]$ and are uniquely determined by the positions, even across the reference stripe. Temporarily lift each dial reading to a real number. Write

$$
M_s=\begin{pmatrix}-2&1&0\\0&-2&1\\1&0&-2s\end{pmatrix},
\qquad z=D-M_s x-\beta+\alpha .
$$

The entries of $z$ are integers. Along a continuous family one can lift the dials continuously, and lifting a marker path gives $D_i$ continuously. Hence $z$ stays fixed in these lifts. Choosing other initial dial lifts adds a vector of $M_s\mathbb Z^3$. In particular

$$
\kappa=4s z_1+2s z_2+z_3 \pmod{|8s-1|}
$$

is intrinsic since $(4s,2s,1)M_s=(1-8s,0,0)$. The two challenge solutions give residues 0 and $s$ respectively. Multiples of the second dial setting give all residues. The next proof shows that equal residues suffice for a continuous deformation, even under a fixed common travel cap.

## A classification at every travel budget

Use $r$ sleeves and $k$ latched dials $x\in\mathbb T^k$, where $\mathbb T=\mathbb R/\mathbb Z$. Each window center is an integer linear combination of dial phases plus a constant. Write the **finish minus start** center phases as $Mx+b$ modulo one for an integer $r\times k$ matrix $M$ and a real vector $b$. Allow independent closed offset intervals for the two ends of each sleeve, each interval shorter than one full turn. Singletons are allowed. Write $E$ for their product in $(\alpha,\beta)$.

Sleeve $i$ has axial length $L_i>0$. Its tracer center lies in a closed cylindrical shell of inner radius $R_i>0$ and arbitrary finite outer radius at least $R_i$. Endpoint windows specify angles and allow all radii in that interval. Let $C_i=2\pi R_i$. There are no other obstacles in the shell. Use continuous paths on fixed compact time intervals with the uniform topology. Pauses are legal. Define

$$
\Phi(D)=\sum_i\sqrt{L_i^2+C_i^2D_i^2}.
$$

**Theorem.** For travel at most $B$, take one representative $z$ per class in $\mathbb Z^r/M\mathbb Z^k$. Keep the class exactly when the following convex set is nonempty.

$$
P_z(B)=\left\{(D,\alpha,\beta):(\alpha,\beta)\in E,\quad
D-b-\beta+\alpha-z\in M\mathbb R^k,\quad \Phi(D)\le B\right\}.
$$

If $p=\operatorname{rank}M$, each retained class gives **one component** of homotopy type $\mathbb T^{k-p}$. The zero-dimensional torus is a point. Only finitely many classes occur at a finite budget. Every component persists without merging as the cap increases, and the inclusions on old components are homotopy equivalences. The first cap at which a class occurs is the minimum of $\Phi$ on its affine slice with the error intervals. This also classifies shortest paths by taking the least feasible cap.

### Proof using actual stroke curves

1. **Remove radial play.** Interpolate each radius $\rho$ toward $R_i$ while fixing angle and axial height. This deformation preserves the sectors. It never increases Euclidean length. Indeed squared transverse distance between two points is $(\rho-\sigma)^2+2\rho\sigma(1-\cos\theta)$ at angular separation $\theta$ in radians. Both terms weakly decrease. Sum over any partition and take the supremum. This step requires that the endpoints are free to slide radially.
2. **Unroll the inner cylinder.** On its covering strip lift angle in turns and multiply by $C_i$. Each lifted path has the same length as the physical path by local isometry. Interpolate pointwise to the straight segment between its actual lifted endpoints, parameterized at constant speed. The strip is convex, and the triangle inequality bounds the interpolated length by the same interpolation of lengths. Changing a lift translates the whole construction by a deck translation, so this is a continuous deformation on physical paths. It fixes every already straight lifted path. The resulting helix has length $\sqrt{L_i^2+C_i^2D_i^2}$. The same two steps preserve any per-sleeve upper speed limits.
3. **Read the remaining data.** A straight lifted path after projection is uniquely specified by its start bearing and real displacement $D_i$. Hence the reduced space consists of the dials, offsets and displacements with $D-Mx-b-\beta+\alpha$ integral in any real dial lifts. The offsets are unique on proper arcs. The integral class is locally constant. For a fixed representative $z$, choose real lifts of the dials making that integer vector exactly $z$. Their only remaining ambiguity is the lattice $\ker M\cap\mathbb Z^k$.
4. **Separate the continuous freedom.** Fix a linear right inverse of $M$ on its real image. Applying it to $D-b-\beta+\alpha-z$ chooses one solution in real dial coordinates. Subtract it from any other. This identifies the reduced piece homeomorphically with
   $$
   P_z(B)\times\bigl(\ker M/(\ker M\cap\mathbb Z^k)\bigr).
   $$
   Local lifts make the inverse continuous. A rational basis of the kernel gives the indicated torus dimension. Each nonempty $P_z(B)$ is convex and compact. A fixed feasible point contracts this factor for every larger cap as well. To see finiteness choose dial lifts in $[0,1]^k$. The offsets and $D$ are bounded at finite cost, so only finitely many integer vectors can occur.

The [circular control theorem](../universal/universal_interfaces.md#a-calculation-for-circular-controls) already gives the quotient and torus dimension for unpriced station paths. The discrete part is also familiar from intersections of tori, for example [De Concini and Procesi, *On the geometry of toric arrangements*, §§2–3](https://arxiv.org/pdf/math/0505351#page=7). The added information here is a convex cost test on **unwrapped motion** within each class, including free endpoint positions, physical thickness and actual time bounds. The [rotor experiment](../travel/rotor_interface.md#the-exact-path-test) instead asks whether an entire prescribed visible hand motion lifts.

### Why erasing even one sleeve hides the answer

For $n\ge2$ use a cycle with rows $x_{i+1}-2s_i x_i$, where $s_i\in\{-1,1\}$ and indices wrap around. The absolute determinant is

$$
\left|1-2^n\prod_i s_i\right|.
$$

The diagonal and cyclic permutation are the only contributing terms. The integer quotient is cyclic. In the quotient the column relations express the previous basis element as $2s_i$ times the current one. Thus one class generates it, and the determinant gives its order. Since the real matrix is onto, every class admits $D=0$ and any allowed offsets, including zero. At **every** cap at least $\sum_i L_i$ the full machine therefore has $2^n-1$ or $2^n+1$ contractible components. For $n=3$ the residue above is complete.

Any proper subset of $j$ rows consists of directed chains and isolated vertices. Select the columns at the heads of the retained edges and order along the chains. The resulting triangular minor has diagonal ones, so the integer image is all of $\mathbb Z^j$. Every such experiment has a single component of type $\mathbb T^{n-j}$, retaining all $n$ dials. For centered straight plays one can also turn the first dial in each chain and propagate the required angles forward to exhibit a path directly.

Each isolated comparison has coprime gear counts. The information resides in retaining the **same latched dials across comparisons**. The [one-pair tolerance calculation](interface_prior.md#a-comparison-with-forward-winding) studies a bound on the mismatch between nominal outputs. Here the two actual landing angles and the continuous path between them remain part of the play. Even if every nominal pair passes, forgetting these data can lose whole components.

## A band with genuine slow motion

With independent durations $T_i$ and maximum speeds $v_i$, add

$$
L_i^2+C_i^2D_i^2\le(v_iT_i)^2
$$

to each slice. Necessity follows from the speed bound. Constant-speed helices attain it, and the preceding interpolation preserves the bound on every subinterval. A stroke that can be arbitrarily slow without a deadline therefore has a different interface from one required to fit into a brief pause.

For one fixed dial setting with start and finish centers separated by $d$ turns and half-widths $a,b$, a crossing in winding class $j$ needs at least

$$
\sqrt{L^2+C^2\bigl(|d+j|-a-b\bigr)_+^2},
\qquad (x)_+=\max(0,x).
$$

Each affordable $j$ contributes a contractible component. For $L=40$, $C=60$, $d=1/2$ and $a=b=1/12$, the first two classes cost $\sqrt{2000}$ mm and the next two $\sqrt{8000}$ mm. At 10 mm/s, five seconds allows two classes and nine seconds allows four. If the visible station charge ignores the entire adjustment and there is no time bound, every winding occurs. The winding count survives in the topology even at zero price.

**A related case where extra budget creates new solutions.** Use two sleeves with opposite rows $(-2,3)$ and $(2,-3)$, no offsets to the centers, half-width 0.26 and the same 40 and 60 mm dimensions. The quotient label is $h=z_1+z_2\in\mathbb Z$. The smallest required absolute sum of displacements is $(|h|-1.04)_+$. Split it equally between the sleeves. Convexity proves this is best, and all needed offsets and dial differences are available. The birth cost of component $h$ is

$$
2\sqrt{40^2+60^2\left((|h|-1.04)_+/2\right)^2}.
$$

Each component has the type of a circle. Three circles are already present at 80 mm. Two more appear between 98 and 99 mm. This is an exact change in the near-optimal space while the minimum stays fixed.

## How much error changes the result?

**Proper windows.** The cycle count survives independent changes of widths and center offsets while each window is a proper arc. All classes still admit a straight solution at some dial setting by surjectivity. For **every** setting to pass the axial minimum, the sum of half-widths in each comparison must be at least half a turn. The opposing centers give necessity. Thus reducing both 0.26 half-widths by 0.01 preserves the universal straight play with endpoint contact allowed.

**Different drive profiles.** If every occurrence of dial $i$ reads the same orientation-preserving reparameterization of that dial, this is a homeomorphic change of variables. A wider sufficient condition allows each occurrence to have its own profile. Suppose the start angle is a smooth lift $f_i(x_i)$ of degree $2s_i$ and the finish angle a smooth lift $g_{i+1}(x_{i+1})$ of degree one. Assume

$$
\prod_i\min |f_i'|>\prod_i\max |g_i'|.
$$

The map of all phase differences has nonsingular derivative everywhere by the two-term determinant calculation. A local diffeomorphism of the compact connected torus onto itself is a finite covering. Its lift on universal covers is a homeomorphism of Euclidean spaces, equivariant with the same integer matrix $M$. Use that inverse instead of the linear inverse in the proof. Every full-cycle component count and budget threshold above for the full-rank cycle is unchanged. The proper-subset statement also holds when each $g_i$ is an orientation-preserving diffeomorphism, by solving along each chain from its first dial.

**Full release.** When a window includes the entire rim and its offset is no longer distinguished, the uniqueness of that offset fails. With only one end released, a sleeve can contract its angular displacement to zero about the constrained end and then center that end. This frees the equation for that row without raising cost. A single release in the cycle therefore leaves one circle up to homotopy. Releasing both ends of the same sleeve also leaves its freely chosen common bearing, an extra circle. A guide that counts mechanical turns even after visual release uses another rule. The abrupt change explains why tiny gaps in angular coverage must be checked.

**Fabrication boundary.** A first fixture can use one clear tube repeatedly, two movable end bands and one axial slider carrying a narrow turning marker. Copy the start and finish markings from the latched dials at each stage. A 60 mm circumference can be laid out on a 60 by 40 mm paper wrap. Proper-sector masks can be ink on flat-backed split rings. For the Seven or Nine challenge only the straight marked strokes need be measured. A hard gate extending down the sleeve could obstruct paths that the endpoint test accepts. Pre-roll every mask before play and check that its bearing can be read across the seam. A motorized or geared version needs independent tests of slip, axis tilt, coupled backlash, registration and torque. [Han et al.](https://www.mdpi.com/1099-4300/23/7/834) measured coupled radial and tooth-clearance effects in a physical gear system. An independent interval of allowed angles is a rule for this prototype, not a universal model of gear dynamics.

## From a finite dock to a continuous landing

Consider the [two-color handoff](../universal/universal_interfaces.md#what-a-shortest-path-algorithm-can-forget). Reaching red or blue costs 1 or 3, and leaving red or blue costs 4 or 1. Retain both road choices as discrete labels. Frozen matching costs 4. Replace the two isolated poses by the ends of a slide of length $w>0$. Charge $\lambda\ge0$ per unit of slide travel and allow speed at most $v$ over an adjustment interval of duration $T$.

* If $vT<w$, the optimum stays 4.
* If $vT\ge w$, the optimum becomes $\min(4,2+\lambda w)$. At $\lambda w=2$ both choices survive. The four road pairs enter the travel sublevels at 4, 5, $2+\lambda w$ and $7+\lambda w$, with the last two requiring enough time to cross.

Each permitted pair contributes one contractible component by linear interpolation of the slide motion to constant speed. With unlimited waiting, any positive speed opens the cheaper option when $\lambda w<2$. As the physical separation tends to zero through positive values, the optimum can approach 2 while the two isolated states would still give 4. The extra connection changes feasibility.

### A general rule for curved landing regions

For one marked handoff take a compact connected length space $Q$ of possible adjustment poses, locally CAT(0) in its intrinsic metric. Locally its geodesic triangles are no thicker than Euclidean comparison triangles. Let $A,B$ be nonempty compact, path connected, locally path connected landing sets. Require the connected components of their preimages in the universal cover to be closed and convex. The landing positions are free within their respective sets. There is no latch coupling them or extra choice attached to either position. The shared dial theorem handles particular couplings that violate this assumption.

Write $\widetilde Q$ for the universal cover, $G$ for its deck group, and choose components $A',B'$ of the two preimages. Deck transformations preserve projection onto the physical mechanism. Consider a pair of components up to **simultaneous** deck transformation. Define

$$
d_*=\operatorname{dist}_{\widetilde Q}(A',B'),\qquad
H=\operatorname{Stab}(A')\cap\operatorname{Stab}(B').
$$

For adjustment length at most $c$ and speed at most $v$ on duration $T>0$, take $b=\min(c,vT)$. Omit the speed term if absent. For every finite $b$ the following statements hold.

1. There is exactly one path component for each such pair orbit with $d_*\le b$. There are finitely many.
2. That component strongly deformation retracts onto the constant-speed shortest adjustments for its orbit. They form the quotient
   $$
   \{(a,b')\in A'\times B':d(a,b')=d_*\}/H .
   $$
   This space has contractible universal cover with fundamental group $H$. A point portal at either end makes the component contractible.
3. A previously admitted component retains its homotopy type as the cap increases. Near-optimal paths can add new components but cannot connect old ones under these hypotheses.

**Proof.** The [Cartan–Hadamard theorem, Bridson and Haefliger II.4.1](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=217) makes $\widetilde Q$ a complete CAT(0) space. Lift a path. Its endpoints specify a pair orbit independent of the lift. This is locally constant in the uniform topology by covering-space path lifting and local path connectedness of the landing sets. For fixed lifted components, lifts of a given path with endpoints in those components differ exactly by $H$.

Interpolate each lifted path pointwise along unique geodesics to the constant-speed geodesic between its actual endpoints. By [convexity of distance, II.2.2](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=199), every partition sum is bounded by the interpolation of the two partition sums. Thus length and the speed bound are preserved as inequalities. The construction is continuous and equivariant. The remaining data are endpoint pairs at distance at most $b$ modulo $H$.

The infimum $d_*$ is attained. Project a minimizing sequence of constant-speed geodesics to $Q$. The speeds are bounded and $Q$ compact, so a subsequence converges uniformly. Its limit has the same orbit label and no greater length than the infimum by lower semicontinuity. Lift it back and straighten it. Likewise all labels admitted up to $b$ occur among the compact family of paths of Lipschitz constant at most $b/T$ with the specified endpoint sets. A locally constant labeling on this compact family has finite image.

The allowed pair set and the minimizing pair set are closed convex subsets of the CAT(0) product $A'\times B'$ with its Euclidean product metric. The [nearest-point projection, II.2.4](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=200) onto the minimizing set commutes with $H$ by uniqueness. Interpolate both lifted endpoints toward this projection and use their constant-speed geodesic throughout. Convexity preserves the cap. This gives the claimed strong deformation retraction. The action of $H$ on the convex set of minimizing pairs is free and properly discontinuous since it is the restriction of a deck action. The quotient description follows.

Two rims of a flat cylinder illustrate all three possibilities. With both bearings fixed, each affordable winding gives one contractible component. Releasing one bearing gives one contractible component, since the full lifted rim is a single line and the point stabilizer is trivial. Releasing both gives one circle up to homotopy, since both lines are stabilized by every integer translation.

### A vanishing obstacle and arbitrarily many near-optimal classes

Use a slider whose center moves in the flat region $r\le\|x\|\le R$ between opposite marked points on the outer rim. The inner radius $r$ includes the finite probe radius. For $0<r<R$ this compact annulus is locally CAT(0). Small sectors are closed Jordan domains with rectifiable boundaries. [Bishop's intrinsic metric theorem](https://arxiv.org/abs/math/0512622) makes each such sector CAT(0), and sufficiently small neighborhoods away from its artificial cuts have the same distances as in the whole annulus.

For an angular displacement of magnitude $(2j+1)\pi$, $j\ge0$, the minimum length is

$$
L_j=2\sqrt{R^2-r^2}+r\left((2j+1)\pi-2\arccos(r/R)\right).
$$

Use two tangent segments joined by the appropriate arc of the inner circle. For a lower bound lift the polar angle, reversing orientation if necessary. Split at its first occurrence of $\arccos(r/R)$ and a later occurrence of $(2j+1)\pi-\arccos(r/R)$. The distance from each marked end to the corresponding ray is at least $\sqrt{R^2-r^2}$. In the middle, angular variation alone costs at least $r$ times the angular difference. The tangent construction attains all three bounds.

Thus within excess $\delta\ge0$ over the optimum there are exactly

$$
2\left(1+\left\lfloor\frac{\delta}{2\pi r}\right\rfloor\right)
$$

contractible components counting both directions. For fixed positive $\delta$ this diverges as the obstacle shrinks, whereas $L_0$ tends to the straight-line value $2R$. At $r=0$ the closed disk has just one contractible component at every feasible cap. This limit concerns center-space obstacles. A fixed positive-radius probe cannot realize arbitrarily small effective $r$ around a retained solid post.

## Prior work and checks

[Hershberger and Snoeyink](https://ics-archive.science.uu.nl/research/techreps/repo/CS-1990/1990-37.pdf#page=3) use universal covers for shortest paths in a given homotopy class. [Vlamis and Yarmola, §4](https://arxiv.org/pdf/1504.00649#page=12) index shortest perpendicular arcs between lifted hyperbolic boundary components by double cosets. The pair-orbit notation above is the corresponding group construction, with stabilizers retained. [Ghrist and Peterson, Theorem 4.4](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf) establish nonpositive curvature for their state complexes. [Ghrist and LaValle, Theorems 5.4–5.5](https://lavalle.pl/papers/GhrLav06.pdf) classify locally Pareto-optimal path families and show finiteness of the global classes for cylindrical coordination spaces. The present calculations concern all paths below a length and speed bound with specified terminal freedoms. General puzzle spaces need not have nonpositive curvature. No historical priority is assumed.

Run `python -B lab/test_interface_play.py` for [five finite checks](../../lab/test_interface_play.py). For three dials an independent count clips the lifted inequalities to a cube, computes intersections of triples of bounding planes by integer arithmetic and glues the opposite faces. For each fixed integer lift the allowed dial region is convex. The remaining offset and displacement choices above it are given by linear interval constraints, so the same gluing computes connectivity of these cells. This checks all subsets of both boards at zero extra turn and again with up to 0.20 extra turn **per sleeve**. The tests also check integer minors for every sign pattern through seven dials, the common straight travel on a 100-tick grid, the marked residue examples and the reverse-pair budget changes. They do not test gears, axial retention, human control or whether a player can perceive an arbitrarily small angular difference.
