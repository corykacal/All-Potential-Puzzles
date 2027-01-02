# Which puzzles survive loose joints?

The [automatic mechanism](../spaces/face_mechanism.md) gives one pose for every cam pin and lever once the handles are fixed. What happens when a pin actually has room to move inside its slot?

* **Positive running clearance can preserve the whole solution space.** In a stated family of widened grooves and slots, every hidden pose can move continuously to a canonical pose without moving any handle or tightening any terminal stop. The [station atlas](../spaces/face_atlas.md) retains the homotopy type of the full configuration space and of every shortest station transfer.
* **Unequal travel can appear even with identical clearances.** A fixed padding peg breaks a symmetry. With 0.05 mm of radial play, a seven-handle example loses an entire component of its shortest paths. A matched dummy follower restores the tie.
* **Forbidding contact is a separate change.** Direct station transfers still have shortest paths. A route needing an extra connector can instead have an infimum that no path attains.

These results concern continuous kinematic motion and summed visible handle travel. The calculations below use the actual round-pin and swept-slot inequalities. Straight guide axes, planar retention of levers, a tree of one-sided output constraints and clear space around the working contacts remain hypotheses. No hardware measurements or tests of friction, elastic bending, back-driving or access by hand are assumed.

## 1. Where the prior results stop

[Joskowicz and Sacks, *Robust Kinematic Design of Planar Assemblies*, pp. 5–7](https://www.cs.purdue.edu/cgvlab/www/resources/papers/Joskowicz-Computer_aided_mechanical_design-2004-Robust_kinematic_design_of_planar_assemblies.pdf#page=6) analyze ranges of possible contacts as dimensions vary. They distinguish output variation from changes in contact relations such as jamming. Here a second question arises even for one fixed set of manufactured dimensions. Can **all the possible positions inside a running fit** be continuously reconciled, including during a shortest play?

[Tian et al., *Assemble Them All*](https://assembly.csail.mit.edu/) plan disassembly paths with physics-based search. Their [implementation details on mesh refinement](https://www.research.autodesk.com/app/uploads/2023/03/Physics_Based_Assembly_Planning___SIGGRAPH_Asia_2022.pdf_recKMlEKGyaWO0AsD.pdf#page=12) explain a limitation of point-based contact detection at edge crossings. [Chen et al., *Computational Design of High-level Interlocking Puzzles*](https://sutd-cgl.github.io/supp/Publication/papers/2022-SIGGRAPH-High-LevelPuzzle.pdf#page=13) use a discrete disassembly model, fabricate five puzzles and flag stability of intermediate configurations as a limitation. [Sun and Zheng, *Computational Design of Twisty Joints and Puzzles*](https://web.engr.oregonstate.edu/~mjb/cs550/Projects/Papers/CTwistyJoints.pdf#page=8) describe a practical conflict between avoiding fusion and losing retention in printed joints. Successful nominal paths alone do not rule out additional motions.

In robot planning, [Karaman and Frazzoli, §§4.1–4.2](https://arxiv.org/pdf/1105.1186#page=21) distinguish paths with a uniform clearance from paths deformable through positive-clearance paths toward such a path. Our clearance is measured **within selected joints** of a constrained mechanism. Theorems below compare spaces of whole families of paths with visible directions or travel fixed. They do not give ambient clearance for a freely moving robot.

## 2. Two exact local calculations

All lengths are in mm. A running gap $e$ is **radial**. Leave the pin radius $r=1.25$ unchanged and cut its mating groove with radius $r+e$. Permit touching without penetration until §7. First consider $0<e\le0.05$. The two kinds of joint may use different gaps within that range.

### A widened cam groove gives an interval

The failure heights used in [the original design](../spaces/face_mechanism.md#the-displacement-rule) are $H(q)$ for a request to be off and $H(24-q)$ for a request to be on, where

$$
u=\operatorname{clamp}(q/11,0,1),\qquad H(q)=8(3u^2-2u^3).
$$

After reflection and translation of axes the groove centerline is $(t,H(t))$, extended to $-4\le t\le28$. At handle position $x\in[0,24]$ the pin center is $(x,p)$. Write $M=12/11$ for the maximum slope and $K=48/121$ for a Lipschitz constant of the derivative.

**Exact fit.** The pin fits iff its center is within $e$ of the curve. Sufficiency follows from the triangle inequality. For necessity let its distance be $d>e$. If $d>r+e$ even its center is outside. Otherwise a nearest point $c(t)$ is interior by the end extensions. Let $\nu$ be the normal toward the center. For every parameter $s$ the Taylor remainder bound gives

$$
\|c(s)-c(t)-\lambda\nu\|^2
\ \ge\ \lambda^2+(1-\lambda K)(s-t)^2 .
$$

Choose $r+e<\lambda<\min(d+r,1/K)$. The point at that normal offset lies inside the pin yet outside the groove. This proves necessity. The argument requires $r+e<1/K$ and sufficient end extension.

At fixed $x$ the allowed heights are an interval. They are the continuous image $H(x+a)+b$ of the disk $a^2+b^2\le e^2$. Its lower endpoint is

$$
L(x)=\min_{|a|\le e}\left(H(x+a)-\sqrt{e^2-a^2}\right).
$$

Both endpoints depend continuously and nondecreasingly on $x$. Every feasible height differs from $H(x)$ by at most $E_0=e\sqrt{1+M^2}$ by Cauchy–Schwarz. For the opposite cam substitute $24-q$ for $x$.

The lower endpoint is strictly increasing for $0<x<11$ and equals $8-e$ for $x\ge11$. To see this, the minimizing parameter solves

$$
x=t+\frac{eH'(t)}{\sqrt{1+H'(t)^2}},\qquad
L(x)=H(t)-\frac{e}{\sqrt{1+H'(t)^2}} .
$$

The right side of the first equation increases with slope at least $1-eK>0$ on each smooth piece and equals $t$ on the flats. The vertical semicircle has infinite slope at its two ends, so a minimum lies inside. Differentiating on the ramp gives $L'(x)=H'(t)>0$. In particular both signed outputs have a common saturated interval $11\le q\le13$.

### A widened lever slot gives two independent signed distances

Place the input centers at $(-a,p_L),(a,p_R)$ with $a\ge12$. The pivot remains at $(0,y)$. Let $m$ be the tangent of the lever's angle, $s=\sqrt{1+m^2}$, and let $r_L,r_R$ denote signed normal distances of the pins from its axis, positive above it. Then

$$
p_R-p_L=2am+(r_R-r_L)s,\qquad
y=\tfrac12\big(p_L+p_R-(r_L+r_R)s\big).
$$

For any $|r_i|\le e$ the first equation determines $m$ uniquely. Its derivative in $m$ is $D=2a+(r_R-r_L)m/s>0$. The implicit derivatives of the output are

$$
y_{p_L}=(a+r_Rm/s)/D,\qquad y_{p_R}=(a-r_Lm/s)/D,
\qquad y_{r_i}=-s\,y_{p_i}.
$$

The first two are positive and sum to one. Thus increasing either input raises the output and increasing either signed residual lowers it. At equal radial gaps the least output is

$$
J_{2a}(p_L,p_R)=\frac{p_L+p_R}{2}
-e\sqrt{1+\left(\frac{p_R-p_L}{2a}\right)^2}.
$$

This is a nonlinear correction even when the two slots were cut identically.

**Finite length check.** A round pin in a slot swept along a segment fits exactly when its center lies within $e$ of the segment. For the reverse implication extend the ray from the nearest segment point through the center to the far side of the pin. We still have to show that every residual choice projects inside the two finite segments, each at axial distances $[a-1,a+1]$ on its assigned side.

For up to three levels take the largest cam and slot gaps $e_f,e_a\le0.05$. The bound on output error through level $j$ is

$$
E_j=e_f\sqrt{1+M^2}+\frac{2j}{\sqrt3}e_a,\qquad E_3<0.248 .
$$

Inductively, inputs lie in $[-0.248,8.248]$. At $m=\pm1/\sqrt3$ the magnitude in the first lever equation is at least $(24-4e_a)/\sqrt3>8.496$ with the indicated sign, so the solution lies within the allowed $30^\circ$. The second equation adds at most $2e_a/\sqrt3$ to the inherited error. Each input height differs from $y$ by at most $8.496/2+2e_a/\sqrt3<4.306$. Its absolute axial projection lies between $\sqrt{a^2-e_a^2}$ and $\sqrt{a^2+4.306^2}$, strictly inside the chosen interval. Left and right have the correct signs by the angle and height bounds. The unused vertical guide limits $-1,9$ remain clear. Thus rounded slot ends cannot remove part of the residual square. Widening a radius-1.25 groove to 1.30 also stays within the radius-4 lever outline. Axial capture, straight pivot guides and isolation from other layers are still required.

## 3. Taking up all slack without moving a handle

Use a finite acyclic network of these joints. Outputs may be shared. Each terminal imposes an upper bound on a computed height. Require that every combination of the local running fits is possible before imposing those terminal bounds. In particular there are no unmodeled mutual contacts, loops of levers or loose shafts with free winding. Use fixed feed pins for padding.

**Contraction theorem.** At fixed visible position $q$ slide each follower height linearly to its lower endpoint and each signed lever residual linearly to its positive limit. At every intermediate time reconstruct the actual pivots and angles in feed-forward order by §2. No output increases, so every stop that passed continues to pass. All maps are continuous in $q$, the hidden positions and time. The operation fixes the canonical minimum-output section and leaves the visible position unchanged. It is a strong deformation retraction onto the graph of that section.

Consequently every visible motion allowed by the minimum outputs has a continuous physical lift. Every physical motion projects to such a motion. The contraction acts pointwise on continuous paths in the uniform topology, preserving **every cost or direction restriction depending only on the visible path**. This works with free hidden endpoints. For prescribed legal hidden endpoints prepend and append the motions in the endpoint fibers, using the [fixed-endpoint argument](../spaces/face_path_space.md#translating-selectors-and-fixed-endpoints). Pauses cost zero. The hidden parts can be repositioned independently in this kinematic model. Driving every lift through the handles alone would require a separate force analysis.

The same argument permits decreasing output branches when the direction of improvement of each hidden variable is consistent along all its uses. For a stop $p-n\le c$ with separate trees, minimize $p$ and maximize $n$ by using the upper follower endpoints and the negative residual limits on the second tree. This sign pattern occurs in the [shared-pair mechanism](../travel/lever_prior.md#the-comparison). It still requires an independent check of shaft contacts and axial retention. A shared loose pivot used with opposite signs in two stop inequalities needs a new feasibility argument.

## 4. The entire station atlas survives

For each clause with $m$ signed requests average their failure heights and enough fixed zeros to reach $P$ inputs, a power of two. Stop at $8(m-1/2)/P$ with a fixed manufacturing offset of magnitude at most $e_s$. Impose the strict error budget

$$
E_{\log_2 P}+e_s<4/P.
$$

The seven-handle case with $P\le8$, gaps 0.05 and $e_s=0.10$ has total below 0.348 against 0.5. Larger trees require recalculating the finite slot bounds and reducing the error allowance. For example $P=32$ admits 0.01 radial gaps and 0.02 stop error through depth five, with total below 0.093 against 0.125. These are sufficient model bounds, not printer specifications.

Let $X$ be the unit cube faces all of whose corners satisfy the clauses. Let $Y$ be the visible region feasible on the canonical section. Use

$$
g_i(q)=\operatorname{clamp}((q_i-11)/2,0,1),\qquad f_i(x)=24x_i .
$$

If some corner of the minimal cube of $g(q)$ failed a clause, all its nominal failure heights would be 8, which violates the stop even with the allowed errors. Conversely every legal cube pins a true request for each clause, keeping its nominal failure height at zero. Thus $g(Y)\subset X$ and $f(X)\subset Y$. These bounds also preserve legal 11.5/12.5 reports under simultaneous changes and lift every legal single flip.

To interpolate $q$ toward $f(g(q))$, a decreasing handle starts below 13, where its on-request failure is saturated, and an increasing handle starts above 11, where its off-request failure is saturated. Hence neither canonical failure output increases. By §2 every canonical mean is nondecreasing in its inputs. The whole interpolation stays feasible. Interpolation on $X$ from $x$ to $g(f(x))$ stays in the same cube because it fixes its endpoints. All scalar maps are nondecreasing functions of the original coordinate. Together with §3 this gives homotopy equivalences on both configuration spaces and all prescribed-direction path spaces.

In the [atlas](../spaces/face_atlas.md#simultaneous-realization-theorem) all endpoint pairs have monotone routes, and positive visible variation costs force every optimum to be monotone. Thus **all station-pair shortest spaces survive simultaneously**. For the three seven-handle groups the length remains $14\cdot24=336$ mm at unit weights. The existence claim uses automatic mean tests for the atlas rules, with error budgets appropriate to their arities. It does not reinterpret the separate implementation by translating plates.

## 5. Travel through compulsory connectors

For a face puzzle use one positive test requiring at least one handle on and one negative test per minimal forbidden set. For each visible label $i$ let $k_i$ be the least height allowing the positive test on the canonical section with only that handle raised. By §2 and the stop margins the crossing is unique on the ramp and

$$
13<k_i<24<2\cdot13.
$$

The negative tests permit a lone allowed handle. With positive weights $w_i$, disjoint endpoint faces $A,B$ and connector lists $I$ as in [the weighted path theorem](../spaces/face_length.md), the exact cost is

$$
24\big(w(A)+w(B)\big)+2\min_I\sum_{i\in I}w_i k_i.
$$

The shortest-space formula there holds with exactly the lists minimizing these modified prices. Empty lists and overlapping endpoints retain the earlier monotone cases.

**Why partially raised handles do not beat the formula.** The set of labels above 13 is always a nonempty face. For each interior graph separator of $A$ from $B$ there is a moment when this set lies entirely in the separator. Otherwise the times when it meets the component of $A$ outside the separator and when it meets the other components would disconnect the interval. Give a connector capacity two if it reaches $k_i$, one if it exceeds 13 but misses $k_i$, and zero otherwise. Every separator has capacity at least two. If only one member is above 13 at that moment, all the other positive-test inputs are saturated, so that member must reach $k_i$.

The [two-unit flow argument](../spaces/face_mechanism.md#exact-travel-with-automatic-contacts) therefore supplies two paths. A capacity-two label pays at least $2w_i k_i$. A capacity-one label pays more than $26w_i>w_i k_i$. Each path costs at least the minimum list price. Equality forces the same minimizing list twice, no other moving connectors, a single rise and fall to $k_i$ for each used one and monotone endpoint changes. These profiles lift by transferring along the chosen edges. For the path-space homotopies use $f_i(x)=k_i x_i$ outside the endpoint groups and $24x_i$ in them. A pinned 1 still clears the positive stop, and a pinned 0 still clears a negative stop. On an optimum $q_i\le k_i$ outside the groups, so the interpolation of §4 still never raises a failure output. The visible profiles retain all required peaks. This proves the transfer on optima.

For a winning list $I$ and calibration errors $|\Delta k_i|\le\eta_i$, it remains the unique winner if every competing list $J$ originally exceeds its cost by **strictly more** than $\sum_{i\in I\triangle J}w_i\eta_i$. Shared labels cancel. With several tied winners one must also preserve their equalities to retain all their contributions.

For [prescribed route families and multiple resources](universal_realization.md#the-simultaneous-realization-theorem) take $d_s=24$, $t_s=13$ and $h_s=k_s$. The required half-height inequality follows immediately. The signed tests, singleton bound and centered transfers above give the remaining hypotheses under closed contact. Calibrating a road handle's rate to $a_e/(2k_s)$ restores its specified resource vector even when the working heights differ. This compensation changes the accounting. A mission scored in unweighted millimeters remains sensitive to the actual heights.

## 6. A fixed peg breaks a tie

Use seven handles with unit costs and the original eight-leaf positive test. Leaves 1–7 have failure heights $H(24-q_i)$. Leaf 8 is a fixed zero peg. Pair adjacent inputs, then adjacent outputs, with pin separations 24, 48 and 96 at successive levels. Stop at 6.5. Take the same radial gap $e=0.05$ for every cam and every lever slot. Set all other dimensional errors to zero.

Raise one handle to 17.019 and leave the rest at zero. On the canonical section the raised input is $L(6.981)$, the other real inputs are 7.95 and the dummy is zero. Using $J$ from §2 gives the following outward bounds.

| Raised label | All-off test output | Result |
|---|---:|---|
| 1, 2, 3 or 4 | $(6.49984,6.49985)$ | Pass |
| 5 or 6 | $(6.49988,6.49989)$ | Pass |
| 7 | $(6.50018,6.50019)$ | Blocked |

**Reproducible interval check.** Put $x=6.981$. The root $t$ in §2 is between 6.945372616160 and 6.945372616161. The lower endpoint gives a negative value and the upper a positive one in

$$
(e^2-(x-t)^2)(48t(11-t))^2-(x-t)^2\,1331^2 .
$$

Both sides of the unsquared normal equation have the required sign. Bound $H(t)-\sqrt{e^2-(x-t)^2}$ using the two endpoints in opposite orders. This gives $5.50539105082<L(x)<5.50539105084$. At each next level evaluate $J$ at the lower input endpoints together and the upper endpoints together, since $J$ is increasing in both. For integer arithmetic at scale $S=10^{12}$, root the integer $(dS)^2+(a-b)^2$ for scaled input heights $a,b$ and separation $d$. Round its square root upward and divide by $20d$, rounding up again, before subtracting from the rounded-down mean for a lower bound. Reverse all roundings for an upper bound. This gives the displayed intervals. The discrepancy is a mathematical example of symmetry loss. It is much too small to treat as a fabrication target.

**A topology change.** Let $A=\{2,3,4\}$ and $B=\{5,6\}$. Include their full simplices. Attach connector 1 to every proper subset of each of $A$ and $B$, and connector 7 only by edges to 2 and 5. Close under taking subsets. No other faces are present. The only simple connector lists are $(1)$ and $(7)$. The first contributes the product of a triangle boundary and two points, hence two circles. The second contributes a point.

With exact fits $k_1=k_7=18.5$, giving both circles and the separate point. Now $k_1<17.019<k_7$, so **the two circles survive and the separate point disappears**. Swapping the two connectors' assignments to the hardware leaves just the point. Every registered rule and legal flip order is unchanged under a change of clearance with assignments fixed. In the [seven-handle torus](../spaces/face_length.md#the-torus-and-a-price-that-changes-the-topology) there is only one list. With connector 7, the same calculation at 17.020 and 17.021 brackets its price between them. The torus survives and its length lies between 178.040 and 178.042 mm.

**Repair by matched padding.** Replace each fixed zero in the positive tree by an identical follower held at the off input, nominal failure height 8. Raise the stop by $8/P$ per replacement, to 7.5 in the example. The nominal margins stay the same. On the minimum section every off leaf now has height $8-e$, including every dummy. With identical cam profiles and gaps, equal slot gaps within each level, and equal separations within each level, every subtree exchange preserves the output. These exchanges act transitively on leaves, so a single raised handle has the same response wherever it is placed. All $k_i$ coincide and **all connector ties are restored**. This conclusion needs the stated symmetry. The repair does not correct independent manufacturing errors.

## 7. Positive play with strict separation at the tested contacts

Suppose pins must stay strictly inside the widened grooves and lever slots, and each computed terminal must remain strictly below its stop. The retained guide axes and visible end registers are unchanged. Assume all running gaps in this paragraph are positive. This condition allows approaching a wall arbitrarily closely.

At a given $q$ a strict pose exists iff the minimum outputs of §3 are strictly below all stops. Necessity follows by monotonicity. For sufficiency let $\rho(q)>0$ be the smallest remaining terminal margin at those minima. Interpolate the follower heights and residuals a fraction $\eta$ of the way from the canonical choices toward the nominal centered choices. For a lever with equal slot gaps its new output is the mean of its current inputs minus

$$
(1-\eta)e\sqrt{1+\left((p_R-p_L)/(2a)\right)^2}.
$$

The change from moving its inputs is at most the larger input change by the positive derivatives summing to one. The residual change contributes at most $\eta\,2e/\sqrt3$. Thus the increase at every stop is at most $\eta E_{\max}$ using the largest error bound in §2. Take $\eta(q)=\min(1/2,\rho(q)/(2E_{\max}))$. This gives a continuous strictly interior section.

From any strict hidden pose first interpolate to the coordinatewise **better** of it and the section, taking the smaller follower height and larger signed residual. Then interpolate to the section. Along the first half every output is bounded by its initial value. Along the second it is bounded by the section's output. The slot and follower intervals are open and both target choices are interior. This is a contraction at fixed handles. The visible interpolation of §4 preserves strict inequalities, so the whole atlas and its shortest station spaces survive.

**A missing shortest path.** For a transfer requiring a connector, the closed-model minimum from §5 is still the infimum. Raise each used peak slightly above $k_i$ and use the strict section. The positive test clears strictly by the ramp derivative. The negative tests have their registered margins. The lengths converge to the bound. But equality would force just one minimizing connector list with its prescribed peaks. For any entry remove that vertex and all unused connectors from the graph. No edge among the remaining active levels can jump over the missing level, since it would shorten the list. Thus they form a separator. At its compulsory crossing the removed active connector alone is above 13. Even the minimum output at its peak merely touches the stop. Hence no strictly separated optimizer exists. In particular a torus of closed-model minimizers can give way to an empty minimizing space.

A **fixed** safety margin is another model. For example, requiring a closed lower bound on pin-to-wall separation subtracts this bound from the radial gap, and requiring one at a vertical stop lowers that stop. Check the adjusted budgets and use the closed inequalities again. A positive lower bound and an open prohibition on contact can give different attainment results.

## 8. A boundary no error budget can remove

Add a hidden planar carriage moving inside a disk of radius $\epsilon$ around its intended position, independent of the handles. A central circular obstruction leaves a closed annulus of inner radius $\epsilon/2$. All handle readings, stop outputs and travel costs are unchanged, even for arbitrarily small $\epsilon$. With free hidden endpoints the new path factor retracts onto the annulus by precomposing the hidden path with $t\mapsto(1-s)t$ as $s$ runs from zero to one. With the same prescribed hidden start and finish it has infinitely many winding components. A nominal point-valued joint has acquired a loop.

This is why a maximum displacement or an accurate output reading by itself cannot certify a shortest-space theorem. The proof above uses the actual shape of the running fit, the signs of transmission and the ability to carry out a continuous adjustment while holding every visible coordinate fixed. A manufactured version still needs tests for tilt, guide binding, hidden contacts, plate separation, surface defects and whether the player can take up the slack in the required direction.
