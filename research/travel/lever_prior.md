# Reuse an average by putting the stop at a crossing

The [seven-handle mechanism](../spaces/face_mechanism.md) spends three averaging levers to check each forbidden numbered triple together with the gate. The last lever computes a value used only once, to decide whether a stop has been reached. **Let the two earlier averages collide directly.** Their output shafts can now serve several stops apiece.

This reduces the even board from 43 averaging levers to **15**, and the odd board to **14**. A common 18-lever frame accepts any selection of the twenty triple rules by fitting sleeves at chosen crossings. In particular a keeper can install any of the [seven hidden boards](../spaces/face_twin_census.md) on that frame. Reconfiguration is a bench operation with the puzzle idle. No helper setting changes during play.

These are counts and kinematic proofs for a proposed mechanism. A reduction in moving parts need not reduce the enclosing volume or operating force. The layout here deliberately leaves room for the separate transmission paths.

## What prior mechanisms contribute

| Precedent | What transfers to the puzzle | Boundary of the comparison |
|---|---|---|
| [Truitt and Rogers, *Analog Computers*, Fig. 3-3A, p. 1–46](https://library.pyramidal-foundational-information.com/books/Analog%20computers%20Truitt%20and%20Rogers.pdf#page=58) and [Kapovich and Millson, elementary functional linkages](https://math.umd.edu/~millson/papers/link1.pdf#page=30) | The first gives the slotted displacement averager. The second gives a broader treatment of composing linkages with specified functions and domains. | The output of a linkage can be useful before a whole arithmetic expression has been evaluated. Here the last operation is an inequality imposed by contact. The usable domain and choice of assembly branch still require proof. |
| [Drexler, *Nanosystems*, chapter 12, especially §12.5](https://nanosystems.contact.ms/nanomechanical_computational_systems/) and [Merkle, *Two Types of Mechanical Reversible Logic*](https://www.zyvex.com/nanotech/mechano.html) | Intersecting rods with selected blocking features, distributing one signal to several crossings and guarding against sideways escape have direct precedents. | Those designs describe gate and probe operations with clocking. Here each shaft translates transversely to its axis. A round sleeve compares continuously varying heights even if both shafts move at once. |
| [Fredkin and Toffoli, *Conservative Logic*](https://www.cs.princeton.edu/courses/archive/fall05/frs119/papers/fredkin_toffoli82.pdf#page=14) and [Merkle et al., locks, balances and a Fredkin gate, Figs. 18–19](https://arxiv.org/pdf/1801.03534#page=21) | These distinguish computations that preserve information from the physical devices used to implement them. | Our legal motions can be run backward. An arithmetic mean still forgets its inputs when observed alone. We claim neither a bijective computation on the outputs nor energy recovery. |
| [*In-memory mechanical computing*](https://www.nature.com/articles/s41467-023-40989-1) and [Raney et al., mechanical gates with stored elastic energy](https://raney.seas.upenn.edu/wp-content/uploads/2016/12/Raney-2016-Stable-prop-in-soft-media-using-stored-elastic-energy.pdf#page=5) | Experiments demonstrate weighted decision rules and propagation of mechanical signals through bistable elements. | Installing a snap switch at the output changes the model if a sweep can leave it in either of two states at the same handle heights. The proof below needs each internal pose fixed by the current inputs. |
| [Kwakernaak and van Hecke, counting and sequence recognition](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.130.268204) and [Omidvar et al., boundary ratchet](https://arxiv.org/abs/2509.01706) | History-dependent materials can count drive cycles or move a stored domain. These are candidates for a separate puzzle about the order of attempts. | A ratchet attached to a shared shaft can distinguish two paths that the seven-handle tests intentionally identify. A history recorder must have its own state, reset and back-action test. |
| [Sacks and Joskowicz, parametric kinematic tolerance analysis](https://www.sciencedirect.com/science/article/pii/S0010448598000244) | Propagate uncertainty through contacting pairs and check changes of contact mode. | The residual bounds below are sufficient checks with measured pose errors. They do not infer those errors from drawings or from a printer's nominal resolution. |

The ingredients have substantial precedents. The narrower design question here is which pair averages to expose so that a whole bank of simultaneous constraints can share shafts, with exactly the same continuous feasible inputs.

## The comparison

Use the [same captured cams](../spaces/face_mechanism.md#the-displacement-rule), in millimeters. Write \(A_i=H(q_i)\), \(B_i=H(24-q_i)\). Each ranges from 0 to 8. For a forbidden triple choose one label \(i\) for a pair with G. Let \(j,k\) be the other two. Drive two perpendicular shafts at center heights

\[
P_i=(A_G+A_i)/2,\qquad 20-Q_{jk}=20-(A_j+A_k)/2.
\]

Obtain the upper output by averaging reflected cam heights \(20-A_j\) and \(20-A_k\). The reflected groove has the same slope and curvature bounds as its original. Never substitute \(B_i\) for \(8-A_i\). When \(q_i=12\), both \(A_i\) and \(B_i\) are 8.

Both output shafts have radius 1.25. At a desired crossing enlarge the lower shaft to radius 4.75 over an axial length of 4 centered on the crossing. All lengths refer to outer radii, including the shaft. The distance between the perpendicular centerlines is \(20-P_i-Q_{jk}\), always at least 4. Bare shafts need only 2.5. With the sleeve they need 6, so the exact test is

\[
20-P_i-Q_{jk}\ge 6
\quad\Longleftrightarrow\quad A_G+A_i+A_j+A_k\le28.
\]

The common perpendicular lies in the interior of the sleeve's axial interval. A shorter gap therefore puts a point strictly inside both solids. At equality the two surfaces touch. A wider gap separates even infinite cylinders. The lever's own rotation does not change the profile of a round shaft or sleeve.

For the nonempty test make one more lower shaft with mean of \(B_1,\ldots,B_4\), and one more upper shaft at 20 minus the mean of \(B_5,B_6,B_7,0\). The fourth upper input is a fixed pin at **20**. Each four-leaf tree uses three levers. Fit a single lower sleeve of radius 5.75 at this crossing. The required separation is now 7, exactly \(\sum B_i\le52\). Leave every other crossing of these two shafts bare.

There is no sequencing assumption. At an arbitrary seven-handle pose, **all** the old inequalities hold exactly when **all** crossings are clear or tangent. At several simultaneous contacts there is still one prescribed position of every cam follower, lever and shaft. The homeomorphism between the two ideal machines keeps the seven handle coordinates and recomputes the internals. Thus it preserves every visible trajectory, report, visible travel and homotopy of plays. This includes the 168 mm shortest plays and their different topology on the two parity boards. The [181 mm connector example](../spaces/face_mechanism.md#exact-travel-with-automatic-contacts) also transfers if its four-input stops are paired the same way and its two-input stops retained. This is a stronger hypothesis than matching optimal costs for every price vector, as [the general travel criterion](../universal/universal_realization.md) explains. Time, torque, hidden travel and which contacts can be felt can all change.

## How many pairs are needed?

Let \(U\) be the numbered labels paired with G and \(V\) the unordered pairs without G. A required triple \(T\) can be installed exactly when

\[
\exists i\in T\cap U\quad T\setminus\{i\}\in V .
\]

The following minima count the distinct front levers \(|U|+|V|\) in this two-pair library. To place sleeves deterministically, use the smallest eligible \(i\). Pair strings in the table are unordered. The last two columns include the six levers for the nonempty test.

| Rules the frame must support | One optimal \(U\) | One optimal \(V\) | Front levers | All levers | Moving assemblies |
|---|---|---|---:|---:|---:|
| [Even](../spaces/face_mechanism.md#which-stops-to-install) | 145 | 23 24 26 36 45 56 | 9 | 15 | 38 |
| [Odd](../spaces/face_mechanism.md#which-stops-to-install) | 135 | 24 26 35 46 56 | 8 | 14 | 37 |
| Even or odd, same frame | 126 | 24 26 34 35 36 45 46 56 | 11 | 17 | 40 |
| [Hidden H](../spaces/face_twin_census.md#pick-a-board) | 123 | 12 45 46 56 | 7 | 13 | 36 |
| [Hidden L with 1→4, 2→5, 3→6](../spaces/face_twin_census.md#pick-a-board) | 234 | 15 16 23 25 36 56 | 9 | 15 | 38 |
| Any of the twenty rules independently | 123456 | 12 13 23 45 46 56 | 12 | 18 | 45 |

**Accounting.** Count a rigid assembly once, including its integral pins, shaft, fingers and secured sleeves. Each example has seven slides. The front uses \(1+|U|\) ordinary followers including G and one reflected follower for each label appearing in \(V\). The back uses seven followers. The first five examples use sixteen followers altogether and the last uses twenty. The original mechanism counts \(7+14+43=64\). The independent grips still number seven. Fixed guides, detachable fasteners and individual manufactured pieces are different budgets.

**Reproducible minimum check.** Enumerate the 64 subsets \(U\) and 32,768 subsets \(V\). For each \(U\), label each possible pair \(jk\) with the bit mask of triples \(ijk\) for \(i\in U\setminus\{j,k\}\). The mask of a subset \(V\) is the union of its pair masks. Keep subsets covering the required mask and minimize the population of the two subsets together. To support either of two sets of rules, cover their union. In table order the numbers of minimizing subset pairs are **14, 3, 99, 3, 48, 10**. As an independent check on the parity boards, choose which of the three labels joins G for each of twelve triples. Among the \(3^{12}=531,441\) choices per board, 16 assignments on even and 3 on odd attain their minima. Two assignments may use the same pair library.

This minimum is specific to a device that assigns each triple its own collision of the two disjoint pair means. It does not exclude another analog encoding, a different handle law or a cheaper design with additional internal states.

### An exact family for every number of labels

For \(n\ge6\) numbered switches plus G the minimum front-lever count supporting **all** triple selections in this library is

\[
n+\left\lfloor (n-1)^2/4\right\rfloor .
\]

With all labels in \(U\), the pair set must meet every triple. Its complement is triangle-free. [Mantel's theorem](https://www.its.caltech.edu/~dconlon/EGT1.pdf#page=1) gives the minimum \(h(n)=\binom n2-\lfloor n^2/4\rfloor=\lfloor(n-1)^2/4\rfloor\). Take every pair within each of two balanced halves. This part is the classical [pair covering of triples](https://www.ub.edu/comb/koljaknauer/connected-covering-numbers-090115.pdf#page=6).

Could one save a lever by omitting some gate pairs? At most two labels can be absent from \(U\), since a triple of omitted labels fails immediately. Write \(s=|U|\). Within \(U\) one still needs \(h(s)\) pairs. For each omitted label \(z\), the triples \(zxy\) with \(x,y\in U\) require \(zx\) or \(zy\). Thus \(z\) must meet at least \(s-1\) chosen pairs to \(U\). If two labels are omitted, their own pair is compulsory as well. The respective lower bounds with one and two omissions exceed the all-present count by \(\lfloor n/2\rfloor-2\) and \(n-5\). Both are positive in the stated range.

In the seven hidden boards, every triple is forbidden somewhere. H forbids 123 and every one-from-123, two-from-456 triple. Each L forbids 456 and the matching chooses which two-from-123, one-from-456 triples to forbid. Hence the last row is also optimal for one frame covering those seven boards. Selecting an arbitrary mask of twenty tests gives \(2^{20}\) gate rules. A four-number set survives whenever none of its triples is forbidden. A separate size limit would need its own test unless the chosen mask already implies it.

## Routing the working parts

One explicit arrangement follows. It uses [the slotted lever dimensions](../spaces/face_mechanism.md#a-slotted-lever-as-an-exact-averaging-joint) with radius 1.25 pins, 2 mm stock, 4 mm exterior rounding and vertical midpoint guides. Take \(y\) upward. All contact points are inside the guided stroke. No sleeve slides relative to its own shaft.

* Put the lower pair levers in the plane \(z=0\), with centers at \(x=64,104,144,\ldots\). Each lever has input pins at \(x_C\pm12\). Its midpoint pin continues along positive z as the output shaft. Guide its height at \(z=3\) and beyond the far end of the comparison grid.
* Put upper pair levers in \(x=0\), with centers at \(z=64,104,144,\ldots\). Swap x and z in the preceding description. Each upper shaft runs along positive x. The lower and upper bank bodies cannot reach each other. Their output shafts cross at the assigned center coordinates.
* Give each nonempty tree a center 64 beyond its last pair center. Its four leaves are offset by \(-36,-12,12,36\). At axial plane 0 the two intermediate levers give centers at offsets \(-24,24\). Pass through plane 3 guides into a final lever at plane 6 and guide the output at plane 9. Only the final shafts continue into the grid. First-stage bodies extend at most 41 sideways from the tree center and the adjacent ordinary lever extends at most 17. Their gap is at least 6. Ordinary neighboring levers likewise clear by at least \(40-2(17)=6\).
* In each bank the nearest two output axes are 40 apart. A sleeve has axial half-length 2 and outer radius at most 5.75. It cannot reach the wrong upper axis or any other lower shaft. A common perpendicular through any unsleeved crossing sees just the bare shafts. Collars, external guides and clamps must stay outside the crossing volumes.

**One way to drive spread-out leaves.** Give the seven input spines lanes \(x_i=-192-24i\) for \(1\le i\le7\), with 24 mm travel along z. Use four possible cam stations per lane at \(z=-280,-200,-120,-40\), one for each of \(A,20-A,B,20-B\) when needed. Keep the spine below \(y=-10\). Use the same through grooves as in the original construction with plates reaching up to \(y=24\) to accommodate the reflected profiles. Keep each plate in \(x\in[x_i-3,x_i-1]\) and extend its horizontal pin out to a vertical post at \(x_i+4\). At 80 mm station pitch the 60 mm plate sweeps are disjoint.

Route each distinct follower as one rigid assembly. Number them \(f=1,\ldots,20\) as needed. From its drive post run an overhead branching frame in a dedicated horizontal plane at

\[
y=48+12f+d_f ,
\]

where \(d_f\) is its actual output minus the bottom of its own range, hence in \([0,8]\). Each lower leaf receives a vertical drop at its specified x and \(z=-8(f+1)\). Each upper leaf receives one at its specified z and \(x=-8(f+1)\). End each drop at the actual output height and send a radius 1.25 axial pin into the appropriate input slot, ending 1.5 past plane 0. Every leaf uses a distinct transverse address within its bank. The fixed dummy can use a short stationary pin at height 20. All incoming lower pins have positive x and negative approach z. The upper ones have positive z and negative approach x. They miss each other, the input cams and the output grid.

To see that the overhead routes can be connected, use vertical posts and drops of 2 mm square section. Their centers lie on the 4 mm grid in the xz plane, with distinct centers at least 8 apart in maximum-coordinate distance. In its own plane, connect a follower's posts by a tree of 2 mm wide and 2 mm thick strips along grid lines, avoiding all other post centers. A grid path hitting a foreign post can go around its 4 mm square-radius perimeter, which contains no other center. Other posts miss the resulting strips. The 12 mm layer pitch leaves at least 2 mm between different moving trees. This is an existence layout with long arms. It makes the shared signals explicit and does not settle the stiffness or packaging problem.

## Try to falsify it

**Exact replay.** An in-memory check compared all the sleeve inequalities, including bare crossings, against direct sums on the input grid \(\{0,5.5,12,18.5,24\}^7\). The 78,125 comparisons per row above agreed. For the common-frame and universal rows this check installed all supported rules together. On the separate even and odd boards the check recovered 93 registered states and 275 undirected unit-flip edges each. On H and the listed L it recovered 95 and 283 each. Sampling those legal strokes at 0.5 mm left at least 1 mm terminal clearance. The identities prove equivalence between samples. No solid model or manufactured trial is claimed.

**First coupon.** Mount the two pair levers for \(135G\), with G and 1 on the lower shaft, 3 and 5 on the upper. Raise G, 1 and 3. Raise 5 from zero. The sleeved crossing must stop at 5.5 mm, and a bare crossing must pass the whole stroke. Repeat the [coupled release](../spaces/face_mechanism.md#a-move-with-contact-throughout). Its active gap stays exactly 6 mm while the two shaft heights both change. Add a second upper shaft driven by 4 and 6 against the same lower output. Holding both stops should constrain the handle to the intersection of both tests. Try each order, simultaneous loading, reversal and slight lateral loading to detect slack, binding and asymmetric transmission.

**Positional allowance.** Assume parallel guide registration as specified, the intended crossing remains inside the sleeve's axial extent, and all bare and unintended contacts remain clear. Let \(e_f\) bound each follower height error, \(e_a\) each lever's local error about its actual input mean, \(e_g\) additional relative height error at the crossing including shaft deflection, and \(e_r\) error in the sum of radii. Worst-case sufficient inequalities for the registered lift and forbidden-report exclusions are

\[
2(e_f+e_a)+e_g+e_r<2,\qquad
2(e_f+2e_a)+e_g+e_r<1
\]

for front and nonempty tests respectively. They follow from the 2 mm and 1 mm margins about the two comparison thresholds. At bare crossings the nominal minimum surplus is 1.5 mm. Check axial registration separately, since missing a 4 mm sleeve can erase a rule without violating a vertical error bound. Run the conditions under the largest simultaneous loading of each shared shaft. These tests alone cannot preserve the exact tangency path, absence of backlash, or topology under perturbation.

The [guided clearance theorem](../universal/guided_robustness.md) treats a more specific model of widened grooves and lever slots. The direction of improvement is consistent here. Lowering a lower shaft and raising an upper one can only increase every applicable gap. No loose pivot serves both roles. Under that theorem's additional assumptions the hidden play can be taken up continuously at fixed handles. A shaft that bends differently under two simultaneous contacts would need a separate analysis.
