# Seven handles and thirteen automatic stops

Start with the gate G on and all six numbers off. Finish with the six numbers on and G off. Try raising 1, then 3, then 5 before lowering the gate. On the even board 5 moves all the way. On the odd board it stops **5.5 mm into a 24 mm stroke**. Keep pressure at the stop and lower the gate. The two handles can then move together.

This is a proposed rigid realization of the [seven-switch trade](face_trade.md). The only independent controls are the seven handles. Each drives two profiled grooves. Straight slotted levers average their outputs, and thirteen end stops enforce the puzzle. The player never chooses a witness, positions a plate or sets an auxiliary bit.

The **averaging lever is established technology**. [Truitt and Rogers, *Analog Computers*, Fig. 3-3A, p. 1–46](https://library.pyramidal-foundational-information.com/books/Analog%20computers%20Truitt%20and%20Rogers.pdf#page=58) show a slotted mechanical adder whose output is the mean of two displacements. The proposal here is to combine those adders with two overlapping cam responses per switch. This provides a single-valued mechanical lift of legal switch motions, including simultaneous play, and preserves the topology of monotone plays under stated assumptions. See [related universality results](face_prior.md). No prototype or claim of historical priority is implied.

## Which stops to install

Use \(G=7\). With the gate on, all singles and pairs of numbers work. Among triples, both boards allow 125, 123, 345 and 134. The even board also allows 135, 245, 236 and 146. The odd board instead adds 235, 145, 136 and 246.

For each entry in the appropriate row, feed the three numbered handles **and G** to a four-input test. All four being on is forbidden.

| Board | Twelve triples receiving a stop |
|---|---|
| Even | 124, 126, 136, 145, 156, 234, 235, 246, 256, 346, 356, 456 |
| Odd | 124, 126, 135, 146, 156, 234, 236, 245, 256, 346, 356, 456 |

No extra test is needed for a four-number group. Inspect the four triples in each of the 15 four-number groups. On each board 8 groups contain one allowed triple, 5 contain two and 2 contain three. None contains four. Every larger group includes such a four-number group. The thirteenth test forbids **all seven handles off**, including G. It stays installed when G is off.

## The displacement rule

Measure each handle position \(q_i\) in millimeters from off at 0 to on at 24. Let

\[
u=\min(1,\max(0,t/11)),\qquad H(t)=8(3u^2-2u^3).
\]

Use two output heights from the same handle,

\[
A_i=H(q_i),\qquad B_i=H(24-q_i).
\]

At the off end they read 0 and 8. At the on end they read 8 and 0. In the interval \([11,13]\) **both read 8**. The two heights need not add to a constant. This overlap prevents a partly withdrawn handle from ceasing to count against both restrictions.

| Test | Inputs | Maximum allowed mean | Largest mean on a legal registered setting | Mean if all listed requirements fail |
|---|---|---:|---:|---:|
| Triple \(i,j,k\) with gate | \(A_i,A_j,A_k,A_7\) | 7 | 6 | 8 |
| At least one on | \(B_1,\ldots,B_7,0\) | 6.5 | 6 | 7 |

End stops bound the actual output **pin centers**. Equality is legal. The last zero is a fixed peg. Each four-input mean uses three levers. The eight-input mean uses seven. The total per board is 43 levers, 14 driven followers, seven input slides and thirteen terminal stops. These are working elements, excluding bearings and frame members.

## A move with contact throughout

On the odd board raise 1 and 3 while G is on. Leave 2, 4 and 6 off. The 135G stop becomes

\[
A_5+A_7\le12 .
\]

Since \(A_7=8\), handle 5 first touches the stop at \(H(q_5)=4\), or \(q_5=5.5\). Leave it there and lower G from 24 to 11. Its output stays at 8. Now follow

\[
A_5=4+4s,\qquad A_7=8-4s,\qquad 0\le s\le1,
\]

using the continuous inverse of \(H\) restricted to \([0,11]\). The first lever averaging 1 and 3 stays at 8. The second, averaging 5 and G, turns while its center stays at 6. Their final mean remains **exactly 7**. All other forbidden-triple tests have at least one zero input. The nonempty test has two zeros from 1 and 3 alone. End this contact stroke with \(q_5=11,\ q_7=5.5\). Finish lowering G and then finish raising 5.

This trajectory transfers responsibility without a separate operation on any linkage. Motion can slow to zero at the ends of a cam ramp. The path is kinematic. The flat portion means pressing on 5 by itself need not back-drive G. Under the two-threshold report below G goes off before 5 goes on. The continuous contact does not add a new ordering to the counted solutions.

## A compound layout with finite pins

The following dimensions give one clearance layout for the working parts. Use \(x\) across the handles, \(y\) for output height and \(z\) along the handle strokes. Put handle \(i\) on \(x_i=24(i-1)\). The extra fixed peg uses \(x_8=168\). Assume rigid linear guides, levers confined to their planes, pins captive through their slots and the stated stops. Axes are fixed against tilt and lateral play. Pin spin is absent because each pin is bonded to its driving part. Interior overlap is forbidden, and boundary contact is allowed. Ignore friction, loading, gravity, flex and inertia. External bearings and supports must respect the specified swept regions.

### One handle drives both heights

At lane \(i\), a rigid input spine spans \(x_i\pm3\), \(y\in[-13,-10]\), \(z\in[-82+q_i,253+q_i]\). Put one grooved plate at each reference station \(b=-40\) and \(b=240\). The plates move with the spine and occupy

\[
x\in[x_i-3,x_i-1],\quad y\in[-10,12],\quad z\in[b-30+q_i,b+6+q_i].
\]

Cut a through groove in each plate by sweeping a disk of radius \(r=1.25\) in the \(z,y\) plane along the curve

\[
c(t)=(b-t,F(t)),\qquad -4\le t\le28,
\]

at the off position. Use \(F(t)=H(t)\) at the first station and \(F(t)=H(24-t)\) at the second. Move the whole plate by \(q_i\) along z. A captive cylindrical pin of the same radius, parallel to x, stays at \(z=b\) and moves only in y. Its x range is \([x_i-4,x_i+3]\). The extra 4 mm of cam profile at both ends keeps the moving contact away from the end caps.

**Why the groove forces the stated height.** A disk centered on the curve fits by definition. For the converse work in the plate frame. The derivative of \(F\) is Lipschitz with constant \(K=48/121\), including the joins to the flats. For a unit normal \(\nu\) at \(c(t)\), the Taylor remainder bound gives

\[
\|c(s)-c(t)-\lambda\nu\|^2
\ \ge\ \lambda^2+(1-|\lambda|K)(s-t)^2.
\]

Indeed the squared chord is at least \((s-t)^2\), and its normal component has magnitude at most \(K(s-t)^2/2\). Suppose the pin disk fits but its center is off the curve at distance \(0<d\le r\). A nearest point has parameter within \(r\) of \(q_i\), hence is interior. Take the normal toward the pin center and choose \(r<\lambda<\min(r+d,1/K)\). The point \(c(t)+\lambda\nu\) lies inside the pin and strictly outside the entire groove by the inequality. This is impossible. Thus the pin follows the curve exactly, giving \(t=q_i\). This argument uses a solid, captive pin and the remaining plate walls. It does not authorize mounting a loose pin outside the plate.

For a follower of height \(p=F(q_i)\), connect the pin to an upright at \(x\in[x_i+1,x_i+4]\), \(z\in[b-2,b+2]\), \(y\in[p-2,p+22]\). Connect that to a beam on \(x\in[x_i-2,x_i+4]\) and \(y\in[p+18,p+22]\). The front beam runs in \(z\in[-42,170]\) and drives twelve layers. The rear beam runs in \(z\in[178,242]\) and drives just the nonempty test. The uprights pass beside the plates and the beams pass above them. Each beam translates in y as one rigid body.

### A slotted lever as an exact averaging joint

Let the two input pins be at \((x_L,p_L)\) and \((x_R,p_R)\) in one layer with \(x_L<x_R\). Put \(a=(x_R-x_L)/2\), always at least 12 in this layout. Bond a round output pin to the center of a symmetric lever. A fixed vertical guide holds its x coordinate at \((x_L+x_R)/2\). The input pins ride in two straight collinear slots along the lever axis. Confine the assembled lever to orientations within \(30^\circ\) of horizontal, with its left slot on the left. The straight line through the input centers fixes the whole lever:

\[
p_C=(p_L+p_R)/2,\qquad
\theta=\arctan\!\frac{p_R-p_L}{2a}.
\]

The actual angle has magnitude at most \(\arctan(1/3)<19^\circ\). The distance of each input center from the pivot lies between \(a\) and \(\sqrt{a^2+16}<a+0.65\). Use radius 1.25 pins and slots swept by that radius along the two intervals of axial distances \([a-1,a+1]\) on opposite sides of center. An equal radius disk fits the slot only on its centerline. A 2 mm thick lever with outline the radius 4 neighborhood of the axial segment \([-(a+1),a+1]\) contains both slots with material to spare. The slots absorb the changing distance. Replacing them by two fixed end holes would overconstrain the motion.

### Building the trees without accidental contacts

For each four-input test sort its four indices in increasing order. Pair neighbors, then pair the outputs. For the last test pair 1 with 2, 3 with 4, 5 with 6, and 7 with the fixed zero. Pair neighboring outputs twice more. Each pair of children contributes equal weight. Their x coordinates are determined recursively by averaging. Child intervals at any one level are disjoint and separate adjacent levers by at least \(24-2(5)=14\) in x.

Use the twelve tests in the displayed order, with first planes \(Z=0,15,\ldots,165\). The nonempty test starts at \(Z=180\). Each plane below has thickness 2 centered at the indicated z. A round pin runs axially through only the planes it must join.

| Plane center | Contents |
|---|---|
| \(Z\) | Feed fingers from the appropriate beams, only on the used lanes |
| \(Z+3\) | First level of averaging levers |
| \(Z+6\) | Fixed vertical guides for first output pins |
| \(Z+9\) | Second level of averaging levers |
| \(Z+12\) | Second output guides, terminal for four-input trees |
| \(Z+15,\ Z+18\) | Last lever and terminal guide for the eight-input tree only |

A feed finger spans \(x_i\pm2\) and \(y\in[p-2,p+20]\) and carries its pin at \(y=p\). The dummy finger is fixed at zero. A feed pin begins in its finger and ends at \(Z+4.5\). An intermediate output pin starts at its lever center and extends 7.5 along z through its guide into the next lever's slot. A terminal pin extends 4.5. Cut vertical guide slots of radius 1.25 with center travel from \(-1\) to 9, replacing 9 by 7 or 6.5 at a terminal stop. Fixed guide panels may occupy \(y\in[-5,13]\) and extend to the side frame.

These dimensions separate neighboring layers by 1 mm except at the intended pins. Each pin ends 0.5 before the next unrelated plane. Lever outlines stay in \(-4.32<y<12.32\) from the tip heights, extra unit of axial length and maximum inclination. They clear the spines below and beams above. The cam plates sweep only \([-70,-10]\) and \([210,270]\) along z, clear of the logic layers. The individual outer lanes have room for the plates, feed fingers and uprights within a 24 mm pitch. This specifies working solids and guide freedoms. It leaves frame attachment, axial retention, running fits and grip design to a prototype.

## The gate theorem for any list of signed conditions

Let a clause require at least one of \(m\) distinct switches to be at its requested end. For a request **on**, feed \(B_i\). For **off**, feed \(A_i\). These heights measure failure. Pad with fixed zeroes to the next power of two \(P\ge m\). A balanced tree of \(P-1\) means gives a terminal threshold

\[
\frac1P\sum_{\text{conditions}} \text{failure height}
\ \le\ \frac{8(m-1/2)}P.
\]

A single input can use a direct stop. Empty clauses are impossible. Remove duplicate requests and discard clauses containing opposite requests on the same switch. For a signed mixture give each list a separate depth block. Use the front cam position \(b=Z-40\) for each of its used lanes with the required profile on that lane. End the local beam at \(Z+2\). Put dummy lanes beyond the last real lane. For \(d=\log_2 P\ge1\) use the successive lever and guide planes through \(Z+6d\), then start the next block at least \(80+6d\) farther along z measured from \(Z\). Extend the input spines accordingly. The compact two-beam stack above exploits the uniform signs of each board test.

**Theorem.** Under the stated guide model the continuous mechanism and the graph of satisfying binary assignments have the same registered reachability and minimum visible flip count. Every visible position satisfying the mechanical inequalities has a unique pose of all internal working parts. Both the full configuration space and each prescribed-direction space of continuous plays between registered endpoints have the homotopy type of their corresponding legal cube models.

**No bypass.** Start each handle at its reported endpoint. Change its report to on when reaching 12.5 from below, and to off when reaching 11.5 from above. Charge each changed report, including all simultaneous changes. A request that could be false under either reading in this overlap has failure height 8. More strongly, allow either reading throughout \([11,13]\), with off below it and on above it. A clause false under any such choices would give mean \(8m/P\) and exceed its stop. Thus all combinations at simultaneous changes are legal and can be serialized. Uniform continuity of each handle on a compact time interval and the 1 mm separation of report thresholds ensure finitely many counted events. This argument allows reversals, partial travel and concurrent contacts at any number of stops.

**Every legal flip lifts.** Each clause has at least one unchanged true request during a legal flip. If it tests the moving switch, consider the endpoint where that request fails. Some other switch must satisfy the clause there. Its failure height stays zero throughout the stroke, so even the worst mean is at most \(8(m-1)/P\). The cam and lever formulas give every joint position continuously and uniquely. At a simultaneous contact the motion remains feasible exactly while every terminal inequality holds. There is no choice of order for updating the internals, no independent latch and no inaccessible branch of the averaging equation.

**Continuous transfer.** Let \(X\) be the union of all unit cube faces with satisfying corners. Let \(Y\subset[0,24]^n\) be the region satisfying all physical mean bounds. The actual mechanism is the graph of continuous follower and lever functions over \(Y\), hence homeomorphic to \(Y\) under the stated constraints. Define

\[
g_i(q)=\min(1,\max(0,(q_i-11)/2)),\qquad e_i(x)=24x_i .
\]

Every corner of the smallest cube containing \(g(q)\) is legal by the simultaneous-reading test. Conversely a legal cube has a fixed true request for each clause. Otherwise one could set all its free requests false at a corner. Thus \(e(X)\subset Y\).

Interpolate linearly from \(q\) to \(e(g(q))\). Where a handle moves toward zero it starts at or below 12, so its \(B_i\) stays saturated and \(A_i\) can only decrease. Where it moves toward 24 it starts at or above 12, so \(A_i\) stays saturated and \(B_i\) can only decrease. These interpolations preserve **every** stop inequality at once. Apply the joint formulas throughout. On \(X\), interpolation from \(x\) to \(g(e(x))\) stays inside the same legal cube. Both interpolations fix registered endpoints and are coordinatewise nondecreasing functions of the original coordinates. They therefore preserve any prescribed nonincreasing or nondecreasing direction for each visible handle. Applying them pointwise to paths is continuous in the uniform metric. This proves both homotopy equivalences. Internal followers are allowed to reverse during a monotone play.

Install one all-positive clause to exclude the empty set and one all-negative clause per minimal nonface. This realizes the [face model](face_lift.md) with no auxiliary switch choices. For the two boards above the [trade counts](face_trade.md) carry over directly. Each has 93 registered positions and 1,728 shortest visible orders. By the [monotone path theorem](face_path_space.md), their spaces of monotone plays have second Betti numbers zero and one, respectively, over the field of two elements. These counts concern switch reports and the topology of paths. They do not count physical trajectories or predict elapsed times.

An independent in-memory check evaluated the mean trees at all 128 settings and sampled all 275 legal undirected edges on each board every 0.5 mm. Minimum terminal clearance on the samples was 0.5 mm. Maximum axial pin displacement beyond \(a\) was \(\sqrt{160}-12\approx0.64911\) mm. Following legal subsets of the seven required changes recovered 1,728 orders per board. The analytic bounds cover the intervals between samples.

## Exact travel with automatic contacts

All seven handles differ between the trade endpoints. Summed visible travel is therefore at least \(7\cdot24=168\) mm. Exactly the monotone plays attain it, even with simultaneous motion. The Betti number contrast above thus applies to the entire space of minimum-travel plays.

For any face puzzle built with these mean tests use the notation of [the weighted connector theorem](face_length.md). Give every visible handle a positive weight \(w_i\) and charge weighted total variation. Let \(A,B\) be nonempty endpoint faces and let \(\mu\) be the minimum total weight of the interior vertices of a simple path between the groups in the edge graph of the complex. Trim paths at their last departure from \(A\) and first arrival in \(B\). A direct edge gives \(\mu=0\). Disconnected groups cannot communicate.

Overlapping endpoints cost \(24w(A\triangle B)\), attained by deleting old members and adding new ones while keeping a common member. For disjoint groups the exact weighted distance is

\[
24\bigl(w(A)+w(B)\bigr)+37\mu .
\]

**Why partial handoffs cannot beat this price.** At every time the set \(S=\{i:q_i>13\}\) is nonempty, by the all-off stop, and is a face, by the forbidden-group stops. Let \(C\) be any separator of the endpoint groups containing only interior vertices. At some time \(S\subseteq C\). Otherwise the times when \(S\) meets the component of \(A\) outside \(C\) and the times when it meets any other component outside \(C\) form two disjoint nonempty open sets covering the time interval. Openness uses the strict inequality, and disjointness uses the fact that a face spans a clique. This contradicts connectedness.

Give each interior vertex capacity two if its handle peaks at least at 18.5, one if it peaks strictly above 13 but below 18.5, and zero otherwise. At the separator time, if \(S\) is a singleton, all other failure heights for the all-off test equal 8. The remaining one must be at most 4, forcing \(q_i\ge18.5\). If \(S\) contains two or more vertices, each has capacity at least one. Every separator therefore has capacity at least two.

Split each interior vertex into an in and an out vertex with its capacity on the connecting arc. Give graph edges in both directions and source and sink attachments capacity two. A cut below two could cross only split arcs, hence would give a separator below two. Integral max flow yields two unit paths, possibly sharing a capacity-two vertex. Their combined interior weight is at least \(2\mu\). Each capacity-two handle travels at least 37 mm, and each capacity-one handle travels more than 26 mm, strictly more than the 18.5 mm needed for its one unit of capacity. Summing the charges gives the lower bound. A direct edge needs no separator argument.

**Attainment and equality.** Take a minimizing list. Transfer along its edges, raising each interior handle to 18.5 before withdrawing the preceding one. At that height it alone can meet the all-off test. Every mixed support lies in an allowed edge, and initial and final reductions and expansions stay in the endpoint faces. This attains the bound. Equality forces no capacity-one handles, no movement of unused handles, monotone endpoint changes and exactly one rise and fall to 18.5 for each used interior handle, pauses allowed. Indeed both flow paths must achieve \(\mu\) and use all positive interior capacity, or some positive charge would be wasted.

**Shortest spaces.** In the continuous transfer above replace \(e_i(x)\) by \(c_i x_i\), where \(c_i=24\) for endpoint members and \(18.5\) otherwise. A pinned 1 still suffices for the all-off test and a pinned 0 clears each required negative test. The same \(g\) sends each minimizing physical peak to 1. On minimizing paths the interpolation to \(c_i g_i(q)\) never increases a failure height. A decreasing coordinate starts at or below 13, where \(B_i\) is saturated, and an increasing coordinate starts at or above 11, where \(A_i\) is saturated. Both scalar interpolations preserve the endpoint profiles and the single rises and falls with the required peaks. Thus the maps and homotopies restrict to the optimal path spaces. The [product description](face_length.md) applies. Its two tetrahedron boundaries sharing one connector give a torus of shortest plays at \(144+37=181\) mm here. The triangular mechanism in that note takes 172 mm because its connector can turn back at 14.

## What to measure before trusting a prototype

The [pose calculator](../../lab/face_levers.py) reads the six heights and then G in millimeters. It uses exact rational comparisons at the stops and emits the angles and pin positions as floating-point display values. Try `python -B lab/face_levers.py 1 24 0 24 0 5.5 0 24` for first contact. Change the first argument to 0 for the even board. It also accepts H or a permutation of 456 for the [seven hidden boards](face_twin_census.md), omitting the two unused front layers while leaving the nonempty test at the same depth. The [independent checks](../../lab/test_face_levers.py) compare registered positions, intermediate strokes, contact points and slot limits. No CAD, slicing or prototype data are produced by these checks.

Each terminal has margin \(4/P\) mm on both the forbidden-report test and the permitted full-stroke lift. Suppose every follower height differs from its formula by at most \(e_f\), every actual lever output differs from its two actual inputs' mean by at most \(e_a\), and each terminal stop error is at most \(e_s\). Because averaging cannot amplify the maximum error, a sufficient inequality for separation is

\[
e_f+(\log_2 P)e_a+e_s<4/P.
\]

The thirteenth test is the tighter one here. At \(P=8\), for example, \(0.10+3(0.08)+0.10=0.44<0.5\) mm. These are illustrative measured-error targets. They are not tolerances for every individual printed edge. Test each extreme combination of alternating input heights, both directions of travel, contact at the shared stop, transverse pin play and deflection along the long beams. The inequality excludes false acceptance if the bounds hold at every pose. For guaranteed passage the joints must also have a continuous running fit without binding along the commanded paths. Backlash can introduce hidden states even when the registered tests still work. The topology proof assumes exact captive contacts and does not extend automatically to loose hardware.
