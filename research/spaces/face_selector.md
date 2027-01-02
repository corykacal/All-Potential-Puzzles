# Crossed arms · a single selector for any number of choices

**Give a player one slider per element of a finite set. Require the active elements to form a nonempty face of a prescribed simplicial complex.** A move adds or removes one element. Long lists arise immediately. Some element must be active. For each minimal forbidden subset, at least one member must be inactive.

One passive rigid selector can enforce **any one such list**, with no extra binary sliders. The same construction accepts a mixture of positive and negative conditions on distinct sliders. The player translates and turns a pair of arms to pass responsibility from one true condition to another. Any two true conditions communicate even when every condition between them is false.

The result concerns ideal guided contacts. It gives exactly the visible single-flip graph distances under the [Handoff](../departure/handoff.md) score, including when players can move several parts together. It does not bound the number of hand gestures, and the last section gives a counterexample to preservation of loops.

## Try a handoff

Write the choices down both sides of a square grid. Point a marker at \((i,i)\), holding the arms turned left. In the left position the first coordinate must be true. In the right position the second must be true. At the center of a turn both must be true.

Suppose only choices 1 and 5 are true. Move from \((1,1)\) to \((1,5)\) while turned left. Turn right. Move to \((5,5)\), then turn left. Choice 1 is now free to become false. The marker passed intermediate addresses while the other arm certified a true condition. No turn ever needed a third true choice.

## A physical layout

Use millimeters. Let \(M\ge1\) be the longest list in a bank and \(m\) the length of the current list. Set

\[
L=8M,\qquad R=4L,\qquad W=8(m-1),\qquad a_j=8(j-1),\quad 1\le j\le m.
\]

Each selector has three freedoms. A shaft parallel to \(x\) translates in \(y,z\) and turns through \(-30^\circ\le\theta\le30^\circ\). Two perpendicular arms of length \(R\) have tips A and B. Guide the **y coordinate of A** to \(R+u\) and the **z coordinate of B** to \(R+v\), independently, with \(0\le u,v\le W\). For example, put corresponding pins on an outboard copy of the arms. A fixed aperture limits each pin in its specified direction and leaves room for its full sweep in the other direction. A translating bearing carriage prevents yaw and tilt and limits rotation relative to the carriage. The guides need no change of setting during the handoff.

At angle zero A points along \(+y\) and B along \(+z\). In the local \(y,z\) plane of this column the shaft center and tips are

\[
\begin{aligned}
C &= (u+R(1-\cos\theta),\ v+R(1-\cos\theta)),\\
A &= (R+u,\ v+f_+(\theta)),\\
B &= (u+f_-(\theta),\ R+v),\\
f_\pm(\theta)&=R(1-\cos\theta\pm\sin\theta).
\end{aligned}
\]

These formulas are the rigid rotation and translation of one right angle. Guiding the two tip projections compensates the cosine drift exactly. A turn at fixed addresses includes a translation of the shaft center. A fixed-axis turn alone would spoil the address test.

### The two masks on a slider

Number sliders from 1. Slider \(i\) translates only in \(x\), through \(q_i\in[0,24]\). Let \(X_i=96(i-1)\). For the condition at address \(a_j\) on slider \(i\), put \(\sigma=+1,\ d=q_i\) if it asks for right, and \(\sigma=-1,\ d=24-q_i\) if it asks for left. Thus \(d=0\) at the false end and \(d=24\) at the true end.

Both solid rectangular masks have x interval centered at \(X_i+\sigma d\) with half-width 14. Their transverse rectangles are

| Mask | y range | z range |
|---|---|---|
| A | \(R+a_j\pm4.5\) | \([-2L,W+4]\) |
| B | \([-2L,W+4]\) | \(R+a_j\pm4.5\) |

At this station put the two rotating arms in the plane \(x=X_i-20\sigma\). Each arm is a tube of radius 1.5 around its radial segment, bonded to a shaft of radius 1.5. At each tip attach a probe of radius 1 around the segment parallel to x from that plane to \(X_i\), with rounded ends. A tube here includes its solid core. The mask travels away from the probe when becoming true. The sign-specific side from which the probe approaches is important. Mounting all probes from the same side would let some retreating masks hit their supports.

### Joining many lists to the same sliders

Translate successive selector columns by \(10L\) along y. Keep the same \(L\) throughout. Run each slider's common base along y under all columns, occupying \(z\in[-2L-3,-2L]\) and \(x\in[X_i+q_i-38,X_i+q_i+14]\). Mask A sits directly on this base. Connect B to it by an upright with the mask's x interval, local \(y\in[-2L-1,-2L+1]\), rising from the base to \(z=R+a_j\). Skip masks and arms at absent occurrences. Both signs attach to the same moving base. Each column's shaft joins its own arms across all x stations. All fixed guides, bearings and handles must stay outside these working volumes except for their declared guide contacts.

Several clearances check the construction.

* The two extrema of each \(f_\pm\) are \((1-\sqrt3)L\cdot2\) and \((3-\sqrt3)L\cdot2\), about \(-1.464L\) and \(2.536L\). Each minor tip coordinate stays between \(-1.465L\) and \(W+2.536L\). The latter is below \(R-4.5\) by more than \(0.464L+3\). A probe cannot hit the other mask. The shaft center coordinates lie between 0 and \(W+0.536L\).
* The arm centerlines stay in the convex hull of the shaft center and tips. Even their radii clear the bottom base and the upright. The smaller bound is \(0.535L-2.5>1\). At its own station an arm remains at least \(20-14-1.5=4.5\) from the mask in x. An endpoint-true mask clears its probe by \(24-14-1=9\).
* Moving bases and masks stay within 38 of their station in x. Neighboring stations leave 20 between those envelopes. Apart from the shared slider bases, a column's working solids stay between local \(y=-2L-2\) and \(y=5L+2\). The column pitch separates them.

The footprint grows linearly with maximum list length per column. For \(M=4\) the radius is 128 mm. The dimensions favor transparent bounds. Bearings, stop design, access, bending and actual print tolerances remain untested.

## Why the physical rule works

For \(\theta\le0\), \(f_+(\theta)\le0\). The A probe lies in the broad z range of every A mask. Choose the nearest address to \(u\), within 4. If its condition could be reported false, then \(d\le12.5\). The probe end center at \(X_i\) is inside the mask with margins at least 1.5 in x, 0.5 in y and 4 in z. This contradicts feasibility. For \(\theta\ge0\) the same argument uses B and \(v\). At zero both tests apply. This is why moving diagonally or passing a tipping point cannot take all witnesses away at once.

At \(-30^\circ\) B clears every B mask because \(f_-=2(3-\sqrt3)L>W+5\). At \(+30^\circ\) A similarly clears every A mask. Whenever a tested address is fixed at a true seat, its own mask has retreated and every other mask misses that probe laterally by at least \(8-4.5-1=2.5\). Thus the four motions in the handoff above are legal for any pair of true choices. During each turn both addresses are true.

For the counted rule, start at endpoints and switch a slider's report to right at 12.5 and back to left at 11.5. Count each changed report. At all times every list has a condition forced true even allowing either value in the overlap. Simultaneous report changes can therefore be serialized in any order. The 1 mm gap and uniform continuity on a finite time interval bound the number of switches. Every continuous play gives a legal single-flip walk of the same counted cost.

Conversely a legal flip leaves a common true condition in every list. The changed slider can occur at most once in a given list. At the endpoint where that condition is false, some other unchanged condition must hold. Park each selector diagonally at a common true address, turned left. The A probe clears the moving mask by lateral distance and B is withdrawn. Slide the bit through its whole stroke, then repeat. No witness flip is charged or required. If a list contains duplicates, discard repeated literals and drop a list containing both signs of one slider. An empty list is impossible.

The two proofs also give a conditional contact tolerance. Each forbidden probe center contains a common open ball of radius 0.5 in the nominal solids. Distinct working parts in the prescribed lifts have clearance greater than 1. If the bodies at every pose contain their nominal erosions and stay within their nominal dilations by \(e<0.5\) mm, the registered lift and exclusion arguments survive. This assumes the exact guided freedoms, accessible paths and separate guide clearances. It gives no guarantee about intermediate stranded poses under perturbation.

## Face puzzles and other selectors

For a finite simplicial complex on a nonempty ground set install one positive list of all elements and one all-negative list per minimal nonface. Being outside the complex is equivalent to containing at least one minimal nonface, by finiteness and downward closure. Hence the legal reports are exactly its nonempty faces. The distance theorem applies to every pair of registered faces, including disconnected pairs. The number of minimal nonfaces can itself be exponential.

The [triangular selector](../universal/triangle_selector.md) uses translation in a point, segment or triangle for up to three distinct inputs. Its [layout program](../../lab/triangle_selector.py) uses convex choices and its full configuration space preserves the cubical model up to homotopy. [Cam Bank](../puzzles/cam_bank.md) uses a single angular coordinate for three. The crossed arms trade two address translations and a short turn for arbitrary arity on one rigid selector. The construction needs neither a split into short lists nor a chain of moving binary witnesses. It leaves a choice of embodiment because selector movement is free in this particular score.

## Connected choices can still carry loops

Fix a legal endpoint setting in the exact nominal geometry. For a list let

\[
U=[0,W]\setminus\bigcup_{j\ \mathrm{false}}(a_j-5.5,a_j+5.5).
\]

The radius 1 probe and the 4.5 half-width give this exact exclusion in the active layer. Neighboring false intervals overlap. A consecutive run of true addresses gives one closed component of \(U\). Write \(r\) for the number of runs. Adjacent true addresses can merge, so counting all true addresses separately would overstate the result.

**The available selector poses at this setting have the homotopy type of the complete bipartite graph \(K_{r,r}\).** Cover them by the following closed sets. In the half \(\theta\le0\) use one set per component of \(U\) containing \(u\). In the half \(\theta\ge0\) use one per component containing \(v\). Within a left set, turn to \(-30^\circ\) at fixed \(u,v\). A stays clear and B only withdraws farther in y. The resulting rectangle contracts to a seat. The right sets contract symmetrically. Two sets on one side are disjoint. Every left-right pair meets in a rectangle at angle zero. These are compact semialgebraic sets using sine and cosine on the prescribed circle arc. The [closed-cover nerve theorem, Bauer et al., Theorem 4.10](https://arxiv.org/pdf/2203.03571#page=29) gives the claim. The graph is connected and has \(r^2-2r+1=(r-1)^2\) independent loops.

In particular every feasible endpoint selector pose can reach a true seat. In the nominal mechanism a feasible intermediate slider configuration can also be moved to its reported endpoints with the selectors held fixed. A mask moving toward false already spans the probe's full transverse disk at \(X_i\) because \(d\le12.5\). If clear there, it stays clear. A mask moving toward true recedes along x from the entire probe. This rules out stranded intermediate components in the nominal model.

**A loop that survives moving the sliders.** Use the complex with facets \(\{1,3\}\) and \(\{2\}\), and the positive list in order \(1,2,3\). Start on \(\{1,3\}\). The legal graph never reaches a face containing 2 in this component. Therefore slider 2 remains reported false along every path out of this start, and its positive mask always spans the probe disk at \(X_2\). Forget the other selectors and restore the slider endpoints to \(\{1,3\}\). This continuous projection retains a feasible positive selector since masks 1 and 3 now clear and mask 2 has the same blocking effect. Fixing the other selectors at true seats supplies a section. The positive selector fiber is thus a retract of the path component. Its \(K_{2,2}\) loop survives although the corresponding three visible faces form a path. Equal visible distances alone cannot certify the topology of a physical embodiment.

## How many coordinates would contractible choices require?

There is a sharp limit for one independently tested list. Suppose the selector's fixed guide is a compact semialgebraic subset of \(\mathbb R^d\). Each true condition withdraws its obstruction entirely. Each false condition \(i\) alone restricts the selector to a closed semialgebraic set \(C_i\) within the guide. Combined restrictions are intersections. Require **every** nonempty truth pattern to have a nonempty contractible selector space, while all false must be impossible. Then

\[
d\ \ge\ m-1.
\]

This is an application of the [topological Helly principle](https://monge.univ-mlv.fr/~colinde/pub/08helly.pdf#page=2). Here is a proof for the closed contact convention. For \(m\ge2\) all proper nonempty intersections of the \(C_i\) are contractible and the total intersection is empty. Their nerve is the boundary of an \((m-1)\)-simplex. By the same closed-cover theorem their union has nonzero reduced homology in degree \(m-2\). Triangulate a large enclosing cube compatibly with the union, using [semialgebraic triangulation, Theorem 4.9](https://arxiv.org/pdf/2203.03571#page=29). A subcomplex has no chains above dimension \(d\). A reduced cycle in dimension \(d\) would already bound in the contractible cube, whose triangulation has no \((d+1)\)-simplices. Thus no nonzero such cycle exists and \(m-2<d\). The one-condition case is immediate.

The bound is attained in the abstract contact model. Use the simplex \(\lambda_i\ge0,\ \sum_i\lambda_i=1\) and let each false condition require \(\lambda_i\le1/(2m)\). All false would force the sum below one. Every other pattern contains a true corner and is convex. This proves sharpness in coordinate count without claiming one rigid part can realize an arbitrary-dimensional simplex.

The triangular plate reaches the bound for three conditions. The crossed arms use a guide box with three coordinates, so for five or more independent conditions some endpoint fiber must lose contractibility under the assumptions above. The bound alone does not force a loop specifically. It concerns the ambient Euclidean guide coordinates and universally available endpoint patterns. It does not apply unchanged to a circular guide described by one periodic angle, or when true conditions impose further restrictions.
