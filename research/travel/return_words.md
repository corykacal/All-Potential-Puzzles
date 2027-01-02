# One crossing and one return determine every budget

A sliding pin can cross at heights 1, 2 or 3. Each unit of rail or pin travel costs one. **At budget 11 there are eleven different ways to finish up to continuous deformation.** Replace the pin by three independent handles priced at 1, 2 and 3. Each crossing costs exactly as much as before, yet only three families remain at 11.

The missing information is the price of switching between heights. There is an exact two-way theorem here, valid even with unboundedly many opportunities to reverse the rail. Measuring each single crossing and each trip out, back and out again recovers all the data needed to predict the solution spaces at **every** budget.

~~~console
python -B lab/return_words.py --heights 1 2 3 --budget 11
python -B lab/return_words.py --heights 1 2 --budget 9
python -B lab/test_return_words.py
~~~

## Reduced words and their prices

Use the [gate model](../gates/gate_boundary.md#model-and-joint-travel-allowance) with distinct nonzero settings $z_1,\ldots,z_k$ and reset pose $z_0=0$. The outer handle region is compact and convex in the nonnegative orthant. The rail goes from 0 to 3. While $1<q<2$ the handles must be at one of the listed settings. A crossing may be reversed. Ask which successful timed plays can deform into one another without exceeding any travel limit.

Write $P$ for the vector of rail prices. On meter $j$ the distance between settings is

$$
d_j(a,b)=\sum_i c_{ij}|z_{ai}-z_{bi}|,\qquad c_{ij}>0.
$$

A word $w=a_1\ldots a_n$ lists completed traversals of the open gate, including backward ones. The first goes forward and the directions alternate. Cancel any adjacent equal letters until none remain. A reduced word has positive odd length. Its minimum total costs are attained simultaneously, with vector

$$
T(w)=(n+2)P+\sum_{i=0}^{n}d(a_i,a_{i+1}),\qquad a_0=a_{n+1}=0.
$$

**Theorem.** At every vector of finite travel limits $B$, the space of all successful plays strongly deformation retracts to one representative per reduced word with $T(w)\le B$. The same deformation works at every budget. Increases of limits just add words. Each old word retains its identity.

## Proof using a tree of rooms

The two closed rooms are products of the outer region with the rail intervals $[0,1]$ and $[2,3]$. For each label a segment connects one point of the left room to one point of the right room. Its endpoints are $(1,z_a)$ and $(2,z_a)$. This describes the original configuration space exactly.

Unfold this space. Use one room for every finite reduced word, starting with the empty word on the left. At every room the segment with label $a$ leads to the room obtained by appending $a$, cancelling the last letter if equal. Even lengths give left rooms, odd lengths give right rooms. Each nonempty word has a unique parent obtained by dropping its last letter, so the incidence graph is a tree. Forgetting the word gives a covering map. Near an attachment the same room neighborhood and incident segment occur on each sheet.

Lift every play starting at the same point in the empty room. Lifting is continuous on timed paths with the uniform topology. To see this near a given path, subdivide time into finitely many closed intervals whose images lie in evenly covered neighborhoods. Nearby paths use the same sequence of inverse branches. At their common endpoints restrict to smaller neighborhoods on which successive branches agree. The lifted endpoint is locally constant among copies of the goal. It records exactly the reduced word. In a finite budget there are only finitely many complete traversals since each spends a positive rail charge. Unfinished excursions never change the terminal room.

Give each lifted room its Euclidean length metric and each segment length one. There is a unique shortest route from the start to any lifted point. Follow the tree and use straight segments between the mandatory attachment points in each room. A detour has to return to the very point where it left. These constant-speed routes depend continuously on the target. Indeed every bounded ball is contained in a finite tree of compact rooms. For a convergent sequence of targets the routes are equicontinuous and have convergent subsequences. The limit of any such subsequence is the unique constant-speed shortest route to the limit target.

The same route minimizes every travel meter. For each mandatory piece the variation of each coordinate is at least the absolute displacement. Straight interpolation attains equality for every coordinate. Any lifted path must visit the mandatory points in order, so adding these lower bounds is legitimate even for a path with additional excursions. For a terminal room on the right, the rail contribution is $n$ traversals plus the two end units. The handle contribution is exactly the successive distances in the formula.

At deformation time $s$, replace the lifted path on $[0,s]$ by the constant-speed shortest route from the start to its current point at $s$. Leave the suffix unchanged and project down. At $s=0$ do nothing. This varies continuously, including at zero because the length of the replacement prefix tends to zero with the distance of its endpoint from the start. Every meter is nonincreasing relative to the original play. The canonical shortest routes are fixed at every step. At $s=1$ only the representative for the terminal word remains. This proves the theorem.

The proof also works for a finite graph of compact convex rooms joined at specified points by positive-length segments, with starts and goals fixed in rooms. Use the tree of reduced edge paths and the corresponding list of mandatory points. Charge positive weighted coordinate variation in each room and positive cost per distance on each segment, adding costs on successive pieces. The tree contraction uses that the attachments are points. Sliding interfaces require [other tests](../universal/universal_interfaces.md). For broader geometric background see [the gluing theorem for spaces of nonpositive curvature](https://anton-petrunin.github.io/invitation/invitation-CAT.pdf#page=31).

## What the short measurements recover

Keep the rail price fixed. Label the settings so that crossing words can be compared. For distinct $a,b$,

$$
d(0,a)=\frac{T(a)-3P}{2},\qquad
d(a,b)=\frac{T(aba)-T(a)-2P}{2}.
$$

Therefore the table of individual crossings and one return per unordered pair is a complete test for equality of the **word-labelled** diagrams at all budgets, up to natural homotopy equivalence. Necessity follows by reading off the first affordable vector for each named word. Sufficiency follows from the formula and deformation. This does not classify diagrams in which word names can be forgotten.

Conversely, a proposed collection of distance matrices comes from some common nonnegative handle settings with positive meter prices precisely when there is one collection of cuts of the label set separating every pair including the reset, each with a strictly positive weight on every meter, whose weighted separation counts give the matrices. Orient cuts away from label zero. For necessity, slice each physical coordinate at its finitely many distinct levels. Each positive gap contributes the set of labels at or above its upper endpoint, weighted by the gap times the corresponding unit price. Drop constant coordinates. For sufficiency, use one binary handle for each cut, set it to one on the indicated labels and charge the specified weights. The ambient box can be the unit cube.

The one-meter decomposition is the classical [cut cone description of finite Manhattan metrics](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Avis/avis.cutcones.pdf#page=1). Here strict positivity couples the meters. For example two meters may both report distances 1 and 2 to reset, with the first reporting distance 1 between the settings and the second reporting 3. Each is separately possible. The second forces disjoint positive coordinate supports, which would also give 3 on the first. No simultaneous realization exists. For a finite decision procedure enumerate common cut families and solve the resulting linear equations with positive unknowns on each meter.

## Predicting without a rail calibration

Suppose the experimenter only sees total travel charges. The same single trials and one return per unordered pair still predict **every labelled reduced-word price**. Put $E(a,b)=T(aba)-T(a)=2P+2d(a,b)$ for $a\ne b$. This is symmetric. Direct substitution gives the identity on each meter

$$
2T(a_1\ldots a_n)=T(a_1)+T(a_n)+\sum_{i=1}^{n-1} E(a_i,a_{i+1}).
$$

Recovering the physical distances separately requires more information. Force three complete traversals through **the same** opening without cancellation. Their minimum bill exceeds the single bill by $2P$. This is an extra experiment because the word $aaa$ would normally reduce to $a$.

Decrease the rail price on each meter by $2\delta$ with $0<2\delta<P$ componentwise. Add a unit handle raised at every crossing with price $2\delta$ and one unit handle per label with price $\delta$, raised only at that label. For a reduced word of length $n$, the shared handle costs $4\delta$ and the private ones cost $2n\delta$. This exactly pays the difference in rail costs. The new layout can have overlapping positive supports even when the original had none.

For example start with rail price three and a private unit handle priced at one per label. Compare rail price one, a common handle priced at two and private handles priced at two. Both cost $5n+6$ for every reduced route. The forced three-pass experiment costs 17 and 13 respectively.

## The first lost word

Replace each $z_a$ by a separate unit handle of price $d(0,a)$. This leaves individual crossings unchanged. A switch between distinct labels now costs $d(a,0)+d(0,b)$, increasing by twice the weighted sum of the coordinatewise minima of $z_a$ and $z_b$. All increases vanish exactly when the positive supports of all distinct settings are disjoint.

Otherwise the minimal budget vectors at which the replacement loses a component are precisely the undominated $T(abc)$ among reduced triples containing a switch with positive overlap. Indeed every such triple is lost at its original minimum. Any lost longer word contains an affected switch in some consecutive triple. The triangle inequality bounds the cost of this triple by the original word cost after replacing the two outside portions by direct movements to and from zero. If that subword starts with a backward crossing, the same labels can be played starting forward because the two rooms have identical handle ranges and prices. Thus no longer word yields an earlier first loss. A lost word itself can become affordable again as budgets grow.

The [enumerator](../../lab/return_words.py) prunes a prefix once even a direct reset exceeds a limit. The [tests](../../lab/test_return_words.py) compare against unreduced traversals costed directly from poses, recover distances with short words and check the two-height failure at nine. The cut-family decision procedure is a mathematical consequence. The software takes actual poses and prices. The continuous proof has not been formalized in Lean or tested in hardware.

## What Lean checks

[ReturnWords.lean](../../proofs/ReturnWords.lean) checks cancellation, uniqueness of the reduced form and the equivalence between agreement on short tests and agreement at all budget vectors in the discrete integer model. It also checks rail ambiguity, calibration by a forced backtrack, the common binary cut representation, the minimal lost budgets and the disjoint-support criterion for independent handles. The argument for arbitrary real prices and the passage from continuous motions to these words are separate mathematical steps.
