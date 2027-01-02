# How many controls must change to select every complex?

Fix four labeled stages. A player can split a unit of motion equally among any nonempty subset of them. Keep the paths for these fifteen trials fixed. We can vary **six** travel limits to select any of the 167 possible downward closed families of trials. This also gives the full requested topology of successful motions. Five adjustable upper limits cannot do it, even with an arbitrary number of permanent restrictions.

## What must be preserved

Take $n\ge1$ labels. A complex here is a downward closed family of **nonempty** subsets. Labels can be unused. The empty family has empty realization. A fixed apparatus is required to supply

1. One specific trial path $p_F$ per nonempty subset $F$, unchanged between challenges.
2. For every complex $K$, a vector of upper limits admitting $p_F$ exactly when $F\in K$.
3. A monotone choice of limits under inclusions, with the diagram of **all** affordable timed solutions naturally equivalent to the diagram of the geometric complexes. The trials should map to the corresponding face barycenters.

The cost is the number of independently listed scalar upper limits that change. A limit compares a fixed path reading with a threshold. There can be any number of other fixed rules. A single switch that selects a whole vector counts by the number of varying comparisons, even if implemented with one button.

**Theorem.** The exact minimum is
$$
W=\binom{n}{\lfloor n/2\rfloor}.
$$
The upper bound uses a three-dimensional solid, a translating point or a solid piece held in fixed orientation, two permanent axis limits and $W$ varying linear projection limits. The lower bound needs only the first two requirements.

## A lower bound from the trials

Take $r=\lceil n/2\rceil$. For every $r$-set $F$, request the complex of all sets **not containing** $F$. Trial $p_F$ fails. It passed all permanent tests in the full simplex. Some adjustable reading must therefore be strictly larger on $p_F$ than on every other middle trial, since all those pass here. One reading cannot have two distinct strict maxima. This needs $W$ readings, including at least one when $n=1$.

This is related to the classical equality between dimension of a finite distributive lattice and width of its join irreducibles, [Dilworth's theorem as stated in Proposition 4.2](https://www.mat.univie.ac.at/~maschenbrenner/pdf/VC%20Density,%20II.pdf#page=19). Here the lattice consists of ideals in the nonempty Boolean poset. The direct trial argument works even if no monotone choice of settings is required. The extra question is whether actual projected travel through one solid attains the bound.

## Weighted slots

Start from the [solid with measuring slots](../universal/solid_surface.md#the-solid). Use exactly its endpoints, contact rule, waiting, backtracking, uniform topology and global total variations. In slot $j$ of stage $i$, replace the required midpoint rise by
$$
f_{ij}(y)=w_{ij}\phi(y),\qquad 0\le w_{ij}\le1,\qquad
\phi(y)=\min(1,(n+1)y).
$$
Use rational gains. The width proof still holds because $0\le f_{ij}\le1$. The same two axis caps force unique settings $u_i\ge0$ summing to one. In the signed variation bound only the chosen slot's midpoint term changes. Each other slot remains monotone in this projection on the witness, since adjacent slopes differ by three. The simultaneous minimum reading is now
$$
V_{x-3jz}=C_j+2\sum_i w_{ij}\phi(u_i).
$$
The [straightening proof](../universal/solid_surface.md#straightening-through-the-solid) still applies. At fixed $y$ the lower and upper slot bounds are nondecreasing in height since the slopes are at least $3-2$. The nested Lipschitz bounds used to [replace the point by a moving solid](../universal/probe_tips.md#six-tips) do not increase either.

Set the cap to $C_j+2b_j$. The resulting complex consists of those $F$ satisfying
$$
\sum_{i\in F}w_{ij}\le b_j\quad\text{for each }j.
$$
Indeed all weights supported on such a face are affordable. Subtract $1/(n+1)$ from the settings, clip at zero and normalize. Some coordinate survives. Every survivor was already charged its full weight, so their support is allowed. Interpolation to the trimmed settings only decreases readings on small coordinates and can never raise a fully charged one. Restricted to the complex this homotopy stays in each starting face. All formulas commute with increases of allowances. Use the constant horizontal speed witness with $u_i=1/|F|$ on $F$ and zero elsewhere as $p_F$. Its charges attain the indicated face sums, and trimming fixes this barycenter.

## One reading per chain

Use the classical [de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk chain partition](https://pure.tue.nl/ws/files/4373475/597494.pdf). Begin with the empty set alone. When adding a new label $e$, replace a chain $c_0\subset\cdots\subset c_t$ by
$$
(c_0,\ldots,c_t,c_t\cup\{e\}),\qquad
(c_0\cup\{e\},\ldots,c_{t-1}\cup\{e\}).
$$
Omit the second chain when $t=0$. The two copies are partitioned, successive sizes differ by one and endpoint sizes still sum to the ground set size. Thus each final chain meets the middle level once. There are $W$ chains.

For each chain order the labels by first appearance, breaking ties by label. Every chain member is a prefix. Assign the label in position $k$ weight $2^{1-k}$. Look for the first nonempty chain member $F$ missing from $K$.

* If there is none, allow the sum of all weights.
* Otherwise allow the sum on $F$ minus $2^{1-n}$.

This single test rejects exactly the supersets of $F$. Omitting even the last label of the prefix loses at least the weight of the entire remaining tail plus $2^{1-n}$. Every absent face contains the first absent member of its own chain. No present face can contain an absent one. This proves the upper bound. The limits are monotone because growing $K$ can only postpone the first absence. Conversely the named trials detect any missing inclusion.

## What survives without named trials

Suppose we only require monotone settings and natural agreement of the maps on reduced homology over the two-element field. For $n\ge3$ at least
$$
\binom{n-1}{r-1}=\frac{r}{n}W
$$
adjustable readings are still necessary.

Take as base $D$ all nonempty sets of size less than $r$. Fix a label $o$ and index by the $r$-sets containing $o$. Let $A_F$ add just $F$ to $D$, and $B_F$ add all indexed faces except $F$. In $D$ the boundary of $F$ gives a reduced homology class in degree $r-2$. It dies in $A_F$ and survives in $B_F$, because the facet $F\setminus\{o\}$ occurs in no other indexed boundary. This includes differences of two points in reduced degree zero.

If the caps of $A_F$ were below those of $B_F$, the inclusion from the common base into the latter would factor through the former. This contradicts the two images of the class. Hence some coordinate must be strictly higher at $A_F$ than at $B_F$. For $F\ne G$ both cross inclusions $A_F\subseteq B_G$ and $A_G\subseteq B_F$ hold, so one coordinate cannot witness both strict reversals. Compare the [merger obstruction](resource_dimension.md#a-sharp-count-for-any-number-of-probes). This leaves a factor of at most two in the minimum when only the natural maps matter. Agreement of individual homotopy types alone is a different question.

The [binary order theorem](flat_orders.md#stronger-lower-bound-without-named-trials) improves this lower bound by at least one when $n\ge4$. It uses all the boundary dependencies instead of restricting to faces through one vertex. There are now [sharp results for a fixed number of dial positions](flat_packing.md) and stronger [unrestricted bounds](flat_packing.md#more-independent-obstructions).

## One adjustable reading per grade coordinate

There is another economy when only a specified finite diagram is wanted. Use the [grade and face poset](filtration.md#the-finite-diagram-theorem) for a finite set of tuple grades with strictly commuting simplicial maps. Include one stage per pair $(h,\sigma)$ of grade and nonempty face. For each incomparable pair use a permanent slot of weight one on the pair and zero elsewhere with allowance one. Thus a permitted support is a chain.

For coordinate $j$ sort its distinct values and number them $0,\ldots,L_j$. Write
$$
a_j(v)=(n+1)^{\operatorname{rank}_j(v)-L_j}
$$
where $n$ is the number of stages. Give a stage at grade $h$ weight $a_j(h_j)$ in this coordinate's slot. At query grade $g$ allow $n a_j(g_j)$. All eligible stages together fit. A single stage above $g$ in that coordinate costs at least $(n+1)a_j(g_j)$ and fails. Hence after trimming the permitted supports are exactly the chains at grades below or equal to $g$.

The [commuting projection and level sections](filtration.md#the-finite-diagram-theorem) now give the desired natural equivalence, including vertex mergers. If every level is empty use one dummy stage with a permanent zero allowance on its full weight and no variable charge on it. The adjustable caps can still record the grade order. Constant coordinates need no adjustment. Permanent pair tests can be quadratic in the number of stages. This is a bound on varying limits only. For smaller fixed costs see [the stable construction](stable_diagrams.md) and the [bound by chain height](incidence_limits.md#the-graded-construction).

## Reproduce and challenge

Run these from the repository root.

~~~text
python -B lab/face_meters.py 4 3 6 12 9
python -B lab/test_face_meters.py
~~~

The four masks give the edges of a square with no filled triangle. The [constructor](../../lab/face_meters.py) returns 112 convex regions and caps $(804,2,2653/4,2269/4,2075/4,2079/4,2269/4,2651/4)$. The first two never change. Raising all other allowances to their full sums fills the simplex.

The [tests](../../lab/test_face_meters.py) compare actual rational path readings and every ordered pair of settings for all 2, 5, 19 and 167 complexes for one through four labels. They check chain partitions through ten labels, three diagrams with nonempty stages and an all-empty diagram. These finite checks complement the mathematical proofs. No Lean proof of this meter count, priority claim or physical trial is implied. The two permanent caps are exact and the smallest normalized slot difference in this recipe can be exponentially small. For a sharper range and the tradeoff with a finite number of available settings, see [the product test](../tracks/detents.md#the-product-test).
