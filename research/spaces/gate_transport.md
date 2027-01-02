# Hiding a product from any fixed number of switches

Choose two numbers, the observation limit $k\ge2$ and the number $n\ge1$ of entrances and exits. There are two gate puzzles with the following properties.

* Their complete configuration spaces are homotopy equivalent.
* Their optimal motion spaces have isomorphic integral homology groups in all degrees. Their suspensions are homotopy equivalent too.
* Every joint histogram of the gate and any $k$ numbered switches agrees exactly on shortest flip orders. A particular $k+1$ switches suffice to distinguish them.
* Their optimal motion spaces have different cohomology rings. Putting one type on the diagonal and the other everywhere else forces **exactly $n$ point landings** in the [station problem](../boards/dock_rank.md). A machine using the same type throughout needs only one and gives the same masked measurements.

Here the first claim concerns the individual gate puzzles. The last concerns a table of trips in a larger assembly. The observation guarantee concerns registered timings. A player inspecting the entire mechanism sees more.

## How to build the pair

Let $d=k+1$ and $L_0,L_1$ be the [sharp gate links](face_trade.md) on $2d$ labels. The two complexes agree except on the full transversals choosing one member of each consecutive pair. Their parity selects the board. Both are connected and $k$-dimensional. Their top mod-two Betti numbers are respectively zero and one.

For $i=0,1$ make three pieces

$$
X_i=(L_i\times S^1)\vee L_{1-i}\vee\Sigma L_{1-i}.
$$

Use a three-edge circle and two isolated poles for the suspension. The suspension consists of two cones with the same base. For the wedge identify vertex 1 of both copies with vertex $(1,0)$ in the product. This uses $10d$ numbered controls. For the product use the [staircase triangulation](https://arxiv.org/pdf/math/0508180#page=4). A face is a set of distinct pairs $(v,c)$ ordered simultaneously in both coordinates, whose projections are faces in the respective factors. Use the natural order on the numbered vertices and $0<1<2$ on the circle.

**A smaller gluing uses $8d+1$ numbers.** Start with the set of first choices. Replace the first choice of pair two by the second choice of pair one. The resulting nontransversal $d$-set $C$ is a face of both links by the common cap rule. Identify the entire simplex $C$ across the plain copy, the suspension equator and the level-zero slice of the product. Identify the north pole with $(\max C,1)$. This makes the product and suspension share a full simplex on $d+1$ vertices. No other vertices are identified. The unglued total $10d+2$ drops by $2d+1$. Collapse that common larger simplex to a point. Its intersection with the plain copy is $C$. Each collapse is a homotopy equivalence by contractibility and the subcomplex condition, so the type is still $X_i$.

In either version a state with the gate on allows exactly the faces just described. With the gate off require only that some number is on. Start with just the gate. Finish with all numbers and no gate. The [one-gate theorem](face_gate.md#one-gate-for-any-finite-complex) identifies the optimal continuous motion type with $X_i$ and the whole space with $\Sigma X_i$. This uses the ideal face mechanism and monotone shortest motions. Exponential lists of forbidden groups would be poor evidence about hardware size. The count above is for numbered controls.

## Why timing fails

Call a face special if its projection onto the underlying paired labels in its piece is a full transversal. The poles contribute no paired label. Every face common to multiple pieces is fixed because it projects into the nontransversal simplex $C$ or the common vertex. In particular a special face belongs to just one piece.

Fix the watched labels. In each piece at most $k$ of the $d$ underlying pairs are represented by watched vertices. Choose a missing pair in that piece. On each special face change the choice at that pair everywhere it occurs. Fix all other faces. In the product a label may occur on two levels. Since the two possible labels are consecutive, changing both occurrences preserves the entire staircase order, without affecting any watched label. The parity changes and applying the rule again reverses it. Thus this is an involution between the two face lists preserving size and intersection with the watched set.

Each nonempty gate face of size $r$ contributes all permutations of its $r$ numbers before the gate and all permutations of the remaining numbers after. The involution therefore preserves the exact observed slot histogram, with multiplicity. Conversely choose the $d$ first labels at product level zero. They can be raised together before gate release on the even product only. This proves sharpness for these boards.

## Why homology and even the whole space agree

The [suspension splitting of a product](https://arxiv.org/pdf/0711.4689#page=7) gives

$$
\Sigma(L_i\times S^1)\simeq\Sigma L_i\vee S^2\vee\Sigma^2 L_i.
$$

Reduced and unreduced suspensions agree up to homotopy here. Suspending the entire construction gives the same wedge on either side, one $S^2$ and one copy each of $\Sigma L_j,\Sigma^2 L_j$ for $j=0,1$. In particular the unsuspended spaces have the same integral homology, including any torsion.

## What the product still records

Work over the field of two elements. For any connected space $Y$ of finite cohomological type put

$$
q_d(Y)=\dim\left(H^d(Y)\Big/\sum_{a=1}^{d-1} H^a(Y)\smile H^{d-a}(Y)\right).
$$

This counts the dimension left in degree $d$ after removing the span of products of positive-degree classes. In a product of connected spaces all mixed terms of degree $d$ are already products. Restriction to either factor recovers the corresponding quotient there. Thus [Künneth](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=227) makes $q_d$ additive on products and $2^{q_d}$ multiplicative.

In the product summand of $X_i$ all degree-$d$ classes are products of a degree-$k$ class and a circle class. The plain summand has no classes this high. On the suspension, positive-degree products vanish. Indeed the two factors lift to relative cohomology against opposite contractible cones, so the product lifts relative to their union. Classes on different wedge summands also multiply to zero. Therefore

$$
q_d(X_i)=\dim H^k(L_{1-i})=1-i.
$$

The weights 2 and 1 give the [rectangle obstruction](../boards/dock_rank.md#a-test-using-products) in every observation order. This yields an arbitrarily large memory requirement with matched histograms and equal homology groups. It remains a bound on separate point poses at a freely spliced cut. A sliding interface or a controller carrying extra history changes the model.

## What the new Lean proof covers

[GateTransport.lean](../../proofs/GateTransport.lean) proves the involution, transport of legality and equality of all Boolean test counts on masked reports of complete duplicate-free lists of tagged records. To present a face, assign it to the first piece containing it in product, plain, suspension order. List the paired vertices by label and then by level, placing a pole last as fixed decoration. Take level zero outside the product. Decode a watched vertex by its pair within that piece, using an unused index for a pole or a vertex absent there. Extra unused levels of the encoder can repeat the level-zero ID. For full transversals the support pattern requires the allowed levels and decorations, including the circle face test. The common branch handles all other legal faces with the ownership rule. In both layouts every face belonging to more than one piece misses a pair, so ownership never removes a special record.

The correspondence between these geometric faces and the tagged lists is a mathematical argument. So are the passage from face counts to flip orders, the cohomology calculation and the physical interpretation. The [separate Lean bound](../../proofs/DockRank.lean) assumes the numerical products at a winning dock.

## Reproduce and challenge the result

Run `python -B lab/gate_transport.py 3 --compact` or omit `--compact` for the simple wedge. The [generator](../../lab/gate_transport.py) reports the order count for one gate. The [checks](../../lab/test_gate_transport.py) reduce binary coboundaries and evaluate all complementary-degree products of cohomology basis representatives. They compare the number of faces of every size containing each subset of at most $k$ labels. Inclusion-exclusion recovers every exact watched intersection. A second test directly counts the four placements relative to the gate for each watched pair at $k=2$.

| $k$ | Numbered controls in the smaller board | Nonempty gate faces | Betti numbers on both sides | Top quotient dimensions |
|---|---:|---:|---|---|
| 2 | 25 | 456 | 1, 6, 6, 1 | 1 and 0 |
| 3 | 33 | 2,108 | 1, 1, 43, 44, 1 | 1 and 0 |
| 4 | 41 | 10,064 | 1, 1, 0, 205, 206, 1 | 1 and 0 |

[Pinched Gate](../gates/pinched_gate.md) gives a much smaller example for two watched labels. The [classical torus and wedge example](https://arxiv.org/pdf/1706.06019#page=10), staircase products and the suspension splitting all have precedents. The construction here combines them with a balanced gate rule at arbitrary observation order and the station memory theorem. No claim of historical priority, minimal size or tested hardware is made.
