# When a return through the gate changes the solution space

A single sliding handle may cross a gate at height one or two. Replace it by two mutually exclusive handles with the same two prices. Every crossing setting still has the same price. Yet at total travel nine the single handle admits a new family of plays that the pair cannot reproduce. **All smaller travel limits agree.**

The [gate conversion](gate_roundtrip.md) compares spaces of timed solutions, including pauses and reversals. Here we strengthen the comparison in three ways.

* A single deformation preserves the projected setting and all its prices simultaneously, independently of the caps.
* The bound for complete plays uses all meters jointly and includes equality. A finite test can certify larger budgets, and detects the first failure in the two-height example.
* A wider gate permits zero settings in the source while keeping every output control price positive.

## Model and joint travel allowance

The rail $q$ runs from zero to three. The handle vector $z$ starts and finishes at zero in a compact convex outer region of the nonnegative orthant. When $1<q<2$ it must lie in $Z$, a nonempty finite union of compact convex cells $C_i$ within that region. Touching either rail boundary is allowed. All plays are continuous on $[0,1]$ with the uniform topology. Charge meter $j$ according to

$$
P_j\,\mathrm{Var}(q)+\sum_k c_{kj}\,\mathrm{Var}(z_k)
\le B_j=3P_j+2A_j,\qquad P_j,c_{kj}>0.
$$

Write $L_j(u)=\sum_k c_{kj}u_k$ and

$$
K_d=\{u\in Z:L_j(u)+dP_j\le A_j\text{ for every }j\},\qquad
R=\max_{u\in Z}\min_j\frac{A_j-L_j(u)}{P_j}.
$$

A canonical play raises the handles linearly to $u\in K_0$ at the left end, crosses at that setting, then lowers them linearly at the right end. Each step takes one third of the time. The number $R$ is the largest affordable extra backward travel with a single fixed crossing setting. For polytopes compute it by maximizing $d$ over each cell with the linear inequalities for $K_d$, then taking the largest result.

**Theorem.** If $R\le1$, inclusion of canonical plays is a homotopy equivalence onto the space of all affordable plays. For $R<0$ both spaces are empty. The inclusion commutes with changes of budget throughout this range. The same holds at any additional budgets passing the test below.

This improves the separate-meter condition. For example, take $Z=\{(x,1-x):0\le x\le1\}$ with prices $L_1=1+2x$ and $L_2=3-2x$ along that segment. With rail prices four and both total limits 24, both caps are six. The two individual minima of one give apparent extra allowances $5/4$. Jointly $R=1$ at $x=1/2$. The original `in_path_window` flag of the [compiler](../../lab/poly_gate.py) tests the stricter separate-meter condition.

For a play define $M_k=\max_t z_k(t)$ and $D=\max_{s\le t}(q(s)-q(t))$. Some setting of the play lies in $Z$ and is coordinatewise at most $M$. The motion out and back costs at least twice each maximum, and the rail variation is at least $3+2D$. Consequently

$$
D\le\frac{\mathrm{Var}(q)-3}{2}\le R,\qquad
L_j(M)+DP_j\le A_j.
$$

For $D<1$ the [continuous cut and deformation](../spaces/filtration.md#how-to-cut-a-path-with-multiple-attempts) apply directly. The question is how to remove complete returns when $D$ can reach or exceed one.

## A finite test for complete returns

Assume $R\ge1$. For each nonempty set $S$ of cell indices, perform the following test.

1. Look for $M\ge0$ with $L_j(M)+P_j\le A_j$ for all $j$, and for each $i\in S$ a point $u_i\in C_i$ with $u_i\le M$ coordinatewise.
2. If the first step succeeds, require one point $v_S$ in the intersection of the cells in $S$ satisfying, on every meter,

$$
L_j(v_S)\le\max\left(A_j-RP_j,\min_{i\in S}\min_{u\in C_i}L_j(u)\right).
$$

A common point in $K_R$ always works. The second allowance also permits, for example, keeping an expensive isolated setting unchanged when no other setting can be reached on the same play.

For polytopes these are linear feasibility tests. The number of subsets can grow exponentially. Passing all tests suffices for the theorem. A failed test alone does not imply that the topology changes.

**Why equality always passes.** Suppose $R=1$ and step one succeeds. If $u_i\ne M$, positivity gives $L_j(u_i)<L_j(M)$ on every meter. This would give a setting of joint allowance strictly greater than one. Thus all $u_i=M$, and this point itself passes step two.

**A continuous choice near complete returns.** Call a set $S$ good when it has a point as in step two, and choose one such point $v_S$. There exists $d_0$ with $0<d_0<1$ such that every bad set still fails step one with $P_j$ replaced by $d_0P_j$. Otherwise a sequence of feasible witnesses approaching one would have a convergent subsequence. There are finitely many sets, and all coordinates of the candidate maxima are bounded by the positive prices. The limit would violate the test.

For a play with $D\ge d_0$, let $I(M)$ consist of the cells meeting the box $[0,M]$. This set is nonempty and good by the maximum estimate. We need a choice that varies continuously even when the set of cells changes. Let

$$
H_i=C_i+[0,\infty)^n,\qquad
w_S(M)=\min\big(\{1\}\cup\{\operatorname{dist}(M,H_i):i\notin S\}\big),
$$

where $n$ is the number of handle coordinates. Each $H_i$ is closed by compactness of $C_i$. The weight is positive exactly when $I(M)\subseteq S$. Define

$$
v(M)=\frac{\sum_{S\ \mathrm{good}} w_S(M)v_S}{\sum_{S\ \mathrm{good}} w_S(M)}.
$$

The denominator is positive because $S=I(M)$ contributes. The average lies in **every** cell meeting $[0,M]$ by convexity. In particular it lies in $Z$. For each contributing $S$, at least one of its cells meets $[0,M]$. The minimum in step two is therefore at most $L_j(M)$. Thus $L_j(v(M))\le\max(A_j-RP_j,L_j(M))$ on every meter. This gives a continuous replacement compatible with every gate setting of the play, without choosing any crossing time.

## Removing the returns

For a rail path define

$$
h(t)=\min\left(1,\max\left(3t,\max_{s\le t} q(s)\right),\max\left(3(1-t),\max_{s\ge t}(3-q(s))\right)\right).
$$

The middle term increases weakly and the last decreases weakly. The profile runs from zero up to one and back to zero with variation exactly two. It equals one whenever **any** convex combination of $q(t)$ and $3t$ lies inside the gate. Indeed then one of the two readings exceeds one and one is below two. The formula depends continuously on the input path.

Choose $d_0<d_1<1$. Let $f(D)$ rise linearly from zero to one on $[d_0,d_1]$ and stay constant beyond the endpoints. Let $g(D)$ likewise rise from zero to one on $[d_1,1]$. Use the original value of $D$ throughout.

1. With the rail fixed, interpolate the handle path toward $h(t)v(M)$ by fraction $f(D)$. Skip this step wherever $f=0$. The full replacement is affordable since its cost on meter $j$ is $P_j\mathrm{Var}(q)+2L_j(v(M))$. This is at most $B_j$ by the two bounds $\mathrm{Var}(q)\le3+2R$ and $P_j\mathrm{Var}(q)+2L_j(M)\le B_j$. Interpolation respects each cap by convexity of variation. At any interior rail time both handle settings belong to a common cell. Elsewhere the convex outer region suffices.
2. Interpolate the rail toward $3t$ by fraction $g(D)$, holding the resulting handles fixed. Whenever this step moves the rail, step one completed the full replacement. Thus even at newly exposed gate times the handles are at the legal setting $v(M)$. Rail variation cannot increase.

These operations are continuous in the uniform topology. At $D=d_0$ the first fraction vanishes and the candidate replacements are bounded. The new largest drop is at most $(1-g(D))D$, which is strictly below one even when the original drop exceeded one. Canonical plays were untouched.

On the resulting plays use the continuous cut, followed by the deformation to canonical plays. The composite retraction returns the original setting on every canonical play. This proves the theorem. The homotopy can depend on the limits. The inclusion of canonical plays is the same map at every limit, so it gives the natural comparison of diagrams.

**Transfer.** In the [polytope replacement](gate_roundtrip.md#the-exact-replacement), $F$ preserves every price and has a section, so $R$ is unchanged. In the [box replacement](gate_roundtrip.md#one-handle-per-box-intersection), $F$ preserves prices and the lift never increases them, which also gives equality of $R$. Thus both replacements work on all timed plays through $R=1$. Beyond one check the finite test on both sides independently.

## The two-height puzzle

The [all-budget classification](../travel/return_words.md) extends this example to any finite list of isolated crossing settings. It also recovers the inter-setting distances from short plays.

Use a single rail meter, price one per unit of rail and handle travel. A sliding handle $z$ runs in $[0,2]$. Inside the gate it must have height **one or two**. Try to complete the crossing within total travel nine in a way that cannot continuously deform into either constant-height crossing.

The converted puzzle uses two mutually exclusive handles of prices one and two. Its settings in the gate are the two unit vectors. Both games have canonical costs five and seven. For a limit $B$ the cap is $A=(B-3)/2$ and $R=A-1$.

**Below nine.** When $R\ge1$, the finite test examines maxima of price at most $A-1$. For $B<9$ this is strictly below two, so only the low setting can participate. It belongs to $K_R$. The test passes in both games. For smaller $R$ the main theorem already applies.

**At nine.** The converted game still passes. Its two settings require a common coordinatewise maximum of price at least three, exceeding $A-1=2$. Each singleton passes by retaining its setting. Thus the two canonical plays still give the entire homotopy type. The original game fails the test because the common maximum of the two heights costs just two, yet the two cells are disjoint.

**A third component.** Take the rail from zero to two carrying height one through the gate. At two, raise to height two. Return to one at the higher setting. Lower back to one there and complete the crossing at the lower setting. Including the initial raise and final reset costs four units on the sliding handle. The rail spends five. Record the three crossing heights as $121$.

Map the allowed configurations to the unit circle by $\exp(2\pi\mathrm{i}(q-1))$ when $1<q<2$ and the height is two, and to $1$ otherwise. This is continuous since the two interior settings are isolated and the phase returns to $1$ at both boundaries. Every play gives a loop based at $1$. Its winding number is unchanged under continuous deformations of the play. The two canonical plays give $0,+1$. The new play gives $-1$.

**Exactly three components.** If $D<1$, use the continuous cut. If no interior crossing reaches height two, the play obeys the gate with just one setting, height one. That gate passes the finite test at every feasible budget. Otherwise $D\ge1$ and a high crossing require rail variation at least five and handle variation at least four. At budget nine both are equalities, forcing $D=1$. The rail must run weakly monotonically from zero to a peak $p$, back to $p-1$, and onward to three. To see this, take any two times realizing the drop. The variation on the three successive pieces must equal the sum of their endpoint distances, so each is monotone. A backward traverse of length one can also occur away from the two gate boundaries. We address this next.

If $p<2$, choose a time on the final leg at a reading strictly between $\max(1,p)$ and two. If $p>2$, choose a time on the first leg strictly between one and $\min(2,p-1)$. In either case the prefix stays below two and the suffix above one. The deformation in the cut proof works for this individual time.

For $p=2$ there are three traversals. Each has a single height on the open strip by continuity. Reduce each play to a fixed representative of its three-letter word. On the outer portions before and after the crossings and on each intervening boundary pause, interpolate the handle path to the straight path between its endpoints. On these same portions and the three traversals interpolate the rail to linear motion between endpoints. These operations preserve the gate and cannot increase variation. Insert pauses for any zero-length pieces and reschedule to equal durations. These deformations concern individual paths, so no continuous choice of hitting times is needed.

If two adjacent heights agree, contract that out-and-back rail motion at constant height to a pause. The remaining single crossing deforms to its canonical play. Of the alternating words only $121$ fits, because $212$ costs six on the handle alone. Thus the winding test distinguishes all components at nine. The projection from the converted puzzle misses one of them.

For a finite check, this Python snippet enumerates straight traversals with handle changes at the boundaries. Each word has odd length and each crossing costs at least one on the rail, with two further rail units for approach and exit. The winding sets are $\{-1,0,1\}$ and $\{0,1\}$. The reduction above is needed to cover arbitrary motions.

~~~python
from itertools import product

for heights, prices in [([(1,), (2,)], [1]), ([(1, 0), (0, 1)], [1, 2])]:
    windings = set()
    for n in (1, 3, 5, 7):
        for w in product((0, 1), repeat=n):
            zero = (0,) * len(prices)
            path = [zero] + [heights[i] for i in w] + [zero]
            cost = n + 2 + sum(c * abs(x - y) for a, b in zip(path, path[1:])
                               for c, x, y in zip(prices, a, b))
            if cost <= 9:
                windings.add(sum(w[::2]) - sum(w[1::2]))
    print(sorted(windings))
~~~

## A deformation preserving every gate price

For the [full polytope conversion](gate_roundtrip.md#the-exact-replacement) there is a stronger conclusion on settings. Write $W$ for the allowed new settings at unit mass without price caps. The projection $F:W\to Z$ sends each handle to its original vertex and extends linearly. The section $G:Z\to W$ is the piecewise linear lift on the arrangement subdivision. Each handle has a tag consisting of the indices of a cell intersection. Tags of active handles must be nested, with equality allowed.

**Claim.** There is a strong deformation retraction of $W$ onto $G(Z)$ holding $F$ fixed throughout. Hence the same deformation works at all caps, even on the inverse image of an arbitrary subset of $Z$.

Triangulate $W$ so that each simplex lies in one allowed control simplex, $GF$ is affine on it and $G(Z)$ is a subcomplex. A common subdivision by the original control faces, the inverse images of the arrangement simplices and the finitely many image simplices of $G$ gives such a triangulation. No caps are involved.

At each triangulation vertex $w$ write $S(w)$ for the smallest active tag. The point $F(w)$ belongs to every cell indexed by $S(w)$. Each tag of $GF(w)$ contains $S(w)$, because the subdivision used by $G$ respects all those cells.

1. For vertices outside $G(Z)$ replace $w$ by weights on the single tag $S(w)$ representing $F(w)$, using the extreme points of that intersection. Keep vertices in $G(Z)$ fixed. Interpolate linearly on each simplex and through time. The original tags on a simplex already form a chain, and the replacement uses only those tags.
2. Change the remaining vertices to $GF(w)$ in batches of decreasing $|S(w)|$, again interpolating linearly. On each simplex, the supports of all final values together have nested tags, since $GF$ is affine there and its value at the centroid has exactly their union of supports. A vertex already changed has final tags containing its own $S(w)$, hence also every still pending smaller tag on this simplex. Equal sizes within the chain give equal tags. Vertices fixed from the start have their original tags, compatible with all pending tags, and are also final values. Thus the entire interpolation is legal.

All replacements have the same projection at every vertex. Affinity keeps $F$ fixed everywhere and every stage fixes $G(Z)$ pointwise. This proves the claim. It refers to handle settings. A timed motion can incur extra variation under a pointwise change of handles.

## Allowing an original setting of zero

When $Z$ contains zero, a vertex at zero in the full polytope replacement would have zero prices. One can keep the same total budgets, the same number of meters and strictly positive prices by changing the strip width and rail prices. Use the following parameters independently on each meter.

$$
P'_j=P_j/2,\qquad
c'_{(S,v),j}=L_j(v)+3P_j/4,\qquad
A'_j=A_j+3P_j/4.
$$

Since the new gate has total handle mass one, its setting costs differ by exactly the indicated shift. Canonical crossings have unchanged total costs. The new joint allowance is $R'=2R$. Use the wider open strip $1/2<q<5/2$ in the replacement. The return threshold now equals two.

More generally, for a centered strip of width $s$ with $0<s<3$, replace one by $s$ in the return threshold, in step one of the finite test as $sP_j$, and in the two bump intervals. For $D<s$ the strict cut solves

$$
\max_{u\le T}q(u)+\min_{u\ge T}q(u)+(s-D)(T-1/2)=3.
$$

The two extrema differ by at most $D$. The earlier maximum is strictly below $(3+s)/2$ and the later minimum strictly above $(3-s)/2$, as needed for the shift to the rail ends. In the replacement profile $h$ divide the two inner maximum terms by $(3-s)/2$ before taking the minimum with one. Then its value remains one wherever the interpolated rail enters the new strip. The equality proof applies without further changes.

Consequently the two systems still agree on affordable timed plays through the original bound $R\le1$. Use their canonical inclusions and the setting comparison, since changing the rail price removes the earlier justification for projecting arbitrary plays pointwise at unchanged cost. The shift also applies to a unit-mass chain gate whose prescribed label prices include zeros. Its output prices are positive, and the rank comparisons of the labels are unchanged.

The boundary argument uses compact convex cells and positive prices for the original physical handles. The strong deformation additionally uses the finite polytope representation. The numerical examples are exact in the ideal motion model. No physical trials or formal proof of these continuous arguments are claimed.
