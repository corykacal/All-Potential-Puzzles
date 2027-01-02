# A curved gate separates finite tests from exact replication

A puzzle can pass **any chosen finite list** of budget tests after rebuilding with flat pieces, yet no single flat replacement can pass them all. The difference already occurs with two sliders, two meters and a gate with just one curved track.

There is still a useful classification. For [one reversible gate](gate_roundtrip.md#which-mechanisms-the-theorem-covers) we can translate in both directions for every compact semialgebraic gate at finitely many specified readings. For a continuum of readings a finite model can instead give a uniform error guarantee. Flat polytopes admit the stronger [exact continuous-budget conversion](gate_roundtrip.md#the-exact-replacement).

## A track with no exact flat substitute

Use two sliders in the unit square and a rail priced at two on each meter. In the gate constrain the sliders to

$$
(x,y)=(t,(1-t)^2),\qquad 1/4\le t\le1/2.
$$

Score a crossing by the total variation rule with handle prices $(2,1)$ on meter one and $(1,2)$ on meter two. For any gate reading $t$, crossing straight through it and returning both handles to zero uses totals

$$
B_1(t)=6+2(1+t^2),\qquad B_2(t)=6+2(2-3t+2t^2).
$$

These are also lower bounds for any play visiting that reading inside the gate. Consequently a play exists precisely for budget pairs dominating at least one point of this curve. The first price strictly increases and the second strictly decreases. Each point is therefore an undominated pair of successful budgets. All lie strictly inside the [continuous cut window](../spaces/filtration.md#how-to-cut-a-path-with-multiple-attempts).

Consider any replacement in the same single-gate model with finitely many polytopes, finitely many controls, fixed positive linear travel charges and the same total meter units. Its successful pairs are the union over polytopes of their affine price images plus the nonnegative quadrant. This follows from the straight crossing and the same lower bound. Each image plus quadrant is polyhedral. The boundary must lie in finitely many straight lines. No line contains more than two points of the displayed arc, since the two quadratic polynomials together with the constant polynomial are linearly independent. Thus the replacement cannot even match **existence** at every nearby budget. Arbitrary nonlinear recalibration of a meter would change the question.

## How close can a row of handles get?

Choose breakpoints from $1/4$ through $1/2$. Make one handle at each breakpoint with its two one-way prices. Require total weight one inside the gate and permit only a single handle or two neighbors together. Between neighboring breakpoints $a,b$ the unique mixture with parameter $t$ has weights $(b-t)/(b-a)$ and $(t-a)/(b-a)$.

The replacement interpolates the two costs linearly. Its exact excess over the curved totals is

$$
\big(2(t-a)(b-t),\ 4(t-a)(b-t)\big).
$$

With $n$ segments the best possible maximum overcharge on the second meter **within this interpolation family** is $1/(16n^2)$. The largest gap is at least $1/(4n)$ and its midpoint attains the squared gap. Uniform spacing achieves this lower bound, with half the error on the first meter.

At $t=3/8$ a single segment overshoots by $(1/32,1/16)$. The original puzzle can be solved right at this pair of original prices. The replacement cannot, since no other parameter meets both original bounds. Adding the midpoint eliminates this particular failure.

~~~console
python -B lab/curved_gate.py --steps 1 --at 3/8
python -B lab/curved_gate.py --steps 2 --at 3/8
python -B lab/curved_gate.py --knots 1/4 2/7 1/3 7/16 1/2
python -B lab/test_curved_gate.py
~~~

For any finite list of total limits include all in-range solutions of $B_j(t)=b_j$ as breakpoints. Both the original and interpolated costs have the same strict monotonicity. Every listed pair then selects the same parameter interval or the same empty set. This preserves all inclusions. The [small compiler](../../lab/curved_gate.py) accepts rational breakpoints. The existence argument permits real ones. The [tests](../../lab/test_curved_gate.py) check the formula with rational arithmetic for one through twelve segments and compare 25 threshold pairs on a nonuniform design.

## Every compact semialgebraic gate at finitely many limits

Keep the single-rail variation model, a compact gate $Z$ excluding the origin and the strict cut condition at each specified budget. Assume $Z$ can be described by a finite Boolean combination of real polynomial equalities and inequalities. Write $A_{gj}=(B_{gj}-3P_j)/2$ for the one-way caps at setting $g$. Identify duplicate budget vectors. Order the remaining vectors by coordinatewise comparison.

**Theorem.** There is a finite pairwise-exclusion gate using the same number of meters, rail charges and specified total limits. It reproduces the entire diagram of affordable play spaces at these settings up to natural homotopy equivalences.

1. Simultaneously triangulate $Z$ and the finitely many closed sublevel sets $Y_g$ of its prices. [Shiota's triangulation theorem](https://www.impan.pl/shop/publication/transaction/download/product/84789#page=1) provides compatibility with a finite family. Since each $Y_g$ is closed, the open simplices it contains include their faces and give a subcomplex.
2. Apply the [face-pair construction](../spaces/filtration.md#the-finite-diagram-theorem) with a price adjustment. For each nonempty face at setting $g$ charge its handle exactly $A_{gj}$ on meter $j$. These numbers are positive because a nonempty stage requires $A_{gj}\ge m_j>0$. Keep $P_j$ unchanged. The new one-way minima are at least the original minima, so the strict cut condition persists.
3. On every legal chain the handle prices are coordinatewise ordered. At a listed budget the cheapest active handle must qualify. Trimming the expensive tail gives exactly the lower order complex. Projection to the face at the target setting commutes with increases and is a homotopy equivalence, as in the forward theorem. If every requested level is empty, use an impassable gate instead.

This is an existence proof. Constructing a compatible triangulation for arbitrary polynomial input is outside the included programs.

## A uniform guarantee between readings

For any $\epsilon>0$ take a triangulation of $Z$ and subdivide until each total cost function $3P_j+2L_j$ varies by at most $\epsilon$ on the image of each simplex. Uniform continuity and shrinking mesh suffice. Take one more barycentric subdivision so that pairwise compatibility forces a simplex. Put the true one-way prices of the image of each vertex on its handle.

A point of the abstract triangulation now has two cost vectors. One evaluates the original gate through the homeomorphism. The other averages vertex costs with its barycentric weights. Each coordinate differs by at most $\epsilon$. Thus the same point maps either way with an increase of at most $\epsilon$ in every **total** limit. These maps commute with budget increases, and going both ways gives exactly inclusion at limits increased by $2\epsilon$.

For timed plays, cut to the gate setting and replay the corresponding simple crossing. Going both ways gives inclusion up to homotopy at the enlarged budgets. For this statement use budgets where the cut theorem applies throughout the shifts. It suffices that for some $j$ one has $B_j+2\epsilon<5P_j+2m_j$. The conversion can approximate every threshold to prescribed accuracy without certifying which side of a threshold an arbitrarily close measurement occupies.

The general proofs use topology and cost estimates. The rational checks cover the curved track. Neither hardware validation nor a formal Lean development of the continuous argument is claimed.
