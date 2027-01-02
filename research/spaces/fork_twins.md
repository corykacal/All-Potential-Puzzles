# Three exits and a choice invisible to integral homology

Two puzzles can have isomorphic diagrams of **integral homology in all degrees**, including the sum of coefficients on components, and still require different numbers of independent travel limits. The decisive information here is whether two permutations fix a common label. Every additional branch map is reversible on its extra labels.

The [budget model](bare_diagrams.md#what-the-puzzle-must-reproduce) lets us increase the limits on one mechanism. A solution component at a lower setting must be taken to its specified component at every prescribed higher setting. Additional comparisons are allowed. We count the limits needed to reproduce that entire behavior.

## Try the six labels

Imagine a pair of panels, each with six positions numbered 0 through 5. Pick one position on each before a tester selects any of three exits. Exit 0 reads both positions unchanged. Exits 1 and 2 read the left unchanged and permute the right as shown. Win if the readings agree whichever exit is used.

| Rule | Exit 1 | Exit 2 | Winning pairs |
|---|---|---|---|
| Fixed | $(0\,1)(2\,3)$ | $(0\,2)(1\,3)$ | $(4,4)$ and $(5,5)$ |
| Split | $(0\,1)(4\,5)$ | $(2\,3)(4\,5)$ | None |

Embed one such test at each top of the [twelve-setting fork](axis_gap.md#a-game-with-at-most-four-outcomes-per-setting). Retain the three corner settings and the six middle settings. Replace each top $H$ by three incomparable copies $H_0,H_1,H_2$ with the same lower settings. This gives **18 settings**. The private outcomes and marker erasures are unchanged. The marker refers to the family $H$, independent of the copy.

Append six extra outcomes at each middle and top copy. At each family use the two incident middles as left and right panels in the order $\ell,x$ for $D$, $\ell,r$ for $T$ and $x,r$ for $E$. Send their extras into each copy by the two indicated readings. No corner maps to any extra outcome. Thus all required maps compose.

## Exactly when two limits suffice

More generally allow any nonempty finite alphabet for each family and any positive number of copies. Keep the identity on the left and start the right list with the identity, followed by arbitrary permutations. **Two limits suffice exactly when at least one family admits a common fixed label. Otherwise three are necessary and sufficient.**

For necessity, the [two-axis contradiction](axis_gap.md#why-every-two-axis-attempt-fails) still forces one corner $x$ below both middles of the opposite family after renaming. Indeed we can first restrict to copy zero of every top. The private origins at a common top still prohibit comparing a middle with the other corner in either direction. The private marker erasures still prohibit comparing a middle to the other top of its corner. No corner pair can be compared, so one axis is impossible.

A single play at $x$ now reaches both middles and must have matching images in **every** copy. The private images of those middles are disjoint. Copy zero forces equal extra labels and all other copies force a common fixed point.

Conversely name any winning family $T$ and use the [two-coordinate table](axis_gap.md#why-two-limits-suffice-with-compatible-reference-solutions). Duplicate its tops as antichains by perturbing their first coordinate upward in increasing order and their second upward in decreasing order, by less than the least positive rank gap. Each added arrow into a middle or copy of $T$ can be constant at the winning label. All composites agree. The same duplication on the exact three-coordinate table always works. The [positive-price realization](bare_diagrams.md#proof-and-realization-with-positive-prices) supplies the timed motion model.

## What happens to homology

The six-label games give the same augmented $H_0$ diagram over every field of characteristic different from two. Use the same basis change at both middles and every copy of a family, fixing the private part. Send the average of the first four fixed-rule basis vectors to the average of the first split-rule pair. Send the remaining two basis vectors to the second and third pair averages. Send the three vectors

$$
(1,-1,1,-1),\qquad (1,1,-1,-1),\qquad (1,-1,-1,1)
$$

on the first four coordinates to the three pair differences, respectively. The paired vectors have matching signs under each permutation. These bases give an invertible transformation preserving coefficient sums and all arrows.

Characteristic two can distinguish them. Inside the first copy, the intersection of the two middle images is exactly the extra subspace. The middle maps are injective, so transporting this subspace from copy zero to each other copy along one middle and back along the other recovers the two permutations up to simultaneous linear conjugacy. Writing them as $\sigma,\tau$, the operator $(\sigma-I)(\tau-I)$ has rank one for the fixed rule and zero for the split rule in characteristic two.

## Hiding the distinction over the integers

A version with **144 extra labels** per middle or top copy hides the distinction even over the integers. The building block is a classical Brauer relation, [Bartel and Dokchitser, Example 2.4](https://arxiv.org/pdf/1103.2047#page=8). Here we give a change of basis explicitly to control integrality and augmentation.

Integral equivalence of distinct permutation actions has prior examples in [Conlon's 1969 work](https://doi.org/10.1016/0021-8693%2869%2990111-2), as documented in the [review of Scott's later transitive example](https://leonard-scott-emeritus.faculty.virginia.edu/sites/leonard_scott_emeritus/files/2020-11/integral_equiv.pdf). The question here is how such a pair changes the minimum number of physical budget limits.

For $p=2,3$ let $G_p=\mathbb F_p^2$ act by translation. Write $P_p$ for its regular set together with $p$ fixed points, and $M_p$ for the disjoint union of the $p+1$ quotients by lines through the origin. Both alphabets have $p(p+1)$ labels. Use the two coordinate translations acting simultaneously on both factors as the nonidentity readings in the next two alphabets.

$$
E=(P_2\times P_3)\sqcup(M_2\times M_3),\qquad
H=(M_2\times P_3)\sqcup(P_2\times M_3).
$$

There are six common fixed labels in $E$. There are none in $H$ because at least one generator moves any point of a line quotient. Use $E$ everywhere for two limits or $H$ everywhere for three.

**A local change of basis.** On the rational vector spaces of labels define $F_p:P_p\to M_p$ by the following columns. Number the quotients from 0 through $p$, and write $u_i$ for the sum of all basis vectors of quotient $i$.

* A regular label $z$ maps to the sum of its $p+1$ quotient labels minus $u_1$.
* Fixed label $i$, for $1\le i\le p$, maps to $u_i/p$.

These columns have sum one and intertwine both translations. The matrix and its inverse have denominators dividing $p^2$. To see this, work over $\mathbb Z[1/p]$ and split the regular module and each quotient into its average and zero-sum submodule. On averages the fixed labels supply every quotient average except number zero, and the regular average has coefficient one there. On zero-sum vectors the map is the stack of quotient projections. Composing with its transpose in the original point bases gives $pI$ on that submodule. Each pair of distinct points agrees in one projection while each diagonal counts $p+1$. The zero-sum ranks on both sides equal $p^2-1$, so the scaled transpose supplies the inverse there. Splitting an output label uses denominator $p$ before that inverse is applied. Its average part returns an integer combination of the fixed labels and the regular average, which has denominator $p^2$.

**Combining the primes.** Write $A=F_3$ and $B=F_2$, each acting on its indicated factor with identity on the other. Take $c=-9$. In the block orders displayed for $E,H$ take

$$
U:E\to H,\quad
U=\begin{pmatrix}(1-c)B&-cA^{-1}\\cA&(1+c)B^{-1}\end{pmatrix},
\qquad
U^{-1}=\begin{pmatrix}(1+c)B^{-1}&cA^{-1}\\-cA&(1-c)B\end{pmatrix}.
$$

The factors commute wherever composed. The diagonal products sum to $1-c^2+c^2=1$, and the off-diagonal terms cancel. Both matrices are integral. Indeed $9$ clears both $A$ and $A^{-1}$, $8$ clears $B^{-1}$, and $B$ itself needs only denominator two. Every column of $U$ has sum one, and the whole matrix respects both translations.

Consequently the augmented integral homology diagrams are isomorphic. Extend $U$ by the identity on private outcomes at each affected setting. Positive homology vanishes because the prescribed spaces are discrete up to homotopy. The same isomorphism works by scalar extension over every field. A linear combination of components cannot serve as a single successful play.

## Reproduce the comparison

Use the [generator](../../lab/fork_twins.py) from the repository root. Its output orders the two blocks of $H$ in reverse. The optional model output describes ideal weighted controls and compatibility constraints.

~~~console
python -B lab/fork_twins.py
python -B lab/fork_twins.py --fixed
python -B lab/fork_twins.py --easy-pairs DE --show model
python -B lab/fork_twins.py --all-fields
python -B lab/fork_twins.py --all-fields --fixed
python -B lab/test_fork_twins.py
~~~

The [checker](../../lab/test_fork_twins.py) tests all eight six-label assignments to the three families. It also checks the integral matrices in both directions and their compatibility with the prescribed arrows. A smaller companion construction in [Two readings of one choice](fork_square.md) allows extra maps that merge labels. Here every added reading on the extra alphabet is a permutation.

The proof uses the original fork argument and elementary linear algebra. The [earlier linear test](fork_prior.md#what-linear-extensions-of-the-maps-can-lose) concerns a different obstruction. Here both input diagrams have physical models under the ideal assumptions. Hands-on trials and a historical priority claim remain outside the result.
