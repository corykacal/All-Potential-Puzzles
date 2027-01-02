# Which parts of the budget problem already have names?

The [pointed theorem](bare_diagrams.md#exact-worst-case-for-pointed-inputs) asks for the fewest independently adjustable cost limits. Three existing theories help separate established ingredients from the puzzle arguments.

## Lifting factorizations and counting coordinates

For an extension $P\subseteq Q$ on the same settings, preserving all old intervals is exactly **unique lifting of factorizations** (ULF) for the identity-on-objects functor $P\to Q$. See [Gálvez-Carrillo, Kock and Tonks, §1.5.1, p. 20](https://arxiv.org/pdf/1612.09225#page=20). A factorization of $a\to b$ in an order is just an intermediate $x$. The lift exists when $a\le_P x\le_P b$, and uniqueness follows because the functor fixes objects. Even the order inside an interval stays unchanged. For a new comparison between two members, apply the test to the subinterval from the lower endpoint to the later member.

The puzzle minimizes the ordinary order dimension of **the target of such an extension**. For the classical realizer and the criterion for reversing specified incomparable pairs see [Felsner and Trotter, §2 and Theorem 2.3](https://posets.tcs.uj.edu.pl/archive/attachements/Papers/112-ORD-DimColor.pdf#page=4). Here each outsider $x$ to each old interval $[a,b]$ requires some order to place $x$ before $a$ **or** after $b$. Choose the alternative separately for each triple, then group the comparisons by the linear order enforcing them. A group works exactly when adjoining its comparisons to $P$ leaves an acyclic relation, by topological sorting. This explains the [interval search](../../lab/test_bare_diagrams.py).

## What linear extensions of the maps can lose

[Alonso and Kerber, §§2.1–2.2](https://link.springer.com/article/10.1007/s00454-024-00700-7) study persistent sets and their linearization. Here each set consists of components of successful plays. Over any field, ordinary $H_0$ is the vector space on those components, with each old map sending a basis vector to a basis vector.

**Test on the [twelve-setting game](axis_gap.md).** Allowing arbitrary linear maps on extra arrows gives a minimum of two. Use the two-coordinate table and zero on every new arrow. ULF ensures no old composite ever passes through a new arrow. One coordinate fails because the two corner images in a common top are nonzero subspaces on disjoint basis sets. Neither contains the other.

Requiring the completed diagram to come from actual spaces forces **three** coordinates for this game, even if we ask only for an isomorphism of its ordinary $H_0$ diagram on the original order. The proof works over every field.

* Different origins have disjoint coordinate supports at a common top. The two middle settings from one corner kill different differences of basis vectors by erasing different markers. Thus the image and kernel exclusions in the [order proof](axis_gap.md#why-every-two-axis-attempt-fails) survive arbitrary linear changes of basis.
* The forced arrow from the middle corner to the opposite top factors through both branches. Its image lies in their zero intersection. But a map between nonempty spaces sends the class of a point to the nonzero class of a point in ordinary $H_0$.

Preserving the sum of coefficients on all arrows already suffices for that last contradiction. This example tests the **permitted maps on added arrows**. Comparing different games with identical linear data requires another construction.

## From diagrams to mechanisms

[Blumberg and Lesnick, Propositions 5.4 and 5.7](https://arxiv.org/pdf/1705.01690#page=21) connect cofibrant diagrams, filtrations with a single birth for each point, and sublevel sets for directed index sets. The [finite replacement argument](bare_diagrams.md#proof-and-realization-with-positive-prices) handles finite orders including those lacking a common upper bound. A further step realizes the selected stages by positively priced reversible controls.

The questions pursued here concern the minimum number of budgets, the [loss of a shared solution](axis_gap.md) and the [transition at the last subdivided arrow](partial_forks.md). This comparison establishes no priority claim. The bounds concern ideal motion. Hardware trials remain separate.
