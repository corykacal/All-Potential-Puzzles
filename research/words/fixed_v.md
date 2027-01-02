# A fixed and computable panel for finite groups

Pick the travel settings once. We give a [constructor and exact loop solver](../../lab/fixed_v.py) for a single housing that hosts **every commuting diagram of finite groups** on those settings. An upgrade can preserve every old marked loop class, even if the groups grow indefinitely. The price of this explicit solver is a narrower scope than the [universal presentation argument](../universal/universal_panel.md).

## A housing with a decision procedure

Use the [group construction](../universal/group_axes.md) with a point or translating solid of fixed orientation in three dimensions. A successful motion is a continuous path between fixed endpoints subject to upper bounds on total variation along fixed directions. Waiting, contact and reversals are allowed. One letter traverses a based loop in the space of successful motions with the uniform topology. The challenge is to deform a concatenation of letters to the constant family while preserving the base motion and all caps. This is an equivalence question about a family of motions. It need not be easy to recognize by eye.

Use Richard Thompson's group $V$. A row $u\mapsto v$ replaces an initial binary string $u$ by $v$, leaving any infinite tail unchanged. Domain and range columns of a table each partition the whole space into finitely many such cylinders. Read words left to right, as right actions. Use the presentation of [Bleak and Quick, (2.4)](https://ems.press/content/serial-article-files/29853#page=11).

* $a$ swaps 00 and 01.
* $b$ cycles 01, 10 and 11 in that order.
* $c$ swaps 1 and 00.

Everything outside the named cylinders is fixed. The eight defining words in `presentation()` have lengths 2, 3, 8, 6, 26, 28, 26 and 37. Their triviality is machine checked. That they suffice is the cited presentation theorem.

At one setting we obtain $3+5+8\cdot136+9\cdot8=1168$ stages. Each generator or inverse uses four marked legs. Here are the two actual compilations. The last column is a strict simultaneous perturbation radius in the **travel limits**.

| Readings | Stages | Convex cells emitted for legal centers | Radius |
|---:|---:|---:|---:|
| 9 | 1168 | 37442 | $1/(2^{281}-3)$ |
| 11 | 1168 | 43274 | $1/595$ |

To decide a word, begin with the empty-prefix identity. Compose one letter at a time. Intersect each output cylinder with each next input cylinder. A nonempty intersection is the longer of two comparable prefixes. Split the corresponding row on the other side by the same remaining bits. Merge sibling inputs whose outputs are siblings in the same order. A table is identity exactly when each row preserves its prefix, since a nonempty inserted or deleted segment cannot fix every tail. This finite procedure uses no depth cutoff. It decides whether a contraction exists, without constructing the contraction.

## One group diagram on demand

For a finite nonempty set $Q$ of settings in a product of $r$ finite chains, use [projection products](../universal/universal_panel.md#a-universal-projection-diagram). At $p$ the group is
$$
D_p=\prod_{q\ge p}V_q .
$$
Raising a setting forgets coordinates. A factor vanishes as soon as a control exceeds its corresponding level. Use at most $9+r$ readings or $11+r$ in the second version. The geometry grows with the panel, independently of target group sizes.

Give each element $g$ of a finite group one leaf $L_g$ in a complete prefix code. Encode $x$ by the permutation $L_g\mapsto L_{gx}$, preserving tails. This is faithful by the identity leaf. For diagram maps $f_{pq}$, encode $x$ at $p$ by the tuple of encodings of $f_{pq}(x)$ at all $q\ge p$. Its own coordinate detects equality and projection acts as requested by the diagram laws. `embed` checks group tables, strict arrows and every composite. The whole group need not be the marked subgroup.

To compile any swap of incomparable addresses of length at least two, use $a,b$ to permute the first two bits. All 24 permutations occur within six letters. Send the longer address to start with 00 and the other to start with 01 if their first pairs differ. Apply $c$. This shortens the longer address and never lengthens the other. When both lengths reach two, exchange them and undo the compression. If either original address has length one, first split the exchange into two exchanges with matching appended bits. Decomposing cycles now costs $O(n\log n)$ letters on $n$ balanced leaves. Some permutations require $\Omega(n\log n)$ by counting $n!$ distinct actions over a fixed alphabet. Compare [Birget, Theorem 3.8](https://arxiv.org/pdf/math/0204292#page=11) on word length versus reduced tables. We do not claim this worst case for every regular subgroup.

~~~python
from lab.fixed_v import apparatus, regular_words, contracts
p = apparatus()
w = regular_words([[(i+j) % 7 for j in range(7)] for i in range(7)])[1]
assert [k for k in range(1, 8) if contracts(p, (), k*w)] == [7]
~~~

The [seven-lap complex](../spaces/order_seven.md) instead makes this cyclic group the entire fundamental group. Here it is a marked subgroup in an unchanged housing.

To use the same generators for input streams see the [four-scan theorem](run_marker.md), [stack tests](run_stack.md) and [branch counts](run_fork.md). For cost lower bounds see [orbit periods and Hanoi](v_periods.md).

## Keeping old loops through every upgrade

Fix complete regular codes as above. For finite diagrams, a family of objectwise homomorphisms permits a new regular encoding agreeing exactly on old classes **if and only if** each is injective and every comparison square commutes. Necessity follows by faithfulness, first at the source and then after projection.

For sufficiency take an inclusion $i:G\hookrightarrow H$. Choose representatives $r$ of the left cosets $r i(G)$ and a complete code $T_r$ on them. Assign $r i(g)$ the address $L_g T_r$. Multiplication on the right by $i(x)$ replaces just $L_g$ by $L_{gx}$ as before. The coset tag and the entire following tail are untouched. Repeat independently at each setting. Commuting squares give agreement in every surviving coordinate. Old words can still be used verbatim, even when the compiler chooses different representatives.

Any two such enlarged regular codes are intertwined by one tuple replacing each address by the other address for the same label. Its projections conjugate every new action simultaneously. Where both codes agree on the old action, that conjugation centralizes it. These statements require full regular leaf partitions. A permutation encoding with unused leaves need not admit this upgrade.

For a diagram of countable locally finite groups on finite $Q$, exhaust each group by enumerating its elements. At step $n$ take the subgroup generated by the first $n$ elements at that setting and the images of the first $n$ at every predecessor. The generating list is finite, local finiteness makes its subgroup finite, and diagram composition gives closure under all arrows. Repeated upgrades give one consistent embedding of the union. A finite word is already settled at a finite stage. This assumes access to the stage data for an effective implementation.

Embedding countable locally finite groups in $V$ goes back to Higman, as recorded by [Belk et al., Theorem 4.3](https://arxiv.org/pdf/2306.16356#page=10). The point here is the integration with simultaneous projection, explicit loop generation, exact decisions and upgrades relative to existing marks. No priority claim is needed.

## Verification boundary

[Lean](../../proofs/CosetRefinement.lean) checks the prefix action, faithfulness, coset refinement, the diagram criterion (`finite_iff`), simultaneous conjugacy and a supplied exhaustion (`limit_copy`). It uses the opposite convention, left multiplication and right cosets. It does not prove the presentation theorem, geometry or Python implementation.

[Tests](../../lab/test_fixed_v.py) check the relators recovered from both housings, all 873 permutations of one through six symbols, the upgrade from the cyclic group of order three into the symmetric group on three letters, and the sign quotient in a shared two-setting housing. Run `python -B lab/test_fixed_v.py`. Cell counts describe a mathematical model. No fabrication or hands-on testing is claimed.
