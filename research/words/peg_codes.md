# How many pegs fit in ten passes?

In [The Third Peg](hand_gap.md), any three surviving pegs must hold the cord and any pair must release it. Give the pegs a fixed binary tree of nested groups. On each pass choose which child goes first independently at each split and visit every peg once in the resulting order, all clockwise or all counterclockwise. Each group stays consecutive. The same tree is used throughout. Measure scheduled turns before free cancellations. Reverse the entire winding to reset.

**Ten passes have exact capacity 32,768 pegs** with these rules. The key is to count how many binary strings have **pairwise disjoint sets of noncrossing matchings**. The reduction works for every number of passes and every tree shape. It can certify a large kit without generating even one full winding.

| Passes | Maximum tree depth | Maximum pegs | With clockwise order fixed up to reversal |
|---:|---:|---:|---:|
| 2 | 1 | 2 | 2 |
| 4 | 2 | 4 | 4 |
| 6 | 3 | 8 | 8 |
| 8 | 8 | 256 | 64 |
| 10 | 15 | 32,768 | 1,024 |

The final column uses [alternating rounds](peg_orders.md) and permits arbitrary counterclockwise orders. The two models impose different restrictions. Capacity two uses the vacuous triple condition. Any smaller positive kit is obtained by deleting pegs and suppressing unary branches. All claims use the free group model and its projection assumptions.

## An exact test for every sign schedule

Use $2m$ passes. Singletons must release, so exactly half the passes are negative. Let $s$ be their indicator string in time order. A negative pass is described by the positive traversal **whose inverse** is wound. Thus to implement it reverse that order and negate the turns. For an internal node let $b$ be its order string in these positive descriptions, with 1 denoting right child first.

Write $B(w)$ for all noncrossing perfect matchings joining opposite bits of $w$. A node receives the set
$$
P_s(b)=B(s)\cap B(b\mathbin{\mathrm{xor}}s).
$$
These are the noncrossing pairings of passes that match opposite signs and equal orders at the node.

**Theorem.** A tree works exactly when each node's set is nonempty and any two strictly comparable internal nodes have disjoint sets. Let $k(s)$ be the maximum number of pairwise disjoint nonempty sets from this family. A tree is achievable for schedule $s$ if and only if its depth is at most $k(s)$. The maximum number of pegs is $2^{k(s)}$.

**Proof.** A word in free generators reduces to the identity precisely when its letters can be paired noncrossingly with their inverses. Record the pairs removed during reduction. Conversely remove an innermost pair first and proceed by induction.

For two pegs $a,b$ the only positive orders are $ab,ba$. These freely generate a group of rank two. When writing a reduced product in these two words and their inverses, no seam can cancel even one original letter. So the two pegs release exactly when their first separating node has a nonempty set of pairings. Every internal node separates such a pair.

For three pegs, two of them share a deeper split. Name those $a,b$ and the third $c$. Put $p=ab$ and $q=ba$. The three elements $p,q,c$ freely generate by the preceding argument. The four possible orders are
$$ pc,\quad qc,\quad cp,\quad cq. $$

These too freely generate. Draw directed edges $o\to x$ labeled $p,q$, one edge $x\to o$ labeled $c$, one $o\to y$ labeled $c$ and two $y\to o$ labeled $p,q$. The four two-edge loops at $o$ read the displayed orders. The two $c$ edges form a spanning tree, making those loops a free basis for graph walks up to backtracking. At every vertex all outgoing labels, including inverses on reverse edges, are distinct. Hence a nontrivial reduced walk reads a nontrivial reduced word.

A triple therefore releases exactly when some pairing works simultaneously at both separating nodes. Every strict ancestor and descendant occur together this way. Choose one leaf in each child of the descendant, and one in the other branch of the ancestor. This proves the conditions. The nodes on a root-to-leaf chain require a disjoint packing. Conversely reuse the same optimal list in order by depth on every branch. A full tree attains the leaf count. As usual, if a larger subset cleared then every triple inside it would also clear.

## Short finite certificates

[Kemp, Mahlburg, Rattan and Smyth](https://arxiv.org/abs/0906.2183) study the number of noncrossing pairings compatible with a bit string. Here we optimize over families of strings with no shared pairing, after a further restriction by $s$. Complementing a string does not change its set. Each string with a pairing is balanced, and conversely deleting adjacent opposite bits repeatedly pairs any balanced string. Different balanced strings modulo complement have different sets. Indeed adjacent positions occur as a pair in some matching exactly when their bits differ. Remove them and pair the remaining balanced string. Reading the answers from left to right reconstructs the string up to complement.

The [checker](../../lab/test_peg_codes.py) enumerates every balanced sign string beginning with zero and every balanced candidate tag $w=b\mathbin{\mathrm{xor}}s$ beginning with zero. For ten passes these are just 126 choices on each side. It pairs the first position with every feasible odd offset and recurses on the two remaining intervals, giving 42 possible matchings before filtering. Intersect each candidate mask with the sign mask. Discard the empty mask, duplicates and all strict supersets, since a smaller nonempty set can always replace a larger one.

Now join intersecting sets by edges. Branch on a vertex of minimum degree. Include it and remove its closed neighborhood, or exclude just that vertex. Keep the better packing. At degree zero or one, the include case suffices by exchange. This exhaustive recurrence gives the depth column of the table. At every tested size only alternating signs up to complement attain it. This last statement is open for larger sizes.

A separate check uses the known gap in the number of valid plane trees, [Black, Drellich and Tymoczko, Proposition 4.3](https://arxiv.org/pdf/1501.03238#page=11). For nonalternating signs, $|B(s)|$ is at most the Catalan number $C_{m-1}$, already smaller than the attained depths for $2\le m\le5$. To see it directly, delete two fixed adjacent positions of equal sign and join their partners. Noncrossing is preserved. The unique same-sign edge left identifies the partners, and just one way to restore the two pairs is noncrossing. Thus deletion injects into all matchings on two fewer positions. This bound on one set differs from the packing problem.

For an eight-pass example the alternating schedule uses these eight tags $w$ in order from the low bit of the peg number to the high bit.

~~~text
01111000  00111100  00011110  00001111
01110010  01100011  00110110  00100111
~~~

To generate ten passes, number the pegs from zero. The command below prints the signed one-based turns on any selected subset, without materializing a large winding.

~~~sh
python -B -c "from lab.test_peg_codes import code,project; print(list(project(code(5),[0,1,32767])))"
python -B -m unittest lab.test_peg_codes
~~~

The tests compare the pairing condition with direct free cancellation for every pair of tags through ten passes and both shapes of ordered triples. Repeating a tag at an ancestor deliberately fails. The proof covers every leaf subset by its two separating nodes.

## A lower bound even without a tree

For **arbitrary permutations** on $2m$ alternating full passes, the number of turns is at least
$$
\left(\frac{1}{\log_2\varphi}-o(1)\right)n\log_2\log_2 n,\qquad
\varphi=(1+\sqrt5)/2.
$$
The coefficient is about 1.4404. The [fixed clockwise construction](peg_orders.md) gives upper coefficient two. The [unrestricted lower coefficient](hand_gap.md) remains one.

First cover all balanced strings on $2m$ positions by a list of at most $\varphi^{2m}$ noncrossing matchings such that each string is compatible with at least one. Group the positions into adjacent pairs. Match opposite bits inside a pair immediately. For the remaining $k$ pairs of identical bits, contract each to one bit. The resulting string is balanced and $k$ is even. Use the recursive cover there. Expand each matched pair of contracted positions into two nested pairs. The set of the $k$ surviving positions among the $m$ pairs and the recursive choice specify the whole matching. With the empty matching as base, the count is at most
$$
\sum_{k\text{ even}}\binom{m}{k}\varphi^k\ \le\ (1+\varphi)^m=\varphi^{2m}.
$$

For each pair of pegs take its comparison string in the positive descriptions. Pair release still requires a noncrossing pairing with opposite signs and equal comparison bits. Thus the comparison string after XOR with the sign string is balanced. Choose a compatible matching from the cover as the edge color of this pair. Since signs alternate and every noncrossing perfect matching joins opposite parities, that matching also respects signs. A monochromatic triangle would pair all three comparisons at once. The three-peg orders would cancel from the innermost pairs outward, contrary to retention.

Let $N(c)$ be the largest number of vertices in a complete graph colored with $c$ colors and no monochromatic triangle. In the neighborhood of one vertex each color class avoids that color internally. Hence $N(c)\le1+cN(c-1)$, $N(0)=1$, and $N(c)\le e\,c!$. With $c\le\varphi^{2m}$ this gives $\log_2\log_2 n\le 2m\log_2\varphi+O(\log m)$, as claimed.

The alternating-sign assumption enters at the coloring step. The proof gives no such coefficient for arbitrary sign schedules, partial passes or mixed directions within one pass. See [the general cover argument](peg_cover.md) for a stronger unrestricted result. No physical trial or historical priority claim is implied.

## Formal scope

[PegCodes.lean](../../proofs/PegCodes.lean) proves reduction equivalences for both order alphabets, projection to any surviving leaves, the noncrossing matching criterion and the optimal tree depth and capacity given the packing number. The proof covers every balanced sign schedule. [PegTable.lean](../../proofs/PegTable.lean) proves every row of the table in the column of maximum depths, and that only alternating signs attain it, with [fifteen pairings that meet every balanced string](../../audit/lean_coverage.md#ten-passes-hold-32768-pegs). The final column of the table remains outside Lean. The asymptotic bounds and physical cord assumptions are outside Lean.
