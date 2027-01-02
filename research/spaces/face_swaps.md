# When can the player rearrange a shortest solution?

The six controls in [Exchange](../puzzles/exchange.md) offer **nine strategies in Bridge and one each in Shell and Open** under the following explicit definition. Two shortest solutions represent the same strategy if one can reach the other by a sequence of legal swaps of consecutive moves. Each swap must leave a shortest solution. This is useful for distinguishing a choice of which parts to use from the freedom to reorder routine steps.

Consider [nonempty faces](face_census.md) of any finite simplicial complex $K$. A move adds or removes one vertex. Keep the initial face $A$ and the final face $B$ fixed. Connect two shortest words when exchanging one adjacent pair of letters produces the other. Each edge changes just one intermediate position and conversely. This is the [shortest path graph](https://arxiv.org/abs/1705.09385) of this particular state graph. A strategy is a connected component. The classification below works without listing the words.

## Disjoint endpoints joined by at least one edge

Make a small graph whose **vertices are the permitted pairs** $(a,b)$ in $A\times B$. Join two pairs when their union is an allowed triple. Each such triple has two vertices in one group and one in the other. Then the components of this small graph are in bijection with strategies.

* Label each word by the last old vertex $a$ removed and the first new vertex $b$ inserted. They must coexist. Exchanging adjacent moves of opposite types leaves the label unchanged. A change of the last old vertex requires both old vertices to coexist with the first new one just before those two removals. A change of the first new vertex requires both new vertices to coexist with the last old one just after the two insertions. In each case the corresponding triple is legal.
* Hold the order within each group fixed. Move all removals except the last as far left as possible by adjacent swaps. At each swap the new intermediate face is a subset of the old one after the insertion, and retains $a$. Move all insertions except the first as far right as possible, keeping $b$. The result is a transfer through the single pair $(a,b)$, with pure removal and insertion blocks on its two sides. Each block may be sorted freely. Thus each label gives a connected family.
* A filled triple $\{a,a',b\}$ permits the local segment starting at $\{a,a'\}$, inserting $b$, and then removing $a,a'$ in either order. This realizes a change of label by one swap. Reverse time to handle $\{a,b,b'\}$. Each edge of the small graph is therefore realized.

For Exchange the small graph in Bridge has nine isolated vertices. Each label fixes one old and one new vertex, leaving $2!2!=4$ orders per strategy. In Shell and Open all mixed triangles are filled, so the small graph is a connected three by three grid with each row and column a clique. These settings have different shortest counts despite agreeing on this classification.

## Overlap and longer transfers

If $A$ and $B$ meet, every shortest word retains their intersection. Move every removal ahead of every insertion by adjacent swaps. The new intermediate states are nonempty subsets of previously legal states. Sort the two resulting blocks arbitrarily. There is exactly one strategy, including the case of identical endpoints.

For disjoint endpoints at finite graph distance $\delta\ge2$, fix the **ordered list of interior vertices** $x_1,\ldots,x_{\delta-1}$ of a shortest connecting path. Count each list once even if several choices of its two endpoints work. Form the graph on neighbors of $x_1$ in $A$, joining $a,a'$ when $\{a,a',x_1\}$ is legal. Write $c_A(x_1)$ for its component count and use the corresponding definition at $B$.

The number of strategies is

$$
\sum_{\text{distinct interior lists}} c_A(x_1)c_B(x_{\delta-1}).
$$

By the [interval argument](face_census.md), each shortest word uses exactly the listed interior vertices, each once on and once off. A swap preserves their multiset. The distance from $A$ fixes each interior vertex's index, so the list cannot change. Between successive singleton interior states the only possible operations are inserting the next vertex and removing the previous one. Nonconsecutive members cannot coexist without shortening the graph path. Every word passes through the singleton at each end of the list, even when those singletons coincide. The two outer transfers are therefore independent instances of the previous proof with one group a singleton. Their words have fixed lengths. A swap straddling a mandatory singleton would change it at its prescribed time and cannot be legal. Multiplying the two component counts and summing proves the formula. Unreachable endpoints give zero strategies.

## What to measure

For a direct transfer a test need only ask which crossing pairs and mixed triples are legal. No permission involving four or more controls can affect the partition of **labels** into strategies, though it can affect how many words inhabit a strategy. With distant endpoints the corresponding test needs only the graph and triples at the ends of shortest connecting paths.

The term *strategy* here does not capture human insight, legal detours longer than optimal, or the ability to move hidden helpers continuously. The counts are for individual visible flips with a fixed scoring rule.

## Independent test

For two equal-count variants start in Bridge. In the first allow just the additional triples 124, 134 and 234. In the second allow 124, 125 and 126. Both now have 26 states and 48 shortest words. In the first the three new edges of the small graph form a triangle, giving classes of sizes 24, 4, 4, 4, 4, 4, 4. In the second the edges are disjoint, giving sizes 12, 12, 12, 4, 4, 4. More generally allow the triples for any subset of a spanning tree on the nine labels. Each added tree edge reduces the number of strategies by exactly one. This realizes every value from one to nine.

The swap interpretation has a continuous precedent. [Fajstrup's square moves](https://doi.org/10.1016/j.aam.2005.02.003) compare directed paths on cubical complexes. For direct transfers, reverse the decreasing coordinates. Here a legal adjacent swap sweeps a filled square. Dropping the direction constraint can lose this information. For instance allow a seventh control to accompany every legal Bridge state and to be on by itself. The resulting cone is contractible. No shortest six-flip word can use the extra control, so the nine strategies survive.

Run `python -B lab/test_face_swaps.py --full`. The [checker](../../lab/test_face_swaps.py) explicitly swaps letters of independently enumerated shortest words. It compares the entire partition into classes. On all 6,894 labeled five-vertex boards this covered 964,386 unordered endpoint pairs, of which 5,740 were unreachable. It checked 2,808,171 shortest words in 1,109,516 classes. A separate nine-vertex example has two interior routes, 112 words and ten classes.
