# Precedents for the minimum-station theorem

**Two parts of the optimization have direct precedents.** Covering all path labels in a directed acyclic graph (DAG) by one shortest schedule is known. Merging ordered copies of like types into as few blocks as possible is also known. The [station theorem](spine.md) asks an additional question. Why should these objectives measure the size of a reversible board where the sole test is a final price cap?

## From bounded walks to an existing scheduling objective

Remove outgoing arcs of the goal. Expand a source vertex $v$ into copies $(v,j)$ for accumulated costs $0\le j\le B$. An arc of weight $w$ advances from $(u,j)$ to $(v,j+w)$ if affordable. Keep just paths from $(s,0)$ to copies of $t$. A cycle in this expansion would have cost zero and yield infinitely many qualifying records, excluded by hypothesis. The expansion can be pseudopolynomial in the original input size.

[Maurer, *Scheduling High-Level Blocks for Functional Simulation*, Theorem 4](https://cs.baylor.edu/~maurer/aida/tech-reports/da12_88.pdf#page=3) identifies minimum simulation length with the shortest common supersequence of input-to-output dependency-path labels. This 1988 result already has the all-path objective. Label each expanded arc by its destination vertex and prepend a dummy edge labeled $s$. The path strings now coincide with our station words. The equivalence concerns labeled DAGs. Circuit realizability is a separate question.

There is an alternative reduction to [Chen et al., *ED-Batch*, Algorithm 1 and Appendix A.1](https://proceedings.mlr.press/v202/chen23g/chen23g.pdf). Use the expanded vertices as operations typed by their original labels. Selecting a type executes **all currently ready** operations of that type. Every schedule covers every path. Conversely a covering word schedules the DAG. Count an unexecuted operation as finishing at infinity. Follow a latest-finishing predecessor repeatedly to a source. On that path the greedy subsequence match finishes at the same step, since an operation waits for its last predecessor and then takes the next matching letter. A missing execution would therefore give an uncovered path. This proves the reduction here, independently of the paper's learned scheduling policy.

## The interval objective is a special case of typed fusion

[Kennedy and McKinley, *Typed Fusion*, §§3 and 6](https://www.cs.utexas.edu/~mckinley/papers/tfusion-1993.pdf#page=4) already pose the general optimization. In the [interval construction](spine_bounds.md#the-same-optimum-by-contracting-levels), give every level of $v$ type $v$. Chain edges are ordinary dependences, allowed inside a group. Each source-step precedence is a fusion-preventing dependence, including steps between copies of one label. A group cannot skip a middle chain level because the quotient would contain a cycle. Hence the legal partitions are precisely our contiguous blocks with acyclic quotient and no internal strict edge. Their group count equals our block count.

Their Theorem 1 even uses the same two-copy Vertex Cover gadget as the bidirected budget-three example. For each undirected edge $uv$ it orders the first copy of $u$ before the second of $v$ and conversely. The copy pairs left separate form a cover. Those hardness mechanics are prior art. General typed-fusion hardness alone would not prove hardness on the restricted budget expansions. The two-level example supplies that link.

## What the compressed search retains

The [compiler](../../lab/spine.py) can be read as a min-plus weighted automaton. Start waiting for $s$. In state $u$ ignore any other letter for zero cost. Reading $u$ takes one source arc at its weight, with no transition if $u=t$. Give state $v$ final weight $f(v)$, its cheapest continuation cost. Before pruning, the minimum run value is the cost of the cheapest still-uncovered complete walk in the trimmed graph, or infinity if none remains. Each surviving run represents a greedily matched prefix still waiting for a letter. Append a cheapest completion to witness its value.

Combining coincident runs by minimum is standard [weighted automata machinery, Mohri, Pereira and Riley, §§2.4 and 3.3](https://cs.nyu.edu/~mohri/pub/hbka.pdf). Here absolute costs are retained and discarded above $B-f(v)$. The cap ensures a finite search without needing general weighted determinization to terminate.

A check linking the two project searches follows. Write $x_u$ for the compiler's cheapest pending cost, treating an empty group as infinity, and $h_v$ for the [coverage threshold](spine_bounds.md#an-exact-search-on-budget-thresholds). At every tape prefix,

$$
h_v+1=\min\left(B-f(v)+1,\ \min_u\{x_u+\operatorname{dist}(u,v)\}\right).
$$

An uncovered prefix ending at $v$ first stalls at some $u$. Conversely a stalled prefix can be extended along a cheapest directed walk to $v$ and remains uncovered. Distances use the trimmed graph. This explains agreement even for loops, zero-weight edges and recurring starts.

## What remains separate

A path schedule can admit multiple embeddings of one word. Different original arc records can also spell the same word. The board uses earliest matching copies and retains arc IDs to secure exactly one encoding per qualifying record. Strict ordering forced by symmetric prices supplies the lower bound, and potential pricing excludes every qualifying reversal. I found no cited result establishing this combined physical interface. Priority remains unestablished. The [census](spine_census.md) checks finite populations independently of this literature comparison.
