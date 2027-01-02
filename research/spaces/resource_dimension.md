# How many travel limits does a puzzle need?

Imagine four visibly different ways to solve a puzzle. At the tight setting, no solution can continuously change into any of the other three. The designer has six less restrictive settings in mind. Can we implement all six with two independently adjustable travel limits?

**In the example below we need three. Remove any one of six required comparisons and two suffice.** The answer depends on what successive increases must preserve. The [solver](../../lab/merge_prices.py) turns the winning settings into a gate diagram.

## Play with four counters

Call the probes $0,1,2,3$. At each row, counters in the same group are connected by a continuous family of solutions fitting the limits at that row. Place them together. Start at the bottom setting with all four separate.

| Setting | Groups |
|---|---|
| $a_1$ | 01, 2, 3 |
| $a_2$ | 02, 1, 3 |
| $a_3$ | 03, 1, 2 |
| $b_1$ | 0 2 3 together, 1 separate |
| $b_2$ | 0 1 3 together, 2 separate |
| $b_3$ | 0 1 2 together, 3 separate |

Make one column for each adjustable limit. Fill in numbers so every $a_i$ fits within both $b_j$ with $j\ne i$, column by column. Increasing every limit weakly must never separate counters already connected. Other comparisons are permitted. No additional connections may arise **at the listed settings**. Can you do it with two columns? Then remove just the requirement $a_1\le b_2$ and try again.

The physical test is continuous deformation between named complete plays. It uses one fixed mechanism and one fixed list of cost functions. Changing which motions count as legal or changing what each probe means at each row would give a different puzzle.

## A sharp count for any number of probes

For $n\ge3$ use a central probe 0 and $n$ leaves. At $a_i$ merge just leaf $i$ with the center. At $b_i$ merge all leaves except $i$ with the center. Require $a_i\le b_j$ when $i\ne j$. This is the [standard example of Dushnik and Miller](https://fa.ewi.tudelft.nl/~hart/set_theory/material/dushnik_miller-partially_ordered_sets.pdf#page=6), here detected by actual mergers.

For each $i$, some column of $a_i$ must exceed that of $b_i$. Otherwise the $0,i$ merger persists. No column can witness two such inequalities. For $i\ne j$ it would give

$$
a_i>b_i\ge a_j>b_j\ge a_i
$$

in that column. Thus $n$ limits are necessary even for arbitrary fixed cost functions. They suffice. Use the all-zero bottom, the unit vector at $i$ for $a_i$ and its coordinatewise complement for $b_i$. The physical construction below realizes this with positive travel charges. For the four-counter example each grade bit means an actual resource limit of eight or ten.

**Why at least $n+1$ probes?** Even if different connections are used to witness each missing comparison, choose a pair $e_i$ connected at $a_i$ and separate at $b_i$. All other chosen pairs are connected at $b_i$. No $e_i$ can lie on a cycle of chosen pairs, since the rest of that cycle would connect its ends at $b_i$. There are no repeated edges for the same reason. A forest on $n$ edges needs at least $n+1$ vertices. This lower bound assumes each missing comparison is detected by an actual merger. The star construction attains both minima simultaneously.

### Asking each row its own question

Requiring a designated pair for **every** principal test is stronger. For each $a_i$ there must be a pair joined at $a_i$ and at precisely the $b_j$ above it, and for each $b_i$ a pair joined only there. At $n=3$ the two other leaves answer the question for $b_i$. At $n\ge4$ the minimum becomes $n+2$.

For the lower bound, contract the witness edges $e_4,\ldots,e_n$ of the forest. Each contraction preserves the equivalence tests at $b_1,b_2,b_3$, because these three tests already identify the endpoints. On the remaining probes consider the subset of these three tests at which a given pair is **separate**. The witnesses for $a_1,a_2,a_3$ give the three singletons. Those for $b_1,b_2,b_3$ give their three complements. The witness for $b_4$ gives the full triple. Seven nonempty patterns require seven distinct unordered pairs, hence at least five remaining probes. Restoring $n-3$ contracted edges gives $n+2$. For the upper bound add a new probe $z$, separate until the $b$ stages. At $b_i$ put it with the otherwise separate leaf $i$. Then $z,i$ is the required test. The terminal counts concern equivalence tests on named probes.

## The exact solver for arbitrary merger tables

Specify a finite list of partitions of fixed probes, a bottom row with all separate, and any required order $P$ on the settings above that row. Include the bottom-to-everything comparisons. Reject a required comparison if it splits a pair. Write $p\rightsquigarrow q$ for a **forbidden** comparison, meaning some pair joined at $p$ is separate at $q$.

The exact minimum positive number of travel limits is the fewest linear extensions of $P$ such that every forbidden $p\rightsquigarrow q$ has at least one extension placing $q$ before $p$.

* From a physical realization, sort rows by each threshold coordinate. Break ties using a fixed linear extension. For every forbidden comparison some coordinate strictly reverses it. This argument needs only that all probes are available throughout and a permitted increase preserves a path of solutions.
* Conversely, take the ranks in the chosen extensions as grades. At each grade take one vertex per block of the partition. For **every** resulting grade comparison map each block to the block containing it. This is well defined by the forbidden-pair test and the maps compose exactly. The [reversible diagram compiler](filtration.md#the-finite-diagram-theorem) realizes the whole diagram. Each initial probe has a fixed canonical play via its own grade-zero vertex, and each higher component is contractible. Hence there are no unexplained mergers at the prescribed settings.

This is a covering problem on linear extensions. In the special case of having to reverse all missing ordered pairs it is ordinary order dimension. Here the desired partitions determine which extra comparisons are harmless. The solver enumerates extensions, keeps maximal reversal sets and searches by branching on a still-uncovered comparison. It is exact and intended for small tables.

### A sharp one-comparison change

Drop $a_1\le b_2$ on the four-counter board. The following two low-to-high orders work, with the bottom first in both.

~~~text
a1 a2 b3 a3 b1 b2
a3 b2 a2 b1 a1 b3
~~~

Check each required comparison and check every merger by intersecting the two orders. A single order cannot keep the $a_i$ mutually incomparable. More generally the [independent checks](../../lab/test_merge_prices.py) compare the solver with every pair of orders for all $2^6$ choices of the six required comparisons. All 63 proper subsets need two axes. All six together need three. They also rebuild the actual component partition of the gate at every listed grade.

## From partitions to a research tool

Run `python -B lab/merge_prices.py 3` to see one set of grades. Use `--show input` for the partitions and required row indices. The bottom is row zero. Within each row equal labels mean shared membership. For a new instance, pipe the edited JSON to `python -B lab/merge_prices.py --stdin --show model`. For the default experiment the two commands below produce the same type of output with different emphasis.

~~~text
python -B lab/merge_prices.py 3 --show diagram | python -B lab/filtration.py --stdin
python -B lab/merge_prices.py 3 --show model
~~~

The first reports the gate faces and thresholds. The second supplies every handle and compatibility pair. Linear-extension ranks need more distinct settings than the binary hand solution, while minimizing the number of independently adjustable limits.

**With a common bottom.** For any finite poset $P$ of at least two rows with a least row, the worst case for arbitrary commuting simplicial diagrams is exactly $\dim P$. The upper bound uses the ranks of a realizer and the arbitrary diagram theorem. For the lower bound use a hub and one leaf for each nonbottom row $x$. Join that leaf to the hub at $p$ exactly when $x\le p$. Every missing comparison is now forbidden. If an external common bottom is demanded one may adjoin it without changing the dimension. That requirement matters. Without shared probes or the common bottom some unspecified comparisons can become harmless.

## Every subset of a network

If every request opens a subset of one fixed set of links, [the graph criterion](flat_orders.md) decides when the number of adjustable limits equals vertices minus components. The answer is outerplanarity. The [binary order theorem](flat_orders.md#the-binary-order-theorem) extends the obstruction to homology classes of higher degree.

## What Lean verifies

[ResourceDimension.lean](../../proofs/ResourceDimension.lean) verifies order reflection by principal tests, the sharp number of resources for the standard example, the terminal bound for recovering the order through inclusions of equivalence relations, and the stronger count for dedicated tests from four leaves onward. The lower bound for the latter also has a Lean proof by contraction to three partitions. The assignment of physical component relations, the set-cover algorithm and the general diagram construction require the separate arguments above.

The order-dimension argument is classical. The physical conclusions use a fixed mechanism with positive variation charges and ideal controls. No claim of tested hardware or historical priority is made.
