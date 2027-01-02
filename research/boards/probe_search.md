# Can subdivision reveal an invisible track?

The [stretch theorem](../background/stretch.md) decides this question for a **given pair** of machines. The [height-six discriminator](discriminators.md) changes the cost of separation and already separates before subdivision. The question here is whether subdivision can *create* separation between strict path stacks. This remains open in general. The following tests reduce the search and rule out some infinite families of comparisons.

## A necessary obstruction in one target path

Suppose two stacks agree on ordinary successful records and disagree with probes. Pick a stack $S$ that succeeds and one path $T$ of the other stack that fails. Then $L(S)\subseteq L(T)$ on ordinary records. Conversely any such inclusion that breaks under probing gives equivalent ordinary stacks $S$ and $S\cup\{T\}$ that separate after stretching.

Choose a separating record with as few probes as possible. Coalesce successive probes at one position. An incident ordinary step already certifies an opening toward that neighbor. Thus an essential upward probe must lie in a segment $U\,p_+\,D$ at a local peak, and likewise downward at a valley. Strict endpoints make probes at the outer levels redundant or impossible. Assume the upward case and write $X,Z$ for the sets of target indices reached by the preceding prefix and the reversed following suffix, stopping **outside** the three-symbol segment. Reverse crossings when reading backward and retain probe directions.

In every successful source run the peak index has an upward neighbor. Since a path has degree at most two, it has exactly one downward neighbor. Both downward incidences therefore use the same neighbor. The whole segment can be erased, or replaced by $UUDD$ retracing the two rises. Each replacement leaves every other probe intact and succeeds on $S$. By minimality each must also succeed on $T$.

With $U,D$ now acting on sets in reading order, the following three conditions must hold simultaneously.

$$
X\cap Z\ne\varnothing,\qquad
(XUUDD)\cap Z\ne\varnothing,\qquad
(X\cap Z)UU=\varnothing.
$$

The third condition is exact failure of the probed segment. From a shared index admitting two rises one could realize the first rise and probe the second. The same forced return argument proves necessity. In particular a successful full excursion in $T$ must travel four consecutive indices in one direction. Any immediate backtrack would return to its starting index or require degree three. A candidate target therefore contains a peak with two consecutive rising steps and two falling steps, or the inverted valley pattern.

## Exhausting target filters

Close the singleton initial index under $U,D$ and the two filters $M\mapsto M\cap MUD$ and $M\mapsto M\cap MDU$. Discard empty sets. Repeat from the final index. Test the displayed conditions on every pair of these sets in both directions. Allowing internal endpoint visits overapproximates first-hit play and makes exclusions valid for either convention.

An in-memory enumeration of all strict paths with the indicated turn limits, including the straight path, gave the following counts. Turns alternate strict maxima and minima at heights $1,\ldots,H-1$.

| Height | Maximum turns | Paths | Paths admitting the obstruction |
|---:|---:|---:|---:|
| 3 | 12 | 7 | 0 |
| 4 | 12 | 609 | 0 |
| 5 | 4 | 38 | 3 |
| 6 | 4 | 96 | 15 |
| 7 | 4 | 206 | 43 |

Each excluded target preserves **every** ordinary inclusion from any finite stack of strict paths of the same height, with no bound on the source turns or number of probes. At height five the three targets surviving this filter are 3241, 4132 and 4231.

## Failure of the converse

Take target 3241 of height five, with station string 01232343212345. Take prefix UUUD and reverse suffix DDDDUUUDDUDDU read from the goal. The forward and backward sets at level two are $\{2,4\}$ and $\{2,8,10\}$ in zero-based indexing. The common index 2 cannot rise twice. The full excursion can go from 4 to 8. Thus this target accepts erasure, the ordinary peak and the extended peak, yet rejects the probe. This invalidates a local replacement proof of the conjecture. It gives no pair of equivalent stacks.

## A finite search independent of stack size

Fix a proposed probed witness $W$ without internal endpoint visits. Every strict path accepting it is obtained from the ordinary spine of $W$ by repeatedly erasing adjacent opposite edge traversals, replacing $aba$ by $a$ in the height string. Indeed project a successful run to path indices and erase immediate reversals until the walk goes straight from start to goal. The converse requires an acceptance check, since arbitrary height cancellations can discard required openings.

Enumerate this finite deletion closure. Keep all paths accepting $W$, pruning a path $B$ whenever another retained path $A$ maps into it by straight reading of $A$ on $B$. Such a map preserves every crossing and probe. Call the remaining stack $R$. For a possible extra track $T$ it suffices to examine paths of the same deletion closure accepting the ordinary spine but rejecting $W$. Test $L(R)\subseteq L(T)$ by exhaustive reachable subsets. This is exact for that witness. Intersecting all accepting factors preserves $W$ and can only shrink the ordinary source language. If $R$ is a singleton its canonical word immediately rules out a separation.

For height five I enumerated all strict spines with at most ten turns and at most 21 crossings, marking one upward peak probe in every possible way. Of 10,451 marked records, 33 had multiple remaining paths. Across those records 272 target tests remained after removing immediate homomorphism implications. Every test found an ordinary separating word. Reversing and complementing heights covers the corresponding single downward probes. This bounded experiment leaves multiple probes and longer records open.
