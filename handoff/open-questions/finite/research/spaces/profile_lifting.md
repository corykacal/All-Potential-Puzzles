# Does every list of rank profiles come from a chain partition?

**Yes for every list on at most six labels. For every number of labels a yes would prove a well-known conjecture of Griggs about chain sizes, so no simple argument will do. The symmetry of the sets alone is not enough: a ten-element order with the same kind of symmetry has a list of profiles that passes every count and still cannot be built.**

The question comes from [How many ticks are needed at minimum width?](detent_width.md). One adjustable reading serves a chain of sets. The sizes of the sets on a chain are its **profile**. The prices depend only on the profiles, so one would like to choose the profiles first and find actual sets later. This last step is called **lifting**.

## A small example

Take four labels. At minimum width there are six chains, one through each pair. There are four singletons, four triples and the full set. One list that passes the counts is

~~~text
1 2 3 4      1 2 3      1 2      1 2      2 3      2 3
~~~

Rank 1 occurs four times, rank 2 six times, rank 3 four times and rank 4 once, as it should. The chains

~~~text
{0} {0,1} {0,1,2} {0,1,2,3}    {1} {1,2} {1,2,3}    {2} {0,2}    {3} {0,3}    {1,3} {0,1,3}    {2,3} {0,2,3}
~~~

realize it.

## The question in precise terms

Write $a_r=\binom nr$ and $W=a_{\lfloor n/2\rfloor}$. A list of $W$ profiles, each an increasing list of ranks from $1,\ldots,n$, satisfies the **counting conditions** when rank $r$ occurs in exactly $a_r$ of them. Every partition of the nonempty sets into $W$ chains has such a list, because a chain meets a rank at most once. Every profile then contains the one or two middle ranks of size $W$. Call the remaining ranks **optional**.

The full set contains every other set. It can be put on top of any chain that lacks it. So rank $n$ never matters for lifting, and $2\lfloor n/2\rfloor-2$ optional ranks do matter when $n\ge2$.

## What a general yes would prove

**Theorem 1** (`written`). *If every list that satisfies the counting conditions lifts, for some $n$, then every sequence of $W$ positive integers that sums to $2^n$ and is dominated by the sizes of the symmetric chains is the list of chain sizes of a partition of all $2^n$ sets. This is the conjecture of Griggs for that $n$. It contains the conjecture of Füredi that the sizes can all be $\lfloor 2^n/W\rfloor$ or $\lceil 2^n/W\rceil$.*

*Proof.* Count the empty set as rank 0, so the ranks are $0,\ldots,n$. A list of $W$ profiles with sizes $s_1\ge\cdots\ge s_W$ and $a_r$ entries of rank $r$ is a matrix of zeros and ones with row sums $s_i$ and column sums $a_r$. By the theorem of Gale and Ryser it exists exactly when the totals agree and $s_1+\cdots+s_j\le c_1+\cdots+c_j$ for all $j$, where $c_i$ is the number of ranks with $a_r\ge i$. A symmetric chain partition has exactly $a_r$ chains through rank $r$, and the chains are nested as sets of ranks, so its $i$-th longest chain has $c_i$ sets. The condition is therefore domination by the symmetric chain sizes. Remove rank 0 from the profile that has it, lift the rest, and put the empty set back under the chain with that profile. $\square$

So lifting is a sharper form of Griggs's conjecture. Griggs fixes only how many sets each chain has. Lifting fixes the ranks as well. The best general result found in the literature is that of Sudakov, Tomon and Wagner: all but a vanishing share of the chains can have nearly the average size. These sources list both conjectures as open. A single list that does not lift would leave both conjectures open, because other lists with the same sizes may still lift.

## Two optional ranks always lift

The next theorem needs only regularity. Let an order have levels $L_r$ of sizes $a_r$. Call it **regular** when for any two levels $r<s$ every element of $L_r$ lies below the same number of elements of $L_s$, and every element of $L_s$ lies above the same number of elements of $L_r$, and these numbers are positive. Assume also that the sizes do not decrease up to the largest level, or up to two adjacent largest levels, and do not increase after that. The sets of $n$ labels form such an order.

**Theorem 2** (`written`). *Take a regular order with one largest level or two adjacent ones, of size $W$, and at most two smaller levels. Every list of $W$ profiles that satisfies the counting conditions lifts.*

*Proof.* First a remark on matchings. In a regular pair of levels let every element of the smaller level spread one unit evenly over its neighbors. Each element of the larger level, of size $b$, then receives $a/b\le1$, where $a$ is the smaller size. A fractional matching that covers a side completely can be replaced by an honest matching that does so. Two levels of size $W$ therefore have a perfect matching. Fix it and treat each matched pair as one **pole**. There are $W$ poles. Every smaller level still spreads evenly over the poles.

*One small level.* Match it into the poles.

*Two small levels $r$ and $t$ on different sides of the poles.* A list is determined by the number $k$ of profiles with both ranks, where
$$\max(0,a_r+a_t-W)\le k\le\min(a_r,a_t).$$
Let $S$ be a set of poles that can be matched with all of $L_r$, and $T$ one for $L_t$. Every pair $(S,T)$ gives a partition with $k=|S\cap T|$.

* The largest $k$ occurs. Say $a_r\le a_t$. Send flow from $L_r$ through the poles, each with capacity one, to $L_t$, each element with capacity one. Even spreading sends $a_r/W$ through each pole and $a_r/a_t\le1$ into each element of $L_t$. An integral flow of the same value $a_r$ matches $L_r$ with a set $S$ of poles that is also matched into $L_t$. An augmenting path keeps covered poles covered, so the matching into $L_t$ grows to one that covers $L_t$ and a set $T\supseteq S$ of poles.
* The smallest $k$ occurs. Match $L_r$ and $L_t$ together into the poles. Even spreading gives each pole $(a_r+a_t)/W$. If this is at most one, there is a matching that covers both levels and $S\cap T$ is empty. If it is more than one, divide by it. Then every pole is covered and there is a matching that covers all poles. Extend its two halves by augmenting paths. Now $S\cup T$ is everything and $|S\cap T|=a_r+a_t-W$.
* Everything between occurs. Let $S$ and $S'$ both be matched with all of $L_r$. The union of the two matchings contains a path from any pole of $S\setminus S'$ to a pole of $S'\setminus S$. Exchange the matchings along this path. This replaces one pole of $S$ by one of $S'$ and changes $|S\cap T|$ by at most one. Repeat until $S'$ is reached, then do the same for $T$.

*Two small levels $r<s$ on the same side, say below.* The list is determined by the number $k$ of profiles with both. It satisfies $0\le a_r-k\le\min(a_r,W-a_s)$. Match $L_r$ and $L_s$ together into the poles with weight one on every element of $L_s$ and weight $\min(1,(W-a_s)/a_r)$ on every element of $L_r$. Even spreading respects the capacity of the poles. So the two levels together have a matching with at least $a_s+\min(a_r,W-a_s)$ edges. Start from a matching that covers $L_s$ and augment it to the largest size. It still covers $L_s$, and it covers at least $\min(a_r,W-a_s)$ elements of $L_r$. Delete edges at $L_r$ until exactly $a_r-k$ of its elements remain. Each of these sits directly under its own pole. The level $L_r$ is not larger than $L_s$, so it can be matched into $L_s$. Use this for the other $k$ elements of $L_r$ and continue each along the matching of $L_s$. Two levels above the poles are treated the same way. $\square$

**Corollary** (`written`). *Every list of profiles on at most five labels lifts.* For $n\le5$ only ranks 1 and $n-1$ are optional. The theorem also applies to any $n$ when only the middle and two further ranks are kept.

## Three optional ranks can fail in a regular order

**Theorem 3** (`written`). *There is a regular order with ten elements, levels of sizes $2,2,4,2$, and a list that satisfies the counting conditions but does not lift.*

*Proof.* Take two separate copies of the order with levels of sizes $1,1,2,1$ in which every element lies below every element of a higher level. Call the levels 1, 2, 3, 4. Level 3 has the largest size 4. Consider the list

~~~text
1 2 3 4      3 4      1 3      2 3
~~~

Each of ranks 1, 2 and 4 occurs twice and rank 3 four times. Suppose it lifts. The chain $1\,2\,3\,4$ lies in one copy and uses its only elements of levels 1, 2 and 4. The other element of level 3 in that copy has nothing left to share a chain with, so its profile is $3$ alone. That is not in the list. $\square$

The symmetries of this order carry any chain to any other chain with the same profile. So the uniform average over all chains of each profile covers every element exactly once, just as it does for sets of labels. The fractional version of lifting always has this solution. Theorem 3 shows that averaging together with regularity cannot prove that whole chains exist. A proof for sets of labels must use more, for instance that the order between two levels is connected.

## Six labels

**Computed.** At six labels the optional ranks are 1, 2, 4 and 5. There are 27,165 lists after the full set is set aside. Each has been lifted. A random walk on actual chain partitions, which exchanges sets between two chains and prefers lists seen less often, reached all but two. A satisfiability solver gave partitions for the last two, $1\,3\,5$ four times with $1\,2\,3\,5$, $1\,3\,4\,5$ and $2\,3\,4$ fourteen times, and $1\,3\,5$ five times with $1\,2\,3\,4\,5$ and $2\,3\,4$ fourteen times. A separate program read the stored partitions, checked nesting and coverage on the actual sets and compared the profiles with an independent enumeration of all solutions of the counts.

## What Lean checks

[RankLift.lean](../../proofs/RankLift.lean) proves that a list of profiles on at most five labels lifts exactly when it satisfies the counting conditions (`lift_iff`), and Theorem 3 (`no_lift`). Status: `Lean-accepted`. Theorem 2 for general levels is on paper. An unfinished Lean file with Hall's theorem and the exchange step exists, but it does not contain Theorem 2.

## Scope and limits

At seven labels every one of 930,302 lists was lifted (`computed`), but this is only part of all lists. They come from a program that looks for lists with few different profiles, so they are no random sample. Seven and more labels remain open for arbitrary lists. Nothing here bounds the size of a smallest exception if there is one.

## Sources

Searched: chain partitions of the Boolean lattice with prescribed sizes, prescribed ranks or rank sets, normalized matching, Füredi, Griggs, Lehman and Ron. No earlier result on prescribed rank sets was found.

* [Sudakov, Tomon and Wagner, Uniform chain decompositions and applications](https://arxiv.org/abs/1911.09533), Conjectures 1.1 and 4.1 and Theorem 1.2.
* [Tomon, Decompositions of the Boolean lattice into rank-symmetric chains](https://arxiv.org/abs/1509.07346).
* [Bastide, Groenland, Jacob and Johnston, Exact antichain saturation numbers via a generalisation of a result of Lehman-Ron](https://arxiv.org/abs/2207.07391), for disjoint chains without skipped ranks.
