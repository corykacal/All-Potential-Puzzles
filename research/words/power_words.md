# Moving one seam on several signed loops

Take a collection of loops in the [three-scan construction](power_decide.md). Write $a,b,c,\ldots$ for public probes and capitals for their inverses. Each probe is a loop in the space of successful motions. Compare two ordered lists of **words** in these probes. The question is whether the loops deform to the corresponding targets while sharing one moving base solution. The moving piece itself still has fixed endpoints. The cost here is how many questions about individual labels we need to ask.

**Three loops that disagree.** Compare $(a,b,ab)$ with $(a,b,ba)$. Every entry can deform separately, since $ab$ and $ba$ differ by a cyclic shift. The triple fails even if every public letter lies in the same orbit. In contrast, $(a,b,ab)$ works with $(a,Aba,ba)$ by sliding the shared seam across $a$. Here $Aba$ means $a^{-1}ba$.

## Try the word puzzle

Write one word per row. Cancel adjacent inverse pairs whenever possible. The goal is to match the entire ordered target. Use two kinds of move.

1. Pick a signed letter $x$. On **every** row put $x^{-1}$ at the front and $x$ at the back. Cancel again.
2. Interchange two letter names throughout all the rows if the names are connected on the supplied graph. Change the corresponding capitals too.

The test also works if swaps are restricted to edges. A sequence of swaps along a path and back can exchange the endpoints while restoring the internal names. Undo the moves in reverse to reset. With finite graphs this is a paper puzzle. The infinite version allows a program to report edges over time. The question is whether there exists a finite solution using the eventual reports. No time limit or shortest swap requirement is imposed.

For instance, draw edges $ac,bd$. Start at $(a,b,ab)$ and aim for $(c,Cdc,dc)$. Swap both pairs and slide across $c$. Now try $(c,d,dc)$ instead. The same obstruction as for the first triple survives renaming.

## The number of alternatives

Write $a\sim b$ if the two public letters lie in one orbit. Compile the tuple comparison to a list of alternatives. Each alternative requires **all** of its indicated pairs to satisfy $\sim$. An empty alternative works unconditionally. No alternatives means impossible.

* If some two source words fail to commute, at most **one** alternative is needed. It uses at most one pair per distinct source letter.
* If all source words commute, after discarding identities it suffices to try the rotations of a shortest cyclically reduced entry. A length-$m$ single word can require **$m$ alternatives and $m^2$ individual tests** in an explicit disjunction of conjunctions, uniformly over equivalence relations.
* With $N$ input symbols including row delimiters, the [compiler](../../lab/power_words.py) takes $O(N^2)$ time and $O(N)$ working space while streaming the alternatives, counting ordinary letter and dictionary operations at unit cost. It never asks whether any orbit equality holds.

This is a reduction to finitely many **positive** equality tests. In the universal housing those tests are enumerable and can remain undecidable.

### Why the word puzzle represents the motion question

A shared base path acts by one conjugation. If a nonidentity entry is involved, [malnormality](power_decide.md#from-the-lemma-to-one-finite-housing) forces a successful conjugator into the swap group $H=F\rtimes C$, where $F$ is free on public letters and $C$ free on reported swaps. On the public subgroup this action consists of a common inner conjugation and a permutation of the basis preserving each orbit. Conversely every such finite renaming is implementable. A partial bijection between the two supports inside each orbit extends to a finite permutation by closing directed chains, and the path swaps implement it.

Thus the two paper moves generate exactly the needed comparisons. The algebraic tests use only free reduction and the orbit relation. Identity entries must correspond to identity entries, after which we may omit them. The case of no remaining entries always succeeds.

## A canonical choice when two words do not commute

Use the Cayley tree of $F$, with directed steps by right multiplication and the group acting by left multiplication. For a nonempty reduced tuple $U=(u_1,\ldots,u_r)$ of nonidentity elements and a vertex $x$, write

$$
d_i(x)=|x^{-1}u_i x|=\tau_i+2d(x,A_i),\qquad
L(x)=\sum_i d_i(x).
$$

Here $A_i$ is the translation axis and $\tau_i$ the cyclically reduced length. The geodesic from $x$ to $u_i x$ reaches the axis, follows it by $\tau_i$, then leaves it by the translated approach. Each $d_i$ is convex on tree paths.

**A bounded region.** Two noncommuting elements with translation lengths $p,q$ have axes intersecting in fewer than $p+q$ edges. Otherwise choose their signs so both translate forward along a common segment of that length. Both products send its first vertex to the same vertex. The action is free, forcing commutation. This is also the [axis overlap lemma](https://math.ou.edu/~nbrady/papers/trees.pdf#page=5).

Let $L(x),L(y)\le S$. The portion of $[x,y]$ off either selected axis has length at most the sum of the endpoint distances to that axis, by projection in a tree. Thus the total number of edges outside the common part is at most

$$
\frac{L(x)+L(y)-2p-2q}{2}\le S-p-q .
$$

Adding the overlap gives $d(x,y)<S$. This diameter bound does not require a locally finite tree.

**Select a vertex.** Minimize the vector $(L,d_1,\ldots,d_r)$ in lexicographic order. Natural number minima exist. Successively minimizing each convex coordinate leaves a convex subtree. If two neighbors survive, they have equal distances to each axis. An edge with that property lies on the axis itself. Thus the minimum set is a single vertex or a segment on the first axis, finite by the diameter bound. In the latter case take the first vertex in the translation direction of $u_1$.

This choice commutes with every basis renaming. Replacing $U$ by $g^{-1}Ug$ takes the chosen vertex $x$ to $g^{-1}x$. So the rebased tuple $x^{-1}Ux$ is invariant under simultaneous inner conjugation and transforms by the given permutation under renaming. Its total length is at most the starting length.

**Compare.** Rebase the two tuples separately. Match positions row by row. Every sign must agree, repeated occurrences of a letter must demand the same image, and distinct letters must demand distinct images. A mismatch makes the problem impossible. Otherwise every matched name must lie in the orbit of its assigned partner. This single conjunction is sufficient by the extension of partial bijections. Any successful transport had to match these very positions by equivariance, proving necessity.

### Finding the vertex

At the current vertex write $w_i=x^{-1}u_i x$ in reduced form. Count how often a signed letter $a$ appears as a first letter or as the inverse of a last letter, calling this $c_a$. Then

$$
L(xa)-L(x)=2(r-c_a).
$$

A direction improving the length vector must have $c_a\ge r$. There are at most two such directions, so trying both costs linear time. Walk in any strictly improving direction until there is none. This finds a global minimum. Along a path to a better vertex, coordinates preceding the first improved one cannot increase above their common endpoint values by convexity. The first improved coordinate must drop strictly by the first step, again by convexity.

In the noncommuting case strict descent never revisits a vertex. All steps lie in the initial sublevel set, so there are fewer steps than the initial total length. At a minimum, follow the inverse last letter of the first row as long as the lengths remain tied. When a tied edge exists in the backwards direction the first row is cyclically reduced and this is precisely that direction. The diameter bound applies again. The code tests commutation with a shortest row in linear total time by reducing both products with every row. A nonidentity element's centralizer in a free group is cyclic, since it acts faithfully by translations of that element's axis.

## When all the words commute

Then all axes coincide. The same descent walks to their common axis in at most the total initial length. Every point there minimizes every coordinate. All words are powers of one primitive root at that point. Here primitive means the shortest root under taking powers. Moving by a shortest nonidentity row along the line restores the tuple, so trying all offsets in one such period suffices. A commuting tuple cannot match a noncommuting tuple. Each offset gives the same positional test as before.

**Sharpness as an explicit formula.** Take one word $a_1\cdots a_m$ and another $b_1\cdots b_m$ with all $2m$ names distinct. A rotation gives exactly $m$ required matches. The $m$ rotations yield $m$ incomparable minimal successful equivalence relations on these letters, each consisting of disjoint pairs. Any conjunction true at one such relation generates, by equivalence closure of its own equalities, a least relation where it is true. For a sound formula this least relation must be the chosen matching itself. Hence no clause can cover two minimal matchings and every such clause needs all $m$ pairs. This proves both lower bounds. It concerns a uniform disjunction of conjunctions using the given names. Algorithms with shared computations or access to a specific orbit solver have different costs.

## How many common base paths remain?

For any nontrivial list the possible trace classes of a successful change of base, if one exists, are a translate of its simultaneous centralizer. The latter is a free group of countably infinite rank in the noncommuting case, and the product of such a free group with $\mathbb Z$ in the commuting case.

Indeed the centralizer lies in $H$ by malnormality. Project to $C$. The image is free by Nielsen–Schreier. It has infinite rank since it contains every $c_s^2$, with independent images in the abelianization of $C$. The kernel is the centralizer in $F$, trivial for a noncommuting pair and otherwise cyclic generated by the common root. In the latter case each centralizing element acts on $F$ by an automorphism fixing a nonzero power of the root, hence fixes the root itself by uniqueness of roots in a free group. This central extension splits by lifting the free basis of its image. This describes the possible classes of the common base track. It does not classify entire homotopies of the lists.

## Checks and precedents

~~~python
from lab.power_words import alternatives, possible
start = [(1,), (2,), (1, 2)]
assert possible(start, [(3,), (-3, 4, 3), (4, 3)], lambda x: x % 2)
assert not possible(start, [(3,), (4,), (4, 3)], lambda x: x % 2)
assert len(list(alternatives([(1, 2)], [(3, 4)]))) == 2
~~~

Run `python -B lab/test_power_words.py`. The [independent search](../../lab/test_power_words.py) checks all $17^4=83521$ ordered pairs of two-row lists on two names with each row reduced of length at most two. It explores common conjugation directly with that length cap and compares both possible orbit partitions. The cap is valid by convexity of each row's length along a shortest conjugator path. A conjugator in the two-name subgroup suffices after renaming by retracting any other names away. Additional tests cover long common conjugators and the sharp examples through ten letters.

[Bridson and Howie, Theorem A and Sections 7–8](https://people.maths.ox.ac.uk/bridson/papers/BHowIJAC/BHijac.pdf#page=2) already study simultaneous conjugacy, the cyclic split and graphs with a common base. [Buckley and Holt, Theorem 1](https://arxiv.org/pdf/1111.1554#page=1) give an efficient algorithm in a fixed hyperbolic group. Matching names at fixed positions is related to [Baker's parameterized matching](https://www.sciencedirect.com/science/article/pii/S0022000096900033). Our question is the size of the formula in unknown orbit equalities when renaming and base movement are allowed together.

The [Lean result](power_decide.md#formal-scope) treats lists of individual public probes and transfer through embeddings. The signed-word argument, canonical vertex, formula size and centralizer here have mathematical proofs only. There is no claim of historical priority or physical trial.
