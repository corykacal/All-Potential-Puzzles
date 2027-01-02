# Fixed width with forward distinction

**At every fixed integer width $b\ge6$, signed trace feasibility is PSPACE-complete for two total buttons with two colors and pairwise forward-distinguishable reference states.** One button is a permutation and may be required to use one branch. The result holds without a seat limit or with at most twice the reference size. This combines the two restrictions in [The second branch](trace_fixed.md). The threshold 6 is an upper bound for this construction. We do not settle the combined problem for widths 2 through 5.

The [signed trace contract](branch_back.md#exact-signed-trace-compiler) requires every seat to be forward reachable. The player sees button names, signs and display colors. Each button has one active forward branch at a seat. Branches are partial injections, cost a step each and can be undone. Their numbers are hidden. The goal is to reproduce precisely the finite traces possible from the start. Width bounds incoming edges per button per seat, by numbering arrivals independently.

We use the [polynomial space upper bound](../travel/trace_price.md#polynomial-space-without-listing-covers). A forward prefix determines a unique continuation language. Hence every seat projects to its corresponding reference state when the latter have distinct forward observations, and every state occurs. For a matching projection it suffices to preserve forward moves and colors and to cover the full union of inverse continuation languages at each seat.

## Revealing a state without spoiling all alternative walks

The obstacle is that a single alternative cannot cover a different forward-distinguishable state. We replace each ordinary alternative by many states, with a small amount of uncertainty left after a player probes one and walks backwards. The number of alternatives must stay polynomial, and the number merging at each step must stay bounded.

For now allow named total columns and several visible colors called roles. A core role contains one **special** state and some **ordinary** states. Each ordinary name has a distinct $k$-bit code within its role and comes in all $2\cdot 3^{k-1}$ versions. Each bit except the last carries a mask chosen independently from $0,1,2$. The last bit uses just $0,1$. Write an ordinary state as a name and its vector of masks. We will use $k=O(\log n)$ on input size $n$. Special states have no code or masks.

Four query columns each read one coordinate of the answer vector for the first remaining bit. The table lists the four answers in order.

| Code bit | Mask 0 | Mask 1 | Mask 2 |
|---|---|---|---|
| 0, before last | 1000 | 0100 | 0011 |
| 1, before last | 0010 | 0001 | 1100 |
| 0, last | 0011 | 1100 | — |
| 1, last | 0101 | 1010 | — |
| special | 0000 | 0000 | 0000 |

A query displays its answer and discards this bit and its mask. Give each starting role its own chain of query levels. At depth $i$ strictly between 0 and $k$, the role records the starting role and the **whole answer string so far**. An ordinary node stores just the remaining code suffix and masks. Equal data give the same node. The special has one node there, displaying answer zero. At depth $k$ stop at a terminal whose role records the starting role and complete answer string. All arrivals with this data use the same terminal. Use only nodes reached by these queries. The terminals have no further query action except identity. Other columns fix intermediate nodes. All unspecified entries everywhere are identities.

**Forward distinction.** Within the table the six answer vectors before the last position are distinct, as are the four at the last position. None gives four zeros. Separate forward words therefore recover every remaining bit and mask by choosing which answer to read at each depth. This also distinguishes the special path. Roles already distinguish different levels, previous answers and terminals.

**What a return forgets.** Before the last position each query gives zero on exactly two masks for either code bit. Any two such zero conditions, even for *different* code bits, have a common mask since both allow two of three choices. This property is needed when a query is undone with a different column or the ordinary name changes.

Fix a walk on special nodes, up to a first common terminal. Suppose we have a matching ordinary name, with masks independently available at each position, either unrestricted or subject to one previous zero condition. The final mask stays unrestricted. Before the final position a positive query can match the special zero by the intersection property, then discards that coordinate. On a reverse query restore the previous chosen ordinary name, prefixing the corresponding dropped bit. Either of the two masks satisfying the reversing query can be restored, independently of the other masks. Use the all-zero prefix when returning to an intermediate level. All these nodes exist since each discarded mask could independently give zero. Thus arbitrarily many partial probes and reversals preserve the stated availability, even if the reverse query differs from the forward one. A final query can always give zero since the two final masks give complementary answers. This reaches the same terminal on both sides. Undoing a final query need never be simulated separately because we have already reached that common state.

The same availability argument works on core edges carrying masks unchanged, dropping the first mask or reversing such a drop. These edges retain the final position until reaching a shared terminal. The name can change arbitrarily along those edges. Previously retained conditions constrain the mask values themselves, regardless of how the next name encodes its bits. Formally, along any chosen route of compatible names the reachable ordinary states contain the product of the indicated mask sets. This is a statement about possible traces, with no requirement for an online choice of a branch.

## The core roles

Reduce from [inverse automaton intersection emptiness on two generators](https://arxiv.org/pdf/math/0701264#page=7), Theorem 3.1 of Birget and Margolis. Each generator is a partial injection, and its negative acts by the inverse. Take a nonempty list of machines with disjoint states and starts $V_i$.

Use two sides $j=0,1$ with distinct roles. Each has the following layout, with one special at each core role. Each ordinary name at a role always gets all versions for the bit count there. In addition to the four query columns use these core columns.

* A leaf role has special $U_j$ and ordinary names for all machine states, one **sentinel** $W_i$ per machine, and one absorbing name $X_x$ per machine state $x$. Start at $U_0$. Column $P$ swaps corresponding leaf states across sides, retaining masks. Outside the leaf roles it is identity.
* Each generator $a$ has a junction role on each side. Both $L_a,R_a$ send the special leaf to its special junction. Give each defined step $x\xrightarrow a y$ a distinct ordinary junction receiving $L_a$ from $x$ and $R_a$ from $y$. Give each sentinel and absorber its own junction reached by both columns. Send any missing half-edge of $x$ to the junction of $X_x$. These edges preserve masks.
* Column $Z$ climbs from the leaf to a root role in $d-1$ steps. On each side the special goes up a single path ending at $S_j$. The ordinary path system starts **only** at $V_i,W_i$, putting these two under the same immediate parent. Thereafter group parents in pairs, allowing a singleton, until reaching the root role. Continue with singleton groups if needed. Each step drops one mask and reduces the code length by one, from $d$ at the leaf to 1 at the root. No relation between the codes at different roles is required.
* A different column $Y$ climbs from the leaf through $d-1$ steps of its own, again reducing the code length from $d$ to 1. Here **every** leaf participates. Group ordinary names in pairs or singletons separately in two classes. The successful class consists of nonfinal machine states and all absorbers. The failing class consists of final machine states and all sentinels. End with at most one name of each class. One final $Y$ drops the last mask and reaches a common success terminal from the special and the successful class, or a different failure terminal from the failing class. Give these terminals distinct roles per side and omit unused terminals.
* Every intermediate role of the $Z,Y$ paths, including the $Z$ root, gets its own query chain as above. Both leaf and generator junction roles have $d$ bits. Take $d\ge3$ least such that $2^{d-2}$ covers the largest of the numbers of ordinary leaf and junction names and twice the number of machines. At each grouping step take as many pairs as possible. At a role with $k\ge2$ assign codes with **first bit zero**. This fits because the $Y$ classes each have at most $2^{k-2}$ remaining names at this level, and all other roles need at most $2^{k-1}$ names. In the $Y$ system each class therefore reaches a single name by the two-bit level. Each of those names has its own one-bit parent. In the $Z$ system the first step pairs starts with sentinels, and the next $d-3$ steps leave one name per side at the two-bit level. Each has a single one-bit parent, the ordinary root name on that side.

Add a target $T$ with its own role. There are $r=2\cdot2=4$ ordinary root states over both sides, counting masks. Add $b-2-r$ padding states with individual roles. Column $H$ sends all ordinary and special roots and padding to $T$, which itself stays fixed under $H$. For each ordinary core state including its specific mask vector, and each padding state, make a separate access column from $T$ to it. This column fixes every other state. Every state is forward reachable, including the two sides via $P$, the target via a special root, and query nodes via their starting roles.

## Which returns can be omitted?

In the $H$ return at $T$, its own loop is mandatory by role. Each ordinary root or padding predecessor is mandatory too. Its private inverse access can reach the role of $T$ in one step, and no other predecessor can do this under that column. There are $b-1$ such mandatory predecessors including the loop.

**Empty intersection.** We show the ordinary roots on side $j$ cover $S_j$. Follow a trace from that special root until it ends or first reaches $T$, a query terminal, or a $Y$ terminal. These endpoints are shared, so after such a hit the identical continuation works. Before it, all nodes of the given walk are special. No outside edge enters these special nodes.

First ignore partial queries. A sentinel can follow all leaf excursions and side changes. Ascend and descend the $Z$ system along its own branch. On any unfinished trip up the $Y$ system it can follow its own parents and on return retrace the branch. Identity moves can be copied, including an inverse self-loop at the $Z$ root. This suffices unless the first shared hit is a completed $Y$ success.

For that case look at the **last descent to a leaf from its immediate $Z$ parent**. Such a descent occurred since the start was a root. Until that step use a sentinel. At that step we may instead descend to the corresponding $V_i$. This choice is available for any machine by selecting its own sentinel route from the beginning. It works even if the last ascent was just one step.

After that descent, ignore incomplete $Y$ trips which return to the same leaf, and side changes which preserve the ordinary name. The generator excursions are
$$
L_aR_a^{-1},\quad R_aL_a^{-1},\quad L_aL_a^{-1},\quad R_aR_a^{-1}.
$$
They simulate a letter, its inverse or a stay. If any simulation needs a missing half-edge, choose that machine and return from the error junction to its absorber. The absorber can match every remaining excursion. Otherwise all machines read the same legal signed word, and some machine ends nonfinal by emptiness. In either case the chosen name can now complete $Y$ successfully.

Reinsert the partial queries using mask availability. All masks at the chosen ordinary root were available initially. Core reverse drops may restore any mask on the chosen child. The final query, if any, can reach the same zero terminal. This proves coverage for arbitrary signed prefixes.

**Common accepted word.** From $S_j$ descend $d-1$ times by inverse $Z$, perform its excursions, and complete $Y$ to success. Specify all visited roles. The other special has the wrong side. Any matching ordinary descent must reach a start or a sentinel. A sentinel fails, and from each start the legal excursions are forced to follow the machine to a final state. The roles exclude identity moves in place of the indicated steps. Thus each special has an exclusive trace.

## Width accounting

In the common-word case all $b+1$ sources are mandatory. In the empty case the $b-1$ mandatory types already fill width $b-1$, leaving no place for either special to arrive. We exhibit width $b$ in this latter case.

Duplicate $T$, padding and every ordinary core state except the one-bit $Y$ level just before the success and failure terminals. Keep each special core state single with index its side. **Share all intermediate query nodes, the one-bit $Y$ states and every terminal** between the two copies. Retain the index whenever possible and use the sole copy at a singleton destination. The shared nodes only move to other singletons. Each $T$ copy is reached via its own special, and access reaches the ordinary copies. The only missing predecessor types are one special root at each $H$ return to $T$, covered as proved above. All $b$ slots there are used.

Here are the largest possible incoming counts per column.

* Each grouping step takes at most two ordinary child names with three dropped masks each. At the $Z$ root a single child name contributes three arrivals alongside an identity loop. The shared one-bit $Y$ state also has just one ordinary child name, now with two copies, giving six arrivals. The success terminal receives two ordinary arrivals, the special and a loop.
* The first query from a role with at least two bits drops the fixed zero bit. At most two masks yield the required answer, with two copies each. A later nonterminal query may drop either bit, but each source is already shared. The whole preceding answer string is fixed by the destination. Thus there are at most four arrivals.
* A query terminal receives at most two ordinary arrivals because the final mask is determined by the bit and the answer. This also works for one-bit starting roles. The one-bit $Y$ states are shared and the $Z$ root has one ordinary name per side with two copies. A special and an identity loop bring the bound to four.
* Junctions, side exchanges and individual access columns fit width six. An access to a shared state adds at most two arrivals to its own loop.

One copy per state gives width $b+1$ for the larger case. This proves the two exact prices with at most twice the reference size.

## Two total buttons and two colors

Use a cyclic selector as in [the two-color construction](trace_fixed.md#distinguishing-all-states-before-using-any-inverse). Give every role a distinct binary string of a common length $h$. Make a phase cycle for each state. In order use all real columns displayed red, a red separator, $h+1$ green positions, another red separator, then the $h$ bits of the role. Button $A$ rotates the cycle. Button $B$ executes the current column without changing phase, acting as identity outside the real columns. Start at the first real column.

The longest green run identifies phase. Rotations read any role, so forward distinctions persist. Every named test can be spelled with rotations, reading the whole role after each step. Conversely every binary trace decodes by tracking the phase, erasing rotations and identity steps. A matching role trace reproduces all its displayed bits. The lower bounds apply at the $H$ phase and the lifted kits preserve widths and the seat ratio. The number of roles, columns and states is polynomial since $3^d$ and the $2^d$ possible answer histories per role are polynomial.

## Checks and limits

Run **python -B lab/test_trace_distinct.py**. The [checker](../../lab/test_trace_distinct.py) exhausts the local answer table, then builds four-bit examples of the named columns. It checks forward distinction, reachability, actual maximum loads and signed coverage against independent intersection tests. These include inverse-only acceptance, a partial generator and a pair of machines. The finite checks use one generator and precede the final phase expansion. In the two-state examples the two states share one absorber. This gives at most three incoming half-edges under a column and the junction loop. Unused junction names are accessible by their own columns. The complete one-state machines need no absorbers. They do not establish minimality of 6, physical realizability or historical priority.
