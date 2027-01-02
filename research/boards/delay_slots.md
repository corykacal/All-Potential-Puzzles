# The exact number of slots for a finite move limit

A player moves one counter between numbered slots. Each button always applies the same permutation. There is one start and one winning slot. Given exactly which button strings through length $N$ should win, **how many slots must we build?** The [compiler](../../lab/delay_slots.py) either proves impossibility or returns the minimum and actual permutations. It does not search over permutations.

## A five-slot challenge

Make **a** and **bc** the only wins in at most two presses. The player may stop after zero, one or two presses. Use five positions in a line and a single coin. Begin on 0, aim for 1. Read each instruction at the current slot.

| Button | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| a | 1 | 3 | 0 | 2 | 4 |
| b | 2 | 3 | 0 | 4 | 1 |
| c | 3 | 0 | 1 | 2 | 4 |

The design puzzle is to fill in such rows, using each destination once per row. Reset by moving the coin back to 0 or applying inverse permutations in reverse order. The play rule tests only the ending slot. Landing early and continuing can lose. There is no randomness, hidden state or extra clock in the mechanism. A referee limits the length. This table already admits an unwanted win **bba** at three.

Five slots are forced. Three are needed for the start, the intermediate state after **b**, and the goal. One extra slot is needed at distance one, another at distance two. In general the minimum for exactly these two wins through length $N\ge2$ is **$2N+1$**. Below we derive this from a general formula.

## First force the useful transitions

Take a finite alphabet and a nonempty list of winning words of length at most $N$. Use the [two-way folding procedure](../words/opposite.md#inferring-a-rule-from-a-few-wins) to obtain a partial injection per letter on $n$ states. Every state and every defined edge occurs on a prescribed winning path. All other words of length at most $N$ must lose. If folding accepts an extra one, no solution exists. The compiler checks this by counting winning paths of each length by dynamic programming and comparing the total with the number of distinct supplied wins. If the list is empty two fixed slots, one unreachable, are optimal.

More generally start from a trim partial deterministic machine with injective letters, one start and one goal. Write $p_q$ for the shortest distance from the start to state $q$, and $s_q$ for its shortest distance to the goal. A missing transition means rejection regardless of the remaining input. Assume
$$
N\ge \max\left(\{p_q+s_q\}_q \cup \{p_q+1+s_j:q\xrightarrow{a}j\}\right).
$$
This holds automatically for the folded positive paths. For a fixed trim machine $N\ge2n-1$ suffices.

**Why every competitor must contain this partial machine.** Choose shortest words $u_q,v_q$ achieving these distances. In any total permutation machine answering the same tests through $N$, the slot reached by $u_q$ is the unique one from which $v_q$ wins. Distinct $q,j$ give distinct slots. At least one of $u_q v_j,u_j v_q$ is short enough to test, by adding their lengths. Neither can win in the partial machine by backwards uniqueness. Every old edge is forced by the winning word $u_q a v_j$ and backwards uniqueness in the competitor. This also pins the start and goal.

## A sum of worst deficits

For letter $a$, let $I_a$ be the old states missing an outgoing $a$, and $J_a$ the old states missing an incoming $a$. They have equal size. At each distance $i=1,\ldots,N$ compute
$$
b_i = \max\left(0,\max_a\left[
\#\{q\in I_a:p_q+1\le i\}
-\#\{j\in J_a:N+1-s_j\le i\}
\right]\right).
$$
For an empty alphabet take zero. The exact minimum is
$$
\boxed{n+\sum_{i=1}^N b_i}.
$$
Every optimal machine has exactly $b_i$ extra positions at shortest distance $i$.

**Lower bound.** Let $C_i$ count extra slots reachable within $i$ presses, with $C_0=0$. At threshold $i$, letter $a$ must send the first counted set and the $C_{i-1}$ previous extras to distinct destinations. Each lands either among $C_i$ or in the second counted set. Indeed, all other old incoming edges are taken. If a missing edge or an edge out of an extra slot reaches old $j$ by time $i$, appending $v_j$ gives a win after a previously illegal step. Every path reaching an extra slot has already used such a step. Thus $i+s_j>N$. Rearranging the cardinalities gives $C_i-C_{i-1}\ge b_i$ for every $i$.

**Construction.** Add $b_i$ new slots marked with distance $i$. Complete each letter separately with the same new slots. Sort both of the following lists and match by rank, breaking ties arbitrarily.

| Unused sources and their times | Unused targets and their release times |
|---|---|
| Each $q\in I_a$ with time $p_q+1$ | Each $j\in J_a$ with time $N+1-s_j$ |
| Each new slot of mark $d$ with time $d+1$ | Each new slot of mark $d$ with time $d$ |

The lists have equal lengths. At every threshold the number of available sources is at most the number of released targets, precisely by the inequalities above. At $N+1$ everything is counted. Thus no match has a release later than the source time. Each row is now a permutation.

By induction any visit to an old state takes at least $p_q$ steps and any visit to a new slot at least its mark. Old edges satisfy the shortest-path inequality. Matched edges obey the release bound and $N+1-s_j>p_j$. Consider the **last** matched edge on any winning path using one. It must reach an old state $j$ since subsequent edges are old. That arrival takes at least $N+1-s_j$ steps, and the remaining suffix takes at least $s_j$. Thus no new win occurs by $N$. Equality in total size now forces equality in every layer of the lower bound.

## Consequences

For the opening challenge the partial edges are $0\xrightarrow a1$ and $0\xrightarrow b2\xrightarrow c1$, giving $p=(0,1,1)$ and $s=(1,0,1)$. Button **c** forces one extra slot at time one. Button **b** forces one at time $N$. All intermediate layers need two. This gives $3+2+2(N-2)=2N+1$. Taking the maximum only **after** summing a button's deficits would miss the changing bottleneck.

For a fixed partial rule let $D=\max_a|I_a|$, zero if there are no letters. Write $P=\max p_q$ and $S=\max s_q$. Once the threshold holds and $N\ge P+S$, the first $P$ and last $S$ layers have fixed profiles measured from their respective ends. Every middle layer costs $D$. Thus each additional press requires **exactly $D$ additional slots**. A permanently invalid move with an unbounded play limit cannot be implemented by a finite permutation machine with this single-goal test when $D>0$. The [infinite tail construction](../words/opposite.md#the-two-scans-suffice) explains what changes for an unbounded group action.

Allowing repeated colors gives [a different recurrence](delay_colors.md) that minimizes every color simultaneously. The two algorithms agree on all binary examples through three moves, although one folds only winning paths and the other partitions all continuation behaviors.

This also bounds the cardinality of any finite group using two opposite scans. A normalized test $A(w)B(w)^{-1}=c$ reads the word into the state $A(w)^{-1}cB(w)$ by permutation updates, from $c$ to the single goal 1. Its state count is at most the group order. The converse construction on two copies of the slots gives a finite permutation group but need not attain the same group order.

## Checks and limits

~~~python
from lab.delay_slots import from_wins
d = from_wins(['a', 'bc'], 'abc', 2)
assert d.machine.n == 5 and d.layers == (1, 1)
assert d.machine.accepts('bba')
~~~

[The tests](../../lab/test_delay_slots.py) classify all $2^{15}=32768$ binary win tables through length three. The impossible count is 32305. The respective counts for one through six positions are 1, 7, 39, 162, 192 and 62. An independent search enumerates all pairs of permutations on at most five slots with every choice of target and start fixed at zero by symmetry. It agrees on every table through five slots. The 62 remaining feasible tables have actual six-slot witnesses. The impossibility proof beyond the enumerated sizes uses folding. Run `python -B lab/test_delay_slots.py`.

[Lean](../../proofs/DelayProfile.lean) verifies the cumulative inequalities, sorted matching, minimum and unique optimal profile given the time lists. [DelaySlots.lean](../../proofs/DelaySlots.lean) starts from the machine and proves the pinning, the rejection argument and the boxed minimum for every $N$ above the threshold, the cost $D$ of one more press, and $2N+1$ for the opening challenge. It also proves that a nonempty list of wins is possible exactly when some trim partial machine has these wins through $N$. That folding finds this machine is a separate written argument. No hand trial is claimed.

For related work compare [Angluin on reversible languages](https://doi.org/10.1145/322326.322334) and [Nayak on length-limited automaton simulations](https://arxiv.org/pdf/quant-ph/9904093#page=6). The cost here is total positions under complete permutation moves with one winning position. Historical priority is unverified.
