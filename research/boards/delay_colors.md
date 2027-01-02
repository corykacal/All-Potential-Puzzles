# How many reversible slots does a color rule need?

**A finite recurrence gives the minimum number of slots of each color simultaneously.** It works for every deterministic rule with a finite state set and every finite command limit. For a fixed rule, the minimum total is bounded, polynomial of a computable integer degree, or exponential. Even a two-letter puzzle can realize every polynomial degree.

## A six-slot puzzle

Place one token on slot 0. Slots 0, 1, 2 are red and 3, 4, 5 are green. Read each row as the destination from the current slot.

| Command | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| a | 1 | 2 | 0 | 5 | 3 | 4 |
| b | 0 | 3 | 5 | 4 | 1 | 2 |

For up to three commands the token finishes green exactly when an **a** occurs before a **b**, with gaps allowed. Try to move from red to green and back to red in four commands. For example **abbb** visits $0,1,3,4,1$. Reset by tracing the moves backwards. Both rows are permutations. The failure on a longer input is permitted. The six slots split three and three are optimal through length three. Through length four the same rule needs four red and six green slots.

In general choose a finite alphabet, a designated initial slot and a complete permutation of all slots for each letter. Every slot reports one fixed color. The goal is to match a specified output on **every word of length at most** $H$, including the empty word. The measured cost is the number of slots, allowing the same color on several slots. There is no extra clock, external memory or change in the permutations over time. The physical model allows arbitrary directed routes between slots for each command. This does not price the routing, additional mechanisms or printed parts.

## Count by remaining suffixes

Use a complete deterministic reference machine with states $Q$, start $s$, transitions $\delta$ and output color $\lambda$. A finite table of answers can always use a prefix tree with arbitrary transitions beyond the limit. A regular rule can instead use a compact description, even one with erasing transitions.

Let $\mathcal P_t$ partition states by equality of outputs after **all** suffixes of length at most $t$. Start with colors at $t=0$. To refine by one step, split each block by the tuple of successor blocks under all letters. Refinement stabilizes within $|Q|-1$ strict steps. In particular every block $P$ at depth $t>0$ lies in one block of $\mathcal P_{t-1}$ and its images under a fixed letter all lie in one such block.

At step $n=0$ put count one on the block of $s$ in $\mathcal P_H$ and zero elsewhere. Given counts $c_P$ at step $n<H$ on $\mathcal P_{H-n}$, compute the next counts on the coarser partition $\mathcal P_{H-n-1}$ by
$$
c'_U=\max\left\{
\sum_{P\subseteq U} c_P,\quad
\max_{a}\ \sum_{\delta(P,a)\subseteq U} c_P
\right\}.
$$
Ignore the second term for an empty alphabet. At step $H$ the blocks are colors. Those counts are the answer.

**Necessity.** In any candidate, take the slots reachable by words of length **at most** $n$. Label each by the block of the reference state reached by such a word. This is well defined. Any two words reaching the same slot have the same continuation outputs through the remaining $H-n$ commands. At the next step each old slot retains its place under the coarser label. Also, separately for each letter, all old slots whose images belong in $U$ need distinct targets there. These are precisely the two lower bounds. Their monotonicity gives the claim by induction.

**Construction.** Keep a permanent slot for every old slot, relabel it by the containing coarser block, and add just enough new slots to hit each $c'_U$. These temporary labels are for synthesis. Each block has a single color, unchanged by relabeling.

For each letter complete its assignments on the old slots. Previous assignments still land in the required coarser block because the previous condition tested one more step of suffixes. Within each destination block, reserve the targets of these assignments. The unmet demand is at most the remaining capacity since each reserved target also subtracts one source from the demand. Map the unassigned sources injectively to unused targets there. Different letters may use the same targets. The new slots need no outgoing assignments until the next step.

After step $H$, complete each partial injection to a permutation by matching unused sources and unused targets. Those last choices cannot affect any required word. This builds one machine satisfying every color minimum. Extra slots in any colors may simply be fixed. Thus the whole feasible region is specified by the separate lower bounds.

With just red and green, a machine with a single green goal is feasible iff the minimum green count is at most one. If it is zero, one extra unreachable green slot suffices. The companion [single-goal formula](delay_slots.md) derives the single-goal result from positive paths. Here the input specifies the full answer through the horizon.

## How the minimum grows

Minimize the complete reference machine by the stable partition and remove unreachable states. Let $D$ be a depth by which this partition stabilizes. For the first $H-D$ updates the rule uses individual minimized states. Write $b_q(n)$ for the resulting counts after $n$ such updates, starting with just the start state. The last $D$ updates preserve or increase the total and multiply it by at most $(1+|\Sigma|)^D$ overall. Indeed every letter routes the previous total once. Thus it suffices to study the fixed recurrence
$$
b_q(n+1)=\max\left(b_q(n),\ \max_a\sum_{\delta(p,a)=q} b_p(n)\right).
$$

All counts become positive by reachability and never decrease. A count propagates along any path with delay equal to its length.

* If a target $q$ has two predecessors under the same letter in its own strongly connected component, the total grows as $2^{\Theta(H)}$. From $q$ the count reaches both predecessors within a fixed number of steps. One more step at least doubles it back at $q$. The total bound per step gives the other direction.
* Otherwise process components in topological order, starting each component $C$ at degree zero. For each letter and target in $C$, consider each predecessor $p$ outside $C$. Take the maximum of the current degree and the degree of the component of $p$, **adding one to the latter** if this letter at this target also has a predecessor inside $C$.

For a component assigned degree $d$, each of its counts is $\Theta(n^d)$. To prove this by induction, external contributions alone have order at most $n^d$. An update using an internal predecessor uses just one. It adds at most $O(n^{d-1})$ from outside, or nothing for $d=0$. Thus the component maximum is bounded above by the largest external bound so far plus the sum of these possible increments, giving $O(n^d)$.

For the lower bound, an external predecessor of degree $d$ suffices by propagation. If the degree came from an external predecessor of degree $d-1$ and an internal predecessor together, follow a fixed return path from the target to that internal predecessor. Each circuit back to the target adds at least a constant times $n^{d-1}$ at late times. Summing over a linear number of circuits gives the required order. Propagation covers the component. Degree zero follows from positivity.

The maximum degree gives the total growth. Bounded size is equivalent to an exact permutation realization on all lengths since only finitely many machines have bounded size over fixed alphabets and colors.

## Exact price of an ordered pattern

Test whether a nonempty pattern of length $d$ occurs as a subsequence. Let its maximal consecutive runs of identical letters have lengths $\ell_1,\ldots,\ell_r$. For $H<d$ one red slot suffices. Otherwise write $k=H-d$. The exact counts are
$$
N_{\rm green}=\binom{k+r}{r},\qquad
N_{\rm red}=\sum_{j=1}^r\ell_j\binom{k+j-1}{j-1}.
$$
Thus **the number of runs is the polynomial degree**. For an alternating pattern the total is $\binom{H+1}{d}$. For one repeated letter it is $H+1$ once $H\ge d$.

**Proof.** State $i$ records how many successive pattern letters have been matched greedily, with state $d$ green. At depth $t$, the states needing more than $t$ further letters are indistinguishable. All other states are singletons because their shortest successful suffix lengths differ and are at most $t$.

Let $r_i$ count runs ending at or before position $i$, so $r_0=0$. While state $i$ is a singleton its count after $n$ steps is zero for $n<i$, otherwise
$$
b_i(n)=\binom{n-i+r_i}{r_i}.
$$
State zero retains one. On the matching letter a positive state receives the preceding state's count. It can also retain its own on that letter exactly when position $i$ ends a run, including $i=d$. In that case the recurrence adds the two counts, giving the formula by Pascal's identity. Within a run it takes the larger of the old count and the incoming count, giving the preceding state's count delayed by one step. The predecessor is still a singleton at the previous step whenever needed.

At step $H-d+i$ each state $i<d$ still stands alone. At the next step it joins the block of states too far from success, with state zero starting that block. Its count is retained in full. No transition can enter that initial segment from a higher state, so the block grows only by these additions. Summing the counts at those steps and grouping by $r_i=j-1$ gives the red formula. State $d$ stays alone throughout.

For an exponential comparison, report only the last binary command, defaulting to zero. Each update sends the whole previous population to either color according to the commanded bit. The minimum is $2^H$, equally split when $H>0$. Equivalently, two distinct length-$H$ inputs cannot reach the same slot. Cancel their common suffix by injectivity and compare the last different bits.

## Checks and precedents

The [compiler](../../lab/delay_colors.py) needs no enumeration of input words. Counting takes $O((H+1)(1+|\Sigma|)|Q|)$ elementary operations on integers of up to $O(1+H\log(1+|\Sigma|))$ bits, with ordinary constant-time table access. Only construction allocates a slot per output state.

~~~python
from lab.delay_colors import ending, subsequence, run_counts
p = subsequence('ab', 'ab')
assert p.minimum(3) == {'red': 3, 'green': 3}
machine = p.compile(3)
assert machine.read('abb') == 'green'
assert machine.read('abbb') == 'red'
assert run_counts('aab', 4) == {'red': 4, 'green': 3}
assert p.degree() == 2 and ending().degree() is None
~~~

Run **python -B lab/test_delay_colors.py**. The [independent enumeration](../../lab/test_delay_colors.py) tries all 470,322 labeled binary permutation machines through five slots with start fixed to zero, including every coloring. For the 128 binary answer tables through length two, the histogram of minima is

The [worst-case theorem](slot_peak.md) computes the maximum over all tables at any horizon when the number of colors equals the alphabet size. For self-inverse buttons use the [flip compiler](flip_colors.md).

| Total slots | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|
| Answer tables | 2 | 6 | 48 | 52 | 20 |

Every table has a witness in this range. Both color minima among the enumerated machines occur together and match the recurrence. At horizon three, the recurrence on all 32,768 tables gives a maximum of 12 slots, attained by 16 tables. Only 463 tables permit exactly one green goal, with the same cost histogram as the [independent folding solver](../../lab/test_delay_slots.py). The tests also replay the compiler and check the closed form on all 126 binary patterns of lengths one through six for ten horizons each.

[Câmpeanu, Sântean and Yu, §§2–3](https://cs.smu.ca/~nic.santean/art/covertcs.pdf#page=3) study finite cover automata with bounded suffix tests and ordinary deterministic transitions. [Lavado and Prigioniero, Algorithm 2](https://air.unimi.it/retrieve/dfa8b9a3-31c8-748b-e053-3a05fe0a3a96/concise_revdfa.pdf#page=14) use incoming multiplicities and a component order for reversible automata recognizing a language at all lengths with partial transitions. [Nayak, Theorem 2.1 and proof of Theorem 4.5](https://arxiv.org/pdf/quant-ph/9904093#page=6) already obtains exponential lower bounds from the last-symbol test in a quantum model. Here complete permutations must meet a prescribed finite horizon, and each output color has a sharp simultaneous minimum. Historical priority is unverified. The evidence is mathematical and computational, with no formal proof or physical trial.
