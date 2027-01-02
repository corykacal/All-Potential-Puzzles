# Counting accepting runs with one fixed loop solver

Keep the [fixed Thompson group $V$ housing](fixed_v.md). Its letters trace based loops of successful motions, with contact, waits and reversals allowed under the original travel caps. The observation is whether a loop deforms to the constant family. We also use a finer computational observation of its class, the number of moved rows in its **reduced** binary prefix table. A moved row replaces one prefix by a different one. This depends on the chosen action and counts neither physical motions nor anything a player needs to identify by eye.

For a finite nondeterministic automaton without empty transitions let $A(w)$ count accepting paths on $w$, allowing multiple starting states and distinguishing parallel edges. A pass substitutes a fixed word of generators for each input letter, scanning in either direction. Allow different substitutions per pass and fixed intervening words. Everything except the input is fixed at compilation.

**Theorem.** The following are equivalent.

1. $A(w)\le C(1+|w|)$ for some constant $C$.
2. Four passes produce an element whose square is the identity with exactly $4A(w)$ moved rows for every input.
3. Some fixed number of passes gives at least $A(w)$ moved rows.

In the second case the loop contracts exactly when there are **no** accepting runs. Four passes are optimal in the worst case for this exact count. Even a deterministic chain accepting only $a^3$ forces the identity at lengths zero, one and two, then a nonidentity at length three. This violates the [three-pass obstruction](run_marker.md).

The compiler detects the growth obstruction and otherwise constructs the four substitutions and constants. It preserves counts, which allows changing the states and the representation of individual paths. Its size can grow substantially. For a useful subclass the direct construction skips the conversion.

## Why there is an upper limit

A complete binary prefix tree with $b$ leaves has $b-1$ internal vertices. To compose two prefix tables, overlay the first range tree and second domain tree. The internal vertices are the union of the two sets. Split the matching leaves on the opposite sides of the tables and compose. The result has at most $b_1+b_2-1$ rows. Reduction only decreases this. See also [Birget on table growth in $V$](https://pi.math.cornell.edu/~justin/Limited2Cornell/thompson_complexity.pdf#page=18).

Thus even before any sibling merges the product needs at most linearly many rows in a fixed-pass experiment. This proves $3\Rightarrow1$. The same overlay argument retains the entire itinerary if at each step a fixed finite prefix partition is used to observe the current state or edge. Refine that step's input table by its observation partition once. Never coalesce rows in the accumulated product. Each final row determines every observed symbol. At most linearly many different observed paths occur.

For example take three states with a loop at each and an edge from each to the next, all labeled $a$. Start at the first and accept at the third. There are $\binom n2$ accepting paths on $a^n$. Neither row counting nor retaining every accepting itinerary works here. Deciding if any path exists is much easier. The [deterministic marker](run_marker.md) applied after subset construction can test that Boolean condition for every finite automaton. The lower bound also leaves open more compact numerical encodings of counts.

## Split once between reading and writing

Partition states into $R,W$ with no transition from $W$ to $R$. Per input letter, require at most one edge into each $R$ state and at most one edge out of each $W$ state. Add a nonaccepting sink in $W$ with all its loops and fill missing exits to it. No accepting count changes.

Allocate two disjoint copies of the state cylinders, plus two corresponding displaced copies. Choose equal-length binary addresses ending in zero. The same letter acts on the two active copies by identical prefix rules. For an edge $e:s\to t$ use

$$
c_s\,o_e\,z\longmapsto c_t\,i_e\,z .
$$

Here $z$ is any infinite tail. At each source use a complete prefix code for the outgoing choices $o_e$. At each target use a prefix-free code for incoming choices $i_e$, appending zero to every codeword when there is more than one choice. Both singleton codes use the empty string. In a first layer exchange each source prefix with its own fresh spare cylinder outside the four copies. In a second exchange that spare with the target prefix. Each layer consists of disjoint swaps, so the unspecified action is completed to an element of $V$.

Start with every point of every initial active cylinder. For each input prefix, each reachable $R$ state is filled by one history. This follows backwards from unique incoming edges and forwards from completeness at a branching source and the empty incoming code. Thus every possible exit from a reached $R$ state occurs. Once in $W$ the history may occupy just a subcylinder, but there is no further split of that history. Inductively every path yields exactly one cylinder in each copy, and different paths have disjoint cylinders by injectivity. Their addresses end in zero, including the empty run, because the only nonempty tags retained were incoming codes ending in zero.

Let $T$ be the product of the letter rules, $m$ the exchange of corresponding initial cells between the two copies, and $g$ the exchange of accepting cells with their displaced copies on both sides. Read right actions left to right. Output

$$
(T^{-1}mTg)^2 .
$$

The initial marker exchanges entire copies. A marker flipping just the next bit could alter the branch. Here $m'=T^{-1}mT$ exchanges corresponding path cylinders with identical suffixes. In $m'(gm'g)$ the nonaccepting exchanges cancel, while each accepting exchange survives together with its displaced twin. The resulting product of disjoint exchanges moves exactly four cylinders per accepting path. Each address ends in zero, so no moved row has a moved sibling. A moved and a fixed row cannot coalesce, since a common parent replacement fixing one child would fix both. This proves the exact count even after complete reduction.

With $n$ states and $E_a$ edges for letter $a$ after completion, addresses have length $O(\log(2+n+E_a))$. The [swap routine](../../lab/fixed_v.py) spends linear length in the two addresses by shortening a longest prefix at each step. The command for $a$ therefore costs $O(E_a\log(2+n+E_a))$ letters. The marker and guard together cost $O(n\log(2+n))$. This bound is for the split machine.

## Every linearly bounded count admits the split

Trim the original automaton to states on some accepting path. Write $P_s(u)$ for the number of paths from initial states to $s$ on $u$ and $D_s(v)$ for the number from $s$ to accepting states on $v$. Classify $s$ as $R_0$ if $P_s$ is uniformly bounded, $W_0$ otherwise. Unboundedness propagates along any fixed path, so $W_0$ is forward closed.

Use [Weber and Seidl, Theorem 3.1, p. 333](https://fmazowiecki.github.io/course/WS91.pdf#page=9). Unbounded ambiguity is equivalent, after trimming, to distinct states $p,q$ with paths $p\to p$, $p\to q$, $q\to q$ on the same nonempty word. Repeating that word $m$ times permits $m$ choices of the crossing. Fixed connectors at either end give at least $m$ paths at length $O(m)$ for any such unbounded count. For parallel edges on a useful cycle, repeating the cycle already gives exponential growth. All other parallel edges can be collapsed for boundedness checks since a path uses each such edge location at most once. Keep their multiplicities for counting.

Consequently $D_s$ is bounded for every $s\in W_0$. Otherwise concatenate the two pumped witnesses at $s$ to get $m^2$ accepting paths at length $O(m)$. This also gives a finite test. Find each pair $p,q$ by simultaneous reachability from $(p,p,q)$ to $(p,q,q)$ on triples. $W_0$ is exactly the useful forward closure of the resulting endpoints $q$. Reject when a resulting start $p$ lies in that closure. This is precisely the two-pump obstruction.

Within either block the number of paths between any fixed pair of states on any word is uniformly bounded. In $R_0$ prepend a fixed path from an initial state and use the bound at the endpoint. In $W_0$ append a fixed accepting suffix and use the bound at the source. Hence for any sets of starts and ends in one block, the counting vector obtained by letter-by-letter addition has only finitely many reachable values, also when reading backwards and reversing edges. Enumerate these vectors by closure. For each positive threshold up to the maximum output, a separate deterministic copy accepts iff the count reaches the threshold. Together the copies contribute the desired multiplicity.

Paths wholly in one block can use those forward deterministic copies in $W$. Every other accepting path crosses exactly one bridge $e:s\overset a\longrightarrow t$ from $R_0$ to $W_0$. Its bridge's contribution on $w$ is

$$
\sum_{w=uav} P_s(u)D_t(v).
$$

For each bridge separately, form threshold automata for the prefix counts **reading in reverse**. Turn their edges around, taking the former accepting states as starts. Use these copies as $R$. Each has at most one incoming edge per letter, and on $u$ exactly one path to its old start if the threshold holds, zero otherwise. Form ordinary forward threshold automata for the suffix counts in $W$. Connect every old prefix start to every suffix start by a single $a$ edge. Only the prefix copies supply initial states in this construction, only the suffix copies accepting states. The independent threshold choices multiply at each cut. Disjoint union sums over bridges and the wholly internal paths. This gives the required split machine and proves $1\Rightarrow2$. The implication $2\Rightarrow3$ is immediate.

## Replay

Use [run_fork.py](../../lab/run_fork.py) directly with a split machine, or call `compile_nfa(*normalize(rows, initial, accepting))` for general input. The latter may enumerate large vector spaces.

    python -B lab/run_fork.py 3 00 0100 1011
    python -B lab/test_run_fork.py

The first command counts $0,1,0$ paths. To test whether the $k$th bit from the right is one, loop in $R$ and optionally branch on a one into a $W$ countdown with $k-1$ letters left. This takes $k+1$ states before adding the sink and $O(k\log(2+k))$ letters per command. Any deterministic automaton needs at least $2^k$ states. Two different length-$k$ histories differ at some position $j$ counted from the left starting at one. Appending $j-1$ zeros exposes that position. The [tests](../../lab/test_run_fork.py) also exercise parallel choices, missing exits, empty input, the two-pump obstruction and a machine with $2+2n$ accepting paths on $a^n$.

An additional check enumerates all 256 binary two-state machines with edge sets, start 0 and goal 1. For each of the 147 that pass normalization, all 63 inputs through length five give identical counts before and after conversion. Each of the 109 rejected machines independently exhibits two cycles from a useful state on a common word of length at most three. Repeating that word forces exponential growth.

The bare loop and the exact table solver use the same housing at every size. The examples are algebraic checks. The nondeterministic extension has no Lean verification or hands-on trial.
