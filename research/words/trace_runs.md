# Counting runs by matching prefix addresses

**Four fixed scans suffice to count every accepting run of any finite automaton, including exponential counts, on the same [loop solver](fixed_v.md).** The numerical reader is the same for every automaton. It sees only the moved source addresses in the reduced table. It never sees the input, the generators used, the automaton or its transition table.

A row can point to many shorter rows. The reader checks two port numbers, compares lengths and inspects **one bit** in the longer address. It counts chains of matching rows. A table with linearly many rows can carry exponentially many chains.

For the three-state example in [Counting accepting runs](run_fork.md), the result on six letters is 15. There are five possible first jumps and five possible last jumps. The first jump at position 1 matches all five ends, the one at position 2 matches four, and so on down to one. The reader adds $5+4+3+2+1$. It can do this without listing any pairs.

## The claim and its cost

Use a finite automaton without empty transitions. Count paths from any initial state to any final state, distinguishing parallel edges. Write $A(w)$ for that count and $n=|w|$. A scan reads the whole input in either direction, substituting a fixed word per letter. Fixed constants are allowed between scans and at the ends. All substitutions and constants are compiled before seeing $w$.

As in [the fixed housing](fixed_v.md#a-housing-with-a-decision-procedure), a generator traces a based loop of successful motions. Travel caps hold for each motion. Contact, waiting and reversing are allowed. The geometric question is whether the loop deforms to the constant family with base and caps preserved. We also use a computational observation of its class in the specified binary action of Thompson's group $V$.

The construction gives a loop $g(w)$ with $g(w)^2=1$ and
$$
g(w)=1\quad\Longleftrightarrow\quad A(w)=0.
$$
The common reader returns $A(w)$ exactly. For any positive integer $d$, the following are equivalent.

1. $A(w)=O((1+n)^d)$.
2. Four scans achieve the result above with every counted chain of length at most $d$.
3. Some bounded number of scans gives the correct answer counting only chains of length at most $d$.

The least positive bound is therefore the polynomial growth degree rounded up to at least one. If growth is exponential, every correct bounded-scan implementation with this reader needs chains of length $\Omega(n)$ on infinitely many inputs. Our construction uses at most $\max(1,n)$ rows per chain for that case.

With the reduced table supplied as two trees and a leaf bijection, computing the answer takes linear time in the number of rows **in integer additions and indexing operations**. Counts need $O(\log(2+n))$ bits for fixed bounded chain length, or $O(1+n)$ bits in general. The decoder also works with an explicit list of strings at the additional cost of reading them. The table solver and the potentially large one-time compilation are separate expenses.

## The common reader

A row $u\mapsto v$ replaces a finite binary prefix and keeps the infinite tail. Merge sibling rows with identical suffix action until reduced. Keep only $u$ from rows with $u\ne v$. Select addresses starting with
$$
000\,1^s0\,1^t0.
$$
The numbers $s,t$ are entry and exit ports. Let $h(u)$ be the length of this header. Ignore addresses without a complete header. Give the remaining addresses the following relation, with bits numbered from one.

* The exit of $u$ must equal the entry of $v$ and be at least two.
* Require $h(u)+2\le |v|<|u|$.
* Bit $|v|-1$ of $u$ must be one.

A chain starts at entry 0, follows this relation and ends at exit 1. A single row from 0 to 1 already counts once. Strictly decreasing lengths prevent cycles. The score is the number of chains. Optionally count only chains of at most $d$ rows.

**Lower bounds.** After a bounded number of scans the reduced table has $N\le C(1+n)$ rows. In composing two tables, the intermediate common refinement takes the union of the internal vertices of two binary trees. Thus the numbers of leaves add with a saving of at least one. See [the overlay argument](run_fork.md#why-there-is-an-upper-limit).

Each chain is determined by its set of rows because length dictates the order. Chains of length at most $d$ give at most $\sum_{j=1}^d\binom Nj$ answers counted with multiplicity. This proves $3\Rightarrow1$. It applies even with an arbitrary test on each candidate subset contributing zero or one.

If the longest counted chain has length $m$, the score is at most $z^{-m}(1+z)^N$ for every $0<z<1$. On inputs with $A(w)\ge\lambda^n$ for fixed $\lambda>1$, choose $z$ so small that $C\log(1+z)<(\log\lambda)/2$. Taking logs gives the linear lower bound for $m$. Such inputs occur at unbounded lengths in the exponential case by repeating a useful cycle with two distinct realizations.

## Writing the bits with four scans

We first implement a finite list of instructions. Each instruction specifies ports $s,t$, a letter $a$, and three regular languages $L,R,M$. It requests one row for every position $p$ of
$$
w=xay,\qquad |x|=p-1,\quad x\in L,\quad y\in R.
$$
It also requests that the bit testing a later position $q$ be one exactly when the substring **strictly between** $p$ and $q$ is in $M$. Instructions may be repeated. A separate kind of instruction gives one row from 0 to 1 iff $w$ belongs to a specified regular language.

**Choosing positions.** For the prefix test, take a complete deterministic machine for the reverse of $L$. Turn its arrows around, using its former final states as starts. Call these reading states. On $x$ there is exactly one path ending at the former start if $x\in L$, and none otherwise. At this state add a bridge on $a$ into the initial state of the deterministic product of machines for $R$ and $M$. Call the product states writing states. They never return to reading. Accept according to $R$ alone. At a writing step record one flag bit saying whether the $M$ machine accepts **before** consuming that letter. Record zero on the bridge. For a whole-word test use just a deterministic writing machine and zero flags.

Take disjoint unions, adding a rejecting writing sink to complete missing exits. Each reading state has at most one incoming edge per letter. Each writing state has exactly one outgoing edge per letter. Retain edge multiplicities.

**Prefix substitutions.** Assign disjoint state cells in two active copies and two displaced copies. For copy $j\in\{0,1\}$ and displacement $e\in\{0,1\}$, use
$$
0 j e\,1^s0\,1^t0\,\text{padding and state index}\,0
$$
with common length $H$, at least two beyond every header. Use the instruction's ports throughout its cells. Choose distinct state indices of fixed width. The only selected copy will be the active copy $j=e=0$.

For each input letter and each active copy, subdivide a source cell by a complete prefix code for its outgoing choices. Map each such piece to its target cell with an appended tag, preserving the remaining tail. Edges into reading states use the empty tag. Every edge into writing uses a tag of the **same positive length** $B$ consisting of a fixed-width edge index, the flag, then zero. This is injective. As in [the split construction](run_fork.md#split-once-between-reading-and-writing), exchange all source pieces with distinct spare cells under prefix 1, then those spares with the targets. The two layers of disjoint exchanges give total elements of $V$, compiled by the [fixed generators](fixed_v.md#one-group-diagram-on-demand). The displaced cells stay fixed.

From full initial cells each reached reading state is filled by exactly one history. This follows inductively from unique incoming edges, the empty tag and complete outgoing partitions. Each possible bridge therefore occurs. Writing states need no further split and injectivity keeps their histories disjoint. Each successful position yields one cylinder in each active copy, with the newest tags first.

Let $T$ be the product of letter substitutions. Let $m$ exchange corresponding initial cells of the two active copies. Let $g$ exchange each accepting cell with its displaced copy in both copies. Use right actions and output
$$
(T^{-1}mTg)^2 .
$$
These are four scans. The conjugated marker exchanges corresponding reached cylinders. Multiplying it by its conjugate under $g$ cancels all nonaccepting exchanges and leaves each accepting exchange together with a displaced twin. This gives an involution or the identity. Each surviving source address ends in zero, so it has no moved sibling. A fixed sibling cannot merge with a moved row either, since a common replacement fixing one child would fix both. Exactly one of the four moved rows per accepted choice begins with 000. Reduction preserves all these rows.

**Alignment.** A selected position $p$ now has length
$$
\ell(p)=H+B(n-p+1).
$$
For $q>p$, its tag for step $q$ ends at depth $\ell(q)$, so bit $\ell(q)-1$ is precisely the flag for that step. All instructions share $H,B$. The reader needs neither value. It automatically tests the right gap even between two different machines.

## One chain per run

Give each automaton state a distinct internal port numbered at least two. For each edge $x\xrightarrow a y$, require the prefix to reach $x$ from some start and the suffix to reach some final state from $y$. These are regular tests. Split into cases according to whether the prefix and the suffix are empty. Use the ports of $x,y$, replacing the first by 0 for empty prefix and the second by 1 for empty suffix. Use $M=\{\varepsilon\}$, so consecutive rows must occupy consecutive positions. For each state that is both initial and final add a whole-word instruction for $\{\varepsilon\}$.

Every nonempty accepted run gives exactly one chain. Conversely a chain begins at the first position, ends at the last, and has consecutive compatible edges throughout. All selected rows occur only on words having an accepting run, since their two existence tests can be joined at the edge. Thus zero score actually gives the identity. Parallel edges remain distinct. This proves the unrestricted assertion.

## Compressing polynomial growth

To prove $1\Rightarrow2$, we need a shorter description of the choices. Trim to useful states. In the polynomial case a parallel edge on a useful cycle is impossible, since repeating the cycle would already force exponential growth. Other parallel edges only multiply counts by a bounded factor because no such edge location can recur on a path. Collapse them temporarily for growth tests, then restore their multiplicities.

Use the [ambiguity characterization](https://arxiv.org/pdf/0802.3254#page=3) and [component algorithm](https://arxiv.org/pdf/0802.3254#page=9) in Allauzen, Mohri and Rastogi. A pair of distinct states $p,q$ is marked when paths $p\to p,p\to q,q\to q$ exist on the same nonempty word. In the polynomial case they lie in different strongly connected components. Otherwise the two ways to cross on two repetitions could close back to $p$ and be iterated exponentially.

In the component graph add a marked arrow for each such pair. Give each state rank equal to the maximum number of marked arrows on a path ending in its component. Ranks are nondecreasing along ordinary paths and at most $d$. Indeed $d+1$ successive marked crossings could be pumped independently, giving at least $m^{d+1}$ runs at length $O(m)$. Within a single rank the count between fixed endpoints is uniformly bounded. Otherwise the [infinite ambiguity criterion](https://fmazowiecki.github.io/course/WS91.pdf#page=9) would yield a marked pair within that rank.

Consequently each within-rank count has regular threshold languages. For fixed endpoints, propagate the vector of counts from the first endpoint, keeping only that rank. Each coordinate is bounded, so only finitely many vectors occur. Accept when the last endpoint's count reaches the chosen threshold. Summing the positive thresholds reproduces the count.

Enumerate an initial state, a final state and an ordered list of all strictly rank-increasing edges taken, including edge identity. There are at most $d$ such edges. For every intervening segment choose one of its positive threshold languages. Ignore patterns with inconsistent endpoint ranks. We have expressed the answer as a finite sum of numbers of factorizations
$$
L_0\,a_1\,L_1\,a_2\cdots a_r\,L_r,\qquad 0\le r\le d .
$$
For fixed jump positions the independent threshold choices multiply, giving the original number of within-rank paths. Summing over positions and lists counts each run with the right multiplicity.

For $r=0$ use a whole-word instruction. Otherwise give the pattern a private sequence of $r-1$ fresh internal ports between 0 and 1. For each $a_i$ use one instruction on the corresponding step of that route.

* The prefix must belong to the portion of the expression strictly before $a_i$.
* The suffix must belong to the portion strictly after it.
* The gap test is $M=L_i$.

Each selected row already witnesses existence of a full factorization through that position, so a zero answer leaves no moved rows. A chain enforces all internal gaps. Its first and last tests enforce the outside factors. Conversely each valid factorization gives exactly one chain. The other existence checks impose no further restrictions. This proves $1\Rightarrow2$, and $2\Rightarrow3$ is immediate.

For the unary automaton with one loop at each of $d+1$ states and one step to each next state, all on $a$, start at the first state and finish at the last. The one pattern with $d$ jumps and every $L_i=a^*$ gives $\binom nd$ chains. It leaves $4d\max(0,n-d+1)$ moved rows. The growth lower bound excludes every smaller positive chain limit.

**Four scans are necessary in the worst case at every positive degree if zero count must give exactly the identity.** Prepend two compulsory steps to that unary machine. The degree remains $d$. The result must be the identity at lengths zero, one and two and nonidentity at length $d+2$. This violates the [three-scan obstruction](run_marker.md#why-three-passes-cannot-suffice).

## Reading without expanding the pairs

Mark the moved source leaves in the reduced domain tree. If given two trees and the leaf bijection, traverse both trees in synchrony down matching branches. A fixed leaf must occur at the same address on both sides and the bijection must match it to itself. This marks all fixed leaves in linear time.

Process the source tree by increasing depth. At each leaf store the number of chains beginning there and ending at exit 1. A terminal contributes one. For other exits at least two, sum the weights of the compatible shorter rows. Each prefix below a completed header carries a running sum for its descendants. At depth $h$ do the following in order.

1. Read off all leaf weights from the sums already available, using the terminal rule at exit 1. Add the weights of entry-0 leaves to the answer. Group the weights of other eligible leaves at this depth by entry port.
2. For each internal node that is at least two bits past its header and has internal exit $t$, inspect its penultimate bit. If set, add this depth's bucket for entry $t$ to the sum passed to **both** children. Otherwise just pass the old sum.

The update goes to children only, enforcing strict decrease. One shared prefix thus processes a compatibility test for all its descendant leaves. Parse unary headers incrementally. Port numbers are bounded by tree size, so a reusable array with a list of touched indices suffices for the buckets. To count by exact length through $d$, use $d$ counts instead of one, starting terminals at length one and shifting bucket contributions up by one.

A complete binary tree with $N$ leaves has $2N-1$ nodes. This takes $O(N)$ operations for all lengths or $O(dN)$ for the bounded variant. There are at most $2^N$ chains. The unrestricted arithmetic therefore costs $O(N^2)$ bit operations for additions, or $O(N\log(2+N))$ at fixed $d$. An explicit string table can itself be quadratic in $N$. The linear traversal starts with the shared tree.

## Checks and context

Run `python -B lab/test_trace_runs.py`. The [checker](../../lab/test_trace_runs.py) implements the reader and builds the actual prefix substitutions for a test family where each gap language is a subalphabet star. It composes complete tables and reduces them. For the three-state unary example each elementary exchange is independently reconstructed on the fixed generators.

* For the four unary chains $d=1,\ldots,4$ at lengths zero through ten, the reader gives the binomial answer, the exact moved-row count above and zero at the smaller cutoff.
* For all 127 binary inputs through length six, five simultaneous patterns with a repeated term agree with direct enumeration at each of three cutoffs. For the pattern $\{a,b\}^*\,a\,a^*\,b\,\{a,b\}^*$ on $abab$, two possible starts and two possible ends give only two matches. On $bbaa$ the loop is the identity.
* A one-state start-final machine with two $a$ loops and one $b$ loop gives $2^{\#a}$ on all 63 binary words through length five. Dropping the chain limit below $\max(1,n)$ gives zero on this compilation. The tests also square the tables.

The general compiler is a proof construction. The checker specializes it to these families. For prior work on polynomial growth and numerical readings, [Douéneau-Tabot, Theorems 3.3 and 3.6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol229-icalp2022/LIPIcs.ICALP.2022.120/LIPIcs.ICALP.2022.120.pdf#page=6) treats rational series, polyregular functions and pebble counts. The contribution here is to put the choice positions in a reduced $V$ table using four scans, with the same bit test for every instance and an explicit cost for reading the compressed tree. This does not claim historical priority. The score depends on the specified action. It is a computational readout, with no claim that a player can see the integer directly. No new Lean proof, fabrication or player trial is included.
