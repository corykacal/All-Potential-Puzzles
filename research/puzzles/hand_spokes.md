# Eight Cups

Put **32 beans in the red cup**. Follow six rounds of sharing. The goal is four beans in each cup.

The printed order survives losing **any two whole rounds**. Yet skip just **one pair** in the wrong round and all eight cups finish wrong.

Can you fix the order by exchanging neighboring rounds as few times as possible? Your new order has to work no matter which one pair gets skipped.

## Try it on a table

Use eight cups and 32 beans, buttons or small counters. Number the cups 0 through 7 and mark cup 0 red. Six numbered bottle caps in a line make a movable schedule. Start them in order 1 through 6.

| Cap | First pair | Second pair | Third pair | Fourth pair |
|---|---|---|---|---|
| 1 | 0–1 | 2–3 | 4–5 | 6–7 |
| 2 | 0–2 | 1–3 | 4–6 | 5–7 |
| 3 | 0–3 | 1–2 | 4–7 | 5–6 |
| 4 | 0–4 | 1–5 | 2–6 | 3–7 |
| 5 | 0–5 | 1–4 | 2–7 | 3–6 |
| 6 | 0–6 | 1–7 | 2–4 | 3–5 |

1. Swap neighboring caps to plan your run. Score one per swap. Keep all six caps.
2. Load all the beans into red. A friend may choose one pair anywhere on the schedule to skip. Pick the order **before** they choose.
3. Read the caps left to right. For each listed pair, pool its beans and split them equally between the two cups. For a skipped pair, leave both cups alone. Finish a row before starting the next. There will be no odd splits.
4. Win if every cup has four, for every choice of the skip or none. Gather the beans back into red between trials.

**First test.** Try the printed order and skip 0–4. In cup order the final counts are **5 3 3 5 3 5 5 3**. Even the cups far from the missed pair are wrong.

**Shortcut for checking a proposed fix.** Play twice. First skip red's pair in the third round. Reset and skip red's pair in the fourth round. Count only the beans in the red cup at the end. If red finishes with four both times, **every possible skip works**. Count rounds from the left, regardless of the number on the cap.

### Answer

The minimum is **two swaps**. There are exactly two nearest winning orders.

~~~text
1 2 3 4 5 6     1 2 3 4 5 6
1 2 3 5 4 6     1 3 2 4 5 6
1 2 5 3 4 6     1 3 4 2 5 6
~~~

Here is the first solution with red's pair skipped in round three.

| Cap just played | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Start | 32 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 8 | 8 | 8 | 8 | 0 | 0 | 0 | 0 |
| 5, skip 0–5 | 8 | 4 | 4 | 4 | 4 | 0 | 4 | 4 |
| 3 | 6 | 4 | 4 | 6 | 4 | 2 | 2 | 4 |
| 4 | 5 | 3 | 3 | 5 | 5 | 3 | 3 | 5 |
| 6 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 |

Skipping both red pairs in rounds one and four defeats this solution. It finishes **5 3 5 3 5 3 5 3**. Below we prove that 24 pair instructions are necessary against even one skip for arbitrary fills. Thus no clever ordering of this kit could survive two arbitrary pair skips.

## Why the two trials suffice

Write labels using three bits. Cap $v$ pairs $x$ with $x\oplus v$, where $\oplus$ adds the bits modulo two. Each cap applies the average of doing nothing and exchanging all its pairs. This replaces the [reversible matching](../boards/flip_colors.md) by a move that can erase information.

The exchanges commute. A sequence with no skips gives each cup the average of all starting cups at displacements in the binary span $S$ of its cap numbers. Indeed a cap already in the span preserves those averages. A new one joins two equally sized groups. Write $Q_S$ for this averaging operation. In particular, four distinct caps always suffice since a proper subspace has at most three nonzero vectors. This explains the surprise about two missing rounds.

Now skip just the pair $x,x\oplus v$. Let $A,B$ be the spans of the earlier and later caps. If $v$ belongs to $A$, the cups are already equal. If it belongs to $B$, their opposite errors meet again and cancel. If neither holds, put all the beans in red and skip its own pair here. Red has $32/|A|$ beans and its partner has none just before the skip. The resulting red excess $16/|A|$ gets shared over $|B|$ cups. Its opposite goes to a disjoint set. Red finishes strictly high. This proves the skip test even against **all initial fills** in a divisible medium.

The first two and last two rounds are always safe by the four-cap rule. Either of the middle rounds can be fatal. Indeed a winning order is precisely one in which **both triples of consecutive caps on either side of the middle cut span all eight labels**.

* With both halves spanning, at least one intact half averages everything. Once equal the cups stay equal.
* If the first triple fails to span, it is all three nonzero labels in a plane. The fourth cap is outside that plane, as are the fifth and sixth. The sum of the latter two is inside, so they cannot span the fourth. Skipping red's fourth pair fails. Reverse the argument for a deficient second triple.

There are four dependent triples among the six caps. Each pair among all seven nonzero labels determines a dependent triple by adding the two labels. This gives seven triples, three containing the omitted label 7. Two dependent triples cannot be disjoint since two planes in three dimensions share a nonzero label. Of the 20 choices of the first three caps as a set, four fail on each side. That gives **432 wins in 720 orders**, and 144 losses at each of the two tests. Both tests are necessary if checking only fixed chronological positions by a skip.

Swapping inside a half does nothing to this criterion. The only single swap across the cut gives 124 and 356, with the latter dependent. For two swaps a useful first move must bring a different cap to the cut, then cross it. This leaves exactly the two solutions above.

**Why 32 beans work.** At every stage the unperturbed amounts are integers. The same one-skip calculation applies to any prefix. A surviving error is $\pm16/(|A||B|)$, where both spans avoid the skipped direction and hence have size at most four. This too is integral. Even the last subdivision can be needed. The failed test above produces odd amounts from 32, so halving the starting supply would require splitting beans.

## Every worst error can be seen at one cup

Use $n=2^d$ cups and any sequence of nonzero binary directions, with repetitions allowed. Choose any marked cup. The following holds for exact divisible amounts.

**Worst error theorem.** Fix a set of rounds in each of which one pair is faulty. Fix how incomplete each sharing is, anywhere from a full share to no share. Among all placements of these faults and all starting fills of fixed nonnegative total, the largest absolute deviation of any final cup from the common mean is attained by

* putting everything in the marked cup,
* making every fault touch that cup, and
* reading the excess in that same cup.

Even allowing **many** skipped pairs in the same round, the fewest skips that can ever break a schedule can all be taken at the marked cup in distinct rounds.

### Proof and shortest failure algorithm

Let $e_x$ be unit mass at cup $x$ and put $u_{x,v}=e_x-e_{x\oplus v}$. A missed pair adds $\tfrac12u_{x,v}u_{x,v}^{\mathsf T}$ to the normal round matrix. Multiply this correction by the unshared fraction $\alpha\in[0,1]$ for an incomplete share. Corrections on disjoint pairs in a round simply add.

Expand the product of the round matrices. Each term selects at most one correction per round, separated by intact stretches $Q_S$. For a unit start and one output cup the absolute contribution of any selected chain is bounded by the contribution of the same chain with all locations at 0. Translation lets us take 0 as the mark.

* At an end, averaging over a coset of $S$ gives absolute factor at most $1/|S|$ if the neighboring fault direction lies outside $S$, and zero otherwise. At 0 these bounds are attained positively whenever nonzero.
* Between two faults with directions $v,w$ the factor is $u_{y,w}^{\mathsf T}Q_Su_{x,v}$. It vanishes if either direction lies in $S$. Otherwise $Q_Su_{x,v}$ is the difference of two uniform cosets. The absolute factor is at most $2/|S|$ if $v\oplus w\in S$, and $1/|S|$ otherwise, since in the second case the reading pair cannot meet both cosets. Again $x=y=0$ attains the bound positively.
* For the term without faults subtract the global average. The largest absolute entry of $Q_S-Q_{\rm all}$ is $1/|S|-1/n$, attained on the diagonal. Indeed if the span is proper it contains at most half the labels.

All scalar weights $\alpha/2$ are nonnegative. The triangle inequality now gives the first statement for a unit start and by linearity for any nonnegative fill. For several skips in one round, any failure still has at least one nonzero term. Keep only the rounds selected by that term and miss one marked pair in each. The corresponding positive contribution survives and none can cancel. This proves the second statement. It gives an exact failure test even when several simultaneous misses are possible. The numerical maximum in the first statement assumes at most one faulty pair per affected round.

Thus the [solver](../../lab/hand_spokes.py) can work directly with the cap numbers. If their span is deficient, zero faults suffice. Otherwise put a vertex at each round. Allow a first failure when its direction is outside the preceding span and a last failure when outside the following span. Draw a forward edge $i\to j$ when **neither** direction belongs to the span of the rounds strictly between. A shortest path from any allowed first to any allowed last gives a minimum fatal set, measured by its number of vertices. A single vertex can be both. No enumeration of fault placements or initial fills is required.

## Why every skip costs another complete solution

The next result drops all assumptions about matchings, powers of two and cup geometry. It applies to linear mechanisms built from operations whose changes each lie on one line.

**Extraction theorem.** Let the moves be linear maps $P_i=I-a_i b_i^{\mathsf T}$ on a vector space over a field. Start anywhere in a given subspace $U$. Require the final state to lie in a subspace $Z$. If a fixed script wins after **any set of at most $k$ omitted individual moves**, it contains $k+1$ position-disjoint subsequences each winning by itself with no omissions. They may interleave.

At a cut in the script let $V_t$ be the span of all outputs of the prefix on $U$ with at most $t$ omissions. These form a nested chain. Initially every $V_t=U$. A step $P=I-ab^{\mathsf T}$ gives

$$
V'_t=P V_t+V_{t-1},\qquad V_{-1}=0.
$$

Assign this step to the least $j$ from 0 through $k$ such that $b^{\mathsf T}$ is nonzero on $V_j$, or leave it unassigned if there is none.

* At $t<j$ or if unassigned, $V'_t=V_t$.
* At $t=j$, $V'_t=P V_t$ because $P$ fixes $V_{t-1}$ pointwise.
* At $t>j$ take $x\in V_{t-1}$ with $b^{\mathsf T}x\ne0$. Both $x$ and $Px$ lie in $V'_t$. Their difference supplies $a$ up to a nonzero scalar. Hence $V'_t$ contains every $y=Py+a b^{\mathsf T}y$ for $y\in V_t$.

For each $t$, playing only its assigned steps therefore keeps the entire image of $U$ inside the current $V_t$ by induction. Every final $V_t$ lies in $Z$, proving the claim.

The assignment can also be found by shortest paths. Before a step, expand each earlier omitted move as $I=P_i+a_i b_i^{\mathsf T}$. The least number of omissions making $b^{\mathsf T}$ detect a change is the fewest selected corrections with a nonzero term at that reading. One direction follows by expansion. Conversely on a shortest nonzero term all proper subsets have zero contribution, so actual omission of just those steps works. The term factors into a prefix test on $U$, scalar transfers between selected corrections and the final reading. This is the general form of the cap algorithm. **pair_certificate** computes these distances for arbitrary pairs and returns both a smallest failure and extracted wins.

**Sharp cost.** Take $U$ to be the entire space of deviations, invariant under all the moves, and $Z=0$. With fixed nonnegative move prices and arbitrary reuse, the minimum price against $k$ omissions is exactly $k+1$ times the ordinary minimum whenever it exists. Extraction gives the lower bound. Concatenate $k+1$ ordinary solutions for the upper bound. At least one is intact and all subsequent moves fix zero. With a finite inventory of individual moves that can be ordered freely, feasibility is exactly packing $k+1$ disjoint ordinary solutions in that inventory. Simply finding such subsequences inside a *prescribed* order is insufficient. For example 123456 contains disjoint spanning subsequences 125 and 346 but fails a skip.

**Boundary.** For moves that zero two coordinates at once on triples, it takes two moves to kill every vector. All three pairs of coordinates suffice against one skip, beating the putative lower bound of four. The rank-one condition matters. Whole rounds of the cup game likewise change several independent differences at once.

## Optimal kits with no repeated pair

For equal sharing the update on a pair is $I-uu^{\mathsf T}/2$ and preserves the space of zero-sum deviations. Requiring every nonnegative fill to finish equal is equivalent to killing this space by linearity. Indeed the unit fills suffice to check all inputs and the common total fixes the required level.

For $n\ge2$ exact averaging in finite time for every fill requires $n=2^d$. A unit fill gives only dyadic amounts and the goal is $1/n$. Each cup must take part at least $d$ times. Starting with one unit there, every participation retains at least half its previous amount. Hence a no-fault script needs $nd/2$ pairs, attained by any $d$ basis directions. This is the classical [finite-time symmetric gossip bound and construction](https://people.kth.se/~kallej/papers/multiagent_ieeeton16finite.pdf#page=4).

Extraction gives a sharp bound of $(k+1)nd/2$ individual pairs and at least $(k+1)d$ rounds of disjoint pairs. If each pair is usable at most once, the exact feasibility criterion is

$$
\boxed{(k+1)d\le 2^d-1.}
$$

Necessity follows by counting available pairs. For sufficiency identify the binary vectors with the field of $2^d$ elements. List successive powers of a [generator of its multiplicative group](https://web.stanford.edu/~marykw/classes/CS250_W19/readings/Forney_Introduction_to_Finite_Fields.pdf#page=18). Any $d$ consecutive powers are a basis. The first $d$ are independent because the generator lies in no smaller subfield, and multiplying by a nonzero field element preserves independence. Take the first $(k+1)d$ directions in successive blocks of $d$. Distinct directions never repeat a pair. This reaches the pair and round lower bounds simultaneously.

For a restricted inventory of whole binary directions one can likewise schedule against $k$ individual pair omissions exactly when that inventory contains $k+1$ disjoint bases, counting copies. In the extraction proof all pairs within a round receive the same assignment. The earlier complete rounds and all their allowed omission patterns are invariant under translating the labels, so the least omissions needed to make a given pair unequal are the same for every pair of that round. Earlier operations in that same round touch neither of its cups. Thus each assigned subsequence consists of whole rounds and must span. Concatenating the bases gives the converse.

Optimal orders can interleave. On 16 cups the eight directions **1, 2, 4, 7, 8, 11, 13, 14** withstand one missed pair. Neither half averages everything in isolation. The solver extracts the first three directions and the fifth as one basis and the rest as the other.

## Precedents and checks

[Shi et al.](https://people.kth.se/~kallej/papers/multiagent_ieeeton16finite.pdf#page=4) already use binary pairings for optimal exact averaging without omissions. [Hovnanyan et al.](https://arxiv.org/abs/1304.5633) study missed calls when each caller receives the other's entire collection of messages. Here the two cups lose their original difference and must finish with exactly equal amounts. Compare the repository's [repair challenge](../tilt/repair_puzzle.md) which changes a move or the written record. The claims here concern omitted rank-one changes, the resulting cost and the worst error at a single marked cup. Historical priority has not been established.

~~~text
python -B lab/hand_spokes.py 123456 --miss 4
python -B lab/hand_spokes.py 125346 --miss 3 --census
python -B -m unittest lab.test_hand_spokes
~~~

The [tests](../../lab/test_hand_spokes.py) use direct integer sharing on the 720 orders and every possible single skipped pair, checking unit starts to decide universal success. They also check integrality of all marked trials, the numerical worst-error bound on four cups for all four-round schedules with skips, extraction against exhaustive omission searches on short scripts, the 16-cup example and the distinct-pair construction through dimension seven. The constructor supports dimensions one through ten. No Lean proof or hands-on trial has been performed.

Identical clear cups of water give an approximate version by pouring until levels agree. In the ideal divisible model a partial share moves a specified fraction of the way to equality. Spills, adding an unintended pair, unequal cup shapes or unequal final levels in many ordinary shares fall outside the one-omission guarantee. Use beans for the exact challenge.
