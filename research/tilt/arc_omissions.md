# A ring of counters with any rational price per missed move

Seven counters sit in a circle. Place a paper arc over three neighboring counters. Slide each covered counter one step toward the rim, stopping at the rim. Lift the arc and place it anywhere for the next move. A keeper can silently ignore **one whole move**. The arc stays out of view during play and the keeper follows your list without giving feedback. Each counter starts zero, one or two steps from home. Bring them all home in seven moves.

One script works even if every counter starts two steps away. Number positions 0 through 6 clockwise. Use these starting positions for the arc.

~~~
0  3  6  2  5  1  4
~~~

The order above has an extra property. With no skips you need only its first five calls. Keep repeating the list for larger budgets and every prefix that is long enough by the counting bound works. Reset by moving the counters inward. Shuffled coins and a paper layout suffice for the rules. No physical play test is claimed.

## The price for any finite mechanism without return cycles

Take a finite deterministic controller, a finite command alphabet and an absorbing goal. A non-goal state has at least one command that changes it. Assume that after deleting self-loops the directed transition graph has no cycle. Every state is a possible start. A solution is a fixed program sending every start to the goal after any set of at most $k$ omissions. Count issued commands. In particular an omitted command costs one. Let $L_k$ be the minimum length.

For each non-goal state $v$, collect the set $E_v$ of commands that change it. The **fractional cover number** $T$ minimizes the sum of nonnegative command weights subject to the weights of $E_v$ summing to at least one for every $v$. Let $d$ be the longest path after removing the loops. Assume there is a non-goal state. Choose an optimal rational weighting and take a positive common denominator $h$. This exists by linear programming with rational data, since we may cap each weight at one.

**Theorem.** For all budgets,
$$
T(k+1)\ \le\ L_k\ \le\
hT\left(\left\lceil\frac{k+1}{h}\right\rceil+d-1\right).
$$
In particular $L_k=T(k+1)+O(1)$ for each fixed device. One infinite sequence supplies all the upper bounds.

For the lower bound a keeper can trap the counter at any state whose changing commands occur at most $k$ times. Thus the occurrence counts divided by $k+1$ are feasible weights. For the upper bound form a block with multiplicities equal to $h$ times the weights, in any order. A whole block at an unchanged non-goal state costs the keeper at least $h$ omissions. If still outside the goal after all blocks, at most $d-1$ blocks had a change. This leaves enough unchanged blocks to force at least $k+1$ omissions, impossible.

For [parallel staircases](tilt_chain.md), any letter that occurs can be the unique live command by starting one track at that letter and putting all others at the end. Hence $T$ equals the number of letters. That special case has a stronger eventual intercept theorem. The argument here allows a state to respond to multiple commands with different outcomes.

The all-start requirement is essential. With separate states requiring X or Y to enter the goal, allowing only the X state as start halves the coefficient. Acyclicity matters as well. Take two states swapped by S, and a command A taking just the first to the goal while fixing the second. The cover costs one via S. Any winning program needs at least $k+1$ copies of S (start at the second) and $k+1$ copies of A. This is a strict gap. Repeating the ordinary reset ASA in $k+1$ blocks works since at least one whole block survives and the goal remains fixed.

## Every rational price from one family

Use $p$ positions, an arc covering $q$ successive positions with $1\le q\le p$, and $r\ge1$ inward steps per position. Take the starts to be the whole product of counter settings. A call advances all covered unfinished counters simultaneously. All counters at the rim is the only goal. Each move changes a state's sum of remaining distances or leaves the state fixed, so the preceding theorem applies.

**Exact prefix theorem.** The shortest program has length
$$
L_k=\left\lceil p(r+k)/q\right\rceil.
$$
For necessity each position needs $r+k$ visits. Otherwise the keeper can choose up to $k$ visits to that one position to ignore, defeating the all-inward start. Counting all visits gives the lower bound. Conversely on call $i=0,1,\ldots$ begin the arc at $iq\bmod p$. Read out all covered positions in order around each arc. The list simply cycles around the entire ring. Thus after $n$ calls each position has at least $\lfloor nq/p\rfloor$ visits. Every sufficiently long prefix works. The same script tolerates even separate erasures at each counter under individual budgets.

For $r=1$ each command is idempotent. The limiting price per omission can therefore be any rational number at least one even with idempotent commands and a **single connected arc** per press. Uniform command weight $1/q$ attains the fractional cover value $p/q$. Summing the constraints coming from each possible last unfinished counter proves optimality.

These statements involve a discrete hand rule. A mechanical equivalent would require one-way indexed sliders and a common drive advancing exactly the selected sliders. Packing teeth and jointly driving the stops are engineering questions outside the proof.

## Comparisons and checks

The controller class is standard in [weakly acyclic synchronization](https://arxiv.org/abs/1702.08144). The ring's incidence matrix is the consecutive-ones circulant of [Bianchi, Nasini and Tolomei](https://arxiv.org/abs/1205.6142). The fractional cover bound is an elementary application of multicover reasoning. Here the question is the cost of protecting a single blind plan against erasures and whether one schedule realizes every budget. No historical priority claim is made.

Run `python -B lab/test_arc_omissions.py`. The [checker](../../lab/test_arc_omissions.py) constructs the programs, independently deletes commands and simulates states, exhausts shorter programs on small rings, and tests all increasing three-state transition tables with two buttons and a unique terminal state. It also tests the failure of the cover formula on the cyclic example. The physical assumptions have no Lean or bench verification.
