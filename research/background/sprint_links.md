# What should the mechanism have to preserve?

[Directed maze pricing](../universal/realization.md) asks whether every affordable finish follows the arrows. [Counterweight](../puzzles/overlays.md) asks whether a reader can score a route from the marks it sees. These tests give different prices on the same board. The example below separates them by an arbitrarily large factor.

## The fork with one marked row

Use six stations on three levels. Start at S. Stop on the first visit to G or F. Either finish submits a route for scoring. The scorer must announce **which** exit was reached, with no view of the exit itself. All rows can be crossed both ways. Every completed crossing reports one bit, set only on S–Y, in either direction.

| From level | To level | Rows | Price in either direction |
|---|---|---|---|
| 0 | 1 | S–X, S–Y | K |
| 1 | 2 | X–G, Y–F | K |
| 1 | 2 | X–T, Y–T | K+p |

T is a turning point at level 2. Choose integers $0\le p\le W$ and $K\ge1$. An independent judge submits exactly the finishes costing at most $2(K+W)$, the horizon-two cap of the [layered construction](../universal/realization.md#7-directed-puzzles-using-a-symmetric-price). W is a declared upper bound. The observer need only score submissions.

**The least base price for correct scoring is $W-p+1$. The least base price for forward-only finishes is $W+1$.** Varying p realizes every integer threshold between 1 and $W+1$ on the same graph with the same fixed sensor.

* If $K\le W-p$, the two routes S–X–T–X–G and S–X–T–Y–F both fit. Each costs $4K+2p$. Their bit strings are 0000, their motion down or up the layers is identical, and their per-step prices match. Even giving the reader these two extra channels cannot resolve the verdict.
* If $K>W-p$, any finish visiting T would require at least four crossings including two surcharged ones. That costs too much. Deleting T leaves S–Y as a bridge. The number of set bits is odd exactly at F. A two-state parity reader suffices. The two direct finishes still fit.
* S–X–S–X–G costs $4K$ and fits whenever $K\le W$. Above that threshold every finish involving a backward step costs too much, since it uses at least four crossings.

With $p=W$ even the smallest positive K works for the reader. The forward-only test still costs a factor of $W+1$ in base price. This separates two verification requirements. It gives no mechanical one-way action. Moving the sensor, observing the final station directly or demanding a full reconstruction of the walk would change the question.

## Design a sequence of marking puzzles

Suppose the two exit rows are sealed. A player can mark any of the other rows. A single lamp flashes on every crossing of a marked row in either direction. The scorer receives a zero on every other crossing. Choose the fewest marks that let the scorer identify every submitted finish. The sealed exits matter because a mark just on Y–F would solve the unrestricted problem.

Give the designer r distinct turning points $T_i$ at level 2. Each connects X to Y by two rows with surcharge $p_i$ on each. All other rows stay as above. Call $T_i$ affordable when $K+p_i\le W$. If there are $a$ affordable points, **the minimum is $m=1+a$ marks with exactly $2^m$ optimal layouts**, counting distinct rows separately.

1. The two direct finishes force opposite bits on S–X and S–Y. Each affordable point forces opposite bits on X–$T_i$ and Y–$T_i$, by the two matched walks in the previous section. These requirements use disjoint pairs of rows.
2. No submitted finish can visit any other turning point. Every assignment obeying the required inequalities works. Color S zero. Color X and Y by their incoming bits from S, and copy those colors onto G and F respectively. Give each affordable $T_i$ the color of X exclusive-or the bit on X–$T_i$. The two inequalities at the fork and at $T_i$ ensure that every usable row reports one precisely when the endpoint colors differ. Hence flash parity gives the final color, distinguishing the exits.
3. Each constrained pair offers two choices of which row to mark. All other marks can be omitted. Including arbitrary marks on the unaffordable rows gives $2^m4^{r-a}$ feasible layouts in all. The proof still applies if the reader also learns price and travel direction.

**Inverse design.** Pick any nonincreasing sequence of positive integers $m_1,\ldots,m_{W+1}$ ending at one. For each $1\le j\le W$, install $m_j-m_{j+1}$ turning points with surcharge $W-j$. They are affordable exactly through base j. Summing those still affordable at K gives $m_K-1$, as requested. This construction uses the fewest turning points in this family, since at K=1 no point can require more than one additional mark.

For instance, with W=4 use surcharges 3, 1 and 1. At base prices 1 through 5 the successive minimum mark counts are **4, 3, 3, 1, 1**. Markers can come off as the price rises. A fixed choice on each still-required pair remains valid. A stricter rule requiring the *same scoring circuit* throughout also works, using parity and keeping the same S row marked.

## Two budgets for one observation

For a finite layered board, start at level 0 and finish on level H. Each row changes the level by one and costs $K+w$ with $0\le w\le W$. Allow a finite mission register and any fixed report per crossing, including a bit that is zero on most rows. Keep the stopping rule explicit. Consider [pairs of finished walks with identical reports and opposite verdicts](../observation/sensors_lean.md#complete-records-and-the-paired-test). A scorer exists exactly when no such pair fits the cap on both walks. Necessity follows because its input is identical. For sufficiency assign the common verdict to each submitted word.

Each pair has equal length, hence the same number b of backward steps, and length $H+2b$. Let u and v be the respective sums of w. The pair obstructs scoring precisely when

$$
2bK+\max(u,v)\le HW.
$$

Any obstructing pair with $b=0$ defeats every K. Otherwise, among opposite-verdict pairs with $b>0$, the least successful positive integer base is one plus the largest nonnegative value of $\lfloor(HW-\max(u,v))/(2b)\rfloor$, using zero if none exists. It suffices to inspect $2b\le HW$. For this threshold formula the report relation and verdicts must stay fixed as K changes. Reporting each actual price works when K is common and known, since one may subtract it.

Search two copies in step, following equally reported rows and debiting **each copy's own budget**. Do not add the two expenses. A pair with totals 1 and 9 violates a per-walk cap of 5 even though its combined cost is 10. A direct implementation can keep the mission state and remaining budget in each copy. The [weighted bound](#when-prices-delay-the-first-scoring-error) below limits witness length without counting budget values. Simultaneous advancement assumes exactly one report symbol per crossing. Silent events need a separate treatment.

### Reproduce the check

The following Python 3.10+ program checks every $0\le W\le12$, all $0\le p\le W$ and all $1\le K\le W+1$ twice. The extra observations in the second pass are price surcharge and travel direction. It explores the two walks directly, without using the bridge criterion. Pairing any walk with itself also detects backward travel. All 1,638 comparisons passed.

The second pass through parameter values checks every assignment of marks for $0\le W\le4$ and zero through three turning points, taking one nondecreasing surcharge list per multiset. Both observation modes are included. All 170,328 layout checks agreed with the predicted minimum and counts.

```python
from collections import defaultdict
from itertools import combinations_with_replacement

def check(W, prices, K, rich, mask):
    graph = defaultdict(list)
    rows = [("S", "X", 0), ("S", "Y", 0)]
    for t, p in enumerate(prices):
        rows.extend([("X", t, p), ("Y", t, p)])
    rows.extend([("X", "G", 0), ("Y", "F", 0)])
    for index, (a, b, w) in enumerate(rows):
        bit = (mask >> index) & 1
        for u, v, back in ((a, b, False), (b, a, True)):
            if u not in ("G", "F"):
                label = (bit, w, back) if rich else bit
                graph[u].append((v, K+w, label, back))
    cap = 2*(K+W)
    todo = [("S", cap, "S", cap, False)]
    seen = set(todo)
    conflict = reversal = False
    for x, i, y, j, old in todo:
        if x in ("G", "F") and y in ("G", "F"):
            conflict |= x != y
            reversal |= old
        for u, a, r, back in graph[x]:
            for v, b, s, _ in graph[y]:
                pair = (u, i-a, v, j-b, old or back)
                if r == s and a <= i and b <= j and pair not in seen:
                    todo.append(pair)
                    seen.add(pair)
    return conflict, reversal

tests = 0
for W in range(13):
    for p in range(W+1):
        for K in range(1, W+2):
            for rich in (False, True):
                assert check(W, (p,), K, rich, 2) == (K <= W-p, K <= W)
                tests += 1
print(tests)

layouts = 0
for W in range(5):
    for r in range(4):
        for prices in combinations_with_replacement(range(W+1), r):
            for K in range(1, W+2):
                m = 1 + sum(K+p <= W for p in prices)
                for rich in (False, True):
                    valid = []
                    for mask in range(4**(r+1)):
                        if not check(W, prices, K, rich, mask)[0]:
                            valid.append(mask.bit_count())
                        layouts += 1
                    assert min(valid) == m and valid.count(m) == 2**m
                    assert len(valid) == 2**m * 4**(r+1-m)
print(layouts)
```

## When prices delay the first scoring error

The [unpriced ambiguity bounds](../observation/sensors_lean.md) can count pairs without caring which walk came first. Adding an expense limit changes the proof. The following bounds use **physical and mission states before adding a budget counter**, which can be much smaller than the full state space.

Take a directed event graph with finitely many states, fixed reports, nonnegative additive prices and one common upper limit on the price of a submitted walk. Each edge emits one symbol. Once the hidden mechanism and mission state are included in each vertex, no other rule may depend on accumulated price. Eligible endpoints have a fixed pass or fail verdict. Keep both kinds of finish. If there is an ambiguity, these bounds on its shortest length are sharp.

| Stopping rule | Without a price limit | With a separate limit per walk |
|---|---:|---:|
| h nonterminal states, mandatory stop on arrival at any terminal | $h(h+1)/2$ | $h^2$ |
| n total states, stopping allowed at selected states and continuing permitted, $n\ge2$ | $n(n+1)/2-1$ | $n^2-2$ |

A limit identical in value for every walk is still applied separately. The last column allows hidden prices. If each report determines its price, equally reported prefixes always cost the same. Swapping suffixes then preserves affordability and the smaller bounds apply. These refinements are separate mathematical deductions from the paired test. The Lean file certifies the unpriced bounds.

### Upper bounds

Match two records step by step. A repeated **ordered** pair lets us erase the intervening segment on both walks, retaining agreement of the shorter reports, both verdicts and both upper bounds. Every pair before a mandatory finish contains two nonterminals, leaving $h^2$ possible prefixes. With optional stopping, the final pair contains two different eligible states with opposite verdicts. Its reverse cannot occur earlier either, since both prefixes would already be affordable and disagree. Hence at most $n^2-1$ pairs occur, counting the starting pair. This gives $n^2-2$ steps. For a single state opposite verdicts are impossible.

Merely repeating the same pair in reverse order usually requires exchanging suffixes to erase the segment. The two expensive parts can then land on the same walk.

### Attainment for a mandatory stop

Start at 0 and use nonterminals $0,\ldots,h-1$ for $h\ge2$. Let $L=h^2$. Every step costs one. A premium step adds L. Each walk has cap $2L$. Use two fresh terminal states G and F with opposite verdicts. All report names below are distinct except where a shared name is specified. The scorer cannot see the premiums.

1. Allow each $i\to i+1$ below $h-1$ with its own private report. A shared split report at $h-1$ goes either to 0 at premium or to 1 at ordinary price.
2. List the pairs $(i,j)$ with $i<j$ in rows of increasing i. Within an even row increase j and within an odd row decrease j. For example at four states use $(0,1),(0,2),(0,3),(1,3),(1,2),(2,3)$. Consecutive pairs change each coordinate by at most one.
3. For each consecutive pair of entries $(i,j),(u,v)$ make one fresh report permitting exactly $i\to u$ and $j\to v$. Give their two reverse edges another fresh report. At the last pair allow one extra report that exchanges its two adjacent states.
4. One test report goes from 0 to G at premium and from 1 to F at ordinary price.

Only the split can first separate equally reported histories. Reaching it costs at least $h-1$ steps since no nonterminal edge increases the state by more than one. After splitting, the distinct histories can move only along the list in either direction, swap at the far end, or test from the first pair. Relative order changes only upon that swap. Testing in the initial order would put both premiums on the same walk, exceeding the cap. Hence they must go to the far end, swap and return. With $N=\binom h2$ pairs the length is at least

$$
(h-1)+1+(N-1)+1+(N-1)+1=h^2.
$$

Use the private ascent, split, make this round trip and test. Each history pays exactly one premium and fits at equality. For $h=1$ use a single equally reported fork to G and F. For $h=0$ allow two opposite initial terminals.

### Attainment with optional stopping

Use the same construction on n states with $L=n^2$ and no extra terminals. At $n\ge4$ designate $(1,2)$ as the opposite-verdict pair. At $n=3$ use $(0,2)$. Remove this single entry from the list **before** adding its transitions. Redirect the two test edges from 0 and 1 to the first and second designated states, respectively. Permit stopping only at these two states.

The shortened list still begins at $(0,1)$, ends in adjacent states and changes each coordinate by at most one. The test edges increase state by at most one too. No remaining distinct pair can finish on opposite verdicts before taking the test. Thus the same argument uses one fewer entry in each direction, giving $n^2-2$ steps. At $n=2$ allow a private rise from 0 to 1 and a shared report from 1 to either state. Give the two states opposite stopping verdicts. Disagreement first occurs after two steps.

**Independent finite check.** Materialize the edges using the four rules. Breadth-first search ordered quadruples of two stations and their two accumulated prices, starting at $(0,0,0,0)$. Match all pairs of equally reported edges. Drop a successor only on cap overflow or a previously seen quadruple. Stop at the first opposite-verdict pair. This reproduced every mandatory length for $2\le h\le14$ and optional length for $3\le n\le14$, 25 cases. The example uses unrestricted directed edges and report alphabets. This construction does not settle the sharp bound on a reversible board with only one binary report.

## Where the measures differ

| Design question | How to compare the papers |
|---|---|
| Should the board keep every legal directed record? | [Symmetric prices](../universal/prices.md) work without copies precisely on an acyclic trimmed graph. [Shortest spines](../boards/spine_bounds.md) minimize copies with a freely chosen cap. [Layers](../boards/layers_lean.md) trade more space for a uniform construction with a fixed horizon. |
| Is one backward traversal enough to expose a flaw? | [Minimum prices](../travel/price_limits.md) give the condition using directed distance sums. [Five stations](../travel/price_lab.md) already suffice for a violation needing two backward steps. A directed prefix and **reversible** suffix remain exact outside that condition. |
| What event does the price actually buy? | [Settlement chains](../universal/stroke_cost.md) count individual strokes, which can expose a partial retreat inside a long link. The fork above charges completed rows. Keep the event definitions separate when comparing costs. |
| Where is the checking memory? | [Seven crossings](../universal/topological_computation.md) stores a permutation state in the hardware and relies on an external pulse count. At two inspections three sheets suffice, whereas commuting circuit actions need four. The [station copy bound](../boards/spine_bounds.md) assumes a single price cutoff and no inspection protocol. |
| Can a change of scoring program rescue the same sensor? | On ten-core [Counterweight](../observation/sensor_lab.md) a one-exception reader can be rescued, while the two-exception reader produces an unavoidable conflict at 64. [Synthesizing the marks](../observation/sensor_synthesis.md) gives a different design using four marked rows. |
| Do labels have fixed meanings? | At [two openings](../observation/sensor_bounds.md#a-cover-with-two-openings) a conflict graph suffices for one concealed choice. [Seven wells](../observation/sensor_synthesis.md#a-seven-card-puzzle) uses two taps. The graph of individual tap comparisons loses card identity and predicts the same answer on two decks of different feasibility. |
| Must an inspection restore the hidden state before the request arrives? | The [returning reader](../boards/context_models.md) must retain the class answering every possible later request. On an eleven-site dial two asymmetric four-mark layouts allow ten adaptive clicks including return. Fixed inspections need eleven. The [active comb](../travel/adaptive_reader.md) has no comparable return obligation. |
| Can the observer choose where to measure next? | [Passive Matchgate](../observation/sensor_bounds.md#matchgate) needs both complete lane codes to distinguish all lanes. [An active comb](../travel/adaptive_reader.md) can test the return against the known outward lane. A single threshold on 16 settings costs six adaptive presses or 30 preset presses across both chambers. |

## Other ways the same distinction appears

| Question to settle first | What to read |
|---|---|
| Does the scorer have enough information to enforce the mission? | In [Counterweight](../puzzles/overlays.md#a-fixed-binary-reader) the three-exception reader verifies the intended plays. Two exceptions preserve both shortest costs on the small boards yet admit seven extra shortest walks on one. |
| Is a return light an oracle for counts or a diagnostic tool on a single machine? | [Ring observation](../observation/ring_observer.md) requires horizons of n/2 for exact counts versus n−3 adaptive or n−1 preset probes on a fixed hidden permutation. These are different units of work. |
| Can a successful record be chosen blindly? | The [hidden selector](../boards/interfaces_lean.md#which-information-must-survive-the-join) has both successful button choices across possible settings, but no button succeeds in every setting. The [policy transfer theorem](../boards/interfaces_lean.md#from-complete-records-to-adaptive-play) specifies which decision histories and verdicts must transfer. |
| What must the physical model preserve? | A [single lifted route and a lower bound](lifting.md) suffice for an optimum. Proving a reader sound requires examining every submitted record, including detours. [Slot separation](../tracks/dial_transfer.md) illustrates how to account for partial traversals. |
| Does a large distance buy strategic choices? | The [six-population search](../tracks/track_census.md) includes a unique 187-step optimum without forward choices after excluding immediate undo. [Successful-word comparison](behavior.md) detects hidden restrictions that optimum distance alone misses. |
