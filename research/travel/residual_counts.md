# What the bill forgets

Two openings can hide **one independent answer at each of the first $q$ odd crossing lengths**, for any $q\ge1$. One fixed slider geometry has $2^q$ price settings. All versions have exactly the same number of solution components at every budget. They agree even when a recorder reports word length and every repetition. Yet at each of the selected lengths, the designer independently chooses which opening starts the cheaper solution. Even allowing a single global exchange of names, $2^{q-1}$ different labelled tables remain. This is the maximum possible ambiguity for that count profile among two-opening devices of the stated kind.

The second result gives a finite way to compare anonymous counts even when the minimum bill depends on earlier crossings. Its input is a finite deterministic machine for the named minima.

## A test at 47

Use two openings called A and B. Compare designs 00 and 01. A carriage travels from 0 to 3 with a gate between 1 and 2. The handles must occupy one opening during each traversal. Start and finish with all handles at zero. Use the sum of charged coordinate travel, with unit rail price. Delete adjacent equal crossings in pairs. A player may reverse, pause and slide within an opening.

| Number of reduced crossings | 00 starting at A | 00 starting at B | 01 starting at A | 01 starting at B |
|---|---:|---:|---:|---:|
| 1 | 19 | 21 | 19 | 21 |
| 3 | 47 | 49 | 49 | 47 |
| 5 | 63 | 63 | 63 | 63 |
| 7 | 73 | 73 | 73 | 73 |

The challenge is to cross three times starting through the opening that was cheaper on a single crossing. At budget 47 only design 00 can do it. Every anonymous budget count agrees forever. This also rules out explaining the difference by exchanging the names on one machine.

~~~console
python -B lab/residual_counts.py 00 01
python -B lab/residual_counts.py 00 01 --show model
python -B lab/residual_counts.py 00 01 --show model --fixed-kit
~~~

The last command keeps the shapes fixed and multiplies all bills including the rail by four so that the prices stay integral. The equivalent challenge limit is 188.

## Two openings give a sharp ambiguity bound

Assume two disjoint nonempty compact convex openings in a convex outer box with a single positive linear travel meter. The [convex crossing theorem](../gates/convex_words.md#model-and-test) gives exactly one contractible component per affordable reduced word. This description respects all increases in budget.

At length $2k+1$ the only reduced words alternate and are determined by the starting letter. Each word of length $2k+3$ contains **both** shorter words as consecutive blocks. Retaining samples on either block and moving directly from and to reset cannot raise the handle bill. The shorter word saves two units of rail travel. Thus even the more expensive shorter word is strictly cheaper than either longer word.

Consequently the ordered list of component births, with multiplicities, recovers both prices at each length as an unordered pair. If exactly $q$ pairs are unequal, there are at most $2^q$ possible assignments to names. A global exchange halves this bound for $q>0$. In [the earlier two-window design](../gates/long_returns.md#computing-every-alternating-price), geometry actually fixes their order. The next construction attains the opposite extreme.

## Building independent decisions

Use $2q$ independent pairs of sliders $(x,y)$. Index each pair by its expensive letter $s\in\{A,B\}$ and an integer $j$ from 1 to $q$. The prices are 1 for $x$ and $j$ for $y$. Give it a positive integer height $h$.

| Region | Allowed coordinates |
|---|---|
| Outside the gate | $0\le y\le h$ and $0\le x\le2+h$ |
| Inside, using letter $s$ | $0\le y\le h$ and $2+h-y\le x\le2+h$ |
| Inside, using the other letter | $0\le y\le h$ and $0\le x\le1$ |

Choose one common letter across all slider pairs at each traversal. The openings are products of triangles and rectangles, both full-dimensional. All cuts have integer right sides and involve at most two coordinates with coefficients of absolute value one. The openings are disjoint because the expensive interval starts at least at two and the other ends at one.

**Single pair.** Let $r$ count occurrences of its expensive letter. For $r=0$ it costs zero. Otherwise the minimum handle charge for this pair is

$$
2+2r+2h\min(r,j).
$$

Indeed let $Y$ be the largest height used. There are $r$ peaks at least $2+h-Y$ in $x$ and $r-1$ intervening values at most one. Starting and ending at zero costs at least $2+2r+2r(h-Y)$ horizontally and $2jY$ vertically. Minimize over $0\le Y\le h$. Use $Y=0$ when $r\le j$ or $Y=h$ otherwise. Hold this height across all visits, taking $x=2+h-Y$ at the peaks and $x=1$ elsewhere. Make adjustments in the outer rooms.

This also proves an exact finite sampling rule. For each pair keep $(2+h,0),(2,h)$ at its expensive letter and $(0,0),(1,0),(1,h)$ at the other letter. The product admits an optimum for every word, even if the optimum is not unique. The continuous openings supply the deformation argument. Replacing them physically by disconnected samples would change the component structure.

**Programming the heights.** For bits $b_1,\ldots,b_q$ write $e_{A,j}=b_j$ and $e_{B,j}=1-b_j$. Set both $e_{s,q+1}$ to zero and use

$$
h_{s,j}=2+e_{s,j}-e_{s,j+1}.
$$

The heights are 1, 2 or 3. Define

$$
D_s(r)=qr+\sum_{j=1}^q h_{s,j}\min(r,j).
$$

For a word of length $n$ with $r_s$ occurrences of each letter, the bill is

$$
n+2+2\sum_{s\in\{A,B\}}\bigl(q\,1_{r_s>0}+D_s(r_s)\bigr).
$$

The successive differences of $D_s$ telescope. For $1\le r\le q$ they are $q+2(q+1-r)+e_{s,r}$, and then $q$ forever. At length $2r-1$ both words pay the same rail, the same activation terms and the same contributions through $r-1$ visits per letter. The remaining charge is twice one of the two successive differences. The sums of the two differences at every earlier index are independent of all bits. Thus the **unordered pair is fixed**, the A-first price minus the B-first price is $2(2b_r-1)$ through $r=q$, and all later pairs tie.

This saturates the bound. It also gives an exact calibration game. Even with the full anonymous profile, identifying the labelled table in this family requires $q$ exact named word queries in the worst case, including adaptive strategies. Each query tests at most its own bit and the $q$ A-first queries suffice. The explicit formula works for even prefixes with the same two outer rail units. The [compressed machine](../../lab/residual_counts.py) therefore needs to remember only the two visit counts capped at $q$.

## Keeping the geometry fixed

Give every triangular module height four, regardless of its old height $h_{s,j}$. Set its two prices to $h_{s,j}$ and $j h_{s,j}$. Give each letter $s$ one more independent slider in $[0,3]$ constrained to $[2,3]$ at $s$ and $[0,1]$ at the other letter. Charge $4q-\sum_j h_{s,j}$ per unit, positive since no old height exceeds three. Charge four per rail unit.

For $r>0$ the triangular module now costs $2h_{s,j}(1+r+4\min(r,j))$. The extra slider costs $2(4q-\sum_j h_{s,j})(1+r)$. Summing gives four times the original charge. At zero visits all these charges vanish. The $4q+2$ handle coordinates, two openings, reset and allowed movements are identical for every bit string. Only the prices change.

## A finite budget test for arbitrary finite machines

Use any finite deterministic machine that prices reduced words by adding increments on transitions and a terminal charge $f$ at the final state. The [signed opening solver](../../lab/signed_gates.py) is one example. Remember the previous letter and append only different letters. Remember length parity and accept only odd lengths. Determinism is essential to this construction. Counting all optimal sequences of sampled poses would give extra copies of the same component.

Keep all states reached **after at least one letter**. Record a separate starting term for every first letter ending in state $i$, with cost equal to its full one-letter bill. Give each later edge $i\to j$ the price

$$
d_e=\text{increment}(e)+f(j)-f(i).
$$

These charges telescope. For the gate solver the price is strictly positive. It is the difference between the minimum bills for the extended prefix and its predecessor, including a direct reset in both. Deleting the last visit and returning directly saves at least one rail unit of travel by the triangle inequality. This accounting also applies to even prefixes, which are bookkeeping steps rather than complete plays. For other machines require positive adjusted increments and positive starting bills.

With scalar rational prices choose a common unit making every charge integral. Let $v_i$ be the sum of $t^p$ over the starting terms at $i$, $M_{ij}$ the sum of $t^{d_e}$ over edges $i\to j$, and $b$ the indicator column of accepting states. A coefficient of

$$
F(t)=v^\top (I-M)^{-1}b
$$

counts component births at that budget. Indeed the formal geometric series counts exactly one accepted run per affordable word at its first price, even if several letters have the same destination and cost. Equality of birth series is equivalent to equality of counts at all budgets. It also gives a natural equivalence of the unnamed solution diagrams by matching the words born at each price and using the contraction result above.

**Cutoff.** Let $d_i$ be the largest adjusted edge charge out of $i$, zero at a dead end. Let $L$ be the greatest starting bill. Put

$$
D=\sum_i d_i,\qquad N=L+D-\min_{i:\,b_i=1} d_i.
$$

For machines 1 and 2, comparison through the following budget, including the endpoint, is exact.

$$
U=\max(N_1+D_2,N_2+D_1).
$$

The determinant of $I-M$ has constant term one and degree at most $D$ by bounding each row separately. Entry $(i,j)$ of the adjugate omits row $j$. It contributes to the numerator only when $j$ accepts, giving degree at most $N$ after the starting factor. Clear both denominators in the difference. The result has degree at most $U$. If all coefficients agree through $U$ the entire difference vanishes. Otherwise the first differing birth is also the first differing component count. All bounds rescale with the unit.

The [comparison code](../../lab/residual_counts.py) does not construct determinants. It propagates integer counts of prefixes at each reached state and price up to $U$, with exact rational arithmetic for costs. At a given price it emits only the sum over accepting states. Positive edges permit streaming the comparison in increasing order. With integral costs the number of state-price pairs is bounded by the state count times $U+1$. This can be expensive for fine rational units or many sampled poses. Finiteness and exactness of the machine must be established separately.

## Replaying the checks

For 00 and 01 the product grid has 36 poses per opening. The general machine with the previous letter and parity included reaches 12 states after a first letter in each version. Its comparison cutoff is 228. The compressed visit-count machine gives 208. Both certify agreement for the entire infinite series.

~~~python
from lab.residual_counts import Counts, Hidden
from lab.signed_gates import Machine

a, b = Hidden("00"), Hidden("01")
left = Counts(Machine(*a.samples()))
right = Counts(Machine(*b.samples()))
assert len(left.edges) == len(right.edges) == 12
assert left.cutoff(right) == 228
assert left.compare(right) is None
assert a.price((0, 1, 0)) == 47
assert b.price((0, 1, 0)) == 49
~~~

Run `python -B lab/test_residual_counts.py` for the [independent checks](../../lab/test_residual_counts.py). They compare the compressed formula with a convex linear program for a single module, verify the two geometric encodings for all 30 bit strings of lengths one through four, and check four products against the general finite machine at every budget. A separate three-opening case compares counted births with direct enumeration and tests tied optimal contacts. The original physical openings are continuous. These tests check prices and counting. They do not certify hardware.

## Related work

This extends the [memoryless transfer matrix](../gates/unmarked_words.md#forgetting-names-at-all-budgets) to finite summaries of previous visits. The paired construction uses two independently indexed versions of [the tilted wall](../gates/long_returns.md#computing-every-alternating-price). The general reweighting operation is standard [weight pushing in finite-state transducers](https://cs.nyu.edu/~mohri/pub/csl01.pdf#page=11). [Kiefer et al., Proposition 4](https://arxiv.org/pdf/1112.4644#page=7) also use rational functions and the cofactor formula for cost automata. Here the physical reset provides a positive reweighting and the row degrees give a budget of comparison. Historical priority for the puzzle constructions has not been established.
