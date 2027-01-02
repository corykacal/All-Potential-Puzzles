# The fewest states for a prescribed number of shortest solutions

Ask for nine different shortest binary solutions, each four moves long. The first nine four-bit strings work, using eight live states. **Seven suffice and six are impossible.** Let the player choose twice between 00, 01 and 10. The two halves meet at a single state. This saves one state and changes which words win.

The seven-state plan gives nine shortest commands in [24 tilts](../tilt/tilt_depth.md) or [44 tilts](../tilt/tilt_space.md), depending on the maze. A continuous maze gives nine contractible families of motions that can be filtered by two travel budgets. Four solutions use one 1, four use two, and just one uses none.

## Minimum state theorem

Fix $d\ge1$ and $1\le K\le 2^d$. Use a finite deterministic machine with a designated start and goal. The player chooses 0 or 1 at unit cost. Every action is defined. Victory means reaching the goal. We require minimum winning length $d$ and exactly $K$ distinct winning words of that length. Longer solutions are unrestricted. Two choices leading to the same state are still different words.

For a positive integer $k\ge2$ put $\ell(k)=\lceil\log_2 k\rceil$. Then the minimum number of states is
$$
S(d,K)=d+1+
\min\left\{\sum_i(\ell(k_i)-1):
  k_i\ge2,\ \prod_i k_i=K,\ \sum_i\ell(k_i)\le d\right\}.
$$
The empty product covers $K=1$. A single factor always works for $K>1$. Every optimum is attainable with at most two live states per depth, and with recovery to the start from every state.

**Lower bound.** Keep only states and edges on shortest wins. A state visited after $i$ letters on such a word is at distance exactly $i$ from the start, since a shorter approach would shorten the win. Thus there are $d+1$ distinct layers. The first and last have one state each. Cut at every layer with one state.

Between successive cuts of distance $h$, let $k$ count the distinct words taking that segment. Each can be joined to every prefix and suffix through the cuts, because all meet at the same states. The full count is the product of these local counts. Also $k\le 2^h$. Every strictly interior layer of the segment has at least two states, costing at least $h-1$ states on top of the baseline. Dropping factors equal to one, and using $\ell(k)\le h$ for the others, proves the bound. Even a goal set does not improve it since final-layer states can first be merged in this argument.

**Attainment.** For each chosen $k$ take the first $k$ binary words of length $\ell(k)$ in increasing binary order. After reading a prefix the nonempty remaining sets are either all suffixes of the required length or one partial initial interval. There are at most two possibilities because equal-length prefix blocks are consecutive and at most one straddles the cutoff. Use one state for each different nonempty set at that depth. The end of one block is the start of the next. Fill remaining length with forced zeros.

Send an invalid transition back to the original start, and both goal actions there as well. Every move advances one depth or restarts. A win in $d$ steps has no restart and the permitted blocks give exactly $K$ different words. Every state can finish and then reset. This uses at most the displayed bound, proving equality. If the aim is to accept **only** the winning words of length $d$ as a language, send every invalid transition and both goal actions to one rejecting sink instead. A complete recognizer needs exactly one extra state since the empty residual after reading past the last layer cannot serve on any successful word.

## What costs a state

* The baseline $d+1$ suffices precisely for powers of two, including one. Every internal layer then has a single state.
* A prime $K$ costs exactly $\lceil\log_2 K\rceil-1$ extra states for every allowed $d$.
* Increasing length can make a new split possible. For $K=15$ at $d=4$ the split $3\cdot5$ takes too many letters. At $d=5$ it fits, but its overhead is still three. The two lengths require eight and nine states respectively. A sharper example is $K=27$. The only block that fits at length five is 27 itself. At length six the split $3\cdot3\cdot3$ saves one overhead state. Both lengths need ten states.
* If $K=9$ and $d=4$, a word is a win precisely when neither pair equals 11 in the two-block construction. Replacing it with a single cutoff at nine would have one extra live state because the two-letter prefixes now leave both a complete suffix set and a singleton.

The [small-instance search](../../lab/solution_size.py) first tries a single block with padding. Then for each possible first count $k$ no larger than $\sqrt K$ that divides the requested count, it solves the remaining length and count problem. A best split with at least two nontrivial blocks can always put its smallest one first. The code caches subproblems for this search only. It builds states by storing the number of permitted suffixes in the initial interval. Its two successors split that interval at the halfway mark.

This is a problem about **block languages**, studied through rank widths and residual bitmaps by [Duarte and colleagues](https://arxiv.org/abs/2404.11746). Their [work on operations](https://arxiv.org/abs/2409.06970) includes concatenation. [Zikan and Schmeichel](https://www.fq.math.ca/Scanned/23-1/zikan.pdf) study path counts in simple acyclic graphs with an edge budget. Here we choose the language itself subject to its size, minimizing memory for shortest binary solutions with parallel choices allowed. The proof uses elementary properties of deterministic machines. No historical priority claim is intended.

## The largest odd number of wins

With $d+1+h$ available states, what is the largest **odd** count at length $d$? This excludes the all-words shortcut. At $h=0$ the answer is one. For $1\le h\le d-1$ write
$$
b=\min(h,d-h),\qquad h+b=bq+r,\quad 0\le r<b.
$$
Then the answer is
$$
(2^q-1)^{b-r}(2^{q+1}-1)^r.
$$
Larger budgets still give $2^d-1$. At $d=8$ the successive answers are $1,3,9,27,81,147,225,255$.

Indeed each nontrivial count is odd, so a block of length $\ell\ge2$ can contribute at most $2^\ell-1$, attainable independently. Spend all available extra states. If any length is left, lengthening one such block increases its count. With no such block, start with length two. When all length is used, merging two blocks increases overhead by one and strictly increases the count. A single full block already uses the maximum overhead.

At overhead $h$, each block consumes at least one unit of overhead and the number of blocks plus $h$ cannot exceed $d$. Thus at most $b$ blocks fit. If fewer are used, there is both a spare letter and a block of length at least three. Split a length $u+v-1$ into $u,v\ge2$. Overhead stays unchanged, and the product increases by $(2^u-2)(2^v-2)/2>0$. Finally two lengths differing by at least two improve on moving one letter from the longer to the shorter, by expanding the product. Thus the lengths must balance as claimed.

## Two physical realizations of every optimum

1. Give the complete table, including restarts, to the [eleven-command maze](../tilt/tilt_space.md). It uses $S$ pads and $O(S^{3/2})$ voxels. Reaching the goal pad first requires $11d$ tilts. Exactly $K$ shortest physical words work. In fact each completed bit requires at least eleven commands, with equality only for its prescribed spelling. Settled observations only, one free bead. The [six-tilt compiler](../tilt/tilt_depth.md) has the same correspondence with length $6d$. It uses a different encoding of the letter costs.
2. Omit restart edges and retain both forward choices even when parallel. Give a 0 edge price $(1,0,0)$ and a 1 edge price $(0,1,0)$. Use the [calibrated translating piece](round_compiler.md) of radius $a/3$, with guard $B=0$. This uses $S+15m+2$ boxes for $m\le2(S-1)$ forward edges. Hold the vertical cap at its base value. After subtracting the two other offsets and dividing by two, a word with $i$ ones costs $(d-i,i)$. With both horizontal allowances $d$ there are exactly $K$ contractible components. The components at every smaller allowance are given by the same corresponding words.

There is a bijection between shortest tilt solutions and these continuous solution components. The common record is the ordered string of choices. For each block count $k$, sum $x^{\text{number of ones}}$ over its first $k$ words. Multiplying these polynomials counts the components at each horizontal price. Forced zero padding contributes a factor one. At allowances $(b_0,b_1)$ sum precisely the coefficients with $d-b_0\le i\le b_1$. The program computes this distribution directly on the acyclic graph.

The minimum concerns discrete states. It gives no lower bound on box count, mechanical part count or human effort. The correspondence need not preserve mistakes or fine-scale motion. To vary the target count on one fixed board, see the separate [adjustable construction](../spaces/inverse_growth.md).

For related optimization questions see the [extra move theorem](../boards/state_drop.md), [equal-weight capacity](../spaces/solution_prior.md) and [correcting a damaged winning record](../tilt/repair_puzzle.md). To preserve failures and restarts, use the [checkpoint construction](../tilt/attempt_transfer.md).

## Lean verification

The deterministic minimum is formalized for every positive count up to the binary capacity. [BlockSize](../../proofs/BlockSize.lean) enumerates winning words without duplicates, proves singleton cuts multiply counts, derives the lower bound even with a goal set, and checks the finite optimization. [BlockBuild](../../proofs/BlockBuild.lean) constructs a total binary machine with the prescribed first winning length and count, two live states at most per depth and recovery from every state.

[BlockMinimum](../../proofs/BlockMinimum.lean) proves that the machine meets the lower bound and gives the exact one-extra-state result for recognizing the finite language. The arithmetic for nine wins, both examples at fifteen and twenty-seven wins, the baseline characterization and the prime case are also checked. Run `python -B lab/check_station.py` with Lean 4.12. The checker joins the dependent modules in memory.

## Reproduce

~~~console
python -B lab/solution_size.py 4 9 --audit
python -B lab/solution_size.py 6 49 --audit
python -B lab/test_solution_size.py
~~~

The [tests](../../lab/test_solution_size.py) enumerate all 65,808 nonempty binary block languages of positive lengths through four. Counting distinct nonempty suffix sets at each depth measures the minimum for each individual language, since different sets must have different continuation behavior and equal sets can share a state. The best over each cardinality agrees with the formula. Direct table searches check all 2,046 requested counts and lengths through ten. The physical checks cover every count through length four and the 49-word six-letter case. They search the actual voxel sets under all six commands and independently recover the three costs of every winning word from the measured shaft boxes. The odd-capacity theorem, Python implementation and physical realizations are outside the formal proof. There has been no hardware verification.
