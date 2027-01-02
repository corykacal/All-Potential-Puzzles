# How many equal-price solutions fit in a machine?

A 14-state puzzle can offer 24 shortest solutions of seven moves each. Every solution uses three A moves, three B moves and one C move. With 13 states those numbers are impossible even with hidden nondeterminism. One optimal recipe lets the player perform AB, then ABC, then AB, in **any order within each block**. The proof also handles the pair-and-triple cases of a question about maximal chains of subsets.

## A sharp meter condition

Take a finite labeled transition system with one start and one goal. Each step records one letter, with no silent moves. Each letter $i$ has a fixed additive price vector $w_i$ in a real vector space, independent of the state. There is a win, the shortest wins take $d\ge1$ steps, and **all** shortest wins have the same total price. Count distinct shortest words $K$, ignoring multiplicities of execution. Allow at most $d+1+h$ states. Longer wins are unrestricted.

Call the prices Sidon if distinct unordered pairs of letters (including repetitions) have different sums. For example, unit vectors recording the count of each move work, as do the scalar prices $0,1,3$. Even these last prices permit equal sums of different triples.

**Theorem.** The following bound holds for all such machines exactly when the prices are Sidon. Put $B=(9/2)^{1/5}$ and $A=\sqrt{2/B}$, so $A^2B=2$ and $A^3B^4=6$. Then

$$
K\le A^d B^h,\qquad\text{equivalently}\qquad 9^d4^h K^{10}\le64^d81^h.
$$

Equality requires a sequence of $a$ two-letter blocks and $b$ three-letter blocks, in any block order, with

$$
d=2a+3b,\quad h=a+4b,\quad S=1+3a+7b,\quad K=2^a6^b.
$$

Each block uses distinct letters in every possible order. Blocks may reuse letters. The live shortest-path graph is the corresponding sequence of Boolean cubes glued at consecutive endpoints, ignoring duplicate edges. Conversely these cubes attain the bound. A width-$k$ cube remembers the subset of moves already used, adds $2^k-1$ states beyond its entrance, and has $k2^{k-1}$ forward edges. Invalid commands can restart the machine.

If two letters have identical prices, two parallel single-step wins violate the bound. Otherwise a pair collision supplies at least three ordered pairs of equal price since two different doubles cannot coincide. Their initial letters differ. Give each of three such pairs its own middle state. This gives $K=3>2B$ with $d=h=2$, proving necessity.

For three or more Sidon letters and $0\le h\le d/2$, the exact maximum is $2^h$ by independent swaps and forced steps. Indeed the product of the internal layer widths bounds the count and $m\le2^{m-1}$. For $d/2\le h\le4d/3$ the theorem is within a factor of 12 of achievable throughout. Take $a=(4d-3h)/5$, $b=(2h-d)/5$. Rounding both down and padding with forced steps costs at most the allowed states and loses a factor below $2\cdot6$. On integer block budgets it gives the exact maximum. The opening example needs three letters to reach 24 since [binary equal-count capacity](../spaces/solution_prior.md#constant-weight-capacity) gives only 21.

## Why the bound holds

Discard states and edges lying on no shortest win. A live state has a unique depth and a unique prefix price. Splicing a shorter prefix onto a longer prefix's suffix would beat $d$, and changing the price while keeping depth would violate the total-price hypothesis. In each layer merge equal prefix prices, then include every forward edge to the next layer whose price difference is a letter price. This enlargement preserves every original winning word. Distinct paths now give distinct words because each letter determines the next price. Let the layer widths be $m_0,\ldots,m_d$ with $m_0=m_d=1$, and put $H=\sum_i(m_i-1)\le h$.

Sidon gives two local restrictions.

* There are at most two length-two paths with fixed endpoints. The price difference determines the unordered letter pair.
* Two distinct parents share at most one child. For parents $p,q$ and common children $x,y$, the letter-price equality $(x-p)+(y-q)=(x-q)+(y-p)$ forces $p=q$ or $x=y$.

Cut at every singleton layer. Path counts multiply over the resulting segments. Give each transition between widths $m,n$ allowance $A B^{(m+n-2)/2}$. Their product is $A^d B^H$. Write $\rho=199/200$, and note $27/20<B<34/25$ by fifth powers.

### Internal layers

For $m,n\ge2$ the zero-one incidence matrix $M$ has Euclidean operator norm at most $\rho$ times its allowance. Transpose if necessary to put $m\le n$, and permute a full row first when one exists. Both operations preserve the norm. Put $s=m+n$. The off-diagonal entries of $MM^\top$ are at most one. With no full row the row sums are at most $s-2$, bounding the squared norm. With a full row all other rows have at most one entry equal to one. Taking absolute values of the input coordinates gives

$$
\|M^\top x\|^2\le n x_0^2+2 x_0\sum_{i>0} x_i+(m-1)\sum_{i>0}x_i^2.
$$

For $n\ge3$ use $2x_0x_i\le x_0^2/2+2x_i^2$. Both coefficients $n+(m-1)/2$ and $m+1$ are at most $s-3/2$. For $m=n=2$, use $2x_0x_1\le(2/3)x_0^2+(3/2)x_1^2$ to get $8/3$. These bounds are below $\rho^2\,2(27/20)^{s-3}$, hence below $\rho^2\,2 B^{s-3}$ as required. Check $s=4,5$ directly, then the linear bound grows by a ratio at most $9/7$.

### Segments of length at least four

At an end the transition from width one to two has norm at most $\sqrt2$, exactly its allowance. If the first width is $u\ge3$ and the next is $v\ge2$, group the first two transitions. Each entry of this row of path counts is at most two. The squared norm is at most $4v$ and the squared joint allowance is $4B^{2u+v-5}\ge4B^{v+1}$. Here $v<\rho^4(27/20)^{v+1}$ by checking $v=2,3$ and using the growth ratio at most $4/3$ thereafter. Thus both transitions together save a factor $\rho^2$.

Apply the same argument at the other end. These groups use disjoint transitions even at length four where they can share a middle layer. Multiplication of norms now saves a factor $\rho$ per transition except at most two, hence for at least half the segment length.

### Short segments and equality

A one-step segment supplies one word, below $\rho A$. In two steps the interior width $u$ is at least two and at most two by the fixed-endpoint restriction, forcing both orders of two distinct letters.

In three steps write $u,v\ge2$ for the interior widths and $r=\min(u,v)$. There are at most $2r$ words by applying the two-step bound from either end. The allowance is $6B^{u+v-6}$.

* If $u=v=2$, a full rectangle is forbidden, leaving at most three words. For $r=2$ and the other width at least three, there are at most four. The ratios to allowance are at most $B^2/2$ and $2B/3$, respectively.
* At $r=3$, six words can attain the allowance only at $u=v=3$. Otherwise the ratio is at most $\max(5/6,1/B)$.
* For $r\ge4$ the ratio is at most $2r/(6B^{2r-6})$, decreasing from $4/(3B^2)$.

All strict ratios here are below $\rho^3$. Six words at widths three and three force both suffix orders at each fixed first letter and both prefix orders at each fixed last letter. Thus the set is closed under both adjacent swaps, always swapping distinct letters. No word can have a repeated letter because swaps could bring the copies together. The six words are all permutations of one triple.

In particular if $L$ is the total length outside these perfect pair and triple segments **in the enlarged graph**, then

$$
K\le A^d B^H \rho^{L/2}.
$$

For $K\ge\eta A^d B^h$ with $0<\eta\le1$, we have $h-H\le\log_B(1/\eta)$ and $L\le2\log(1/\eta)/\log(200/199)$. Equality in the original bound forces no discarded or merged states, no unused budget, and every enlarged path present, proving the characterization.

[TowerNorm.lean](../../proofs/TowerNorm.lean) verifies local squared estimates for natural weights with the stated row hypotheses and numerical endpoint and length-three bounds. [TowerProduct.lean](../../proofs/TowerProduct.lean) proves the global tenth-power bound, stability and equality criteria from local certificates, along with the short permutations under explicit hypotheses. It proves the 14-state lower bound for 24 words of length seven under those assumptions. The passage from a machine to certificates, including reversed energy bounds, accounting for live states and the singleton decomposition, remains mathematical.

## Maximal chains and prior work

On a ground set of $d=2a+3b$ elements, **any family of at most $1+3a+7b$ subsets contains at most $2^a6^b$ full maximal chains** of the Boolean lattice. Equality holds precisely for towers of cubes on blocks of two and three elements. Use each subset as a state and each single-element addition as a letter with its own unit price vector. Every full chain uses every letter once, forcing the blocks to partition the ground set. Families missing either endpoint have zero full chains.

For posets on $d$ elements with at most that many antichains, the same bound holds on linear extensions, with equality exactly for ordinal sums of two- and three-element antichains. Ideals correspond bijectively to antichains via maximal elements. Full chains of ideals are linear extensions and their common comparisons determine the poset.

This proves the size-three case and mixed two/three case of the proposals in [Johnson, Leader and Russell, Conjectures 5–6 and Questions 8–9](https://arxiv.org/pdf/1309.4643#page=3), with dimensions counted directly from the blocks. Their size-two case was known. Larger towers can fail, as shown by [Dallant and Kozma, §4.2](https://arxiv.org/pdf/2604.05645#page=18) and [Jabal Ameli, Nederlof and Wang, Theorem 3.4](https://arxiv.org/pdf/2604.05661#page=10) (dimension 34 with two blocks of 17). No priority claim or inference to all larger sizes follows here.

The binary precedent also has a direct grid interpretation. [Luo On Ki, §5.1](https://hlma.hanglung.com/assets/A0ABB8C2-4B3B-4C05-B47C-CEBC5B532172/11-Silver.pdf#page=5) discusses earlier centered-layer work and proposes a formula in the next range for $k$ points of $[n]^2$. Substituting $d=2n-2$, $h=k-2n+1$ into [the binary proof](../spaces/solution_prior.md#constant-weight-capacity) gives exactly $2^{4n-k-4}F_{2k-6n+7}$ for $3n-1\le k\le4n-4$. Each full chain is a word with equal numbers of horizontal and vertical steps. Conversely the balanced construction lives in this square by mapping each prefix to its two counts, and spare points can be added. This applies only to the stated range.

The [integer-budget extension](../spaces/tower_prior.md) determines the maximum between these tower sizes. Requiring the completed subsets to be precisely the ideals of a partial order changes the answer at certain budgets, even though a single alternative prerequisite can close the gap. See [four scalar prices](sidon_words.md) for a limitation of fixed permutation blocks at larger budgets.

## What the physical resources buy

For integer prices in $\{0,\ldots,M\}^3$, [Cilleruelo's Sidon-set asymptotics](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/Sidon%20in%20Nd.pdf#page=2) imply the least $M$ for $q$ letters satisfies $M\sim q^{2/3}$. For a simple deterministic construction take an odd prime $p>q$ and the [Erdős–Turán numbers](https://www.renyi.hu/~p_erdos/1941-01.pdf#page=1) $2pi+(i^2\bmod p)$ for $1\le i\le q$. Write each in three digits of base $\lceil(2p^2)^{1/3}\rceil$. Equal vector sums imply equal scalar sums. There is no carry from the residues into the $2p$ place, so we recover the index sum and the sum of squares modulo $p$, hence the product and unordered pair modulo $p$. This measures price range at unit resolution.

Minimum states can **cost more boxes** in the [station construction](../universal/universal_compile.md) charging $S+15E+2$ for $S$ states and $E$ forward edges. Require at least $2^{12}6^8$ words of length 48, all with letter counts $(20,20,8)$. Use unit-vector prices and the same guard of eight.

| Construction | States | Edges | Boxes | Words |
| --- | ---: | ---: | ---: | ---: |
| Every state minimum (12 pairs, 8 triples) | 93 | 144 | 2,255 | 6,879,707,136 |
| Disjoint neighboring swaps | 96 | 142 | 2,228 | 7,778,742,049 |

The first row counts required live edges only. For the second, start with $(ABC)^8(AB)^{12}$. At each step either consume the next letter or consume the next two in reverse order using one pending state. Neighboring letters always differ, so the earliest disagreement distinguishes choices. The word count obeys the monomer/dimer recurrence giving $F_{49}$. This is a strict separation for this compiler. The global minimum box count remains open.

## Reproduction

Run [the checker](../../lab/word_resources.py) and [five tests](../../lab/test_word_resources.py) from the repository root.

    python -B lab/word_resources.py 2 3 2
    python -B lab/word_resources.py --boolean 6
    python -B lab/test_word_resources.py

* The 24-word example has 20 edges. In a [tuned translating-sphere maze](../universal/round_compiler.md) of 316 boxes, interval calculations on all paths give excess travel $(6,6,2)$ over the tuned baseline. In a [six-direction tilt maze](../tilt/tilt_depth.md), use two-bit commands 00, 01, 10 with invalid choices restarting. The 30-state binary table gives 12,658 free cells. Direct breadth-first search finds exactly 24 shortest words of 84 tilts each. All 24 replay to the goal with each signed axis used 14 times.
* At length five the scalar-price census checks every subset of possible proper prefix cells per target. Prices $(0,1,3)$ give 822,048 families with zero violations. Prices $(0,1,2)$ give 238,112 families with 1,174 violations.
* The Boolean search uses the compression of Johnson, Leader and Russell (Lemma 7). At each rank it enumerates shifted families and retains the cheapest realization of each vector of chain counts. Tests check all budgets through dimension six, where 13, 14 and 15 subsets allow respectively 18, 24 and 36 chains.

These are abstract counts and digital checks. No printed assembly, clearance experiment or player trial was performed.
