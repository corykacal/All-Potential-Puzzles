# When every shortest solution must cost the same on both meters

Suppose every shortest solution must use exactly the same number of zeros and exactly the same number of ones as every other. At length ten, **53 such solutions require 20 states**. Without the meter restriction [16 states suffice](../universal/solution_size.md#minimum-state-theorem). The construction gives 53 shortest 110-tilt sequences using the same multiset of directions, and 53 continuous solution components with identical travel charges.

There is an arithmetic obstruction here. With nineteen states at length ten we can reach **68** solutions under the meter restriction, yet cannot choose **53**. Knowing the largest achievable count leaves holes in the design space.

## Scope and prior work

Use unit-cost labeled moves from one start, a designated goal and any number of longer wins. Require first winning length $d\ge1$. Count distinct words, even when a nondeterministic machine offers several executions of one word. No silent moves are needed. A **constant-weight** family has one common number of ones. We can choose that number unless specified.

* The longer-word convention is the finite cover model of [Câmpeanu, Sântean and Yu](https://cs.smu.ca/~nic.santean/art/covertcs.pdf#page=1). [Duarte, Moreira, Prigioniero and Reis](https://arxiv.org/pdf/2404.11746#page=4) study recognition of block languages using layer ranks, residuals and bitmaps. Here we optimize over the choice of words.
* [Zikan and Schmeichel](https://www.fq.math.ca/Scanned/23-1/zikan.pdf) maximize path counts given the number of edges of a simple acyclic digraph. We charge states, fix the length and require the same letter counts on every winning path.
* [Cigler's four-height strip](https://homepage.univie.ac.at/johann.cigler/preprints/lattice-paths3.pdf#page=6) already gives a Fibonacci path count. The question below is how to **allocate** the available states across all layers, allowing arbitrary widths. The exact high-count obstruction uses established facts about Stern's array. No historical priority claim is intended.

## Constant-weight capacity

Write $F_0=0,F_1=1,F_{n+2}=F_{n+1}+F_n$. Allow $d+1+h$ states. For $0\le h<d$, the maximum number of constant-weight shortest binary wins is
$$
 C(d,0)=1,\qquad
 C(d,h)=2^{b-1}F_{h-b+3},\qquad b=\min(h,d-h)\quad(h>0).
$$
The maximum is attainable with weight $\lfloor d/2\rfloor$ and at most two states at each depth. It holds even against nondeterministic alternatives. A deterministic table with a restart from every invalid move attains it.

For example the first eight capacities at length eight are $1,2,4,8,16,20,26,34$. At $h=8$ the capacity rises to 39, requiring some layer of width at least three. The method [below](#exact-search-at-every-budget) covers all larger budgets.

### Why wider layers cannot improve the bound

Keep only states on shortest solutions. Each has a unique depth. Two shortest prefixes reaching the same state must contain the same number of ones, since either can be followed by any shortest suffix there. Thus every state projects to a cell labeled by its depth and prefix weight. A word gives a unique lattice path between cells, increasing the weight by zero or one per step. Merging all states in one cell and adding all compatible edges can only increase the word count.

Cut the **original** layers at every singleton. Each segment's local words concatenate freely, so their counts multiply. Ignore single steps, which have a forced letter by constant weight. In a longer segment let $n$ count its interior layers, all of width at least two, and $x$ count those of width at least three. Its state overhead is at least $n+x$. We claim its word count is at most
$$
 2^{-x}F_{n+2x+2}.
$$

Count prefixes in the enlarged lattice graph. At one layer keep the largest two cell counts $a\ge b$, padding with zero. Compare pairs by their largest entry and the sum of both entries. The map $T(a,b)=(a+b,a)$ preserves this order. At the first interior layer the pair is at most $(1,1)$.

* Leaving a width-two layer, the next pair is bounded by $T(a,b)$. Each cell receives at most $a+b$, and only one child can receive contributions from two distinct parents.
* Leaving any wider layer, both entries are at most $a+b$. In the chosen order this is bounded by $T^3(a,b)/2$. Its largest entry is $(3a+2b)/2$, and its sum $(5a+3b)/2$ is at least $2(a+b)$.

After all $n$ departures the largest entry is bounded by that of $2^{-x}T^{n+2x}(1,1)$, as claimed.

Across the $B$ longer segments, put $N=\sum n$, $X=\sum x$, $H=N+X\le h$ and $b'=B-X$. Then $b'\le H$ and $b'\le d-H$. For positive integers $u,v$ use
$$
 2F_{u+v+1}-F_{u+2}F_{v+2}=F_{u-1}F_{v-1}\ge0.
$$
This follows by Fibonacci addition. Repeatedly combining segment bounds gives at most
$$
 2^{b'-1}F_{H-b'+3}.
$$
This expression increases with integer $b'$ up to $H$, including when $b'$ starts negative. Substitute $\min(H,d-H)$ for $b'$. The resulting expression increases with $H$ through $d-1$, by the Fibonacci recurrence. This proves the upper bound. With no longer segments there is just one word.

### Attainment

A block with $t\ge1$ extra states uses $t+1$ letters and two consecutive weight cells on each interior layer. Start with counts $(1,1)$. If the current counts in increasing weight order are $(a,b)$, the next three possible counts are $(a,a+b,b)$. Keep the middle and either outer cell. Finish by merging into the middle. Always retaining the larger outer count, breaking the first tie toward the lower weight, gives $F_{t+2}$ words of weight $\lfloor(t+1)/2\rfloor$. The retained outer side alternates.

Take $b-1$ blocks with $t=1$ and one with $t=h-b+1$. Their length is $h+b\le d$ and their product is exactly the claimed capacity. If padding is needed, choose forced letters giving total weight $\lfloor d/2\rfloor$. Use only padding when $h=0$. Every lattice edge has its unique bit label, so this is deterministic. Restarting a failed move cannot introduce another length-$d$ win.

## Which large prime counts are possible?

Build row zero of Stern's diatomic array as $(1,1)$. Form each next row by inserting the sum between every adjacent pair.

**Test.** Fix $h\ge3$, $d\ge h+1$ and a prime $p>F_{h+3}/2$. Exactly $p$ constant-weight shortest solutions fit in $d+1+h$ states **if and only if** $p$ appears in Stern row $h$. This test allows the common weight to vary.

Primality forces all $p$ choices into one segment between singleton states. That segment must have exactly $h$ internal layers, each of width two. Indeed a segment with $x\ge1$ wider layers has count at most $2^{-x}F_{h+x+2}\le F_{h+3}/2$ by the preceding bound. Fewer than $h$ layers of width two alone give at most $F_{h+1}$.

No two states in any such layer can represent the same weight. Otherwise merging by cells gives an upper bound of $C(h+1,h-1)=2F_h\le F_{h+3}/2$ for this segment. Hence each cell represents exactly one state. The pair of prefix counts at the first layer is $(1,1)$. If a child takes both parents, the next pair has the form $(a,a+b)$ or $(a+b,b)$. Indeed the shared child has the middle weight and the other has an outer weight. If no child takes both parents then the two live parents must map bijectively to the two children, preserving their order and both counts. This remains true with repeated executions of a labeled edge, since we count words. The final merge adds the pair.

The two updating steps are exactly the two descents from an adjacent pair of Stern's array. Leaving a pair unchanged consumes a layer, and all old row values persist. Thus the final number belongs to row $h$. Conversely, $p>F_{h+1}$ excludes every earlier row. Follow the $h-1$ pair choices producing its two parents, merge, and pad as needed. This proves the test.

The largest entries in this array are a known number-theoretic result. See [Lansing](https://cs.uwaterloo.ca/journals/JIS/VOL17/Lansing/lansing2.pdf#page=3) and [Paulin, Theorem 1.1](https://arxiv.org/pdf/1608.08322#page=2). In particular for $h\ge5$ the two largest distinct values are $F_{h+2}$ and $F_{h+2}-F_{h-3}$. Row eight ends its **sorted distinct** list with 50 and 55. Since $53>89/2$, eight extra states are insufficient at any length $d\ge9$.

At length ten, with nine extra states, take the sequence of outer choices **01110001**, where zero retains the lower weight. From $(1,1)$ this gives $(30,23)$ before merging. All words have five ones. This proves the twenty-state minimum, including among nondeterministic machines.

## Exact search at every budget

For each depth $i$, prescribe at most $m_i$ occupied cells. Represent a cell by the height $2j-i$ where $j$ is its weight. The maximum is achieved by taking the $m_i$ nearest heights to zero of parity $i$, breaking ties toward positive heights. Endpoints have size one. Thus the optimum ends at zero or one. Reflect all heights for the smaller balanced weight when $d$ is odd.

Here is a discrete reflection proof, related to [Hajaiej's polarizations, Section 3](https://hichem-hajaiej.com/wp-content/uploads/2014/12/Discrete.pdf). At all depths reflect around the same integer $c$. In every pair $c\pm r$ occupied on just one side, put the occupied point on the side toward zero, choosing positive when $c=0$. The start at zero stays fixed. Group possible paths by their sequences of distances to $c$. During a run of positive distances, a unit-step walk cannot change sides. Its permitted sides are the intersection of the available sides over that run. Aligning every one-sided restriction can only enlarge the number of choices. Visits to $c$ allow fresh choices. Summing proves that the total cannot decrease.

If a preferred height is missing in favor of a less preferred one of the same parity, use their integer midpoint as $c$. The sum of ranks in the stated preference order decreases strictly. Iteration yields centered layers. Supplying all unit-step edges realizes the count after trimming unused cells. This also proves optimality when the balanced endpoint is prescribed. Arbitrary prescribed off-center endpoints require a different search.

The [profile search](../../lab/test_solution_prior.py) extends each attainable vector of multiplicities by all next widths. Width can grow by at most one for centered layers. At depth $i$ at most $\min(i+1,d-i+1)$ cells are useful, so all overheads through saturation fit in $0\le h\le\lfloor d^2/4\rfloor$. At $d=8$ the capacities for $h=8,\ldots,16$ are $39,45,54,57,61,64,68,69,70$.

## Growth at any state density

There is a short estimate valid even for large $h$. Put
$$
 s=\lfloor 2+2h/d\rfloor,\qquad r=2h-(s-2)d,\qquad
 \lambda_j=2\cos(\pi/(j+1)),\qquad
 U=\lambda_s^{d-r}\lambda_{s+1}^r .
$$
For every $d,h$ the maximum satisfies
$$
 \frac{U}{4(s+1)(s+2)}\ \le\ C(d,h)\ \le\ U .
$$
Thus if $h/d$ tends to $\alpha$, the limiting log count per move is the linear interpolation of $\log\lambda_j$ at $j=2+2\alpha$. The slope changes at every half-integer state density.

**Upper bound.** In the projected lattice graph with layer sizes $m_i$, the edges between two consecutive layers form disjoint paths, since cells ordered by height alternate between the layers. The Euclidean operator norm of their transfer matrix is at most $\lambda_{m_i+m_{i+1}}$. Indeed the symmetric adjacency matrix with the transfer and its transpose as off-diagonal blocks has that same norm. A path on $j$ vertices has eigenvalues $2\cos(k\pi/(j+1))$ for $1\le k\le j$, by substitution of the sine vectors, also used in [Cigler's strip calculation](https://homepage.univie.ac.at/johann.cigler/preprints/lattice-paths3.pdf). Multiply these norm bounds from the singleton start to the singleton goal. The sum of adjacent sizes is at most $2d+2h$. Since $\log(2\cos(\pi/(x+1)))$ is increasing and strictly concave for $x\ge2$, balancing the integer sizes bounds the product by $U$.

**Lower bound.** Use two strips of $s$ and $s+1$ consecutive heights for lengths $d-r$ and $r$, rounding each length down to even. Start and finish each strip at a central height. In a strip of width $j$ and length $2t>0$, the two parities together use $j$ states per pair of layers. Keeping just the specified start and end costs at most $t(j-2)$ extra states. The central diagonal entry of the adjacency matrix raised to $2t$ is at least $\lambda_j^{2t}/(j+1)$ by the normalized leading sine vector, since all even eigenvalue powers are nonnegative. Omit empty strips. Concatenate and pad by at most two forced bits. This fits the budget and loses at most a further factor four from rounding.

**When does a fixed fraction of all balanced solutions fit?** For any fixed fraction strictly between zero and one, the required state count is $\Theta(d^{3/2})$ at even length $d$. At any middle depth $d/4\le i\le3d/4$, one cell supports at most
$$
 \binom{i}{\lfloor i/2\rfloor}\binom{d-i}{\lfloor(d-i)/2\rfloor}=O(2^d/d)
$$
words. By the central binomial estimate, reaching a fixed fraction of $\binom d{d/2}$ requires order $\sqrt d$ cells at each of these depths. Conversely discard paths hitting either height $\pm L$. Reflecting the tail at the first hit of a specified side bounds the discarded count by $2\binom d{d/2+L}$. Dividing by $\binom d{d/2}$ and multiplying the successive ratios bounds the loss fraction by $2e^{-L^2/d}$ for $1\le L\le d/2$. Taking $L$ a sufficiently large constant times $\sqrt d$ gives the matching state order.

## Changing alphabets without a weight restriction

The [minimum state theorem](../universal/solution_size.md#minimum-state-theorem) also extends to arbitrary nondeterministic machines and a fixed schedule of alphabet sizes $q_1,\ldots,q_d\ge1$. Count distinct words. Assign any nonnegative cost $c_i$ to each live state at depth $i$. Require at least one winning word. Extra losing states give no benefit.

Partition the letters into consecutive nonempty intervals. For each interval $(a,b]$ choose $1\le k_{ab}\le\prod_{i=a+1}^b q_i$, with product of all choices equal to $K$. The minimum cost equals
$$
 \sum_{i=0}^d c_i+\min\sum_{(a,b]}\sum_{a<i<b} c_i.
$$
The minimum ranges over these partitions and choices. Singleton cuts force precisely the factorization and internal charges, regardless of ambiguity. Conversely the first $k_{ab}$ words in mixed-radix order have at most one partially filled prefix block per depth. Using these and the complete blocks gives a deterministic witness within the bound. Thus ambiguity saves no memory for this cardinality objective. Alphabet sizes specify the available choices at each live depth. Moves outside them restart. The construction stores depth in the states themselves.

## Reproduction and physical scope

**The encoding changes which prices reveal a distinction.** The [six-tilt compiler](../tilt/tilt_depth.md) uses each signed direction once per bit. Consequently the ordinary sixteen-state program and the constant-weight twenty-state program both give 53 shortest sixty-tilt words with exactly ten commands in each direction. Direct voxel searches confirm both counts. The original program still has several source weights. The twenty-state lower bound applies to equality of the **source** meter readings. Equal direction counts alone do not impose it under this second encoding.

Run `python -B lab/test_solution_prior.py`. The tests compare all 2,228 nonempty constant-weight binary languages through length five, uncentered cell searches through length eight, and all budgets below $d$ through length twelve. They check the row-eight gap, the spectral estimates numerically through length twelve, and both weighted cost schedules against all 4,095 nonempty languages on alphabet sizes $(2,3,2)$.

For the 53-word example, the [tilt construction](../tilt/tilt_space.md) gives 53 shortest words at 110 tilts in a direct six-direction voxel search. Each uses counts $(30,10,20,10,25,15)$ in order $(+x,-x,+y,-y,+z,-z)$, verified by replaying all 53 spellings. The [translating-piece construction](../universal/round_compiler.md) gives all 53 paths the same additional charges $(10,10,0)$, independently recomputed from shaft boxes. Thus distinguishing these solutions requires observing more than direction counts or total travel. For comparisons that also preserve failed moves see the [checkpoint construction](../tilt/attempt_transfer.md). These counts concern the compiled mathematical models. No physical trial, full Lean verification or minimum part count is claimed.
