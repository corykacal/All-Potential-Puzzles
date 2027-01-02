# Spending stations to lower an integer score cap

Three answers fit on a board with **three stations, four rows and a cap of three**. Lower the cap to two and the same answers need **four stations and five rows**. This is the smallest possible station count at which extra copies can buy a lower cap.

The construction scales. For one family we determine the least integer cap at each station count and the leading term of the minimum row count at each fixed cap. A second example shows what changes when the player must also recover the original scores.

Use the [spine model](spine.md#what-counts-as-an-implementation). Each row has one designated forward direction and a positive integer price charged in either direction. Stop on first reaching the finish. Every affordable finish must be forward and encode a distinct correct edge record. Every correct record needs a physical encoding. We can discard unused rows. A player may choose between copies of a row with the same source ID. We will state when that freedom matters. See [price tolerance](../travel/price_tolerance.md) for a different question about perturbing the prices.

## A three-station experiment

Take two entrances $E_0,E_1$ from $s$ to $u$, priced 0 and 1 in the source. Take two exits $F_0,F_1$ from $u$ to $t$, priced 1 and 0. With source budget 1 the answers are $E_0F_0,E_0F_1,E_1F_1$. The missing pair is $E_1F_0$.

* **One middle station.** Charge 1 and 2 for the entrances, 2 and 1 for the exits. Cap 3 accepts exactly the three answers. Any reversal requires returning to the start before finishing and costs at least four in total.
* **Two middle stations.** Send $E_0$ to a copy with both exits and $E_1$ to a copy with only $F_1$. All prices are 1. Use cap 2.

At cap 2 both rows of every answer must cost 1. A single middle station would therefore accept the missing pair. At least one of the four source rows must be copied, since keeping every row unique forces all three pairs through the same middle station. A two-station spine can contain only single-edge answers, achievable directly at cap 1. Thus the first tradeoff is already minimal in station count.

For a tangible comparison, [Channel](../../maker/channel.js) with a 6 mm ball gives the following nominal assemblies. The prices go on a separate scorecard. Use one physical row per listed connection, including parallel connections.

| Stations | Rows | Cap | Width × depth × height, mm |
|---:|---:|---:|---|
| 3 | 4 | 3 | 38.2 × 58.2 × 19.6 |
| 4 | 5 | 2 | 48.2 × 68.2 × 19.6 |

The geometry and the decoded port endpoints were checked in memory. The generator's ordinary play mode counts crossings. Applying these prices requires the specified reader. No physical prototype was measured.

## Exact station and cap law

For $k\ge1$, use $k$ entrances of source weight $i$ and $k$ exits of source weight $k-1-j$, with $0\le i,j<k$. At budget $k-1$ the desired pairs are exactly $i\le j$. Every live physical route uses one middle station. There are no other source labels on the interior of any answer.

**Theorem.** With at most $d\ge1$ middle stations, put $r=\lceil k/d\rceil$. The least integer cap is

$$
C_{\min}=r+\lceil r/2\rceil .
$$

Equivalently, with cap $C\ge2$ put $R=\lfloor 2C/3\rfloor$. The minimum total station count is $2+\lceil k/R\rceil$.

**Why the factor of three halves appears.** At a live middle station let $a_1<\cdots<a_m$ be its distinct entrance prices. A live exit of price $b$ pairs with an entrance priced $a_m$. Then $a_1+b\le C-m+1$. Going out and back on the cheapest entrance, then completing this cheap pair, must overspend. Hence $2a_1\ge m$ and $C\ge a_m+1\ge m+\lceil m/2\rceil$. This argument counts even an immediate reversal on the very same row.

Two diagonal pairs $(i,i),(j,j)$ with $i<j$ at this station require strictly increasing entrance prices. Otherwise $(j,i)$ would also fit. A station therefore covers at most $R$ diagonal pairs. There are $k$ of them.

**Construction.** Partition the entrance indices into consecutive blocks of size at most $r$, one station per block. At a block beginning at index $l$, let $h=\lceil r/2\rceil$. Give entrance $i$ in that block price $h+i-l$. Include all exits $j\ge l$ at price $r-\min(j-l,r-1)$. With cap $h+r$, a pair is affordable precisely when $i\le j$. Every entrance has one destination. An unwanted reversal pays at least $2h$ before starting again, then at least $h+1$ to finish. This exceeds the cap. Raising the cap and every exit price by the same integer preserves the test.

## How many physical rows does a low cap require?

Let $N=k+1$, $R=\lfloor 2C/3\rfloor$ and $z=1+\sqrt R$. Even allowing unlimited stations, every board needs at least

$$
N\log_z N
$$

rows. A board using the **minimum number of stations** needs at most $N\log_z N+2N$ rows. In particular, for a fixed integer cap the leading coefficient is exact. Without a cap constraint one station in the middle and $2k$ rows suffice.

### Lower bound by disjoint intervals

Rewrite a desired pair as $x=i,\ y=j+1$. Now the answers are all strict comparisons $0\le x<y<N$. At one station order the $m\le R$ distinct entrance prices as above. For each symbol $x$ define two integers.

* $a_x$ is the rank of its entrance, starting at 1. Use $m+1$ if absent.
* $b_x$ is how many price levels its exit can afford. Use 0 if absent.

Two copies of the same entrance at the same station could not both be live. An exit affordable with the more expensive copy would give two submissions for the same answer. The same applies to exits. A self-comparison must fail, so $b_x<a_x$. Give $x$ the nonempty interval of integers $[b_x,a_x-1]$ in $0,\ldots,m$.

Take the Cartesian product of each symbol's intervals over all stations. These $N$ boxes are disjoint. Whenever $x<y$, some station implements that answer, forcing $a_x\le b_y$ and separating their intervals.

At each station place probability at least $1/z$ on each endpoint and at least $1/z^2$ on each interior point. This fits since $2/z+(R-1)/z^2=1$. A symbol with no row there uses the entire interval. One incident row retains an endpoint and two retain at least one point. With independent coordinates, a symbol appearing on $l_x$ rows has box probability at least $z^{-l_x}$. Thus $\sum_x z^{-l_x}\le1$. The arithmetic and geometric mean inequality gives $\sum_x l_x\ge N\log_z N$. Each physical row was counted once.

### A tree that nearly attains the bound

Use an ordered tree with $N$ leaves in symbol order. Each internal node is one middle station, independent of its depth. The ball never travels down the tree. Instead, two symbols meet at the one node where they separate into different children.

At a node with $2\le f\le R+1$ children numbered $0,\ldots,f-1$, put $H=\lceil R/2\rceil$.

* Each symbol under child $j<f-1$ gets an entrance at price $H+j$.
* Each symbol under child $j>0$ gets an exit at price $C-H-j+1$.

A pair fits exactly when the entrance child is strictly earlier than the exit child. The lowest common ancestor gives the unique encoding. No symbol at the extreme left needs an exit, and none at the extreme right needs an entrance. The least entrance price is at least $H$, the least exit at least $C-H-R+1$. A round trip before finishing therefore exceeds the cap.

Count one unit of leaf cost for choosing either extreme child and two for an interior child. A leaf's cost is its number of incident physical rows. Repeatedly split a least-cost leaf into $R+1$ children, using a smaller final split if necessary to stop at $N$. This uses exactly $\lceil(N-1)/R\rceil$ stations in the middle. Leaf costs always differ by at most two. Before the last split the sum of $z^{-\mathrm{cost}}$ over leaves is 1 by the same probability identity. The cheapest leaf then costs at most $\log_z N$. After splitting it the maximum cost is at most two more, proving the upper bound.

### Exact count at cap two

Here $R=1$. The physical problem becomes a partition of the strict triangular matrix into rectangles. The classic depth-two rectifier bound applies, as in [Chistikov, Iván, Lubiw and Shallit, §5, Corollary 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol066-stacs2017/LIPIcs.STACS.2017.23/LIPIcs.STACS.2017.23.pdf#page=8). With $q=\lfloor\log_2 N\rfloor$ the exact row minimum is

$$
N(q+2)-2^{q+1}.
$$

Indeed $2^{-l}\ge 2^{-q}-(l-q)2^{-q-1}$ for integer $l$ by convexity between consecutive integer arguments. Summing and using the box bound gives the formula. The binary tree attains it with depths $q,q+1$ and disjoint rectangles, so it also respects the bijection requirement.

For $k=7$ this gives 24 rows and nine stations. Requiring a unique physical row for each entrance at the start would need 35 rows at cap two. Each entrance would need its own middle station because all seven allowed exit sets differ. The tree saves rows by allowing an entrance choice to depend on the intended exit. That changes what the player must know at the first move.

## If source scores must be preserved

Suppose every submission must also cost its source weight plus a common integer offset. In this stricter model the smallest spine showing a cap saving has **four** stations.

Use unit source weights, budget 3 and the five edges $s\to u,\ u\to v,\ v\to t,\ s\to v,\ u\to t$ in that order. The successful words have lengths 3, 2 and 2.

| Stations | Rows | Cap | Construction |
|---:|---:|---:|---|
| 4 | 5 | 4 | Charge $1,2,1,2,2$ in the displayed order. The common offset is 1. |
| 5 | 6 | 3 | Split $v$ according to its incoming edge and give each copy its own exit. Charge 1 everywhere. |

At cap 3 the long word forces zero offset. Both short words must therefore also use unit rows. With one copy per label the bad walk $s\to v\leftarrow u\to t$ now qualifies. Avoiding it requires splitting $u$ or $v$ and duplicating an incident row. In the split construction every reverse walk to the finish takes at least four steps. For the compact construction, [the single-reversal test](../travel/price_limits.md#3-when-one-backward-traversal-is-enough) verifies cap 4. The two layouts measure 48.2 × 68.2 mm and 58.2 × 78.2 mm in the same nominal kit.

**Minimality.** A spine of length at most three permits only direct answers and two-edge answers with one common interior label, possibly $s$ again. Assume some two-edge answer exists. Given any realization with offset $D$, reduce its cap to $C\le B+D$ if needed. Let $P$ be the least successful physical total. Every first row of a two-edge answer costs at least $Q=\lfloor(C-P)/2\rfloor+1$, since using it out and back before the cheapest answer must fail.

Let $x$ be the smallest source entrance weight used on a two-edge answer. On one shared middle station price an entrance of weight $w$ at $Q+w-x$ and an exit of weight $v$ at $D+x+v-Q$. Each exit is positive because it can follow the cheapest source entrance on a successful answer. There the original physical first row costs at least $Q$ and its exit at least 1. Give direct answers their original total. The prices add to source weight plus $D$, over-budget combinations fail and every reversal incurs a round trip costing at least $2Q$ before restarting. Extra stations cannot lower the cap here.

## Independent checks

For $k=1,\ldots,4$ and caps from 2 through the single-station optimum, an in-memory search checked every local price profile. To reproduce it, guess the minimum entrance price $A$ from 1 through $C-1$. At one station enumerate each entrance as absent or priced $A,\ldots,C-1$, each exit as absent or priced $1,\ldots,C-1$. Form its mask of affordable pairs. Reject forbidden pairs and any pair of cost at most $C-2A$. Store the cheapest row count per nonempty mask. Cover the desired mask disjointly by choosing a mask containing the first remaining pair, subtracting it and recursing with one fewer station. Minimize over $A$. This covers all live boards because every reverse finish includes a return to the start.

For $k=4$ the minimum rows at caps 2 through 6 were **12, 10, 10, 9, 8**. The [spine solver](../../lab/spine.py) gave three stations and $2k$ rows at all four tested source sizes. The [price checker](../../lab/prices.py) matched the single-station cap and the two score-preserving examples. Explicit walk enumeration checked all consecutive-block constructions through $k=17$. The tree test checked 2,112 combinations with $1\le k\le64$ and $2\le C\le34$ for the station bound, row bound, unique accepted comparisons and reversal margin.
