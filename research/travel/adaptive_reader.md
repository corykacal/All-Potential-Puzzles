# How far apart should the feelers be?

In [Matchgate](../observation/sensor_bounds.md#matchgate) the referee must decide whether two concealed route numbers agree. Give the referee one movable binary contact. With 16 possible routes, **six presses suffice**. Fix the entire sequence of contact positions in advance and the minimum rises to **30**. Fix the sensor itself to give the same bit whenever a route is sampled and even unlimited presses fail.

There is also a design problem. Put four contacts on one rigid carriage. Give it three presses to learn the outward route and one to check the return. Equal spacing handles at most **29 routes**. Putting the contacts at **0, 1, 2, 6** handles **34**, the most possible with four contacts. Six units is the least span that works.

These are exact worst-case results for the contact rules below. The mechanics are proposed, with no prototype or claim of historical priority.

## A concealed step and a movable comb

Two opaque chambers contain independently set stops $x,y$ in $\{0,\ldots,N-1\}$. Read the first chamber as often as allowed, close it permanently, then read the second. Declare whether $x=y$. Every pair is possible. Neither the referee nor the scorer controls the two stops.

A stop at $x$ lifts all pads with integer addresses $j\le x$. A contact at $j$ reads one bit $[x\ge j]$. A rigid comb has $b\ge1$ contacts with positive integer gaps $g_1,\ldots,g_{b-1}$. Translate it by any integer, then press once to read all contacts in parallel. They give a string of ones followed by zeros, so at most $b+1$ different replies. Addresses outside the useful range $1,\ldots,N-1$ give known constants. There is no rotation, stretching or reading during movement.

For a tabletop trial, use two concealed cards with raised steps. A guide indexes the comb with the contacts lifted. Lower independent followers onto the pads together, read the flags, lift and reset before moving. Provide constant-height margins for overhang. A shutter prevents touching a closed card. A person behind a screen can first imitate these rules. Check all pad addresses and translate the raised carriage blind to test for leakage through drag, end stops, sound or visible overhang. A sliding probe that feels the step while moving answers a different question.

We charge presses. Translation distance, memory and the width of the housing are separate resources. A **preset** reader commits to both lists of positions and their lengths before play. A **feedback** reader can choose positions and when to close each chamber from earlier replies. These are sensing actions. There is no permission to steer a stop, discard a play or change the verdict rule.

## Why the first chamber costs more

At closure, two different outward settings $x,x'$ cannot have the same retained information. Set $y=x$ in both plays. Every future reply can agree while the required verdicts differ. Thus even an active referee needs at least $N$ distinguishable states at the turn, counting any physical register or carriage position used as memory. A fixed passive label repeated at one site needs at least $N$ values. [Independent sites](../observation/sensor_bounds.md#matchgate) can distribute that information across visits.

For $N\ge3$ let $A$ be the minimum worst-case presses to **identify one setting** with feedback. Then the exact total for equality is

$$
A+\delta,\qquad
\delta=\begin{cases}
1 & \text{if some gap is 1},\\
2 & \text{otherwise}.
\end{cases}
$$

For interior $x$ the return must distinguish $x$ from both neighbors. The two required thresholds are $x$ and $x+1$. They fit in one press precisely with a unit gap. Otherwise take two presses. Each endpoint needs only one. To see that early closure cannot improve the worst-case total, prune outward presses giving a single possible response. A deepest branching node then has at least two singleton children. Their union is an interval, since each response cuts the ordered candidates into intervals. At least one child is interior. Its depth is at least $A$. For $N=2$ the total is two, and for $N=1$ it is zero.

With one contact, binary search gives $A=\lceil\log_2 N\rceil$ and a binary tree cannot do better. Preset lists instead need every one of the $N-1$ thresholds in **each** chamber. Missing threshold $j$ makes $j-1$ and $j$ indistinguishable there. The other chamber can always be set to $j$. This proves the opening 16-route comparison. An unrestricted selectable test $[y=x]$ would make the return cost one. A single monotone contact cannot perform that test at an interior setting.

## Exact capacity of any rigid comb

Let $C_t$ be the largest number of consecutive settings identifiable with at most $t$ feedback presses. For a size $c$, let $W_g(c)$ be the largest **sum of consecutive gaps** all individually at most $c$, with the empty sum allowed. Then

$$
C_0=1,\qquad C_{t+1}=2C_t+W_g(C_t).
$$

**Upper bound.** The useful thresholds in the next press form a consecutive portion of the comb. The left and right response intervals each hold at most $C_t$ settings. Between consecutive useful thresholds, the whole gap is one response interval. Each such gap must fit within $C_t$. Their total is at most $W_g(C_t)$.

**Construction.** Choose a maximizing run of gaps. Put exactly $C_t$ settings before its first threshold and $C_t$ at or beyond its last threshold. If the run is empty, use a single threshold. Any adjacent omitted gap exceeds $C_t$, so the rest of the comb lies outside the useful range. Each response interval now admits a $t$-press strategy by translation. Restricting this strategy to a smaller interval still works.

For equal pitch $p$ this means doubling until $C_t\ge p$, then adding $(b-1)p$ to each doubling. With $h=\min(T,\lceil\log_2 p\rceil)$ the exact capacity is

$$
C_T=2^T+(b-1)p(2^{T-h}-1)\le b\,2^T-(b-1).
$$

Pitch one attains the upper bound. For $h=T$ the added term vanishes. Otherwise use $p\le2^h$.

**Preset equal-pitch comparison.** With $T$ presses in a single chamber the exact capacity is

$$
1+bp\lfloor T/p\rfloor+(T\bmod p).
$$

Each press covers up to $b$ consecutive thresholds within one residue class modulo $p$. Covering $m=qbp+r$ consecutive thresholds with $0\le r<bp$ therefore costs $qp+\min(p,r)$ presses. Each class needs $q$ full groups, then one more group in each class touched by the remainder. Grouping separately in each class attains the count. Invert it for the displayed capacity. Preset equality costs twice this covering cost with $m=N-1$.

## Designing the gaps under a span limit

Sorting the gaps puts all those at most $c$ together for every $c$. This can only increase $W_g(c)$. It suffices to design a sorted comb. For at most $b$ contacts and span at most $L$ integer units, the following finite optimization is exact.

Choose nonnegative integers $a_0,\ldots,a_{T-1}$ totaling at most $b-1$. Start with $c_0=1$, $s_{-1}=0$ and compute

$$
s_t=\min(L,s_{t-1}+a_t c_t),\qquad c_{t+1}=2c_t+s_t.
$$

Maximize $c_T$. Here $t$ grows with the number of **remaining** presses in a subproblem. All gaps are installed permanently before play.

For an upper bound, take a sorted physical comb and assign each usable gap to the first $t$ when its length is at most $C_t$. Let $a_t$ count those gaps. The running sum of usable lengths grows by at most $a_t C_t$, capped by $L$. Induction gives $C_t\le c_t$. Conversely install $a_t$ gaps of length $c_t$ per batch, truncating the last positive gap to the remaining span if needed and discarding any excess. Sort them. Every scheduled batch is usable by its assigned step, possibly earlier. Induction now gives $C_t\ge c_t$ for that design.

### A sharp family with one more contact than presses

With $T+1$ contacts and $T$ presses, the optimum over all rigid combs is

$$
D_0=1,\quad D_1=3,\quad D_{t+2}=4D_{t+1}-2D_t.
$$

For $T\ge2$ the least span achieving it is $2D_{T-2}$. One optimal design takes the first $T$ gaps from $1,1,4,14,48,164,\ldots$. The corresponding offsets start $0,1,2,6,20,68,\ldots$.

| Outward presses | Contacts | Best equal pitch | Best rigid comb | Least span for that optimum |
|---:|---:|---:|---:|---:|
| 1 | 2 | 3 | 3 | 1 |
| 2 | 3 | 10 | 10 | 2 |
| 3 | 4 | 29 | 34 | 6 |
| 4 | 5 | 76 | 116 | 20 |
| 5 | 6 | 187 | 396 | 68 |
| 8 | 9 | 2,296 | 15,760 | 2,704 |

**Play the 34-route case.** Suppose $x=8$. Press at thresholds $(14,15,16,20)$, obtaining 0000. The remaining settings are 0 through 13. Press at $(4,5,6,10)$, obtaining 1110 and leaving 6 through 9. Press at $(7,8,9,13)$, obtaining 1100 and identifying 8. In the second chamber press at $(8,9,10,14)$. Accept exactly 1000.

### Proof of optimality

Remove the span limit. Extra gaps strictly help in the batch optimization, so $\sum a_t=T$. Write $e=(1,0)^\top$, $u=(1,1)^\top$, and

$$
M_a=\begin{pmatrix}2+a&1\\a&1\end{pmatrix},\qquad
A=M_1,\qquad c_T=e^\top M_{a_{T-1}}\cdots M_{a_0} e .
$$

These matrices update $(c_t,s_{t-1})^\top$. The all-ones allocation gives $D_t=e^\top A^t e$. The characteristic polynomial of $A$ gives the stated recurrence. Its roots are $\lambda=2+\sqrt2$ and $\mu=2-\sqrt2$. Thus $D_t=(\lambda^{t+1}+\mu^{t+1})/4$.

**Two or more zeros.** In the Euclidean operator norm put $m_i=\|M_i\|$. Directly from $M_i^\top M_i$,

$$
m_0=\sqrt{3+\sqrt5},\quad m_1=\lambda,\quad
m_2=\sqrt{11+\sqrt{117}}.
$$

For $a\ge2$, $M_a=M_2+(a-2)ue^\top$, so $m_a\le m_2+(a-2)\sqrt2\le\lambda(m_2/\lambda)^{a-1}$. The second inequality follows from $(1+z)^k\ge1+kz$ and $m_2(m_2/\lambda-1)>\sqrt2$. If there are $z$ zero batches, exactly $z$ extra gaps occur above one in the positive batches. Submultiplicativity gives

$$
c_T\le\lambda^T(m_0 m_2/\lambda^2)^z.
$$

For $z\ge2$ the factor is at most $0.841$ by the radicals above, below $\lambda/4>0.853$. This cannot reach $D_T$.

**One zero.** There is exactly one double batch. Let $i<j$ be the two exceptional positions, indexed from zero. Put $R_t=e^\top A^t u$, so $R_0=1$, $R_1=4$, with the same recurrence as $D$. Write $\ell=T-1-j$. Expanding the two factors $A\pm ue^\top$, the change from $D_T$ is

$$
\pm(\Delta_i-\Delta_j)-P,\qquad
\Delta_k=D_kR_{T-1-k},\qquad
P=D_iR_{j-i-1}R_\ell>0.
$$

The plus sign puts the double batch first. The recurrence gives

$$
\frac{\Delta_i-\Delta_j}{P}
=\frac{R_{\ell+1}}{R_\ell}-\frac{D_{i+1}}{D_i}.
$$

Indeed $X_{s+d}=R_{d-1}X_{s+1}-2R_{d-2}X_s$ for either sequence, $d\ge1$, with $R_{-1}=0$. The ratios of $R$ decrease from 4 toward $\lambda$ and those of $D$ increase from 3 toward $\lambda$ by the map $r\mapsto4-2/r$. The displayed difference is positive and at most one. Equality requires $i=\ell=0$. Thus only the all-ones allocation and, for $T\ge2$, $(2,1,\ldots,1,0)$ attain the optimum.

**Least span.** To attain the unbounded optimum, each scheduled gap must have its full allowed length. Any strict deficit in the upper-bound induction persists through all later doublings. The final span is $D_T-2c_{T-1}$. The second optimal allocation has larger penultimate capacity $R_{T-1}$, since its first step gives $(4,2)^\top=Au$ and then it uses $A$. Its span is $D_T-2R_{T-1}=2D_{T-2}$ using $D_t=R_t-R_{t-1}$. This proves the claimed physical minimum within the model.

The unequal comb grows in capacity like $(2+\sqrt2)^T$, exceeding every equally spaced design with the same contact count by an exponentially growing factor. It also needs increasing span. The span-limited optimization above is the relevant comparison when the carriage has a fixed width.

## Independent numerical checks

The following exhaustive checks ran in memory. The first two used the actual bit strings from all integer translations with at least one useful threshold. They did not use the capacity formula to decide which moves work.

* For $N=2,\ldots,14$, $b=1,\ldots,4$, $p=1,\ldots,5$, solve all 260 equal-pitch games. Partition remaining candidates by each press, skip uninformative actions, take one plus the worst child cost and minimize. At every outward node also try closing immediately. In the return chamber stop only when **all pairs** have one verdict. Separately enumerate subsets of preset placements by their union of separated neighboring pairs. No discrepancy. Summed optima were 717 for one-chamber identification, 1,181 for feedback equality and 1,153 for one-chamber preset identification.
* Enumerate the 99 ordered gap lists of length zero through four with positive entries summing to at most seven. On 50 settings solve every interval by increasing length using the raw response partitions. The 396 capacities for horizons zero through three summed to 4,125. All matched the run formula. Taking maxima for each contact cap 1 through 5, span cap 0 through 7 and horizon 1 through 3 matched all 120 batch optimizations. Their sum was 1,250.
* Enumerate all 1,830,270 allocations with $\sum a_t=T$ over $1\le T\le12$. Every maximum and least span matched. There were exactly two maximizing allocations for each $T\ge2$. At $T=12$ the maximum was 2,141,504, least span 367,424 and next lower capacity 2,065,408. This last check exercises the optimization after reduction to batches.

## Related experiments

[Cassez and Tripakis](https://arxiv.org/abs/1004.2810) discuss switching sensors during an execution. [Brânzei, Paparas and Recker](https://arxiv.org/abs/2012.00738) study ordered search with queries grouped into rounds. [Hebert and colleagues](https://authors.library.caltech.edu/records/t60xc-s6g82) choose touches to localize an object as evidence accumulates. [Ramharter](https://emis.de/ft/19321) studies extremal continuants under permutations, a related recurrence optimization. The rigid translation constraint, one-way equality test and allocation proof above specify the particular question examined here.

The [formal result for two selectors](../observation/sensors_lean.md#what-the-two-selectors-must-reveal) requires each fixed report to distinguish every route. With feedback, the second chamber uses a different set of thresholds for each recovered first route. For static marking on finite worlds see [sensor synthesis](../observation/sensor_synthesis.md). For a device that changes the hidden configuration each time it is read, see [Crosscheck](../puzzles/tactile.md). The comb proofs require a fixed concealed setting throughout each chamber, exact replies and feedback between presses.
