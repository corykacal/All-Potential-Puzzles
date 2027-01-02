# Switchyard

Five entrances, six exits and a choice between two kinds of motion. Both standard counts say four docks might suffice. **Five are necessary.** A single preconnected socket forces a unique solution using 28 wires. This is the smallest binary table on which both counts fall short.

## Wire the five docks

Draw the following challenge card. Each trip from a letter to a number must pass through **exactly one** dock. The dot and circle are the two required signals.

~~~text
      1 2 3   4 5 6
 A    ● · ·   · ● ●
 B    · ● ·   ● · ●
 C    · · ●   ● ● ·
 D    · · ·   ● ● ●
 E    · · ·   · · ·
~~~

Prepare five small cards with two banks of empty sockets. A socket can be a blank square on paper. Use these capacities.

| Cards | Letter sockets | Number sockets |
|---|---:|---:|
| 1 | 2 | 4 |
| 2 | 3 | 2 |
| 2 | 5 | 1 |

1. Put A into a letter socket on the two-letter card. Fill all remaining sockets. No label repeats on the same card. One socket is one wire.
2. Each card must choose a side. Put a signal on **each socket of that side alone**. The other side carries no signals. A trip reads the signal at its one marked socket.
3. Try each letter with each number. They must occur together on exactly one card and give the required signal. No missing or duplicate trips. Reset by clearing everything but the given A.

The cards can be freely reordered. Count solutions by the groups of letters and numbers, ignoring socket order and which side labels a uniform card. For a design challenge remove all capacities and clues. Use the fewest possible cards, then the fewest wires. The construction is related to [The Seventh Junction](memory_cuts.md) but has a different acceptance rule. All pairs here must pass exactly once and carry a type.

## What the two quick tests miss

Write $X$ for the binary table with a 1 at each filled circle. A card on row set $R$ and column set $C$ handles the entire rectangle $R\times C$. It can do so precisely when each row is constant within the rectangle, or each column is constant within it. Let $p(X)$ be the minimum number of such rectangles partitioning the whole table. Sets of rows and columns need not be consecutive.

The [dock theorem](dock_rank.md#the-factorization-at-a-station) identifies this number with the least number of actual point landings for connected optimal motion spaces of two fixed types distinguished by different positive multiplicative weights, at constant cost with unrestricted splicing and one dock per optimum. Each nonempty weighted rectangle has rank one. Conversely the signal side can carry the variable motion type. Below we also give a construction keeping both arms equally long and their visible statistics matched.

Two lower bounds are easy to try.

* **Weight rank.** Put one positive weight on all dots and a different positive weight on all filled circles. Extend each weighted card by zeros elsewhere. Summing these rank-one matrices gives the weighted table. Its ordinary rank is a lower bound.
* **Incompatible marks.** Mark cells so no two can use one card. For marks $(i,j)$ and $(r,s)$ this requires $X_{ij}+X_{rs}\ne X_{is}+X_{rj}$. Indeed equality is equivalent to a zero weighted two-by-two determinant. For two binary types equality gives an allowable rectangle. Thus the largest such set is another lower bound.

On the challenge both bounds are four. The following family gives a hand proof and shows why neither test can be trusted even when they agree.

### A family with one missing dock

Use $n\ge3$ primary rows, a row D and a row E. A column has a half $h\in\{0,1\}$ and an index $j$ from 1 to $n$. Row D shows $h$, row E always shows 0, and primary row $i$ shows $h$ except when $i=j$, where it shows the opposite. Thus the primary part is $[I\mid J-I]$, where $J$ is all ones. The game takes $n=3$.

**Rank.** For weights $t,t+1$ with $t>0$, write $W_i$ for a weighted row. Then

$$
\sum_{i=1}^n W_i=(n-2)W_D+(2+1/t)W_E.
$$

The constant row E and the two-valued row D are independent. The $n$ differences $W_i-W_D$ restrict to the identity on the first half, and their sum lies in the span of D and E. A combination of the differences constant on each half must use equal coefficients. Thus the rank is exactly $n+1$. Scaling and exchanging the halves, or the same calculation with nonzero negative $t$, gives the same rank for either ordering of the positive weights.

**Marks.** Mark the first identity diagonal and any second-half cell of D. This gives $n+1$. For $n+2$ each row must have a mark. Suppose E marks column $(0,1)$. We can rename the indices and interchange halves, which complements every nonconstant row and preserves the incompatibility tests. Every other mark must differ from its row's value at $(0,1)$. Thus primary row 1 marks a zero, the other primary rows mark ones, and D marks $(1,a)$.

For any primary row $i\ne1,a$, its entry in D's column is 1. Incompatibility with D requires its mark to be in the first half, necessarily at $(0,i)$. If $a=1$, comparing D to row 1 forces row 1 to mark the first half as well. All those columns are taken. If $a\ne1$, that same comparison forces row 1 to mark $(1,1)$. Pick $i\ne1,a$. The crossed entries between row 1 and row $i$ are 0 and 1, the same sum as the marks. Both cases fail.

**Partition.** Suppose $n+1$ cards suffice. For each $t>0$ their extended rank-one matrices sum to a matrix of rank $n+1$. Every card's column space is contained in the column space of that sum. Indeed the $n+1$ generating column vectors together must span the latter, which already has dimension $n+1$. So the displayed row relation holds on every card separately, at every $t$.

Take a column used on a card. Let $r$ count its selected primary rows and $s$ count the ones among them. Let $d,e$ be the indicators of including D and E. Comparing the coefficient of $t$ and the constant term gives

$$
r=(n-2)d+2e,\qquad s=(n-2)dh+e.
$$

* A card with both D and E takes every row. It can use only one column, since all columns differ and each contains both signals.
* A card with E alone of these two takes two primary rows, with exactly one 1 between them. Since E always shows 0, the columns have mixed signals. Therefore every selected row must remain constant. The row showing 1 fixes the index in the first half and the row showing 0 among the two fixes it in the second half. This permits at most two columns.
* A card taking D without E has $n-2$ primary rows all matching D. The column index must be one of the two omitted primary rows. This permits at most four columns.

Covering E's $2n$ cells needs at least $n$ cards. If all $n+1$ cards take E, the only ones covering D take one column apiece, too few. Otherwise exactly $n$ cards take E and must each cover two columns, leaving one card for all of D, also impossible. One card per row proves **$p=n+2$**.

## The unique 28-wire solution

| Letters | Numbers | Signal side | Filled sockets |
|---|---|---|---|
| AD | 2356 | Numbers | 56 |
| BCE | 35 | Letters | C |
| BCE | 26 | Letters | B |
| ABCDE | 1 | Letters | A |
| ABCDE | 4 | Letters | BCD |

With five cards of unrestricted capacities there are only eight partitions. Three use 28 wires, four use 31 and one uses 35. The 28-wire ones have the stated socket sizes. Requiring A on the two-letter card leaves just the layout above.

To count, partition the five row labels independently at each column. For each block of rows record its set of labels and its signal pattern. Use a single common pattern code for both uniform signals. Blocks with the same code and same labels can always share one card. Uniform blocks read the signal from their column. Mixed blocks require the identical row coloring on every column they handle. In a minimum partition two cards with the same code and labels must have been merged, since their column sets are disjoint. Hence retaining the column choices and using at most five different keys counts the layouts exactly.

## A machine with the same clocks on every route

Use the two [eight-number gates](dock_rank.md#eight-numbers-with-equal-homology) with ordinary type $O$ and pinched type $P$. Their integral homology agrees. Over the two-element field the dimension $q$ of degree-two cohomology modulo products of degree-one classes is respectively zero and one. It adds under connected products. The two trip types here are $O\times O$ and $O\times P$, with weights $2^q$ equal to 1 and 2. Exchanging the two factors preserves the type.

Give every entrance and exit a disjoint bank of eight numbered switches. Every card has one common fully registered dock switch. A wire is one private [gate chamber](../universal/universal_realization.md#real-stations-where-a-player-chooses-the-next-road) from a singleton dock to an eight-switch bank. Choose the pinched gate for a filled socket and the ordinary gate for every other socket, including unmarked ones. Run the incoming chamber backwards and the outgoing one forwards. Let chambers meet only at complete stations. The reason for retaining the same ordinary gate on the unmarked arm is that the signal can now come from either bank with identical travel and timing laws.

Each chamber needs eight numbered changes, one dock change and both edges of its private pulse. Each direct transfer therefore takes 22 flips. A detour needs at least four chambers. There is one winning dock per pair. By the point-gluing formula its optimal space is the product of the two leg spaces. Both types have the same integral homology by the product formula with free homology groups. The product invariant distinguishes them and forces at least five actual docks for this table. A machine with only ordinary sockets can realize the corresponding uniform table at one dock.

The two leg order counts are 86,400 each, hence **7,464,960,000 shortest words per pair**. Reverse the timing slots of the incoming arm and translate the outgoing slots by 11. Each gate has identical histograms for the pulse and any two watched numbers across its two types. The independent leg histograms multiply. The observation hides dock and chamber identities and keeps actions by role. It even permits a different watched pair in each bank. Inspection of actual sockets, or probing triples, gives extra information.

The [checker](../../lab/test_dock_partitions.py) builds the specified solution as 8,528 registered states and 32,760 undirected flips, and searches all thirty trips. It checks the leg statistics and cohomology invariant separately. The continuous statement uses the cited ideal point-gluing model. Loose cards enforce the tabletop rule by inspection. No automatic physical interlock, printed fit, drop test or player trial is claimed.

## Exhaustive test through five labels on one side

**Finite classification.** For a nonempty binary table with at most five rows or at most five columns, take the maximum of the ordinary rank with weights 1 and 2 and the number of incompatible marks. This maximum equals the dock number except for Switchyard, its complement, and their copies under transposition, relabeling and repeating rows or columns. On all those exceptions the rank remains four even if the two positive weights are chosen freely. In particular no smaller array defeats both tests.

Delete identical rows and columns, which preserves the tests and optimum by restriction and duplication. Orient the reduced table with $n$ rows on its smaller side. One row is trivial. There are at most $2^n$ distinct columns. Full rank or $n$ marks already matches the row construction.

For the remaining cases the weighted columns are contained in a hyperplane spanned by $n-1$ independent vectors from $\{1,2\}^n$. Extend a basis by cube vectors if necessary. They span the whole space since their differences include the unit vectors. Enumerate every such hyperplane, keep its cube points, and take all subsets with at least $n$ columns and distinct rows. Elimination modulo 251 is exact for this search. In a square minor of order $s\le5$ subtract the first column from all the others. The column norm product is at most $2s^{s/2}<251$, so a nonzero determinant cannot vanish modulo 251.

Sort the columns and quotient by row permutations. The mark search permits skipping any row. For the partition test keep the set of block keys already available. Pick a column without a feasible division using these keys, and branch over all its set partitions that stay under the cap. The cap is the larger of the two tests.

| Smaller side | Deficient column sets with distinct rows | Up to row permutations | Failures |
|---|---:|---:|---:|
| 2 or 3 | 0 | 0 | 0 |
| 4 | 96 | 11 | 0 |
| 5 | 59,570 | 815 | 2 |

Run the game and gate checks, then the complete classification, from the project root.

~~~powershell
py -3 -B lab/test_dock_partitions.py
py -3 -B lab/test_dock_partitions.py --full
~~~

## An exact growing gap

Put $k$ copies of this six-by-six block on a diagonal and fill everything else with zeros.

~~~text
001001
010010
011110
100010
101101
110101
~~~

**Six docks per block.** The 1-cells of each legal card are themselves a rectangle, possibly empty. Such a rectangle cannot cover ones in two diagonal blocks. In a single block $X$, direct elimination gives rank five. The left null vector is $(1,-2,1,1,-2,1)$ and the right null vector is $(1,1,1,-1,-1,-1)$. If five all-one rectangles partition the ones, each extended matrix must inherit both relations by the same dimension argument used above, applied also to the transpose. Every column contains three ones on left coefficients $1,1,-2$. Only the full triple can survive in a nonempty rectangle column. All triples are different so this rectangle takes just one column, contradicting the right relation. Thus $p=6k$ by the row construction.

**Weight rank $5k$.** The unweighted block diagonal has rank $5k$. Its column space contains the all-ones vector by the left relation. Adding a constant matrix cannot increase the rank. For weights 1 and 2 the rank stays $5k$. Every column sums to three before adding the constant matrix. A kernel vector after addition must still sum to zero by summing all equations, hence was already in the old kernel. The same argument works for any distinct positive weights, since the new column sum is still positive.

**Exactly $5k$ incompatible marks.** In each block use positive marks at $(1,3),(2,2),(3,4),(4,1),(6,6)$. They work together across blocks. The checker excludes six internal marks by trying every permutation. Among all internal marks at most one block can have a zero mark, since two such marks in different blocks would span four zeros.

Each off-block mark points from its row block to its column block. There is at most one leaving and at most one arriving at any block, since two sharing a source or destination span four zeros. Consider a block with only positive internal marks. An outgoing mark excludes all columns with a 1 in its source row from internal marking. Otherwise the crossed entries would sum to one, the same as the two marks. Every row has at least two ones, leaving at most four internal marks. An incoming mark similarly excludes three rows, leaving at most three marks. Thus the shortfall from five covers the number of incident arrows, even with both an arrival and a departure. Every arrow has at least one endpoint outside the possible exceptional block. The total is at most $5k$.

## Why neither bound gives a polynomial estimate

There is a stronger consequence of existing communication-complexity work. Each card partitions its own cells into at most one rectangle of each color. Therefore the dock count bounds from above the binary partition ranks of both color classes, hence also their Boolean cover ranks.

[Haviv and Parnas, Theorem 1.1](https://arxiv.org/pdf/2203.13073#page=3) give infinitely many parameters $k$ with a regular binary matrix $M$ of binary partition rank $k$ whose complement has Boolean cover rank $k^{\widetilde\Omega(\log k)}$. Applied to the dock problem, this lower bound grows faster than every fixed polynomial in $k$. Yet every two-weight rank is at most $k+1$, since $M$ is a sum of $k$ rank-one matrices and the constant matrix adds at most one.

Separate marked cells by color. Each group is a [fooling set](https://arxiv.org/abs/1208.2920) for its own color matrix. On the marked rows and columns, reordered to put marks on the diagonal, the entrywise product with the transpose is the identity. Expanding the two rank decompositions gives at most the square of the rank in outer products. Thus there are at most $k^2+(k+1)^2$ marks altogether. Even the two lower bounds combined cannot give a polynomial upper bound on required docks. This asymptotic inference uses the published existence theorem. The small printable-on-paper challenge and finite counts above are separate calculations.
