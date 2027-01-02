# The Seventh Junction

Build a switchboard with four entrances, four exits and two interchangeable middle plates. Three junctions on each bank look sufficient when you test the banks separately. **You need one more junction. It can go on either bank.** This is the shortest possible binary example where minimizing storage at every checkpoint separately gives an impossible specification.

## Build the switchboard

Lay out four columns of counters from left to right. Use four entrances, three left junctions, three right junctions and four exits. Keep one spare junction. Entrances and exits have names 00, 01, 10 and 11 in that order. Junction names are immaterial. Try to realize both tables, with entrances down the side and exits across the top.

| Entrance | Plate 0 | Plate 1 |
|---|---|---|
| 00 | · · · · | ● · ● · |
| 01 | · · · · | · ● · ● |
| 10 | · · ● ● | ● · ● · |
| 11 | · · ● ● | · ● ● ● |

1. Add the spare junction to either bank. Connect counters in consecutive columns with lengths of thread or drawn lines. A crossing makes no connection. Empty space costs nothing.
2. Use one fixed set of links from entrances to the left bank and another from the right bank to exits. Only the links between banks change with the plate. Two pieces of tracing paper can carry the two middle patterns.
3. To test an entrance, mark all its reachable neighbors one column at a time from left to right. Clear the marks after each test. Exactly the filled dots must light on the chosen plate. Any number of routes to a filled dot is allowed. A route to an empty place loses.

Use **17 links** in total. Count each fixed link once and each plate link once, even if both plates connect the same two junctions. No link can be shared by the plates for a discount. For a harder design challenge, require exactly one path to every filled dot and find how many junctions are necessary. Solutions follow below.

This is a tabletop construction and inspection puzzle. All links are visible. Forward traversal is a rule, so undirected physical wires that also permit backtracking would change the problem. A terminal test concerns existence of a path. It does not require an online player to guess a path while future letters are hidden. Reset by removing the middle sheets and clearing the marks. No printed part, electrical isolation, physical drop test or player trial has been verified.

## Why the seventh junction is necessary

Interpret a record as five binary moves $xy\,z\,uv$. Use $xy$ for the entrance, $z$ for the plate, $uv$ for the exit. On plate 0 accept exactly when $x=u=1$. On plate 1 accept when $y=v$ or $x=y=u=1$. There are 13 accepted words.

For any left junction collect the entrances that can reach it. For any right junction collect the exits that can be reached from it. One middle link therefore admits a whole rectangle of entrance and exit pairs. A rectangle touching a forbidden pair can never be installed. Conversely installing all the safe rectangles works if they cover every required dot.

The three sets below play the same role on each bank.

| Name | Ports |
|---|---|
| A | 00, 10 |
| B | 01, 11 |
| C | 10, 11 |

Look at all columns of both plates. Each set of required entrances has to be a union of left junction sets. These columns include A, B and C. The same three sets appear among the rows on the exit side. All the other sets are unions of them. In particular, each cut in isolation needs only three junctions.

**These three sets are forced at width three.** A and B are disjoint. Splitting either into two smaller generators leaves at most one generator for the other, which must then be the whole other set. C needs a proper nonempty part of both, so this is impossible. With A and B present neither contributes to C. The third generator must be C.

Now test the dot at **11 to 10 on plate 1**. A left junction reaching it is B or C. Using B leaks from 01 to 10. Using C with right A leaks from 11 to 00. Using C with right C leaks from 10 to 11. Those are all the possibilities. The other twelve dots can be covered together. There is no safe thirteenth connection on a three-by-three pair of banks.

### A wiring solution

Use A, B and C on the left, costing six fixed links. Give each exit its own right junction, costing four. Connect to the indicated right junctions as follows.

| Plate | A | B | C |
|---|---|---|---|
| 0 | — | — | 10, 11 |
| 1 | 00, 10 | 01, 11 | 10 |

This costs seven further links. To move the spare to the left, transpose the wiring and swap the low bit of every entrance and exit name. This preserves the tables.

**Optimality by finite test.** With the left bank forced, choose four nonempty distinct right supports from the 15 possible sets. Duplicates can be merged, and an empty support can be dropped. Either would contradict the six-junction impossibility. For each of the 1,365 choices, form the twelve possible rectangles and discard unsafe ones separately for each plate. Dynamic programming over them retains the minimum cost for each union and counts the choices attaining it. Add fixed links by summing support sizes. Exactly six support choices work. Each has a unique cheapest wiring of cost 17. There are six solutions per placement of the spare up to renaming the junctions, with port labels fixed.

**Unique paths.** The set of exits at entrance 11 on plate 1 is $B\cup C$. The two forced right junctions share exit 11, so width three there requires a duplicate route. On the left, exit 10 on plate 1 similarly requires $A\cup C$. Thus both banks need four junctions. Giving each port a private junction and each dot its own middle link achieves this. [Mirror light](../observation/memory_search.md) asks for exactly one passing route through a single bank using holes in cards.

## A reversible spatial version

For an idealized track puzzle hold one plate fixed and replace each active link by a reversible rail. A point slider may turn around anywhere. Measure total travel along the rails. At each junction every departure is possible regardless of arrival, as in the [common station model](../universal/universal_realization.md#real-stations-where-a-player-chooses-the-next-road). A latch that remembers the incoming rail would be [additional storage](../universal/universal_interfaces.md#what-to-retain-at-a-station).

The target is existence of a trip within the travel budget. Give every link length between $a$ and $b$, with $0<a\le b$. Exactly the required dots are reachable at cap $3b$ whenever **$3b<5a$**. A required trip needs three full links. Every walk from column one to column four uses an odd number of complete links after erasing partial excursions. A three-link walk has to go forward each time, so every forbidden trip needs at least five links. Free reversals or pauses cannot lower this minimum.

The margin is tight for a single cap chosen before the lengths are known. With every link long, some required trip costs $3b$. With every link short, the forbidden trip on plate 1 from 01 to 10 can use B, entrance 11, C and the private right junction for 10, costing $5a$. This assumes other entrances are passable. Thus for lengths between $1-e$ and $1+e$ the exact uniform guarantee is $e<1/4$. This is a tolerance on travel costs, not a clearance specification.

Exact unit links can coexist in three dimensions for ideal zero-thickness rails. Place all junctions and ports at distinct points in an open ball of diameter less than one. For each link choose a bend on the ellipsoid whose two focal distances to its endpoints sum to one. Avoid collinearity with the endpoints. A new segment meeting any old segment away from its intended endpoint would put the bend in a plane through its starting endpoint and that old segment. In the collinear case any plane containing the common line suffices. Likewise exclude bends that route through another vertex. Finitely many planes cannot exhaust a nondegenerate ellipsoid. Construct all links this way, enabling only the chosen plate's middle links during play. The argument gives no uniform channel thickness or design for an actual junction.

## A criterion for simultaneous memory

Fix a nonempty language $L$ of records of a single length $m$. At each step a layered directed graph reads one letter on one edge. Accept exactly the records with a path from the single source to the single sink. Parallel paths have no extra value. Use only the graph node as memory. No delayed tests, other stored controls, silent moves or backward steps are allowed.

At cut $i$ form the Boolean table $H_i[p,s]=[ps\in L]$ with prefixes of length $i$ and suffixes of length $m-i$. Its Boolean rank $b_i$ is the fewest all-one rectangles covering its ones, allowing overlaps. A state gives one such rectangle by splicing every prefix reaching it to every suffix leaving it. This proves the lower bound. At any one cut it can be attained by routing prefixes into their rectangles and suffixes out through private paths if necessary.

Here is a simultaneous test. At cut $i$ choose a collection $D_i$ of nonempty sets of suffixes. Require $D_0=\{L\}$ and $D_m=\{\{\epsilon\}\}$. For every $S\in D_i$ and every letter $a$, require

$$
\{t:at\in S\}\text{ to be a union of members of }D_{i+1}.
$$

The empty union is allowed. Width bounds $w_i$ are achievable exactly when such collections exist with $|D_i|\le w_i$. Read the right languages of the states for necessity. For sufficiency make each member a state, and install edges labeled $a$ to the members forming the required union. Backward induction gives exactly its prescribed language. Taking $w_i=b_i$ tests simultaneous optimality.

One useful sufficient condition uses actual rows of $H_i$, viewed as sets. Keep each distinct nonempty row that is not a union of strictly smaller rows. These rows generate all rows by induction on size. Their derivatives are actual rows at the next cut, so the collections work together. If their number equals $b_i$ everywhere, the lower bounds are simultaneous. This covers any language with every $b_i\le2$. In that case the nonempty rows lie among two generators and their union. At most two actual rows can be essential. Likewise whenever there are at most three nonempty rows, the essential count equals the rank.

### Why five binary moves are necessary

On a binary alphabet the first internal cut has at most two distinct nonempty rows, and the last has at most two distinct nonempty columns. These boundaries can always be made optimal without changing interior widths. Merge first letters with identical continuation sets by picking one representative and copying its outgoing choices. Drop dead letters. Use the reversed construction at the end. The count of distinct nonempty possibilities on either end equals its rank, since two different nonempty rows cannot have rank one. For lengths at most four this leaves at most one interior cut to optimize. The cases of one or two letters are immediate from the single-cut argument.

For length five only cuts two and three can conflict. For the displayed instance the isolated ranks including endpoints are $(1,2,3,3,2,1)$. The realizable minimal central pairs are $(3,4)$ and $(4,3)$, so the least total is 13 states including endpoints. A three-stage version reads the entrance as one symbol, then the plate, then the exit. It gives the shortest possible separation if four-valued symbols are allowed.

### An arbitrarily large gap

Let $k$ distinct binary tags have a common positive length. Accept exactly records $twt$ where both tags agree and $w$ comes from the displayed 13 words. At both central cuts different tags give separate diagonal blocks. No useful junction can mix tags since splicing the wrong suffix would accept mismatched tags. Thus the two cut ranks are $3k$ each. Each tag separately needs a central pair totaling at least seven. The minimum total across the two cuts is **$7k$**, and the minimum peak width over the whole construction is **$\lceil7k/2\rceil$**. Give half the copies the spare on the left and the others the spare on the right, rounding as necessary. Read and check tags on private paths of width at most $k$. The other two cuts inside the word cost at most $2k$ each. This construction meets both bounds.

## Census of all five-bit tables

Among the $2^{32}$ binary languages of length five, **205,056** fail simultaneous attainment. The empty language is counted as trivially feasible at internal cuts. The first failures have **13 words**. All **1,152** labeled minimum examples come from the displayed one by permuting entrances, permuting exits, swapping sheets and interchanging banks with transposition. Under these operations there are 107 classes of failures at all sizes combined. Permuting ports may change what individual bit names mean. The boundary argument above makes this legitimate for classifying the existence of a conflict.

The [checker](../../lab/test_memory_cuts.py) reduces the search as follows.

1. If the essential row count at cut two equals its rank, use those rows as left states. Their one-letter derivatives are actual rows at cut three, hence unions of any minimum suffix basis there. This realizes both bounds. The same holds when the essential column count at cut three equals its rank, by reversal. A failure therefore requires rank three and four distinct essential rows on the left and the reversed condition on the right. Rank four can simply keep all four rows.
2. Assign to the four rows the nonempty subsets of three generators that represent them. These four subsets must themselves be essential. Any union identity among them would induce one among the rows. There are only $\binom74=35$ choices before relabeling. The surviving possibilities reduce to **two** templates up to generator and port permutations. A repeated pair of identical sheets cannot cause failure since one ordinary rectangle cover can be used on both sides with a diagonal matching.
3. For each pair of templates, enumerate sheets whose column supports are unions of the left generators and whose row supports are unions of the right generators. Pair distinct sheets and test essentiality. Retry **all** three-set bases on both sides. A conflict remains only if no pair covers both sheets by safe products.
4. Expand the surviving examples into relabeling classes. Count the distinct ordered tables once per class, accounting for the two orders of distinct sheets. The normal run checks the stated instance. The full run computes the census.

~~~powershell
py -3 -B lab/test_memory_cuts.py
py -3 -B lab/test_memory_cuts.py --full
~~~

## A different pitfall in bitmap minimization

The use of bicliques and union bases as lower bounds has precedent in [Myers, Milius and Urbat, Section 4](https://www8.cs.fau.de/ext/milius/publications/files/mmu-fossacs2021.pdf#page=11). For fixed-length languages, [Duarte, Moreira, Prigioniero and Reis, Algorithm 1.3](https://arxiv.org/pdf/2404.11746#page=10) and [their bitmap construction, Section 5](https://www.dcc.fc.up.pt/~nam/resources/publica/flan16A.pdf#page=11) describe an additional restriction. With $i$ letters remaining, candidate states have one child per letter. Each nonempty child must itself occur among the aligned bitmap factors $B_{i-1}$ of the language. See also [the displayed candidate restriction on page 63](https://arxiv.org/pdf/2409.06970#page=5). In set notation those factors are the nonempty actual residuals. The thirteen-word example addresses unrestricted cut minima. It does not by itself settle that restricted construction.

**A separate six-word test.** Use only plate 0. In entrance order the four rows of exit sets are

$$
\{01\},\quad \{10\},\quad \{00,01\},\quad \{00,10\}.
$$

At each central cut a three-state implementation assigns one state to each possible exit 00, 01 or 10. At the first bank guess any allowed exit for the entrance, at the second carry that guess across plate 0, then check the two exit bits. There are no links on plate 1. Three are necessary at each cut because two generators can make only three different nonempty unions. With both endpoints the widths are $(1,2,3,3,2,1)$.

Under the displayed restriction, a candidate with three letters remaining and any useful support must have empty child on plate 1. Its plate 0 child can be only one of the four actual exit sets above. None is a union of the others. Consequently that bank requires four states. The restricted widths are $(1,2,4,3,2,1)$, one more in total. The missing child is the set $\{00\}$, a perfectly valid state at the next bank even though no actual entrance has just that exit. The checker computes the restricted widths directly from aligned factors.

This is a counterexample to total minimality under that literal candidate domain. It leaves language acceptance by the restricted construction intact. Allowing unions of the chosen next states avoids this particular exclusion, but the switchboard shows why choosing independent unrestricted minima still fails. The simultaneous derivative condition addresses both points. No historical priority or consequence for unrelated complexity bounds is claimed.
