# Crown Key

Eight loose washers sit around a dial. Gather them into one tower under the home mark in **22 actions**. You may turn the key either way. Can a ratchet that blocks half the turns make the job harder?

## Set the table

Draw eight bays clockwise from 0 at the top. Put one washer in each. Pivot a three-pointed paper key in the middle. The long pointer selects a pile. Its two shorter wings point three bays to either side. Keep all three tips just inside the bays so they sweep clear of the washers.

~~~text
                 0
             7   ↑   1
           6     •     2
             5 ↙   ↘ 3
                 4
~~~

1. Aim the pointer anywhere for free, once.
2. **Click** one bay clockwise or anticlockwise. Or **tip** the entire selected pile onto the pile at either wing. The key stays put during a tip. An empty pickup does nothing. Each click or tip costs one.
3. Finish with all eight washers at 0 and the pointer at 0. To reset, deal one washer to each bay.

For a second challenge, write down a program. A friend can quietly skip **one** tip anywhere. Can you still win in **29 actions**? Score all attempts, even when nothing moves. No corrections during playback.

### Solutions

Use $<$ for an anticlockwise click, $>$ for clockwise. L tips three bays anticlockwise and R tips three clockwise. Start at 7 for both.

~~~text
Ordinary    L <<< L << R < L <<< L < R << L <<<
One miss   RL <<< LL << RR < LL <<< LL < RR << LL <<<
~~~

The ordinary transfers are $7\to4,\ 4\to1,\ 2\to5,\ 1\to6,\ 6\to3,\ 5\to0,\ 3\to0$. In the second program the opening washer might land on **either** 2 or 4. Both will be swept home. Skip both opening tips and it stays at 7.

## Optimal turns

Take $n\ge3$ sites modulo $n$ with home 0 and wing span $0<d<n/2$ an integer. Allow up to $h-1$ silently omitted tips in total, $h\ge1$. A program specifies the free initial placement and every single click and wing choice. Reflections count separately.

**Theorem.** Gathering is possible exactly when $\gcd(n,d)=1$. Every shortest reliable program uses

$$d(n-d)\text{ clicks},\qquad h(n-1)\text{ tips}.$$

There are exactly $2^{h+1}$ such programs. Every one turns in a single direction. A clockwise ratchet preserves the optimum and halves the count. With that ratchet, retaining only R costs $d(n-1)$ clicks, retaining only L costs $(n-d)(n-1)$ clicks. Either single wing gives one optimal program with the same tip count. For the eight bays at span three the click costs are 15, 21 and 35.

### Why a long detour cannot help

Transfers preserve site residues modulo $\gcd(n,d)$. Assume the gcd is one, so the contacts form a single cycle in **span order** $0,d,2d,\ldots$. A successful run without omissions has a last actual departure from every nonhome site. Its destination is home or has a strictly later departure. Retain just these $n-1$ transfers. They still gather everything because each sends its whole pile to a later site or home. Deleting intermediate stops cannot increase the clicks needed.

Read this reduced list backwards, starting at home. The sites already included form an interval in span order. Each addition extends an end and points inward. Conversely every such growth order gives a solution. When there are $k$ sites in the interval, including home, the pointer is at the most recently added end. Extending that end costs $d$ clicks. Reaching around to the other end to add the next site costs $\|kd\|$, the distance of $kd$ to the nearest multiple of $n$. At $k=1$ either end costs $d$. At $k=n-1$ both choices add the same remaining site, with different inward tips.

The next two costs always depend only on the size. Take the cheaper choice at each step. Since $kd\bmod n$ permutes the nonzero residues, the total is

$$\sum_{k=1}^{n-1}\min(d,\|kd\|)=d(n-1)-2\sum_{i=1}^{d-1}(d-i)=d(n-d).$$

The only ties are the first and last. Each shortest arc is unique since its length is less than $n/2$. These facts fix all the source sites and click times once the first **backwards** side is chosen.

Start backwards in the positive direction. The switches of end occur precisely in pairs at $k=\lfloor jn/d\rfloor$ and $k+1$ for $1\le j<d$. Indeed these are the integers with $0<|kd-jn|<d$, and $n/d>2$ keeps the pairs disjoint. The first switch advances the pointer by $jn-kd$ modulo $n$, the second by $(k+1)d-jn$. Both are positive and restore the original side. All other steps advance by $d$. Thus forward play is entirely anticlockwise from $-d^2\bmod n$, or its reflection. For a clockwise ratchet with just one wing, the backwards growth has a forced side throughout. Forward sources advance by $d$ for R or $n-d$ for L, including the final trip home. This proves the ordinary claims and the click lower bounds even for reliable play.

### When omissions can be absorbed

Each nonhome source needs at least $h$ attempts. Otherwise deleting all of its tips strands its initial washer. Repeating each ordinary tip $h$ times suffices, since a successful transfer empties its source. The two bounds are simultaneous.

Here is a more general test for **all** programs tight in tip count on **any** directed contact graph with no self contacts. Use $h$ attempts per nonhome site and none at home. Number each site's attempts separately. A program tolerates $h-1$ omissions if and only if for every $j=1,\dots,h$,

> Each site's $j$th attempt sends to home or to a site whose $j$th attempt occurs later.

For necessity, if $x$ sends to $y\ne0$ in violation, omit the first $j-1$ attempts at $x$ and the last $h-j$ at $y$. The initial washer at $x$ is stranded at $y$. For sufficiency follow any washer. Its first successful departure has local index at most one plus omissions so far. After a departure of index $j$, a nonhome destination still has its $j$th attempt ahead. If $b$ more attempts there are missed before success, the next index is at most $j+b$. There are enough attempts because at most $h-1$ total misses are available. Successful transfers occur strictly later, so the washer must reach home.

Consequently each index separately gives an ordinary solution using the same pointer walk. At the minimum click cost, every index must saturate every travel bound, with no unused initial clicks. All have the same turning direction and the same prescribed source at each stop. Each stop therefore has $h$ consecutive tips. At the first forward stop either wing is valid for each of those tips, independently. All later directions are forced. This gives $2\cdot2^h$ and proves the ratchet counts too. If a click can also silently fail there is no such fixed program against one omission. Losing the last click leaves the pointer off home.

## How many ways back?

An optional second game uses the same merges. Keep each washer as a leaf. When two nonempty piles meet, join their records with a **two-sided clip**, old destination on the left and incoming pile on the right. Use up to $n-1$ clips. A transfer into an empty bay just carries its record. Someone told which kind of transfer happened can undo it, even if all the washers look alike. This suggests an exact price for remembering every join.

Use the [branch contract](../boards/branch_slots.md) with visible pointer and pile heights. Each reading has $m$ hidden seats. A command has at most $b$ partial injective routes with exactly one enabled per legal seat. Clicks have one route, so the seat count of any given pile vector is constant around the pointer cycle. We may factor out the pointer and test each directed transfer separately. At a fixed aim the wing preserves that aim. Disjoint aim settings reuse the same branch names.

Consider any nonempty undirected menu of contacts, each usable in both directions. Allow all readings of $n$ washers on $n$ sites. On the coprime ring every height reading really is reachable. Cut span order into a path, partition the initial washers into consecutive blocks of the desired positive sizes in target order, then merge each block onto its first site. Slide the resulting piles left into consecutive sites using empty bays. Reverse the left packing of the desired target to finish.

| Reading at a fixed aim | Routes needed with one seat per reading | Fewest routes with copies |
|---|---:|---:|
| Site of one tracked washer | 2 | 2 |
| Occupied sites only | 3 | 3 |
| Pile heights | $n+1$ | 3 |
| Site of every named washer, internal order forgotten | $2^n$ | 3 |

The named version permits all initial assignments. The middle two rows use indistinguishable washers. For one tracked washer only a move and a stay collide and one injective branch cannot merge a finite set of readings into a proper subset. For occupied sites, the previous pair could have been left only, right only or both. For a pile of size $k$ at the combined end the possible old splits number $k+1$, or $2^k$ when choosing a subset of named washers. These maxima give the one-seat column. For any of the last three rows, let $a,b$ be the copy counts for all washers at one endpoint or all at the other. A split also contributes at least one seat. Two routes would require both $2a\ge a+b+1$ and $2b\ge a+b+1$, impossible.

### Exact boundary for the clip records

Write $C_j=\binom{2j}{j}/(j+1)$. For heights $c=(c_i)$ the clip construction uses

$$M(c)=\prod_{i:c_i>0} C_{c_i-1}$$

seats. For named washers multiply each factor by $c_i!$. These are ordered full binary trees, with arbitrary leaf order in the named version. The three routes are empty source, move to empty, and join. The inverse of a join splits the root. Each route is injective on the complete record.

On a coprime ring every such unlabelled forest is reachable. In the block construction above, subdivide each block recursively into the leaf counts of its two children. Build those subtrees and slide them to the facing boundaries of their blocks. Tip right onto left, then slide the result anywhere within the emptied block. Pack and unpack the piles as before. Named leaves can also be prescribed if their initial order is free.

**Theorem.** For heights this assignment is componentwise minimal at width three exactly when each site lacks at most one neighbor among the other sites. For named washers it is minimal exactly when every pair is a contact.

**Proof.** At width three a target with $m$ seats can accept $3m$ incoming seats per command. These bounds suffice by assigning each arrival its own pair of route and target seat. Fix the outside contents and a combined pile of size $k$ at either end of an allowed edge. Let $S$ sum the multiplicities of all proper splits. Call the two unsplit counts $a,b$. The incoming bounds give $2a\ge b+S$ and $2b\ge a+S$, hence both counts are at least $S$.

For heights, induct downwards in the number of occupied sites. If every pile has size at most two the bound is one. Otherwise a pile of size $k\ge3$ leaves at least two empty sites. By hypothesis one is its neighbor. Split into that vacancy. The induction bounds sum to the required product by

$$\sum_{j=1}^{k-1}C_{j-1}C_{k-j-1}=C_{k-1}.$$

For named washers on the complete graph split any pile of size at least two into an available vacancy. The extra factors work because $\binom{k}{j}j!(k-j)!=k!$. The base case now has all singletons.

For heights, if a site lacks two neighbors, put a triple there, leave those two sites empty and put singles elsewhere. Reduce its multiplicity from two to one. Only a transfer finishing at a singleton can arrive at this reading. Its inputs have weights one and at most two, fitting the reduced capacity of three. Other loads only decrease. This proves necessity for heights.

For named washers, at any missing contact put a doubleton at one end and leave the other end empty, all other sites singly occupied. The same decrease from two to one is feasible. This proves the named condition.

Even a sparse coprime ring forces exponentially many height seats at one reading. A pile of size $k$ followed by $k-1$ vacancies in span order requires at least $F(k)$ copies, whatever lies elsewhere. Split $j$ washers into the next site. That pile has at least $j-1$ vacancies beyond it, so $F(1)=1$ and $F(k)=\sum_{j=1}^{k-1}F(j)=2^{k-2}$ for $k\ge2$ suffice as lower bounds. Take $k=n$. At $n=6$ the exact maximum is 36 copies on the ring, 42 on the complete menu. Totals per aim are 1,479 and 1,683. These include singleton transfers into vacancies.

### Watching one undo

Change the [observation contract](../boards/branch_back.md) on the coprime ring. From one fixed initial seat, require every visible trace of forward commands followed by **one** signed inverse allowed by the bare transfer relation. Keep the full table, including predecessors unreachable from this start. After a forward gathering script, aim at a neighbor of the full pile. There is only one actual seat after that prefix, since each command has a unique working forward branch. The inverse of the wing aimed into the tower has $n+1$ visibly different outcomes for heights or $2^n$ for named washers. Each inverse branch can supply only one. Thus the one-seat column is forced again, regardless of copies. It suffices by assigning distinct branches to all arrivals at each visible state. Undoing just the actual clip join is a weaker promise.

## Evidence and limits

[Constructor](../../lab/hand_switch.py) and [tests](../../lab/test_hand_switch.py) use only standard Python and the repository's [branch solver](../../lab/branch_slots.py).

~~~text
python -B lab/hand_switch.py 8 3 --misses 1 --first RL
python -B -m unittest lab.test_hand_switch
~~~

Breadth-first search includes wasted tips, detours and arbitrary starting aims. For each omission budget it tracks the union of possible occupied sites. Transfers distribute over unions and success requires that union to be just home. It checks every span through 10 sites for ordinary play, 8 for one omission and 6 for two. Other checks replay actual heights, enumerate tight three-site schedules and compare the height formula with the least branch solution on every nonempty four-site contact graph. A search on the six-site ring reaches all 1,683 clip forests at a fixed aim. A named four-site test removes a single contact and finds the predicted saving at its doubleton.

[Cameron, Castillo-Ramirez, Gadouleau and Mitchell, Lemma 2.1](https://arxiv.org/pdf/1602.00935#page=3) already prove the $n-1$ length for an attainable constant map with unrestricted access to the transfers. [Szykuła and Vorel, Section 3](https://arxiv.org/pdf/1604.02879#page=3) use backwards growth for reset words with permutations and single-source moves. [Kıyak and Say](https://arxiv.org/pdf/2204.06025#page=11) develop the incoming capacity method for automata. The claims here concern the priced rotating key, omission criterion and copy counts. Historical priority remains unverified.

These are rules for hand play and a separate mathematical reversible implementation. A player supplies the lift and obeys the key. The [shared plate](../universal/free_plate.md) could encode the resulting partial injections, with distinct reverse actions and possibly several branches to try. It would not automatically enforce forward-only play or the same count of hand actions. No physical kit, clip geometry, drop test or user trial has been validated.
