# What can a physical puzzle safely hand to the next puzzle?

Imagine that a solved maze issues an instruction to a second mechanism. Two physical routes may spell the same instruction. A sensor can also mistake one instruction for another. If the receiver must see each legal instruction exactly once, giving a player one extra unit of travel can make the apparatus fail.

The construction below has $2^k$ separate working budget settings with just $k$ stages. It also gives an exact cost for repairing an ambiguity with reversible memory. In a four-stage example **two copies of each station suffice if the reader can correct its display, but three are necessary if it must repeat the display**. Both designs recover exactly the same set of instructions.

These are mathematical results for a specified interface. Their physical interpretation requires a controlled observation channel, a trustworthy budget check and the movement assumptions in section 5.

## 1. What crosses the boundary

Use a completed, submitted record as the common object. A model specifies four maps or sets.

| Data | Purpose |
|---|---|
| $Z$ | The physically distinct records to count, such as ordered signed row crossings ending at a first hit. |
| $\pi(z)$ | The actual logical instruction carried by record $z$, possibly an invalid result. |
| $o(z)$ | The transcript available to the reader. Include every announced event, selected inspection and terminal signal. |
| $Z_C$ | Those records with at least one physical execution passing a cap $C$. The reader is told only that a submitted record passed. |

An active inspection rule must first be fixed. Its next inspection may depend only on earlier public data. The resulting transcript includes those choices. In a continuous mechanism many motions can give the same record. If their observable data or logical effects differ, refine the record. Count unique records only at the stated resolution.

Fix a finite set $S$ of required instructions. A decoder sees a submitted transcript and either declines it or emits an instruction. Require the emitted instruction to equal the true $\pi(z)$ for **every** accepted record. Also require precisely one accepted record for each member of $S$ and none for any other instruction. A declined trial produces no instruction.

This models a receiver that can wait for submission, admit selected routes and discard the others. It differs from the [passive scoring problem](../observation/sensor_synthesis.md), where every submitted play must get its prescribed verdict. It also differs from [implementing a directed program by prices alone](../universal/prices.md), where every affordable finish has to be correct. Observation ambiguity is a central issue in [critical observability](https://arxiv.org/abs/1808.00261). Here the extra requirement is one faithful representative per instruction.

### Exact test and budget intervals

For each transcript $y$ form its set of possible submitted records

$$
F_C(y)=\{z\in Z_C:o(z)=y\}.
$$

**Criterion.** A decoder exists if and only if every $s\in S$ has a transcript $y$ for which $F_C(y)$ consists of one record with instruction $s$.

If a transcript has two records with different instructions, no single output is truthful for both. If the instructions coincide, accepting both would duplicate an instruction. Hence only singleton sets can be used. Conversely choose one such transcript per instruction and decline the rest.

If duplicates are allowed, replace the singleton requirement by “nonempty and all records have the same required instruction.” If every record must be scored, no ambiguous verdict can be discarded. These changes matter even on a finite board. For a contrasting calculation with every submitted finish scored, see [the fork with one marked row](sprint_links.md#the-fork-with-one-marked-row).

For positive integer prices suppose each record enters at its minimum price and remains available. Let $l_y,u_y$ be the cheapest and second-cheapest record prices for each nonempty transcript, counting ties separately and using infinity for a missing second record. Assume finite record counts below every finite cap. Denote the cheapest record by $z_y$, breaking ties arbitrarily. The feasible caps are exactly

$$
\bigcap_{s\in S}\ \bigcup_{y:\pi(z_y)=s}[l_y,u_y).
$$

A tie gives an empty interval. For a **fixed decoder**, feasible caps form a single interval, possibly empty. Its accepted sets increase as the cap rises, and at any two working caps they have the same finite cardinality. They must therefore coincide everywhere between. A disconnected set of working caps requires changing the decoder.

### When this result composes

Suppose a first device outputs a certified word $s$ and a second device initialized solely from $s$ produces a certified word $t$. If every corresponding pair of witnesses can be joined, every accepted composite must pass both gates, and no other information or resource passes between the devices, the accepted records correspond bijectively to the allowed pairs $(s,t)$. Concatenate the two unique witnesses for existence and split at the recorded boundary for uniqueness. Preserve the cut, or require a uniquely decodable concatenation. Hiding $s$ afterward can merge distinct pairs.

A shared travel budget defeats this direct product argument. The next section shows how a receiver can instead use the unspent amount. A spring retaining force after the first run, a [sheet changed by a circuit](../universal/topological_computation.md) or a partially opened latch can also affect the continuation. Export those states or prove that the handoff resets them. This is an interface for completed submissions. It gives no general equivalence of player strategies when rejected attempts remain playable or informative.

## 2. A chain with exponentially many working caps

Take $k\ge1$ stages numbered $i=0,\ldots,k-1$ in order. Between successive stations install eight reversible rows. The row is specified by three independent bits $y_i,b_i,e_i$.

| Report or effect | Value |
|---|---|
| Displayed token | $(y_i,b_i)$ |
| True instruction bit | $b_i\mathbin{\oplus}e_i$ |
| Price in either direction | $1+2^{i+1}y_i+e_i$ |

Here $\oplus$ means addition modulo two. The reader cannot see $e_i$, the actual selected row, elapsed time, the amount paid or remaining credit. An external judge admits exactly those finishes within the stated cap. The displayed bits and number of completed crossings are reliable. Each forward and reverse traversal of a row produces the same token.

Start at one end and stop at the first arrival at the other. The reader declines every submission with a crossing count different from $k$. This is observable. Any length-$k$ finish must be entirely forward, since the net advance is $k$. Require precisely one accepted record for each of the $2^k$ true instruction words.

Write $j=\sum_i 2^i y_i$. A displayed word has a **base price** $k+2j$. Each choice of hidden bits gives a different true word and adds its number of ones to the cost. Its unique cheapest record has every $e_i=0$. Another record is affordable exactly one tick later.

**Theorem.** With only these tokens, the working integer caps are exactly

$$
C=k+2j,\qquad 0\le j<2^k.
$$

At that cap accept the displayed words carrying this $j$ and emit their displayed bits $b$. The price rules out all their hidden alternatives. At any other cap each displayed word is absent or ambiguous. For real caps the working intervals are $[k+2j,k+2j+1)$. Each interval requires its own decoder by section 1. A single decoder accepting several distinct settings cannot work between them.

This construction uses $k+1$ stations and $8k$ rows. The largest physical price is $2^k+2$. The growth in the number of cap settings comes with a real price range. A construction that encodes every price by literal distance can become very large.

### An interpretation on a priced spine

Use any [priced spine](../boards/spine.md) with a first-hit goal, where each required source word has one physical record of price $P\le B$ and every other first-hit record exceeds the integer cap $B$. Assume its actual signed row sequence, and hence $P$, is available to the reader. Double the prefix prices. At the former goal attach the $k$ stages just described and make their far end the new goal. The reader requires the prefix to end at its first arrival at the join, then exactly $k$ tail tokens and no further prefix events. This prevents a trip back through the prefix from masquerading as a tail. The decoder can reject any prefix outside the original contract.

Use **one** physical cap $2B+k$ for the entire puzzle. For a particular valid prefix the only usable tail setting is

$$
j=B-P.
$$

Indeed the total base price is $2P+k+2j$. The unique record for its displayed word is affordable alone precisely at equality with the cap. A lower price leaves enough for a hidden flip. A higher price is unaffordable. Thus every original record followed by every true $k$-bit instruction has exactly one accepted realization if and only if

$$
\max_{\text{required prefixes}}(B-P)<2^k .
$$

The maximum is over a nonempty set. For a more general integer cap $2D+k$, with the original required prefixes fixed and other prefixes rejected, the exact condition is $P_{\max}\le D\le P_{\min}+2^k-1$. No odd offset from $k$ works. The relevant design parameter is the range of the prefix prices.

**Example.** The five-station spine for SAT, SBT, SABT and SBAT has prices $10,10,11,11$ at cap 11. Attach one stage and use cap 23. The short prefixes need $y_0=1$ and the longer ones need $y_0=0$. For either displayed answer bit, exactly one corresponding record is accepted per prefix. There are eight accepted records. At 24 every usable token has an affordable opposite interpretation. This gives a concrete separation between a priced prefix working on its own and the combined puzzle requiring a precise handoff.

The [three-answer example](../boards/spine_tradeoff.md#a-three-station-experiment) isolates a smaller physical difference. With one middle station the three prefix prices are $3,2,3$. With a second middle station all three prices are 2. For one attached stage the first board works only at cap 7. The second works at caps 5 and 7. The extra station changes how many settings are possible by shrinking the price spread.

## 3. How much reversible memory fixes the chain?

Keep the stand-alone chain and a known integer cap $C\ge k$. Give each station $M$ copies, called sheets. Each physical row takes the sheet through a fixed permutation and its reverse applies the inverse permutation. The initial sheet is known. Every row is available at every copy. The observer may inspect the current sheet up to $q\ge1$ times at completed crossings, with a final inspection required. It may select the times adaptively. It still sees the displayed tokens. There is no early rejection that physically removes alternatives before submission.

This is the static [covering-board model](../universal/topological_computation.md) with an extra displayed token and a travel cap. The proof uses the same injectivity of reversible updates. More generally, [Héam's work on reversible finite automata](https://www.numdam.org/article/ITA_2000__34_5_331_0.pdf) studies the state cost of requiring one-to-one transitions.

Choose the largest affordable base setting and write

$$
j_*=\min\left(2^k-1,\left\lfloor(C-k)/2\right\rfloor\right),\qquad
r=\min(k,C-k-2j_*).
$$

The number $r$ is the smallest number of hidden flips that the budget could still accommodate at any affordable displayed word, capped at $k$. Lower base prices cannot decrease it.

**Exact sheet counts.**

| What the reader may do | Least $M$ |
|---|---:|
| Recover the true instruction, correcting the display when necessary | $1+\lceil r/q\rceil$ |
| Accept only records whose true instruction equals the displayed bits | $1+\min(r,\lceil k/q\rceil)$ |

Both readers must still admit precisely one record for every true word. Layouts and decoders may depend on $C$. No assumption that different row permutations commute is needed for the lower bounds.

### The common obstruction

Fix an accepted record. Hold its displayed tokens fixed, and suppose that in an interval between consecutive inspections there are $m$ positions whose hidden bits can be changed in **any combination** while retaining affordability. The start is counted as a known boundary. At the end of that interval the chosen sheet must separate this record from all those variants. Otherwise a different true instruction would give the identical observed history, including the same adaptive inspection decisions, and the unchanged suffix would be indistinguishable.

This requires at least $m+1$ sheets. Follow the possible sheets at successive positions of the interval, initially one. A fixed move permutes the set without shrinking it. At a variable position the nominal transition sends the set to another set of the same size containing the chosen trajectory's next sheet. The alternative permutation also preserves size but its image must **omit** that chosen sheet. Otherwise some changed history could rejoin the chosen trajectory there and copy it to the next inspection. The union therefore grows by at least one. Repeat at all $m$ variable positions.

For a correcting reader let $R$ be the maximum number of flips affordable for the chosen display, capped at $k$. It is at least $r$. Take a set of $R$ positions containing all actual ones of the accepted record's hidden vector. Arbitrarily changing the bits on that set remains affordable. One of at most $q$ intervals contains at least $\lceil R/q\rceil$ of them. Apply the obstruction.

For a reader required to repeat the display, every hidden bit of an accepted record is zero. Some inspection interval has length at least $\lceil k/q\rceil$. Any $\min(r,\lceil k/q\rceil)$ positions in that interval can vary together within the budget. This is the stronger lower bound for that rule.

### Two matching constructions

Use only tokens with $j=j_*$. Put $r$ selected positions into at most $q$ consecutive inspection blocks so that each block contains at most $\lceil r/q\rceil$ selected positions. For instance select the first $r$ positions, distribute them as evenly as possible, and add any remaining ordinary positions to the last block. If $r=0$, one final inspection suffices.

For the **correcting reader**, increment the sheet modulo $1+\lceil r/q\rceil$ only on a selected position whose hidden bit is one. Inspect at block ends. Require the modular difference across each block to equal its number of selected positions. There are too few selected positions for a wrap to hide a smaller count. Every selected bit must therefore be one. These $r$ flips use all remaining capacity when $r<k$. When $r=k$ every position was selected. Either way every unselected bit is zero. Correct the displayed word by flipping just the selected positions. This known operation is a bijection on binary words.

For the **reader repeating the display**, split the $k$ positions as evenly as possible into at most $q$ blocks. Increment on every hidden one modulo $1+\min(r,\lceil k/q\rceil)$. Require no change across each block. Its number of flips is below the modulus by both the budget and block length bounds taken together. Thus no hidden one occurred. Every true word is represented uniquely with all hidden bits zero.

All increments reverse on a backward traversal. The reader still rejects extra completed crossings. Both constructions require a genuine permutation of the sheet set for every physical row. They do not require irreversible switches.

### A four-stage challenge

Take $k=4$, cap $36$ and two inspections. The largest base setting is $j_*=15$, with base price $34$, leaving $r=2$. With two sheets select positions one and three in one-based numbering. Inspect after the second and fourth crossings and require a toggle in each block. The two selected bits consumed the entire spare budget. The reader reverses those two displayed bits to recover the true instruction. Any strategy insisting on repeating the display needs three sheets. On an ordinary unaugmented board, cap 34 works and cap 35 fails.

A different physical memory can make the same task much cheaper. A sticky bit recording whether **any** hidden one occurred, reset at the start, lets a reader accept only $j=0$ and a clear final bit at every cap $C\ge k$. Such an update merges states and cannot be a sheet permutation. At $C\ge k+2(2^k-1)+k$ a reversible reader inspected only at the end needs $k+1$ sheets. A second passive channel reporting each price's parity also gives the hidden bit immediately, since the base price of every row is odd. These are different interfaces.

## 4. Independent finite experiments

**Counting the caps.** For each $1\le k\le6$, enumerate all $8^k$ forward records. Group them by actual price, enter them one price at a time and keep the unique true word for each transcript until that transcript acquires a second interpretation. Check whether every instruction still has a singleton transcript. Across 299,592 records and 288 integer caps from zero through the maximum price at each size, 126 caps worked. The counts by size were $2,4,8,16,32,64$.

**Joining the five-station example.** Treat the two A locations as different vertices. Double each of the seven listed prices and add the eight one-stage rows from the former finish to a new terminal. Enumerate both directions recursively, stopping at the terminal and pruning branches above 26. At caps 21 through 25 the numbers of physical first-hit records were $4,8,16,24,30$. Filter to the four proper prefix records followed by one token. Group by signed prefix and that token. The counts of distinct instructions recoverable from singleton groups were respectively $4,0,8,0,4$. Only cap 23 supplied all eight.

**Testing the sheet bound.** Fix one displayed word and allow all hidden vectors of weight at most $r$. It suffices to look for an isolated vector, or specifically the zero vector for a repeating reader. The same update rules can then be used for every displayed payload at that base price, correcting by the isolated vector. Within this test, relabel sheets independently at each station so that the zero-bit transition is the identity. This loses no permutation assignment along the fixed word. Enumerate all permutations for the one-bit choices at each position and all subsets of inspection times containing the last time. An adaptive accepting branch has one of these schedules. If two variants agree at every inspection on that branch then neither can alter its schedule.

For each schedule and assignment, enumerate the vectors, form their tuples of inspected sheet numbers and count multiplicities at each allowed weight ceiling. For $1\le k\le5$, $0\le r\le k$ and $1\le q\le k$, a search through one, two and three sheets tested 9,397 assignments and 136,439 assignment/schedule pairs. Both predictions agreed in all 70 parameter triples within the tested sheet range. For correcting readers 63 predicted minima were attained in this range. For repeating readers 61 were attained. The other cases had no smaller witness within range. A separate pass through four sheets for $k\le4$ checked 2,722,175 assignment/schedule pairs. In 12 of the 70 triples the two theoretical minima differ. These finite experiments supplement the general proofs.

## 5. Crossing from continuous motion to records

A continuous or deformable mechanism can use the same test **if its submissions project to exactly the affordable records with the same reports and hidden effects**. Here is a sufficient quantitative condition. The index $p$ below is a positive integer event price. Fix units $L>0$, a centerline overhead $A\ge0$ and a total per-event error bound $\delta\ge0$.

1. Every finishing motion projects to a finite record of proper events. Each event of price $p$ consumes at least $Lp-\delta$ of measured motion in a disjoint part of the execution. Extra partial turns and withdrawals have nonnegative cost. A quiet motion cannot change a relevant sheet, trigger an inspection, alter the true instruction or leak a new report.
2. For each required nominal record of price at most $C$, including the **unwanted alternatives** that a reader must handle, a compatible motion exists with total cost at most the sum of $Lp+A+\delta$ over its events. Count all joins and terminal settlement within that bound. If the physical test must work for every fixed manufacturing setting, require these obligations separately at every such setting.
3. The reader does not observe raw travel or timing. The same first-hit rule, record identities and inspection points are used. Payment is checked externally.

For an integer cap $C\ge1$, set the physical cap to $LC+C(A+\delta)$. The projected affordable records agree exactly whenever

$$
L>CA+(2C+1)\delta .
$$

In fact a nominal record of price at most $C$ has at most $C$ events. Its witness fits. A record of price at least $C+1$ costs at least $(L-\delta)(C+1)$, strictly above the physical cap. Thus all the preceding reader arguments transfer, including ambiguity lower bounds. A witness only for each intended answer would be insufficient to transfer those lower bounds.

**Sharp under only these bounds.** Give two disjoint paths between start and goal respectively $C$ and $C+1$ unit events. Force each event of the shorter path to cost $L+A+\delta$ and each of the longer path to cost $L-\delta$, assuming $L>\delta$. If the inequality fails, the latter path is at least as cheap. No scalar cap can admit the short nominal record while excluding the other. An outside reader recognizing and rejecting that path changes the claim from pure cap transfer.

The [different-depth channel construction](../universal/stroke_cost.md#5-a-second-construction-with-different-bore-depths) supplies an ideal realization using a guarded depth determined by each row's price. Its descent and ascent provide a lower bound in units of twice the depth scale. The centered routes supply a finite overhead. Apply this to a lifted graph after assigning the sheet permutations. Same-port approaches may be charged as extra movement while emitting no logical row, provided they leave the correct state and the sensor remains silent. An all-attempts reader is a different model.

For a compliant part, testing the two extremes of a drawing does not prove either bound throughout its motion. A flexing wall can open an unrecorded path between two rows, make adjacent landings incompatible or let the reader feel which row was used. The [hidden-deflection example](../tilt/barrier_models.md#where-serial-composition-fails) shows why a feasible shape at every point need not assemble into a feasible motion. Verify the [projection and lifting conditions](lifting.md) at the actual handoff surfaces.

**What this interface leaves open.** A change in strategy cost, number of physical motions, success probability or tactile feedback can remain invisible to every completed-record test. To preserve those quantities one must retain the corresponding public histories, probability laws or geometric data. An accepted record is useful as an interface precisely when the next puzzle is allowed to rely only on what that record certifies.
