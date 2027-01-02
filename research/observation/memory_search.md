# Mirror light · seven cards and one passing route

Draw seven identical grids on squared paper. Label the cards A, B, C, AB, AC, BC and ABC. Mark which edge is the top. When two labels share **at least one letter**, exactly **one** hole should shine through the stacked cards. When they share none, the stack must be dark. AB against ABC must give one light even though they share two letters.

## The challenge

Turn the upper card over like a page of a book, keeping the top edge at the top. This swaps L and R. The lower card stays face up. A dot below is a closed spot and a circle is a hole. The two given cards are complete.

~~~text
            A              AB
          L M R           L M R
      1   o o .       1   . . o
      2   o . .       2   . o .
      3   . . .       3   o . .
~~~

1. Keep A and AB as shown. Put a hole at M2 on B and at M3 on C.
2. Each card must pass against a duplicate of itself. Equivalently, give it exactly one middle hole and never punch both ends of the same row. This lets you play with just seven cards.
3. Complete the five unfinished cards. Test all 21 pairs of different cards. You can compare penciled dots by reading the top card from right to left. Erase and retry freely.

For example, the L1 hole of A aligns with R1 of AB. That is their only light. The deck has **one solution** under these clues. No punch budget is needed.

## How the cards store a route

Imagine a station with several straight passages. The entry card opens some of them and the exit card opens others. A complete route must use the same passage on both sides. Every open passage contributes one witness to compatibility. Equivalently, if a port admits entries $X$ and exits $Y$, that port serves all pairs in the rectangle $X\times Y$.

Assume there is no sideways transfer, no communication between cards and no extra state at the station. All routes have the same price. A hole **position** is a possible station state. A **punch** is an opening at that position on one particular card. A stack admits several possible routes if several positions line up. This compares possible routes, without supposing a player can choose the right one before seeing the exit.

In graph terms, take an edge labeled A from Start to each port opened by the entry card, followed by an edge labeled B to Goal from each port admitted by the exit. Read exactly two edges. Distinguish routes by the intermediate port. Reversible guides also have this interpretation for shortest two-step trips, provided there is no shortcut.

These distinctions change the minimum station size even with exactly the same successful records.

| Requirement on seven labels | Minimum positions |
|---|---:|
| At least one passage whenever the labels intersect | 3 |
| At least one but never more than two, independent decks or one reflected deck | 4 |
| Exactly one, independent decks | 7 |
| Exactly one, one deck with the upper card reflected | 9 |
| Exactly one, one deck with the upper card unflipped or rotated half a turn in the plane | Impossible |

For a paper trial keep the grids registered. A channel through two rigid plates would also require checking clearance, masking of diagonal light, registration and access. No physical prototype, drop test or participant trial is claimed.

## Solution and deductions

| Card | Holes before reflection |
|---|---|
| A | L1 M1 L2 |
| B | M2 L3 |
| C | M3 |
| AB | R1 M2 L3 |
| AC | L1 R2 M3 |
| BC | M3 R3 |
| ABC | R2 M3 R3 |

Each middle hole must be on a row named by a letter of its card. Otherwise the card would light up against a disjoint singleton. B and C are disjoint from A, so neither can have R1 or R2. B already meets AB in the middle and C must miss AB. Thus neither can have L1 or R3. Their only possible side holes are L2 and L3.

* **BC.** It misses A, so R1 and R2 are closed. If its middle hole were M2, it could not have R3 since that would give a second match with AB. Then it could not meet C. Thus BC has M3. To meet B it needs R3, forcing L3 on B. This rules out L3 on C and L1 on BC by double matches.
* **AC.** It misses B, excluding M2 and R3. To meet AB it must have L1. If it used M1 it could not use R2, leaving no way to meet C. Therefore it has M3 and needs R2 to meet A. L2 on B, C or BC would now be a false or duplicate match. L3 on AC would double its match with BC.
* **ABC.** C forces M3. Matching B forces R3. A second match with AB would result from L1, and a second match with AC from R1. Hence A requires R2. The self-test closes the remaining side positions.

## Discovery by exact completion

The [search](../../lab/memory_search.py) first chooses on each card a middle row belonging to its label. Each side pair independently has three options, closed, left or right. Assign cards in increasing label size, discarding an option as soon as it disagrees with any assigned card. Test all complete assignments again by explicitly reflecting coordinates.

Fixing the three singleton rows gives **2,592 decks**. Permute the three side pairs independently of the middle holes and reverse each pair if desired. Applying the same change to every card leaves observations unchanged. Sorting those paired columns up to reversal gives 54 distinct structures under this convention. Of these, 24 need 17 punches, 24 need 18 and 6 need 19. In particular the displayed deck uses a minimum number of punches.

For each choice of clue cards, group all decks by the exact masks of those cards. A singleton group gives a unique-completion puzzle. One complete clue card never suffices. With two complete clues there are 2,016 labeled puzzles, including symmetric copies. The generator first minimizes total punches, then punches on clue cards, with label and mask order breaking ties. The stated clues are its first result.

## Why the three-by-three board is optimal

For $k$ letters take all $N=2^k-1$ nonempty labels. Define the overlap matrix $R_{AB}=[A\cap B\ne\varnothing]$. For nonempty $S$, put $Z_{AS}=[S\subseteq A]$ and $D_{SS}=(-1)^{|S|+1}$. Inclusion-exclusion gives

$$R=ZDZ^{\mathsf T}.$$

Ordering by size makes $Z$ triangular with diagonal one. Thus $R$ has full real rank $N$ and exactly $2^{k-1}-1$ negative eigenvalues, one per nonempty even subset. Independent decks with exactly one route need at least $N$ ports since each rectangle contributes rank one. One port per entry label suffices.

Now let $X$ be one deck's card-by-position matrix and $P$ a fixed reflection of positions. Exactness requires $R=XPX^{\mathsf T}$. Each pair of exchanged positions contributes one negative direction to $P$ and each fixed position contributes none. Any subspace on which $R$ is negative definite maps injectively under $X^{\mathsf T}$ to one on which $P$ is negative definite. So at least $2^{k-1}-1$ exchanged pairs are necessary. In addition, each singleton's self-match must use one fixed position since side matches come in twos. Disjoint singletons require **at least k distinct fixed positions**. The combined bound is

$$m\ \ge\ k+2(2^{k-1}-1)=2^k+k-2.$$

**Construction for every k.** Order the letters. Give each card the middle position of its first letter. For every label $B$ missing the first letter of the alphabet, add one exchanged pair. Punch its right position on B alone. Punch its left position on each A whose first letter is earlier than B's and that intersects B. Equal-first-letter pairs match only in the middle. For unequal first letters the later card determines the unique possible side pair, and it lights exactly for intersection. This attains the bound. For $k\ge2$ an in-plane half-turn has at most one fixed position and an unflipped deck has no exchanged pairs, so both fail.

## A price for limiting duplicate routes

With independent decks let $m$ be the number of ports, and require between one and $t$ open passages on every successful stack. Write $X_A,Y_B$ for the two sets of open ports on cards A and B. Even without a cap, $k$ ports are necessary and sufficient. Give each letter its own port. Different singleton matches cannot use the same port because they must miss each other.

**A direct lower bound is $m\ge 2k-t$.** Reserve a distinct port $p_i$ witnessing each singleton pair $(i,i)$. For each extra port touching any singleton card on either side choose one such letter and delete it from a test label $T$, initially the whole alphabet. An extra port on an exit singleton can no longer occur on the entry card T, since that singleton is disjoint from T. The reverse holds for an entry singleton. When a port touches singletons on both sides, they necessarily have the same letter. Thus no extra port can witness a test of T against a singleton in T in either direction. The reserved ports of other letters cannot help either. Every surviving $i$ forces $p_i$ on both copies of T. There are at least $k-(m-k)$ such letters. If this bound is nonpositive the claim already holds. Otherwise the diagonal stack for T proves the assertion.

**Attainment for $t\ge\lceil k/2\rceil$.** Partition into $k-t$ pairs and $2t-k$ singleton blocks. Provide one port per nonempty local entry subset of each block. An entry opens the port for its exact restriction to that block when nonempty. An exit opens every local port intersecting it. Each block contributes at most one match. The number of ports is $3(k-t)+(2t-k)=2k-t$.

For smaller caps, splitting as evenly as possible gives an upper bound. An independent lower bound is $\sum_{j=1}^t\binom{m}{j}\ge N$. Inclusion-exclusion over port rectangles stops at $t$ because no stack uses more. Every intersection of rectangles has rank at most one. This is the [Grolmusz–Tardos bound, Lemma 7](https://www.renyi.hu/~tardos/fewwitness.pdf#page=3). For four letters the exact port counts at caps 1, 2, 3 and 4 are **15, 6, 5 and 4**. For five letters and cap two these arguments give only 8 through 10.

## When reflection costs an extra position

Here are **exact minima for four letters**, using all 15 nonempty labels on both sides. Every compatible pair must give at least one light.

| Maximum lights | Independent decks | Same deck, reflected |
|---:|---:|---:|
| 1 | 15 | 18 |
| 2 | 6 | 7 |
| 3 | 5 | 5 |
| 4 | 4 | 4 |

For three letters and cap two, use axis positions M,N and an exchanged pair C,c. The following masks attain the bound of four.

~~~text
Card    A   B   C    AB   AC   BC   ABC
Mask    M   N   Cc   MN   MC   Nc   MNC
~~~

Giving a fourth letter its own fixed position yields the five-position result at cap three. More generally, when $3t\ge2k$ and $t\le k$, split into $k-t$ triples and $3t-2k$ singletons. Use separate positions for each block and no holes for an empty local label. This reaches $2k-t$ even with one reflected deck.

**Four letters, cap two.** Here is a seven-position solution, with just M fixed. Exchange B with b, C with c and D with d.

~~~text
Card    A   B   C   D   AB   AC   AD   BC   CD   BD
Mask    M   Bb  Cc  Dd  MB   MC   MD   Bbc  Ccd  Ddb

Card    ABC  ABD  ACD  BCD   ABCD
Mask    MBC  MBD  MCD  Bbcd  MBcD
~~~

**Why six cannot work.** With six positions there are zero, one, two or three exchanged pairs. Each singleton needs a self-match through a fixed position or both ends of an exchanged pair. Different singletons cannot share such a resource.

* Three pairs give only three resources for four singletons. With no pairs a card containing three letters needs three fixed matches with their disjoint singleton masks and fails its self-test.
* With one pair, select any singleton touching it, if one exists. The card consisting of the other three letters must miss this singleton. It cannot match another singleton through that pair. Indeed, if the chosen singleton punches one side, every other singleton and the three-letter card must omit the opposite side. If the chosen singleton punches both, both sides are forbidden. Thus the three-letter card needs three fixed positions. If no singleton touches the pair, the same argument using only fixed positions applies.
* With two pairs and two fixed positions the four singletons must exhaust those resources. Call the fixed ones A and B and the paired ones C and D. No singleton can add another hole without matching a different singleton. AC and BC must each use their fixed hole and exactly one side of C's pair. They must choose opposite sides to match each other. Hence CD needs both sides of C's pair to meet them both. AD and BD likewise force CD to have both sides of D's pair. CD now gives four lights on itself.

## Where a player needs more memory

Allow all 15 four-letter entry cards but only singleton and two-letter exits. **Four ports** still suffice for existential passage. **Ten** are necessary and sufficient for exactly one passage. The ten exit columns are linearly independent as a subset of the full-rank matrix. Use one port per permitted exit.

If instead the station must choose one definite state from the entry alone before the exit is known, **15 states** are required. Any two different entries disagree on some singleton exit. Storing the entry suffices. The same lower bound applies if every allowed choice before the exit must give the correct answer to every later query. This assumes no access to the previous card and no other memory channel after the choice. It counts states at this one station. Reuse across multiple stations needs a [separate compatibility check](../boards/memory_cuts.md).

## Which bounds survive unequal prices?

Suppose every route crosses one port, any two legs meeting there can be joined and costs add. Write $a_p(A)$ and $b_p(B)$ for the cheapest admitted legs, with missing legs at infinity and finite minima attained. Let $C$ be one common benchmark. Suppose **no trip for any labels costs less than C** and exactly the intersecting pairs can attain C.

At a port used by a benchmark trip the sum of the two independent minima over all entry and exit labels is C. Otherwise combining those minima would beat the benchmark. Thus its cost-C pairs are exactly the Cartesian product of the minimizing entry and exit sets. The port bounds still apply to the number of cheapest routes. With several internal realizations per leg, an upper cap on route count still caps the number of matching ports. For the mirror bounds the eligible sets must also be exchanged by reflection, for example when reversal preserves leg prices. With unrelated prices for different pairs or permission to adjust between ports, this argument needs new hypotheses. See the [interface model](../universal/universal_interfaces.md).

## Reproduction and prior work

~~~console
python -B lab/memory_search.py
python -B lab/memory_search.py --rank 23
python -B lab/memory_search.py --mode solve
python -B lab/memory_search.py --mode verify
python -B lab/memory_search.py --mode bounds --labels 4
python -B lab/memory_search.py --mode blocks --labels 4 --cap 2
python -B lab/memory_search.py --mode mirror --labels 3
python -B lab/memory_search.py --mode double --labels 4
~~~

For a player submission, pipe a JSON object mapping all seven labels to lists of holes to the checker in **check** mode. It reports a failed pair and the aligned holes, or confirms success. The following command checks the generated solution without creating a file.

~~~console
python -B lab/memory_search.py --mode solve | python -B lab/memory_search.py --mode check
~~~

Verification checks all 2,592 decks, all entry-exit pairs for the two general constructions through six letters, and both two-light decks. The explicit general layout commands cover up to eight letters. The formula command also handles larger alphabets.

The model uses the set-intersection witness from [communication complexity](https://web.cs.ucla.edu/~sherstov/pdf/mfcs-disjointness.pdf) and the bounded-cover question of [Karchmer, Newman, Saks and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/SAKS/KCOVER/JOURNAL/kcover.pdf). The inertia argument is related to [Cioabă and Tait's biclique decomposition bounds](https://doi.org/10.1016/j.disc.2012.12.001). Here fixed positions implement diagonal matches, with a paired-position lower bound and an explicit one-deck layout. See [the physical model contract](../background/model_contract.md) and [strategy limits](../background/universal_limits.md) for distinctions between a route, a strategy and its observations. No priority claim is made.
