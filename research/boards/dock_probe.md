# Shuttle · when a blocked crossing is useful

Four docks on the near bank are numbered **1, 2, 3, 4**. Four across the gap are lettered **a, b, c, d**. A hidden mechanism pairs each number with a different letter. Find every pairing in **seven crossings**. One optimal solution spends a crossing on a pair whose answer is already known.

## Play with a keeper

Draw the two banks on a card. Use a flexible strip with a hole at each end, two loose pins and a hidden answer sheet. The strip must be long enough to reach every opposite dock. The keeper shuffles the letters and writes one beside each number. Place the first pin anywhere.

* Keep the pinned end still and offer the loose end to any dock on the opposite bank. Count one crossing, even on a block. Testing a pair from either direction gives the same result.
* **Clear** means the two docks are unpaired. Pin the new end and lift the old one. The next crossing starts at the dock just reached.
* **Blocked** means the two docks are paired. Lift both ends. Start the next crossing at any dock on either bank.
* Write down deductions freely. Stop when the entire pairing is certain. The player gets one declaration and no resets.

For a tactile trial the keeper can press a blunt peg through a selected location in a covered square grid. Place one stop in each row and column. Only the selected location may be tested. The keeper or a separate catch enforces which end stays pinned.

The [hidden dock experiment](dock_rank.md#six-numbers-and-beyond) supplies another source of the same answer. Permute the exits of the six-number machine. At the chosen entrance and exit, keep the second pulse raised, set 1 and 3, then try 5. It blocks exactly on the hidden pairing. In the [eight-number version](dock_rank.md#eight-numbers-with-equal-homology), use 2, 5 and then 7. Reverse the probe to restore the chamber before a new reading. The two banks are addresses for this experiment. The shuttle's pin rule is an added physical game rule. Each crossing pays for one complete attempted test, including withdrawal. No partial contact or time signal is available.

## A seven-crossing solution

Follow this walk until a block.

    1 → a → 2 → b → 1 → c → 2

At the first block, cross out the paired docks and everything written against either of them. Here is exactly what remains.

| First block at crossing | Information on the three remaining pairs | Further crossings needed |
|---|---|---:|
| 1 or 2 | No exclusions | At most 3 |
| 3 or 4 | One excluded letter for a number | At most 2 |
| 5 or 6 | Two excluded letters for a number | 1 |

With three fresh numbers and letters, rename them 1, 2, 3 and a, b, c. Try **a → 1 → b → 2**. A block in either of the first two crossings leaves two pairs and a free start. One test settles them. If the first two clear, 1 must pair with c and the third test settles the rest. With one known exclusion, rename it 1–a and start at 1 on the same walk, skipping the first crossing. With two exclusions the first pair is already known.

For example, let the secret be **dcab** in numerical order. The first five crossings clear. Now 1 must pair with d, and 2 with c. The sixth crossing, c → 2, is a guaranteed block. Use the release to try 3 → a and finish.

## Exact price of the pivot rule

Let n be the number of docks per bank and \(T_n=n(n-1)/2\). For every \(n\ge2\) the exact worst-case counts are

| Choice of tests | Free positioning | Shuttle |
|---|---:|---:|
| Choose after each result | \(T_n\) | \(F(n)=T_n+\lfloor n/2\rfloor-1\) |
| Prescribe the whole list before the first reading | \((n-1)^2\) | \((n-1)^2\) |

At n = 4 the three distinct numbers are 6, 7 and 9. At n = 8 they are 28, 31 and 49. The pivot rule raises the adaptive optimum for n at least four but costs nothing for a fixed list. Set \(F(1)=0\).

### Lower bound from the trail

Answer clear whenever any remaining pairing permits that answer. Otherwise answer blocked. A block then reveals a pair already forced. At every stage the compatible secrets are exactly the perfect matchings left after deleting the clear edges. At the end there must be a unique one.

Relabel so that surviving matching is the diagonal. Direct an arrow \(i\to j\) for each undeleted off-diagonal pair. A directed cycle would let us exchange the partners around it. Thus a topological order exists, and all pairs below its diagonal must have been tested clear. These \(T_n\) cells form a triangle. Without a pivot restriction this bound is attained by settling one number at a time, trying all but one remaining letter if necessary.

Pick one occurrence of each triangular edge. Delete every other crossing from the log, leaving the retained portions as separate runs. If e crossings were deleted there are at most \(e+1\) runs. Each run is a walk, since every retained crossing was clear. In the triangular graph the degrees on **each** bank are \(0,1,\ldots,n-1\). Its \(2\lfloor n/2\rfloor\) odd-degree vertices must occur as endpoints of runs. Each run provides at most two endpoints. This forces \(e\ge\lfloor n/2\rfloor-1\), even if the player deliberately tests known pairs to obtain a release.

### How to attain the bound on larger boards

Carry information about the next number through a sweep. Maintain m unpaired numbers and m unpaired letters. One number A may already have t excluded letters. Start with \(m=n,t=0\). When just one candidate remains for A, record that pair and remove it without a test. Two completely unknown pairs need one test.

Otherwise choose a second number B. Hold one candidate for A in reserve and list its other \(k=m-1-t\) candidates in any order. Visit them once each, alternating the numbered ends A and B, **finishing at B** if nothing blocks. For odd k begin at A. For even k begin at the first letter and go to A. For example,

    k = 3     A → a → B → b → A → c → B
    k = 4     a → A → b → B → c → A → d → B

On the first block remove that pair. Keep the other number's exclusions except for the removed letter. Begin the smaller problem from a free start. If all crossings clear, pair A with its reserve. Keep B and its exclusions as the next A. The pin is already there. If the next walk must start at a letter, spend one crossing to that letter and ignore the report. A clear stroke leaves the pin there, and a block allows placing it there. If B was also settled, begin the reduced game on a remaining letter when that positioning stroke is needed.

**Cost proof.** With a free start the procedure uses at most \(F(m)\) crossings for \(t=0\), and at most

\[
F(m-1)+k \quad\text{for }t>0.
\]

The latter is at most \(F(m)-t\), with one extra crossing saved for even \(m\ge4\). The cases through m = 3 were given in the small solution. For the inductive step \(m\ge4\), both budgets can be written \(F(m-1)+k+\delta\), where \(\delta=1\) only when \(t=0\) and m is even, and zero otherwise.

* **A blocks.** Among the crossings so far in this sweep let h be their count and u the number of B exclusions that survive. On the i-th test of A, \(h-u\) is i, or \(i+1\) if B just cleared on that same letter. In the second case \(i<k\), since the last A crossing goes outward. Thus \(h-u\le k\). The rest costs at most \(F(m-1)-u\).
* **B blocks.** If u exclusions survive on A, then \(h-u\) is at most the number of B tests so far plus \(1-t\). At most one A test was lost on the removed letter. There are k B tests for odd k and \(k-1\) for even k. Therefore \(h-u\le k+\delta\). The same induction applies.
* **No block.** The sweep used k A tests and an odd number u of B tests, all on letters other than the reserve. The remaining problem has \(m-1\) pairs and u exclusions on B. If m is even, the next sweep has \(m-2-u\) odd, so it starts at the current pin. If m is odd, the next size is even and at least four. The extra crossing saved in the positive-exclusion bound pays for positioning. This also covers B being settled immediately, since then the remaining fresh size \(m-2\) is odd and its sweep starts at a letter. In either case the total is at most \(k+u+F(m-1)-u\).

These cases prove the upper bound. The procedure sometimes ignores an answer on a positioning stroke. Using the answer to shorten a particular play cannot beat the worst-case trail bound.

### Why a preset walk needs no extra crossings

The untested pairs must form a forest. A cycle among them has two alternating matchings, extendible with identical pairs on the other docks. Conversely two different secrets producing the same replies would differ on at least one such untested cycle. A forest on \(2n\) vertices has at most \(2n-1\) edges, so at least \((n-1)^2\) distinct tests are necessary.

For odd n omit one whole row and column. The remaining complete bipartite graph has even degrees and an Euler circuit. For even n leave a spanning alternating path untested. Its complement has two vertices of odd degree \(n-1\) and all others have degree \(n-2\). For \(n\ge4\) it is connected. Two components would require at least \((n-1)+(n-2)>n\) vertices on one bank. Thus an Euler trail uses each selected edge once. For n = 2 use the single remaining edge. After a block place the free pin where the prescribed walk continues.

## Checks and precedents

Run the [checker](../../lab/test_dock_probe.py) from the project root.

    py -3 -B lab/test_dock_probe.py -v

It verifies both contact triples, simulates all 46,232 secrets for sizes 2 through 8 while enforcing the pin rule, checks preset walks through size 7, and independently searches all adaptive choices through size 4 at the asserted budget and one crossing less.

The free-positioning adaptive result is [Mande, Sanyal and Zamaraev, Theorem 1.1](https://arxiv.org/abs/2507.03151). [El Ouali and Sauerland](https://arxiv.org/abs/2003.11538) study yes-or-no feedback on a whole guessed permutation. Here one probe addresses a single pair, and its result controls the next available positions. The pin rule, sweep and cost comparison are proposed puzzle results. They have been checked mathematically and in simulation. Reliability of a physical catch and historical priority remain open.
