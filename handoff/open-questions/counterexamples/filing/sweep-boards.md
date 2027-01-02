# Boards, gates and puzzles: an independent sweep of unchecked proofs

Every check below uses code written from the statement, without the project's solvers. Ranges are exact. A finite search proves nothing outside its range.

## rings, `research/puzzles/breakwater.md`: SURVIVED

Claim: for 2 < R < 3/sqrt(2) the fewest removals r satisfy ceil(n/2) <= r <= n, exactly 2^(n+1) tilings reach r = n, and for n >= 3 exactly eight of them pass the small puck.
Searched: every tiling for n = 1, 2, 3 at R = 2.06 and a = 1.8, that is 2, 196 and 75,272 tilings, each with every set of at most two deletions. The note had enumerated only n = 2. Separation was decided by odd cycles among overlapping disks. Results: 2, 8 and 16 maximal tilings, with 0, 4 and 8 passing the small puck. At n = 3 all other 75,256 tilings have r = 2, and every maximal one keeps ring 3 closed.

## hand_echo, echo_count, `research/puzzles/hand_echo.md`: SURVIVED

Claim: 2m+e visits with two clips, 2m with three, and a closed count of shortest two-clip programs.
Searched: every goal on 4 to 8 boxes with two clips (20,160 even goals at eight boxes), both the cost and the count. Every goal on 4 to 7 boxes with three clips and on six boxes with four clips. The value 1,536 for four disjoint swaps is confirmed by the full search.

## hand_switch, `research/puzzles/hand_switch.md`: SURVIVED

Claim: d(n-d) clicks and h(n-1) tips, with exactly 2^(h+1) shortest programs, and the one-way and one-wing variants.
Searched: every span for n <= 9 with h = 1, n <= 7 with h = 2, n <= 5 with h = 3, in all four variants (116 cases). Non-coprime spans are infeasible in all of them.

## hand_shuttle, shuttle_design, `research/puzzles/hand_shuttle.md`: SURVIVED

Claim: T1, T2, T3 for all layouts with three runs, the list of optimal layouts for n >= 8 and the joint deadline law.
Searched: all 785 unordered layouts for 3 <= n <= 30 for one and two windows, and up to n = 14 for three windows.

## hand_resume, bell_price, bell_clock, `research/puzzles/hand_resume.md`: SURVIVED

Claim: an odd number M of matched squares, 3M ordinary programs over three laps, the early count, and worst price 4q+2s.
Searched: boards (n,h) = (5,2), (7,2), (5,3), (9,2), (7,3). On each the hardest score for 1 to 5 or 7 laps, and 25 random scores.

## delay_colors, delay_growth, delay_pattern, `research/boards/delay_colors.md`: SURVIVED

Claim: growth of the slot count is exponential exactly when a strongly connected component has two same-letter predecessors of one target, and otherwise polynomial with the stated integer degree. Closed binomial counts for ordered patterns.
Searched: about 1,670 random reachable machines with 2 to 6 states and 1 to 3 letters, comparing the predicted degree with the recurrence at 256 and 512 steps. The sample holds degrees 0 to 4 and 791 exponential cases. Pattern counts: every pattern over three letters of length 1 to 6, up to renaming the first letter, for limits 0 to 10 (4,004 cases). The note had tested two letters only.
Scope: the slot recurrence itself was read and not recomputed from machines.

## branch_dfa, branch_sink, `research/boards/branch_dfa.md`: SURVIVED

Claim: k+1 branches are needed exactly when some closed component has one incoming letter per state and is entered on a matching letter. The same test decides every width vector whose reciprocals sum to one.
Searched: 5,000 random minimal machines with 3 to 7 states and 2 to 4 letters, 239 of them obstructed, against a linear program for equal widths and for (2,3,6), (2,4,4), (6,2,3) and (2,4,8,8). No obstructed machine lies below the stated size N(k). The note had tested three states and two letters only.

## spine bounds, `research/boards/spine_bounds.md` (spine_gap and the exact families): SURVIVED

Claim: L = q+(k-1)(q-1) for complete loopless graphs, hq+a and (h+1)q for complete bipartite graphs, q+(k-1)tau <= L <= kq in general, with equality on the left at k = 2.
Searched: complete graphs to q = 5, bipartite graphs to sizes 3 and 4 with k <= 6, and 300 random graphs with q <= 4 and k <= 4. Lengths up to 6 were confirmed by trying every word.

## weave_puzzle, weave_price, `research/puzzles/weave_puzzle.md`: SURVIVED

Claim: the cheapest solution costs |X| plus twice the least helper set whose union with X has a lit vertex in every component.
Searched: 410 random symmetric binary matrices of size 5, 6 and 7 with every target set (20,800 targets), unit prices, against a search of the legal states. The note had tested size 4.

## flat_puzzle, `research/puzzles/flat_puzzle.md` (bank and challenge theorem): SURVIVED

Claim: least price min(2k(q+2), 2k+q(q+5)), and 2q+1 forced presses when the second price is strictly smaller.
Searched: every n = 2m up to 16 and every 1 <= q < m (28 cases) over all press sets. The strict test of the bank was checked against every functional up to n = 10.

## counterweight, `research/puzzles/overlays.md`: SURVIVED

Claim: least scale n-g, price 2+2(pq+n)/g, one shortest schedule, and 2^(k-1) schedules with k extra notches.
Searched: all ring pairs 1 <= p, q <= 13 (169 pairs), every capacity from n-g-1 to n-1 and every allowed k. The binary reader was not tested.
