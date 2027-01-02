# Synchronized tracks and sharp escape bounds

These are mathematical research notes, with proofs on paper. They have not been checked in Lean. The existence result has prior art. The extremal arguments below were derived for this project. Their historical novelty is unverified.

## Rules and costs

Fix integers \(H\ge1\) and \(n\ge1\). Track \(i\) is a finite word \(h_i(0),\ldots,h_i(L_i)\) in \(\{0,\ldots,H\}\), starting at 0 and ending at \(H\), with successive differences \(+1\) or \(-1\). **Strict endpoints** means every interior height lies in \(1,\ldots,H-1\). Side-by-side repeats of the same height are excluded. Repeated local maxima and minima are allowed.

A state is a tuple of indices of equal height. In one event, **each index independently** moves one place forward or backward and **all heights** change by the same sign. There is no waiting during an event. Start at all first indices and finish at all last indices. The joint graph is undirected. All bounds below concern this escape with no further obligations.

A bend is a reversal of the sign of the height change. A run is a maximal block of one sign. Track \(i\) has \(m_i\) runs and \(m_i-1\) bends in its own forward word. Every \(m_i\) is odd. On a joint walk, count unit events and monotone runs separately. The two optimization problems minimize over all valid escapes. Neither cost measures hand gestures or subjective difficulty.

## Why escape exists

This part allows additional interior visits to 0 or \(H\). At a state let \(d_i^+\) and \(d_i^-\) count the adjacent indices of track \(i\) one level higher and lower. The joint degree is

\[
\prod_i d_i^+ + \prod_i d_i^- .
\]

At an internal height, each sum \(d_i^++d_i^-=2\), so the two products have equal parity. At 0 or \(H\) the degree is \(2^r\), where \(r\) counts coordinates at interior indices. Exactly the start and finish have odd degree. Every connected component of a finite graph has an even number of odd-degree vertices, so these two vertices are connected.

The endpoint restrictions matter. Allowing the first track to go below 0 in the pair \((0,-1,0,1)\), \((0,1)\) leaves no first move. Requiring every index to advance together would also change the problem.

Existence gives no guarantee that every equal-height tuple is reachable. Write a track by its successive turning heights between implicit endpoints, interpolating all unit steps.

- At \(H=4\), tracks with turns \((2,1)\) and \((3,2)\) have an isolated tuple of zero-based indices \((2,4)\). A peak meets a valley.
- At \(H=5\), tracks \((3,1)\) and \((4,2)\) have 17 joint edges. Four form the separate cycle \((2,6),(3,5),(4,6),(3,7),(2,6)\). The terminal component is a 13-edge path.

## Two counting tools

A tuple of local runs determines a cell. Intersect their closed height intervals. At each height in this intersection there is exactly one position in each chosen run. The resulting joint cell is empty, a point, or a monotone path. Each unit edge belongs to one cell. A common monotone run cannot switch cells because a local bend forces a height reversal.

If a shortest event walk uses a cell in two separate blocks, replace the portion from the beginning of the first to the end of the second by the direct monotone connector in that cell. The original portion reversed height, so it was longer. Consequently a shortest event walk uses at most \(\prod_i m_i\) runs. Counting only cells with positive-length intersections improves the bound.

For the band between \(h\) and \(h+1\), let \(c_i(h)\) count the local crossings in either direction. The total number of joint edges is

\[
E=\sum_{h=0}^{H-1}\prod_i c_i(h).
\]

This counts the entire graph and is an upper bound on shortest escape length. If endpoints are strict and **no two different tracks turn at a common height**, sort \(m_1\ge\cdots\ge m_n\) and write \(P_j=\prod_{i=1}^j m_i\), \(P_0=1\). A track crossing a band more than once has a trough at or below \(h\) and a peak at or above \(h+1\). These heights are distinct across active tracks. At most \(b=\min(n,h,H-1-h)\) tracks can be active. The band contributes at most \(P_b\). The next construction attains every one of these bounds when \(H\ge2n+1\).

## An exact family with nested turns

Take \(H\ge2n+1\). On track \(i\), indexed from 1, repeat the pair of turns \((H-i,i)\) exactly \((m_i-1)/2\) times. Append the final climb to \(H\). A track with \(m_i=1\) goes straight through.

Between levels 1 and \(H-1\), track 1 supplies \(m_1\) complete passes. All inner tracks, trimmed by one edge at each end and shifted down by one, form the next smaller nested puzzle. They have unique endpoints at the trimmed boundaries. Therefore each outer pass carries its own copy of the inner graph. Consecutive copies share exactly the alternating terminal vertex. With zero tracks interpret the unconstrained height interval as a straight path. Induction makes the entire joint graph a path.

For total events \(T\) the recurrence is \(T=2+m_1 T_{\rm inner}\). The two boundary steps merge into the adjacent runs. The copies reverse direction at their joins. Thus the unique simple escape takes

\[
T=2\sum_{j=0}^{n-1}P_j+(H-2n)P_n,\qquad
\text{runs}=P_n .
\]

For \(H=2n+1\) and \(m_i=3\) this gives exactly \(2\cdot3^n-1\) events and \(3^n\) runs. At depths 1, 2 and 3 the event counts are 5, 17 and 53. Sorting the largest run counts outermost maximizes the displayed length for given counts, by comparing adjacent swaps.

## Exact worst case at a fixed total bend budget

Assume strict endpoints from here on. Let \(F_H(M)\) be the largest **minimum event count** among all finite families with at most \(M\) local bends in total. Allow any finite number of tracks. Round \(M\) down to an even nonnegative integer. The maximum exists since straight tracks can be removed or represented by a single straight track, and all remaining words have bounded run counts and heights.

**Theorem.** The following recurrence is exact.

\[
F_1(M)=1,\quad F_2(M)=2,\qquad
F_H(M)=\max_{\substack{0\le x\le M\\ x\ {\rm even}}}
\left[2+(1+x)F_{H-2}(M-x)\right]\quad(H\ge3).
\]

Denote the right-hand recurrence evaluated from its base cases by \(B_H(M)\). It is nondecreasing in \(M\) by induction and in \(H\) by comparing adjacent recurrences starting at \(1,2,B_3\ge3\).

### Upper bound by decomposing the tracks

The first and last events are forced. Cut the remaining part of every track at all visits to levels \(1,H-1\). Call these levels the two sides.

- A **bridge** goes from one side to the other. It is a strict-endpoint problem of height \(H-2\).
- A **loop** returns to its starting side without reaching the other side or revisiting the starting side in its interior. Its amplitude \(d\), the greatest distance from that side, satisfies \(1\le d\le H-3\).

On track \(i\) the number \(r_i\) of bridges is odd and positive. Let \(l_i\) count its loops. Split each loop once at its first farthest visit in the direction used to plan it. Plan the terminal loops after the last bridge in reverse, so their split is at the **last** farthest visit in forward order. Plan all other loops forward. The resulting \(p_i=r_i+2l_i\) pieces join at \(p_i-1\) actual bends. Put \(x=\sum_i(p_i-1)\), an even number. Across all pieces at most \(M-x\) internal bends remain.

Let \(R=\max_i r_i\). Synchronize exactly \(R\) bridge traversals. After clearing its initial loops, each track makes \((R-r_i)/2\) extra round trips on its first bridge, then traverses that bridge forward for the regular itinerary. During those round trips it parks on the bridge at each intermediate side visit while other tracks play loops. It defers every loop beyond that bridge until the regular forward traversal is complete. Each joint bridge is a smaller problem with at most \(M-x\) internal bends. Reversing the local order or reflecting the height coordinate preserves these counts.

At a side play pending loops one track at a time, returning all other indices to their prior positions. The following schedule provides each waiting track with an available path to the required amplitude.

1. Initially choose the smallest amplitude among the currently first pending loops. Every other track faces a loop of at least that amplitude or a bridge. Repeat after each loop.
2. At an internal side visit, process each track's whole block of loops before starting the next track's block. Waiting tracks have an adjacent incoming or outgoing bridge. They can traverse that bridge in either index direction.
3. At the final side, use the initial procedure on the reversed tracks and reverse the resulting schedule.

For a loop of amplitude \(d\), measure height from its own side. Each waiting track uses the prefix to its first visit to \(d\) on the available path. This lies inside one bridge or the first piece of a pending loop. Synchronize the active first ascent with these prefixes. This is a strict problem of height \(d\).

The return piece may revisit \(d\). Reverse it so it goes from 0 to \(d\). Pair it with the same waiting prefixes. **Append one virtual step from \(d\) to \(d+1\) to every word in this subproblem.** Every word already ends uphill, so no bend is introduced. Height 0 is unique in each word because the active loop does not revisit its side and the waiting prefixes were chosen within one block. The appended summit is unique, and \(d+1\le H-2\). Apply the smaller strict-endpoint bound. A shortest walk to the common summit reaches that leaf only on the last step. Removing that step leaves precisely the required tuple of original ends, even if an earlier index also had height \(d\). Reverse this walk to complete the return. The virtual step is never performed in the original puzzle.

Each synchronized piece uses at most one subinterval of one piece per track. Reuse on different calls is harmless because the bend budget bounds each individual call. The number of calls is

\[
R+2\sum_i l_i\ \le\ 1+\sum_i(r_i-1)+2\sum_i l_i=1+x .
\]

By induction, each costs at most \(B_{H-2}(M-x)\). Restoring the two boundary events proves \(F_H(M)\le B_H(M)\).

### Attainment and scaling

Choose a maximizing \(x\). Add an outer track with \(x/2\) pairs \((H-1,1)\). Shift an optimal nested inner family of height \(H-2\) up one level and add a straight first and last edge on each track. There are no new bends in those extensions. Every outer pass forces a full traversal of the inner puzzle, in alternating directions. The path construction proves the reverse inequality. Base cases use straight tracks. This proves equality even when arbitrary families with coincident turns are permitted.

For fixed \(H\), put \(k=\lfloor(H-1)/2\rfloor\). The recurrence gives growth of order \((M+1)^k\) with constants depending only on \(H\). For the upper bound expand at most \(k\) factors, each at most \(M+1\). For the lower bound distribute the bend pairs approximately evenly across \(k\) nested layers. At \(k=0\) the answer is constant. When the height grows with the number of tracks the exponential nested example applies instead.

For the separate objective of minimizing runs, the worst minimum has the same recurrence with base 1 at heights 1 and 2 and with the additive 2 omitted. Initial and final steps merge with the first and last runs, and concatenating calls adds at most their run counts. Nested copies attain equality. For \(k\ge1\), write \(M/2=kq+r\), \(0\le r<k\). The maximum product is

\[
(2q+1)^{k-r}(2q+3)^r .
\]

Transferring a pair from a factor at least four larger than another increases their product. At \(H=7,M=6\), run counts \((3,3,3)\) attain 27 runs and 53 events, while \((5,3,1)\) attain the larger worst-case event count of 57 with 15 runs.

## Upper bound with a run cap on each track

Let every \(m_i\le m\), with \(m\) odd. The following is an **upper bound** in general. Define \(U_0=0,U_1=1,U_2=2\), suppressing their budget and cap arguments. For \(H\ge3\) set

\[
U_H(M,m)=\max_{\substack{0\le x\le M\\ x\ {\rm even}}}
\left[2+s U_{H-2}(M-x,m)+(1+x-s) U_{H-3}(M-x,m)\right],
\quad s=\min(m,1+x).
\]

The sequence is nondecreasing in height by induction. To justify the smaller height for loops, refine their decomposition. Split a loop at **all** visits to its farthest height. The first outward and last return pieces have strict endpoints. Between these visits lie smaller loops based at the farthest height, which can be split the same way. The amplitudes strictly decrease. If there are \(N_i\) loop nodes on track \(i\), this gives \(p_i=r_i+2N_i\) strict pieces joined at actual bends, again with \(x=\sum_i(p_i-1)\).

Use the same schedule. During a nested loop, each waiting track can move back along its previous outward prefix toward the previous side. Its first visit to the smaller amplitude gives a strict prefix inside the same piece. The entire lift now uses \(R\) bridges of height \(H-2\) and \(2\sum_i N_i\) sweeps of height at most \(H-3\). All subtracks respect the original run cap. The total number of calls is at most \(1+x\), and \(R\le s\). Bounding at most \(s\) calls by the taller bound gives the formula. When \(m\ge M+1\) this reduces to the exact unrestricted recurrence.

### A sharp three-track example

At \(H=5\) with three tracks of at most five runs each, \(M\le12\). Substituting into the cap recurrence gives the following candidates.

| \(x\) | 0 | 2 | 4 | 6 | 8 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Bound | 9 | 23 | 37 | 41 | 45 | 39 | 33 |

The upper bound **45** is attained. Use turns \((4,1,4,1)\), \((3,2,3,2)\), and \((3,1,3,1)\). The first track forces five complete passages between 1 and 4. The second has a unique index at each of 1 and 4, seven events apart. The third needs two length-four loops from 1 back to 1 before the first visit to 4. Those eight events precede the last 1 before the first 4, so they do not overlap any charged passage. Including the boundary steps gives \(2+5\cdot7+8=45\).

Removing the five-run cap while keeping \(M=12,H=5\) gives **65**, attained by nested counts \((7,7)\). These are different search domains.

## Translation to other media

For a continuous interpolation with unit-slope segments and a shared height, the open band between successive integers is a disjoint union of open intervals indexed by local edge tuples. Each interval joins its integer-level endpoint states. A continuous escape projects to a graph walk after dropping partial excursions that return to the same endpoint. Its total variation in height is at least the number of full band passages. Infinite variation cannot improve a finite optimum. Interpolating a graph walk realizes equality for the ideal model.

A fixed-height motion may be contracted for ordinary escape when its allowed positions form a connected, traversable set and the incident moves can be joined through it. A checkpoint depending on a precise pose must be tested inside that set. Track clearance, tilt, finite pin thickness, lifting, and friction require a separate physical analysis.

One useful redundancy check follows from path homomorphisms. If walking the forward height word of A on B can take B from start to finish, fix such a walk. It maps each A index to a B index preserving height and adjacency. Any joint solution containing A can therefore carry B at no extra cost. Projection in the other direction proves equality of escape optima with and without B. A checkpoint that reads B can invalidate this pruning rule.

## References and scope

- [Igor Pak, Lectures on Discrete and Polyhedral Geometry, §5.4 and exercise 5.24](https://www.math.ucla.edu/~pak/geompol8.pdf#page=44) gives the piecewise-linear mountain-climbing result and its extension to finitely many climbers.
- [Barto, Kozik, Maróti and Niven, CSP Dichotomy for Special Triads, proof of Lemma 2.1](https://www.karlin.mff.cuni.cz/~barto/Articles/CSPspecialTriads-final.pdf#page=4) gives the discrete perspective using a common path mapping to several minimal oriented paths.
- [Tamás Keleti, The Mountain Climbers’ Problem](https://keletita.web.elte.hu/papers/mountain.pdf) discusses the limits of the continuous version, including a plateau paired with infinitely many oscillations.

The extremal bounds above use finite unit steps, independent index choices, strict endpoints, and plain escape. No claim is made here about optimal checkpoint routes, arbitrary continuous mechanisms or printed performance.
