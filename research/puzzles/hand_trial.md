# Night Line

**Move the last railway signal all the way right. Return all the others to the left. Keep a single continuous track.**

Four signals begin on the left. Each has three stops. A signal parked in the middle holds one of your keys until you move it out. With one key the shortest solution takes 30 clicks. With two keys it takes 20. You still move just one signal at a time.

The difference grows quickly. On ten signals the corresponding prices with one and five keys are **2,046 and 110**. The track stays the same. There is a sharp threshold for getting the full saving, and one strategy simultaneously minimizes travel on every signal.

## A hand trial with four pieces and two keys

Use four counters in four parallel rows of three spaces each. Number the rows 1 through 4 from top to bottom. Put two loose washers beside the board. The washers are keys. Start with the counters on the left.

~~~text
   Start      Finish
   L C R       L C R
1  ● · ·       ● · ·
2  ● · ·       ● · ·
3  ● · ·       ● · ·
4  ● · ·       · · ●
~~~

1. Slide one counter a single space. Entering the center takes a washer from the supply. Leave it on that counter until it exits the center, then give it back.
2. After each click, every center counter except the first row must have a right counter in the row directly above.
3. For each such center counter look farther up, past its supporting right counter. Every earlier right counter must also have a center counter directly below it.

On four rows these last two checks say exactly that the track is one loop. For instance, **RCRC** is legal. Slide the second counter either way and the circuit breaks. A player can discover why leaving the second key in place helps. Reject illegal attempts, restore the previous position and count only accepted clicks. Reverse a solution to reset. Try it again with just one washer.

**Scope of the shortcut.** Step 3 is specific to four rows or fewer. The general rule below allows some paired exceptions, beginning at five. No track drawing is required to play with counters.

### Solution

A plus sign moves one click right, a minus sign one click left. Here are four successive groups, with the resulting positions.

~~~text
+1 +1 +2 +2              RRLL
-1 +3 +3 +1              RRRL
-2 +4 +4 +2              RRRR
-1 -3 -3 +1 -2 -2 -1 -1  LLLR
~~~

The move at which signal 4 first reaches center gives RCRC. Both keys are in use. Resolve the lower pair first.

## One track with three-position switches

An alternative tabletop model uses strips of route diagrams sliding behind windows. Each window exposes one of three panels, L, C or R. On each panel are three sites A, P and Q, each with four fixed ports. A site always connects the four ends in two separate pairs. Draw a bridge at any crossing. A crossing has no turnout. Wires between sites are fixed. The goal, key and click rules are the same as before, with one test after each click. **Trace from a marked spot along the joined track. It must visit every stretch of track before returning.**

Here is a complete wiring recipe. Follow this circular order, joining each visit to the next with one stretch of track, including the last to the first.

~~~text
A1 A1  A2 Q1 A2 P1  A3 Q2 A3 P2  A4 Q3 A4 P3  Q4 P4
Q4 Q3 Q2 Q1  P4 P3 P2 P1
~~~

For each site write $a,b$ on the incoming and outgoing ends at its first visit and $c,d$ on those at its second visit. A repeated name in this list visits two distinct pairs of ports. Draw the following connections on the three panels of signal $i$.

| Position | $A_i$ | $P_i$ | $Q_i$ |
|---|---|---|---|
| L | $ab,cd$ | $ab,cd$ | $ab,cd$ |
| C | $ad,bc$ except $ac,bd$ at $i=1$ | $ab,cd$ | $ab,cd$ |
| R | $ab,cd$ | $ac,bd$ | $ad,bc$ |

All three sites of a signal are on the **same** strip. The player cannot change individual sites separately. All decisions occur at aligned stops. A paper strip with three pictures in a sleeve and a loose washer on its center setting suffices as an ideal rule model. The player checks continuity. There is no claim of a working interlock that blocks wrong moves. A partially exposed picture has no assigned state and must be aligned before touching another strip.

For general $n\ge1$, begin the circular list with $A_1,A_1$. In increasing order for $1\le i<n$, append $A_{i+1},Q_i,A_{i+1},P_i$. Append $Q_n,P_n$, then all the Q's in descending order, then all the P's in descending order. This takes $3n$ sites and $6n$ fixed stretches. The single-track condition by itself accepts every setting made entirely of L and R. The challenge comes from passing through C.

## Reading the track without tracing it

Read the positions top to bottom. Each C after the first row requires an R immediately above it. Mark each R followed immediately by a C. Then ignore all letters except R, retaining their marks. **Each consecutive run of marked R's has to be even in length, except that a run at the very beginning may have either parity.** This and the predecessor check are necessary and sufficient.

For four rows a run after an unmarked R has room for at most one mark, giving the short rules above. For five rows, RRCRC contains an unmarked R followed by two marks. It makes a single track. Its neighbor RRCRL has just one mark after an unmarked R, and fails.

### Proof from the wiring

Use the binary interlacement test of [One Necklace](weave_puzzle.md#read-the-seams-around-the-cord), an application of [Traldi, Theorem 4](https://arxiv.org/pdf/0903.4405#page=4). Keep just the sites changed from the L pairing. A binary matrix has an off-diagonal one when the two sites alternate in the circular list, and a diagonal one for a changed $ac,bd$ pairing. The number of circuits is one plus its nullity over $\mathbb F_2$.

The P's do not alternate among themselves, and neither do the Q's. $P_i$ alternates with $Q_j$ exactly for $j\le i$. Site $A_1$ is isolated with a one on the diagonal when selected. Each other $A_i$ alternates only with $Q_{i-1}$ and has zero diagonal. This already forces the predecessor rule by excluding a zero row.

Take the R positions in increasing order, say there are $m$ of them. The selected P and Q sites, in that order, give the invertible block

$$
D=\begin{pmatrix}I&U\\U^t&0\end{pmatrix},
\qquad U_{ij}=[j\le i]\quad(1\le i,j\le m).
$$

The lower right block of $D^{-1}$ is $U^{-1}(U^{-1})^t$. The inverse $U^{-1}$ takes successive differences, with ones on the diagonal and just below it. Thus the lower right block is the adjacency matrix of a path with a single diagonal one at its first vertex, or the empty matrix for $m=0$.

Eliminate $D$. Every remaining A except the independent $A_1$ selects exactly the Q of a marked R. The Schur complement therefore restricts this path matrix to the marked vertices. Its blocks correspond to consecutive runs. Expanding a path determinant at its last vertex reduces its size by two, with the empty determinant one. The size-one determinant is one for the initial run and zero for every other run. This proves the rule.

## A sharp key threshold

Number the signals from 1 to $n$. Count a click in either direction equally. Let $k\ge1$ be the key supply. From all L to just the last signal R, the following hold.

* For one key the minimum is $2(2^n-1)$ clicks. Signal $i$ needs $2^{n-i+1}$ clicks.
* With any number of keys signal $i$ needs at least $2(n-i+1)$ clicks. All these lower bounds can be attained together **if and only if** $k\ge\lceil n/2\rceil$. Thus the unrestricted optimum is $n(n+1)$.
* In both solved regimes multiply each individual count by any nonnegative price for that signal and sum to obtain the minimum price. The strategies work simultaneously for every such price list.

### One key

Whenever a signal is in C, only it can move. Between all-end settings an effective change therefore takes two clicks on the same signal. Signal 1 can always change. For $i>1$ the single mark must begin the R list, so signal $i-1$ is R and every earlier signal is L. Conversely those conditions suffice in either direction.

These are the classical [Chinese Rings rules](https://puzzles.schwandtner.info/compendium/definition.html). To see the count, list the stable words of length $n-1$ in path order, initially all L and finally only signal $n-1$ right. Append L to each word, then append R to the same words in reverse order. The only edge between the two copies is at the join, precisely where the last signal can change. Beginning with L,R for one signal, this gives a path through all $2^n$ stable words. The goal is the far endpoint. Each older signal's count doubles on adding a signal, and the new one costs two clicks. See also [Hinz on Gros's solution, Theorem 3 and Section 3.2](https://doi.org/10.2478/rmm-2026-0004).

### What even unlimited keys cannot do

**Two necessary conditions for a click.** Moving signal $j>1$ requires $j-1$ at R. Moving $j>2$ also requires $j-2$ away from R. Both conditions apply on entering and leaving C.

For the second condition, suppose both predecessors are R. At the C endpoint, $j-2$ is unmarked and $j-1$ starts a noninitial run. This run must have even positive length. Signal $j+1$, if present, cannot be C at that endpoint. Changing $j$ from C to L removes the first mark of the run and leaves the rest odd. Changing it to R does the same and inserts another unmarked R immediately before that odd remainder. Both fail. Reversibility proves the entering case too.

**Between clicks on consecutive signals $j,j+1$ every signal below index $j$ must move.** Indeed, signal $j-1$ must change from R to something else between them. Apply the same argument to the clicks on $j-1,j$, in either time order, to get a click on $j-2$ in the interval. Continue down to 1.

Consider the first clicks on signals $1,\ldots,n$. They occur in that order since a predecessor must already have reached R. Before the first click on $i+1$, signal $i<n$ has already moved at least twice. Between the first clicks on $j,j+1$ for each $i+1\le j<n$ it must move again. This gives at least $n-i+1$ clicks on $i$ before the first click on $n$. Apply the same argument backwards from the finish, where the lower signals also start at L. It gives the same count after the last click on $n$. The two regions are disjoint, and $n$ itself needs two clicks.

At equality, signal $i<n$ is R at the first click on $i+1$. It has exactly one click in each subsequent interval up to the first click on $n$. Hence its position alternates R,C at the first clicks of the later signals. To see why it cannot fall to L, use the same nested interval argument as above. Between the first clicks on $j,j+1$ with $i<j$, there is a click on $i+1$ in the closed interval. Signal $i$ must be R at that instant. Its single click in the interval therefore has R as one endpoint. Consequently the first click on $n$ parks $n,n-2,n-4,\ldots$ simultaneously in C. This needs $\lceil n/2\rceil$ keys.

### A matching route

Build a solid prefix of R's one signal at a time. At stage $j$, the first $j-1$ signals are R.

1. Park signals $j-2,j-4,\ldots$ down to the last positive index, moving them **in increasing index order** from R to C.
2. Advance $j$ twice to R.
3. Restore the parked signals in decreasing order.

Throughout the outward parking steps the marked R's form an initial run. Signal 1 may also be C. Advancing $j$ to C extends this same pattern, and continuing to R removes its last mark if any. Restoration shortens the run. The key usage at stage $j$ peaks at $\lceil j/2\rceil$.

After stage $n$, undo stages $1$ through $n-1$ in reverse order, leaving $n$ right. Appending an unmarked R preserves the run rule in every state of this return. Each $i<n$ pays four clicks for its own forward and reversed stage, four more at every $j=i+2,i+4,\ldots<n$, and two more if the progression hits $n$. These total $2(n-i+1)$, with two for the last signal. This proves attainability and the threshold.

## Checks and next questions

The [constructor](../../lab/hand_trial.py) gives signed moves and a wiring list. Its optional breadth-first search counts circuits directly by following the physical pairings. These are exact minimum clicks for small intermediate key supplies.

| Signals | One key | Two | Three | Four |
|---:|---:|---:|---:|---:|
| 4 | 30 | 20 | 20 | 20 |
| 5 | 62 | 32 | 30 | 30 |
| 6 | 126 | 52 | 42 | 42 |
| 7 | 254 | 84 | 58 | 56 |
| 8 | 510 | 132 | 82 | 72 |

~~~text
python -B lab/hand_trial.py
python -B lab/hand_trial.py --size 6 --keys 2 --search
python -B lab/hand_trial.py --size 10 --keys 1 --summary
python -B -m unittest lab.test_hand_trial
~~~

The [tests](../../lab/test_hand_trial.py) compare the run rule against direct tracing on all 9,840 settings for sizes one through eight. They also check each signal individually with all others free through size six. No closed formula for all intermediate key counts is established here. In particular, the table does not determine the growth rate for two keys.

The [single-seam solution](weave_puzzle.md#an-exact-price-for-borrowing-seams) and its [symmetric reversal precedent](https://arxiv.org/pdf/2302.03797#page=11) permit one site to change independently. Grouping three sites on one strip changes which exchanges are available and makes the middle position consequential. Chinese Rings, Gray ordering and multistate puzzle pieces have long histories. See the [mechanism catalog](https://puzzles.schwandtner.info/compendium/puzzles.html). The project proposal here is the specific circuit, its simultaneous travel bounds and the key threshold. Historical priority has not been established. These are proofs for discrete rules and digital checks. [Lean](../travel/night_formal.md) checks the prices from the run rule onward, and the wiring argument is a written proof. No physical build, drop test or player trial has been performed.
