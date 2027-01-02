# Bypass and the price of a silent tilt

On the following board every starting chamber can be solved blind in three moves. Yet the tempting three-move shortcut is the wrong choice when the keeper is allowed to skip three moves. Can you guarantee the goal in eleven calls?

~~~
oooo.....
o.oooo...
o.o.oooo.
ooooooooG
~~~

A single bead starts anywhere. Each o and G is open. Join exactly the adjacent open cells by horizontal and vertical passages. Tilt to a complete stop, with X right, Y down the page, x left and y up the page. Set the whole program before play. Each silent omission costs the keeper one and leaves the bead still. The player pays per call, sees nothing until the final chamber, and wins only at G. Reset by choosing a new hidden start. A successful program also gathers from any settled state after a mistake.

Use **xYX** without a keeper. Repeating each command four times takes twelve calls and survives three omissions. Instead use **XYXYXYXYXYX**. This eleven-command solution avoids the shortcut entirely.

## The corner theorem

Take a finite lattice board in any dimension with full signed axis slides. The start set is the whole board. Write $L_k$ for the minimum number of calls that guarantee a specified goal cell against up to $k$ omissions, taking infinity for impossibility. Exclude the one-cell and straight-line cases. On a line an endpoint costs $k+1$ if the board is one interval, and no other line goal works.

A *required direction* is a signed axis pointing from some cell toward the goal in that coordinate. If there are exactly two, reflect and relabel so they are X and Y. Then the entire board lies in a plane and G has both maximal coordinates. Call the optimum with only X and Y, without omissions, $H$. In every other case put $H=\infty$.

**Theorem.** For all $k\ge0$,
$$
\min\{3(k+1),H+2k\}\ \le\ L_k\ \le\ H+2k.
$$

When $H$ is finite, the exact cost is $H+2k$ for every $k\ge H-3$. If $H$ is infinite, the cost is always at least $3(k+1)$. This gives a gap in the possible long-run cost per omission. No such board has a limiting price strictly between two and three.

**One-budget test.** Suppose $L=L_0$ is finite. These are equivalent.

1. $L_k=L+2k$ for every $k$.
2. $L_k=L+2k$ just at $k=L-2$, with no assumptions about other budgets.
3. There is an ordinary optimum using only the two required directions, so $L=H$.

Indeed at $k=L-2$ the proposed cost is strictly below $3(k+1)$, forcing $H\le L$. Conversely $H=L$ gives equality by the theorem for $k\ge L-3$. At smaller budgets use the general [$L+2k$ lower bound](tilt_chain.md#a-lower-bound-for-arbitrary-tilt-boards). The test does not require running the large omission search. Once $H$ is known one only has to exclude an ordinary solution shorter than $H$.

### Classifying the board

A required direction needs at least $k+1$ occurrences. Otherwise deleting every one strands a starting cell on the wrong side of the goal coordinate. Thus below $3(k+1)$ only two directions can be required. With at least two varying coordinates those must be on different axes. Constant-axis commands do nothing and can be dropped.

In these corner coordinates, $H$ is finite exactly when no other cell is blocked in both positive directions. Such a cell could never escape. Conversely alternation of positive commands makes strict progress at least every two calls away from the goal. Consecutive equal letters have no extra effect. To compute $H$ take each possible initial phase of alternation, find the worst stopping time over all cells and choose the better phase. The [solver](../../lab/tilt_corner.py) does this in reverse coordinate order, using two run endpoints and two times per cell.

### Why alternation survives

When $H$ is finite take the best alternating start and make $H+2k$ calls. In any surviving word count its maximal runs of equal letters, subtracting one if it starts in the wrong phase. Give the empty word score zero. Erasing one letter can lower this score by at most two. An internal singleton can merge its neighbors, while losing the first run can also cost one phase correction. Therefore at least $H$ usable runs remain. After discarding at most the initial run they begin with the ordinary solution. Every possible position after that initial run was among the allowed starts. All later calls preserve the goal.

### Forcing a positive solution

Consider a winning program of length below $3(k+1)$ after removing constant-axis calls. Write its length $2k+m$. The two required directions consume at least $2(k+1)$ calls, so $2\le m\le k+2$. There are at most $m-2\le k$ negative calls.

We can delete exactly $k$ calls and partition the survivors into $m$ nonempty blocks. Each block uses a single axis. Every block except possibly the last ends in a positive call.

* With $r$ deletions and $s$ blocks remaining, maintain length $2r+s$ and at most $r$ negatives. While $s>1$, consider odd prefixes of length $2j+1$ for $j=0,\ldots,r$. One unsigned axis occurs at least $j+1$ times. Look at its $(j+1)$st occurrence.
* Reject a prefix if this letter is negative. All rejected prefixes charge different negative positions because the within-axis ranks differ. Thus some prefix succeeds. At the first success keep the first $j+1$ occurrences of the chosen axis, deleting the other $j$ calls of that prefix. The consumed prefix includes at least $j$ negative positions by the preceding failures, preserving the invariant.
* For the final block use the whole remaining odd word and the same within-axis rank, allowing either sign.

Successive calls on one axis act just like the last one, since every point on the same uninterrupted interval has the same two endpoints. Thus the compressed $m$ calls still solve from every start. If the final call is negative, remove it. Only G could have reached G through that call, by maximality of its coordinates. We obtained an ordinary positive solution of length at most $m$, proving the lower bound.

## Choosing when the shortcut loses

The Bypass family realizes the lower bound for **every** integer $H\ge3$. Set $d=\lfloor(H+1)/2\rfloor$. Use these open cells.

* Each row $0\le y<d$ has the isolated even columns $0,2,\ldots,2y-2$ and the interval $[2y,2y+3]$.
* Row $d$ contains the interval $[0,2d+2]$, with G at its right end.
* For even $H$ add the two cells $(0,-1),(1,-1)$.

After x the bead lies in an even column that continues down to the last row. Thus xYX solves, and repeating each of these three commands $k+1$ times works at cost $3(k+1)$.

To see the positive cost, start at $(1,0)$. The first useful move must be X to column 3. Each right endpoint $2y+3$ through row $d-3$ descends precisely one row before a gap, then X moves two columns. The endpoint on row $d-2$ descends to the last row, then X reaches G. This forces $X(YX)^{d-1}$. It suffices for every start on rows zero through $d$. An initial X puts each bead at a right endpoint, at G or in an isolated even column. The latter reaches G in YX. Right endpoints farther down the board need at most as many pairs. In the even case the new start $(1,-1)$ must first descend to $(1,0)$, and prepending Y handles the whole board. This proves the prescribed value of $H$.

Consequently
$$
L_k=\min\{3(k+1),H+2k\}.
$$
All boards in this family have ordinary optimum three. At $k=H-3$ the two strategies tie. Above it the alternating route beats the repeated shortcut, and below it repetition wins this comparison. This proves optimality without claiming a unique word. A designer can set the crossover independently of the ordinary optimum.

## Reproduction and limits

[CornerBlock in Lean](../../proofs/CornerBlock.lean) proves the compression bound, alternating upper bound and exact minimum with an ordinary three-call solution. It assumes two independent deficits, one positive repair per deficit, absorption of repeated calls on an axis and preservation of the goal under positive commands. [PlanarBoard](../../proofs/PlanarBoard.lean) derives these hypotheses from full slides on every board in which both axes vary and proves the one-budget test. [LatticeBoard](../../proofs/LatticeBoard.lean) says when H is finite, and [BypassBoard](../../proofs/BypassBoard.lean) proves the price of the family above for every $H\ge3$. Removing axes that never vary, the solver and the enumerations are outside Lean. See also [the enumeration](../spaces/bypass_count.md) and [higher-dimensional slope proof](corner_slope.md).

~~~sh
python -B lab/tilt_corner.py 5 -k 3
python -B lab/tilt_corner.py 5 --plate 0
python -B lab/tilt_corner.py 5 --plate 1
python -B -m unittest lab.test_tilt_corner
~~~

The [independent checks](../../lab/test_tilt_corner.py) enumerate all planar $3\times3$ masks with two varying axes and every ordinarily solvable goal. Among 772 pairs, 424 admit a positive solution after reflection and 348 fall outside. Full signed searches check budgets zero and one. The tests replay Bypass for $H=3,\ldots,12$ and $k=0,\ldots,11$, compare optima through $H=6,\ k=2$, check small signed compression examples and read the chamber and passage specifications back from the two nominal OpenSCAD halves.

The [tilt model](tilt_turn.md) assumes a completed full slide between calls. The physical interpretation requires a drive that realizes that transition, including reliable wall stops. Nothing here establishes that a rolling bead settles that way under uncontrolled hand tilts. The geometric checks are digital. No fabrication or player trial is claimed.

For context see [Tilt Automata](https://doi.org/10.4230/LIPIcs.SoCG.2026.44) on full tilts and [Volkov](https://arxiv.org/abs/1807.07048) on idempotent reset letters. The extra question here is how to force a prescribed corner despite adversarial omissions with an unrestricted signed alphabet. The board classification and switch construction are proposed results. Historical priority is open.
