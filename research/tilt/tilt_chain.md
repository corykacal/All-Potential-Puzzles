# Blind staircases and the shortest script that tolerates omissions

A keeper can silently skip up to $k$ instructions. Pay one per instruction issued, including skips. Choose the entire program before learning any results. How short a script guarantees that every bead reaches the top?

**Example.** Move up once, climb four alternating right-forward pairs and move up again. On this ten-step route the minimum lengths for zero through six omissions are **10, 14, 18, 22, 25, 28, 31**. Each extra omission costs four at first and only three afterwards. Making the stairs longer can delay the change by any prescribed amount.

## Two realizations

A track is a nonempty word $w$. A follower waits for its next symbol. When that symbol arrives it advances one place. It ignores other symbols and remains at the end after finishing. A script solves it from any starting position just when it contains $w$ as a subsequence. Use one or several followers sharing all commands. A common failure of a whole command is allowed. Allowing each follower an independent set of up to $k$ failures gives the same requirement, since any failure of the goal is witnessed on a single track.

* On a table, write one symbol per square on a strip and put a counter on an unknown square. Upon each call a keeper advances it if the current symbol matches. Win by getting every counter off the end. Slide counters back to reset. This allows arbitrary alphabets.
* For three positive axes X, Y, Z with consecutive letters distinct, take successive unit steps along the word. Any two positions have Manhattan distance equal to their separation along the word. Thus only consecutive chambers touch, and no command can pass two bends. Put one bead per track, separate tracks by an empty column and use the [solid chambers](tilt_solid.md). Wait to settle. A positive tilt implements exactly the follower. Even if negative tilts are allowed, every play from the bottom must take all the positive steps in order by first arrivals. Discarding all negative commands therefore preserves a win, including every deletion test. To reset, reverse the forward script and negate each command. From the top this includes the required reverse word.

Only the final positions count. No sounds, intermediate readings or adaptive commands. The same solution works for every hidden start.

## The inverse problem

Fix a finite nonempty collection of words on $m$ symbols, all used. Let $L_k$ be the shortest script length surviving any $k$ or fewer deletions. Write $D$ for the total length of the words.

**Eventual length theorem.** $L_k-mk$ is nondecreasing and eventually constant. Its final value $B$ can be computed without a deletion budget. Place each symbol on a clock with period one, all phases distinct. For each symbol keep a finite nonempty consecutive interval of its ticks. Sort all retained ticks by time. Minimize their total number over choices for which every target word embeds in the resulting list. The minimum is $B$. In particular
$$
L_k=mk+B\quad\text{whenever}\quad k\ge D^6.
$$
This is a sufficient cutoff. For a single word on three axes there are just two cyclic orders to test. Each takes linear time.

### The known forward test

Given a script $v$, a word $w$ of length $d$ survives up to $k$ omissions iff there are script positions $p_{i,t}$ for $1\le i\le d$, $0\le t\le k$ with symbol $w_i$, increasing strictly along either index with the other fixed.

This is the role-disjoint copy criterion of [Ron and Rosin](https://doi.org/10.1137/1.9781611976465.22), also described with ordering in [Cohen Sidon and Ron](https://link.springer.com/article/10.1007/s00453-024-01233-4). Their uniform substitution distance times script length equals the minimum number of deletions to avoid the pattern. A successful substitution set can be deleted. Conversely fill deleted positions with any symbol different from the next symbol required by greedy matching, adding an unused symbol if needed.

Here is a direct proof. For budget $t$ take the latest possible greedy completion position of each prefix over all sets of at most $t$ deletions. These values increase strictly in $i$ by using the same adversary for the longer prefix. They increase strictly in $t$ since one can delete the endpoint of a worst prefix, forcing its greedy completion later. Conversely follow column zero. Whenever the next position is missing switch to the next column for this same letter. Both kinds of step strictly advance, so each deletion is charged at most once.

Use separate arrays for each target. Delete the last occurrence of every symbol from a shortest winning script. The first $k$ columns for every word survive since they have later matches at the same role. Thus $L_{k-1}\le L_k-m$.

### Constructing the shortest long-run script

Retaining $D$ full periods suffices, so $B\le mD$. Extend the end of every optimal symbol interval by $k$ periods. Translating each embedded word by zero through $k$ periods gives the required arrays. Thus $L_k\le mk+B$.

Conversely an optimal script has $k+c_a$ copies per letter $a$, with $c_a\ge1$ and $\sum c_a\le B$. For every role $i$ of every word subtract $t$ from the one-based rank of its match among occurrences of its own symbol. This gives a nondecreasing integer $h_i(t)$ between 1 and $c_{w_i}$ since later columns use strictly later occurrences. The joint vector changes at most $D(B-1)$ times. For $k\ge D^6$ a constant block contains at least $mB+1$ columns since $1+D(B-1)\le D^3$ and $mB\le D^3$. Denote the fixed ranks by $h_i$.

Seek phases $\phi_a$ such that for every consecutive pair of roles carrying $a,b$ in any track,
$$
\phi_a+h_i < \phi_b+h_{i+1}.
$$
This works iff every directed cycle of these constraints has positive sum of the integer differences $h_{i+1}-h_i$. For sufficiency subtract $1/(m+1)$ per edge, leaving no negative simple cycle. Reverse the edges, use the resulting weights as bounds on $\phi_a-\phi_b$ and take shortest distances from a new root with zero edges to all symbols. A sufficiently small perturbation makes the fractional parts distinct while retaining all strict inequalities.

Why must a simple cycle have positive sum? Start its first edge at a column in the constant block. The edge certifies that occurrence $t+h_i$ of its source precedes occurrence $t+h_{i+1}$ of its destination. Choose the next column so that the next source uses exactly that same occurrence. Thus the column shifts by the previous destination offset minus the next source offset. The total range of partial shifts is at most $mB$, so a starting column exists for which all these edges are available. Their composition makes a symbol occurrence strictly precede another of its own kind, whose rank increased by precisely the sum in question.

The ticks $\phi_a+1,\ldots,\phi_a+c_a$ now embed all tracks. Hence $\sum c_a\ge B$, proving equality. For a finite search one may restrict to $mD$ retained ticks total, compress all empty periods, and enumerate cyclic orders and the first and last period for each symbol. Compression preserves relative order and never splits an interval.

For **one word** choose an order and embed it greedily in the repeated permutation. Each adjacent weak descent in the order forces a new period. No other step needs one. Thus for every symbol simultaneously, the interval from its first to last matched tick spans the minimum possible number of periods. Keep just those intervals, then extend each by $k$ ticks. Rotation of the order only changes the clock origin. The [generator](../../lab/tilt_chain.py) computes exactly this solution for large budgets, and a certified upper bound for all budgets.

## A family with a late change in cost

Use $w=Z(XY)^r Z$ for any $r\ge1$. Then
$$
L_k=2r+2+3k+\min(k,r-1).
$$

Use $Z^{k+1}(XY)^{r+k}Z^{k+1}$ or $(ZXY)^{r+k}Z$. In each case shift the alternating pairs or the triples by one block per column, using successive Z positions for each gate.

For a lower bound write the counts of X, Y, Z as $r+k+x,r+k+y,2+k+z$. The excesses are nonnegative since one may erase any $k$ copies of a single symbol. If $z\ge k$ we are done. Otherwise compare columns 0 and $j=1+z$. The closing Z in column zero has rank at most $2+z$, since it has $k$ later copies. The opening Z in column $j$ has rank at least $1+j=2+z$. Thus the last X in column zero precedes the first X in column $j$. The former has rank at least $r$, the latter at most $1+j+x$ because it needs $r-1$ further X roles and $k-j$ further shifts. Therefore $x+z\ge r-1$ as required.

### Formal certificate

[StairUpper](../../proofs/StairUpper.lean) and [StairLower](../../proofs/StairLower.lean) prove both attainment and optimality for every positive integer $r$ and every nonnegative $k$. The Lean statement uses natural number commands, with 0 for Z, 1 for X, 2 for Y and any other numbers ignored. A win requires the pattern as a subsequence of every surviving list after at most $k$ deletions. The lower proof avoids the general grid criterion.

Cut just before the Z having exactly $k$ later Zs. Erasing those later Zs forces at least $r$ Xs before the cut. Suppose there are $p$ Zs strictly before this chosen Z. If $p>k$, the Z count already gives the extra $k$ beyond the basic three letter quotas. Otherwise erase those $p$ earlier Zs and spend the remaining $k-p$ omissions on Xs after the cut. That suffix must supply at least $r+k-p$ Xs. Together these X and Z bills and the Y quota prove the bound. The formalization excludes the conversion from a word to a physical track and the general asymptotic theorem.

## A lower bound for arbitrary tilt boards

For a single bead with a fixed goal cell, arbitrary hidden start set and ordinary optimum $L_0\ge2$, even a branching maze requires $L_k\ge L_0+2k$. Suppose a shorter program exists. Keep its first $L_0-2$ commands. Some remaining possible cell differs from the goal in at least one coordinate. The suffix must contain at least $k+1$ copies of the signed tilt toward the goal on that axis, or deleting all of them blocks that start. At most $k$ other instructions remain in the suffix. Delete them instead. Repeating a settled command has the effect of just one tilt, contradicting $L_0$. An alternating XY chain attains this bound because its periodic extension adds just $2k$ commands. Lean checks the lower bound for every finite board and every set of starts as `two_more_from` in [LatticeBoard](../../proofs/LatticeBoard.lean).

## Reproduce

~~~
python -B lab/tilt_chain.py ZXYXYXYXYZ -k 2
python -B lab/tilt_chain.py ZXYXYXYXYZ --periodic -k 20
python -B lab/tilt_chain.py XYZ ZYX -k 1
python -B lab/tilt_chain.py ZXYXYXYXYZ --plate 0
python -B -m unittest lab.test_tilt_chain
~~~

The exact search keeps the smallest prefix reached on each track for each allowed number of deletions. On a call, compare keeping the symbol with skipping it from one less budget. Advancing on a symbol is monotone in the prefix length, so taking these minima loses no information. Breadth-first exploration gives the shortest script. The periodic option reports the eventual intercept and one constructed script even before the sufficient cutoff. The final geometry command emits one OpenSCAD plate to standard output. The ten-step example has three levels and six plates numbered 0 to 5.

The [checks](../../lab/test_tilt_chain.py) compare against direct deletion and independent replay of the emitted rooms. The [Blind Beacon](tilt_beacon.md) support argument applies. Continuous drives need the [hold and turn bounds](tilt_turn.md). A skipped command must omit its motion altogether. Physical alignment, rolling, retention, observation and reliable timing are untested. These results concern the stated model. [ChainGrid](../../proofs/ChainGrid.lean) formally verifies the known grid criterion, monotonicity of the excess over $mk$ and exact eventual linearity for every finite family. The periodic formula for the intercept and the numerical cutoff remain written arguments. No claim of historical priority.
