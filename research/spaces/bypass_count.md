# How many ways can you beat Bypass?

The five-step [Bypass](../tilt/tilt_corner.md) board has **1, 2, 11, 6, 6, 6, …** shortest blind scripts as its allowance for silent omissions increases. The peak occurs exactly when two strategies cost the same. From then on the scripts get longer but the number of choices stays fixed.

Use the same board indexed by $H\ge3$. The bead may start anywhere. Each call moves to a full stop in one direction or is silently omitted. Set the script in advance and pay one per call issued. Only the final chamber matters. Distinguish literal words, including blocked calls. Use $X,Y$ for right and down, $x,y$ for left and up. Let $k$ be the allowed number of omissions and put
$$
K=k+1,\qquad m=H-1=2l+\epsilon,\qquad \epsilon\in\{0,1\}.
$$
The [price theorem](../tilt/tilt_corner.md#the-corner-theorem) gives $\min(3K,H+2k)$. Here is the exact number of scripts attaining that price. Write $C_j=\binom{2j}j/(j+1)$.

| Regime | Number of shortest scripts |
|---|---:|
| $H>k+3$ | $C_K$ |
| $H=k+3$ | $C_K+\binom{m}{l}$, subtracting one at $(H,k)=(3,0)$ |
| $H<k+3$ | $\binom{m}{l}$ |

## Generate all of them

A balanced word has opening symbol $x$ and closing symbol $Y$. It has equal numbers of both and no prefix has more closings than openings. Its height is the number of unmatched openings. In a *colored* balanced word any opening from height zero may independently become $X$. Count it as an opening for parsing.

* **Shortcut family**, allowed when $H\ge k+3$. Take any balanced word on $K$ pairs. Append $X^K$.
* **Alternating family**, allowed when $H\le k+3$. If $\epsilon=1$, begin with a balanced word on $j$ pairs and a single $Y$, for any $0\le j\le l$. If $\epsilon=0$, use an empty beginning and set $j=0$. Next take any colored balanced word on $l-j$ pairs. Append $(XY)^kX$.

Take the union. At $(3,0)$ the word $xYX$ occurs in both families. For $H=5,k=3$ take one of the following prefixes and append $XYXYXYX$.

~~~
xxYY  XxYY  xYxY  xYXY  XYxY  XYXY
~~~

### Counting the choices

Ordinary balanced words have generating function $C=1+zC^2$ by splitting after the first return to height zero. This gives the Catalan numbers by expanding $(1-\sqrt{1-4z})/(2z)$. A colored word is a sequence of blocks, each an opening in either color, an ordinary balanced interior and one closing. Its series is
$$
B=(1-2zC)^{-1}=(1-4z)^{-1/2}.
$$
For the even length prefix $m=2l$ this gives $\binom{2l}{l}$. At odd length the extra $Y$ is uniquely determined as the first time height becomes negative. The series is $CB=(B-1)/(2z)$ with coefficient $\binom{2l+1}{l}$. All counts use pairs as the unit of $z$.

## What a surviving word must do

Write $W=Y^\epsilon(XY)^l$, so $WX$ is the shortest positive script. Over $X,x,Y$ a word wins without omissions exactly when both tests pass.

1. The last horizontal call exists and equals $X$.
2. There is an **adjacent** $xY$, or the positive letters contain $WX$ as a subsequence.

The goal column contains only the goal and a left tilt moves away from it. This forces the first test. An adjacent $xY$ takes every start to the last row. Thereafter the final horizontal call gives the goal. Without an adjacent $xY$, every remaining run of left slides is immediately followed by $X$, which has the same effect alone. On positive words the test follows by collapsing runs of equal letters. An occurrence of $WX$ as a subsequence gives at least that many alternating runs starting in the right phase. Any initial extra run just changes the starting cell.

**Why no optimum contains $y$.** Even in a winning word using all four directions, erasing every $y$ leaves a winner. To prove this it suffices to consider the case where no adjacent $xY$ appears after erasure. Follow the hard start $(1,0)$ for odd $H$, or $(1,-1)$ for even $H$. Before arrival on the bottom row the bead stays in the active interval $[2j,2j+3]$ on row $j\ge0$, or in the two-cell extra row.

Here are details of that invariant. Horizontal slides stay within an active interval. An upward slide, if it moves, reaches an earlier active interval since every earlier row containing the column contains it in its interval. Downward slides before reaching the bottom depart from odd columns. Indeed the initial column is odd, a right slide ends at an odd column, and a left slide cannot be the most recent horizontal action when $Y$ occurs. For an odd column, every row containing it has it in the active interval. This proves the invariant.

In particular the extra row requires an initial descent to row zero, when it is present. To depart row $j$ toward row $j+1$ for the first time, for $0\le j\le d-2$ with $d=l+1$, the bead must first acquire column $2j+3$ by $X$ on row $j$. The previous odd column $2j+1$ goes no farther down than row $j$. The descent from $d-2$ may reach the bottom directly. Thus $W$ is necessary in order, and a further $X$ is needed for the goal column. The positive test follows. This argument still works after any omissions of retained calls, proving that deleting all $y$ preserves the guarantee.

In particular a robust script must contain at least $K$ copies of $X$ after its last $x$, counting the whole word when there is no $x$. Otherwise erasing those copies defeats the first test.

## The shortcut family

Let $q$ count occurrences of $x$. A shortest word at $H>k+3$ has length $3K$. The quotas of $K$ each for $X,Y$ leave $q\le K$. If $q\le k$, the [odd-block compression](../tilt/tilt_corner.md#forcing-a-positive-solution) gives a positive solution of length at most $3K-2k=k+3$, impossible. At a tie first consider the words with $q=K$.

In either case there are exactly $K$ copies of each of $x,Y,X$. Every $x$ must precede every $X$. Every $Y$ must also precede every $X$. Otherwise keep just one $Y$ after the first $X$ and erase the other $K-1$ copies. There is no adjacent $xY$. For $H\ge4$ the positive test needs at least two descents, and for $H=3$ there is only one $X$ since $k=0$.

Thus the word is a shuffle of $K$ left and $K$ down commands followed by $X^K$. The positive test alone cannot win on this order. Removing all adjacent $xY$ from the surviving prefix means making it a string of $Y$ calls followed by $x$ calls. The fewest omissions accomplishing this equal the minimum over cuts of the original prefix of
$$
\#x\text{ before the cut}+\#Y\text{ after the cut}.
$$
This is at least $K$ exactly for balanced words. Conversely each such word guarantees an adjacent $xY$ and a surviving final $X$.

## Why the other optimum must have the given shape

It remains to treat $H\le k+3$ and $q\le k$. The length is $H+2k$. The following argument accounts for every letter before the forced tail.

### Prefix accounting

Consider a prefix of length $t$. Erase $b\le k$ positions in it, leaving the hard start in the position reached by the first $p$ letters of $WX$. Suppose $p\le H-2$ and at most $k-b$ left slides remain in the suffix. Then
$$
t\le p+2b .
$$
Indeed, otherwise the suffix has length less than $H-p+2(k-b)$. With $r=k-b$ omissions available, compress that suffix to at most $H-p-1$ commands, all positive except possibly the last. For length at least $2r+2$ use odd-block compression. At length at most $2r+1$ keep just a majority axis and collapse it to one command, or do nothing for an empty suffix. The compressed suffix must still solve from this position. A final left tilt cannot reach the goal. Thus the first $p$ letters and this suffix give a positive solution shorter than $H$ from the hard start, contradicting its forced $WX$ subsequence.

Call a prefix tight when equality holds with all its left slides erased and the positive letters advancing exactly $p$ steps along $WX$ after ignoring repeats or an initial wrong phase. We also use this description at $p=H-1$ where the inequality was not needed. Begin at the empty prefix. While $p<H-1$ we extract the next block as follows.

* If the next expected positive call is $Y$, take an ordinary balanced word followed by $Y$. Stop at the first excess of one $Y$ over the number of $x$ in the block.
* If the next expected call is $X$, take a single $X$ when present. Otherwise take a nonempty balanced block starting with $x$ and ending at the first return to equal counts of $x,Y$.

Here is why each rule is forced. An immediate wrong positive call spends a letter without progress and violates prefix accounting. If a block starts with $x$, an $X$ must occur later by the final quota. Suppose $X$ interrupts the block before its prescribed stop. Let $a,c$ count $x,Y$ in the partial block. Then $a\ge c$ when expecting $Y$ and $a>c$ when expecting $X$. Erase these $c$ descents, keeping the $a$ left slides followed by that $X$. The net move is just $X$. The deletion allowance suffices because $c\le a$ and the original $q\le k$ (with the additional erasures below explicitly reserved). The number of remaining left slides also fits the reduced allowance. The added length after subtracting twice the new deletions is $a-c+1$. This exceeds the progress, zero when expecting $Y$, one when expecting $X$. The new progress is at most $H-2$, since the last letter of $W$ is $Y$. This violates the same inequality.

For a completed block return to erasing its left slides. The $Y$ rule gives one step of progress. The $X$ rule gives one for an actual $X$ or zero for a balanced block. These moves preserve tightness. A nonempty suffix is always available while $p<H-1$ by the total length and the remaining budget.

### Reusing the final pair

Whenever progress reaches $m=H-1$ and fewer than $k-q$ **additional** erasures have been spent, erase the last retained $X$ as well. The positive progress drops by two. Indeed that $X$ was the last horizontal advance and was followed by one or more $Y$ calls. Without it they repeat the preceding $Y$, or are blocked at the initial $X$ phase on the hard start. This restores tightness since another erasure reduces the adjusted length by two. The extra erasures are limited to $k-q$, so they never consume the allowance reserved for the remaining $x$ calls.

Keep extracting until progress is $m$ and all $k-q$ extra erasures have been spent. This terminates since each extraction consumes a nonempty block and the number of extra erasures is bounded. If $a$ left slides remain, tightness leaves a suffix of length $2a+1$. If $a>0$ it must contain those $a$ left slides and at least $K$ right slides after the last one. Since $a\le k$, no room remains for a $Y$. Those left slides could all be removed while preserving robustness, since some later $X$ always survives. This contradicts optimality. Thus $a=0$ and the single remaining call must be $X$.

### Parsing the result

The initial $Y$ rule, when needed, gives the optional ordinary balanced word and extra closing. Each later $X$ phase produces either an ordinary balanced excursion or an actual $X$ followed by the $Y$ rule. These are precisely the colored excursions above. Reusing the final pair always returns to an $X$ phase. Thus before the final $X$ we have $l+k$ pairs and the optional extra closing. All left slides are among the first $l$ horizontal symbols, since at least $K$ right slides must follow the last one. The initial ordinary balanced part has at most $l$ pairs. No colored excursion can straddle the boundary after $l$ pairs because every interior opening is a left slide. The last $k$ pairs are therefore exactly $(XY)^k$.

## Why every listed alternating script works

The tail guarantees a final horizontal $X$. If an adjacent $xY$ survives, we are done. Otherwise suppose $b$ omissions hit the length-$m$ prefix.

Within an ordinary balanced block every matched $x,Y$ pair costs at least one omission, since no right slide can separate it. A colored excursion with $j$ pairs therefore costs at least $j$ omissions or supplies a surviving $XY$ subsequence at cost at least $j-1$. In the second case both outer letters must survive. The optional initial balanced word with $j$ pairs followed by $Y$ costs at least $j$ and supplies that last $Y$ unless at least $j+1$ omissions were spent.

Together these give at least $m-2b$ alternating positive letters in the phase of $W$ when this number is positive. If the optional initial closing was lost, discard the first surviving $X$ for alignment. Its cost is covered by the extra omission that lost the closing. The tail still supplies at least $2b+1$ alternating letters starting with $X$, by the [two-run loss bound](../tilt/tilt_corner.md#why-alternation-survives). Taking exactly $m-2b$ prefix letters when positive gives a subsequence $WX$. If $m-2b\le0$, the tail alone suffices, skipping its first $X$ when the required phase is $Y$. This proves robustness.

The two families overlap only if $K\le l$ at the tie. There $K=H-2$, so only $(3,0)$ qualifies. This completes the count.

## Independent check

Run `python -B -m unittest lab.test_bypass_count`. The [checker](../../lab/test_bypass_count.py) groups all signed words of each length by the fewest omissions causing failure from each cell, capped at $K$. Prepending a move compares executing it with spending one omission to ignore it. It counts all words in each group and stops at the first winning length. For $3\le H\le8$ and $0\le k\le5$, all 36 optima and counts match. It also generates every predicted shortest script in these cases, rejects duplicates and replays each from every chamber.

An additional check tests all 87,380 combinations of boards $3\le H\le6$ and signed words through length seven. Every win survives erasing $y$, and the two tests for a surviving word agree with full-board simulation after that erasure.

This is a discrete theorem. It assumes full settled slides, silent omissions and all chambers as possible starts. The checks are computational, with no new physical trial or Lean verification.
