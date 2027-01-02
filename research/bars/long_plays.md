# Long plays from bars that touch only in pairs

**Straight bars with two places never need more than one move per bar. With three places the shortest play can be exponentially long: $n$ bars can need exactly $2(2^n-1)$ moves, and for $n\le4$ no machine needs more. With five places it is enough that every bar touches its two neighbors, and the shortest play has exactly $4(2^n-1)$ moves.** In both families the legal poses form one single track, so a player can only go on or turn back. Nothing is hidden. On the other side, no machine with three places per bar needs more than $C\cdot2.31^n$ moves, for a fixed number $C$.

## Try it with three coins

Draw three columns with the places *out*, *half* and *in*, and put a coin on *out* in each column. Move one coin by one place at a time. Six pairs of places may never be occupied together.

| While this coin is at *half* | this coin may not be | |
| --- | --- | --- |
| 2 | 1 at *out* | 1 at *half* |
| 3 | 2 at *out* | 2 at *half* |
| 3 | 1 at *half* | 1 at *in* |

Bring coin 3 to *in* and the others back to *out*. The fewest moves are 14. The coins move in the order 1 1 2 2 1 1 3 3 1 1 2 2 1 1, and at no time is there any other move except the one that undoes the last. The [paper puzzle](long_plays.svg) has the board and this table.

## The model

A machine has $n$ bars. Bar $i$ stands at one of the places $0,1,\ldots,k_i-1$. For some pairs of bars certain pairs of places are forbidden. A pose is *legal* if no forbidden pair occurs. A *step* moves one bar by one place between legal poses. These are the machines of [three positions](three_positions.md) and of `PairGates.lean`. Let $D_k(n)$ be the largest distance between two connected poses over all machines with $n$ bars of $k$ places.

## Two places

**Theorem 1 (Lean, `two_places`).** If every bar has two places, the distance of two connected poses is the number of bars that stand differently. So $D_2(n)=n$.

The reason is the majority rule of [three positions](three_positions.md#two-positions-greedy-play). The value $n$ is reached when nothing is forbidden.

## The rings

Let the places be 0 (out), 1 (half) and 2 (in). Bar $i$ may be at 1 only if bar $i-1$ is at 2 and the bars $1,\ldots,i-2$ are at 0. These are $n(n-1)$ forbidden pairs.

**Theorem 2 (Lean, `rings_path`, `rings_distance`, `rings_length`, `rings_choice`).** The legal poses can be numbered $0,1,\ldots,2^{n+1}-2$, each number once, so that a step leads exactly from a number to a neighboring number. All out has number 0 and only bar $n$ in has the last number. Hence the shortest play between them has exactly $2(2^n-1)$ moves.

**Proof.** Let $\ell_n=2^{n+1}-2$. Number the poses of $n$ bars by their number $x$ on the first $n-1$ bars. If bar $n$ is out take $x$, if it is half take $\ell_{n-1}+1$, if it is in take $2\ell_{n-1}+2-x$. Bar $n$ can be half only when the others stand at the last pose of their track. So the track for $n$ bars is the old track, one pose with bar $n$ half, and the old track backward. $\square$

This is the graph of the Chinese rings with a stop in the middle of every move. Each ring is one bar, and the rule of the puzzle becomes a rule for pairs because being half way is a place of its own.

**Theorem 3.** $D_k(n+1)+2\ge\lceil k/2\rceil\,(D_k(n)+2)$. So $D_3(n+m)\ge2^m(D_3(n)+2)-2$ and $D_k(n)\ge2\lceil k/2\rceil^n-2$.

**Proof.** Take a machine with a shortest play of length $D$ from $s$ to $t$. Add a bar $z$ whose even places allow everything. Its places $1,5,9,\ldots$ demand that every old bar stands as in $t$, its places $3,7,11,\ldots$ that it stands as in $s$. These are conditions on pairs. Let $h=\lceil k/2\rceil$ and start at $s$ with $z=0$. The goal is $z=2(h-1)$ with the old bars at $t$ if $h$ is odd and at $s$ if $h$ is even. To pass the odd places the old bars must be at $t$, then at $s$, then at $t$, and so on. So they cross the distance $D$ at least $h$ times and $z$ moves at least $2(h-1)$ times. That many moves suffice. $\square$

## How long can it be?

**Exact values (computed).** $D_3(1),\ldots,D_3(4)$ are $2,6,14,30$, so the rings are the longest machines up to four bars. Further $D_4(2)=10$, $D_5(2)=16$.

The search is complete for a simple reason. Forbid every pair of places that a shortest play does not use. The play stays legal and shortest. So it suffices to grow plays step by step and to keep those that are shortest in the machine whose allowed pairs are the ones they use. For five and six bars the rings give 62 and 126. Two local searches found these numbers again and nothing longer. They are not complete.

**Theorem 4.** (a) For $k\ge3$ every machine satisfies $D_k(n)\le3\,(k(k-1))^{n/2}$. In particular $D_3(n)\le3\cdot6^{n/2}$.

(b) For three places there is a number $C$ with $D_3(n)\le C\cdot2.31^n$ for all $n$.

With Theorem 3 the growth rate $\limsup D_k(n)^{1/n}$ lies between $\lceil k/2\rceil$ and $\sqrt{k(k-1)}$, so it is of order $k$. For three places $2\le\liminf D_3(n)^{1/n}\le\limsup D_3(n)^{1/n}\le2.31$.

**Proof of (a).** A *region* is a connected component $M$ of the legal poses. A *box* $B$ allows for every bar some set of places. The set $M\cap B$ falls into pieces that are connected by steps inside it. Let $W(M,B)$ be the sum of (largest distance inside the piece) $+1$ over all pieces, and let $w(n)$ be its maximum over all machines with $n$ bars, regions and boxes. Put $w(0)=1$. If $B$ allows everything there is one piece, so $D_k(n)+1\le w(n)$.

*Cutting.* A shortest play inside a piece $C$ visits a smaller piece $C'\subset C$ in at most (largest distance inside $C'$) $+1$ poses, since two visits cannot be farther apart along the play than they are inside $C'$. So $W(M,B)$ is at most the sum of $W(M,B\cap\{p_i=v\})$ over the places $v$ that $B$ allows for bar $i$.

*Forgetting.* Fix bar $i$ at $v$. The other bars form a machine with $n-1$ bars. The region $M$ projects into one region $M'$ of it. The place $v$ allows the other bars a box $A(i,v)$. The part of $M\cap B$ with $p_i=v$ consists of whole pieces of $M'\cap B\cap A(i,v)$. So its weight is at most $w(n-1)$. If $A(i,v)$ excludes some place of some bar $j$, cut once more at $j$, which has at most $k-1$ places left. Then the weight is at most $(k-1)w(n-2)$.

*A box that limits a bar.* If $B$ excludes a place of bar $i$, then $W(M,B)\le(k-1)w(n-1)$.

*No limit.* Let $B$ allow everything and take any bar $i$. If every place of bar $i$ excludes something, then $W(M,B)\le k(k-1)w(n-2)$. Otherwise some place $v$ excludes nothing. If $M$ never uses $p_i=v$, we are in the previous case. If it does, $M$ contains $\{v\}\times M'$ completely. Every pose of $M$ with $p_i=v\pm1$ is one step from it. So any two poses with $p_i\in\{v-1,v,v+1\}$ have distance at most $w(n-1)+1$, and a shortest play visits at most $w(n-1)+2$ of them. At most $k-2$ places remain. Together $W(M,B)\le(k-1)w(n-1)+2$.

So $w(n)\le\max\{(k-1)w(n-1)+2,\ k(k-1)w(n-2)\}$ for $n\ge2$, with $w(0)=1$ and $w(1)=k$. Let $r=\sqrt{k(k-1)}$. By induction $w(n)+2\le3r^n$. Indeed $3\le3$, $k+2\le3r$, $(k-1)w+4\le(k-1)(w+2)$ and $(k-1)\le r$. $\square$

**Proof of (b).** Let $k=3$ and $n\ge3$. A box that limits a bar gives $W\le2w(n-1)$, and a place that excludes nothing gives $W\le2w(n-1)+2$. So let $B$ allow everything and let every place of every bar exclude something. Fix a bar $i$. For each of its places $v$ choose a bar $j_v$ of which $v$ excludes a place. Call places $v$ of $i$ and $u$ of $j$ *closed* if together they exclude nothing of any third bar.

If the region uses no closed pair of a place $v$ of $i$ and a place of $j_v$, cut at $i$, at $j_v$ and at an excluded third bar. This gives $W\le3\cdot2\cdot2\,w(n-3)=12\,w(n-3)$.

Otherwise let the region use a closed pair $v,u$ with $u$ a place of $j=j_v$. Let $R$ be the set of the pairs of places that the region uses on the bars $i$ and $j$, drawn in a square of nine cells. It is connected. In the row of $v$ a cell is missing by the choice of $j$. In the column of $u$ a cell is missing too, since $u$ excludes something and this can only be a place of $i$. So $R$ has at most seven cells. Let $Z$ be the set of closed cells of $R$. A cell is closed when its row and its column exclude nothing of a third bar, so $Z$ is $R$ cut by a box.

For a closed cell $g$ the region contains $\{g\}\times M''$, where $M''$ is a region of the other $n-2$ bars. For two poses whose cells lie in one connected part of $Z$ or next to it, the distance is at most $w(n-2)+7$. A shortest play visits at most $w(n-2)+8$ such poses. A cell that is not closed excludes a place of a third bar, so its weight is at most $2w(n-3)$. If $Z$ has $c$ connected parts and $r$ cells of $R$ are neither in $Z$ nor next to $Z$, then $W\le c\,(w(n-2)+8)+2r\,w(n-3)$.

A list of all connected sets $R$ of at most seven cells and all boxes gives the possible pairs $(c,r)$. The largest are $(1,5)$, $(2,3)$ and $(3,1)$, and every other pair is below one of them. For $x=2.31$ we have $x^3>12.32$, while $12$, $x+10$, $2x+6$ and $3x+2$ are at most $12.31$, and $2<x$. So in every case the bound for $w(n)$ grows by less than the factor $x$ per bar up to fixed summands, and these are absorbed by a large $C$. $\square$

**Theorem 5.** Cut a region of a machine with $k$ places per bar by a box that excludes at least one place. It falls into at most $(k-1)^n$ pieces. For $k=2$ this is one piece. For $k=3$ the number $2^n$ is reached by the free machine with every bar kept off its middle place.

**Proof.** Let $c(n)$ be the largest number of pieces over all regions and boxes, $c(0)=1$. A box without limits leaves one piece. A box that limits bar $i$ leaves at most $k-1$ places for it, and each of them gives at most $c(n-1)$ pieces by the two steps above. So $c(n)\le(k-1)c(n-1)$. $\square$

**What a longer machine must look like.** Suppose $w(m)=2^{m+1}-1$ for all $m<n$, which is known for $n\le5$. If a machine with $n$ bars of three places needs more than $2(2^n-1)$ moves, then in some region every place of every bar forbids a place of another bar. To see this, let place $v$ of bar $i$ forbid nothing. We may assume that the region uses it, since otherwise bar $i$ has at most two places there and a shortest play has at most $2w(n-1)$ poses. If $v=1$, all poses lie within one step of $\{v\}\times M'$ and a shortest play has at most $w(n-1)+2$ poses. Let $v=0$. The case $v=2$ is its mirror image. If place 2 forbids something, the count above gives at most $(w(n-1)+2)+2w(n-2)=2^{n+1}-1$ poses. If place 2 forbids nothing either, a play from $(0,x)$ to $(2,y)$ can go to a pose where bar $i$ passes, pass, and go on, which takes at most $2(w(n-1)-1)+2=2^{n+1}-2$ moves. In the rings the places *out* and *in* of the last bar are free.

We conjecture $D_3(n)=2(2^n-1)$ for every $n$.

## Every bar touches only its neighbors

The rings use all pairs of bars. That many contacts are not needed.

**The chain.** Let every bar have the places 0 to 4. A bar at 0 or 4 needs the bar before it at 0. A bar at 2 needs the bar before it at 4. At 1 and 3 it asks for nothing. No other bars touch.

**Theorem 6 (Lean, `chain_path`, `chain_length`).** The legal poses of the chain form a single track with $2^{n+2}-3$ poses. From all bars at 0 to only the last bar at 4 the shortest play has exactly $4(2^n-1)$ moves.

**Proof.** If bar $n$ is at 0 or 4, the bar before it is at 0, hence also the one before that, and so on. If it is at 2, the bar before is at 4 and all earlier ones at 0. At 1 and 3 the first $n-1$ bars are free on their own track. So the track is: all at 0, the old track forward with bar $n$ at 1, one pose with bar $n$ at 2, the old track backward with bar $n$ at 3, and the last pose. If the old track has $a$ poses, the new one has $2a+3$. $\square$

So each bar makes two sweeps for every sweep of the next bar. The contact plan is a path, which is as flat as a plan can be. Of the 25 pairs of places of two neighbors 12 are forbidden. Three bars need 28 moves. We do not know whether fewer places suffice for exponential length in a row of bars. Complete search gives the largest distances 2, 6, 12, 18 for one to four bars with three places and 3, 10, 24 for one to three bars with four places.

**Three places and at most four contacts.** Keep the rings, but let two-place witnesses report that the lower bars are out. Witness $t$ may be up only if bar $t$ is out and witness $t-1$ is up. Bar $i$ may be half only if bar $i-1$ is in and witness $i-2$ is up. Here $t$ runs from 1 to $n-2$.

**Theorem 7.** This machine has $2n-2$ bars for $n\ge2$, every bar touches at most four others, and the shortest play from everything at 0 to only bar $n$ in has exactly $3\cdot2^n-2n-2$ moves.

**Proof.** If witness $t$ is up, the bars $1,\ldots,t$ are out. So the rings always stand in a legal pose of Theorem 2, and their moves follow the single track. Without detours they are $2(2^n-1)$ moves. On the track bar $i$ passes from one end to the other $2^{n-i}$ times, and bar 1 passes between any two passes of other bars. While bar 1 is not out, no witness is up. A pass of bar $i\ge3$ needs the witnesses $1,\ldots,i-2$ up. So for each such pass they must all go up before and come down after it, which costs $2(i-2)$ moves, also for the last pass since the goal has them down. In sum this is $\sum_{i=3}^n2(i-2)2^{n-i}=2^n-2n$. Going up in order and down in reverse order is always legal and does no more. A play that walks back and forth on the track pays at least the same: for each pass take the time from the last visit to the pose with bar 1 half before it until the next visit to the pose with bar 1 half after it, or to the goal. These times do not overlap, and each contains the full cost of its pass. Bar $i$ touches bars $i\pm1$ and witnesses $i$ and $i-2$. Witness $t$ touches bars $t$ and $t+2$ and witnesses $t\pm1$. $\square$

## Wrong turns

In the rings and in the chain nobody can get lost. The same length is possible with many dead ends.

**Theorem 8.** (a) There is a machine with $n\ge2$ bars of three places whose poses form a tree, whose shortest play has $2(2^{n-1}-1)$ moves, and which offers a dead end of two steps at every second pose of this play, $2^{n-1}$ in all.

(b) Choose $m$ different poses on the track of $n$ rings. There is a machine with $n+m$ bars of three places whose poses form a tree: the track, and at each chosen pose a passage of two moves into a further copy of the whole track. The goal with all extra bars at 0 still takes $2(2^n-1)$ moves. Every copy is a dead end.

**Proof.** (a) Take $n-1$ rings and a further bar $e$ that may be at 1 or 2 only while no ring is half. Conversely, while $e$ is off 0, no ring can move, since each ring move begins or ends half way. Every second pose of the track has no ring half way. There are $2^{n-1}$ of them, and at each one $e$ can go to 1 and 2 and back. (b) Let extra bar $t$ be at 1 only if all rings stand as in the chosen pose $t$, and let no two extra bars be off 0 together. If extra bar $t$ is at 2, the rings are free on their track and no other extra bar can move. So the poses are the $m+1$ copies joined at the chosen poses. $\square$

Taking the chosen pose near the middle of the track, a player who turns wrong can walk about $2^n$ moves in either direction before meeting an end. The theorem counts poses. It does not say that people find the puzzle hard.

## Reproduce

~~~console
python -B lab/long_plays.py
python -B lab/test_long_plays.py
g++ -O3 -DN=4 -DK=3 lab/long_plays_search.cpp -o search && ./search 60 0
~~~

The test floods all poses of each family from the list of forbidden pairs, repeats the complete search for up to three bars, lists the cases of Theorem 4 (b), and compares random machines with Theorems 1, 4 and 5. The search for four bars takes some seconds and visits 2,985,849 plays. With 1 in place of the last 0 only neighbors in the row may touch. Lean checks Theorems 1 and 2 in `proofs/LongPlays.lean` and Theorem 6 in `proofs/ContactChain.lean`, both on top of `proofs/PairGates.lean`.

## Limits

Theorems 3, 4, 5, 7 and 8 are written proofs without a second reading. We do not know whether $D_3(n)^{1/n}$ has a limit. If it has one, it lies between 2 and 2.31. A product rule $D(n+m+c)\ge D(n)D(m)$ is not proved. The obstacle is that the moves of the slower machine would have to wait at poses with bars half way, and conditions on pairs cannot hold such a pose in place without knowing it. Steps are whole places on guided straight tracks. Nothing has been built or played.

## Earlier work

* The [Chinese rings](https://arxiv.org/pdf/math/0007134) and their relatives [Spin-Out and the Crazy Elephant Dance](https://www.cambridge.org/core/journals/mathematical-gazette/article/chinese-ring-puzzle-the-crazy-elephant-dance-puzzle-the-bspinout-puzzle-and-gray-codes/37D48DF58EBEAD490A2D1E7F4E824C5B) follow a Gray code, and their graphs are paths. Theorem 2 writes this graph as a machine with conditions on pairs.
* Goertz and Williams, [The Quaternary Gray Code and Ziggu Puzzles](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.html), study puzzles of pieces joined by mazes. Each maze links only neighboring distances, and the shortest solution passes $6\cdot2^n-3n-5$ states with $n-1$ mazes. So long solutions with contacts along a line are known there. The chain above is a rule of the same kind in which all shortest plays follow one track.
* Gopalan, Kolaitis, Maneva and Papadimitriou, [The connectivity of Boolean satisfiability](https://arxiv.org/pdf/cs/0609072), show that conditions on pairs of two-valued variables give short paths and that other conditions can give exponentially long ones. We found no statement of the largest distance for three values with conditions on pairs.
* Induced cycles in powers of complete graphs, the snakes in the box with $k$ values, can have length of order $k^{n-1}$ by [Wojciechowski](https://math.wvu.edu/~jwojciec/research/26gsna3.pdf). Theorem 4 shows that conditions on pairs exclude such lengths.
