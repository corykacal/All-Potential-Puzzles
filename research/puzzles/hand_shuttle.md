# Half Turn

Arrange twelve two-sided tiles in a row. A friend picks two places, remembers their faces and moves the row one step. Can you guarantee that **both faces will be back within 16 more steps**, no matter when or where your friend looks?

Giving your friend a third place to watch changes the answer to **23**. That is the price of restoring the whole row.

## Try the challenge

Use twelve coins, a strip of paper with twelve boxes and two paperclips to mark the watched boxes. Write 0 for tails and 1 for heads. The clips stay on the paper.

1. A **feed** takes the leftmost coin, turns it over and puts it at the right end. Slide the others one box left without turning them. Only forward feeds count as legal moves.
2. Choose your layout. Start with three positive runs of tails, heads, tails. Your layout must be able to show all four face pairs at **every** choice of two boxes over repeated feeds.
3. Your friend feeds any number of times, clips two boxes, records their faces and feeds once. Announce how many more feeds will restore the two recorded faces. Zero is allowed. The other boxes do not count.
4. Play both roles. As the designer, beat the deadline on every test. As the challenger, find a test that takes the longest. To reset, complete a total of 24 feeds from the initial layout.

For faster play, move a whole prefix to the right, flipping each coin but preserving their order. Score one feed per coin. Moving a full row this way complements every face.

**Practice.** Try runs of lengths 1, 2 and 9. These show all pairs but sometimes need 18 feeds. For a hard test, feed five times, clip boxes 1 and 10 and record their faces before the imposed feed. Equally spaced changes fail the coverage rule altogether.

### Solution

The unique optimal set of run lengths is **1, 3, 8**, in any order. Try this test, counting positions from one. The two watched faces are both tails.

~~~text
                 v  v
After 11 feeds   010001111111
Imposed feed     100011111111
16 more feeds    000000001000
~~~

Both watched faces are restored for the first time, but seven other boxes have changed. To force the whole price instead, advance the initial layout 23 feeds and mark the first three boxes. The photograph reads 101. This occurs only once in the cycle.

## What the extra window costs

Use $n$ tiles. Start with three runs as above. A phase is the number of feeds already made. For $r$ fixed windows, record their faces at any phase and impose one feed. Let $T_r$ be the worst, over phases and window sets of size $r$, of the fewest **additional** feeds that recover the photograph. Windows reveal position and face only. We require coverage of all pairs, even for the one-window variant.

Sort the three initial lengths into $a\le b\le c$, put $m=a+b$, and let $e=a$ if any lengths tie and $e=0$ otherwise.

**Return theorem.** Exactly the all-equal lengths fail pair coverage. For every other layout put $W=\min(2m,c-e)$. Then

$$T_1=c,\qquad T_2=2n-W,\qquad T_r=2n-1\quad(3\le r\le n).$$

Thus restoring two faces can be strictly cheaper than recovering the state of the puzzle. In the [signed return model](../boards/branch_back.md), one inverse branch would suffice to undo the feed, since it is a permutation. Here a rule against using that branch turns the distinction between observations into a travel cost. Allow backward feeds at unit cost and every worst price becomes one.

### The orbit and one or three windows

Feed twice around the row. The stream passing any fixed box is a cyclic shift of

$$x=0^a1^b0^c1^a0^b1^c,$$

after a possible reflection. Rotating the runs and complementing bits just changes phase. A reversal reverses all occurrence gaps and reflects the windows. These operations allow all permutations of three lengths and preserve the worst costs.

For any fixed photograph, mark its occurrence phases on a circle of $2n$ steps. The worst cost for that photograph is its largest consecutive gap minus one. This proves the one-box result by taking the longest run of the opposite face.

If $a<b$, watch positions $1,2,a+2$ for 101. The first two faces force the start of a zero run, and the last requires it to have length $a$. If $a=b<c$, ask for 100 at those same positions, picking out the unique longest zero run. Either event occurs once per $2n$ steps. Thus the full period is $2n$. Adding more windows preserves this witness. When all lengths coincide, boxes at distance $a$ always disagree, so coverage fails.

### The two-window bound

Index stream cells from zero for this proof. Since $x_{i+n}=1-x_i$, a shift of $n$ interchanges 00 with 11 and 01 with 10. Looking for 01 at separation $d$ is equivalent to looking for 00 at separation $n-d$ with the roles of the two positions reversed and the origin shifted. It therefore suffices to find the maximum gap for 00 over $1\le d<n$.

The zero positions are the three half-open integer intervals

$$A=[0,a),\quad B=[m,n),\quad C=[n+a,n+m).$$

Let $S_d$ consist of all zero positions $i$ such that $i+d$ is also zero, computed modulo $2n$. We show the largest gap across these sets is $2n-W+1$.

**Two bottlenecks.** For $d=b$ the only hits start in $B$. They form

$$[m,n-b)\ \cup\ [\max(m,n+a-b),n).$$

With strict lengths the two outside endpoints are $m$ and $n-1$. With $a=b<c$ only the first interval survives, and with $a<b=c$ only the second survives. In every valid case the inclusive span is $c-e$, giving an outside gap $2n-(c-e)+1$. If $c\ge m$, taking $d=c$ forces all hits into $[0,2m)$. Indeed none start in $C$, and those in $B$ must land in $C$. This gives a gap at least $2n-2m+1$. When $c<m$ the second bound cannot improve the first.

**No worse separation.** It is enough to find two hits with both circular distances at least $W-1$, since other hits only split those arcs. If $W=1$ a single hit suffices. At $d=b$ the endpoints above suffice. For all other separations take the following two indices.

| Separation | First hit | Second hit | Difference |
|---|---:|---:|---:|
| $1\le d<b$ | $m$ | $n+a$ | $n-b$ |
| $b<d\le c$, $d\le m$ | $m-d$ | $n-1$ | $c+d-1$ |
| $m<d\le c$ | $0$ | $n+m-1-d$ | $n+m-1-d$ |
| $c<d<n$ | $\max(0,m-d)$ | $\min(n+m-1,2n+a-1-d)$ | between $n+1$ and $n+m-1$ |

Adding $d$ to each index verifies both hits. In the last row the first lands in $B$ and the second wraps to $A$. The first three differences are at most $n$ and at least $W-1$, using $n+m-1-d\ge2m-1$ in the third row. In the last row even the shorter arc has length at least $c+1$. This proves coverage, the matching upper bound and the theorem.

## Designing the deadlines

For $n\ge8$ put $w=\lfloor 2n/3\rfloor$. The best two-window cost is

$$\min T_2=2n-w=\lceil4n/3\rceil.$$

All optimal triples have **distinct** lengths. Choose

$$\lceil w/2\rceil\le m\le n-w,\qquad 1\le a<m/2,\qquad b=m-a,\qquad c=n-m.$$

Indeed $W\le\min(2m,n-m)\le w$, forcing this range of $m$ for equality. Within it $m\ge3$, $c>m$ and $c\le w+1$. A tie would require $a=b\ge2$, lowering $c-e$ below $w$. Every strict choice works.

**Competing promises.** Impose a one-window deadline $T_1\le k$ as well. For

$$\lceil(n+3)/3\rceil\le k\le w$$

the best $T_2$ is exactly $2n-k$. Necessity follows from $W\le c$. For equality take $c=k$ and split $n-k$ into distinct positive $a,b<k$. This is possible since $3\le n-k\le2k-3$, for example by taking the two closest unequal summands. Then $2(n-k)\ge k$.

One step can be worth far more at the boundary. With $n=3q+2$ and $q\ge2$, minimizing the one-window cost forces $(q,q+1,q+1)$. This gives $W=1$ and two windows can force a full undo. Allow the one-window deadline to increase by **one** and the best pair price falls by **$q+1$**. With eleven tiles the best pair price drops from 21 to 17.

## Checks and precedents

~~~text
python -B lab/hand_shuttle.py
python -B lab/hand_shuttle.py --size 13
python -B lab/hand_shuttle.py --runs 1 2 9 --trap 2
python -B lab/hand_shuttle.py --runs 1 3 8 --phase 23 --windows 1 2 3
python -B -m unittest lab.test_hand_shuttle
~~~

The [solver](../../lab/hand_shuttle.py) constructs the optimal layouts and replays specified tests. To challenge a layout, use **--trap** with the number of windows. For two windows the theorem selects separation $b$ or $c$. One scan of the stream finds the phase just before the longest wait.

The [independent tests](../../lab/test_hand_shuttle.py) enumerate binary rows through 13 tiles with three changes, including the step from the last bit to the complement of the first. A queue simulation checks every observation of up to three windows on each resulting orbit. A second check moves tiles directly until a photographed pair returns. Further tests replay worst inspections for every ordered triple through 21 tiles and compare the optimal family to the price formula through 100 tiles.

The feed is the classical complemented cycling register. [Gabric and Sawada](https://www.cis.uoguelph.ca/~sawada/papers/ccr.pdf#page=1) use its cycles to construct de Bruijn sequences. The pair requirement makes the orbit a strength-two covering array. [Meagher](https://uregina.ca/~meagherk/docs/random_const.pdf#page=1) uses circulant matrices and group actions to construct covering arrays. Here the order of the rows matters because a long gap costs physical feeds. The return prices, layout classification and joint deadlines are the proposed results. Historical priority is unverified.

These are tabletop rules. The player enforces the direction and the turn at the end. Scoring counts transfers, irrespective of finger travel or whether several coins slide together. There is no claim of a manufactured ratchet, tested ergonomics or player difficulty.
