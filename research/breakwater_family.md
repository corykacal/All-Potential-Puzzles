# Four dials for Breakwater

**How can a change to two nearby pairs require a long excursion across a puzzle?** In the family below, the player keeps a small escape route open and holds the large puck's resistance at an exact value. Two positions that differ by just two ordinary flips can be **$2k+2$ legal moves apart**, for any $k\ge1$. The extra $2k$ moves temporarily transfer control to another side of the board. Three sides can serve as that temporary substitute.

The key result is geometric. Each side can be programmed independently by flipping domino pairs. The weakest of the enabled sides sets the **true** number of deletions needed to escape, even when the puck takes an arbitrary curved path and the adversary distributes deletions across several sides. This gives both a static construction puzzle and a reconfiguration puzzle. The results below are deductions for the stated model. Priority and physical performance are untested.

## The board and the four controls

Use the [Breakwater rules and units](breakwater.md). The board has $(2n+1)^2$ cells with centers $(2i,2j)$ and a central vacancy. Each domino contributes a post at its midpoint. The effective exclusion radii, including the radius of a post, satisfy

$$
5/3<a<2,\qquad 2<R<3/\sqrt2.
$$

One puck at a time translates on a flush plane from the origin to infinity with strictly positive clearance. The post layout stays fixed during each test. A deletion disables a post, leaving the floor intact. Resistance is the minimum number of allowed deletions that frees the large puck. Restore all posts before the next test.

Choose an integer $M\ge1$. Set $L=M+6$ and $n=L+M-1=2M+5$. This deliberately generous space simplifies the proof. No size optimality is claimed.

Use the following 5×5 center, read from north to south. Repeated letters indicate one domino.

~~~text
A A B B C
D D E E C
F F . G G
H H I I J
K K L L J
~~~

For each ring $j=3,\ldots,n$ of cells with indices $(u,v)$ satisfying $\max(|u|,|v|)=j$, number its cells counterclockwise from index $(j,0)$ at position zero. Pair each odd position with its even successor, wrapping at the end. The north side's horizontal dominoes have posts

$$
(x,2j),\qquad x\equiv 1\pmod 4,\qquad |x|\le 2j-1.
$$

Their three quarter-turn images supply the other sides. All coordinates below refer to posts or puck centers in half-pitch units.

On the north side, mark the $M$ dominoes at $(5,2j)$ for $L\le j\le n$. This is a 2×$M$ strip of cells. Mark the three rotated copies as well. All unmarked dominoes stay fixed. Within a strip, two adjacent original dominoes may be flipped through 90 degrees as a pair, replacing

$$
(5,2j),(5,2j+2)
\quad\longleftrightarrow\quad
(4,2j+1),(6,2j+1).
$$

Call the two posts on the right a **gate**. The name describes a pair of posts. No moving door is needed. In each strip, read rings from inside out as slots $1,\ldots,M$. A gate occupies two consecutive slots, so the settings on side $d$ form a matching $X_d$ of a path with $M$ vertices. Write $m_d=|X_d|$. Conversely every tiling of this strip is such a matching. Its first slot either holds the original domino or forces two longitudinal dominoes across the first two slots. Repeat on the remainder.

The north chute stays open in every setting. Its posts $(-3,2j),(1,2j)$ for $1\le j\le n$ are untouched. The small puck can move to $(-1,1)$ and then straight north by the [strip criterion](barrier_census.md).

## The resistance theorem

Choose any subset $A$ of the four sides. On a side outside $A$, protect the two posts of every gate from deletion. All other posts, including the original unflipped posts on that side, remain removable. This is a testing rule. For the ordinary unrestricted test enable all four sides.

**Theorem.** For any settings of the four strips,

$$
r(A)=n-\max\bigl(\{0\}\cup\{m_d\mid d\in A\}\bigr).
$$

In particular, protecting every gate gives $n$. Enabling a single side reads just its own setting. There is no advantage from combining discounts on different sides.

### A breach with one deletion per block

For an enabled north side, partition the marked slots into single original dominoes and two-slot gates. There are $M-m_N$ blocks. Delete the following posts.

1. Delete the posts incident to the cells with indices $(1,1),(2,2),(3,3)$.
2. Delete $(5,2j)$ in rings $4$ through $L-1$.
3. In each marked block delete its single post or the gate's post at $x=6$.

The count is $L-1+M-m_N=n-m_N$. A witness path follows

$$
(0,0)\to(6,6)\to(5,6)\to(5,10)\to(6.5,10)
$$

and then continues straight north at $x=6.5$.

The first segment consists of three safe diagonal steps by the [clear-cell lemma](breakwater.md#why-resistance-has-a-sharp-upper-and-lower-bound). For the remainder, the following distance checks also explain the short bend near the corner.

- On the leg to $(5,6)$, the core posts are at least $\sqrt5$ away. The nearest east post on ring 3 is at $(6,3)$. Ring 4 can approach to $\sqrt5$ at $(8,7)$. More distant east rings have $x\ge10$.
- On the vertical leg at $x=5$, the same core and ring 3 bounds hold. Other east posts have $x\ge8$. On both legs, north posts in unmarked rings with $j\ge3$ have horizontal separation at least 3 after deletion, and marked north rings begin beyond $y=13$.
- On the leg at $y=10$ and the final ray, every remaining north post from ring 3 onward has $x\le4$ or $x\ge9$, hence horizontal separation at least 2.5. East rings 3 and 4 have $y\le7$. Later east posts have $x\ge10$. The core lies below $y=5$.

South and west outer posts are farther away on these legs. The same checks work after rotating the path. The core itself need not rotate because its posts all lie in $[-4,4]^2$ and the diagonal lemma works for every tiling. Choose a side with the largest enabled count. If no side is enabled, take the full northeast diagonal through $(2n,2n)$ instead, deleting each visited cell's post. No gate reaches those corner cells. Continue diagonally outward.

### Why a path cannot collect savings from several sides

A closed polygon of post centers enclosing the origin with consecutive distances at most 4 blocks the large puck. Each edge lies inside the two endpoint disks. For a lower bound of $p$ deletions it suffices to find $p$ such walks that **share no removable post**. Sharing protected posts is harmless.

The core supplies two disjoint cycles, D E I H D and A B C G J L K F A. Each unchanged ring $3$ through $L-1$ supplies one more, joining its posts in perimeter order. Consecutive centers are at most 4 apart by following the intervening cell edges. This gives $L-1$ barriers.

Let $q=M-\max(\{0\}\cup\{m_d\mid d\in A\})$. Build another $q$ barriers of ranks $s=0,\ldots,q-1$. Start rank $s$ with the original post polygon of ring $j=L+s$. On each side independently replace a central portion of its boundary. Here are the north instructions, rotated on the other sides.

Set

$$
u_s=5-4(s+1),\qquad v_s=5+4(s+1).
$$

Both are original post columns. The inequality $v_s\le 2j-5$ follows from $s\le M-1$, and $|u_s|\le v_s$. Thus the replacements stay well inside their own side's angular sector and leave the corners unchanged.

- **Enabled side.** Take block number $s+1$ in the ordered partition of that strip. There are at least $q$ blocks. Let $b$ be the ring of its first slot, so $b\ge j$. From $(u_s,2j)$ climb the column of posts in steps of 2 to $(u_s,2b)$. Traverse the north row in steps of 4 to $(v_s,2b)$ and descend its column to $(v_s,2j)$. For a gate, replace the missing visit at $x=5$ by visits to $(4,2b+1)$ and $(6,2b+1)$. These new step lengths are $\sqrt{10},2,\sqrt{10}$ between the posts at $x=1$ and $x=9$.
- **Protected side.** Follow the original row of ring $j$. If the central post is missing, use both protected posts of the gate containing that slot, at height $2j+1$ or $2j-1$. The same step lengths apply.

Each detour stays in the open half-plane of its side, so it can replace the original segment without changing winding about the origin. This proves enclosure. For disjointness, fix one enabled side. As rank increases, the two columns spread strictly outward and the crossing row $2b$ rises strictly. Thus each later pair of columns lies outside every earlier detour, and each later crossing lies above every earlier one. The unchanged portions outside the columns cannot meet earlier detours either. The central gate posts belong to distinct blocks. On a protected side, different rows can share only protected gate posts. Different sides use distinct posts. The $q$ barriers therefore have disjoint sets of removable posts, including with respect to the $L-1$ inner barriers. This proves the matching lower bound $L-1+q$.

## Programming and reading a puzzle

Set four desired single-side resistances $t_d$ anywhere in the integer interval $[n-\lfloor M/2\rfloor,n]$. Put $n-t_d$ disjoint gates on each respective strip. Every nonempty enabled set now measures $\min_{d\in A}t_d$. With labeled sides and fixed interior the number of settings giving this profile is

$$
\prod_d\binom{M-m_d}{m_d}.
$$

Indeed, order the $M-m_d$ blocks and choose which $m_d$ are double. A designer can therefore specify both a target profile and the exact number of satisfying arrangements.

There is also an information limit. Suppose the board is hidden and a query returns only $r(A)$. For $M\ge2$ exactly four queries are necessary in the worst case, even adaptively. On a board with one gate on every side, removing the gate on side $d$ changes only the query $A=\{d\}$. Any strategy certifying this profile has to ask all four singleton queries. They always suffice.

## The relay puzzle

Fix $1\le k\le\lfloor M/2\rfloor$. All posts can be deleted during a test. Each move adds or removes one gate by flipping one 2×2 square in a marked strip. At every completed move require resistance **exactly** $n-k$. Set the puck aside during the flip. By the theorem the player can check the rule visually. No strip may have more than $k$ gates and at least one must have $k$. Call a strip with $k$ gates full.

### Two changed pairs force an arbitrarily long detour

Take $M=2k+1$. Leave east, south and west empty of gates. In the north strip start with pairs $(1,2),(3,4),\ldots,(2k-1,2k)$. Finish with only the last pair changed, to $(2k,2k+1)$.

The first change to north must remove a gate. At that moment another side must already be full. Filling it and restoring it requires at least $2k$ flips, in addition to the two changes in the north. These $2k+2$ moves suffice. Fill one helper side, make the two north flips, then undo the helper.

There are exactly $3(k+1)(k!)^2$ shortest move sequences. Equality forces every extra flip onto that one helper, which stays full between the two north moves. Choose its side in three ways and its full matching in $\binom{k+1}{k}=k+1$ ways. Its disjoint pairs may be added and later removed in arbitrary orders. For example $k=2$ gives six moves and 36 shortest sequences, with just 20 movable dominoes on a fixed background. If the rule merely requires resistance **at least** $n-k$, the two direct flips suffice.

### Exact distance for any two settings

Write $X,Y$ for start and finish, and $D(U,V)=|U\triangle V|$ for the number of differing gate positions on a strip. Let

$$
D_0=\sum_d D(X_d,Y_d).
$$

A strip can always be changed in exactly its difference count under the upper bound of $k$ gates. First remove the unwanted gates and then add the missing ones. If a full strip can stay unchanged, or if different strips are full at the start and finish, the answer is $D_0$. In the latter case keep the initial full strip while preparing the final one, then use the latter to cover the remaining changes.

Only one case remains. The same side $i$ is uniquely full at both ends, and $X_i\ne Y_i$. The exact distance is

$$
D_0+\min_{\substack{d\ne i,\ H\text{ a matching}\\ |H|=k}}
\left[D(X_d,H)+D(H,Y_d)-D(X_d,Y_d)\right].
$$

At the first change to $i$, some other strip $d$ has a full matching $H$. Its path has to pay for both legs through $H$. Conversely, prepare any such $H$ while $i$ is full, change $i$ all the way to its final full setting, then finish everything else. This realizes the displayed minimum.

For each candidate helper, the minimizing $H$ maximizes the sum of edge weights $w_e=\mathbf1_{e\in X_d}+\mathbf1_{e\in Y_d}$. Let $F(t,h)$ be the best weight of $h$ disjoint pairs in the first $t$ slots. Taking or skipping the last pair gives

$$
F(t,h)=\max\{F(t-1,h),\,F(t-2,h-1)+w_{(t-1,t)}\}.
$$

Use $F(t,0)=0$ for $t\ge0$, impossible entries $-\infty$, and the recurrence for $t\ge2,h\ge1$. The distance and a witness are obtained in $O(Mk)$ time. This avoids listing the product of four matching spaces.

### Maximum detour and diameter

The relay example has the largest possible extra cost above $D_0$. In fact **any** helper can be routed through a full matching in at most $2k$ moves when $M\ge2k+1$. To see this, split the candidate pairs by parity of their first slot. Each class is a matching of size at least $k$. One has at least half the total weight $W=|X_d|+|Y_d|$. Take its $k$ heaviest pairs. If there are at most $k$ positive weights in this class, this keeps its full weight. Otherwise it keeps at least $k\ge W/2$. In either case the two legs through this matching cost at most $W+2k-2(W/2)=2k$. When $M=2k$ the only full matching covers every slot in order, so a changed uniquely full side is impossible.

The maximum shortest distance between any two settings at level $k$ is therefore

$
\operatorname{diam}(M,k)=
\begin{cases}
8k-4 & M=2k,\\
8k & M\ge 2k+1.
\end{cases}
$

For $M\ge2k+1$, each strip costs at most $2k$, even if one must serve as helper. The two disjoint full settings with pair starts $1,3,\ldots,2k-1$ and $2,4,\ldots,2k$ on all four strips attain the bound. For $M=2k$, each strip costs at most $2k-1$ by uniqueness of the full setting. Alternate a full strip with the disjoint $k-1$ even-start pairs around the board, then exchange their roles. This attains $4(2k-1)$.

### A sliding variant with a quadratic optimum

Require the entire four-side profile to remain fixed. A move now exchanges an adjacent gate and single slot on one strip, retiling a 2×3 rectangle as one action. This is a discrete rearrangement rule. It does not assert that solid dominoes can slide through one another.

On one strip let $p_1<\cdots<p_m$ and $q_1<\cdots<q_m$ be the starting-slot indices of its gates before and after. The distance is $\sum_i|p_i-q_i|$, summed across all four strips. Each action shifts one gate by one slot without changing order. For sufficiency, move all left-going gates to their targets in increasing index order, then all right-going gates in decreasing order. The neighbor ahead is either already placed or lies at least as far out of the way as its own target. Distinct target gates start at least two slots apart, so each sweep is legal.

With $m$ gates packed at one end and $h=M-2m$ singles at the other, exchanging the two groups takes exactly $mh$ moves. For $M=4m$ this gives $M^2/8$ moves on one strip even though the four resistance readings never change.

## Independent finite checks and scope

In-memory checks generated all 4,819 settings over $1\le M\le5$. For every setting they tested four rotated breach paths by closest-point projection against the remaining posts. The least squared distance from any remaining center was $9/2$. For all 16 enabled sets they checked a total of 262,788 outer barrier walks for actual post membership, maximum step length, winding and absence of shared removable posts. A separate breadth-first search over legal single flips agreed with the distance formula on all 207,815 ordered endpoint pairs sharing a resistance over $1\le M\le4$, including pairs of identical settings. These finite checks supplement the proofs.

The strip restriction matters. The result allows arbitrary continuous puck paths but limits deliberate reconfiguration to four specified strips. The fixed background could be one field of sockets with removable posts. Only the $4M$ strip dominoes need to be rearranged. A physical prototype should check registration, floor continuity, clearance under wear and the ability to reset posts consistently. A jig that keeps gates from being touched during a protected test must stay outside the puck's motion layer.
