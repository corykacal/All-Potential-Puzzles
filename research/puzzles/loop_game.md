# Last Domino

**Clear a line of dominoes using the triangles on your card.** The shortest row can be the hardest. In the two-color challenge, one lap takes 47 plays, two laps take 66, three take 19 and four take 28.

The first two challenges use the [eight-stage loop](../spaces/third_row.md#one-loop-with-four-different-orders) exactly as labeled. Each can be done with **one spare domino**. A different, extendable deck makes a single lap exponentially more expensive to erase while the cost of erasing three laps stays at 19.

## Set up the table

Use blank reversible dominoes with erasable numbers, or slips of paper with a number at either end. Align equal numbers at each joint. For the first challenge lay three copies of this lap end to end.

~~~text
[0|2] [2|3] [3|0]
~~~

Keep one spare blank. The left and right ends of the whole row stay at 0. To win, clear the table. Write a row by listing the numbers along it just once per joint. The three-lap start is 0230230230. The empty row is 0.

1. **Play a triangle.** If its three numbers are $x,y,z$ in any order, exchange $[x|y]$ for $[x|z][z|y]$ or do the reverse. Reuse the triangle as often as needed. Score one play.
2. **Undo a return.** Remove neighboring $[x|y][y|x]$ for free. You may also insert such a pair for free at $x$ when $xy$ is the side of a listed triangle. Use available blanks for every insertion.
3. Work anywhere in the row. Keep the order of untouched dominoes. Reuse removed blanks. An exchange is atomic and needs only its net increase in blanks. Every intermediate row must fit. Reverse a solution to reset.

A triangle is a reusable permission on a reference card. Only the supply of dominoes is limited. If using ordinary paper, erase and relabel only the dominoes involved in the exchange. No permuting the line or moving its endpoints.

### Challenge A, nine dominoes and a spare

~~~text
013 014 015 025 026 027 036 047 123 124 126 156 237 245 346 347 456
~~~

Clear three laps in 19 plays. Try one or two laps with as many blanks as you like. Neither can be done.

### Challenge B, twelve dominoes and a spare

~~~text
013 017 024 027 036 046 056 057 123 125 134 146 156 167 237 245 345 357 367
~~~

Clear four laps in 28 plays. One, two and three laps are all impossible here.

### Solution strips

Read across each line, continuing at the next. Each entry shows the entire new row. For example the first change in A replaces the first 23 by 21,13 using 123. Then 13,30 becomes 10 using 013. The last 020 disappears for free.

~~~text
A
0230230230  02130230230  0210230230  02102130230  0210210230
02102102730  0210210730  02102104730  0210210430  021021430
02102430  021024360  02102460  021024560  02102560
0210560  021560  02160  0260  020  0

B
0230230230230  02130230230230  0210230230230  02102302302730
0210230230730  02102302301730  0210230231730  02102302316730
0210230231630  021023023160  0210230231460  021023023140
02102302340  021023023540  0210230237540  021023027540
02102307540  0210230540  02102306540  0210236540  02102376540
0210276540  021076540  02176540  0216540  021540  02540  0240  020  0
~~~

## Three minimum scores at once

| Challenge | First possible lap count | Distinct triangles | Fewest plays | Fewest dominoes added over the whole game | Smallest peak row |
|---|---:|---:|---:|---:|---:|
| A | 3 | 17 | 19 | 6 | 10 |
| B | 4 | 19 | 28 | 9 | 13 |

These minima apply to the indicated starting rows. Both solution strips attain all three scores simultaneously. A free insertion of a returning pair counts as two added dominoes. These lower bounds allow arbitrarily many blanks.

**Why every triangle matters.** Give an increasing edge $ij$ the opposite sign from $ji$. Encode a row by its signed edge counts and put $c=02+23-03$. Each paid move changes this vector by plus or minus one triangle boundary $ij+jk-ik$ for $i<j<k$. Free moves change nothing. If $D$ lists these boundaries as columns, every solution from $k$ laps gives an integer vector $z$ with $Dz=kc$. Its entries are the net triangle uses with signs chosen for erasure. A play followed later by the opposite play still costs two.

In each challenge the columns are independent over the rationals. Here are the solutions of $Du=dc$ in the card orders printed above, with $d=3,4$ respectively.

~~~text
A   2 -1 -1  1  1  1 -1 -1  2 -1 -1  1  1  1 -1  1 -1
B   2 -2  1  3 -2  1  1 -1  1 -1 -1 -1 -1 -2  3 -1  1  1  2
~~~

The [rational elimination](../../lab/loop_game.py) takes the edges in increasing lexicographic order. For each card column it swaps in a nonzero pivot row from the remaining rows, divides by the pivot and clears that column from every other row. It obtains 17 and 19 pivots and the displayed vectors after scaling the right hand side by $d$. Thus necessarily $z=(k/d)u$. A unit entry forces $d$ to divide $k$. For $k=d$, summing absolute entries forces at least 19 or 28 plays. Every entry is nonzero. Losing even one permission makes **every positive lap count impossible**. Charging different nonnegative prices per triangle still gives the exact optimum by weighting the absolute entries, since the witnesses attain every entry's separate lower bound. Repetition handles every multiple of $d$.

**Peak.** At the start there is no return to remove. Shortening any adjacent pair would require 023, which both decks omit. The first move must grow the row. The strips show that one extra space suffices.

**Total additions.** Write $L$ for initial length, $A$ for paid plays, $p,q$ for free pair insertions and deletions. Counting all increases and decreases gives

$$
\text{dominoes added}=(A-L)/2+p+q .
$$

The last move must be a free deletion, so $q\ge1$. Both strips use exactly that one deletion and no free insertion. The three lower bounds therefore agree with the table.

## Three ways to combine the permissions

Keep the one-lap start 0230 and let the supply of blanks be unlimited. Changing which endpoints are identified has a measurable effect.

| Choice | Minimum plays |
|---|---:|
| Both original travel switches on | 3 |
| Pool just the two printed lists on the same numbers | 5 |
| Color the two lists separately except at 0,2,3 | 47 |

**Both switches on.** The [original weights](../spaces/third_row.md#one-loop-with-four-different-orders) allow 40 triangles at the larger caps. They include 037, absent from both printed lists. Play

~~~text
0230  07230  037230  03730  030  0
~~~

**Pool the two lists.** This gives 29 triangles. Play

~~~text
0230  04230  014230  01230  031230  03230  030  0
~~~

Both counts are sharp. The number of paid plays is odd because only a triangle changes row-length parity. One play would require 023. With three plays, each of the edges 02,23,03 needs its own triangle since none of the available triangles contains more than one. The remaining sides must cancel. At each vertex the two incident triangles must therefore have the same extra vertex. This forces one common apex. The pooled lists have no such apex. The larger caps allow apex 7.

### Keep the two colors separate

Write numbers 1,4,5,6,7 in a different color on each list and the corresponding domino ends. A blue 1 and an orange 1 no longer match. Only 0,2,3 can be shared. For any $k\ge0$ the exact number of paid plays is

$$
\boxed{\displaystyle \min_{3u+4v=k}\ 19|u|+28|v|,\qquad u,v\in\mathbb Z.}
$$

Indeed, in any solution the signed boundary contributed by each color vanishes away from 02,23,03, since every other edge belongs to that color alone. A boundary has zero net flow at every vertex. On this three-edge circuit that forces an integer multiple of $c$. By the individual calculations the two contributions must be $3u c$ and $4v c$ and pay at least the displayed cost. Conversely, for every negative coefficient use the corresponding solution strip **backwards** to add full blocks of laps at the front. The positive coefficients now suffice to clear the whole row using forward strips. The intermediate rows are finite. This proves the price even against strategies interleaving both colors.

For one lap take $u=-1,v=1$. Start with 0230. Reverse A in front of it, growing three more laps. Clear the resulting four laps using B. That uses at most 13 dominoes. For two laps take $u=2,v=-1$. Reverse B and clear twice with A. To check the minimum for any $k$, start with one integer solution and vary it by $(4t,-3t)$. The convex price is linear between the zeros of the two coefficients. Test the nearest integers on each side of each zero.

## One lap can cost exponentially more than three

Add $27h+1$ triangle types to A, for any $h\ge1$. Keep all the original dominoes and the same starting lap. One lap now costs exactly

$$
T_h=28\cdot 2^h-27,
$$

while three still cost **19**. The one-lap optimum has a route using at most $3h+6$ dominoes at once. For $h=5$ this gives 869 plays in a row of at most 21 dominoes. B can replace A, in which case four laps still cost 28.

**Construction.** Name the old lap $a_0$. For $1\le i\le h$ make a fresh three-edge lap $a_i$ with two private numbers and the common base 0. Add the single triangle filling $a_h$. At level $i<h$ use the following [presentation disk](../universal/loop_space.md#from-letters-to-a-finite-complex) with boundary walk $w=a_i a_{i+1}^{-1} a_{i+1}^{-1}$. Write the nine boundary steps as $w_j w_{j+1}$, with $w_9=w_0$. Give the disk a private ring $v_0,\ldots,v_8$, with $v_9=v_0$, and a private hub $z$. Use three cards per step,

$$
\{w_j,w_{j+1},v_j\},\qquad
\{w_{j+1},v_j,v_{j+1}\},\qquad
\{v_j,v_{j+1},z\}.
$$

Repeated visits in $w$ do not identify any private vertex. Thus there are exactly 27 distinct cards per level.

**Forced cost.** Orient each disk coherently before identifying its boundary. Every private edge meets two triangles with opposite induced orientations. Their signed use counts must agree since the desired boundary never uses a private edge. These adjacencies connect the disk, so the whole disk has one signed multiplicity. Write $m$ for the first disk's multiplicity. Balancing the edges of each internal lap forces the next multiplicity to double, up to $2^h m$ uses of the last triangle. Thus the extra cards cost at least

$$
27 |m|\sum_{i=0}^{h-1}2^i+2^h|m|=T_h |m|.
$$

Only $a_0$ is shared with the original deck. For deck order $d$ and original price $P$ the same boundary argument gives the exact price

$$
\min_{du+m=k}\ P|u|+T_h|m| .
$$

Here $T_h\ge29>P$ and $d\in\{3,4\}$. For one lap the best choice is $m=1,u=0$. For $d$ laps it is $m=0,u=1$.

**How to spend exactly that much.** A step along a boundary segment can be moved to the private ring and the hub for three plays. On the first edge replace $w_jw_{j+1}$ successively by

~~~text
w_j v_j w_(j+1)
w_j v_j v_(j+1) w_(j+1)
w_j v_j z v_(j+1) w_(j+1)
~~~

On each later edge shorten $v_j w_j w_{j+1}$ to $v_j w_{j+1}$, insert $v_{j+1}$ between the two, then shorten $z v_j v_{j+1}$ to $z v_{j+1}$. This moves any nonempty segment to its four-edge spoke path, adding at most three dominoes above its original length. Use this on the first three steps of $w$ and undo it on the reverse of the other six. The two spoke paths coincide after reversal. The result replaces one lap by two at the next level, in 27 plays with peak nine. Erase the two children one at a time. The final triangle needs one play followed by a free return deletion. At most one pending three-edge sibling per ancestor is in the row. This gives the claimed peak and achieves the signed lower bound. Reversing any necessary blocks gives the general price formula as before.

## What the result means

The row is a based edge walk. The two local rules are elementary triangle homotopies and backtracks. Thus a solution really contracts the indicated loop, and the signed edge obstruction also rules out a continuous contraction in the underlying complex when the required integral chain is absent. In the [travel program](../spaces/third_row.md#one-loop-with-four-different-orders) the vertices stand for whole successful motions. The triangle counts price **these discrete edits**. They do not price arbitrary continuous deformations in the physical housing. The colored union and the extra disks are separate game designs.

Counting faces and tracking maximum loop length are standard filling-area and filling-length questions. See [Gersten and Riley](https://arxiv.org/abs/math/0008030) and [Bridson and Riley](https://arxiv.org/abs/math/0512162) on basepoint and splitting conventions. The distinction between chain and disk fillings is substantive, as in [Abrams et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC3845137/). Here the explicit move sequences certify equality with the chain lower bounds. Enormous filling costs in short presentations have strong precedents, including [Lishak's trivial-group examples](https://arxiv.org/abs/1504.00418). Our claims concern the exact finite prices, combined deck choices and bounded-space witnesses above. Historical priority has not been established.

~~~text
python -B lab/loop_game.py 3 --show
python -B lab/loop_game.py both --laps 1
python -B lab/loop_game.py 4 --depth 5 --laps 1
python -B -m unittest lab.test_loop_game
~~~

The [solver and checker](../../lab/loop_game.py) generate the small decks directly from the cap rows and check every neighboring pair of displayed states. The [tests](../../lab/test_loop_game.py) independently recompute signed boundaries, try deleting each permission, compare the arithmetic with bounded enumeration, test the three ways of combining the lists and stream routes through depth six. Large command-line runs report the formula without replay. No fabricated mechanism, hands-on trial or Lean proof is claimed.
