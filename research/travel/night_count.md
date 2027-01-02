# The four-tile switch

**Can you move both 1s to the front of the train?** You can rearrange a few neighboring tiles at a time, but every new timetable must run safely from start to finish.

The five-tile puzzle below comes from counting optimal [Night Line](../puzzles/hand_trial.md) plays. A third washer allows a new kind of detour. On eight rows there are **1,296** shortest scripts. Swapping neighboring clicks divides them into four disconnected groups of sizes 81, 243, 243 and 729. Changing three clicks at a time still leaves the same groups. With four, all connect.

This note gives an exact counting algorithm for positive prices and hereditary center permissions, a shorter recurrence for interchangeable washers, and the minimum rewrite length for that game at every size. **Four washers** give the most bits of choice per click on every board of 54 or more rows. On 53 rows five still win.

## Play with five tiles

Write 6, 4, 1, 1 and 2 on loose tiles. Lay them in that order. Use six counters on three spaces each and three washers. Put washers on the two counters in C. A tile numbered $i$ tells counter $i$ to slide **one space right**.

~~~text
    Start       Finish
    L C R       L C R
1   ● · ·       · · ●
2   ● · ·       · ● ·
3   · · ●       · · ●
4   · ● ·       · · ●
5   · · ●       · · ●
6   · ● ·       · · ●

     6 4 1 1 2   →   1 1 ? ? ?
~~~

1. Each counter in C needs a washer. Give it back when the counter leaves. Below row 1 each C needs an R directly above it.
2. Check the R's from top to bottom. Mark each one immediately followed by C. In the list of R's alone, every run of marks after an unmarked R must have even length. A run at the start may be any length.
3. Put a paper frame over consecutive tiles and reorder just those tiles. The new order must still run from Start to Finish with every intermediate position legal. Check by playing it and reversing the slides to reset. Restore the previous tiles on a failed attempt.

Try a frame covering three tiles. Then widen it by one. The goal is the same in both games.

### Solution

These are all four working orders. Read the pictures downward after each slide.

| Order | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| 64112 | LLRCRR | LLRRRR | CLRRRR | RLRRRR | RCRRRR |
| 61412 | LLRCRR | CLRCRR | CLRRRR | RLRRRR | RCRRRR |
| 16412 | CLRCRC | CLRCRR | CLRRRR | RLRRRR | RCRRRR |
| 11264 | CLRCRC | RLRCRC | RCRCRC | RCRCRR | RCRRRR |

Move down the table. The first two changes use adjacent swaps. The last rearranges the final four tiles. To reach the last line from **any** other line at least four consecutive tiles must change together. The critical picture RLRCRC has one unmarked R followed by two marked ones. Moving either bottom center out at this instant would leave a lone mark after an unmarked R.

There are only 60 orders to test. Below we derive why this obstruction recurs on arbitrarily long lines. Appending the fixed signed clicks $+2,-1,-3,-5$ gives exactly the four shortest transfers from LLRCRC to CRCRCR.

## Counting without a graph of board positions

Use the [boundary transfer theorem](../puzzles/night_three.md#exact-transfers-for-every-hereditary-rule). Allow either click direction. Row $i$ costs $c_i>0$ both ways. A script records signed row numbers, ignoring washer identities. A hereditary family of allowed center sets contains all singletons and is closed under taking subsets. Only nonadjacent sets are relevant.

On $m$ rows, $X_A$ has centers $A$, their required supports, and all remaining counters left. For $m\notin B$, $Y_B$ is $X_B$ with the final counter right. The earlier theorem gives the minimum from $X_A$ to $Y_B$ as

$$
Q_m(A,B)=D_m-a(A)-a(B),\qquad a(A)=\sum_{i\in A}a_i .
$$

Start at $D_0=0$. The possible sets $T$ for a crossing of row $m$ lie in rows 1 through $m-2$ with $T\cup\{m\}$ allowed. Write

$$
P_m=\max_T a(T),\quad \mathcal M_m=\{T:a(T)=P_m\},\quad
D_m=2(c_m+D_{m-1}-P_m),\quad a_m=D_m-D_{m-1}-c_m ,
$$

where the maximum and maximizing family use only possible sets. The $D_m$ increase strictly. Recall $2a(A)\le D_j$ if $j=\max A$, with equality exactly when $A\setminus\{j\}\in\mathcal M_j$.

### The recursion

Let $N_m(A,B;H)$ count minimum-price transfers compatible throughout with extra washers held at a set $H$ of higher rows. Every center set used must be allowed in union with $H$. Keep the **original** prices and maxima throughout. An extra reservation may eliminate every optimum. We never substitute the optimum of a more restricted game. Write $N_m(A,B)$ when $H$ is empty.

Return zero if an endpoint violates the reservations. On one row the route is unique **only if** $H\cup\{1\}$ is allowed. Otherwise return zero, even if both endpoints are legal, since crossing needs a center visit. For instance, if rows 1 and 4 cannot share the center, reserving 4 and 7 blocks the one-row crossing from L to R. Use one for the empty transfer on zero rows. In sums omit every $T$ for which $H\cup T\cup\{m\}$ is forbidden.

If $m\notin A$,

$$
N_m(A,B;H)=\sum_{T\in\mathcal M_m}
N_{m-1}(A,T;H)\,N_{m-1}(B,T;H).
$$

Indeed the price bound charges the segments before the first and after the last click of $m$ and two such clicks. Equality leaves no other movement in between. Both clicks take place at the same maximizing prefix.

If $m\in A$, put $U=A\setminus\{m\}$. Sum over **all** possible $T$:

$$
N_m(A,B;H)=\sum_T W_m(U,T;H)\,N_{m-1}(B,T;H).
$$

Here $W_m$ counts ways to wait with row $m$ centered, going from $X_{U\cup\{m\}}$ to $X_{T\cup\{m\}}$ for exactly $a(T)-a(U)$. This is the equality condition of the [variation bound](../puzzles/night_three.md#what-happens-while-the-last-washer-is-held). The bound excludes leaving C and returning in a tight wait. That would add two positive clicks to a prefix already costing at least the required difference. Thus each script has one cut at the single release of $m$. The remaining prefix script runs backwards.

### Counting tight waits

Use one more count $G(A,B;H)$ for movement between $X_A$ and $X_B$ at exact cost $a(B)-a(A)$, with the indicated reservations. Pad with L if needed. Both $G$ and $W$ return one on equal endpoints and zero on a nonpositive difference for unequal endpoints. Check endpoint permissions first.

For $W_m(U,T;H)$ the following rules suffice.

* Adding row 1 alone costs $a_1=c_1$ and has exactly one script.
* Otherwise let $i=\max(U\cup T)$. Unless $i\ge2$ and $i$ belongs to both, return zero. If it does, return
  $G(U\setminus\{i\},T\setminus\{i\};H\cup\{i,m\})$ on the first $i-2$ rows.

To justify this, a regular visit while $m$ is centered has all R's marked. A direct click to another such visit only changes row 1. During any intervening irregular excursion the last two marks support fixed centers $i,m$ by the variation proof. Thus the highest other center $i\ge2$, if present, stays fixed for the whole wait. Strip off its support and everything below. This is a bijection of walks. In the reverse direction append the two fixed marked supports and centers with L's between as needed. Two final marks preserve every parity test, even if the earlier part of the board becomes irregular. The two reservations enforce exactly the remaining permissions.

For $G(A,B;H)$ let $j=\max(A\cup B)$ and use these rules.

1. If $j\notin B$, return zero.
2. If $j$ occurs in both, return $W_j(A\setminus\{j\},B\setminus\{j\};H)$.
3. Otherwise put $V=B\setminus\{j\}$. Return zero unless $V\in\mathcal M_j$. If it is, return $N_{j-1}(A,V;H)$.

**Proof.** No row with index greater than $j$ in the padded length can move. If $v>j$ is the largest index moved, cutting before its first and after its last click costs at least $D_v-a(A)-a(B)$ as in the crossing bound. This is strictly greater than $a(B)-a(A)$ because $2a(B)\le D_j<D_v$.

If $j$ occurs only in $A$, write $U=A\setminus\{j\}$. At the last click of $j$ let the other centers be $T$. The variation bound and the remaining prefix give a bill of at least
$$
|a(T)-a(U)|+c_j+D_{j-1}-a(B)-a(T).
$$
Subtract the required difference. At least $c_j+a_j$ remains since $2a(B)\le D_{j-1}$. If $j$ occurs in both, leaving and returning to C would again cost strictly more than the variation.

Finally, if $j$ occurs only in $B$, the cost through its first arrival at C is at least
$$
D_{j-1}-a(A)-P_j+c_j=D_j/2-a(A).
$$
As $a(B)\le D_j/2$, equality requires $V$ maximizing and the arrival to finish the walk immediately. Conversely any counted prefix followed by this click works. For $j=1$ this is just the single click. The recursion descends in row number, with a call from $G$ to $W$ at the same level always followed by a decrease.

This solves the boundary count for every hereditary rule. The state of the calculation is a few sets of parked indices. General tables can themselves be exponentially large. If only regular pictures are allowed, keep just the unchanged wait and the single addition of row 1 in $W$.

## A shorter formula for interchangeable washers

Let $k\ge1$ be the supply and $h=2k$. Let $Z_n$ count the optimal scripts from home to only the last row right, with $Z_0=1$. All positive price lists have the same optima by simultaneous row minimality. Hence we may work with unit prices.

The following small table counts release schedules. For a gap $r\ge0$ write $F(\ell,r,j)$ with $0\le\ell<k$ and $0\le j\le\min(r,2(k-\ell))$. Start with $F(0,r,j)=1$.

* For even $\ell>0$, sum $F(\ell-1,r,s)$ over $j\le s\le\min(r,2(k-\ell))$.
* For odd $\ell$, take $F(\ell-1,r,j)$ and, only when $j=0$ and $r\ge1$, add $F(\ell-1,r,1)$.

Put $f_r=F(k-1,r,0)$. Then

$$
\boxed{Z_n=1\quad(0\le n\le h),\qquad
Z_n=Z_{n-1}\big(f_{n-h}f_{n-h-1} Z_{n-h}\big)^2\quad(n>h).}
$$

For three washers the $f_r$ are $1,3,4,4,4,\ldots$. Therefore $Z_7=9$, $Z_8=1296$ and $Z_n=256Z_{n-1}Z_{n-6}^2$ for $n\ge9$. Ten rows give 84,934,656 scripts. A suffix sum for each even layer computes all counts through $n$ in $O(nk^2)$ arithmetic operations. The integers can grow very large. Modular evaluation uses the same formula.

### Why these are the schedule counts

Write $C_j=\{j,j-2,\ldots\}$ down to the last positive index, with $C_0$ empty. The unique maximizing set for row $m$ is $T_m=\{m-2,m-4,\ldots\}$ truncated after $k-1$ positive terms. The crossing product consequently implies a factorization
$$
N_m(A,B)=Z_m g(A)g(B),\qquad g(\varnothing)=1.
$$
Indeed when $m\notin A$ substitute the preceding factorization into the crossing product. This keeps every old $g$ and gives $Z_m=(Z_{m-1}g(T_m))^2$. For $m\in A$ the waiting sum defines a new factor, independent of $B$:
$$
g(A)=p_m\sum_T W_m(A\setminus\{m\},T;\varnothing)\,g(T),\qquad
p_m=Z_{m-1}/Z_m .
$$
On one row both factors are one.

For $j\le h$, $a(C_j)=D_j/2$ since its lower centers maximize at $j$. No positive tight wait is possible starting there. The two formulas give $Z_j=g(C_j)=1$ by induction. For $j<s\le h$, the tight walk $X_{C_j}\to X_{C_s}$ is unique by the rule for $G$. It passes all intermediate packed positions $X_{C_d}$ for $j<d<s$ since concatenating successive tight walks still attains equality. Call the part from $X_{C_{d-1}}$ to $X_{C_d}$ block $d$. It uses $d$ clicks because $D_d=d(d+1)$ in this range.

Consider starting centers
$$
A=\{r+2\ell,r+2\ell-2,\ldots,r+2\}\ \cup\ C_j,
$$
with $\ell$ high centers and $j\le r$ as in the table. For $\ell>0$ consider waiting at the largest center before releasing it.

* When $\ell$ is even, strip the $\ell$ high centers in pairs by the wait rule. This leaves a tight growth walk on $r$ rows starting from $C_j$ with $\ell$ reservations. A positive increase must end with a maximum index $s>j$ by $a(C_j)=D_j/2$. By the last rule for $G$ its endpoint must be $\{s\}\cup T_s$. For $s>2(k-\ell)$ this requires too many washers. Otherwise it is $C_s$. The unique walk by consecutive blocks fits because $s$ rows use at most $\lceil s/2\rceil$ centers. Taking $s=j$ permits no change.
* When $\ell$ is odd, strip pairs until one high center remains. The single extra click on row 1 is available for $j=0$ and $r\ge1$. For $j=1$ no increase is possible. For $j\ge2$ stripping that last high center together with $j$ leaves $C_{j-2}$ on $j-2$ rows, already at maximum value there.

Thus removing the largest high center gives exactly the alternatives in the table. Induction gives
$$
g(A)=F(\ell,r,j)\prod_{u=1}^{\ell}p_{r+2u}.
$$
For $m\ge h$ apply this to $T_m$ with $\ell=k-1$, $r=m-h$, $j=0$. Multiply the formulas for $Z_n$ and $Z_{n-1}$. The two products of $p_i$ together cover the consecutive indices $n-h+1$ through $n-2$, telescoping to $Z_{n-h}/Z_{n-2}$. Cancellation gives the boxed recurrence.

## Four washers give the most choice per click

For each **fixed** supply $k$, measure choice by the limit $\eta_k$ of $\log_2 Z_n/D_n$ as the number of rows grows. This counts the bits needed to index an optimal script per click, using unit prices. Player difficulty would require a separate experiment.

**The unique maximizer in the limit is four washers.** Its rate is about 0.15639 bits per click. Three give about 0.14727 and five about 0.15537. The [finite comparison](#the-last-change-is-at-54-rows) below lets the supply change with the board size too.

To prove the limit, put $q=1/\rho_k$, where $q+2q^{2k}=1$, and $x=1-q$. Then

$$
\eta_k=x^3\sum_{r\ge1} q^{r-1}\log_2 f_r .
$$

Indeed both generating functions for $\log_2 Z_n$ and $D_n$ have denominator $1-z-2z^h$ by the two recurrences. Their respective numerators are
$$
2z^h(1+z)\sum_{r\ge1}z^r\log_2 f_r,\qquad
2z(1-z^h)/(1-z)^2.
$$
The first sum has a geometric tail since $f_r$ is constant from $L=\max(1,2k-4)$ onward. The even schedule layers can never raise the low index past $2k-4$, and the odd layers only add 1 from zero. Both numerators are analytic in the open unit disk. The denominator has a simple root at $q$ with every other root of larger modulus, by the triangle inequality with equality requiring positive real $z$. Subtracting the simple pole leaves terms with larger radius of convergence. Thus the limit is the ratio of numerators at $q$, giving the formula. For $k=1$ the first numerator vanishes. For every larger fixed supply the count therefore grows doubly exponentially in $n$.

Each schedule increases the low index monotonically from zero, bounded by $r$, across $k-1$ releases. Recording the increases and the unused remainder is a weak composition of $r$ into $k$ parts. Hence
$$
f_r\le\binom{k-1+r}{r}\le k^r,\qquad
\eta_k\le x\log_2 k.
$$
From $x=2(1-x)^{2k}\le2e^{-2kx}$ one gets $x\le\ln(4k)/(2k)$ for $k\ge2$, since $2kx\exp(2kx)\le4k$. The resulting upper bound decreases for $k\ge160$. Already at 160 it is below $6.5\cdot7.5/320<0.156$.

**Finite certificate.** For $2\le k<160$, the check named `test_entropy` uses only integer comparisons. It bounds the rate strictly above 0.156 for four and strictly below 0.156 for every other tested supply. Bracket $q$ between consecutive multiples of $2^{-24}$ by bisection. Evaluate
$$
x^2\left(x\sum_{r=1}^{L-1}q^{r-1}\log_2 f_r+q^{L-1}\log_2 f_L\right)
$$
with separate lower or upper endpoints for $x,q$. For a positive integer $a$, the bit length of $a^p$ divided by $p$ bounds $\log_2 a$ above, and subtracting $1/p$ gives a lower bound. Use exact schedule counts and $p=4096$ through 19. From 20 through 159 the binomial upper bound with $p=8$ suffices.

### The last change is at 54 rows

For any $n\ge54$, four washers give **strictly more than 0.156 bits per click**. Every other supply, even one chosen specifically for that size, gives strictly less. For example at 53 rows the rates for four and five are about 0.156440 and 0.156481. At 54 they are about 0.156265 and 0.155791. The following winners are unique except in the first entry, where every count is one.

| Rows | Best supply | Rows | Best supply |
|---|---:|---|---:|
| 1–4 | Any | 33 | 6 |
| 5–7 | 2 | 34–35 | 12 |
| 8–10 | 3 | 36–37 | 13 |
| 11–13 | 4 | 38–39 | 7 |
| 14–16 | 5 | 40–41 | 14 |
| 17–19 | 6 | 42–45 | 8 |
| 20–22 | 7 | 46–48 | 6 |
| 23–25 | 8 | 49 | 9 |
| 26–27 | 9 | 50 | 4 |
| 28–30 | 10 | 51–53 | 5 |
| 31–32 | 11 | 54 onward | 4 |

**Proof.** Set $b_r=\log_2 f_r$, $h=2k$ and $E_n=156D_n-1000\log_2 Z_n$. A negative sign means the rate beats the threshold. Through $h$ rows, $E_n=156n(n+1)$. Thereafter the two recurrences give, for $r\ge1$,

$$
E_{h+r}=E_{h+r-1}+2E_r+312h-2000(b_r+b_{r-1}).
$$

**Finite part.** One washer always gives a unique script. For $2\le k<160$, the integer check **test_finite_entropy** in the [checker](../../lab/test_night_count.py) propagates upper and lower bounds through $54+3h$ rows. For $k<44$ it encloses $b_r$ by the bit-length rule above with $p=2048$. For $44\le k<160$ it uses just the upper bound from the binomial coefficient with $p=8$. Only $1\le r\le h$ need calculation because $b_0=0$ and the tail is constant. For the table through row 53, compare the winner's lower rate with every rival's upper rate by integer cross multiplication. Supplies above 26 still have only one script at these sizes.

From row 54 through the checked range all signs are as claimed. For four washers $312h-4000b_h<0$, so the recurrence keeps the sign negative forever. For every other tested supply the final $h$ values satisfy $E_n\ge2000b_h$. The term $2E_r$ therefore pays the entire $4000b_h$ at the next step. This propagates the bound indefinitely.

**All larger supplies.** For $k\ge160$ the binomial series at $1/16$ gives

$$
f_r\,16^{-r}\le\binom{k-1+r}{r}16^{-r}
\le(16/15)^k,\qquad b_r\le4r+k/10,
$$

since $16^{10}<2\cdot15^{10}$. For $1\le r\le h$, the largest possible drop from $E_{h+r-1}$ to $E_{h+r}$ is bounded above by

$$
\max(0,400k+16000r-312r^2).
$$

Here $2E_r=312r(r+1)$ and we discarded the positive $312h$. For $r\ge k/2$ the bound vanishes since $400k\le800r$ and $r\ge80$. On earlier steps charge the $400k$ term at most $k/2$ times, then sum only the positive terms of the remaining quadratic. The total possible loss is at most

$$
200k^2+\sum_{r=1}^{51}(16000r-312r^2)=200k^2+7\,011\,888.
$$

As $E_h\ge624k^2$, every value from $h+1$ through $2h$ exceeds $6000k$. The inequality holds at 160 and the quadratic margin increases thereafter. Finally $f_h\le\binom{3k-1}{2k}<2^{3k}$, hence $6000k>2000b_h$. The same induction as in the finite part finishes the proof.

## How wide a frame do you need?

Return to the home challenge with interchangeable washers. Arrange a complete optimal script as signed click tiles. In one edit replace a consecutive block by another of equal length, keeping a complete optimal script. The upper bound below uses **only permutations** of the selected tiles. The obstruction applies even when arbitrary replacement is allowed.

Let $t=\min(n-2k,2k-4)$. The least frame width connecting every pair of optimal scripts is

| Case | Width in clicks |
|---|---:|
| $k=1$ or $n\le2k$ | 0, a unique script |
| Otherwise with $t<2$ | 2 |
| Otherwise | $t+2$ |

In particular the five-tile puzzle tests the first jump from two to four. With four washers the width eventually reaches six. No constant frame works across all supplies.

### Moving a release earlier

Consider the recursive calls from home. Each side's parked set has the high centers and low $C_j$ just analyzed, or is simply packed. The initial sets are empty. Crossings introduce only $T_m$, waits change the low part by the table, and releases drop the largest center. Thus every gap parameter introduced by a nonpacked $T_m$ is at most $n-2k$.

Normalize an optimal script to the one taking no voluntary waits. Induct on transfer size. A crossing separates two smaller transfers by two fixed clicks. For a start with $m$ centered, first normalize the remaining smaller transfer **after** the release. If the wait was one click on row 1, exchange it with the release. After releasing $m$ the top click is still legal since the formerly marked final support is now a trailing unmarked R.

For an even group of $\ell\ge2$ high centers the wait consists of consecutive low blocks. The normalized continuation starts by releasing the next high center $m-2$. Indeed after the release of $m$ we traverse the reverse transfer from $Y_T$ to $X_B$ on $m-1$ rows. Whether $m-1$ ends at C or L, its initial segment is a forward transfer on $m-2$ rows from $X_T$ by the two recursion cases. That transfer starts with $m-2$ held.

Slide the two releases earlier across the low blocks one block at a time, last block first. Each cut between blocks is a packed low position, so the releases are legal. Replaying a postponed block after the releases preserves parity because the remaining high centers append an even number of marks followed by unmarked R's. It uses fewer washers. A block of length $d\ge2$ requires $d+2$ tiles, with $d\le\min(n-2k,2(k-\ell))\le t$. For block 1, move the two releases past its single click by two adjacent swaps. After eliminating the wait, apply induction to the new continuation. Reversal preserves every permitted edit. This proves sufficiency.

### Why a smaller frame fails

For $n>2k$ and $k\ge2$ there is more than one optimum since $f_{n-2k}\ge2$. One tile cannot change a script, since every shortest route has the same row counts and each row's net displacement is fixed.

Assume $t\ge2$. Every home script contains, in reverse, the transfer $(T_n,T_{n-1})$ on $n-2$ rows at the same click indices. This follows by expanding the first two crossings. Work in its forward direction. It starts with $\ell=k-1$ high centers and no low centers, with gap $r=n-2k$.

The releases of these high centers proceed in descending order interleaved only with the low blocks from the table. To see why this applies to every script, after each release expand the reversed child as above. Even if it has a wait of its own at the far end, it begins with a transfer on two fewer rows from the remaining set. After all high releases we have a transfer on $r$ rows starting at a packed $C_s$, $s\le t$. Every such continuation first completes the low blocks through $C_t$. For $s<t$ descend through the first crossing subproblems to size $t$, where the first arrival at C is forced to be $X_{C_t}$ using the unique packed walk.

Focus on the last pair of releases, rows $r+4$ and $r+2$. They can both come **after** block $t$, by saving the entire wait for that pair. They can also come earlier, by choosing no waits. In the late case they occupy positions
$$
\ell-2+\frac{t(t+1)}2+1,\qquad
\ell-2+\frac{t(t+1)}2+2
$$
in this transfer. In every other case the first comes by $\ell-2+(t-1)t/2+1$. The second also precedes completion of block $t$, since a lone high center can delay only for block 1. All these prefixes consist solely of the fixed high releases and the low blocks through $t$. Thus any edit changing between the two cases must cover at least $t+2$ clicks. The neighboring transfers cannot change this fixed interval.

### Checking a hundred billion scripts without listing them

At twelve rows and four washers there are **135,895,449,600** shortest scripts. A five-click frame gives four components of sizes 5,435,817,984, 21,743,271,936, 21,743,271,936 and 86,973,087,744. With six clicks they all connect. After a search for shortest routes, the independent reconfiguration calculation uses just the 323 positions on those routes.

Use breadth-first search with the marked-run legality test, then follow predecessor edges from the goal to keep the shortest-path graph. For each vertex at depth $d$, group shortest prefixes by edits of width at most $w$. Each class stores its size and the sets of ancestor class identifiers it visits at each of the last $w$ depths, including its own.

First extend each predecessor class by the final click. Such an extension stays connected. Edits missing the last click are already covered. An edit touching that click preserves a prefix of length $\max(0,d-w)$. Thus join extensions whose ancestor sets at that depth overlap, taking transitive closure. This is sufficient too. Choose representatives reaching a common ancestor class, edit their early prefixes within that class until identical, then replace the final block. Keeping a fixed suffix is legal because the earlier edits preserve the ancestor's endpoint. Sum the sizes and take unions of the recent ancestor sets in each resulting class.

The check also reaches fourteen rows and five washers. [Bonsma, Definition 1 and Lemma 3](https://arxiv.org/pdf/1204.5613#page=5) provides a precedent for compressing shortest-path rerouting problems by classes of prefixes. Here we retain all classes, their multiplicities and ancestor sets for a frame of arbitrary width. The cost can still grow very large when the number of prefix classes is large.

## Evidence and prior work

~~~text
python -B -m unittest lab.test_night_count
python -B -c "from lab.test_night_count import counts,window; print(counts(10,3),window(10,3))"
~~~

The [checker](../../lab/test_night_count.py) compares the general count with shortest-path search on the traced wiring. It covers all hereditary tables through six rows for the home challenge, all boundary transfers through five, twelve sampled weighted tables on seven and eight rows, and every distinct interchangeable supply through eight, including the regular-only variant. The reserved one-row example is a regression check. It checks the five-tile puzzle by all permutations. It compares the two count formulas through size 16 for supplies one through six and directly computes frame connectivity on selected small boards.

[Asplund et al., Proposition 9 and Corollary 12](https://arxiv.org/pdf/1705.09385#page=5) describe products at shared waypoints and cubes from chains of squares. [Gajjar, Jha, Kumar and Lahiri](https://cdn.aaai.org/ojs/21211/21211-13-25224-1-2-20220628.pdf#page=2) study rewriting successive vertices of shortest paths. A window of $w$ clicks changes at most $w-1$ successive interior vertices. Here the minimum window is determined by the washer supply, with a matching construction using the same tiles. The [two-washer cube](night_law.md#all-shortest-scripts) is a special case of the adjacent-swap regime.

The count assumes strictly positive costs. A free reversible loop could give infinitely many price-optimal scripts. The window theorem concerns the ordinary home challenge with the full circuit rule. No physical trial, Lean verification or historical priority is claimed.
