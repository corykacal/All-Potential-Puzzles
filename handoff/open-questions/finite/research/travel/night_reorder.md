# How many tiles must you rearrange at once?

Write a shortest [Night Line](../puzzles/hand_trial.md) solution on loose tiles, one signed tile for each click. Another shortest solution may use exactly the same tiles in another order. You may take up some consecutive tiles, rearrange them and put them back, and the strip must again be a solution. **On eight rows some rule makes you take up 144 tiles at once, and no rule asks for more. On nine, ten and eleven rows the exact numbers are 320, 672 and 1402.** One family of rules reaches all four numbers. On $n$ rows it needs about $\tfrac34\cdot2^n$ tiles. The share of the solution that must be taken up can come as close to the whole solution as you like.

If you may also swap tiles for others, a window of less than half of the solution is always enough. The largest share that such a replacement can need is exactly 14 of 66 clicks on seven rows, 26 of 100 on eight, 40 of 140 on nine and 62 of 192 on ten.

## An example on eight rows

Any single row may be centered. Rows may be centered together only inside one of these groups.

~~~
 2 4     3 5     2 4 7     1 5 7
~~~

On the first seven rows this is the [sixteen-click challenge](night_gap.md#a-sixteen-click-challenge) inside a game of 126 clicks. That game has two shortest solutions $A$ and $B$. They agree except for sixteen clicks in the middle. Row 8 may only be centered alone, so a shortest solution on eight rows plays $A$ or $B$, clicks row 8 twice and undoes $A$ or $B$. That makes four solutions of 254 clicks.

In the sixteen clicks $A$ moves row 1 six times and $B$ moves it four times. So "first $A$, then undo $B$" and "first $B$, then undo $A$" use the same tiles, and the other two solutions do not. The two differ from the first place where $A$ and $B$ part to its mirror image. The first 55 tiles and the last 55 agree, and the 144 tiles between them must be rearranged in one go.

Now add row 9 and allow it to be centered together with row 7. A solution crosses row 9 while row 7 waits in the center. Row 7 now crosses only twice, near the start and near the end, and each time there is the choice between $A$ and $B$. A solution has 408 clicks, and 298 of them must be rearranged at once.

## What counts as a window

A **rule** lists the sets of rows that may be centered together. It contains every single row and every subset of each of its sets. All clicks cost one. A **script** is a shortest solution of the home challenge, from all rows left to only the last row right. Two scripts **use the same tiles** if every signed click occurs equally often in both. A **rearrangement** of width $w$ permutes at most $w$ consecutive clicks and gives a script again. The **window** of a rule is the least $w$ for which rearrangements of width at most $w$ connect any two scripts that use the same tiles.

Put

$$
G(n,r)=3\cdot2^{n-2}-19\cdot2^{n-r-2}-2^{r-1}+6,\qquad G(n)=\max_{5\le r\le n-3}G(n,r).
$$

The maximum is at $r=\min(\lfloor n/2\rfloor+2,\;n-3)$. So $G(8)=144$, $G(9)=320$ and

$$
G(2k)=3\cdot2^{2k-2}-51\cdot2^{k-4}+6\quad(k\ge5),\qquad G(2k+1)=3\cdot2^{2k-1}-35\cdot2^{k-3}+6\quad(k\ge4).
$$

| Result | Status |
|---|---|
| The window is at most 2 through seven rows | `computed`, every rule |
| The largest window is 144, 320, 672 and 1402 on eight to eleven rows | `computed`, every rule, with Lemma 2 |
| For every $n\ge8$ some rule has window $G(n)$ | `written` |
| No rule with a single choice of parked sets, made twice or between two sets, has a larger window | `written` |
| Every window is less than $3\cdot2^{n-1}$, about twice $G(n)$ | `written` |
| The window can be more than any given share below 1 of the solution | `written` |
| Replacements shorter than half of a solution connect all scripts | `written` |
| The largest share of a replacement is 14/66, 26/100, 40/140, 62/192 on seven to ten rows | `computed`, every rule |

We do not know whether $G(n)$ is the largest window for every $n\ge12$.

## Same tiles means same parking

We use the facts from [the note on replacements](night_gap.md#the-numbers-we-need) and its letters. $D_m$ is the price of the home challenge on $m$ rows, $a_m$ the value of row $m$, $\mathcal M_m$ the family of best sets to park while row $m$ crosses, and $P_m$ their value. A script on $m$ rows from $X_A$ to $Y_B$ either crosses row $m$, if $m\notin A$, at some $T\in\mathcal M_m$, or releases it. Call a script **plain** if nothing moves while a row is waiting for its release. Then a script is fixed by the sets chosen at its crossings, and these choices are free.

**Lemma 1.** Two plain scripts use the same tiles exactly when every row is parked equally often in both, counted over all crossings.

*Proof.* Let $K_m$ be the number of clicks of row $m$ and $N_m$ the number of crossings of higher rows at which $m$ is parked. Row $n$ has $K_n=2$. A crossing of row $m+1$ clicks it twice and contains two transfers on $m$ rows. A release clicks it once and contains one. So there are $K_{m+1}$ transfers on $m$ rows. Each set parked at a crossing is an end of both transfers inside it, and each of its rows is released once in each of them. So $2N_m$ of the transfers on $m$ rows release row $m$ with one click and the others cross it with two, which gives

$$
K_m=2K_{m+1}-2N_m .
$$

The numbers $K$ and $N$ determine each other. The start and the finish fix the difference between right and left clicks of each row. ∎

**Lemma 2.** Rearrangements of width at most $\max(2,2^{n-6}+1)$ turn every script into a plain one.

*Proof.* We show it for transfers on $m$ rows by induction on $m$. At a crossing treat both halves. Let $m\in A$ and $U=A\setminus\{m\}$. The script is $\omega\,m\,\bar\tau$, where the wait $\omega$ turns $U$ into $T$ and $\tau$ is a shortest script from $X_B$ to $Y_T$ on $m-1$ rows. Make $\tau$ plain. If $\omega$ is the click $+1$, exchange it with $m$. Otherwise $U$ and $T$ have the same largest row $i\ge3$, and $\omega$ moves only rows up to $i-2$. Since $\tau$ is plain, $\bar\tau$ starts by moving row $i$ right. Replace $\omega\,m\,i$ by $m\,i\,\omega$, which is legal as shown [there](night_gap.md#why-no-rule-does-worse). In both cases the script now starts with $m$, and what follows is a shortest transfer on $m-1$ rows. Apply induction to it. In the home challenge a row that waits is parked while a higher row crosses, so $m\le n-2$ and $i\le n-4$. The wait has at most $D_{i-2}/2\le2^{n-6}-1$ clicks. ∎

So a window above $2^{n-6}+1$ is at most the window among plain scripts. Scripts with waits can only provide shortcuts.

## Two crossings with a choice

Suppose that only row $t<n$ has a choice, so $\mathcal M_m$ has one element for every $m\ne t$. Then every plain script crosses row $t$ equally often, say $X_t$ times.

**Lemma 3.** Let $X_t=2$. Let $\rho$ be the largest number of clicks that remain when two plain scripts on $t-1$ rows from home to $Y_S$ and $Y_{S'}$ part, for $S,S'\in\mathcal M_t$. Then the window of plain scripts is at most

$$
D_n-D_t+2+2\rho\;\le\;2^{n-t}(D_{t-1}+3)-2P_t+2\rho .
$$

There is equality on the left for $\mathcal M_t=\{S,S'\}$, and on the right if all rows above $t+1$ park exactly $\{t\}$ and row $t+1$ parks nothing.

*Proof.* The first crossing of row $t$ comes after $D_t/2-1$ clicks, because before it all higher rows are left and nothing is parked. The same holds for the last crossing read backwards. So two scripts with the same tiles differ at most from $\rho$ clicks before the first crossing to $\rho$ clicks after the last. This has width $D_n-2(D_t/2-1-\rho)$. If $\mathcal M_t$ has just two elements, the scripts that choose $S$ once are the only ones with the same tiles and different choices. There are two of them, and a rearrangement between them has this width.

There are $K_{t+1}$ transfers on $t$ rows. Two cross row $t$, and the other $K_{t+1}-2$ release it. Together they are as long as $K_{t+1}D_t$ less the values of all sets at their ends, so at most $2D_t+(K_{t+1}-2)(D_t-a_t)$. Here $D_t-a_t=D_{t-1}+1$. With $K_m\le2^{n-m+1}$ we get

$$
D_n\le\sum_{m>t}2^{n-m+1}+2D_t+(2^{n-t}-2)(D_{t-1}+1).
$$

Insert $D_t=2(1+D_{t-1}-P_t)$. If rows $t+2,\ldots,n$ park exactly $\{t\}$ and row $t+1$ nothing, then $K_m=2^{n-m+1}$ for $m>t$, row $t$ is parked $2^{n-t-1}-1$ times, all bounds are equalities, and $X_t=K_{t+1}-2N_t=2$. ∎

## The family

Let $5\le r\le n-3$ and $t=r+2$. Allow the groups

$$
\{2,r-1\},\ \{r-2,r\},\ \{1,r,t\},\ \{2,r-1,t\}\quad\text{and}\quad\{t,m\}\ \text{for}\ t+2\le m\le n.
$$

**Theorem 1.** The window of this rule is $G(n,r)$.

*Proof.* The best partners are $\{2\}$ for row $r-1$, $\{r-2\}$ for row $r$, $\{t\}$ for rows above $t+1$ and nothing for the other rows except $t$. So $D_{r-2}=2^{r-1}-2$ and

$$
D_{r-1}=2^r-8,\quad a_{r-1}=2^{r-1}-7,\quad D_r=3\cdot2^{r-1}-12,\quad a_r=2^{r-1}-5 .
$$

Hence $a_1+a_r=a_2+a_{r-1}=2^{r-1}-4$, and $S=\{1,r\}$ and $S'=\{2,r-1\}$ tie at row $t$. Nothing else that is allowed with row $t$ has this value. On the first $t$ rows this is the rule of [the note on replacements](night_gap.md#which-rules-reach-it), which shows $\rho=2^{r-2}-1$. Now $D_{t-1}=2(1+D_r)=3\cdot2^r-22$, and Lemma 3 gives

$$
2^{n-t}(3\cdot2^r-19)-2(2^{r-1}-4)+2(2^{r-2}-1)=G(n,r).
$$

The only possible wait is the click $+1$ while row $t$ is held. So there are two plain scripts with the same tiles and different choices, and every other script with these tiles differs from one of them by exchanging $+1$ with the release of row $t$. These places lie between the two crossings of row $t$. So the start up to the place where $S$ and $S'$ part and the matching end are the same as before, and the exchange of the two choices still needs the whole window. By Lemma 2 this width is enough. ∎

For $n=r+3$ there is no row above $t+1$, and this is the older example with $11\cdot2^{n-4}-32$ tiles. It is best on eight, nine and ten rows. From eleven rows on lower parked sets are better.

| Rows | $r$ | Window | Clicks in the solution |
|---|---:|---:|---:|
| 8 | 5 | 144 | 254 |
| 9 | 6 | 320 | 574 |
| 10 | 7 | 672 | 1214 |
| 11 | 7 | 1402 | 1944 |
| 12 | 8 | 2874 | 3992 |
| 13 | 8 | 5870 | 6988 |

## Why this family is the best of its kind

**Theorem 2.** Suppose that only one row $t$ has a choice, and that this row crosses twice or chooses between two sets. Then the window is at most $G(n)$.

*Proof.* If $t=n$, the tiles fix the choice by Lemma 1, and Lemma 2 gives the bound. Let $t<n$. The number of crossings $X_t$ is even by symmetry. First let $X_t\ge4$ and $\mathcal M_t=\{S,S'\}$. By Lemma 1 the scripts with the same tiles are those that choose $S$ equally often. Exchange the choices at two neighboring crossings of row $t$. This connects all of them. Between the two crossings lie parts of two transfers that cross row $t$, each of at most $D_t/2$ clicks, and some of the $K_{t+1}-X_t$ transfers that release it. So the width is smaller than the bound used for $X_t=2$ in Lemma 3. It remains to bound

$$
W=2^{n-t}(D_{t-1}+3)-2P_t+2\rho .
$$

Put $f_m=D_m+2$. Then $f_0=2$ and $f_m=2f_{m-1}-2P_m$, so $f_m\le2^{m+1}$. Take a pair $S,S'$ that attains $\rho$, and let $r$ be the largest row in exactly one of them, say in $S$. Let $q$ be the number of common rows above $r$. [Lemma 2 of the earlier note](night_gap.md#two-scripts-with-a-common-start) gives $5\le r\le t-2-2q$ and $\rho\le q+2^{r-2}-1$. Its proof never needs a wait, so it applies to plain scripts. Let $y$ be the value of the rows of $S$ below $r$. The $q$ common rows are worth at least $q$, so $P_t\ge a_r+y+q$. Since $f_{t-1}\le2^{t-1-r}f_r$ and $a_r=f_r-f_{r-1}-1$,

$$
W\le(2^{n-1-r}-2)f_r+2f_{r-1}+2^{n-t}+2^{r-1}-2y. \tag{1}
$$

*Row $r-1$ is in $S'$.* Let $x$ be the value of the rows of $S'$ below $r-1$. They may be centered together with row $r-1$, so $x\le P_{r-1}$ and $f_{r-1}\le2f_{r-2}-2x$. The tie says $a_r+y=a_{r-1}+x$, and the recurrence says $a_r-a_{r-1}=f_{r-2}-2P_r$. Therefore

$$
f_r=2f_{r-1}-2P_r=2f_{r-1}-f_{r-2}+x-y\le3f_{r-2}-3x-y\le3\cdot2^{r-1}-3x-y .
$$

Row values are odd and increase by at least two. So $x-y$ is even and at least 2. If $y\ge1$ then $x\ge3$, and with $t\ge r+2$ the bound (1) is at most

$$
(2^{n-1-r}-2)(3\cdot2^{r-1}-10)+2(2^r-6)+2^{n-r-2}+2^{r-1}-2=G(n,r).
$$

If $y=0$ then $x$ is even and positive. It is the value of at least two rows that are not neighbors, so $x\ge a_1+a_3\ge6$. Now $f_r\le3\cdot2^{r-1}-18$ and $f_{r-1}\le2^r-12$, and (1) is smaller than $G(n,r)$.

*Row $r-1$ is not in $S'$.* The rows of $S'$ below $r$ are an allowed set on $r-2$ rows, worth at most $D_{r-2}/2$. So $a_{r-1}+2\le a_r\le D_{r-2}/2$ and $f_r=D_{r-2}+a_{r-1}+a_r+4\le2D_{r-2}+2\le2^r-2$. Then (1) is at most $2^{n-1}-2^{n-r}+2^{r-1}+2^{n-r-2}+4$. This is $2^{n-2}-2^{n-r+2}-2^r+2$ less than $G(n,r)$, and that is positive for $n-3\ge r\ge5$. ∎

The same inequalities bound every rule. If no row has a choice, Lemma 2 gives a window of at most $2^{n-6}+1$ or 2. Otherwise some row $r\ge5$ satisfies $f_r\le3\cdot2^{r-1}-10$ in the first case or $f_r\le2^r-2$ in the second. Hence every script has at most $3\cdot2^{n-1}-22$ clicks, and so has every window.

## The share of the solution

In the family with $r=5$ and $t=7$ every solution begins and ends with the same 55 clicks, and the rest must be rearranged at once. On eight, nine, ten and eleven rows this is 144 of 254, 298 of 408, 606 of 716 and 1222 of 1332 clicks. So **the share that must be rearranged at once tends to the whole solution.** For a given number of rows other rules have a larger share. Over all rules the largest is 82 of 134 on eight rows, 172 of 224 on nine and 352 of 404 on ten (`computed`).

For replacements the picture is different.

**Theorem 3.** If tiles may be exchanged for others, replacements of fewer than half of the clicks connect all shortest solutions of every rule.

*Proof.* A script crosses row $n$ once, at some $T\in\mathcal M_n$, and has fewer than half of its clicks on each side. Replace each side as a whole to get any other script with the same $T$. To pass from $T$ to another $T'\in\mathcal M_n$, let all four halves begin with the same script up to the crossing of row $n-1$. This takes $D_{n-1}/2+1$ clicks on each side. What is left to replace has $D_n-D_{n-1}-2=a_n-1$ clicks. Two different sets of equal value are not empty, so $P_n\ge1$ and $a_n=1+D_{n-1}-2P_n<D_{n-1}$. Therefore $a_n-1$ is less than half of $D_n=D_{n-1}+a_n+1$. ∎

For seven to ten rows we searched every rule.

| Rows | Largest share of a replacement | Groups of one rule that needs it |
|---|---|---|
| 7 | 14 of 66 | 135, 246, 247, 157 |
| 8 | 26 of 100 | 24, 146, 1357, 1358, 68 |
| 9 | 40 of 140 | 13, 24, 35, 246, 257, 2468, 1369, 79 |
| 10 | 62 of 192 | 13, 24, 135, 46, 1357, 1368, 13579, 1 3 6 10, 8 10 |

The shares 28 of 114, 50 of 186 and 96 of 330 that were known for eight to ten rows are smaller. We do not know the limit of the largest share as the number of rows grows. It is at most one half.

## How the search works

Only the values $a_m$ and the families $\mathcal M_m$ matter for plain scripts. So it is enough to run through all possible sequences $\mathcal M_1,\ldots,\mathcal M_n$. There are 23,737 of them on eight rows, 488,885 on nine and 14,936,386 on ten. By Lemma 1 a part of a script on fewer rows can be described by how often it parks each row, as long as the whole part fits into one window.

* [night_reorder.cpp](../../lab/night_reorder.cpp) finds the largest window of plain scripts for all rules. It examines 164, 5,139, 132,497 and 3,220,105 rules on eight to eleven rows. The others have no choice below row $n$ or a solution shorter than the window in question.
* [night_shares.cpp](../../lab/night_shares.cpp) finds the largest share of a replacement from shortest paths in the graph of positions. It includes all scripts with waits and all permissions that only matter for waits.
* [night_reorder.py](../../lab/night_reorder.py) builds the two strips of the family, and [its test](../../lab/test_night_reorder.py) compares them with shortest paths in the graph of positions.

The values 144, 320, 26/100 and 40/140 were also found by a separate program that lists all scripts of every rule on eight and nine rows.

~~~text
python -B lab/night_reorder.py 11
python -B lab/test_night_reorder.py
g++ -O2 -o reorder lab/night_reorder.cpp && ./reorder 10 672
g++ -O2 -o shares lab/night_shares.cpp && ./shares 9 0.25
~~~

The first search takes half a second on ten rows and half a minute on eleven. The second takes two seconds on nine rows and six minutes on ten.

## Scope and limits

The results are about equal click prices and ideal stops. Theorem 2 covers one row with a choice. Rules with choices at several rows can have more scripts with the same tiles, and then more intermediate steps. On eight to eleven rows none of them has a larger window. For all larger $n$ the gap between $G(n)$ and $3\cdot2^{n-1}-22$ is open, and so is the exact share for more than ten rows. Nothing has been built or played.

[Gajjar, Jha, Kumar and Lahiri](https://arxiv.org/abs/2112.07499) study the change of one shortest path into another with at most $k$ consecutive vertices at a time. They do not ask for a fixed multiset of steps. A search for reconfiguration of shortest paths, for words with equal letter counts under local permutations and for the Chinese rings found no earlier result on this question.
