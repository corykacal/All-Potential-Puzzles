# Two locksmiths on the Night Line

**Arrange six locks, three of each shape. Can you get the bottom counter across and reset all the others in 52 clicks?** The obvious alternating layout takes at least **92**. Exactly one balanced arrangement works in 52, up to exchanging the keys.

The same analysis answers the [Night Line](../puzzles/hand_trial.md) growth question. With two interchangeable keys the minimum grows like $1.543689\ldots^n$. There is also a design choice hidden by the minimum. With ten rows and two keys one can keep the shortest play at **316 clicks** while tuning the number of shortest scripts from $2^{16}$ to $2^{38}$ by factors of four.

## Six locks

Draw six rows of three spaces each. Give each row a sliding counter and a loose label. Use three A labels, three B labels and one key of each kind, such as a coin and a washer. Put A on the top row and arrange the rest before the run. Leave the labels there.

~~~text
     start         finish
     L C R         L C R
1 A  ● · ·         ● · ·
2 ?  ● · ·         ● · ·
3 ?  ● · ·         ● · ·
4 ?  ● · ·         ● · ·
5 ?  ● · ·         ● · ·
6 ?  ● · ·         · · ●
~~~

1. Slide one counter by one space. In the center it must hold its row's key. Give the key back when it leaves.
2. Every center counter below row 1 needs a counter on the right immediately above it.
3. Above that supporting counter, every other right counter must itself have a center counter immediately below it.

Check after each slide. Reject and undo an illegal attempt. Count accepted slides only. Reverse a route to reset. For a second challenge, solve it twice in 52 and make the board pictures disagree after as many click numbers as possible.

### Solution

Use **ABBAAB**. Positive numbers move right and negative numbers move left. Positions read downward.

~~~text
+1 +1 +2 +2   RRLLLL
-1 +3 +3 +1   RRRLLL
-2 +4 +4 +2   RRRRLL
-1 -1 -3 +5   LRCRCL
+5 +3 +1 +1   RRRRRL
-2 -2 -1 -1   LLRRRL
-4 +6 +6 +4   LLRRRR
+1 +1 +2 +2   RRRRRR
-1 -1 -3 -5   LRCRCR
-5 +3 +1 +1   RRRRLR
-2 -4 -4 +2   RRRLLR
-1 -3 -3 +1   RRLLLR
-2 -2 -1 -1   LLLLLR
~~~

On the second run swap clicks 14 and 15, 18 and 19, 34 and 35, 38 and 39. Each swap changes one intermediate picture. **Four** disagreements are best possible. These independent choices give all 16 shortest scripts. Two interchangeable keys instead allow two more swaps, starting at 24 and 28.

| Layout | Clicks | Layout | Clicks |
|---|---:|---|---:|
| AAABBB | 60 | ABABAB | 92 |
| AABABB | 72 | ABABBA | 64 |
| AABBAB | 60 | ABBAAB | 52 |
| AABBBA | 60 | ABBABA | 72 |
| ABAABB | 56 | ABBBAA | 60 |

## The track and the two keys

Keep the [original single-circuit wiring](../puzzles/hand_trial.md#one-track-with-three-position-switches), unit steps between L, C and R, at most two C's, and the endpoints pictured above for general $n$. Allow an arbitrary table $E$ of pairs of rows that may occupy C together. A single C needs no permission. The lock game permits exactly unlike labels. Two interchangeable keys permit every pair. In a tabletop version a referee can check the table. State observations and scripts distinguish counter positions, ignoring which interchangeable washer was picked up.

**Why the short rules work at every size with two keys.** In the [wiring test](../puzzles/hand_trial.md#reading-the-track-without-tracing-it), every C except row 1 needs R just above. Mark those supporting R's and read only the R's. Every marked run after an unmarked R must have even length. Rules 2 and 3 demand that all marks come first. With two keys the sole possible discrepancy has two marks preceded by an unmarked R. Such a board is isolated. Both keys are occupied and releasing either leaves one mark after an unmarked R. Thus it cannot occur in play from home. The board RRCRC is an example. With three keys it has the single-track neighbor CRCRC, so this reduction has a real boundary.

Discard those isolated exceptions. Removing the last letter now preserves legality. A path projects to a prefix path after dropping stationary steps. Appending either L or R to a prefix path also preserves legality. These facts are the reason we can solve the problem recursively.

## The last compatible row wins

Give a click in either direction on row $m$ price $c_m>0$. Let $D_m$ be the minimum from all L to just row $m$ at R on the first $m$ rows. Define

$$
r_m=\max\big(\{0\}\cup\{i:1\le i\le m-2,\ (i,m)\in E\}\big).
$$

**Theorem.** Start with $D_0=a_0=0$. In increasing order compute

$$
D_m=2(c_m+D_{m-1}-a_{r_m}),\qquad
a_m=D_m-D_{m-1}-c_m.
$$

One route minimizes clicks on every row simultaneously. For every positive price vector the entire set of minimizing scripts is the same. The displayed price formula and the simultaneous strategy continue to work with zero prices, where extra routes may tie. Computing all prices takes $O(n)$ arithmetic operations after reading the pair table.

### Proof and route generator

On $m$ rows use the following positions, with unspecified counters left.

* $X_0$ is home. $X_1$ has C in row 1. For $2\le i\le m$, $X_i$ has RC in rows $i-1,i$.
* $Y_j$ for $0\le j<m$ is $X_j$ with the last row put at R.

Write $Q_m(i,j)$ for the price from $X_i$ to $Y_j$. We prove the entire boundary table has the form

$$
Q_m(i,j)=D_m-a_i-a_j,\qquad 0\le i\le m,\quad 0\le j<m.
$$

The one-row prices are $2c_1,c_1$. For $m\ge2$ and $i<m$, the final row must go from L to R. Whenever it occupies C the prefix must be $Y_k$ on $m-1$ rows. Indeed its support is at R, and each earlier R needs a C below it. Only one more C is available. Thus $k=0$ or $1\le k\le m-2$ with $(k,m)\in E$. Each such prefix works.

Cut at the first visit to C. Project each side onto the prefix and charge at least two last-row clicks. Conversely we can perform both clicks consecutively there. Therefore

$$
Q_m(i,j)=2c_m+\min_k\big(Q_{m-1}(i,k)+Q_{m-1}(j,k)\big)
$$

over those choices. If $i=m$, the last row is already at C over prefix $Y_0$, so projection and an immediate move to R give

$$
Q_m(m,j)=c_m+Q_{m-1}(j,0).
$$

Substitution proves the asserted table if $a_k$ increases strictly. This follows in the same induction. For every earlier $k$, $2a_k\le D_k$ since $D_k\le2D_{k-1}+2c_k$ by the option $0$. Also $D_k$ increases, starting at $2c_1$. In fact for $m\ge2$,

$$
a_m-a_{m-1}
=c_m+c_{m-1}+D_{m-2}-2a_{r_m}
\ge c_m+c_{m-1}>0,
$$

which also gives $D_m>D_{m-1}$. Thus the unique minimizing prefix at a crossing is always $Y_{r_m}$. This closes the induction.

To generate a route for $i<m$, recursively take $(i,r_m)$ on the first $m-1$ rows, move $m$ right twice, then undo the route for $(j,r_m)$ on the first $m-1$ rows. For $i=m$ move $m$ right once and undo $(j,0)$ on the prefix. On one row go straight to R. The construction never reads prices. Comparing with any fixed competitor as all prices except one tend to zero proves simultaneous minimality. Every competitor therefore has at least these row counts, and ties at any strictly positive prices exactly when it matches them all.

**Design consequence.** To equal the interchangeable-key minimum with positive prices one must permit every pair $(m-2,m)$ for $3\le m\le n$. Those pairs suffice by the formula. Necessity follows because any optimal unrestricted route uses all of them. The first subproblem at each crossing again has $i=0$, so these crossings occur successively in the recursion down to size three. With two lock types this forces opposite labels two rows apart. Starting with A gives either AABB repeated or ABBA repeated. Only the second prefix of length six is balanced.

## The growth law

For unrestricted pairs and unit prices $r_m=\max(0,m-2)$. Substituting $a_{m-2}$ gives $D_m=2D_{m-1}-2D_{m-2}+2D_{m-3}+4$ for $m\ge3$. Adding the previous equation gives

$$
D_0,D_1,D_2,D_3=0,2,6,12,\qquad
D_m=D_{m-1}+2D_{m-4}+8\quad(m\ge4).
$$

The positive root $\rho=1.54368901269\ldots$ of $\rho^4=\rho^3+2$ is the growth factor. Indeed $D_m+4$ satisfies the homogeneous recurrence. Comparing its four initial values to positive multiples of $\rho^m$ proves $D_m=\Theta(\rho^m)$. The root is simple, and any other root has smaller modulus by the triangle inequality, since equality would require both its cube and fourth power positive real.

The same calculation with general prices replaces the 8 by twice the sum of the last four prices. Thus row $i$ on an $n$-row board needs $f_{n-i+1}$ clicks, where $f_1,\ldots,f_4=2,4,6,8$ and $f_j=f_{j-1}+2f_{j-4}$ thereafter. To see this, price only that row. Before it appears the cost is zero, for its first four sizes the price increases by two each time, and subsequently only the homogeneous terms remain. This gives the row totals $20,12,8,6,4,2$ in the six-lock solution.

## All shortest scripts

With unit clicks, let $L_m$ count independent binary choices in an optimal script and let $e_m$ indicate that $m\ge3$ and $(1,m)\in E$. Begin with $L_0=b_0=0$. Then

$$
L_m=2(L_{m-1}-b_{r_m}),\qquad b_m=L_m-L_{m-1}-e_m.
$$

There are exactly $2^{L_m}$ shortest scripts. All agree at every instant apart from $L_m$ isolated times. At each such time one can choose either of two pictures by exchanging consecutive clicks. In particular the graph joining shortest routes that differ at exactly one intermediate board is a cube of dimension $L_m$.

**Proof.** In a crossing from L to R there must be exactly two last-row clicks. Cutting at either visit endpoint of the intervening stay at C forces the same uniquely optimal prefix $Y_{r_m}$. Positive cost excludes a nonempty loop there. Hence the two optimal prefix routes on the two sides can be chosen independently, separated by fixed clicks.

In a transfer starting at $X_m$ exactly one last-row click is needed. While it waits at C, the only possible prefix departure from $Y_0$ is to put row 1 at C, requiring $e_m=1$. To see this, row $m-1$ must remain at R and the other prefix rows all start left. For $m=2$ the support is row 1 itself. For $m\ge3$ after parking row 1, both keys are held and moving row 1 farther right would put an unmarked R before the final support. Undoing would waste clicks.

Whenever permitted, this delay works for **every** shortest projected route. From $Y_0$ on $m-1\ge2$ rows to $X_j$ the first click is forced to be $+1$. Indeed the only possible other departure would move the last R to C with no support. Thus the delay simply swaps $+m,+1$ with $+1,+m$. The projected first click is fixed, so this new choice touches no older choice.

Inductively the transfers $(i,j)$ have $L_m-b_i-b_j$ independent swaps. For $i<m$ add the two child counts. For $i=m$ add $e_m$ to the child count. Both substitutions give the formulas above, beginning with zero swaps on one row. This also proves disjointness and exhaustiveness.

## Tuning freedom at a fixed clock

Suppose all compulsory pairs $(m-2,m)$ are present. Keep unit prices. We may still vary $(1,m)$ for $m\ge4$. Define $u_0,u_1,u_2,u_3=2,4,4,4$ and $u_j=u_{j-1}+2u_{j-4}$ thereafter. For $n\ge5$ the possible dimensions are **every even integer** from $u_{n-5}$ to $\sum_{j=0}^{n-5}u_j$ inclusive.

In fact substitution as for $D$ gives $L_m=L_{m-1}+2L_{m-4}+2(e_{m-2}+e_{m-3})$ for $m\ge4$. Thus

$$
L_n=\sum_{i=3}^{n-2}u_{n-i-2}\,e_i.
$$

Here $e_3=1$ is compulsory. The remaining even contributions fill the interval without gaps because $u_j\le2+\sum_{k<j}u_k$. Check the first four directly and then use $2u_{j-4}\le u_{j-3}+u_{j-2}$. Adding each new term to all attainable sums therefore leaves no missing even value. The proof gives a design algorithm by working backward through the terms.

**A removable cover.** Use two interchangeable keys. Whenever row 1 occupies C, lay a strip with cutouts along the center column. Cover a selection of centers in rows 4 through $n-2$. The cover may never overlap a counter, including when first placed. Remove it on leaving row 1's center. This realizes precisely the optional exclusions in the proof. On eight rows, covering 5 and 6 leaves $u_3+u_2=8$ choices, or 256 scripts. Covering 4 as well leaves 16 scripts. Removing all restrictions gives 16,384. Each board still takes 132 clicks.

For interchangeable keys $e_i=1$ for $i\ge3$. The two recurrences give $L_n+L_{n-2}=D_{n-4}$ for $n\ge4$ by checking sizes four through seven and then inducting. The fraction of click numbers where the board can vary tends to $1/(\rho^4+\rho^2)\approx0.12405$. Indeed $L_n+2$ eventually obeys the same homogeneous recurrence as $D_n+4$, with the same simple dominant root.

## Checks and context

~~~text
python -B -m unittest lab.test_night_law lab.test_hand_trial
python -B -c "from lab.test_night_law import script,split; print(*script(6,split('ABBAAB')))"
~~~

The [checker](../../lab/test_night_law.py) independently traces the original wiring, then searches all **1,100** possible relevant pair tables across sizes one through six and the unrestricted tables through ten. It checks the shortest distance, number of routes, isolated two-picture layers, replay, and each row priced separately with the others free. The search includes all **2,112** boundary transfers across the tables through five rows and each of the eight-row cover examples. It also enumerates optional permissions through size 14 using the recurrence.

The track test comes from [Traldi's extended Cohn–Lempel equality, Theorem 4](https://arxiv.org/pdf/0903.4405#page=4) via the Night Line construction. [Goertz and Williams](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.pdf) analyze another family of sequential puzzles using Gray codes, including a unique shortest Zigguflat solution. [Asplund et al., Proposition 9 and Corollary 12](https://arxiv.org/pdf/1705.09385#page=5) already show how shared waypoints give Cartesian products and chains of squares yield cubes of shortest paths. The point here is proving which waypoints this physical rule forces, finding every remaining square and programming their number without changing the minimum.

These are discrete tabletop rules and proof-backed predictions. No self-enforcing hardware, drop test, or player trial has been demonstrated. The growth law for [every fixed number of keys](../puzzles/night_three.md) is in a later note. [Lean](night_formal.md) checks the price for two keys and any table of pairs.
