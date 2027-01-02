# The spare washer

**Get the bottom counter to the right and put all the others back.** First do it in 48 clicks. Then try the same puzzle with a stiff top counter. Now the cheapest route takes two **more** clicks.

This is the smallest example of a price tradeoff in a class of [Night Line](hand_trial.md) puzzles. An ordinary limit of three washers never produces that tradeoff. Its exact growth factor is $1.38809350889\ldots$ per row. The proof below gives the cost for **every** number of washers, including supplies that grow with the board.

## Play on six rows

Use six counters, three washers and a spare circle drawn between the two stars. Start with all the counters on the left.

~~~text
     Start         Goal
     L C R         L C R
1    ● · ·         ● · ·
2    ● · ·         ● · ·
3    ● · ·         ● · ·
4    ● · ·  ★      ● · ·  ★
5    ● · ·  ○      ● · ·  ○
6    ● · ·  ★      · · ●  ★
~~~

1. Slide one counter one space horizontally. Each center counter needs a washer. While both starred counters are centered, the circle also needs one. Return washers as soon as they are free.
2. Each center counter except the top one needs a right counter immediately above it.
3. Above each such supporting right counter, every other right counter must have a center counter immediately below it.

Check after each click. Undo an illegal attempt without charging for it. In the first game each accepted click costs one. In the second, each click of counter 1 costs three and all others cost one. Try for a bill of 78. The reserve circle is what makes this interesting. Without it, the usual three-washer route could park rows 2, 4 and 6 at once.

### Solutions

Plus moves right and minus moves left. Start both runs with these 18 clicks.

~~~text
+1 +1 +2 +2   -1 +3 +3 +1   -2 +4 +4 +2   -1 -3 +5 +5   +3 +1
~~~

The board now reads RRRRRL from top to bottom. Choose the next strip.

| Price at the top | Next clicks | Position |
|---|---|---|
| One | −2 −2 −1 −1 −4 | LLRCRL |
| Three | −2 −4 −4 +2 −1 −3 | CRCLRL |

Move **+6 +6**. Now undo everything before those two clicks in reverse order with signs flipped. The last row stays right. To reset after winning, reverse the entire solution.

The first script uses the reserve circle and costs 48 with ordinary prices. It moves the top counter 16 times. The second leaves the circle empty at the final crossing, spending 50 clicks but using the top just 14 times. Their bills with a stiff top are 80 and 78.

## Which positions count?

We prove the stronger result for the [single-track wiring](hand_trial.md#reading-the-track-without-tracing-it). Use $m$ rows, with each in L, C or R, and move one step on one row per click. The predecessor condition from step 2 above always holds. Mark the R immediately above each supported C. Read only the R's in order, keeping their marks. Every consecutive run of marks must have even length, except a run at the very beginning, which may have either parity. This is the circuit test from Night Line.

Call a setting **regular** if all marks come first. Step 3 of the hand puzzle requires regularity. The wiring also admits irregular settings. For example RRCRC passes, yet its prefix RRCR fails. Even at a cost optimum the distinction can matter for the number of scripts. With eight rows and three ordinary washers there are 1,296 shortest scripts on the wiring, of which 729 stay regular. Both minimum lengths are 82.

Allow any family $\mathcal F$ of sets of rows permitted to occupy C simultaneously. Require all singletons and require that every subset of an allowed set is allowed. Call this a hereditary rule. Adjacent rows cannot both be in C anyway, so we only need to specify the rule on nonadjacent sets. Ordinary $k$-washer play allows every set of size at most $k$. In the starred game the number of occupied centers plus one if both stars are occupied must be at most three.

Give row $i$ price $c_i>0$ per click, the same both ways. A prefix uses the same permissions and prices restricted to its rows.

## Exact transfers for every hereditary rule

On $m$ rows, write $X_A$ for the setting with centers at the allowed nonadjacent set $A$, their required R supports, and L everywhere else. For $m\notin B$ let $Y_B$ be $X_B$ with its last row set to R. The size is implicit. The usual challenge goes from $X_\varnothing$ to $Y_\varnothing$.

Start with $D_0=0$. Put $a(A)=\sum_{i\in A}a_i$. For increasing $m$ compute

$$
P_m=\max_{T}a(T),\qquad
D_m=2(c_m+D_{m-1}-P_m),\qquad
a_m=D_m-D_{m-1}-c_m .
$$

The maximum ranges over nonadjacent subsets $T$ of rows 1 through $m-2$ for which $T\cup\{m\}$ is allowed. The empty set always qualifies.

**Transfer theorem.** In both the full wiring and the regular game the exact minimum is

$$
Q_m(A,B)=d(X_A,Y_B)=D_m-a(A)-a(B).
$$

The recursion determines the cost and produces an optimal script without searching the settings graph. Its general maximization step can still involve exponentially many permitted subsets. The [two-washer proof](../travel/night_law.md#the-last-compatible-row-wins) projects by removing one row. The failed projection of RRCRC shows why we need another argument.

### What happens while the last washer is held

Prove the theorem by induction, starting with the one-row costs $2c_1,c_1$. Assume the formula for all shorter boards. We first prove a bound on movement while the last row is at C.

If a marked R belongs to a noninitial run, its C cannot move. Releasing that C would leave an odd total of marks split between two possibly empty runs after unmarked R's. At least one would have odd positive length. Its support also cannot move, by the predecessor condition.

It follows that every click of row $m$ has a regular C endpoint. Indeed the support of $m$ is the final R. If its mark belongs to the initial run then all R's are marked. Such a regular endpoint is exactly $X_{T\cup\{m\}}$, with prefix $Y_T$ on $m-1$ rows.

**Variation bound.** Between two such regular C settings with sets $U,T$ above the last row, any walk costs at least $|a(T)-a(U)|$.

Split at every regular visit to C on row $m$. There are three cases between successive visits.

* If row $m$ leaves C and returns, it remains at one fixed end between the two clicks. Drop the last row on that segment. The prefix goes from $Y_U$ to $Y_T$. By the induction formula their distances from $X_\varnothing$ differ by $|a(T)-a(U)|$.
* One click between regular visits with $m$ still at C can only toggle row 1 between L and C. Any other center change would expose an unmarked R at one endpoint. Here the bound is $a_1=c_1$.
* Otherwise $m$ stays at C and every interior setting is irregular. Its final marked run is noninitial and even. Take the **last two** marks, supporting centers $i,m$. Both centers and their supports are frozen by the preceding argument. Every row strictly between $i$ and $m-1$ is L, and none can change since none has an R predecessor. This fixes the same suffix through the two regular endpoints too, by reversibility. In particular $i$ belongs to both $U$ and $T$.

In the third case drop rows $i-1$ onward. This deletes exactly the last two marks, preserving the parity test even in the irregular interior. The cut lies before a fixed R, so it cannot break an earlier support. Heredity preserves the center permissions. The projected walk on $i-2$ rows goes from $X_{U\setminus\{i\}}$ to $X_{T\setminus\{i\}}$. Their distances to $Y_\varnothing$ differ by $|a(T)-a(U)|$ by induction. The preceding unmarked R ensures $i-2\ge1$. This proves the bound on each segment, and addition proves it on the whole walk.

### Completing the induction

When $m\notin A$, the last row starts left and finishes right. Cut just before its first click and just after its last click. Suppose the regular C endpoints there use sets $U,T$. The two outer segments have fixed last row. Removing it, applying induction, and charging at least two last-row clicks gives the lower bound

$$
(D_{m-1}-a(A)-a(U))+2c_m+
(D_{m-1}-a(B)-a(T))
\ \ge\ D_m-a(A)-a(B).
$$

For equality choose a maximizer $T$ for both crossings. On the prefix play the transfer $(A,T)$, move the last row right twice and undo the prefix transfer $(B,T)$.

When $m\in A$, put $U=A\setminus\{m\}$. Let the final move of $m$ leave C with prefix $Y_T$. Apply the variation bound up to that point. The total cost is at least

$$
|a(T)-a(U)|+c_m+D_{m-1}-a(B)-a(T)
\ \ge\ c_m+D_{m-1}-a(B)-a(U)
= D_m-a(A)-a(B).
$$

Move $m$ right immediately, then undo the prefix transfer $(B,U)$ to attain it. Both constructions stay regular because attaching a fixed end preserves regularity. This proves the theorem. Zero prices follow by continuity, as a cheapest route can always be chosen simple on the finite graph.

## Every number of interchangeable washers

The row values $a_i$ increase strictly, even for general hereditary rules with positive prices. In fact for any nonempty allowed nonadjacent $A$ ending at $j$,

$$
2a(A)=D_j-2P_j+2a(A\setminus\{j\})\le D_j.
$$

Thus inductively $2P_m\le D_{m-2}$, using the already increasing prefix costs. For $m\ge2$,

$$
a_m-a_{m-1}=c_m+c_{m-1}+D_{m-2}-2P_m\ge c_m+c_{m-1}.
$$

Starting from $a_1=c_1$ this also proves the needed increase of $D_m$.

With $k$ interchangeable washers the maximizing set therefore takes $m-2,m-4,\ldots$ down to the last positive index or until $k-1$ rows have been taken. Each is as large as the corresponding index of any other choice in descending order. This prescription works independently of prices, so it attains each row's individual minimum simultaneously, by taking all other prices to zero.

Put $h=2k$ and set $D_i=c_i=0$ for nonpositive indices. Adding the equations for $D_m$ and $D_{m-1}$ makes the two sums of parked values cover rows $m-h+1$ through $m-2$ exactly once. Substitute $a_i=D_i-D_{i-1}-c_i$ and telescope to obtain

$$
D_m=D_{m-1}+2D_{m-h}+2\sum_{i=m-h+1}^m c_i .
$$

This holds also at $m=1$ by inspection. A running sum evaluates all prefix prices in $O(n)$ arithmetic operations.

### Growth with three or any fixed number

For unit prices and three washers, $D_m=m(m+1)$ through six, then $D_m=D_{m-1}+2D_{m-6}+12$. The next six values are **58, 82, 118, 170, 242, 338**. In general for fixed $k\ge1$,

$$
D_n=\Theta_k(\rho_k^n),\qquad
\rho_k^{2k-1}(\rho_k-1)=2,\quad \rho_k>1 .
$$

Indeed $D_n+h$ satisfies the homogeneous recurrence for $n\ge h$. Compare the first $h$ terms above and below with positive multiples of the geometric solution. This includes the one-washer doubling law and the [two-washer recurrence](../travel/night_law.md#the-growth-law).

### How many washers keep play short?

For unit prices write $E_n=D_n-n(n+1)$. The recurrence gives, with empty sums zero,

$$
E_n=2\sum_{j=1}^{n-h}(j^2+E_j).
$$

For $n\le 4k$ the exact surcharge above the unrestricted price is therefore

$$
\frac{r(r+1)(2r+1)}{3},\qquad r=\max(n-2k,0).
$$

For larger $n$ this remains a lower bound. Consequently **quadratic** cost holds exactly when $r=O(n^{2/3})$. Necessity follows from the cubic lower bound. Sufficiency follows because this deficit eventually puts $n$ within $4k$.

More generally **polynomial** cost holds exactly for $k=\Omega(n)$. With $k$ fixed for all prefixes of a given instance let $(Hf)(n)=2\sum_{j=1}^{n-h} f(j)$. Iteration gives $E_n=\sum_{q\ge1}(H^q f)(n)$ for $f(j)=j^2$. The $q$th term is zero for $n\le qh$, and otherwise is $\Theta_q((n-qh)^{q+2})$ by induction using sums of powers. A linear supply leaves only boundedly many terms. If $k/n$ tends to zero along any subsequence, every fixed $q$ eventually contributes order $n^{q+2}$ there, excluding every fixed polynomial bound.

## The first price tradeoff

For the six-row game, give row 1 price $p$ and the others price one. The first five rows have ordinary three-washer costs, so $D_5=20+10p$, $a_1=p$, $a_3=3+2p$, $a_4=5+2p$. On the sixth crossing the best choices are $\{4\}$ or $\{1,3\}$. Their competing bills give

$$
D_6=\min(32+16p,\ 36+14p).
$$

The switch occurs at $p=2$. At prices 1, 2 and 3 the wiring has respectively four, five and one optimal scripts by direct search. A seven-row variation marks rows 5 and 7 and charges $p$ for row 5 alone. The same computation gives $\min(58+8p,62+6p)$.

**Classification through six rows.** A tradeoff means that no one route from home to just the last counter right minimizes every row separately. No hereditary rule on fewer rows forces a tradeoff. On six rows precisely the following condition does. Permit $\{1,3,6\},\{4,6\},\{2,4\}$ and forbid both $\{1,4,6\},\{2,4,6\}$. All other permissions may vary subject to heredity.

Indeed through row five every maximizing choice lies in the first three rows. Take $\{1,3\}$ if available, else the highest allowed singleton or the empty set. At six, $\{2,4\}$ dominates all alternatives if available, then $\{1,4\}$ if available. The only possible unresolved comparison is between $\{4\}$ and $\{1,3\}$. Their score difference is

$$
a_4-a_3-a_1=c_4+c_3+D_2-2P_4-c_1.
$$

If $\{2,4\}$ is forbidden then $P_4\le c_1$ and $D_2=4c_1+2c_2$, so row 4 wins. Otherwise $2P_4=D_2$ and the sign of $c_4+c_3-c_1$ decides. Varying prices across zero of this expression forces incompatible first crossings. Everywhere else one recursive route works at all positive prices. Exactly 40 of the 1,706 hereditary tables on six rows meet the condition.

## Checks and comparisons

~~~text
python -B lab/test_night_three.py
python -B -m unittest lab.test_night_three lab.test_night_law lab.test_hand_trial
~~~

The [checker](../../lab/test_night_three.py) traces circuits independently of the parity test and runs Dijkstra on their literal one-click graph. It checks every nonredundant washer count through eight rows, every boundary transfer at those supplies with unit prices, row-specific minima, both reserve examples, and a positive price list on all 1,790 hereditary tables through six rows. For those tables it checks every transfer through five rows and the home challenge at six. It also compares the six-row classification with the sum of individually optimized row bills.

The circuit criterion uses [Traldi's extended Cohn–Lempel equality, Theorem 4](https://arxiv.org/pdf/0903.4405#page=4) via [Night Line](hand_trial.md#proof-from-the-wiring). Comparable sequential puzzles include [Goertz and Williams on Ziggu](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.pdf). Price-driven strategy changes are known in other puzzles, including the [weighted Hanoi preprint](https://arxiv.org/pdf/2605.16956), where the alternatives can involve moving the largest disk once or twice. Here the two scripts both move the last counter twice. The competition is between the sets parked at its crossing.

These are mathematical and digital results for aligned stops. The transfer theorem concerns the specified boundary families. It gives no arbitrary-endpoint metric or general count of optimal scripts. [Lean](../travel/night_formal.md) checks the transfer theorem and the recurrence for every key count. No prototype, player test or priority claim is implied.
