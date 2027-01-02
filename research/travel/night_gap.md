# How far apart can two best solutions be?

Some puzzles have two shortest solutions with no small change leading from one to the other. On the [Night Line](../puzzles/hand_trial.md) we can say exactly how bad this gets. **With $n\ge7$ rows and equal click prices, the largest edit that a permission rule can force between shortest solutions is exactly $2^{n-3}$ clicks.** Three washers suffice to force it, and no larger supply does worse. We also describe every rule that needs such an edit. [Lean checks](night_formal.md) both theorems for every $n$. They settle a question left open by the [first exponential example](night_frame.md), which needs $2^{n-4}+8$ clicks.

## A sixteen-click challenge

Take seven rows with left, center and right stops. Each click slides one counter one stop. A center needs a right counter directly above it, except on row 1. Mark each right counter with a center directly below it and read the right counters from the top. Every run of marked ones that follows an unmarked one must have even length.

Any single row may be centered. Rows may be centered **together** only inside one of these groups.

~~~
 1 5 7     2 4 7     3 5
~~~

Go from **LRCRRRL** to **LRCRRRR**, listed from row 1, in sixteen clicks. One solution begins by moving row 3 left, another by moving row 5 left. Can you find both?

**Solutions.** A positive number moves that row right, a negative one left.

~~~
-3 +1 +1 -2 -2 -1 -5 +7 +7 +5 +1 +2 +2 -1 -1 +3

-5 -5 +3 +1 +1 -2 -4 +7 +7 +4 +2 -1 -1 -3 +5 +5
~~~

There is no third one, and between start and finish the two never show the same picture. Undo a solution to reset. This is the middle of a longer challenge, from all rows left to only row 7 right. That one takes 126 clicks and also has exactly two solutions, which differ only on these sixteen.

## The theorem

A **rule** lists the sets of rows that may be centered together. It contains every single row and every subset of each of its sets. Neighboring rows are never centered together, because a center needs a right counter above it, so we do not list them. A script lists the clicks from all rows left to only the last row right. An **edit** replaces some consecutive clicks by equally many others and must give another shortest script. The **width** of a rule is the least $w$ for which edits of at most $w$ clicks connect all its shortest scripts.

**Theorem 1.** Over all rules on $n$ rows the largest width is $0$ for $n\le4$, $2$ for $n=5,6$ and $2^{n-3}$ for $n\ge7$. Rules with at most three centers reach it.

**Theorem 2.** For $n\ge7$ a rule has width $2^{n-3}$ exactly when

* no two of the rows $1,\ldots,n-4$ may be centered together,
* $\{n-4,n-2\}$, $\{1,n-2,n\}$ and $\{2,n-3,n\}$ are allowed,
* $\{t,n-2,n\}$ is forbidden for $2\le t\le n-4$ and $\{t,n-3,n\}$ for $3\le t\le n-5$.

Every other rule has width at most $2^{n-3}-2$.

The simplest rule of this kind has just the three named groups and takes $10\cdot2^{n-3}-34$ clicks. On seven rows, 288 of the 142,333 rules with at most three centers qualify. Another 558 have width 14, and all the rest have width 0 or 2.

## The numbers we need

Use the [transfer theorem](../puzzles/night_three.md#exact-transfers-for-every-hereditary-rule). On $m$ rows $X_A$ has centers $A$ with their supports and all else left. $Y_B$ is $X_B$ with row $m$ right. Write $\mathcal M_m$ for the sets $T$ of rows up to $m-2$ that are allowed together with $m$ and have the largest value $a(T)=\sum_{i\in T}a_i$, and $P_m$ for that value. At unit prices

$$
D_0=0,\qquad D_m=2(1+D_{m-1}-P_m),\qquad a_m=1+D_{m-1}-2P_m ,
$$

and the shortest scripts from $X_A$ to $Y_B$ have $D_m-a(A)-a(B)$ clicks. Call their set $O_m(A,B)$. We use four facts.

1. All $a_m$ are odd, $a_1=1$ and $a_m\ge a_{m-1}+2$. An allowed set with largest row $j$ has $2a(A)\le D_j$.
2. Put $e_m=2^{m+1}-2-D_m$. Then $e_0=0$ and $e_m=2e_{m-1}+2P_m$. So $e_m$ is even and never decreases, and $e_m\ge4P_r+4e_{r-1}$ for $r<m$.
3. If $m\notin A$, the scripts in $O_m(A,B)$ are the words $\sigma\,m\,m\,\bar\tau$ with $T\in\mathcal M_m$, $\sigma\in O_{m-1}(A,T)$ and $\tau\in O_{m-1}(B,T)$. The bar means undoing.
4. If $m\in A$, put $U=A\setminus\{m\}$. They are the words $\omega\,m\,\bar\tau$ with $\tau\in O_{m-1}(B,T)$. Here $\omega$ is a **wait**. It turns $U$ into $T$ in $a(T)-a(U)$ clicks while row $m$ stays centered. A nonempty wait is the single click $+1$, or else $U$ and $T$ have the same largest row $i\ge3$ and only rows up to $i-2$ move.

Facts 3 and 4 are the equality cases of the transfer theorem, as in the [count of all scripts](night_count.md#the-recursion). The last part of 4 has a short proof. While $m$ is held, let $i$ be the next center above it. A right counter strictly between $i$ and $m-1$ would be unmarked and leave a run of one mark below it. So these rows are left and none can enter the center. If $i\ge2$, row $i$ cannot leave it, since that unmarks row $i-1$. Deleting the two last marks keeps all parities, so rows up to $i-2$ form a legal board that moves on its own. If $i=1$ or there is no such center, only row 1 can move.

## Two scripts with a common start

Let two shortest scripts start together. The **rest** of one against the other is what remains of it after their longest common start. Let both cross or release the last row in the same way. Then

* from $X_Q$ on $m$ rows to $Y_U$ and $Y_V$, both continue from one $Y_{Q'}$ on $m-1$ rows to $X_U$ and $X_V$,
* from $Y_Q$ on $r$ rows to $X_U$ and $X_V$ with $r\notin U\cup V$, both continue from one $Y_{Q'}$ on $r-1$ rows,
* if $r$ lies in both $U$ and $V$, both go from $X_Q$ to $Y_{U\setminus r}$ and $Y_{V\setminus r}$ on $r-1$ rows and then center $r$, which adds one click to the rest.

The rest to $X_V$ from any $Y_Q$ on $r$ rows is at most $D_r-a(V)$.

**Lemma 1.** Let $U$ and $V$ be allowed with $m+1$ and let $a(U)<a(V)$. From every $X_Q$ on $m$ rows there are shortest scripts to $Y_U$ and $Y_V$ such that the rest of the second is at most $a(V)+e_m-1$. If $e_m>0$ it is at most $a(V)+e_m-3$.

*Proof.* Induct on $m$. Let $r$ be the largest row in exactly one of $U,V$. Let $C$ hold the $q$ common rows above $r$, and $U_0,V_0$ the rows below $r$. The common rows cost $q\le a(C)$ clicks of rest.

*Row $r$ is in $V$.* The script to $X_{V_0\cup r}$ reaches $Y_{V_0}$ on $r-1$ rows and centers $r$. The other reaches $Y_W$ for some $W\in\mathcal M_r$ and moves $r$ left twice. If $V_0\in\mathcal M_r$, take $W=V_0$. The rest is $q\le a(V)-1$. Otherwise $P_r\ge1$ and the rest is at most $q+1+D_{r-2}$. By fact 2,

$$
a(V)+e_m-1\ge q+a_r+4P_r-1=q+D_{r-1}+2P_r\ge(q+1+D_{r-2})+3 .
$$

*Row $r$ is in $U$.* Now $a(V_0)\ge a_r+1$. The script to $X_{V_0}$ passes $Y_W$ with $W\in\mathcal M_r$, moves $r$ left twice and needs $D_{r-1}-a(V_0)-P_r$ more clicks. The other reaches $Y_{U_0}$ and centers $r$. If $U_0\in\mathcal M_r$, take $W=U_0$. If not, the induction hypothesis bounds the rest to $Y_W$ by $P_r+e_{r-1}-1$. Either way the whole rest is at most $q+1+D_{r-1}+e_{r-1}-a(V_0)$. This is at least two below the claim, because $2a(V_0)\ge2a_r+2=4+2D_{r-1}-4P_r$ and $e_m\ge4P_r+4e_{r-1}$. ∎

**Lemma 2.** Let $T\ne T'$ be in $\mathcal M_m$. Then $m\ge7$, and from every $X_Q$ on $m-1$ rows there are shortest scripts to $Y_T$ and $Y_{T'}$ that agree except for the last $2^{m-4}-1$ clicks.

*Proof.* Let $r$ be the largest row in exactly one of them, say in $T$. Let $q$ be the number of common rows above $r$, and $T_0,T_0'$ the rows below $r$. Then $r\le m-2-2q$ and $a_r+a(T_0)=a(T_0')$. Row values increase, so $T_0'$ has at least two rows. For $r\le4$ it would be $\{1,3\}$, but $a_4>1+a_3$. Hence $r\ge5$.

If $T_0\in\mathcal M_r$ then $2a(T_0')=2a_r+2P_r=D_r$, although $2a(T_0')\le D_{r-1}<D_r$. So $T_0\notin\mathcal M_r$. Choose $W\in\mathcal M_r$. The rest to $Y_T$ is at most $q+1+L$, where $L$ is a rest on $r-2$ rows, from some $Y_{Q'}$ to $X_{T_0}$ against $X_W$. We show $L\le2^{r-2}-2$. This suffices, since $q+2^{r-2}\le4^q2^{r-2}\le2^{m-4}$.

*If $r-2\in T_0$*, the script to $X_{T_0}$ ends by centering $r-2$, and $L\le1+D_{r-4}<D_{r-3}\le2^{r-2}-2$. *If $r-2$ is in neither set*, $L\le D_{r-3}-a(T_0)$.

*Otherwise* $W=U\cup\{r-2\}$. The script to $X_W$ reaches $Y_U$ on $r-3$ rows and centers $r-2$. The script to $X_{T_0}$ passes $Y_V$ with $V\in\mathcal M_{r-2}$, moves $r-2$ left twice and needs $D_{r-3}-a(T_0)-P_{r-2}$ more. If $U\in\mathcal M_{r-2}$, take $V=U$, so $L\le1+D_{r-3}-a(T_0)-P_{r-2}$. If not, Lemma 1 gives $L\le1+D_{r-3}-a(T_0)+e_{r-3}=2^{r-2}-1-a(T_0)$. Both are enough when $T_0\ne\varnothing$.

If $T_0=\varnothing$ then $a(T_0')=a_r$ is odd, so $T_0'$ has at least three rows. Two of them, $x<y\le r-3$, may be centered together. Hence $P_y\ge1$ and $e_{r-3}\ge2$. The first bound becomes $L\le2^{r-2}-3$, and the sharper form of Lemma 1 gives the same for the second. ∎

## Why no rule does worse

**Claim.** Edits of at most $\max(2,2^{m-3})$ clicks connect $O_m(A,B)$, for every rule and all $A,B$.

Induct on $m$. Let $m\notin A$. For one fixed $T$ in fact 3, edit $\sigma$ and $\tau$ separately. To pass from $T$ to $T'$ use Lemma 2 on both sides of the crossing. The edit covers the two clicks of $m$ and at most $2^{m-4}-1$ clicks on each side, together $2^{m-3}$.

Let $m\in A$. We remove the wait $\omega$. If it is $+1$, exchange it with the click of $m$. Otherwise some shortest continuation $\bar\tau$ begins by moving row $i$ right, because rows $i+1,\ldots,m-2$ are crossed later. First edit $\bar\tau$ into such a script. Then replace $\omega\,m\,i$ by $m\,i\,\omega$. This is legal. Without the last two marks the small boards in $\omega$ keep their parities, and only unmarked R's follow. By fact 1 the wait has at most $D_{i-2}/2\le2^{i-2}-1$ clicks, so the edit has at most $2^{m-4}+1\le2^{m-3}$. Now all scripts start with $m$, and the remainder is connected by induction. ∎

For $n\le6$ there is no tie. By fact 3 the home scripts are then built from transfers on $n-2$ rows, and the claim gives width at most two. On at most two rows no wait fits, hence one script for $n\le4$. The groups $\{1,3\},\{3,5\}$ give width two for $n=5,6$.

## Which rules reach it

Take a rule as in Theorem 2. No pair of the rows $1,\ldots,n-4$ is allowed, so $D_j=2^{j+1}-2$ up to there and $2a_{n-4}=D_{n-4}$. The best partner of row $n-2$ is $n-4$, and

$$
a_{n-2}-a_{n-3}=2+D_{n-4}-2a_{n-4}=2=a_2-a_1 .
$$

So $T=\{1,n-2\}$ and $T'=\{2,n-3\}$ tie. By the first and third conditions nothing beats or joins them, and $\mathcal M_n=\{T,T'\}$.

Compare any two shortest scripts to $Y_T$ and $Y_{T'}$ on $n-1$ rows. At best they agree until rows $1,\ldots,n-4$ show some $Y_Q$ with rows $n-3$ to $n-1$ right. From there the first brings them to $X_{\{1\}}$ and the second to $X_{\{n-4\}}$. Both pass $Y_\varnothing$ on $n-5$ rows, the only choice at row $n-4$, and no wait is allowed. Both then center row $n-4$. Next the first moves it again and the second moves row $n-2$. The first script still needs

$$
1+(D_{n-5}-1)+1=2^{n-4}-1
$$

clicks. Any chain of edits must at some point change the set parked at the last crossing. That edit covers both clicks of row $n$ and both rests, at least $2^{n-3}$ clicks. With only the three groups every choice is forced, which leaves exactly two scripts.

**No other rule.** Let the width exceed $2^{n-3}-2$. By the claim for fewer rows, some pair in $\mathcal M_n$ needs the full rest in Lemma 2. Then $q=0$, $r=n-2$ and $L=2^{r-2}-2$. The case $L\le D_{r-3}-a(T_0)$ would need $T_0=\varnothing$ and $e_{r-3}=0$, which exclude each other. So $W=U\cup\{n-4\}$, $a(T_0)=1$ and $T_0=\{1\}$.

* If $U\in\mathcal M_{n-4}$, equality needs $P_{n-4}=e_{n-5}=0$. That is the first condition, with $U=\varnothing$. Again $a_{n-2}-a_{n-3}=2$. A single row has odd value, and no pair is allowed in rows $1,\ldots,n-4$. So $T'$ contains $n-3$ and one more row, of value $3$. This is row 2.
* If not, equality in Lemma 1 needs $e_{n-5}=0$, $V=\{1\}$ and $U=\varnothing$. Then $D_{n-4}=2^{n-3}-4$, $a_{n-4}=2^{n-4}-3$ and $a_{n-2}-a_{n-3}=4$. If $n-3\in T'$, the remaining rows have value $5$ and no two are allowed together, but no $2^t-1$ equals $5$. If $n-3\notin T'$, then $2a(T')\le D_{n-4}$, while $2(a_{n-2}+1)\ge2(a_{n-3}+5)\ge2^{n-3}+8$. Both are impossible.

The third condition says that nothing beats the tie. ∎

## Reproduce

~~~text
python -B lab/night_gap.py 7
python -B lab/night_gap.py 30 --summary
python -B lab/test_night_gap.py
python -B lab/night_formal.py --lean PATH_TO_LEAN
~~~

The [constructor](../../lab/night_gap.py) prints both strips and decides the three conditions without a search. The [checker](../../lab/test_night_gap.py) finds widths from shortest paths in the explicit graph of positions. It covers every rule through six rows, all 142,333 rules with at most three centers on seven rows, and 52 sampled rules with ties on eight and nine rows. A faster run outside the checker covered every rule with a tie on eight rows. The largest width was 32, exactly for the rules in Theorem 2, and the next was 30. Lean proves both theorems and the count of two scripts for the simplest rule.

## Scope and prior work

The result counts clicks at equal prices. With unequal prices two cheapest scripts can have different numbers of clicks, and the parity argument fails. The largest share of a solution is open. On eight rows one rule needs 28 of 114 clicks.

If the same tiles must be [reordered rather than replaced](night_frame.md#using-one-fixed-inventory-of-signed-tiles), the exact maximum is open too. Add to the simplest rule on $n-1\ge7$ rows one last row that may only be centered alone. Its four shortest scripts do one of the two old ones, cross the last row and undo one of the two. The two old scripts click row 1 different numbers of times, so just the two mixed scripts use the same tiles. They differ from the first old difference to its mirror image. This forces a window of $11\cdot2^{n-4}-32$ tiles, for instance 144 of 254 on eight rows.

[Gajjar, Jha, Kumar and Lahiri](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11442531/) study when shortest paths can be changed by replacing at most $k$ consecutive vertices. An edit of $w$ clicks replaces $w-1$ positions. We did not find this extremal question in a targeted search and claim no priority. These are statements about ideal stops and a referee's permission table. Nothing has been built or played.
