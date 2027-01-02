# The longest play from bars that touch only in pairs

**If every bar has three places and only pairs of bars restrict each other, no shortest play is longer than that of the rings. For $n$ bars the largest distance is exactly $2(2^n-1)$. With $k\ge3$ places per bar it is at most $2(k-1)^n-2$.** Both statements are checked by Lean. They settle a question left by [long plays](long_plays.md). With four places the distance can be $(n+4)2^{n-1}-2$, so one more stop per bar makes the longest play longer by a factor that grows with the number of bars.

## Try it with three coins

Draw three columns with the places 0, 1, 2 and 3. Put coins 1 and 2 on 0 and coin 3 on 1. Move one coin by one place at a time. Nine pairs of places may never be occupied together.

| Coins | Forbidden pairs of places |
| --- | --- |
| 1 and 2 | 0 and 1, 1 and 3, 2 and 1, 2 and 2 |
| 1 and 3 | 1 and 1, 2 and 0, 3 and 2 |
| 2 and 3 | 0 and 2, 2 and 1 |

Bring coin 1 to place 2 and the other two back to where they began. The fewest moves are 28. No three coins with four places can need more, whatever pairs are forbidden.

## Definitions

A machine has $n$ bars. Bar $i$ stands at one of the places $0,\ldots,k-1$, and for some pairs of bars some pairs of places are forbidden. A pose is *legal* if no forbidden pair occurs. A *step* moves one bar by one place between legal poses. $D_k(n)$ is the largest distance between two connected poses over all machines with $n$ bars of $k$ places.

Two neighboring places $\{v,v+1\}$ of a bar form a *gap*. A bar has $k-1$ gaps. A *cell* $x$ chooses one gap $x_i$ for every bar $i$, so there are $(k-1)^n$ cells. Let $N(x)$ be the set of all poses, legal or not, in which every bar $i$ stands at one of the two places of $x_i$.

## The theorem

**Theorem 1.** $D_k(n)\le2(k-1)^n-2$ for $k\ge3$ and $n\ge1$.

**Corollary 2.** $D_3(n)=2(2^n-1)$.

The rings reach this number ([long plays](long_plays.md), Theorem 2). Lean checks the theorem as `longest_play` and the corollary as `three_exact` in [`LongestPlays.lean`](../../proofs/LongestPlays.lean). The proof below is the same in words.

Let $P_0,\ldots,P_L$ be a shortest play from $P_0$ to $P_L$. Let $c_i(t)$ be the gap that bar $i$ crossed last before time $t$. If it has not moved yet, take the gap that it will cross first. If it never moves, take any gap at its place. Then $P_t(i)$ is always one of the two places of $c_i(t)$. So $c(t)$ is a cell and $P_t\in N(c(t))$. Call the cells $c(t)$ *visited* and all other cells *missed*.

**Lemma 1.** If $P_u\in N(c(t))$, then between the times $t$ and $u$ every bar moves at most once, and the play stays in $N(c(t))$.

**Proof.** Let $p=P_t$ and $q=P_u$. In each bar where they differ, $p_i$ and $q_i$ are the two places of the gap $c_i(t)$. Move such bars from $p_i$ to $q_i$, one at a time, as long as the pose stays legal. Suppose this stops early. Then a nonempty set $S$ of bars is left that are all still at $p$, and for each $i\in S$ there is another bar $j\in S$ such that $q_i$ and $p_j$ are forbidden together. Bars outside $S$ stand as in $q$ and do not object to $q_i$.

Look at the play. At time $t$ all bars of $S$ stand as in $p$. Suppose some bar of $S$ moved before time $t$, and let $i$ be the last one that did. It crossed the gap $c_i(t)$ and arrived at $p_i$, so it came from $q_i$. At that moment all other bars of $S$ stood as in $p$. So $q_i$ occurs together with $p_j$ for every other $j\in S$, a contradiction. Suppose no bar of $S$ moved before time $t$. Then $u>t$, and every bar of $S$ moves between $t$ and $u$. Let $i$ be the first. It crosses the gap $c_i(t)$ from $p_i$ to $q_i$ while all other bars of $S$ still stand as in $p$, the same contradiction.

So $p$ and $q$ are joined by a play that moves every differing bar once. The given play is shortest, so it is not longer between $t$ and $u$. Hence it moves each differing bar exactly once and no other bar. $\square$

So each visited cell $x$ belongs to the times of one interval, since between two times with cell $x$ every move crosses a gap of $x$. A step changes $c$ in at most one bar. Hence exactly $m=|V|-1$ steps change $c$, where $V$ is the set of visited cells.

**Turns.** Let bar $i$ stand at a place $v$ with $0<v<k-1$ exactly during the times $a,\ldots,b$, and let $g$ be a gap at $v$. This is a *turn* if the bar arrived through $g$ or $a=0$, and it leaves through $g$ or $b=L$, and not both $a=0$ and $b=L$. So the bar does not pass through $v$. Let $g'$ be the other gap at $v$. During a turn $c_i(s)=g$. Let $x(s)$ be the cell $c(s)$ with $g'$ in place of $g$ for bar $i$. A turn *charges* the cell $x(a)$ if $a>0$, and the cell $x(b)$ if $b<L$.

**Lemma 2.** Charged cells are missed.

**Proof.** Suppose $x(s)=c(t)$ with $a\le s\le b$. Since $P_s(i)=v$ is a place of $g'$, we have $P_s\in N(c(t))$. Since $c_i(t)=g'$, the time $t$ is not one of $a,\ldots,b$. So between $s$ and $t$ bar $i$ uses the gap $g$ and stands at a place outside $g'$. By Lemma 1 the play stays in $N(c(t))$, a contradiction. $\square$

**Lemma 3.** The two charges of one turn go to different cells.

**Proof.** If $x(a)=x(b)$, then $c(a)=c(b)=c(b+1)$, because the bar leaves through $g$. The pose $P_{a-1}$ lies in $N(c(a))$, because the bar arrived through $g$. By Lemma 1 bar $i$ moves at most once between $a-1$ and $b+1$. But it moves twice. $\square$

**Lemma 4.** No cell is charged more than twice.

**Proof.** Let a cell $x$ be charged by bar $i$ at time $s$ and by bar $i'$ at time $s'$. The two charges are different, but $i=i'$ is allowed. Put $p=P_s$ and $q=P_{s'}$. Both lie in $N(x)$. Draw an arrow from $j$ to $l$ if $p$ and $q$ differ in both bars and $q_j$ and $p_l$ are forbidden together.

*There is a closed chain of arrows.* Otherwise the differing bars can be moved from $p$ to $q$ one at a time, always one without an arrow to a bar that is still waiting. Then between $s$ and $s'$ the play moves each differing bar once and stays in $N(x)$. Let $s\le s'$. Bar $i$ would leave its turn through a place outside $x_i$, so its turn lasts until $s'$ or longer. In the same way the turn of bar $i'$ began at $s$ or earlier. So $c_{i'}(s)\ne x_{i'}$. But $c(s)$ differs from $x$ only in bar $i$. So $i=i'$, and both charges belong to one turn, against Lemma 3.

*The bars $i$ and $i'$ lie on every closed chain $G$.* Suppose $i$ does not. Then $c_j(s)=x_j$ for all $j\in G$, and $p_j,q_j$ are the two places of this gap. The set $G$ cannot start from $p$ toward $q$, because every $q_j$ is forbidden with $p_l$ for the next bar $l$ of $G$. This is the situation in the proof of Lemma 1, and it leads to the same contradiction. For $i'$ exchange $p$ and $q$ and turn the arrows around.

*Every legal pose $r\in N(x)$ agrees on $G$ with $p$ or with $q$.* If $r_j=q_j$ for one $j\in G$, then $r_l\ne p_l$ for the next bar $l$, so $r_l=q_l$, and so on around the chain.

Now let three different charges of $x$ be given, by the bars $i_1,i_2,i_3$ in the poses $p^1,p^2,p^3$. Let $G$ be a closed chain for the first two. The bar $i_1$ lies on a closed chain for $p^1$ and $p^3$, so $p^3$ and $p^1$ differ in $i_1$. Hence $p^3$ agrees with $p^2$ on $G$. In the same way $p^3$ and $p^2$ differ in $i_2$, and $p^3$ agrees with $p^1$ on $G$. But $p^1$ and $p^2$ differ on $G$. $\square$

**Proof of Theorem 1.** By Lemmas 2 and 4 the number of charges is at most $2\,((k-1)^n-m-1)$. Call a step *plain* if it does not change $c$. A plain step moves a bar $i$ through a gap $g$ that it crossed last, or it is the first move of the bar. If it starts at a place $v$ with $0<v<k-1$, then it ends a turn and belongs to the charge of this turn at its last time. If it starts at place $0$ or $k-1$, it leads to a place $w$ with $0<w<k-1$, because $k\ge3$. Then either the next move of bar $i$ goes on through the other gap at $w$. This is a step that changes $c$. Or a turn begins at $w$, and the step belongs to the charge of this turn at its first time. Different plain steps belong to different steps or charges. So there are at most $m+2\,((k-1)^n-m-1)$ plain steps, and
$$L\le m+m+2\,((k-1)^n-m-1)=2(k-1)^n-2.\qquad\square$$

**Remark.** Lemma 1 does not use that the places lie in a row. Let bar $i$ move along the edges of any finite connected graph with $e_i\ge1$ edges, and call the edges gaps. Then each cell belongs to at most $n+1$ times of a shortest play, so the play visits at most $(n+1)e_1\cdots e_n$ poses. For bars on branched tracks without loops and with $k$ places this is $(n+1)(k-1)^n$. For two places it gives again that $n$ bars need at most $n$ moves. Lean has the case of places in a row as `short_play` in [`ShortPlays.lean`](../../proofs/ShortPlays.lean).

## Four places

**Theorem 3.** $D_4(n)\ge(n+4)2^{n-1}-2$.

**Proof.** We build machines $F_1,F_2,\ldots$ with a start, a goal and marks. Some places of some bars carry the mark A or B, and a pose carries the marks of the places at which its bars stand. A pose without a mark is *bare*. We want the following for $n\ge2$.

* The poses that can be reached from the start form one single track from the start to the goal.
* No pose of the track carries both marks. The start and the goal carry B.
* Along the track the marks are B up to a bare pose, then A up to a bare pose, then B, and so on. There are $2^n$ bare poses, and no two of them are neighbors.

$F_1$ is one bar that goes from 0 to 3. Its place 0 is marked B and its place 2 is marked A. To get $F_{n+1}$ add a bar $z$ with these rules. Place 0 is forbidden together with every place marked B. Place 1 is forbidden together with every place marked A. Place 2 requires that every old bar stands as in the old goal. Place 3 is free. Place 0 of $z$ is marked A and place 2 of $z$ is marked B. The new start is the old start with $z$ at 1. The new goal is the old start with $z$ at 3.

For $n=2$ the track is $01,11,10,20,30,31,32,33,23,13,03$ with the marks B, bare, A, A, A, bare, B, bare, A, bare, B. This has 10 moves and four bare poses.

Let $F_n$ have the three properties with $D$ moves and $a$ bare poses, start $s$ and goal $t$. Every reachable pose of $F_{n+1}$ is a pose $y$ of the old track together with a place of $z$. With $z$ at 0 or 1, a pose $y$ that carries B allows only $z=1$, a pose that carries A allows only $z=0$, and a bare pose allows both. So these poses form one track from $(s,1)$ to $(t,1)$. It follows the old track and has one move of $z$ at every bare pose, which makes $D+a$ moves. Place 2 of $z$ is possible only at $t$, and from place 1 or 3 the bar can go there only at $t$. So the track goes on with $(t,2)$ and $(t,3)$ and then back along the old track to $(s,3)$. Together these are $2D+a+2$ moves.

The marks are as wanted. On the first part $(y,1)$ carries B if $y$ does, $(y,1)$ is bare if $y$ is bare, and $(y,0)$ carries A and not B. So the bare poses are the $a$ poses $(y,1)$ with $y$ bare. The poses $(t,1)$, $(t,2)$ and $(t,3)$ carry B and not A. On the last part place 3 has no mark, so the marks are those of the old track. Hence there are $2a$ bare poses, and the start and the goal carry B.

So $a=2^n$, and the number of moves obeys $D_{n+1}=2D_n+2^n+2$ with $D_2=10$. This gives $D_n=(n+4)2^{n-1}-2$, and a single bar has 3 moves. $\square$

In the rings the newest bar moves only twice. Here it also moves once at every bare pose on the way to the old goal. This is where the extra factor comes from.

## A table

The largest number of moves that a puzzle of $n$ bars with $k$ stops can force, if only pairs of bars restrict each other. Numbers without a sign are exact.

| Bars | 3 stops | 4 stops | 5 stops | 6 stops | 7 stops |
| --- | --- | --- | --- | --- | --- |
| 1 | 2 | 3 | 4 | 5 | 6 |
| 2 | 6 | 10 | 16 | 23 | 32 |
| 3 | 14 | 28 | $\ge52$ | $\ge73$ | $\ge134$ |
| 4 | 30 | $\ge70$ | $\ge160$ | $\ge223$ | $\ge542$ |
| 5 | 62 | $\ge142$ | $\ge484$ | $\ge673$ | $\ge2174$ |
| 6 | 126 | $\ge318$ | $\ge1456$ | $\ge2023$ | $\ge8702$ |

The column for three stops is Corollary 2. The other exact numbers for two and three bars come from complete searches. For two bars a machine is any set of cells of a $k$ by $k$ board, so $D_k(2)$ is the length of the longest path in the board that has no short cut. Each cell of such a path has at least two neighbors off the path or off the board, and each cell off the path has at most four on it. So the path has at most $\frac23(k^2+k)$ cells. The machine with four bars and 70 moves was found by a search that is not complete. Its rules are in the program. The other lower bounds follow from $D_k(n+1)+2\ge\lceil k/2\rceil(D_k(n)+2)$ in [long plays](long_plays.md) and from Theorem 3.

## Reproduce

~~~console
python -B lab/longest_plays.py
python -B lab/test_longest_plays.py
g++ -O3 -DN=3 -DK=4 lab/long_plays_search.cpp -o search && ./search 60 0
~~~

The test lists all plays that are shortest in their own machine for up to three bars with three places and two bars with four places. For each it computes the cells, checks Lemma 1 for all pairs of times, that charged cells are missed, that no cell is charged more than twice, and the final count. It does the same for shortest plays of 1,500 random machines with up to five bars. It floods all poses of the machines of Theorem 3 for up to six bars, of the three coins above and of the machine with 70 moves. The last command is the complete search for three bars with four places. It visits 4,524,186 plays and ends with COMPLETE and 28.

Lean checks Theorem 1, Corollary 2 and the remark for places in a row. `proofs/LongestPlays.lean` needs `PairGates.lean`, `LongPlays.lean` and `ShortPlays.lean`.

## Limits

For $k\ge4$ the bound of Theorem 1 is not reached in any case we know. The growth rate of $D_k(n)$ in $n$ lies between $\lceil k/2\rceil$ and $k-1$. For $k=4$ this is between 2 and 3. Theorem 3 has growth rate 2 with an extra factor $n$, and we do not know whether the true rate is 2. Theorem 3 is a written proof without a second reading. Steps are whole places on guided straight tracks, one bar at a time. Nothing has been built or played.

## Earlier work

* Gopalan, Kolaitis, Maneva and Papadimitriou, [The connectivity of Boolean satisfiability](https://arxiv.org/pdf/cs/0609072), show that conditions on pairs of two-valued variables give distances of at most $n$ and that other conditions can give exponential ones. Theorem 1 treats more values.
* In recoloring problems each vertex of a graph has a list of colors and neighbors must differ. These are also conditions on pairs, but a vertex may change to any free color. Cambie and coauthors, [Reconfiguration of List Colourings](https://arxiv.org/html/2505.08020v1), take connected graphs in which some vertex has at least three neighbors and every list is longer than the number of neighbors. Any two colorings in which some vertex can change are then joined by a number of steps of the order of the square of the number of vertices. Arbitrary conditions on pairs are not treated there.
* Longest paths without short cuts in graphs with many coordinates are the snakes in the box. If any two of the $k$ values of a coordinate count as neighbors, there are closed ones of length at least a constant times $k^{n-1}$ by [Wojciechowski](https://math.wvu.edu/~jwojciec/research/26gsna3.pdf). Steps differ there, so this is a comparison and not a special case. For fixed $k$ and many bars the bound of Theorem 1 is far smaller.
