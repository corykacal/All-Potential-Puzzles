# The longest play from bars that touch only in pairs

**If every bar has three places and only pairs of bars restrict each other, no shortest play is longer than that of the rings. For $n$ bars the largest distance is exactly $2(2^n-1)$. With $k\ge3$ places per bar it is at most $2(k-1)^n-2$.** This settles the conjecture of [long plays](long_plays.md).

## Definitions

A machine has $n$ bars. Bar $i$ stands at one of the places $0,\ldots,k-1$, and for some pairs of bars some pairs of places are forbidden. A pose is *legal* if no forbidden pair occurs. A *step* moves one bar by one place between legal poses. $D_k(n)$ is the largest distance between two connected poses over all machines with $n$ bars of $k$ places.

Two neighboring places $\{v,v+1\}$ of a bar form a *gap*. A bar has $k-1$ gaps. A *cell* $x$ chooses one gap $x_i$ for every bar $i$, so there are $(k-1)^n$ cells. Let $N(x)$ be the set of all poses, legal or not, in which every bar $i$ stands at one of the two places of $x_i$.

## The theorem

**Theorem 1.** $D_k(n)\le2(k-1)^n-2$ for $k\ge3$ and $n\ge1$.

**Corollary 2.** $D_3(n)=2(2^n-1)$.

The rings reach this number ([long plays](long_plays.md), Theorem 2, checked by Lean).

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
