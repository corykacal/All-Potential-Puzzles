# How many separate worlds can one machine have?

**Take a machine apart, put it together in another way, and you may stand in a piece of its poses that no play leaves. Let $n$ bars have $k$ places each, and let them block each other only in pairs. For two places there are at most $2^{\lfloor n/2\rfloor}$ separate pieces, and this number is reached. For every even $k$ the largest number is exactly $(k/2)^n\,2^{\lfloor n/2\rfloor}$ (both in [Lean](../../proofs/SeparateWorlds.lean)). So bars that are tied together two by two are the best way to hide worlds. For odd $k$ tied pairs are best too for up to four bars, for instance with exactly $((k^2+1)/2)^2$ pieces for four.** With two places there is always a short reason why a goal is out of reach: a ring of at most $n$ contacts in which every bar waits for the next. With three places there need not be a visible sign. All bars can move through all their places, every allowed pair of places can be seen along the way, and another world still exists.

## Try it with three coins

Draw three columns with the places 0 (*out*), 1 (*half*) and 2 (*in*), and put one coin in each. Move one coin by one place at a time. Six pairs of places may never be occupied together.

| Coins | Forbidden |
| --- | --- |
| A and B | A half with B out, both in |
| B and C | B half with C out, both in |
| C and A | C half with A out, both in |

Start with A in and the other two out. You can bring the coins to "only B in" and to "only C in". Can you bring all three out? All out is legal, and any two coins can be seen out at the same time. But it cannot be reached. From all out no coin can move, because each one waits for the next. The other legal poses are the ten poses of one tree with three arms, 200 201 211 111, 020 120 121 111 and 002 012 112 111, in the order A, B, C.

These ten poses show every pair of places that is allowed. So whoever builds a machine with rules on pairs in which these ten poses are legal has also built the eleventh.

## Words

A *machine* has $n$ bars. Bar $i$ stands at one of its places $0,1,\ldots$. Single places and pairs of places of two bars can be forbidden. A pose is *legal* if nothing forbidden occurs. A *step* moves one bar by one place between legal poses. A *piece* is a set of legal poses that are joined by plays, as large as possible. This is the model of [long plays](long_plays.md) and of [PairGates.lean](../../proofs/PairGates.lean). Let $W_k(n)$ be the largest number of pieces of a machine with $n$ bars of $k$ places.

In the Lean files all rules are on pairs. From two bars on this is no loss, since a closed place is a place that collides with every place of another bar.

## Two places

Call two bars *tied* if any two legal poses agree on both of them or differ on both of them. A tied bar never moves, since a step changes one bar only.

Let $p$ and $q$ be legal poses. A *ring* between them consists of different bars $i_1,\ldots,i_m$, each standing differently in $p$ and $q$, such that bar $i_s$ at its place in $q$ collides with bar $i_{s+1}$ at its place in $p$, and $i_m$ in the same way with $i_1$.

**Theorem 1 (Lean: `split_ring`, `ring_splits`, `ring_tied`, `split_pair`, `split_iff`).** Let every bar have two places.

1. Either a play leads from $p$ to $q$ or there is a ring between them, and never both. A ring has at least two and at most $n$ contacts.
2. Neighbors in a ring are tied. So $p$ and $q$ lie in different pieces exactly if some tied bar stands differently in them.

**Proof.** Move bars to their places in $q$ as long as this is legal. If $q$ is not reached, every bar that is not home is blocked by another bar that is not home, because a bar that is home stands as in the legal pose $q$. Follow the blocking bars until one comes twice. This is a ring. It may have been found at a later pose than $p$, but its bars have not moved yet. Now let $r$ be any legal pose. If $i_1$ stands as in $q$, then $i_2$ cannot stand as in $p$, so it stands as in $q$, and so on around the ring. So in every legal pose the bars of the ring stand all as in $p$ or all as in $q$. They are tied, never move, and keep $p$ and $q$ apart. $\square$

**Theorem 2 (Lean: `names`, `pieces_le`, `pieces_reached` with `h = 1`).** $W_2(n)=2^{\lfloor n/2\rfloor}$. There are at most $n/2$ bars whose places tell in which piece a legal pose lies.

**Proof.** Take as many disjoint pairs of tied bars as possible, and one bar of each pair. Suppose two legal poses agree on these. They agree on the partners too. Every pair of tied bars meets one of the chosen pairs, or it could be added. So the poses agree on all tied bars and lie in one piece by Theorem 1. The chosen bars have at most $2^{\lfloor n/2\rfloor}$ settings. Pairs of bars that must agree reach the number. $\square$

**What the pieces look like.** The settings of the chosen bars that occur are closed under majority, as the legal poses are. In the other direction double every bar of any two-place machine with $m$ bars and demand that the two copies agree. So the pieces of machines with $n$ two-place bars are counted by the legal poses of machines with $\lfloor n/2\rfloor$ two-place bars, and every such number occurs.

**A ring can need all its contacts (written).** Let bar $i$ at 1 collide with bar $i+1$ at 0, around a ring of $n\ge2$ bars. Only the poses $0\cdots0$ and $1\cdots1$ are legal. Take away any one contact, say the one of bars $i$ and $i+1$. Now bar $i$ can go to 1, then bar $i-1$, and so on around to bar $i+1$. So no smaller list of contacts explains why the two poses are apart. The largest size of a smallest explanation is exactly $n$ contacts. For three places deciding whether a pose can be reached is [PSPACE-complete](three_positions.md#three-positions-are-hard), so explanations of polynomial length for all machines would make NP equal to PSPACE.

## Any even number of places

**Theorem 3 (Lean: `pieces_le_even`, `pieces_reached`).** If every bar has at most $2h$ places, there are at most $h^n\,2^{\lfloor n/2\rfloor}$ pieces. For $n\ge2$ this number is reached by bars with $2h$ places, and no bar can move in any of these poses. So for even $k$ and $n\ge2$
$$W_k(n)=\left(\frac k2\right)^{n}2^{\lfloor n/2\rfloor}=\left(\frac{k^2}2\right)^{\lfloor n/2\rfloor}\left(\frac k2\right)^{n\bmod2}.$$

**Proof.** Divide the places of every bar into the neighbors 0 and 1, 2 and 3, and so on. This cuts the box of all poses into at most $h^n$ small cubes. Inside one cube the machine has two places per bar, so it has at most $2^{\lfloor n/2\rfloor}$ pieces there. Every piece of the whole machine meets some cube and contains a piece of that cube, and different pieces contain different ones. For the other direction put the bars into pairs, allow the two bars of a pair only places with an even sum, as on the squares of one color of a chessboard, and allow a last single bar only even places. Then every step is illegal and $(2h\cdot h)^{\lfloor n/2\rfloor}h^{n\bmod2}$ poses are legal. $\square$

For one bar the formula holds when single places may be closed. If bar $i$ has an even number $k_i$ of places, the same proof gives exactly $2^{\lfloor n/2\rfloor}\prod k_i/2$ (written).

## An odd number of places

The chessboards now give $\left(\frac{k^2+1}2\right)^{\lfloor n/2\rfloor}\left(\frac{k+1}2\right)^{n\bmod2}$ pieces, again single poses.

**Theorem 4 (written).** Let $k=2m+1$.

* For up to four bars the chessboards are best: $W_k(1)=\frac{k+1}2$, $W_k(2)=\frac{k^2+1}2$, $W_k(3)=\frac{(k+1)(k^2+1)}4$ and $W_k(4)=\left(\frac{k^2+1}2\right)^2$.
* For all $n$ we have $W_k(n)\le\sum_j\binom nj m^j\,2^{\lfloor j/2\rfloor}\le\left(1+\frac{k-1}{\sqrt2}\right)^n$.

**Proof.** A *small box* fixes some bars and leaves $j$ bars two neighboring places each. By Theorem 2 at most $2^{\lfloor j/2\rfloor}$ pieces of the machine meet it. Give small boxes weights so that every pose lies in boxes of total weight at least 1. Pick one pose in each piece. The number of pieces is then at most the sum of weight times $2^{\lfloor j/2\rfloor}$ over all boxes.

*All $n$.* Keep the last place of every bar single and divide the others into neighbors. This divides all poses into small boxes, $\binom nj m^j$ of them with $j$ free bars, each of weight 1.

*Two and four bars.* A bar has $m$ odd places and $m+1$ even ones. Choose a random pair of neighbors on a bar like this. Pick an even place at random, divide the other places into neighbors, and pick one of these $m$ pairs at random. Every odd place is in the pair with probability $1/m$ and every even place with probability $\frac m{m+1}\cdot\frac1m=\frac1{m+1}$. Now choose at random $j$ bars that get such a pair and $r$ other bars that are fixed at a random odd place, and fix the rest at random even places. Give this random box the total weight $u_{j,r}$. By symmetry all poses with $s$ bars at odd places get the same weight. There are $\binom ns m^s(m+1)^{n-s}$ of them, and a box of type $(j,r)$ contains $\binom j{s-r}$ of them. So every pose is covered if for all $s$
$$\sum_{j,r}u_{j,r}\binom j{s-r}\ \ge\ \binom ns m^s(m+1)^{n-s}.$$
These weights satisfy this, and they are not negative for $m\ge1$.

| $n$ | Weights | $\sum u_{j,r}2^{\lfloor j/2\rfloor}$ |
| --- | --- | --- |
| 2 | $u_{0,2}=1$, $u_{1,0}=(m+1)^2$, $u_{1,1}=m^2-1$ | $2m^2+2m+1$ |
| 4 | $u_{0,4}=1$, $u_{1,0}=2(m+1)^2$, $u_{1,3}=2(m^2-1)$, $u_{3,0}=(m+1)^2(m^2+2m-1)$, $u_{3,1}=(m+1)^2(m-1)^2$ | $(2m^2+2m+1)^2$ |

Equality holds for every $s$. Insert $k=2m+1$. For one bar close the odd places, and note that two pieces cannot both meet one pair of neighbors.

*Three bars.* Here weights alone give a little too much, and we also use that an illegal pose empties a line. Take
$$u_{3,0}=m^2(m+1),\qquad u_{1,0}=(m+1)(2m+1).$$
Then $2u_{3,0}+u_{1,0}=(m+1)(2m^2+2m+1)=:L$ is the number of the chessboards. The total weight of the boxes around a single pose is the left side of the condition divided by the number of poses with $s$ odd places. For $s=0$ it is $\frac{m^2+2m+1}{(m+1)^2}=1$, for $s=2$ it is 1, for $s=3$ it is $\frac{m+1}m$, and for $s=1$ it is
$$\frac{m}{m+1}+\frac{2m+1}{3m(m+1)}=1-\gamma,\qquad \gamma=\frac{m-1}{3m(m+1)}.$$
Pick in every piece a pose with no odd place if there is one, otherwise a pose with two or three, and only if there is none of these either a pose with one. Let $b$ be the number of pieces of the last kind.

Call a line *even* if two bars stand fixed at even places and the third bar runs. There are $3(m+1)^2$ even lines, and the boxes with $j=1$ are the pairs of neighbors on them, with total weight $\mu=\frac{u_{1,0}}{3(m+1)^2}=\frac{2m+1}{3(m+1)}$ on each line. Let $E$ be the number of even lines without any legal pose. No piece meets the boxes on these lines. So
$$(\text{number of pieces})-\gamma b\ \le\ L-\mu E.$$
We show $b\le2(m+1)E$. Consider a piece of the last kind and its pose, say with bar 1 at the odd place $x$ and the others at even places $y,z$. Neither $(x-1,y,z)$ nor $(x+1,y,z)$ is legal, since otherwise the piece would contain a pose without odd places. But $y$ and $z$ allow each other. So either $(x\pm1,y)$ is a forbidden pair, and the even line through $(x\pm1,y,z)$ in the direction of bar 3 is empty, or $(x\pm1,z)$ is, and the line in the direction of bar 2 is empty. If the place $x\pm1$ itself is closed, both are empty. So the pose has at least two neighbors on empty even lines, and these lines do not contain the pose. An empty even line has $m+1$ poses without odd places, and each has at most four neighbors off the line with one odd place. So $2b\le4(m+1)E$. Finally
$$\gamma b\le\frac{2(m-1)}{3m}E\le\frac{2m+1}{3(m+1)}E=\mu E,$$
because $2(m^2-1)\le2m^2+m$. So there are at most $L$ pieces. $\square$

**Growth.** Two machines side by side give $W_k(a+b)\ge W_k(a)W_k(b)$, so $W_k(n)^{1/n}$ has a limit. It is $k/\sqrt2$ for even $k$. For odd $k$ it lies between $\sqrt{(k^2+1)/2}$ and $1+(k-1)/\sqrt2$, two numbers that differ by less than $0.3$. For three places these are $2.236$ and $2.415$.

| Largest number of pieces | $n=1$ | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| $k=2$ | 1 | 2 | 2 | 4 | 4 | 8 |
| $k=3$ | 2 | 5 | 10 | 25 | 50 to 58 | 125 to 141 |
| $k=4$ | 2 | 8 | 16 | 64 | 128 | 512 |
| $k=5$ | 3 | 13 | 39 | 169 | 507 or more | 2197 or more |

The upper values 58 and 141 come from the covering condition in the proof with the weights $u_{1,0}=10$, $u_{3,0}=20$, $u_{5,0}=2$ for five bars, and $u_{0,6}=1$, $u_{1,0}=12$, $u_{3,0}=40$, $u_{5,0}=12$ for six. They are the best that symmetric weights on small boxes can give. Random search for more than 50 and 125 pieces found nothing, which proves nothing.

## Pieces in which something moves

All the records above consist of single poses. So the largest number of pieces that are single poses is the same wherever the largest number of pieces is known.

**Theorem 5 (written).** Let all bars have two places and let every piece have at least two poses. Then there are at most $2^{\lfloor(n-1)/2\rfloor}$ pieces, and this is reached.

**Proof.** Being tied is an equivalence relation apart from $i\ne j$. Let $c$ be the number of its classes with at least two bars. By Theorem 1 there are at most $2^c$ pieces. Some bar moves, and it is in no such class. So $2c\le n-1$. Equality: $\lfloor(n-1)/2\rfloor$ pairs of bars that must agree and one or two free bars. $\square$

For three places complete search gives at most 2 such pieces for two bars and at most 5 for three bars, for four places 4 for two bars (computed).

## Bars that look free

**Theorem 6 (written).** Let the goal lie in another piece than the start.

1. With two places per bar at least two bars can never move. So at most $n-2$ bars look free, and this is reached for every $n\ge2$.
2. With $k\ge3$ places and $n\ge2$ bars it can happen that every bar can move in the first pose and that every bar visits all its places.

**Proof.** The first part is Theorem 1, with two tied bars and $n-2$ free ones as the example. For the second let the first two bars have the legal pairs $(0,y)$ for all $y$, $(x,k-1)$ for all $x$, and $(k-1,0)$. The first two families form one path through all places of both bars. At its corner $(0,k-1)$ both bars can move. The neighbors $(k-2,0)$ and $(k-1,1)$ of the last pair are not legal, as $k\ge3$. So it is a piece of its own. The other bars are free. $\square$

So with two places it helps to try every bar once: if two poses are apart, a bar that never moves is the reason. With three places this test tells nothing. The three coins above are stronger still, since there even looking at two bars at a time shows nothing missing. Among all machines with three bars of three places there are 288 in which one piece shows every allowed pair of places while another piece exists, and in each of them the other piece is a single pose (computed). With two places this cannot happen. A piece is closed under majority, so it contains every pose all of whose pairs it shows.

## Putting it together wrongly

Suppose the parts can be put in at every legal pose. For how many of these poses is the goal out of reach?

**Theorem 7 (written).** Let $n\ge2$ and $k\ge2$. The largest possible share is exactly $1-1/M$ with
$$M=k^n-k^{n-1}-k^{n-2}+(k-1)^{n-1}.$$

| $M$ | $n=2$ | 3 | 4 | 5 |
| --- | --- | --- | --- | --- |
| $k=2$ | 2 | 3 | 5 | 9 |
| $k=3$ | 7 | 19 | 53 | 151 |

For two places $M=2^{n-2}+1$. So with five bars eight of nine ways can be wrong, and with four bars of three places 52 of 53.

**The machine.** The goal is all out. Bar 1 at 1 collides with bar 2 at 0, and each other bar at 1 collides with bar 1 at 0. No bar can leave the goal. The legal poses are counted by the place of bar 1. At 0 there are $(k-1)^{n-1}$, at 1 there are $(k-1)k^{n-2}$, at each of the other $k-2$ places $k^{n-1}$. The sum is $M$.

**Proof that no machine does better.** Let $S$ be the set of legal poses and $P$ the piece of the goal. We show $|S|\le M|P|$.

*The goal is alone.* Call its places 0. Every bar $i$ has a neighboring place, call it 1, and some other bar $f(i)$ at 0 forbids it. (If place 1 of bar $i$ is closed, take any $f(i)$.) So no legal pose has bar $i$ at 1 and bar $f(i)$ at 0. Let $N(f)$ be the number of poses that satisfy this for all $i$. We show $N(f)\le M_n$ by induction on $n$, where $M_n$ is the number $M$ for $n$ bars.

Suppose first that some bar $i$ is not a value of $f$. Then $n\ge3$. Remove it. Then $N(f)=k\,N(f')-Z$, where $Z$ counts the poses of the other bars with bar $f(i)$ at 0. Every pose in which $f(i)$ is at 0 and no other bar is at 1 is counted, so $Z\ge(k-1)^{n-2}$. Hence $N(f)\le kM_{n-1}-(k-1)^{n-2}=M_n$.

Otherwise $f$ is a permutation without fixed bars and $N(f)$ is the product over its cycles. For a cycle of $c$ bars the number is the trace of $T^c$, where $T$ is the $k\times k$ matrix of ones with a single 0 outside the diagonal. It has rank at most 2, trace $k$, and $T^2$ has trace $k^2-2$. So its eigenvalues other than 0 are $\lambda$ and $1/\lambda$ with $\lambda+1/\lambda=k$, and the number is $\lambda^c+\lambda^{-c}$. Since $c\ge2$, this is at most $(\lambda^2+\lambda^{-2})^{c/2}=(k^2-2)^{c/2}$. So $N(f)\le(k^2-2)^{n/2}$. It remains to see $(k^2-2)^{n/2}\le M_n$. For $n=2$ both sides are $k^2-2$. For the step we need $M_{n+1}=kM_n-(k-1)^{n-1}\ge\sqrt{k^2-2}\,M_n$. As $k-\sqrt{k^2-2}=2/(k+\sqrt{k^2-2})\ge1/k$, it suffices that $M_n\ge k(k-1)^{n-1}$. With $t=k/(k-1)$ the count above gives
$$\frac{M_n}{(k-1)^{n-1}}=1+t^{n-2}+(k-2)\,t^{n-1}\ge2+(k-2)=k.$$

*The goal is not alone.* Then $|P|\ge2$. If $P=S$ the share is 0. For $k\ge3$ we have $M>k^n(1-\frac1k-\frac1{k^2})\ge k^n/2\ge|S|/|P|$. For $k=2$ two bars are tied, so $|S|\le2^{n-1}$ and $|S|/|P|\le2^{n-2}<M$. $\square$

**Two random ways.** If start and goal are both chosen at random among the legal poses, they are apart with probability at most $1-1/W_k(n)$, since the squares of the shares of at most $W_k(n)$ pieces add up to at least $1/W_k(n)$. The chessboards reach this bound whenever they have $W_k(n)$ pieces.

## Two equal halves, as in the Fifteen puzzle

If two tiles of the [Fifteen puzzle](../background/reconfiguration.md) are exchanged, the goal cannot be reached, and half of all arrangements are of this kind. Here is a small machine with four coins on three places in which the same happens. Forbid every pair of places that no pose in this table shows.

| Half | Poses |
| --- | --- |
| first | 0000 1000 1010 2010 0001 0101 2011 2021 0102 1102 1202 |
| second | 1200 1210 2210 2211 0021 0121 2221 0122 1122 1222 2222 |

The legal poses are then exactly these 22, in two pieces of eleven (computed). In each half every coin visits all its three places. So neither the count of the poses nor the range of any single coin tells the halves apart. With three coins of three places no such machine exists (computed).

## Reproduce

~~~console
python -B lab/test_separate_worlds.py
g++ -O3 -o /tmp/worlds lab/separate_worlds_search.cpp && /tmp/worlds 3 3 3
~~~

The test floods the poses from the list of forbidden pairs. It compares Theorem 1 with the flood on random two-place machines, checks that a ring alone keeps the poses apart and that no contact of a ring can be spared, counts the chessboards, checks the weights of Theorem 4 for $m<60$ and its count of empty lines on random machines, checks Theorem 7 for small $n$ and $k$ against all choices of $f$ and against all machines with three two-place bars, and floods all examples of this note. The second program goes through all $2^{27}$ machines with three bars of three places in a few seconds. The Lean file needs `PairGates.lean` and `LongPlays.lean` before it.

## Limits

For odd $k$ the exact number is open for $n\ge5$. Beyond $n=4$ weights on small boxes alone do not prove that chessboards are best. We know no machine in which two pieces both show every allowed pair of places. Everything is about bars that move one at a time by one place in an ideal machine. Whether a part can be put in at a given pose, and how the contacts are laid out in the plane, is not treated.

## Prior work

The legal poses of two-place bars are the solutions of a formula with two literals per clause. [Gopalan, Kolaitis, Maneva and Papadimitriou](https://arxiv.org/abs/cs/0609072) show that solutions in one component are joined by changing only the variables in which they differ. [Pitman](https://dmtcs.episciences.org/534/pdf) describes the components by the strong components of the implication graph: two solutions are joined exactly if they differ in no nontrivial strong component (his Corollary 9), and $k$ complementary pairs of such components give at most $2^k$ components (his Theorem 10). Part 2 of Theorem 1 is this fact in the language of bars. We did not find the bound in the number of variables, the exact length of the explanation, or the numbers for more places stated there. For conditions on pairs of variables with three values that may jump, see [Hatanaka, Ito and Zhou](https://arxiv.org/pdf/1812.10629).
