# Long bars or many bars

**Three sliding bars can play every puzzle with $n$ states. Two of them are rulers with $3n-1$ places and the third is a latch with three. The rulers can be cut into short bars that take over from each other, down to three places on a bar. For every number $N$ of bars from 3 to $6n-1$, the product of $N$ and the number of places of the longest bar can be kept below $24n$. With a fixed way to read the state, this product is at least $n$ for every machine that can be all puzzles with $n$ states.**

## Drive through a ring of five

Draw five avenues and five streets on paper, all numbered 0 to 4, and mark ten crossings.

~~~
 street 4   o . . o o
 street 3   . . o o .
 street 2   . o o . .
 street 1   o o . . .
 street 0   o . . . .
 avenue     0 1 2 3 4
~~~

Drive a coin along the avenues and streets. Turn only at a crossing marked o. You are in state $i$ while you are on avenue $i$ or on street $i$. A turn at the crossing of avenue $i$ and street $i$ does not change the state. Every other marked crossing is one move of the ring. Start on avenue 0, drive to street 1, turn, drive to avenue 1, turn, drive to street 2 and turn. You have made two moves and reached state 2. Before each turn you could still have driven to any other move of your state.

A crossing of avenue $i$ and street $j$ with $i>j$ stays unmarked, since it would only double a move. Any puzzle without loops and parallel moves is such a city plan.

## Three bars

The place of the coin from left to right is a ruler $u$, its place from bottom to top is a ruler $v$. Each ruler has three places r, k, g for each state, in this order, and the last g is missing. The latch has the places 0, 1, 2. At latch 0 the ruler $u$ may not stand on a g. At latch 2 the ruler $v$ may not. At latch 1 both must stand on a k. Finally $u$ at the k of $i$ excludes $v$ at the k of $j$, unless $i=j$ or $(i,j)$ belongs to a given list of arcs. All rules concern two bars. Let $G$ have one edge between $i$ and $j$ for each arc $(i,j)$.

A machine *is* the puzzle $G$ if its legal poses split into stations, one for each state, and corridors, one for each move. Each of them is connected, a corridor touches exactly the stations at its ends, and the complex $|P|$ of all filled cubes has the homotopy type of $G$ in this way.

**Theorem 1.** The machine is the puzzle $G$. A list with one arc for each move gives every puzzle without loops and parallel moves.

*Proof.* At latch 0 the closed places g keep $u$ on the two places r and k of one state $i$. There r is always open and $v$ runs free. So these poses shrink to an interval. The same holds at latch 2 for $v$. At latch 1 the legal poses are the pairs of marks with $i=j$ or an arc $(i,j)$. No two of them are neighbours. Each touches only the same pair at latch 0, where $u$ holds $i$, and at latch 2, where $v$ holds $j$. For $i=j$ it joins the two parts of state $i$ to one station, which is contractible. For an arc it is a corridor of a single pose. ∎

Both arcs $(i,j)$ and $(j,i)$ together give two parallel moves. A loop or a third parallel move can be given a state of its own on the way.

*A shorter form.* Two places r and k for each state are enough if the latch has seven. It visits the even states on $u$, a pair of even marks, the even states on $v$, an odd mark on $u$ with an even one on $v$, the odd states on $u$, a pair of odd marks, and the odd states on $v$. States of the other parity now separate the open ones, and the proof stays the same. This needs $4n+7$ places in all.

## Bars that take turns

**Theorem 2.** Cut the track of a bar $x$ into $k$ pieces and replace $x$ by $k$ bars. Each new bar has the places of its piece with the old contacts, a waiting place in front of them unless it is the first, and a done place behind them unless it is the last. At these extra places it touches no other old bar. Two of the new bars $p<q$ may stand together only as follows.

* If $q>p+1$, then $p$ is done or $q$ waits.
* If $q=p+1$, then $p$ is done and $q$ does not wait, or $p$ is not done and $q$ waits, or $p$ is at its last own place and $q$ at its first.

Then the new complex $|P|$ is the old one, with every step of $x$ across a cut divided into two. If each new bar has at least two places of its own, the first rule follows from the second, and only neighbours have to touch.

*Proof.* Let $p$ be the first new bar that is not done. It exists, since the last one has no done place. The bar before it is done, so $p$ does not wait. It stands at a place of its own. All later bars wait, except that $p+1$ may be at its first place while $p$ is at its last. So the new bars show one place of $x$, or a handover between two neighbouring places across a cut. In a handover $p$ can only go to done and $p+1$ can only go back to waiting. So the positions of the new bars form the track of $x$ with one extra point on each step across a cut. A handover has the contacts of both places. It is legal exactly when both ends of the old step are, and the same holds for every filled cube.

For the last claim let $p$ not be done. Then $p+1$ waits or stands at its first place, which is not its last. In both cases $p+2$ must wait by the second rule, and so must all later bars. ∎

So stations, corridors and the homotopy type survive, and crossing a cut costs two steps. Somebody is always on duty. There is no demand that at least one bar is in, for which the [crossing board](weave_board.md) pays with [more places or hidden bars](keep_one_in.md).

**The board again.** Cut both rulers after each state. This gives $2n+1$ bars with at most five places. Between the left bar of $i$ and the top bar of $j$ there is one contact at the marks k, exactly when $i\ne j$ and $(i,j)$ is not an arc, and nothing else. Bars of one side touch only their neighbours, and the latch crosses all bars. These contacts are the same for every puzzle. So above the diagonal the posts are exactly the missing moves, for puzzles with triangles too. Below the diagonal every post stays. Taking away both posts of a pair would double that move.

Cut at every place and no bar has more than three.

## The law

A *reading* says which state a pose shows, or that it shows none. Then the contacts determine the puzzle. The stations are the legal poses with the same name, and the corridors are the pieces between them.

**Theorem 3.** Suppose that $N$ bars with at most $\ell$ places each, with one reading for all, can be every puzzle on $n$ named states by a change of contacts. Then $N(N-1)\ell^2\ge n(n-1)$, and therefore $N\ell\ge n$. Suppose instead that each place of each bar carries one of $A$ labels, which may be printed anew for each puzzle, and that the state follows from the labels by a fixed rule. Then $N\ell\ge n-1-\log_2A$.

*Proof.* There are $N(N-1)/2$ pairs of bars with at most $2^{\ell^2}$ sets of contacts each, and $2^{n(n-1)/2}$ puzzles without loops and parallel moves. This is the first inequality. If $N\ell\le n-1$, then $N(N-1)\ell^2<(n-1)^2$, a contradiction. The labels add a factor $A^{N\ell}$. With $X=N\ell$ and $a=\log_2A$ this gives $X^2+2aX\ge n(n-1)$. So $(X+a)^2\ge(n-1)^2$. ∎

**Corollary.** For every $N$ from 3 to $6n-1$ there are machines with one reading and $N\ell\le24n$, and $N\ell\le12n+8$ if $N\le2n+2$. So for any fixed number $N\ge3$ of bars the least possible number of places of the longest bar grows in proportion to $n$.

*Proof.* Cut the rulers into $\lfloor N/2\rfloor$ and $b=\lfloor(N-1)/2\rfloor$ nearly equal pieces. Then $N\le2b+2$. For $b=1$ no bar has more than $3n-1$ places. For $b\ge2$ no bar has more than $(3n-2)/b+3$, so $N\ell\le2(3n-2)(1+1/b)+6b+6$. This function of $b$ is convex. At $b=2$ it is $9n+12$, at $b=n$ less than $12n+8$ and at $b=3n-1$ less than $24n$. ∎

For three bars the count gives $\sqrt{1.5\,n(n-1)}$ places in all, and $4n+7$ are enough. We do not know the best constant.

The law needs a reading that is tied to the places. If each puzzle may choose its own stations, the same contacts can be quite different puzzles. For three bars this leaves a gap between about $n^{2/3}$ and $n$. [Puzzles on rails](on_rails.md) shows an example. It also proves the law without any reading for machines in which no two moves can be exchanged.

## Too few bars, too few places

**Theorem 4.** With two bars only planar puzzles are possible. With two places on every bar only puzzles without cycles are possible, for any number of bars.

*Proof.* For two bars the poses are points of a flat grid. Stations are disjoint connected sets and corridors join them, so $G$ arises from a part of the grid by contractions and stays planar.

Now let every bar have two places. If three poses are legal, so is the pose in which each bar follows the majority, since any pair of bars agrees there with one of the three. Let $Q$ be a connected piece. For $x,y\in Q$ the majority of $x$, $y$ and a pose that runs along a path stays in $Q$. So the poses of $Q$ with bar $i$ out are connected, and so are those with bar $i$ in, and so are those in which bar $i$ can move. Each of these three sets is again closed under majorities and uses one bar less. By induction they are contractible. $|Q|$ consists of the first two, joined by the third times an interval, and is contractible as well. ∎

So two places never give a cycle, three always suffice, and three bars always suffice while two do not. With three bars the latch also needs its three places. [Lean checks](three_mazes_lean.md#two-positions-are-not-enough) that three houses and three wells are impossible as soon as one of three bars has only two.

## Reproduce

~~~sh
python -B lab/test_relay_bars.py
~~~

The checker rebuilds stations, corridors and ranks over the field with two elements. It uses all labelled graphs with at most four states and a sample with five for three bars, and every number of bars from 3 to $6n-1$ for $n\le4$. For five and six states it goes up to $2n+2$ bars. For Theorem 2 it compares the number of cubes of each dimension and the ranks on more than one hundred random machines. It also tests the shorter form for all graphs with at most five states, random machines with two places per bar, and the corollary in numbers for $n<90$.

## Scope

The theorems concern rigid guided bars that move one at a time. They count places and not the length of a play. Two bars that touch must not slide in parallel, since a contact would then see only the difference of their shifts. For the board of short bars it is enough that neighbours use different directions. Nothing has been printed or played.

The second half of Theorem 4 is essentially known. It holds for any number of places when every contact blocks only a corner, see [corner contacts](../../pair_gates/research/three_positions.md#corner-contacts-greedy-play). [Bénéteau, Chalopin, Chepoi and Vaxès](https://arxiv.org/abs/1907.10398) recall in Section 1 that the solution sets of pair rules on two values are exactly the sets closed under majorities, and that the cube complexes of median graphs are the CAT(0) ones. The step from two to three values also separates easy from PSPACE-complete reconfiguration with pair rules, by [Hatanaka, Ito and Zhou](https://ar5iv.arxiv.org/html/1812.10629). A long bar can be written as a row of two-place bars, as in the [domain-wall encoding](https://arxiv.org/abs/2108.12004). But then two bars together show one place, and a contact at that place would concern three. The [two-deck ball maze](realization.md) also plays every finite graph, with one row for each move. We did not find the law or the relay in a targeted search, and we claim no priority.
