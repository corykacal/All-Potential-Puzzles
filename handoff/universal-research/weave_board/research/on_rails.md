# Puzzles on rails

In most mechanisms two moves can sometimes be made in either order. A machine runs *on rails* if this never happens. Whenever you can move two different bars, one of these moves rules out the other until you come back. **Three bars on rails can be every puzzle with $n$ states. They need $3n-1$, $4n-1$ and three places. On rails the [law of bars and places](relay_bars.md#the-law) holds without any assumption about how the state is read. If $N$ bars with at most $\ell$ places can be all puzzles with $n$ states by a change of contacts, then $N\ell\ge0.4\,n$ for large $n$, and $26n$ is enough.**

## A round trip

Three towns 0, 1 and 2 are joined in a triangle. Put a coin on this board, and lay a die beside it for a latch with three levels, low, middle and high.

~~~
10   . # # . . # . .
 9   . # # . # # . #
 8   . . . . . . . .
 7   . # # . # # . #
 6   . . # . . # . #
 5   . # # . # # . #
 4   . . . . . . . .
 3   . # # . # # . #
 2   . . # . # # . .
 1   . # # . # # . #
 0   . . . . . . . .
     0 1 2 3 4 5 6 7
~~~

One slide moves the coin to a neighbouring free square or the latch by one level. The latch closes some squares too.

| Latch | Free squares that stay open |
|---|---|
| low | all except those in columns 2 and 5 |
| middle | only those in columns 1, 4, 7 and rows 2, 6, 10 |
| high | all except those in rows 3 and 7 |

You are in town $i$ when the latch is low and the coin is in column $3i$ or $3i+1$. You are also there when the latch is high and the coin is in row $4i$, $4i+1$ or $4i+2$, and when the latch is in the middle at column $3i+1$ and row $4i+2$. Start in town 0 in column 0 and row 2 with the latch low. Leave and come home without ever undoing the slide you just made. There are just two ways, one for each direction around the triangle, and each has 64 slides.

## The machine

The place of the coin from left to right is a ruler $u$ and its place from bottom to top is a ruler $v$. For each state the ruler $u$ has the places a, k, g in this order, and $v$ has s, c, k, g. The last g is missing on both. A list of arcs $(i,j)$ describes the puzzle.

* Any pair is free in which $u$ is at an a or $v$ is at an s. Otherwise $u$ must be at the k of some $i$ and $v$ at the k of some $j$, where $i=j$ or $(i,j)$ is an arc.
* If the latch is low, $u$ is not at a g. If it is high, $v$ is not at a g. If it is in the middle, both are at a k.

All rules concern two bars.

**Theorem 1.** This machine runs on rails, and it [is the puzzle](relay_bars.md#three-bars) with one move for each arc. Every station is a tree of poses and every corridor is a single pose. So a list with one arc for each move gives every puzzle without loops and parallel moves.

*Proof.* Two moves can be exchanged when four legal poses form a square. Of two neighbouring places of $u$ one is not an a. There $v$ can only be at an s or at a k, and no two of these are neighbours. So $u$ and $v$ are in no square. At the middle level no two legal poses are neighbours, so the latch is in no square either.

At the low level $u$ keeps its state $i$. The poses form the column a with single squares beside it in the column k. At the high level $v$ keeps its state $j$. The poses form the row s, two squares c and k above every a, and single squares beside some of these k. Both are trees. A pose at the middle level touches one low pose of $i$ and one high pose of $j$ with the same marks. For $i=j$ it joins the two trees of state $i$ to one. For an arc $(i,j)$ it is a corridor. ∎

On rails a walk in the puzzle fixes the slides. Between two chosen poses at its ends, every walk that never turns back inside a move belongs to exactly one play without undone slides. [Lean checks this](three_mazes_lean.md#plays-are-walks) for all such machines with three bars.

**Corollary.** For every $N$ from 3 to $6n-1$ there are machines on rails with $N$ bars, one reading for all puzzles with $n$ states, and $N\ell\le26n$.

*Proof.* Let the rulers be replaced by [bars that take turns](relay_bars.md#bars-that-take-turns). This only puts an extra pose on some slides, so no square appears. Cut $u$ into $\lfloor N/2\rfloor$ and $v$ into $b=\lfloor(N-1)/2\rfloor$ nearly equal pieces. Then $N\le2b+2$. For $b=1$ no bar has more than $4n-1$ places. For $b\ge2$ no bar has more than $(4n-2)/b+3$, so $N\ell\le2(4n-2)(1+1/b)+6b+6$. This function of $b$ is convex. It is $12n+12$ at $b=2$ and less than $26n$ at $b=3n-1$. ∎

## The law without a reading

**Theorem 2.** Let $n\ge6$. Suppose that $N$ bars with at most $\ell$ places each can be every puzzle with $n$ states without loops and parallel moves, by a change of contacts. The stations may be chosen anew for each puzzle, but all these machines run on rails. Then
$$N(N-1)\,\ell^2\ \ge\ \log_2\tfrac98\,(n^2-7n+18)-12n+54-2\log_2 n!\ \ge\ 0.169\,n^2-2n\log_2n-14n .$$

*Few puzzles for one set of contacts.* Let a machine be the puzzle $G$, where $G$ is connected, has $m$ moves, and has at least three moves at every state. On rails the poses and slides form a graph $\Gamma$. It has as many independent loops as $G$, namely $r=m-n+1$. Contract every station and every corridor to a point. What remains contains $G$ with an extra point on each move, so it still has at least $r$ loops. Therefore no loop lies in a station or in a corridor, and just one slide joins a corridor to each of its two stations. So $G$ arises from $\Gamma$ when a set $F$ of slides without loops is contracted.

Remove dead ends from $\Gamma$ as long as there are any. Then replace each chain of poses with two neighbours by one edge. This leaves a graph $H$ with $r$ loops and at least three edges at each point, so it has at most $3(r-1)$ edges. All removed slides belong to $F$, since otherwise $G$ would have a state with at most one move. At most one slide of each chain does not belong to $F$, since otherwise $G$ would have a state with just two moves. So $G$ arises from $H$ by contracting some of its edges. Hence one set of contacts is at most $2^{3(m-n)}$ puzzles of this kind, up to names and whatever stations are chosen. They all have the same $m$.

*Many puzzles.* Now take only puzzles in which three fixed states are joined to all others. They are of the kind above. The other $M=n(n-1)/2-3(n-3)$ pairs are free. Give each puzzle the weight $2^{-3(m-n)}$. The weights that belong to one set of contacts add up to at most $n!$, where the factor counts the names. The weights of all these puzzles add up to $2^{-3(2n-9)}(9/8)^M$, since every free pair contributes a factor $1+2^{-3}$. There are at most $2^{N(N-1)\ell^2/2}$ sets of contacts. So $2^{N(N-1)\ell^2/2}\,n!\ge2^{-3(2n-9)}(9/8)^M$. Take logarithms. ∎

Since $\log_2(9/8)>0.41^2$, this gives $N\ell\ge0.4\,n$ for large $n$. For $n\ge4000$ it is true.

As an example, let the poses form the edge graph of a cube, perhaps with dead ends and with extra poses on the edges. Then the machine can only be one of five puzzles of this kind, up to names.

## Without rails stations can cross

If moves may be exchanged, the first half of the proof breaks down. Let $x,y$ run from 0 to 8 with $x\in\{0,4,8\}$ or $y\in\{0,4,8\}$. This is a flat window with four holes. Add a bar $z$ with places 0, 1, 2 and no contact at all. The nine crossings of the window are the states of a flat net, wherever $z$ stands.

But we can also choose six stations. Station $a$ has $x=4$ with $3\le y\le5$ at $z=0$, and $y=2,6$ at every $z$. Station $b$ has $y=4$ with $3\le x\le5$ at $z=2$, and $x=2,6$ at every $z$. The others are the middles of the four sides of the window at every $z$. These are three houses and three wells, all joined, which is no flat puzzle. The free bar lets $a$ and $b$ cross.

So these contacts do not know which puzzle they show. For machines with exchanges only a count of poses remains. Each state and each move needs a pose of its own, so $\ell^N\ge n(n+1)/2$ for the puzzle with all moves. For three bars that leaves a gap between about $n^{2/3}$ and $n$.

## Reproduce

~~~sh
python -B lab/test_on_rails.py
~~~

The checker rebuilds the machine for all labelled graphs with at most four states and all 34 kinds with five. It searches for legal squares and checks that the stations are trees. For two, three and four states it cuts the rulers into every number of bars up to $6n-1$. It plays the round trip on the printed board. For the proof of Theorem 2 it takes small graphs with dead ends and chains, tries every choice of stations, and finds the same puzzles as from the reduced graph. It also compares the two forms of the bound in numbers and both readings of the window.

## Scope

The theorems concern rigid guided bars that move one at a time between whole places. Two bars that touch must not slide in parallel. The number 0.4 is not meant to be sharp. We do not know whether machines with exchanges can do better than machines on rails.

The first machine on rails in this collection is [one flat maze and one comb used twice](three_mazes_lean.md). It has one street for each move, where the board here has one for each state. It also plays loops and parallel moves. For five states that are all joined its board has 21 by 41 squares, and here 14 by 19 are enough, with three levels in both cases. We did not find the law in a targeted search, and we claim no priority. Nothing has been printed or played.
