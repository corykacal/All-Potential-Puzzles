# Straight bars replace every branched or circular track

**Parts on branched or circular tracks are never needed. Take any machine whose parts each move on their own finite graph, with any conditions on single parts and on pairs of parts. There is a machine of straight bars with at most four places each, again with conditions on single bars and pairs of bars only, that has the same plays, the same solutions and the same loops. A part whose graph has $n$ vertices and $m$ edges costs at most $n+m$ bars, and only $n$ bars if its graph has no triangle.** [Lean](../../proofs/BranchedTracks.lean) checks this theorem (`straight_bars`). The proof below is complete without it.

A long straight bar is also a part on a graph. So bars with more than four places are never needed either.

## Try it: a dial made of two bars

Two bars $x$ and $y$ have the places 0, 1, 2. One post keeps them from both being at 1. Read them as a dial with four positions:

| bar | place | dial position |
|---|---|---|
| $x$ | 0 | 0 |
| $y$ | 2 | 1 |
| $x$ | 2 | 2 |
| $y$ | 0 | 3 |

If both bars name a position, the dial is on its way between the two. Start with $x=0,y=1$, which is position 0, and go around:

$$(0,1),(0,2),(1,2),(2,2),(2,1),(2,0),(1,0),(0,0),(0,1).$$

These eight pairs are all the legal pairs. The bars have walked around the post, and this walk cannot be shrunk, just like a full turn of the dial. Suppose now that some other part must not meet the dial in position 2. Then let it block bar $x$ at 2 and nothing else. Every condition on the dial becomes a condition on one of the two bars.

## Try it: the general recipe

The same dial by the recipe that works for every graph. Cut four strips.

| strip | its places from left to right |
|---|---|
| 0 | R, in |
| 1 | L, R, in |
| 2 | S, L, R, in |
| 3 | S, L, in |

There are seven rules.

* If strip $k$ is at R, strip $k+1$ is not at L.
* If strip $k$ is at R, strip $k+2$ is not at S.
* Strips 0 and 2 are never both in. Strips 1 and 3 are never both in.

The strips that are in show the position. Two strips that are in show a step between two positions. Try to pull all strips out. The rules always keep one in. Then start from in, L, L, L and turn the dial once around. The shortest way has 16 moves:

`NLLL NLSL NRSL NNSL NNSS NNLS RNLS RNRS RNNS RNNL RRNL RRNN RRRN NRRN NLRN NLLN NLLL`

Each word gives the places of strips 0 to 3, and N stands for in.

`python -B lab/branched_tracks.py` prints the strips and rules for any graph.

## What is claimed

**Machines.** Part $i$ has a finite set of positions, the vertices of a finite graph $G_i$. Its steps are the edges. The graph has no loops and no double edges. (Put one or two new positions on such an edge first.) A condition on a part is a set of allowed positions, and a condition on two parts is a set of allowed pairs of positions. A pose is legal when all conditions hold. A move takes one part along one edge, from a legal pose to a legal pose. A play is a sequence of moves.

**Kinds of plays.** Two plays with the same ends are of the same kind when one becomes the other by swapping two consecutive moves of different parts, if all four poses involved are legal, and by putting in or taking out a move followed by its undo.

**Bars.** A bar is a part whose graph is a path. Its positions are called places.

**Standing in.** A machine $A$ stands in for a machine $B$ through a reading $r$ of its poses if the following holds. A move of $A$ that does not change the reading is called silent.

* The reading of a legal pose is legal, and every legal pose of $B$ is the reading of a legal pose.
* The reading of a play is a play, after the silent moves are left out.
* Let $p$ and $q$ be legal poses of $A$. Every play of $B$ from $r(p)$ to $r(q)$ is the reading of a play from $p$ to $q$. In particular, silent moves join any two poses with the same reading.
* Two plays of $A$ with the same ends are of the same kind exactly when their readings are.

So $A$ has the same plays and the same solutions, with the same numbers of visible moves, and closed plays that cannot be shrunk correspond as well. If $A$ stands in for $B$ and $B$ for $C$, then $A$ stands in for $C$ (`Same.comp`). Stand-ins can be stacked.

**Theorem 1.** For every machine with parts on finite graphs there is a machine of straight bars that stands in for it. Let part $i$ have $n_i\ge1$ positions and $m_i$ edges. Put $N_i=n_i$ if $G_i$ has no triangle and $N_i=n_i+m_i$ otherwise. Then

* part $i$ becomes $N_i$ bars, with at most four places each and at most $4N_i-4$ places together (one place if $N_i=1$). Equality holds if every position of the part is allowed by itself,
* inside this group there are $2N_i-3$ forbidden pairs of places for neighboring bars and $\binom{N_i}{2}-m_i$ posts that keep two bars from both being in, or $\binom{N_i}{2}-2m_i$ posts if $G_i$ has a triangle (for $N_i\ge2$),
* if neither of two parts has a triangle, each forbidden pair of their positions becomes one forbidden pair of places.

The proof has four steps. An edge may be used as a position. Local conditions suffice. Surroundings do not matter. A row of bars shows a graph.

## Step 1. Local conditions suffice

**Lemma 1** (`Tight.same`). Let $r$ read the poses of $A$ as poses of $B$. Assume:

1. Legal poses read legal, and every move is silent or reads as a move.
2. In every legal square of $A$, two opposite sides are silent, or the square reads as a square of $B$.
3. For every legal $y$ of $B$, the legal poses over $y$ are joined by silent moves, and every closed silent play over $y$ can be shrunk among the poses over $y$.
4. Every move $y\to y'$ of $B$ is the reading of a move. Any two moves with this reading are joined by a ladder. This means a silent play $a$ over $y$ between their starts and a silent play $b$ over $y'$ between their ends, such that $a$ followed by the second move is of the same kind as the first move followed by $b$.
5. Every square of $B$ is the reading of a square of $A$.

Then $A$ stands in for $B$.

*Proof.* To lift a play, walk silently to the start of a move with the required reading, make it, and repeat. At the end walk silently to the prescribed pose. This uses 3 and 4.

*Two plays with the same ends and the same reading are of the same kind.* Use induction on the number of visible moves. Without visible moves this is 3. Otherwise write the plays as $c_1,e_1,d_1$ and $c_2,e_2,d_2$, where $c_1,c_2$ are silent and $e_1,e_2$ are the first visible moves. Take the ladder $a,b$ from $e_1$ to $e_2$. By 3, $c_2$ is of the same kind as $c_1a$. So the second play is of the same kind as $c_1,a,e_2,d_2$ and hence as $c_1,e_1,b,d_2$. The plays $d_1$ and $b\,d_2$ have the same ends and the same reading, and the induction applies.

*Same kind above gives same kind below.* A cancellation reads as a cancellation or as nothing. A square reads as a square, or both ways around it have the same reading by 2.

*Same kind below gives same kind above.* One elementary change below can be played above, a cancellation by going back along the same move, and a square by 5. This gives two plays of the same kind over the two readings. Each of them is of the same kind as any other play with its ends and its reading. $\square$

## Step 2. Surroundings do not matter

**Lemma 2** (`Tight.couple`). Let $r$ from $A$ to $B$ satisfy conditions 1 to 5. Let $Z$ be any other machine. Let $F(y,z)$ be any condition between poses of $B$ and poses of $Z$. Join $B$ and $Z$ under the condition $F(y,z)$, and $A$ and $Z$ under the condition $F(r(x),z)$. Then $(x,z)\mapsto(r(x),z)$ also satisfies conditions 1 to 5.

*Proof.* Squares now also consist of one move in $A$ or $B$ and one move in $Z$. Condition 1 is clear. If the move in $A$ is silent, a mixed square has two opposite silent sides. Otherwise it reads as a mixed square. The legal poses over $(y,z)$ are the legal poses over $y$ with $z$ held fixed, because $F$ sees only $y$. This gives 3, and it gives 4 for the moves of $B$. For a move $z\to z'$, take two poses $x_1,x_2$ over $y$ and a silent play between them. Play it with $z$ and with $z'$. Each of its moves spans a legal square with $z\to z'$, and these squares form the ladder. For 5, take a move over $y\to y'$ and combine it with $z\to z'$. All four poses are legal because legality depends on the readings only. $\square$

**Lemma 3** (`round_tight`). Let a part move on $G$ in any surroundings. Replace it by a part whose positions are the vertices and the edges of $G$. Each step leads from a vertex to an edge that ends there or back. On an edge it has to fit whatever both ends of the edge have to fit. Choose one end of every edge as its tail, and read a vertex as itself and an edge as its tail. Then conditions 1 to 5 hold.

*Proof.* If an edge fits, both ends fit, so 1 holds. The step between an edge and its tail is silent. The step between an edge and its other end is visible. In a mixed square the step of the part is silent or visible on both sides, which gives 2. Hold the surroundings fixed. The poses over $u$ are $u$ and the fitting edges with tail $u$, each one step away from $u$. This is a star, so 3 holds. A step from $u$ to $v$ along the edge $e$ is read from exactly one move, $e\to v$ if $u$ is the tail and $u\to e$ if $v$ is the tail. It is legal because $e$ fits when $u$ and $v$ do. For a move $z\to z'$ of the surroundings with the part read as $u$, the part is at $u$ or at an edge $e$ with tail $u$. If $e$ fits with $z$ and $z'$, so does $u$, and the square made of $e\to u$ and $z\to z'$ is the ladder. A mixed square below is read from the move $e\to v$ or $u\to e$ combined with $z\to z'$. All four poses are legal because both ends of $e$ fit with $z$ and with $z'$. $\square$

**Lemma 4, substitution** (`substitution`, `replace_part`). Let a machine $K$ read the vertices and edges of $G$ so that conditions 1 to 5 hold. Suppose that every position of every part of $K$ demands certain vertices of $G$, and that in every legal pose the vertices demanded are exactly the vertex shown or the two ends of the edge shown. Then a part on $G$ can be replaced by $K$ in every machine. Each part of $K$ has to fit whatever the vertices that it demands had to fit. All conditions are again about single parts and pairs of parts.

*Proof.* Combine Lemma 2 for $K$ with Lemma 3. The vertex or edge shown fits the surroundings exactly when every demanded vertex fits, and this is checked part by part. $\square$

The dial made of two bars is an example. Its eight legal pairs form a ring and correspond to the four positions and four edges.

## Step 3. A row of bars shows a graph

Let $H$ be a graph without triangles on the vertices $0,\dots,N-1$. Take one bar for each vertex, with the places S, L, R and in, in this order. Bar 0 has only R and in. Bar 1 has no S. The last bar has no R, so its place L is next to in. If $N=1$ the only bar is always in. The rules are:

* (a) if bar $k$ is at R, bar $k+1$ is not at L,
* (b) if bar $k$ is at R, bar $k+2$ is not at S,
* (c) two bars are both in only if their vertices are joined in $H$.

**Lemma 5** (`Row.tight`). In every legal pose exactly one bar is in, or exactly two whose vertices are joined. Read the pose as this vertex or this edge. Then conditions 1 to 5 hold.

*Proof.* *Every bar before the first bar that is in is at R.* Bar 0 has no other place. If this is known for the bars before bar $k$, then bar $k$ is not at L by (a), and it is not at S because of (b) or because it has no S.

*Some bar is in.* Otherwise every bar is at R, and the last bar has no R. By (c) and since $H$ has no triangle, at most two bars are in. This proves the first sentence. A move changes one bar, so 1 holds.

*Squares.* If both bars of a legal square went in or out, some third bar would be in at the corner where both are out. It would stay in at the corner where both are in, and three bars would be in. So one of the two bars makes a silent move on both sides, which gives 2. There are no squares in $H$ with its edges as positions, so 5 is empty.

*Poses with the same reading.* Let $f$ be the first bar that is in. The bars before $f$ are at R. Go through the other bars after $f$ from left to right, except a second bar that is in, and push each to L. When it is the turn of bar $i$, bar $i-1$ is not at R, so L is allowed for bar $i$. Bar $i$ needs at most one move. A bar at L never restricts a later bar. Hence pushing commutes with every silent move of a later bar. Each push therefore shrinks the set of poses onto the smaller set in which bar $i$ is at L. At the end one pose is left, and 3 holds.

*Moves.* Consider the moves in which bar $w$ goes in while only $f$ is in, where $f$ and $w$ are joined. The moves in which $w$ goes out are the same moves backwards. Let $E$ be the set of poses in which this move can be made. It is enough to show that $E$ is not empty and that silent moves inside $E$ join any two poses of $E$, because each of these silent moves spans a legal square with the move of $w$. There are three cases.

* *$w$ comes before $f$.* Then $w$ is at R in every pose over $f$ and can go in. So $E$ is the set of all poses over $f$.
* *$w$ comes after $f$ and is the last bar.* Then $E$ consists of the poses over $f$ with $w$ at L. The pushes of the other bars keep this.
* *$w$ comes after $f$ and is not the last bar.* Then $w$ is at R and bar $w+1$ is not at L. If bar $w+1$ were at R, every later bar would be at R by (a) and (b), because none of them is in. The last bar has no R. So bar $w+1$ is at S. Push all other bars after $f$ to L from left to right. The bar before each of them is not at R, because $w$ stands only before $w+1$. The pushes keep $w$ at R and $w+1$ at S, and they are legal before and after $w$ goes in. They end in one pose: R before $f$, then $f$ in, $w$ at R, $w+1$ at S and all others at L. This pose is legal, and so is the pose after $w$ goes in.

This proves 4. $\square$

## Step 4. All parts

*Proof of Theorem 1.* Take part $i$. If $G_i$ has no triangle, use the row for $H=G_i$. Bar $v$ demands the vertex $v$ when it is in and demands nothing elsewhere. By Lemma 5 the demanded vertices are the ends of what is shown, so Lemma 4 applies. If $G_i$ has a triangle, first let the part stand on edges by Lemma 3. Its new graph joins vertices to edges only and has no triangle. Then use the row for this new graph with $N_i=n_i+m_i$. A bar for an edge has to fit whatever both ends had to fit. The result is again a machine with conditions on single parts and pairs of parts, and the other parts are read as before. Replace the parts one after the other and stack the readings.

Bar 0 has two places, bar 1 and the last bar have three, and the others have four. For $N_i\ge3$ this gives $2+3+4(N_i-3)+3=4N_i-4$, and $2+2=4$ for $N_i=2$. There are $N_i-1$ rules of type (a) and $N_i-2$ of type (b). A post of type (c) is needed for each pair of bars that is not joined. The new graph of a part with a triangle has $2m_i$ edges. $\square$

**The same shape.** Fill in a square, cube and so on whenever all its corners are legal. For both machines the result has nonpositive curvature, because all conditions are about pairs. So both spaces have no holes of higher dimension, and the reading gives the same components and the same loops. It follows that the reading is a homotopy equivalence. This uses the curvature theorem quoted under prior work. Lean checks components and loops, not this last conclusion.

## Why one row is enough and three bars are not

[The board without hidden parts](../bars/weave_board.md) uses two rows, one for each side of a woven drawing, because its posts may stand only at crossings. Here any two bars of a row may touch, so one row does both jobs.

[Three bars can play every graph](../bars/three_mazes_lean.md). They cannot stand in for a part on a large graph, because no single bar tells where the part is.

**Theorem 2.** Let $G$ be a connected graph with $n\ge2$ vertices that stays connected when any one vertex is removed. Let a machine of straight bars satisfy the assumptions of Lemma 4 for $G$. Then it has at least $n/2$ bars.

*Proof.* Take a pose that shows the vertex $v$. Some bar $b$ demands $v$ there, and its place demands no other vertex. Call this bar $b(v)$ and this place $p(v)$. Suppose one bar is chosen for three vertices. Name them so that $p(u)<p(v)<p(w)$. The three places differ because they demand different vertices. Go from $u$ to $w$ in $G$ without using $v$. Play this walk from the chosen pose over $u$ to the chosen pose over $w$. The bar passes $p(v)$ on the way. At that moment $v$ is demanded, so $v$ itself or an edge at $v$ is shown. The walk uses neither, a contradiction. So each bar is chosen for at most two vertices. $\square$

The dial with four positions attains this bound with two bars. So no fixed number of bars can stand in for all graphs in this way.

## What follows

* **Dials and branched tracks add nothing.** This includes hidden ones. If a machine of such parts plays a puzzle, straight bars with pair contacts play it too (`straight_bars_play`).
* **Four places suffice.** A bar with many places is a part on a path.
* **Results carry over.** A statement about plays, solutions, components or loops that holds for all machines of straight bars with pair contacts also holds for all machines whose parts have one coordinate each. This gives a second way to the graph case of the [limit for one-dimensional guides](guide_limit.md) and of the [idle loop](../bars/idle_loop.md), where it was proved directly.
* **Counts do not carry over.** [One hidden dial with three places](../bars/two_fit.md) does a job that needs two hidden straight bars. A lower bound on the number of bars says nothing about dials unless it is divided by the cost above.

## Reproduce

```text
python -B lab/branched_tracks.py
python -B lab/branched_tracks.py 3 01 12 20
python -B lab/test_branched_tracks.py
```

The first line prints the four strips, the second the six bars for a dial with three positions. [The test](../../lab/test_branched_tracks.py) lists all legal poses from the tracks and contacts alone, and computes components and the number of independent loops with coefficients in the field with two elements. It compares ten single tracks (path, star, rings of three, four and five, theta graph, ring with a tail, four mutually joined positions, two triangles at a point, cube), 40 random machines with two parts, 6 with three parts, and two tokens on one shared track. In all of them components, loops and readings agree, and the poses with one reading are joined by silent moves without loops. Thirty random pairs also pass with the dial made of two bars.

The Lean files need no library: [StandIn.lean](../../proofs/StandIn.lean) for Steps 1 and 2, [StraightBars.lean](../../proofs/StraightBars.lean) for Step 3, [BranchedTracks.lean](../../proofs/BranchedTracks.lean) for Step 4. They contain no unproved assumptions.

## Limits

* Lean proves the number of bars and the bound of four places per bar. The total $4N-4$, the numbers of posts, the dial made of two bars, Theorem 2 and the remark on shapes are proved here in words only.
* Silent moves cost nothing here. One step of the old part can need about $N$ of them.
* Places are whole numbers and contacts are ideal. Whether the bars and posts can be laid out as solid parts in space is a different question.
* A dial may not simply be cut open into one bar. The price is the larger number of bars.
* The bars for edges are used when there is a triangle because the proof needs them. Without them the row for five mutually joined positions has five independent loops and the graph has six, so some graphs do need something extra. For the ring of three the numbers agree.
* Open: the least number of bars for a dial with $n$ positions, between $n/2$ and $n$. Also open: whether three places per bar always suffice. Two do not. With two places per bar, the majority of three legal poses is legal, and it follows that no component has a loop.

## Prior work

* Ghrist and LaValle, [Nonpositive curvature and Pareto optimal coordination of robots](https://www2.math.upenn.edu/%7Eghrist/preprints/pareto.pdf), study robots that each move on a graph with obstacles for pairs of robots. Their Theorem 4.4 gives nonpositive curvature. They do not replace a robot on a graph by robots on intervals.
* The chain of bars is the one of [or_bars.md](../bars/or_bars.md), where it enforces that not all switches are off. Coding a choice among many values by one yes or no variable per value, with a clause that at least one holds, is the usual direct encoding in logic, see [Walsh, SAT v CSP](https://www.dcs.gla.ac.uk/~pat/cpM/papers/satVcsp.pdf). That encoding keeps solutions and is not about plays or loops.
* A search for a theorem that turns tracks into straight bars while keeping plays and loops found none.
* For the allowed poses alone, without moves, pair conditions on parts with three or more places already express every condition, by [Cohen, Jeavons and Živný (2008), Theorem 25](https://repository.royalholloway.ac.uk/items/e6c5aeca-b5f7-6ecb-07a3-e11350f69a19/7/cjz08tcs_preprint.pdf). Hidden bars with two places never help there, by [Dechter (1990), Theorem 2](https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf). The theorem here adds that every move is kept and that the silent settings over each pose stay connected and free of loops.
