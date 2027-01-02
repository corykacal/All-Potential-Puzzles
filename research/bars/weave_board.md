# A board that shows its own rules

Lay $n$ bars across $n$ other bars, one of each kind for every state of a puzzle. Put a post at every crossing of two states that are different and not joined by a move. **The posts are exactly the missing moves, so the board is the adjacency table of the puzzle. Keep at least one bar in on each side and the least number of bar moves between two states at distance $d$ is exactly $2d+2$, in every puzzle.** With posts within each side as well it is exactly $4d$. The first board keeps the shape of a puzzle when it has no cycle of three or four moves, and only then. The second needs just that there are no triangles. Extra states on the moves repair every other puzzle.

## Try a ring of five states

Use five paper strips from the left and five from the top, with coins as posts at the crossings marked #.

~~~
      top 0 1 2 3 4
 left 0   . . # # .
 left 1   . . . # #
 left 2   # . . . #
 left 3   # # . . .
 left 4   . # # . .
~~~

Two strips that are both in may not meet at a coin. Start with only left 0 and top 0 in. Finish with only left 2 and top 2 in. Move one strip at a time, in or out, and never leave a side without a strip. State 2 is two steps away from state 0, and a cautious player needs eight moves. Six are enough, and there are exactly two ways to do it. One is left 1 in, left 0 out, top 2 in, top 0 out, left 2 in, left 1 out. The other exchanges left and top.

## The rule

Let $G$ be a finite graph without loops or parallel edges. Its vertices are the states and its edges are the reversible moves. Write $u\approx v$ when $u=v$ or $uv$ is an edge. A setting is a pair $(S,T)$ of nonempty sets of states, the bars that are in on the left and on top. It is legal when $s\approx t$ for all $s\in S$ and $t\in T$. One move puts one bar in or takes one out. The home of a state $v$ is $(\{v\},\{v\})$.

A post is a contact between two bars. The demand that neither side is empty is not. It concerns all bars of a side at once. Here it is a rule for the player. [Keep one bar in](keep_one_in.md) builds it into the bars, which then need up to four places. [Long bars or many bars](relay_bars.md) gives a board of $2n+1$ bars for every puzzle that does not need it.

## Every step costs two, and the trip costs two more

**Theorem 1.** Let $u\ne v$ be states at distance $d$. The least number of moves between their homes is $2d+2$, and no play exists if $v$ cannot be reached. The number of shortest plays is $6$ for $d=1$ and twice the number of shortest walks from $u$ to $v$ for $d\ge2$.

*Lower bound.* Let $h(x)$ be the distance from $u$ to $x$ and put $\varphi=\max_S h+\max_T h$. In a legal setting $h$ differs by at most one between a left bar and a top bar that are in. Taking a bar out never raises $\varphi$. A new left bar has $h\le h(t)+1\le h(s)+2$ for any $t\in T$ and $s\in S$, so it raises $\varphi$ by at most two. The first bar that is put in meets the single opposite bar $u$ and raises $\varphi$ by at most one. The goal has $\varphi=2d$. Hence at least $1+\lceil(2d-1)/2\rceil=d+1$ bars are put in. As many are taken out, since both ends have two bars in.

*Play.* Let $u=v_0,v_1,\dots,v_d=v$ be a shortest walk. Move the top side from $v_0$ to $v_1$, then the left side from $v_0$ to $v_2$, then the top side from $v_1$ to $v_3$, and so on. Each leap puts one bar in and takes one out. After $d$ leaps the sides stand at $v_{d-1}$ and $v_d$, and one last leap of a single step finishes. This is $2(d+1)$ moves.

*Count.* A shortest play puts in exactly $d+1$ bars. Let the top side move first. The other case is its mirror image. Write $a$ and $b$ for the largest $h$ on the left and on top. Each new bar raises its own side by at most two, and the first top bar has $h\le1$. So after $k$ top bars $b\le 2k-1$, and after $k$ left bars $a\le2k$. Both sides must end at $d$ and only $d+1$ bars are available. Hence the left side uses $\lfloor (d+1)/2\rfloor$ of them and the top side uses $\lceil (d+1)/2\rceil$, and there is no slack before the last bar. The top bars have $h=1,3,5,\dots$ and the left bars $h=2,4,\dots$, except that the last bar of all has $h=d$. For $d\ge2$ each new bar is illegal until the previous bar of the opposite side is alone there. So the order of all moves is forced. Each new bar is joined to the single opposite bar, which makes the sequence of states a shortest walk. Conversely each shortest walk gives one play. For $d=1$ put in $v$ on the first side. Then either the old bar leaves and the other side does its two moves, or the other side puts in $v$ and the two old bars leave in either order. That gives three plays for each choice of first side. ∎

**Theorem 2.** Add posts within each side, so that two bars of one side may be in together only when their states are joined. Then the least number of moves is exactly $4d$. If $G$ has no triangle there are $6^d$ shortest plays for every shortest walk.

Now $S$ is a set of pairwise joined states, so a new bar raises $\max_S h$ by at most one. Each side needs $d$ bars in and $d$ out. Walking home by home attains this, with four moves for each edge. Without triangles every setting uses at most two states. Between two consecutive homes $u$ and $v$ both sides run through $\{u\},\{u,v\},\{v\}$ independently, which gives $\binom42=6$ orders. ∎

## Which routes does the board confuse?

Fill in every square, cube and higher cube whose corners are all legal, and call the result $|P|$. A square says that two moves can be exchanged. Two plays that bound a filled region are the same solution in two orders.

**Theorem 3.** For the board with crossings only, $|P|$ has the homotopy type of the complex $N[G]$ whose simplices are the sets of states inside one closed neighbourhood $N[v]=\{v\}\cup\{u:uv\in E\}$. Its loops over any field are the cycles of $G$ modulo the cycles of length three and four. So $|P|$ has the homotopy type of $G$ exactly when $G$ has no cycle of length three or four. With posts within each side $|P|$ has the homotopy type of the clique complex of $G$, and that is $G$ exactly when $G$ has no triangle.

*Proof.* Order the settings by inclusion on both sides. Smaller nonempty sets stay legal, so the cubes are the intervals of this order and the chains subdivide them. Send $(S,T)$ to $S$. The image is the set of simplices of $N[G]$, since $S$ lies in $N[t]$ for any $t\in T$. Over the sets containing a fixed $S$ the settings contract through $(S',T)\ge(S,T)\le(S,T_S)$, where $T_S$ holds all states $\approx$ to all of $S$. Quillen's fibre lemma gives the first claim.

Every edge $xw$ of $N[G]$ that is not in $G$ bounds a triangle with a centre $v$ and can be replaced by $x,v,w$. Two centres $v,v'$ for the same pair give the cycle $x,v,w,v'$ of length four, and each remaining triangle becomes a product of cycles of length three and four. All of these cycles do bound in $N[G]$. This gives the statement about loops. If $G$ has a short cycle the number of independent loops drops, so the types differ. If it has none, every simplex $F$ of $N[G]$ other than a vertex or an edge of $G$ has exactly one centre $v$. Match $F$ with $F\cup\{v\}$ or $F\setminus\{v\}$ and remove the pairs in order of decreasing size. These are elementary collapses onto $G$.

With posts within each side send $(S,T)$ to the clique $S\cup T$. Below a clique $K$ lie all pairs of nonempty subsets of $K$, a product of two contractible orders. Again the fibre lemma applies. A triangle bounds in the clique complex, and without triangles the clique complex is $G$. ∎

The square with four states is the smallest warning. Its crossing board has 50 settings and $|P|$ is a hollow ball. Walking once around the square can be undone without walking back. With posts within each side the same walk is a real loop.

## When is the board the puzzle itself?

Call a set of settings a station if the player who is there can take every move of the state and can undo it. Call a connected set between two stations a corridor.

**Theorem 4.** Let $G$ have no triangle and use posts within each side. The station of $v$ is its home alone. Each edge has one corridor of seven settings that touches exactly the homes of its two ends. There are no other settings, and $|P|$ collapses to $G$. Every play is a walk, every walk can be played and every move can be undone.

Each legal setting has $S\cup T\subseteq\{u,v\}$ for an edge $uv$, or is a home. The settings over one edge form a grid of three by three, with the two homes at opposite corners. The other seven form a connected strip whose grid is contractible. ∎

With crossings only and no cycle shorter than five, a setting has a single bar on one side, or it is $(\{u,v\},\{u,v\})$. While $v$ is the only bar on one side and the other side holds anything but a single neighbour, the state is $v$ and every move of $v$ can be prepared without leaving it. Between $u$ and $v$ there are three thin passages, $(\{u\},\{v\})$, $(\{v\},\{u\})$ and $(\{u,v\},\{u,v\})$. Filled squares identify them, as Theorem 3 says. So this board is exact up to deformation and not in the strict sense of one corridor per move.

**Theorem 5.** Every finite puzzle has such a board, also with loops and parallel moves. Put new states on the moves until every cycle has length at least four, or at least five for crossings only, and use the board of the new graph. For a puzzle without loops and parallel moves one new state on each of the $m$ moves is enough for both boards. Then there are $n+m$ bars on each side, and states at distance $d$ are $8d$ or $4d+2$ moves apart.

Subdividing does not change the homotopy type or the walks between old states. A cycle of $k$ moves becomes one of $2k\ge6$. Apply Theorems 1 to 4. ∎

## Building it

In and out can be two stops one pitch apart. The [crossbar](../universal/crossbar.md) puts a square stud on the lower bar and a probe on the upper bar at each crossing. If the bars are rigid and guided, and half the sum of the two widths lies between one half and one pitch, [stopping halfway gives nothing new](../universal/crossbar_retract.md). Posts between bars of one side need more care. Bars that slide in parallel show a contact only the difference of their shifts. So two bars with a post between them must slide in different directions, for instance one along and one up and down. Nothing here has been printed or played.

## Reproduce

~~~sh
python -B lab/test_weave_board.py
python -B lab/weave_board.py 5 01 12 23 34 40
~~~

The first command rebuilds all settings from the posts for the 52 graphs with at most five states, up to renaming. It compares distances and numbers of shortest plays with Theorems 1 and 2, and ranks over the field with two elements with Theorem 3. It also tests Petersen's graph, the corridors of Theorem 4 and seven puzzles with loops, parallel moves or short cycles after subdivision. The second command prints a board and a shortest play.

## Scope and earlier work

The theorems are proved here for all finite graphs. They count moves of one bar between stops. They do not measure travel, force or how hard the puzzle feels. The complex $|P|$ of the crossing board is the complex of graph homomorphisms from one edge to $G$ with a loop added at every state. [Babson and Kozlov](https://arxiv.org/abs/math/0310056), Proposition 4.2, give its homotopy type as the neighbourhood complex. [Dochtermann](https://arxiv.org/abs/math/0605275) treats the clique complex for graphs with loops. The fundamental group modulo cycles of length three and four is a known invariant, and [a recent paper on closed neighbourhood complexes](https://arxiv.org/abs/2511.12608) identifies it with that of $N[G]$ in its Theorem 1.5. When no side may be empty, crossing boards reach every finite homotopy type, by [Dochtermann, Theorem 1.1](https://arxiv.org/abs/math/0702471). Interval sliders with contacts between pairs cannot, by the [limit on guides](../universal/guide_limit.md). The [two-deck ball maze](../universal/realization.md) already realizes every finite graph. It has one row for each move, where this board has one bar for each state and shows the missing moves. We did not find the move counts or the exact condition on short cycles in a targeted search, and we claim no priority.
