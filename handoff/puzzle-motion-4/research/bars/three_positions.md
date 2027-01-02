# Three positions per bar can be hard

**If every bar has two positions, a helpful move is never wrong and every bar moves at most once. For any number of positions, a helpful move is never wrong exactly when no stud is surrounded, that is, when the player cannot bring the two bars of a stud to all four sides of it. Then the contacts can be replaced by corners. If bars may have three positions, deciding whether a goal can be reached is PSPACE-complete, even if no stud joins two middle positions.** The hardness remains when every bar touches at most four others, every two bars share at most two studs and the contact graph is planar. Along the way we build every rule on any number of switches from bars that collide only in pairs. That pairwise rules on three or more values express every rule is known ([Cohen, Jeavons and Živný, Theorem 25](https://repository.royalholloway.ac.uk/items/e6c5aeca-b5f7-6ecb-07a3-e11350f69a19/7/cjz08tcs_preprint.pdf)). Our construction also keeps hidden poses connected and every move available. The words bar, stud, setting, rule and exact are those of [two fit, three never do](two_fit.md#bars-studs-and-exact-machines).

## Two positions, greedy play

**Theorem.** Let every bar have two positions. If a goal pose can be reached from a start pose, the shortest play moves exactly the bars whose positions differ, once each. Any legal move that brings a bar to its goal position is the beginning of such a play. If no such move exists before the goal, the goal cannot be reached.

**Proof.** The majority of three legal poses, taken bar by bar, is legal. Indeed for any two bars some one of the three poses agrees with the majority on both, because each majority excludes at most one pose. Let $s=q_0,q_1,\ldots,q_m=t$ be a play from start to goal. The majorities of $s,q_i,t$ are legal, lead from $s$ to $t$, and change at most one bar at a time. They never move a bar on which $s$ and $t$ agree. So if $s\ne t$, the first change is a legal move of some bar to its goal position. After any such move the goal is still reachable, since moves can be undone, and one bar fewer differs. Repeat. $\square$

So travel of one step cannot make a hard puzzle, no matter how many bars and studs are used. The play can be found in polynomial time.

## Corner contacts, greedy play

Call a contact a *corner* if it forbids exactly the poses in which bar $i$ is at or beyond a position $a$ and bar $j$ is at or beyond a position $b$. For each bar, beyond may mean higher or lower. A stud at which both bars stand at an end of their tracks is a corner. So with two positions per bar every stud is a corner.

**Theorem 1 (Lean, `median_legal`, `shortest_play`, `helpful_is_safe`, `stuck_means_never`).** Let bars have any number of positions and move one position at a time, and let every contact be a corner.

1. The median of three legal poses, taken bar by bar, is legal.
2. If a goal pose $t$ can be reached from a start pose $s$, the shortest play has exactly $\sum_i|s_i-t_i|$ steps.
3. Any legal step that brings a bar nearer to its goal position is the beginning of a shortest play. If no such step exists before the goal, the goal cannot be reached.

**Proof.** Suppose the median met a corner. Then at least two of the three poses have bar $i$ at or beyond $a$, and at least two have bar $j$ at or beyond $b$. One pose would have both, and it is legal. Now let $s=q_0,\ldots,q_m=t$ be a play. The medians of $s,q_i,t$ are legal and lead from $s$ to $t$. Each step changes at most one bar of the median, by at most one position. Every median lies between $s$ and $t$ on every bar. So if $s\ne t$, the first change is a legal step of some bar toward its goal position. After any such step the goal is still reachable, since steps can be undone, and the sum is smaller by one. Repeat. No play is shorter than the sum. $\square$

So greedy play decides the puzzle (Lean, `solveCorners`, `solveCorners_right`). In each round look once through the bars for a legal step toward the goal. After at most $\sum_i|s_i-t_i|$ rounds there is either a shortest play or a pose where no such step exists, and then there is no play. With $n$ bars this tests at most $n\sum_i|s_i-t_i|$ poses.

**Theorem 2 (Lean, `corner_cut`, `corners_of_closed`).** Let finitely many bars be given, and let a nonempty set of poses be closed under medians and joined by single steps. Every pose outside it, with each bar within the range that the set uses, lies in a corner of two bars that the set avoids. If there are at least two bars, the set is exactly the set of legal poses of a machine with corner contacts only.

**Proof.** Suppose $r$ is in range and every corner of two bars that contains $r$ also contains a pose of the set $K$. We show that $r$ is in $K$. A bar passes every position between two that it takes, so for each bar $i$ some pose of $K$ has position $r_i$. For two bars $i,j$ take $u\in K$ with $u_i=r_i$ and $v\in K$ with $v_j=r_j$. Some $z\in K$ has bar $i$ on the side of $r_i$ opposite to $v_i$ and bar $j$ on the side of $r_j$ opposite to $u_j$. The median of $u,v,z$ agrees with $r$ on both bars. For three or more bars, leave out each of three bars in turn. This gives three poses of $K$, and on every bar at least two of them agree with $r$. So their median agrees with $r$ everywhere. For a pose out of range, some bar $i$ never reaches the side of $r_i$, and this is a corner with any other bar in any position. $\square$

The set has to be joined. One bar that may stand at 0 and at 2 but not at 1 gives a set that is closed under medians, and no corner excludes the 1 alone. That sets closed under medians are described by such pairs is due to Jeavons, Cohen and Cooper (1998), as used by [Bodirsky and Mamino](https://arxiv.org/abs/1808.10068).

### Exactly when greedy play fails

Let $x$ be a position of bar $i$ and $y$ a position of bar $j$. Call the pair *surrounded* if for each of the four choices of a side the player can reach a pose with bar $i$ at $x$ or on the chosen side of it and bar $j$ at $y$ or on the chosen side of it.

**Theorem 3 (Lean, `greedy_iff_open`, `greedy_iff_closed`, `greedy_iff_corners`).** Take any machine whose contacts concern pairs of bars, with a legal start. The following are equivalent.

* (a) Greedy play never gets stuck. Whenever two different poses $p,q$ can be reached, some legal step at $p$ brings a bar nearer to its position in $q$.
* (b) No blocked pair of positions is surrounded.
* (c) The poses that can be reached are closed under medians.
* (d) The poses that can be reached are the legal poses of a machine with the same tracks and corner contacts only.

**Proof.** (d) gives (a) by Theorem 1, and (c) gives (d) by Theorem 2. If there is only one bar, nothing is blocked and all four hold.

(a) gives (c). Greedy play from $u$ to $v$ passes every position of bar $i$ between $u_i$ and $v_i$, and every bar stays between its positions in $u$ and $v$. Let $m$ be the median of three reachable poses and let $i,j$ be two bars. If one of the three poses has both $m_i$ and $m_j$, take it. Otherwise one of them, $u$, has $u_i=m_i$, another, $v$, has $v_j=m_j$, and the third, $z$, is on the side of $m_i$ opposite to $v_i$ and on the side of $m_j$ opposite to $u_j$. Greedy play from $z$ to $u$ passes a pose $w$ with $w_j=m_j$, and $w_i$ lies between $z_i$ and $m_i$. Greedy play from $w$ to $v$ passes a pose with bar $i$ at $m_i$ and keeps bar $j$ at $m_j$. So the pair $m_i,m_j$ occurs in a legal pose. Contacts concern pairs only, so $m$ is legal. To reach $m$ let a play lead from the first of the three poses to the second. The medians with the second and third pose are legal, change by at most one step at a time and lead from $m$ to the second pose.

(c) gives (b). If $x,y$ is surrounded, some reachable $u$ has $u_i=x$ and some reachable $v$ has $v_j=y$. As in the proof of Theorem 2 a third pose gives a median with both positions. So the pair is not blocked.

(b) gives (a). Let $N$ be the machine with all corners that no reachable pose meets. Every reachable pose is legal in $N$. Every legal pose of $N$ is legal in the given machine, because a blocked pair is not surrounded and so lies in one of these corners. By Theorem 1 greedy play in $N$ finds a step toward the goal, and this step is legal. $\square$

Contacts between pairs are needed. Three switches that may not all stand alike have six legal settings in a ring. All distances there are sums, so greedy play never gets stuck, but the median of 001, 010 and 100 is 000.

**The smallest trap, to try by hand (Lean, `one_stud_traps`).** Draw a short track with the places 0 and 1 and a long track with the places 0, 1 and 2, and put a coin on each. The long coin may not stand at 1 while the short coin stands at 0. Start with both coins at 0 and bring the long coin to 2, with the short coin at 0 again. This takes four moves, although the distances add up to two. At the start the only move takes the short coin away from its goal.

Nothing smaller works. If only one bar can move, its poses lie on a line. If no bar has three positions, every contact is a corner. So some bar has at least three positions, a second bar has at least two, and there is at least one stud. More generally, for two bars and one contact that leaves their poses in one piece, greedy play never gets stuck exactly when the contact is a union of corners (Lean, `contact_sharp`).

**For puzzle makers.** With corners alone a puzzle is always easy. Push any piece toward its goal, in any order. A hard puzzle needs a stud with at least one bar strictly inside its track (Lean, `trap_needs_middle`), and the player must be able to reach all four sides of that stud. It is not necessary that both bars are in the middle, neither for the trap above nor for [hardness](#three-positions-are-hard). One such stud makes a trap but not a long puzzle.

### Few studs beside the corners

A *block* keeps some consecutive positions of one bar from some consecutive positions of another. A single stud is a block. Let $S$ be the sum of the lengths of all tracks, where a track with positions $0,\ldots,m$ has length $m$.

**Theorem 4.** Let every contact be a corner except for $k$ blocks. If a goal can be reached, then in at most $4^k(S+1)-1$ steps. For fixed $k$ it is decided in polynomial time whether it can be reached.

**Proof.** Let $N$ be the machine with the corners alone. A legal pose avoids each block, so one of the two bars of the block stands before or behind the blocked positions. Choose one of these four conditions for each block. This gives $4^k$ sets of poses, and together they contain all legal poses. Let two poses of one set be joined by a play. By Theorem 1 they are joined in $N$ by a play of at most $S$ steps in which every step brings a bar nearer to its goal. So every bar stays between its two positions, the play stays in the set and it is legal. Hence the first and the last pose of a shortest play in one set are at most $S$ steps apart, and at most $S+1$ of its poses lie in each set. So it has at most $4^k(S+1)$ poses.

For the second part note that both ends of a legal step lie in a common set. Indeed if the moving bar belongs to a block and the other bar of the block stands at blocked positions, then the moving bar is outside the blocked positions before and after the step, and on the same side. So a goal can be reached exactly when a chain of these sets leads from the start to the goal such that every two neighbors in the chain have a common pose in the piece $C$ of the start in $N$. It remains to decide whether $C$ has a pose in a given box, that is, with every bar in a given interval. Finding a legal pose $t$ of $N$ in a box is a question on clauses with two literals of the form "bar $i$ is at or beyond $a$". Play greedily from the start toward $t$ in $N$. If $t$ is reached, the answer is yes. Otherwise play is stuck at a pose $p$. Every bar $i$ that is not at $t_i$ is kept from its next position by a corner with some bar $j$. This bar is not at $t_j$ either, because $t$ is legal, and the corner blocks bar $i$ from there on as long as bar $j$ is at $p_j$ or farther from $t_j$. Follow these bars until one comes twice. None of the bars on this cycle can ever be the first to get nearer. So some bar never gets beyond its position in $p$. Shorten its track accordingly and look for a new $t$. After at most $S+1$ rounds the answer is found. $\square$

So each stud beside the corners makes a play at most about four times as long. A shortest play of $L$ steps needs at least $\log_4\frac{L+1}{S+1}$ of them, and a family of hard puzzles needs more and more of them. The bound is checked on random machines with four bars. We do not know the best base.

### Shapes and graphs

**Corollary.** With corner contacts alone, fill every cube whose corners are all legal. Then every connected piece is contractible.

**Proof.** For three poses of a piece exactly one pose lies on shortest plays between each two of them, and it is their median (Lean, `median_graph`). So the piece is a median graph. The cube complex of a median graph is CAT(0) and hence contractible ([Bénéteau and coauthors, Section 1](https://arxiv.org/abs/1907.10398)). $\square$

**Corollary (Lean, `pose_graphs`, for the first sentence).** A finite graph is the pose graph of a connected machine with corner contacts exactly when it is a median graph. The fewest bars for it, with no hidden bar, is its lattice dimension.

**Proof.** One direction is the last proof, and distances there are sums of differences, so the bars embed the graph in a grid with exact distances. Conversely embed a median graph in a grid with exact distances. The median vertex lies on a shortest path between each two of the three vertices, so on every bar its position lies between theirs, and it is the median taken bar by bar. So the set of poses is closed under medians and joined by single steps, and Theorem 2 gives the corners. If the grid has one axis only, the graph is a path and needs no contact. The smallest number of bars is the lattice dimension by definition. [Eppstein, Theorem 2](https://arxiv.org/abs/cs/0402028), computes it in polynomial time. $\square$

For two-position bars the link between median graphs and rules on pairs is classical. These corollaries are about contacts only. They give no layout of the studs in the plane.

So the number of positions alone makes nothing hard. The lock for three switches in the next section has a single contact that is not a corner, the one between two middle positions. If a move may take a bar to any position at once, the greedy play is due to [Kimura and Suzuki, Section 3](https://arxiv.org/abs/1911.02786).

## Every rule on any number of switches

A *clause* names some switches and a wanted state for each, and asks that at least one of them be as wanted. Every set of allowed settings is described by clauses, for instance by one clause for each forbidden setting.

**Theorem.** Let a rule on $n\ge2$ switches be given by clauses with $w_1,w_2,\ldots$ different switches. It has an exact machine with $n$ two-position bars for the switches and $\lceil2w_j/3\rceil$ hidden bars for each clause with $w_j\ge3$. No bar has more than six positions. If all clauses name at most three switches, no bar has more than three.

**Proof.** A clause on one switch forbids a position, so let that position collide with every position of some other bar. A clause on two switches is a stud. Every longer clause gets its own copy of the [lock with hidden bars](hidden_two_thirds.md), where "off" means "not as wanted". Hidden bars of different clauses never collide.

Fix a setting of the switches. The legal hidden poses are all combinations of legal hidden poses of the single locks. If a clause fails, its lock has none. If all clauses hold, every lock has a nonempty connected set of them, and so have the combinations. Let two allowed settings differ in one switch. In each lock that uses this switch some hidden pose is legal at both settings, because the lock is exact and the switch has just two positions. In the other locks nothing changes. Choose these poses in all locks together and move the switch. $\square$

The number of clauses can be exponential in $n$, and for most rules large machines cannot be avoided. There are $2^{2^n}$ rules. The windows of $N$ bars with at most $T$ positions have fewer than $T^2N^2/2$ cells, and there are at most $(T^2N)^N$ ways to choose the numbers of positions, the visible bars and the cuts. So machines with $T^2N^2/2+N\log_2(T^2N)<2^n$ do not realize all rules.

## Three positions are hard

**The question.** Given are the number of positions of each of $N$ bars, at most three, a list of all studs, and two legal poses $s$ and $t$. Is there a sequence of steps from $s$ to $t$ through legal poses?

**Theorem.** This question is PSPACE-complete. It stays so when every bar touches at most four others, every two bars share at most two studs, and the graph with a line for every two bars that share a stud is planar.

**Proof.** A pose is a short list, so a nondeterministic search needs polynomial space, and nondeterministic polynomial space equals polynomial space.

For hardness we use the constraint logic of [Hearn and Demaine](https://arxiv.org/abs/cs/0205005), also described in [reconfiguration](../background/reconfiguration.md). An AND/OR graph has three edges at every vertex. At an AND vertex the edges have weights 2, 1, 1, at an OR vertex 2, 2, 2. A configuration directs every edge so that the weights pointing into each vertex add up to at least 2. A move reverses one edge. Deciding whether one given configuration can be turned into another is PSPACE-complete by their Corollary 6, also for planar graphs by their Theorem 9.

Make each edge a bar with two positions, one for each direction. Exactly one of its two ends points in. We speak of ends, so that an edge with both ends at one vertex is covered too.

* At an AND vertex the condition says that the heavy end points in, or both light ends do. These are two clauses on two ends, hence two studs.
* At an OR vertex with ends $x,y,z$ at least one points in. If two of them belong to one edge, this always holds and nothing is needed. Otherwise add two hidden bars $a,b$ with positions 0, 1, 2. Let $x$ pointing out collide with $a=0$ and $b=0$, let $y$ pointing out collide with $a=2$, let $z$ pointing out collide with $b=2$, and let $a=b=1$ collide. This is the lock for three switches.

By the previous theorem the machine is exact for the legal configurations. Translate the two given configurations and choose any legal hidden positions, one vertex at a time. Every play of the machine reads as a sequence of edge reversals, and every such sequence can be played with hidden moves in between. Since each configuration has a connected set of hidden poses, the choice does not matter.

An edge bar meets at most two bars for each of its two ends, and a hidden bar meets at most three. Each light end at an AND vertex gives one stud and a light edge has two ends, so two edge bars share at most two studs. For planarity place every edge bar at the middle of its edge. At an AND vertex run the two contacts beside the edges through the vertex. At an OR vertex put $a$ and $b$ next to the vertex on the sides of $y$ and $z$, join them to each other and to $x$, and join $y$ to $a$ and $z$ to $b$. $\square$

**No two middle positions.** The question stays PSPACE-complete when at every stud one of the two bars stands at an end of its track. An OR vertex is *protected* if two of its edges can never both point in. Constraint logic stays PSPACE-complete, also for planar graphs, when every OR vertex is protected, by [Hearn and Demaine, Theorem 11](https://arxiv.org/abs/cs/0205005). Let $x,y,z$ be the ends at such a vertex and let $x$ and $z$ be the two that never both point in. One hidden bar with positions 0, 1, 2 is enough. If two of the ends belong to one edge, nothing is needed, as before. Otherwise let $x$ pointing out collide with 0, $y$ pointing out with 1 and $z$ pointing out with 2. The hidden bar has a legal position exactly when some end points in. Its legal positions have a gap only when $x$ and $z$ point in and $y$ does not, and this never happens. So from every position the hidden bar can move to every other legal one. When an end turns away, some other end points in, and the hidden bar first moves to the position of that end. So every sequence of edge reversals can be played, and every play reads as such a sequence. Every stud has an edge bar on one side, and edge bars have two positions. The bounds on contacts stay, and the hidden bar sits at its vertex, so the contact graph stays planar. $\square$

**Long and narrow.** The question stays PSPACE-complete when the contact graph also has bandwidth below a fixed constant. Constraint logic does by [van der Zanden, Theorem 9](https://arxiv.org/abs/1509.02683), and each edge and each vertex is replaced here by a bounded number of bars.

**Without hidden bars.** Four positions per bar are enough to avoid hidden bars altogether. Use the [lock of three bars](two_fit.md) at each OR vertex. Every edge bar has one or two positions for each direction. The positions in which one of its ends points out serve the lock at the vertex of that end, and while the end points in, the bar is on for that lock. In a given configuration just one end of each bar points out, so the locks do not interfere, and the machine is again exact. The bounds on contacts are the same.

**Long solutions.** There are rules with clauses on three switches whose shortest sequences between two settings are exponentially long in the number of switches, by [Gopalan, Kolaitis, Maneva and Papadimitriou, Theorem 2.10](https://arxiv.org/pdf/cs/0609072). With the machine above they give bar puzzles with three positions per bar and exponentially long shortest plays. An explicit family with an exact length is in [long plays](long_plays.md).

## Reproduce

~~~console
python -B lab/test_pair_gates.py
~~~

The checker tests machines made from random clauses, both translations of random AND/OR graphs with up to four vertices and no loops against a direct list of legal configurations, and the greedy theorems on random machines with two-position bars and with corner contacts. For corner contacts it also collapses the filled cubes of every piece to a point and rebuilds every piece from the corners it avoids. Everything is recomputed from the list of studs.

~~~console
python -B lab/test_corner_contacts.py
~~~

This second checker floods the poses of every contact between two bars with up to 3 and 4 positions, of random machines with three and four bars, and of small constraint graphs with protected OR vertices. It compares greedy play, medians, surrounded studs and corners on every piece.

## Evidence and scope

The theorems on corner contacts are checked by Lean where a name is given, in [CornerContacts.lean](../../proofs/CornerContacts.lean) and, for median graphs, in [MedianGraphs.lean](../../proofs/MedianGraphs.lean). The others are proved here by hand. The hardness of constraint logic, the existence of long sequences and the case of protected OR vertices are cited. The boundary between two and three values is known in a neighboring model. [Hatanaka, Ito and Zhou, Theorems 1 and 3](https://arxiv.org/pdf/1812.10629) treat conditions on pairs of variables whose value may jump to any other value. With two values the question is easy, and with three it is PSPACE-complete even for bipartite planar graphs. Here a bar has to pass through its middle position, and the number of contacts per bar is bounded. The two-position case is their Theorem 3 and a case of the analysis of two-literal clauses by [Gopalan and coauthors](https://arxiv.org/pdf/cs/0609072), who also show that distance equals the number of differing variables.

The theorem on rules concerns two-position switches. Whether $n$ bars without hidden ones realize every rule on $n$ switches is open from $n=5$ on. A planar contact graph does not by itself give a layout of the bars and their guides in the plane. Nothing has been built or played, and hardness for growing numbers of bars says nothing about a particular small puzzle.
