# Three positions per bar can be hard

**If every bar has two positions, a helpful move is never wrong and every bar moves at most once. The same greedy play works for any number of positions when every contact blocks only a corner of the two bars' positions. If bars may have three positions and a stud may block a middle position against a middle position, deciding whether a goal can be reached is PSPACE-complete.** The hardness remains when every bar touches at most four others, every two bars share at most two studs and the contact graph is planar. Along the way we build every rule on any number of switches from bars that collide only in pairs. That pairwise rules on three or more values express every rule is known ([Cohen, Jeavons and Živný, Theorem 25](https://repository.royalholloway.ac.uk/items/e6c5aeca-b5f7-6ecb-07a3-e11350f69a19/7/cjz08tcs_preprint.pdf)). Our construction also keeps hidden poses connected and every move available. The words bar, stud, setting, rule and exact are those of [two fit, three never do](two_fit.md#bars-studs-and-exact-machines).

## Two positions, greedy play

**Theorem.** Let every bar have two positions. If a goal pose can be reached from a start pose, the shortest play moves exactly the bars whose positions differ, once each. Any legal move that brings a bar to its goal position is the beginning of such a play. If no such move exists before the goal, the goal cannot be reached.

**Proof.** The majority of three legal poses, taken bar by bar, is legal. Indeed for any two bars some one of the three poses agrees with the majority on both, because each majority excludes at most one pose. Let $s=q_0,q_1,\ldots,q_m=t$ be a play from start to goal. The majorities of $s,q_i,t$ are legal, lead from $s$ to $t$, and change at most one bar at a time. They never move a bar on which $s$ and $t$ agree. So if $s\ne t$, the first change is a legal move of some bar to its goal position. After any such move the goal is still reachable, since moves can be undone, and one bar fewer differs. Repeat. $\square$

So travel of one step cannot make a hard puzzle, no matter how many bars and studs are used. The play can be found in polynomial time.

## Corner contacts, greedy play

Call a contact a *corner* if it forbids exactly the poses in which bar $i$ is at or beyond a position $a$ and bar $j$ is at or beyond a position $b$. For each bar, beyond may mean higher or lower. A stud between two bars with two positions is always a corner.

**Theorem.** Let bars have any number of positions and move one position at a time, and let every contact be a corner. If a goal pose $t$ can be reached from a start pose $s$, the shortest play has exactly $\sum_i|s_i-t_i|$ steps. Any legal step that brings a bar nearer to its goal position is the beginning of such a play. If no such step exists before the goal, the goal cannot be reached.

**Proof.** The median of three legal poses, taken bar by bar, is legal. Suppose it met a corner. Then at least two of the three poses have bar $i$ at or beyond $a$, and at least two have bar $j$ at or beyond $b$. One pose would have both, and it is legal. Now let $s=q_0,\ldots,q_m=t$ be a play. The medians of $s,q_i,t$ are legal and lead from $s$ to $t$. Each step changes at most one bar of the median, by at most one position. Every median lies between $s$ and $t$ on every bar. So if $s\ne t$, the first change is a legal step of some bar toward its goal position. After any such step the goal is still reachable, since steps can be undone, and the sum is smaller by one. Repeat. No play is shorter than the sum. $\square$

**Corollary.** With corner contacts alone, fill every cube whose corners are all legal. Then every connected piece is contractible.

**Proof.** By the theorem, distances inside a piece are sums of differences, and the median of three poses of a piece stays in the piece. So the piece is a median graph. The cube complex of a median graph is CAT(0) and hence contractible ([Bénéteau and coauthors, Section 1](https://arxiv.org/abs/1907.10398)). $\square$

**Corollary.** A finite graph is the pose graph of a connected machine with corner contacts exactly when it is a median graph. The fewest bars for it, with no hidden bar, is its lattice dimension.

**Proof.** One direction is the last proof, and distances there are sums of differences, so the bars embed the graph in a grid with exact distances. Conversely embed a median graph in a grid with exact distances. The median vertex lies on a shortest path between each two of the three vertices, so on every bar its position lies between theirs, and it is the median taken bar by bar. So the set of poses is closed under medians. On finite ordered ranges such a set is cut out by rules that each forbid one corner of two bars (Jeavons, Cohen and Cooper 1998, as used by [Bodirsky and Mamino](https://arxiv.org/abs/1808.10068)). The smallest number of bars is the lattice dimension by definition. [Eppstein, Theorem 2](https://arxiv.org/abs/cs/0402028), computes it in polynomial time. $\square$

For two-position bars the link between median graphs and rules on pairs is classical. This corollary is about contacts only. It gives no layout of the studs in the plane.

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

**Long and narrow.** The question stays PSPACE-complete when the contact graph also has bandwidth below a fixed constant. Constraint logic does by [van der Zanden, Theorem 9](https://arxiv.org/abs/1509.02683), and each edge and each vertex is replaced here by a bounded number of bars.

**Without hidden bars.** Four positions per bar are enough to avoid hidden bars altogether. Use the [lock of three bars](two_fit.md) at each OR vertex. Every edge bar has one or two positions for each direction. The positions in which one of its ends points out serve the lock at the vertex of that end, and while the end points in, the bar is on for that lock. In a given configuration just one end of each bar points out, so the locks do not interfere, and the machine is again exact. The bounds on contacts are the same.

**Long solutions.** There are rules with clauses on three switches whose shortest sequences between two settings are exponentially long in the number of switches, by [Gopalan, Kolaitis, Maneva and Papadimitriou, Theorem 2.10](https://arxiv.org/pdf/cs/0609072). With the machine above they give bar puzzles with three positions per bar and exponentially long shortest plays. An explicit family with an exact length is in [long plays](long_plays.md).

## Reproduce

~~~console
python -B lab/test_pair_gates.py
~~~

The checker tests machines made from random clauses, both translations of random AND/OR graphs with up to four vertices and no loops against a direct list of legal configurations, and the greedy theorems on random machines with two-position bars and with corner contacts. For corner contacts it also collapses the filled cubes of every piece to a point and rebuilds every piece from the corners it avoids. Everything is recomputed from the list of studs.

## Evidence and scope

All theorems are proved here by hand. The hardness of constraint logic and the existence of long sequences are cited. The boundary between two and three values is known in a neighboring model. [Hatanaka, Ito and Zhou, Theorems 1 and 3](https://arxiv.org/pdf/1812.10629) treat conditions on pairs of variables whose value may jump to any other value. With two values the question is easy, and with three it is PSPACE-complete even for bipartite planar graphs. Here a bar has to pass through its middle position, and the number of contacts per bar is bounded. The two-position case is their Theorem 3 and a case of the analysis of two-literal clauses by [Gopalan and coauthors](https://arxiv.org/pdf/cs/0609072), who also show that distance equals the number of differing variables.

The theorem on rules concerns two-position switches. Whether $n$ bars without hidden ones realize every rule on $n$ switches is open from $n=5$ on. A planar contact graph does not by itself give a layout of the bars and their guides in the plane. Nothing has been built or played, and hardness for growing numbers of bars says nothing about a particular small puzzle.
