# Filing corner_contacts

| File here | Place in the library |
|---|---|
| `proofs/CornerContacts.lean` | `proofs/CornerContacts.lean`, joined after `PairGates.lean` |
| `lab/corner_contacts.py`, `lab/test_corner_contacts.py` | `lab/` |
| The three texts under (0) | `research/bars/three_positions.md` |

**A correction.** The library says that the hard machines need a contact between two middle positions. This is false. A stud between a middle position and an end position already defeats greedy play, and the PSPACE-hardness survives when every stud has a bar at an end of its track. What is needed is a stud with at least one bar inside its track, and the exact condition is that such a stud is surrounded. Two places say the false sentence: the entry `three_position_hardness` in `index/theorems.md` (replaced below) and, in softer form, the first paragraph of `research/bars/three_positions.md` (replaced below).

## (0) Texts for research/bars/three_positions.md

### First paragraph, replaces the bold paragraph at the top

**If every bar has two positions, a helpful move is never wrong and every bar moves at most once. For any number of positions, a helpful move is never wrong exactly when no stud is surrounded, that is, when the player cannot bring the two bars of a stud to all four sides of it. Then the contacts can be replaced by corners. If bars may have three positions, deciding whether a goal can be reached is PSPACE-complete, even if no stud joins two middle positions.** The hardness remains when every bar touches at most four others, every two bars share at most two studs and the contact graph is planar. Along the way we build every rule on any number of switches from bars that collide only in pairs. That pairwise rules on three or more values express every rule is known ([Cohen, Jeavons and Živný, Theorem 25](https://repository.royalholloway.ac.uk/items/e6c5aeca-b5f7-6ecb-07a3-e11350f69a19/7/cjz08tcs_preprint.pdf)). Our construction also keeps hidden poses connected and every move available. The words bar, stud, setting, rule and exact are those of [two fit, three never do](two_fit.md#bars-studs-and-exact-machines).

### Section "Corner contacts, greedy play", replaces the whole section

## Corner contacts, greedy play

Call a contact a *corner* if it forbids exactly the poses in which bar $i$ is at or beyond a position $a$ and bar $j$ is at or beyond a position $b$. For each bar, beyond may mean higher or lower. A stud at which both bars stand at an end of their tracks is a corner. So with two positions per bar every stud is a corner.

**Theorem 1 (Lean, `median_legal`, `shortest_play`, `helpful_is_safe`, `stuck_means_never`).** Let bars have any number of positions and move one position at a time, and let every contact be a corner.

1. The median of three legal poses, taken bar by bar, is legal.
2. If a goal pose $t$ can be reached from a start pose $s$, the shortest play has exactly $\sum_i|s_i-t_i|$ steps.
3. Any legal step that brings a bar nearer to its goal position is the beginning of a shortest play. If no such step exists before the goal, the goal cannot be reached.

**Proof.** Suppose the median met a corner. Then at least two of the three poses have bar $i$ at or beyond $a$, and at least two have bar $j$ at or beyond $b$. One pose would have both, and it is legal. Now let $s=q_0,\ldots,q_m=t$ be a play. The medians of $s,q_i,t$ are legal and lead from $s$ to $t$. Each step changes at most one bar of the median, by at most one position. Every median lies between $s$ and $t$ on every bar. So if $s\ne t$, the first change is a legal step of some bar toward its goal position. After any such step the goal is still reachable, since steps can be undone, and the sum is smaller by one. Repeat. No play is shorter than the sum. $\square$

So greedy play decides the puzzle (Lean, `solveCorners`, `solveCorners_right`). In each round look once through the bars for a legal step toward the goal. After at most $\sum_i|s_i-t_i|$ rounds there is either a shortest play or a pose where no such step exists, and then there is no play. With $n$ bars this tests at most $n\sum_i|s_i-t_i|$ poses.

**Theorem 2 (Lean, `corner_cut`, `corners_of_closed`).** Let a set of poses be closed under medians and joined by single steps. Every pose outside it, with each bar within the range that the set uses, lies in a corner of two bars that the set avoids. If there are at least two bars, the set is exactly the set of legal poses of a machine with corner contacts only.

**Proof.** Suppose $r$ is in range and every corner of two bars that contains $r$ also contains a pose of the set $K$. We show that $r$ is in $K$. A bar passes every position between two that it takes, so for each bar $i$ some pose of $K$ has position $r_i$. For two bars $i,j$ take $u\in K$ with $u_i=r_i$ and $v\in K$ with $v_j=r_j$. Some $z\in K$ has bar $i$ on the side of $r_i$ opposite to $v_i$ and bar $j$ on the side of $r_j$ opposite to $u_j$. The median of $u,v,z$ agrees with $r$ on both bars. For three or more bars, leave out each of three bars in turn. This gives three poses of $K$, and on every bar at least two of them agree with $r$. So their median agrees with $r$ everywhere. For a pose out of range, some bar $i$ never reaches the side of $r_i$, and this is a corner with any other bar in any position. $\square$

The set has to be joined. One bar that may stand at 0 and at 2 but not at 1 gives a set that is closed under medians, and no corner excludes the 1 alone. That sets closed under medians are described by such pairs is due to Jeavons, Cohen and Cooper (1998), as used by [Bodirsky and Mamino](https://arxiv.org/abs/1808.10068).

### Exactly when greedy play fails

Let $x$ be a position of bar $i$ and $y$ a position of bar $j$. Call the pair *surrounded* if for each of the four choices of a side the player can reach a pose with bar $i$ at $x$ or on the chosen side of it and bar $j$ at $y$ or on the chosen side of it.

**Theorem 3 (Lean, `greedy_iff_open`, `greedy_iff_corners`, `closed_of_never_stuck`).** Take any machine whose contacts concern pairs of bars, with a legal start. The following are equivalent.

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

BOUNDTEXT

### Shapes and graphs

**Corollary.** With corner contacts alone, fill every cube whose corners are all legal. Then every connected piece is contractible.

**Proof.** For three poses of a piece exactly one pose lies on shortest plays between each two of them, and it is their median (Lean, `median_graph`). So the piece is a median graph. The cube complex of a median graph is CAT(0) and hence contractible ([Bénéteau and coauthors, Section 1](https://arxiv.org/abs/1907.10398)). $\square$

**Corollary.** A finite graph is the pose graph of a connected machine with corner contacts exactly when it is a median graph. The fewest bars for it, with no hidden bar, is its lattice dimension.

**Proof.** One direction is the last proof, and distances there are sums of differences, so the bars embed the graph in a grid with exact distances. Conversely embed a median graph in a grid with exact distances. The median vertex lies on a shortest path between each two of the three vertices, so on every bar its position lies between theirs, and it is the median taken bar by bar. So the set of poses is closed under medians and joined by single steps, and Theorem 2 gives the corners. If the grid has one axis only, the graph is a path and needs no contact. The smallest number of bars is the lattice dimension by definition. [Eppstein, Theorem 2](https://arxiv.org/abs/cs/0402028), computes it in polynomial time. $\square$

For two-position bars the link between median graphs and rules on pairs is classical. These corollaries are about contacts only. They give no layout of the studs in the plane.

So the number of positions alone makes nothing hard. The lock for three switches in the next section has a single contact that is not a corner, the one between two middle positions. If a move may take a bar to any position at once, the greedy play is due to [Kimura and Suzuki, Section 3](https://arxiv.org/abs/1911.02786).

### Section "Three positions are hard", new paragraph before "Long and narrow"

**No two middle positions.** The question stays PSPACE-complete when at every stud one of the two bars stands at an end of its track. An OR vertex is *protected* if two of its edges can never both point in. Constraint logic stays PSPACE-complete, also for planar graphs, when every OR vertex is protected, by [Hearn and Demaine, Theorem 11](https://arxiv.org/abs/cs/0205005). Let $x,y,z$ be the ends at such a vertex and let $x$ and $z$ be the two that never both point in. One hidden bar with positions 0, 1, 2 is enough. Let $x$ pointing out collide with 0, $y$ pointing out with 1 and $z$ pointing out with 2. The hidden bar has a legal position exactly when some end points in. Its legal positions have a gap only when $x$ and $z$ point in and $y$ does not, and this never happens. So from every position the hidden bar can move to every other legal one. When an end turns away, some other end points in, and the hidden bar first moves to the position of that end. So every sequence of edge reversals can be played, and every play reads as such a sequence. Every stud has an edge bar on one side, and edge bars have two positions. The bounds on contacts stay, and the hidden bar sits at its vertex, so the contact graph stays planar. $\square$

### Section "Reproduce", add

~~~console
python -B lab/test_corner_contacts.py
~~~

This second checker floods the poses of every contact between two bars with up to 3 and 4 positions, of random machines with three and four bars, and of small constraint graphs with protected OR vertices. It compares greedy play, medians, surrounded studs and corners on every piece.

### Section "Evidence and scope", change

Replace "All theorems are proved here by hand." by "The theorems on corner contacts are checked by [Lean](../../proofs/CornerContacts.lean) where a name is given. The others are proved here by hand." After "the existence of long sequences" add "and the case of protected OR vertices".
