# Filing corner_contacts

| File here | Place in the library |
|---|---|
| `proofs/CornerContacts.lean` | `proofs/`, joined after `PairGates.lean` |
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

**Corollary.** A finite graph is the pose graph of a connected machine with corner contacts exactly when it is a median graph. The fewest bars for it, with no hidden bar, is its lattice dimension.

**Proof.** One direction is the last proof, and distances there are sums of differences, so the bars embed the graph in a grid with exact distances. Conversely embed a median graph in a grid with exact distances. The median vertex lies on a shortest path between each two of the three vertices, so on every bar its position lies between theirs, and it is the median taken bar by bar. So the set of poses is closed under medians and joined by single steps, and Theorem 2 gives the corners. If the grid has one axis only, the graph is a path and needs no contact. The smallest number of bars is the lattice dimension by definition. [Eppstein, Theorem 2](https://arxiv.org/abs/cs/0402028), computes it in polynomial time. $\square$

For two-position bars the link between median graphs and rules on pairs is classical. These corollaries are about contacts only. They give no layout of the studs in the plane.

So the number of positions alone makes nothing hard. The lock for three switches in the next section has a single contact that is not a corner, the one between two middle positions. If a move may take a bar to any position at once, the greedy play is due to [Kimura and Suzuki, Section 3](https://arxiv.org/abs/1911.02786).

### Section "Three positions are hard", new paragraph before "Long and narrow"

**No two middle positions.** The question stays PSPACE-complete when at every stud one of the two bars stands at an end of its track. An OR vertex is *protected* if two of its edges can never both point in. Constraint logic stays PSPACE-complete, also for planar graphs, when every OR vertex is protected, by [Hearn and Demaine, Theorem 11](https://arxiv.org/abs/cs/0205005). Let $x,y,z$ be the ends at such a vertex and let $x$ and $z$ be the two that never both point in. One hidden bar with positions 0, 1, 2 is enough. If two of the ends belong to one edge, nothing is needed, as before. Otherwise let $x$ pointing out collide with 0, $y$ pointing out with 1 and $z$ pointing out with 2. The hidden bar has a legal position exactly when some end points in. Its legal positions have a gap only when $x$ and $z$ point in and $y$ does not, and this never happens. So from every position the hidden bar can move to every other legal one. When an end turns away, some other end points in, and the hidden bar first moves to the position of that end. So every sequence of edge reversals can be played, and every play reads as such a sequence. Every stud has an edge bar on one side, and edge bars have two positions. The bounds on contacts stay, and the hidden bar sits at its vertex, so the contact graph stays planar. $\square$

### Section "Reproduce", add

~~~console
python -B lab/test_corner_contacts.py
~~~

This second checker floods the poses of every contact between two bars with up to 3 and 4 positions, of random machines with three and four bars, and of small constraint graphs with protected OR vertices. It compares greedy play, medians, surrounded studs and corners on every piece.

### Section "Evidence and scope", change

Replace "All theorems are proved here by hand." by "The theorems on corner contacts are checked by [Lean](../../proofs/CornerContacts.lean) where a name is given. The others are proved here by hand." After "the existence of long sequences" add "and the case of protected OR vertices".

## (a) index/theorems.md

Replace the entry `corner_contacts` by the next two, add `few_blocks`, and replace the field "says" of `three_position_hardness`.

### corner_contacts
- status: lean
- where: proofs/CornerContacts.lean `median_legal` `shortest_play` `helpful_is_safe` `stuck_means_never` `solveCorners_right` `corners_of_closed` `median_graph`; research/bars/three_positions.md; lab/corner_contacts.py
- says: If every contact blocks only a corner of two bars' positions, the shortest play between joined poses is the sum of the distances of the bars, and any legal step toward the goal is safe. Greedy play decides reachability in at most that many rounds. Conversely a nonempty set of poses on at least two bars that is closed under bar by bar medians and joined by single steps is the set of legal poses of a machine with corner contacts. The number of bars and positions is free. Every connected piece is a median graph.
- limits: Bars move one position at a time and every step can be undone. Written and not in Lean: with its cubes filled every piece is contractible, GRAPHLIMIT
- for: M limit

### surrounded_stud
- status: lean
- where: proofs/CornerContacts.lean `greedy_iff_open` `greedy_iff_closed` `greedy_iff_corners` `contact_sharp` `trap_needs_middle` `one_stud_traps`; research/bars/three_positions.md#exactly-when-greedy-play-fails
- says: In any machine with contacts between pairs of bars greedy play can get stuck on the way to a reachable goal exactly when some blocked pair of positions is surrounded, that is, each choice of a side of both positions holds a reachable pose. Otherwise the reachable poses are those of a machine with corner contacts. Such a stud has a bar strictly inside its track. The smallest trap has two bars with two and three positions and one stud, and takes four steps where the distances add up to two.
- limits: Contacts of three parts are different. Three switches that may not all stand alike never trap greedy play, and no corners describe them.
- for: M limit

### few_blocks
- status: written
- where: research/bars/three_positions.md#few-studs-beside-the-corners; lab/test_corner_contacts.py
- says: If all contacts are corners except k blocks of consecutive positions, a shortest play has at most 4^k(S+1)-1 steps, where S is the sum of the track lengths, and for fixed k reachability is decided in polynomial time.
- limits: The length bound is tested on random machines with four bars. The best base is unknown.
- for: M cost limit

New text for `three_position_hardness`:

- says: With two positions per bar every helpful move is safe. With three positions, at most four contacts per bar and a planar contact graph of bounded bandwidth, reaching a pose is PSPACE-complete. It stays so for planar contact graphs when every stud has a bar at an end of its track. Hard machines need studs with a bar inside its track (`surrounded_stud`), and more and more of them (`few_blocks`). Hidden straight bars realize every set of legal settings of n switches.

In the entry on bars and places that ends "So do bars of any length when every contact blocks only a corner (`corner_contacts`)" nothing changes.

## (b) index/lean.csv

CornerContacts,median_legal shortest_play helpful_is_safe stuck_means_never solveCorners_right corner_cut corners_of_closed median_graph greedy_iff_open greedy_iff_closed greedy_iff_corners contact_sharp trap_needs_middle one_stud_traps,"With corner contacts distances add up and greedy play decides the puzzle; sets closed under medians are cut out by corners; for any pair rules greedy play can get stuck exactly when a blocked pair is surrounded; two bars and one stud are the smallest trap",PairGates,M limit
GRAPHROW
## (c) research/families.csv

surrounded_stud,Exactly when greedy play fails,bars/three_positions.md,Exactly when greedy play fails,motion,straight bars that collide in pairs,move one bar by one position,all positions,bring every bar to its goal position,steps,proof,greedy play can get stuck exactly when some blocked pair of positions is surrounded by reachable poses,contacts of pairs only and no layout of the studs,three_positions two_fit
few_blocks,Few studs beside the corners,bars/three_positions.md,Few studs beside the corners,motion,corner contacts and k further blocks,move one bar by one position,all positions,reach a given pose,steps,proof,at most 4^k times the sum of the tracks plus one less one and polynomial for fixed k,best base unknown,surrounded_stud three_positions

## (d) index/known.md

Add to `sliding_hardness`:

- also: Theorem 11 there. Constraint logic stays PSPACE-complete, also for planar graphs, when at every OR vertex two of the edges can never both point in. This gives hard bar puzzles without a stud between two middle positions.

Add to `median_contacts`:

- also: The same description for sets joined by single steps is proved directly in proofs/CornerContacts.lean `corner_cut`. For sets that are not joined single positions have to be forbidden as well.

GRAPHKNOWN
## (e) research/README.md

| When can a helpful move be wrong? | [Only when a stud is surrounded](bars/three_positions.md#exactly-when-greedy-play-fails) · [Lean](../proofs/CornerContacts.lean) · [Checker](../lab/corner_contacts.py) |

## (f) research/open_questions.md

In the row "A builder from median graphs to bars" add: The list of corners for a given set of poses is explicit, take all corners that the set avoids (`avoided` in proofs/CornerContacts.lean). Left are a short list and the layout.

New row:

| [Few studs beside the corners](bars/three_positions.md#few-studs-beside-the-corners) | With k blocks beside the corners a shortest play has at most 4^k(S+1)-1 steps (`few_blocks`). The rings with three places need one condition per bar and double their play with each bar. | (M cost) Find the best base. First search for the longest play with one and with two blocks on three and four bars. |

## (g) index/dead_ends.md

### middle_against_middle
- tried: Call a bar puzzle easy when no stud joins two middle positions.
- why: A stud between an end position of one bar and a middle position of another already traps greedy play, and such studs are enough for PSPACE-hardness.
- where: research/bars/three_positions.md#exactly-when-greedy-play-fails; proofs/CornerContacts.lean `one_stud_traps`
- instead: surrounded_stud, the exact test.
- for: M
