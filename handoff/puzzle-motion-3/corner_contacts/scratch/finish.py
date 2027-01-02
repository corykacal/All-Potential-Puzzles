f='/home/user/swarm/corner_contacts/INTEGRATE.md'
s=open(f).read()
bound='''### Few studs beside the corners

A *block* keeps some consecutive positions of one bar from some consecutive positions of another. A single stud is a block. Let $S$ be the sum of the lengths of all tracks, where a track with positions $0,\\ldots,m$ has length $m$.

**Theorem 4.** Let every contact be a corner except for $k$ blocks. If a goal can be reached, then in at most $4^k(S+1)-1$ steps. For fixed $k$ it is decided in polynomial time whether it can be reached.

**Proof.** Let $N$ be the machine with the corners alone. A legal pose avoids each block, so one of the two bars of the block stands before or behind the blocked positions. Choose one of these four conditions for each block. This gives $4^k$ sets of poses, and together they contain all legal poses. Let two poses of one set be joined by a play. By Theorem 1 they are joined in $N$ by a play of at most $S$ steps in which every step brings a bar nearer to its goal. So every bar stays between its two positions, the play stays in the set and it is legal. Hence the first and the last pose of a shortest play in one set are at most $S$ steps apart, and at most $S+1$ of its poses lie in each set. So it has at most $4^k(S+1)$ poses.

For the second part note that both ends of a legal step lie in a common set. Indeed if the moving bar belongs to a block and the other bar of the block stands at blocked positions, then the moving bar is outside the blocked positions before and after the step, and on the same side. So a goal can be reached exactly when a chain of these sets leads from the start to the goal such that every two neighbors in the chain have a common pose in the piece $C$ of the start in $N$. It remains to decide whether $C$ has a pose in a given box, that is, with every bar in a given interval. Finding a legal pose $t$ of $N$ in a box is a question on clauses with two literals of the form "bar $i$ is at or beyond $a$". Play greedily from the start toward $t$ in $N$. If $t$ is reached, the answer is yes. Otherwise play is stuck at a pose $p$. Every bar $i$ that is not at $t_i$ is kept from its next position by a corner with some bar $j$. This bar is not at $t_j$ either, because $t$ is legal, and the corner blocks bar $i$ from there on as long as bar $j$ is at $p_j$ or farther from $t_j$. Follow these bars until one comes twice. None of the bars on this cycle can ever be the first to get nearer. So some bar never gets beyond its position in $p$. Shorten its track accordingly and look for a new $t$. After at most $S+1$ rounds the answer is found. $\\square$

So each stud beside the corners makes a play at most about four times as long. A shortest play of $L$ steps needs at least $\\log_4\\frac{L+1}{S+1}$ of them, and a family of hard puzzles needs more and more of them. The bound is checked on random machines with four bars. We do not know the best base.'''
s=s.replace('BOUNDTEXT',bound)
s=s.replace("**Theorem 2 (Lean, `corner_cut`, `corners_of_closed`).** Let a set of poses be closed under medians and joined by single steps. Every pose outside it","**Theorem 2 (Lean, `corner_cut`, `corners_of_closed`).** Let finitely many bars be given, and let a nonempty set of poses be closed under medians and joined by single steps. Every pose outside it")
s=s.replace("**Theorem 3 (Lean, `greedy_iff_open`, `greedy_iff_corners`, `closed_of_never_stuck`).**","**Theorem 3 (Lean, `greedy_iff_open`, `greedy_iff_closed`, `greedy_iff_corners`).**")
s=s.replace("Let $x$ pointing out collide with 0, $y$ pointing out with 1 and $z$ pointing out with 2.","If two of the ends belong to one edge, nothing is needed, as before. Otherwise let $x$ pointing out collide with 0, $y$ pointing out with 1 and $z$ pointing out with 2.")
s=s.replace("| File here | Place in the library |\n|---|---|\n| `proofs/CornerContacts.lean` | `proofs/CornerContacts.lean`, joined after `PairGates.lean` |","| File here | Place in the library |\n|---|---|\n| `proofs/CornerContacts.lean` | `proofs/`, joined after `PairGates.lean` |")
index='''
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
'''
s=s.rstrip('\n')+'\n'+index
open(f,'w').write(s)
