# How to merge the curvature_rule folder

Files to copy. Nothing existing is replaced.

* `research/curvature_rule.md`, best placed beside `idle_loop.md` and `guide_limit.md` in `research/universal/`. Its links to `idle_loop.md` and `guide_limit.md` assume the same folder, and its link to the Lean file is `../proofs/CurvatureRule.lean`. `python -B lab/index.py --relink` mends them after a move.
* `lab/curvature_rule.py` (constructor) and `lab/test_curvature_rule.py` (checker, 11 tests, about one second). Standard library only.
* `proofs/CurvatureRule.lean` (Lean 4.12 core, no imports, about four seconds, standard axioms only).

The paths below use `research/universal/`. Change them if the note goes elsewhere.

Merge the pair_gates rows for `research/families.csv` first, because the rows below name `idle_loop` and `two_fit`. With the entries below in place, `lab/index.py --check` and `lab/open_questions.py --check` pass. `lab/catalog.py --check` then misses only those two rows.

## (a) Entries for index/theorems.md

Suggested place: after `idle_loop`.

~~~
### corner_is_curvature
- status: lean
- where: proofs/CurvatureRule.lean `flag_iff_no_corner` `cross_fills`; research/universal/curvature_rule.md
- says: The cubical complex of a rule on switches has flag links, so it is nonpositively curved, exactly when no three switches show exactly seven of their eight settings while all others are held fixed. Then two walls that run side by side along connected settings cross on the whole stretch or on no part of it.
- limits: Lean proves the statement about links. That flag links mean nonpositive curvature is Gromov's theorem and is cited.
- for: M

### median_machine
- status: written
- where: research/universal/curvature_rule.md; lab/curvature_rule.py
- says: If a rule has no seven-of-eight corner and every component of its complex is simply connected, n two-position switches and at most one hidden part per switch, with contacts between pairs, realize it exactly and hide no loop. With k components and w_i walls of switch i the full machine has 2n parts and 2n + sum(2w_i + k) positions. Connected rules need a hidden part only for switches with at least two walls. One two-position bar per wall, with one forbidden combination per pair of disjoint walls, gives the complex itself but does not show the switches. If every part has two positions, each switch has at most one wall in each component.
- limits: The track of a hidden part branches when a region has three walls. A version with straight bars only is not worked out in that case.
- for: M
- needs: corner_is_curvature half_space_posets median_graphs

### double_crossing
- status: written
- where: research/universal/curvature_rule.md
- says: Let a rule have no seven-of-eight corner. Suppose that in the universal cover of its complex there are walls H and K and a deck transformation z such that z^a K and z^b K cross H for some a < 0 < b, but K does not. Then every exact machine whose parts have one coordinate each and collide only in pairs has a closed play that cannot be shrunk although its reading can. Any number of hidden parts and circular or branching tracks are allowed.
- limits: Machines that move in steps. Not reviewed. No double crossing exists when no two walls cross in one place and touch in another.
- for: M limit
- needs: corner_is_curvature cube_axis

### bridge_gates
- status: written
- where: research/universal/curvature_rule.md; proofs/CurvatureRule.lean `seven_allowed`; lab/test_curvature_rule.py
- says: A rule on seven switches with 38 settings has no seven-of-eight corner, its complex shrinks to a circle, and every exact machine with pair contacts hides a loop. So the corner is not the only cause of hidden loops, and tests by fundamental groups can miss them.
- limits: Among rules made from a connected base by adding two gates, each open on a connected set without a loop of the base, seven switches are least for a double crossing of the two gates (complete search). Other rules on five or six switches are open.
- for: M limit example
- needs: double_crossing

### graph_part
- status: written
- where: research/universal/curvature_rule.md; lab/curvature_rule.py
- says: Give each vertex of a finite graph a cube of the complex of a rule so that for every cube c the vertices whose cube contains c span a tree. Then n two-position switches and one hidden part on this graph realize the rule and hide no loop. A rule on five switches with 15 settings has two walls that cross in one place and touch in another, and one hidden part with seven places on a circle repairs it.
- for: M

### root_walls
- status: written
- where: research/universal/curvature_rule.md
- says: In the universal cover of every machine with pair contacts, and of the complex of every rule without a seven-of-eight corner, a wall that is mapped to itself by a power of a deck transformation z is mapped to itself by z. Hence the loops of such a rule never contain the group of the Klein bottle.
- for: M limit
- needs: cube_axis
~~~

## (b) Row for index/lean.csv

~~~csv
CurvatureRule,flag_iff_no_corner cross_fills seven_allowed,A rule on any type of switches has flag links exactly when no three switches show exactly seven of their eight settings; two switches that can be changed together keep this while each stays free; the rule on seven switches with 38 settings has no such corner,,M limit
~~~

## (c) Rows for research/families.csv

~~~csv
corner_curvature,Seven of eight is curvature,universal/curvature_rule.md,The corner is curvature,control,any set of allowed settings of switches,change one switch,switch settings,recognize nonpositive curvature,three switches at a time,lean,all links are flag exactly when no three switches show seven of eight settings,the link criterion of Gromov is cited,idle_loop
median_machine,One hidden part per switch,universal/curvature_rule.md,Rules without loops,motion,n two-position switches and hidden parts on trees with pair contacts,move one part by one position,switch settings,realize a rule exactly without a hidden loop,parts and positions,proof,every rule with a simply connected complex and without a corner has such a machine with 2n plus the sum of 2w_i+k positions,tracks may branch and nothing built,corner_curvature idle_loop two_fit
wall_bars,One bar for each wall,universal/curvature_rule.md,One bar for each wall,motion,two-position bars with pair contacts,move one bar,side of every wall,realize the complex of a rule without loops,forbidden pairs of positions,proof,one bar per wall and one forbidden combination per pair of disjoint walls give exactly the complex,a switch with two or more walls needs a further part with at least three positions,median_machine
double_crossing,The double crossing,universal/curvature_rule.md,The double crossing,motion,parts on finite graphs with pairwise rules,step one part,visible switch settings,avoid loops the switches do not show,homotopy classes of plays,proof,two translates of a wall that cross another wall on both sides of one that does not force a hidden loop,machines that move in steps and exact realization,idle_loop corner_curvature
bridge_gates,Two gates on one bridge,universal/curvature_rule.md,The rule on seven switches,motion,board with a bridge and two gates on seven switches,change one switch,switch settings,realize the rule without a hidden loop,38 settings,proof,no corner and a circle as complex and still every exact pair machine hides a loop,the corner test is in Lean and the cover is checked by program,double_crossing idle_loop
two_gates_least,Two gates need five base switches,universal/curvature_rule.md,The rule on seven switches,control,connected base rule with two added gates,change one switch,switch settings,find a double crossing of the gates,number of switches,census,none exists over any base on four switches and one exists over a base on five,each gate is open on a connected set without a loop of the base,bridge_gates
ring_gate,Seven squares in a ring,universal/curvature_rule.md,Walls that cross and touch,motion,five two-position switches and one hidden part on a circle,move one part by one position,switch settings,repair two walls that cross and touch,hidden positions,proof,a rule with 15 settings is realized without a hidden loop by seven hidden places,one example of a general criterion and no claim of fewest places,double_crossing
root_walls,Powers fix no new walls,universal/curvature_rule.md,Klein bottles do not help,motion,universal covers of rules and pair machines,step one part,walls and their labels,exclude loop groups,powers of a loop,proof,a wall kept by a power of a loop is kept by the loop and so no rule without a corner contains a Klein bottle group,walls are labeled by parts or switches,double_crossing guide_limit
~~~

## (d) Entries for index/known.md

~~~
### special_cubes
- cite: Haglund and Wise, Special cube complexes, https://www.imo.universite-paris-saclay.fr/~frederic.haglund/special(corrected).pdf
- says: If the walls of a nonpositively curved cube complex have two sides, never cross or touch themselves, and never cross each other in one place and touch in another, the loop group embeds in a right-angled Artin group.
- gives: The poses of every machine with pair contacts form such a complex. So a rule whose loop group does not embed needs a hidden loop. The converse fails for bridge_gates. Whether every special rule has a machine without hidden loops is open.
- for: M limit
- where: research/universal/curvature_rule.md

### cube_axis
- cite: Haglund, Isometries of CAT(0) cube complexes are semi-simple, https://arxiv.org/abs/0705.3386
- says: A symmetry of a CAT(0) cube complex none of whose powers exchanges the two sides of a wall fixes a vertex or moves an infinite shortest edge path along itself.
- gives: The axis used in double_crossing and root_walls.
- for: M limit
- where: research/universal/curvature_rule.md

### half_space_posets
- cite: Ardila, Owen, Sullivant, Geodesics in CAT(0) cubical complexes, https://arxiv.org/abs/1101.2428
- says: CAT(0) cube complexes with a chosen corner are the same as partial orders with inconsistent pairs. The elements are the walls.
- gives: One two-position bar per wall for rules without corner and loop. The switches are not visible on these bars, see median_machine.
- for: M
- where: research/universal/curvature_rule.md

### median_graphs
- cite: Theorem of Chepoi and Roller, quoted as Theorem 3 in https://arxiv.org/abs/2310.04223
- says: The graphs in which any three vertices have exactly one median are the edge graphs of CAT(0) cube complexes.
- gives: A direct test for the rules served by median_machine.
- for: M
- where: research/universal/curvature_rule.md

### artin_surfaces
- cite: Crisp and Wiest, Embeddings of graph braid and surface groups in right-angled Artin groups and braid groups, https://arxiv.org/abs/math/0303217
- says: Closed surface groups embed in right-angled Artin groups except those of the projective plane, the Klein bottle and the nonorientable surface of genus three. Theorem 1 states the link criterion for cube complexes.
- gives: Shapes that no machine with one coordinate per part can have. The Klein bottle does not occur in a rule without a corner, see root_walls.
- for: M limit
- where: research/universal/guide_limit.md; research/universal/curvature_rule.md
~~~

## (e) Lines for the topic table of research/README.md

Suggested place: after the row that links `guide_limit.md`.

~~~
| Is a forbidden corner the only reason for a hidden loop? | [Two gates on one bridge](universal/curvature_rule.md) · [Checker](../lab/test_curvature_rule.py) |
| Which rules can be built with one hidden part per switch and no hidden loop? | [Rules without loops](universal/curvature_rule.md#rules-without-loops) · [Constructor](../lab/curvature_rule.py) |
~~~

## (f) Changes for research/open_questions.md

The row "Rules without idle loops", if it was added from the pair_gates folder, is answered and can be replaced by the first row below. Suggested place: "Universal theorem".

~~~
| [Hidden loops on five and six switches](universal/curvature_rule.md) | Seven of eight settings on three switches force a hidden loop (`idle_loop`). This is the only cause through four switches and for rules whose complex has no loop (`median_machine`). A rule on seven switches has a second cause, a double crossing (`bridge_gates`). | (M limit) Find a double crossing on five or six switches or exclude it. Start with one gate on a base with four or five switches, where the second wall belongs to a switch of the base. |
| [Machines for special rules](universal/curvature_rule.md) | If no two walls of a rule cross in one place and touch in another, it has no double crossing. Some rules with such walls can be repaired by one hidden part (`graph_part`). | (M) Give every family of pairwise disjoint walls one hidden part and test whether the reading map is a homotopy equivalence, or find a special rule without a machine. |
| [Is the double crossing the last cause?](universal/curvature_rule.md) | Without corner and double crossing no reason for a hidden loop is known. | (M) Characterize the rules with a machine without hidden loops. First list the rules on five switches whose walls cross and touch and look for a hidden part for each. |
| [Double crossings in continuous motion](universal/curvature_rule.md) | `double_crossing` is proved for machines that move in steps. `idle_loop` holds for continuous motion too. | (M T) Replace a continuous machine by a finite pair complex that still shows every allowed change and keeps the poses over one setting connected, as in the factoring step of the guide theorem. |
~~~

## (g) Entries for index/dead_ends.md

~~~
### corner_as_only_cause
- tried: Treat the seven-of-eight corner as the only cause of hidden loops in machines with pair contacts.
- why: It is the only cause through four switches and for rules without loops, but a rule on seven switches without a corner still forces a hidden loop.
- where: research/universal/curvature_rule.md
- instead: Test for a double crossing as well, see double_crossing and bridge_gates.
- for: M limit

### klein_bottle_rule
- tried: Find a rule without a seven-of-eight corner whose loops contain the group of the Klein bottle, which embeds in no right-angled Artin group.
- why: A wall kept by a power of a loop is kept by the loop itself, because every wall belongs to one switch. This excludes the group.
- where: research/universal/curvature_rule.md
- instead: double_crossing, which needs no property of the group.
- for: M limit

### group_test_enough
- tried: Decide from the loop group of a rule whether a machine without hidden loops exists.
- why: The loops of bridge_gates form the integers, and still every exact machine with pair contacts hides a loop.
- where: research/universal/curvature_rule.md
- instead: Look at the walls in the universal cover.
- for: M limit

### crossing_and_touching
- tried: Show that two walls that cross in one place and touch in another force a hidden loop.
- why: A rule on five switches with 15 settings has such walls, and one hidden part with seven places on a circle repairs it.
- where: research/universal/curvature_rule.md
- instead: double_crossing asks for crossings on both sides of a translate that only touches.
- for: M

### wall_graphs_with_loops
- tried: Use the hidden parts of median_machine, one on the graph of regions and walls of each switch, for a rule whose complex has a loop.
- why: Places can meet in pairs without a common point. For the three-switch rule that forbids 000 and 111 the machine gets isolated poses that show 000 and 111.
- where: research/universal/curvature_rule.md; lab/curvature_rule.py
- instead: graph_part for single rules. A general construction is open.
- for: M
~~~

## Correction to an existing note

In `idle_loop.md`, under "Evidence and scope", the sentence "Whether every rule without a Borromean corner has a machine without idle loops is open for five or more switches." can become

> Not every rule without a Borromean corner has a machine without idle loops. [Two gates on one bridge](curvature_rule.md) gives a rule on seven switches and the reason. Five and six switches are open.

The next sentence there says that no rule is known that fails only the test by fundamental groups. This is still so.
