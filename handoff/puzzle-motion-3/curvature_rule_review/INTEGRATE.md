# How to merge the curvature_rule_review folder

Files to copy.

* `research/curvature_rule.md` replaces `research/universal/curvature_rule.md`. It was made from the version filed in the library and contains every repair and the new section "Seven switches are needed". Its links work from `research/universal/`.
* `research/curvature_rule_review.md` goes to `research/universal/curvature_rule_review.md`.
* `lab/curvature_rule_review.py` and `lab/test_curvature_rule_review.py` go to `lab/`. Standard library only, a few seconds.

No Lean file, so `index/lean.csv` stays as it is.

## (a) Changes for index/theorems.md

Set `- status: reviewed` in `median_machine`, `double_crossing`, `bridge_gates`, `graph_part` and `root_walls`, and add `; research/universal/curvature_rule_review.md` to their `where` lines. `corner_is_curvature` keeps `lean`. Replace these lines:

In `median_machine`

~~~
- says: If a rule has no seven-of-eight corner and every component of its complex is simply connected, n two-position switches and at most one hidden part per switch, with contacts between pairs, realize it exactly and hide no loop. With k components and w_i walls of switch i the full machine has 2n parts and 2n + sum(2w_i + k) positions. Connected rules need a hidden part only for switches with at least two walls. One two-position bar per wall, with one forbidden combination per pair of disjoint walls, gives the complex itself but does not show the switches.
- limits: The track of a hidden part branches when a region has three walls. A version with straight bars only is not worked out in that case. With several components the hidden track has one tree for each. For the allowed settings alone pair contacts on three or more positions express every rule (`pair_expressiveness` in known.md). The gain is that every move and every connected set of hidden poses survives.
~~~

In `double_crossing`

~~~
- limits: Machines that move in steps. No double crossing exists on fewer than seven switches (`seven_least`), and none when no two walls cross in one place and touch in another.
~~~

In `bridge_gates`

~~~
- limits: Seven switches are least for a double crossing (`seven_least`). Whether a rule on five or six switches can hide a loop for another reason is open.
~~~

New entries, after `bridge_gates`:

~~~
### seven_least
- status: written
- where: research/universal/curvature_rule.md; research/universal/curvature_rule_review.md; lab/curvature_rule_review.py
- says: A rule on at most six switches without a seven-of-eight corner never has a double crossing. Whenever a rule has one, it has one between two walls that touch.
- limits: Not read a second time. It excludes this cause of hidden loops on five and six switches and not every cause.
- for: M limit bound
- needs: double_crossing root_walls

### two_places_majority
- status: written
- where: research/universal/curvature_rule.md
- says: An exact machine with pair contacts all of whose parts have two positions exists exactly when the rule is closed under majority. Then the switches alone are such a machine, and each switch has at most one wall in each component.
- limits: The step from majority to pair conditions is the theorem of Baker and Pixley for two values. The second half has not been read a second time.
- for: M limit
~~~

## (c) Changes for research/families.csv

Replace the row `two_gates_least` by the first row. Its search is a special case and stays in the older checker. Add the second row.

~~~csv
seven_least,A double crossing needs seven switches,universal/curvature_rule.md,Seven switches are needed,motion,rules on switches without a corner,change one switch,walls in the universal cover,exclude a double crossing on few switches,number of switches,proof,no rule on at most six switches without a corner has a double crossing and a rule on seven has one,other causes of hidden loops on five and six switches are not excluded,double_crossing bridge_gates
touch_and_cross_five,Walls that touch and cross on five switches,universal/curvature_rule_review.md,Seven switches are needed,control,connected rules on five switches without a corner,change one switch,switch settings,list rules with two walls that touch in one place and cross in another,classes under reordering and reversing,census,exactly 81 classes with 15 to 20 settings,a second search that is not filed found the same classes,double_crossing ring_gate
~~~

In the row `double_crossing` the field `related` can become `idle_loop corner_curvature seven_least`.

## (d) Changes for index/known.md

New entry, after `median_graphs`:

~~~
### contractible_fibers
- cite: Cohen, Simplicial structures and transverse cellularity, Ann. of Math. 85 (1967) 218-245, Theorem 11.1, quoted as Theorem 5.1 in Barmak, On Quillen's Theorem A for posets, https://mate.dm.uba.ar/~jbarmak/thmafinal.pdf
- says: A simplicial map between finite simplicial complexes is a simple homotopy equivalence when the preimage of every point is contractible.
- gives: The last step of median_machine and graph_part. Cubes have to be cut into simplices first, by chains of numbered positions.
- for: M
- where: research/universal/curvature_rule.md
~~~

## (e) Line for the topic table of research/README.md

Replace the row "Is a forbidden corner the only reason for a hidden loop?" by

~~~
| Is a forbidden corner the only reason for a hidden loop? | [Two gates on one bridge](universal/curvature_rule.md) · [Second reading](universal/curvature_rule_review.md) · [Checker](../lab/test_curvature_rule.py) |
| How many switches does a double crossing need? | [Seven](universal/curvature_rule.md#seven-switches-are-needed) · [Checker](../lab/test_curvature_rule_review.py) |
~~~

## (f) Changes for research/open_questions.md

Replace the rows "Hidden loops on five and six switches" and "Is the double crossing the last cause?" by

~~~
| [Hidden loops on five and six switches](universal/curvature_rule.md) | Seven of eight settings on three switches force a hidden loop (`idle_loop`), and so does a double crossing. A double crossing needs seven switches (`seven_least`). On five switches 81 classes of rules without a corner have two walls that touch and cross, and the program of the second reading lists them. | (M limit) For five switches find a machine without hidden loops for each of the 81 classes and for the rules whose complex is special, or find a third cause. |
| [Is the double crossing the last cause?](universal/curvature_rule.md) | Without corner and double crossing no reason for a hidden loop is known. | (M) Characterize the rules with a machine without hidden loops. Read `seven_least` a second time. |
~~~

In the row "One plate, closed manifolds and hidden loops, second reading" take out the words on the second cause of hidden loops (`median_machine`, `double_crossing`, `bridge_gates`), since that reading is done.

## (g) Entry for index/dead_ends.md

~~~
### double_crossing_on_six
- tried: Find a double crossing on five or six switches, for example with one gate on a base with five switches.
- why: The walls between H and zH and those between K and zK cross each other and use four switches besides those of H and K. With six switches they bound a board of nine settings, and seven-of-eight blocks close every way back.
- where: research/universal/curvature_rule.md
- instead: Seven switches, see bridge_gates, or another cause of hidden loops.
- for: M limit
~~~

## Correction to an existing note

In `research/bars/idle_loop.md`, under "Evidence and scope", replace "gives a rule on seven switches and the reason, in a written proof without a second reading. Five and six switches are open." by

> gives a rule on seven switches and the reason. The same reason cannot occur on five or six switches, where the question is open.
