# Rows to file for fair trick boxes

Files: `proofs/FairBoxes.lean` (needs the shared definitions of hidden boxes in front), `research/observation/fair_boxes.md`, `lab/hidden_box.py`, `lab/test_hidden_box.py`.

## index/theorems.md

```
### fair_box_test
- status: lean
- where: proofs/FairBoxes.lean `fair_iff` `not_sure_iff` `test_iff` `test_right` `never_spoiled`; research/observation/fair_boxes.md; lab/hidden_box.py
- says: A box with hidden parts and traps is fair when some plan surely reaches the goal. It is fair exactly when the sets of starts that look alike lie in the least family closed under "inside the goal" and "some push leaves only members after every answer". A family that keeps the player caught proves failure. For N states 2^N rounds are enough and round n gives the sets from which n pushes suffice. The player can still win after every careless play exactly when no trap can be reached.
- limits: The test is PSPACE-complete, also when everything but traps can be taken back (written). Finite tables without force or chance.
- for: B

### stuck_groups
- status: lean
- where: proofs/FairBoxes.lean `fair_iff_no_stuck` `careful_never_spoils` `windows_iff` `all_or_nothing`; research/observation/fair_boxes.md
- says: Let blocked pushes be felt, the goal be seen and every push except traps and the final win be taken back by one fixed push. Then a box is fair exactly when no set of starts that look alike is stuck, where stuck means that careful pushes give equal answers and do not win. Careful play in any order then never spoils the box. A choice of windows makes the box fair exactly when it helps every stuck set, so the fewest windows are a smallest hitting set. Pairs of states do not decide.
- limits: Without the way back careful play can spoil a fair box. Finding the fewest windows is NP-hard, and n-1 offered windows are always enough for n starts when all together are (written).
- for: B

### drop_with_warning
- status: lean
- where: proofs/FairBoxes.lean `warned` `traps_marked` `half_way`; research/observation/fair_boxes.md
- says: If the look before each push tells whether it is a trap, one list of at most N times D pushes wins from every start when the player leaves out the pushes he is warned of. The same holds when each one-way push can first be made half way, warns there and can be taken back, at two pushes each.
- limits: The exact time for the warning, before the point of no return of the bad case, is written and not in Lean. Solid parts are not built.
- for: B

### traps_compete
- status: lean
- where: proofs/FairBoxes.lean `growth` `trap_competes` `no_compete_no_trap` `no_compete_no_delay` `tries_enough` `tries_needed` `order_run` `list_serves`; research/observation/fair_boxes.md
- says: If finds are never lost and never block a push, a box has no trap and no push makes the rest longer. In general every trap is a wrong choice between two competing pushes on each winning way, so tools that are used up are harmless when each has one use. To find n parts takes exactly 1+2+...+n felt tries in the worst case, and a fixed list works for all such boxes exactly when it contains every order of the parts.
- limits: The win must stay a win. The boxes of finds are antimatroids (`antimatroids` in known.md). With one tool in the hand n-1 changes come on top (written).
- for: B example

### next_push_colours
- status: lean
- where: proofs/FairBoxes.lean `paint_enough` `paint_needed`; research/observation/fair_boxes.md
- says: One colour for each push, seen through one window, makes every box fair at no extra pushes, and some boxes need that many. For N states and M pushes the sharp number is the smaller of M and N-2.
- limits: The form with N and the version with one yes or no window and a dial are written and not in Lean. The goal must be seen.
- for: B bound
```

## index/lean.csv

```
FairBoxes,fair_iff not_sure_iff test_right test_iff never_spoiled warned traps_marked fair_iff_no_stuck careful_never_spoils windows_iff all_or_nothing growth trap_competes no_compete_no_trap tries_enough tries_needed order_run list_serves half_way paint_enough paint_needed,Which boxes with hidden traps can always be won by careful play; a finite test and which windows are needed and how warnings or finds that are never lost make a box fair,HiddenDefs,B
```

## index/known.md

```
### antimatroids
- cite: Korte, Lovasz and Schrader, Greedoids, Springer 1991; definitions at https://en.wikipedia.org/wiki/Antimatroid
- says: Sets built one element at a time, where an element that is once available stays available until taken, are the antimatroids. Feasible sets are closed under union.
- gives: The order of finds in a box where nothing is lost. It does not count tries of a player who does not know the order.
- for: B
- where: research/observation/fair_boxes.md
- read: secondary, definitions only

### lists_with_all_orders
- cite: OEIS A062714, https://oeis.org/A062714; Radomirovic 2012, https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p31/pdf
- says: The shortest list over n symbols that contains every order as a subsequence has length 1, 3, 7, 12, 19, 28, 39 for n up to 7 and at most n^2-7n/3+19/3 rounded up for n above 4 (Corollary 10).
- gives: The price of one fixed list for boxes in which n parts come free in a hidden order.
- for: B word
- where: research/observation/fair_boxes.md
- read: statements

### persistent_systems
- cite: Landweber and Robertson, Properties of conflict-free and persistent Petri nets, Journal of the ACM 25 (1978)
- says: Studies systems of steps in which no step that is possible is switched off by another step.
- gives: The setting of `no_compete_no_trap`. The file proves what it uses.
- for: B
- where: research/observation/fair_boxes.md
- read: citation only

### sensor_choice
- cite: Chatterjee, Chmelik and Topcu, Sensor synthesis for POMDPs with reachability objectives, https://arxiv.org/abs/1710.00675; Yoo and Lafortune, IEEE Transactions on Automatic Control 2002
- says: Choosing the fewest added observations so that a player with bounded memory reaches a goal with probability one is NP-complete (Theorem 1). Choosing sensors for watched machines is NP-complete.
- gives: The general problem of the fewest windows. It does not say which sets of states must be told apart.
- for: B
- where: research/observation/fair_boxes.md
- read: statement of Theorem 1 of the first paper, title of the second

### common_word_of_inverse_automata
- cite: Birget, Margolis, Meakin and Weil, PSPACE-complete problems for subgroups of free groups and inverse finite automata, 2000
- says: Deciding whether several inverse automata accept a common word is PSPACE-complete (Proposition 5.3).
- gives: Testing fairness stays PSPACE-hard when everything but traps can be taken back.
- for: B limit
- where: research/observation/fair_boxes.md
- read: statement
```

## index/dead_ends.md

```
### clues_by_pairs
- tried: Decide whether a box is fair by asking for every two states whether they can be told apart in time.
- why: There are boxes with n starts in which every set of n-1 starts is harmless and all n together are lost.
- where: proofs/FairBoxes.lean `all_or_nothing`; research/observation/fair_boxes.md
- instead: stuck_groups
- for: B

### careful_without_return
- tried: Let the player win by making only pushes that are surely no traps, in any order.
- why: A one-way door between a clue and the place where it is needed is no trap and still spoils the box for the player.
- where: lab/hidden_box.py example `flap`; research/observation/fair_boxes.md
- instead: stuck_groups, where everything but traps can be taken back
- for: B
```

## research/open_questions.md

```
| [How long can a fair box with traps take?](observation/fair_boxes.md) | Without traps one list of N times D pushes is enough. With traps a careful player who feels blocks always wins when no group is stuck (`stuck_groups`), but testing this is PSPACE-complete and the number of pushes has no good bound. | (B cost) Let everything but traps be reversible. Find the largest number of pushes for N states by search for N up to 6 and then a family that reaches it. Then find a simple condition on the traps that brings it down to a polynomial. |
```

## research/families.csv

```
fair_box,Fair trick boxes,observation/fair_boxes.md,The test,control,finite box with hidden parts and traps,push and feel blocks,looks and blocks,reach the goal surely,pushes,lean,fair exactly when no group of starts is stuck if all but traps can be taken back,finite tables without force or chance,hidden_games never_stuck
fair_windows,Fewest windows for a fair box,observation/fair_boxes.md,Which windows make a box fair?,control,finite box with offered windows,push and look,chosen yes or no facts,make the box fair,windows,lean,a choice works exactly when it helps every stuck group,hardness and the n minus one bound are written and not in Lean,fair_box
tool_tries,Parts that help to find parts,observation/fair_boxes.md,Boxes in which finds are never lost,control,set of found parts,try a part,free parts and blocks,find all parts,tries,lean,n(n+1)/2 tries are enough and needed,one tool in the hand adds n minus one changes in a written proof,fair_box
```

## research/README.md, observation table

```
| When does careful play always win a trick box? | [Fair trick boxes](observation/fair_boxes.md) |
```

## index/plain_words.md

Add `fair_box_test stuck_groups` to the line "hidden, secret, blind", `traps_compete drop_with_warning fair_box_test` to the line "dead, end, mistake, trap" and `drop_with_warning` to the line "one-way, oneway, ratchet".

## guides/finding_good_puzzles.md, one line for the table "Check the idea"

```
| Can a careful player always win? | A trap without a warning is bad luck. Let each one-way push feel different half way, before it drops. Test a small box with `python -B lab/hidden_box.py`. |
```
