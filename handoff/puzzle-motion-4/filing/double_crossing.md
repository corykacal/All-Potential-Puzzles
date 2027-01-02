# How to merge DoubleCrossing.lean and DoubleCrossingBars.lean

New files: `proofs/DoubleCrossing.lean` and `proofs/DoubleCrossingBars.lean`. The first needs `CurvatureRule.lean`, `Unwind.lean`, `IdleLoop.lean` in front of it, in this order. The second needs `PairGates.lean`, `PairSwitches.lean`, `StepGraphs.lean`, `CurvatureRule.lean`, `Unwind.lean`, `UnwindBars.lean`, `IdleLoop.lean`, `IdleLoopBars.lean`, `DoubleCrossing.lean` in this order, and the check takes about a minute. Merge `INTEGRATE.md` first, since `IdleLoop.lean` and the entry `idle_loop` are used here. There is no new note. The result belongs to `research/universal/curvature_rule.md`, and the changes to that note are in (f).

## What Lean proves and what it does not

* `no_double_crossing` is a statement about walks on settings. Let a machine with rules on one or two parts, with different switches on different parts, be exact for a rule and hide no loop. Let `m` rounds of a closed walk `z` from `s` be of the kind of a walk beside the free switch `x` to `t`, followed by a walk beside the free switch `y` back to `s`. Let both switches be changeable together at `s` and at `t`. Then for every `i ≤ m` also `i` rounds of `z` are of the kind of such a pair of walks, with a turning point at which both switches can be changed together.
* Theorem 4 of the note speaks of walls in a universal cover. It follows with `m = b - a` and `i = -a`. This translation is written in (f) and is not in Lean. Nothing has to be assumed about corners.
* `bridge_hides` and `seven_no_corner` are complete in Lean for the rule on seven switches with 38 settings.
* `bars_exist` joins this with `every_rule`: finitely many straight bars realize that rule exactly, so the statement is not empty. `bars_hide` is the statement for the exactness of `PairGates.lean`.
* Not in Lean: that seven switches are the least number, motion that is not in whole steps, and any claim that corners and double crossings are the only causes.

## (a) index/theorems.md

Replace the entry `double_crossing` by

### double_crossing
- status: lean
- where: proofs/DoubleCrossing.lean `no_double_crossing`; research/universal/curvature_rule.md
- says: Let an exact machine with contacts between pairs hide no loop. If m rounds of a closed walk on the settings can be changed into a walk beside one free switch x followed by a walk beside another free switch y, and both switches can be changed together where the walks meet, at the start and at the turn, then every smaller number of rounds can be changed into such a pair of walks too. So a rule where this fails for some smaller number forces a hidden loop. Any number of hidden parts and circular or branching tracks are allowed.
- limits: Machines that move in whole steps, different switches on different parts. The form with walls in the universal cover (Theorem 4 of the note) follows by a short written translation that is not in Lean. No double crossing exists when no two walls cross in one place and touch in another (written).
- for: M limit
- needs: unwind two_part_roots

Replace the entry `bridge_gates` by

### bridge_gates
- status: lean
- where: proofs/DoubleCrossing.lean `bridge_hides` `seven_no_corner`; proofs/DoubleCrossingBars.lean `bars_hide` `bars_exist`; proofs/CurvatureRule.lean `seven_allowed`; research/universal/curvature_rule.md; lab/test_curvature_rule.py
- says: A rule on seven switches with 38 settings has no seven-of-eight corner, and every exact machine with pair contacts hides a loop. Such machines exist, already with finitely many straight bars. So the corner is not the only cause of hidden loops. The complex of the rule shrinks to a circle, so tests by fundamental groups can miss them.
- limits: Machines that move in whole steps, different switches on different parts. That the complex shrinks to a circle is written, not in Lean. Among rules made from a connected base by adding two gates, each open on a connected set without a loop of the base, seven switches are least for a double crossing of the two gates (complete search, not in Lean). Other rules on five or six switches are open.
- for: M limit example
- needs: double_crossing every_rule

Add before `double_crossing`

### two_part_roots
- status: lean
- where: proofs/DoubleCrossing.lean `root_split`
- says: With rules on one or two parts let n rounds of a list of steps be of the kind of steps at places P followed by steps at places Q. Then every smaller number of rounds, unwound, is up to exchanges also a list of steps at places P followed by steps at places Q.
- limits: P and Q are any sets of pairs of a part and a gap of its track. A statement about lists of steps, legal or not.
- for: M
- needs: unwind

## (b) index/lean.csv

```csv
DoubleCrossing,no_double_crossing bridge_hides seven_no_corner root_split strip_label square_pose,In an exact machine with rules on one or two parts that hides no loop every smaller number of rounds of a closed walk splits beside two free switches when a larger number does; every exact machine for the rule on seven switches with 38 settings hides a loop although no three switches show exactly seven of their eight settings,CurvatureRule Unwind IdleLoop,M limit
DoubleCrossingBars,bars_hide bars_exist,Every exact machine of straight bars with rules between pairs for the rule on seven switches with 38 settings hides a loop and such a machine with finitely many bars exists,PairGates PairSwitches StepGraphs CurvatureRule Unwind UnwindBars IdleLoop IdleLoopBars DoubleCrossing,M limit
```

## (c) research/families.csv

Replace the rows `double_crossing` and `bridge_gates` by

```csv
double_crossing,The double crossing,universal/curvature_rule.md,The double crossing,motion,parts on finite graphs with pairwise rules,step one part,visible switch settings,avoid loops the switches do not show,homotopy classes of plays,lean,two translates of a wall that cross another wall on both sides of one that does not force a hidden loop,machines that move in steps and exact realization and the translation from walls to walks is written,idle_loop corner_curvature
bridge_gates,Two gates on one bridge,universal/curvature_rule.md,The rule on seven switches,motion,board with a bridge and two gates on seven switches,change one switch,switch settings,realize the rule without a hidden loop,38 settings,lean,no corner and still every exact pair machine hides a loop,the circle as complex is written and seven as least number is a search,double_crossing idle_loop
```

## (d) research/open_questions.md

* Row "One plate, closed manifolds and hidden loops, second reading": in the second column replace "(`median_machine`, `double_crossing`, `bridge_gates`)" by "(`median_machine`)", and replace "the second cause of hidden loops" by "rules without loops". In the third column replace ", with the bound on half the bars and with the proof that a double crossing forces a hidden loop" by " and with the bound on half the bars".
* Row "Hidden loops on five and six switches": in the second column write "a double crossing (`bridge_gates`, checked in Lean)". The question stays open.
* Rows "Is the double crossing the last cause?" and "Double crossings in continuous motion": no change. Both stay open.

## (e) index/dead_ends.md

No change.

## (f) research/universal/curvature_rule.md

After the statement of Theorem 4, before "Suppose that an exact machine hides no loop", insert:

> For plays in whole steps the core of this theorem is checked in Lean without the assumption on corners, as `no_double_crossing` in [DoubleCrossing.lean](../../proofs/DoubleCrossing.lean). It is stated with walks. Let $m$ rounds of a closed walk $z$ from $s$ be homotopic to a walk beside the free switch $x$ to $t$ and a walk beside the free switch $y$ back to $s$, and let both switches be changeable together at $s$ and $t$. If the machine hides no loop, the same is true of $i$ rounds for every $i\le m$, with some other turning point.
>
> This gives Theorem 4. Let $x$ and $y$ be the switches of $H$ and $K$. Start at a vertex $\tilde s$ where $H$ and $z^aK$ cross. Walk beside $H$ to a vertex where $H$ and $z^bK$ cross, and then beside $z^bK$ to $z^{b-a}\tilde s$. So $m=b-a$ rounds split in this way. Then $i=-a$ rounds split as well. This gives a walk beside $H$ from $\tilde s$ to a vertex $\tilde r$ and a walk beside one wall of $y$ from $\tilde r$ to $z^{-a}\tilde s$. The wall of $y$ at $z^{-a}\tilde s$ is $z^{-a}z^aK=K$. So $H$ and $K$ cross at $\tilde r$, which is false.
>
> The proof in Lean is short in words. Steps of different parts that do not collide may be exchanged. A shortest play has the form $u\,c\,\bar u$, where $c$ repeated is still shortest. So $n$ rounds become $u\,c^n\,\bar u$, and fewer rounds arise by leaving out letters. If the long list can be sorted into steps beside $x$ and then steps beside $y$, so can the shorter one. The proof below uses walls instead.

In Theorem 7 replace the first sentence of the proof, "The first statement is a finite check, `seven_allowed` in Lean.", by:

> Both statements are checked in Lean, as `seven_no_corner` and `bridge_hides` in [DoubleCrossing.lean](../../proofs/DoubleCrossing.lean). Here is the reason in terms of walls.

In "Evidence and scope" replace "Theorem 1, `cross_fills` and the first statement of Theorem 7 are checked in Lean. The other theorems and propositions are proved here" by:

> Theorem 1 in its form about links, `cross_fills`, Theorem 7 and the form of Theorem 4 with walks are checked in Lean, for machines that move in steps and have different switches on different parts. An exact machine for the rule on seven switches exists, by `bars_exist` in [DoubleCrossingBars.lean](../../proofs/DoubleCrossingBars.lean). Theorem 2, Lemmas 5 and 6, Propositions 3, 8 and 9 and the proof of Theorem 4 with walls are proved here
