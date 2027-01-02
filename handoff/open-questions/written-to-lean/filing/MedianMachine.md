# Filing: MedianMachine

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 9 seconds to compile. Imports: CurvatureRule and BranchedTracks (which imports StandIn and StraightBars), so these four have to be compiled first.

File: `proofs/MedianMachine.lean`, 0 warnings. Main theorems: `median_machine`, `median_exact`, `median_contacts`, `median_count`, `median_cubes`, `fewer_parts`, `median_straight`, `median_bars`, `one_combination`, `two_positions`, `two_sides`, `spider_example`.

## Row for index/lean.csv

```csv
MedianMachine,median_machine median_exact median_contacts median_count median_cubes fewer_parts median_straight median_bars one_combination two_positions two_sides spider_example,"A rule without a seven-of-eight corner whose closed walks can all be shrunk has an exact machine with at most one hidden part per switch and contacts between pairs that hides no loop; its size, its poses, the version with straight bars, one bar per wall, and why two positions are not enough",CurvatureRule BranchedTracks StandIn StraightBars,M
```

## Changed entry for index/theorems.md

```markdown
### median_machine
- status: lean
- where: proofs/MedianMachine.lean `median_machine`, `median_exact`, `median_count`, `median_cubes`, `fewer_parts`, `median_straight`, `median_bars`, `one_combination`, `two_positions`; research/universal/curvature_rule.md; lab/curvature_rule.py
- says: If a rule has no seven-of-eight corner and every component of its complex is simply connected, n two-position switches and at most one hidden part per switch, with contacts between pairs, realize it exactly and hide no loop. Two plays deform into each other exactly when the walks that they show do. With k components and w_i walls of switch i the full machine has 2n parts and 2n + sum(2w_i + k) positions, and its legal poses are the cubes of the complex with a corner. Connected rules need a hidden part only for switches with at least two walls. As many straight bars as positions, with at most four places each, do the same. For a connected rule one two-position bar per wall, with one forbidden combination per pair of walls that do not cross, gives the complex itself but does not show the switches. If every part has two positions, the rule is closed under majority and each switch has at most one wall in each component.
- limits: Lean takes simply connected to mean that every closed walk shrinks by cancelling a change and its undo and by swapping two changes across an allowed square. It proves the statement about loops. That reading the switches is a homotopy equivalence, also in higher dimensions, is written and not in Lean. The track of a hidden part branches when a region has three walls. In the version with straight bars a switch is read from several bars. For the allowed settings alone pair contacts on three or more positions express every rule (`pair_expressiveness` in known.md). The gain is that every move and every connected set of hidden poses survives.
- for: M
- needs: corner_is_curvature stand_in_part straight_bars cat0_planning median_graphs
```

The entry `corner_is_curvature` needs no change. If the folder `handoff/puzzle-motion-3/curvature_rule_review` is filed too, use this entry for `median_machine` and not the one given there.

## Sentences to change in research/universal/curvature_rule.md

1. Replace
   "Theorem 1, `cross_fills` and the first statement of Theorem 7 are checked in Lean. The other theorems and propositions are proved here"
   by
   "Theorem 1, `cross_fills` and the first statement of Theorem 7 are checked in [CurvatureRule.lean](../../proofs/CurvatureRule.lean). Theorem 2, the version with fewer parts, the machine with one bar for each wall and Proposition 3 are checked in [MedianMachine.lean](../../proofs/MedianMachine.lean). There a piece counts as simply connected when every closed walk can be shrunk by cancelling and by swapping across allowed squares, and the machine hides no loop in the same sense. That $r$ is a homotopy equivalence is not in Lean. The other theorems and propositions are proved here"
2. Replace
   "**Theorem 2.** Let $R$ have no Borromean corner"
   by
   "**Theorem 2** (`median_machine`, `median_exact`, `median_count`, `median_cubes`). Let $R$ have no Borromean corner"
3. Replace
   "*Fewer parts.* Let $X(R)$ be connected."
   by
   "*Fewer parts* (`fewer_parts`). Let $X(R)$ be connected."
4. Replace
   "needs one hidden part, for switch 3. Its seven positions form a track with three arms."
   by
   "needs one hidden part, for switch 3 (`spider_example`). Its seven positions form a track with three arms."
5. Replace
   "Then the legal poses are the settings in $R$ again, and $|P|=X(R)$. This is the description"
   by
   "Then the legal poses are the settings in $R$ again, and $|P|=X(R)$ (`median_bars`, `one_combination`). This is the description"
6. Replace
   "**Proposition 3.** If all parts"
   by
   "**Proposition 3** (`two_positions`). If all parts"
   In the version of the second reading the proposition begins "**Proposition 3.** An exact machine for $R$ all of whose parts". There Lean covers that closure under majority is needed and that each switch has at most one wall in each piece. It does not cover that closure under majority is enough.
7. Replace
   "For a switch whose tree $T_i$ has a branch, a version of Theorem 2 with straight bars only is not worked out."
   by
   "For a switch whose tree $T_i$ has a branch, straight bars do the same job by [the theorem on branched tracks](branched_tracks.md). There is one bar with at most four places for every position counted in Theorem 2 (`median_straight`)."

## Other places

* `research/families.csv`, rows `median_machine` and `wall_bars`: the field `proof` becomes `lean`.
* `research/open_questions.md`, row "One plate, closed manifolds and hidden loops, second reading": take out `median_machine`.

## A proof without the cited theorems

The note cites facts about CAT(0) cube complexes. Lean proves what is needed from the rule alone, in four steps.

1. Call two words of changes alike when one becomes the other by swapping neighbors across allowed squares. Without a corner this can be tested on the last letters. If two alike words end in different letters, both can be reordered so that they end in these two letters in the two orders. The missing corner is used once, to fill a cube.
2. So every word can be shortened in one way only, up to order, and deforming a walk does not change the result. In a simply connected piece two shortest walks between the same settings differ only in order.
3. A connected set that contains the fourth corner of an allowed square with the other three has a gate for every setting of its piece. Hence it is convex, and such sets that meet in pairs have a common setting. Regions, walls and the sides of walls are of this kind.
4. Over every setting the walls can be left one after the other. This gives exactness and keeps the loops by `Tight.same` in StandIn.lean.

## Errors or gaps in the note

No error. Three remarks.

* Theorem 2 needs at least one allowed setting when there are no switches at all. Lean assumes one allowed setting.
* In "Fewer parts" a switch that never changes has no wall, and its other position must be ruled out. With two or more switches a contact with another switch does it. With a single switch it takes a condition on this one part. The machine in Lean allows conditions on single parts.
* Proposition 3 does not need the whole exactness. It is enough that the legal poses show exactly the settings in $R$.

Not in Lean from this part of the note: the machine without hidden parts, in which a visible part passes through off and on several times, and the homotopy equivalence.
