# Filing: DirectedPrice

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 30 seconds to compile. Imports: ScalarMeter.

File: `proofs/DirectedPrice.lean`.

## Row for index/lean.csv

```csv
DirectedPrice,least_price classP_formula round_trip Group.least_price four_point_places class_four_point_places D_finer corner_walks_fail price_four_point places_square_no_price places_polygon_no_price filled_relation_no_price one_way_cycle,"Twice the least directed price is the sum of the rates times the least travel plus the difference of the rates times the change of the reading, for any class of walks; for every integer reading spread linearly over a triangulated region without holes the least travel obeys the four-point inequality, and also class by class around a filled loop; so no one reading with any two rates prices a filled square or polygon, and no readings price a one-way cycle",ScalarMeter,A- cost
```

## Changed entry `directed_price` and `one_reading_fails`, new entry `one_reading_lean` for index/theorems.md

The status of the two old entries stays `reviewed`, because they speak of continuous motions. The new entry has the part that Lean checks.

```markdown
### directed_price
- status: reviewed
- where: research/universal/one_dial.md; research/universal/one_dial_review.md; proofs/DirectedPrice.lean `least_price` `classP_formula` `Group.least_price` `price_four_point` `places_polygon_no_price` `one_way_cycle`
- says: A price from one reading with different rates up and down is a symmetric distance plus a potential difference, so directed prices obey the same four-point limit.
- limits: Lean covers chains of straight moves in a triangulated region, not continuous motions.
- for: A- cost

### one_reading_fails
- status: reviewed
- where: research/universal/one_machine.md; research/universal/one_dial.md; research/universal/one_dial_review.md; proofs/ScalarMeter.lean `square_no_meter` `filled_polygon_no_meter` `one_meter_fails`; proofs/DirectedPrice.lean `four_point_places` `class_four_point_places` `D_finer`
- says: On a compact simply connected region the variation of one continuous semialgebraic reading obeys the four-point inequality of a tree. So no single reading gives the exact price of a commuting square or a filled polygon.
- limits: A hole in the region removes the obstruction. Lean covers every reading that is linear on the cells of a triangulated region with integer values at the vertices. Continuous motions and the triangulation of a semialgebraic region are on paper.
- for: A-

### one_reading_lean
- status: lean
- where: proofs/DirectedPrice.lean `least_price` `four_point_places` `class_four_point_places` `D_finer` `places_square_no_price` `places_polygon_no_price` `filled_relation_no_price` `one_way_cycle`; proofs/ScalarMeter.lean; research/universal/one_dial.md
- says: Spread any integer reading on the vertices linearly over a triangulated region. If the region has no holes, the least travel of straight moves obeys the four-point inequality of a tree, and stops at fractional heights do not reduce it. The same holds class by class around any loop that shrinks to a point, whatever holes lie elsewhere. In every class of walks twice the least directed price is the sum of the two rates times the least travel plus the difference of the rates times the change of the reading. So no reading with any two rates gives a filled commuting square or polygon prices in the order of the word distances. No number of readings prices a one-way cycle of three or more states at 1 forward and n-1 for a step back.
- limits: Triangulated regions, straight moves and real-valued readings only. Integer values cover rational ones on a finite region by a change of unit. Continuous motions and readings on a circle are not in Lean.
- for: A- cost
```

## Sentences to change

In research/universal/one_dial_review.md, line 1, replace
"A second written check of the proof, not in Lean."
by
"A second written check of the proof. For triangulated regions and readings that are linear on each cell, [DirectedPrice.lean](../../proofs/DirectedPrice.lean) checks the four-point lemma and Theorem 3, parts 1 to 3."

In research/universal/one_dial.md, after the proof of the lemma "four points", add
"*In Lean.* [DirectedPrice.lean](../../proofs/DirectedPrice.lean) proves the lemma for every triangulated region and every reading that is linear on each cell with integer values at the vertices: `four_point_places` for regions without holes and `class_four_point_places` for one filled loop in any region."

In the same note, after the proof of Theorem 3, add
"*In Lean.* For motions made of straight moves, `least_price` and `classP_formula` are the price formula, `J_difference` is part 2 and `one_way_cycle` is part 3 for real-valued readings. Part 4, with readings on a circle, is not in Lean."

In the header of proofs/ScalarMeter.lean, replace
"That step is not checked here."
by
"DirectedPrice.lean checks that step for integer readings on a triangulated region. The change of unit is not checked."

## Errors or gaps in the note

None found. One caution for finite models: if walks may only follow the edges of a triangulation and the reading may jump along an edge, the four-point inequality is false, even for a filled square (`corner_walks_fail`). Straight moves through the triangles, or a cut along the level sets, are needed.
