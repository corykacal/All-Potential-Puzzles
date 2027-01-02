# Entries for riding pieces

| From | To |
| --- | --- |
| `research/riding_pieces.md` | `research/bars/riding_pieces.md` |
| `lab/riding_pieces.py`, `lab/test_riding_pieces.py` | `lab/` |
| `proofs/RidingPieces.lean` | `proofs/RidingPieces.lean` |

Check the Lean file with `PairGates.lean`, `HiddenThirds.lean`, `ArrowChain.lean`, `HiddenTeams.lean` and `OneKey.lean` in front, in this order. Together they take about 65 seconds, of which this file needs about 6. All links in the note are written for its final place.

## (a) index/theorems.md

Add after `two_thirds_hidden`. In `two_thirds_hidden`, replace the last sentence of the limits, "A hidden piece carried by a switch is not covered.", by "Hidden pieces that ride across on switches or on each other need fewer, see `riding_pieces`."

### riding_pieces
- status: lean
- where: proofs/RidingPieces.lean `least_riders` `least_upon` `least_stacked` `two_fifths` `two_pieces` `trio_exact` `crew_exact` `chart_exact` `hands_exact`; research/bars/riding_pieces.md; lab/riding_pieces.py
- says: Plain switches with two places shall show everything except "all off", and hidden pieces may ride across on other parts, so that a rule sees the place of a piece and of its carriers. If they ride on switches, the least number of hidden pieces is one for three switches and 2k/5, rounded up, for k at least 4. If they ride on each other but not on switches, it is two for three and four switches and three for every larger number. With both it is 1, 2, 2 for k = 3, 4, 5 and three for every k from 6 on. Three pieces that serve every k are a base with two places and two riders on it with k places each.
- limits: Pieces are counted, not travel. Few pieces need long travel or many layers, since k is at most the number of pieces plus the number of room places of all pieces (written). Steps move one piece by one place. Switches have exactly two places and tracks are straight.
- for: M O bound
- needs: two_thirds_hidden one_key

### riding_along
- status: lean
- where: proofs/RidingPieces.lean `least_along`; research/bars/riding_pieces.md
- says: If every rule sees only places in the room, as when all riders move in the direction of their carriers, the least number of hidden pieces for "not all off" on k at least 3 plain switches is 2k/3, rounded up, as on fixed rails. Steps may shift any number of hidden pieces at once, each by at most one place.
- limits: Strokes that carry a piece over several room places are covered by the written proof in the note only.
- for: M O bound
- needs: two_thirds_hidden

### rider_per_clause
- status: written
- where: research/bars/riding_pieces.md; lab/test_riding_pieces.py
- says: Every rule on plain switches given by clauses of at most three literals has an exact machine with one rider of two places for each clause of three. No two riders meet, and reading the switches is a homotopy equivalence from the legal poses to the cubical space of allowed settings. For "not all off" the least number of riders on switches, and the machines with two and three pieces on each other, have contractible spaces of poses, so they have no idle loop.
- limits: Logic of places only. The ranks were compared by program on 60 random lists of clauses. Hidden moves are free.
- for: M
- needs: riding_pieces quillen_fibre

### riding_blocks
- status: written
- where: research/bars/riding_pieces.md; lab/riding_pieces.py
- says: The lock for three switches with one rider is a closed housing with four sliding blocks of unit cubes, given by coordinates. Groups of blocks moved by whole cubes reach exactly the 12 legal poses, and each other combination overlaps in a full cube. For every k the machine with three hidden pieces is a closed housing with k forks, a plate and two hanging riders. While the blocks slide in their guides, the spaces of all positions shrink to a point in both. Each housing falls into three layers by two level cuts, and all parts drop in from above.
- limits: The reach of the blocks is a complete program check for the lock of three and for two hands with k = 3 and 4. For other k it is a written proof. Walls between the forks keep the rule but add (k-1)^2 independent idle loops. Blocks do not turn. With `grid_motion`, cubes of 4 mm allow gaps of 0.35 mm on each face of a moving block for the lock of three. Nothing has been printed, and how a player moves hidden blocks is not treated.
- for: M T
- needs: riding_pieces grid_motion

## (b) index/lean.csv

~~~csv
RidingPieces,least_riders least_upon least_stacked least_along,"For at least one of k plain switches is on the least number of hidden pieces is 1 for three switches and two fifths of k rounded up from four on if they ride across on switches, 2 up to four switches and 3 from five on if they ride only on each other, 1 2 2 and then 3 from six on with both, and two thirds of k rounded up if they ride along their carriers",PairGates HiddenThirds ArrowChain HiddenTeams OneKey,M O bound
~~~

## (c) research/families.csv

~~~csv
riding_pieces,Hidden pieces that ride on switches or on each other,bars/riding_pieces.md,Riding on switches,motion,k two-position switches and hidden pieces on carriers,slide one piece with everything on it,switch settings,allow every setting except all off,number of hidden pieces,lean,one for three switches and two fifths of k from four on and never more than three when pieces ride on each other,steps of one place and straight tracks with travel not counted,hidden_two_thirds plain_switches hidden_lean
riding_along,Riding along the carrier gains nothing,bars/riding_pieces.md,Along the carrier nothing is gained,motion,k two-position switches and hidden pieces that move in the direction of their carriers,slide one piece with everything on it,switch settings,allow every setting except all off,number of hidden pieces,lean,two thirds of k rounded up as on fixed rails,strokes over several room places rest on the written proof,riding_pieces hidden_two_thirds
rider_clauses,One rider for each clause of three,bars/riding_pieces.md,No idle loop,motion,two-position switches with one rider per clause,slide one piece with everything on it,switch settings,realize a rule exactly without a hidden loop,number of riders,proof,reading the switches is a homotopy equivalence for every list of clauses with at most three literals,hidden moves are free and no layout is given,riding_pieces idle_loop triangle_plate
riding_blocks,A closed box with three hidden blocks for every number of switches,bars/riding_pieces.md,Two hands as blocks,motion,housing with forks and a plate and two riders made of unit cubes,slide groups of blocks by whole cubes,switch settings,allow every setting except all off,hidden blocks,proof,the blocks stand exactly at the legal poses for every k and the lock for three switches needs one hidden block,program floods cover three switches with one rider and two hands with three and four switches and nothing was printed,riding_pieces crossbar
~~~

## (d) index/known.md

In `conditional_locking` replace three lines.

- read: The section on tappet locking. It calls the part "the movable piece" and counts nothing.
- gives: The lock for three switches with one rider, up to naming. With lever 2 normal the movable piece comes between the tappets of levers 1 and 3, and with lever 2 reversed both are free. No limit is proved.
- use: The smallest machine of `riding_pieces`.

The line `where` gets research/bars/riding_pieces.md added.

## (e) research/README.md, topic table

~~~
| How many hidden parts are needed if they may ride on the switches or on each other? | [Hidden pieces that ride](bars/riding_pieces.md) · [Lean](../proofs/RidingPieces.lean) · [Checker](../lab/test_riding_pieces.py) |
~~~

## (f) research/open_questions.md

Remove the row "A hidden piece carried by a switch". It is answered by `riding_pieces` and `riding_blocks`. Add this row.

~~~
| [Few hidden pieces with short travel](bars/riding_pieces.md) | Three hidden pieces serve any number k of plain switches, but two of them then have k places. With at most p places on each piece and at most d hidden layers at least k/(p^d + 1) pieces are needed. The rules between two riders in the machine with 2k/5 pieces see both carriers and have no layout in space. | (M bound) Find the least number of pieces with three places each on each other, first for k = 6 and 7. Then lay out the machine for five switches with two riders as blocks. |
~~~

## (g) index/dead_ends.md

In `one_hidden_bar` replace "A hidden piece carried by a switch is not covered." by "One piece that rides across on the middle switch does serve three." and add `riding_pieces` to its line `instead`. In `no_idle_loops_by_pairs` add "or one rider per clause (`rider_per_clause`)" to the line `instead`.

### riders_along_carriers
- tried: Save hidden bars by letting them ride on a switch in the direction in which the switch moves.
- why: A contact then sees only the sum of the two places. In room places all rules are rules for pairs, and two thirds of k pieces are needed as before.
- where: proofs/RidingPieces.lean `least_along`; research/bars/riding_pieces.md
- instead: riding_pieces, with riders that move across their carriers.
- for: M

## Other notes to correct

* `research/bars/hidden_two_thirds.md`, section Scope. Replace "and a hidden piece carried by a switch is not covered" by "and [hidden pieces that ride across on switches or on each other](riding_pieces.md) need fewer".
* `research/bars/idle_loop.md`, end of the section on cams. After "or three parts must object at once." add "[One rider per clause](riding_pieces.md#no-idle-loop) is another way."
* `proofs/PairGates.lean` and `proofs/HiddenTeams.lean` need no change.
