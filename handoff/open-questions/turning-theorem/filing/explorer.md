# Filing note: the complete list of stops

Files: `proofs/StopLists.lean` (alone, `lean proofs/StopLists.lean`, about two seconds), `research/universal/stop_lists.md`, `lab/stop_lists.py`, `lab/test_stop_lists.py` (about 20 seconds, with the argument `all` about 35).

State: complete. Lean: the list loses nothing. Written: the list is finite, which stops can be dropped. Computed: all counts. Numeric: that the fixed stops are enough for the two solid puzzles.

## For index/theorems.md

### stop_list_complete
- status: lean
- where: proofs/StopLists.lean `stop_list_complete` `every_position` `turns_together` `quiet_step`; research/universal/stop_lists.md; lab/stop_lists.py; lab/test_stop_lists.py
- says: A twisty puzzle with partial turns is a graph. Let a turn stop only at a match, an angle at which the pieces it holds leave the cut of some turn free that they could block. Every play of n turns by any angles whose end has all open turns at matches can be replaced by at most n turns that stop at matches only. Any other position is a listed one in which some open turns with caps that do not meet were turned further. Holds for pieces of any outline and any rigid turns, on a ball, for solids that stick out and for flat discs.
- limits: Turns either have caps that do not meet or count as able to block each other. That only finitely many angles can be matches is `turning_stops`. That a motion in time is a play is written. It is not enough to stop where another turn is open at once: that rule loses 78,528 of 118,401 branching shapes of the Helicopter Cube.
- for: M limit

### stop_list_finite
- status: written
- where: research/universal/stop_lists.md; lab/stop_lists.py
- says: On a ball with cone-shaped cuts, where any two cuts cross or have caps that do not overlap, the list of positions at matches is finite. With N pieces of at most c corners, m turns and M the larger of c and m(m-1) it has at most (N+1)^(N-1) (8cM+1)^N positions. Positions in which two crossing turns are open cannot be dropped from any such list. All others can if caps that do not meet may turn in one move.
- limits: The bound is crude. Small caps inside a larger one on another axis give endless families of shapes. For solids whose pieces stick out finiteness is known only by the finished search.
- for: M limit
- needs: stop_list_complete finite_motion_map

### jumbling_counts
- status: computed
- where: research/universal/stop_lists.md; lab/stop_lists.py; lab/test_stop_lists.py
- says: Exact searches give the published 14,098 shapes of the Helicopter Cube (28,055 with mirror pairs twice, 654,117 in all orientations) and 1,847, 3,671, 495 and 967 for the Jumble Prism, with the same symmetry classes, when a free turn may stop at every fixed stop of its axis. Only 5,547 and 1,280 shapes are needed, and no needed shape gets farther from the start. Three equal caps have a list of 16 or 13 shapes at every spacing and depth tried. On the Helicopter Cube a swap of two pairs of face pieces takes 8 half turns or 7 turns with stops, and another such swap takes 6 turns with stops and is impossible with half turns.
- limits: That no useful angle is missed where pieces stick out is a numeric check. The cuts of the Helicopter Cube on a ball have more than five million shapes and were not finished.
- for: example
- needs: stop_list_complete

## For index/lean.csv

StopLists,stop_list_complete every_position turns_together quiet_step,Any play of n partial turns of a twisty puzzle can be replaced by at most n turns that stop only where the turned pieces leave the cut of some other turn free; every other position is a listed one with some turns with separate caps turned further; such turns can be made in any order; between branching positions the same turns stay open; pieces of any outline and any rigid turns; that finitely many angles can matter and that the list is finite are written only,,M limit

## For research/families.csv

stop_lists,Lists of stops,universal/stop_lists.md,Nothing is lost between the stops,motion,breadth-first search over angles at which held pieces clear another cut,turn a cap by any angle,which places are filled,any listed position,single turns,lean,every play with partial turns is a play on the list with no more turns,finiteness is written and counts are computed,turning_stops discrete_turns

## For index/known.md

### jumble_shape_counts
- cite: M. Galla, shape counts for the Helicopter Cube, given by J. Scherphuis, https://www.jaapsch.net/puzzles/helicopter.htm, and Jumble Prism: Shape Space Exploration and Puzzle Analysis, 2021, https://www.twistypuzzles.com/cgi-bin/link.cgi?link=4907
- says: The Helicopter Cube has 14,098 shapes, 28,055 with mirror pairs twice, split by symmetry. The Jumble Prism has 1,847 and 3,671, of which 495 and 967 have at least two free turns, the farthest 21 turns away. Each axis of the Jumble Prism has five stops with cosines 1, 1/8 and -3/4.
- read: pages in summary. The forum post with the first analysis was not readable
- gives: Numbers to test a program against. All of them agree with lab/stop_lists.py.
- limits: No proof that the stops are all that matter. The lists hold stops that free nothing.
- use: Compare any new counting program with the table by symmetry.
- for: example
- where: research/universal/stop_lists.md

The entry `jumbling_solids` can point to these counts and to `turning_stops`.

## For index/dead_ends.md

### stop_only_when_open
- tried: List the positions of a jumbling puzzle by stopping a turn only where another turn that crosses it is open right away.
- why: A cut can reach into two caps that do not meet. Both must be turned before it is free, and after the first nothing has opened yet. On the Helicopter Cube this rule loses 78,528 of 118,401 branching shapes and finds 5,880 others too late.
- where: research/universal/stop_lists.md; lab/test_stop_lists.py `test_simple_rule_misses`
- instead: Stop wherever the held pieces leave another cut free (`stop_list_complete`).
- for: M

### ball_for_a_solid
- tried: Count the shapes of the Helicopter Cube with the same cuts on a ball.
- why: On the cube turned corners stick out and block turns at right angles. The ball has more than five million shapes, the cube 654,117 in all orientations.
- where: research/universal/stop_lists.md
- instead: Use the solid pieces (`Solid` in lab/stop_lists.py).
- for: example

## For research/open_questions.md

Closes: how to find all in-between stops of a twisty puzzle and whether the list is finite (ball puzzles without nested caps).

| [Lists of stops for nested caps](universal/stop_lists.md) | Without nested caps the list of stops is finite and complete (`stop_list_complete`, `stop_list_finite`). A small cap inside a larger one on another axis gives endless families. | (M) Describe these families by finitely many circles of positions, one angle for each loose circle in the proof of Theorem 2. |
| [Do three equal caps always have the same map?](universal/stop_lists.md) | In 62 cases the list had 16 shapes without a common part and 13 with one, whatever the spacing and depth. | (example) Prove it with Lemma A: the matches are only the angles between the two other axes, and no moved piece can reach a third place. |
