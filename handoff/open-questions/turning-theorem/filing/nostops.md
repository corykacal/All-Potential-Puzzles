# Filing note: when stops in between matter at all

Files: research/universal/whole_turn_axes.md, proofs/WholeTurnAxes.lean, lab/whole_turn_axes.py, lab/test_whole_turn_axes.py.

Link the note from research/README.md under universal, next to turning_stops. In index/plain_words.md add `whole_turns_suffice`
and `closed_axes` to the line "turn, twist, rotate, dial, wheel".

## For index/theorems.md

### whole_turns_suffice
- status: lean
- where: proofs/WholeTurnAxes.lean `whole_turns_suffice` `closed_cuts_stay` `closed_iff_cuts_stay` `normal_form`; research/universal/whole_turn_axes.md
- says: Take any solid cut into pieces with regions that turn and may stop at any angle. Call it closed when only whole turns open another turn: if one region turns from the start and a turn of a region that meets it is then open, the first turn took the pieces inside it to pieces. In a closed puzzle, whenever two turns that meet are both open the cuts inside both are where they started, and every position with all cuts in place is reached by whole turns alone in no more moves. If the puzzle is not closed, one partial turn from the start already opens a turn while the cuts have moved.
- limits: Regions that turn at the same moment must not meet. A region inside a region about another axis counts as meeting it, so such puzzles are closed only if all turns of the inner one are whole. A stop that opens a turn need not lead to a new arrangement.
- for: M example

### cube_needs_no_stops
- status: lean
- where: proofs/WholeTurnAxes.lean `cube_needs_no_stops` `keeps_iff_quarter` `cube_closed` `faces_kept` `corners_kept` `edges_fail`; research/universal/whole_turn_axes.md
- says: A ball with the six face cuts of a cube, with neighboring cuts crossing, whose caps turn by any real angle. Every position with all cuts in place that stops at any angle reach is reached by quarter turns in no more moves. Axes of faces and of corners of a cube are kept by every rotation that carries one neighbor to another. For edges the turn with cosine 1/3 carries one neighbor to another and moves a third to no edge axis.
- limits: One cut at each end of the three axes. The corner statement in Lean is about axes, and its passage to a ball is written.
- for: example
- needs: whole_turns_suffice

### closed_axes
- status: written
- where: research/universal/whole_turn_axes.md Theorem 1; lab/whole_turn_axes.py
- says: A ball cut by caps, none inside a cap about another axis, is closed exactly when around each cap the crossing cuts of each kind (same depth, same distance) are evenly spaced all round and all kinds have one number n of cuts. The whole turns are the multiples of 360/n degrees.
- limits: The stop lemma behind it is in turning_stops. Caps inside caps about other axes break it: two stops together can then open a turn that neither opens alone.
- for: example
- needs: whole_turns_suffice

### symmetric_closed_list
- status: written
- where: research/universal/whole_turn_axes.md Theorem 4; lab/whole_turn_axes.py `show`
- says: The closed systems in which every whole turn keeps all cuts and every cap has a whole turn short of a full circle. Cube: face and corner cuts at all depths, edge cuts only if the edge caps do not meet and edge and corner radius add up to at most 90 degrees. Dodecahedron: face cuts at all depths, corner cuts up to radius 35.26 degrees, edge cuts up to 18 with edge and face radius at most 90 together. Tetrahedron: corners and faces at all depths, edges up to 45. Prisms: all depths, unless an end cut and a side cut at right angles to a third cap have one depth and another side cut crosses that cap too.
- limits: No caps inside caps about another axis. Closed systems without full symmetry exist in unlimited number, for example rows of equal caps with half turns whose whole turns generate an infinite group. Theorem 1 tests each of them.
- for: example
- needs: closed_axes

## For index/lean.csv

WholeTurnAxes,whole_turns_suffice closed_cuts_stay closed_iff_cuts_stay normal_form cube_closed keeps_iff_quarter cube_needs_no_stops faces_kept corners_kept edges_fail,Exact condition under which stopping a turn partway never helps in a puzzle with turning regions; a ball with the six face cuts of a cube needs quarter turns only at every real angle; face and corner axes of a cube are kept and edge axes are not,,M example

## For index/known.md

### doctrinaire_words
- cite: Twisty puzzles that jumble, https://twistypuzzles.com/articles/other-twistypuzzlesthatjumble/, with a definition by Bram Cohen; Glossary of hypercubing.xyz, https://hypercubing.xyz/glossary, and its page on grip theory, https://hypercubing.xyz/theory/grip-theory/slightly-wrong/
- says: A puzzle is doctrinaire when every move is always accessible. It jumbles when no finite number of extra cuts makes it so. The turns must permute the places that can be gripped, and an infinite group of turns means jumbling.
- read: secondary
- gives: The words of puzzle designers for puzzles in which cuts always return.
- limits: No proofs. Turns are fixed in advance and stops in between are not decided. With shallow cuts an infinite group does not force jumbling, see the row of caps in research/universal/whole_turn_axes.md.
- use: `closed_axes` is the exact test for stops in between.
- for: example
- where: research/universal/whole_turn_axes.md

The paper of Sun and Zheng, Computational design of twisty joints and puzzles (2015), https://www.cs.columbia.edu/cg/twisty/, could not be opened. Somebody should compare its classification of symmetries with `symmetric_closed_list`.

In the entry jumbling_solids: "Designers find that cuts meeting at more than one angle tend to jumble" is no rule for stops. Face and corner cuts of one cube have several angles and are closed.

## For index/dead_ends.md

### closed_means_finite_group
- tried: Deduce from "only whole turns open another turn" that the whole turns generate a finite group, and list all such puzzles by the finite rotation groups.
- why: Only neighbors matter. Four equal caps in a row on a great circle at steps with cosine 3/5 are closed, and the half turns of the two inner caps generate an infinite group.
- where: research/universal/whole_turn_axes.md, Closed but not symmetric
- instead: Use `closed_axes` cap by cap. The list by groups holds when every whole turn keeps all cuts, for example when any two cuts on different axes cross.
- for: example

### opened_means_new
- tried: Show that a stop that opens another turn always leads to a new arrangement.
- why: Three equal caps about the axes x, y, z of a cube. A quarter turn of one opens another, and everything then has to be taken back. Of 28 positions only the start has all cuts in place.
- where: research/universal/whole_turn_axes.md; lab/whole_turn_axes.py `three_caps`
- instead: `closed_iff_cuts_stay` says what is true: the turn opens while the cuts have moved.
- for: example

## For research/open_questions.md

| [Stops that lead to new arrangements](universal/whole_turn_axes.md) | It is settled when a stop in between opens another turn: exactly when the crossing cuts around some axis are not evenly spaced in equal numbers. All symmetric puzzles without such stops are listed. | (example) Decide when such a stop also leads to a new arrangement with all cuts in place. Start with three to six equal caps and the program stop_lists. |
| [Caps inside caps](universal/whole_turn_axes.md) | A cap inside a cap about another axis can be left at any angle and carried away. Two stops together can open a turn that neither opens alone. | (example) Find a finite test for such puzzles. First treat one small cap inside one large one, with two angles as unknowns. |

Opened in the note and smaller: is every closed system with at least three whole turns at every cap symmetric?
