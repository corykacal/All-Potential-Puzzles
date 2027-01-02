# Filing: puzzles around one shaft

Files: `proofs/CylinderMotion.lean` (prepend `GridMotion.lean`), `research/universal/one_shaft.md`, `lab/one_shaft.py`, `lab/test_one_shaft.py`. Link the note from `research/README.md`.

## For index/theorems.md

### shaft_motion
- status: lean
- where: proofs/CylinderMotion.lean `run_iff_unrolled` `run_iff_clicks` `run_iff_rounded` `search_complete` `printed_iff_clicks` `single_clicks` `clutch_needs_both`; research/universal/one_shaft.md
- says: Parts of any shape made of cells turn about one common axis and slide along it. Continuous motion, with many parts at once and at different speeds, joins two whole arrangements exactly when whole clicks and whole slides of groups join them. A search that keeps turns modulo a full turn and only checks the arrangement after each click is complete and never wrong. The same holds for threads that all climb the same whole number of layers in a full turn, with clicks along the thread. Printed parts reach the same arrangements if one gap for every moving part and one more are less than one click and one layer. On a plain shaft, single parts are enough when all moving arcs together are shorter than a full turn, and at exactly one full turn they are not.
- limits: One axis only. Radii never change. Threads of different leads and threads together with touching level faces are not covered, and there whole clicks can fail (`thread_stops`). Tilt in the gaps, numbers of steps, travel and loops are not covered. Two steps from solids to cells are written in the header and not in Lean.
- needs: grid_motion
- for: M T

### thread_stops
- status: written
- where: research/universal/one_shaft.md; lab/one_shaft.py
- says: On one shaft let the unrolled cross sections be finitely many convex polygons, so any threads, level faces and walls. Up to full turns there are finitely many stops, each fixed by linear equations between touching faces, and every motion between stops is a chain of straight moves between them. With one thread of one layer a click, level faces and at most four parts, the frame included, whole stops are enough. Five such parts can need a stop at half a click. Two threads whose leads differ by k layers a click need stops at 1/k of a click already for two parts. A nut and a bolt show that one part may have to turn while another slides.
- limits: Heights are bounded and one part is fixed. The case of four parts uses a table computed with whole numbers (6 rigid sets of contacts, 192 half stops). The list of stops can be long. Radii never change.
- for: M T limit example

## For index/lean.csv

CylinderMotion,run_iff_clicks search_complete printed_iff_clicks single_clicks clutch_needs_both,"For parts made of cells that turn about one common axis and slide along it, also along threads of one lead, continuous motion joins two whole arrangements exactly when whole clicks and slides of groups join them; a search modulo full turns is complete, small gaps add nothing, and single parts are enough when all moving arcs together are shorter than a full turn",GridMotion,M T

## For index/known.md

### translating_graph_search
- cite: Hopcroft and Wilfong, Reducing multiple object motion planning to graph searching, SIAM Journal on Computing 15 (1986) 768-785, https://doi.org/10.1137/0215055
- says: For plane polygons with sides along two directions that only translate, motion between arrangements in which the objects touch can be searched along the corners and edges of the space of placements. Planning for n rectangles is in PSPACE.
- read: summaries in later papers only, the paper could not be opened
- gives: The idea behind `thread_stops`. Parts on a shaft, threads, other directions of sides and the size of the steps between stops are not treated.
- use: Compare the exact statement before calling `thread_stops` more than a short extension.
- for: M limit
- where: research/universal/one_shaft.md

Add to `hard_squares`: Wawrykow's surfaces are a torus or have more handles, with at most one hole. A cylinder, other shapes and threads are not treated. Cited in research/universal/one_shaft.md.

## For index/dead_ends.md

### half_click_by_four
- tried: Force a half click with four parts on one shaft, one thread of one layer a click and level faces.
- why: Half stops exist, but at each of them every pair of parts is on one contact only. So the clear arrangements around it are convex and a straight move between whole arrangements goes past it.
- where: research/universal/one_shaft.md
- instead: Add a fifth part whose slot with the first has a corner at the half stop.
- for: limit

## For research/open_questions.md

| [Threads, level faces and many parts on one shaft](universal/one_shaft.md) | Whole clicks are enough for plain shafts and for threads of one lead (`shaft_motion`, Lean). With one thread of one layer a click and level faces, whole stops are enough for four parts and a half click can be needed for five (`thread_stops`). | (M limit) Find the smallest fraction of a click that n parts can force. Start by composing the example with five parts, and compute the largest determinant of contacts for five parts. |
| [Loops on a shaft](universal/one_shaft.md) | Whole clicks give the right reachability. Equal squares on a torus keep their loops too. | (T) Show that the space of arrangements on a shaft shrinks onto the whole clicks and the slides between them, or find two motions that differ only between clicks. |

Narrowed: item 2 of `research/universal/subtheorems.md`, "Parts that turn". For parts that turn about one common axis the list of stops is settled, and for one lead it is the list of whole clicks.
