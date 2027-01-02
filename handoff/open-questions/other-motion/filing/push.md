# Filing rows for limited_push

## index/theorems.md

### limited_push
- status: lean
- where: proofs/LimitedPush.lean `snapped_iff` `carried_iff` `force_plays_all` `force_on_iff`; research/motion/limited_push.md; lab/limited_push.py
- says: One energy landscape and a hand of limited work play exactly the finite puzzles without a circle made of one-way moves when each push ends in the next well, and exactly the puzzles whose one-move sets are nested or disjoint when a push may pass through wells. With limited force in place of work they are all puzzles, and exactly those in which two moves can be made as one.
- limits: One well for each position. Limited work fits a flick or a wound toy. A hand that pushes slowly has limited force. No momentum and no friction. Landscapes are graphs of channels, not designs for springs.
- for: M
- needs: Motion

### shelf_count
- status: lean
- where: proofs/LimitedPush.lean `wells_iff` `every_puzzle` `carried_shelves`; research/motion/limited_push.md
- says: If several wells may show one position, one landscape and a hand of limited work that snaps from well to well play a puzzle with n positions with at most n+k wells exactly when some k positions meet every circle of one-way moves. So 2n wells play every finite puzzle without a latch. A hand that carries the part through wells gains no one-way circle from shelves.
- limits: Steps between shelves of one position are not counted as moves.
- for: M bound
- needs: limited_push

### one_track_landscape
- status: lean
- where: proofs/LimitedPush.lean `one_track` `one_track_int`; research/motion/limited_push.md
- says: For a hand that carries, every landscape with n wells, of any dimension, equals one slider on a straight track with n wells of the same heights and n-1 humps, for every hand strength at once.
- limits: The ways through other wells count. Lowest passes must exist, which is automatic for whole-number heights if all wells are joined.
- for: M bound

### push_table
- status: lean
- where: proofs/LimitedPush.lean `pushes_iff` `humps`; research/motion/limited_push.md
- says: A table of least pushes between all wells belongs to a landscape exactly when all entries are positive and the sum around every triangle is the same in both directions. As the hand grows each pair is closed, then one-way downhill, then open both ways.
- limits: Direct ways that meet no other well.
- for: cost

### snap_latch
- status: lean
- where: proofs/PushLatch.lean `latch_pair` `snap_box` `one_landscape_box`; proofs/OneWayParts.lean `snap_keeps`; research/motion/limited_push.md; research/motion/one_way_parts.md
- says: A snap with two wells and one landscape for each place of a button is the latch of OneLatch exactly when a weak hand gets it in and not out while the button is out, and out while the button is in. One such snap and sliding solids play every finite puzzle. Latch and button can share one fixed landscape.
- limits: The work at the button is not counted in the first two theorems. How a push reaches the latch is not treated.
- for: M
- needs: OneLatch limited_push

## index/lean.csv

LimitedPush,snapped_iff carried_iff wells_iff every_puzzle one_track pushes_iff carried_shelves force_plays_all force_on_iff,Exactly which puzzles one energy landscape plays with a hand of limited work or limited force and how many wells they need; one track replaces every landscape for a hand that carries; which tables of pushes are possible,Motion,M bound
PushLatch,latch_pair snap_box one_landscape_box,Exactly which pair of landscapes is a latch and one such snap with sliding solids plays every finite puzzle,PlatesOnRods OneLatch Motion LimitedPush,M

## index/known.md

### ball_digraphs
- cite: DeVinney, Priebe, A new family of proximity graphs: class cover catch digraphs, Discrete Applied Mathematics 154 (2006), https://www.cis.jhu.edu/~parky/CEP-Publications/DP-DAM2006.pdf
- says: A directed graph is the graph of points and balls around them in some Euclidean space exactly when it has no directed circle without two-way arcs (Theorem 2).
- read: statements
- gives: The same class as `snapped_iff`, in the form of distances and radii.
- use: Draw a snapping puzzle as points with circles of different size.
- for: M
- where: research/motion/limited_push.md

### hysteron_graphs
- cite: Teunisse, van Hecke, Transition graphs of interacting hysterons, 2024, https://arxiv.org/html/2404.11344v2
- says: Which transition graphs coupled two-state elements under one shared drive can have is decided by a system of inequalities between switching values.
- read: statements
- gives: The neighbor of `limited_push` with one global drive in place of a hand that chooses where to push.
- use: Inequalities for one knob that drives many snaps.
- for: M
- where: research/motion/limited_push.md

### reversible_criterion
- cite: Kolmogorov's criterion, https://en.wikipedia.org/wiki/Kolmogorov%27s_criterion
- says: Rates of a chain come from a balance exactly when the products around every circle agree in both directions.
- read: secondary
- gives: The pattern of `push_table`, with sums of pushes.
- for: cost
- where: research/motion/limited_push.md

## index/dead_ends.md

### work_ratchet
- tried: Build a ratchet from springs alone, with one rest for each position and a hand of limited work.
- why: Each one-way move ends lower, so one-way moves alone can't close a circle.
- where: proofs/LimitedPush.lean `snapped_calm`
- instead: A second, higher shelf for one position on the circle, or a limit on the force with steep and gentle ramps.
- for: M limit

## research/open_questions.md

| [Shelves for a hand that carries](motion/limited_push.md) | With one well for each position the puzzles are exactly the nested ones. With shelves one-way circles stay impossible (`shelf_count`), yet more puzzles appear. Two necessary conditions are stated in the note. | (M) Prove that the two conditions are enough by nesting copies of wells. Test on four positions with six wells. |
| [A child lock with two hands](motion/limited_push.md) | Every pair of wells is closed, then one-way, then open as the hand grows (`push_table`). | (cost) Say which pairs of puzzles a weak and a strong hand can see on one landscape. |

## index/plain_words.md

- spring, snap, click, hump, push, weak, strong, force, effort, child: limited_push shelf_count push_table one_track_landscape snap_latch ball_digraphs
- one-way, ratchet: add limited_push shelf_count work_ratchet snap_latch
