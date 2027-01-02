-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Springs and snaps when the hand is weak. Which puzzles can one springy landscape play?

Prepend `Motion.lean`.

A mechanism with springs, humps or magnets stores energy. Draw it as a landscape. A place is an
arrangement of the mechanism and its height is the stored energy. The part rests in the wells. The
hand pushes it from one well to another one, and the hand is limited. This file says exactly which
puzzles arise. A landscape may have any number of dimensions and places, and a place may be next to
any others. There is one landscape and nothing that changes it.

What is proved:

* `carried_iff`. The hand can store a limited work and may carry the part over several wells before
  it lets go. This gives exactly the nested puzzles. Take for every position the position itself
  and everything one move away. Any two of these sets are disjoint or one contains the other one.
  One slider on a track with humps plays all of them. `carried_nested` holds for a hand that is
  stronger in some wells than in others.
* `one_track`. Every landscape can be replaced by one slider on a track, with the same wells at the
  same heights and one hump fewer than wells. It does the same for every hand at once.
* `snapped_iff`. If every push ends in the next well, the same hand plays exactly the finite puzzles
  in which one-way moves alone never lead around a circle.
* `wells_iff`. Now several wells may show the same position, as shelves of different height. Then
  n + k wells are enough for a puzzle with n positions exactly when some k positions meet every
  circle of one-way moves. So `every_puzzle` has at most 2 n wells, one landscape and no latch.
* `carried_shelves`. Shelves do not help in this way a hand that carries. After a one-way move from
  p to q, whatever is one move from q is one move from p.
* `force_plays_all`. If the force is limited and the work is not, one well for each position is
  enough for every puzzle. Steep and gentle ramps do it. `force_on_iff` is the version in which the
  push goes on through other wells. It gives exactly the puzzles in which two moves can be one.
* `pushes_iff`. A table of least pushes between all wells belongs to a landscape exactly when all
  pushes are positive and the sum around every triangle is the same in both directions.

Why. A way over a hump can be used from both sides. Only the height at which the hand starts
differs. So a one-way move always ends lower, and only moves in both directions can lead up again.

What was known. The sets that a hand reaches by carrying are the balls of an ultrametric space, and
two such balls are nested or disjoint. That is standard, and so is the drawing of lowest passes as
a tree: Becker and Karplus 1997, and Wales, Miller and Walsh 1998
(https://www-wales.ch.cam.ac.uk/pdf/NATURE.394.758.1998.pdf). DeVinney and Priebe, A new family of
proximity graphs, 2006 (https://www.cis.jhu.edu/~parky/CEP-Publications/DP-DAM2006.pdf), Theorem 2,
show that directed graphs without a circle of one-way arcs are exactly those of points in balls in
Euclidean space. `snapped_iff` gives the same graphs for landscapes. The triangle rule is the
criterion of Kolmogorov for reversible chains (https://en.wikipedia.org/wiki/Kolmogorov%27s_criterion).
No earlier source was found for `wells_iff`. That is not a proof that none exists.

What is not covered. Nothing moves by its own speed: a part that snaps comes to rest in the next
well. In the version that carries, the hand gets back the work when the part goes down. Friction,
heat and wear are left out. Heights are whole numbers where a landscape is built. For the limits
any ordered heights will do. That a given landscape can be built from real springs is not shown.
-/

