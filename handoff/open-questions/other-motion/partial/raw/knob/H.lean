-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One knob and a few snapping parts play every finite puzzle.

Prepend `Motion.lean`.

The player has one knob and turns it up or down. Inside there are parts with two places, down and
up. A part snaps up when the knob has come far enough, and it snaps back later, when the knob has
gone back far enough. So it remembers something (a hysteresis element, or hysteron). Parts can be
joined by springs. A part that is up then makes it easier or harder for another part to snap.

What is proved:

* `one_knob`. Take two-place snapping parts, join them in pairs by springs and drive all of them
  with one knob. Such machines can do exactly what finite mechanisms can do, no more and no less.
* `every_puzzle`. Every finite puzzle with N positions, also with one-way moves, is such a machine
  with at most 3 N (N + 2) parts. The number of moves is the same. The player chooses a move by how
  far the knob is turned up before it is turned back.
* `loud_knob`. Now forbid hidden snaps. Every snap has to change what is seen, and each notch of the
  knob has one outcome. Then one knob plays exactly the finite puzzles in which no position has more
  than two moves and every position leads to one with at most one move. Six parts for each position
  are enough.
* `stroke_counter`. At most 6 m parts count full strokes of the knob from 0 to m - 1 and begin again.
* `return_point` and `ends_decide`. If parts only help each other, going back to a turning point
  brings back the whole pose. Only the two ends of a tour count (return point memory).
* `no_counting`. So parts that only help each other can't count strokes. Some have to hinder others.
* `occurs_iff`, `all_occur_iff`, `chain_occurs_iff`. For parts without springs: which poses come up,
  when all 2^n of them do, and when only n + 1 do.

How the machine works. Each place of the plan has one part, and exactly one of these is up at rest.
Between a place and its next place sits a go-between. When the knob comes far enough, four snaps
follow by themselves. The go-between snaps up, the old part is pushed down, the new part snaps up and
the go-between is pushed down. At every moment exactly one part wants to snap, so no race can spoil
it (`Plan.avalanche`). The springs push equally in both directions, as real springs do. The energy
comes from the hand on the knob. The knob pushes some parts up and others down when it is raised, as
a lever with two arms does.

What was known. Return point memory for helping parts is due to Sethna, Dahmen and others, Hysteresis
and hierarchies (Physical Review Letters 70, 3347, 1993, https://arxiv.org/abs/cond-mat/9210022).
Terzi and Mungan (2020, https://arxiv.org/abs/2001.08486) count the poses of independent parts. The
number is that of the increasing subsequences of a permutation made from the thresholds. Parts that
count strokes were found by Keim and Paulsen (2021, https://arxiv.org/abs/2101.01240). Transients and
multiperiodic responses (2025, https://arxiv.org/abs/2505.09517) reports that a period of two strokes
or more needs at least three parts, and at least four if the links are mutual as here. Sima and
Orponen (2001, https://doi.org/10.1162/089976600300014791) show for symmetric analog neural networks
that an outside clock is enough for universal computing. The knob plays the part of that clock. No
earlier source for `one_knob`, `every_puzzle` or `loud_knob` was found in a short search.

What is not covered. Forces are ideal whole numbers. Many of them are large and the differences that
matter are small, so a real machine has to be built with care. Snaps are instant and have no swing.
Parts are not shown as solids. At the start the machine rests in a pose from a given list. For one
start position from which all others can be reached, one pose is enough. The numbers of parts are
upper bounds. They are not claimed to be the least.
-/

