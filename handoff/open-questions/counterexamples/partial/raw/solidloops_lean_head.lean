-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `PlatesOnRods.lean`, `LoopsKept.lean`, `UniversalPuzzle.lean` and `NoIdleLoops.lean`, in this
order.

Different ways to solve stay different in the solid box.

`PlatesOnRods.lean` turns every list of short rules into a closed box of loose solid blocks, with one
plate for every piece and one rod for every rule. It counts moves and says nothing about loops. This
file says when two plays of the box are the same up to small changes.

Small changes. A slide that is undone at once may be inserted or deleted. And when four full
arrangements stand around a square, with one slide of one part between neighbours, the play may take
the other way around the square. The two slides may belong to two parts, or to the two directions of
one rod.

What is proved:

* `same_plays`. Two plays of the box with the same ends can be changed into each other exactly when
  the walks of their plates can, in the set of legal positions. So the solid box has exactly the
  loops of its rules, and the rods add none.
* `exact_box`. If the rules make an exact machine in the sense of `NoIdleLoops.lean`, then the solid
  box is exact too. This word is defined in `BoxExact`. Two plays with the same ends can then be
  changed into each other exactly when they tell the same solution after moves that are undone at
  once are removed.
* `exact_box_iff_undoable`. A finite puzzle has such a closed box of connected blocks exactly when
  each of its moves can be undone.
* `two_orders` and `idle_loop`. Other boxes of plates and rods do not have this property. Two plates
  without a rod can be pushed in two orders. These are one play up to small changes, and they tell
  two solutions. Three plates that are never all in the same place, with two rods, have a play that
  returns to its start and cannot be changed into waiting. If only the first plate is read, this play
  tells one move and its undoing.

How the proof works. A full arrangement is the same as a list of bits, one for every plate and two
for every rod, and a slide of a part is the change of one bit (`next_move`). The rods satisfy the
conditions `Tight` of `LoopsKept.lean` (`rods_tight`). Over each legal position the rods have places,
these places are joined, and they make no loops. Before and after a push of a plate some places fit,
and they are joined. At the four corners of a legal square some places fit. Rules that name a piece
in both positions are included. Their rods are free.

Not covered. The parts slide one at a time by whole cubes and never turn. That continuous sliding has
the same loops is a written argument and is not in this file.
-/

