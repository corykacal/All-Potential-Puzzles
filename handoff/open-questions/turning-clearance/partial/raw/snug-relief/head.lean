-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Three families of plates lock in a closed triangle.

One family of plates slides along x, one along y and one along z. Every two plates of different
families cross in one field of studs, and the studs carry any table of forbidden pairs of stops.
With one plate in each family this is a ring of three plates, each crossing the other two.

The design, in the axes `u, v, w` of a family (`u` is its way, then the next axis, then the third):
a plate is a flat shelf that runs through a slit in the wall of its family, a thicker block with
studs on top, and one finger for every plate of the family before. Family x keeps to `y ≥ 3, z ≤ 1`,
family y to `z ≥ 3, x ≤ 1` and family z to `x ≥ 3, y ≤ 1`, apart from the fingers. These three
wedges are disjoint, and each is carried to itself by its own slide. So no travel can bring two
plates together except where a finger of one meets the studs of the other.

What is proved, for every number of stops `n`, plates `m`, wall thickness `g` and all tables:
* `fits_iff`: at their stops the parts are disjoint exactly when no table forbids the position.
* `slides_iff`: single slides by one cube are the moves of the puzzle, with the same count.
* `walk_iff`: groups of plates sliding in any directions reach nothing more. `Walk` and `Clear` are
  the walk and the law of GridMotion.lean, so its theorems add continuous sliding and small gaps.
* `parts_whole`: the frame, every plate and every plate without fingers are connected.
* `bodies_slide` and `kit_fits`: every legal position can be put together by straight slides, when
  the fingers are pushed in last.
* `trio_locked` and `pocket_example`: with the fingers fixed to the plates this can be impossible.
  If every finger sits in a pocket, no slides change how the three plates lie to each other.
* `measures` and `edge`: everything stays in a cube with edge `2m(n+3) + 2n + 5 + g`.
* `triangle` puts the first five together.

Parts slide and never turn. What holds the fingers in the plates, friction and strength are not
treated.
-/

