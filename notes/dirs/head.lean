-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-!
# How many directions of sliding a puzzle needs

WORK IN PROGRESS. Done: one direction is too few. Not proved here yet: hidden parts on a line that
do not touch each other cannot hold "at least one of three", and a box of solids that plays every
puzzle with two directions.

All parts of a box are solids of any shape. They only slide. How many directions do they need?

**One direction is too few.** Let all parts slide along one line, hidden parts included. Two
solids whose shadows overlap can never pass each other. So every contact is a fixed inequality
between two places, and the legal places are closed under taking the smaller or the larger place
of every part. Such a puzzle is always easy.

* `joined_iff`: two arrangements are joined exactly when no part has to pass another. Nothing else
  can be in the way, so there is nothing to search for.
* `pushes_exact`: groups of parts may be pushed together. Then the least number of pushes is the
  largest rise plus the largest fall, and every part moves straight to its place.
* `slides_exact`, `visible_exact`: one part moves at a time. Then the shortest play moves every
  part by exactly its distance, and the least number of visible moves is the sum of the visible
  distances. No part ever turns back.
* `three_off`: if each of three pieces can be on alone, then all three can be off together. So
  "at least one of three" has no box with one direction, whatever is hidden in it.

Not covered: places are whole numbers of cells. Gravity, springs and turning are not treated.
-/

