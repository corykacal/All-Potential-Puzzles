# How many directions of sliding a puzzle needs

All parts of a box are solids. They slide and never turn. A box in which all
motion is horizontal can lie on a table. Nothing falls and no spring is needed.
So it matters how many directions the parts need.

**Unfinished.** One direction is settled below and checked in
[Directions.lean](../../proofs/Directions.lean). The section on two directions
is a plan. The next step is to check its box by program and then in Lean.

## One direction is too few

Let all parts slide along one line, hidden parts and walls included. Write
`x_p` for the place of part `p`.

Two parts `p` and `q` touch or overlap for certain values of `x_p - x_q` only.
If they would overlap for the value `c`, then a play can never take
`x_p - x_q` from below `c` to above `c`, since a move changes it by at most one
cell. So every contact is a fixed inequality, either `x_p - x_q < c` or
`x_p - x_q > c`, for the whole play.

Such inequalities have two properties.

- If `x` and `y` satisfy them, then so does every arrangement whose distances
  lie between those of `x` and `y`. This holds for the smaller place of every
  part, for the larger place of every part, and for the larger of `x_p` and
  `y_p + t`.
- So the arrangement `max(x_p, y_p - k)` is legal for every `k`. Let `k` fall
  to zero, and the parts that have to go up arrive. Then let the others come
  down in the same way.

This gives three theorems for any number of parts of any shape.

1. **Nothing is ever jammed** (`joined_iff`). Two arrangements are joined
   exactly when no part has to pass another, the walls stand still and the
   distances are bounded.
2. **The price is a formula** (`pushes_exact`, `slides_exact`). If groups of
   parts may move together, the least number of pushes is the largest rise plus
   the largest fall. If one part moves at a time, every part makes exactly as
   many moves as its distance. No part ever turns back. The least number of
   visible moves is the sum of the visible distances, whatever the hidden parts
   do (`visible_exact`).
3. **"At least one of three" is out of reach** (`three_off`). Let three pieces
   each have an off place and an on place. If the three settings with one piece
   on are joined, then so is the setting with all three off. Two of the three
   pieces have their off place on the same side. Take the smaller or the larger
   places of the two settings in which these two pieces differ.

Polyhedra that are closed under smaller and larger places are known as
distributive polyhedra
([Felsner and Knauer](https://arxiv.org/abs/0811.1541)). The step from there to
solids, hidden parts and exact plays is what is added here.

For real places the same proof works with the intermediate value theorem in
place of single cells. That version is not in Lean.

## Two directions, a plan

Nothing in this section is checked by program or by Lean yet.

[PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) plays every puzzle with
three directions. Its plates slide along one direction and its hidden rods
shift along the two others. The plan keeps every rod upright and lets it shift
along the two horizontal directions only.

- One rod per rule that shifts in both directions inside windows of the plates
  can be pushed together with two plates, and this skips a position. So a rod
  may not pass between two plate names along the direction of the plates.
- Two rods per rule avoid this. Of three names two have the same sign. A pin
  steps sideways between the two holes of these names. A bolt moves sideways to
  hold the third name, and only then does the pin have room to let go of both.
