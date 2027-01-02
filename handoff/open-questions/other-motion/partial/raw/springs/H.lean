-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Return springs and the number of hands.

Prepend `Motion.lean`.

A plate with a return spring jumps out as soon as nobody holds it, unless a solid part keeps it in.
The player has some number of hands. One hand holds one sprung plate. So the same box can be a
different puzzle for a player with more hands. This file tells exactly which puzzles arise.

The box (`Kit`). It has solid parts and `n` sprung plates with two places each. `slide` says how the
parts without a spring can go from one arrangement to the next, one part at a time and with one
hand. `fits` says which places of the sprung plates the solids allow. In a state every hand is free
or laid on a sprung plate. A hand can be laid on a plate, it can let go, it can move its plate, and
a free hand can slide another part. A spring is faster than a hand. So while a sprung plate can jump
out, nothing else happens. `Solid` says that every slide of the other parts can be taken back. This
is what solid parts alone do.

What is proved:

* `hands_and_springs`. A player with `h` hands, a box of solid parts with `n` sprung plates that the
  hands can touch, and no other latch. Which puzzles can be played?
  - Fewer springs than hands: exactly those in which every move can be reversed (`few_springs`).
  - One hand: exactly those in which no solution uses more than `n` one-way moves (`one_hand`).
  - Two hands or more, and at least as many springs as hands: all puzzles (`enough_springs`).
* `loads_is` and `loads_both`. One box with `n` sprung plates is any given puzzle for two to `n`
  hands. For more than `n` hands it is the same puzzle with every move made reversible.
* `hands_row`. Now one-way slides of the other parts are allowed, as with the latch of OneLatch.lean.
  Take one puzzle `Z h` for every number `h` of hands. One box with `n` sprung plates is all of them
  exactly when every move for `h` hands is also one for `h + 1` hands, and more than `n + 1` hands
  add nothing. So the least number of springs is the last `h` at which one more hand helps.
* `more_hands`, `spare_hands`, `enough_hands`. The three simple facts behind this.
* `stays_small`. With finitely many arrangements of the other parts the box stays a mechanism with
  finitely many states. So springs and hands add no new puzzle to the boxes with one latch.
* `settling`. Parts may move by themselves as soon as they can. If this always ends, has one outcome
  and is not seen, the mechanism plays like the one that has only the states at rest.

Why it works. A spring that is in stores a push. A single hand that pushes in one plate has no second
hand to catch it with a solid part. It stays in only if another spring jumps in return. So the number
of loaded springs (`Kit.load`) never grows with one hand, and a step that keeps it can be taken back
(`Kit.load_step`). Two hands can load one spring after the other. One hand pushes, the other one
slides the catch. Then one slide sets all `n` springs free at once. To take this slide back they
have to be held all at the same time, and one more hand is needed for the slide.

What was known. Hands are counted in assembly planning, where each hand holds a group of parts.
Snoeyink and Stolfi (1994, https://doi.org/10.1007/BF02574386) give convex parts that two hands can't
take apart. Bosboom, Demaine and others (2020, https://arxiv.org/abs/2006.01256) show that doors which
close behind a walker simulate every finite gadget. There is no count of hands there. A search found
no earlier theorem on hands and springs. That is not a proof that none exists.

What is not covered. The model speaks of arrangements and not of shapes. By PlatesOnRods.lean every
finite set of allowed places of plates is a closed box of solid blocks, but a loose rod in that box
may stand in the way of a spring until it is shaken aside. This is not modelled. The force of a
spring, friction and time are not modelled. One part does not push another one in. A wedge that pushes
a sprung plate in lets one hand load a spring, as in the buckle of a seat belt, and then `one_hand`
fails. If several springs can jump, the order is open, and a play may use any order. In the boxes built
here the order does not matter. Springs that no hand can reach are treated by `settling` only.
-/

