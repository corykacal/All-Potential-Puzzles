-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import OneLatch

/-!
# One closed box with one falling part

WORK IN PROGRESS. OneLatch.lean has a box of loose solid blocks that plays every finite puzzle with
at most `n + 3` positions, if its latch may come out only while the button is in. This rule is a
house rule there. This file adds a chamber with two more parts to the box, so that the blocks keep
the rule themselves. One of the two parts, the pawl, falls whenever it can. The other one, the
lifter, lifts the pawl. It can be up only while the plate of the button is in.

Proved so far, for every box and every chamber that does what `Keeps` says:

* `upright`. Play with the falling pawl is play with the old parts under one more rule. The plate of
  the latch comes out only while the plate of the button is in.
* `turned_over`, `turn_back`. With the box on its head the pawl does not hinder anything, and every
  turn can be undone.

Proved for every box of plates and rods:

* `chamber_works`. The chamber of this file does what `Keeps` says, for any two different plates. So
  the two new parts never stop an old part, apart from that one rule.

Unfinished. The next step is to put the chamber on the box of `one_latch` and to say which puzzle it
then plays, with exactly one part that falls.

To check this file by hand, put PlatesOnRods.lean and OneLatch.lean in front of it.
-/

