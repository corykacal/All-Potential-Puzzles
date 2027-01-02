# What sizes does a printed one-way latch need?

**Four. The tooth is at least two notches high. The bar, pulled back against the pawl, still holds the row that it should hold. The pawl falls before the other row comes free. The button joins the two rows before the pawl can slip off the tooth. With these a latch with a ramp, play and half-way places still plays every finite puzzle, one-way moves included. If one of them fails, the player can take back the move of the smallest one-way puzzle.**

**Status: draft note.** The theorem is accepted by Lean in [PawlLatch.lean](../../proofs/PawlLatch.lean): `pawl_plays`, `never_back`, `no_cheat` and `exact_limits`. The [drawing](../../lab/latch/README.md) was checked by a program on its plan. Nothing was printed.

[OneLatch.lean](../../proofs/OneLatch.lean) plays every puzzle on one box with a house rule: the latch goes in at any time and comes out only while the button is in. Solid parts that only block each other cannot enforce such a rule. [FallingLatch.lean](../../proofs/FallingLatch.lean) enforces it with a domino that falls, so the box has to stand upright. A pawl with a spring works in every position of the box.

## What Lean covers

- From every half-way place a station is reached with k changes of the shown position exactly when the puzzle has a solution with k moves (`pawl_plays`).
- No play between any two places, half-way ones included, does more than the puzzle allows (`no_cheat`).
- A pin that holds the pawl up makes every move reversible, so the owner can always go back to the start (`pinned_plays`, `way_home`).
- In a row of teeth some tooth is good, however the row is placed, exactly when the pitch and the flat top fit between the two places at which the rows come free (`pitch_fits`).

## What it does not cover

The parts move on fixed lines and do not tilt. The pawl is faster than the hand. Force, friction and wear are left out. That printed plates and rods have the two places at which the rows come free is assumed. A latch that rests on several teeth in turn is not modelled.

## What is missing

Earlier ratchets and printed springs with their measured strain and friction have to be looked up and cited. The sizes of the drawing have to be compared with the four conditions. Then a print.
