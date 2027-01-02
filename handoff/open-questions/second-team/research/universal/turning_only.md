# Every reversible finite puzzle as a board of turning shafts

Status of this file: draft. In Lean ([TurningOnly.lean](../../proofs/TurningOnly.lean)): whatever the shafts do, the board shows only plays of the puzzle (`safe`), and one throw of the lever makes an accepted move without a collision (`cross`). The shapes of the plates, the play of the shafts in space and the side result on clauses are drafts below.

## Statement aimed at

Let a puzzle have positions written with n bits, and let the relation R(u, v) ("one move leads from u to v") be symmetric and computed by a circuit of s NAND gates. Then there is a board of 2s + 2n + 1 turning shafts in a fixed housing. One shaft is the lever. Each throw of the lever is exactly one move of the puzzle, and every play of the board shows exactly a play of the puzzle. All parts may move freely in space inside their clearance.

## Construction

1. Two registers X and Y of n shafts each. A lever with the rest sides left and right and a middle zone M. Left means: X is the current position. Right means: Y is the current position.
2. A register shaft has four places in a row: 0 active, 0 idle, 1 idle, 1 active. Going between 0 idle and 1 idle is blocked for X while the lever is left or in the middle, and for Y while it is right or in the middle.
3. In the middle zone every row shaft must be active, and the wire that computes R(X, Y) must be 1.
4. Each gate has one wire shaft (0, idle, 1) and one gate shaft with five places: row "a=0", idle, row "a=b=1", idle, row "a=1, b=0". A gate shaft in a row excludes inputs that are active with a wrong value. The wire shaft can be active only if the gate shaft is in a row with that output.
5. Registers and wires are parallel shafts in an upper plane. Gates and the lever are parallel shafts in a lower plane at a right angle. Every rule is between an upper and a lower shaft, so it sits at their crossing.
6. At a crossing each shaft carries one flat plate. The planes of the two plates meet only in the common perpendicular line of the shafts. So they collide exactly if the parts of that line that they cover overlap. This gives every rule of the form "forbid I1 x J1 or I2 x J2" with two tracks on that line.

## Why it should work

- Safe: in the middle zone all wires are right by induction over the gates, so R(X, Y) holds. X cannot change on the left, Y cannot change on the right.
- Complete: when all rows are idle, every gate shaft turns freely. So one can prepare all gate shafts, set the registers, and then evaluate gate after gate.
- No traps: outside the middle zone every row shaft can always go back to idle.
- Loops: in the rule model the rows can be pulled to idle all at once, so there are no extra loops if each shaft has stops.

## Side result on clauses

A rule "x or y or z" on three two-position parts, with one helper part and pair rules only: possible if the helper can turn fully (three sectors, any two are neighbours), impossible if it has stops, possible with two helpers with stops. For four or more parts in the clause one fully turning helper is not enough.

## To do

Literature, exact measures with wobble, program, Lean proof.
