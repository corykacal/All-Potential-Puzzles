# When does a blind tilt price prove itself?

**A shortest script settles the price for all larger budgets as soon as it repeats one round of forward tilts often enough.** This is an early version of the note. The theorem below is checked, the rest is being written.

Status: `Lean-accepted` as `RoundPrice.certified` in [RoundPrice](../../proofs/RoundPrice.lean), for any system that obeys the laws of [CornerSlope](../../proofs/CornerSlope.lean).

Let R be the largest number of useful forward calls in a row. A round is a list of different forward calls. Suppose a script survives K omissions, has length dK + C and contains at least R copies of a round that uses every axis once, with only forward calls after it. Then n more copies of the round survive n more omissions, so the price is at most dk + C for every k. If the least length is dJ + C at one budget J, then it is dk + C for every k from J on. The round may be split into several rounds on different axes that are played one after the other, when no chamber that still matters is stuck during its round.
