# One box that hides any rules

> **How far this got.** Short working notes, not a finished note. Points 1, 2, 4 for visible positions, 5 and the logic of 3 are **Lean-accepted** in `proofs/HiddenBox.lean`. A solid version of the tight box in point 3 is unfinished (`partial/hidden_parts/onebox/`). Point 6 and the value 2N-2 are **unchecked**.


**Status: UNFINISHED. Plan and half proofs.**

1. Transfer. Machine with full states X, map phi to the states of a hidden puzzle, a request m works iff some legal motion leads from x to y with go m (phi x) = phi y. Every plan ends at matching states with equal cost and equal answers, whatever the hidden parts do. "Nothing jams" is used only for the refused answers, so only for the direction puzzle to machine. With jams allowed the start is always a possible end, so nothing can be promised.
2. OneLatch box with covered switches: request "show position q" works iff the switch p to q is on. Equal plans, equal answers, 3N^2+4N-8 parts.
3. Leaks of the OneLatch box. With position w shown, plate v of the right row can go on iff the switch w to v is on (a free test without moving), plate u of the left row can go on iff the switch u to w is on (moves INTO the position, never shown by the puzzle). Latch and button can stand in all four ways at every position, so they tell nothing. So cover both rows.
   Tight box: same plates, other rods. Latch/button phases 00 (left row one plate, right row free), 10 (both rows one plate, switch tested), 11 (right row one plate, left free), 01 (both rows equal, one plate), turned one way by a wheel. Only the push "latch in" depends on a switch, and it is the move itself. All plates but the switches may be touched and seen. Each ask costs at most 8 pushes, each push is at most one ask.
4. Two settings on N visible positions: told apart within N asks if at all, sharp. If only one of them can reach the goal: N-1, sharp. With hidden positions: 2N-2 (Moore 1956, to be checked), sharp already with one button and two looks.
5. Covered dial: positions S x (rest or a push), one-way moves (s,rest)->(t,c) and (s,c)->(s,rest). N = n(m+1). With silent blocks the handle is never stopped; this uses the latch.
6. Known result to cite: universal traversal sequences (Aleliunas et al. 1979) give one fixed list of polynomial length for all reversible settings.
