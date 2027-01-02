# How much can a half-turned wheel save?

Second half of the row "Which flips can a half-turned wheel spoil?" in `research/open_questions.md`.

**Model.** At each click a wheel leaves some heights free for each bar. Halfway, a height is free only if both neighbouring clicks free it. A flip reverses gravity, and with the wheels still each bar falls until the next height is not free. A move is a flip, or a turn of one wheel any distance one way. *Still*: bars settle at every stop of a turn. *Lag*: they may still be falling at the next stop. Start and goal rest on whole clicks. Height 0 is the bottom.

**Smallest boards (computed, all boards of the sizes named).**
- Shorter play: 2 wheels of 2 clicks, 2 bars, 2 heights, still or lag. On both wheels click 0 frees {0} for X and {0,1} for Y, click 1 the reverse. From clicks (0,1) to (1,0), bars at 0, gravity up: 4 moves, 3 with half stops.
- New place, still: 2 wheels of 2 clicks with 2 bars of 3 heights or 3 bars of 2 heights (NEW in `s1.txt`). None with 2 bars of 2 heights and clicks 2+2, 2+3, 3+3, 2+4, 2+2+2.
- Lag, one wheel: 3 clicks, 2 bars, 3 heights give new places and save up to 3 moves (6 to 3).
- One bar: nothing in the sizes of `s2.txt`, `s3.txt`. Larger boards are open.

**One wheel never helps when still (written, no second reading).** At a half stop between L and R each bar stays in one free stretch, which lies inside one free stretch of L and one of R. The last gravity alone decides where it ends. So "turn to half, k flips, turn to R" equals "turn to R, k mod 2 flips", and likewise for L.

**Exponential saving (written sketch, computed to N = 5).** Bars b1..bN, X, Y have heights 0, 1, 2.
- Latch Lj, 2 clicks. Shut blocks bj at 1. Open blocks b(j-1) at 0 and 1 and all lower bk at 1 and 2.
- Wheel S, 2 clicks. One blocks X at 0, the other Y at 0.
- Wheel G, ring of 4: start, gate A (X, Y only at 1), goal, gate B (bN only at 2).
- Start: latches shut, all b at 0, X = Y = 2, gravity up.

*Half stop:* S to half, flip, G through A. 3 moves.

*Whole clicks:* with gravity down X or Y is at 0, with gravity up both rest at 2. So A never opens and bN must reach 2. Bar bj changes only while Lj is open, so b(j-1) is 2 and all lower ones 0. This is a Gray code path. Its rank r changes by 1 at a time, and bN = 2 needs r >= 2^(N-1). Of two open latches the higher holds the lower one's bar, so a flip changes at most one bar. Bar b1 is up exactly when r mod 4 is 1 or 2. So gravity up bars the steps 2 to 3 and 1 to 0 (mod 4), gravity down bars 0 to 1 and 3 to 2. Let t be the least number >= r that is 2 mod 4 (gravity up) or 0 mod 4 (down). Turns never raise t, a flip raises it by at most 2, and it starts at 2. So **at least 2^(N-2) - 1 flips** are needed (N >= 2), even with free turns and lagging bars. A solution exists, with at most three moves per step of the path.

*Computed*, still and lag alike: 2, 3, 7, 13, 25 moves for N = 1..5 with end-stopped latches and S, 2, 3, 6, 12, 22 with rings.

**Does a half stop help with a given goal? PSPACE-complete (draft).** Bars are edges of an AND/OR constraint graph. Latches have up to 8 clicks, alternately shut and one term of the reversal rule. G has only a start and gate A, which also tests the target edge. Half stops open it exactly when the edge can be reversed, whole clicks never. Gap: the hardness result of Hearn and Demaine was cited from memory, and the projection of half plays to legal reversals is only sketched. 60 random rule systems agreed.

**Fix without extra parts (idea, no shapes checked).** With teeth of width w, at most half a click, cut w/2 off each end of every solid run of the rim. All bars then change over at one angle. Play leaves a small window. A bevel on the same side of every tooth, slightly wider, should push the wheel always to the same click. With symmetric bevels two equal bars can balance. Keep the bevel lower than the vertical clearance. Friction is the risk.

No literature was read and no Lean was written.

**Files.** `small.c`: search of small boards (arguments lag, bars, heights, wheels, then clicks and ring 1/0 per wheel). It skips boards whose neighbouring clicks are always nested. `s1.txt` to `s3.txt`: its output. The one-bar run with 4 heights and clicks 2+4 was not finished. `fam.py 5`: solver, family, moves and flips. `red.py 1 60`: test of the hardness construction.

**Next step.** Put the flip bound in Lean with r and t as above, for lagging bars. That covers still bars too.
