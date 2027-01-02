# Off positions for "at least one of k is on"

f(k) is the least total number of off positions of k visible bars without hidden bars. The library has f = 2, 5, 8, 11, 14, 16 for k = 2 to 7 and f(k) ≤ 3k − 4. **The claimed bound f(k) ≥ 2k + 2 for k ≥ 6 now has a proof on top of the computed value f(7) = 16. By hand alone the same argument gives f(k) ≥ 2k − 2.** Status: written, no second reading.

## Lower bound

A **frame** on k ≥ 2 bars: bar i has m_i ≥ 1 off positions, and studs are pairs of off positions of different bars, such that

* (W1) every choice of one off position per bar contains a stud, and
* (W2) for each bar i there is a nonempty connected set C_i of poses of the other bars without studs in which every other bar reaches its top off position.

Every exact lock gives a frame. Take for C_i the poses with only i on and forget i. The top of j is reached because j can be switched on. So the least total g(k) of a frame is at most f(k). The function `possible_without_hidden_bars` in `lab/pair_gates.py` tests exactly frames, so the computed values are values of g as well.

* **Lemma A.** Let bar x have two off positions and k ≥ 3. Put a stud (p, q) whenever p meets x = 0 and q meets x = 1. A position that meets both becomes unusable. The result is a frame on k − 1 bars with the same tracks, and the total falls by 2. Proof: the sets C_i project.
* **Lemma B.** Let bar x have a single off position a and k ≥ 3. In every C_i with i ≠ x, bar x stands at a, so no neighbor b of a occurs in C_i. The positions of bar j in C_i form an interval that contains the top, so they lie above b. Delete x, and on each bar everything up to its highest neighbor of a. The result is a frame on k − 1 bars. At least one neighbor exists, otherwise C_x extends to a pose with all bars off. So the total falls by at least 2.

If no bar has one or two off positions, the total is at least 3k. Hence **g(k) ≥ min(g(k−1) + 2, 3k)**. With g(7) = 16 this gives f(k) ≥ 2k + 2 for k ≥ 7.

## Glue (already in the programs)

`lab/pair_gates.py` contains f(a + b − 1) ≤ f(a) + f(b) + 1 under a side condition, in `glue` and `short_lock`, which gives 3k − 4 − ⌊(k−1)/6⌋. The note does not say so yet.

## Partial work: is the limit of f(k)/k equal to 2? (draft)

*The net.* Take k = q² bars with two off positions, one for each point (x, y) of a q × q grid with sums modulo q, and only six long bars U_1, U_2, U_3, T_1, T_2, T_3 with O(q) positions each. The three classes of lines are x, y and x + y. U_a at a line pushes the bars of its points up, T_b pushes them down. For a ≠ b one U-line and one T-line meet in exactly one point, so exactly one bar is jammed. A phase (S; R) says which U and T hold, with S and R nonempty and disjoint. The twelve phases form a cycle. Each long bar runs through a path of phases in each of its q blocks. The total would be 2k + O(√k).

Not done: the sets C_z for the six long bars, and the step from a frame to an exact lock, since stray poses may be disconnected. [The same net](hidden_bars_three_places.md) passes a check for hidden bars.

*Few long bars.* The bars with two off positions carry an implication graph between positions of the long bars. Along a chain the forced top falls or the forcing set grows, so chains are no longer than the total of the long tracks. With two long bars all needed short bars form one chain. With more long bars, large antichains are the open point. In the model where short bars touch only long bars the searches found at most two short bars for long tracks (3,3) and (4,4), and at least four for (3,3,3).

## Partial work: eight bars with 18 off positions

**Not decided.** Removing a bar with two off positions can be reversed. Pick disjoint sets A, B of positions of a frame on k − 1 bars, drop every stud in A × B, and add a bar whose two places meet A and B. Every stud-minimal frame on k bars with total 2k + 2, k ≥ 7, arises in this way from one with total 2(k−1) + 2, where blocked positions or a bar with one off position cost one more. So the search for (8, 18) is a finite tree. The lists for k = 3 to 6 are in `raw/or_bars_b/e2_k3` to `e2_k6` with 60, 141, 71 and 12 entries. Whether those lists are complete was not checked. The step to k = 7 did not finish. Program: `raw/or_bars_b/tree.cpp`.

A separate search for frames by walks found seven bars with 2,2,2,2,2,3,3 off positions in 20 seconds and refuted several shapes only for walks of six or seven rounds.

## Next

Put the lower bound into Lean. The value f(7) = 16 can enter as a hypothesis. Then finish the tree for eight bars with 18, and the ten-stud question for seven bars, which was not touched.
