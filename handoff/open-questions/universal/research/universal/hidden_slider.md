# A hidden slider in place of a loose wall

State: unfinished draft. The programs pass. The Lean file and the full text follow.

1. One hidden slider with two positions closes a single corridor cell exactly. Open the cell (a, b). At 0 the first bar may not be at a, at 1 the second bar may not be at b.
2. General slider with L positions between bars y and z. Each position of y allows a range I(y) of the slider, each position of z a range J(z), and ranges of neighbouring positions overlap. It closes exactly the cells with I(y) and J(z) disjoint, keeps every step, square and loop (by Helly on a line), and its own faces are in one piece.
3. One slider can close two posts (a,b), (c,d) when |a-c| > 1 and |b-d| > 1. The m posts (2k+1, 2k+1) need exactly ceil(m/2) sliders without rules among them.
4. Hidden settings of any kind number at least the size of a set of open cells no two of which fit one setting. If row k meets column l exactly for k = l, then n settings are needed: one bar with n positions or ceil(log2 n) bars with two.
5. Every finite graph with n vertices and m edges: visible bars with 3, 3n and 4m+1 positions, one slider with two positions and one with n, or 1 + ceil(log2 n) sliders with two positions. All faces in one piece.
