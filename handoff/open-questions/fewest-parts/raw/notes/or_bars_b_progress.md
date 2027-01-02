# or_bars_b, progress (delete when the finished note replaces it)
Companion note's words: frame = weak lock (see or_bars_progress.md). e = total off positions - 2k.
* Library already contains a gluing rule in lab/pair_gates.py (`glue`, `short_lock`): f(a+b-1) <= f(a)+f(b)+1 under a side condition, 3k-4-floor((k-1)/6). Not written in the note.
* Removing a bar with two off positions, reversed ("splitting"): pick disjoint position sets A,B of a frame on k-1 bars, drop every stud in A x B, add a bar h with h0~A, h1~B.
  Every edge-minimal frame on k bars with total 2k+2, k>=7, arises so from an edge-minimal frame on k-1 bars with total 2(k-1)+2 (blocked positions or a bar with one off
  position cost one more). All of them descend from a two-bar frame, which is a complete bipartite graph (3+3 or 2+4 positions). So the search for eight bars with 18 is a finite tree.
* Plan: C++ tree search for (8,18), then larger e.
