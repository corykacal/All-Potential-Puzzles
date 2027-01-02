# How many pushes does it take to learn an unknown box?

> **How far this got.** Short working notes, not a finished note. Results 1, 2, 3, 4 and 7 are **Lean-accepted** in `proofs/LearnLayout.lean`, with other constants than in the plan below. The Lean bounds are the valid ones: at most 8n+8 states in result 4. The rest is **draft**.


UNFINISHED DRAFT. Statements below still have to be checked by program and in Lean.

Plan of results (N states at most, d pushes, every push can be taken back, different pushes are taken back by different pushes):

1. Feel. One list of O(N^4 d^2 log N) pushes: if two (box, state) pairs give the same record, they are alike for ever.
   Random pushing leaves a pair that can be told apart after at most (2N-1) N^2 d pushes on average.
   Key: a pair (s,t) has at most d ways in, since a push m that arrived is matched with its way back and a push that was blocked with itself.
   One-edge lemma: h(u) <= h(w) + d|V| for a push u -> w (maximum principle for expected visits).
2. Solving: one list passes the goal in every such box, also with silent blocks (Aleliunas et al. 1979).
3. Silent, every push its own way back: same bound, every push is a permutation.
4. Silent, at least three pushes, one not its own way back: every list needs at least 2^n pushes for boxes with 8n+6 states.
   Maze: corridors of three places (L/R), door D from the right or the wrong end, wrong door leads to a closet where L/R
   sets a hidden switch (two rails) to a known side. Start room S: L/R set the switch, and the two boxes differ only in which way.
   Lamp at the end on rail 1. Each start position of the list serves at most one sequence of doors x in {L,R}^n.
5. Silent, two pushes: R^(2N) L^N R^N is enough.
6. Silent but the player may think: for each box B one polynomial list checks a box against B; learning polynomial by
   Ron and Rubinfeld 1997 (exact learning without reset in time polynomial in the cover time).
7. One-way staircase: d^(N-1) + N - 2 pushes even with feel and thinking.

Sources seen: Ron and Rubinfeld, https://doi.org/10.1023/A:1007348927491 (Theorem 2; names permutation automata and undirected graphs as polynomial cases);
Czyzowicz, Kosowski, Pelc 2012 (two nodes of one port-numbered graph have different views iff signatures along a universal exploration sequence differ), seen through survey arXiv 2303.10391;
Borodin, Ruzzo, Tompa lower bound for universal traversal sequences.
