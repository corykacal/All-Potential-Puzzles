# When can a puzzle be solved blind?

> **How far this got.** Short working notes, not a finished note. Statement 2 for one stop per push, the prime number case and the pair test are **Lean-accepted** in `proofs/BlindLists.lean`. The rest is **draft**, or **computed** where it says so.

UNFINISHED. Ideas not yet checked:

1. Reversible box: each push is a partial one-to-one map with its exact reverse; a blocked push stays. Every state then has exactly two
   arrivals per push pair, so the state graph is Eulerian and Kari's 2003 bound applies: a list to a given goal of at most (N-1)^2 pushes.
2. One stop. If every push is blocked at at most one state: the two states merged by it stay mergeable after any pushes
   (take a smallest image R containing the blocked state q; R e e' = R with q replaced by its neighbour; apply u and a smallest word v: both fill the same set).
   So blind solvable iff no wheel quotient (a map to a puzzle with at least 2 states on which every push is a permutation).
   Classes of a wheel quotient have equal size, so for a PRIME number of states one stop is enough.
   Cutting one cycle C of a push in a turning puzzle works iff C lies in no proper block. 4 states: one stop works, a second stop destroys it.
3. Start set to one goal is PSPACE-complete, connected and reversible: switches from two tokens with opposite phase; a wrong push merges them
   in place with opposite phase for ever. From nondeterministic constraint logic.
4. Lower bound: rotation, one swap, one far merge needs about N^2/8 already for two states.
5. Question: unsolvable iff some quotient is a proper covering of another box?

Checked so far (UNFINISHED):
- Computed: longest shortest list (to some state / to worst goal) with two push pairs: N=3: 3/4, 4: 5/7, 5: 9/11, 6: 12/14, 7: 19/22; three pairs N=5: 11/13.
- The Eulerian series of Szykula and Vorel (arXiv 1604.02879), swaps q->-q-1, q->-q+1 mod N and steps 1->0, 0->1, IS a reversible box. (N^2-3)/2 pushes for N=4m+1. So growth is quadratic, between (N^2-3)/2 and Kari's (N-1)(N-2)+1. Idea 4 above is wrong (linear).
- Shortest list NP-complete already for grid mazes: Becker et al. arXiv 2408.09729 Theorem 1, Cor 2, 3.
- Conjecture 5 (cover): no counterexample in all boxes N<=6 with 2 pairs and ~10^7 random boxes N=8,9,12. Proved for rank 2 only.
- Largest number k of states that a list can bring together divides N (Friedman/Kari averaging). So N prime + any real block => solvable blind, any number of stops.
