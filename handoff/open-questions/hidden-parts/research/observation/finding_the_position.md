# The fewest pushes to find out where you are  (UNFINISHED, first notes)

> **How far this got.** Short working notes, not a finished note. Nothing here is in Lean. **Draft**, with small searches in `lab/find_position.py`. The general existence of a list that finds the state is **Lean-accepted** in `proofs/Windows.lean` (`one_list`).


Found so far:
- Reversible box with feel: same answers + different states stay different after every push (pushes are one-to-one where they
  work). So a plan finds the present state iff it finds the first state. Going back costs at most the number of pushes that worked.
- Sharp worst case N(N-1)/2 also for reversible boxes: states 1..N, pushes t_i swap i and i+1 (work without moving elsewhere),
  push b works without moving except at 1, where it is blocked. Lower bound: potential = sum of (i-1) over possible states.
- Search: loops allowed: 1,3,6 for N=2,3,4. Every working push moves: 1,3,5 for N=2,3,4 and 7 for N=5 (up to 3 pushes with take-backs).
- Honest family gives about N^2/4 (levels of two states).
- Own push for each corridor of a graph: cost max(N-1-matching, ceil(N/2)) (to check).
- Side by side boxes add up. Row of N stops N-1. k sliders in a chain: exactly k = log2 N.
- Hardness: working pushes that stay = decision trees with two-way tests. Grid mazes: transfer from Tovey and Koenig.
