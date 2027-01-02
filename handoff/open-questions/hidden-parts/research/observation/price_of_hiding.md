# UNFINISHED. Which hidden puzzles are truly harder than the same puzzle in the open?

> **How far this got.** Short working notes, not a finished note. The upper bound of A1 and the statement that hiding changes nothing without traps are **Lean-accepted** in `proofs/PriceOfHiding.lean`, and so is a lower bound for trees. A2 to A6 and all of part B are **draft**.


Working notes. n = number of unsolved states, D = largest open distance to the goal, D >= 1.

## Part A (moves), plan
* A1. No trap, visible goal: one list of length <= Dn - D(D-1)/2 passes through the goal from every state. Greedy: always
  bring the closest remaining state home. With k states remaining its distance d has d-1 other unsolved layers below it that
  hold no remaining state, so d <= min(D, n-k+1). Sum over k. D = n is Rystsov's n(n-1)/2 for automata with a zero.
* A1 sharp: broom (path of D-1 places, n-D+1 leaves at depth D), one push per edge swaps its two ends. Each push lowers the sum of
  distances by at most 1, and the sum is Dn - D(D-1)/2. Pushes are never blocked, so feel does not help: H_feel = H_hush = H_list = max.
* A2. Add probes (push that works iff bit j of the state is 1, state does not change): H_feel <= D + ceil(log2 n), H_hush = max.
* A3. See everything: H_feel = H_hush = D, H_list = max.
* A4. Pushes that are never blocked, one goal state: every list needs >= n pushes (each moment is at the goal for one start only).
  State = group element: shortest list is a walk through the whole graph, n <= H <= 2n-1. Rubik: God's number 26 against a Hamilton walk.
* A5. No gap: monotone pushes, least start, goal an up-set: H_list = D. Example: legal positions closed under max and min, goal = all out.
* A6. Feel, k pushes: H_feel <= 2(k + k^2 + ... + k^D) without knowing the layout (try every word, take it back).

## Part B (deciding), plan
Listed states: reversible visible L-complete; one-way visible NL-complete; reversible hidden visible goal L-complete;
one-way hidden visible goal PSPACE-complete (pushes are deterministic, so belief only splits; hardness from automata intersection;
two turns of a dial and ONE one-way push are enough); reversible unseen goal: feel NP-complete (indistinguishable classes, groupoid,
Schreier-Sims; hardness 3SAT with swaps), hush PSPACE-complete (every box of parts is such a puzzle: state = (copy, rule, local places, bit a);
push p_i / q_i plays flip i where legal in the rule, otherwise moves bit a up / down; copy A starts with a=1, copy C with a=0, goal wants the same).
Boxes of parts: reversible rows expected PSPACE-complete, also unseen goal with feel when pushes name a direction and the goal is "these
plates in these places" (indistinguishable states differ only in plates that never move). Latch: EXPSPACE upper bound (deterministic), hardness to do.
