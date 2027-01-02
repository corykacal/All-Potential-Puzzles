# Filing entries for solving methods

Note: research/universal/solving_methods.md. Lean: proofs/SolvingMethods.lean, self-contained, no `sorry`, axioms propext, Classical.choice and Quot.sound only.

## For index/theorems.md

### no_complete_list
- status: lean
- where: proofs/SolvingMethods.lean `no_complete_list` `all_beaten` `link_length`; research/universal/solving_methods.md
- says: For every list of solving methods, even an endless one, there are a puzzle of each size q and one further method that solves it in 2q+1 looks, the least possible, while every one of the first q+1 listed methods fails with any number K of looks for which (q+1)K is below 2^q.
- limits: Only looks at the puzzle are counted and thinking is free. The puzzle depends on the list. Moves are one-way.
- for: limit cost

### one_method_for_a_list
- status: lean
- where: proofs/SolvingMethods.lean `one_for_a_list` `one_for_all_listed`; research/universal/solving_methods.md
- says: For m solving methods one method solves every puzzle within m times the looks of the best of them. For an endless list one method needs at most 2^(i+1) times the looks of method i.
- limits: The note has a written proof that the factor m cannot be lowered for search from the start.
- for: cost

### search_directions
- status: lean
- where: proofs/SolvingMethods.lean `one_end_cost` `both_ends_cost` `at_least_length`; research/universal/solving_methods.md
- says: On a puzzle of two trees of depth p at the start and q at the goal, search from the start costs exactly 2^(q+1)+p+1 looks, search from the goal exactly 2^(p+1)+q+1 and search from both ends exactly p+q+3, the length of the solution. No player ever needs fewer looks than the shortest solution has moves.
- limits: Moves are one-way. Worst case over the hidden ends. A reversible version is a draft.
- for: cost bound example

### plain_search_bound
- status: lean
- where: proofs/SolvingMethods.lean `plain_solves`
- says: Search that remembers where it has been solves every solvable puzzle within as many looks as there are positions to be reached from its end, the other end not counted.
- for: cost

### no_fast_list
- status: written
- where: research/universal/solving_methods.md
- says: If finitely many polynomial-time methods that never call an unsolvable puzzle solvable together recognize every solvable switch puzzle given by a circuit, then P = PSPACE.
- limits: Conditional. It is a short deduction from published hardness.
- for: limit
- needs: compact_circuit solution_graphs

### piece_scores_fail
- status: written
- where: research/universal/solving_methods.md
- says: With an even number n of lamps and buttons that each flip all lamps but one, a score that adds one number for each lamp needs a look-ahead of n-1 presses, while linear algebra learns the buttons in n looks. On the Chinese rings such a score needs a look-ahead of 2^(n-1) moves.
- limits: No second reading. Only scores that are sums over single pieces.
- for: cost example

### counting_needs_every_prime
- status: written
- where: research/universal/solving_methods.md
- says: For a row of dials with p settings, p a prime, and buttons that turn neighbors in opposite directions, the sum modulo p shows some goals impossible, and no sum over the dials modulo m shows anything unless p divides m.
- limits: No second reading. Each button must change the count by a fixed amount. Arbitrary colorings of whole positions are not covered.
- for: limit example

## For index/lean.csv

SolvingMethods,no_complete_list all_beaten link_length one_for_a_list one_for_all_listed one_end_cost both_ends_cost plain_solves at_least_length,Counts looks at a puzzle: no list of solving methods is complete and one method replaces any given list and exact costs of search from the start and the goal and both ends,,limit cost bound

## For index/known.md

### both_ends_optimal
- cite: Haeupler, Hladík, Rozhoň, Tarjan, Tětek, Bidirectional Dijkstra's algorithm is instance-optimal, https://arxiv.org/pdf/2410.14638
- says: For shortest solutions in graphs seen only through queries, breadth-first search from both ends is on every input within a constant times the largest degree of every correct algorithm (Theorem 5), and no algorithm improves that factor (Theorem 6). With positive weights the factor is constant (Theorem 3).
- read: full text through an automatic digest
- gives: If positions show nothing but their moves and the solution must be shortest, search from both ends is in effect the only method.
- for: cost
- where: research/universal/solving_methods.md

### universal_search
- cite: Levin search as stated in Hutter, The fastest and shortest algorithm for all well-defined problems, https://arxiv.org/pdf/cs/0206022
- says: Running all programs side by side with time shares 2^(-l(p)) finds a solution within 2^(l(p)) times the time of any program p that finds one, checking included (section 2). Theorem 1 gives factor 5 with large added terms for programs with provable time bounds.
- read: full text through an automatic digest
- gives: One method for all puzzles with easily checked solutions. It never proves that there is no solution, and the constant is exponential in the length of the special method.
- for: cost limit
- where: research/universal/solving_methods.md

### solution_graphs (addition to the existing entry)
- says: Theorem 2.9: joinedness is in P for tight sets of rules and PSPACE-complete otherwise. Lemma 4.5 and Corollary 4.6: without plain "or" each part has one lowest position, reached by monotone moves, so solutions have at most 2n moves.

### rule_catalogue_dichotomy
- cite: Zhuk, A proof of the CSP dichotomy conjecture, https://arxiv.org/abs/1704.01914, and independently Bulatov
- says: For each fixed finite set of rules on finitely many places, finding a legal position is in P or NP-complete.
- read: not opened, from memory
- gives: For a fixed catalogue two ideas are enough to find a legal position, local consistency and linear algebra. Check before use.
- for: limit
- where: research/universal/solving_methods.md

## For index/dead_ends.md

### ten_separate_methods
- tried: Show that each of ten usual solving methods has a puzzle on which the nine others need exponentially many steps.
- why: The methods contain each other. Linear algebra and independent parts are special cases of layers, and a parity argument is linear algebra seen from the other side.
- where: research/universal/solving_methods.md
- instead: Compare what a method may read as progress, or compare search directions as in search_directions.
- for: limit cost

### free_coloring_arguments
- tried: Compare parity arguments by the number of colors when any coloring of whole positions is allowed.
- why: The coloring "reachable or not" always works with two colors and explains nothing.
- where: research/universal/solving_methods.md
- instead: counting_needs_every_prime, where each piece contributes a number.
- for: limit

## For research/open_questions.md

| Question | What is known | First step |
|---|---|---|
| How much weaker is a score that reads groups of k pieces than one that reads parities? | For k = 1 the gap is a look-ahead of n-1 against 1 (`piece_scores_fail`). It would tell a designer which hints on the pieces make a puzzle easy. | (cost) Try k = 2 on the lamps where each button flips all but one, for n = 4 and 6 by linear programming. |
| How does search from one end compare with both ends when every move can be undone? | One-way moves are settled exactly (`search_directions`). A draft uses two trees with blind pockets that show the depth. Most physical puzzles are reversible. | (cost) Count looks exactly for depth 2 and 3, then adapt `one_end_lower`. |
| How much thinking can save how many looks? | A method outside a list needs few looks but may think for exponentially long (`no_complete_list`). | (limit cost) Bound the looks of a fixed universal program against all programs with a given thinking time. |

## For index/plain_words.md

- which solving method, working backward, search from both ends: search_directions no_complete_list one_method_for_a_list
- parity argument, impossible puzzle, counting: counting_needs_every_prime

## Partial work

The section "Partial work" of the note lists every draft and unchecked item with its next step. In short: reversible puzzles, random players and hidden names are drafts. The program `lab/solving_methods.py` and its test were not written. Statements on Schaefer, Bulatov and Zhuk, proof length, Ernst and Korf are from memory. `handoff/open-questions/raw-algorithms/partial/methods/NeedleSearch.lean` holds a more general form of the one-end bound and is accepted by Lean. All results marked written need a second reading.
