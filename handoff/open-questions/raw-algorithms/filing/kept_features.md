# Entries for kept features

Files: research/universal/kept_features.md, proofs/KeptFeatures.lean, lab/kept_features.py, lab/test_kept_features.py.

## index/theorems.md

### prime_parts
- status: written
- where: research/universal/kept_features.md Theorem 1; proofs/KeptFeatures.lean `one_permission` `calm_reached` `kept_run` `kept_distance`; lab/kept_features.py
- says: A finite puzzle in which every position can reach a solved one, and can reach one without a move to a fairly equal position, is fairly equal to a pile of prime puzzles in exactly one way. Parts are moved one at a time and all must be solved at once. Moves may be one-way. Every move spends one permission of one kind, and the prime parts are the permissions held at the start.
- limits: Lean has the lemma on permissions and the readings it needs, not the final statement. No second reading. Fails with dead ends and with idle moves for ever. With named buttons the second condition must hold for the whole pile.
- for: limit

### rings_as_switches
- status: written
- where: research/universal/kept_features.md Theorem 2; lab/kept_features.py
- says: The Chinese rings with n rings are fairly equal to a pile of 2^n - 1 independent switches, of which as many start off as the shortest solution has moves. So the rule "A before B before C" is not kept by fair transformations.
- limits: A solved switch may be turned off again. If solved parts lock, the rings are prime. Checked by program for up to seven rings.
- for: limit example

### hanoi_prime
- status: written
- where: research/universal/kept_features.md Theorems 3 and 4; lab/kept_features.py
- says: The Tower of Hanoi with three pegs is prime for every number of discs. The length of the longest prime part of a puzzle is kept by fair transformations, so no pile of parts that are each solved in fewer than 2^n - 1 moves is fairly equal to the tower.
- limits: Three pegs with one goal peg. Checked by program for up to five discs. With moves between neighbouring pegs only the tower is a pile of switches (computed for up to four discs).
- needs: prime_parts
- for: limit example

### loop_data
- status: written
- where: research/universal/kept_features.md Theorem 5
- says: When plays count as equal after dropping moves that are undone at once, a puzzle is known completely by the islands joined by two-way moves, the number of loops of each island and of its solved pieces, the number of one-way moves between islands, and the island of the start. A two-way puzzle with one solved position is known by its number of loops.
- limits: Squares of commuting moves are not filled.
- for: limit

### least_loops
- status: written
- where: research/universal/kept_features.md
- says: If the smallest fair form of a two-way puzzle has no idle move, no fairly equal two-way puzzle has fewer loops. Some fairly equal one has no loop exactly when that form is a tree apart from at most one position with an idle move.
- limits: The least number with several idle moves is open.
- for: limit bound

## index/known.md

### process_primes
- cite: Milner and Moller, Unique decomposition of processes, 1993, https://core.ac.uk/download/28977466.pdf
- says: Every terminating process is a parallel composition of primes in one way, up to strong bisimilarity (Theorem 2.4). Unique splitting of live finite-state processes is left as a conjecture (Section 3).
- read: through an automatic reader, Section 3 from a garbled scan
- gives: The terminating case of prime_parts, without a solved set.
- for: limit
- where: research/universal/kept_features.md

### decomposition_orders
- cite: Luttik and van Oostrom, Decomposition orders, 2004, https://ir.cwi.nl/pub/4014/04014D.pdf
- says: A commutative monoid has unique splitting exactly when it has a decomposition order (Theorem 3.13, Corollary 3.15). Processes that can end successfully have unique splitting, with deadlock allowed (Corollary 4.22).
- read: through an automatic reader, without the last pages
- gives: Unique prime parts when solved parts lock, also with dead ends.
- for: limit
- where: research/universal/kept_features.md

### looped_digraph_products
- cite: Cartesian products of directed graphs with loops, https://ar5iv.arxiv.org/html/1702.05946
- says: A connected directed graph with at least one position without a loop is a Cartesian product of primes in one way. It cites Sabidussi and Vizing for graphs and Feigenbaum for directed graphs.
- read: through an automatic reader, first part
- gives: Unique splitting for exact copies.
- for: limit
- where: research/universal/kept_features.md

## index/lean.csv

KeptFeatures,one_permission kept_distance kept_run calm_reached calm_distance,A move of a puzzle spends one permission of one kind and lowers no other; distances and longest runs are kept by fair equality of piles,,limit

## index/dead_ends.md

### depth_from_order
- tried: Measure the sequential depth of a puzzle by the chain "A must move before B before C" in its rule.
- why: The Chinese rings have such a chain and are fairly equal to independent switches.
- where: research/universal/kept_features.md Theorem 2
- instead: The length of the longest prime part, in hanoi_prime.
- for: limit

### primes_with_dead_ends
- tried: Split every puzzle into prime parts in one way.
- why: A switch beside one button that breaks the puzzle equals a switch beside two such buttons. A part that idles for ever can be added freely.
- where: research/universal/kept_features.md; lab/test_kept_features.py
- instead: prime_parts with its two conditions, or parts that lock when solved (decomposition_orders).
- for: limit

## Open questions

- **Finish prime_parts in Lean.** Why: the central statement rests on one written proof. First step: define the token game on functions from readings to numbers and match each position with its tokens.
- **Do prime parts stay unique with several named buttons when the whole pile can always reach a position without idle moves?** Why: it seems to be the conjecture of 1993 in full. First step: read its definition of live in the original, then treat piles in which every position can be reached again.
- **What is the kept form of depth at the stretched level?** Why: lengths are lost there, commitments are not. First step: test the longest chain of positions without return on all puzzles with at most four positions.
- **Which towers with four pegs are prime?** Why: two discs are three switches, three discs are prime. First step: run lab/kept_features.py on four discs.
- **Least number of loops when several positions idle.** Why: it completes least_loops. First step: compute it for smallest forms with at most four positions.
- **Smallest counterexamples in the feature table.** Why: the present ones were found by hand. First step: list all puzzles with at most four positions by level.
