# Filing for wire_puzzles

## index/theorems.md

### wire_trees
- status: lean
- where: proofs/WirePuzzles.lean `rings_iff_tree` `tree_rings` `rings_needed` `wire_small`; research/motion/wire_puzzles.md
- says: Closed rings on one bar, each around any set of earlier posts, play exactly the finite trees. N positions need at most N-1 rings, each around at most one post, and at least log2(N) rings. For N-1 rings the player reads only the last ring on the bar. With all rings in view n rings show 2^n positions.
- limits: A ring passes exactly when the earlier rings on the bar are those whose posts it goes round. This law is known for the Chinese rings and assumed for other threadings. It is not derived from wire. One ring moves at a time.
- for: M limit
- needs: Motion

### wire_ways
- status: lean
- where: proofs/WirePuzzles.lean `ways_iff_joined`; research/motion/wire_puzzles.md
- says: If each ring may pass at several patterns of the earlier rings, at least one each, exactly the finite puzzles without one-way moves and with all positions joined are played.
- limits: No wire shape for a ring with several patterns is given.
- for: M
- needs: wire_trees

### wire_length
- status: lean
- where: proofs/WirePuzzles.lean `one_direct_way` `far_exact` `longest_iff` `branch_price`; research/motion/wire_puzzles.md
- says: Every threading of closed rings has exactly one way between two settings that never turns straight back, with a length found ring by ring. Exactly the threadings in which each ring repeats the one before it except for the post two places back reach 2^n-1 moves. A ring at the top of a chain of d rings, itself included, costs exactly 2^d-1 moves.
- limits: Same law as wire_trees.
- for: M cost bound
- needs: wire_trees

### wire_last_posts
- status: written
- where: research/motion/wire_puzzles.md
- says: If each ring goes round the last k posts, taking all n rings off takes a(n) = a(n-1) + 2a(n-k-1) + 1 moves.
- limits: A program agrees for k up to 6 and n up to 16. Same law as wire_trees.
- for: M cost
- needs: wire_length

## index/lean.csv
WirePuzzles,rings_iff_tree tree_rings one_direct_way longest_iff branch_price ways_iff_joined,Closed rings on one bar play exactly the finite trees with one direct way each and exact lengths and with several patterns per ring exactly the joined puzzles without one-way moves,Motion,M limit cost

## index/known.md

### chinese_rings_elastic
- cite: Przytycki, Sikora, Topological insights from the Chinese rings, Proc. AMS 130 (2002), https://arxiv.org/abs/math/0007134
- says: An elastic ring tangled with n columns in the manner of the Chinese rings must pass a chosen arc at least 2^(n-1) times, and this is enough (Theorem 1.1). This proves a conjecture of Kauffman.
- read: theorem and outline of the proof
- gives: Soft material does not shorten the Chinese rings. The proof counts letters in reduced words of a free group.
- use: A lower bound for string puzzles by counting one letter.
- for: cost bound
- where: research/motion/wire_puzzles.md

### chinese_string
- cite: Höck, doctoral thesis, LMU München 2017, https://edoc.ub.uni-muenchen.de/21207/7/Hoeck_Andreas.pdf
- says: The version with a string has the same states and moves as the Chinese rings among its regular states, and the least number of passes between any two of them is the number of moves of ring 1 (Theorem 5.5).
- read: summary with the theorems
- gives: The rings as a model of a string puzzle.
- use: Compare a string puzzle with its rigid twin.
- for: cost bound
- where: research/motion/wire_puzzles.md

### rings_round_two_posts
- cite: Ring and loop puzzle, US patent 4221386, https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/4221386
- says: A loop puzzle in which most rings go round two underlying posts.
- read: summary of the description
- gives: A physical example of a threading other than the Chinese rings.
- use: A starting shape for a test in wire.
- for: example
- where: research/motion/wire_puzzles.md

## index/dead_ends.md

### loop_from_plain_rings
- tried: Thread closed rings round each other's posts so that the positions of the puzzle form a loop.
- why: Each ring has one pattern at which it passes the bar, so every walk that comes home has turned straight back. Hidden rings do not help.
- where: proofs/WirePuzzles.lean `plain_no_endless`
- instead: wire_ways, with a ring that passes at two patterns.
- for: M limit

## research/open_questions.md
| [How few rings play a given tree?](motion/wire_puzzles.md) | A tree with N positions needs at least log2(N) and at most N-1 closed rings on one bar (`wire_trees`). A star with 2^(n-1) tips needs only n rings. | (M bound) List by program the trees with up to eight positions that three rings can play. |
| [Rings that branch, with a string in place of the bar](motion/wire_puzzles.md) | For a plain chain of rings the string needs as many passes as ring 1 has moves (`chinese_string`). | (M cost) Write the word of the string for three rings with two branches and count its letters after all cancellations. |

## index/plain_words.md
- ring, rings, wire, bar, post, disentangle, take off: wire_trees wire_length wire_last_posts chinese_rings_elastic
- branch, wrong turn, tree: wire_trees loop_from_plain_rings
