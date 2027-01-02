# Filing entries: puzzles built in layers

Files: `research/universal/layers_of_puzzles.md`, `proofs/LayeredWheels.lean`, `lab/puzzle_layers.py`, `lab/test_puzzle_layers.py`. `LayeredWheels.lean` needs no other file. The note needs a link in `research/README.md`.

## For index/theorems.md

### layered_wheels
- status: lean
- where: proofs/LayeredWheels.lean `wheel_layers` `prime_wheel` `no_finite_list` `fair_wheel` `repetition` `latches_stop` `ratchet_layers` `ratchet_latches`; research/universal/layers_of_puzzles.md
- says: A machine in layers has parts that see the button and the parts before them, and never a later part. A wheel with n stops that turns one way can be built from d layers of at most m positions exactly when n is a product of d numbers from 1 to m. So no finite list of parts builds all puzzles without feedback, also when button names are forgotten. In every layered build a repeated sequence of buttons loops after at most (m-1)m^(d-1) rounds, and the loop length divides a product of d numbers up to m. A ratchet with n stops needs d layers with n at most (m-1)m^(d-1)+1, and from latches alone exactly n-1 of them.
- limits: That no finite list exists without feedback is known (Gecseg 1965). The layers may be any finite devices, one-way ones included. Nothing is said about solid parts. With feedback the limits vanish.
- for: M limit bound

### two_parts_reversible
- status: written
- where: research/universal/layers_of_puzzles.md; lab/puzzle_layers.py `home_buttons`; lab/test_puzzle_layers.py
- says: Every finite reversible puzzle in which each move changes the position has a fair transformation, with the names of the moves forgotten, to a layered machine of toggles and latches with two positions each. Solution lengths are kept. All groups in the machine have order 1, 2 or 4. Latches alone are never enough.
- limits: Rests on the theorem of Krohn and Rhodes (`krohn_rhodes`). Read a second time without finding a gap, and not in Lean. Loops of length 1 and 2 only were confirmed for all 43 connected puzzles with two to four labeled positions. Whether the latches can be dropped is open. The number of layers is not bounded here. The search for earlier work was short.
- for: M
- needs: layered_wheels

### latch_in_layers
- status: written
- where: research/universal/layers_of_puzzles.md; lab/puzzle_layers.py `needs_latch` `weights`
- says: A finite button puzzle can be built from layers whose inputs all permute their positions exactly when no button brings two different positions p and q to one position from which p can be reached again. So a one-way wheel needs no latch in layers, and a slider whose push at the end does nothing needs one. This differs from `OneLatch.lean`, where parts may look at each other, names are forgotten and a latch is needed exactly when some move is one-way.
- limits: No second reading and not in Lean. Blocked buttons ask nothing of the machine.
- for: M limit

### layer_width
- status: written
- where: research/universal/layers_of_puzzles.md; lab/puzzle_layers.py
- says: If every button is defined everywhere, the least number m such that layers with at most m positions are enough is the largest of 2 and the smallest permutation degrees of the simple groups in the puzzle. For the Rubik's Cube it is 12, and 36 parts that each read at most one earlier part are enough. If no part reads another, 24 positions are needed and enough.
- limits: Follows from `krohn_rhodes` and `quotient_degree`. No second reading.
- for: limit bound example

## For index/lean.csv

LayeredWheels,wheel_layers prime_wheel no_finite_list fair_wheel repetition latches_stop ratchet_layers ratchet_latches,"Parts in layers without feedback: a one-way wheel with n stops needs d layers of at most m positions exactly when n is a product of d numbers up to m, so no finite list of parts is enough, also without button names; a ratchet with n stops needs d layers with n at most (m-1)m^(d-1)+1 and exactly n-1 latches if only latches are used; repetition in any layered machine enters a loop of bounded start and length",,M limit bound

## For research/families.csv

One claim for the table of towers, in the columns of that file: id `button_towers`, evidence computed, text "simple parts and widths of 21 real button puzzles", limit "full stabilizer chains checked, no lengths of solutions", file `research/universal/layers_of_puzzles.md`.

## For index/known.md

### krohn_rhodes
- cite: Krohn, Rhodes, Algebraic theory of machines I, 1965, as stated in Margolis, Rhodes, Schilling, Complexity of finite semigroups: history and decidability, https://arxiv.org/abs/2501.00770
- says: Every finite machine with named moves is covered by a row of parts without feedback. The parts are finite simple groups that occur in it and a latch with the inputs keep, set in, set out (Theorem 1.2). Each of these parts is prime. Latches alone are enough exactly when no sequence permutes positions in a nontrivial way (Corollary 1.3). All maps of n points need n-1 separate group stages.
- read: theorems
- gives: The complete list of raw parts when no part may look back. Nothing about lengths without names, feedback or solid parts.
- use: Read the primes of a button puzzle with lab/puzzle_layers.py.
- for: M limit
- where: research/universal/layers_of_puzzles.md

### cube_by_layers
- cite: Egri-Nagy, Nehaniv, https://arxiv.org/abs/0908.3091
- says: A permutation puzzle has coordinates along a chain of subgroups (Theorems 1 and 2). Solving is setting the coordinates one after another. The pocket cube is worked out.
- read: theorems
- gives: Layers of reversible button puzzles. It gives no list of simple parts for the 3 by 3 by 3 cube.
- for: example
- where: research/universal/layers_of_puzzles.md

### feedback_needed
- cite: Gecseg 1965 and Esik, as reported in https://www.jucs.org/jucs_8_2/on_quasi_products_of/G_cseg_F.pdf and https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3242/3227
- says: No finite set of automata is complete without feedback, nor if each part may also look at itself. If each part may also look at the next one, automata with two states are enough.
- read: statements in later papers, the originals were not opened
- gives: The exact amount of feedback at which a finite list becomes enough, with names kept.
- for: M limit
- where: research/universal/layers_of_puzzles.md

### cascade_cost
- cite: Maler, Pnueli, Tight bounds on the complexity of cascaded decomposition of automata, FOCS 1990, https://www-verimag.imag.fr/~maler/Papers/decomp.pdf
- says: Layered builds have exponential size in the worst case, and a slider with n stops and two pushes already needs it.
- read: theorems, with damaged formulas
- gives: The cost of giving up feedback.
- for: cost limit
- where: research/universal/layers_of_puzzles.md

### reset_heights
- cite: Borelli and others, On cascades of reset automata, STACS 2025, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2025.20
- says: For each h there is a language that h two-state reset layers recognize and h-1 do not (Lemma 5.7).
- read: theorems
- gives: A statement close to `ratchet_latches`, for languages and not for puzzles.
- for: bound
- where: research/universal/layers_of_puzzles.md

### quotient_degree
- cite: Kovacs, Praeger, On minimal faithful permutation representations of finite groups, https://archives.maths.anu.edu.au/people/Kovacs/K084.pdf
- says: If G/N has no nontrivial abelian normal subgroup, its smallest faithful permutation degree is at most that of G (Theorem 1).
- read: theorem in a damaged scan
- gives: The lower bound in `layer_width`.
- for: bound
- where: research/universal/layers_of_puzzles.md

## For index/dead_ends.md

### finite_list_in_layers
- tried: Build every puzzle from a finite list of parts that never look back.
- why: A one-way wheel with a prime number of stops needs a part with that many positions.
- where: proofs/LayeredWheels.lean `prime_wheel` `no_finite_list`
- instead: Allow feedback (`feedback_needed`). For reversible puzzles forget the names of the moves (`two_parts_reversible`).
- for: M limit

### latches_remember_everything
- tried: Make the position a function of the last few buttons and the parity, so that latches and one toggle are enough.
- why: On a slider with four stops, two starting positions of the same parity can be kept apart forever, whatever the buttons do. At each step some button moves them without letting them meet.
- where: research/universal/layers_of_puzzles.md, partial work. This is a short argument that has not been written out.
- instead: Buttons that send every position home with one exception.
- for: M

## Partial work and open questions

1. **Second reading of `two_parts_reversible`.** It would show that reversible puzzles have exactly two raw parts in layers. First step: check the count of tokens, then prove in Lean that all groups have order 1, 2 or 4. Search for earlier work under road colouring.
2. **Can toggles alone build every reversible puzzle without names?** This would leave one raw part. Sliders work: n independent toggles, read by how many are on, are a slider with n+1 stops. First step: for groups of order 8 and 16 look for a three-coloring in which every fixed step changes the color and every element has steps to both other colors. That decides the triangle for these sizes.
3. **Which parts do one-way puzzles need when names are forgotten?** If all round trips have a length divisible by n, every prime of n is needed. This follows the proof of `fair_wheel` and is not in Lean for general puzzles. Guess: these primes, toggles and latches are enough. First step: a one-way wheel with one chord.
4. **Fewest two-position layers for a slider with n stops and two pushes, toggles allowed.** At least ceil(log2(n-1)) + 1. This would price a rail without feedback. First step: n = 4 and 5.
5. **Lean for `latch_in_layers`.** The first half needs only `rounds_settle`. The second half needs the extension of a one-to-one partial map of a finite set to a permutation.
6. **Towers of the library's own puzzles.** Not done, because most of their moves are blocked by other pieces. First step: `loop_lengths` on a small board.
7. **Read at the source:** Gecseg 1965, Esik, and the theorem of Kovacs and Praeger in a clean copy.
