# Changes for the index files

## research/open_questions.md

Replace the row "Hidden information with loose parts" by:

| [Hidden information in a small loose box](universal/hidden_loose.md) | Loose parts can keep a secret exactly, also when they turn. The hidden parts stay in closed rooms and the visible part carries the question to them (`question_moves`, `closed_rooms`, `loose_secret_box`). Every finite puzzle with a hidden state, reversible commands and yes or no answers is such a box with one visible ball. It may need n! homes for n hidden states, and about k·n^c rooms when each of k commands is allowed in at most c states or in all but c. In the [old box](universal/hidden_parts.md) loose guides give away which hidden slider blocks (`same_shadow`). | (B) Polynomially many rooms for commands that are allowed in about half of the states, with parts that turn. Start from the old box. Before each stop line compute the answer in one hidden slider and let only this slider stop the handle. Then show that all other sliders give way when they can tilt, which is what `one_stopper` in `proofs/HiddenLoose.lean` asks for. |

## INDEX.md

In the table of steps, row B, "Stands today": `opaque_box` with guided parts, `loose_secret_box` with loose parts, `fiber_tracking`, `hidden_games`. "Missing": Small size with loose parts.

## index/theorems.md, after `opaque_limits`

### closed_rooms
- status: lean
- where: proofs/HiddenLoose.lean `Twins.possible` `one_stopper` `swap_hidden` `plugs_keep` `stations_alike`; research/universal/hidden_loose.md
- says: A box with loose parts gives the same records of pushes and stops for two secrets when the hidden parts of different secrets lie in closed rooms that the visible parts have not entered. The same holds when an exchange of hidden parts alone carries one box to the other, or when only the fixed box and one hidden part that is the same for both secrets ever stop the visible parts. All play is included and nothing is estimated. Positions are arbitrary, so turning is included.
- limits: A push is refused only if no motion of the hidden parts lets it go on. Force, torque, sound, weight and friction are not in the record.
- for: B
- plain: hidden, secret, blind, unseen, feel

### question_moves
- status: lean
- where: proofs/HiddenLoose.lean `same_knowledge` `puzzle_box` `three_doors_shut` `three_doors_apart`; research/universal/hidden_loose.md; lab/hidden_loose.py
- says: Never move the secret, move the question. For every finite puzzle with a hidden state, reversible commands and yes or no answers, a visible runner walks among homes and gates. A gate is open exactly when the rules allow the command for the secret start. The runner can find out exactly what the rules tell, with two steps for each command. In any box with a closed room for each gate, two starts for which the rules give the same answers at all entered gates have the same records.
- limits: The solid box is `loose_secret_box`. Up to n! homes for n hidden states. Chance, unseen hands and one-way commands are not covered.
- for: B
- needs: closed_rooms
- plain: hidden, secret, blind, unseen, feel

### loose_secret_box
- status: written
- where: research/universal/hidden_loose.md; lab/hidden_loose.py; proofs/HiddenLoose.lean `three_doors_shut` `three_doors_apart`
- says: Every finite puzzle with a hidden state, reversible commands and yes or no answers is a fixed box in space with one loose visible ball and loose hidden balls in closed rooms. All motions are allowed. The player can find out exactly what the rules tell. When only the middle of each corridor is measured, the least travel that is enough for every start is the least price in the puzzle in which feeling is free. A flat box with three doors is drawn in coordinates. It was searched with all play for sliding parts, and it is proved for parts that turn.
- limits: No second reading. Lean has the records and the sizes for sliding squares. Size can grow like n!. How a hand reaches the ball is not treated. No friction, sound or weight.
- for: B
- needs: closed_rooms question_moves
- plain: hidden, secret, blind, unseen, feel

### same_shadow
- status: written
- where: research/universal/hidden_loose.md
- says: Two hidden stops at different places of one visible part that can turn a little are told apart by arbitrarily small motions, unless their contact regions have the same shadow along the push. When parts only slide they feel the same (`stations_alike`).
- limits: The hidden stop cannot yield any further. No friction.
- for: B limit

## index/dead_ends.md, after `silent_block`

### loose_opaque_box
- tried: Loosen the guides of the closed box for hidden information and keep its drawing.
- why: Labels that are blocked at the same line are blocked by different hidden sliders at different places of the plate. A small tilt of a loose plate tells them apart.
- where: research/universal/hidden_loose.md
- instead: question_moves, or one hidden slider that does all the stopping.
- for: B

### mirror_secret
- tried: Keep a secret by a mirror symmetry of the box that exchanges the two labels.
- why: The symmetry also mirrors what the player sees. In a slot with a loose visible block one push tells the side of the hidden block. No isometry leaves all positions of a part unchanged that has play in all directions.
- where: research/universal/hidden_loose.md; proofs/HiddenLoose.lean `mirror` `mirror_leaks`
- instead: closed_rooms, or an exchange of equal hidden parts.
- for: B

### coarse_reading
- tried: Hide a small difference between stops behind a bound on how well the player can feel.
- why: If every reading may be off by at most e, the largest reading of the later stop is still impossible for the earlier one. A chance leak remains for every e.
- where: research/universal/hidden_loose.md
- instead: closed_rooms, or a fixed scale with no mark near a stop.
- for: B

## index/known.md, near `blind_bartender`

### opacity_pairings
- cite: Zhang, Yin, Zamani, Opacity of nondeterministic transition systems: a (bi)simulation relation approach, https://arxiv.org/abs/1802.03321
- says: Suitable simulations and bisimulations between two finite or infinite systems carry over that an observer cannot tell a secret start or a secret state (Theorems 3.7, 3.14 and 3.18).
- read: definitions and statements
- gives: The general idea behind `Twins.possible` in `proofs/HiddenLoose.lean`. Solids, play and stops are not treated there.
- for: B
- where: research/universal/hidden_loose.md

### hidden_wall_maze
- cite: Hidden Crazy Maze, US patent 5145174 (1992), https://patents.google.com/patent/US5145174
- says: A sealed case hides the fixed walls of a maze. A steel ball is led through it by tilting, feeling and hearing.
- read: description
- gives: A puzzle whose secret never moves, as in `question_moves`. It says nothing about what the player can work out.
- for: B example
- where: research/universal/hidden_loose.md

## index/lean.csv

HiddenLoose,Twins.possible one_stopper swap_hidden mirror mirror_leaks stations_alike plugs_keep same_knowledge puzzle_box three_doors_shut three_doors_apart,A box of loose parts that may turn gives the same records of pushes and stops for two secrets as long as the visible parts enter only closed rooms about which the secrets agree; every finite puzzle with a hidden state and reversible commands is a runner among homes and gates that can find out exactly what the rules tell; a mirror symmetry of the box does not keep a secret,,B

## index/plain_words.md

Add to the line "hidden, secret, blind, unseen, feel": closed_rooms question_moves loose_secret_box same_shadow loose_opaque_box mirror_secret coarse_reading

## research/README.md

In the row "Can strategies survive hidden parts?" add: · [With loose parts](universal/hidden_loose.md)

## research/universal/subtheorems.md

In "Hidden information": The closed box for hidden information works with loose parts that may turn, at a size that can grow like n! (`loose_secret_box`, the solids are written and not in Lean). A small loose box is missing (step B).

## research/universal/hidden_parts.md

In section 7, "Guides are ideal", add: [Loose parts](hidden_loose.md) give this drawing away and are safe in another one.
