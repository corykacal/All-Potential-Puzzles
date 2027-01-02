# To integrate: three_copies

Files: `research/three_copies.md` goes to `research/universal/three_copies.md`; `proofs/ThreeCopies.lean` goes to `proofs/`;
`lab/three_copies.py` and `lab/test_three_copies.py` go to `lab/`.

## (a) index/theorems.md

### three_copies_keep_loops
- status: lean
- where: proofs/ThreeCopies.lean `circuit_keeps_loops` `circuit_plates_and_rods` `any_rules_keep_loops` `any_plates_and_rods` `circuit_three_parts` `three_copies` `hidden_joined` `every_flip`; research/universal/three_copies.md; lab/three_copies.py
- says: If a circuit of g NAND gates recognises the legal settings of n switches, a machine with 48n+24g+15 hidden two-position pieces and 84n+48g+25 rules of at most three pieces shows exactly the legal settings, joins all hidden settings over one setting, plays every solution from every state with no extra visible move, and has the same loops: two plays with the same ends deform into each other, with independent moves swapped on legal squares, exactly when the solutions they show do. The circuit of the rule alone is used, at the four corners of a stored face of dimension at most two. The same with 48n+24g+15 hidden plates and 84n+48g+25 rods when every condition is about one plate and one rod. A rule written by f rules of at most three pieces with hidden pieces W that may jam, t of them on three pieces, needs 48n+24|W|+12t+15 hidden pieces and 84n+12f+24|W|+12t+13 rules. The general reason covers every kind of written proof with six properties.
- limits: Logic only. Loops only, not holes of higher dimension. Hidden moves are not counted. The numbers are exact for this machine and not shown to be least.
- for: M
- needs: loops_kept compact_lean compact_topology

### two_copies_lose_loops
- status: lean
- where: proofs/ThreeCopies.lean `two_copies_fail` `two_faces_fail`; research/universal/three_copies.md
- says: In the machine with two copies, three different nested correct proofs for one setting give a round trip of hidden moves that cannot be shrunk. So two copies with stored faces never keep the loops of a puzzle that has a legal square, and three is the least number of copies for this construction.
- limits: For machines of this kind. Other machines with other hidden pieces are not excluded.
- for: M limit
- needs: three_copies_keep_loops

### three_part_contacts
- status: written
- where: research/universal/three_copies.md; proofs/ThreeCopies.lean `circuit_three_parts`
- says: For pieces with two places, 84n+48g+13 rules on three pieces are enough to keep the solutions and all loops of a rule with n switches and a circuit of g NAND gates, next to twelve rules on two pieces (Lean). Under the exponential time hypothesis the order n+g is right: no method that runs in time 2^o(n+g) turns every circuit into a machine with only o(n+g) rules on three pieces, even if it only has to show the legal settings (on paper).
- limits: Pieces with two places only. The lower bound is conditional and speaks of methods that treat every circuit, not of one single puzzle.
- for: M limit
- needs: three_copies_keep_loops

## (b) index/lean.csv

ThreeCopies,circuit_keeps_loops circuit_plates_and_rods circuit_three_parts any_rules_keep_loops any_plates_and_rods three_copies one_class hidden_joined every_flip cut_keeps two_copies_fail two_faces_fail,A circuit of g NAND gates on n switches becomes a machine with 48n+24g+15 hidden pieces and 84n+48g+25 rules of at most three pieces with the same solutions and the same loops when independent moves may be swapped; the same with plates and rods and contacts between pairs; two copies lose loops as soon as a square is legal,CompactMachine LoopsKept,M

## (c) research/families.csv

three_copies,Three copies keep every loop,universal/three_copies.md,Can a small machine keep the loops when independent moves may be swapped?,logic,legal settings of switches given by a circuit,flip one switch,visible switches,same solutions and the same loops,hidden pieces and rules,Lean,48n+24g+15 hidden pieces and 84n+48g+25 rules suffice and two copies fail at the first legal square,loops only and hidden moves are free and no solid parts,compact_compiler loops_kept

## (d) index/known.md

The entry `state_complexes` exists. In `where` add `; research/universal/three_copies.md`, and at the end of `gives` add "Their rule for squares, two independent moves that are both possible, is the one of `three_copies_keep_loops`. Circuits are not treated."

## (e) research/README.md

In the table under "Toward one universal theorem", after the row of the compact compiler:

| Can a small machine keep every loop of a puzzle? | [Three copies](universal/three_copies.md) · [Lean](../proofs/ThreeCopies.lean) |

## (f) research/open_questions.md

Replace the row "Idle loops in the small machine" by:

| [Idle loops in the small machine](universal/three_copies.md) | Solved for loops in logic: three copies with a stored face of dimension at most two keep the loops with 48n+24g+15 hidden pieces and 84n+48g+25 rules on three pieces, from the circuit of the rule alone, and as many plates and rods with contacts between pairs only (`three_copies_keep_loops`, Lean). Two copies fail at the first legal square (`two_copies_lose_loops`, Lean). If every part has one direction and contacts are between pairs, idle loops are unavoidable for the rule that at least one of three switches is on (`idle_loop`). | (M) Lower the numbers of pieces and rules, or show a lower bound for the price of keeping squares. For parts with two places each, 84n+48g+13 contacts between three parts are enough, and the order n+g is right under the exponential time hypothesis (`three_part_contacts`). For parts with one direction and more places, find the fewest contacts between three parts that remove every idle loop. Put holes of dimension two in Lean with four copies. |

## (g) index/dead_ends.md

Change the entry `two_copies_full_square`: in `where` add `proofs/ThreeCopies.lean two_faces_fail; research/universal/three_copies.md`, and in `instead` add "three_copies_keep_loops when only loops matter".

## (h) index/plain_words.md

In the line "loop, loops, ring, knot, rope, string, cord" add `three_copies_keep_loops` after `loops_kept`.
