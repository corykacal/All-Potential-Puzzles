# Changes to paste

Files: `research/words/every_group.md`, `research/words/two_quaternions.md`, `research/words/swapped_blocks.md`, `lab/every_group.py`, `lab/test_every_group.py`, `lab/two_quaternions.py`, `lab/test_two_quaternions.py`, `lab/swapped_blocks.py`, `lab/test_swapped_blocks.py`, `proofs/TwoQuaternions.lean`. The files `two_quaternions.py` and `test_two_quaternions.py` replace the earlier copies.

## (a) index/theorems.md

Replace the entry `quaternion_table` and add the other three.

### one_pass_every_group
- status: written
- where: research/words/every_group.md
- says: For every finite group there are two permutations X, Y such that X^t Y^t (XY)^(-t) returns every element at its own length, products included. The lengths 0, 4, 12, 36, ... serve all groups of the same order.
- limits: Uses Agol's theorem on cubulated hyperbolic groups and gives no bound on the number of slots. Lengths prescribed without the Sidon condition are not covered.
- for: word limit

### quaternion_table
- status: lean
- where: research/words/two_quaternions.md; proofs/TwoQuaternions.lean
- says: One pass with two fixed controls returns all 64 elements of the product of two quaternion groups of order eight, products included, at lengths of our choice. A model has 264 slots.
- limits: Lengths reach 12.5 million. Least slots and lengths are unknown. The step from matrices to slots is a written argument and is not in Lean.
- for: word example

### tables_to_order_26
- status: written
- where: research/words/two_quaternions.md
- says: Every group with at most 26 elements has an explicit table in one pass. A matrix block can be merged with a clock, which settles the Pauli, modular and semidihedral groups of order 16 on 96, 192 and 640 slots.
- limits: No explicit table is written for the two nonabelian groups of order 27.
- for: word example
- needs: cyclic_sylow_pass

### cyclic_sylow_pass
- status: written
- where: research/words/swapped_blocks.md
- says: Every finite group whose Sylow subgroups are cyclic is returned by one pass at the even lengths below twice its order, each element exactly once. Order 21 needs 14 slots and can be tried by hand.
- limits: Two such tables side by side are not independent if their orders share an odd prime.
- for: word example

## (b) index/lean.csv

```
TwoQuaternions,one_pass,"One pass of two fixed elements of a finite group returns the product of two quaternion groups of order eight, products included",ThreePass,word
```

## (c) research/families.csv

```
every_group,One pass tables for every finite group,words/every_group.md,One list of lengths serves all groups,graph,permutations with a shared run length,choose lengths and undo to reset,whole output permutation,realize a group table,slots and lengths,proof,every finite group has a table in one pass at lengths fixed in advance,uses a theorem on hyperbolic groups and gives no bound on slots,pass_gap power_barrier power_relations
two_quaternions,Two quaternion groups in one pass,words/two_quaternions.md,Merging the sign with a clock,graph,264 slots in two blocks,choose lengths and undo to reset,whole output permutation,realize a group table,slots and lengths,lean,the product of two quaternion groups has a table and every group with at most 26 elements has an explicit one,lengths up to 12.5 million and no least size claimed,pass_gap every_group swapped_blocks
swapped_blocks,Two rows that every move exchanges,words/swapped_blocks.md,Two turning rows,graph,two rows of residues,run both moves to an even length,whole output permutation,realize a group table,slots and lengths,proof,every finite group with cyclic Sylow subgroups is read at the even lengths below twice its order,products of such groups with a common odd prime are not covered,pass_gap two_quaternions
```

## (d) index/known.md

### agol_cubulated
- cite: Agol, The virtual Haken conjecture, Theorem 1.1 and Corollary 1.2, https://arxiv.org/abs/1204.2810
- says: A hyperbolic group acting properly and cocompactly on a CAT(0) cube complex is virtually special and linear.
- gives: Finite quotients that keep chosen elements apart. It turns an infinite host made of squares into a finite kit, without a bound on its size.
- for: word limit
- where: research/words/every_group.md

## (e) research/README.md, topic table

```
| Does every finite group have a table with one run length per request? | [Yes, by a complex of squares](words/every_group.md) · [Two quaternion groups on 264 slots](words/two_quaternions.md) · [Two exchanged rows](words/swapped_blocks.md) |
```

## (f) research/open_questions.md

Replace the row "Every finite answer group in one pass at selected addresses?" by

```
| [How many slots does a table in one pass need?](words/every_group.md) | Every finite group has a table in one pass, at lengths fixed in advance. The proof gives no size. [Explicit tables](words/two_quaternions.md) exist for every group with at most 26 elements, for the product of two quaternion groups of order eight on 264 slots and for [all groups with cyclic Sylow subgroups](words/swapped_blocks.md). [Two repetitions](words/power_tape.md) have explicit tables for every finite group. | (word) Write an explicit table for a nonabelian group of order 27, then bound the slots in terms of the group. |
```

In the row "A finite host for a six-address obstruction" add at the end of the middle column: "The [square complex](words/every_group.md) that settles free lengths does not apply, because 3 = 3 + 0 + 0 gives a triangle in a link."

## Pointers in existing notes

`research/words/pass_gap.md`, after "In particular $Q_8$ works on 48 slots, but $Q_8\times Q_8$ is impossible in this family." add "Controls of smaller order do read it, see [two quaternion groups](two_quaternions.md)." Replace "The [unrestricted finite-host problem](power_barrier.md) remains open here. Its prescribed six lengths present a separate question." by "With arbitrary controls [every finite group has a table](every_group.md). The [six prescribed lengths](power_barrier.md) present a separate question, which remains open here."

`research/words/power_barrier.md`, at the end of "What would settle the unrestricted finite case?" add "When the lengths other than 0 and 1 are multiples of 4 and carry different elements other than 1, a finite quotient always exists, see [every finite group](every_group.md)."
