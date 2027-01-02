# Changes to paste

Second reading of `research/words/every_group.md`. Verdict: RIGHT AFTER REPAIRS. The status becomes `reviewed`.

Files:

* `research/words/every_group.md` **replaces** the copy from the first round. It contains all repairs, the sharper lengths and a table to try by hand.
* `research/words/every_group_review.md` is new.
* `lab/every_group_review.py` and `lab/test_every_group_review.py` are new (about two seconds).
* `lab/every_group.py` and `lab/test_every_group.py` stay as they are.

The entries below replace those with the same name that were proposed with the note. Everything else proposed there (`quaternion_table`, `tables_to_order_26`, `cyclic_sylow_pass`, their rows and the Lean row) is not touched by this reading.

## (a) index/theorems.md

### one_pass_every_group
- status: reviewed
- where: research/words/every_group.md; research/words/every_group_review.md; lab/every_group_review.py
- says: For every finite group there are two permutations X, Y of finitely many slots such that X^t Y^t (XY)^(-t) returns every element at its own length, products included. One list of lengths serves all groups of order n. It can be 0, 4, 12, 36, ... or any list with 0 and without 3 that forms a Golomb ruler together with 1. One such list lies below 8n^2.
- limits: Rests on Agol's theorem on cubulated hyperbolic groups and on Haglund and Wise. No bound on the number of slots and no Lean proof. Every length other than 1 needs its own answer, so the challenge with six prescribed lengths stays open.
- for: word limit
- needs: virtual_haken special_actions

## (b) index/lean.csv

Nothing.

## (c) research/families.csv

The first row replaces the row `every_group` proposed with the note. The second is new.

```
every_group,One pass tables for every finite group,words/every_group.md,One list of lengths serves all groups,graph,permutations with a shared run length,choose lengths and undo to reset,whole output permutation,realize a group table,slots and lengths,proof,every finite group has a table in one pass at lengths fixed in advance and below eight times the square of its order,uses theorems on cubulated hyperbolic groups and gives no bound on slots,pass_gap power_barrier power_relations
six_length_planes,Four lengths with one answer force a flat plane,words/every_group_review.md,Why the six prescribed lengths stay out of reach,graph,triangle complex with a Sidon address list,develop labeled triangles,identity at four lengths,find two independent commuting elements,four equal answers,proof,the group of the six address challenge contains a free abelian group of rank two and is not hyperbolic,does not decide whether a finite host exists,power_barrier power_relations every_group
```

## (d) index/known.md

Do not add `agol_cubulated`. It repeats the entry `virtual_haken`, which needs a correction because Corollary 1.2 excludes virtually cyclic groups. New text of that entry:

### virtual_haken
- cite: Agol, The virtual Haken conjecture, Doc. Math. 18 (2013), https://arxiv.org/abs/1204.2810
- says: A hyperbolic group acting properly and cocompactly on a CAT(0) cube complex has a finite-index subgroup that acts specially (Theorem 1.1). Elements of finite order are allowed. If the group is not virtually cyclic it is linear (Corollary 1.2), and in every case it is residually finite.
- read: theorems
- gives: A way from an infinite negatively curved host to a finite permutation host, without a bound on its size.
- use: Build a square complex without flat planes, then quote this theorem. `one_pass_every_group` does this. The special subgroup acts freely when edges have trivial stabilizers.
- for: word
- where: research/words/every_group.md

New entries:

### special_actions
- cite: Haglund, Wise, Special cube complexes, Geom. Funct. Anal. 17 (2008), https://doi.org/10.1007/s00039-007-0629-4
- says: The fundamental group of a compact special cube complex is a group of integer matrices (Theorem 1.1). Special actions are defined by walls alone (Definitions 9.8 and 9.11), and a cocompact one has a subgroup of finite index that acts freely (Lemma 9.16).
- read: theorems
- gives: The step from `virtual_haken` to finite quotients.
- use: Say why the subgroup acts freely before using its quotient as a space.
- for: word
- where: research/words/every_group.md

### flat_plane
- cite: Bridson, On the existence of flat planes in spaces of nonpositive curvature, Proc. AMS 123 (1995) 223-235, https://www.ams.org/journals/proc/1995-123-01/S0002-9939-1995-1273477-8 and Bridson, Haefliger, Metric spaces of non-positive curvature, III.H.1.5
- says: A proper CAT(0) space with a cocompact group of isometries is hyperbolic exactly when it contains no flat plane.
- read: abstract
- gives: Hyperbolicity from a check of corners.
- use: For square complexes look at closed walks of length four in the links. The count in the note gives an explicit linear bound instead.
- for: word
- where: research/words/every_group.md

## (e) research/README.md, topic table

In place of the first row proposed with the note:

```
| Does every finite group have a table with one run length per request? | [Yes, by a complex of squares](words/every_group.md) · [Review](words/every_group_review.md) · [Two quaternion groups on 264 slots](words/two_quaternions.md) · [Two exchanged rows](words/swapped_blocks.md) |
```

## (f) research/open_questions.md

Replace the row "Every finite answer group in one pass at selected addresses?" by

```
| [How many slots does a table in one pass need?](words/every_group.md) | Every finite group has a table in one pass, at lengths fixed in advance and below 8n² for order n. [A second reading](words/every_group_review.md) confirmed the proof, which gives no number of slots. [Explicit tables](words/two_quaternions.md) exist for every group with at most 26 elements, for the product of two quaternion groups of order eight on 264 slots and for [all groups with cyclic Sylow subgroups](words/swapped_blocks.md). S₃ needs exactly five slots. [Two repetitions](words/power_tape.md) have explicit tables for every finite group. | (word) Write an explicit table for a nonabelian group of order 27. Then find a finite host for S₃ at the six lengths 0, 4, 10, 18, 23, 25 of the theorem, and from it a bound on the slots in terms of the group. |
```

In the row "A finite host for a six-address obstruction" add at the end of the middle column:

```
The [square complex](words/every_group.md) that settles free lengths does not apply, because 3 = 3 + 0 + 0 gives a triangle in one link and equal answers give double lines in the other. The group of the challenge [contains flat planes](words/every_group_review.md#why-the-six-prescribed-lengths-stay-out-of-reach), so it is not hyperbolic.
```

and at the end of its last column: "To use `virtual_haken` first add relations that kill the two commuting elements X^3Y^-7X^-3Y^7 and Y^-8X^2Y^8X^-2 or give them finite order, and check that the answer at 12 survives."

## (g) index/dead_ends.md

### hyperbolic_six_lengths
- tried: Show that the group of the challenge with the identity at 0, 1, 3, 8, 30 is hyperbolic and take a finite host from `virtual_haken`.
- why: Four different lengths with the same answer label the triangles of a flat plane, so the group contains two independent commuting elements of infinite order. This stays true when X, Y and Z get a large finite order.
- where: research/words/every_group_review.md
- instead: one_pass_every_group when every length other than 1 has its own answer. For the challenge add relations that remove the planes first.
- for: word

## Pointers in existing notes

`research/words/pass_gap.md`, as proposed with the note.

`research/words/power_barrier.md`, at the end of "What would settle the unrestricted finite case?", in place of the sentence proposed with the note: "When $3\notin P$ and the marks at the addresses other than $0$ and $1$ are different and not $1$, a finite quotient always exists, see [every finite group](every_group.md). The six addresses above fail both conditions, and [their group is not hyperbolic](every_group_review.md#why-the-six-prescribed-lengths-stay-out-of-reach)."

`research/words/power_relations.md`, after the example with $D(4)$ and $D(6)$: "A finite host has nine slots. Take $X=(1\,3\,5\,6\,9\,8\,7\,4\,2)$ and $Y=(4\,8)(7\,9)$. Then $D(4)=(1\,5)(4\,8)$ and $D(6)=(5\,9)(4\,8)$, see [the review of the finite case](every_group_review.md#small-cases)."
