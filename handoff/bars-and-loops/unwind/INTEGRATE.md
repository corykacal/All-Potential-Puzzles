# How to merge unwind

New files: `research/unwind.md` (place it at `research/universal/unwind.md`, its links assume that), `lab/unwind.py`, `lab/test_unwind.py`, `proofs/Unwind.lean`, `proofs/UnwindBars.lean`. The folder `scratch/` is not meant for the repository.

`Unwind.lean` stands alone. `UnwindBars.lean` needs `PairGates.lean`, `StepGraphs.lean` and `Unwind.lean` in front of it, in this order. The note links to `planar_part.md` in the same folder. Drop the second table row and that link if that note is not merged.

## (a) index/theorems.md, section "Rules between pairs of bars"

### unwind
- status: lean
- where: proofs/Unwind.lean `corner_iff` `Play.unwind` `same_kind` `shortest` `shortest_unique` `shrinks_iff` `decides` `stacks_kind`; research/universal/unwind.md; lab/unwind.py
- says: Let parts move on tracks of any shape with arbitrary rules on one or two parts. Whether two steps can be exchanged depends only on the two gaps they cross. Every play becomes a shortest play of its kind by exchanges and cancellations alone, two plays from one pose are of the same kind exactly when they leave the same stacks of marks, and a closed play can be shrunk to nothing exactly when nothing is left.
- limits: One part moves at a time in whole steps, and both plays start in the same pose. Whether two closed plays turn into each other when the start may slide is not decided. That contains the question whether one pose can be reached from another (`rest_slides`), which is PSPACE-complete by three_position_hardness.
- for: A M

### unwind_cost
- status: written
- where: research/universal/unwind.md; proofs/Unwind.lean `work_le`; lab/unwind.py
- says: A play of L steps on a machine with N gaps in all is unwound with at most L(L-1)/2 comparisons, or with at most about LN stack operations. Two bars and L steps can force at least L^2/10 questions about single pairs of places, so length times number of parts is not enough when the rules have to be asked. Once the rules of n straight bars have been prepared as a table of first forbidden places, about L n log L operations suffice.
- limits: Only the first bound is checked in Lean.
- for: cost
- needs: unwind

### no_flips
- status: lean
- where: proofs/Unwind.lean `repeat_shrinks` `never_reverses` `rounds_fixed` `one_root`; research/universal/unwind.md
- says: With rules on one or two parts a closed play that cannot be shrunk stays so when it is repeated. It cannot be slid into its own reverse or into a different number of rounds. Two closed plays whose n-fold repetitions are of the same kind are of the same kind.
- limits: Parts with two coordinates break all of this, as the three rooms of `one_body` show.
- for: M limit
- needs: unwind

### pattern_counts
- status: lean
- where: proofs/Unwind.lean `counts_kind` `counts_decide` `count_append`; research/universal/unwind.md
- says: The signed number of ways to find a list of gaps among the steps of a play does not change under deformation, and all these counts together decide the kind of the play.
- limits: Lists in which a gap can reach an equal one are left out.
- for: O M
- needs: unwind

### unwind_bars
- status: lean
- where: proofs/UnwindBars.lean `play_iff` `homotopic_iff` `bars_kind`
- says: For straight bars with rules between pairs, plays and deformations written as lists of poses, as in StepGraphs, agree with plays and deformations written as lists of steps. So the test of `unwind` decides which plays of an exact pair machine deform into each other.
- for: M
- needs: unwind exact_projection

## (b) index/lean.csv

```csv
Unwind,same_kind shortest shrinks_iff stacks_kind repeat_shrinks never_reverses,With rules on one or two parts every play becomes a shortest play of its kind by exchanges and cancellations alone; stacks of marks decide the kind; a closed play that resists stays so when repeated and never slides into its reverse,,A M
UnwindBars,bars_kind homotopic_iff,The unwinding test decides which plays of straight bars with rules between pairs deform into each other in the sense of StepGraphs,PairGates StepGraphs Unwind,M
```

## (c) research/families.csv

```csv
unwind,Unwinding a play by exchanging and cancelling steps,universal/unwind.md,The shortest play of a kind,motion,parts on tracks with rules on one or two parts,move one part across one gap,whole list of steps,find a shortest play of the same kind and compare two plays,comparisons and stack operations,lean,exchanges and cancellations alone reach a shortest play and stacks of marks decide the kind,whole steps and a common first pose,guide_limit unwind_cost no_flips pattern_counts play_walk_lean
unwind_cost,How many looks at the rules unwinding needs,universal/unwind.md,The quick version and its cost,motion,two bars with unknown rules,ask about one pair of places,list of steps,find the least length of a kind,questions about pairs,proof,a play of L steps can force L squared over ten questions and length times number of gaps suffices while prepared rules of straight bars bring it to length times number of bars times a logarithm,worst case over arbitrary rules,unwind
no_flips,Repeated and reversed closed plays,universal/unwind.md,Repeating and reversing,motion,parts on tracks with rules on one or two parts,deform and slide the start,closed plays,tell rounds and directions apart,number of rounds,lean,a resisting closed play never shrinks when repeated and never slides into its reverse or another number of rounds,rules on one or two parts only,unwind guide_limit
pattern_counts,Signed counts of patterns in a play,universal/unwind.md,Counting patterns,motion,parts on tracks with rules on one or two parts,move one part across one gap,signed counts of lists of gaps,decide the kind without unwinding,pattern length,lean,all counts together decide the kind of a play,patterns without a gap that can reach itself,unwind no_flips
short_loops,Closed plays with at most six steps,universal/unwind.md,Repeating and reversing,motion,straight bars with rules between pairs,move one bar by one place,closed plays,shrink to nothing,number of steps,proof,every closed play of at most six steps shrinks and eight steps around one post resist,straight tracks only,unwind
```

## (d) index/known.md, new section "Plays as words"

### partly_commuting_words
- cite: Wrathall, The word problem for free partially commutative groups, Journal of Symbolic Computation (1988), https://doi.org/10.1016/S0747-7171(88)80024-5, and Crisp, Godelle, Wiest, The conjugacy problem in right-angled Artin groups and their subgroups, https://arxiv.org/abs/0802.1771
- says: In a group where some generators commute, reduced words are unique up to exchanges (Lemma 1 of the second paper, from Servatius), stacks of beads give a normal form, and the word and conjugacy problems take linear time for a fixed group.
- gives: The procedure behind `unwind`. Legality of plays and a cost in terms of the machine are not treated. The conjugacy algorithm alone does not answer when two closed plays slide into each other, because the connecting word has to be a legal play.
- for: A M cost
- where: research/universal/unwind.md

### state_complexes
- cite: Ghrist and Peterson, The geometry and topology of reconfiguration, https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf
- says: The fundamental group of a finite state complex embeds in a right-angled Artin group with one generator per kind of move (Theorem 5.7).
- gives: The group behind closed plays. Shortest plays in a class and procedures are not treated.
- for: A M
- where: research/universal/unwind.md; research/universal/guide_limit.md

### partly_commuting_series
- cite: Wade, The lower central series of a right-angled Artin group, https://arxiv.org/abs/1109.1722
- says: Sending a generator g to 1+X is injective from such a group into power series whose variables commute when the generators do (Corollary 4.8). The source is Droms, who derived that these groups are residually torsion-free nilpotent.
- gives: `pattern_counts` is the version with squares of variables set to zero. A two-sided order follows, and with it parts of `no_flips`.
- for: O
- where: research/universal/unwind.md

## (e) research/README.md, topic table

```text
| Which plays are the same up to harmless changes, and which is the shortest? | [Unwinding a play](universal/unwind.md) · [Lean](../proofs/Unwind.lean) · [Straight bars](../proofs/UnwindBars.lean) · [Procedure](../lab/unwind.py) |
```

Suggested place: after the row that links `guide_limit.md`.

## (f) research/open_questions.md, table "Universal theorem"

```text
| [Sliding the start of a closed play](universal/unwind.md) | For parts on tracks with rules on one or two parts, `unwind` decides whether two plays from one pose are of the same kind. Two closed plays that slide into each other have conjugate words. The converse also needs a legal connection, which is as hard as reaching a pose. | (A) Separate the two difficulties. Bring both plays to their shortest form around the loop, where conjugate words differ by exchanges and by moving the first step to the end. Then show that only the parts at rest still have to be brought from one pose to the other, by steps independent of the play. |
```

## (g) index/dead_ends.md

### parts_times_length
- tried: Unwind every play in a number of operations proportional to its length times the number of parts, asking the rules on the way.
- why: With arbitrary rules two bars and a play of 3n steps already need n(n-1) questions about pairs of places.
- where: research/universal/unwind.md
- instead: unwind_cost, which counts gaps in place of parts, or prepares the rules of straight bars first.
- for: cost

### reverse_by_pairs
- tried: Play a puzzle in which a loop equals its own reverse, or has finite order, with parts on tracks and rules between pairs.
- why: Such a closed play would be shrinkable already.
- where: proofs/Unwind.lean `never_reverses` `repeat_shrinks`
- instead: A part with two coordinates, as in `one_body`, or rules on three parts.
- for: M limit
