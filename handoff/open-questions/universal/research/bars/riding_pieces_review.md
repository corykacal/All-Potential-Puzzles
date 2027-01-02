# Second reading of "Hidden pieces that ride"

**The counts in [hidden pieces that ride](riding_pieces.md) hold: one rider for three switches, two fifths of k rounded up when pieces ride on switches only, and three for every k from six on when they may ride on each other. Lean now checks the last two for every k. Four things need a correction. The Lean file as handed over stops with errors in its second half, the example in the section on idle loops is wrong, the blocks for two hands do have idle loops, and Theorem 6 needs clauses on three different switches. Each has a short repair, given below.**

The note, its program and its Lean file were read line by line. The machines were also built again from the text alone by a separate program, without using the code of the note. The counts were derived a second time before the note was seen, and the numbers agree.

## Verdict for each statement

| Statement | Verdict |
|---|---|
| Three switches, one rider, 12 legal poses | Right. In Lean as `middle_exact` of [HiddenRiders](../../proofs/HiddenRiders.lean) |
| Theorem 1, along the carrier nothing is gained | Right. One sentence should be added for long strokes, see below |
| Theorem 2, at least 2k/5 for k ≥ 4 | Right, and in Lean twice: `two_fifths` of [RidingPieces](../../proofs/RidingPieces.lean) and, in another model with its own proof, `flat_bound` of HiddenRiders |
| Theorem 3, the machine with 2k/5 riders | Right. Built again from the text for k = 4 to 9 and exact in each case. The number is in Lean for every k as `least_riders`. The Lean machine is the variant in which riders still meet while their carriers are on |
| Theorem 4, three pieces for every k | Right, in Lean as `hands_exact` |
| Theorem 4, two pieces serve at most five switches | Right, now in Lean as `least_stacked` |
| Theorem 4, one piece | Right. "Exactly for k ≤ 3" is meant for a piece that may ride on a switch. On the room one piece fails already for k = 3, as the table says |
| Lemma and Theorem 5, no idle loop | Right for the machines of Theorems 3 and 4. It does not cover the blocks for two hands |
| Example before the lemma | Wrong, repaired below |
| Theorem 6, one rider for each clause | Right if the three literals of a clause belong to three different switches |
| Theorem 7, four blocks | Right. The flood gives the 12 poses again, and the formula for the space of continuous positions was derived again from the coordinates |
| Two hands as blocks | Right as a statement about poses. Checked by flood for k = 3 and 4 with 120 and 448 arrangements, which agrees with the count $k2^k(2k-1)$ |
| Searches with one hidden piece | Rerun with the same answers. The list of cases is complete |
| The puzzle with five switches | Right. Four moves, one way |

## The lower bound 2k/5

The step that carries the proof is the restriction to poses in which all carriers are off. Three points were checked with care.

1. *The smaller machine is exact.* A hidden step keeps every switch. So the path that joins two poses of one setting stays inside the restriction. A change of a switch that carries nothing keeps the carriers off as well.
2. *All its rules are rules for pairs.* A rule of a rider with a third part sees the rider, its carrier and that part, and the carrier is held at 0. A rule of two riders on different switches sees two carriers, both held. A rule between a rider and its own carrier, or the room, becomes a condition on the place of the rider alone.
3. *Few switches left.* The count for fixed tracks needs three switches. If at most two are left, then $m\ge k-2\ge2k/5$ for $k\ge4$. For $k=3$ this fails, and there one rider is indeed enough.

The bound counts all hidden pieces, those on fixed tracks too. It does not ask whether two riders on different switches may meet. That matters, as the next paragraph shows.

**An addition.** If nothing rides on a hidden piece and no two hidden pieces ever meet, then k is at most 3, whatever the number of hidden pieces (`never_meet` of HiddenRiders). With all switches off some piece must have no place at all, since otherwise the free places of all pieces together would be a legal pose. That piece alone is then exact for the whole rule, and `flat_bound` with $m=1$ gives $k\le3$. So every machine of Theorem 3 needs contacts between riders, each of which sees four parts. Two hands need no such contact.

## The machine with three pieces

At base 0 the rider $v$ must be at a switch that is on and $u$ is free, at base 1 the other way round. All off is impossible in both cases. A switch that is on blocks nothing. From any pose the free rider can go to a fixed switch $j$ that is on, the base changes, the other rider goes to $j$ too. So all poses of a setting are joined to one. Both rules see the base, one rider and one switch, which is allowed because the riders sit on the base. Nothing in the argument depends on k. That two pieces are too few needs six switches: one may be the carrier, and five points of a plane grid cannot all be joined without crossing.

## Corrections

**The Lean file.** With Lean 4.12.0 `hands_exact`, `no_five` and `two_fifths` pass. `mix_cases`, `mix_some`, `crew_up`, `crew_legal`, `crew_exact` and `least_riders` stop with errors. A lemma `Bool.or_eq_true_iff` does not exist in this version, one `subst` is refused, and two rewritings have the wrong target. None of this touches the idea. The repaired file is [RidingPieces.lean](../../proofs/RidingPieces.lean). It also has the new theorem `least_stacked`, which states what it means for hidden pieces to ride on each other and proves that three is the least number for every k from six on. All its theorems depend only on propext, Classical.choice and Quot.sound.

**The example before the lemma.** The note says that with 1 and 3 on, 2 off and the rider at 0 the three steps "turn off 3, move the rider, turn off 1" span squares in pairs and no cube. But the last step is illegal there, because the rider at 0 needs switch 1 while 2 is off. An example that works has all three switches on and the rider at 1. The steps are "turn off 1", "turn off 2" and "move the rider to 0". Any two of them span a legal square. All three together lead to the rider at 0 with 1 and 2 off, which is illegal. The rule that forbids it sees the rider, its carrier and one switch.

**Idle loops in the blocks for two hands.** The opening says that the machines given have no idle loop. The blocks for two hands have closed places between the locks, and these make loops. With all switches on, the rider in the locks can only stand at one of the k locks, so the remaining space is k segments at base 0 and k at base 1, joined by $k^2$ edges. That leaves $(k-1)^2$ idle loops. The program confirms 4 for k = 3 and 9 for k = 4.

The repair is to leave the closed places out. Put fork $j$ and its locks into column $x=j$ instead of $x=2j$, and let windows and hollows end at $k-1$ instead of $2k-2$. Then the blocks have exactly the 72 and 256 poses of two hands for k = 3 and 4, in the same flood with all group steps. All parts are still in one piece and drop in from above, and the space is the one of Theorem 5, without idle loops. The box is shorter too. For larger k this rests on the same argument as in the note: the forks fill their row completely, so none can move sideways.

**Long strokes in Theorem 1.** The fact about intervals is used for poses with all switches but $i$ and $j$ off. If the stroke of a switch is longer than one place, a value of $z_b$ may be taken only while this switch is on its way. So for long strokes these in-between positions have to be counted among the poses. All other facts remain true for them. For strokes of one place nothing is missing.

**Theorem 6.** A clause that names one switch twice is either always true or a shorter clause. It has to be simplified first. Otherwise the rider would sit on a switch that it also meets.

## What was not read

The drawings of other notes, the theorem `printed_iff_whole` behind the sizes for printing, and the theorem on idle loops for fixed tracks were used as stated in the library. Nothing has been built. Tilting, friction and how a hidden rider is moved by hand are open, as the note says.

## Reproduce

~~~console
python -B lab/riding_pieces.py
python -B lab/test_riding_pieces.py
lean proofs/RidingPieces.lean
lean proofs/HiddenRiders.lean
~~~
