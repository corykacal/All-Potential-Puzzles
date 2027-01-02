# A part that is out never has to go back in

**Status:** Lean for everything marked so. Read a second time, see the end. **Unfinished:** solids that need no house rule. A written proof exists in the notes on taking apart, see below.

Take a puzzle of loose parts that only block each other, such as a burr, where every step can be taken back. However badly you have played so far, you can finish without putting any part back. This holds for every shape and every motion of this kind. It also tells exactly which take-apart puzzles exist, and each of them can be made from straight bars in one box, if one bar at a time is moved all the way.

Everything marked **Lean** is in [TakeApart.lean](../../proofs/TakeApart.lean).

**The same subject in `research/apart/`.** Parts 1 and 5 below are also proved in `proofs/OutSets.lean` (`no_dead_end`, `families_iff`, `single_families_iff`), see [removal_orders.md](../apart/removal_orders.md). For part 5 that file is stronger: a list of rules about pairs of parts plays every such family, also with groups that leave together. For part 3 the stronger statement is in [universal_take_apart.md](../apart/universal_take_apart.md). There positions may tell more than which parts are out, and play is free, with hidden bars in place of the house rule. But it is a written proof. Its Lean file, also named `TakeApart.lean`, has both directions for lists of rules about hidden bars. The step from those rules to solids is written and not yet in Lean. So part 3 here is the strongest exact statement with solids that Lean accepts, and the other one is stronger as soon as that step is done. Parts 2 and 4 are only here. Until both folders are filed, the other notes are in `handoff/open-questions/take-apart/`.

## The theorem

A position tells which of the n parts are out. A move takes parts out or puts parts back.

1. **No return is ever needed** (`never_back`, **Lean**). Suppose some parts could be brought out from the start. Then they can be brought out from every position that the player has reached, and no part that is out goes in again on the way. Parts may have any shape, turn, move in groups, shift around inside and be hidden.
2. **Building never needs a part to come out again** (`only_in`, **Lean**). If the puzzle comes apart completely, every reachable position is built from the loose parts by only putting parts in.
3. **The exact class** (`take_apart_iff`, **Lean**). Take a puzzle in which every move takes one part out or puts one back. Loose parts can show it exactly when moves can be reversed and a move stays possible when more parts are out. Every such puzzle is also a box with n straight bars. The box and the bars are connected solids made of unit cubes, and the bars only slide. The house rule of the box is to bring one bar all the way out, or all the way home, before you touch the next one.
4. **Solutions are short** (`out_first`, `short`, **Lean**). In the puzzles of part 3 a shortest solution may first take parts out and then put parts back. Each part goes out at most once and in at most once. So fewer than 2n moves are enough. This can't be improved. For bars that can only leave in one fixed order, taking out the last one alone needs exactly 2n-1 moves (**written** for every n, and computed for n up to 7). All others must be out when the last one leaves, and they must be home at the end. So each of them moves twice. Out in the order 1 to n and back in the order n-1 to 1 does it.
5. **What can come out without a return** (`single_families`, `union_families`, **Lean**). If parts leave one by one, the sets that can come out form exactly an antimatroid. That is a family that contains the empty set and all unions, and in which every other set has a part whose removal leaves a set of the family. If groups may leave together, every family with the empty set and all unions occurs, and no other. For groups this is shown here for the rules and not for solids.

The program [bar_box.py](../../lab/bar_box.py) builds the cubes. [test_bar_box.py](../../lab/test_bar_box.py) searches all slides of random boxes with up to four bars and compares them with the rules.

## Why it works

Play the same moves again, but leave out the parts that are already on the table. Nothing new is in the way, so every move still works. To finish from a bad position, first play your own moves backward without the parts that are out. Now the other parts are at home. Then play the known solution, again without the parts that are out.

The box is a small maze for bars, seen from the end of the bars. The bars lie at home at different heights. Each has one pin at the back and some teeth in front. Behind them is an empty half. In front of them stand upright slats with gaps, and behind the slats is a shaft that is open at the top.

A bar goes back, shifts lengthwise to choose a lane, goes down below all others, comes forward under the slats and rises in the shaft. Its pin now runs in the gap between two slats. The teeth of the other bars stick out into these gaps. So the bar passes exactly when no bar at home has a tooth in its lane. Each lane stands for one set of bars that must be out first. A bar with three lanes has three ways to become free.

## Where the difficulty of a burr comes from

Which part leaves next is never a trap. Three other things can be hard.

- **Moves inside.** The parts that are still in may need many shifts before the next one leaves. This is what the level of a burr counts.
- **Taking out one part and closing the puzzle again.** This goal needs returns, up to n-1 of them.
- **A part that helps.** A pusher, a weight or a latch is useful only while it is in. Then the law fails. `must_go_back` (**Lean**) gives the small example. A key blocks a bolt at first. When the key is out, the bolt moves halfway. Then the key has to go in again to push the bolt out. Every step can be reversed, and still the return can't be avoided. The latch of [OneLatch.lean](../../proofs/OneLatch.lean) helps in the same way, since it comes out only while a button is in.

## What was known

- Goldwasser and Motwani, [Complexity measures for assembly sequences](https://cs.slu.edu/~goldwasser/publications/IJCGA1999.pdf) (1999), note that a removal never spoils another removal and that there are no false dead ends (Observations 2 and 3). Their parts leave one after the other by given motions. They also show that the cheapest order is hard to find when a part has several ways out.
- Eppstein, [Parts assembly and the burr puzzle antimatroid](https://11011110.github.io/blog/2008/12/02/parts-assembly-and.html) (2008), lists the 24 states of a burr with six pieces and finds an antimatroid.
- Antimatroids are treated in Korte, Lovász and Schrader, Greedoids (1991). Dietrich, [A circuit set characterization of antimatroids](https://research.ibm.com/publications/a-circuit-set-characterization-of-antimatroids) (1987), describes them by minimal blocking rules. We know these two from summaries.
- Chen, Wang, Song and Bickel, [Computational design of high-level interlocking puzzles](https://infoscience.epfl.ch/record/296639/files/high-level_interlocking_puzzles.pdf) (2022), search for burrs with many moves before the first part leaves.

We searched the web for disassembly, reinsertion and antimatroids. No earlier result was found for parts 1 and 3 in this generality.

## What is not covered

- The box needs its house rule. If two bars may be halfway at the same time, one can pull back its teeth and let the other pass. In free play every puzzle of part 3 is played by parts that block in pairs (`pair_is`, **Lean**), but these parts live in an abstract space and not as solids.
- A part that is out is taken away. A crowded table is not treated.
- Gravity, friction, springs and gaps are not treated. A part that carries another one helps it, so the law can fail there.
- The plan in the proof gives every bar 2^n lanes. By `leaves_iff` one lane for each way to become free is enough.

## For a designer

**Building block:** a straight bar with one pin and some teeth. The teeth say whom it blocks, and the lanes say in how many ways it can become free. Changing a rule moves one tooth.

**To try:** add one helper to a burr of parts that only block. One bar has to be in to push a hidden bolt. Players learn that parts on the table stay there, and here this habit is wrong. By part 1, as long as every move can be reversed, only such a helper can force a return while you take a puzzle apart.

## Open

- Can these n bars alone, without hidden ones, play every puzzle of part 3 in free play? With hidden bars there is a written proof, see the top. First step: two bars with two lanes each, where a bar blocks from every place inside the box.
- Can a group that leaves together be added to the bars? For rules about pairs of parts `OutSets.lean` has it. First step: two bars that hook into each other and share one lane.
- Which puzzles can be shown when one part helps? First step: list all puzzles with two parts and one pusher.

## Second reading

Every definition and every main statement was read against this note. The Lean file and the test of the program were run again.

| Claim | Verdict |
|---|---|
| 1, 2, no return is needed | Right. The words "every step can be taken back" were missing in the first paragraph |
| 3, the exact class | Right. The box and the bars are real solids in Lean, and "can come out" is a search of all slides of one bar. The house rule is part of the statement and is now in the first paragraph |
| 4, fewer than 2n moves | Right, and sharp for every n. The note had only computed this up to 7 |
| 5, families | Right. Proved twice, see the top |
| `must_go_back` | Right as a list of states. It is not a drawn solid |

File name: two files are called `TakeApart.lean`. Not checked: the books on antimatroids, known from summaries.
