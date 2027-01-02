# One knob and snapping parts play every finite puzzle

Status: points 1 to 7 are accepted by Lean. Point 8 is written and rests on one Lean lemma. It proves that such a machine exists and is no plan for building one. Read a second time, see the last section.

The player has one knob and turns it up or down. Inside are parts that snap between two places. They are joined in pairs by springs. Such a machine can play every finite puzzle, also with one-way moves. It needs no second knob, no button and no latch. If no snap may stay hidden, the knob can play less, and the exact limit is known too. If the parts only help each other, the machine can't even count to two.

Everything marked **Lean** is in [OneKnob.lean](../../proofs/OneKnob.lean). Put [Motion.lean](../../proofs/Motion.lean) in front of it.

## The model

A part is down or up. The force on it is the push of the knob plus the push of every joined part that is up. It snaps up when the force reaches `hi` and snaps down when the force has dropped to `lo`, and `lo` is below `hi`. Between the two it stays where it is. So it remembers where the knob has been.

All springs push equally in both directions. The knob pushes every part with the same strength, some up and some down, as the two arms of a lever do. It is turned in small notches between two stops. After each notch the parts snap until all rest. The player sees a reading of the parts.

## The theorems

1. **One knob is as good as any finite mechanism** (`one_knob`, **Lean**). A mechanism of any kind is like a machine with one knob, finitely many snapping parts and springs between pairs exactly when it is like a mechanism with finitely many states.
2. **Every finite puzzle** (`every_puzzle`, **Lean**). A puzzle with N positions needs at most 3N(N+2) parts. The number of visible changes equals the number of moves. The puzzle may have one-way moves and any number of moves at each position.
3. **No hidden snaps** (`loud_knob`, **Lean**). Ask that every snap changes what is seen and that each notch has one outcome. Then one knob plays exactly the finite puzzles with these two properties:
   - no position has more than two moves,
   - from every position one can come to a position with at most one move.

   At most 6N parts are needed.
4. **Counting strokes** (`stroke_counter`, **Lean**). At most 6m parts count full strokes of the knob from 0 to m-1 and begin again. For m = 2 this is the push-push ballpoint pen. Strokes that turn back on the way are not treated.
5. **Helping parts forget** (`return_point`, `ends_decide`, **Lean**). Suppose a part that is up never makes it harder for another one to be up, and the knob pushes all parts the same way. Start at rest with the knob at a, stay between a and b, and end at b. The final pose depends on nothing else, not even on the order of the snaps. So going back to a turning point brings back the whole pose. (Lean has this for snaps with the property `Helping`. Springs that only push up have it, which is clear and not in the file.)
6. **Helping parts can't count** (`no_counting`, **Lean**). After the first stroke between two fixed ends, every further stroke does the same.
7. **Parts without springs** (**Lean**). Call j easier than i if it snaps up no later and down no earlier.
   - A pose comes up exactly when, with every part that is up, all easier parts are up (`occurs_iff`).
   - All 2^n poses come up exactly when the threshold intervals are strictly nested in pairs (`all_occur_iff`).
   - If both thresholds grow in the same order, only n+1 poses come up (`chain_occurs_iff`).
8. **Poses of a counter** (**written**). A pose that rests at both stops, and so for springs also in between, is not moved by a stroke (`no_double`, **Lean**). So a counter up to m > 1 has m poses at the lower stop and m other ones at the upper stop. With k parts this gives 2m <= 2^k.

## Why it works

**A plan with two commands.** Write down places with at most one next place for "up" and one for "down". If nobody can go up for ever or down for ever, heights for the knob can be chosen that fit. Nothing else is needed.

**Any puzzle as a plan.** While the knob rises, hidden parts count how far it came. When it turns back from level k, the machine makes the move to position number k - 1, if the puzzle allows this move. One level above all others is free. Turning back from there does nothing, so a wrong choice can be taken back.

**A plan as parts.** Each place has one part, and exactly one of these is up at rest. Between a place and its next place sits a go-between. When the knob comes far enough, four snaps follow by themselves: go-between up, old part down, new part up, go-between down. At every moment exactly one part wants to snap. So there is no race (`Plan.avalanche`).

**Why go-betweens.** With one part for each place and equal springs in both directions, the heights would have to fall along a loop that goes up and down by turns (**written**, for this layout only). The go-betweens remove this. The hand on the knob pays the energy.

**No hidden snaps.** At the upper stop only turning down is left, so at most one move is possible there. This is why the second property is needed. It is enough because each position can be there twice. In one copy turning up leads to the next narrow position, and in the other one turning down does.

## The same in the language of boxes

`one_knob` uses the word Small from `Motion.lean`. The box of sliding solids with one latch ([OneLatch.lean](../../proofs/OneLatch.lean)) plays every finite puzzle as well. So a knob with snaps adds no new puzzles to that box. It does without the latch as a separate house rule, because a snap is one-way by itself. It also replaces many handles by one.

## What was known

- Return point memory for helping parts: [Sethna, Dahmen and others](https://arxiv.org/abs/cond-mat/9210018). The proof here follows their idea that one history never overtakes another.
- Terzi and Mungan, [State transition graph of the Preisach model](https://arxiv.org/abs/2001.08486): the number of poses of independent parts is the number of increasing subsequences of a permutation. [The Preisach graph and longest increasing subsequences](https://arxiv.org/abs/2004.03138) gives the number of turns that a pose needs.
- [Keim and Paulsen](https://arxiv.org/abs/2101.01240) found parts that need several strokes to come back. [Meulblok and van Hecke](https://arxiv.org/abs/2505.09517) report that two strokes or more need three parts, and four if the links are mutual. There the knob pushes all parts the same way.
- Teunisse and van Hecke, [Transition graphs of interacting hysterons](https://arxiv.org/abs/2404.11344), give an exact test for a wanted response to one knob: thresholds exist exactly when the inequalities have no circle (entry `response_graphs` in [known.md](../../index/known.md)). Liu and others, [Controlled pathways](https://pmc.ncbi.nlm.nih.gov/articles/PMC11145188/) (2024), run small automata on three coupled snapping parts with pulses of different height. That is the idea of point 1 in an experiment. They do not claim every automaton in the text that was read.
- [Sima and Orponen](https://doi.org/10.1162/089976600300014791) show that an outside clock makes symmetric analog neural networks universal. The knob is such a clock.
- No earlier source for theorems 1 to 3 was found in a short web search and in the indexes of this repository.

## What is not covered

Forces are ideal, and the machine of the proof is far from a real one. For N positions it has up to 3N(N+2) parts, a spring between every two of them, a knob with 20(N+2)^2 + 21 notches, and springs that push up to 200(N+2)^2 + 200 times as hard as the smallest difference that decides. For N = 3 these are 45 parts, 990 springs, 521 notches and a factor of 5200. A printed version needs a better layout. Springs of both kinds, helping and hindering, [have been built](https://arxiv.org/abs/2409.07726) for a few parts. Snaps are instant and have no swing. The parts are not given as solids. The machine starts at rest in a pose from a given list. If all positions can be reached from one, one starting pose is enough. The numbers of parts are upper bounds.

## For a designer

- **The building block.** One knob whose *turning points* are the moves. How far you go before you turn back is the choice. Solids without a latch can't do this, because everything they do can be taken back step by step.
- **To try.** A box with one knob and a small window. Turn up to a click of your choice, turn back, and the picture in the window moves. Let some clicks do nothing. A player finds out slowly that the way back matters and the way up only chooses.
- **Warning.** Parts that only help each other make a dull puzzle, since every full turn wipes out the past. At least one part has to hinder another one.

## Open

- What is the least number of parts for a counter up to m when the knob may push some parts the other way? First step: list all orders of the thresholds for two and three parts.
- Can 3N(N+2) be brought down to a multiple of N plus the number of moves? First step: give each position only as many levels as it has moves, plus two.

## Second reading

| Claim | Verdict |
| --- | --- |
| 1, 2, `one_knob`, `every_puzzle` | Right. The direction "no more than finite" is easy, and the other one has the content. Each notch has one outcome, so no race is hidden. |
| 3, `loud_knob` | Right. Both conditions can fail, and both are needed by the proof. |
| 4, `stroke_counter` | Right for full strokes. |
| 5, 6, `return_point`, `no_counting` | Right. They say nothing about parts that hinder each other. |
| 7, parts without springs | Right. All parts are down and the knob is below all thresholds at the start. |
| 8, 2m ≤ 2^k | The argument was checked and holds. |
| "A few" parts, "some" are joined | Wrong for the machine of the proof. The numbers are now in the text. |

One more web search found no earlier statement that every finite automaton is played by such parts. In the Lean file only the title was changed. It was run again after `Motion.lean` and uses only the three usual axioms.
