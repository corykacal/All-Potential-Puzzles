# One weight and a box that turns over replace the latch

**Status:** Lean. Read a second time, see the end. **Unfinished:** weight and plates are not one list of cubes yet. The theorem that this note shares with the pawl, the magnet and the snap is in [one_way_parts.md](one_way_parts.md).

Solid parts that only block each other can't make a one-way move. Add one weight that nobody touches, and let the player turn the box over. Then every finite puzzle can be played, also with one-way moves. The weight needs three heights. With two heights nothing is gained. Without turning over, one-way moves are possible only where no round trip leads back.

## The theorem

All five parts are accepted by Lean in `proofs/OneWeight.lean`, which uses only `proofs/Motion.lean`. Part 6 is in `proofs/OneWayParts.lean`.

The model. The hand moves some parts, and each such move can be taken back. The weight has whole heights. It keeps its height while the hand pushes, and then it falls as far as there is room. Turning the box over reverses the fall. The player sees the other parts and not the weight. The other parts touch the weight, but nothing tells them which way up the box is.

1. **Enough** (`one_weight`). Every finite puzzle with N positions is such a box with one weight. The weight has three heights and the other parts have 3N arrangements. From every state, plays that change the shown position k times match solutions with k moves.
2. **Two heights fail** (`two_heights`). If the weight has only two heights, every play can be taken back with the same number of changes. So such a box plays reversible puzzles only.
3. **Without lifting** (`only_falling`). Suppose that weights only fall, and nothing lifts them or turns the box. Then a finite puzzle can be played exactly when every move that lies on a round trip can be reversed. This holds for any number of weights, and one weight is enough.
4. **The latch rule** (`weight_is_latch`). Take any parts with a latch and a button. The rule "the latch comes out only while the button is in" can be dropped when the weight is added. The two mechanisms are `Alike`, so everything that can be done with one can be done with the other.
5. **Solid parts** (`solid`). The latch is a domino, the button has four cubes and the weight five. They lie in a hollow of eighteen cubes. Exactly the wanted arrangements fit, among all shifts by whole cubes.
6. **The whole box** (`OneWayParts.weight_box`). The box of `proofs/OneLatch.lean` with 3N^2 + 4N - 8 sliding solids and this one weight in place of the latch rule is every puzzle with N positions, N at least 3.

So one weight, three heights and two poses are the least, as long as the hand does not lift the weight and no other part feels which way up the box is.

## Why it works

The latch sits in a notch of the weight and holds it in the middle. When the latch goes in, the weight is free and falls to one end. It does not stop in the middle, so the notch is no longer in front of the latch. The latch is stuck on both sides, with the box on its feet or on its head.

To free the latch, the button closes the top while the weight is at the bottom. Then the box is turned over. The weight falls and stops at the middle, where the latch can come out.

| Latch | Button | Weight, upright | Weight, turned over |
| --- | --- | --- | --- |
| out | out or in | middle | middle |
| in | out | bottom | top |
| in | in | bottom | middle |

The latch can move out only from the last cell of the table.

With two heights both are ends of a fall. Whatever fell can be brought back by turning the box over, so the step can be taken back. Without turning over, the sum of all heights never grows. After enough round trips it stays the same for a whole round. Then nothing fell in this round, and each of its steps can be taken back.

## What was known

- `proofs/OneLatch.lean` shows that one latch is enough for all finite puzzles, and that without it solid parts never make a one-way move. The latch is a house rule there.
- `proofs/FallingLatch.lean` has a domino that falls behind a bolt in an upright box. The hand lifts it with the button. Here the hand lifts nothing, turning the box is allowed at any time, and the least number of heights is known.
- Gravity has been studied in puzzles where blocks drop, for instance in [Defying Gravity: The Complexity of the Hanano Puzzle](https://arxiv.org/abs/2205.03400). Only its title and the search summary were read.
- No earlier source was found for the count of heights or for the exact statement about round trips. Two web searches and the index of this repository were used. This does not prove that none exists.

## What is not covered

- The fall is over before the next push. A fast hand could take the latch back while the weight still moves.
- On its side the box lets the weight slide freely. Then the weight can stand in the middle, and the latch can be taken back. The theorem has two poses only. Turning the box over quickly through the side is assumed.
- Friction, momentum and shaking are left out. Several weights that block each other are covered in point 3 only. Two weights with two heights each can also do the job of three heights by the same table, if one may go down only after the other (unchecked).
- Part 6 joins the weight to the plates as a rule about allowed arrangements. One common list of cubes for the hollow of eighteen cubes and the plates is missing.

## For a designer

The building block is a **notched weight**. It gives a latch that is safe in both poses and has no spring. The player learns that turning the box over does nothing at all, until the one button is held by its own friction in the right place. Then the same turn opens the latch.

Worth trying: several latches with notched weights and one shared button. One turn of the box frees exactly those latches whose tops are closed. This gives one gesture that acts on many parts at once, chosen by where the buttons stand.

## Open

- **A third pose.** Let the box also lie on its side, where the weight is loose. Is there a second part that keeps the latch safe there? First step: give the weight two directions of motion and search small tables by computer for a one-way move that survives all six poses.
- **Smaller solids.** Eighteen cubes and eleven cubes of parts are an upper bound. First step: search hollows with at most fourteen cubes for the table above.

## Second reading

Every definition and every main statement was read against this note, and the Lean file was run again. The cubes, the table and the argument for two heights were checked by hand.

| Claim | Verdict |
|---|---|
| 1, one weight is enough | Right. "Can be built" was too much, since no shapes are given there. Now "can be played" |
| 2, two heights fail | Right in the model. The model silently had no part that feels which way up the box is. Now said |
| 3, weights that only fall | Right. Parts that work once play the same finite puzzles (`OneWayParts.same_class`) |
| 4, the latch rule | Right. Its long proof in Lean was cut into four lemmas, and the statement is the same |
| 5, three solids in eighteen cubes | Right. The shapes in Lean are written each in its own place, and the comment there now says so |
| "The least" | Right only with the two conditions that the sentence now names |

Added: part 6, which closes the joint with the plates for arrangements. The model is fair for slow hands. The weight has to fall all the way before the next push, and the quick turn through the side is an assumption. Not checked: the paper on falling blocks beyond its title, and the remark on two weights with two heights.
