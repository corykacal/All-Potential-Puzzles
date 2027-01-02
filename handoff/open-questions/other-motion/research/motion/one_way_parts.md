# One theorem for the weight, the pawl, the magnet, the snap and the ratchet

**Status:** Lean for both halves of the theorem and for every row of the table, except where a cell says "written". **Unfinished:** no row joins the added part and the sliding solids in one list of cubes.

Loose rigid parts can always slide back. So they never make a one-way move, which is a move from p to q without a move from q to p. Several notes here add one thing, such as a weight or a magnet, and then get every finite puzzle. This is mostly one theorem, proved several times. This page states it once.

## The theorem

Take the box of sliding solids of `proofs/OneLatch.lean` for a puzzle with N positions, N at least 3. It has 3N^2 + 4N - 8 loose solids. Two of them are called the latch and the button. Each of the two is in or out. The rule is:

> **The latch does not come out while the button is out.**

**Enough.** Add anything that keeps this rule and does not get in the way. Then the box is the puzzle, one-way moves included: from every state at rest, the plays with k visible changes lead to the positions that the puzzle reaches with k moves. "Not in the way" means that every slide of the other solids stays possible, and so do four strokes in this order: latch in, button in, latch out, button out. What is added may move by itself and may have any number of states. (`OneWayParts.one_way_part`. The rule as a house rule is `OneLatch.one_latch`.)

**Needed.** Two ways to fail are known. For a part whose every place is felt by the others they are the only ones.

1. *Nothing is one-way.* If the rule is not kept, the same box is the puzzle with every move made reversible (`OneWayParts.no_keeper`). In any box of sliding solids every move can be reversed (`OneLatch.one_way_needed`).
2. *The added part can't come back.* Suppose that all one-way steps belong to one part, that it can't get back after any of them, and that it has finitely many places. Then every move of the puzzle that lies on a round trip can be reversed (`OneWayParts.round_trips`). So a ring of one-way moves is impossible.

A part that runs by itself, like a clock, can fail in another way. If it loses nothing, it plays only puzzles in which every move lies on a round trip (`SelfMovers.lossless_clock`).

**In one sentence:** a part is enough exactly when it can take a step that has no direct way back and can still get home by a way round. This sentence is a theorem when the other parts feel every place of the part (`OneRatchet.enough_iff`). Latch and button together are such a part. From "both out" the latch goes in. The way home is button in, latch out, button out. So they are a ratchet with four stops that holds at one of them.

**What physics gives.** The part goes by itself to a lower place, or it stays where it was left. Energy is lost, so the step has no direct way back. Later the button brings the part home with the work of the hand. Each one-way move costs at least one such fall (`OutsideSupply.price_lifted`, for parts that fall).

## The table

"Same theorem" means the box above with this part as the keeper of the rule. "Own machine" means another construction with its own proof.

| Part and note | Property that is used | What is needed | What fails without it | Lean: enough | Lean: fails |
| --- | --- | --- | --- | --- | --- |
| [Weight, box turned over](one_weight.md) | It falls as far as there is room | Three heights, two poses, out of reach. The other parts don't feel the pose | Two heights: every play can be taken back. Never turned over: failure 2 | `OneWayParts.weight_box`, same theorem. `OneWeight.one_weight`, own machine | `two_heights`, `only_falling` in OneWeight |
| Falling domino, lifted by the button | It falls behind the latch | The button lifts it. The box stays upright | No fall: every push can be pushed back | `FallingLatch.falling_latch`, the rule only | `FallingLatch.push_back` |
| [Sprung pawl](spring_and_hands.md) | It jumps by itself | No hand reaches it. The button lifts it with a slope | Hands that can touch the springs: with more hands than springs all is reversible. With one hand no more one-way moves than springs | `SpringLatch.pawl_is`, same theorem | `few_springs`, `one_hand` in SpringHands |
| [Magnet](magnets.md) | It stays when nothing pushes it | A strong push in by a driver, a weak push out by the button, and two different thresholds. Driver and magnet can't be lifted out | Equal thresholds: one magnet forgets at once (written) | `MagnetLatch.one_magnet`, same theorem | none |
| [Snap with a weak hand](limited_push.md) | The hand has a limited work | It gets the latch in and not out while the button is out, and out while the button is in | A strong hand breaks the rule: failure 1 | `PushLatch.snap_box`, same theorem | `PushLatch.latch_pair`, exact |
| [Springy landscape](limited_push.md) | A one-way push ends lower | A low and a high rest for some positions | One rest for each position: no ring of one-way moves | `LimitedPush.every_puzzle`, own machine | `LimitedPush.snapped_iff` |
| [Loose plate](friction_holds.md) | Friction: what is not pushed stays | The hand only pushes, and it can't touch the plate | A finger that can touch every part can take back every play | `FrictionHolds.one_loose_plate`, own machine | `out_of_reach_needed` in FrictionHolds |
| [Ratchet on a shaft](../universal/one_ratchet.md) | It can't turn back across one gap | Three stops or more, and it turns all the way round | Two stops, or a stop that ends the turn: not enough | `OneRatchet.one_ratchet`, own machine | `two_stops_fail`, `enough_iff` in OneRatchet |
| [Parts that work once](single_use.md) | They break, drop or stick | They are enough only if no one-way move lies on a loop. Then N - 1 do | A one-way move on a loop: failure 2 | `SingleUse.loops_iff` | `OneRatchet.snaps_fail`, `OneWayParts.wearing_trips` |

Weights that only fall and parts that work once play the same finite puzzles (`OneWayParts.same_class`). One hand with n springs in reach plays what n parts that work once play (`SpringHands.one_hand`, `SingleUse.single_use_iff`). An endless supply of parts that work once does play a one-way ring (`OneWayParts.endless_fails`), and so do [coins without end](outside_supply.md).

Other notes find more parts that do the work of the latch: a coin that comes back ([outside_supply.md](outside_supply.md), `round_is`), a clock ([self_movers.md](self_movers.md), `clock_for_latch`), a ball in a tray ([one_ball.md](one_ball.md)), one knob ([one_knob.md](one_knob.md)) and a train that only drives forward ([trains.md](trains.md)). Each has its own machine. They were not compared line by line for this page.

## Why it works

Both directions follow one play step by step. *Enough:* each step of the full box either leaves the solids alone, or it is a slide that keeps the rule. So the full box shows nothing that the box with the rule doesn't show. And each step that the box with the rule needs can be made. *Needed:* go round the same round trip again and again. A part with finitely many places is twice at the same place. Between these two moments it took only steps that it can take back. So the whole row can be played backwards, and the move is reversed.

## What was known

- For a walker in a maze of small devices the same pattern is known. Reversible devices build only reversible ones, devices with a bounded number of uses build only such devices, and one kind of door builds all. See Chung, Demaine and others, [Gadgets and gizmos](https://arxiv.org/abs/2612.10147), Corollary 4.15, Theorems 4.17 and 4.19, and Theorem 5.8. The statements were read in a machine summary of parts of the paper. There a walker moves and devices are copied. Here a hand moves solids, one part is added, and moves are counted.
- No earlier result was found for a box of solids with one added part, or for the two failures in this form. The index of this repository was searched, and two short web searches used the words gadget, ratchet, pawl and irreversible element. This is weak evidence.

## What is not covered

- The added part and the solids are joined by rules, not in one list of cubes. For the pawl the proof speaks of the allowed arrangements of the plates, for weight, magnet and snap of the sliding solids themselves. `proofs/LatchBox.lean` tries this for a falling pawl and is not finished.
- How strong a weight, spring or magnet has to be, how fast it is, friction in the tracks and shaking. Nothing was built.
- `one_way_part` says what is enough. It does not say that every part that works must keep this rule. The own machines in the table work in other ways.

## For a designer

Choose the part by what the player may do. If the box may be turned over, take the notched weight. If it may lie in any position, take a pawl or a snap, since a spring does not need gravity. If a closed wall has to lie between the latch and its keeper, take the magnet. If no weight, spring or magnet is wanted, take the loose plate. Then test two things with the finished lock: the latch must hold while the button is out, and the button must free it every time. If the first fails, every move can be reversed. If the second fails, the lock works once.

**Worth trying:** one box with two exchangeable lids, one with a magnet and one with a weight. Both are the same puzzle, and they feel quite different.

## Open

- **One list of cubes for box and keeper.** First step: finish `ChamberWorks` in `proofs/LatchBox.lean`, then check the hollow of eighteen cubes of [one_weight.md](one_weight.md) in the same chamber.
- **Exactly which parts are enough when the others feel only a part of their state?** `enough_iff` needs that every place is felt. The weight hides its height from the plates, and two heights fail. First step: list all hidden parts with at most three places and one button by a program, and sort them by the two failures.
