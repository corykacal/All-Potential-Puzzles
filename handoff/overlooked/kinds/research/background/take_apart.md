# Can you take a puzzle apart in the wrong order?

**No, if its parts are plain loose solids.** A part that has come off never has to go back in, and no choice of order can trap the player. This holds for burrs, packings, trick boxes, wire puzzles and any other set of rigid parts, also when many parts first have to be shifted or turned. It fails as soon as one part serves as a tool or one catch works one way only. Every statement in bold below is checked in Lean, in [TakeOrders.lean](../../proofs/TakeOrders.lean).

## The two assumptions

1. **Every motion can be run backward.** Nothing snaps shut and nothing falls.
2. **A part that is off is out of the picture.** It is never in the way and never needed.

A motion gives every part a track, for example a path of poses. The model asks two things of a motion. Each part must be able to follow its track in the frame, and no two parts may touch on their tracks. Shapes, turning, the number of parts and the number of motions are free.

## Why it holds

Suppose a play has taken off the parts in A. Run the play backward and leave the parts of A aside. No rule is broken, because a rule about two parts says nothing once one of them is off. So all other parts can go home while A stays off. From there every old play can be repeated by the parts that are left.

**What follows**

| Lean name | In words |
|---|---|
| `others_home` | Parts that are off together can be off while all others stand at home. |
| `never_back` | Every arrangement that could be reached before can still be reached by the other parts, and A stays off all the time. |
| `no_trap` | If everything can come off, it can come off from every position that the player has reached. |
| `no_return` | Every play has a partner with the same number of motions in which no part goes back in. So a shortest solution never needs to put a part back. |
| `easier` | A part that can come off next can still come off next when more parts are off. |
| `exchange`, `greedy` | The orders of taking off form an [antimatroid](https://en.wikipedia.org/wiki/Antimatroid). Every order that is begun can be finished. |

## Every such order occurs

**`every_antimatroid`.** Take any finite antimatroid. This is a list of orders in which every beginning of an order is an order, no part occurs twice, and if one order has a part that another lacks, then one of its parts can be added to the other. Some parts may never come off. There is a cabinet of keys whose keys come off in exactly these orders.

* Each key has three places on one line: home, half out and off.
* Each key has one rod that never comes off. The rod has a neutral place and one place for each alternative of its key. It changes places only through the neutral one.
* A key can be half out only while its rod is not neutral. A rod can stand at an alternative only while all keys of this alternative are off.

Each rule is about one key and one rod. This part is about places and rules. No solid shape has been drawn for it, and the number of rods and places is not claimed to be least.

## What this means for a design

* In a puzzle of plain loose solids the order is no source of difficulty. What remains are the number of motions before a part is free, what the player cannot see, and putting it together again.
* If the order should matter, add a tool or a one-way catch. **`tool_returns`** has a lid that moves only while a tool is in place. Once the tool is off, it has to go back in. **`catch_traps`** has a catch that can shut too early, and then the lid never comes off.
* Putting together is different. Of two coins in a tube that is closed below, the upper one can go in first. Then it has to come out again for the lower one.

## Earlier work and limits

Goldwasser and Motwani, [Complexity measures for assembly sequences](https://cs.slu.edu/~goldwasser/publications/IJCGA1999.pdf) (1999, Section 3.1), note that removing parts never invalidates a step that takes a group straight off. Eppstein, [Parts assembly and antimatroids](https://11011110.github.io/blog/2008/12/02/parts-assembly-and.html) (2008), finds the antimatroid of one six-piece burr with the other pieces at rest. The comments there ask about pieces that first have to be pushed aside. The backward run answers this. Demaine, Demaine and Uehara, [Any monotone Boolean function can be realized by interlocked polygons](https://core.ac.uk/download/20024908.pdf) (2012), build flat shapes in which the rest comes free exactly when the removed shapes satisfy a given monotone rule. They use helper shapes too. No earlier source was found for parts that first have to be moved about, or for `every_antimatroid`. The papers were read through a page reader and not in full.

Friction, bending and weight are not covered. In an order the parts come off one at a time. For parts that leave together the first four rows of the table hold, and the last two do not apply.

```text
lean proofs/TakeOrders.lean
```
