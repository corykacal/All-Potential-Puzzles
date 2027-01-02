# A one-way move costs one fall, and a bin without a limit counts

**Status:** Lean for the ten numbered statements, except the count of multisets in 2. The games as cards are short written observations. Read a second time, see the end. **Unfinished:** the coin box has no shapes yet. The next step is the first one under Open.

Some puzzles let the player bring parts in from outside: coins, balls, pegs. What can such a puzzle do that a closed box of sliding solids can't? It depends only on what happens to the parts.

| What happens to the parts | What it adds |
| --- | --- |
| A fixed set of parts goes in and out | Nothing. The shelf is a bigger box. |
| Coins fall in and are lost, without end | Exactly one latch. |
| A pile of coins falls in and is lost | A latch that wears out. The price is one **fall** for each one-way move. |
| One coin falls in and the hand lifts it back | Exactly one latch. |
| Equal pieces stay in a bin without a limit and can be taken out | Counting. No finite mechanism does it. |

A fall counts from one rest to the next. The price is the surprise. One would guess one coin for each one-way move. But a coin that rests on a ledge inside the box falls twice, and it can pay twice.

## The theorem

All statements marked **Lean** are in [`OutsideSupply.lean`](../../proofs/OutsideSupply.lean). `Motion.lean` explains the words "mechanism", "play" and "plays alike".

1. **A shelf adds nothing** (Lean, `shelf_adds_nothing`). Let n parts lie in a box with a places or on a shelf beside it. The box feels only which parts are inside and where. Then it plays like a closed box in which each part has one more place, with (a + 1)^n arrangements. If the moves in the box can be reversed, all moves can.
2. **Equal parts are twins** (Lean, `equal_parts`). If the rules and the look don't change when parts are exchanged, no play can tell the two arrangements apart. So only the number of parts at each place matters. For n equal parts, a places and the shelf these are "n + a choose n" cases in place of (a + 1)^n (written, the usual count of multisets).
3. **A one-way move costs a fall** (Lean, `price`). Take any mechanism of parts that slide and parts that fall. Sliding can be reversed and falling can't. If it shows only moves of the puzzle, each play uses at least as many falls as it shows one-way moves. The parts may have any shape and number. In `price` nothing is ever lifted again, so the falls run out. `price_lifted` (Lean) drops this. If the hand may lift fallen parts, a play still contains at least as many falls as it shows one-way moves. What shows only while a part is falling doesn't count as seen.
4. **The price is exact** (Lean, `coins_exact`). Let a coin box have a shaft with h ledges, h at least 1. A coin falls h + 1 times and is then lost. With n coins in the hand and an empty shaft the box can show a route exactly when the route has at most n (h + 1) one-way moves. A route with j one-way moves uses exactly j / (h + 1) coins, rounded up. Moves that can be reversed are free. Such a box exists for every puzzle, also for an infinite one.
5. **Coins without end, or one coin that comes back** (Lean, `endless_is`, `round_is`). Either box is the puzzle, with every number of moves kept.
6. **Exactly one latch** (Lean, `swallowed_exactly`). A mechanism plays like a coin box for a finite puzzle, perhaps with some of it hidden, exactly when it plays like a finite mechanism. By [`OneLatch.lean`](../../proofs/OneLatch.lean) one latch plays every finite puzzle too.
7. **Bins are decks of cards** (Lean, `cards_exactly`, `fair_cards_exactly`). Let the inside have finitely many positions and let there be d bins for equal pieces. The moves can be written on finitely many cards of the form "with this inside, take these pieces, put those, get that inside" exactly when two things hold. Spare pieces get in nobody's way, and no move shifts more than a fixed number of pieces. If all moves can be reversed, each card comes with the card for the way back.
8. **One bin is more than any finite mechanism** (Lean, `bin_not_small`). Each piece put into the bin turns a wheel with three colors one step on. Each piece taken out turns it one step back. All steps can be reversed, and no finite mechanism plays like it.
9. **Bins with a limit** (Lean, `bounded_bins`, `bounded_needs`). If a bin holds at most c pieces, d bins give (c + 1)^d arrangements for each position of the inside. For the wheel with three colors these are 3 (c + 1), and every finite mechanism that plays like it has at least as many.
10. **A count matters only because it can run out** (Lean, `debt_small`). Use the same cards and let the counts go below zero. Then the inside alone plays the same, as long as the player sees only the inside.

## Why it works

**The lower price.** Suppose a visible change happens while parts only slide. Slide them back, and the box shows the same move in reverse. So the move was not one-way. Every visible one-way move therefore happens during a fall, and one fall shows at most one move.

**The coin box.** To make the one-way move from u to v, the solids enter a passage that is built for the present place of the coin. Entering can still be reversed. Then the coin falls one place. The solids do not stir, but the box now reads v. The way back to u needs the coin one place higher, and nothing lifts it. The solids leave the passage on the side of v. The next one-way move uses the next ledge.

**At least one ledge.** In the coin box the coin moves no solid while it falls. So a coin that falls straight through leaves everything inside as it was before, and it can't change what the box shows. It has to rest where the solids can feel it. A coin that strikes a flap on its way could do without a ledge, as in many coin machines. By point 3 it still pays for one one-way move only.

**The deck of cards.** For each way to change the bins, collect all stocks with which the move is possible. More pieces never hurt, so by Dickson's lemma finitely many least stocks decide. Each of them is a card.

**The color wheel.** From n pieces exactly n steps back are possible. With three colors the player sees the direction of each step. So every two fillings can be told apart.

## Well-known games as cards

These are short written observations.

- **Chip-firing.** A place with as many chips as neighbors sends one chip to each of them. This is a deck with one card for each place.
- **Peg solitaire.** Each hole holds at most one peg. Count the free holes as pieces too. A jump then takes two pegs and one free hole, and it gives one peg and two free holes. There is one card for each jump. The pegs that are removed are never needed again.
- **Mancala.** A move empties a whole bowl. With a spare stone in the bowl, a move that takes the other stones and leaves the spare one is not allowed. So spare pieces do get in the way, and no deck of cards describes the move. The bowl has to feel that it is empty.

## What was known

Bins with cards are vector addition systems, from Karp and Miller, Parallel program schemata (1969), and with a finite inside from Hopcroft and Pansiot (1979). They are closely related to Petri nets. See [the overview](https://en.wikipedia.org/wiki/Vector_addition_system), which was read. The papers themselves were not. [Dickson's lemma](https://en.wikipedia.org/wiki/Dickson%27s_lemma) is classical and is proved again in the Lean file. Statement 7 is a short consequence of it.

That a step which can't be reversed needs a source of energy is a familiar thought in the physics of computing, for example in [Bennett's survey of 1982](https://fab.cba.mit.edu/classes/863.18/notes/computation/Bennett-1982.pdf), which was not read in full. A short web search and a search of this repository found no earlier result for the exact number of falls or coins.

## What is not covered

The Lean file treats the shaft, the coin and the solids as places with rules. It does not draw their shapes. That a coin falls and never climbs is a house rule that gravity has to keep. The shaft has to be closed while the solids are at rest, so that no coin gets in too early. The box doesn't care what happens outside, such as a coin pulled out again on a thread. The cards say what a move needs, and a hand that brings one piece at a time is not modelled. Nothing is said about how hard such puzzles are to solve.

## For a designer

**The building block** is a coin shaft with a ledge where the solids can feel the coin. It makes a one-way move without a spring or a pawl. The coins left in the hand show how many such moves remain.

- A box that swallows coins has a built-in budget. Reversible moves are free, and one-way moves must be planned. Give the player one coin less than the obvious solution needs.
- Let a coin with one ledge pay for two moves, one when it falls in and one when it falls out. Players will expect one.
- **Worth trying:** a tray that returns the coin only in some positions. The same coin is then a budget in one part of the puzzle and an endless latch in the other part.

## Open

- How small can the solids of a coin box be? First step: draw the box for three positions in a one-way circle with one ledge, and count the parts.
- Which puzzles can be played with two shafts that share one pile better than with one shaft? The number of falls is the same by `price`. First step: compare the number of solids for two independent one-way circles.

## Second reading

Every definition and every main statement was read against this note, and the Lean file was run again.

| Claim | Verdict |
|---|---|
| 1, 2, a shelf and equal parts | Right. They are easy, since the box feels only what is inside |
| 3, the price | Right after repair. The Lean model silently had no lifting, while the table speaks of a coin that the hand lifts. `price_lifted` closes this and was added |
| 4, 5, 6, coins | Right in the model. "Used" means that the coin has left the hand. The last coin may still lie on a ledge |
| "A coin that falls straight through can't change what the box shows" | True only if it strikes nothing. Repaired |
| 7, 8, 9, 10, bins | Right. 7 is a short consequence of Dickson's lemma |
| Chip-firing, peg solitaire, mancala | Right, checked by hand |

The repository's `proofs/FallCount.lean` measures falls of solid parts in cubes: what goes down must have gone up. It is unfinished and has no count of one-way moves. Together with `price_lifted` it would give a price in lifts. Not checked: the papers of 1969 and 1979.
