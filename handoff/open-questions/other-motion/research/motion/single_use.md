# The fewest parts that work once is the most one-way moves on a route

**Status:** Lean, except the two statements on a latch with few resets, which are written. Read a second time, see the end. **Unfinished:** the fewest ordinary plates. How these parts compare with a weight, a pawl, a magnet and a ratchet is in [one_way_parts.md](one_way_parts.md).

A tab breaks. A weight drops into a hole. A seal is torn, two parts are glued, a pin falls out of the
box. Such a part has two places, goes from the first to the second and never comes back. Take a puzzle
and count the one-way moves on every solution route. The largest count is exactly the number of such
parts that the puzzle needs. If a one-way move lies on a loop, no number is enough. Then a latch that
can be used again is needed, and one is enough (`proofs/OneLatch.lean`).

## The theorem

A move from p to q is one-way when q to p is not a move. A machine plays a puzzle when it has, from
every state, the same solutions with the same numbers of moves (`Mech.Is` in `proofs/Motion.lean`).
Every step either uses up part of a worn part, or it can be taken back as a slide can.

| Statement | Status |
|---|---|
| A puzzle can be played with k single-use parts exactly when no route has more than k one-way moves (`single_use_iff`) | Lean |
| The same for boxes of loose sliding blocks (`box_iff`). The bound holds for parts of any shape | Lean |
| With N positions, N from 3 on, (2k+1)N^2 + 3(k+1)N + k - 1 solid parts are enough (`single_use_box`) | Lean |
| Parts with several uses can be mixed. Only the sum of all uses counts (`uses_iff`) | Lean |
| A finite puzzle needs only finitely many uses exactly when no one-way move lies on a loop. Then N - 1 are enough (`loops_iff`) | Lean |
| The staircase with n + 1 places needs exactly n (`stairs_iff`) | Lean |
| With a fixed start from which all positions can be reached, only routes from the start count (`from_start`) | Lean |
| A play with m one-way moves uses up at least m uses in every machine (`Kit.price`), and exactly m in this box (`once_price`) | Lean |
| After a one-way move no play leads back to the look of the start (`Kit.no_return`) | Lean |
| If every position can also be shown while a part is worn out, the part was not needed (`Kit.show_wear`) | Lean |
| A latch with at most r resets is worth 2r + 1 uses if the other parts feel how many are left | written below |
| The same latch is worth one use if nothing feels how many resets are left | written below |

The files are `proofs/SingleUse.lean` and `proofs/SingleUseBox.lean`.

## The ladder of puzzles

- No single-use part: every move can be reversed. These are the plain boxes of sliding blocks.
- k single-use parts: at most k one-way moves on a route. Every k gives more than k - 1.
- One latch that can be reset without end: all finite puzzles.

## Why it works

**At least so many.** A play that uses nothing can be played backwards, step by step. Suppose a
one-way move from p to q used nothing. Then the play back would show q to p as one move. But that is
not a move. So every one-way move uses something, and a route with m of them uses m.

**No more.** The state is the position with the number l of uses so far. Keep only those states from
which the remaining uses are enough for every route. A move that can be reversed leaves l alone. A
one-way move raises l by one. Both lead to states that were kept.

**With solid blocks.** There are k + 1 rows of plates, one plate for every position. After l
single-use plates are in, row l shows the position. For a one-way move the next row is set to the new
position. The rods allow this only if the old and the new position belong to a one-way move. Then the
next single-use plate goes in, and the next row counts. Now the old row can be cleared.

## Which real parts are single-use

- **A weight that drops**, in a box that is never turned over. Turning the box over is the reset. It
  resets all such weights at once.
- **A breakable tab, a torn seal, a part that is glued.** The second place is broken, torn or stuck.
  The reset is a new part.
- **A part that falls out.** The second place is outside. If the hand may put it back, it is an
  ordinary part that can be taken back, and it gives no one-way move.
- **A matchbox, a spring that wears out, a ratchet with r teeth.** One part with r uses. It does the
  work of r single-use parts.

What counts is not how the part fails. It only has to be unable to go back.

## Reset

The price of a reset is the number of uses to give back by hand. After m one-way moves it is at least m.
The player can't do it from inside, by `no_return`. So a puzzle with only single-use parts always
needs a reset from outside if its solution has a one-way move. A latch that can be reset without end can
instead lead the player home.

## A latch with few resets (written)

Let a latch go in, and come out at most r times. It makes at most 2r + 1 strokes.

*The others feel the count.* Think of a ratchet wheel whose teeth also block plates. The latch is one
part with 2r + 1 uses. By `uses_iff` it plays exactly the puzzles with at most 2r + 1 one-way moves on a
route. Both strokes count. Coming out can be a one-way move just as going in can.

*Nobody feels the count.* Suppose that every arrangement is also possible with no resets left. Look only
at those arrangements. No play leaves them, and they still show every position, so they are the whole
puzzle. In them the latch goes in once more at most. So the puzzle has at most one one-way move on a
route, by `single_use_iff`. The reason is waste. A player can use up all resets without making
progress, and then the puzzle must still be playable.

This argument asks for the right behavior from every arrangement. If only the play of a careful player
from a fresh start matters, hidden uses do help.

## What was known

Demaine, Hendrickson and Lynch, Toward a general theory of motion planning complexity
(https://arxiv.org/abs/1812.03592), study a walker in a maze of small devices. A device whose states
never repeat is a DAG gadget. Each one that does anything has a passage that works once (Lemma 17).
Mazes of them are in NP (Lemma 18). They are NP-complete if using one passage can open another or must
close another, and easy otherwise (Theorem 22). Mazes of reversible devices can be PSPACE-complete. So
the class of puzzles here with any supply of single-use parts is the class with ordered one-way moves.
Chung, Demaine and others, Gadgets and gizmos (https://arxiv.org/abs/2612.10147), show that
devices with a bounded number of uses build only such devices (Theorems 4.17 and 4.19). Those theorems
bound the passages through a device. Here reversible moves are free and only one-way moves count.
The bound on difficulty does not carry over, because between two one-way moves our boxes may have a long
reversible puzzle. Ani and others (https://arxiv.org/abs/2204.00600) use devices of this kind and show
that reaching a place and reaching a full arrangement can differ in difficulty. Read: the statements
about these devices. None of these papers, as far as they were read, counts how many are needed. No earlier result for the count was found
in the repository or in six short web searches.

## What is not covered

Forces, and whether a tab breaks when it should. Parts that wear out by chance or by shaking. Parts that a hand can repair in the middle of a play. Parts that
turn. That a plate never comes out again is a house rule for the box. The number of ordinary plates and
rods is not the least possible.

## For a designer

**Building block.** One breakable or dropping part buys exactly one point of no return. Count the points
of no return on the longest route and you know how many you need. Don't add more.

**Let the wear show.** A part with several uses must block or free something at each use. Otherwise a
player can waste it, and it is worth almost nothing.

**Worth trying.** A ratchet bar with a few teeth that also works as the key card of a sliding puzzle.
Every tooth gives one point of no return and at the same time changes which slides are allowed. One pull
on the released bar resets everything.

## Open

- How few ordinary plates are needed beside the k single-use plates? First step: use two rows in turn
  with two more plates that say which row is being prepared, in place of k + 1 rows.
- How many single-use parts are needed if only plays from a fresh start must be right and hidden uses may
  be wasted? First step: take the puzzle with one loop that may be walked twice.

## Second reading

Every definition and every main statement was read against this note, and both Lean files were run again. The numbers of parts and the two written statements were checked by hand.

| Claim | Verdict |
|---|---|
| k parts exactly for k one-way moves on a route | Right, in both directions, for finite and infinite puzzles |
| The box with (2k+1)N^2 + 3(k+1)N + k - 1 parts | Right |
| Mixed parts, loops, the staircase, a fixed start | Right |
| The price, no way back, wear that nothing feels | Right |
| A latch with r resets is worth 2r + 1 uses | Right as written. Going in counts r + 1 times and coming out r times |
| Hidden resets are worth one use | Right as written. It rests on play from every state, and the note says so |
| "Then a latch that can be used again is needed" | Right. `OneWayParts.round_trips` proves it for any one part with finitely many places that can't come back |

Two other notes have the same class. Weights that only fall play the same finite puzzles (`OneWayParts.same_class`), and one hand with n springs in reach has the same count (`SpringHands.one_hand`). The model is fair for parts that break, drop or stick, if they don't do so by accident. Checked: a machine summary of parts of the paper on gizmos. Not checked: Lemmas 17 and 18 and Theorem 22 of the paper of 2020, since only its abstract was read again.
