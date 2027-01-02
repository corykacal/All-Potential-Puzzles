# With springs, the number of hands decides which puzzle a box is

**Status:** Lean for the six theorems. Read a second time, see the end. **Unfinished:** rows of puzzles without a latch. The theorem that the pawl shares with the weight, the magnet and the snap is in [one_way_parts.md](one_way_parts.md).

A plate with a return spring jumps out when nobody holds it. So it uses up a hand. The same box can then be one puzzle for a player with two hands and another puzzle for a player with three. This note says exactly which puzzles arise.

**The short answer.** Take a box of sliding solids with n sprung plates that the hands can touch, and a player with h hands.

| | Puzzles that can be played |
| --- | --- |
| fewer springs than hands (n < h) | exactly those in which every move can be reversed |
| one hand | exactly those in which no solution uses more than n one-way moves |
| two hands or more, and n at least h | all puzzles, one-way moves included |

A spring that no hand can reach is stronger. One hidden sprung pawl is enough for every finite puzzle and for every number of hands.

## The model

The box has solid parts without springs and n sprung plates with two places, in and out. The solids say which arrangements are allowed. Every hand is free or laid on one sprung plate. So a "hand" is anything that can hold one plate. A player who holds two plates with two fingers of one hand counts as two hands. A hand can be laid on a plate, let go, or move its plate. Sliding any other part also takes one free hand.

A spring is faster than a hand. As long as some sprung plate can jump out and is not held, nothing else happens. A sprung plate that a solid part keeps in needs no hand. This is how a spring bolt works.

"The box is the puzzle Z" has the meaning of `Motion.lean`. The box shows every position. From every state, the plays with k visible changes lead to the positions that Z reaches with k moves.

## The theorems

All of them are accepted by Lean. The first five are in `proofs/SpringHands.lean`, the last one is in `proofs/SpringLatch.lean`.

1. **Hands against springs** (`hands_and_springs`). The table above, in both directions. The puzzle may even be infinite.
2. **One box for two players** (`loads_is`, `loads_both`). For every puzzle Z and every n there is one box with n sprung plates that is Z for a player with two to n hands. With more than n hands it is Z with every move made reversible. So with n at least 2, a way back against a one-way move needs exactly n + 1 hands.
3. **Exactly the growing rows** (`hands_row`). Now the other parts may also have a latch. Write down one puzzle Z(h) for each number h of hands. One box with n sprung plates is all of them at once exactly when more hands can always do at least as much, and more than n + 1 hands add nothing. So the fewest springs for such a row is the last h at which one more hand helps.
4. **Springs and hands stay finite** (`stays_small`). If the other parts have finitely many arrangements, the box in the player's hands has finitely many states. So, by the theorem on one latch, every single puzzle made with springs and hands can also be made from sliding solids with one latch and without any visible spring.
5. **Settling with one outcome adds nothing** (`settling`). Some parts move by themselves as soon as they can. Suppose this always ends, always has the same outcome, and is not seen. Then the mechanism plays like the one that has only the states at rest.
6. **One sprung pawl is the one latch** (`pawl_is`). In the box of `OneLatch.lean` the latch was a rule that somebody had to keep. Replace the rule by a hidden pawl that jumps down as soon as it can. The box is still every puzzle with at most N positions, with the same numbers of moves. The player can't choose when the pawl moves, and this does no harm.

## Why it works

**One hand can't load a spring.** Push in a sprung plate with your only hand. Nobody is left to slide a catch in front of it. When you let go it jumps back, unless another spring has jumped and caught it. So a spring was lost for each spring that was gained. Count the plates that are in, and leave out one if some plate is ready to jump. This number never grows. A step that keeps it can be taken back. So each one-way move costs one spring for good, and after n of them the box has no one-way move left.

**Two hands can load any number of springs.** One hand pushes a plate in, the other one slides a catch. Repeat this n times. Then a single slide lets all n springs go at once. This is the one-way move. To take the slide back, all n plates must be in at the same moment, and nothing catches them there. That takes n hands and one more for the slide.

**Enough hands undo everything.** With n + 1 hands a player holds all sprung plates and still slides any part. Then no spring ever jumps, and the box is a box of plain solids.

**Why the pawl can't be beaten.** It is out of reach. The hand loads it without knowing, because the button pushes it up with a slope. So one hand is enough to load it, and no number of hands can hold it.

## What was known

- Hands are counted in assembly planning, where one hand holds a group of parts. [Snoeyink and Stolfi 1994](https://doi.org/10.1007/BF02574386) give thirty convex sticks that two hands can't take apart. There the hands act at the same moment on loose parts. Here they hold parts against springs.
- [Bosboom, Demaine and others 2020](https://arxiv.org/abs/2006.01256) show that doors which close behind a walker simulate every finite gadget. Hands are not counted there.
- `proofs/OneLatch.lean` has the box with one latch, and `proofs/FallingLatch.lean` has a pawl made of one falling domino.
- A short search in the repository and on the web found no earlier theorem that compares hands with springs. This is no proof that none exists.

## What is not covered

- The theorems speak of allowed arrangements and not of shapes. In the theorems 1 to 3 the other parts are any arrangements with slides that can be taken back. Every finite set of allowed places of plates is a box of solids (`plates_on_rods`). In that box a loose rod can stand in the way of a spring until it is shaken aside.
- In theorems 1 to 3 no part pushes a sprung plate in. A slope that does this lets one hand load a spring, and the row for one hand changes.
- Force, friction and time are left out. A spring is always faster than a hand.
- If several springs can jump, a play may use any order. In the boxes of the proofs the order doesn't matter. This is a short remark and not in Lean.
- The pawl and the plates are joined by rules and not yet in one list of cubes.

## For a designer

**The building block: a lock that counts hands.** n sprung buttons must be in at the same moment while one more part slides. No hidden counter is needed. A player with n hands can't do it, and a friend's hand helps.

**A combination worth trying.** Three sprung buttons in a box and one drawer. In the forward direction each button can be caught by a small slide, one after the other, so one person gets through in many calm steps. Then one pull of the drawer lets all three buttons snap out at once. The same pull can't be taken back alone. Two people together can go back in one step. So the puzzle has a slow way for one and a fast way for two.

**A warning.** A sprung part that the player can touch is never a safe one-way lock. Somebody will hold it. If a move has to be final, hide the spring and load it with a slope.

## Open

- **Which rows of puzzles arise without a latch?** `hands_row` allows a latch. With solids and touchable springs only, the last puzzle of the row must be reversible, and the first one obeys the rule for one hand. Suppose a move needs a hands and its way back needs b hands, and look only at the other parts when counting. Then a + b - 2 springs seem to be needed (draft). First step: prove this for boxes whose springs are not seen, and then test two-move rows with two springs by a program.
- **Slopes.** Let some parts push sprung plates in. Which puzzles can one hand play with n touchable springs and one slope? First step: one touchable spring, one slope, and a one-way ring of three positions.

## Second reading

Every definition and every main statement was read against this note, and both Lean files were run again. The counting argument for one hand was checked by hand.

| Claim | Verdict |
|---|---|
| 1, hands against springs | Right. A "hand" holds one plate, which was not said. Repaired, since the count changes for a player who uses several fingers |
| 2, one box for two players | Right. The box depends on the puzzle and on n |
| 3, growing rows | Right. It needs a latch among the other parts, as the note says |
| 4, springs and hands stay finite | Right. It is easy, since a hand is on one of n plates or free |
| 5, settling adds nothing | Right. It asks for one outcome and for a change that is not seen |
| 6, one pawl is the latch | Right. It is the theorem of `OneLatch.lean` with a part that keeps its rule, and `OneWayParts.pawl_keeps` shows this in one step |
| The row for one hand | The same count as for parts that work once, see [single_use.md](single_use.md). A spring that one hand lets go is lost like a broken tab |

The model is fair when a spring is faster than a hand. A slow spring could be caught in the middle, and then the count of hands does not hold. Checked: the statement of the paper on doors, in the index of this repository. Not checked: the paper of 1994, and the draft bound a + b - 2 under Open.
