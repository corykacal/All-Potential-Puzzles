# One ratchet makes all one-way moves

**In some puzzles a move can't be taken back: a ball drops into a hole, a part clicks into place. A box in which every part can turn back never makes such a move. Give one single shaft a ratchet, and the box plays every finite puzzle, with all its one-way moves and with solutions of the same lengths. The ratchet only has to hold at one place of its circle. Everywhere else it may swing freely.**

This builds on [crossed_shafts.md](crossed_shafts.md), where every reversible puzzle becomes a box of straight shafts that only turn. [OneRatchet.lean](../../proofs/OneRatchet.lean) proves the statements about places, clicks and rules. [RatchetShafts.lean](../../proofs/RatchetShafts.lean) joins them with continuous turning: one shaft of that box gets a tooth and a pawl, and then the box is the puzzle, one-way moves included. [one_ratchet.py](../../lab/one_ratchet.py) checks small cases by full search.

| Question | Answer | Status |
| --- | --- | --- |
| Is one ratchet enough for all one-way moves? | Yes, with exact solution lengths | Lean, for shafts and fans with thickness that turn continuously and a pawl that is given by its law |
| Is there a tooth and a pawl with this law? | Yes, a wheel with one tooth and a springy pawl at the end of one shaft | written |
| What happens without it? | Only reversible puzzles | Lean |
| How many stops does it need? | Three. Two are never enough | Lean |
| At how many gaps must it hold? | At one | Lean |
| Which one-way parts are enough? | Exactly those with a step that can't be taken back directly but lies on a round trip | Lean |
| Are many snaps as good as one ratchet? | No, no number of them is enough | Lean |
| How much play may it have between teeth? | Any amount, if the teeth are fixed on the shaft | Lean |
| And if it catches anywhere, after some play? | It needs blank places on the shaft, at least as long as the play | Lean in clicks, written in degrees |

## Unfinished

- **In Lean.** Everything in the table above that says Lean. The main statement is `every_puzzle` in RatchetShafts.lean.
- **Written only.** That a wheel with one tooth and a springy pawl obey the law of the pawl and touch no other part (section "The tooth and the pawl"). That sectors of a disc have the properties of the fans (Lemmas 1 and 2 of crossed_shafts.md). The count of full turns. The bound in degrees for a clutch with play.
- **Only computed.** For a clutch with a play of one, two or three stops, this machine fails with fewer blank stops than play. Lean has only the case without blank stops, and there for every machine.
- **Not done.** Nothing was drawn or printed. The next step is the spiral wheel and the pawl as a list of points, as in `Shapes` of CrossedShafts.lean, and then a proof of `Pawl` for them. The pawl is a second thing that turns, so the proof needs its angle as a function of the angle of the wheel.

## The machine

There are pieces with two positions and one **element**. One step takes one piece to its other position, or the element to another stop. Rules say what is legal. A rule names at most three choices and asks that one of them is met. A choice is one piece in one position, or the element in one set of stops.

The positions of the puzzle are written as words of n bits. A circuit of g NAND gates looks at two words and tells whether they are fine together: both stand for positions, and the second is the same position as the first or can be reached from it by one move.

The element is a ratchet with three stops in this order: **a**, **b**, **c**. The pieces are

- the word x, kept twice, and the word y, kept twice (4n pieces),
- two pieces for every gate k, "k has the value 1" and "k has the value 0" (2g pieces),
- two single pieces q and r.

| Rule | Number |
| --- | ---: |
| Unless the ratchet is at b, the two copies of x agree | 2n |
| If q is on, the two copies of y agree | 2n |
| If r is on, x = y | 2n |
| If the ratchet is at b, q is on | 1 |
| If the ratchet is at a and q is on, the circuit says yes | 1 |
| If the ratchet is at c and q is on, r is on | 1 |
| "k has the value 1" is on only if one of its wires is known to be 0 | g |
| "k has the value 0" is on only if both of its wires are known to be 1 | 2g |

That is 6n + 3g + 3 rules. At b the machine shows y, elsewhere it shows x.

**Why it works.** The word that is shown is frozen: its two copies must agree, and only one piece moves at a time. So the position can only change when the ratchet moves between a and b.

- *From a to b.* At b the piece q has to be on. So q was on at a. Then the circuit said yes, and x and y were frozen. The machine goes from x to y, and this is a move.
- *From b to c and from c to b.* Here q is on, so at c also r is on, and x = y. Nothing changes.
- *Between c and a.* Both show x. Nothing changes.
- *From b to a.* This would take the move back. It is the only click that must be blocked.

To play a move, turn q, r and the gate pieces off, write y, turn on the true gate pieces from the first gate to the last one, turn on q and click from a to b. Then turn r and the gate pieces off, write x = y, turn on the true gate pieces and r, and click through c back to a. In this way every state can also be put in order and be reached again without a change of the shown position. So the count is right between any two legal states, not only from a start. (`element_plays`)

If the click from b to a is allowed, the same machine is the puzzle with every move made reversible (`free_element_plays`). So the ratchet is needed exactly when some move can't be reversed.

**Every finite puzzle** has such a circuit (`circuit_of`, `every_circuit`). The size follows the circuit, not the number of positions.

## The box

The pieces become shafts with two places. The element becomes a shaft with three places, 120 degrees apart. Every rule becomes one shaft across them, as in [crossed_shafts.md](crossed_shafts.md). A rule shaft has three places, one for each choice, and it can't stand at a choice while the shaft that this choice names stands wrong. `shafts_play` proves that the lengths of solutions stay the same.

| Part | Number |
| --- | ---: |
| Ratcheted shaft | 1 |
| Shafts for pieces | 4n + 2g + 2 |
| Shafts for rules | 6n + 3g + 3 |
| **All shafts** | **10n + 5g + 6** |
| Pawl with its spring | 1 |

The ratcheted shaft is an ordinary shaft of that note with three places instead of two. Each rule names at most one set of its places, and these sets are {b}, {a, c}, {b, c} and {a, b}. Each set is one arc of the circle, so each fan is one sector. Without the ratchet the box plays a reversible puzzle with 10n + 5g + 6 shafts. This is less than the 14n + 10g + 7 shafts of `small_machine` in that note, at the price of one shaft with three places.

## The tooth and the pawl

Put a wheel with **one tooth** on the ratcheted shaft. Its rim is a spiral. Over one full turn the radius grows by the height of the tooth, and then it drops back in one radial step. A small pawl rides on the rim and is pressed against it by a spring. When the step passes the pawl, the pawl drops. From then on the shaft can go on forward for a full turn, and backward only until the step meets the pawl.

Let the places a, b, c stand at 0, 120 and 240 degrees and set the step so that the pawl drops when the shaft passes the angle τ. Any τ in the border between a and b will do, for example 60 degrees. We assume that the pawl drops at once. Then the law of the ratchet is

> Once the angle of the shaft has reached τ + 360 m degrees, for a whole number m, it never goes below it again.

Between two such angles the shaft is free to turn both ways.

**The pawl disturbs nothing.** Put the wheel at the end of the ratcheted shaft, past the last crossing and inside a chamber of its own. By crossed_shafts.md every other contact happens at a crossing. The pawl touches only the wheel and its own pivot. The wheel belongs to the ratcheted shaft and touches nothing else. So the pawl limits the angle of this one shaft and of no other, and the contacts of all other parts are as before. The pressure of the spring turns this one shaft back a little or brakes it. It pushes on no other shaft unless two fans already touch.

**Theorem** (`motion_iff_play`, `solids_iff_play`, Lean). *Take two poses in which no two parts meet and the step does not stand exactly at the pawl. Take settings x and y that they show, where a pose shows a only below the angle τ and b only above it. There is a continuous motion from the first pose to the second that obeys the pawl, with exactly k changes of the picture, if and only if the rules have a play from x to y with exactly k changes in which the ratchet never goes from b to a.*

All shafts may turn at the same time, at any speeds, and stop anywhere. As in crossed_shafts.md the number k belongs to the record of an observer. In a border without a tooth he may write back and forth, but no record has fewer changes than a shortest solution. The lemmas in the proof are those of crossed_shafts.md.

*From a motion to a play.* By Lemma 4 there is an observer. For the ratcheted shaft let him write b as soon as the pawl has dropped. This record is right, because in the border the shaft shows both places. Let the shaft be below the step at one time and not below it at a later time. Then there is one first moment at which it reaches the step, and the pawl keeps it at the step or above it from then on. At this moment the observer changes a to b. A change from b to a would need an angle below the step after one above it, in the same turn. The pawl forbids this. The places a and b have no other border, since there are three places. By Lemma 3 every record is legal. (`observer_exists`, `watch_play`)

*From a play to a motion.* Lemma 6 turns rule shafts only. In Lemma 7 one shaft turns straight to a neighboring place. If it is the ratcheted shaft, the turns a to b, b to c and c to a go forward, and c to b and a to c go back over borders without a tooth. So the pawl allows all of them. Lemma 8 turns every shaft straight to the middle of the place that it shows. For the ratcheted shaft the middle of a lies below τ and the middle of b above it, on the same side as the shaft itself. So this turn does not pass the tooth, and it can be made in both directions. ∎

Together with the machine above this gives the main statement.

**Theorem** (`every_puzzle`, Lean). *For every finite puzzle, with one-way moves or not, there is a plan of crossed shafts with one ratcheted shaft such that every solid box with this plan is the puzzle. Every position is shown. Between any two of its poses there is a motion with exactly k changes of the picture exactly when the puzzle has a solution with exactly k moves.* As above, the ratcheted shaft does not start or end exactly at the step. A fan stands on the line at least 85 degrees to each side of its places on the ratcheted shaft and on the rule shafts, and at least 130 degrees on all others.

**How exact must the tooth be?** The angle τ has to lie where the fans show both a and b. With the half width σ of crossed_shafts.md this is the range from 120° - σ to σ. For σ = 85° the tooth may be up to 25 degrees off in both directions.

## Why one element is enough for endless play

A snap works once. After k uses of k snaps nothing one-way is left. A ratchet is back where it was after one full turn, and all its teeth are fresh. Here is the exact form.

**Theorem** (`round_trips`, Lean). *Take a machine with parts of any kind. Many parts may move in one step. Only one element may have one-way steps: every step can be made backward whenever the element can go back. Suppose that the element can take back each of its steps that lies on a round trip of the element. Then every move of the puzzle that lies on a round trip of the puzzle can be reversed.*

*Proof.* Let p to q be a move, and let some solution lead from q back to p. Choose one state that shows p and one that shows q. Play from the first to the second with one change, and then back to the first. The element has made a round trip. So each of its steps can be taken back, and the first play can be run backward. It goes from q to p with one change. So q to p is a move. ∎

The proof needs no count and no bound on the size of the element. All snaps together are one element, and it never returns. How many snaps a puzzle without one-way moves on round trips needs is answered by `single_use` in SingleUse.lean: the largest number of one-way moves on a route. So no number of snaps plays the smallest ring, three positions with moves 1 to 2, 2 to 3 and 3 to 1 (`snaps_fail`). Snaps can still play puzzles in which one-way moves never lie on a round trip, such as a puzzle that ends with one click.

**Theorem** (`enough_iff`, Lean). *An element is enough for every finite puzzle if and only if it has a step from a stop d to a stop e such that it has no step from e to d, but some walk from e to d.*

The machine above shows one half. Take d as a, take e as b, and take all other stops that lie on round trips through d as c. The other half is `round_trips`.

**What a round costs.** Such an element can't be a passive toy that runs by itself. A one-way step on a closed loop needs work in every round, and here the hand supplies it when the tooth lifts the pawl. Chemistry has the same rule. Gorban and Yablonsky ([2011](https://arxiv.org/abs/1101.5280)) show that a system of reactions that is a limit of reversible ones with detailed balance can't have a one-way reaction on an oriented cycle.

**How many turns.** Let all legal states count. If a play makes k moves that have no direct way back, the tooth passes the pawl at least k times, because every other step could be taken back at once and would take the move back. Between two passes of one tooth lies a full turn. So a ratchet with one tooth makes at least k - 1 full turns. The machine above needs about one turn for each move. With the zones a, b, c repeated T times around the circle and a tooth at each step from a to b, it needs about one turn for T moves. `element_plays` covers this case too.

## Play between the teeth

Real ratchets have play. There are two kinds, and they behave differently.

**Teeth fixed on the shaft.** The shaft can go back to the last tooth and not further. This play is harmless, however large it is. With one tooth it is almost a full turn. Only one thing counts: the tooth stands in the border from a to b. More teeth at other places do no harm either.

**A clutch that catches anywhere.** A roller clutch has no teeth. It can slip back by some play from the furthest point that it has reached, wherever this point is. So each small step can be taken back at once, also the step from a to b.

- *If every state shows a position, this is fatal.* All moves of the puzzle can be reversed, for every such clutch with any play and for all rules (`loose_fails`, `play_spoils`).
- *Blank places help.* Let the play be s stops. Put s more stops between a and b. At these stops both words are frozen, q is on, the circuit says yes, and the machine shows nothing. Somebody who writes down the last position that was shown sees exactly the puzzle (`loose_ratchet`). The ratchet has s + 3 stops. Once it has reached b, it can slip back into the blank stops but not to a. In the program this machine works with s or more blank stops and fails with fewer, for s up to 3.

In degrees: let the clutch slip back by up to ψ degrees, and give the ratcheted shaft L + 3 places. The blank places reach over 360 L / (L + 3) degrees. So the same argument works as soon as

$$ \psi<\frac{360L}{L+3}. $$

Every play below one full turn is fine with enough blank places. One blank place is enough for a play below 90 degrees.

## Other one-way parts

All of these replace the same house rule of [OneLatch.lean](../../proofs/OneLatch.lean), "the latch comes out only while the button is in". So each of them plays every finite puzzle. In the first four rows the other parts slide, and the count of their places grows with the number of positions.

| One-way part | What makes it one-way | What is needed at least | File |
| --- | --- | --- | --- |
| Sprung pawl | a hidden pawl jumps down by itself, and the button lifts it with a slope | one pawl | SpringLatch.lean |
| Snap with two landscapes | the hand is too weak to open it while the button is out | exactly which pairs of landscapes will do | PushLatch.lean |
| Magnet | a strong driver pushes it in, the button pushes it out weakly | two strengths | MagnetLatch.lean |
| Weight in a box that is turned over | it falls as far as it can | three heights. Two heights, or never turning the box over, are not enough | OneWeight.lean |
| **Ratcheted shaft** | a pawl drops behind one tooth | three stops and one tooth | RatchetShafts.lean |

What the ratchet adds: all parts turn, the size follows a circuit, and the element needs no button. `enough_iff` covers all rows from one side. A part with stops is enough exactly when one of its steps can't be taken back directly but lies on a round trip. The latch with its button has such a step. A weight that only falls has none, and neither have snaps that work once. For weights this is `only_falling`, which fits `round_trips`.

## What is checked by program

[one_ratchet.py](../../lab/one_ratchet.py) explores all states of the machine for words of one bit: three to five stops with every set of free gaps, two stops, and clutches with a play of one to three stops. It also turns small boxes of two and three shafts with a pawl on a grid of 30 degrees, with all shafts turning at once, and compares the least number of changes with the rules for 40 random lists of rules. All results agree with the statements above.

## Not covered

- The force of the spring, friction, wear, a pawl that drops late, and a pawl that can be lifted.
- A pose in which the step stands exactly at the pawl. It can't go back from there, although it still shows the place a.
- Like CrossedShafts.lean, the Lean file takes fans as outlines with four listed properties and does not ask that they are rigid. That rigid sectors have the properties is written there.
- Hidden turns. Only changes of the shown position are counted. Each move can need about 4n + 4g of them.
- The size of the circuit in `every_circuit`. It is finite and can be large. A puzzle with a good circuit gets a small box.
- Play in the bearings together with the pawl. Theorem 3 of crossed_shafts.md treats the bearings alone.
- Elements that can be seen only in part by the other shafts are treated only for the clutch above. A clutch with a play of a full turn or more needs gears or hidden counters. No proof is given for that.

## Earlier work

- [OneLatch.lean](../../proofs/OneLatch.lean) plays every puzzle with at most N positions by sliding blocks, one latch and one button, 3N² + 4N - 8 parts in all. In its strictest form, `Wheel`, latch and button move in the order latch in, button in, latch out, button out, like a wheel with four stops. One shaft with those four stops could replace them at once. Three stops and one tooth do the same, and the size follows the circuit instead of the number of positions.
- Bosboom, Demaine, Diomidova, Hendrickson, Layers and Lynch, [Walking through doors is hard, even without staircases](https://arxiv.org/abs/2006.01256) (2020), Theorem 2.4. Copies of one door that closes behind a walker build every finite gadget, one-way gadgets included.
- Chung, Demaine and others, [Gadgets and gizmos](https://arxiv.org/abs/2612.10147) (2026). Reversible gadgets build only reversible ones (Corollary 4.15), and the 2-toggle builds all reversible ones (Theorem 5.10). Whether one copy of a one-way gadget would be enough for everything is not asked in the parts that were read.
- Gorban and Yablonsky, [Extended detailed balance for systems with irreversible reactions](https://arxiv.org/abs/1101.5280) (2011), for the cost of a round.

Searches for one irreversible part next to reversible ones, in motion planning with gadgets, reversible computing, mechanical computing and mechanical metamaterials, found no earlier result of this kind.
