# A clock takes away the power to wait, and it can replace the latch

**Status:** Lean, except theorem 10 and the joint with solids in theorem 4, which are written. Read a second time, see the end. **Unfinished:** the length of the shaft and clocks without a common beat. The next steps are under Open.

Some parts go on by themselves: a rolling ball, a pendulum, a wound spring, running sand. Then waiting is a move too. Such a part has no solution that a crank turned by hand would not give. For hands that are quick enough it takes away one thing, the power to wait. One clock is enough for every finite mechanism in time. One clock can also do the work of the [one latch](../universal/compact_compiler.md): acts that can be taken back and a clock play every finite puzzle, also with one-way moves. But this clock has to forget something at its beat. A clock without friction gives only one-way moves from which a round trip leads back. A ball without friction remembers all pushes and hurries nobody. With friction it forgets, and only then a puzzle needs a quick hand.

Everything marked Lean is in `proofs/SelfMovers.lean`. It builds on `proofs/Motion.lean`.

## The model

A mechanism in time has states, acts that the player may do, and a tick. The tick happens at every beat, and the state fixes its result. Between two ticks the player acts as often as he likes. A second version allows at most one act for every tick. The player sees the look and counts the ticks. Two mechanisms are alike in time when each play of one is answered by a play of the other with the same number of ticks and the same number of visible changes.

## The theorems

**1. The same solutions (Lean, `solutions_same`, `free_small`).** A state can be reached with exactly k changes while the clock runs if and only if it can be reached with k changes when the player turns the clock by hand. So a finite mechanism in time has the same solutions as a box with one latch. This needs hands that can act as often as they like between two ticks. Theorem 13 shows what slow hands lose.

**2. Exactly when the clock adds nothing (Lean, `box_iff`).** A mechanism in time is like some box in which nothing moves by itself if and only if both of these hold in every state.

- Hold: the player can let a tick pass without a visible change, and afterwards no play can tell the difference.
- Hurry: what the tick would do, the player can do at once.

It is not enough that waiting never hurts. The tick must not give anything either. If some look can't be kept for n ticks, no box will do (`deadline_no_box`). For a box at rest the rule of one act for every tick changes nothing that can be done (`once_at_rest`).

**3. One clock is enough (Lean, `every_turn`, `one_clock`, `hook_needed`).** Take any mechanism in time and a box of n plates that plays its acts while the clock stands still. Add one shaft that turns by itself, one test plate and n note plates. There is one fixed list of pulls that makes this the whole mechanism in time. The list is longer than 2^n. Each pull moves one plate and has at most one hook. A hook is one other plate that lets the pull take hold or not. Without hooks a turn of the shaft leaves a plate alone or brings it always to the same place.

**4. A clock replaces the latch (Lean, `clock_for_latch`, `solids_and_clock`, `wound_play`).** For every puzzle there is a mechanism in time whose acts can all be taken back and which has exactly the solutions of the puzzle. A solution with k moves fits into n ticks exactly if k is at most n. Every position can be held for ever. In Lean the box for the acts is an assumption. For finite puzzles the acts can be reversed, so `proofs/UniversalPuzzle.lean` and `proofs/PlatesOnRods.lean` give a box of solids without a latch. That last joint is written, not in Lean.

**5. When the latch is still needed (Lean, `at_once_iff`).** A mechanism in time is like one whose acts can all be taken back if and only if each act can be taken back before the next tick. So a one-way move that happens at once needs the latch.

**6. A slow player plays an ordinary box (Lean, `calm_iff`, `late_is_forever`, `no_hurry_iff`, `around_no_hurry`).** Let a player need any number of ticks to think before each act, a number that he can't say beforehand. Afterwards he may wait for the right tick. In a finite mechanism he reaches exactly what an ordinary box reaches whose steps are the acts that come again and again, and what then comes by itself when he waits. What is still possible after as many ticks as there are states stays possible for ever. A puzzle needs no quickness exactly if the result of each single act can also be had by the slow player. If the tick never brings two states together, nobody is hurried.

**7. Momentum adds up effort (Lean, `roll_iff`, `running_start`, `stops_inside`).** Without friction, a ball with energy e and r pushes of size F can get exactly to the places that are reached without going higher than e + rF. A hump of height H between two cups is passed with r pushes exactly if H is at most rF. If the ball comes to rest in a cup after each push, it passes only if H is at most F, however often it is pushed.

**8. What the ball remembers (Lean, `counter_states`, `free_pushes`).** A part that gives a sign exactly from the H-th push on has more than H states. One ball with a hump does this. But if pushes are free and nobody counts them, the ball gets to the same places as a walker on a flat track and to nothing more.

**9. Which one-way filters gravity makes (Lean, `nested`, `filter_iff`).** From rest and without a push, the regions of two starts lie one in the other or have nothing in common. A relation on finitely many places is "from rest at x the ball can get to y" for some track with junctions if and only if three things hold: each place reaches itself, what is reached from a reached place is reached, and of two places that reach a common third one, one reaches the other.

**10. The same filters on a straight track (written).** A straight track does it too if it may have extra places without a name. Put places that reach each other into one class. By the third condition the classes form trees, with the lower classes below. Give a class the height one more than the highest class below it. Its piece of track begins and ends at this height. In between lie the pieces of the classes just below, and places at this height separate them. The members of the class are among these places, with more of them added if needed. A ball at rest at this height gets through its whole piece. A ball in a lower piece is shut in by higher places on both sides. Put the trees side by side with still higher places around each of them.

**11. A free ball sweeps its valley (Lean, `sweep`).** On a straight track a ball between two places that are too high for it visits exactly the places between them. With w + 1 such places it is back after 2w + 2 ticks with the same direction. Each chance comes again.

**12. Friction makes a deadline (Lean, `slows_down`, `two_knocks`, `rhythm_no_box`).** If each step costs one unit, a ball with energy e makes at most e steps. Take a cup with a rim of height H, a loss of c for each tick, and pushes of size F with F < H and H at most 2F. The second push brings the ball out exactly if the number g of ticks between the two satisfies gc ≤ 2F − H. With at most one push for each tick, no box at rest is like this cup.

**13. Slow hands lose solutions (Lean, `slow_hands`).** A part has three places in a row and has to be pushed twice. From the middle place it slips back at the next tick. Turned by hand, or with two quick pushes, it gets to the last place. With at most one push for each tick it never does. So theorem 1 is false for slow hands.

**14. A clock without friction is not a whole latch (Lean, `always_back`, `lossless_clock`).** Suppose the tick never brings two states together. A pendulum and a ball without friction are like this. If all acts can be taken back and the mechanism is finite, then there is a way back from everywhere. The finite puzzles that can be played with such a clock are exactly those in which every move lies on a round trip. For the converse the player gets on a round trip that passes his position, and the clock carries him along. The clock of theorem 4 does bring states together: after its tick nobody can tell whether the position is a new one or was held. So a one-way move without a way back needs a part that forgets, and in a real clock friction does that.

Random small cases of theorems 2, 6 and 9 were also computed: 6000 mechanisms with at most five states and about 4200 relations on at most five places, without a counterexample.

## Why it works

For theorem 3 the shaft tries all arrangements one after another. For each one it sets the test plate, and a plate that stands differently takes it back. If the test plate is still set, the note plates take the wanted places. At the end the plates follow the notes. This uses few plates and a very long shaft. For theorem 4 the player sets a pointer to the next position. He can change it freely, and only the tick makes the move. For theorem 6, a finite clock runs around after a while. Chances on the way into the circle pass for good, and chances on the circle come again.

## What was known

- Synchronous circuits with one clock and two rows of memory are textbook material. Theorem 3 is a version for plates and hooks.
- [Reif and Sharir](https://www.cs.hmc.edu/courses/2001/spring/cs154/assignments/Papers/p764-reif.pdf) (J. ACM 41, 1994) show that planning among moving obstacles is PSPACE-hard with a speed limit (Theorem 2.1) and NP-hard without one (Theorem 4.1). Only these statements were read, through a digest.
- [Trains, games, and complexity](https://arxiv.org/abs/2005.03192) treats play without a player. Only the statements were read, through a digest.
- [Curry](https://arxiv.org/abs/1706.06059) studies which trees arise from the low regions of a function on an interval. It is the closest known relative of theorems 9 and 10. Only the title and the link were seen.
- Theorem 8 is the usual pigeonhole argument for counters.

No earlier result was found for the other statements. The repository and a few web searches were used, and several of the searches were cut off.

## What is not covered

A ball passes a place here when its energy is at least the height. A real ball with exactly this energy stops there, so it needs a little more than the numbers say. In theorem 10 three places that reach each other lie at the same height, and a real ball has to be nudged at each of them. Each push adds energy, so the player always pushes the way the ball rolls.

A tick takes no time, so nobody acts in the middle of it or holds a plate against the shaft. The rods of the box must let go while the shaft turns. This is a house rule. Force, wear and the running down of a spring are not treated. There is one beat and no chance. Energy comes in whole units. The theorem about no box speaks about all energies, also those that a start at rest may not reach. Humps and a limited push from rest are in [limited push](limited_push.md).

## For a designer

- **A cup with a soft floor that feels rhythm.** One knock does nothing, two slow knocks do nothing, two quick knocks open. Solids alone can't do this.
- **A pointer and a clock in place of a latch.** The player can change his mind until the beat.
- **A fair timer.** Let the clock run around and not out. Then a slow thinker loses nothing. If it must run out, a crank in place of the spring keeps all solutions, if the crank turns one way only.
- **To try:** a marble in a ring-shaped valley that passes a window once each round. The player sets plates at rest, and the marble makes the one-way move.

## Open

- How many pulls does the shaft need? The proof uses more than 2^n for n plates. First step: for rules about few plates at a time, test only these plates and count.
- Two clocks whose beats have no common measure. First step: say which pairs of phases come arbitrarily close, and restate theorem 6 with windows of positive length.

## Second reading

Every definition and every main statement was read against this note, the Lean file was run again with the program for small cases, and theorem 10 was checked by hand.

| Claim | Verdict |
|---|---|
| 1, "a part that moves by itself adds no solution" | Overstated. It compares with a crank and needs quick hands. Repaired, and `slow_hands` was added |
| 2, 3, 5, 9, 11, 12 | Right. In 3 the box for the acts shows its whole state, and the list is longer than 2^n |
| 4, a clock replaces the latch | Right, but silent about the price: the one-way part is now inside the clock. Theorem 14 says exactly what a clock that loses nothing can do, and it was added |
| 6, the slow player | Right after repair. What comes by itself after the last act was missing in this note |
| 7 and 8, the ball | Right for whole units of energy. The case of equal height is an ideal case, now said |
| 10, straight tracks | Right as written, with the same ideal case |
| "A crank keeps all solutions" | Only for a crank that turns one way. Repaired |

Not checked: the cited papers beyond the digests. A short search found no earlier statement of theorem 14. It is close to the well-known fact that a finite system without loss comes back to its start.
