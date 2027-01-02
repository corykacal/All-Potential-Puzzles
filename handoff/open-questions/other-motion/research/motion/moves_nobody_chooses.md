# One falling coin is enough for every move that nobody chooses

**Status:** Lean for everything in "The theorem" except the paragraph marked written. Read a second
time, see the end. **Unfinished:** the box is a list of positions and steps, and the joint between
sliding solids and a real coin is not built. The next step is the first row under Open.

A ball on a ridge falls left or right, and nobody chooses the side. For a player who knows how all
parts lie, no machine in which the player chooses every step can do this, whatever its parts and
latches are. One such part is enough. Take a finite puzzle in which every step of the hand can be
taken back, and add one coin that stands on a ridge and falls to either side. These boxes play
exactly the finite games with chance. The coin also does the work of the latch, so finite puzzles
with one-way moves need no second special part.

"Chance" means here that several outcomes are possible. How likely they are is not part of the model.
The player always knows the whole state. This matters: a closed box with a pin that lies left or
right, nobody knows where, surprises like a die although nothing in it falls.

## The theorem

Everything in this section is accepted by Lean in `proofs/NobodyChooses.lean`, on top of
`proofs/Motion.lean`. A game has states, and in each state some actions. An action is a collection
of possible outcomes. A plan says what the player does next after everything that has happened, and
it comes to a stop whatever happens. Two games are alike when each answers the plans of the other
with the same numbers of visible changes, can end nowhere new, and can be lucky in the same ways. A
careful player never relies on luck. For this player the last condition is dropped. Luck is compared
one end at a time. Whether one single action can have three outcomes or only two of them at once is
not seen (`luck_one_end`). In the box of point 4 one action of the box has exactly the outcomes of
the action that it plays (`falls`).

1. **When chance adds nothing** (`every_outcome`, `some_outcome`). A game is alike to an ordinary
   mechanism exactly when the player can have *every* outcome of every action for sure. For a
   careful player it is so exactly when the player can have *some* outcome of every action for sure.
   States that no plan can tell apart count as the same.
2. **No die without chance** (`no_die`). One throw of a die with two or more sides is not alike to
   any ordinary mechanism, even for a careful player.
3. **Shaking is not enough** (`shaking`, `shaking_no_die`). If every action with several outcomes may
   also leave everything as it was, chance adds nothing for a careful player. Such a machine is no
   die, whatever latches it has. A shake that always changes something is not covered. A wheel with
   three places that always moves on to one of the other two is such a case. A careful player can
   bring it to no other place for sure, since one of its two outcomes always misses the wanted place
   (written).
4. **One coin is enough** (`one_coin`). A game is alike to one with finitely many states exactly when
   it is alike to a box with finitely many positions, in which the hand can take back every step,
   plus one coin with three places: up, left and right. The fall changes only the coin. A step of the
   hand changes the coin or the rest and never both. Where the coin is free the hand can't move it.
   The comparison is for a player who finishes every move that was begun. The same box serves for a
   coin that falls as soon as it is free, and for a coin that may stand on the ridge for a while so
   that the hand can still go back.
5. **The coin is also a latch** (`coin_as_latch`). The same box plays every finite puzzle with
   one-way moves.
6. **Stopping in the middle matters** (`three_sides`). If the player may stop between two throws and
   see where the game stands, actions with at most two outcomes never make a die with three or more
   sides. So "finishes every move" in point 4 can't be left out.
7. **The best plan** (`best_plan`, `must_iff`). In a finite game one action for each state is the best
   plan, and nothing has to be remembered. One outcome for each action is the worst luck. Either the
   plan surely reaches the goal within n actions, where n is smaller than the number of states, and
   against the worst luck nobody is faster. Or the worst luck keeps every player away for ever.
8. **May is not must** (`may_not_must`). One throw may show the side you want, and no plan is sure.
9. **When luck only costs time** (`only_delay`). Suppose that after every outcome the player may,
   with luck, get back to where the action began. Then wherever luck can reach the goal there is a
   fixed list of actions that never loses it: whatever happens, the goal stays possible.

**Written.** In point 9 let there be N states, and let every outcome come with chance at least p > 0,
whatever happened before. From every state the list may reach the goal within N - 1 actions. So N
actions in a row reach it with chance at least p^N. After jN actions the chance of still being on the
way is at most (1 - p^N)^j, which tends to zero. The player gets there sooner or later with chance
one. There is no number of actions that is surely enough.

## Why it works

**No die.** An ordinary mechanism answers the plan "throw" with one play, which has one end. The game
has to answer that play with a plan that surely ends there. So the player can have that side for
sure. A die allows this for no side.

**One coin.** List the outcomes of the action. The control goes to a place where the coin is free,
and it falls. Left means the first outcome. Right means one of the others. Then the control moves on,
lifts the coin and frees it with the shorter list. When one outcome is left both sides mean it.

The player must not be able to throw until the side suits. Where the coin is free the hand can't lift
it. The control can go on and come back, but it finds the coin as it left it. To lift the coin it has
to go on to a place from which that throw can't be reached again. This is why all steps of the hand
may be reversible. What is still possible changes when the coin falls and when a move begins, and at
no other time (`hand_left`, `through_exact`). Before the first fall the player may go back.

**Shaking.** Whenever a plan shakes the coin, look at the outcome that changes nothing. The plan also
works from there, and it is shorter. Going on like this removes every shake. One end of the plan is
reached without any luck.

**The best plan.** Collect the states from which the goal is sure with 0, 1, 2 and more actions. The
collections grow backward from the goal. Each new number needs a new state. An outcome that lies in
the latest collection, or in none, is the worst one.

## What was known

- Alur, Henzinger, Kupferman and Vardi, [Alternating refinement relations](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf)
  (1998), compare systems in which groups of players move. The logical form and the cost of such
  comparisons are theirs. Here the steps in between are hidden and visible changes are counted.
- Cimatti, Pistore, Roveri and Traverso, [Weak, strong, and strong cyclic planning](https://cris.fbk.eu/handle/11582/353)
  (2003). Their three kinds of plans are "may", "must" and the patient plans of point 9. Only the
  abstract was read. [The planning spectrum](https://arxiv.org/abs/1109.6346) has the same three by
  who picks the outcomes.
- The backward collections in point 7 are the standard solution of games on graphs. Point 7 is a Lean
  version of it with exact numbers and fixed lists.
- `proofs/FallingLatch.lean` shows that one falling part is a latch. Here it may fall two ways.
- Points 1, 4 and 5: no earlier result found. The search covered gadgets for moving robots, planning
  and comparison of systems with chance. It was short.

## What is not covered

- A player who doesn't know the whole state, see the first section and "Hidden outcomes" below.
- No shapes. The steps of the hand form a finite puzzle that can be reversed, and that is a box of
  solids by `proofs/UniversalPuzzle.lean`. The joint between this box and a coin on a ridge is not
  built, and no program checks it.
- Whether a real coin falls both ways often enough. Skill and a slight tilt change the chances.
- The size. The control has a position for many partial lists of outcomes, far more than needed.
- Hidden outcomes. In a shaken box that you can't see into, the player knows only a collection of
  possible states. A throw makes it larger, a look makes it smaller, and the plan has to fit all
  of them. That is the setting of `hidden_games`, `opaque_box` and `proofs/BlindPlay.lean`.

## For a designer

- **The building block** is a part that has to be lifted before it can fall again. A loose die in a
  box is not a surprise: people shake until it suits. Make the lift cost the position.
- **Decide what you promise.** A ball-in-hole game is a "may" puzzle, and skill moves the chances. For
  a puzzle that can be solved by thought, ask for "must": a plan that works on every fall.
- **A gentle middle.** If every bad fall can be worked back to the start, luck costs time and nothing
  else. A bad fall that can't be taken back is a loss for good. Use it only on purpose.
- **To try:** a sliding box with one ball on a ridge as the only part that isn't pushed. The ball is
  the one-way lock and the surprise at once. Both falls open a way to the goal, but different ways, so
  that the player has to know two solutions.

## Open

| Question | First step |
|---|---|
| A real box for `one_coin` | Let the coin press one of two plates, left or right, and join these to the plates of `PlatesOnRods.lean`. Check that the coin is lifted only in the places where the control allows it. |
| The fewest control positions | A game with N positions and actions with two outcomes each. Count the positions used here and find a family that needs as many. |
| Given chances from one coin | A coin with fixed odds and finitely many positions reaches only some chances without a repeated throw. Say which, for a fair coin with at most k falls. |

## Second reading

Every definition and every main statement was read against this note, the Lean file was run again,
and the written argument was checked by hand.

| Claim | Verdict |
|---|---|
| 1, 2, 7, 8, 9 and the written part of 9 | Right |
| "No machine in which the player chooses every step can do this" | Overstated. It needs a player who knows the whole state. Repaired here and in the header |
| Alike "can't be told apart at all" (Lean comment) | Overstated. Luck is compared one end at a time. `luck_one_end` is the counterexample, and it was added |
| 3, shaking | Right. The words "where it lies" matter, and the case that is left out is now named |
| 4 and 5, one coin | Right after repair. The model let the hand go back from a ridge before the coin falls. A real free coin falls at once. The theorem now holds for both readings with one box (`now`) |
| 6, stopping in the middle | Right |
| Summary with "solid blocks that slide" | Wider than the Lean statement, which has no solids. Cut |

Not checked: the cited papers beyond their abstracts and digests, and whether the plates of
`PlatesOnRods.lean` can feel a fallen coin.
