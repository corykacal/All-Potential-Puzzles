# What gravity and one shared control can do

Parts that only block each other are moved by hand, and every move can be taken back. Here something else moves them: a tilt of the whole tray, a weight that falls, or one knob, lever or engine for all of them. This page says what each of these can play, and where it stops.

**In short.** One ball and four tilts are enough for every finite puzzle, and so are one knob with snapping parts, or one train that only drives forward. What they add is the one-way move and the single hand. They do not add new puzzles. All results assume that everything comes to rest before the next move.

**Words.** A *puzzle* is a set of positions with moves between them, and some moves may be one-way. A part *plays* a puzzle if from every state the plays with k visible changes lead exactly to the positions that k moves reach (`Mech.Is` in [Motion.lean](../../proofs/Motion.lean)). N is the number of positions. *Lean* means accepted by Lean, *written* means a full proof in the note, *computed* means checked by a program in the range given.

## Gravity

| Part | What it can do | Where it stops | Status and source |
| --- | --- | --- | --- |
| One ball in a flat tray, tilted four ways | Every finite puzzle. At most 4N + 6 tilts for a move, in 10N - 1 by 8N - 1 cells. One cell for each pair of positions is the switch for that move. | One tilt that is changed while the ball rolls leads past all switches (computed for 2 to 6 positions). | Lean: `one_ball`, `few_tilts`, `size_of_tray`, `door_iff`. [One ball](one_ball.md) |
| The same ball, pushed by hand | Only moves that can be taken back. | Seven positions with a move between any two are impossible in a flat tray (written). | Lean: `hand_reverses`. [One ball](one_ball.md) |
| One ball, no extra resting places | Exactly the tables of four tilts that pass three simple tests. n places fit in n by n cells. A program draws the maze. | More levels add nothing. | Lean: `tilt_table`, `maze_of_good`, `levels_add_nothing`. [Tilt tables](tilt_tables.md) |
| Two balls in two mazes, same four tilts | The same as one ball in one larger maze. | Saves cells and adds no new table. Balls that block each other are not covered. | Lean: `two_balls`. [Tilt tables](tilt_tables.md) |
| n balls in different mazes, any number of shared commands | With a third place, a pit, for each ball: every puzzle with up to 2^n positions, plus a lost position. With 2n + 1 commands the shortest solution can have 2^n - 1 moves. | With two places each, n commands always suffice. The commands are lines of a table. No maze with four tilts is built. | Lean: `three_places`, `long_play`, `two_places_short`. [Shared tilt](shared_tilt.md) |
| n balls in copies of one maze | With a command for each pair of places: every arrangement that keeps the two limits on the right. | Balls that meet stay together, and some place ends up empty. Straight tilts lose even more as soon as there are three places (written). | Lean: `together`, `one_empty_place`. [Shared tilt](shared_tilt.md) |
| One ball that falls through a punched card, with a lift | Every table of moves. The card is the table, and each move is one fall. | The box has to stand upright. | Computed for N up to 4, Lean unfinished: [BallCard.lean](../../proofs/BallCard.lean) |
| One small weight behind a bolt | It is a latch: in at any time, out only while a button is in. | Upright box only. Joining it to a whole box is unfinished in Lean. | Lean: `falling_latch` in [FallingLatch.lean](../../proofs/FallingLatch.lean), [LatchBox.lean](../../proofs/LatchBox.lean) |
| One weight in a box that is turned over | Every finite puzzle, with three heights. | Two heights give reversible puzzles only. Without turning or lifting, every move on a round trip can be reversed. | Lean: `one_weight`, `two_heights`, `only_falling`. [One weight](one_weight.md) |
| Two jugs, a tap and a sink | For p and q units without a common divisor, a ring of 2(p + q) - 1 contents with one-way short cuts and one place beside it. The fewest moves are known exactly. | Without a common measure infinitely many contents come up. Real jugs are not exact. | Lean: `two_jugs`, `measure`, `small_iff`. [Weigh and pour](weigh_and_pour.md) |
| A seesaw as a test | "Left number at most right number" for n plates each: one seesaw, or 2^n - 1 rods. | For "an even number is on" it saves nothing. Visible plates only. It tests a setting and does not stop a hand. | Lean: `compare`, `even_rule`. [Weigh and pour](weigh_and_pour.md) |
| A seesaw with a dead zone | It remembers which pan had the weight last. | Without a dead zone it remembers nothing. | Lean: `beam_fair`, `no_memory`, `rocker_moves`. [Weigh and pour](weigh_and_pour.md) |

## One shared control

| Control | What it can do | Where it stops | Status and source |
| --- | --- | --- | --- |
| One knob, parts that snap between two places, springs between pairs | Exactly what finite mechanisms can do. At most 3N(N + 2) parts. The turning point of the knob is the choice. | Hidden snaps are needed. Without them no position may have more than two moves, and each position must lead to one with at most one move. The forces are far from real ones. | Lean: `one_knob`, `every_puzzle`, `loud_knob`. [One knob](one_knob.md) |
| One knob, parts that only help each other | They come back with the knob. | They can't count strokes. With parts that hinder, 6m parts count to m. | Lean: `return_point`, `no_counting`, `stroke_counter`. [One knob](one_knob.md) |
| One lever between sliding blocks, positions read directly on plates | One push lifts one plate and lowers another. Then every reversible puzzle is possible, and with one latch every finite one. | Without a lever all plates in a push go the same way, so "one of three is up" is impossible. The lever is a rule, not a solid. | Lean: `which_puzzles`, `one_lever`, `one_of_three`. [Hinged parts](hinged_parts.md) |
| One engine and a train of m + 1 cars | Forward only: every finite puzzle. With backing up: exactly the finite reversible ones, and the cars remember the last m steps. | On a finite track it is a finite mechanism. Without loops it turns around only at a junction with three arms of m links. A ratchet has to forbid backing up. | Lean: `same_track`, `trains_exactly`, `record`, `turns_iff`. [Trains](trains.md) |

## Limits they share

- **No new puzzles.** The ball, the knob, the beam and the train on a finite track are like mechanisms with finitely many states (Lean: `tray_small`, `one_knob`, `beam_small`, `forward_small`). The box with one latch in [OneLatch.lean](../../proofs/OneLatch.lean) plays all finite puzzles too. What is saved is parts, hands or a house rule. The one exception is two jugs without a common measure, on paper.
- **One-way moves need a cause.** It is the roll to the wall, the fall, the snap or the ratchet. Without the roll, the fall or the ratchet every move can be reversed (Lean: `hand_reverses`, `push_back`, `trains_exactly`).
- **Rest before the next move.** No result covers a player who is faster than the ball, the weight or the beam. For the ball this breaks the puzzle.
- **Ideal parts.** Friction, momentum and bouncing are left out. Only for a ball in a maze in space are there notes on real shapes: [cells](../tilt/tilt_solid.md), [slow turns](../tilt/tilt_turn.md), [rough walls](../tilt/tilt_tolerance.md).

## Open

- A herd with pits and only four tilts: how many places does each ball need? ([Shared tilt](shared_tilt.md))
- A tray in which a quick hand does no harm. First step: forbid crossings and see which puzzles are left. ([One ball](one_ball.md))
- The fewest tilts for a move: between about log3 N and 4N + 6. ([One ball](one_ball.md))
- A knob machine with forces that can be printed. ([One knob](one_knob.md))

The notes on the ball, tilts, jugs, knob, lever and trains were read a second time, and each has a table of what was checked. The weight, the falling latch and the punched card are quoted from their own notes.
