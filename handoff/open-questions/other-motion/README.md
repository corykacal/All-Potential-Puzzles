# Folding, string, gravity and other motion in one theory

Most results of this library are about solid parts that slide. This folder adds other kinds of motion: hinges, paper, rope, tilted mazes, springs, magnets, bendy parts, parts that leave, chance, clocks and friction. For each kind it says which puzzles the motion can play, whether sliding solids can do the same, and what it saves.

Two results of the library are the yardstick. A box of loose sliding solids plays exactly the finite puzzles whose moves can all be reversed. With one latch it plays every finite puzzle (`OneLatch.lean`).

## The main picture

- **Adds no puzzle to sliding solids:** hinges, flexagons, fixed cords, closed wire rings, one bendy strip. They save parts.
- **Does the work of the one latch in its model:** a ball in a tilted tray, a weight in a box that is turned over, a sprung pawl, one magnet, a snap, one knob with snapping parts, a clock, a falling coin, a train that only drives forward, and a loose plate that the hand can't touch.
- **Gives only some one-way moves:** parts that work once. The number needed is the largest number of one-way moves on a route.
- **Goes beyond every finite box:** an endless thread in a maze with a loop, a bin without limit, two jugs whose sizes have no common measure.
- **Adds something else:** chance (nobody chooses the outcome) and clocks (waiting is no longer free).

## How far to trust each item

"Lean" means that Lean 4.12.0 accepts the file without open steps and only with the axioms propext, Classical.choice and Quot.sound. All 32 files directly in `proofs/` were checked once more in their present form, after the second reading, joined with the files named in their headers. Each note marks its statements that are written only. Written proofs had no second reading when this table was made. All 24 notes have been read a second time since then, see [Second reading](#second-reading). Literature searches were short and many papers were read only as summaries, so "no earlier result found" is weak evidence.

| Motion | Note in `research/motion/` | Lean files in `proofs/` | Main result, accepted by Lean | Next step |
|---|---|---|---|---|
| Common language | none | Motion | When two mechanisms can do the same, and how to show that one is not finite | Join it to the boxes, see Partial work |
| Hinges, levers | hinged_parts.md | HingedParts, OneLever | One lever and one latch play every finite puzzle with positions read directly on plates | Fewest hidden parts with one lever |
| Flexagons | flexagons.md | Flexagon | Exactly the trees of triangles | The V-flex |
| Folded paper | paper_layers.md | PaperLayers | Layers are rules on at most three pairs of faces | Finish the two drafts on strips |
| Thick rope | thick_rope.md | ThickRope | With slack there is a finite puzzle between the strict and the looser rope, if finitely many cells cover all shapes. That real ropes have such cells is written only | Rope without slack |
| Wound string | winding_string.md | WindingString | A tied thread turns a maze into its tree of taut walks | A post that can be pulled |
| Cords | one_cord.md | OneCord | Cords equal rows of wedges. Without side play the number of hidden places needed is at least the number of largest settings | Fewest hidden parts with three places |
| Wire rings | wire_puzzles.md | WirePuzzles | Closed rings on one bar play exactly the finite trees. The law for when a ring passes is assumed | String in place of the bar |
| One ball | one_ball.md | OneBall | One ball in one flat tray plays every finite puzzle, at most 4N+6 tilts for each move | Fewer tilts |
| Tilt tables | tilt_tables.md | TiltTables | Exactly which four tilt maps a flat maze can have | Six tilts in three dimensions |
| Many balls | shared_tilt.md | SharedTilt | Two places for each ball never need more than n commands, a pit allows 2^n - 1 | Code commands as four tilts |
| Falling weight | one_weight.md | OneWeight | One weight with three heights in a box that is turned over replaces the latch rule | Boxes that may also lie on a side |
| Jugs, balances | weigh_and_pour.md | WeighPour | Two jugs form a ring with an exact move count | Join the beam to the latch box |
| Limited push | limited_push.md | LimitedPush, PushLatch | Exact classes for a hand with limited work, and one snap as the latch | A hand that carries past shelves |
| Springs, hands | spring_and_hands.md | SpringHands, SpringLatch | What h hands and n sprung plates play, and one pawl as the latch | Rows of puzzles without a latch |
| Magnets | magnets.md | Magnets, MagnetLatch, MagnetCount | One magnet replaces the latch. Attracting magnets settle the same way in every order | Magnets in a circle |
| One knob | one_knob.md | OneKnob | One knob with snapping parts plays every finite puzzle with at most 3N(N+2) parts | Least parts for a counter |
| Bendy strip | flexible_part.md | FlexiblePart | A strip that shows a rule with w bends needs at most w^2 bends to play it, and some rules need all | Two-place plates |
| Trains | trains.md | Trains | A train that only drives forward plays every finite puzzle | Common switches |
| Single use | single_use.md | SingleUse, SingleUseBox | k parts that work once suffice exactly when no route has more than k one-way moves | Fewest plates |
| Supply | outside_supply.md | OutsideSupply | A coin with h ledges pays for h+1 one-way moves | Draw the smallest coin box |
| Take apart | take_apart.md | TakeApart | Exact class. If parts only block, no part has to go back in | Free play with solid bars |
| Chance | moves_nobody_chooses.md | NobodyChooses | A reversible box and one falling coin play every finite game with chance | Give the coin a shape |
| Clocks | self_movers.md | SelfMovers | Exactly when a self-moving part can be replaced by a box at rest | Shaft length |
| One-way parts together | one_way_parts.md | OneWayParts | Anything that keeps the latch in while the button is out, and does not get in the way, turns one box of sliding solids into every finite puzzle. Weight, pawl, magnet and snap are examples | One list of cubes for the box and the added part |
| Friction | friction_holds.md | FrictionHolds | A peg that only pushes and one untouched plate play every finite puzzle | Smaller tiles, wedges |

The models are rules about places unless a note says that it builds solids. Forces, wear and printed gaps are not tested, and nothing was built.

## Groups, status and place in the repository

All 32 files directly in `proofs/` are in one of these groups. "Read" means that someone who did not write the note checked it, and that the note ends with a section "Second reading". The next step of each note is in the table above. The rows for `research/open_questions.md` are in `filing/`.

| Group and overview | Notes | Lean files | Status | Unfinished, with the next step | Place in the repository |
|---|---|---|---|---|---|
| **Common language** | none | Motion | Lean | One theorem for all kinds of motion, see Partial work | `proofs/` |
| **String, wire, bending, hinges, paper.** [soft_parts.md](research/motion/soft_parts.md) | one_cord, winding_string, thick_rope, wire_puzzles, flexible_part, hinged_parts, flexagons, paper_layers | OneCord, WindingString, ThickRope, WirePuzzles, FlexiblePart, HingedParts, OneLever, Flexagon, PaperLayers | Lean for the stated models. Read | Strips that fold (draft), rope without slack, the law of the wire rings is assumed | `research/motion/` |
| **Gravity and one shared control.** [gravity_parts.md](research/motion/gravity_parts.md) | one_ball, tilt_tables, shared_tilt | OneBall, TiltTables, SharedTilt | Lean. Mazes for many balls are tables without walls. Read | A tray that is safe against a quick hand, many balls with only four tilts | `research/tilt/`, which holds the other notes on balls in tilted mazes |
| The same | weigh_and_pour, one_knob, trains | WeighPour, OneKnob, Trains | Lean. Read | Forces for the knob that can be printed, trains with common switches | `research/motion/` |
| **One-way parts.** [one_way_parts.md](research/motion/one_way_parts.md) | friction_holds, limited_push, magnets, one_weight, single_use, spring_and_hands | FrictionHolds, LimitedPush, PushLatch, Magnets, MagnetCount, MagnetLatch, OneWeight, SingleUse, SingleUseBox, SpringHands, SpringLatch, OneWayParts | Lean for the rules. Read. The overview is also the proof note of OneWayParts, and that one file had no second reading | Rows of puzzles without a latch (draft), a weight latch for all six ways a box can lie | `research/motion/` |
| **Chance, clocks, supply.** No overview page | moves_nobody_chooses, self_movers, outside_supply | NobodyChooses, SelfMovers, OutsideSupply | Lean for the rules. Read | The coin has no shape yet: join it to `PlatesOnRods.lean`. The shaft of the clock is far too long: follow a circuit and count | `research/motion/` |
| **Taking apart** | take_apart | TakeApart | Lean, with connected solids. Read | Free play without a house rule, see the note | `research/apart/` if that area exists by then, otherwise `research/motion/` |

**Why an area `research/motion/`.** AGENTS.md asks to use the areas that exist and to add one only when several notes fit nowhere else. Here about twenty notes on string, wire, paper, hinges, springs, magnets, friction, trains, supply, chance and clocks fit none of the 13 areas. The nearest one, `universal/`, is about solid parts that only block. The notes also share one language, `Motion.lean`, and one question: what does this kind of motion add to sliding solids? The notes on balls do fit in an area that exists, so they go to `research/tilt/`.

## Second reading

**Chance, clocks, supply, taking apart.** All four main Lean statements say what the notes claim, after these repairs:

- **Chance.** That no reversible box is a die holds for a player who knows the whole state. A closed box whose inside is not known can look like a die. One coin is enough whether it can stand on the ridge for a while or falls at once (`one_coin`). One lucky end at a time doesn't show everything: two games can agree on every single end and still differ in how many outcomes one action has (`luck_one_end`).
- **Clocks.** A clock replaces the latch only for a hand that is quick enough. With one act for each tick, solutions are lost (`slow_hands`). And the clock must forget something. If no tick ever brings two states together, it plays exactly the puzzles in which every move lies on a round trip (`lossless_clock`). So a pendulum without friction is no latch.
- **Supply.** Each visible one-way move costs at least one fall, also when the hand may lift parts (`price_lifted`). One fall is counted from rest to rest.
- **Taking apart.** The box is exact under the house rule of one bar at a time. Two of its five results are also in the folder on taking apart, one of them in a stronger form. The note says which result is stronger.

**The other groups.** Each note lists its own repairs in its last section.

## Partial work

| Item | State | Next step |
|---|---|---|
| Any mechanism against the box with one latch. Claim: a mechanism plays like the box with one latch exactly when it is `Small`, and like the box without a latch exactly when every play can also be taken back up to states that no play tells apart | **Draft idea, no Lean proof.** Several notes prove special cases | For a finite mechanism let the positions be its states. Join q to r when one step or one visible change leads from q to r. Use `every_puzzle` and `free_box` of `OneLatch.lean`, then count only changes of the look |
| A folded strip with two long ends, and folding as a finite mechanism: `proofs/unfinished/PaperStripsBend.lean`, `PaperStripsCount.lean` | **Draft, failed so far.** Lean stops at arithmetic steps in the first file, and a later run did not end | Repair `bend_eq`, then check the second file |
| Plates and rods for a flexagon: `raw/flexagon_box.py` | **Computed** for random trees with up to six triangles: 2t plates, at most 2t - 2 rods | Prove the rule list for every tree |
| Springs for rows of puzzles without a latch | **Draft** in `spring_and_hands.md` | Prove the lower bound a + b - 2 |
| Slanted and round walls for tilt tables | **Unchecked**, in `tilt_tables.md` | Small cases by program |
| One map of all kinds of motion with unused combinations | **Not started** beyond the picture above. Each note ends with a combination to try | Collect the sections "For a designer" and search for known puzzles |
| Wedges that lock themselves, jamming, sidings, three jugs, siphons, balls that block each other | **Not started** | See the open questions in `filing/` |

Routes that failed are listed under dead ends in `filing/`. Among them: one swallowed coin for each one-way move is false, since a ledge lets it pay twice; counting turns around one post fails when turns are unseen; and blocks with fixed tips count only to one.

## Folders

| Folder | Holds |
|---|---|
| `proofs/` | 32 accepted Lean files. The header of each names the files to put in front |
| `proofs/unfinished/` | Two drafts that Lean does not accept |
| `research/motion/` | 24 notes, a new area for `research/`, and the overview pages `soft_parts.md`, `gravity_parts.md` and `one_way_parts.md` |
| `lab/` | Programs with tests, and `flexagon.py` and `soft_parts.py` without tests. All five tests pass. From the top folder run `python -B -m lab.test_one_ball`, and the others directly, such as `python -B lab/test_bar_box.py` |
| `filing/` | For each subject the rows for the index, known results, dead ends, open questions and everyday words |
| `raw/` | Search programs as they were used, rough and without tests. They support no claim beyond small cases |

To file this folder: move the files to the same places in the repository, enter the rows from `filing/`, and move each item under Partial work to `research/open_questions.md`.

## Filing in one commit

A trial in a copy of the repository passed `python -B lab/index.py --check` with all notes, the 32 accepted Lean files and all rows in place, after the corrections listed in `filing/motion.md`. The two drafts were not part of the trial.

1. Copy `proofs/*.lean` to `proofs/`, `lab/*.py` to `lab/`, and the notes to the areas in the table of groups.
2. **One name is taken twice.** `handoff/open-questions/take-apart/` has another `proofs/TakeApart.lean`. Rename the one here to `BarTakeApart.lean`, and change the name in `take_apart.md`, `filing/apart.md` and `lab/bar_box.py`.
3. Enter the rows from `filing/`. Start with `filing/motion.md`. It has the row for `Motion.lean`, which the other rows need, and a list of slips in the other rows that stop the check.
4. For the three notes that go to `research/tilt/`, change their paths in the `where` lines and in `research/open_questions.md`, and the links in `gravity_parts.md`. `python -B lab/index.py --relink` mends the links, but it also changes about 60 files under `handoff/` and `lab/` that have nothing to do with this folder. Leave those out of the commit.
5. Link the overview pages, `take_apart.md` and the three notes on chance, clocks and supply from `research/README.md`.
6. Put the two drafts from `proofs/unfinished/` into `proofs/` with the words WORK IN PROGRESS in the first lines, and correct the paths in `paper_layers.md` and `filing/paper.md`.
7. From `raw/`, file `clock_check.py` as `lab/test_self_movers.py` and `flexagon_box.py` as `lab/flexagon_box.py`, since `flexagons.md` cites it. The other programs support no claim and can be left out. `apart_bars.py` is replaced by `lab/bar_box.py`.
8. Delete this folder in the same commit. Three links work only after two other folders are filed: two from `take_apart.md` to `research/apart/` (folder `take-apart`), and one from `one_way_parts.md` to `research/universal/one_ratchet.md` (folder `turning-theorem`).

