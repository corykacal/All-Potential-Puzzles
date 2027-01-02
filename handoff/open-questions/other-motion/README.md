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

"Lean" means that Lean 4.12.0 accepts the file without open steps and only with the axioms propext, Classical.choice and Quot.sound. All 31 files directly in `proofs/` were checked once more after they were finished, joined with the files named in their headers. Each note marks its statements that are written only. Written proofs have had no second reading. Literature searches were short and many papers were read only as summaries, so "no earlier result found" is weak evidence.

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
| Friction | friction_holds.md | FrictionHolds | A peg that only pushes and one untouched plate play every finite puzzle | Smaller tiles, wedges |

The models are rules about places unless a note says that it builds solids. Forces, wear and printed gaps are not tested, and nothing was built.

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
| `proofs/` | 31 accepted Lean files. The header of each names the files to put in front |
| `proofs/unfinished/` | Two drafts that Lean does not accept |
| `research/motion/` | 24 notes, a new area for `research/` |
| `lab/` | Programs with tests, and `flexagon.py` without a test. All five tests pass. From the top folder run `python -B -m lab.test_one_ball`, and the others directly, such as `python -B lab/test_bar_box.py` |
| `filing/` | For each subject the rows for the index, known results, dead ends, open questions and everyday words |
| `raw/` | Search programs as they were used, rough and without tests. They support no claim beyond small cases |

To file this folder: move the files to the same places in the repository, enter the rows from `filing/`, and move each item under Partial work to `research/open_questions.md`.
