# Which kinds of mechanical puzzle has nobody made?

**As rules on paper there are no gaps. Every finite puzzle whose moves can all be taken back is one kind, and one-way moves make a second kind. So a new kind has to differ in what the hand feels, what the eye sees or what the player is asked to do.** The clearest gap of that sort: no puzzle was found in which the object itself counts the moves. Eleven more combinations without a known example are [listed below](#none-found).

This note gives eight choices that describe a puzzle, the values that a theorem makes equal, the combinations that a theorem closes, those with a known example and those for which a search found none. `python -B lab/puzzle_holes.py` lays them out and counts them. It contains no designs.

"None found" means a few web searches in English. It is not a claim that nobody has made one.

## Eight choices

| Choice | Values |
| --- | --- |
| **Stop.** What stops a move? | two parts touch · a third part decides · weight · a catch, such as a pawl or a spring · friction · a magnet · a cord |
| **Back.** Can every move be taken back? | yes · no |
| **Places.** How many places has a part? | two · three or more |
| **Seen.** What does the player see? | everything · only the outside · not even the start |
| **Goal.** What shows the win? | something comes out · a shape is whole · something works, such as a wheel that turns · everything has arrived |
| **Rules.** Can the rules change? | no · another card or key between plays · another card or key during play · the pieces change them by moving |
| **Task.** What is being played? | arrive · arrive within a number of moves that the object counts · the way round matters · each win is the start of the next puzzle |
| **Carry.** Does one part carry another? | no · yes |

That makes 10,752 combinations. The choices are independent except where a result below closes a combination. Whether moves can be swapped in order is left out, because it follows from Stop and Places. Sliding, turning, rolling and folding are left out too, because they are equal in logic. They still feel different.

## Values that are equal

"Equal" means the same positions, the same moves and the same lengths of solutions. It says nothing about the number of parts, hidden parts, feel or looks. Everything here needs finitely many positions.

| Equal | Why | Result | State |
| --- | --- | --- | --- |
| Two parts touch, a third part decides, and any weight, magnet, cord or click whose moves can all be taken back | A finite puzzle is a machine of two-place pieces with rules on at most three pieces exactly when its moves can be taken back. Nothing is asked about what stops a move. | `machine_iff_undoable`, as solids `box_iff_undoable` | Lean |
| Two parts touch = a third part decides | Hidden bars with more than two places do the work of the third part. | `every_rule` | Lean |
| Weight = a spring = a catch, for one-way moves | A small block that falls whenever it can is a latch, and one latch is enough for every one-way puzzle. | `falling_latch`, `one_latch` | Lean. That this latch works inside the box is open |
| Two places = more places | Helper pieces replace the extra places. | `machine_iff_undoable` | Lean |
| One part carries another = every part moves alone | A single move may change many parts at once. | `machine_iff_undoable` | Lean |
| Sliding = turning, rolling or folding rigid parts | Finitely many rigid parts have finitely many cells of positions, and boxes of sliding parts play every finite reversible map. | `finite_motion_map` with `box_iff_undoable` | Published result and a short deduction, see [what is missing](../universal/subtheorems.md#2-parts-that-turn) |
| Hidden inner parts = visible parts | One fixed list of pushes plays any chosen route, wherever the hidden parts stand. | `blind_play` | Lean, for the machine of that file |
| One goal = any other goal | The results hold for every start and goal. With free labels one machine even serves all reversible puzzles of one size. | `free_labels` | Lean |
| Another card between plays = no change of rules | Each key turns one box into one fixed puzzle. | `universal_box` | Lean |
| Another card during play, or pieces that change the rules = no change of rules | Count the card in use, or the changed part, as part of the position. | `machine_iff_undoable`, and `one_latch` if a change cannot be taken back | Short deduction here |
| Counted moves = a one-way puzzle | Count the spent moves as part of the position. | `one_latch`, which keeps the lengths | Short deduction here |
| The way round matters = an ordinary goal | Count the turns taken so far as part of the position. This needs a limit on the turns, such as the length of a cord. | `machine_iff_undoable` | Short deduction here |

**What is left is four kinds: moves can be taken back or not, and the start is known or not.** All other variety lies in the object. That is no small thing. The [guide for finding good puzzles](../../guides/finding_good_puzzles.md) shows that the object decides whether people want to play.

**Friction is an exception.** Without clicks it can hold a part anywhere, and then the number of positions has no limit (`friction_machines`).

## Combinations that a result closes

**Impossible**

| Combination | Why | Result | Count |
| --- | --- | --- | ---: |
| One-way moves, and only touching parts or cords | Solid parts that only block each other can undo every push. A cord only limits where parts can be, so it is the same. | `one_way_needed`, `push_back` (Lean). For cords a short deduction from `machine_iff_undoable` | 2,304 |
| Counted moves that can all be taken back | Taking a move back would take the count back too. So the counter needs a part that prefers one direction, and one such part is enough. | the same, and `one_latch` (Lean) | 1,344 |
| The way round matters, with two places per part and rules on pairs | Every round trip shrinks to nothing, so there is no way round. | `every_loop_shrinks` (Lean) | 96 |

**Possible, but not a puzzle**

| Combination | Why | Result |
| --- | --- | --- |
| Two places per part and rules on pairs only, hidden parts included | The shortest play moves each part once at most, and every helpful move is safe. 192 more combinations. | `two_places` (Lean), `corner_contacts` (written) |
| Cords that each join just two parts and get tighter the further a part moves | Such a cord blocks only corners. So every helpful move is safe again. | Short deduction from `corner_contacts` |
| Cords through any number of parts that only get tighter as parts move out | Pull every part in as far as it has to go, then push the others out. Nothing is ever in the way. | Short deduction here |
| One captive on a cord that must end up straight | The cord shows a way home. Going back along it uses only steps that were made before. | Short deduction from `unwind` (Lean) |
| Start unknown, sliding parts, all moves can be taken back | One fixed list of pushes solves it from every start that can be solved. Once it is known the puzzle is over. Turning parts have no such list. | `sliding_puzzle`, `turns_keep_apart` (Lean) |

**No loops when the heavier side sinks.** Let loads hang on the two ends of one cord, and let nobody lift by hand. Every move brings more weight to the ground. So no position comes back, the way round cannot matter, and every play ends.

These tests remove 3,936 of the 10,752 combinations, counted once. 6,816 are left.

## Known examples

The list is short and was sorted by hand. It shows that a value can be built. It is no census.

| Kind | Example | Source |
| --- | --- | --- |
| Two parts touch, all seen, something comes out | Rush Hour. 6 Key Box (Constantin) | [Mechanical puzzles](https://en.wikipedia.org/wiki/Mechanical_puzzle), [Puzzle Master](https://www.puzzlemaster.ca/browse/13661-6-key-box) |
| Only the outside seen, something comes out | Interlocking burrs | Mechanical puzzles, as above |
| A shape is whole | Soma cube. With parts that carry parts: Rubik's Cube, which needs rules on three pieces (`rubik_needs_three`), and Rubik's Magic | Mechanical puzzles |
| Everything has arrived | Panex | [Rob's Puzzle Page](https://robspuzzlepage.com/seqmove.htm) |
| Each win is the next start | Take apart, then put together: Cast P&P | [Kubiya](https://kubiyagames.com/products/cast-p-p-puzzle-by-hanayama-award-winning-metal-brain-teaser) |
| Two places, a third part decides | Chinese rings | Mechanical puzzles |
| A cord, and the way round matters | Derringer puzzle | Mechanical puzzles |
| A catch, one-way | Trick locks. A ball maze with one-way flaps, 1998 | Mechanical puzzles, [US5732945](https://patents.google.com/patent/US5732945) |
| Weight, one-way | Tilt (ThinkFun). Side Step (Oskar van Deventer) | [Rob's Puzzle Page](https://robspuzzlepage.com/sliding.htm), [Clickmazes](https://clickmazes.com/newtilt/new-ixtilt.htm) |
| A magnet | Magnet Unlock: 144 ways to stack three discs, one releases the plate | [Oskar van Deventer](https://i.materialise.com/forum/t/magnet-unlock-by-oskar/2621) |
| Something works | Crankity: lay gears until the wheel turns. Cards give the tasks | [Flying Pig](https://flyingpigtoys.com/collections/games/products/crankity-brainteaser) |
| Another card or plate between plays | Ling Meiro, with three maze cards. Saunders' Puzzle, 1904, with a back plate that turns over | [Rob's Puzzle Page](https://robspuzzlepage.com/routefind.htm) |
| Rules changed during play | Amaze, with walls that slide. Temple Twist, where players add and remove walls | Rob's Puzzle Page, [Opinionated Gamers](https://opinionatedgamers.com/2026/10/31/dale-yu-review-of-temple-twist/) |
| Pieces change the rules by moving | Turnstile (Steve Hayton). Revomaze Bronze | Rob's Puzzle Page |
| The captive part changes its own shape | Hysteresis Key: pushing and pulling the key shifts a pin sideways. That friction holds the pin is our reading | [Oskar van Deventer](https://i.materialise.com/forum/t/hysteresis-key-by-oskar/2856) |

These pages were read through a digest, not line by line. In three known puzzles people keep the rules, not the object. They do not count here.

- **River crossings.** La chèvre et le chou (Watilliaux, about 1885), [US528675](https://patents.google.com/patent/US528675) (1894) and [a French set of about 1904](https://cotsen.blogs.princeton.edu/2025/09/river-crossing-with-a-goat-cabbage-and-wolf-repackaged/). The patent and the 1904 set have the rules on paper only. For the oldest one this could not be found out. Two earlier patents, US232394 (1880) and US249963 (1881), are named on [Rob's Puzzle Page](https://robspuzzlepage.com/logic.htm) and were not opened. They should be read before the third row below is relied on.
- **Gnomes at Night.** Two players see one side each of a [board with a maze on both sides](https://screenwiseapp.com/media/gnomes-at-night-boardgame). The partner has to shout stop.
- **Fire Escape** (SmartGames). Each extinguisher may be used once.

## None found

Every row is possible. No result above closes it.

| Combination | What the theory says | Nearest thing found |
| --- | --- | --- |
| **The object counts the moves** and shuts after the last one | It needs one part that prefers one direction, and one is enough. Then only short solutions win, and long ones are closed. | None. No listed example counts its moves |
| **Touching loses, and a magnet enforces it** | A one-way event, so a latch in logic. | Side Step. On screen two blocks vanish when they meet. The page says that the built one leaves this out |
| **A river crossing that stops a forbidden trip by itself** | The map of wolf, goat and cabbage has 10 positions, 10 moves and one ring of six moves. Two-place parts with rules on pairs cannot make such a ring (`no_big_ring`, `two_piece_iff`, Lean). A third part has to decide, and one rod for each rule does it (`plates_on_rods`, Lean). | The sets above |
| **A card or key taken out, turned and put back as a move** | Equal to a fixed puzzle with the card as a part. Two keys for one box can be any two puzzles on the same pieces (`universal_box`). | Temple Twist, Amaze |
| **One box whose cards or keys make every puzzle of its size** | `universal_box` in general, `punched_card` with a visible card. [Punchcard](../../lab/manifest/punchcard/README.md) is a first try at it. | Exchanging a card is not new: [Ling Meiro](https://robspuzzlepage.com/routefind.htm) has three maze cards for one shuttle. Only the word "every" is open |
| **Sliding pieces that swallow other pieces and carry them** | Hooked pieces have to move in groups, so a solver that moves one piece at a time misses moves (`hook_needs_groups`, Lean). | None on the sliding pages that were read |
| **Two captives, each holding the door open for the other** | A rule on two parts is enough if a door depends on a middle place of the other part. If it depends only on an end, every helpful move is safe (`corner_contacts`). | Pigs in Clover, where one ball knocks the other out. Turnstile |
| **Loads on one cord, where the heavier side sinks** | Every play ends, and nothing repeats. So the player can get stuck but never lost. | Lewis Carroll's Captive Queen, found only as a riddle on paper |
| **Freeing one captive locks up the other**, so nobody ever resets it | Free of charge when moves can be taken back: the way back is the second puzzle. | Cast P&P, where the second half is to put it together again |
| **A flat hinged body with several legs** to untangle | A flat hinged chain always straightens and a flat ring always opens. A tree can be locked ([Biedl and others](https://arxiv.org/abs/cs/9910024), abstract). So a body with legs is the simplest shape that can really be stuck. | None |
| **A start that nobody knows, with turning parts** | The only unknown start that is still a puzzle after the first solve (`turns_keep_apart`). | None. Only one search |
| **A captive in a cage whose bars change its shape** | The same combination as the Hysteresis Key, with another object. | Hedgehog in the Cage. [The page that was read](https://en.wikipedia.org/wiki/Hedgehog_in_the_Cage) names no moving spikes |

**How to read this.** The first two rows are gaps in what the player is asked to do or what ends the game. The others are mostly new bodies for known logic. That is no reason to skip them, but a new body needs to earn its place by being clearer or nicer.

## The searches

Each line was one to three web searches, and the pages that looked closest were opened. Results came as titles, so a puzzle with an unusual name can have been missed. Shops with pictures only, clubs and most patents were not searched.

- river crossing with a mechanism: general, patents, printable models, the Watilliaux puzzle
- move counter, limited moves, a gate that drops with each tilt: general, patents
- cat and mouse with balls, magnets that catch a ball, balls that must not touch
- card or plate put back another way round, card with holes in four directions, one box with exchanged keys, two keys used in turn
- hollow or nested sliding pieces
- two balls that open gates for each other, seesaw gates
- Captive Queen, pulley and baskets, puzzles that open when scales balance
- puzzles that reset themselves, freeing one part traps another
- hinged legs to untangle, locked linkages as toys
- cage puzzles with moving spikes, pins pushed by maze walls
- closed puzzles with an unknown start
- two locks that open each other, zippers as mazes. Both gave nothing, and no theorem above speaks about them

## Where to go on

- Sort more known puzzles into `EXAMPLES` in `lab/puzzle_holes.py`. `--pairs` then shows which two values never occur together.
- Ask a collector about the first three rows before anything is called new.
- Prove the short deductions in the tables where a design comes to rest on them.
