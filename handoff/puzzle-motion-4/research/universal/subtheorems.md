# What the universal theorem still lacks

This page lists the missing pieces and nothing else. [The map](../../INDEX.md) explains the step codes, and names in `code` are entries of `index/theorems.md`, `index/known.md` or Lean files in `proofs/`.

## The theorem we are after

**For puzzles.** Every finite puzzle is a closed box of loose solid parts. It does not matter whether its moves can be reversed. Whatever the hidden parts are doing, the box can be played from one full arrangement to another with exactly k changes of what it shows if and only if the puzzle has a solution with exactly k moves. Different ways to solve stay different. The box is about as large as the shortest description of a single move. It still works when the parts are printed a little too small and can turn in their gaps. What is impossible is part of the theorem.

**For motion in space.** The same for anything that rigid parts can do, with travel, hidden information and waiting included.

## What is settled

| Part of the puzzle theorem | Where |
|---|---|
| A finite puzzle is a machine of two-position pieces with rules on at most three pieces exactly when its moves can be reversed. A move may change many parts at once | `UniversalPuzzle.lean` `machine_iff_undoable` |
| The size follows a circuit that checks one move | `UniversalPuzzle.lean` `small_machine`, `CompactMachine.lean` |
| One machine plays all puzzles of a given size after its switches are set | `UniversalPuzzle.lean` `one_box`, `CircuitBox.lean`, `SlimBox.lean` |
| Every list of such rules is a closed box of loose blocks that can be put together. Solutions keep their exact lengths | `PlatesOnRods.lean` |
| One fixed box plays everything on n plates when one loose key is exchanged | `UniversalBox.lean` |
| Continuous sliding, and small gaps between printed parts, add nothing | `GridMotion.lean` |
| The machine can have exactly the loops of the puzzle, in logic | `NoIdleLoops.lean` `exact_iff_undoable`, `LoopsKept.lean`, and at the size of a circuit `ThreeCopies.lean` |
| The player can play every solution without seeing the hidden pieces | `BlindPlay.lean` |
| Limits. Rules on two pieces are not enough, some hidden work is unavoidable, and the number of switches is exact | `PuzzleLimits.lean`, `SwitchCount.lean`, `OneKey.lean` |

`PlatesOnRods.lean` is the solid version of `machine_iff_undoable`. Its theorem `box_iff_undoable` takes one half of `machine_iff_undoable` as a hypothesis, and the two files were joined in one run of Lean.

**One small solid box for all puzzles.** This follows from the files above. `machine_box` of `PlatesOnRods.lean` turns every list of short rules into a box with one plate for each piece and one rod for each rule. The list of `one_slim_box` therefore gives one box with at most 165 M parts, where M = N (log N + 1), N = 2 n + 3 g + 1, and g gates check a move between two pictures of n bits. The switches are plates too. They are set once and then left alone. The step that is not written out in Lean is that the other plates and the rods can do everything while the switches rest. It is part of item 1.

## What is missing

### 1. One theorem for reversible and one-way moves

- **Statement.** Every finite puzzle, with one-way moves or without, is such a box with one latch. The latch is one plate that clicks in and can only be pulled out again while a second plate, its release button, is pushed in. Without the latch no box can play a one-way move.
- **Why it is needed.** It removes the condition "its moves can be reversed" from the whole theorem. Every motion of loose solids can be run backward, so one-way moves need something that is not a plain solid. The theorem says how much is needed.
- **Status.** There is a construction with two pictures of the position. The latch turns the view from the first picture to the second. Lean has the half that says a latch is necessary (`undoable_of_box`). The other half is not finished.
- **Published?** Self-closing doors and doors with an opening and a closing path simulate every finite gadget, one-way ones included (`door_gadgets`, `motion_gadgets`). There a token walks through many copies of the door and lengths are not counted. No source was found for one latch in all, exact lengths and solid parts.
- **Beyond puzzles.** It says how many irreversible elements a finite machine needs, and the answer is one.

### 2. Parts that turn

- **Statement.** Take the box of plates and rods with a gap below a stated width. Motions that may tilt and turn the parts reach the same whole arrangements as whole steps.
- **Why it is needed.** Real parts are never held exactly. A rod is thinner than its window and can tilt.
- **Status.** Open. `GridMotion.lean` covers sliding with gaps. `crossbar_tolerance.md` bounds side play of crossed bars and samples tilt.
- **First step.** Bound how far a rod can tilt inside its windows, then show that it still cannot pass a plate in the wrong place.

What is known about turning in general:

- Finitely many rigid parts always have a finite map, also when they turn. The space of arrangements splits into finitely many connected cells, and it can be computed which cells touch (`finite_motion_map`). So every such mechanism already is a finite reversible puzzle. Its positions are the cells, and a move passes from a cell to a touching one. By `box_iff_undoable` a box of blocks that only slide plays the same graph. This is a short deduction and has not been written out. It covers jumbling puzzles such as the Helicopter Cube, robot arms and hinged chains, as long as the number of rigid parts is finite.
- The general map is far too large to use, and it says nothing about the fewest moves of a hand.
- A puzzle jumbles when its turns get blocked halfway and no finite number of extra cuts opens them. For two overlapping turning discs it is known when that happens (`two_disc_jumbling`). For solids no theorem was found (`jumbling_solids`).

What a puzzle version would add: a finite list of stops read directly from the axes and cuts, namely the angles at which another turn becomes possible, a proof that every motion is a walk between these stops, and a bound on their number. Then a jumbling puzzle could be solved and redesigned like any other graph.

### 3. Different ways to solve stay different in the solid box

- **Statement.** Two plays of the solid box with the same ends can be deformed into each other exactly when they show the same solution after moves that are taken back at once are removed.
- **Why it is needed.** Without it the box may have idle loops that the puzzle does not have.
- **Status.** Proved in Lean in logic (`exact_iff_undoable`, and for plates and rods `loops_kept` and, at the size of a circuit, `three_copies_keep_loops`). Open for solids.
- **First step.** A rod has four places around a square. Show that every loop of the box that changes no plate shrinks, and then use `same_trace` of `NoIdleLoops.lean`.
- **Published?** Shapes of solution spaces of rules on three switches are known to be universal (`solution_topology`). That result has no size bound and no solids.

### 4. Full shape at small size

- **Statement.** Holes of every dimension are kept, and the size follows a circuit that checks the legal positions.
- **Status.** Written proof if a circuit checks whole faces (`compact_topology`). Open if only single positions are checked. For loops alone that is enough (`three_copies_keep_loops`). For general circuits the test for a face is as hard as proving that a formula has no solution.
- **Needed for.** The theorem about motion in space. The puzzle theorem can do with item 3.

### 5. One statement in one file

- **Statement.** The puzzle theorem above, with size, solids, one-way moves and limits together.
- **Status.** The parts exist in separate files with their own copies of the definitions. Items 1 and 3 come first.

### 6. What a hand needs

Handles through the wall, a joint for the two halves of a plate, friction and force. `PlatesOnRods.lean` treats none of them. They need a model and a printed trial more than a theorem.

### Later, for motion in space

- **Travel.** How far things move, with loose parts (`windowed_distance`, `true_prices_loose`, step E), and the sharp number of travel meters (step C).
- **Hidden information.** The closed box for hidden information with loose parts (`opaque_box`, step B).
- **Departure.** Leaving every hidden position in time (`departure_all_dimensions`, step D). Both halves of the proof passed a second reading after small repairs, see `departure_criterion_section2_review.md` and `departure_criterion_review.md`.
- **Everything at once.** One machine with all properties and small size (`all_at_once`, step A).

## Limits that belong to the theorem

- **The number of parts has to grow.** With a fixed number of rigid parts one decides in polynomial time whether two arrangements are joined (`few_bodies_easy`). For puzzles given by circuits the same question is PSPACE-complete. So no fast recipe can turn every small circuit into a small machine with, say, 100 parts, unless P = PSPACE. This does not touch `CircuitBox.lean`, `SlimBox.lean` or `PlatesOnRods.lean`, where the number of parts grows with the description. It does not touch `one_maze` either. That machine has three bars, and its size follows the number of positions.
- **Most puzzles are not small.** Some puzzles on n switches need more than 2^n/(3 n) rules on three pieces (`SwitchCount.lean`).
- **Solids alone are reversible.** No box of loose solids plays a one-way move (`undoable_of_box`).

## How far along

This is a count of parts and not of difficulty.

| Part of the puzzle theorem | Done |
|---|---|
| Logic with exact lengths | 1 |
| Small size from a description of the moves | 1 |
| One machine for all puzzles of a size | 1 |
| Limits | 1 |
| Solid parts and assembly | 1 |
| Continuous sliding and small gaps | 1 |
| Reversible and one-way together | 0 |
| Different ways to solve stay different | 1/2 |
| Parts that turn | 0 |
| One statement | 0 |

That is 6.5 of 10. So the puzzle theorem is about **65 percent** done. A fair range is 55 to 75, because the open parts may be harder than the finished ones. Item 1 would bring it to 75.

The theorem about motion in space is about **25 percent** done, with a range of 15 to 35. It needs the puzzle theorem, the cells of item 2 written out, full shape at small size, travel, hidden information, departure, one machine for everything, and turning with gaps. Parts of each exist as written proofs with conditions. Forces and timing have not been started.

## Is the theorem new?

- The bare statement that every finite reversible puzzle is a machine with small rules follows in a few lines from published lemmas. Gopalan, Kolaitis, Maneva and Papadimitriou ([2006](https://arxiv.org/abs/cs/0609072), Lemma 3.5) cut long rules into rules on three switches and keep connections. Take one switch for each position, allow two switches together only for joined positions, and read the first switch that is on.
- No source was found for the size that follows a circuit, for the solid boxes with exact lengths, for the exact list of puzzles that rules on two pieces can play, for the least hidden work, for the exact number of switches and for play without seeing the hidden pieces. The searches and the nearest results are in `universal_puzzle_prior.md` and in `index/known.md`.
- "No source was found" is the outcome of a targeted search and not a proof of priority.
