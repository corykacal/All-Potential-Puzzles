# Is there a finite list of raw algorithms under all puzzles?

**The idea.** A few raw algorithms lie under all puzzles. Each puzzle is one of them in some physical form, and one form can be turned into another, as problems reduce to each other in computer science.

**The answer.** The idea is right when it is about parts and wrong when it is about whole puzzles. A very short list of parts builds every puzzle, and under some rules one part is enough. But there is no finite list of finished puzzles to which all others are equal, as long as the number of moves matters. What decides the matter is how parts may look at each other and what may count as the same puzzle.

Status words: **Lean** is accepted by Lean, **written** is a complete proof without a machine check, **computed** is a finite check, **known** is published. Every row links to a note with exact statements, sources and limits.

## How parts are joined decides whether a list is finite

| How parts may be joined | What counts as the same | Finite list? | The list | Status |
|---|---|---|---|---|
| Parts may look at each other in circles | One move for one move | **Yes, one part** | A coin with two sides. 2^d - 1 coins carry any puzzle with up to 2^d positions whose moves all change the position, and each move turns one coin | Lean, [kinds of moves](kinds_of_moves.md) |
| Layers. A part looks only at earlier parts. Every move can be reversed and the names of the moves are forgotten | One move for one move | **Yes, two parts** | Toggle and latch | written, rests on the theorem of Krohn and Rhodes, [layers](layers_of_puzzles.md) |
| Layers, with one-way wheels or with named buttons | One move for one move, or each button has a fixed answer | **No** | One latch and the finite simple groups, which are completely known. Every prime number needs its own wheel | no finite list: Lean. The list: known, [layers](layers_of_puzzles.md) |
| Side by side or one after the other | Moves may be stretched | **Yes, two parts** | A walk (one move and it is solved) and a trap (one move and it is solved or lost) | Lean, [fair transformations](fair_transformations.md) |
| Side by side or one after the other | One move for one move | **No** | Endless | Lean, [fair transformations](fair_transformations.md) |
| One traveller walks through devices joined by corridors | The same trips are possible | **One device builds all**, but the devices that build less are endless | A linked door at the top. Turnstiles with a prime number of stops cannot replace each other | top: known. Endless below: Lean, [travellers](travellers.md) |
| Rules on two-position pieces, with hidden pieces that never get in the way | Every play lifts | **Rules on at most three pieces build every reversible puzzle**, but the kinds of lists that build less are endless | "Not all k pieces are in" is a new kind for every k | all: Lean in `UniversalPuzzle.lean`. Endless: Lean, [kinds of rules](kinds_of_rules.md) |

The pattern is the same each time. At the top one small list builds everything. It gets there because its parts can react to each other. Below the top there is an endless supply of weaker kinds that cannot replace each other.

## What may count as the same

With no joining at all, count the puzzles that remain different ([fair transformations](fair_transformations.md)).

- **One move for one move.** Endless, even if the exit is one move away from the start (Lean).
- **Moves may be stretched.** A puzzle that stays solved is one number, its kind. All solvable puzzles whose moves can be reversed have the same kind, 2. Higher kinds appear only when a move can lose the game (Lean).
- **Only whether it can be solved.** Three kinds of position: solved, lost and open (written).

Reductions in computer science go both ways without being an equality. Two puzzles can imitate each other move by move while only one of them can be lost (Lean). So "each turns into the other" forgets traps.

## What no transformation removes

A transformation that answers one move by one move can remove loops, symmetry, the number of pieces and even nested rules. It cannot change the length of the shortest solution, the existence of dead ends, whether all solutions have the same parity, or the list of prime parts ([kept features](kept_features.md)).

**Prime parts** are the best meaning of "raw algorithm" for a finished puzzle. If a puzzle has no dead ends and no endless idling, it splits into prime puzzles that stand side by side, in exactly one way (written, half of it in Lean). There are endlessly many primes. The Tower of Hanoi is prime for every number of discs. The Chinese rings are not: with n rings they are 2^n - 1 independent switches in disguise (written).

## Turning one physical form into another

[Exchange rates](exchange_rates.md) has the full table.

- Every maze is a box of buttons that always work. It needs as many buttons as the busiest room has doors (Lean).
- Buttons that can be undone imitate one-way moves if there is some way back, and the price can be exponential: 2^n positions for "climb one rung or fall to the floor" with n rungs (Lean).
- With rules that look at w parts at a time, parts times places per part is about the w-th root of the square of the number of positions (written).
- Some directions are impossible. Free dials cannot play a maze with two long rings (written).

## Real puzzles

Among 128 small instances from 20 families, 112 differ as exact copies, 96 when one move answers one move, and 6 when moves may be stretched (computed, [census](raw_type_census.md)). Three pancakes, three books to sort and the 2 by 2 by 1 cube are exactly the same puzzle. Wolf, goat and cabbage is fairly the same as three Chinese rings that start with only the last ring on (Lean). 48 of the 128 are a straight corridor in disguise. The same raw form does not mean the same difficulty for a person.

## Solving methods

The list of methods is finite when the pieces follow rules from a fixed catalogue: local deduction and linear algebra for finding a legal position, and three kinds of greedy play for moving between positions, or else the catalogue is as hard as puzzles get (known, partly quoted from memory). Without a fixed catalogue no list is complete: for every list of methods there is a puzzle on which all of them are slow and another method is quick (Lean). Greedy play, independent parts, linear algebra, layers and landmarks are one scheme with different ways of reading progress (written). See [solving methods](solving_methods.md).

## What this suggests for new puzzles

None of these has been designed, printed or judged.

- **Rings that snap on.** Chinese rings in which a ring can always be pushed on but comes off only by the usual rule. The shortest solution from all on has n²/2 moves, rounded up, and is unique (written, computed for up to six rings).
- **Three alike.** A row of at least five discs. A move turns over three discs that show the same face. The number of heads modulo 3 never changes, which the player can discover (written, computed for small rows).
- **One choice of risk.** A tray with a long safe lane and a short lane with a hole beside every stop. No puzzle of the census has this kind.

## Open

1. Does a list of rules that has none of the three known weak properties build everything when a copy of a rule may not use one piece twice? A search found evidence against it. See "Partial work" in [kinds of rules](kinds_of_rules.md).
2. Are toggles alone enough for reversible puzzles in layers, without latches?
3. Which parts do one-way puzzles need in layers when names are forgotten? The guess is the primes of the period, toggles and latches.
4. Can a finite list of parts give every puzzle under stretched moves when every step is watched?
5. Finish the proof of unique prime parts in Lean.
