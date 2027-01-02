# Check the proofs yourself

Three commands compile every Lean proof in this repository and list what each main theorem assumes. Nothing else has to be trusted except Lean itself and your own reading of the statements below.

## Run it

Install [elan](https://github.com/leanprover/elan), which fetches the right Lean version by itself, and Python 3.9 or later. No Lean packages are needed.

~~~sh
git clone https://github.com/corykacal/All-Potential-Puzzles && cd All-Potential-Puzzles
lake build
python -B lab/axioms.py
~~~

The first build took 8 minutes with three threads on a machine with four cores. The report on all axioms then took 12 seconds (`python -B lab/axioms.py --no-build --jobs 4`). On January 2, 2027 it listed 669 main theorems in 215 files and nothing beyond the three usual axioms.

`lake build` compiles `Puzzle.lean` and every file in `proofs/`. `lab/axioms.py` asks Lean for the axioms of each theorem named in [index/lean.csv](../index/lean.csv). To see one statement, run `python -B lab/index.py --lean UniversalPuzzle machine_iff_undoable`. `python -B lab/check_station.py` is a second, slower route that checks every theorem, helpers included, without Lake.

## What a green result means

- **It means** that Lean accepted every proof, that no proof has a gap (`sorry`), and that the main theorems rest only on `propext`, `Quot.sound` and `Classical.choice`, the usual axioms of Lean.
- **It does not mean** that a statement says what its name or our notes say. Only reading the statement and its definitions shows that. It also says nothing about written proofs, tilting parts, friction, strength or printed plastic.

Some files have no `import` line. Their first comment says which files come before them. The build puts those imports in front of a copy and leaves the file alone.

## Ten statements to read

They carry the theorem that [every finite puzzle can be a box of loose parts](../research/universal/subtheorems.md). For each one, read the theorem and then the listed definitions in the same file, or in the file named in brackets.

| File and theorem | In plain words | Check by eye |
|---|---|---|
| 1. [UniversalPuzzle](../proofs/UniversalPuzzle.lean) `machine_iff_undoable` | A finite puzzle is a machine of two-position pieces with rules on at most three pieces exactly when its moves are reversible. | `Puzzle`, `Undoable`, `Route`, `OneMove`, `Play`, `Plays`, `Rule`, `Meets`, `Short`, `Listed` |
| 2. [UniversalPuzzle](../proofs/UniversalPuzzle.lean) `small_machine` | The machine needs 4n + 3g + 4 pieces if a circuit of g gates checks one move between pictures of n bits. | `Gates`, `Gates.value`, `Says`, `Right`, `Piece`, `shown`, `size` |
| 3. [SlimBox](../proofs/SlimBox.lean) `one_slim_box` | One machine, set once by switches, plays all reversible puzzles up to a given n and g. | `Setting` [UniversalPuzzle], `Simple` [CircuitBox] |
| 4. [PlatesOnRods](../proofs/PlatesOnRods.lean) `machine_box` | Every such machine is a closed box of loose solid blocks with one plate for each piece and one rod for each rule. | `Box`, `Fits`, `Slide`, `Box.Turns`, `Box.Plays`, `Box.Made`, `Whole`, `Machine` |
| 5. [UniversalBox](../proofs/UniversalBox.lean) `universal_box` | One fixed box with n plates becomes every puzzle on n two-place pieces when one loose key is exchanged. | `Legal`, `Slide`, `Play`, `Reads`, `Route`, `OnePiece`, `Boxed`, `Spread`, `Steps` |
| 6. [GridMotion](../proofs/GridMotion.lean) `printed_iff_whole` | Continuous sliding of parts with gaps below a stated width joins the same arrangements as whole steps. Parts do not turn. | `Line`, `Continuum`, `Continuous`, `Glide`, `solids`, `Legal`, `Step`, `cells` |
| 7. [NoIdleLoops](../proofs/NoIdleLoops.lean) `exact_iff_undoable` | The machine can have exactly the loops of the puzzle. This is about the machine and not yet about the solid box. | `Exact`, `Walk`, `Deform`, `Solution`, `solution`, `Same`, `swap` |
| 8. [BlindPlay](../proofs/BlindPlay.lean) `blind_iff_undoable` | Some machine for the puzzle lets a player follow any solution without seeing the hidden pieces. | `push`, `run`, `record`, `Blindly`, `Blind`, `Walk`, `final` |
| 9. [PuzzleLimits](../proofs/PuzzleLimits.lean) `three_is_least` | Rules on two pieces are not enough for every reversible puzzle, and rules on three are. | `Width`, `Plays` [UniversalPuzzle] |
| 10. [OneLatch](../proofs/OneLatch.lean) `one_latch` | One box with one latch is every puzzle with at most n + 3 positions, also with one-way moves. The latch is a rule of play. [FallingLatch](../proofs/FallingLatch.lean) builds it from three dominoes, apart from the box. | `Becomes`, `Ready`, `Run`, `Slides`, `Latch`, `Wheel`, `Kept`, `both`, `Box.Made` [PlatesOnRods] |

**The same name can mean different things.** `PlatesOnRods` and `UniversalBox` stand alone and have their own copies. `Puzzle`, `Route`, `Rule` and `Meets` in `PlatesOnRods` repeat those of `UniversalPuzzle`, but no theorem here says that the copies agree, so compare them. Statements 4 and 10 use the copies in `PlatesOnRods`. Statements 3, 7, 8 and 9 use `UniversalPuzzle`. `Walk` differs in `NoIdleLoops`, `BlindPlay` and `GridMotion`, and `Play`, `Legal`, `Slide` and `Steps` in `UniversalBox` are its own. Statement 4 starts from a `Machine`, which is `Plays` without the bound on hidden moves. No Lean file joins statements 1 and 4 into one theorem.
