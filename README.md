# All Potential Puzzles

This project searches for physical puzzles and tests the rules that make them work. A shape can fit perfectly inside a box and still have no assembly sequence. A path can reach the exit and leave a tether wound around two posts. Both mistakes disappear if a solver keeps the right information.

## Where to start

- [Research index](research/README.md) routes questions to topic-specific notes.
- [Model contract](research/model_contract.md) distinguishes the physical world, the objective, the available information, the proposed build and the evidence for each claim.
- [Relay and Switchback](#relay-and-switchback) are the original split-ring prototypes. Run the generators and tests from the repository root.

## Research highlights

| Candidate | Question | Result under the stated rules |
|---|---|---|
| [False Twin](research/false_twin.md) | Can the same four solids make two packings? | One separates in pairs. A contact certificate locks the other in the ideal rigid model. |
| [Ferry](research/ferry.md) | Can a removable key change berths? | Just one of 66 starting packs works. It needs 16 unit slides. |
| [Breakwater](research/barrier_census.md) | Can a small puck escape while a large one stays trapped after a post disappears? | Four of 196 center-vacant domino tilings pass on the 5×5 board. |
| [Crescent](research/interaction_search.md) | How much do two extra goals interact on the same tracks? | The individual costs of 75 and 91 rise to 135 when both are required, 26 above the additive prediction. |

These are design studies with explicit assumptions. Search lengths are measured in the events defined by each puzzle. Human difficulty, worldwide originality and physical print performance remain open.

## Relay and Switchback

Start with [Relay](Relay). Each folder contains a frame and a ring as separate STL parts in millimeters, a STEP assembly for inspection, an illustrated solution, checks and ranked alternatives. [Relay](Relay/assembly.svg) needs five gate crossings. [Switchback](Switchback/assembly.svg) needs nine.

Both parts have a flat back. Print flat at 100% with PLA and a 0.4 mm nozzle. Try 0.16 mm layers and four walls. Check rounded undersides and gap finish. Never force the ring. Neither prototype has been physically tested here.

### Reproduce from the root

Search and finite experiments use only the Python standard library. For the optional CAD and topology packages use Python 3.12 and the pinned versions in [requirements.txt](requirements.txt). Choose a fresh output folder. The report commands replace their corresponding JSON files.

```sh
python -B test_model.py
python -B systems.py
python -B search.py --rails 2 --sectors 4 --rank 2 --out Trial
python -m pip install -r requirements.txt
python -B build.py Trial
python -B guide.py Trial
python -B verify.py Trial
python -B exact.py
python -B knots.py
lean Puzzle.lean
```

The original handoff records CAD and STL checks for both prototypes. The finite certificates in [Puzzle.lean](Puzzle.lean) were checked with Lean 4.12. The [continuous projection argument](research/wire_projection.md) remains mathematical prose.

## Original modeling examples

A path establishes feasibility. A closed reachable set excluding all goals proves impossibility. A potential changing by at most one per event can certify a shortest path. A failed sampling search is inconclusive.

1. **Closed knots and links.** [knots.py](knots.py) uses solid torus recognition for a single classical knot and one-sided obstructions to splitting links. The Whitehead link has zero linking number and a nonzero Jones evaluation at i. Open wires need a different model.
2. **Rigid wires.** Translation and rotation cannot permit interpenetration. [search.py](search.py) specializes to a planar frame and upright split ring. See [the geometry](THEORY.md).
3. **Tracks.** Detents are vertices. Channels specify legal edges.
4. **Guided interlocks.** A move translates one bar by one cell without overlap or leaving the board. Free rotation is outside this model.
5. **Sequential locks.** A bit can flip only when its prerequisites hold. A four-bit example needs ten flips.
6. **Coupled mechanisms.** In [systems.py](systems.py), synchronizing four- and six-position dials preserves relative parity. A five-gate track with two conditional switches has 262,144 variants. Of these, 138,594 were unreachable and 43 had the maximum shortest solution of 13 actions. The hybrid examples have no corresponding latch hardware.

See [experiments.json](experiments.json) for action sequences and distance certificates. The two original printed-part candidates implement the rigid frame model alone.

The [MIT license](LICENSE) applies to this project. Linked publications remain their authors' work.
