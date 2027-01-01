# puzzle_model

Local handoff for designing mechanical puzzles. Start with Relay. Each design folder contains a frame and a ring as separate STL parts in mm, a STEP assembly for inspection, assembly.svg with the solution, verification results and the ranked alternatives. Both parts have a flat back. Print flat at 100% with PLA and a 0.4 mm nozzle. Try 0.16 mm layers and four walls. No print has been made. Check rounded undersides and gap finish. Never force the ring.

## Reproduce from this directory

Use Python 3.12. Search and finite experiments use only the standard library. Output folders should be fresh.

    python test_model.py
    python systems.py
    python search.py --rails 2 --sectors 4 --rank 2 --out Trial
    python -m pip install -r requirements.txt
    python build.py Trial
    python guide.py Trial
    python verify.py Trial
    python exact.py
    python knots.py

Six search regression tests passed. CAD and STL checks passed for both included prototypes. The Lean proof draft is unverified. Next local step is to run lean Puzzle.lean, fix any elaboration errors, then formalize the geometric projection separately. No printer job was sent. No claim of historical originality or human difficulty.

## Mechanisms

Use a state, allowed transitions, a start, a target set and an event cost. A path proves feasibility. A closed reachable set excluding all goals proves impossibility. A potential changing by at most one per event can certify a shortest path. A failed sampling search is inconclusive.

1. Closed knots and links allow deformation without crossing. knots.py tests a single classical knot by solid torus recognition and uses one-sided obstructions to splitting links. The Whitehead link has zero linking number but nonzero Jones evaluation at i. Open wires require a different model.
2. Rigid wires move by translation and rotation without interpenetration. search.py specializes to a planar frame and upright split ring. See THEORY.md.
3. Track puzzles allow only travel along explicit channels between detents. A track is an adjacency graph.
4. Guided interlocks have a vector of bar positions. A move translates one bar by one cell without overlap or leaving the board. Free rotation is outside this model.
5. Sequential locks have bit states. A bit can flip only when its prerequisites hold. A four-bit example takes ten flips.
6. Coupled mechanisms can advance simultaneously on one control or enable each other's moves. In systems.py, synchronizing four- and six-position dials preserves relative parity. A separate five-gate track with two conditional switches has 262,144 variants. 138,594 were unreachable and 43 had the maximum shortest solution of 13 actions. These hybrids are abstract. There is no working mechanical latch design yet.

See experiments.json for action sequences and distance certificates. The two printed-part candidates implement the rigid frame model alone.
