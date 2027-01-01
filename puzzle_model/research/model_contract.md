# What makes two physical puzzles the same?

Two builds can look entirely different and still pose the same problem. Conversely, two identical trays can have different solutions if one permits flipping a tile. **Specify what a player may do, what they can observe, and what counts as success before comparing solutions.**

This is a proposed contract for research and discovery. It describes what to preserve when changing representations. The project does not yet implement a common solver for these families.

## Five questions to keep separate

1. **Fit.** Is there an arrangement satisfying the constraints? A rigid ball can fit inside a closed cage with every opening too small for it to pass.
2. **Reachability.** Can the player get there from a permitted start? Check the swept motion, including intermediate contacts. An assembly sequence can be reversed only if its actions can be reversed.
3. **Strategy.** Can a player guarantee success using only available clues? Two hidden mechanisms may each have a solution but demand opposite irreversible first moves.
4. **Recovery.** After a legal mistake, is another attempt possible? Distinguish returning to a playable state from restoring the exact initial state. Document any reset that requires opening the device or using a separate tool.
5. **Realization.** Does a particular object enforce or permit the modeled moves within stated tolerances? A player rule such as keeping a pin engaged may require cooperation. Record that explicitly.

## What to keep when solvers change

Keep these five records independently revisable. The letters below denote kinds of data, without prescribing a format. Preserve the original rules alongside any derived graph, mesh, search index or reduced model.

| Record | Contents |
|---|---|
| **World** | State type S, command type A, event type E, admissible states, and possible outcomes of each command. An outcome records a trajectory, ordered events and a new state or failure. Include a blocked attempt when it consumes effort or reveals information. |
| **Mission** | Initial states and who chooses among them, goal and failure conditions, relevant memory, event costs, stopping rule and required guarantee. Make reset a separate mission if necessary. |
| **View** | What is visible at the start and after each outcome, including sound, touch, exposed tools and feedback from stops. The solver's knowledge can differ from the player's. |
| **Realization** | How a concrete pose, action and observation correspond to the rules. Include units, allowed contacts, constraints imposed by the player, uncertainty bounds and material assumptions. Multiple realizations can share a world. |
| **Claim** | Exact versions of the preceding records, the question answered, assumptions, answer, witness or obstruction, verification procedure and scope. Record unresolved questions separately. |

A state must retain every distinction that changes future legal behavior. For example, a slider's position alone loses its velocity in a tilt puzzle. A tool belongs in the world when it unlocks an action. A visited checkpoint belongs in mission memory if it affects scoring alone. A hidden latch remains in the world even if the player cannot see it.

For two mechanisms sharing a control, match the **same command** and enforce their coupling throughout the movement. Specify which other parts can stay still and whether simultaneous events count once or separately. Independent solutions do not establish a shared one.

## Physical scope

[Slocum's taxonomy](https://www.mathteachers.ab.ca/wp-content/uploads/2020/04/Delta-K-Vol-33-No-3-Dec-1996.pdf#page=99) and the [Nob Yoshigahara competition rules](https://www.puzzleworld.org/DesignCompetition/rules.htm) group mechanical puzzles by the task presented. [Hordern and Dalgety](https://www.puzzlemuseum.com/class/puz-class-2-classification.htm) also describe a rolling ball traversing movable maze tiles. A discovery engine should let one object carry several classifications. Here the scope is physical construction and manipulation. Picture reconstruction is outside it.

| Family | What to model and what can go wrong |
|---|---|
| Packing, dissection, geometric matching | Candidate placements, orientation and face compatibility. [Exact cover](https://arxiv.org/abs/cs/0011047) works for finite placements and exact filling. Allowing spare space changes the constraint. |
| Interlocking solids, burrs, take-apart assemblies | Relative rigid poses and permitted moving groups. A pair may separate together when neither piece moves alone. [Subassembly planning](https://lis.csail.mit.edu/pubs/tlp/two-handed-sequencing.pdf) gives one precise motion class. |
| Sliders, tracks, mazes and sequential locks | Positions, mode switches, guards and contact channels. One cell, one uninterrupted push and one move to a stop are different rules. |
| Twisty joints, gearing and hinged parts | Rotation groups, tooth phases, engagement, joint ranges and continuous collision checks. A nominal rotation can become blocked in particular states. [Twisty joint design](https://www.cs.columbia.edu/cg/twisty/) treats nonblocking mechanisms. |
| Rigid disentanglement, ropes, knots and links | Distinguish rigid motion from deformation, open ends from closed loops, and centerlines from thick bodies. [Planar crossing words](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/03-homotopy-testing.html) test a specific planar problem. A word recorded by game rules needs a separate argument to describe an actual tether. |
| Folding, elastic clips, flexible assemblies | Crease assignments, self-contact, panel thickness, allowable strain and recovery. A [rigid folding](https://jocg.org/index.php/jocg/article/view/3094) calculation can miss bending or material failure. |
| Secret openings, hidden controls, tool discovery | Changing inventory, observations and sets of possible states. Check a policy for every possible clue, including indistinguishable failures. See [information spaces](https://lavalle.pl/planning/book.pdf#page=288). |
| Gravity, inertia, balance, magnets, springs and dexterity | Bounded controls, forces, momentum, friction, noise and settling. Geometric paths alone can miss overshoot, sticking and unstable equilibria. [CyberRunner](https://www.cyberrunner.ai/) demonstrates the control problem for a physical ball maze. |
| Vessels and flow puzzles | Connected cavities, vents, pressure, orientation, fluid volume and spill limits. A route for fluid may require a separate route for displaced air. [Puzzle vessels](https://blogs.libraries.indiana.edu/lilly/2026/04/13/mechanical-puzzle-category-spotlight-7-puzzle-vessels/) give examples. |
| Impossible objects and apparent changes of volume | Compare manufacturing permissions with player permissions. Seek both a construction under the actual rules and an obstruction under the apparent ones. Track voids, deformation and removable seams. |

## Changes that should trigger a new check

These are research examples and proposed regression tests. The numbers refer to particular idealized instances. They are not measurements of printed parts.

| Example | Change and expected consequence |
|---|---|
| **Ferry** | Remove the P key and keep the other pieces' orientations fixed. The winning layout requires 16 single-cell slides or 11 straight glides. Neither figure charges for lifting or replacing the key. |
| **Breakwater** | Between 12 mm posts spaced 40 mm center to center, a 24 mm disk has 4 mm total spare width. A 29.2 mm disk is blocked by 1.2 mm at that gap. Check all escape routes before claiming enclosure. Keep the disk in-plane. |
| **False Twin** | Four identical solids have two packing classes under proper box rotations. One permits a coordinated pair split. The other's locking claim needs its own motion and clearance proof. Reflecting a chiral piece changes the inventory. |
| **Synchronized tracks** | Keep each track index even at equal heights. For the three-track example, plain escape takes 57 beats. Requiring cancellation of the marked crossing word gives 75, visiting the optical checkpoint gives 91, and requiring both gives 135. Their penalties interact. Forgetting the word, retaining only parity or counting a sighting after exit changes the problem. |
| **Night Crossing** | A shuttle starts at 1 or 7 on stops 0–8, aims for 4 and moves one clamped step per command. The worst-case optimum is 3 with full visibility, 5 with only stop 2 visible and 11 blind. The last two assume no end-stop feedback. With full-length gravity slides the interior target cannot be reached from either start. |

## Evidence and revision policy

- **Feasible** requires a replayable legal path or arrangement. For a guaranteed strategy, verify every possible outcome of each selected command from every state consistent with observations. The player must issue the same command for indistinguishable histories.
- **Optimal** requires a witness and a matching lower bound using the same costs. For ordinary shortest paths, a potential zero at goals that decreases by at most the cost of each move bounds the remaining cost from below. Verify all relevant edges independently of the search's preferred route.
- **Impossible** requires an obstruction, such as a closed reachable set excluding all goals. A timeout, missed sample or exhausted restricted motion class leaves broader claims open.
- **Recoverable** requires a way back from every specified reachable mistake. For a finite deterministic fully observed graph, intersect the forward reachable set with the complement of the states that can reach reset. Any survivor is a counterexample. Hidden or uncertain mechanisms need a reset strategy.
- **Transferred to a build** requires evidence in both directions for an optimum. Project every permitted physical solution to an abstract solution of no greater cost. Then realize an optimal abstract witness at that cost. Preserving all player choices or all strategies requires stronger correspondence, including observations. See [Calbert and colleagues on controller refinement](https://arxiv.org/abs/2410.06083).

Merge states only after showing that the distinctions removed cannot affect the claim. A symmetry of the shape may move the goal, reverse a mark or reveal a clue. Keep the map back to the original states and rerun the checker when rules change. A printed prototype, a finite enumeration and a mathematical proof each answer different questions.

For discovery, change one assumption at a time and retain pairs where the answer changes. A new hinge that permits assembly, a hidden window that makes a strategy possible, or two constraints whose combined cost exceeds their separate penalties is a finding worth investigating. Report those effects alongside length, alternatives, reset and sensitivity to tolerances. Human difficulty and historical originality remain separate empirical questions.
