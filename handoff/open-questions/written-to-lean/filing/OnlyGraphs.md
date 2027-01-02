# OnlyGraphs

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 40 to 60 seconds to compile. Imports StepGraphs.

2. Row for `index/lean.csv`:

```
OnlyGraphs,nothing_but_graphs one_face one_play shrinks_iff no_hole_iff cut parts_simple,"Three bars with rules between pairs play only graphs if just one of the three flat mazes has no hole: every play is a walk in the graph of rooms and two plays with the same ends deform into each other exactly when their walks reduce to the same walk; a maze has no hole exactly when each wall cell is joined to the rim through wall cells that share sides or corners",StepGraphs,M limit
```

3. Changed entry for `index/theorems.md`. It builds on the change for `PocketCube.lean` in `handoff/overlooked/merged.patch` and replaces the entry given there. If `PocketCube.lean` is not taken in, leave the status as `written`, drop its names, and keep the rest.

```
### whole_faces
- status: lean
- where: proofs/PocketCube.lean `table_cube` `whole_faces` `simple_plain` `every_graph`; proofs/OnlyGraphs.lean `nothing_but_graphs` `one_face` `no_hole_iff`; research/universal/hole_free.md; lab/hole_free.py
- says: Every finite graph is the map of moves of three joined rods in a cube whose three faces are each one piece. With n vertices 2n+3, 4n-1 and 3n-1 positions suffice, and two faces depend only on n. If just one face has no hole, nothing but graphs occurs.
- limits: The third face has one open room. The sizes are not claimed to be least. With loops or parallel edges the Lean theorem puts the number of vertices plus edges in place of n. For the last sentence Lean covers plays and their deformations: every play is a walk in a graph, and plays with the same ends deform into each other exactly when the reduced walks agree. That the space of positions with all squares and cubes filled has no holes of higher dimension either, so that it is homotopy equivalent to the graph, has a written proof only.
- for: M T
```

4. Sentences to change in `research/universal/hole_free.md`:

* In "Nothing but graphs" replace "Each part of such an intersection is contractible, since a loop in it bounds only cells that belong to both. Shrinking all parts gives a graph." by "Each part of such an intersection is contractible, since a loop in it bounds only cells that belong to both. Shrinking all parts gives a graph. Its vertices are the parts of the layers and its edges are the parts of the steps between neighboring layers. [OnlyGraphs.lean](../../proofs/OnlyGraphs.lean) proves this for plays: two plays with the same ends deform into each other exactly when they make the same walk in this graph, after steps that are undone at once are cancelled. That the space has no holes of higher dimension is proved here on paper only."
* In "The model" replace "In particular the open region has no holes." by "In particular the open region has no holes. It has no holes exactly when every closed cell can reach the rim through closed cells that share sides or corners (`no_hole_iff` in [OnlyGraphs.lean](../../proofs/OnlyGraphs.lean))."
* The note itself has no line that says it lacks a Lean proof. The pending edit for `PocketCube.lean` (in `handoff/overlooked/merged.patch`) adds one under "Scope and prior work". There replace "The smaller tables, the cost of attached walls and the section "Nothing but graphs" are proved on paper only." by "[OnlyGraphs.lean](../../proofs/OnlyGraphs.lean) proves the section "Nothing but graphs" for plays and their deformations. The smaller tables, the cost of attached walls and the absence of holes of higher dimension are proved on paper only."

In `research/README.md`, the row "Can three flat mazes in one piece play every graph?" can add `[Only graphs](../proofs/OnlyGraphs.lean)`. In the header of `PocketCube.lean` the words "and the statement that one face without a hole allows nothing but graphs" can be replaced by "(that one face without a hole allows nothing but graphs is in OnlyGraphs.lean)".

5. Errors and gaps found: none. Two remarks.

* "Has no hole" is weaker than "in one piece". Take the middle cell of a square of three by three as a wall, with all four corners closed too. The middle cell touches the corners only at points, so it would fall out of a plate, and still no closed walk of open cells goes around it. The theorem needs only the weaker condition.
* For loops it is enough that the steps between two layers fall into connected parts. That these parts are simply connected (`parts_simple`) matters only for holes of higher dimension.

Before the proof the key lemma was tried on 55,187 random mazes without a hole on boards of side 4 to 6, each cut by random sets of rows and columns. No part had a hole, and the Euler characteristic of the space of positions was that of the graph each time.
