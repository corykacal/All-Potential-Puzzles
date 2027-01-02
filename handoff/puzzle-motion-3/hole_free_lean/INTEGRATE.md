# Entries for the Lean file on hidden sliders

| From | To |
| --- | --- |
| `proofs/HoleFreeBars.lean` | `proofs/HoleFreeBars.lean` |

Check it with `PairGates.lean` and `StandIn.lean` in front, in this order. The three files together take about 40 seconds.

## (a) index/theorems.md

Replace `hidden_slider` and add the other four after it. In `one_maze`, the limit "Loose islands in the maze are not excluded" can end with "`short_travel_attached` excludes them with hidden sliders".

### hidden_slider
- status: lean
- where: proofs/HoleFreeBars.lean `block_lemma` `one_block` `every_step` `slide_loop`; research/universal/hole_free_bars.md
- says: Any set of rows crossed with a set of columns of closed cells in a flat maze can be opened and replaced by one hidden slider with two positions, and any finite number of such blocks at once. The same poses are visible, silent moves join any two poses with the same view, every visible play is possible between any two poses over its ends with no extra visible step, and two plays differ by exchanges of independent steps exactly when their views do. Each visible step is free after at most one move of each slider.
- limits: Moves of the hidden sliders are free. Lean treats parts and loops. That the whole spaces have the same homotopy type is a written proof in the note. For the rule alone a hidden part with two positions never adds anything (`hidden_variables` in known.md).
- for: M T
- needs: stand_in_part

### no_loose_walls
- status: lean
- where: proofs/HoleFreeBars.lean `attached_walls` `cover_walls`
- says: Every machine of bars with rules between pairs has a twin with the same bars and further hidden bars of two positions in which every closed cell of every flat maze reaches the rim through closed cells that share sides. The twin has the same visible plays, lengths and loops. One hidden bar is enough for each inner line that has a loose cell, counted along the shorter side of each maze, and so is one for each product of rows and columns in any cover of the loose cells by such products.
- limits: The number of hidden bars is not claimed to be least.
- for: M T
- needs: hidden_slider

### short_travel_attached
- status: lean
- where: proofs/HoleFreeBars.lean `every_graph` `every_graph_plain`
- says: Every simple graph on n vertices is played exactly by three visible bars with 3, 3n-1 and 3n-1 positions and n-1 hidden bars with two positions, and no flat maze has a loose cell.
- limits: Simple graphs only. Loops and parallel edges need a new vertex in the middle.
- for: M example
- needs: hidden_slider

### bars_for_a_loop
- status: lean
- where: proofs/HoleFreeBars.lean `bars_for_a_loop` `two_bars` `one_bar`
- says: Two bars have no loop of plays when every closed cell of their flat maze reaches the rim through closed cells that share sides. Two bars with a loose wall can have a loop, and three bars without loose walls can have one.
- limits: This is the case k = 1 of `groups_of_bars`. Higher dimensions are a written proof.
- for: M limit bound
- needs: two_bars_loop

### two_bars_loop
- status: lean
- where: proofs/HoleFreeBars.lean `two_bars_loop` `no_island` `island`
- says: Two bars with any rule between them have a play that cannot be contracted exactly when their flat maze has an island, which is a closed cell that does not reach the rim through closed cells that share sides or corners.
- limits: Two bars only. Contracting means undoing steps at once and going around legal unit squares the other way. The theorem does not count independent loops.
- for: M limit

In `groups_of_bars` add to the limits: "The case k = 1 is in Lean (`bars_for_a_loop`)."

## (b) index/lean.csv

~~~
HoleFreeBars,block_lemma attached_walls cover_walls every_graph bars_for_a_loop two_bars_loop,"One hidden slider with two positions replaces a closed block of rows times columns exactly, loops included; every machine of bars has a twin without loose wall cells; every simple graph on n vertices is played by bars with 3, 3n-1 and 3n-1 positions and n-1 sliders without loose cells; two bars have a loop exactly when a closed cell cannot reach the rim through sides and corners",PairGates StandIn,M T limit
~~~

## (c) research/families.csv

In the row `hidden_slider` change the evidence from `proof` to `lean`. In the last text field write "moves of hidden sliders are free; the homotopy type beyond loops is a written proof".

## (d) index/known.md

### independent_branching
- cite: Huchette and Vielma, A combinatorial approach for small and strong formulations of disjunctive constraints, https://arxiv.org/abs/1607.04803
- says: Draw a graph on a set of variables in which two variables are joined when they may not both be positive. Cover its edges by complete bipartite pieces A, B. One variable with the values 0 and 1 for each piece, which switches off A or B, describes the allowed choices exactly, when the constraint is determined by its pairs (Proposition 3, going back to Vielma and Nemhauser).
- read: statement and definitions
- gives: The static half of `hidden_slider`, and the covering number as the count of sliders of this kind. It says nothing about moves between allowed choices, which is what `hidden_slider` adds.
- for: M
- where: proofs/HoleFreeBars.lean; research/universal/hole_free_bars.md

## (e) research/README.md

Extend the row "Can a hidden part hold a loose wall?" by `[Lean proof](../proofs/HoleFreeBars.lean)`.

## (f) research/open_questions.md

In "Short travel without loose walls" add that the version with at most n - 1 hidden sliders is checked in Lean (`short_travel_attached`). In "Fewest hidden sliders" add that the covering number is enough by `cover_walls`. A new question: count the independent loops of two bars in Lean. The expected number is the number of islands, where cells that share sides or corners belong to the same island.

## (g) Text for research/universal/hole_free_bars.md

A paragraph after the proof of Theorem 1:

> [HoleFreeBars.lean](../../proofs/HoleFreeBars.lean) checks parts 1, 2 and 4 of Theorem 1, and of part 3 what concerns parts and loops: the settings over each place are connected, and two plays differ by exchanges of independent steps exactly when their visible plays do. It also checks the count in the next section, the machine for every simple graph, and the case k = 1 of Theorem 2. For two bars it gives the exact condition for a loop.

Two points of wording.

* The two bars of a product set must be different. For a single bar with $A=\{0\}$ and $B=\{1\}$ nothing is closed, but the step from 0 to 1 is lost, since it needs the slider at 1 and at 0. The model already has rules between different bars only.
* A face without loose cells has no hole, and this is now checked. The converse is false. Close the two cells (0,0) and (1,1) of a 3 by 3 face. The cell (1,1) is loose, because it touches the other wall only at a corner, but the seven open cells form a path. So "no hole" in Theorem 2 is weaker than "attached walls". The exact condition is that every closed cell reaches the rim through closed cells that share sides or corners (`two_bars_loop`).
