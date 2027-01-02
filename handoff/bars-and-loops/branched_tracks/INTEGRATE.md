# How to merge branched_tracks

New files: `research/branched_tracks.md`, `lab/branched_tracks.py`, `lab/test_branched_tracks.py`, `proofs/StandIn.lean`, `proofs/StraightBars.lean`, `proofs/BranchedTracks.lean`. The folder `scratch/` is not meant for the repository. The links of the note are written for the place `handoff/universal-research/branched_tracks/`.

Lean order: `StandIn`, then `StraightBars` (imports StandIn), then `BranchedTracks` (imports both).

## (a) Entries for index/theorems.md

```text
### straight_bars
- status: lean
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md; proofs/BranchedTracks.lean `straight_bars`, `straight_bars_play`
- says: Every machine whose parts each move on a finite graph, with any conditions on single parts and on pairs of parts, has a stand-in made of straight bars with at most four places each and conditions on single bars and pairs only. Plays, numbers of visible moves, components and kinds of plays agree. A part with n positions and m edges costs n+m bars, or n bars if its graph has no triangle. So dials, branched tracks and long bars are never needed.
- limits: Silent moves are free. Graphs have no loops or double edges. The bound 4N-4 on the places of a part with N bars and the numbers of contacts are written, not in Lean. Ideal contacts at whole-number places, no solid parts.
- for: M
- needs: stand_in_part row_of_bars

### stand_in_part
- status: lean
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md; proofs/StandIn.lean `Tight.same`, `Same.comp`, `Tight.couple`, `substitution`; proofs/BranchedTracks.lean `replace_part`
- says: Let a machine read the vertices and edges of a graph under five local conditions, and let its single parts demand exactly the ends of what is shown. Then it can replace a part on this graph in every machine with pair conditions. The other parts are read as before, and replacements can be stacked.
- limits: The demands have to be readable from single parts. Otherwise the new conditions concern more than two parts.
- for: M

### row_of_bars
- status: lean
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md; proofs/StraightBars.lean `Row.tight`
- says: For a graph without triangles on n vertices, one row of n bars with at most four places, the rules of arrow_chain and one post for each pair of vertices that are not joined shows exactly the vertices and edges. The poses with one reading, and the poses from which a given step can be made, shrink to a point.
- limits: Any two bars of the row may touch. A board with contacts at crossings only uses two rows.
- for: M
- needs: arrow_chain

### tracks_reading_bound
- status: written
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md
- says: Let a connected graph with n vertices stay connected when any one vertex is removed. Straight bars that stand in for a part on it, and tell each position to the other parts by single bars, number at least n/2. Two bars with three places and one post attain this for a dial with four positions.
- limits: The exact least number for a dial with n positions, between n/2 and n, is open.
- for: M bound
- needs: stand_in_part

### tracks_same_shape
- status: written
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md
- says: The reading of straight_bars is a homotopy equivalence when squares and larger cubes with legal corners are filled in.
- limits: Uses the published curvature theorem for pair conditions. Lean has the statement for components and loops.
- for: M A
- needs: straight_bars guide_limit
```

## (b) Rows for index/lean.csv

```csv
StandIn,Tight.same Same.comp Same.solutions Tight.couple round_tight substitution,"Local conditions under which one machine stands in for another with the same plays, solutions and kinds of plays; stacking; a part on a graph can be replaced in any surroundings",,M
StraightBars,Row.tight,"One row of straight bars with at most four places shows the vertices and edges of any graph without triangles exactly",StandIn,M
BranchedTracks,straight_bars straight_bars_play replace_part,"Every machine of parts on finite graphs with conditions on single parts and pairs has an exact stand-in of straight bars with at most four places; n+m bars per part, n without triangles",StandIn StraightBars,M
```

## (c) Rows for research/families.csv

The note column is relative to `research/`. Adapt it if the note goes elsewhere.

```csv
straight_bars,Straight bars in place of branched and circular tracks,branched_tracks.md,What is claimed,motion,finitely many parts on finite graphs with unary and pair conditions,move one part along one edge,reading of each part,replace every track by straight bars,n+m bars of four places per part or n without triangles,lean,plays visible lengths components and kinds of plays agree and replacements can be stacked,silent moves are free and contacts are ideal at whole-number places,row_of_bars tracks_reading_bound guide_limit
row_of_bars,One row of bars that shows a graph,branched_tracks.md,A row of bars shows a graph,motion,one bar per vertex with places S L R in,slide one bar by one place,bars that are in,show exactly the vertices and edges,4n-4 places,lean,silent sets and exit sets shrink to a point for graphs without triangles,any two bars of the row may touch,straight_bars
tracks_reading_bound,Few bars cannot tell the position,branched_tracks.md,Why one row is enough and three bars are not,motion,straight bars standing in for a part on a graph,slide one bar by one place,position demanded by single bars,count the bars,at least n/2 bars,proof,each bar can tell at most two positions of a graph without cut vertices and two bars attain this for a dial with four positions,the exact least number for longer dials is open,straight_bars one_maze_lean
```

## (d) Entries for index/known.md

```text
### coordination_curvature
- cite: Ghrist and LaValle, Nonpositive curvature and Pareto optimal coordination of robots, https://epubs.siam.org/doi/10.1137/040609860
- says: Robots that each move on a graph, with obstacles that concern pairs of robots only, have a coordination space of nonpositive curvature (Theorem 4.4).
- gives: Machines with pair conditions have no holes of higher dimension, so agreement of components and loops is agreement of shape. Nothing is said about replacing a graph by intervals.
- for: M
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md

### direct_encoding
- cite: Walsh, SAT v CSP, https://www.dcs.gla.ac.uk/~pat/cpM/papers/satVcsp.pdf
- says: A variable with many values becomes one yes or no variable per value, a clause that some value is taken and a clause of two literals for each forbidden pair.
- gives: The idea of one bar per position. It keeps solutions and is used for search. Plays and loops are not treated.
- for: M
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md
```

## (e) Line for the topic table of research/README.md

Suggested place: after the row that links `guide_limit.md`.

```text
| Do dials and branched tracks add anything? | [No. Straight bars with four places replace them](branched_tracks.md) · [Lean](../proofs/BranchedTracks.lean) · [List the bars](../lab/branched_tracks.py) |
```

## (f) Rows for research/open_questions.md

Under "Universal theorem":

```text
| [Fewest bars for a dial](branched_tracks.md) | A dial with n positions needs at least n/2 straight bars that tell its position one by one, and n bars suffice. Two bars suffice for four positions. | (M bound) Decide the ring of six positions. Start with three bars that tell opposite positions at their two ends and try to forbid the pose in which no bar tells anything. |
| [Three places per bar](branched_tracks.md) | Four places per bar suffice for every machine of parts on graphs. Two places never give a loop. | (M) Replace the chain by the relay of `PairGates.lean`, whose hidden bars have three places, and check the five local conditions of `StandIn.lean`. |
| [Rows without edge bars](branched_tracks.md) | One bar per vertex suffices for graphs without triangles. For five mutually joined positions such a row has five loops in place of six. | (M bound) Find the graphs with triangles for which one bar per vertex still suffices. |
| [Several parts on one woven board](branched_tracks.md) | One row of bars per part is exact if any two bars may touch. The board of `weave_board.md` has two rows and contacts at crossings only, for one graph. | (M T) Use two rows per part and prove the five local conditions, so that all contacts of a whole machine lie at crossings of horizontal and vertical bars. |
```

## (g) Entries for index/dead_ends.md

```text
### three_bars_as_part
- tried: Replace a part on a graph inside a larger machine by the machine with three bars that plays any graph.
- why: The other parts have to learn the position from single bars. A straight bar can tell at most two positions of a graph without cut vertices, so at least n/2 bars are needed.
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md
- instead: straight_bars
- for: M

### bar_counts_for_dials
- tried: Carry lower bounds on the number of straight bars over to dials.
- why: One hidden dial with three places serves three switches, where two hidden straight bars are needed. Plays, solutions and loops carry over, numbers of parts do not.
- where: handoff/universal-research/branched_tracks/research/branched_tracks.md; handoff/universal-research/pair_gates/research/hidden_two_thirds.md
- instead: Divide the bound by the number of bars that straight_bars needs for one dial.
- for: M bound
```
