# Entries for the Lean file on hidden sliders

| From | To |
| --- | --- |
| `proofs/HoleFreeBars.lean` | `proofs/` |

Check with `PairGates.lean` and `StandIn.lean` in front. All three together take about 50 seconds.

## (a) index/theorems.md

Change `hidden_slider` and add `loose_walls_never_needed`.

### hidden_slider
- status: lean
- where: proofs/HoleFreeBars.lean `block_lemma` `one_block` `every_step`; research/universal/hole_free_bars.md
- says: Any set of rows crossed with a set of columns of closed cells in a flat maze can be opened and replaced by one hidden slider with two positions. Visible poses, visible plays, their lengths and the kinds of plays up to exchanging independent steps stay the same, and any finite number of blocks can be replaced at once. Each visible step is free after at most one move of each slider.
- limits: Moves of the hidden sliders are free. The homotopy equivalence of the whole position spaces is written, not in Lean.
- for: M T
- needs: stand_in

## (b) index/lean.csv

~~~
HoleFreeBars,block_lemma every_step attached_walls every_graph,"One hidden slider with two positions replaces a closed block of rows times columns exactly; every machine of bars has a twin without loose wall cells; every simple graph on n vertices needs only three positions of one bar and n-1 sliders",PairGates StandIn,M T
~~~
