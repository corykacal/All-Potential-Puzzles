# How to merge lean_mazes

New files: `research/three_mazes_lean.md`, `lab/three_mazes_lean.py`, `lab/test_three_mazes_lean.py`, `proofs/StepGraphs.lean`, `proofs/OneMaze.lean`, `proofs/TwoPositions.lean`, `proofs/ThreeMazes.lean`. The folder `scratch/` is not meant for the repository. All blocks below were applied to a copy of the repository. There `lab/catalog.py --check`, `lab/open_questions.py --check`, the new tests and the audit of the four Lean modules passed.

## (a) Rows for research/families.csv

```csv
one_maze_lean,One free flat maze and one fixed comb used twice,three_mazes_lean.md,One free board and one comb used twice,motion,three sliders with pair rules,slide one bar by one position,all three positions,play any finite graph,travel 4n by 4m by 2 for n rooms and m passages,lean,only one flat maze depends on the graph and every walk without turns has exactly one play without undone steps,whole-number positions with ideal pegs and grooves and no claim of least travel,two_positions_lean gate_mazes_lean play_walk_lean guide_limit
two_positions_lean,Two positions of the third bar are not enough,three_mazes_lean.md,Two positions are not enough,motion,legal poses of three bars with two positions of one bar,slide one bar by one position,shadow without the third bar,exclude three houses joined to three wells,number of positions of the third bar,lean,forgetting the bar draws the graph in the flat grid so three is the least number of positions that serves all finite graphs,connected rooms and passages on whole-number positions,one_maze_lean guide_limit
gate_mazes_lean,One fixed gate and two free flat mazes,three_mazes_lean.md,One fixed gate and two free mazes,motion,three sliders with pair rules,slide one bar by one position,all three positions,play any finite graph,travel 2(2m+1)n-2 by 4n+2 by 3,lean,a book drawing on up to four pages becomes a machine without legal squares and a woven drawing serves every finite graph,whole-number positions with ideal pegs and grooves and a long first bar,one_maze_lean play_walk_lean guide_limit
play_walk_lean,Plays of a machine are walks in its graph,three_mazes_lean.md,Plays are walks,graph,legal poses split into stations and corridors,single steps,sequence of completed passages,transfer walks between machine and graph,steps of a play,lean,projection lifting and homotopy hold and tree-shaped places give exactly one play without undone steps for each walk without turns,needs one step at each end of each passage and contractible places,one_maze_lean gate_mazes_lean lane_graph lane_formal
```

## (b) Line for the topic table of research/README.md

Suggested place: after the row that links `guide_limit.md`.

```text
| Can three sliders that touch only in pairs play any map? | [One flat maze and one comb used twice](three_mazes_lean.md) · [Lean](../proofs/OneMaze.lean) · [Two positions fail](../proofs/TwoPositions.lean) · [Board printer](../lab/three_mazes_lean.py) |
```

## (c) Row for research/background/experiments.md

Suggested place: after the row with the claims `guide_limit guide_rank guide_shell`.

```text
| Can pair contacts of three sliders play every finite map? | [One free flat maze and one comb used twice](three_mazes_lean.md) suffice with three positions of the third slider. Two positions fail for three houses and three wells. | [Lean](../proofs/OneMaze.lean) · [Print a board](../lab/three_mazes_lean.py) · [Tests](../lab/test_three_mazes_lean.py) <!-- claims one_maze_lean two_positions_lean gate_mazes_lean play_walk_lean --> |
```

## (d) Open questions

No existing row is settled or narrowed. One new row, for the table "Finite experiments". Leave it out if the notes of `three_mazes` answer it.

```text
| [The smallest board on which two bars never move together](three_mazes_lean.md) | One flat maze and one comb used twice play every map with n rooms and m passages on a board of 4n + 1 by 4m + 1 cells with three levels. Two levels are not enough. Boards with legal squares can be smaller. | For five mutually joined rooms the board has 21 by 41 cells. Keep the comb and search for a smaller board without legal squares. Then let the two fixed rules vary. |
```

## (e) Lean modules

* `StepGraphs` stands alone.
* `OneMaze` and `ThreeMazes` need `StepGraphs` in front.
* `TwoPositions` needs `StepGraphs` and then `OneMaze` in front.

Lines for `check()` in `lab/check_station.py`, in this order:

```python
    if module == 'TwoPositions':
        source = (ROOT / 'proofs' / 'OneMaze.lean').read_bytes() + b'\n' + source
    if module in ('OneMaze', 'TwoPositions', 'ThreeMazes'):
        source = (ROOT / 'proofs' / 'StepGraphs.lean').read_bytes() + b'\n' + source
```

Entries for `CLAIMS` (StepGraphs 89, OneMaze 23, TwoPositions 25, ThreeMazes 52 theorems):

```python
    'StepGraphs': ('Play.first', 'Play.last', 'Play.append', 'Play.mono', 'Play.crosses', 'Homotopic.left',
                   'Homotopic.right', 'Homotopic.mono', 'Play.reverse', 'Path.here', 'Path.step', 'Path.trans',
                   'Path.mono', 'Path.symm', 'Straight.tail', 'Straight.drop', 'Straight.take', 'Tree.congr',
                   'Above.le', 'Tree.of_rank', 'Tree.star', 'Tree.glue', 'Tree.no_square', 'Tree.return',
                   'Tree.closed', 'Tree.still', 'Tree.unique', 'same_of_closed', 'Tree.simple', 'Simple.congr',
                   'Simple.of_root', 'Simple.star', 'Graph.flip_flip', 'Graph.source_flip', 'Graph.target_flip',
                   'Graph.Walk.cons_iff', 'Graph.Homotopic.walk', 'Graph.NoTurn.tail', 'Reading.Sharp.exact',
                   'Reading.quiet_symm', 'Reading.home_legal', 'Reading.home_some', 'Reading.home_one',
                   'Reading.quiet_inside', 'Reading.quiet_tail', 'Reading.home_only', 'Reading.home_none',
                   'Reading.Exact.home_simple', 'Reading.Sharp.home_tree', 'Reading.before_flip',
                   'Reading.after_flip', 'Reading.before_home', 'Reading.after_home', 'Reading.before_after',
                   'Reading.dart_one', 'Reading.crossing_dart', 'Reading.crossing_quiet', 'Reading.step_kind',
                   'Reading.project', 'Reading.trace_append', 'Reading.trace_quiet', 'Reading.loud',
                   'Reading.quiet_play', 'Reading.split', 'Reading.lift', 'Reading.reach', 'Reading.exits',
                   'Reading.neighbours', 'Reading.homotopy_down', 'Reading.same_quiet', 'Reading.same_trace',
                   'Reading.homotopy_up', 'Reading.homotopy', 'Reading.straight_trace', 'Reading.straighten',
                   'Reading.same_play', 'Reading.unique_play', 'Strands.arc_inj', 'Strands.part_tree',
                   'Strands.into_some', 'Strands.into_one', 'Strands.into_tip', 'Strands.merge_sharp', 'Near.symm',
                   'Near.ne', 'Pos.eq', 'near_x', 'near_y', 'near_z'),
    'OneMaze': ('rank_ne', 'lower', 'staircase', 'corner_low', 'corner_high', 'plan', 'low', 'high', 'middle',
                'level', 'inside', 'put_low', 'put_high', 'station_tree', 'corridor_tree', 'low_step',
                'high_step', 'mixed_step', 'middle_alone', 'no_lift', 'sharp', 'one_maze', 'one_maze_plain'),
    'TwoPositions': ('Side.symm', 'enter', 'shadow_under', 'near_under', 'path_under', 'two_positions', 'flat_step',
                     'apart', 'right_flip', 'left_flip', 'up_up', 'both_vertical', 'up_flat', 'flat_up', 'step_step',
                     'up_order', 'step_order', 'above_one', 'path_path', 'path_order', 'parity', 'houses_and_wells',
                     'three_needed', 'not_exact', 'threshold'),
    'ThreeMazes': ('spot_x', 'spot_inj', 'spot_ne', 'Drawing.leg_pos', 'Drawing.leg_down', 'Drawing.leg_one',
                   'Drawing.leg_top', 'Drawing.maze_pos', 'Drawing.maze_one', 'Drawing.spot_legal',
                   'Drawing.station_legal', 'Drawing.corridor_mid', 'Drawing.corridor_legal', 'Drawing.cover',
                   'Drawing.station_x', 'Drawing.station_spot', 'Drawing.leg_low', 'Drawing.overlap',
                   'Drawing.near_spot', 'Drawing.apart', 'Drawing.corridor_inj', 'Drawing.station_step',
                   'Drawing.corridor_step', 'Drawing.mouth', 'spot_along', 'spot_climb', 'rise_spot', 'rise_one',
                   'Drawing.station_tree', 'Drawing.corridor_tree', 'Drawing.upright', 'Drawing.step_cases',
                   'Drawing.flat_upright', 'Drawing.flat', 'Drawing.sharp', 'complete_five', 'three_wells',
                   'lane_lt', 'lane_next', 'lane_twice', 'lane_inj', 'block_le', 'knot_block', 'knot_inj',
                   'knot_lt', 'knot_onto', 'Drawing.maze_low', 'Drawing.maze_back', 'weave_xy', 'weave_xz',
                   'three_mazes', 'three_mazes_plain'),
```

Headline statements: `OneMaze.one_maze`, `OneMaze.one_maze_plain`, `TwoPositions.two_positions`, `TwoPositions.houses_and_wells`, `TwoPositions.three_needed`, `TwoPositions.not_exact`, `TwoPositions.threshold`, `ThreeMazes.Drawing.sharp`, `ThreeMazes.three_mazes`, `ThreeMazes.three_mazes_plain`, `ThreeMazes.complete_five`, `ThreeMazes.three_wells`, `StepGraphs.Reading.project`, `StepGraphs.Reading.lift`, `StepGraphs.Reading.exits`, `StepGraphs.Reading.neighbours`, `StepGraphs.Reading.homotopy`, `StepGraphs.Reading.unique_play`.

## (f) Corrections

No error was found in existing notes.

`shared/three_mazes_seed.py` is not part of the repository, but its printed column for matching arcs is misleading. It prints False for five mutually joined rooms, three houses and three wells, the Petersen graph and seven mutually joined rooms. Its quotient counts the shared legs of arcs as corridors, so it joins arcs that share a leg. With the legs counted as parts of stations all arcs match, here in Lean and in the tests. The components, the Euler characteristic and the absence of squares in `SPEC_pair_machines.md` are right.

## Optional links to notes of `three_mazes`

The note mentions that study without links, because its files did not exist when this was written. When `research/one_maze.md` is merged, change in `research/three_mazes_lean.md`

```text
The idea of one free board comes from a companion study, whose boards are smaller and contain legal squares.
```

to

```text
The idea of one free board comes from [one maze](one_maze.md), whose boards are smaller and contain legal squares.
```

When `research/three_mazes.md` is merged, add at the end of the note

```text
The companion note [three mazes](three_mazes.md) treats drawings with less travel.
```
