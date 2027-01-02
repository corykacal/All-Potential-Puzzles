# How to merge the o_night folder

Files to copy:

* `research/night_gap.md`
* `research/night_formal.md`
* `lab/night_gap.py`
* `lab/test_night_gap.py`
* `lab/check_night.py`
* `proofs/NightLine.lean`
* `proofs/NightGap.lean`
* `proofs/NightReach.lean`

`scratch/simulate.py` applies everything below to a private copy of the repository and runs the checks there.

## (a) Rows for research/families.csv

Append these lines.

~~~csv
night_gap,The farthest that two shortest solutions can be apart,night_gap.md,the largest edit that a permission rule can force,control,Night Line with hereditary parking,replace consecutive clicks by equally many,shortest scripts,connect all optima,edit width,proof,the largest width is zero through four rows then two through six and two to the power n minus three from seven rows on with three washers,unit prices and ideal click rules while reordering a fixed set of tiles stays open,night_frame night_count night_three
night_far,Which permission rules need the largest edit,night_gap.md,Which rules reach it,control,permission table for at least seven rows,list which rows may be centered together,three conditions on pairs and triples,force the largest edit,edit width,proof,three conditions decide exactly which rules reach the maximum and every other rule needs at least two clicks less,unit prices and no physical trial,night_gap night_frame
night_lean,The price of every Night Line rule in Lean,../proofs/NightLine.lean,theorem exact,control,legal boards of any size with a hereditary rule,move one counter one stop,list of stops,reach each parked target,row prices,lean,every boundary transfer costs exactly D minus the values of both parked sets with recurrences for every number of keys and for two keys with any table of pairs,wiring and script counts and physical play are not formalized,night_three night_law night_line
night_gap_lean,The largest edit between shortest Night Line solutions in Lean,../proofs/NightReach.lean,theorem width_exact,control,words of clicks on legal boards,replace at most k consecutive clicks,shortest scripts,connect all optima,edit width,lean,the exact maximum for every number of rows and the exact list of rules that reach it and a rule with exactly two shortest scripts,unit prices only and the older example with a fixed set of tiles is outside Lean,night_gap night_far night_lean
~~~

## (b) Lines for the topic table of research/README.md

Insert after the line that begins `| How large an edit separates two shortest scripts?`.

~~~text
| How far apart can two shortest scripts be? | [The exact maximum and the rules that reach it](night_gap.md) · [Lean](../proofs/NightReach.lean) |
| Which Night Line theorems has a computer checked? | [Every price and the largest edit](night_formal.md) · [Lean](../proofs/NightLine.lean) |
~~~

## (c) Row for research/background/experiments.md

Insert after the line that begins `| How large an edit separates two shortest scripts?`.

~~~text
| Seven rows and a card with three groups | Find both [sixteen-click solutions](night_gap.md). They share no picture on the way, and no rule on seven rows pushes two best solutions further apart. | [Generator](../lab/night_gap.py) · [Tests](../lab/test_night_gap.py) · [Lean](../proofs/NightReach.lean) <!-- claims night_gap night_far night_lean night_gap_lean --> |
~~~

## (d) Changes in research/open_questions.md

The row about the largest edit is settled. Replace it by the question about a fixed set of tiles.

Old text:

~~~text
| [Largest edit separating optimal scripts](night_frame.md) | Two washers always permit adjacent swaps under hereditary permissions. Three can force a replacement of 2^(n−4) + 8 clicks, with just two shortest solutions. A variant [keeps the tile inventory fixed](night_frame.md#using-one-fixed-inventory-of-signed-tiles). | What is the exact largest replacement width at three washers and unit prices? Try a tie closer to the last row, allowing more than two optima, and rule out shortcuts between the two families. |
~~~

New text:

~~~text
| [Largest reordering with one set of tiles](night_gap.md) | At unit prices the largest replacement between shortest scripts is exactly 2^(n−3) clicks from seven rows on. If the same tiles must be [reordered instead](night_frame.md#using-one-fixed-inventory-of-signed-tiles), some rule on every n ≥ 8 rows needs a [window of 11·2^(n−4) − 32 tiles](night_gap.md#scope-and-prior-work). This is not the maximum. Another rule on eleven rows needs 1400 tiles instead of 1376. | What is the exact largest reordering window? Begin with every rule on eight rows, including those where the last row may be centered with others. What is the largest share of a solution that one replacement can need? The best values found are 14 of 66, 28 of 114, 50 of 186 and 96 of 330 clicks on seven to ten rows. |
~~~

Insert before the line that begins `- [One loose polyhedron](surface_twist.md)` in the list of closed questions:

~~~text
- [The largest edit between shortest Night Line solutions](night_gap.md) is exactly 2^(n−3) clicks from seven rows on at unit prices. [Lean](../proofs/NightReach.lean) checks this and the three conditions for a rule to reach it. Reordering a fixed set of tiles is a separate question.
~~~

## (e) Lean modules

All three files pass Lean 4.12 core without `sorry`. Every theorem uses at most `propext`, `Classical.choice` and `Quot.sound`.

* **NightLine** (86 theorems) has no dependency and takes about 10 seconds.
* **NightGap** (150 theorems) needs NightLine before it.
* **NightReach** (81 theorems) needs NightLine and NightGap before it. All three together take about one minute.

The most important names are `NightLine.exact`, `NightLine.keys_exact`, `NightLine.two_keys`, `NightGap.joined`, `NightReach.far_exact`, `NightReach.width_iff` and `NightReach.width_exact`. `lab/check_night.py` audits these seven alone.

With the checker of the `lean_audit` folder add these two lines to the table `DEPS`. No list of names is needed.

~~~python
    'NightGap': ('NightLine',),
    'NightReach': ('NightLine', 'NightGap'),
~~~

With the present `lab/check_station.py` add the branch

~~~python
    if module == 'NightGap':
        source = (ROOT / 'proofs' / 'NightLine.lean').read_bytes() + b'\n' + source
    if module == 'NightReach':
        source = b'\n'.join([(ROOT / 'proofs' / (name + '.lean')).read_bytes()
                             for name in ('NightLine', 'NightGap')] + [source])
~~~

to `check` and these entries to `CLAIMS`.

~~~python
    'NightLine': ('Conf.board_length', 'Conf.centers_board', 'Conf.scan_board', 'Conf.legal_board',
                  'regular', 'Conf.ok_board', 'Ok.left', 'Ok.right', 'Ok.of_left', 'Ok.of_right',
                  'ok_held', 'near_symm', 'Move.length_eq', 'Move.symm', 'Walk.start_ok',
                  'Walk.end_ok', 'Walk.append', 'Walk.step', 'Walk.reverse', 'Walk.left',
                  'Walk.right', 'Rule.tail', 'Rule.nil', 'upper', 'Walk.length_eq', 'hold_move',
                  'hold_intro', 'Conf.home_rows', 'Conf.home_set', 'Conf.home_val', 'Ok.conf',
                  'vary', 'vary_right', 'hold_value', 'carry', 'lower', 'exact', 'Conf.home_board',
                  'challenge', 'Conf.val_congr', 'mem_confs', 'confs_rows', 'greatest', 'peak',
                  'table_old', 'law_exists', 'law_unique', 'law_grow', 'gain_pos', 'gain_one',
                  'gain_nonneg', 'keys_rule', 'pack_rows', 'pack_length', 'pack_mono', 'pack_best',
                  'keys_peak', 'pack_pair', 'keys_step', 'total_mono', 'bill_eq', 'keys_exact',
                  'pairs_rule', 'latest_le', 'latest_ok', 'latest_max', 'lone_rows', 'lone_set',
                  'Conf.val_of_set', 'Conf.set_bound', 'gain_le', 'pairs_peak', 'law_zero',
                  'lock_eq', 'two_keys', 'two_keys_unit', 'three_keys_unit', 'two_keys_start',
                  'two_keys_ten', 'three_keys_twelve', 'six_locks', 'six_locks_alternating',
                  'left_ne', 'right_ne', 'scan_eq', 'legal_eq'),
    'NightGap': ('back_length', 'back_nil', 'back_append', 'turn_turn', 'back_back', 'back_cons',
                 'dir_near', 'near_dir', 'dir_symm', 'Step.move', 'step_of_move', 'Step.length_eq',
                 'Step.symm', 'Step.low', 'Step.unique', 'dir_irrefl', 'Step.click', 'Run.first',
                 'Run.last', 'Run.length_eq', 'Run.append', 'Run.one', 'Run.undo', 'Run.lift',
                 'Run.mono', 'Run.nil_eq', 'Run.unique', 'Run.split', 'Run.within', 'Run.left',
                 'Run.right', 'Run.walk', 'run_of_walk', 'Run.cut', 'Near.symm', 'Near.context',
                 'Near.back', 'Link.first', 'Link.last', 'Link.trans', 'Link.single', 'Link.symm',
                 'Link.map', 'Link.wider', 'near_one', 'price', 'worth', 'worth_one',
                 'Conf.board_inj', 'rows_zero', 'rows_one', 'Up.undo', 'Down.undo', 'Up.rows',
                 'Down.rows', 'Up.left_ok', 'Up.right_ok', 'Up.below', 'up_least', 'down_least',
                 'up_exists', 'down_exists', 'vary_run', 'side_run', 'gate', 'held', 'odd_left',
                 'odd_park', 'Wait.skip', 'held_least', 'shape', 'Wait.same', 'dir_center',
                 'dir_from', 'Up.park_cases', 'Up.skip_cases', 'Up.cross', 'Up.free', 'Down.cross',
                 'Down.free', 'peak_nonneg', 'short_zero', 'short_step', 'short_nonneg',
                 'short_even', 'slack_step', 'val_nonneg', 'worth_pos', 'half', 'short_mono',
                 'short_below', 'Fork.le', 'fork_any', 'Fork.rise', 'Fork.skip', 'Rise.park',
                 'Rise.enter', 'enter_best', 'Rise.pass', 'pass_best', 'lag', 'lag_flat',
                 'two_pow_pos', 'worth_odd', 'worth_up', 'slack_room', 'small_sharp', 'small',
                 'flat', 'crowded', 'Fork.swap', 'tie_once', 'tie', 'cast_pow', 'room_mono',
                 'Up.hold', 'skips_rows', 'skips_val', 'skips_set', 'Run.skips', 'up_release',
                 'down_release', 'add_step', 'ok_skips', 'park_release', 'run_skips', 'settle',
                 'bridge_of', 'bridge', 'Link.down', 'through', 'price_one', 'tiny', 'same_length',
                 'tiny_eq', 'joined', 'home_start', 'home_goal', 'shortest_iff', 'no_start',
                 'link_shortest', 'widest', 'link_one', 'shortest_exists', 'no_tie', 'lifted',
                 'lifted_home', 'six', 'Link.zero', 'four'),
    'NightReach': ('conf_ext', 'solo_rows', 'solo_set', 'two_rows', 'two_set', 'deep_rows',
                   'deep_set', 'outer_rows', 'outer_set', 'inner_rows', 'inner_set', 'solo_val',
                   'two_val', 'deep_val', 'outer_val', 'inner_val', 'pow_two', 'pow_three',
                   'pow_four', 'flat_numbers', 'set_gap', 'flat_set', 'crit_peak', 'crit_short',
                   'crit_five', 'crit_gap', 'crit_last', 'first_high', 'head_same', 'head_word',
                   'Up.head', 'crit_deep', 'crit_none', 'crit_way', 'crit_path', 'wait_solo',
                   'long_start', 'apart', 'crit_same', 'crit_side', 'crit_near', 'via_split',
                   'crit_link', 'crit_two', 'tie_once_sharp', 'tie_sharp', 'flat_val', 'worth_ge',
                   'lone_val', 'crit_of_pair', 'narrow', 'width_iff', 'far_rule', 'far_three',
                   'head_cases', 'sub_one', 'sub_two', 'far_cases', 'far_crit', 'far_none',
                   'One.down', 'one_skip', 'one_park', 'far_four', 'one_low', 'one_four',
                   'one_held', 'far_deep', 'one_five', 'one_outer', 'one_inner', 'one_six',
                   'Via.same', 'far_exact', 'duo_rule', 'duo_three', 'duo_cases', 'duo_alone',
                   'duo_words', 'duo_six', 'width_exact'),
~~~

## (f) Corrections to existing notes

We found no mathematical error in `hand_trial.md`, `night_law.md`, `night_three.md`, `night_count.md`, `night_frame.md` and `hand_resume.md`. Four sentences are out of date. Each old text occurs exactly once.

1. `research/travel/night_frame.md`. The example is not the largest possible.

   Old text:

   ~~~text
   and replacing a whole optimum suffices.
   ~~~

   New text:

   ~~~text
   and replacing a whole optimum suffices. The [exact maximum](night_gap.md) over all hereditary rules is $2^{n-3}$ from seven rows on.
   ~~~

2. `research/travel/night_law.md`. The question was answered in a later note.

   Old text:

   ~~~text
   The fixed three-key growth law remains a separate question.
   ~~~

   New text:

   ~~~text
   The growth law for [every fixed number of keys](night_three.md) is in a later note. [Lean](night_formal.md) checks the price for two keys and any table of pairs.
   ~~~

3. `research/puzzles/night_three.md`. The transfer theorem is now in Lean.

   Old text:

   ~~~text
   No prototype, player test, Lean verification or priority claim is implied.
   ~~~

   New text:

   ~~~text
   [Lean](night_formal.md) checks the transfer theorem and the recurrence for every key count. No prototype, player test or priority claim is implied.
   ~~~

4. `research/puzzles/hand_trial.md`. The prices are now in Lean.

   Old text:

   ~~~text
   No physical build, drop test, player trial or Lean verification has been performed.
   ~~~

   New text:

   ~~~text
   [Lean](night_formal.md) checks the prices from the run rule onward, and the wiring argument is a written proof. No physical build, drop test or player trial has been performed.
   ~~~
