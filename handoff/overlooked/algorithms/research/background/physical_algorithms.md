# Which jobs can a few printed plates do when somebody pushes them?

**A row of n plates in which only neighbours touch can keep at most k of them out. The general recipe that turns a circuit into a box needs 3,675 parts for "at most 4 of 8", and the row needs 8. Similar savings exist for forcing an order, for waiting until a condition holds and for comparing two numbers.** So before a rule is given to the general recipe, look here for a special machine.

**Status: draft.** The theorems named below are accepted by Lean. The table of parts is computed. A comparison with earlier mechanisms is missing, and so are shapes for the parts. Nothing was printed.

## The machines

A bar slides and has a few places. A plate is pulled out or pushed in and can also shift sideways. Two parts touch if some of their places exclude each other. There are no other rules.

| Job | Machine | Parts | What Lean proves |
| --- | --- | --- | --- |
| At most k of n are out. More generally, the thicknesses of the plates that are out add up to at most W | **Slack line.** Plates in a row. A plate that is out takes up some of the slack | n | Exactly these settings are possible (`slack_line`, `at_most`). The shortest play takes one move for each place that a plate shifts and one for each plate that goes in or out (`slack_moves`). From the first k plates to the last r of k + r it takes kr + 2 min(k, r) moves (`end_to_end`). No machine for this rule has fewer contacts (`fewest_contacts`) |
| A bolt that waits for k keys | A slack line with a bolt k places thick at its end | n + 1 | The bolt can be out exactly while at least k keys are in (`quorum`) |
| At most one of n | A row of straight bars with three places | n | `one_at_a_time` |
| Steps in one given order | **Order lock.** One slider has as many places as it has steps, plus one. Two sliders touch if their steps follow each other | one for each slider | The legal poses are exactly those after the first T steps, and L steps take L moves (`order_lock`). Each contact is needed (`contacts_needed`) |
| A bolt that waits for a condition made from "and" and "or" | **Condition lock.** One plate with several sides for each gate | keys + gates + 1 | `condition_lock`. Every key can move at any time as long as the rule holds |
| Compare two numbers with d binary digits | A condition lock with one plate for each digit | 3d + 1 | The bolt can be out exactly while X ≤ Y, and each gate plate has three sides and touches at most three others (`compare_lock`) |
| Sort n numbers up to a limit | One plate for the smaller and one for the larger value at each comparison of a sorting network | n + 2 × comparisons | Only searched, for up to four sliders |

The proofs are in [SlackLine.lean](../../proofs/SlackLine.lean), [OrderLock.lean](../../proofs/OrderLock.lean) and [ConditionLock.lean](../../proofs/ConditionLock.lean).

## Parts against the general recipe

The general recipe needs 37n + 40g + 19 parts for a circuit of g gates on n switches, see [two keys](../universal/two_keys.md). The circuits used here are plain and not the smallest, so read the last column as an order of size.

| Job | Special machine | General recipe |
| --- | --- | --- |
| At most 2 of 4 | 4 | 1,087 |
| At most 4 of 8 | 8 | 3,675 |
| At most 8 of 16 | 16 | 13,171 |
| Compare numbers of 1 digit | 4 | 290 |
| Compare numbers of 4 digits | 13 | 1,232 |
| Compare numbers of 8 digits | 25 | 2,488 |

## What cannot be saved

- **The sideways shift.** For k of at least 2, no machine in a row can keep "at most k" if a plate between two others is a straight bar (`second_direction`).
- **The last contact of a queue.** If sliders go in one after the other and come out in the same order, the last one has to touch the first. If they come out in the opposite order, neighbours are enough (`queue_closes`).
- **Three plates in a row are not enough for everything.** A middle plate with two sides gives 156 of the 256 rules on three switches, and with one side 99. This is a search.

## Try it

~~~sh
python -B lab/physical_algorithms.py
python -B lab/physical_algorithms.py --count
python -B lab/physical_algorithms.py --search
python -B lab/test_physical_algorithms.py
~~~

## What is missing

1. Earlier mechanisms with the same jobs: lever frames of railways, trapped keys, letter locks, rod logic and mechanical counters. Without this comparison no machine here should be called new.
2. A counter that needs about 2ⁿ moves, set beside the [long plays](../bars/long_plays.md) that are already known.
3. A proof for the sorter.
4. Solid shapes. The slack line looks easiest: wedges or discs on a rod that is a little too short. Its picture should be judged before anything is modelled.
