# Does a shortest script ever need to touch a line four times?

**Unfinished version. Yes.** There are two menus on eight lines with a script of 22 sweeps in which some lines are taken more than twice, while every script that takes each line exactly twice needs at least 23. On boards with up to five lines two visits were enough in every case checked.

The setting is the diagonal quilt of [Notched Quilt](hand_probe.md). A row sweep takes one row, or two rows joined in a graph G. A column sweep takes one column, or two columns joined in a graph H. The target is a half turn on the diagonal and nothing elsewhere.

## Results so far

| Statement | Status |
|---|---|
| For n = 3 and n = 4, breadth-first search over all states gives the same minimum as the search limited to two visits per line, for every pair (G, H) up to relabeling and exchange of the two sides (13 and 154 pairs). | `computed` |
| For n = 6 no script that alternates exactly n + 1 times beats the best two-visit script (202,617 pairs of scripts after symmetry). | `computed` |
| For n = 5 the same holds among scripts that alternate exactly n + 1 times between rows and columns (5,585 representatives covering every pair). Scripts that alternate more often are not covered yet. | `computed` |
| A two-visit script is a cutting of a polygon with 2n + 2 sides into n labeled quadrilaterals. At each white corner the labels of the quadrilaterals meeting there form one column block, at each black corner one row block. Its price is 4n minus the pairs matched inside blocks. | `draft` |
| Thirteen lines, labels 0 to 12. G = 0-1 0-2 0-7 0-8 2-3 3-11 4-12 5-9 6-10 11-12 and H = 0-3 0-11 1-5 2-4 2-6 3-7 4-8 9-10. A 36-sweep script exists, replayed tile by tile. No two-visit script has 36 sweeps or fewer, by the dissection program with a budget of two lost pairs. The second check of the lower bound is pending. | `computed` |
| Eight lines, labels 0 to 7. G = 0-1 0-2 0-5 0-6 1-2 3-7 4-7 and H = 0-2 0-7 1-3 2-4 3-5. The script C02 C13 R06 C6 R6 C07 C6 R01 C1 R12 C24 R4 C4 R02 R47 C7 R37 R05 C5 R5 C35 R3 has 22 sweeps. Two-visit scripts need 23, by the dissection program. | `computed` |
| For disjoint menus every two-visit script costs at least 4n - 5(n-1)/3. | `draft` |
| If the column sweeps are fixed as a two-visit tree, then no row script beats the best two-visit row script for that tree, for all trees and all G with n up to 6. | `computed` |

## Why larger boards could differ

Take a column tree with a central edge e. Tours of its corners that cross e four times can collect four long jumps, each matching pairs on opposite sides of e. A two-visit tour crosses e twice and can collect only two of them. For a fixed tree this beats two visits once there are about eleven lines. It is not yet a counterexample, because a two-visit script may use another tree.

## What is missing

1. A second program for the lower bounds 23 and 37. Both rest on one dissection program.
2. Scripts that alternate more than n + 1 times for five, six and seven lines. Until then eight is only the smallest known size of a counterexample.
3. The written proof of the polygon description, and a price formula.

The smaller examples came from deleting lines of the thirteen-line example. On the way it gave pairs of menus with scripts of 33, 31, 29 and 25 sweeps on twelve, eleven, ten and nine lines.

~~~sh
python -B lab/paired_sweeps_replay.py
~~~

replays the 22-sweep script tile by tile.
