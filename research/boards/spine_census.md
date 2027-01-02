# Station order costs in small directed puzzles

Counting the most copies ever needed of each station can underestimate the
space required by a reversible board. At a budget of five, this happened in
**42 of 3,072** solvable four-vertex graphs and **34,455 of 894,976**
solvable five-vertex graphs. The largest shortfall rose from two extra
stations to four.

The [spine theorem](spine.md) relates board size to a shortest common
supersequence of successful station lists. This experiment solves that word
problem directly. See [spine bounds](spine_bounds.md) for general results.
The census does not measure part count, travel distance, or perceived difficulty.

## Exactly which graphs count

Vertices are labeled 0 through n−1. Start at 0 and stop at the first visit to
n−1. For every ordered pair out of a non-goal vertex, independently omit the
arc or give it cost one. Include loops and arcs returning to the start. There
are no parallel arcs. A successful record is a walk of **at most** five
arcs, including its first and last stations in the recorded list.

There are 2^(n(n−1)) graphs. Distinct labeled graphs count separately, even
if they differ only in unreachable arcs. Each successful graph contributes
one observation, regardless of how many records it accepts. Empty families
are reported separately and have no assigned station count.

| Vertices | Graphs | Empty | Successful | Successful records across graphs |
|---:|---:|---:|---:|---:|
| 4 | 4,096 | 1,024 | 3,072 | 37,120 |
| 5 | 1,048,576 | 153,600 | 894,976 | 20,447,232 |

For a successful graph, let **L** be the length of a shortest word containing
every record as a subsequence. A subsequence preserves order and may skip
letters. Let **V** sum, over the vertices, the largest number of appearances
of that vertex in any one record. Different vertices may take their maxima
from different records. Every supersequence needs at least V symbols. The
**excess** L−V counts additional copies forced by order.

## Complete histograms

The L and V columns are separate marginal distributions. The excess table
uses paired values from the same graph.

| Stations | L, n=4 | V, n=4 | L, n=5 | V, n=5 |
|---:|---:|---:|---:|---:|
| 2 | 352 | 352 | 44,416 | 44,416 |
| 3 | 88 | 88 | 9,648 | 9,648 |
| 4 | 20 | 20 | 2,904 | 2,904 |
| 5 | 56 | 56 | 7,838 | 7,838 |
| 6 | 664 | 670 | 87,562 | 88,501 |
| 7 | 324 | 329 | 54,744 | 56,481 |
| 8 | 380 | 383 | 78,014 | 80,809 |
| 9 | 408 | 403 | 104,606 | 106,433 |
| 10 | 378 | 373 | 123,829 | 124,478 |
| 11 | 204 | 200 | 115,760 | 114,289 |
| 12 | 126 | 126 | 101,911 | 99,371 |
| 13 | 56 | 56 | 76,964 | 74,575 |
| 14 | 16 | 16 | 48,536 | 47,381 |
| 15 | 0 | 0 | 24,568 | 24,176 |
| 16 | 0 | 0 | 10,156 | 10,156 |
| 17 | 0 | 0 | 3,008 | 3,008 |
| 18 | 0 | 0 | 512 | 512 |

| Excess | n=4 | n=5 |
|---:|---:|---:|
| 0 | 3,030 | 860,521 |
| 1 | 40 | 32,277 |
| 2 | 2 | 2,131 |
| 3 | 0 | 45 |
| 4 | 0 | 2 |

As a consistency check, summing L and subtracting the sum of V gives 44 and
36,682 respectively. Weighting the excess rows by their first column gives
the same totals.

## Four examples with the largest excess

In both populations exactly two graphs achieve the largest excess. Include
every non-loop arc out of a non-goal, with the direct start-to-goal arc
optional. The integer graph identifier has bit n·u+v set for the arc u → v,
numbering from bit zero.

| n | Graph | Direct arc | Records | V | L | One shortest station list |
|---:|---:|---|---:|---:|---:|---|
| 4 | 3030 | absent | 20 | 7 | 9 | `012010213` |
| 4 | 3038 | present | 31 | 8 | 10 | `0120102013` |
| 5 | 782254 | absent | 90 | 9 | 13 | `0123012013124` |
| 5 | 782270 | present | 121 | 10 | 14 | `01230120130124` |

The direct arc changes more than the one-step solution. A walk that returns
to 0 on its fourth move can now finish on its fifth. That additional possible
visit to 0 raises V by one.

**A hand lower bound for the table.** Remove the common endpoints. Write
k = n−1 for the number of non-goal symbols. Construct a hard four-symbol
interior against any proposed supersequence. At each step greedily match
the last to appear among the permitted next symbols. Greedy matching of a
chosen symbol leaves the longest remaining suffix. If any option is
absent, the corresponding word cannot be covered. For each of the first
three choices there are k−1 options, excluding the current symbol. All
extend to a successful record because k ≥ 3. Each choice therefore consumes
at least k−1 positions. At the last choice there are again k−1 options with
the direct arc and at least k−2 without it, since finishing from 0 would
then be impossible. Add back the two endpoints. The resulting bounds equal
the displayed lengths. The lists above give witnesses, and the example
command checks every record against its witness.

## Reproduction and independence

Run the standard-library [word checker](../../lab/spine_census.py) from the
repository root. It prints to the console and creates no result files.

```text
python -B lab/spine_census.py
python -B lab/spine_census.py --n 5
python -B lab/spine_census.py --graph 3030
python -B lab/spine_census.py --n 5 --graph 782254
```

1. Enumerate all walks of zero through four steps among non-goals. Group
   their interior words by the last vertex. Each subset of possible final
   arcs selects the union of its groups. A direct arc contributes the
   empty interior, distinct from an empty record family.
2. Strip one common first symbol and one common last symbol. In any
   supersequence each interior must fit strictly between the first and
   last positions. Conversely a cover of the interiors extends by adding
   those endpoints. This remains true when the start recurs.
3. Try increasing interior capacities starting at the sum of symbol maxima.
   An optimal next letter starts at least one remaining word. For every
   matching word use that letter immediately, since shifting a match
   earlier cannot invalidate later matches. Delete the matched heads,
   discard empty words, merge equal suffixes and recompute the bound.
   Abandon a branch only if the remaining space is insufficient or every
   next letter fails. Four copies of the non-goal alphabet always suffice
   for the interiors, one copy per possible position.
4. Bit sets represent literal words in length and lexicographic order.
   The checker imports no compiler or graph solver. It finds a witness
   at the first feasible capacity, independently of the
   [compiler's prefix-cost search](../../lab/spine.py).

An independent run compared the resulting first shortest list, or rejection
for an empty family, with the compiler on all 4,096 four-vertex masks and
132 five-vertex masks (the two examples plus masks congruent to 13 modulo
8,093). All agreed. The five-vertex **histogram** is exhaustive. The
compiler comparison at that size was sampled. Separate direct word searches
with and without grouping permutations of internal labels also agreed on
the histograms. No inference about arbitrary weights, larger budgets, or
optimal physical geometry follows from these two finite populations.
