# When is a piece invisible to a shortest solution?

**Research note · exhaustive finite experiment.** Given a collection of sliding plates with one common pin, removing a plate can leave every fastest escape intact while changing what else the player can do. I compare the entire set of successful up/down records, including paths of arbitrary finite length. In one population of 138,415 triples only two have a hidden track. An optimizer that discards zero improvement in shortest distance throws both away.

## What counts as the same puzzle?

Use the [track census](../tracks/track_census.md) conventions. A turn string such as 32 means go from 0 to 3, back to 2 and on to H by unit steps. Each beat changes the common height by +1 or −1. Every local index moves to either neighbor at the required height. A successful record ends at H. Revisiting H is legal, so this test treats the exit as a station before removing the pin.

Write L(S) for the set of successful records and D(S) for its minimum length. For every deletion T of S, L(S) is contained in L(T). There are exactly three cases.

1. **Strict.** Every deletion shortens the optimum.
2. **Redundant.** Some deletion preserves L.
3. **Hidden.** Some deletion preserves D, yet every deletion changes L.

These do partition the population, since preserving the language implies preserving its minimum. Distinct routes realizing the same record are counted once. Evidence of equal L alone cannot justify swapping parts of a control system. See [replacement](replacement.md).

## Results

Each row uses unordered sets of different scores. Allowed turn counts are inclusive, in steps of two. The 4-high row includes the straight track. Counts in the last column use one representative per language at the maximum.

| H | Turns | Tracks | Sets | Languages | Strict | Redundant | Hidden | Largest multiplicity | Max D | Languages there |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|4|0–4|3|220|60|67|153|0|23|20|1|
|5|2–4|3|7,770|2,579|5,661|2,109|0|53|45|3|
|5|2–4|4|66,045|9,898|30,241|35,804|0|668|53|1|
|6|2–4|3|138,415|54,319|120,079|18,334|2|60|82|3|

At H=7 with 2 or 4 turns and three tracks the search stopped at 1,320,000 sets with 587,146 languages so far. This partial count is a lower bound. The ordinary [distance census](../track_census.csv) was completed separately.

## Small regression case

At H=6 take 32 / 3251 / 4132. The full minimum is 30. The three pair minima in lexicographic index order (AB, AC, BC) are 20, 18, 30. Starting height 0 is omitted from these records.

| Height record | Length | BC | ABC |
|---|---:|---|---|
| `123234323212323454323212323456` | 30 | yes | yes |
| `123234323212323454323212343212323456` | 36 | yes | no |

The second is a shortest witness of the difference. For a hand check, a direct climb through 1,2,3,4 cannot occur on track 32. On reaching 3 from below on the first branch the pin must first drop. It cannot switch to the later 3 in midair. The shortest-path statistic alone conceals this.

## How to reproduce the classification

Run the [census](../../lab/track_languages.py) and [regression tests](../../lab/test_track_languages.py) from the project root with Python 3. Both work in memory using only the standard library. These commands use the Windows Python launcher. The first two commands run the small checks. The third prints all four completed rows and both hidden triples. The fourth verifies the full results against the table.

```powershell
py -3 -B lab/track_languages.py
py -3 -B lab/test_track_languages.py
py -3 -B lab/track_languages.py --full --examples
py -3 -B lab/test_track_languages.py --full
```

The first four columns give H, the lower and upper turn counts and the number of tracks. The last column counts states in the largest reachable machine before minimization, including the sink. For each hidden triple, the program prints a shortest common record. Each removal line gives the new minimum and the shortest record made possible by that removal, omitting the starting zero. The program searches paired machines directly for these witnesses. The [independent discriminator census](../boards/discriminators.md) checks the first-exit version separately. The partial H=7 language count above lies outside these commands.

For each score expand to a unit walk and precompute the bit mask M(h) of indices at height h. Start with bit 0. Given mask B and requested signed step s, the new mask is

    ((B << 1) | (B >> 1)) & M(h + s).

Use zero outside the range. After a fixed record, possible joint indices are precisely the Cartesian product of the individual sets. This follows by induction because the common direction fixes the only coupling and index choices are then independent. Collapse an empty factor to a shared rejecting sink. Breadth-first search of the resulting deterministic machine finds D. The sole accepting tuple contains just the final index of each track.

Partition states first by height, assigning the sink a separate class. This refinement of accepting versus rejecting is safe here. Any nonempty tuple reachable by a prefix can follow its reverse to the origin, then a solution by the [height theorem](../travel/height_bounds.md). An accepting suffix must have net change H minus the current height. Two different heights therefore cannot have the same suffix language.

Repeatedly group by (old class, up successor class, down successor class) until no class splits. The limit is exact because two states agree on all finite suffixes precisely when they agree on acceptance and each letter takes them into agreeing states. Reserve 0 for the sink and number the other classes by breadth-first discovery, up before down, from the initial class. Serialize the unique accepting class number and the full table of successor numbers. Compare tables for equality, with no probabilistic fingerprints. Memoize all one-deletion tables. The largest unminimized reachable machine in each row had 91, 194, 443 and 481 states, respectively.

This uses standard determinization and automaton minimization. The research result is the puzzle census and the separating example. Distinguishing all classes under an adversarial choice of moves, or counting statistically different play experiences, would require different experiments.
