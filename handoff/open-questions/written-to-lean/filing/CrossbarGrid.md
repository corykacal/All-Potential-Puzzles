# CrossbarGrid

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 12 seconds to compile. Imports: GridMotion, LongPlays (which imports PairGates).

2. Row for `index/lean.csv`:

```
CrossbarGrid,slide_iff_steps slide_iff_rounded slide_home home_unique slide_iff_rule radius_exact bumps_iff_steps shapes_iff_steps wheels_iff_clicks jumps_bound least_travel,"For bars on straight tracks with studs of a collision radius r, continuous motion of all bars at once joins two legal grid poses exactly when legal steps of one bar by one place do, for 1/2 < r <= 1 and for no other radius; every allowed pose goes straight to a legal grid pose that is unique up to steps; the same with wheels, with bumps of unequal width and with collision sets of any shape between pivots; the travel is at least 2r-1 pitches for each step",GridMotion PairGates LongPlays,M T
```

3. Changed entry for `index/theorems.md`: in [CrossbarRetract.md](CrossbarRetract.md), one entry for both files.

4. Sentences of `research/universal/crossbar_retract.md` to change:

* The sentence after the first paragraph is in [CrossbarRetract.md](CrossbarRetract.md).
* In "Reachability, loops and cost" replace "For integer endpoints, reachability in $X$ agrees with connectivity by legal unit edges." by "For integer endpoints, reachability in $X$ agrees with connectivity by legal unit edges. This needs only inner coverage and outer exclusion. Convexity inside cells plays no part (`shapes_iff_steps` in [CrossbarGrid.lean](../../proofs/CrossbarGrid.lean))."
* In "Unequal bump errors" after "Strict overlap suffices even when individual intervals reach less than half a pitch on one side." add: "For finitely many patterns a shared pivot exists exactly when any two bumps of one slider at neighboring places overlap, so only pairs have to be checked (`bumps_iff_steps`)."
* In "Touching intervals" replace "Thus the strict lower threshold is sharp for a uniform guarantee under the open collision rule." by "Thus the strict lower threshold is sharp for a uniform guarantee under the open collision rule. The upper threshold is sharp too. For $\alpha>1$ take an integer $m\ge\alpha$ and forbid only $(m,0)$ on $[0,2m]\times[0,1]$. Whole steps lead from $(0,0)$ to $(2m,0)$ along the other row, and no continuous motion does, since the stud closes that row as well. So reachability agrees for all pair rules exactly when $1/2<\alpha\le1$ (`radius_exact`)."
* At the end of "Travel can be strictly cheaper off the grid" add: "It cannot be much cheaper. Each whole step costs at least $2\alpha-1$ pitches of travel, and for $\alpha=1$ the least travel is the least number of steps (`jumps_bound`, `least_travel`)."
* In `research/universal/crossbar_windows.md`, after the proof of Theorem 1, add: "Lean has this theorem in the form with studs, for real positions (`slide_iff_steps` in [CrossbarGrid.lean](../../proofs/CrossbarGrid.lean))."

5. Errors and gaps in the note:

* No error. Two hypotheses are not needed for reachability: convexity inside cells, and at least two stations on a wheel when the wheel is counted with its turns.
* The note gives an example only for the lower end of the range. The example for the upper end is above.
