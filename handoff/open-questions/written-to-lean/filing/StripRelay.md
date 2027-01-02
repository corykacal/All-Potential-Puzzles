# Filing: StripRelay

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 9 seconds to compile, no warnings. Imports: none.

2. Row for `index/lean.csv`

```csv
StripRelay,two_gates distance_plain distance_relay distance_value short_detour extra_at_most largest_wide largest_tight four_sides loose_distance,"Matchings on strips of M slots where the largest number of gates on a side stays exactly k: two settings that differ in two gates can be 2k+2 flips apart, the distance of any two settings is given exactly, no detour costs more than 2k, and with four sides the largest distance is 8k for M>=2k+1 and 8k-4 for M=2k",,cost bound example
```

3. Entry for `index/theorems.md`

There is no entry for this claim. `index/theorems.md` lists theorems that serve the universal theorem, so the row in `index/lean.csv` may be enough. If an entry is wanted, put it under "Lengths and examples":

```markdown
### strip_relay
- status: lean
- where: proofs/StripRelay.lean `two_gates` `distance_plain` `distance_relay` `distance_value` `extra_at_most` `four_sides`; research/puzzles/breakwater_family.md
- says: Each of s >= 2 sides holds a matching of a path with M vertices, its gates. A move adds or removes one gate, and the largest number of gates on a side stays exactly k. Then two settings that differ in two gates can be 2k+2 moves apart, the distance of any two settings is the number of changed gates plus an explicit detour of at most 2k moves, and the largest distance is 2ks for M >= 2k+1 and (2k-1)s for M = 2k. For four sides this is 8k and 8k-4.
- limits: Lean starts from the rule about the number of gates. That this number fixes how many posts must be deleted to free the large puck is a written proof in the note. The number of shortest plays and the sliding variant are not in Lean.
- for: cost bound example
```

Row `strip_relay` of `research/families.csv`: keep `proof`, because the row states the rule as a resistance of the puck, and that step stays on paper. In its field `limit` add "distances on matchings are in Lean, StripRelay.lean".

4. Sentences of `research/puzzles/breakwater_family.md` to change

* The note has no line about Lean. In "The relay puzzle", after "No strip may have more than $k$ gates and at least one must have $k$. Call a strip with $k$ gates full." add "From here on only this rule matters. Lean checks the exact distance, the example below, the bound on the detour and the largest distance under it, for any number of sides from two on ([StripRelay.lean](../../proofs/StripRelay.lean)). The resistance theorem above and the number of shortest sequences are proved here in words only."
* In "Maximum detour and diameter", after the displayed formula for the diameter, add "With $s\ge2$ sides in place of four the two values are $(2k-1)s$ and $2ks$."
* In "Independent finite checks and scope", after "These finite checks supplement the proofs." add "A further search over two, three and four sides with $M\le6$ agreed with the values $2ks$ and $(2k-1)s$."

5. Errors or gaps in the note

None in the parts that Lean covers. Two small remarks. In the bound for the detour it does not matter which $k$ pairs are taken when more than $k$ pairs of the class have positive weight, since each of them saves at least one. And the whole section needs only two sides, not four.

The further search covered (sides, M, k) = (2,2,1), (3,2,1), (4,2,1), (2,3,1), (3,3,1), (4,3,1), (2,4,2), (3,4,2), (2,5,2), (3,5,2), (2,6,2). It is a breadth-first search over all settings and is not saved as a file.
