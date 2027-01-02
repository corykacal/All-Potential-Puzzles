# Filing: Counterweight

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 7 seconds to compile, no warnings. Imports: none.

2. Row for `index/lean.csv`

```csv
Counterweight,least_scale exact_cost every_length forced one_of_each_length shortest_count sixteen_and_sixty_four one_notch_less quadratic_gap,"On two rings of p and q stations with common divisor g, a clip that rises by p on each lap of one ring and falls by q on each lap of the other can come back to zero exactly on scales up to p+q-g or longer; the fewest crossings are then 2+2(pq+p+q)/g, below p+q the route is forced, and on longer scales 2^(k-1) shortest routes are counted",,cost bound example
```

3. Entry for `index/theorems.md`

There is no entry for this claim. `index/theorems.md` lists theorems that serve the universal theorem, so the row in `index/lean.csv` and the changed row below may be enough. If an entry is wanted, put it under "Lengths and examples":

```markdown
### clip_balance
- status: lean
- where: proofs/Counterweight.lean `least_scale` `exact_cost` `every_length` `forced` `shortest_count` `quadratic_gap`; research/puzzles/overlays.md
- says: Two rings with p and q stations hang on one Hub. A lap of the first moves a clip up by p, a lap of the second moves it down by q, and the clip must stay between 0 and C and be at 0 at the end. With g = gcd(p,q) this is possible exactly if C >= p+q-g, and the fewest row crossings are then 2+2(pq+p+q)/g. For C < p+q every play repeats one fixed block. For p+q+(k-1)g <= C < p+q+kg with kg at most p and q there are exactly 2^(k-1) shortest plays.
- limits: The player keeps the rule of the clip, the board does not enforce it. The equal cost of covering both boards and the reader with one bit per crossing are not in Lean.
- for: cost bound example
```

Row `counterweight` of `research/families.csv`: the field `proof` becomes `lean`. The row also says "despite both coverage optima being 28". That number comes from the coverage theorem in rings.md and is not in this Lean file.

4. Sentences of `research/puzzles/overlays.md` to change

* The note has no line about Lean. After "A legal excursion changes the balance by +p or −q. Its sign is constant during the lap, so checking the balances at its endpoints suffices. The two changes agree modulo n." add "The three statements below are checked by Lean for all positive p and q, one crossing at a time ([Counterweight.lean](../../proofs/Counterweight.lean), `least_scale`, `forced`, `exact_cost`)."
* Replace "Then the number of shortest schedules is **2^(k−1)**." by "Then the number of shortest schedules is **2^(k−1)** (`shortest_count` in Lean)."
* In "The gap grows quadratically", after the two clip costs, add "Lean checks both formulas and that the unequal rings need the whole scale 0 to 2m−1 (`quadratic_gap`)."

5. Errors or gaps in the note

None in the parts that Lean covers. Two remarks. The count 2^(k−1) is stated for scales that are multiples of g. Scales up to g−1 longer have the same count, and Lean has it in this form. The cost formula and the least scale also hold when the larger length is a multiple of the smaller one and when one of them is 1.
