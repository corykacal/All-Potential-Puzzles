# Filing: SpokeLayers

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 3 seconds to compile. Imports: BlindTilt.

File: `proofs/SpokeLayers.lean`.

## Row for index/lean.csv

```csv
SpokeLayers,extraction rule_wins detects_path robust_path exact_price packing blocks_robust order_matters two_at_once,"A script of moves x - b(x)a over any field and in any dimension that wins after every choice of at most k omissions contains k+1 scripts at separate positions that each win alone; with reusable moves the least price of safety is exactly k+1 times the ordinary least price; a finite stock can be ordered safely exactly when it splits into k+1 winning scripts; shortest paths decide safety",BlindTilt,cost bound
```

## New entry for index/theorems.md

The note has no entry there yet, only the row `spoke_layers` in research/families.csv.

```markdown
### safety_price
- status: lean
- where: research/puzzles/hand_spokes.md; proofs/SpokeLayers.lean `extraction` `rule_wins` `detects_path` `robust_path` `exact_price` `packing` `order_matters` `two_at_once`
- says: Let every move change a vector along one line, as equal sharing between two cups does. A fixed script that still wins after any k moves are omitted contains k+1 scripts at separate positions that each win alone. So with reusable moves safety against k omissions costs exactly k+1 times the ordinary least price, and a finite stock can be ordered safely exactly when it splits into k+1 winning scripts. Coloring each move by the least number of earlier omissions that makes it change something finds these scripts, and a shortest path gives that number.
- limits: Linear moves of rank one and a goal that is a subspace. For the exact price the moves keep the starts and the goal. Moves that change two directions at once can be cheaper. Separate winning scripts inside a given order do not make that order safe.
- for: cost bound
- needs: BlindTilt
```

## Row of research/families.csv

In row `spoke_layers` replace the evidence word `proof` by `lean`. Everything the row says is now in Lean.

## Sentences to change

In research/puzzles/hand_spokes.md, section "Why every skip costs another complete solution", before "**Sharp cost.**", add
"*In Lean.* [SpokeLayers.lean](../../proofs/SpokeLayers.lean) proves the theorem for every field, every dimension and every set of starts (`extraction`), the assignment (`rule_wins`), the shortest paths (`detects_path`, `robust_path`), the sharp cost (`exact_price`), the packing of a finite inventory (`packing`) and the boundary example (`two_at_once`)."

In the last paragraph of "Precedents and checks" replace
"No Lean proof or hands-on trial has been performed."
by
"The extraction theorem and the sharp cost are checked in Lean. The results on equal sharing, the worst error at one cup and the optimal kits are not. No hands-on trial has been performed."

## Errors or gaps in the note

None. Three points where Lean is slightly stronger than the text:

* U can be any set of starts, not only a subspace.
* The scalars need not commute.
* For the sharp cost U need not be the whole space of deviations and Z need not be 0. It is enough that the moves keep U and Z. So the cup game can be treated directly with U all fillings and Z the equal fillings.
