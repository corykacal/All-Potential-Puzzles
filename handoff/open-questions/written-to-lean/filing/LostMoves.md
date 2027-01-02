# LostMoves

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 6 seconds to compile. Imports: CornerSlope.

2. Row for `index/lean.csv`:

```
LostMoves,price bounds blocks_win optimal_exists slope certificate ring_price tour_wins own_losses slopes every_slope return_costs starts_count,"For every finite machine with one goal that never returns to a state it has left, the least script that survives k lost calls has length (A/h)k up to a constant, where A/h is the least total weight of the calls that leaves no state except the goal with less than one; a ring of p counters with an arc over q of them costs exactly p(r+k)/q rounded up, so the possible slopes are exactly the fractions at least one",CornerSlope,B
```

3. New entry for `index/theorems.md` (section "Hidden information"). There was none for this note:

```
### lost_moves
- status: lean
- where: research/tilt/arc_omissions.md; proofs/LostMoves.lean `price` `bounds` `blocks_win` `optimal_exists` `slope` `certificate` `ring_price` `tour_wins` `own_losses` `slopes` `every_slope`
- says: Take a finite machine with one goal that never returns to a state it has left. Weigh the calls so that at every state except the goal those that change it weigh at least one together, and let T be the least total weight. The shortest script that wins from every state although any k calls are lost has T k calls up to a constant, and one endless list serves every k. A ring of p counters, each at most r steps from home, with an arc over q of them costs exactly p(r+k)/q calls, rounded up. So the possible slopes are exactly the rational numbers at least one.
- limits: Every state must be a possible start (`starts_count`) and no state may be entered again after it was left (`return_costs`). The constant of a given machine is only bounded. Weights are rational. Nothing is said about built parts.
- for: B
- needs: CornerSlope
```

   In `research/families.csv`, row `arc_omissions`: Lean covers the whole row. Change `evidence` from `proof` to `lean`. Or keep the row and add

```
lost_moves_lean,The price of lost moves for every machine that never returns in Lean,../proofs/LostMoves.lean,theorem price,control,finite deterministic controllers without a closed route,omit up to k commands,terminal state only,guarantee absorption from every state,command count,lean,both bounds and a least rational cover for every such machine and the exact price p(r+k)/q rounded up of the ring and slopes are exactly the rationals at least one,requires every start and a single absorbing goal and gives no formula for the constant,arc_omissions corner_lean blind_tilt_lean
```

   Suggested line for `CLAIMS` in `lab/check_station.py`:

```
    'LostMoves': ('lower', 'blocks_win', 'optimal_exists', 'bounds', 'between', 'slope', 'price', 'certificate',
                  'one_for_each', 'ring_price', 'tour_wins', 'own_losses', 'ring_cover', 'slopes',
                  'every_slope', 'seven_wins', 'seven_price', 'return_costs', 'starts_count'),
```

4. Sentences to change in `research/tilt/arc_omissions.md`:

* Replace "The physical assumptions have no Lean or bench verification." by "[LostMoves in Lean](../../proofs/LostMoves.lean) proves both theorems of this note for all machines and all p, q, r and k: the two bounds (`bounds`), that a least rational weighting exists (`optimal_exists`), the exact price of the ring (`ring_price`), the endless list (`tour_wins`), separate losses at each counter (`own_losses`) and both examples that show why the conditions are needed (`return_costs`, `starts_count`). The physical assumptions have no Lean or bench verification."
* Replace "This exists by linear programming with rational data, since we may cap each weight at one." by "This exists by linear programming with rational data, since we may cap each weight at one. The Lean proof uses Dickson's lemma instead."
* After "In particular $L_k=T(k+1)+O(1)$ for each fixed device." add "Without rounding, $T(k+1)\le L_k\le T(k+hd)$."
* Replace "The limiting price per omission can therefore be any rational number at least one even with idempotent commands and a **single connected arc** per press." by "The limiting price per omission can therefore be any rational number at least one even with idempotent commands and a **single connected arc** per press. No other price occurs for a machine of this kind with a non-goal state, because the commands that change one such state already weigh one."

   In `research/papers.md`, row "How much does fault tolerance cost without feedback?", replace "[Ring counters](tilt/arc_omissions.md) realize any rational slope at least one." by "[Ring counters](tilt/arc_omissions.md) realize any rational slope at least one, and [Lean](../proofs/LostMoves.lean) proves this together with the slope of every finite machine that never returns."

5. Errors or gaps found in the note: none. Two small additions in Lean: a non-goal state is not needed for the bounds, and a script that wins keeps winning when more calls follow (`more_calls`), so every list at least as long as the stated number of blocks works, also if it stops inside a block. The remark on parallel staircases is covered only in its general form (`one_for_each`: if every call is the only one that changes some state, the slope is the number of calls). That staircases have this property is not stated in Lean.
