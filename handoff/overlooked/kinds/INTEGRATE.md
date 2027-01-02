# Taking loose parts off: what to file

**The changes to existing files are now part of `../merged.patch`.** The older patch that this page calls `changes.patch` is kept as `../raw/old_patches/kinds.patch`. It was made for an older commit.

**The file was called `TakeApart.lean` before.** Two other files carry that name, in `open-questions/other-motion/proofs/` and in `open-questions/take-apart/proofs/`. So this one is now `proofs/TakeOrders.lean` with the namespace `TakeOrders`. Nothing else in it changed, and Lean accepted it again.

| File | Status |
|---|---|
| `proofs/TakeOrders.lean` | Accepted by Lean 4.12. It imports nothing and has no `sorry`. Axioms: propext, Classical.choice and Quot.sound. `rods_stay`, `tool_returns` and `catch_traps` use none. |
| `research/background/take_apart.md` | Note to the Lean file. The cabinet has no solid shape yet. |
| `changes.patch` | Rows for `index/` and `research/README.md`. It applies to commits 75584c7 and 467cc77. |

The patch adds one row to `index/lean.csv`, one entry `take_apart` to `index/theorems.md`, one row to `research/README.md` and the id to two lines of `index/plain_words.md`. This row of `research/families.csv` is in the merged patch too.

```text
take_apart,Taking loose parts off has no wrong order,background/take_apart.md,Why it holds,motion,arrangement of the parts that are still in,move any parts together and take parts off,whole arrangement,take all parts off,number of motions,lean,no part that is off has to go back in and the orders are exactly the finite antimatroids,every motion runs backward and a part that is off is never needed while friction and weight are left out and the cabinet has no solid shape yet,twin interlocks never_stuck
```

The patch adds nothing to `index/known.md`. The sources are the entries `burr_antimatroid`, `no_false_dead_ends` and `interlocked_polygons` in `open-questions/take-apart/index/literature.md`.

## Check

```text
lean proofs/TakeOrders.lean
git apply changes.patch
python -B lab/index.py --check
python -B lab/catalog.py --check
```

Both checks passed with these files and rows in place.

## Overlap with open-questions/take-apart

Compared with the copies saved there at 11:38 UTC on January 2. Lean was not run on them.

| Here | There | Same? |
|---|---|---|
| `others_home` | `Play.home_again` in `OutSets.lean` | Same idea and same proof. |
| `no_trap` | `no_dead_end`, `all_out`, `never_lost` in `OutSets.lean` | Same result. Theirs also gives the largest set that can be off. |
| `never_back` | Follows from `Play.home_again` and `Play.part` | Theirs states it for the set of parts that are gone. Here it is stated for the whole arrangement of the others. |
| `no_return` | `shed` and `no_take_backs` in `PuttingIn.part1.txt`, Theorem 1 of `packing_order.md` | Same result with the same number of steps. |
| `easier` | `next_mono` in `OutSets.lean` | Same, and theirs also lets groups leave. |
| `exchange`, `greedy` | `out_join`, `out_drop`, `out_iff_chain` in `OutSets.lean` | The same structure, written there as sets and here as orders. |
| `every_antimatroid` | `families_iff` and `single_families_iff`, Theorems 7 to 9 of `removal_orders.md` | Theirs says more. It has no helper parts, covers all families closed under union and uses differences of places, which suits solids. The saved `OutSets.lean` stops before these two theorems. |
| `tool_returns` | "What gone excludes" in `universal_take_apart.md` | Same point with another example. |
| `catch_traps` | `latch_breaks_law` in `OutSets.lean` | Theirs is the stronger example. |

`FirstMoves.lean` and `interlocking_orders.md` treat which groups can take the first step and forced orders without a frame. Nothing here touches them.

## Overlap with the unfinished file of the same name

It proves `never_back` with a count of moves in and out, `only_in` (parts go in without ever coming out again) and `kit_lawful`, the law of fewer parts for rigid parts on continuous rides, turning and hidden helpers included. So that law, too, is derived there from single parts and pairs. Its converse is missing.

## Only here

1. The converse for orders with a complete Lean proof, `every_antimatroid`. In its cabinet a key moves on one line, a rod goes out from one neutral place, and every rule is about one key and one rod.
2. The orders as lists: the exchange rule, and `order_of_play`, which turns a play with returns into an order without.
3. `never_back` for the whole arrangement of the other parts and not only for the set of parts that are gone.

The general law is now proved three times. If one file is enough, keep `OutSets.lean` once it contains `families_iff`, and take these three points from here.
