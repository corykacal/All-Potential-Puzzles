# Take-apart puzzles: results and unfinished work

These files extend the library to puzzles whose goal is to take parts apart or to put them together: burrs, interlocking solids, packing and boxes with a trapped piece. Until now most theorems kept every part inside one box.

The folder has the layout of the repository. `proofs/`, `research/apart/` and `lab/apart/` can be copied as they are. `index/take_apart.md` has the text for `index/theorems.md` and `index/lean.csv`. `index/literature.md` has entries and corrections for `index/known.md` and three open questions. `partial/` holds work that is not finished and does not belong in `proofs/`.

**The main findings**

1. Taking apart never leads into a dead end. Whatever has been taken off, everything else that could ever come off still can. Putting together can have dead ends.
2. The sets of parts that can be gone are exactly the families that are closed under union. Nothing else is forced, at the level of rules.
3. Getting a prize out of a box is as general as any goal, and the length of the solution is kept, up to the one slide that opens the door.
4. A filled cube gives way in one move. Long solutions need hollow space.
5. Every plan of cuts can be forced, and every set of parts can be changed slightly so that it fits together in only one way.

No earlier result was found for items 2, 3 and 5 or for the general form of item 1. Several older sources could not be opened, among them Natarajan (1988) and the book *Greedoids* (1991). The survey [take_apart_prior.md](research/apart/take_apart_prior.md) lists them. So do not call these results new.

## Accepted by Lean

Lean 4.12.0 accepts every file below without open steps. The main theorems use only the three standard axioms. The written statements next to them had no second reading. Compile `PairSolids` before `TakeApart`, `FiveRegions` before `StraightPulls`, and `FirstMoves` before `ForcedPlans`.

| File | In one sentence | Next step |
|---|---|---|
| `OutSets.lean` | Out-sets are the union-closed families, and the antimatroids if parts leave one at a time. One latch breaks the law | Join it with `PairSolids` (see `EveryOutSet` below) |
| `PairSolids.lean` | Rules about places and pairs of plates are connected solids from which plates can leave | Use it for the two joint theorems below |
| `TakeApart.lean` | Parts that can really leave obey the law of removal, and every puzzle that obeys it is a list of rules for hidden bars | State and prove the joint theorem with solids. Its last lemma, `fits_iff`, already speaks the language of `PairSolids` |
| `FreeThePrize.lean` | For any puzzle and goal there is a box whose prize can leave exactly at the goal | Count the parts for a goal given by a circuit |
| `FirstMoves.lean` | Which groups can move first: three families, one for each axis, and nothing else is forced | The law for flat parts |
| `ForcedPlans.lean` | Every tree of cuts is the only way to take some solids apart | Shorter arms |
| `LockedClumps.lean` | The final clumps do not depend on the order of work | Solids for these families |
| `NoHollow.lean` | A filled shape has level one. Two parts and one hollow cube need at most three moves | Three parts and one hollow cube |
| `OneAssembly.lean` | One groove in each part leaves exactly one assembly and keeps every motion | A smaller grid |
| `Interlock.lean` | Conditions on pairs of parts force one order in every state | Show that the filled cubes satisfy them |
| `TurnApart.lean` | In a filled block whatever can turn can slide. Some rings of parts only move all at once | Round and slanted filled shapes |
| `PuttingIn.lean` | Packing needs no take-backs, and blocks need at most three moves each through a good opening | The counterexamples for a bad opening |
| `StraightPulls.lean`, `FiveRegions.lean` | With straight pulls some order with four levels is impossible | The construction for three levels |

## Written proofs and drafts

None of these had a second reading. Each note says at the top what Lean covers.

| Note in `research/apart/` | Kind | Not in Lean |
|---|---|---|
| `universal_take_apart.md` | Written proof | The joint theorem: a finite puzzle is a box of solids with parts that really leave exactly when it is reversible and obeys the law of removal |
| `removal_orders.md` | Written proof | Counts and small remarks |
| `pair_rules_as_solids.md` | Written proof | Five solids that touch pairwise cannot all be lifted out |
| `box_and_take_apart.md` | Written proof | With one latch every family that is reached one part at a time occurs. A box imitates every take-apart puzzle. Groups that leave together are only an idea |
| `moving_together.md` | Written proof, draft in Section 5 | Flat parts follow the planar graphs |
| `one_assembly.md` | Written proof, ideas are marked | Hidden bumps, exactly s assemblies of which r can be reached, equal copies |
| `simplest_parts.md` | Written proof | Three levels with straight pulls are always possible |
| `packing_order.md` | Draft | The conditions on the opening are necessary |
| `hollow_space.md` | Short note | Loose rectangular blocks never lock |
| `inseparable_clumps.md` | Draft | Solids for arrows and for Brunnian assemblies, and a limit on 21 parts |
| `interlocking_orders.md` | Draft and plan | Which families of partitions belong to solids without a frame |
| `turning_to_take_apart.md` | Draft | Cases in which a turn is needed first |
| `longest_wait.md` | Draft | All of it. The upper bound is written. The matching tower is only computed up to seven pieces |
| `take_apart_prior.md` | Reading report | Literature. Some sources were read only as digests |

## Programs

[lab/apart/README.md](lab/apart/README.md) lists the programs, what they check, and the census of 12,968,302 small puzzles. No law was broken in the census.

## Partial work

Nothing in this section may be cited as proved.

| Item in `partial/` | State | Next step |
|---|---|---|
| `lean/EveryOutSet.lean` | Started, one open step and not compiled. Goal: every union-closed family is the family of out-sets of a box of solids | The rules are written down. Show that they follow the family, then apply `outs_iff` of `PairSolids.lean` |
| `lean/PrizeFamilies.lean` | Six errors in Lean. Goal: the order law for prizes and one latch for every family | The errors are in two lemmas near lines 100 and 224. The paper proof is in `box_and_take_apart.md` |
| `lean/InterlockFilledCube.lean` | About 30 errors in Lean. Goal: `filled_cube`, a forced order of n parts in every filled cube of side N > n, N at least 4 | The first part equals `Interlock.lean`. The case checks run out of time. Split them by parity of the part |
| `lean/LockedClumpsSolids.lean` | Four errors in Lean, all after the finished part. Goal: solids for any set of arrows | Lines 1077 to 1093, a mismatch of two lemmas |
| `lean/Brunnian.fragment.lean` | Not a complete file. It goes on after the previous one. Goal: n solids that are locked together while any smaller set falls apart | Repair the previous file first |
| `lean/FlatContacts.lean` | One `sorry`. Goal: flat parts for planar contacts | Prove that two clasps in different fields do not meet |
| `lean/ThreePartsOneHole.lean` | Six errors in the last part, from a case check that is too large. Goal: level 2m + 1 with one hollow cube | Split the check by the row of the tooth |
| `programs/brunnian_triple_*`, `data/a443.txt`, `data/a444.txt` | A random search for three small parts that are locked only all together. The best result has 17 cubes in a 4 by 4 by 3 box and is saved as `lab/apart/locked_triple_17.txt`. `solve.py` confirms it: the three parts cannot move at all, and each pair comes apart in one or two moves. Turning is not allowed in this check. Not shown to be smallest | Run the complete search for fewer cubes |
| `programs/tower_piece_*`, `data/tower_piece_runs.txt` | Searches for smaller pieces for the tower. 27 and 28 cubes were found. The 27-cube piece (in the data file) also gives levels 1, 5, 13 for 2 to 4 pieces. Runs for fewer cubes did not succeed | Prove the tower for the 28-cube piece. Its contacts are those of `ContactChain.lean` |
| `programs/make_interlock_faster.cpp`, `data/generator_best_cuts.jsonl` | A faster search inside the generator, untested. The file lists the best cuts of some runs. `first` is the level in the program's own count | Compare with `solve.py`, then replace the program in `lab/apart/` |
| `data/orders_4_parts_in_4_cube.txt` | Filled 4 by 4 by 4 cubes for 32 of the 34 orders of four parts and a core | Find the two missing orders or a reason why they fail |
| `programs/filled_chain_search.py`, `flat_contacts.py`, `forced_plans.py`, `sandwich.py`, `straight_pulls.py`, `turn_search.py`, `census_allowed.py`, `burr.py`, `burr_codes_check.py` | Helper programs used on the way. Unchecked, and some expect arguments or `python-sat` | Keep what a later proof needs |
| `data/jobsA.txt`, `data/jobsB.txt` | Planned runs of the census. The runs up to the block 2 by 3 by 3 are done, apart from the runs named as missing in `lab/apart/README.md` | Run the block 3 by 3 by 3 |

**Attempts that failed**

- Direct rules between two plates that both leave the box cannot be made in general. Five solids that touch pairwise cannot all be lifted out. Rules between such plates go through a plate that stays.
- Arrows drawn with all parts touching cannot give every family of locked sets. Six parts that are rigidly joined in pairs contain two linked rings (Conway and Gordon, Sachs).
- No printable puzzle came out of this work. The generator has no picture and no print file yet.
