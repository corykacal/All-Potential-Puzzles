# Index text for the take-apart results

## Entries for index/theorems.md

### out_sets_law
- status: lean
- where: proofs/OutSets.lean `out_join` `no_dead_end` `families_iff` `single_families_iff` `latch_breaks_law`; research/apart/removal_orders.md
- says: The sets of parts that can be gone are closed under union for every reversible motion, so taking apart has no dead ends. With rules about single parts and pairs every family that is closed under union occurs, and if parts leave one at a time exactly the antimatroids.
- limits: The families are built as rules, not as solids. One one-way move breaks the law.
- for: M limit

### pair_solids
- status: lean
- where: proofs/PairSolids.lean `pair_solids` `walk_iff` `outs_iff`; research/apart/pair_rules_as_solids.md
- says: Any places for each plate and any forbidden relative places between a plate that stays and any other plate belong to one connected box and connected solids of polynomial size. Group steps, plays and the sets of parts that can leave agree with the rules. The kit can be put together.
- limits: No direct rules between two plates that both leave. Five such solids that touch pairwise cannot all be lifted out (written). Pins are one cube thick, sliding only.
- for: M

### take_apart_rules
- status: lean
- where: proofs/TakeApart.lean `lawful_of_box` `walk_main` `sound` `to_sit`; research/apart/universal_take_apart.md
- says: A box whose parts can really leave obeys the law of removal: what is possible stays possible when a part is sent away. Every finite reversible puzzle that obeys it, with parts leaving one at a time, is a list of rules for bars with at most three places and has the same number of moves.
- limits: The joint theorem with solids is written and not in Lean. Size follows the number of positions.
- for: M limit
- needs: pair_solids

### free_the_prize
- status: lean
- where: proofs/FreeThePrize.lean `free_the_prize` `every_prize_box` `prize_made`; research/apart/box_and_take_apart.md
- says: For every puzzle with two-position pieces and every set of goals there is a box of solids from which a prize can leave after at most k+1 visible slides exactly when a goal can be reached in k moves.
- limits: Plates and rods stay in the box. Hidden slides are not counted.
- for: M
- needs: plates_on_rods

### first_moves
- status: lean
- where: proofs/FirstMoves.lean `step_iff` `families` `exactly_one_group` `three_layers_needed`; research/apart/moving_together.md
- says: The groups that can make the first step are three families closed under union and intersection, one for each axis, and their complements. Any three such families belong to connected solids without a frame.
- limits: First step only. Five parts in two layers cannot all touch.
- for: M limit

### forced_plans
- status: lean
- where: proofs/ForcedPlans.lean `every_plan` `halving_cuts` `four_locked`; research/apart/moving_together.md
- says: For every tree of cuts there are connected solids without a frame that come apart by this plan and, up to any chosen distance, by no other. Four solids can be locked while any three of them come apart.
- limits: Long thin arms.
- for: M example

### locked_clumps
- status: lean
- where: proofs/LockedClumps.lean `clump_iff_largest` `work_ends` `all_at_once` `cut_iff_locked`; research/apart/inseparable_clumps.md
- says: For every reversible motion the splits of an assembly into separated groups are closed under complement, union and intersection, and the finest split does not depend on the order of work.
- limits: Which families of locked sets belong to solids is open.
- for: M limit

### no_hollow
- status: lean
- where: proofs/NoHollow.lean `one_pull` `level_one` `two_parts_one_hole`; research/apart/hollow_space.md
- says: If the assembled shape is filled along every axis, a puzzle that comes apart has level one. Two parts and one hollow cube in a block need at most three moves.
- limits: First stage only.
- for: limit bound

### one_assembly
- status: lean
- where: proofs/OneAssembly.lean `one_assembly` `visible_marks` `mark_test`; research/apart/one_assembly.md
- says: Cut each cube into (6b+17)^3 small cubes. Then one groove in each of at most 2^b parts leaves all motions unchanged and makes the assembly unique, also when parts may be turned.
- limits: The side length is not the smallest. No printing gap.
- for: M O

### chain_law
- status: lean
- where: proofs/Interlock.lean `on_line` `reached`; research/apart/interlocking_orders.md; lab/apart/interlock_check.py
- says: Conditions on pairs of parts force one order of removal without a frame, in every state and not only in the first step.
- limits: Filled cubes with such chains are checked by program up to 7 parts, not proved for all sizes.
- for: M example

### turning_filled_box
- status: lean
- where: proofs/TurnApart.lean `what_moves_slides` `Hands.together` `Hands.comes_apart`; research/apart/turning_to_take_apart.md
- says: In a filled block cut along the grid, a group that can start any rigid motion can slide off. A ring of slanted parts comes apart only when all parts move at once in different directions.
- for: limit example

### putting_in
- status: lean
- where: proofs/PuttingIn.lean `no_take_backs` `safe_iff` `last_push` `three_moves`; research/apart/packing_order.md
- says: A packing that can be reached needs no part to come out again. Blocks that fit through a good opening are packed with at most three straight moves each.
- limits: That the conditions on the opening are needed is written only.
- for: bound

### straight_pulls
- status: lean
- where: proofs/StraightPulls.lean `one_direction_fails` `four_levels_fail`; proofs/FiveRegions.lean `no_five`; research/apart/simplest_parts.md
- says: If each connected part leaves by one straight pull along an axis, some order with four levels is impossible.
- limits: That three levels are always possible is written only.
- for: limit

### longest_wait
- status: draft
- where: research/apart/longest_wait.md; lab/apart/levels.py
- says: A puzzle of N cubes needs fewer than c^N moves before something comes off. A tower of p equal pieces of 28 cubes has level 2^p - 3 for p up to 7 (computed).
- limits: No proof of the tower for all p.
- for: bound

## Rows for index/lean.csv

```
FiveRegions,no_five,Five connected regions of a square grid cannot all be joined in pairs without crossing,,M limit
FirstMoves,step_iff families exactly_one_group three_layers_needed,The groups that can move first are three families closed under union and intersection and their complements and every such triple belongs to connected solids,GridMotion OneKey,M limit
ForcedPlans,every_plan halving_cuts four_locked,Every tree of cuts is the only way to take some frameless solids apart,FirstMoves,M example
FreeThePrize,free_the_prize every_prize_box prize_made,A prize can leave a box of solids after k+1 visible slides exactly when a goal can be reached in k moves,PlatesOnRods CompactMachine,M
Interlock,on_line reached,Conditions on pairs of parts force one order of removal in every state,,M example
LockedClumps,clump_iff_largest work_ends all_at_once cut_iff_locked,The finest split of an assembly is unique and does not depend on the order of work,,M limit
NoHollow,one_pull level_one two_parts_one_hole,A filled shape gives way in one move and two parts with one hollow cube need at most three,GridMotion,bound limit
OneAssembly,one_assembly visible_marks mark_test,One groove in each part makes the assembly unique and keeps every motion,,M O
OutSets,families_iff single_families_iff no_dead_end latch_breaks_law,The sets of parts that can be gone are exactly the families closed under union and taking apart has no dead ends,,M limit
PairSolids,pair_solids walk_iff outs_iff,Rules about places and pairs of plates are connected solids of polynomial size from which plates can leave,,M
PuttingIn,no_take_backs safe_iff last_push three_moves,Packing needs no take-backs and blocks need at most three moves each through a good opening,,bound
StraightPulls,one_direction_fails four_levels_fail,Some order with four levels is impossible when connected parts leave by straight pulls along the axes,FiveRegions,limit
TakeApart,lawful_of_box walk_main sound to_sit,Boxes whose parts can leave obey the law of removal and every puzzle that obeys it is a list of rules for bars,PairSolids,M limit
TurnApart,what_moves_slides together comes_apart until_out,In a filled block whatever can move can slide and some rings of parts only move all at once,,limit example
```
