# Filing: HandSwitch

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 20 seconds to compile. No imports.

File: `proofs/HandSwitch.lean`.

2. Row for `index/lean.csv`

```csv
HandSwitch,switch_turns switch_turns_least least_tips thick_survives Dial.solvable_iff Dial.least_cost Dial.paid_all Dial.hand_switch Dial.hand_switch_price Dial.one_wing Dial.one_wing_only Dial.crown_key Dial.undo_heights Dial.undo_named,"Exact test for a list of pile transfers that still gathers everything when k of them fail, on every contact graph; on a ring of n bays with coprime span d the fewest clicks are d(n-d) and the fewest tips (k+1)(n-1), met together by exactly 2^(k+2) programs; taking one action back needs n+1 branches per wing for pile heights and 2^n for named washers, whatever the number of hidden seats",,B cost example
```

3. New entries for `index/theorems.md`, section "Lengths and examples". There is no older entry for these claims.

```markdown
### missed_tips
- status: lean
- where: proofs/HandSwitch.lean `switch_turns` `switch_turns_least` `least_tips` `thick_survives`; research/puzzles/hand_switch.md
- says: One washer lies at every site of a graph of contacts without loops, and a tip moves the whole pile of one site onto a neighbor. To bring all washers home on n sites although up to k tips are missed takes at least (k+1)(n-1) tips. A list of that length works exactly when k+1 tips start at every site except home and, for every j, the j-th tip at a site goes to home or to a site whose j-th tip comes later. Writing every tip k+1 times protects any list.
- limits: The test is for lists with the fewest tips. A list with spare tips can work without it. A missed tip does nothing.
- for: B cost

### crown_key_price
- status: lean
- where: proofs/HandSwitch.lean `Dial.hand_switch` `Dial.hand_switch_price` `Dial.least_cost` `Dial.solvable_iff` `Dial.one_wing` `Dial.one_wing_only` `Dial.crown_key`; research/puzzles/hand_switch.md; lab/hand_switch.py
- says: A key on a ring of n bays is clicked one bay at a time or tips the pile it points at by d bays to either side, d less than n/2. All washers can be gathered at home exactly when n and d have no common divisor. If up to k tips may be missed, the fewest clicks are d(n-d) and the fewest tips (k+1)(n-1), both at once, and exactly 2^(k+2) programs do it. Each turns in one direction only, so a ratchet costs nothing. With a ratchet and one wing the clicks are d(n-1) or (n-d)(n-1) and the shortest program is unique. Eight bays and span three take 22 actions, or 29 with one miss.
- limits: The starting bay of the key is free. Clicks are never missed.
- for: B cost example
- needs: missed_tips

### undo_count
- status: lean
- where: proofs/HandSwitch.lean `Dial.undo_heights` `Dial.undo_named`; research/puzzles/hand_switch.md
- says: A reversible mechanism shows the key and the piles of the ring with coprime span. After any program it must be able to take one action back to every reading that leads to the present one. This needs exactly n+1 branches for each wing if the pile heights are shown, and exactly 2^n if it is shown where each named washer lies. Hidden copies of positions do not lower the number.
- limits: Every earlier reading counts, also those that the player could not have reached. Undoing only the last join that really took place is a weaker demand and is not treated.
- for: O bound
- needs: crown_key_price
```

4. Changes outside the index

In `research/puzzles/hand_switch.md` no sentence says that a Lean proof is missing. In the section "Evidence and limits", after the paragraph that ends with "finds the predicted saving at its doubleton.", add

"[HandSwitch.lean](../../proofs/HandSwitch.lean) proves the following in Lean. Misses are counted by k, so h is k+1. `switch_turns` is the omission test on every contact graph without loops, and `least_tips` the bound of h attempts per site. `Dial.hand_switch` and `Dial.hand_switch_price` are the theorem with d(n-d) clicks, h(n-1) tips, exactly 2^(h+1) programs and a single direction, and `Dial.paid_all` is the sum of the distances. `Dial.solvable_iff` is the condition on the gcd. `Dial.one_wing` and `Dial.one_wing_only` cover the ratchet with a single wing. `Dial.undo_heights` and `Dial.undo_named` are the numbers n+1 and 2^n of the last subsection. Not in Lean are the records of joins with their Catalan counts, the other two rows of the table of routes, and the exponential bound on a sparse ring."

In `research/families.csv` the rows `hand_switch`, `switch_turns` and `switch_undo` keep the evidence `proof`, as other rows with a note do. If rows for the Lean file are wanted, three new ones with the evidence `lean` and the note `../proofs/HandSwitch.lean` fit: `hand_switch_lean` (theorem Dial.hand_switch), `switch_turns_lean` (theorem switch_turns), `switch_undo_lean` (theorem Dial.undo_heights).

In `audit/lean_coverage.md` add a row: `[Crown Key](../research/puzzles/hand_switch.md)`, `[HandSwitch](../proofs/HandSwitch.lean)`, with the list of what is not in Lean from above.

5. Errors or gaps in the note

None found. The published programs for eight bays, with 22 and 29 actions, are among the 4 and 8 programs that Lean lists. Evaluation also agrees with a full search over all programs for 3 bays (no miss and one miss), 4 bays and 5 bays with span one.

Two readings that the note leaves implicit and that the Lean file fixes:

* The omission test needs the number of tips to be the smallest possible. The note says so ("tight in tip count"), the row `switch_turns` says it only in its limit.
* In the undo count an empty tip also counts as a way back. That is why there are n+1 ways for heights and not n.
