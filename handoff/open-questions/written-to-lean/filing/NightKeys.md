# NightKeys

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 3 seconds to compile. Imports NightTrack, which imports NightLine. File it together with NightTrack.

2. Row for `index/lean.csv`:

```
NightKeys,signal_least keys_sharp clicks_least clicks_sharp more_clicks one_key_signal one_key prices one_key_prices,"On n signals signal i needs at least 2(n-i+1) clicks with any number of keys, and k keys give all signals this number together, or n(n+1) clicks in all, exactly when k is at least n/2 rounded up; with one key signal i needs 2^(n-i+1) and the total is 2(2^n-1); one script is cheapest for all price lists in both cases",NightTrack NightLine,cost bound
```

3. New entry for `index/theorems.md`, next to `forced_edit` in "Lengths and examples":

```
### night_keys_lean
- status: lean
- where: proofs/NightKeys.lean `signal_least` `keys_sharp` `clicks_sharp` `more_clicks` `one_key` `prices`; proofs/NightTrack.lean `single_legal`; research/puzzles/hand_trial.md
- says: Move only the last of n signals to the right while the wires stay one single loop and every signal in the center holds a key. Signal i needs at least 2(n-i+1) clicks with any number of keys. All signals reach this number in one script, and the total n(n+1) is reached, exactly when there are at least n/2 keys, rounded up. With one key signal i needs 2^(n-i+1) clicks and the total is 2(2^n-1). In both cases one script is cheapest for every list of prices per signal. The wires form one loop exactly when the run rule holds.
- limits: Whole-number prices. Between one key and n/2 keys only the recursion in NightLine.lean is known. The drawing of the track in the plane and a built board are not covered.
- for: cost bound
```

In `research/families.csv`, row `night_keys`, the evidence can change from `proof` to `lean`.

4. Sentences of `research/puzzles/hand_trial.md` to change:

* Replace "[Lean](../travel/night_formal.md) checks the prices from the run rule onward, and the wiring argument is a written proof." by "[Lean](../../proofs/NightKeys.lean) checks the key threshold, the bound for each signal, the one-key count and the price lists, all starting from the wiring list ([NightTrack.lean](../../proofs/NightTrack.lean)). The [prices of every rule](../travel/night_formal.md) are in Lean too."
* After "The strategies work simultaneously for every such price list." add "Lean has this for whole-number prices (`prices`, `one_key_prices`)."
* Optional, after the table of intermediate key supplies: replace "No closed formula for all intermediate key counts is established here. In particular, the table does not determine the growth rate for two keys." by "No closed formula for all intermediate key counts is established here. A recursion for every number of keys is in [night_formal.md](../travel/night_formal.md#prices), and it gives every number in this table." (Checked for all entries of the table with `bill` in NightLine.lean.)

Row 3 of "Good next candidates" in `taken.md` is done.

5. Errors and gaps in the note: none found. The Lean proof is shorter than the written one. It takes the exact price for every price list from `keys_exact` in NightLine.lean and charges one signal only, which gives the bound for this signal. Charging all signals equally gives the total, and equal totals force equality for every signal. The note shows in addition that the first click on the last signal parks signals n, n-2, n-4, ... at once. This sentence is not in Lean and is not needed there.
