# Every rule on n switches with n bars

**For every n ≥ 2 and every set of allowed settings of n switches there is an exact machine of n straight bars, all visible, one cut per track, contacts only in pairs, and at most 3n²·2ⁿ positions per track.** Status: **Lean-accepted**, theorem `every_rule_bars` in [EveryRuleBars.lean](../proofs/EveryRuleBars.lean), which needs `PairGates`. It rests on propext, Classical.choice and Quot.sound only. This answers the open row "n bars for every rule on n switches": no rule on five switches, or on any number, needs a hidden bar. No earlier result was found in a short search.

## Construction for n ≥ 4

A place of a bar names a setting s (its block) and a mode m < 3n². Mode 3(ni + k) + 1 means "switch i, bar k may run" when s and s with switch i changed are both allowed. Two places fit in two cases.

* *Same.* The settings are equal, or they are the two ends of edge i and both modes lie in segment i. The modes differ by at most 1.
* *Free.* One place calls the other bar, which then stands anywhere between its two blocks that belong to the edge.

Lemma `one_runner` needs four bars: in a legal pose at most one bar disagrees with the others. Every pose then leads to the rest pose of its setting without a visible change. Three switches use the stored windows of `lab/pair_gates.py`, checked in Lean. Two switches need plain studs only. The same contacts fail for three bars (computed), because three bars can call each other in a ring.

## Checks

* `lab/test_every_rule_bars.py` lists all poses for four bars and some rules. It passed in 36 seconds.
* A second construction with tracks of 2n² places per setting was tested by a separate program on all 401 nonempty classes of rules on four switches. All are exact (**computed**, output in `raw/two_fit_b/all4.out`). It lets one bar move while all others point to it.

## Partial work: shorter tracks

Counting shows that tracks of about 2^(n/2)/n positions are needed. **Draft:** two teams of at least three bars, each bar naming only the switches of its own team, should give at most 12n²·2^⌈n/2⌉ positions for n ≥ 6.

* A block consists of segments i = 0..n−1. Each has a zone Z that calls "bar k may move inside its own block", then a zone E_i that calls "bar k may run between blocks a and a with switch i changed". All copies of Z count as the same modes.
* Bars of different teams fit if their modes are near and the joint setting is allowed, in E_i also with switch i changed. A call from the other team frees k without condition.
* "End of Z" may be near "start of E_i" only inside the same segment.
* A program listed all poses for six switches in teams of three, one to three segments, up to 4.7 million poses. All were exact (**computed**, `raw/two_fit/t2.cpp`). Teams of two fail.
* `raw/two_fit/lean/EveryRuleTeams.lean` is an unfinished proof. Lean stops at line 341, in an `omega` step.

## Next

Write `research/bars/every_rule_bars.md`, which the Lean file cites. Then finish EveryRuleTeams from line 341.
