# Progress: n bars for every rule on n switches

SETTLED, positive. For every n >= 2 and every rule on n switches there is an exact machine of n visible bars, one cut per track,
no hidden bar, at most 3 n^2 2^n positions per track. Lean accepted it: proofs/EveryRuleBars.lean, theorem every_rule_bars
(axioms propext, Classical.choice, Quot.sound). So no obstruction exists; do not search for one.

Construction for n >= 4. A place names a setting s (block) and a mode m < 3n^2. Mode 3(ni+k)+1 is "switch i, bar k may run", when s and
s^i (s with switch i changed) are both allowed. Two places fit if (same) settings equal, or both ends of edge i in segment i, and modes
differ by at most 1; or (free) one of them calls the other bar, which then stands anywhere between its blocks of s and s^i.
Lemma one_runner (needs 4 bars): at most one bar disagrees with the others. Three switches: stored windows of lab/pair_gates.py, checked in Lean.
Two switches: plain studs. The same contacts fail for three bars (computed).
Computed besides: lab/test_every_rule_bars.py lists all poses for n = 4 and some rules.

To do: note research/bars/every_rule_bars.md, filing/two_fit.md. Follow-up: travel between about 2^(n/2)/n (count) and 3n^2 2^n; idea with two
teams of bars, one naming the first half of the switches, the other the second half.

Follow-up under test (draft): two teams X, Y of at least 3 bars. A bar names only the settings of its own team's switches (2^(n/2) blocks).
Block of a bar = segments i = 0..n-1, each segment = zone Z (calls "k may hop anywhere inside its own block", k = all bars; all copies of Z count as
the same modes) followed by zone E_i (calls "k may run between blocks a and a^i", k in the team of switch i). Bars of different teams fit if their modes
are near and the joint setting is allowed, and in E_i also the joint setting with i changed. A call from the other team frees k without condition.
Aim: n bars, tracks at most 6 n^2 2^(ceil(n/2)), which matches the counting bound 2^(n/2)/n up to a polynomial factor.
Result of the test (C++ enumeration of all poses, 6 switches, teams 3+3, one to three segments, up to 4.7 million poses): exact in every case once
"end of zone Z" is near "start of zone E_i" only inside the same segment. Teams of two fail. Next: written proof and Lean (EveryRuleTeams.lean).
