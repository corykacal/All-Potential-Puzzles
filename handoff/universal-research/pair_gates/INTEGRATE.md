# How to merge the pair_gates folder

Files to copy. Nothing existing is replaced.

* `research/two_fit.md`, `research/or_bars.md`, `research/hidden_two_thirds.md`, `research/idle_loop.md`, `research/three_positions.md`
* `lab/pair_gates.py` (constructor, standard library) and `lab/test_pair_gates.py` (checker, standard library, about 6 seconds)

There is no Lean file from this folder.

## (a) Rows for research/families.csv

~~~csv
two_fit,Two fit and three never do,two_fit.md,Nothing smaller works,motion,three straight bars with two or three positions,move one bar by one position,on or off part of each track,allow every setting except all off,total positions and studs,proof,eight positions and three studs are least among all three-bar machines without hidden bars,rigid bars on separate tracks with unit steps and nothing built,crossbar contact_cube
plain_switches,Two hidden bars for three plain switches,two_fit.md,Plain switches need two hidden bars,motion,three two-position switches and hidden bars,move one bar by one position,switch settings,allow every setting except all off,number of hidden bars,proof,one hidden straight bar never suffices and two bars or one three-angle cam do,hidden travel is unrestricted and switches have exactly two positions,two_fit cam_bank
three_switch_kit,Every rule on three switches,two_fit.md,One kit serves all 256 sets,motion,three bars with one plus one and two plus two and two plus two positions,move one bar by one position,on or off part of each track,realize every set of allowed settings,total positions,census,all 256 rules have exact machines and least totals are 6 7 8 or 10,complete enumeration up to eight positions and a proof for the ten,two_fit never_alike
never_alike,Never all three alike,two_fit.md,Never all three alike,motion,three straight bars,move one bar by one position,on or off part of each track,forbid all on and all off,total positions and studs,proof,at least six studs and ten positions are needed and both are attained,no hidden bar and unit steps,two_fit three_switch_kit
four_switch_kit,Every rule on four switches,two_fit.md,Four equal bars for four switches,motion,four bars with two off and two on positions,move one bar by one position,on or off part of each track,realize every set of allowed settings,total positions,census,all 65536 rules in 402 classes have exact machines without hidden bars,stored windows were found by a solver and are checked directly,three_switch_kit or_limits
arrow_chain,Arrow chain,or_bars.md,The arrow chain,motion,bars with at most four positions,move one bar by one position,on or off part of each track,allow every setting except all off,total positions and studs,proof,any number k of bars works with 4k-4 positions and 2k-3 studs between near neighbors,straight separate tracks and nothing built,two_fit
or_limits,Least travel for at least one of k,or_bars.md,How many positions are needed,motion,k bars without hidden parts,move one bar by one position,on or off part of each track,allow every setting except all off,off positions,census,least off totals for two to seven bars are 2 5 8 11 14 16 and three positions per bar suffice exactly up to four bars,values for five or more bars rest on a complete finite search,arrow_chain two_fit
hidden_two_thirds,Two hidden bars for every three switches,hidden_two_thirds.md,Fewer hidden bars never work,motion,k two-position switches and hidden straight bars,move one bar by one position,switch settings,allow every setting except all off,number of hidden bars,proof,the least number is two thirds of k rounded up for every k at least three,switches have exactly two positions and hidden tracks are straight,plain_switches arrow_chain
idle_loop,The loop that changes nothing,idle_loop.md,Three regions that meet in pairs,motion,parts on intervals circles or finite graphs with pairwise rules,step or move continuously,visible switch settings,avoid loops the switches do not show,homotopy classes of plays,proof,forbidding exactly one of eight settings of three switches forces a play that cannot be shrunk,exact realization and one coordinate per part,guide_limit cam_phase triangle_plate face_selector_loops
idle_small,Small rules without idle loops,idle_loop.md,Every other small rule avoids it,motion,stored machines for three and four switches,move one bar by one position,visible switch settings,reading map is a homotopy equivalence,number of independent loops,census,21 of 22 classes on three switches and 331 of 402 on four have machines without idle loops,the question is open for five or more switches,idle_loop three_switch_kit four_switch_kit
cam_rail,Cam Bank with four straight bars,idle_loop.md,The Cam Bank without cams,motion,one five-position bar and three two-position bars,move one bar by one position,four switch settings,reach 1100 from 0000,steps,census,twelve poses and nine studs and a unique nine-step play with six switch changes,fewest positions are eleven by a solver and no layout is given,cam_bank idle_loop
greedy_bars,Two positions are easy,three_positions.md,"Two positions, greedy play",motion,any number of two-position bars with arbitrary pair rules,move one bar,bar positions,reach a given pose,number of moves,proof,every helpful legal move is safe and each bar moves at most once,two positions on every bar,two_fit
any_rule_bars,Every rule on any number of switches,three_positions.md,Every rule on any number of switches,motion,two-position switches and hidden bars,move one bar by one position,switch settings,realize any set of allowed settings,hidden bars per clause,proof,two thirds of its width rounded up hidden bars for each clause of width at least three,the number of clauses can be exponential in the number of switches,hidden_two_thirds crossbar
three_position_hard,Three positions per bar are hard,three_positions.md,Three positions are hard,motion,bars with at most three positions and listed studs,move one bar by one position,all bar positions,reach a given pose,unbounded play length,proof,reachability is PSPACE-complete with at most four contacts per bar and a planar contact graph,hardness of constraint logic is cited and the bars are not laid out in space,greedy_bars any_rule_bars
~~~

## (b) Lines for the topic table of research/README.md

Suggested place: after the rows for Crossbar 78 and Cam Bank.

~~~
| Can rigid parts that collide only in pairs forbid a three-way combination? | [Two fit, three never do](two_fit.md) · [Windows for any rule](../lab/pair_gates.py) |
| Can a whole row of bars forbid only "all off" without a hidden part? | [Arrows that cannot all be wrong](or_bars.md) · [Checker](../lab/test_pair_gates.py) |
| How many hidden bars do plain switches need? | [Two hidden bars for every three switches](hidden_two_thirds.md) |
| When does a mechanism have a loop that its switches do not show? | [The loop that changes nothing](idle_loop.md) |
| How much travel makes sliding bars hard? | [Three positions per bar can be hard, corner contacts stay easy](three_positions.md) |
~~~

## (c) Row for research/background/experiments.md

Suggested place: the table under "Which solution spaces can a moving piece have?".

~~~
| Can three sliding counters forbid one three-way combination although any two still fit? | [The three-bar lock](two_fit.md) has eleven poses. Its [idle loop](idle_loop.md) cannot be removed. [Four straight bars](idle_loop.md#the-cam-bank-without-cams) replay the Cam Bank with a unique nine-step play. | [Rebuild all poses from the studs](../lab/test_pair_gates.py) <!-- claims two_fit three_switch_kit four_switch_kit or_limits idle_loop idle_small cam_rail --> |
~~~

## (d) Open questions

No existing row is settled or narrowed. New rows for the table under "Extremal constructions" in research/open_questions.md:

~~~
| [Travel needed for "at least one of k"](or_bars.md) | Without hidden bars the least numbers of off positions for 2 to 7 bars are 2, 5, 8, 11, 14, 16. In general they lie between 2k + 2 and 3k − 4 for k ≥ 6. | Find the limit of the ratio to k. First decide whether eight bars can do with 18 off positions, and whether seven bars can do with ten studs. |
| [n bars for every rule on n switches](two_fit.md) | Three bars realize all 256 rules on three switches and four bars all 65,536 rules on four. Hidden bars settle every n. | Is there a rule on five switches that no five bars realize, whatever their travel? |
| [Rules without idle loops](idle_loop.md) | A corner with seven of eight settings forces an idle loop. All other rules on three and four switches have a machine without one. | At five switches look for a rule without such a corner whose setting complex has a fundamental group that does not embed in a right-angled Artin group. |
| [Hidden bars with three positions](hidden_two_thirds.md) | Plain switches need exactly two thirds of k hidden bars, rounded up, when hidden bars may have six positions. | What is the least number when every hidden bar has at most three positions? |
~~~

## (e) Lean

No Lean file comes from this folder. The finite parts are being formalized in `/home/user/swarm/lean_gates`. The following statements are short enough for core Lean and not in that folder when this was written: the arrow chain for every k (`or_bars.md`), the elimination of a hidden bar with two positions (`or_bars.md`), and the majority argument for two-position bars (`three_positions.md`).

## (f) Corrections to existing notes

No error was found in the notes that were read (cam_bank, face_mechanism, guide_limit, universal, crossbar, crossbar_retract, triangle_selector, face_selector, interface_prior, reconfiguration). Two optional pointers follow.

In `research/puzzles/cam_bank.md`, at the end of the note, one could add:

> The same nine settings need no cam. [Four straight bars](idle_loop.md#the-cam-bank-without-cams) with eleven positions have a unique nine-step play. The idle turn of a shaft with three conditions cannot be avoided by any other exact mechanism whose parts have one coordinate each, see [the loop that changes nothing](idle_loop.md).

In `research/universal/triangle_selector.md`, at the end of the note, one could add:

> A part with two coordinates is necessary here. Parts with one coordinate each always leave [a loop that changes nothing](idle_loop.md) when exactly one of the eight settings of three switches is forbidden.
