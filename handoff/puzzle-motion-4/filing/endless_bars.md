# How to merge endless_bars

New files: `research/bars/endless_bars.md`, `lab/endless_bars.py`, `lab/test_endless_bars.py`, `proofs/EndlessBars.lean`. The folder `scratch/` is not meant for the library. The links of the note are written for the place `research/bars/`. `EndlessBars.lean` stands alone.

## (a) Entries for index/theorems.md

Suggested heading: `## Endless bars`

```text
### endless_dial
- status: lean
- where: proofs/EndlessBars.lean `machine_iff` `reach_iff` `stop_iff` `meet`; research/bars/endless_bars.md; lab/endless_bars.py `dial_machine`
- says: Every counter program runs on one dial with finitely many places and one endless bar per counter, where every rule concerns the dial and one bar. Two configurations can be reached from each other exactly when computation steps forward and backward join them, and a stopped one exactly when the run stops there. With two counters Minsky's theorem gives one fixed machine and goal for which no method decides from which poses the goal can be reached.
- limits: The track of the dial is a graph with branches. Minsky's theorem is cited and not in Lean. The lengths (7 steps for a change, 2 for a test) and the version with a star as the track are written, not in Lean.
- for: M limit

### four_straight_bars
- status: written
- where: research/bars/endless_bars.md; lab/endless_bars.py `FourBars`
- says: Two short and two endless straight bars with rules on pairs follow any two-counter program, and the endless bars never touch. So reachability is undecidable for a fixed machine of four straight bars and a fixed goal. If one of the four contacts between a short and an endless bar is missing, it is decidable.
- limits: Uses Minsky's theorem. Compared with the program on 50 random small programs with counters cut off. No short list of places is given. The case in which only the two short bars do not touch is open. Not read a second time by someone else.
- for: M limit
- needs: endless_dial straight_middle one_endless_bar

### straight_middle
- status: written
- where: research/bars/endless_bars.md; lab/endless_bars.py `window`
- says: If a straight bar stands between groups of parts that do not touch each other, reachability needs only one search in each group together with this bar, at most once for each of its places. The cost is a sum and not a product over the groups. If each group has at most one endless bar with an end, reachability is decidable.
- limits: The middle bar has to be straight. With a branch point with many arms it fails for endless bars (endless_dial). A ring is open. It says nothing about the length of a play. Not read a second time by someone else.
- for: M limit
- needs: one_endless_bar

### one_endless_bar
- status: written
- where: research/bars/endless_bars.md; lab/endless_bars.py `one_bar_height` `periodic_group`
- says: With short parts that have m poses in all and one endless bar whose rules repeat with period P from some place on, a play between poses with the bar at most at X (X beyond that place) never needs the bar above X+(m-1)P nor as many as m(X+(m-1)P+1) steps. Reachability stays decidable with any number of further bars whose rules repeat everywhere. With such bars alone it is a system of linear equations over the whole numbers.
- limits: No explicit bound on the length when further bars are added. Not read a second time by someone else.
- for: M limit bound

### endless_loops
- status: written
- where: research/bars/endless_bars.md
- says: For a fixed dial with two endless bars and a computable list of start poses the group of closed plays is trivial or free of infinite rank, and no method decides which. Yet for every single closed play unwind decides whether it can be shrunk.
- limits: Uses Minsky's theorem.
- for: M limit
- needs: endless_dial unwind
```

## (b) Row for index/lean.csv

```csv
EndlessBars,machine_iff reach_iff stop_iff meet,A dial with finitely many places and one endless bar per counter with rules only between the dial and one bar follows every counter program: poses of configurations reach each other exactly when computation steps forward and backward join them and a stopped one exactly when the run stops there,,M limit
```

## (c) Rows for research/families.csv

```csv
endless_dial,Endless bars that compute,bars/endless_bars.md,One dial with branches and two endless bars,control,one dial and two endless bars,move one part one place,all positions,reach one pose,moves,lean,every two-counter program runs on a dial with two endless bars so reachability is undecidable for a fixed machine,Minsky's theorem is cited and the dial has a branched track,unwind
four_straight_bars,Four straight bars that compute,bars/endless_bars.md,Four straight bars,control,two short and two endless straight bars,move one bar one place,all positions,reach one pose,moves,proof,reachability is undecidable although the endless bars never touch,no short list of places is given,endless_dial
straight_middle,A straight bar between groups of parts,bars/endless_bars.md,One straight bar in the middle is always easy,control,groups of parts that touch only one straight bar,move one part one place,all positions,reach one pose,operations,proof,reachability costs a sum and not a product over the groups,the middle bar must be straight and no bound on plays is given,endless_dial
one_endless_bar,One endless bar is decidable,bars/endless_bars.md,One bar with an end,control,finite parts and one endless bar,move one part one place,all positions,reach one pose,moves,proof,a play never needs the bar higher than the number of other poses less one times the period above the two ends,bars that repeat everywhere may be added but then no explicit bound is given,endless_dial
endless_loops,Loops of machines with endless bars,bars/endless_bars.md,trivial or it is a free group,control,a dial and two endless bars,closed plays,all positions,find a loop that cannot be shrunk,none,proof,no method decides whether the group of closed plays is trivial while each single play can be judged,uses Minsky's theorem,endless_dial unwind
```

## (d) Entries for index/known.md

Under "How hard puzzles are for a computer".

```text
### two_counters
- cite: Minsky, Computation: finite and infinite machines, 1967, Sections 11 and 14; Dudenhefner, Certified decision procedures for two-counter machines, FSCD 2022, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.16
- says: Two counters with the instructions add one and test or take one compute everything, so stopping is undecidable. The second paper shows that a slightly poorer set of instructions has a decidable stopping problem.
- gives: The source of undecidability for endless bars. Check that both outcomes of a test name their next state.
- for: M limit
- where: research/bars/endless_bars.md
- read: Minsky through the second paper, the second paper in parts

### reversible_counters
- cite: Morita, Universality of a reversible two-counter machine, Theoretical Computer Science 168, 1996, 303-320, https://ftp.math.utah.edu/pub/tex/bib/idx/tcs1995/168/2/303-320.html
- says: Two counters stay universal if every configuration also has at most one previous one.
- gives: Not needed for reachability with steps that can be undone, since joined configurations of any deterministic program have runs that meet (`stop_iff` of EndlessBars.lean).
- for: limit
- where: research/bars/endless_bars.md
- read: secondary

### one_counter_paths
- cite: Chistikov, Czerwinski, Hofman, Pilipczuk, Wehar, Shortest paths in one-counter systems, https://arxiv.org/abs/1510.05460
- says: With n states and one counter with tests for zero a shortest path between configurations has at most 14n^2 + n max(c, c') steps (Theorem 2.2), also if steps cannot be undone.
- gives: Decidability and a bound for one endless bar with one-way moves. For moves that can be undone one_endless_bar has a short proof and a smaller power of the period.
- for: M bound
- where: research/bars/endless_bars.md
- read: theorem statements

### mountain_climbers
- cite: Homma 1952; Whittaker, A mountain-climbing problem, 1966; https://en.wikipedia.org/wiki/Mountain_climbing_problem
- says: Two climbers on two sides of a range with finitely many peaks can reach the top while always at the same height. The proof counts neighbours of pairs of points.
- gives: The key step of straight_middle.
- for: M
- where: research/bars/endless_bars.md
- read: secondary
```

## (e) Line for the topic table of research/README.md

```text
| What changes if a bar of a puzzle never ends? | [Bars that never end](bars/endless_bars.md) · [Checker](../lab/test_endless_bars.py) · [Lean](../proofs/EndlessBars.lean) |
```

## (f) Rows for research/open_questions.md

```text
| [Two endless bars on a ring](bars/endless_bars.md) | Endless bars that touch only one short part can compute if its track is a star with many arms (`endless_dial`) and never if it is straight (`straight_middle`). | (M limit) Decide the ring and the star with three arms. For the ring, unroll it to an endless straight middle bar and bound how far the range of `straight_middle` has to grow. |
| [Two short bars that do not touch](bars/endless_bars.md) | Two short and two endless straight bars compute (`four_straight_bars`). Each of the four contacts between a short and an endless bar is needed. | (M limit) Decide whether the contact between the two short bars is needed too. |
| [Endless bars that touch each other](bars/endless_bars.md) | The border of two endless bars is proved for bars that do not touch each other, or whose rules repeat everywhere. | (M limit) Treat contacts that depend on the difference of two places. Begin with two bars that repeat everywhere apart from such a contact, where the difference acts as one bar with a special spot. |
| [Length of plays around a straight middle bar](bars/endless_bars.md) | Reachability is easy when one straight bar separates all others (`straight_middle`). | (M bound) Bound the shortest play for k bars of length L, or find a family in which it grows like a power of L with exponent k. |
```

## (g) Entries for index/dead_ends.md

```text
### counting_on_straight_dial
- tried: Let two endless bars compute with a single short straight bar as the dial.
- why: Whatever the contacts are, each bar can be judged alone with the dial, since walks of equal height can be climbed together.
- where: research/bars/endless_bars.md
- instead: A dial on a star with many arms (endless_dial) or a second short bar (four_straight_bars).
- for: M limit

### reversible_program_needed
- tried: Use only programs that can be run backward, because every step of a machine can be undone.
- why: It is not needed. In any program with at most one next configuration, joined configurations have runs that meet.
- where: proofs/EndlessBars.lean `stop_iff`
- instead: Any two-counter program.
- for: limit
```
