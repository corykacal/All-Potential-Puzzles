# How to merge idle_loop_lean

New files: `proofs/IdleLoop.lean`, `proofs/IdleLoopBars.lean`, `research/idle_loop_lean.md` (place it at `research/bars/idle_loop_lean.md`, its links assume that). The folder `scratch/` is not meant for the repository.

`IdleLoop.lean` needs `Unwind.lean` in front of it. `IdleLoopBars.lean` needs `PairGates.lean`, `StepGraphs.lean`, `Unwind.lean`, `UnwindBars.lean`, `IdleLoop.lean` in this order. The note links to `research/universal/unwind.md`, which comes with the unwind folder.

## (a) index/theorems.md

Replace the entry `idle_loop` by

### idle_loop
- status: lean
- where: proofs/IdleLoop.lean `idle_loop` `tour_resists` `three_switches` `idle_loop_lasts`; proofs/IdleLoopBars.lean `bars_idle` `some_idle`; research/bars/idle_loop_lean.md; research/bars/idle_loop.md
- says: Let parts with one coordinate each, on tracks of any shape and with rules on one or two parts, realize a rule on switches exactly. If the rule, with all other switches held fixed, forbids exactly one of the eight settings of three switches, then a closed play around the six settings next to the forbidden one cannot be shrunk to waiting, although the settings it shows can be. No number of rounds of it can be shrunk either.
- limits: Lean covers motion in whole steps. The version for continuous motion on graphs is a written proof in research/bars/idle_loop.md. Other rules may force such a loop as well.
- for: M limit
- needs: unwind

Add after it

### three_regions
- status: lean
- where: proofs/IdleLoop.lean `meet` `three_regions`; research/bars/idle_loop_lean.md
- says: In a machine with rules on one or two parts let a closed play consist of three pieces, each inside a region that prescribes places for single parts. If the play can be shrunk to waiting, some legal pose lies in all three regions.
- limits: One part moves at a time in whole steps.
- for: M limit
- needs: unwind

### interlaced_steps
- status: lean
- where: proofs/IdleLoop.lean `interlaced` `once_needed`; research/bars/idle_loop_lean.md
- says: In a machine with rules on one or two parts let a closed play make three steps and later undo them in the same order, and let it cross their gaps at no other moment. If the play can be shrunk to waiting, some legal pose allows the three steps in every order.
- limits: Without the condition on the gaps this is false, already for three parts of which at most one may be up.
- for: M limit
- needs: three_regions

## (b) index/lean.csv

```csv
IdleLoop,idle_loop three_switches tour_resists idle_loop_lasts three_regions interlaced once_needed,Parts on any tracks with rules on one or two parts that show exactly seven of the eight settings of three switches have a closed play that cannot be shrunk although the settings it shows can be; three pieces of a shrinkable closed play in three regions force a common pose,Unwind,M limit
IdleLoopBars,bars_idle some_idle lock_idle relay_idle,The idle loop for every exact machine of straight bars in the sense of PairGates and for every machine for at least one of three or more switches is on,PairGates StepGraphs Unwind UnwindBars IdleLoop,M limit
```

## (c) research/families.csv

In the row `idle_loop` change the evidence from `proof` to `lean` and add `idle_loop_lean` to the related entries. New row:

```csv
idle_loop_lean,Seven settings always leave a loop,bars/idle_loop_lean.md,Three steps and a cube,motion,parts on tracks of any shape with rules on one or two parts,move one part across one gap,visible switch settings,cut a closed play into three regions or find a pose for three interlaced steps,homotopy classes of plays,lean,three pieces of a shrinkable closed play in three regions have a common pose and three interlaced steps whose gaps are crossed only then fit together at one pose,whole steps and each of the three gaps crossed exactly twice,idle_loop unwind two_fit
```

## (d) index/known.md

### raag_divisors
- source: Esyp, Kazachkov, Remeslennikov, Divisibility theory and complexity of algorithms for free partially commutative groups, arXiv math/0512401, Section 3.3
- gives: Any two elements of a right-angled Artin group have a greatest common divisor. It consists of the letters that cancel in the product of the inverse of the first and the second.
- leaves open: Nothing about legal poses or plays. `IdleLoop.lean` proves the decomposition for plays from scratch (`meet`).

### helly_cubes
- source: Hagen, Large facing tuples and a strengthened sector lemma, arXiv 2005.09536, Remark 2.4
- gives: Convex subcomplexes of a CAT(0) cube complex that meet in pairs have a common vertex, and hyperplanes that cross in pairs cross in one cube.
- leaves open: The step from machines to these complexes. `three_regions` and `interlaced` replace both facts for plays.

## (e) research/README.md

Change the row "When does a mechanism have a loop that its switches do not show?" to

| When does a mechanism have a loop that its switches do not show? | [The loop that changes nothing](bars/idle_loop.md) · [Seven settings always leave a loop](bars/idle_loop_lean.md) · [Lean](../proofs/IdleLoop.lean) |

## (f) research/open_questions.md

* Row "Finite steps that Lean does not cover": delete "the [idle loop](bars/idle_loop.md)," from the list of steps that are short enough for the next ones. It is done.
* Row "Rules without idle loops": in the second column write "A corner with seven of eight settings forces an idle loop (`idle_loop`, checked in Lean)." The rest stays.

## (g) index/dead_ends.md

In `no_idle_loops_by_pairs` change `where` to: proofs/IdleLoop.lean `idle_loop`; research/bars/idle_loop.md; research/bars/idle_loop_lean.md

New entry:

### any_interlaced_pairs
- tried: Conclude from three pairs of opposite steps that interlace in a shrinkable closed play that the three steps fit together at one pose.
- why: A gap may be crossed more than twice, and then the chosen steps need not be the ones that cancel. Three parts of which at most one may be up go up and down in turn, twice. The play shrinks and no pose has two parts up.
- where: proofs/IdleLoop.lean `once_needed`; research/bars/idle_loop_lean.md
- instead: Ask that each of the three gaps is crossed exactly twice, as in interlaced_steps, or use three_regions.
- for: M

## Changes to research/bars/idle_loop.md

After the first paragraph insert:

> For plays in whole steps the theorem is checked in Lean, for parts on tracks of any shape and any number of switches ([IdleLoop.lean](../../proofs/IdleLoop.lean)). [Seven settings always leave a loop](idle_loop_lean.md) gives that proof in words. It uses no geometry.

In "Evidence and scope" replace "The lemma and both theorems are proved here from the cited results on nonpositive curvature." by "The lemma and the first theorem are checked in Lean for plays in whole steps, by an argument about lists of steps. The proofs here, and the theorem on continuous motion, use the cited results on nonpositive curvature."
