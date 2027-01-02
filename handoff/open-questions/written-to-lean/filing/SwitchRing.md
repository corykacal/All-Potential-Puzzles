# SwitchRing.lean

1. Accepted by Lean 4.12.0. 0 sorry. Axioms: propext, Classical.choice, Quot.sound. About 20 seconds. Imports PairGates and StepGraphs.

2. Row for `index/lean.csv`

```csv
SwitchRing,halfway_legal halfway_cubes halfway_connected ring_surface ring_orientation ring_numbers each_twice each_twice_same turns_never deforms_iff play_test five_switches,"Bars with three places that are halfway together only when joined have the cliques as legal cells and connected poses, a ring of n >= 4 is a closed connected oriented surface of squares with 2^(n-2)(4+3n) poses and genus number 1+(n-4)2^(n-3), and a play that flips every bar exactly twice can be shrunk exactly when no two unjoined bars take turns",PairGates StepGraphs,M word example
```

3. Entries for `index/theorems.md`

Lean covers a part of `halfway_rule` and the first sentence of `each_twice`, so both keep their status (`written` in the repository, `reviewed` if the second reading in handoff/puzzle-motion-3/manifold_bars_review is merged first). The part that Lean covers gets its own entry `switch_ring`.

New:

```
### switch_ring
- status: lean
- where: proofs/SwitchRing.lean `halfway_cubes` `halfway_connected` `ring_surface` `ring_numbers` `each_twice` `play_test`; research/universal/manifold_bars.md
- says: Bars have places 0, 1, 2, and two bars that are not joined in a graph are never both at 1. For every finite graph the legal cells are the cells of the cubes over cliques, and all legal poses are connected. For a ring of n >= 4 bars they form a closed connected oriented surface of unit squares with 2^(n-2)(4+3n) poses, n 2^(n+1) edges and n 2^n squares, so V-E+F = 2^(n-2)(4-n) and the genus is 1+(n-4)2^(n-3). For every graph, a play that flips each of its bars exactly twice can be deformed into doing nothing exactly when no two bars that are not joined take turns, and then exchanges of joined neighbors and cancellations alone empty it.
- limits: Combinatorial. Surface means two squares at every edge, one cycle around every pose and squares turned the same way. Genus is read from V-E+F. The topological space, the classification of surfaces and plays with more flips per bar are not in Lean.
- for: M word example
```

Changed:

```
### halfway_rule
- status: written
- where: research/universal/manifold_bars.md; lab/manifold_bars.py `graph_machine` `hochster`; proofs/SwitchRing.lean `halfway_cubes` `halfway_connected` `ring_surface` `ring_numbers` `deforms_iff`
- says: Three-position bars in which two bars that are not joined in a graph are never both halfway have as pose space the real moment-angle complex of the clique complex. Closed plays are the commutator subgroup of the right-angled Coxeter group. A ring of n bars is a closed surface of genus 1+(n-4)2^(n-3). Twelve bars on the faces of a dodecahedron give a closed hyperbolic three-manifold of 4096 right-angled dodecahedra with 69632 poses and Betti numbers 1, 935, 935, 1.
- limits: Known mathematics read as a machine. For a homology sphere that is not a sphere the pose space is only homotopy equivalent to a closed manifold. Lean covers the cubes over cliques, connectedness, the ring of n bars as a combinatorial surface with its counts, and that deforming plays is the same as exchanging flips of joined bars and cancelling or inserting equal flips. The commutator subgroup, homology, higher dimensions and the dodecahedron are written proofs.
- for: M example
- needs: coxeter_complexes switch_ring

### each_twice
- status: written
- where: research/universal/manifold_bars.md; lab/manifold_bars.py `reduce_play`; proofs/SwitchRing.lean `each_twice` `each_twice_same` `turns_never` `play_test`
- says: Under the halfway rule a play that flips every bar exactly twice can be shrunk exactly when no two bars that are not joined take turns. In general a play can be shrunk exactly when exchanges of joined bars and cancellations empty it.
- limits: Lean covers the first sentence for every graph, and the second one for plays that flip each bar exactly twice. The second sentence for all plays rests on the theorem of Tits.
- for: word example
- needs: halfway_rule switch_ring
```

4. Sentences of `research/universal/manifold_bars.md` to change

* The note has no line that says it has no Lean proof. In "Limits and open points" replace "The theorems are written proofs without a second reading." by "Lean checks part (a) of Theorem 1, the ring of n bars as a combinatorial surface with its counts, and the test for plays that flip every bar twice ([SwitchRing.lean](../../proofs/SwitchRing.lean)). The other theorems are written proofs without a second reading." If the repaired copy is used, which no longer has this sentence, put the first of these two sentences at the start of that section.
* After "so its genus is $1+(n-4)2^{n-3}$. There are $2^{n-2}(4+3n)$ poses." add "Lean checks the counts, the two squares at every edge, the single cycle around every pose and an explicit orientation: at a corner of a square count the bars that rest at the upper end or stand at the upper end of their free step. If the count is even leave along the first of the two neighboring bars, otherwise along the second."
* In "The test for plays", after "and we continue with the other bars." add "Lean has this test, also for deformations of the plays themselves (`play_test`)."

5. Errors and gaps in the note

* Part (a) of the proof of Theorem 1 says "From any pose move the halfway bars to 0 and then bring the other bars to 0 one at a time." There 0 is the halfway place, since the places were renamed -1, 0, 1. Read literally this brings all bars halfway, which is illegal unless all bars are joined. The bars must go to the end -1. The repaired copy in handoff/puzzle-motion-3/manifold_bars_review already says so.
* Nothing else. Taking the first flip that repeats an earlier one works as well as the closest pair in the test for plays, and it is what the Lean proof does.
