-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The rule on seven switches for machines of straight bars.

Prepend `PairGates.lean`, `PairSwitches.lean`, `StepGraphs.lean`, `CurvatureRule.lean`,
`Unwind.lean`, `UnwindBars.lean`, `IdleLoop.lean`, `IdleLoopBars.lean` and `DoubleCrossing.lean`, in
this order.

* `bars_hide`: if straight bars with rules between pairs realize the rule on seven switches of
  `DoubleCrossing.lean` exactly, in the sense of `PairGates.lean`, then some closed play cannot be
  shrunk to waiting although the settings that it shows can.
* `bars_exist`: finitely many bars with rules between pairs realize this rule exactly. So the
  statement is not empty.

See research/universal/curvature_rule.md.
-/

namespace DoubleCrossingBars

open UnwindBars IdleLoopBars DoubleCrossing

/-- Every exact machine of straight bars for the rule on seven switches hides a loop. -/
theorem bars_hide {I : Type} {N : PairGates.Machine I} {d : PairGates.View (Fin 7) I}
    (h : PairGates.Realizes N d Seven) : Hides (track N) (panel d) Seven := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  exact bridge_hides d.apart (exact_of_realizes h)

/-- Finitely many straight bars realize the rule on seven switches exactly, and they hide a loop.
The bars in the list are the hidden ones. Each switch is one more bar with two positions. -/
theorem bars_exist : ∃ (H : Type) (n : Nat) (bars : List H) (G : PairGates.Gate (Fin 7) H),
    PairGates.Count H n bars ∧ PairGates.Realizes G.machine (PairGates.front (Fin 7) H) Seven ∧
      Hides (track G.machine) (panel (PairGates.front (Fin 7) H)) Seven := by
  obtain ⟨H, n, bars, G, c, s⟩ := PairGates.every_rule [0, 1, 2, 3, 4, 5, 6]
    (fun v : Fin 7 => by revert v; decide) Seven
  exact ⟨H, n, bars, G, c, s.realizes, bars_hide s.realizes⟩

end DoubleCrossingBars
