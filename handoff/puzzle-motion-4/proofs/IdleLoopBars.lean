-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Idle loops in machines of straight bars, for the exactness of `PairGates.lean`.

Prepend `PairGates.lean`, `StepGraphs.lean`, `Unwind.lean`, `UnwindBars.lean` and `IdleLoop.lean`.

`IdleLoop.lean` speaks about parts on any tracks. Here the result is put into the words of the files
on straight bars. Plays and deformations are lists of poses, as in `StepGraphs.lean`.

* `bars_idle`: if bars with rules between pairs realize a rule on switches exactly, and the rule
  forbids exactly one of the eight settings of some three switches while the others are held fixed,
  then some closed play of the bars cannot be shrunk to waiting.
* `some_idle`: this applies to every exact machine for "at least one switch is on" with three or more
  switches.
* `lock_idle`, `relay_idle`: the lock of three bars and all relays of `PairGates.lean` are examples.

See research/bars/idle_loop.md.
-/

namespace IdleLoopBars

open Unwind UnwindBars

variable {I V : Type} {N : PairGates.Machine I} {d : PairGates.View V I} {A : (V → Bool) → Prop}
variable {p q : I → Nat}

/-- The visible bars as switches on the machine with tracks. -/
def panel (d : PairGates.View V I) : IdleLoop.Panel V I Nat := ⟨d.bar, d.on⟩

theorem drift_shows (h : PairGates.Drift (N.play d) p q) :
    N.Legal p → ∃ w, IdleLoop.Shows (track N) (panel d) p w [] q := by
  induction h with
  | stop p => exact fun l => ⟨[], .stop (legal_iff.2 l)⟩
  | step h _ ih =>
    intro l
    obtain ⟨_, lq, ⟨i, s⟩, e⟩ := h
    obtain ⟨a, _, s⟩ := slide_step (N := N) s
    obtain ⟨w, k⟩ := ih lq
    exact ⟨a :: w, .hidden (legal_iff.2 l) s e.symm k⟩

/-- A machine of bars that is exact in the sense of `PairGates.lean` is exact here. -/
theorem exact_of_realizes (h : PairGates.Realizes N d A) :
    IdleLoop.Exact (track N) (panel d) A where
  sound l := h.sound (legal_iff.1 l)
  shown a := by
    obtain ⟨p, l, e⟩ := h.full a
    exact ⟨p, legal_iff.2 l, e⟩
  joined lp lq e := drift_shows (h.joined (legal_iff.1 lp) (legal_iff.1 lq) e) (legal_iff.1 lp)
  flips {j s t} hs ht f := by
    obtain ⟨p, q, lp, lq, hp, hq, ev⟩ :=
      h.exits (l := j) ⟨hs, ht, f.1.symm, fun i ne => (f.2 i ne).symm⟩
    obtain ⟨a, _, st⟩ := slide_step (N := N) ev.2.2.1
    exact ⟨p, a, q, legal_iff.2 lp, st, legal_iff.2 lq, hp, hq⟩

/-- **Bars have idle loops.** Let bars with rules between pairs realize a rule exactly. With all
other switches held fixed, let the rule forbid exactly one of the eight settings of three switches.
Then some closed play of the bars cannot be shrunk to waiting. -/
theorem bars_idle (h : PairGates.Realizes N d A) {c : V → Bool} {x y z : V}
    (k : IdleLoop.Corner A c x y z) : ∃ p α, StepGraphs.Play near N.Legal p α p ∧
      ¬ StepGraphs.Homotopic near N.Legal p α [] := by
  haveI : DecidableEq V := fun _ _ => Classical.propDecidable _
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  obtain ⟨p, w, g, _, _, r⟩ := IdleLoop.idle_loop (exact_of_realizes h) k
  obtain ⟨α, t⟩ := trail_some g
  exact ⟨p, α, play_iff.2 ⟨w, t, g⟩, fun e => r ((homotopic_iff t .nil g (.stop g.first)).1 e)⟩

/-- The rule "at least one switch is on" forbids only the setting with all switches off. -/
theorem some_corner {x y z : V} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    IdleLoop.Corner (PairGates.Some (V := V)) (fun _ => false) x y z := by
  refine ⟨xy, yz, zx, fun s _ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨v, h⟩ e; rw [e] at h; cases h
  · refine Classical.byContradiction fun n => h (funext fun v => ?_)
    cases t : s v with
    | false => rfl
    | true => exact (n ⟨v, t⟩).elim

/-- Every exact machine of bars for "at least one of three or more switches is on" has an idle
loop, however many hidden bars it has and however long they are. -/
theorem some_idle (h : PairGates.Realizes N d PairGates.Some) {x y z : V} (xy : x ≠ y) (yz : y ≠ z)
    (zx : z ≠ x) : ∃ p α, StepGraphs.Play near N.Legal p α p ∧
      ¬ StepGraphs.Homotopic near N.Legal p α [] :=
  bars_idle h (some_corner xy yz zx)

/-- The lock of three bars has an idle loop. -/
theorem lock_idle : ∃ p α, StepGraphs.Play near PairGates.orThree.Legal p α p ∧
    ¬ StepGraphs.Homotopic near PairGates.orThree.Legal p α [] :=
  some_idle PairGates.orThree_exact (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)

/-- Every relay has an idle loop. -/
theorem relay_idle (m : Nat) : ∃ p α, StepGraphs.Play near (PairGates.relay m).Legal p α p ∧
    ¬ StepGraphs.Homotopic near (PairGates.relay m).Legal p α [] :=
  some_idle (PairGates.relay_exact m) (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩) (z := ⟨2, by omega⟩)
    (fun e => (show (0 : Nat) ≠ 1 by decide) (congrArg Fin.val e))
    (fun e => (show (1 : Nat) ≠ 2 by decide) (congrArg Fin.val e))
    (fun e => (show (2 : Nat) ≠ 0 by decide) (congrArg Fin.val e))

end IdleLoopBars
