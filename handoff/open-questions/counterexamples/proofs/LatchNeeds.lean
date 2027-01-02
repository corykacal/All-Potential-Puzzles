-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
What a latch needs.

`OneLatch.lean` shows that one latch is enough for every puzzle with one-way moves. That latch has a
release button, and the rods of the box decide when the button may go in. This file shows that
neither can be left out.

* `one_time`. A latch without a release goes in once and never comes out. Take a machine in which
  every step can be taken back unless it uses up one of d such latches. If it is the puzzle Z, with
  exact numbers of moves, then no way through Z has more than d one-way moves.
* `no_ring`. So a puzzle in which a one-way move lies on a way back to its start needs more such
  latches than any finite number. The smallest is the ring of three positions that turns one way.
* `free_button`. If the button may be pressed at any time, then the latch does nothing. Every play
  can be run backward with the same number of changes of the shown position.

The parts may have any shape and there may be any number of them. Nothing is said about how many
one-time latches are enough.
-/

namespace LatchNeeds

variable {S P X : Type}

/-- A play. The number counts how often the shown position changes. -/
inductive Run (step : S → S → Prop) (read : S → P) (a : S) : Nat → S → Prop
  | stay : Run step read a 0 a
  | still {k b c} : Run step read a k b → step b c → read c = read b → Run step read a k c
  | turn {k b c} : Run step read a k b → step b c → read c ≠ read b → Run step read a (k + 1) c

section run

variable {step : S → S → Prop} {read : S → P} {a b c : S} {k l : Nat}

theorem Run.trans (p : Run step read a k b) (q : Run step read b l c) :
    Run step read a (k + l) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

end run

/-! ### Latches that are used once -/

/-- Every step can be taken back, unless it uses up a latch. `used` counts the latches that are in.
No latch comes out, and there are `d` of them. -/
structure OneTime (step : S → S → Prop) (used : S → Nat) (d : Nat) : Prop where
  keeps : ∀ a b, step a b → used a ≤ used b
  back : ∀ a b, step a b → used a = used b → step b a
  most : ∀ a, used a ≤ d

/-- The machine is the puzzle `move`. The arrangements that we look at are called ready. -/
structure Plays (step : S → S → Prop) (read : S → P) (ready : S → Prop) (move : P → P → Prop) :
    Prop where
  shows : ∀ p, ∃ a, ready a ∧ read a = p
  one : ∀ a b, ready a → ready b → (Run step read a 1 b ↔ move (read a) (read b))

theorem Run.keeps {step : S → S → Prop} {read : S → P} {used : S → Nat} {d : Nat}
    (h : OneTime step used d) {a b : S} {k : Nat} (p : Run step read a k b) : used a ≤ used b := by
  induction p with
  | stay => exact Nat.le_refl _
  | still _ s _ ih => exact Nat.le_trans ih (h.keeps _ _ s)
  | turn _ s _ ih => exact Nat.le_trans ih (h.keeps _ _ s)

/-- A play that uses up no latch can be run backward. -/
theorem Run.back {step : S → S → Prop} {read : S → P} {used : S → Nat} {d : Nat}
    (h : OneTime step used d) {a b : S} {k : Nat} (p : Run step read a k b)
    (same : used a = used b) : Run step read b k a := by
  induction p with
  | stay => exact .stay
  | @still k b c p s e ih =>
    have h1 := p.keeps h
    have h2 := h.keeps _ _ s
    have q := (Run.still .stay (h.back _ _ s (by omega)) e.symm : Run step read c 0 b).trans
      (ih (by omega))
    rwa [Nat.zero_add] at q
  | @turn k b c p s e ih =>
    have h1 := p.keeps h
    have h2 := h.keeps _ _ s
    have q := (Run.turn .stay (h.back _ _ s (by omega)) (fun x => e x.symm) :
      Run step read c 1 b).trans (ih (by omega))
    rwa [Nat.add_comm] at q

/-- A way through the puzzle with `m` one-way moves. -/
inductive Way (move : P → P → Prop) (p : P) : Nat → P → Prop
  | stay : Way move p 0 p
  | both {m q r} : Way move p m q → move q r → move r q → Way move p m r
  | oneWay {m q r} : Way move p m q → move q r → ¬ move r q → Way move p (m + 1) r

theorem Way.uses {step : S → S → Prop} {read : S → P} {ready : S → Prop} {move : P → P → Prop}
    {used : S → Nat} {d : Nat} (h : OneTime step used d) (plays : Plays step read ready move)
    {p q : P} {m : Nat} (w : Way move p m q) {a : S} (ha : ready a) (ea : read a = p) :
    ∃ b, ready b ∧ read b = q ∧ used a + m ≤ used b := by
  induction w with
  | stay => exact ⟨a, ha, ea, Nat.le_refl _⟩
  | @both m q r _ go _ ih =>
    obtain ⟨b, hb, eb, le⟩ := ih
    obtain ⟨c, hc, ec⟩ := plays.shows r
    have run := (plays.one b c hb hc).2 (by rw [eb, ec]; exact go)
    exact ⟨c, hc, ec, Nat.le_trans le (run.keeps h)⟩
  | @oneWay m q r _ go no ih =>
    obtain ⟨b, hb, eb, le⟩ := ih
    obtain ⟨c, hc, ec⟩ := plays.shows r
    have run := (plays.one b c hb hc).2 (by rw [eb, ec]; exact go)
    have up := run.keeps h
    have ne : used b ≠ used c := fun e => no (by
      have back := (plays.one c b hc hb).1 (run.back h e)
      rwa [eb, ec] at back)
    exact ⟨c, hc, ec, by omega⟩

/-- **Latches that are used once.** No way through the puzzle has more one-way moves than there are
such latches. -/
theorem one_time {step : S → S → Prop} {read : S → P} {ready : S → Prop} {move : P → P → Prop}
    {used : S → Nat} {d : Nat} (h : OneTime step used d) (plays : Plays step read ready move)
    {p q : P} {m : Nat} (w : Way move p m q) : m ≤ d := by
  obtain ⟨a, ha, ea⟩ := plays.shows p
  obtain ⟨b, _, _, le⟩ := w.uses h plays ha ea
  have := h.most b
  omega

theorem Way.trans {move : P → P → Prop} {p q r : P} {m n : Nat} (v : Way move p m q)
    (w : Way move q n r) : Way move p (m + n) r := by
  induction w with
  | stay => exact v
  | both _ go back ih => exact .both ih go back
  | oneWay _ go no ih => exact .oneWay ih go no

/-- **Rings.** If a way with a one-way move comes back to its start, then no number of one-time
latches is enough. -/
theorem no_ring {step : S → S → Prop} {read : S → P} {ready : S → Prop} {move : P → P → Prop}
    {used : S → Nat} {d : Nat} (h : OneTime step used d) (plays : Plays step read ready move)
    {p : P} {m : Nat} (w : Way move p (m + 1) p) : False := by
  have round : ∀ k, ∃ n, k ≤ n ∧ Way move p n p := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.le_refl _, .stay⟩
    | succ k ih =>
      obtain ⟨n, le, v⟩ := ih
      exact ⟨n + (m + 1), by omega, v.trans w⟩
  obtain ⟨n, le, v⟩ := round (d + 1)
  have := one_time h plays v
  omega

/-! ### A button that no rule names -/

/-- The other parts stand as `x`, and the Boolean says whether the button is in. Steps of the other
parts do not look at the button, except that the steps in `out` need it in. The button moves at any
time. -/
inductive Loose (step out : X → X → Prop) : X × Bool → X × Bool → Prop
  | other {x y b} : step x y → (out x y → b = true) → Loose step out (x, b) (y, b)
  | button {x b c} : Loose step out (x, b) (x, c)

/-- **A latch whose button may be pressed at any time does nothing.** Without the latch every step
can be taken back. Then with the latch every play can be run backward, with the same number of
changes. -/
theorem free_button {step out : X → X → Prop} (fair : ∀ x y, step x y → step y x) {read : X → P}
    {a b : X × Bool} {k : Nat} (p : Run (Loose step out) (fun s => read s.1) a k b) :
    Run (Loose step out) (fun s => read s.1) b k a := by
  induction p with
  | stay => exact .stay
  | still _ s e ih =>
    cases s with
    | @other x y c s _ =>
      have q : Run (Loose step out) (fun s => read s.1) (y, c) 0 (x, c) :=
        .still (.still (.still .stay (.button (c := true)) rfl)
          (.other (fair _ _ s) fun _ => rfl) e.symm) .button rfl
      have r := q.trans ih
      rwa [Nat.zero_add] at r
    | @button x b c =>
      have q : Run (Loose step out) (fun s => read s.1) (x, c) 0 (x, b) := .still .stay .button rfl
      have r := q.trans ih
      rwa [Nat.zero_add] at r
  | turn _ s e ih =>
    cases s with
    | @other x y c s _ =>
      have q : Run (Loose step out) (fun s => read s.1) (y, c) 1 (x, c) :=
        .still (.turn (.still .stay (.button (c := true)) rfl)
          (.other (fair _ _ s) fun _ => rfl) fun h => e h.symm) .button rfl
      have r := q.trans ih
      rwa [Nat.add_comm] at r
    | button => exact absurd rfl e

#print axioms one_time
#print axioms no_ring
#print axioms free_button

end LatchNeeds
