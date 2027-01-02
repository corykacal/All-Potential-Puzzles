-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## Puzzles -/

/-- A puzzle is any set of positions with moves between them. No move leads from a position to
itself. Moves need not be undoable. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- `Z.Route p k q`: exactly `k` moves of the puzzle lead from `p` to `q`. -/
inductive Puzzle.Route {P : Type} (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Z.Route p 0 p
  | move {k q r} : Z.Route p k q → Z.move q r → Z.Route p (k + 1) r

/-- The puzzle in which every move may also be taken back. -/
def both {P : Type} (Z : Puzzle P) : Puzzle P where
  move p q := Z.move p q ∨ Z.move q p
  changes p h := h.elim (Z.changes p) (Z.changes p)

/-- What the box plays: the puzzle while it stands, and with moves back when it is turned over. -/
def turned {P : Type} (over : Bool) (Z : Puzzle P) : Puzzle P := if over then both Z else Z

/-- **Something has to fall.** A box of solid parts in which nothing falls plays only puzzles whose
moves can all be undone. This holds for parts of any shape and for every way to read them. -/
theorem fall_needed {A P : Type} (room : Cells) (shape : A → Cells) (read : (A → Place) → P)
    (Z : Puzzle P) (shows : ∀ p, ∃ a, Legal room shape a ∧ read a = p)
    (plays : ∀ a b k, Legal room shape a → Legal room shape b →
      (Run (Push room shape) read a k b ↔ Z.Route (read a) k (read b))) :
    ∀ p q, Z.move p q → Z.move q p := by
  intro p q m
  obtain ⟨a, la, ea⟩ := shows p
  obtain ⟨b, lb, eb⟩ := shows q
  subst ea; subst eb
  have r := (plays a b 1 la lb).2 (.move .stay m)
  have s := (plays b a 1 lb la).1 (Run.back (fun _ _ => push_back) r)
  cases s with
  | move s m => cases s with
    | stay => exact m

/-! ## The game of two copies, a button and a latch

The position is written twice, on two groups of plates. The latch says which copy counts. It is in
(`false`) when the second copy counts, and out (`true`) when the first one does. -/

section Game

variable {r : Nat} {P : Type}

structure Word (r : Nat) where
  a : Fin r → Bool
  b : Fin r → Bool
  button : Bool
  latch : Bool

/-- One plate moves. -/
def WordMove (u v : Word r) : Prop :=
  (OneMove u.a v.a ∧ v.b = u.b ∧ v.button = u.button ∧ v.latch = u.latch) ∨
  (OneMove u.b v.b ∧ v.a = u.a ∧ v.button = u.button ∧ v.latch = u.latch) ∨
  (v.button ≠ u.button ∧ v.a = u.a ∧ v.b = u.b ∧ v.latch = u.latch) ∨
  (v.latch ≠ u.latch ∧ v.a = u.a ∧ v.b = u.b ∧ v.button = u.button)

/-- The copy that counts. -/
def Word.now (w : Word r) : Fin r → Bool := if w.latch then w.a else w.b

/-- The settings that the key allows. The copy that counts shows a position. While the latch and the
button are in, the copies agree. While both are out, the second copy shows the same position or one
that is a move away. -/
structure Allowed (name : (Fin r → Bool) → Option P) (Z : Puzzle P) (w : Word r) : Prop where
  clear : name w.now ≠ none
  same : w.latch = false → w.button = false → w.a = w.b
  next : w.latch = true → w.button = true → ∃ p q, name w.a = some p ∧ name w.b = some q ∧
    (q = p ∨ Z.move p q)

/-- A step of the game. While the box stands, the latch goes out only while the button is in. -/
def WordStep (name : (Fin r → Bool) → Option P) (Z : Puzzle P) (over : Bool) (u v : Word r) :
    Prop :=
  Allowed name Z u ∧ Allowed name Z v ∧ (v = u ∨ WordMove u v) ∧
    (over = false → u.latch = false → v.latch = true → u.button = false ∧ v.button = false)

/-- What is shown, where `p0` stands for nothing at all. -/
def shown (name : (Fin r → Bool) → Option P) (p0 : P) (w : Word r) : P := (name w.now).getD p0

/-- What the code has to do. -/
structure Code (name : (Fin r → Bool) → Option P) : Prop where
  apart : ∀ u v, OneMove u v → name u = none ∨ name v = none
  onto : ∀ p, ∃ w, name w = some p

variable {name : (Fin r → Bool) → Option P} {Z : Puzzle P} {p0 : P} {over : Bool}

theorem Allowed.shown {w : Word r} (h : Allowed name Z w) : name w.now = some (shown name p0 w) := by
  have c := h.clear
  show name w.now = some ((name w.now).getD p0)
  cases e : name w.now with
  | none => exact absurd e c
  | some p => rfl

/-- **Every step is a move of the puzzle or shows no change.** -/
theorem step_move (code : Code name) {u v : Word r} (s : WordStep name Z over u v) :
    shown name p0 v = shown name p0 u ∨
      (turned over Z).move (shown name p0 u) (shown name p0 v) := by
  obtain ⟨au, av, m, law⟩ := s
  have nu := au.shown (p0 := p0)
  have nv := av.shown (p0 := p0)
  have alike : v.now = u.now → shown name p0 v = shown name p0 u := fun e => by
    show (name v.now).getD p0 = _
    rw [e]; rfl
  obtain ⟨ua, ub, uc, ul⟩ := u
  obtain ⟨va, vb, vc, vl⟩ := v
  rcases m with m | m | m | m | m
  · rw [m]; exact Or.inl rfl
  · obtain ⟨o, e1, e2, e3⟩ := m
    simp only at o e1 e2 e3
    subst e1; subst e2; subst e3
    cases vl with
    | false => exact Or.inl (alike rfl)
    | true =>
      rcases code.apart _ _ o with n | n
      · exact absurd n au.clear
      · exact absurd n av.clear
  · obtain ⟨o, e1, e2, e3⟩ := m
    simp only at o e1 e2 e3
    subst e1; subst e2; subst e3
    cases vl with
    | true => exact Or.inl (alike rfl)
    | false =>
      rcases code.apart _ _ o with n | n
      · exact absurd n au.clear
      · exact absurd n av.clear
  · obtain ⟨o, e1, e2, e3⟩ := m
    simp only at o e1 e2 e3
    subst e1; subst e2; subst e3
    exact Or.inl (alike rfl)
  · obtain ⟨o, e1, e2, e3⟩ := m
    simp only at o e1 e2 e3
    subst e1; subst e2; subst e3
    cases ul with
    | true =>
      have vf : vl = false := by cases vl with
        | false => rfl
        | true => exact absurd rfl o
      subst vf
      cases vc with
      | false =>
        have e : va = vb := av.same rfl rfl
        subst e
        exact Or.inl (alike rfl)
      | true =>
        obtain ⟨p, q, hp, hq, m⟩ := au.next rfl rfl
        have e1 : shown name p0 ⟨va, vb, true, true⟩ = p := Option.some.inj (nu.symm.trans hp)
        have e2 : shown name p0 ⟨va, vb, true, false⟩ = q := Option.some.inj (nv.symm.trans hq)
        rw [e1, e2]
        rcases m with m | m
        · exact Or.inl m
        · refine Or.inr ?_
          cases over with
          | false => exact m
          | true => exact Or.inl m
    | false =>
      have vt : vl = true := by cases vl with
        | true => rfl
        | false => exact absurd rfl o
      subst vt
      cases vc with
      | false =>
        have e : va = vb := au.same rfl rfl
        subst e
        exact Or.inl (alike rfl)
      | true =>
        cases over with
        | false => exact Bool.noConfusion (law rfl rfl rfl).1
        | true =>
          obtain ⟨p, q, hp, hq, m⟩ := av.next rfl rfl
          have e1 : shown name p0 ⟨va, vb, true, true⟩ = p := Option.some.inj (nv.symm.trans hp)
          have e2 : shown name p0 ⟨va, vb, true, false⟩ = q := Option.some.inj (nu.symm.trans hq)
          rw [e1, e2]
          rcases m with m | m
          · exact Or.inl m.symm
          · exact Or.inr (Or.inr m)

theorem play_route (code : Code name) {u v : Word r} {k : Nat}
    (p : Run (WordStep name Z over) (shown name p0) u k v) :
    (turned over Z).Route (shown name p0 u) k (shown name p0 v) := by
  induction p with
  | stay => exact .stay
  | still _ _ e ih => rw [e]; exact ih
  | turn _ s e ih =>
    rcases step_move (p0 := p0) code s with e' | m
    · exact absurd e' e
    · exact .move ih m

end Game
