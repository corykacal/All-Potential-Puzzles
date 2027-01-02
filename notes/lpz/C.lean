-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Hidden moves join all hidden arrangements of one reading -/

/-- The places of the rings, latches and flags as functions of a number. -/
def ringOf (x : Fin n → Bool) (i : Nat) : Bool := if h : i < n then x ⟨i, h⟩ else false

def latchOf (h : Helper n → Bool) (j : Nat) : Bool :=
  if e : j < n - 1 then h (.inl ⟨j, e⟩) else false

def flagOf (h : Helper n → Bool) (j : Nat) : Bool :=
  if e : j < n - 3 then h (.inr ⟨j, e⟩) else false

theorem names (x : Fin n → Bool) (h : Helper n → Bool) :
    Names x h (ringOf x) (latchOf h) (flagOf h) :=
  ⟨fun i => by simp [ringOf, i.2], fun j => by simp [latchOf, j.2], fun j => by simp [flagOf, j.2]⟩

/-- Latches and flags placed by two functions. -/
def hide (A F : Nat → Bool) : Helper n → Bool
  | .inl j => A j.1
  | .inr j => F j.1

theorem names_hide (x : Fin n → Bool) (A F : Nat → Bool) :
    Names x (hide A F) (ringOf x) A F :=
  ⟨fun i => by simp [ringOf, i.2], fun _ => rfl, fun _ => rfl⟩

theorem hide_names (N : Names x h X A F) : h = hide A F := by
  funext e
  cases e with
  | inl j => exact N.latch j
  | inr j => exact N.flag j

/-- `Legal` looks only at the plates that exist. -/
theorem Legal.congr (l : Legal n X A F) (a : ∀ j, j + 1 < n → B j = A j)
    (f : ∀ j, j + 3 < n → G j = F j) : Legal n X B G := by
  have told : ∀ j, j + 2 < n → Told X F j → Told X G j := by
    intro j hj t
    cases j with
    | zero => exact t
    | succ m => exact (f m (by omega)).trans t
  constructor
  · intro j hj on; rw [a j hj]; exact l.hold j hj on
  · intro j hj up; rw [a j hj] at up; exact l.prev j hj up
  · intro j hj up out; rw [a _ (by omega)] at up; exact told j hj (l.rest j hj up out)
  · intro j hj up; rw [f j hj] at up; exact l.top j hj up
  · intro j hj up; rw [f j hj] at up; exact told j (by omega) (l.down j hj up)

/-- Two hidden arrangements are joined if all mixtures of them are legal. -/
theorem mix (ok : ∀ C H : Nat → Bool, (∀ j, j + 1 < n → C j = A j ∨ C j = B j) →
      (∀ j, j + 3 < n → H j = F j ∨ H j = G j) → Legal n (ringOf x) C H) :
    Play (Written (rules n)) x (hide A F) 0 x (hide B G) := by
  refine turn_hidden Listed.all _ (fun e he => absurd (Listed.complete e) he) ?_
  intro f hf
  refine (written_iff (names x f)).mpr (ok _ _ ?_ ?_)
  · intro j hj
    rw [show latchOf f j = f (.inl ⟨j, by omega⟩) by simp [latchOf, show j < n - 1 by omega]]
    exact hf (.inl ⟨j, by omega⟩)
  · intro j hj
    rw [show flagOf f j = f (.inr ⟨j, by omega⟩) by simp [flagOf, show j < n - 3 by omega]]
    exact hf (.inr ⟨j, by omega⟩)

/-- The latches at rest: a latch is on exactly when its ring is on. -/
def atRest (X : Nat → Bool) (j : Nat) : Bool := X (j + 1)

/-- The flags from number `m` on are down. -/
def below (F : Nat → Bool) (m j : Nat) : Bool := F j && decide (j < m)

theorem latch_mixed (l : Legal n X A F)
    (a : ∀ j, j + 1 < n → B j = A j ∨ B j = atRest X j) : Legal n X B F := by
  have old : ∀ j, j + 1 < n → B j = true → X (j + 1) = false → A j = true := by
    intro j hj up out
    rcases a j hj with e | e
    · exact e.symm.trans up
    · rw [e] at up
      exact absurd (up.symm.trans out) (by simp)
  constructor
  · intro j hj on
    rcases a j hj with e | e
    · exact e.trans (l.hold j hj on)
    · exact e.trans on
  · intro j hj up out
    exact l.prev j hj (old j hj up out) out
  · intro j hj up out
    exact l.rest j hj (old (j + 1) hj up out) out
  · exact l.top
  · exact l.down

theorem flag_mixed (l : Legal n X (atRest X) F) (m : Nat)
    (f : ∀ j, j + 3 < n → G j = below F (m + 1) j ∨ G j = below F m j) :
    Legal n X (atRest X) G := by
  have up : ∀ j, j + 3 < n → G j = true → F j = true ∧ j < m + 1 := by
    intro j hj e
    rcases f j hj with e' | e' <;>
      (rw [e] at e'; simp [below] at e'; exact ⟨e'.1, by omega⟩)
  constructor
  · intro j _ on; exact on
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j hj e; exact l.top j hj (up j hj e).1
  · intro j hj e
    have t := l.down j hj (up j hj e).1
    cases j with
    | zero => exact t
    | succ k =>
      have t : F k = true := t
      have := (up _ hj e).2
      show G k = true
      rcases f k (by omega) with e' | e' <;>
        (rw [e']; simp [below, t]; omega)

/-- From the latches at rest all flags can be let down, and be put up again. -/
theorem flags_down (l : Legal n (ringOf x) (atRest (ringOf x)) F) : ∀ m,
    Play (Written (rules n)) x (hide (atRest (ringOf x)) (below F m)) 0 x
        (hide (atRest (ringOf x)) (below F 0)) ∧
      Play (Written (rules n)) x (hide (atRest (ringOf x)) (below F 0)) 0 x
        (hide (atRest (ringOf x)) (below F m))
  | 0 => by
    have : Play (Written (rules n)) x (hide (atRest (ringOf x)) (below F 0)) 0 x
        (hide (atRest (ringOf x)) (below F 0)) := by
      refine mix fun C H c h => ?_
      refine (flag_mixed l 0 ?_).congr (fun j hj => (c j hj).elim id id) (fun _ _ => rfl)
      intro j hj
      exact .inr ((h j hj).elim id id)
    exact ⟨this, this⟩
  | m + 1 => by
    obtain ⟨down, up⟩ := flags_down l m
    constructor
    · refine Play.trans (m := 0) (mix fun C H c h => ?_) down
      exact (flag_mixed l m h).congr (fun j hj => (c j hj).elim id id) (fun _ _ => rfl)
    · refine Play.trans (m := 0) up (mix fun C H c h => ?_)
      exact (flag_mixed l m fun j hj => (h j hj).symm).congr
        (fun j hj => (c j hj).elim id id) (fun _ _ => rfl)

/-- All hidden arrangements of one reading are joined by hidden moves. -/
theorem hidden_joined (a : Written (rules n) x h) (b : Written (rules n) x g) :
    Play (Written (rules n)) x h 0 x g := by
  have key : ∀ {h : Helper n → Bool}, Written (rules n) x h →
      Play (Written (rules n)) x h 0 x (hide (atRest (ringOf x)) fun _ => false) ∧
      Play (Written (rules n)) x (hide (atRest (ringOf x)) fun _ => false) 0 x h := by
    intro h w
    have N := names x h
    have l := (written_iff N).mp w
    have r : Legal n (ringOf x) (atRest (ringOf x)) (flagOf h) := latch_mixed l fun _ _ => .inr rfl
    have zero : below (flagOf h) 0 = fun _ => false := by funext j; simp [below]
    have full : hide (atRest (ringOf x)) (below (flagOf h) n) =
        (hide (atRest (ringOf x)) (flagOf h) : Helper n → Bool) := by
      funext e
      cases e with
      | inl j => rfl
      | inr j => simp [hide, below]; intro _; have := j.2; omega
    obtain ⟨down, up⟩ := flags_down r n
    rw [zero, full] at down up
    have one : Play (Written (rules n)) x (hide (latchOf h) (flagOf h)) 0 x
        (hide (atRest (ringOf x)) (flagOf h)) := by
      refine mix fun C H c f => ?_
      exact (latch_mixed l c).congr (fun _ _ => rfl) (fun j hj => (f j hj).elim id id)
    have two : Play (Written (rules n)) x (hide (atRest (ringOf x)) (flagOf h)) 0 x
        (hide (latchOf h) (flagOf h)) := by
      refine mix fun C H c f => ?_
      exact (latch_mixed l fun j hj => (c j hj).symm).congr (fun _ _ => rfl)
        (fun j hj => (f j hj).elim id id)
    rw [← hide_names N] at one two
    exact ⟨one.trans down, up.trans two⟩
  exact (key a).1.trans (key b).2

