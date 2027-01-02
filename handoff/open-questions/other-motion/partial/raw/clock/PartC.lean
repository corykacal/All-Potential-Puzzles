-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace SelfMovers
open Motion

variable {P I : Type}

/-! ### A clock in place of the latch -/

/-- Take back what was done since the last tick, where every act can be taken back. -/
theorem acts_back {U : Timed P} (fair : U.acts.Fair) {a b : U.State} {n k : Nat}
    (p : U.Play a n k b) : n = 0 → U.Play b 0 k a := by
  induction p with
  | stay => exact fun _ => .stay
  | @act n k b c _ h ih =>
    intro z
    have q := (Timed.Play.one (T := U) (fair _ _ h)).trans (ih z)
    have e : U.change c b = U.change b c := by
      by_cases e : U.look c = U.look b
      · rw [U.change_zero e, U.change_zero e.symm]
      · rw [U.change_one e, U.change_one fun h => e h.symm]
    rw [e, Nat.add_comm (U.change b c)] at q
    exact q
  | tick => exact fun z => absurd z (Nat.succ_ne_zero _)

/-- **When the latch stays necessary.** A mechanism in time is like one whose acts can all be taken
back if and only if every act can be taken back before the next tick. So a one-way move that happens
at once needs the latch also where there is a clock. -/
theorem at_once_iff (T : Timed P) :
    (∃ U : Timed P, U.acts.Fair ∧ AlikeInTime T U) ↔
      ∀ a b, T.act a b → ∃ a', T.Play b 0 (T.change a b) a' ∧ TwinsInTime T a a' := by
  constructor
  · intro ⟨U, fair, rel, h, l, _⟩ a b act
    obtain ⟨u, r⟩ := l a
    obtain ⟨v, p, r'⟩ := h.forth r (.one act)
    obtain ⟨a', q, r''⟩ := h.back r' (acts_back fair p rfl)
    exact ⟨a', q, _, h.trans h.symm, u, r, r''⟩
  · intro all
    let U : Timed P := ⟨T.State, fun a b => T.act a b ∨ T.act b a, T.tick, T.look⟩
    have see : ∀ a b : T.State, U.change a b = T.change a b := fun _ _ => rfl
    refine ⟨U, fun a b h => h.symm, TwinsInTime T, InStep.of_steps (fun w => w.look) ?_ ?_ ?_ ?_,
      fun s => ⟨s, TwinsInTime.refl (T := T) s⟩, fun s => ⟨s, TwinsInTime.refl (T := T) s⟩⟩
    all_goals
      have incl : ∀ {a b : T.State} {n k}, T.Play a n k b → U.Play a n k b := by
        intro a b n k p
        induction p with
        | stay => exact Timed.Play.stay
        | act _ h ih => exact Timed.Play.act (T := U) ih (.inl h)
        | tick _ ih => exact Timed.Play.tick (T := U) ih
    · intro s t s' w a
      obtain ⟨t', p, w'⟩ := w.forth (.one a)
      exact ⟨t', incl p, w'⟩
    · intro s t w
      obtain ⟨t', p, w'⟩ := w.forth (.beat s)
      exact ⟨t', incl p, w'⟩
    · intro s t t' w a
      have w : TwinsInTime T s t := w
      rcases a with a | a
      · obtain ⟨s', p, w'⟩ := w.symm.forth (.one a)
        exact ⟨s', p, w'.symm⟩
      · obtain ⟨x, p, w'⟩ := all _ _ a
        obtain ⟨s', q, w''⟩ := w.symm.forth p
        have e : U.change t t' = T.change t' t := by
          rw [see]
          by_cases e : T.look t = T.look t'
          · rw [T.change_zero e, T.change_zero e.symm]
          · rw [T.change_one e, T.change_one fun h => e h.symm]
        rw [e]
        exact ⟨s', q, (w'.trans w'').symm⟩
    · intro s t w
      have w : TwinsInTime T s t := w
      obtain ⟨s', p, w'⟩ := w.symm.forth (Timed.Play.beat (T := T) t)
      exact ⟨s', p, w'.symm⟩

open Classical in
/-- A puzzle that is played with a clock. The player sets a pointer to the next position, or to
none. He can change the pointer as he likes. At the tick the move is made if the puzzle has it. -/
noncomputable def wound (Z : Puzzle P) : Timed P where
  State := P × Option P
  act := fun a b => a.1 = b.1
  tick := fun a => match a.2 with
    | some q => if Z.move a.1 q then (q, none) else a
    | none => a
  look := Prod.fst

theorem wound_go {Z : Puzzle P} {p q : P} (h : Z.move p q) :
    (wound Z).tick (p, some q) = (q, none) := if_pos h

theorem wound_tick (Z : Puzzle P) (a : P × Option P) :
    (wound Z).tick a = a ∨ ∃ q, Z.move a.1 q ∧ (wound Z).tick a = (q, none) := by
  obtain ⟨p, _ | q⟩ := a
  · exact .inl rfl
  · by_cases h : Z.move p q
    · exact .inr ⟨q, h, wound_go h⟩
    · exact .inl (if_neg h)

/-- All that can be done in `n` ticks. A solution with `k` moves fits into `n` ticks exactly if `k`
is at most `n`. -/
theorem wound_play (Z : Puzzle P) (s : (wound Z).State) (n k : Nat) (q : P) :
    (∃ t, (wound Z).Play s n k t ∧ (wound Z).look t = q) ↔
      k ≤ n ∧ Z.Route ((wound Z).look s) k q := by
  constructor
  · intro ⟨t, p, e⟩
    subst e
    induction p with
    | stay => exact ⟨Nat.le_refl _, .stay⟩
    | @act n k b c _ h ih =>
      have h : b.1 = c.1 := h
      have z : (wound Z).change b c = 0 := (wound Z).change_zero h.symm
      rw [z, show (wound Z).look c = (wound Z).look b from h.symm]
      exact ih
    | @tick n k b _ ih =>
      obtain ⟨le, r⟩ := ih
      rcases wound_tick Z b with e | ⟨q, m, e⟩
      · rw [e, Timed.change_self]
        exact ⟨Nat.le_succ_of_le le, r⟩
      · have ne : (wound Z).look (q, none) ≠ (wound Z).look b := fun x => by
          have x : q = b.1 := x
          rw [x] at m
          exact Z.changes _ m
        rw [e, (wound Z).change_one ne]
        exact ⟨Nat.succ_le_succ le, .move r m⟩
  · intro ⟨le, r⟩
    have exact : ∃ t, (wound Z).Play s k k t ∧ (wound Z).look t = q := by
      clear le
      induction r with
      | stay => exact ⟨s, .stay, rfl⟩
      | @move k q r _ m ih =>
        obtain ⟨t, p, e⟩ := ih
        have a : (wound Z).act t (q, some r) := e
        have z : (wound Z).change t (q, some r) = 0 := (wound Z).change_zero e.symm
        have p := p.act a
        rw [z] at p
        have p := p.tick
        have ne : (wound Z).look (r, none) ≠ (wound Z).look (q, some r) := fun x => by
          have x : r = q := x
          rw [x] at m
          exact Z.changes _ m
        rw [wound_go m, (wound Z).change_one ne] at p
        exact ⟨_, p, rfl⟩
    obtain ⟨t, p, e⟩ := exact
    obtain ⟨d, rfl⟩ := Nat.le.dest le
    clear le
    have rest : ∀ d, (wound Z).Play s (k + d) k (q, none) := by
      intro d
      induction d with
      | zero =>
        have a : (wound Z).act t (q, none) := e
        have z : (wound Z).change t (q, none) = 0 := (wound Z).change_zero e.symm
        have p := p.act a
        rw [z] at p
        exact p
      | succ d ih =>
        have p := ih.tick
        rw [show (wound Z).tick (q, none) = (q, none) from rfl, Timed.change_self] at p
        exact p
    exact ⟨_, rest d, rfl⟩

/-- **A clock does the work of the latch.** Every puzzle, also one with one-way moves, is played by
a mechanism in which the player can take back all that he does. Only the tick of the clock can't be
taken back. Every position can be held as long as the player likes, so he is never in a hurry. The
number of moves is the same, and every move needs one tick. -/
theorem clock_for_latch (Z : Puzzle P) :
    (wound Z).acts.Fair ∧ (wound Z).free.Is Z ∧
      ∀ s n, ∃ t, (wound Z).Play s n 0 t ∧ (wound Z).look t = (wound Z).look s := by
  refine ⟨fun a b h => Eq.symm h, ⟨fun p => ⟨(p, none), rfl⟩, fun s k q => ?_⟩, fun s n => ?_⟩
  · constructor
    · intro ⟨t, p, e⟩
      obtain ⟨n, p⟩ := (solutions_same _ _ _ _).2 p
      exact ((wound_play Z s n k q).1 ⟨t, p, e⟩).2
    · intro r
      obtain ⟨t, p, e⟩ := (wound_play Z s k k q).2 ⟨Nat.le_refl _, r⟩
      exact ⟨t, (solutions_same _ _ _ _).1 ⟨k, p⟩, e⟩
  · exact (wound_play Z s n 0 _).2 ⟨Nat.zero_le _, .stay⟩

/-- **Solids and one clock play every puzzle.** Take a box of plates without a latch that lets the
player set the pointer of a puzzle. Add one shaft that turns by itself. With the right hooks this is
the puzzle, with its one-way moves and with the same number of moves. -/
theorem solids_and_clock [Listed I] (Z : Puzzle P) (B : Plates I (P × Option P))
    (h : B.mech.Is (wound Z).puzzle) :
    ∃ (l : List (Pull (More I))) (keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x))),
      (B.driven l keeps (Prod.fst : P × Option P → P)).free.Is Z := by
  obtain ⟨l, keeps, alike⟩ := one_clock (wound Z) B h
  exact ⟨l, keeps, Mech.is_iff.2 (alike.free.symm.trans (Mech.is_iff.1 (clock_for_latch Z).2.1))⟩

end SelfMovers
