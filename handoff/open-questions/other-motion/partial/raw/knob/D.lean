-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace OneKnob
open Motion

variable {P V X : Type}

namespace Plan
variable {N : Plan X}

/-- The knob is not yet far enough for any command at `x`. -/
def Early (N : Plan X) (h : Int) (x : X) : Prop :=
  - N.R ≤ h ∧ h ≤ N.R ∧ ∀ t y, N.next t x = some y → push t h < N.trip t x

/-- One notch further nothing happens, or the plan goes one place further. -/
theorem notch {h g : Int} {x : X} (e : N.Early h x) (n : g = h + 1 ∨ g = h - 1)
    (l : - N.R ≤ g) (m : g ≤ N.R) :
    N.Early g x ∨ ∃ t y, N.next t x = some y ∧ push t g = N.trip t x := by
  by_cases c : ∃ t y, N.next t x = some y ∧ push t g = N.trip t x
  · exact .inr c
  · refine .inl ⟨l, m, fun t y a => ?_⟩
    have := e.2.2 t y a
    have : push t g ≤ push t h + 1 := by
      cases t <;> simp only [push, if_true, if_false, Bool.false_eq_true] <;> omega
    have : push t g ≠ N.trip t x := fun b => c ⟨t, y, a, b⟩
    omega

theorem early_next {g : Int} {x y : X} {t : Bool} (l : - N.R ≤ g) (m : g ≤ N.R)
    (e : N.next t x = some y) (p : push t g = N.trip t x) : N.Early g y := by
  have G := N.gpos; have B := N.Rbig; have Q := N.square
  have T := N.trip_bounds t x
  refine ⟨l, m, fun t' z e' => ?_⟩
  rcases push_same t' t g with ⟨a, b⟩ | ⟨_, b⟩
  · subst a
    have := N.less e
    rw [p]; unfold trip; omega
  · have := N.trip_bounds t' y; omega

/-- At the start the part of one place is up. -/
def Start (s : Pose (Part X)) : Prop := ∃ x, s = at_ x

theorem R_pos : 0 < N.R := by
  have := N.Rbig; have := N.square; have := N.gpos; omega

theorem early_zero (x : X) : N.Early 0 x := by
  have := N.R_pos
  refine ⟨by omega, by omega, fun t y _ => ?_⟩
  have := N.trip_bounds t x; have := N.Rbig; have := N.square; have := N.gpos
  cases t <;> simp only [push, if_true, if_false, Bool.false_eq_true] <;> omega

theorem comes_at {h : Int} {s : Pose (Part X)} (c : N.springs.snaps.Comes (- N.R) N.R Start h s) :
    ∃ x, s = at_ x ∧ N.Early h x := by
  induction c with
  | begin st _ _ _ => obtain ⟨x, e⟩ := st; exact ⟨x, e, early_zero x⟩
  | notch _ n l m r q ih =>
    obtain ⟨x, e, a⟩ := ih
    subst e
    rcases notch a n l m with b | ⟨t, y, e, p⟩
    · exact ⟨x, (still_at l m b.2.2).stays r, b⟩
    · exact ⟨y, (avalanche l m e p).2 _ r q, early_next l m e p⟩

/-- The knob machine of a plan. -/
noncomputable def machine (N : Plan X) (see : Pose (Part X) → P) : Mech P :=
  N.springs.snaps.mech (- N.R) N.R Start see

theorem state_at {see : Pose (Part X) → P} (a : (N.machine see).State) :
    ∃ x, a.1.2 = at_ x ∧ N.Early a.1.1 x := comes_at a.2

theorem early_of {see : Pose (Part X) → P} {a : (N.machine see).State} {x : X}
    (e : a.1.2 = at_ x) : N.Early a.1.1 x := by
  obtain ⟨y, e', b⟩ := state_at a
  rw [at_inj (e.symm.trans e')]; exact b

/-- What one notch does. -/
theorem outcome {see : Pose (Part X) → P} {a b : (N.machine see).State} {x : X}
    (e : a.1.2 = at_ x) (s : (N.machine see).step a b) :
    (N.Early b.1.1 x ∧ b.1.2 = at_ x) ∨
      ∃ t y, N.next t x = some y ∧ push t b.1.1 = N.trip t x ∧ b.1.2 = at_ y := by
  obtain ⟨n, l, m, r, q⟩ := s
  have r : N.springs.snaps.Run b.1.1 (at_ x) b.1.2 := by rw [← e]; exact r
  rcases notch (early_of e) n l m with c | ⟨t, y, e', p⟩
  · exact .inl ⟨c, (still_at l m c.2.2).stays r⟩
  · exact .inr ⟨t, y, e', p, (avalanche l m e' p).2 _ r q⟩

/-- Every notch can be made. -/
theorem can_turn {see : Pose (Part X) → P} (a : (N.machine see).State) {g : Int}
    (n : g = a.1.1 + 1 ∨ g = a.1.1 - 1) (l : - N.R ≤ g) (m : g ≤ N.R) :
    ∃ b, (N.machine see).step a b ∧ b.1.1 = g := by
  obtain ⟨x, e, early⟩ := state_at a
  rcases notch early n l m with c | ⟨t, y, e', p⟩
  · have r : N.springs.snaps.Run g a.1.2 (at_ x) := by rw [e]; exact .rest
    have q := still_at l m c.2.2
    exact ⟨⟨(g, at_ x), .notch a.2 n l m r q⟩, ⟨n, l, m, r, q⟩, rfl⟩
  · have r : N.springs.snaps.Run g a.1.2 (at_ y) := by rw [e]; exact (avalanche l m e' p).1
    have q := still_at l m (early_next l m e' p).2.2
    exact ⟨⟨(g, at_ y), .notch a.2 n l m r q⟩, ⟨n, l, m, r, q⟩, rfl⟩

theorem toward {see : Pose (Part X) → P} {a : (N.machine see).State} {x : X} {t : Bool}
    (e : a.1.2 = at_ x) (far : push t a.1.1 < N.trip t x) :
    ∃ b, (N.machine see).step a b ∧ push t b.1.1 = push t a.1.1 + 1 := by
  have T := N.trip_bounds t x
  have ⟨l, m, _⟩ := early_of e
  have := N.push_le (b := t) l m
  cases t
  · simp only [push, if_false, Bool.false_eq_true] at *
    obtain ⟨b, s, c⟩ := can_turn a (g := a.1.1 - 1) (.inr rfl) (by omega) (by omega)
    exact ⟨b, s, by omega⟩
  · simp only [push, if_true] at *
    obtain ⟨b, s, c⟩ := can_turn a (g := a.1.1 + 1) (.inl rfl) (by omega) (by omega)
    exact ⟨b, s, by omega⟩

/-- The knob can be turned until the command works, and nothing is seen before. -/
theorem reaches {see : Pose (Part X) → P} {x y : X} {t : Bool} (e' : N.next t x = some y) :
    ∀ (n : Nat) (a : (N.machine see).State), a.1.2 = at_ x → push t a.1.1 + n + 1 = N.trip t x →
      ∃ b c, (N.machine see).Play a 0 b ∧ b.1.2 = at_ x ∧ (N.machine see).step b c ∧
        c.1.2 = at_ y
  | 0, a, e, d => by
    obtain ⟨c, s, p⟩ := toward (t := t) e (by omega)
    refine ⟨a, c, .stay, e, s, ?_⟩
    rcases outcome e s with ⟨b, _⟩ | ⟨t', z, a, b, f⟩
    · have := b.2.2 t y e'; omega
    · rcases push_same t' t c.1.1 with ⟨u, _⟩ | ⟨_, u⟩
      · subst u; rw [e'] at a; injection a with a; rw [f, a]
      · have := N.trip_bounds t' x; have := N.trip_bounds t x
        have := N.Rbig; have := N.square; have := N.gpos; omega
  | n + 1, a, e, d => by
    obtain ⟨c, s, p⟩ := toward (t := t) e (by omega)
    have f : c.1.2 = at_ x := by
      rcases outcome e s with ⟨_, b⟩ | ⟨t', z, w, b, f⟩
      · exact b
      · exfalso
        rcases push_same t' t c.1.1 with ⟨u, _⟩ | ⟨v, _⟩
        · subst u; omega
        · have := (early_of e).2.2 t' z w
          have : push t' c.1.1 = push t' a.1.1 - 1 := by
            subst v; revert p
            cases t <;> simp only [push, if_true, if_false, Bool.false_eq_true, Bool.not_true,
              Bool.not_false] <;> intros <;> omega
          omega
    obtain ⟨b, c', q, r⟩ := reaches e' n c f (by omega)
    have first : (N.machine see).Play a 0 c := .still .stay s (by
      show see c.1.2 = see a.1.2; rw [e, f])
    exact ⟨b, c', first.trans q, r⟩

/-- **The knob machine plays the plan.** -/
theorem machine_plays (N : Plan X) {look : X → P} {see : Pose (Part X) → P}
    (shown : ∀ x, see (at_ x) = look x) : Alike (N.machine see) (N.mech look) := by
  refine ⟨fun a x => a.1.2 = at_ x, Match.of_steps ?_ ?_ ?_, ?_, ?_⟩
  · intro a x e
    show look x = see a.1.2
    rw [e, shown]
  · intro a x b e s
    have la : (N.machine see).look a = look x := by show see a.1.2 = _; rw [e, shown]
    rcases outcome e s with ⟨_, f⟩ | ⟨t, y, e', _, f⟩
    · have lb : (N.machine see).look b = look x := by show see b.1.2 = _; rw [f, shown]
      exact ⟨0, x, .stay, f, fun _ => rfl, fun c => absurd (lb.trans la.symm) c⟩
    · have lb : (N.machine see).look b = look y := by show see b.1.2 = _; rw [f, shown]
      obtain ⟨k, p, c⟩ := Mech.Play.one (M := N.mech look) (a := x) (b := y) ⟨t, e'⟩
      refine ⟨k, y, p, f, ?_, ?_⟩ <;> intro d <;> rw [la, lb] at d
      · rcases c with c | c
        · exact c.1
        · exact absurd d c.2
      · rcases c with c | c
        · exact absurd c.2 d
        · exact c.1
  · intro a x y e ⟨t, e'⟩
    have far := (early_of e).2.2 t y e'
    have nat := Int.toNat_of_nonneg (show 0 ≤ N.trip t x - push t a.1.1 - 1 by omega)
    obtain ⟨b, c, p, eb, s, ec⟩ := reaches e' (N.trip t x - push t a.1.1 - 1).toNat a e (by omega)
    have lb : (N.machine see).look b = look x := by show see b.1.2 = _; rw [eb, shown]
    have lc : (N.machine see).look c = look y := by show see c.1.2 = _; rw [ec, shown]
    obtain ⟨k, q, d⟩ := Mech.Play.one s
    rw [lb, lc] at d
    refine ⟨0 + k, c, p.trans q, ec, ?_, ?_⟩ <;> intro f <;> rw [Nat.zero_add]
    · rcases d with d | d
      · exact d.1
      · exact absurd f d.2
    · rcases d with d | d
      · exact absurd d.2 f
      · exact d.1
  · intro a
    obtain ⟨x, e, _⟩ := state_at a
    exact ⟨x, e⟩
  · intro x
    have z := N.early_zero x
    exact ⟨⟨(0, at_ x), .begin ⟨x, rfl⟩ z.1 z.2.1 (still_at z.1 z.2.1 z.2.2)⟩, rfl⟩

end Plan
end OneKnob
