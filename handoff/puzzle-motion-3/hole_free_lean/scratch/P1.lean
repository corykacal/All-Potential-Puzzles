-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import StandIn
namespace HoleFreeBars
open Tracks
open PairGates (Machine Slide put put_same put_other put_slide put_self)

variable {I J K X : Type}

/-! ## The table of a machine of bars -/

/-- Bars with the legal poses `P`. A step moves one bar by one and all other bars rest. A square
consists of steps of two different bars. -/
def poses (P : (J → Nat) → Prop) : Table (J → Nat) where
  ok := P
  step p q := ∃ i, Slide i p q
  square p q r s := ∃ i j, i ≠ j ∧ Slide i p q ∧ Slide j q r ∧ Slide j p s ∧ Slide i s r
  sym := fun ⟨i, h⟩ => ⟨i, h.back⟩
  irr := fun ⟨i, h⟩ => by have := h.one; omega
  sides := fun ⟨i, j, _, a, b, c, d⟩ => ⟨⟨i, a⟩, ⟨j, b⟩, ⟨j, c⟩, ⟨i, d⟩⟩

/-- The table of a machine of bars with pair rules. -/
def table (M : Machine J) : Table (J → Nat) := poses M.Legal

/-! ## One slider -/

section Slides

variable [DecidableEq J] {p q r s : J → Nat} {h i j : J} {a b : Nat}

theorem put_put (h : J) (a b : Nat) (p : J → Nat) : put h a (put h b p) = put h a p := by
  funext j
  by_cases e : j = h
  · rw [e, put_same, put_same]
  · rw [put_other e, put_other e, put_other e]

theorem put_eq (e : p h = a) : put h a p = p := by rw [← e, put_self]

/-- A step of another bar stays possible when the bar `h` is put somewhere. -/
theorem slide_put (a : Nat) (m : Slide i p q) (ne : i ≠ h) : Slide i (put h a p) (put h a q) where
  one := by rw [put_other ne, put_other ne]; exact m.one
  rest j nj := by
    by_cases e : j = h
    · rw [e, put_same, put_same]
    · rw [put_other e, put_other e]; exact m.rest j nj

theorem put_slide_self (a : Nat) (m : Slide h p q) : put h a p = put h a q := by
  funext j
  by_cases e : j = h
  · rw [e, put_same, put_same]
  · rw [put_other e, put_other e]; exact (m.rest j e).symm

/-- The step of one bar that lowers its position. -/
theorem lower (b : J) (p : J → Nat) (h : p b ≠ 0) : Slide b p (put b (p b - 1) p) := by
  have := put_slide (i := b) (a := p b) (b := p b - 1) (by omega) p
  rwa [put_self] at this

/-- In a square every other bar belongs to one of the two directions. -/
theorem square_sides {x y : J} (xy : x ≠ y) (ne : i ≠ j) (m1 : Slide i p q) (m2 : Slide j q r)
    (m3 : Slide j p s) (m4 : Slide i s r) :
    (p x = s x ∧ q x = r x ∧ p y = q y ∧ s y = r y) ∨
      (p x = q x ∧ s x = r x ∧ p y = s y ∧ q y = r y) := by
  by_cases e : x = i
  · subst e
    exact .inl ⟨(m3.rest _ ne).symm, (m2.rest _ ne).symm, (m1.rest _ (Ne.symm xy)).symm,
      (m4.rest _ (Ne.symm xy)).symm⟩
  · by_cases e' : y = j
    · subst e'
      exact .inl ⟨(m3.rest _ xy).symm, (m2.rest _ xy).symm, (m1.rest _ (Ne.symm ne)).symm,
        (m4.rest _ (Ne.symm ne)).symm⟩
    · exact .inr ⟨(m1.rest _ e).symm, (m4.rest _ e).symm, (m3.rest _ e').symm, (m2.rest _ e').symm⟩

end Slides

/-- The slider `h` can be added to the legal poses `Q` to give the legal poses `P`. In `Q` the
slider rests at 0 and the bars `x` and `y` are never in `U` and `V` at the same time. In `P` the
slider has two positions, and at 0 the bar `x` is not in `U`, at 1 the bar `y` is not in `V`. The
other conditions `S` do not look at the slider. -/
structure Adds [DecidableEq J] (P Q : (J → Nat) → Prop) (h x y : J) (U V : Nat → Prop)
    (S : (J → Nat) → Prop) : Prop where
  hx : x ≠ h
  hy : y ≠ h
  xy : x ≠ y
  blind : ∀ p a, S (put h a p) ↔ S p
  new : ∀ p, P p ↔ S p ∧ (p h = 0 ∧ ¬ U (p x) ∨ p h = 1 ∧ ¬ V (p y))
  old : ∀ p, Q p ↔ S p ∧ p h = 0 ∧ ¬ (U (p x) ∧ V (p y))

section One

variable [DecidableEq J] {P Q : (J → Nat) → Prop} {h x y : J} {U V : Nat → Prop}
  {S : (J → Nat) → Prop} {p q r s : J → Nat} {i j : J}

/-- The slider may be at `a` while the other bars are as in `p`. -/
def May (x y : J) (U V : Nat → Prop) (a : Nat) (p : J → Nat) : Prop :=
  a = 0 ∧ ¬ U (p x) ∨ a = 1 ∧ ¬ V (p y)

theorem Adds.put_legal (D : Adds P Q h x y U V S) (o : Q p) {a : Nat} (m : May x y U V a p) :
    P (put h a p) := by
  rw [D.new, D.blind, put_same, put_other D.hx, put_other D.hy]
  exact ⟨((D.old p).1 o).1, m⟩

theorem Adds.over (D : Adds P Q h x y U V S) (o : Q p) {a : Nat} (m : May x y U V a p) :
    Over (poses P) (fun p => put h 0 p) p (put h a p) :=
  ⟨D.put_legal o m, by show put h 0 (put h a p) = p; rw [put_put, put_eq ((D.old p).1 o).2.1]⟩

/-- A pose over `p` is `p` with a legal position of the slider. -/
theorem Adds.shape (D : Adds P Q h x y U V S)
    (o : Over (poses P) (fun p => put h 0 p) p q) : ∃ a, May x y U V a p ∧ q = put h a p := by
  obtain ⟨o, rfl⟩ := o
  refine ⟨q h, ?_, by rw [put_put, put_self]⟩
  have := ((D.new q).1 o).2
  show q h = 0 ∧ ¬ U (put h 0 q x) ∨ q h = 1 ∧ ¬ V (put h 0 q y)
  rw [put_other D.hx, put_other D.hy]; exact this

theorem Adds.moved (D : Adds P Q h x y U V S) (o : Q p) (o' : Q q) (m : Slide i p q) : i ≠ h := by
  rintro rfl
  have := m.one
  have := ((D.old p).1 o).2.1
  have := ((D.old q).1 o').2.1
  omega

open Classical in
/-- **One slider.** Forgetting the slider is a tight reading. -/
theorem Adds.tight (D : Adds P Q h x y U V S) : Tight (poses P) (poses Q) fun p => put h 0 p where
  fit {p} o := by
    have o := (D.new p).1 o
    refine (D.old _).2 ⟨(D.blind _ _).2 o.1, put_same _ _ _, ?_⟩
    rw [put_other D.hx, put_other D.hy]
    rintro ⟨u, v⟩
    rcases o.2 with k | k
    · exact k.2 u
    · exact k.2 v
  move _ _ := fun ⟨i, m⟩ => by
    by_cases e : i = h
    · subst e; exact .inl (put_slide_self 0 m).symm
    · exact .inr ⟨i, slide_put 0 m e⟩
  down _ _ _ _ := fun ⟨i, j, ne, m1, m2, m3, m4⟩ => by
    by_cases e : i = h
    · subst e; exact .inl ⟨(put_slide_self 0 m1).symm, put_slide_self 0 m4⟩
    · by_cases e' : j = h
      · subst e'; exact .inr (.inl ⟨(put_slide_self 0 m2).symm, (put_slide_self 0 m3).symm⟩)
      · exact .inr (.inr ⟨i, j, ne, slide_put 0 m1 e, slide_put 0 m2 e', slide_put 0 m3 e',
          slide_put 0 m4 e⟩)
  fiber p o := by
    have some : ∃ c, May x y U V c p := by
      by_cases u : U (p x)
      · exact ⟨1, .inr ⟨rfl, fun v => ((D.old p).1 o).2.2 ⟨u, v⟩⟩⟩
      · exact ⟨0, .inl ⟨rfl, u⟩⟩
    obtain ⟨c, hc⟩ := some
    have small : ∀ {a}, May x y U V a p → a ≤ 1 := by
      intro a m; rcases m with m | m <;> omega
    refine Simple.push (T := fun q => q = put h c p) (.point rfl fun _ h => h)
      (fun q e => e ▸ D.over o hc) (fun _ => put h c p) (fun _ _ => rfl) ?_ ?_
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := D.shape hq
      have := small ha; have := small hc
      by_cases e : a = c
      · exact .inl (by rw [e])
      · exact .inr ⟨h, put_slide (by omega) p⟩
    · rintro q r hq hr ⟨i, m⟩
      obtain ⟨a, ha, rfl⟩ := D.shape hq
      obtain ⟨b, hb, rfl⟩ := D.shape hr
      have := small ha; have := small hb; have := small hc
      have ne : a ≠ b := by rintro rfl; have := m.one; omega
      refine .inl ⟨rfl, ?_⟩
      have : a = c ∨ b = c := by omega
      rcases this with e | e
      · exact .inl (by rw [e])
      · exact .inr (by rw [e])
  edge {p q} o o' := fun ⟨i, m⟩ => by
    have e := D.moved o o' m
    have common : ∃ c, May x y U V c p ∧ May x y U V c q := by
      have k := ((D.old p).1 o).2.2
      have k' := ((D.old q).1 o').2.2
      by_cases u : U (p x) ∨ U (q x)
      · by_cases v : V (p y) ∨ V (q y)
        · exfalso
          by_cases c : i = x
          · subst c
            have : q y = p y := m.rest y (Ne.symm D.xy)
            rw [this] at v k'
            have v : V (p y) := v.elim id id
            exact u.elim (fun u => k ⟨u, v⟩) fun u => k' ⟨u, v⟩
          · have : q x = p x := m.rest x (Ne.symm c)
            rw [this] at u k'
            have u : U (p x) := u.elim id id
            exact v.elim (fun v => k ⟨u, v⟩) fun v => k' ⟨u, v⟩
        · exact ⟨1, .inr ⟨rfl, fun w => v (.inl w)⟩, .inr ⟨rfl, fun w => v (.inr w)⟩⟩
      · exact ⟨0, .inl ⟨rfl, fun w => u (.inl w)⟩, .inl ⟨rfl, fun w => u (.inr w)⟩⟩
    obtain ⟨c, h1, h2⟩ := common
    exact ⟨_, _, D.over o h1, D.over o' h2, i, slide_put c m e⟩
  ladder {p p' q q' r r'} := fun ⟨i, m⟩ c d => by
    have o : Q p := by
      have := (D.new _).1 c.start.1
      refine (D.old p).2 ?_
      obtain ⟨a, ha, -⟩ := D.shape c.start
      have e0 : put h 0 q = p := c.start.2
      refine ⟨by rw [← e0, D.blind]; exact this.1, by rw [← e0, put_same], ?_⟩
      rintro ⟨u, v⟩
      rcases ha with k | k
      · exact k.2 u
      · exact k.2 v
    have o' : Q p' := by
      have := (D.new _).1 c.stop.1
      refine (D.old p').2 ?_
      obtain ⟨a, ha, -⟩ := D.shape c.stop
      have e0 : put h 0 q' = p' := c.stop.2
      refine ⟨by rw [← e0, D.blind]; exact this.1, by rw [← e0, put_same], ?_⟩
      rintro ⟨u, v⟩
      rcases ha with k | k
      · exact k.2 u
      · exact k.2 v
    have ih := D.moved o o' m
    have same : ∀ {a b : Nat}, (∃ k, Slide k (put h a p) (put h b p')) → a = b := by
      rintro a b ⟨k, n⟩
      by_cases e : k = h
      · subst e
        have := n.rest i ih
        rw [put_other ih, put_other ih] at this
        have := m.one
        omega
      · have := n.rest h (Ne.symm e)
        rw [put_same, put_same] at this
        exact this.symm
    obtain ⟨a, ha, rfl⟩ := D.shape c.start
    obtain ⟨a', ha', rfl⟩ := D.shape c.stop
    obtain ⟨b, hb, rfl⟩ := D.shape d.start
    obtain ⟨b', hb', rfl⟩ := D.shape d.stop
    obtain rfl := same c.step
    obtain rfl := same d.step
    by_cases e : a = b
    · subst e; exact .refl c
    · have near : b = a+1 ∨ a = b+1 := by
        rcases ha with k | k <;> rcases hb with l | l <;> omega
      refine ⟨[put h b p], [put h b p'], .move c.start ⟨h, put_slide near p⟩ (.stop d.start),
        .move c.stop ⟨h, put_slide near p'⟩ (.stop d.stop), ?_⟩
      exact (Deform.square (A := (poses P).on fun t => P t ∧ (put h 0 t = p ∨ put h 0 t = p')) []
        ⟨i, h, ih, slide_put a m ih, put_slide near p', put_slide near p, slide_put b m ih⟩
        ⟨c.stop.1, .inr c.stop.2⟩ ⟨d.stop.1, .inr d.stop.2⟩ ⟨d.start.1, .inl d.start.2⟩).symm
  up {p q r s} op oq or' os := fun ⟨i, j, ne, m1, m2, m3, m4⟩ => by
    have hi := D.moved op oq m1
    have hj := D.moved oq or' m2
    have common : ∃ c, May x y U V c p ∧ May x y U V c q ∧ May x y U V c r ∧ May x y U V c s := by
      have k1 := ((D.old p).1 op).2.2
      have k2 := ((D.old q).1 oq).2.2
      have k3 := ((D.old r).1 or').2.2
      have k4 := ((D.old s).1 os).2.2
      have key : (¬ U (p x) ∧ ¬ U (q x) ∧ ¬ U (r x) ∧ ¬ U (s x)) ∨
          (¬ V (p y) ∧ ¬ V (q y) ∧ ¬ V (r y) ∧ ¬ V (s y)) := by
        rcases square_sides D.xy ne m1 m2 m3 m4 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · rw [← e1, ← e2, ← e3, ← e4]
          rw [← e3] at k2; rw [← e2, ← e4] at k3; rw [← e1] at k4
          by_cases u1 : U (p x) <;> by_cases u2 : U (q x) <;> by_cases v1 : V (p y) <;>
            by_cases v2 : V (s y) <;> simp_all
        · rw [← e1, ← e2, ← e3, ← e4]
          rw [← e1] at k2; rw [← e2, ← e4] at k3; rw [← e3] at k4
          by_cases u1 : U (p x) <;> by_cases u2 : U (s x) <;> by_cases v1 : V (p y) <;>
            by_cases v2 : V (q y) <;> simp_all
      rcases key with ⟨u1, u2, u3, u4⟩ | ⟨v1, v2, v3, v4⟩
      · exact ⟨0, .inl ⟨rfl, u1⟩, .inl ⟨rfl, u2⟩, .inl ⟨rfl, u3⟩, .inl ⟨rfl, u4⟩⟩
      · exact ⟨1, .inr ⟨rfl, v1⟩, .inr ⟨rfl, v2⟩, .inr ⟨rfl, v3⟩, .inr ⟨rfl, v4⟩⟩
    obtain ⟨c, h1, h2, h3, h4⟩ := common
    exact ⟨_, _, _, _, D.over op h1, D.over oq h2, D.over or' h3, D.over os h4, i, j, ne,
      slide_put c m1 hi, slide_put c m2 hj, slide_put c m3 hj, slide_put c m4 hi⟩

end One
