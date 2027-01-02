-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import C

namespace ThickRope
open Motion

variable {P V K : Type}

/-! #### A ring on a rope makes no round tour -/

section converse
variable {R : Room V P} {law : Law V} {L : Nat}

/-- The ring has just come to a new sign. -/
def Fresh (R : Room V P) : List V → Prop
  | v :: u :: _ => R.sign u ≠ R.sign v
  | _ => True

/-- Pulling in the rope while the sign stays the same. -/
theorem fresh_below : ∀ {l : List V} {v : V}, Laid R.door law R.hole (v :: l) →
    ∃ w m, Laid R.door law R.hole (w :: m) ∧ Fresh R (w :: m) ∧ R.sign w = R.sign v ∧
      m.length ≤ l.length
  | [], v, h => ⟨v, [], h, trivial, rfl, Nat.le_refl _⟩
  | u :: l, v, h => by
    by_cases e : R.sign u = R.sign v
    · obtain ⟨w, m, a, b, c, d⟩ := fresh_below (Laid.suffix (m := [v]) h)
      exact ⟨w, m, a, b, c.trans e, Nat.le_succ_of_le d⟩
    · exact ⟨v, u :: l, h, e, rfl, Nat.le_refl _⟩

/-- From a fresh place one move leads back to the sign before, and to other signs only with a longer
rope. -/
theorem longer {r : (tether R law L).State} {v : V} {m : List V} (er : r.1 = v :: m)
    (fresh : Fresh R (v :: m)) {q : P} (other : ∀ u n, m = u :: n → R.sign u ≠ q)
    {k : Nat} {t : (tether R law L).State} (p : (tether R law L).Play r k t) :
    (k = 0 → ∃ a, t.1 = a ++ v :: m ∧ ∀ x ∈ a, R.sign x = R.sign v) ∧
    (k = 1 → (tether R law L).look t = q → ∃ u n, Laid R.door law R.hole (u :: n) ∧
      n.length ≤ L ∧ Fresh R (u :: n) ∧ R.sign u = q ∧ m.length < n.length) := by
  induction p with
  | stay => exact ⟨fun _ => ⟨[], er, by simp⟩, fun h => absurd h (by decide)⟩
  | @still k b c _ h e ih =>
    refine ⟨fun zero => ?_, fun one look => ih.2 one (e ▸ look)⟩
    obtain ⟨a, eb, all⟩ := ih.1 zero
    rcases h with ⟨w, h⟩ | ⟨w, h⟩
    · refine ⟨w :: a, by rw [h, eb]; rfl, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx
        have e : R.sign (c.1.headD R.hole) = R.sign (b.1.headD R.hole) := e
        rw [h, eb] at e
        cases a with
        | nil => exact e
        | cons y a => exact e.trans (all y (List.mem_cons_self _ _))
      · exact all x hx
    · cases a with
      | cons y a =>
        rw [eb] at h
        exact ⟨a, (List.cons.inj h).2.symm, fun x hx => all x (List.mem_cons_of_mem _ hx)⟩
      | nil =>
        exfalso
        rw [eb] at h
        have h := (List.cons.inj h).2
        have e : R.sign (c.1.headD R.hole) = R.sign (b.1.headD R.hole) := e
        obtain ⟨u, n, ec⟩ := List.exists_cons_of_ne_nil c.2.1.ne_nil
        rw [eb, ec] at e
        rw [h, ec] at fresh
        exact fresh e
  | @turn k b c _ h e ih =>
    refine ⟨fun zero => absurd zero (Nat.succ_ne_zero _), fun one look => ?_⟩
    obtain ⟨a, eb, all⟩ := ih.1 (by omega)
    have e : R.sign (c.1.headD R.hole) ≠ R.sign (b.1.headD R.hole) := e
    have look : R.sign (c.1.headD R.hole) = q := look
    rcases h with ⟨w, h⟩ | ⟨w, h⟩
    · have hc := c.2
      rw [h] at hc e look
      obtain ⟨u, n, ebu⟩ := List.exists_cons_of_ne_nil b.2.1.ne_nil
      refine ⟨w, b.1, hc.1, by have := hc.2; simp only [List.length_cons] at this; omega, ?_,
        look, ?_⟩
      · rw [ebu] at e ⊢
        exact fun x => e x.symm
      · rw [eb]
        simp only [List.length_append, List.length_cons]
        omega
    · exfalso
      obtain ⟨u, n, ec⟩ := List.exists_cons_of_ne_nil c.2.1.ne_nil
      rw [eb] at h
      cases a with
      | nil =>
        have h := (List.cons.inj h).2
        rw [ec] at look h
        exact other u n h look
      | cons y a =>
        have h := (List.cons.inj h).2
        rw [← h, eb] at e
        cases a with
        | nil => exact e (all y (List.mem_cons_self _ _)).symm
        | cons z a =>
          exact e ((all z (by simp)).trans (all y (List.mem_cons_self _ _)).symm)

/-- Each position of a round tour has two different neighbors on it. -/
theorem two_ways {Z : Puzzle P} (rev : Reversible Z) {b p : P} {l : List P}
    (h : Laid Z.move Thick b (p :: l)) (long : 2 ≤ l.length) (back : Z.move p b) :
    ∀ x ∈ p :: l, ∃ y z, y ≠ z ∧ y ∈ p :: l ∧ z ∈ p :: l ∧ Z.move x y ∧ Z.move x z := by
  have step : ∀ {m n : List P} {x y : P}, Laid Z.move Thick b (m ++ x :: y :: n) → Z.move y x := by
    intro m n x y h
    have h := h.suffix
    cases h with | pay _ d _ => exact d
  intro x hx
  have nd := h.nodup
  obtain ⟨m, n, e⟩ := List.append_of_mem hx
  obtain ⟨f, ef⟩ := h.last
  have len := congrArg List.length e
  simp only [List.length_append, List.length_cons] at len
  rcases List.eq_nil_or_concat m with em | ⟨m', z, em⟩
  · subst em
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    match l, long with
    | y :: w :: l, _ =>
      have hb : b ∈ w :: l := by
        have : p :: y :: w :: l = f ++ [b] := ef
        match f, this with
        | [], this => simp at this
        | [_], this => simp at this
        | _ :: _ :: f, this =>
          simp only [List.cons_append, List.cons.injEq] at this
          rw [this.2.2]; simp
      refine ⟨y, b, ?_, by simp, ?_, rev _ _ (step (m := []) h), back⟩
      · intro ey
        have := (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1
        exact this (ey ▸ hb)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  · rw [em] at e
    have e' : p :: l = m' ++ z :: x :: n := by rw [e]; simp
    have zx : Z.move x z := step (e' ▸ h)
    have zin : z ∈ p :: l := by rw [e']; simp
    cases n with
    | nil =>
      have xb : x = b := by
        rw [ef] at e'
        have : f ++ [b] = (m' ++ [z]) ++ [x] := by rw [e']; simp
        have := List.append_inj_right' this rfl
        simpa using this.symm
      refine ⟨z, p, ?_, zin, List.mem_cons_self _ _, zx, by rw [xb]; exact rev _ _ back⟩
      intro zp
      cases m' with
      | nil =>
        rw [em] at len
        simp at len
        omega
      | cons w m' =>
        have e'' := List.cons.inj e'
        exact (List.nodup_cons.1 nd).1 (by rw [← zp, e''.2]; simp)
    | cons y n =>
      refine ⟨z, y, ?_, zin, by rw [e]; simp, zx, rev _ _ (step (e ▸ h))⟩
      intro zy
      have := (List.nodup_cons.1 (Laid.suffix (e' ▸ h)).nodup).1
      exact this (by rw [zy]; simp)

/-- **The rope takes every round tour away.** -/
theorem no_loop {Z : Puzzle P} (is : (tether R law L).Is Z) (rev : Reversible Z) : ¬ Loop Z := by
  intro ⟨b, p, l, h, long, back⟩
  have two := two_ways rev h long back
  have climb : ∀ n, ∃ v m, Laid R.door law R.hole (v :: m) ∧ m.length ≤ L ∧ Fresh R (v :: m) ∧
      R.sign v ∈ p :: l ∧ n ≤ m.length := by
    intro n
    induction n with
    | zero =>
      obtain ⟨⟨s, hs, len⟩, e⟩ := is.shows p
      obtain ⟨v, m, rfl⟩ := List.exists_cons_of_ne_nil hs.ne_nil
      obtain ⟨w, m', a, b, c, d⟩ := fresh_below hs
      have e : R.sign v = p := e
      simp only [List.length_cons] at len
      exact ⟨w, m', a, by omega, b, by rw [c, e]; exact List.mem_cons_self _ _, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨v, m, a, len, fresh, on, le⟩ := ih
      obtain ⟨y, z, diff, hy, hz, my, mz⟩ := two _ on
      have : ∃ q, q ∈ p :: l ∧ Z.move (R.sign v) q ∧ ∀ u n, m = u :: n → R.sign u ≠ q := by
        cases m with
        | nil => exact ⟨y, hy, my, fun _ _ h => by cases h⟩
        | cons u m =>
          by_cases e : R.sign u = y
          · refine ⟨z, hz, mz, fun w n h => ?_⟩
            rw [← (List.cons.inj h).1, e]; exact diff
          · refine ⟨y, hy, my, fun w n h => ?_⟩
            rw [← (List.cons.inj h).1]; exact e
      obtain ⟨q, hq, mq, other⟩ := this
      obtain ⟨t, play, e⟩ := (is.same ⟨v :: m, a, by simpa using len⟩ 1 q).2
        (.move .stay mq)
      obtain ⟨u, n', a', b', c', d', e'⟩ := (longer rfl fresh other play).2 rfl e
      exact ⟨u, n', a', b', c', by rw [d']; exact hq, by omega⟩
  obtain ⟨_, m, _, len, _, _, le⟩ := climb (L + 1)
  omega

end converse
end ThickRope
#print axioms ThickRope.no_loop
