-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion

namespace ThickRope
open Motion

variable {P V K : Type}

/-! ### A rope with slack -/

/-- `N` can do whatever `M` can do. Every play of `M` is answered by a play of `N` that shows the
same and has the same number of changes, and this goes on for ever. -/
def Within (M N : Mech P) : Prop :=
  ∃ rel : M.State → N.State → Prop, (∀ s, ∃ t, rel s t) ∧ (∀ s t, rel s t → N.look t = M.look s) ∧
    ∀ s t k s', rel s t → M.Play s k s' → ∃ t', N.Play t k t' ∧ rel s' t'

theorem Within.trans {L M N : Mech P} : Within L M → Within M N → Within L N
  | ⟨r, a, b, c⟩, ⟨r', a', b', c'⟩ => by
    refine ⟨fun s u => ∃ t, r s t ∧ r' t u, ?_, ?_, ?_⟩
    · intro s
      obtain ⟨t, x⟩ := a s
      obtain ⟨u, y⟩ := a' t
      exact ⟨u, t, x, y⟩
    · intro s u ⟨t, x, y⟩
      exact (b' _ _ y).trans (b _ _ x)
    · intro s u k s' ⟨t, x, y⟩ p
      obtain ⟨t', q, x'⟩ := c _ _ _ _ x p
      obtain ⟨u', q', y'⟩ := c' _ _ _ _ y q
      exact ⟨u', q', t', x', y'⟩

theorem Within.of_alike {M N : Mech P} : Alike M N → Within M N
  | ⟨rel, h, l, _⟩ => ⟨rel, l, fun _ _ r => h.look r, fun _ _ _ _ r p => h.forth r p⟩

/-- `M` is a part of `N`. Its states are among the states of `N` and its steps are steps of `N`. -/
structure Inside (M N : Mech P) where
  to : M.State → N.State
  look : ∀ s, N.look (to s) = M.look s
  step : ∀ s t, M.step s t → N.step (to s) (to t)

theorem Inside.play {M N : Mech P} (i : Inside M N) {s t : M.State} {k : Nat}
    (p : M.Play s k t) : N.Play (i.to s) k (i.to t) := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih (i.step _ _ h) (by rw [i.look, i.look, e])
  | turn _ h e ih => exact .turn ih (i.step _ _ h) (by rw [i.look, i.look]; exact e)

theorem Inside.within {M N : Mech P} (i : Inside M N) : Within M N :=
  ⟨fun s t => t = i.to s, fun s => ⟨_, rfl⟩, fun s t e => by rw [e, i.look],
    fun s t k s' e p => ⟨_, by rw [e]; exact i.play p, rfl⟩⟩

/-- The states fall into cells. Two states of one cell are joined in the looser mechanism `N` by a
play that shows no change. -/
def Cells {M N : Mech P} (i : Inside M N) (cell : M.State → K) : Prop :=
  ∀ s t, cell s = cell t → N.Play (i.to s) 0 (i.to t)

/-- The mechanism whose states are the cells. -/
noncomputable def cells (M : Mech P) (cell : M.State → K) : Mech P where
  State := {k : K // ∃ s, cell s = k}
  step a b := ∃ s t, cell s = a.1 ∧ cell t = b.1 ∧ M.step s t
  look a := M.look a.2.choose

/-- A part of a listed type can be listed. -/
noncomputable def listed_part [Listed K] (q : K → Prop) : Listed {k : K // q k} where
  all := (Listed.all : List K).filterMap fun k =>
    letI := Classical.propDecidable (q k)
    if h : q k then some ⟨k, h⟩ else none
  complete := fun ⟨k, h⟩ => List.mem_filterMap.2 ⟨k, Listed.complete k, by simp only [dif_pos h]⟩

theorem listed_part_size [Listed K] (q : K → Prop) :
    (listed_part q).all.length ≤ size K := by
  unfold listed_part size
  exact List.length_filterMap_le _ _

/-- **With slack there is a finite mechanism in between.** Let the strict mechanism `M` be a part of
the looser mechanism `N`. Let its states fall into finitely many cells such that within a cell the
looser one can go from each state to each other one without a visible change. Then some `F` with at
most as many states as there are cells can do everything that `M` can do, and `N` can do everything
that `F` can do. If the steps of `M` can be taken back, so can those of `F`. -/
theorem finite_between {M N : Mech P} [Listed K] (i : Inside M N) (cell : M.State → K)
    (quiet : Cells i cell) :
    ∃ (F : Mech P) (l : Listed F.State), l.all.length ≤ size K ∧ Within M F ∧ Within F N ∧
      (M.Fair → F.Fair) := by
  have see : ∀ (s : M.State) (a : (cells M cell).State), cell s = a.1 →
      (cells M cell).look a = M.look s := by
    intro s a e
    have h := (quiet s _ (e.trans a.2.choose_spec.symm)).same rfl
    rw [i.look, i.look] at h
    exact h
  refine ⟨cells M cell, listed_part _, listed_part_size _, ?_, ?_, ?_⟩
  · refine ⟨fun s a => cell s = a.1, fun s => ⟨⟨_, s, rfl⟩, rfl⟩, see, ?_⟩
    intro s a k s' r p
    induction p with
    | stay => exact ⟨a, .stay, r⟩
    | @still k b c _ h e ih =>
      obtain ⟨t, q, r'⟩ := ih
      refine ⟨⟨_, c, rfl⟩, .still q ⟨b, c, r', rfl, h⟩ ?_, rfl⟩
      rw [see b t r', see c _ rfl, e]
    | @turn k b c _ h e ih =>
      obtain ⟨t, q, r'⟩ := ih
      refine ⟨⟨_, c, rfl⟩, .turn q ⟨b, c, r', rfl, h⟩ ?_, rfl⟩
      rw [see b t r', see c _ rfl]
      exact e
  · refine ⟨fun a t => ∃ s, cell s = a.1 ∧ t = i.to s, ?_, ?_, ?_⟩
    · intro a
      exact ⟨_, _, a.2.choose_spec, rfl⟩
    · intro a t ⟨s, e, e'⟩
      rw [e', i.look, see s a e]
    · intro a t k b ⟨s, e, e'⟩ p
      rw [e']
      induction p with
      | stay => exact ⟨_, .stay, s, e, rfl⟩
      | @still k b c _ h d ih =>
        obtain ⟨_, q, u, ub, rfl⟩ := ih
        obtain ⟨v, w, vb, wc, m⟩ := h
        have q := q.trans (quiet u v (ub.trans vb.symm))
        refine ⟨_, .still q (i.step _ _ m) ?_, w, wc, rfl⟩
        rw [i.look, i.look, ← see v b vb, ← see w c wc, d]
      | @turn k b c _ h d ih =>
        obtain ⟨_, q, u, ub, rfl⟩ := ih
        obtain ⟨v, w, vb, wc, m⟩ := h
        have q := q.trans (quiet u v (ub.trans vb.symm))
        refine ⟨_, .turn q (i.step _ _ m) ?_, w, wc, rfl⟩
        rw [i.look, i.look, ← see v b vb, ← see w c wc]
        exact d
  · intro fair a b ⟨s, t, x, y, h⟩
    exact ⟨t, s, y, x, fair _ _ h⟩

/-- **A mechanism that does not depend on the last bit of slack is finite.** If the looser mechanism
can do nothing new between two states of the strict one, then the strict one plays like a mechanism
with finitely many states. -/
theorem tolerant_small {M N : Mech P} [Listed K] (i : Inside M N) (cell : M.State → K)
    (quiet : Cells i cell) (robust : ∀ s t k, N.Play (i.to s) k (i.to t) → M.Play s k t) :
    M.Small := by
  have quiet' : ∀ s t, cell s = cell t → M.Play s 0 t := fun s t e => robust s t 0 (quiet s t e)
  have see : ∀ (s : M.State) (a : (cells M cell).State), cell s = a.1 →
      (cells M cell).look a = M.look s := by
    intro s a e
    exact (quiet' s _ (e.trans a.2.choose_spec.symm)).same rfl
  refine ⟨cells M cell, ⟨listed_part _⟩, fun s a => cell s = a.1, ?_, fun s => ⟨⟨_, s, rfl⟩, rfl⟩,
    fun a => ⟨_, a.2.choose_spec⟩⟩
  apply Match.of_steps
  · intro s a e
    exact see s a e
  · intro s a s' r h
    obtain ⟨k, p, c⟩ := Mech.Play.one (M := cells M cell) (a := a) (b := ⟨_, s', rfl⟩)
      ⟨s, s', r, rfl, h⟩
    refine ⟨k, _, p, rfl, ?_, ?_⟩
    · intro e
      rcases c with c | c
      · exact c.1
      · exact absurd (by rw [see s a r, see s' _ rfl, e]) c.2
    · intro e
      rcases c with c | c
      · exact absurd (by rw [← see s a r, ← c.2, see s' _ rfl]) e
      · exact c.1
  · intro s a b r h
    obtain ⟨v, w, va, wb, m⟩ := h
    obtain ⟨k, p, c⟩ := Mech.Play.one (M := M) m
    have q := (quiet' s v (r.trans va.symm)).trans p
    rw [Nat.zero_add] at q
    refine ⟨k, w, q, wb, ?_, ?_⟩
    · intro e
      rcases c with c | c
      · exact c.1
      · exact absurd (by rw [← see v a va, ← see w b wb, e]) c.2
    · intro e
      rcases c with c | c
      · exact absurd (by rw [see v a va, see w b wb, c.2]) e
      · exact c.1

end ThickRope
#print axioms ThickRope.finite_between
#print axioms ThickRope.tolerant_small
