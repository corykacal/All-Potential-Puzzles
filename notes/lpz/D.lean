-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Plays are routes of the rings -/

/-- The Chinese rings with `n` rings. Ring `0` is free. Every other ring moves only while the ring
below it is on and all others below are out. -/
def rings (n : Nat) : Puzzle (Fin n → Bool) where
  move x y := ∃ i, y i ≠ x i ∧ (∀ j, j ≠ i → y j = x j) ∧
    ∀ j, j < i → x j = decide (j.1 + 1 = i.1)
  changes := by
    rintro x ⟨i, new, -⟩
    exact new rfl

theorem ringOf_at (x : Fin n → Bool) (i : Fin n) : ringOf x i.1 = x i := by
  simp [ringOf, i.2]

theorem ringOf_same {i : Fin n} (same : ∀ j, j ≠ i → y j = x j) :
    ∀ j, j ≠ i.1 → ringOf y j = ringOf x j := by
  intro j ne
  by_cases h : j < n
  · simp only [ringOf, h, dite_true]
    exact same ⟨j, h⟩ fun e => ne (congrArg Fin.val e)
  · simp [ringOf, h]

theorem free_iff {i : Fin n} :
    Free (ringOf x) i.1 ↔ ∀ j, j < i → x j = decide (j.1 + 1 = i.1) := by
  constructor
  · intro f j hj
    rw [← ringOf_at x j]
    exact f j.1 hj
  · intro f j hj
    have h : j < n := by omega
    rw [show j = (⟨j, h⟩ : Fin n).1 from rfl, ringOf_at]
    exact f ⟨j, h⟩ hj

/-- Every play of the box shows a route of the rings with as many moves. -/
theorem play_route {k : Nat} (p : Play (Written (rules n)) x h k y g) : (rings n).Route x k y := by
  induction p with
  | stay _ => exact .stay
  | hidden _ _ _ ih => exact ih
  | @visible k y g z p m ok ih =>
    obtain ⟨i, new, same⟩ := m
    refine .move ih ⟨i, new, same, free_iff.mp ?_⟩
    refine legal_free ((written_iff (names y g)).mp p.finish) ((written_iff (names z g)).mp ok) i.2
      ?_ (ringOf_same same)
    rw [ringOf_at, ringOf_at]
    exact new

/-- Every route of the rings is shown by a play between any two hidden arrangements. -/
theorem route_play {k : Nat} (r : (rings n).Route x k y) (a : Written (rules n) x h) :
    ∀ {g : Helper n → Bool}, Written (rules n) y g → Play (Written (rules n)) x h k y g := by
  induction r with
  | stay => exact fun b => hidden_joined a b
  | @move k y z _ m ih =>
    intro g b
    obtain ⟨i, new, same, free⟩ := m
    have free := free_iff.mpr free
    have same' := ringOf_same same
    have before : Written (rules n) y (hide (openLatch (ringOf y) i.1) (openFlag i.1)) :=
      (written_iff (names_hide y _ _)).mpr (open_legal free)
    have after : Written (rules n) z (hide (openLatch (ringOf y) i.1) (openFlag i.1)) := by
      refine (written_iff (names_hide z _ _)).mpr ?_
      rw [← open_same same']
      exact open_legal (free_same free same')
    exact (Play.visible (ih before) ⟨i, new, same⟩ after).trans (hidden_joined after b)

/-- Every reading of the rings occurs. -/
theorem reading_legal (x : Fin n → Bool) : ∃ h, Written (rules n) x h := by
  refine ⟨hide (atRest (ringOf x)) fun _ => false, (written_iff (names_hide x _ _)).mpr ?_⟩
  constructor
  · intro j _ on; exact on
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j _ up out; exact absurd (up.symm.trans out) (by simp)
  · intro j _ up; exact absurd up (by simp)
  · intro j _ up; exact absurd up (by simp)

