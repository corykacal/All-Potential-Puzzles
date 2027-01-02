-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### The moves are those of the rings -/

/-- A flag that is up, or ring `0` out, means that all rings up to there are out. -/
theorem told_out (l : Legal n X A F) : ∀ j, j + 2 < n → Told X F j → ∀ i, i ≤ j → X i = false
  | 0, _, t, i, hi => by
    have : i = 0 := by omega
    subst this
    exact t
  | j + 1, hj, t, i, hi => by
    have up : F j = true := t
    by_cases e : i = j + 1
    · subst e
      exact l.top j (by omega) up
    · exact told_out l j (by omega) (l.down j (by omega) up) i (by omega)

/-- Ring `i` can move in the Chinese rings: the ring below is on and all others below are out. -/
def Free (X : Nat → Bool) (i : Nat) : Prop := ∀ j, j < i → X j = decide (j + 1 = i)

/-- If a ring moves while all hidden plates stand still, then the rings allow it. -/
theorem legal_free (l : Legal n X A F) (m : Legal n Y A F) {i : Nat} (hi : i < n)
    (new : Y i ≠ X i) (same : ∀ j, j ≠ i → Y j = X j) : Free X i := by
  cases i with
  | zero => intro j hj; omega
  | succ k =>
    have up : A k = true := by
      cases hx : X (k + 1) with
      | true => exact l.hold k hi hx
      | false =>
        refine m.hold k hi ?_
        cases hy : Y (k + 1) with
        | true => rfl
        | false => exact absurd (hy.trans hx.symm) new
    have key : ∀ {Z : Nat → Bool}, Legal n Z A F → Z (k + 1) = false → ∀ j, j < k + 1 →
        Z j = decide (j + 1 = k + 1) := by
      intro Z lz out j hj
      by_cases e : j = k
      · subst e
        simpa using lz.prev j hi up out
      · have : decide (j + 1 = k + 1) = false := by simp; omega
        rw [this]
        cases k with
        | zero => omega
        | succ m => exact told_out lz m hi (lz.rest m hi up out) j (by omega)
    intro j hj
    cases hx : X (k + 1) with
    | false => exact key l hx j hj
    | true =>
      have hy : Y (k + 1) = false := by
        cases hy : Y (k + 1) with
        | false => rfl
        | true => exact absurd (hy.trans hx.symm) new
      rw [← same j (by omega)]
      exact key m hy j hj

/-- The latches and flags with which ring `i` may move. -/
def openLatch (X : Nat → Bool) (i j : Nat) : Bool := decide (j + 1 = i) || X (j + 1)

def openFlag (i j : Nat) : Bool := decide (j + 3 ≤ i)

theorem open_legal {i : Nat} (free : Free X i) : Legal n X (openLatch X i) (openFlag i) := by
  have told : ∀ j, j + 3 ≤ i ∨ j + 2 = i → Told X (openFlag i) j := by
    intro j hj
    cases j with
    | zero => exact (free 0 (by omega)).trans (by simp; omega)
    | succ m => exact decide_eq_true (by omega)
  constructor
  · intro j _ on
    simp [openLatch, on]
  · intro j _ up out
    have e : j + 1 = i := by simpa [openLatch, out] using up
    exact (free j (by omega)).trans (by simp [e])
  · intro j _ up out
    have e : j + 2 = i := by simpa [openLatch, out] using up
    exact told j (.inr e)
  · intro j _ up
    have e : j + 3 ≤ i := of_decide_eq_true up
    exact (free (j + 1) (by omega)).trans (by simp; omega)
  · intro j _ up
    exact told j (.inl (of_decide_eq_true up))

theorem open_same {i : Nat} (same : ∀ j, j ≠ i → Y j = X j) : openLatch Y i = openLatch X i := by
  funext j
  by_cases e : j + 1 = i
  · simp [openLatch, e]
  · simp [openLatch, same _ e]

theorem free_same {i : Nat} (free : Free X i) (same : ∀ j, j ≠ i → Y j = X j) : Free Y i :=
  fun j hj => (same j (by omega)).trans (free j hj)

