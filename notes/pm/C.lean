-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ### Steps around the polygon -/

/-- Corner b is s steps on from corner a, going round the polygon with m corners once at most. -/
def Steps (m a s b : Nat) : Prop := a < m ∧ b < m ∧ (b = a + s ∨ b + m = a + s)

theorem around_steps {m a s b : Nat} (h : Steps m a s b) (hs : 2 * s ≤ m) : around m a b = s := by
  obtain ⟨ha, hb, h | h⟩ := h
  · subst h; unfold around; omega
  · have : a = b + m - s := by omega
    subst this; unfold around; omega

theorem around_half (m a b : Nat) : 2 * around m a b ≤ m := by
  unfold around; omega

theorem around_join {m a b e s r : Nat} (h : Steps m a s b) (g : Steps m b r e)
    (few : 2 * (s + r) ≤ m) : around m a b + around m b e = around m a e := by
  have j : Steps m a (s + r) e := by
    obtain ⟨ha, hb, h⟩ := h
    obtain ⟨_, he, g⟩ := g
    exact ⟨ha, he, by omega⟩
  rw [around_steps h (by omega), around_steps g (by omega), around_steps j few]

theorem next_steps {m j : Nat} (hm : 2 ≤ m) (hj : j < m) : Steps m j 1 (next m j) := by
  unfold next Steps; split <;> omega

theorem far_steps {m k j : Nat} (hk : k ≤ m) (hj : j < m) : Steps m j k (far m k j) := by
  unfold far Steps; split <;> omega

/-- One reading does not serve two half circles whose starts are fewer than k steps apart. -/
theorem serves_apart {m k i j s : Nat} {t : Nat → Nat → Nat} (half : 2 * k ≤ m)
    (add : ∀ a b e, a < m → b < m → e < m → around m a b + around m b e = around m a e →
      t a b + t b e = t a e)
    (one : 1 ≤ s) (few : s < k) (step : Steps m i s j)
    (si : Serves m k t i) (sj : Serves m k t j) : False := by
  have flat := si.2.1
  have moves := sj.1
  obtain ⟨hi, hj, _⟩ := id step
  have hp := next_steps (by omega : 2 ≤ m) hi
  have hq := far_steps (by omega : k ≤ m) hi
  have hr := next_steps (by omega : 2 ≤ m) hj
  clear si sj
  generalize next m i = p at *
  generalize far m k i = q at *
  generalize next m j = r at *
  have pj : Steps m p (s - 1) j := by unfold Steps at *; omega
  have jq : Steps m j (k - s) q := by unfold Steps at *; omega
  have rq : Steps m r (k - s - 1) q := by unfold Steps at *; omega
  have a1 := add p j q pj.1 hj jq.2.1 (around_join pj jq (by omega))
  have a2 := add j r q hj rq.1 rq.2.1 (around_join hr rq (by omega))
  omega
