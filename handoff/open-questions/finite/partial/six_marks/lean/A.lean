-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-- Six gaps between successive marks, in clockwise order. -/
structure Six where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

namespace Six

/-- Number of sites on the wheel. -/
def size (g : Six) : Int := g.a + g.b + g.c + g.d + g.e + g.f

def Pos (g : Six) : Prop := 0 < g.a ∧ 0 < g.b ∧ 0 < g.c ∧ 0 < g.d ∧ 0 < g.e ∧ 0 < g.f

/-- Is the site `y` marked? Sites are counted modulo the size, and one mark is at zero. -/
def mark (g : Six) (y : Int) : Bool :=
  decide (y % g.size = 0 ∨ y % g.size = g.a ∨ y % g.size = g.a + g.b ∨
    y % g.size = g.a + g.b + g.c ∨ y % g.size = g.a + g.b + g.c + g.d ∨
    y % g.size = g.a + g.b + g.c + g.d + g.e)

/-- The bit seen at signed displacement `t` from start `x`, inserted either way round. -/
def read (g : Six) (x : Int) (fwd : Bool) (t : Int) : Bool :=
  g.mark (if fwd then x + t else x - t)

end Six

/-- A reader after its first free bit. It stops with an answer (starting site and direction),
or turns one click and continues according to the new bit. -/
inductive Plan where
  | done (x : Int) (fwd : Bool)
  | go (right : Bool) (blank marked : Plan)

namespace Plan

def next (right : Bool) (t : Int) : Int := if right then t + 1 else t - 1

/-- Number of clicks used when the dial shows `f`. -/
def cost (f : Int → Bool) : Plan → Int → Nat
  | done _ _, _ => 0
  | go r b m, t => 1 + bif f (next r t) then cost f m (next r t) else cost f b (next r t)

/-- Displacement at the stop. -/
def final (f : Int → Bool) : Plan → Int → Int
  | done _ _, t => t
  | go r b m, t => bif f (next r t) then final f m (next r t) else final f b (next r t)

/-- Answer given at the stop. -/
def answer (f : Int → Bool) : Plan → Int → Int × Bool
  | done x d, _ => (x, d)
  | go r b m, t => bif f (next r t) then answer f m (next r t) else answer f b (next r t)

/-- Displacement after `k` clicks. -/
def pos (f : Int → Bool) : Plan → Int → Nat → Int
  | done _ _, t, _ => t
  | go _ _ _, t, 0 => t
  | go r b m, t, k+1 =>
      bif f (next r t) then pos f m (next r t) k else pos f b (next r t) k

theorem pos_zero (f : Int → Bool) (p : Plan) (t : Int) : pos f p t 0 = t := by
  cases p <;> rfl

theorem pos_step (f : Int → Bool) (p : Plan) :
    ∀ t k, pos f p t (k+1) ≤ pos f p t k + 1 ∧ pos f p t k ≤ pos f p t (k+1) + 1 := by
  induction p with
  | done => intro t k; simp only [pos]; omega
  | go r b m hb hm =>
    intro t k
    cases k with
    | zero =>
      simp only [pos, pos_zero]
      cases f (next r t) <;> cases r <;> simp [next] <;> omega
    | succ k =>
      simp only [pos]
      cases f (next r t)
      · exact hb _ k
      · exact hm _ k

theorem pos_final (f : Int → Bool) (p : Plan) :
    ∀ t k, cost f p t ≤ k → pos f p t k = final f p t := by
  induction p with
  | done => intro t k _; rfl
  | go r b m hb hm =>
    intro t k h
    cases k with
    | zero => simp only [cost] at h; omega
    | succ k =>
      simp only [pos, final, cost] at h ⊢
      revert h
      cases f (next r t) <;> intro h
      · exact hb _ k (by simpa using by simp at h; omega)
      · exact hm _ k (by simpa using by simp at h; omega)

theorem pos_causal (f f' : Int → Bool) (p : Plan) :
    ∀ t k, (∀ j, j ≤ k → f (pos f p t j) = f' (pos f p t j)) →
      ∀ j, j ≤ k+1 → pos f' p t j = pos f p t j := by
  induction p with
  | done => intros; rfl
  | go r b m hb hm =>
    intro t k h j hj
    cases j with
    | zero => rfl
    | succ j =>
      cases k with
      | zero =>
        have : j = 0 := by omega
        subst this
        simp only [pos, pos_zero]
        cases f (next r t) <;> cases f' (next r t) <;> rfl
      | succ k =>
        have h1 := h 1 (by omega)
        have h2 : ∀ j, j ≤ k → f (pos f (go r b m) t (j+1)) = f' (pos f (go r b m) t (j+1)) :=
          fun j hj => h (j+1) (by omega)
        simp only [pos] at h1 h2 ⊢
        have e : f (next r t) = f' (next r t) := by
          cases hh : f (next r t) <;> rw [hh] at h1 <;> simp only [cond, pos_zero] at h1 <;>
            rw [← h1, hh]
        rw [← e]
        revert h2
        cases f (next r t) <;> intro h2
        · exact hb _ k h2 j (by omega)
        · exact hm _ k h2 j (by omega)

theorem answer_causal (f f' : Int → Bool) (p : Plan) :
    ∀ t, (∀ j, f (pos f p t j) = f' (pos f p t j)) → answer f' p t = answer f p t := by
  induction p with
  | done => intros; rfl
  | go r b m hb hm =>
    intro t h
    have h1 := h 1
    have h2 : ∀ j, f (pos f (go r b m) t (j+1)) = f' (pos f (go r b m) t (j+1)) :=
      fun j => h (j+1)
    simp only [pos, answer] at h1 h2 ⊢
    have e : f (next r t) = f' (next r t) := by
      cases hh : f (next r t) <;> rw [hh] at h1 <;> simp only [cond, pos_zero] at h1 <;>
        rw [← h1, hh]
    rw [← e]
    revert h2
    cases f (next r t) <;> intro h2
    · exact hb _ h2
    · exact hm _ h2

end Plan

/-- `R` identifies start and direction from every setting, restores the wheel, and never uses
more than `B` clicks. `R` receives the first free bit. -/
def Solves (g : Six) (R : Bool → Plan) (B : Nat) : Prop :=
  ∀ x fwd, 0 ≤ x → x < g.size →
    (R (g.read x fwd 0)).cost (g.read x fwd) 0 ≤ B ∧
    (R (g.read x fwd 0)).final (g.read x fwd) 0 % g.size = 0 ∧
    (R (g.read x fwd 0)).answer (g.read x fwd) 0 = (x, fwd)

/-! ### Motion seen from outside -/

/-- `f` is what the wheel shows from setting `s`. -/
def Shows (g : Six) (f : Int → Bool) (s : Int × Bool) : Prop :=
  0 ≤ s.1 ∧ s.1 < g.size ∧ ∀ j, f j = g.read s.1 s.2 j

structure Walk (g : Six) (B : Nat) where
  X : (Int → Bool) → Nat → Int
  zero : ∀ f, X f 0 = 0
  step : ∀ f k, X f (k+1) ≤ X f k + 1 ∧ X f k ≤ X f (k+1) + 1
  causal : ∀ f f' k, (∀ j, j ≤ k → f (X f j) = f' (X f j)) → ∀ j, j ≤ k+1 → X f' j = X f j
  home : ∀ f s, Shows g f s → X f B = 0
  sep : ∀ f f' s s', Shows g f s → Shows g f' s' → s ≠ s' → ∃ k, k ≤ B ∧ f (X f k) ≠ f' (X f k)

theorem final_le (f : Int → Bool) (p : Plan) :
    ∀ t, p.final f t ≤ t + p.cost f t ∧ t ≤ p.final f t + p.cost f t := by
  induction p with
  | done => intro t; simp [Plan.final, Plan.cost]
  | go r b m hb hm =>
    intro t
    have h1 := hb (Plan.next r t)
    have h2 := hm (Plan.next r t)
    simp only [Plan.final, Plan.cost]
    cases f (Plan.next r t) <;> cases r <;> simp [Plan.next] at * <;> omega

theorem emod_small {x n : Int} (h : x % n = 0) (h1 : -n < x) (h2 : x < n) : x = 0 := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  have hn : 0 < n := by omega
  by_cases k0 : k = 0
  · subst k0; simpa using hk
  · by_cases kp : 1 ≤ k
    · have := Int.mul_le_mul_of_nonneg_left kp (Int.le_of_lt hn); omega
    · have : k ≤ -1 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hn); omega

def walk (g : Six) (R : Bool → Plan) (B : Nat) (hs : Solves g R B) (hB : (B : Int) < g.size) :
    Walk g B where
  X f k := (R (f 0)).pos f 0 k
  zero f := Plan.pos_zero _ _ _
  step f k := Plan.pos_step _ _ _ _
  causal f f' k h j hj := by
    have h0 := h 0 (Nat.zero_le _)
    simp only [Plan.pos_zero] at h0
    show (R (f' 0)).pos f' 0 j = _
    rw [← h0]
    exact Plan.pos_causal f f' _ 0 k h j hj
  home f s h := by
    have hf : f = g.read s.1 s.2 := funext h.2.2
    subst hf
    obtain ⟨h1, h2, _⟩ := hs s.1 s.2 h.1 h.2.1
    show Plan.pos _ _ _ _ = _
    rw [Plan.pos_final _ _ _ _ h1]
    have := final_le (g.read s.1 s.2) (R (g.read s.1 s.2 0)) 0
    exact emod_small h2 (by omega) (by omega)
  sep f f' s s' h h' hne := by
    have hf : f = g.read s.1 s.2 := funext h.2.2
    have hf' : f' = g.read s'.1 s'.2 := funext h'.2.2
    obtain ⟨h1, _, h3⟩ := hs s.1 s.2 h.1 h.2.1
    obtain ⟨_, _, h3'⟩ := hs s'.1 s'.2 h'.1 h'.2.1
    rw [← hf] at h1 h3
    rw [← hf'] at h3'
    apply Classical.byContradiction
    intro hc
    have all : ∀ k, f ((R (f 0)).pos f 0 k) = f' ((R (f 0)).pos f 0 k) := by
      intro k
      by_cases hk : k ≤ B
      · exact Classical.byContradiction fun hx => hc ⟨k, hk, hx⟩
      · have e1 := Plan.pos_final f (R (f 0)) 0 k (by omega)
        have e2 := Plan.pos_final f (R (f 0)) 0 B h1
        rw [e1, ← e2]
        exact Classical.byContradiction fun hx => hc ⟨B, Nat.le_refl _, hx⟩
    have h0 := all 0
    rw [Plan.pos_zero] at h0
    have := Plan.answer_causal f f' _ 0 all
    rw [h0, h3', ← h0, h3] at this
    exact hne (by cases s; cases s'; simpa using this.symm)

namespace Walk

variable {g : Six} {B : Nat} (W : Walk g B)

theorem lip (f : Int → Bool) (i : Nat) : ∀ k, W.X f (i+k) ≤ W.X f i + k ∧ W.X f i ≤ W.X f (i+k) + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have := W.step f (i+k)
    rw [← Nat.add_assoc]
    omega

theorem lip' (f : Int → Bool) {i j : Nat} (h : i ≤ j) :
    W.X f j ≤ W.X f i + (j - i : Nat) ∧ W.X f i ≤ W.X f j + (j - i : Nat) := by
  have := W.lip f i (j - i)
  rwa [Nat.add_sub_cancel' h] at this

/-- Two visited displacements are at most half the budget apart. -/
theorem span {f s} (h : Shows g f s) {i j : Nat} (hi : i ≤ B) (hj : j ≤ B) :
    2 * (W.X f i - W.X f j) ≤ B := by
  have h0 := W.zero f
  have hB := W.home f s h
  have a1 := W.lip' f (Nat.zero_le i)
  have a2 := W.lip' f (Nat.zero_le j)
  have b1 := W.lip' f hi
  have b2 := W.lip' f hj
  by_cases c : i ≤ j
  · have := W.lip' f c; omega
  · have := W.lip' f (show j ≤ i by omega); omega

def mirror : Walk g B where
  X f k := - W.X (fun j => f (-j)) k
  zero f := by show -W.X _ 0 = 0; rw [W.zero]; rfl
  step f k := by
    have := W.step (fun j => f (-j)) k
    show - _ ≤ - _ + 1 ∧ - _ ≤ - _ + 1
    revert this
    generalize W.X (fun j => f (-j)) (k+1) = u
    generalize W.X (fun j => f (-j)) k = v
    omega
  causal f f' k h j hj := by
    have := W.causal (fun j => f (-j)) (fun j => f' (-j)) k h j hj
    show - _ = - _
    rw [this]
  home f s h := by
    show - _ = (0:Int)
    rw [W.home (fun j => f (-j)) (s.1, !s.2)]; rfl
    refine ⟨h.1, h.2.1, fun j => ?_⟩
    show f (-j) = _
    rw [h.2.2]
    cases s.2 <;> simp [Six.read, Int.sub_eq_add_neg]
  sep f f' s s' h h' hne := by
    have key : ∀ (f : Int → Bool) s, Shows g f s → Shows g (fun j => f (-j)) (s.1, !s.2) := by
      intro f s h
      refine ⟨h.1, h.2.1, fun j => ?_⟩
      show f (-j) = _
      rw [h.2.2]
      cases s.2 <;> simp [Six.read, Int.sub_eq_add_neg]
    obtain ⟨k, hk, hx⟩ := W.sep _ _ _ _ (key f s h) (key f' s' h') (by
      intro e; apply hne
      cases s; cases s'; simp at e ⊢; cases e.1; revert e; cases ‹Bool› <;> cases ‹Bool› <;> simp)
    exact ⟨k, hk, hx⟩

end Walk

theorem first_fail (S : Nat → Prop) (h0 : S 0) : (∀ k, S k) ∨ ∃ K, S K ∧ ¬ S (K+1) := by
  by_cases h : ∃ K, S K ∧ ¬ S (K+1)
  · exact Or.inr h
  · left
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact Classical.byContradiction fun hk => h ⟨k, ih, hk⟩
