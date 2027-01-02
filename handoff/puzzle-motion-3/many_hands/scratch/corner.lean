-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! ## Contacts that block only corners

Bars on straight tracks with whole numbers as places. `L` is the set of legal poses. Only one
property is used: the median of three legal poses, taken bar by bar, is legal. Contacts that each
block a corner of the positions of two bars have it. Then all helpful steps can be made in the same
round, and doing so at every turn is fastest among all plays, also among those with detours. -/

section Corners

variable {I : Type}

/-- The middle one of three numbers. -/
def mid (a b c : Int) : Int := max (min a b) (min (max a b) c)

/-- The set of legal poses contains all medians. -/
def Middle (L : (I → Int) → Prop) : Prop :=
  ∀ x y z, L x → L y → L z → L fun i => mid (x i) (y i) (z i)

/-- The side of `a` that contains `a` itself: at or above it, or at or below it. -/
def beyond (up : Bool) (a x : Int) : Prop := if up then a ≤ x else x ≤ a

/-- A contact that blocks a corner: bar `i` beyond `a` together with bar `j` beyond `b`. -/
structure Corner (I : Type) where
  i : I
  j : I
  a : Int
  b : Int
  up : Bool
  vp : Bool

/-- The poses that meet none of the contacts. -/
def avoids (C : Corner I → Prop) (x : I → Int) : Prop :=
  ∀ c, C c → ¬ (beyond c.up c.a (x c.i) ∧ beyond c.vp c.b (x c.j))

theorem mid_beyond {u : Bool} {a x y z : Int} (h : beyond u a (mid x y z)) :
    (beyond u a x ∧ beyond u a y) ∨ (beyond u a x ∧ beyond u a z) ∨
      (beyond u a y ∧ beyond u a z) := by
  cases u <;> simp only [beyond, mid, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> omega

/-- Contacts that block corners keep medians. -/
theorem corners_middle (C : Corner I → Prop) : Middle (avoids C) := by
  intro x y z hx hy hz c m h
  have hx := hx c m
  have hy := hy c m
  have hz := hz c m
  rcases mid_beyond h.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases mid_beyond h.2 with ⟨d, e⟩ | ⟨d, e⟩ | ⟨d, e⟩ <;>
    first | exact hx ⟨by assumption, by assumption⟩ | exact hy ⟨by assumption, by assumption⟩ |
      exact hz ⟨by assumption, by assumption⟩

/-- One round of bars: every bar stays or moves by one place, and all poses in between are legal,
whichever bars move first. -/
def Cube (L : (I → Int) → Prop) (p q : I → Int) : Prop :=
  (∀ i, q i = p i ∨ q i = p i + 1 ∨ q i = p i - 1) ∧
    ∀ m : I → Int, (∀ i, m i = p i ∨ m i = q i) → L m

/-- `Lasts L k p t`: some play of `k` rounds leads from `p` to `t`. -/
inductive Lasts (L : (I → Int) → Prop) : Nat → (I → Int) → (I → Int) → Prop
  | zero {p} : L p → Lasts L 0 p p
  | succ {k p q t} : Cube L p q → Lasts L k q t → Lasts L (k + 1) p t

/-- One place nearer to `g`. -/
def toward (x g : Int) : Int := if x < g then x + 1 else if g < x then x - 1 else x

/-- Only bar `i` makes its step toward `t`. -/
def alone [DecidableEq I] (t p : I → Int) (i : I) : I → Int :=
  fun j => if j = i then toward (p i) (t i) else p j

open Classical in
/-- All helpful steps at once: every bar whose step toward `t` is legal now makes it. -/
noncomputable def together (L : (I → Int) → Prop) (t p : I → Int) : I → Int :=
  fun i => if L (alone t p i) then toward (p i) (t i) else p i

variable {L : (I → Int) → Prop} {p q t : I → Int}

/-- The poses between `p` and `together` are legal. -/
theorem together_cube (all : List I) (full : ∀ i, i ∈ all) (K : Middle L) (hp : L p) (ht : L t) :
    Cube L p (together L t p) := by
  classical
  constructor
  · intro i
    unfold together toward
    split <;> split <;> omega
  · intro m h
    have key : ∀ l : List I, L fun i => if i ∈ l then m i else p i := by
      intro l
      induction l with
      | nil => simpa using hp
      | cons i l ih =>
        by_cases e : m i = p i
        · have : (fun j => if j ∈ i :: l then m j else p j) = fun j => if j ∈ l then m j else p j := by
            funext j
            by_cases f : j = i
            · subst f; simp [e]
            · simp [f]
          rw [this]; exact ih
        · have g : m i = together L t p i := (h i).resolve_left e
          have a : L (alone t p i) := by
            apply Classical.byContradiction
            intro n
            simp only [together, if_neg n] at g
            exact e g
          have g' : m i = toward (p i) (t i) := by
            simpa only [together, if_pos a] using g
          have : (fun j => if j ∈ i :: l then m j else p j) =
              fun j => mid (if j ∈ l then m j else p j) (alone t p i j) (t j) := by
            funext j
            by_cases f : j = i
            · subst f
              have : mid (if j ∈ l then m j else p j) (toward (p j) (t j)) (t j) = m j := by
                rw [g']
                unfold toward mid
                split <;> split <;> omega
              simp [alone, this]
            · have n : m j = p j ∨ m j = toward (p j) (t j) := by
                rcases h j with h | h
                · exact Or.inl h
                · unfold together at h
                  split at h
                  · exact Or.inr h
                  · exact Or.inl h
              have : mid (if j ∈ l then m j else p j) (p j) (t j) = if j ∈ l then m j else p j := by
                unfold toward at n
                unfold mid
                split
                · rcases n with n | n
                  · omega
                  · split at n
                    · omega
                    · split at n <;> omega
                · omega
              simp [alone, f, this]
          rw [this]
          exact K _ _ _ ih a ht
    have := key all
    simpa only [full, if_true] using this

theorem Cube.first (h : Cube L p q) : L p := h.2 p fun _ => Or.inl rfl
theorem Cube.last (h : Cube L p q) : L q := h.2 q fun _ => Or.inr rfl

theorem Lasts.ends {k : Nat} (h : Lasts L k p t) : L p ∧ L t := by
  induction h with
  | zero h => exact ⟨h, h⟩
  | succ c _ ih => exact ⟨c.first, ih.2⟩

/-- Medians with two fixed legal poses turn rounds into rounds. -/
theorem Cube.fold (K : Middle L) {a : I → Int} (ha : L a) (ht : L t) (h : Cube L p q) :
    Cube L (fun i => mid (p i) (a i) (t i)) fun i => mid (q i) (a i) (t i) := by
  classical
  constructor
  · intro i
    have := h.1 i
    simp only [mid]; omega
  · intro m k
    have := K _ _ _ (h.2 (fun i => if m i = mid (p i) (a i) (t i) then p i else q i)
      fun i => by by_cases e : m i = mid (p i) (a i) (t i) <;> simp [e]) ha ht
    have e : (fun i => mid (if m i = mid (p i) (a i) (t i) then p i else q i) (a i) (t i)) = m := by
      funext i
      by_cases e : m i = mid (p i) (a i) (t i)
      · rw [if_pos e, ← e]
      · rw [if_neg e]; exact ((k i).resolve_left e).symm
    rwa [e] at this

theorem Lasts.fold (K : Middle L) {a g : I → Int} (ha : L a) (hg : L g) {k : Nat}
    (h : Lasts L k p t) :
    Lasts L k (fun i => mid (p i) (a i) (g i)) fun i => mid (t i) (a i) (g i) := by
  induction h with
  | zero h => exact .zero (K _ _ _ h ha hg)
  | succ c _ ih => exact .succ (c.fold K ha hg) ih

/-- After one round of all helpful steps at most one round less is needed. -/
theorem together_saves (all : List I) (full : ∀ i, i ∈ all) (K : Middle L) {k : Nat}
    (h : Lasts L (k + 1) p t) : Lasts L k (together L t p) t := by
  classical
  obtain ⟨hp, ht⟩ := h.ends
  have c := together_cube all full K hp ht
  cases h with
  | @succ _ _ q _ d h =>
    have f := h.fold K c.last ht
    have e1 : (fun i => mid (q i) (together L t p i) (t i)) = together L t p := by
      funext i
      have s := d.1 i
      have a : q i = toward (p i) (t i) → L (alone t p i) := fun e =>
        d.2 _ fun j => by
          by_cases f : j = i
          · subst f; right; simp [alone, e]
          · left; simp [alone, f]
      by_cases l : L (alone t p i)
      · simp only [together, if_pos l]
        unfold toward mid
        split
        · omega
        · split <;> omega
      · simp only [together, if_neg l]
        have n : q i ≠ toward (p i) (t i) := fun e => l (a e)
        unfold toward at n
        unfold mid
        split at n
        · omega
        · split at n <;> omega
    have e2 : (fun i => mid (t i) (together L t p i) (t i)) = t := by
      funext i; unfold mid; omega
    rwa [e1, e2] at f

/-- The pose after `k` rounds of all helpful steps. -/
noncomputable def after (L : (I → Int) → Prop) (t : I → Int) : Nat → (I → Int) → (I → Int)
  | 0, p => p
  | k + 1, p => after L t k (together L t p)

/-- **All helpful steps at once is fastest.** If some play of `k` rounds leads from `p` to `t`, with
any steps and any detours, then `k` rounds of all helpful steps do so. -/
theorem together_fastest (all : List I) (full : ∀ i, i ∈ all) (K : Middle L) : ∀ {k : Nat}
    {p : I → Int}, Lasts L k p t → after L t k p = t ∧ Lasts L k p (after L t k p)
  | 0, p, h => by cases h with | zero h => exact ⟨rfl, .zero h⟩
  | k + 1, p, h => by
    obtain ⟨hp, ht⟩ := h.ends
    obtain ⟨a, b⟩ := together_fastest all full K (together_saves all full K h)
    exact ⟨a, .succ (together_cube all full K hp ht) b⟩

/-- No bar ever moves away from its goal, so these plays also have the fewest steps. -/
theorem together_helps (i : I) : together L t p i = p i ∨ together L t p i = toward (p i) (t i) := by
  classical
  unfold together
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

end Corners

end ManyHands
