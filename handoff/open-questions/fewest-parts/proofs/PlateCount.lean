-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Three bars with pair contacts and one fixed reading. The contacts of the puzzle without moves are fixed, and every pair of
states has contacts of its own that are taken out when the puzzle has this move. `plate_count` bounds the three areas and
`three_halves` the total number of places from below, for every number of states. Only the empty puzzle and the puzzles with a
single move are used, and stations only have to be connected.
-/

namespace PlateCount

open Classical

/-! ### Sums over the places of one bar and of a plate -/

/-- `f 0 + ... + f (N-1)` -/
def tally : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => tally k f + f k

theorem tally_mono {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i ≤ g i) : tally N f ≤ tally N g := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := h k (Nat.lt_succ_self k)
    show tally k f + f k ≤ tally k g + g k
    omega

theorem tally_add (N : Nat) (f g : Nat → Nat) : tally N (fun i => f i + g i) = tally N f + tally N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    show tally k (fun i => f i + g i) + (f k + g k) = tally k f + f k + (tally k g + g k)
    omega

theorem tally_zero (N : Nat) : tally N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => show tally k (fun _ => 0) + 0 = 0; omega

theorem tally_one (N : Nat) : tally N (fun _ => 1) = N := by
  induction N with
  | zero => rfl
  | succ k ih => show tally k (fun _ => 1) + 1 = k + 1; omega

theorem tally_mul (N m : Nat) : tally N (fun _ => m) = N * m := by
  induction N with
  | zero => simp [tally]
  | succ k ih => show tally k (fun _ => m) + m = (k+1) * m; rw [ih, Nat.succ_mul]

theorem tally_congr {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i = g i) : tally N f = tally N g :=
  Nat.le_antisymm (tally_mono fun i hi => Nat.le_of_eq (h i hi)) (tally_mono fun i hi => Nat.le_of_eq (h i hi).symm)

/-- At most one term differs from zero. -/
theorem tally_le {N m : Nat} {f : Nat → Nat} (h1 : ∀ i, i < N → f i ≤ m)
    (h2 : ∀ i j, i < N → j < N → f i ≠ 0 → f j ≠ 0 → i = j) : tally N f ≤ m := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    show tally k f + f k ≤ m
    by_cases hk : f k = 0
    · have := ih (fun i hi => h1 i (by omega)) (fun i j hi hj => h2 i j (by omega) (by omega))
      omega
    · have h0 : tally k f = 0 := by
        have : tally k f ≤ tally k (fun _ => 0) := tally_mono fun i hi => by
          by_cases hi0 : f i = 0
          · omega
          · have := h2 i k (by omega) (by omega) hi0 hk
            omega
        rw [tally_zero] at this
        omega
      have := h1 k (by omega)
      omega

theorem le_tally {N k : Nat} {f : Nat → Nat} (hk : k < N) : f k ≤ tally N f := by
  induction N with
  | zero => omega
  | succ m ih =>
    show f k ≤ tally m f + f m
    by_cases h : k = m
    · subst h; omega
    · have := ih (by omega)
      omega

theorem tally_swap (N M : Nat) (f : Nat → Nat → Nat) :
    tally N (fun i => tally M (fun j => f i j)) = tally M (fun j => tally N (fun i => f i j)) := by
  induction N with
  | zero => exact (tally_zero M).symm
  | succ k ih =>
    show tally k (fun i => tally M (fun j => f i j)) + tally M (fun j => f k j) = tally M (fun j => tally k (fun i => f i j) + f k j)
    rw [ih, tally_add]

/-- Sum over a plate with `a` by `b` cells. -/
def area (a b : Nat) (f : Nat → Nat → Nat) : Nat := tally a fun i => tally b fun j => f i j

theorem area_mono {a b : Nat} {f g : Nat → Nat → Nat} (h : ∀ i j, i < a → j < b → f i j ≤ g i j) : area a b f ≤ area a b g :=
  tally_mono fun i hi => tally_mono fun j hj => h i j hi hj

theorem area_add (a b : Nat) (f g : Nat → Nat → Nat) : area a b (fun i j => f i j + g i j) = area a b f + area a b g := by
  unfold area
  rw [← tally_add]
  exact tally_congr fun i _ => tally_add b _ _

theorem area_one (a b : Nat) : area a b (fun _ _ => 1) = a * b := by
  unfold area
  rw [tally_congr (g := fun _ => b) fun i _ => tally_one b]
  exact tally_mul a b

theorem le_area {a b i j : Nat} {f : Nat → Nat → Nat} (hi : i < a) (hj : j < b) : f i j ≤ area a b f :=
  Nat.le_trans (le_tally (f := fun j => f i j) hj) (le_tally (f := fun i => tally b fun j => f i j) hi)

theorem exists_of_tally {N : Nat} {f : Nat → Nat} (h : tally N f ≠ 0) : ∃ i, i < N ∧ f i ≠ 0 := by
  refine byContradiction fun hn => h ?_
  have : tally N f ≤ tally N (fun _ => 0) := tally_mono fun i hi => by
    by_cases h0 : f i = 0
    · omega
    · exact absurd ⟨i, hi, h0⟩ hn
  rw [tally_zero] at this
  omega

theorem area_le {a b : Nat} {f : Nat → Nat → Nat} (h1 : ∀ i j, i < a → j < b → f i j ≤ 1)
    (h2 : ∀ i j i' j', i < a → j < b → i' < a → j' < b → f i j ≠ 0 → f i' j' ≠ 0 → i = i' ∧ j = j') : area a b f ≤ 1 := by
  refine tally_le (fun i hi => tally_le (fun j hj => h1 i j hi hj) fun j j' hj hj' h h' => (h2 i j i j' hi hj hi hj' h h').2) ?_
  intro i i' hi hi' h h'
  obtain ⟨j, hj, hf⟩ := exists_of_tally h
  obtain ⟨j', hj', hf'⟩ := exists_of_tally h'
  exact (h2 i j i' j' hi hj hi' hj' hf hf').1

/-- One for a true statement and zero for a false one. -/
noncomputable def ind (p : Prop) : Nat := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := if_neg h
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> omega
theorem of_ind {p : Prop} (h : ind p ≠ 0) : p := byContradiction fun hp => h (ind_false hp)
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]; exact Nat.le_refl _
  · rw [ind_false hp]; exact Nat.zero_le _

/-! ### Cells beside a union of connected sets -/

/-- Two numbers that differ by one. -/
def next (i j : Nat) : Prop := i + 1 = j ∨ j + 1 = i

/-- Two cells with a common side. -/
def beside (i j i' j' : Nat) : Prop := i = i' ∧ next j j' ∨ j = j' ∧ next i i'

/-- A closed cell beside the set. -/
def border (X : Nat → Nat → Prop) (i j : Nat) : Prop := ¬X i j ∧ ∃ i' j', X i' j' ∧ beside i' j' i j

/-- The set with one more cell. -/
def put (X : Nat → Nat → Prop) (p q : Nat) (i j : Nat) : Prop := X i j ∨ i = p ∧ j = q

theorem size_put {a b p q : Nat} {X : Nat → Nat → Prop} (hp : p < a) (hq : q < b) (h : ¬X p q) :
    area a b (fun i j => ind (X i j)) + 1 ≤ area a b (fun i j => ind (put X p q i j)) := by
  have h1 : 1 ≤ area a b (fun i j => ind (i = p ∧ j = q)) := by
    have := le_area (f := fun i j => ind (i = p ∧ j = q)) hp hq
    simpa [ind] using this
  have h2 : area a b (fun i j => ind (X i j) + ind (i = p ∧ j = q)) ≤ area a b (fun i j => ind (put X p q i j)) :=
    area_mono fun i j _ _ => by
      by_cases h3 : i = p ∧ j = q
      · obtain ⟨rfl, rfl⟩ := h3
        rw [ind_false h, ind_true (⟨rfl, rfl⟩ : i = i ∧ j = j), ind_true (show put X i j i j from Or.inr ⟨rfl, rfl⟩)]
        exact Nat.le_refl _
      · rw [ind_false h3]
        exact ind_mono Or.inl
  rw [area_add] at h2
  omega

/-- The four cells beside `(p, q)`, without those in the set. -/
noncomputable def side (X : Nat → Nat → Prop) (p q : Nat) (k : Nat) (i j : Nat) : Nat :=
  match k with
  | 0 => ind (¬X i j ∧ i = p ∧ q + 1 = j)
  | 1 => ind (¬X i j ∧ i = p ∧ j + 1 = q)
  | 2 => ind (¬X i j ∧ j = q ∧ p + 1 = i)
  | _ => ind (¬X i j ∧ j = q ∧ i + 1 = p)

theorem side_le (a b : Nat) (X : Nat → Nat → Prop) (p q k : Nat) : area a b (side X p q k) ≤ 1 := by
  refine area_le (fun i j _ _ => ?_) fun i j i' j' _ _ _ _ h h' => ?_
  · unfold side; split <;> exact ind_le _
  · unfold side at h h'
    split at h <;> simp only at h' <;>
      (have h1 := of_ind h; have h2 := of_ind h'; constructor <;> omega)

theorem side_gone {a b : Nat} {X : Nat → Nat → Prop} {p q k : Nat} (h : ∀ i j, side X p q k i j = 0) :
    area a b (side X p q k) = 0 := by
  have : area a b (side X p q k) ≤ tally a (fun _ => 0) := tally_mono fun i _ => by
    have : tally b (fun j => side X p q k i j) ≤ tally b (fun _ => 0) := tally_mono fun j _ => Nat.le_of_eq (h i j)
    rwa [tally_zero] at this
  rw [tally_zero] at this
  omega

theorem border_put (a b : Nat) (X : Nat → Nat → Prop) (p q : Nat) :
    area a b (fun i j => ind (border (put X p q) i j)) + area a b (fun i j => ind (border X i j ∧ i = p ∧ j = q)) ≤
      area a b (fun i j => ind (border X i j)) + (area a b (side X p q 0) + area a b (side X p q 1)
        + area a b (side X p q 2) + area a b (side X p q 3)) := by
  rw [← area_add, ← area_add, ← area_add, ← area_add, ← area_add]
  refine area_mono fun i j _ _ => ?_
  by_cases h1 : border (put X p q) i j
  · have h2 : ¬(border X i j ∧ i = p ∧ j = q) := fun h => h1.1 (Or.inr h.2)
    rw [ind_true h1, ind_false h2]
    have h3 : ¬X i j := fun h => h1.1 (Or.inl h)
    obtain ⟨i', j', h4, h5⟩ := h1.2
    rcases h4 with h4 | ⟨rfl, rfl⟩
    · have := ind_true (show border X i j from ⟨h3, i', j', h4, h5⟩)
      omega
    · simp only [side]
      rcases h5 with ⟨h5, h6 | h6⟩ | ⟨h5, h6 | h6⟩
      · have := ind_true (⟨h3, h5.symm, h6⟩ : ¬X i j ∧ i = i' ∧ j' + 1 = j); omega
      · have := ind_true (⟨h3, h5.symm, h6⟩ : ¬X i j ∧ i = i' ∧ j + 1 = j'); omega
      · have := ind_true (⟨h3, h5.symm, h6⟩ : ¬X i j ∧ j = j' ∧ i' + 1 = i); omega
      · have := ind_true (⟨h3, h5.symm, h6⟩ : ¬X i j ∧ j = j' ∧ i + 1 = i'); omega
  · rw [ind_false h1]
    have := ind_mono (fun h : border X i j ∧ i = p ∧ j = q => h.1)
    omega

/-- At most two neighbours for each cell of the set and two more for each of `m` pieces. -/
def Good (a b m : Nat) (X : Nat → Nat → Prop) : Prop :=
  area a b (fun i j => ind (border X i j)) ≤ 2 * area a b (fun i j => ind (X i j)) + 2 * m

theorem good_start {a b m p q : Nat} {X : Nat → Nat → Prop} (hp : p < a) (hq : q < b) (h : ¬X p q) (g : Good a b m X) :
    Good a b (m+1) (put X p q) := by
  have h1 := size_put hp hq h
  have h2 := border_put a b X p q
  have h3 := side_le a b X p q 0
  have h4 := side_le a b X p q 1
  have h5 := side_le a b X p q 2
  have h6 := side_le a b X p q 3
  unfold Good at *
  omega

theorem good_step {a b m p q : Nat} {X : Nat → Nat → Prop} (hp : p < a) (hq : q < b) (h : ¬X p q)
    (hb : ∃ i j, X i j ∧ beside i j p q) (g : Good a b m X) : Good a b m (put X p q) := by
  have h1 := size_put hp hq h
  have h2 := border_put a b X p q
  have h7 : 1 ≤ area a b (fun i j => ind (border X i j ∧ i = p ∧ j = q)) := by
    have := le_area (f := fun i j => ind (border X i j ∧ i = p ∧ j = q)) hp hq
    exact Nat.le_trans (Nat.le_of_eq (ind_true (show border X p q ∧ p = p ∧ q = q from ⟨⟨h, hb⟩, rfl, rfl⟩)).symm) this
  have h3 := side_le a b X p q 0
  have h4 := side_le a b X p q 1
  have h5 := side_le a b X p q 2
  have h6 := side_le a b X p q 3
  obtain ⟨i, j, hx, hs⟩ := hb
  have gone : ∀ k, (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) →
      (∀ i' j', side X p q k i' j' ≠ 0 → i' = i ∧ j' = j) → area a b (side X p q k) = 0 := by
    intro k hk hh
    refine side_gone fun i' j' => byContradiction fun hn => ?_
    obtain ⟨rfl, rfl⟩ := hh i' j' hn
    rcases hk with rfl | rfl | rfl | rfl <;> exact (of_ind hn).1 hx
  have h8 : area a b (side X p q 0) + area a b (side X p q 1) + area a b (side X p q 2) + area a b (side X p q 3) ≤ 3 := by
    rcases hs with ⟨e, h9 | h9⟩ | ⟨e, h9 | h9⟩
    · have := gone 1 (by omega) fun i' j' hn => by have := (of_ind hn).2; omega
      omega
    · have := gone 0 (by omega) fun i' j' hn => by have := (of_ind hn).2; omega
      omega
    · have := gone 3 (by omega) fun i' j' hn => by have := (of_ind hn).2; omega
      omega
    · have := gone 2 (by omega) fun i' j' hn => by have := (of_ind hn).2; omega
      omega
  unfold Good at *
  omega

/-- A walk from cell to cell inside a set. -/
inductive Walk (S : Nat → Nat → Prop) (i j : Nat) : Nat → Nat → Prop
  | stay : S i j → Walk S i j i j
  | step {p q p' q' : Nat} : Walk S i j p q → beside p q p' q' → S p' q' → Walk S i j p' q'

/-- A walk that leaves a set does so somewhere. -/
theorem Walk.leaves {S X : Nat → Nat → Prop} {i j p q : Nat} (w : Walk S i j p q) (h0 : X i j) (h1 : ¬X p q) :
    ∃ p' q', S p' q' ∧ ¬X p' q' ∧ ∃ i' j', X i' j' ∧ beside i' j' p' q' := by
  induction w with
  | stay _ => exact absurd h0 h1
  | @step p q p' q' _ hb hs ih =>
    by_cases h : X p q
    · exact ⟨p', q', hs, h1, p, q, h, hb⟩
    · exact ih h

/-- A whole connected set can be added once one of its cells is there. -/
theorem good_fill {a b m i j : Nat} {S : Nat → Nat → Prop} (hS : ∀ p q, S p q → p < a ∧ q < b)
    (hc : ∀ p q, S p q → Walk S i j p q) : ∀ (k : Nat) (X : Nat → Nat → Prop), X i j → Good a b m X →
    a * b ≤ area a b (fun i j => ind (X i j)) + k → Good a b m (fun p q => X p q ∨ S p q) := by
  intro k
  induction k with
  | zero =>
    intro X _ g hk
    have h : (fun p q => X p q ∨ S p q) = X := by
      funext p q
      refine propext ⟨fun h => h.elim id fun hs => byContradiction fun hx => ?_, Or.inl⟩
      have h1 := size_put (hS p q hs).1 (hS p q hs).2 hx
      have h2 : area a b (fun i j => ind (put X p q i j)) ≤ area a b (fun _ _ => 1) := area_mono fun _ _ _ _ => ind_le _
      rw [area_one] at h2
      omega
    rw [h]; exact g
  | succ k ih =>
    intro X h0 g hk
    by_cases h : ∀ p q, S p q → X p q
    · have h' : (fun p q => X p q ∨ S p q) = X := by
        funext p q
        exact propext ⟨fun h1 => h1.elim id (h p q), Or.inl⟩
      rw [h']; exact g
    · have : ∃ p q, S p q ∧ ¬X p q := byContradiction fun hn => h fun p q hs => byContradiction fun hx => hn ⟨p, q, hs, hx⟩
      obtain ⟨p, q, hs, hx⟩ := this
      obtain ⟨p', q', hs', hx', hb⟩ := (hc p q hs).leaves h0 hx
      have g' := good_step (hS p' q' hs').1 (hS p' q' hs').2 hx' hb g
      have h1 := size_put (hS p' q' hs').1 (hS p' q' hs').2 hx'
      have := ih (put X p' q') (Or.inl h0) g' (by omega)
      have e : (fun p q => put X p' q' p q ∨ S p q) = (fun p q => X p q ∨ S p q) := by
        funext p q
        refine propext ⟨?_, fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr⟩
        rintro ((h | ⟨rfl, rfl⟩) | h)
        · exact Or.inl h
        · exact Or.inr hs'
        · exact Or.inr h
      rwa [e] at this

/-- The union of `n` connected sets in a plate has few neighbours. -/
theorem good_union {a b : Nat} (S : Nat → Nat → Nat → Prop) (hS : ∀ s p q, S s p q → p < a ∧ q < b)
    (hc : ∀ s i j p q, S s i j → S s p q → Walk (S s) i j p q) : ∀ n, Good a b n (fun p q => ∃ s, s < n ∧ S s p q) := by
  intro n
  induction n with
  | zero =>
    have h : area a b (fun i j => ind (border (fun p q => ∃ s, s < 0 ∧ S s p q) i j)) ≤ area a b (fun _ _ => 0) :=
      area_mono fun i j _ _ => by
        rw [ind_false]
        · exact Nat.le_refl _
        · rintro ⟨_, _, _, ⟨s, hs, _⟩, _⟩
          omega
    have h0 : area a b (fun _ _ => 0) = 0 := by
      unfold area
      rw [tally_congr (g := fun _ => 0) fun i _ => tally_zero b]
      exact tally_zero a
    unfold Good
    omega
  | succ n ih =>
    have e : (fun p q => ∃ s, s < n+1 ∧ S s p q) = (fun p q => (∃ s, s < n ∧ S s p q) ∨ S n p q) := by
      funext p q
      refine propext ⟨?_, ?_⟩
      · rintro ⟨s, hs, h⟩
        by_cases h1 : s = n
        · subst h1; exact Or.inr h
        · exact Or.inl ⟨s, by omega, h⟩
      · rintro (⟨s, hs, h⟩ | h)
        · exact ⟨s, by omega, h⟩
        · exact ⟨n, by omega, h⟩
    rw [e]
    have more : ∀ X : Nat → Nat → Prop, Good a b n X → Good a b (n+1) X := by
      intro X g; unfold Good at *; omega
    by_cases hn : ∃ i j, S n i j
    · obtain ⟨i, j, h⟩ := hn
      by_cases hx : ∃ s, s < n ∧ S s i j
      · exact good_fill (hS n) (fun p q => hc n i j p q h) (a*b) _ hx (more _ ih) (by omega)
      · have g := good_start (hS n i j h).1 (hS n i j h).2 hx ih
        have := good_fill (hS n) (fun p q => hc n i j p q h) (a*b) _ (Or.inr ⟨rfl, rfl⟩) g (by omega)
        have e2 : (fun p q => put (fun p q => ∃ s, s < n ∧ S s p q) i j p q ∨ S n p q)
            = (fun p q => (∃ s, s < n ∧ S s p q) ∨ S n p q) := by
          funext p q
          refine propext ⟨?_, fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr⟩
          rintro ((h1 | ⟨rfl, rfl⟩) | h1)
          · exact Or.inl h1
          · exact Or.inr h
          · exact Or.inr h1
        rwa [e2] at this
    · have e2 : (fun p q => (∃ s, s < n ∧ S s p q) ∨ S n p q) = (fun p q => ∃ s, s < n ∧ S s p q) := by
        funext p q
        exact propext ⟨fun h => h.elim id fun h => absurd ⟨p, q, h⟩ hn, Or.inl⟩
      rw [e2]; exact more _ ih

/-- Two thirds of the plate. -/
theorem border_le {a b n : Nat} {X : Nat → Nat → Prop} (g : Good a b n X) :
    3 * area a b (fun i j => ind (border X i j)) ≤ 2 * (a * b) + 2 * n := by
  have h : area a b (fun i j => ind (border X i j) + ind (X i j)) ≤ area a b (fun _ _ => 1) := area_mono fun i j _ _ => by
    by_cases hx : X i j
    · rw [ind_false fun h : border X i j => h.1 hx, ind_true hx]
      exact Nat.le_refl _
    · rw [ind_false hx]
      exact ind_le _
  rw [area_add, area_one] at h
  unfold Good at g
  omega

/-! ### Three bars -/

/-- Places of the three bars. -/
structure Pose where
  x : Nat
  y : Nat
  z : Nat

/-- The open pairs of places for the bars `u, v`, for `u, w` and for `v, w`. -/
structure Tables where
  P : Nat → Nat → Prop
  Q : Nat → Nat → Prop
  R : Nat → Nat → Prop

/-- A contact between two places of two bars. -/
inductive Contact
  | uv (x y : Nat)
  | uw (x z : Nat)
  | vw (y z : Nat)

/-- The tables after some contacts have been taken out. -/
def Tables.without (T : Tables) (C : Contact → Prop) : Tables where
  P x y := T.P x y ∨ C (.uv x y)
  Q x z := T.Q x z ∨ C (.uw x z)
  R y z := T.R y z ∨ C (.vw y z)

/-- Legal poses of bars with `a`, `b` and `c` places. -/
def Legal (a b c : Nat) (T : Tables) (p : Pose) : Prop :=
  p.x < a ∧ p.y < b ∧ p.z < c ∧ T.P p.x p.y ∧ T.Q p.x p.z ∧ T.R p.y p.z

/-- One bar moves by one place. -/
def Slide (p q : Pose) : Prop :=
  next p.x q.x ∧ p.y = q.y ∧ p.z = q.z ∨ p.x = q.x ∧ next p.y q.y ∧ p.z = q.z ∨ p.x = q.x ∧ p.y = q.y ∧ next p.z q.z

/-- A play inside a set of poses. -/
inductive Play (S : Pose → Prop) (p : Pose) : Pose → Prop
  | stay : S p → Play S p p
  | step {q r : Pose} : Play S p q → Slide q r → S r → Play S p r

/-- The machine with the legal poses `L` is the puzzle with states `0 .. n-1` and the moves `E i j` with `i < j`. The reading
`sign` names a state or nothing. Stations are not empty and connected. Each move has a connected corridor between its two
stations. A pose without a name is in the corridor of some move. -/
structure Plays (L : Pose → Prop) (sign : Pose → Option Nat) (n : Nat) (E : Nat → Nat → Prop) : Prop where
  station : ∀ i, i < n → ∃ p, L p ∧ sign p = some i
  connected : ∀ i p q, i < n → L p → sign p = some i → L q → sign q = some i → Play (fun r => L r ∧ sign r = some i) p q
  corridor : ∀ i j, i < j → j < n → E i j → ∃ p q, Play (fun r => L r ∧ sign r = none) p q ∧
    (∃ s, L s ∧ sign s = some i ∧ Slide s p) ∧ (∃ s, L s ∧ sign s = some j ∧ Slide q s)
  only : ∀ p, L p → sign p = none → ∃ i j q, i < j ∧ j < n ∧ E i j ∧ Play (fun r => L r ∧ sign r = none) q p ∧
    ∃ s, L s ∧ sign s = some i ∧ Slide s q

theorem Play.holds {S : Pose → Prop} {p q : Pose} (w : Play S p q) : S p ∧ S q := by
  induction w with
  | stay h => exact ⟨h, h⟩
  | step _ _ h ih => exact ⟨ih.1, h⟩

theorem Play.leaves {S X : Pose → Prop} {p q : Pose} (w : Play S p q) (h0 : X p) (h1 : ¬X q) :
    ∃ r s, S r ∧ X r ∧ Slide r s ∧ S s ∧ ¬X s := by
  induction w with
  | stay _ => exact absurd h0 h1
  | @step r s w' hb hs ih =>
    by_cases h : X r
    · exact ⟨r, s, w'.holds.2, h, hb, hs, h1⟩
    · exact ih h

/-- The shadow of a play on one of the three plates is a walk. -/
theorem Play.shadow {S : Pose → Prop} {F : Nat → Nat → Prop} (f g : Pose → Nat) (hS : ∀ p, S p → F (f p) (g p))
    (hs : ∀ p q, Slide p q → f p = f q ∧ g p = g q ∨ beside (f p) (g p) (f q) (g q)) {p q : Pose} (w : Play S p q) :
    Walk F (f p) (g p) (f q) (g q) := by
  induction w with
  | stay h => exact Walk.stay (hS _ h)
  | @step r s _ hb h ih =>
    rcases hs r s hb with ⟨e1, e2⟩ | hb'
    · rw [← e1, ← e2]; exact ih
    · exact Walk.step ih hb' (hS _ h)

theorem slide_xy (p q : Pose) (h : Slide p q) : p.x = q.x ∧ p.y = q.y ∨ beside p.x p.y q.x q.y := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩

theorem slide_xz (p q : Pose) (h : Slide p q) : p.x = q.x ∧ p.z = q.z ∨ beside p.x p.z q.x q.z := by
  rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

theorem slide_yz (p q : Pose) (h : Slide p q) : p.y = q.y ∧ p.z = q.z ∨ beside p.y p.z q.y q.z := by
  rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

section count

variable {a b c n : Nat} {T : Tables} {sign : Pose → Option Nat}

/-- The station of state `s` in the machine without moves. -/
def Home (a b c : Nat) (T : Tables) (sign : Pose → Option Nat) (s : Nat) (p : Pose) : Prop :=
  Legal a b c T p ∧ sign p = some s

/-- Shadows of the first `n` stations. -/
def Shade (a b c n : Nat) (T : Tables) (sign : Pose → Option Nat) (f g : Pose → Nat) (i j : Nat) : Prop :=
  ∃ s, s < n ∧ ∃ p, Home a b c T sign s p ∧ f p = i ∧ g p = j

theorem shade_good (h0 : Plays (Legal a b c T) sign n fun _ _ => False) (A B : Nat) (f g : Pose → Nat)
    (hf : ∀ p, Legal a b c T p → f p < A ∧ g p < B)
    (hs : ∀ p q, Slide p q → f p = f q ∧ g p = g q ∨ beside (f p) (g p) (f q) (g q)) :
    3 * area A B (fun i j => ind (border (Shade a b c n T sign f g) i j)) ≤ 2 * (A * B) + 2 * n := by
  refine border_le ?_
  have h := good_union (a := A) (b := B) (fun s i j => s < n ∧ ∃ p, Home a b c T sign s p ∧ f p = i ∧ g p = j)
    (fun s p q ⟨_, r, hr, e1, e2⟩ => by rw [← e1, ← e2]; exact hf r hr.1)
    (fun s i j p q ⟨hn, r, hr, e1, e2⟩ ⟨_, t, ht, e3, e4⟩ => by
      have w := h0.connected s r t hn hr.1 hr.2 ht.1 ht.2
      have := w.shadow (F := fun i j => s < n ∧ ∃ p, Home a b c T sign s p ∧ f p = i ∧ g p = j) f g
        (fun p hp => ⟨hn, p, hp, rfl, rfl⟩) hs
      rwa [e1, e2, e3, e4] at this) n
  have e : (fun p q => ∃ s, s < n ∧ s < n ∧ ∃ r, Home a b c T sign s r ∧ f r = p ∧ g r = q) = Shade a b c n T sign f g := by
    funext p q
    exact propext ⟨fun ⟨s, h1, _, h2⟩ => ⟨s, h1, h2⟩, fun ⟨s, h1, h2⟩ => ⟨s, h1, h1, h2⟩⟩
  rw [e] at h
  exact h

/-- A contact of a pair stands beside the shadow of a station, closed. -/
def Beside (a b c n : Nat) (T : Tables) (sign : Pose → Option Nat) : Contact → Prop
  | .uv x y => x < a ∧ y < b ∧ border (Shade a b c n T sign Pose.x Pose.y) x y
  | .uw x z => x < a ∧ z < c ∧ border (Shade a b c n T sign Pose.x Pose.z) x z
  | .vw y z => y < b ∧ z < c ∧ border (Shade a b c n T sign Pose.y Pose.z) y z

theorem contact_beside {C : Contact → Prop} {i j : Nat} (hij : i < j) (hj : j < n)
    (h0 : Plays (Legal a b c T) sign n fun _ _ => False)
    (h1 : Plays (Legal a b c (T.without C)) sign n fun s t => s = i ∧ t = j) : ∃ k, C k ∧ Beside a b c n T sign k := by
  obtain ⟨s0, hs0, hi0⟩ := h0.station i (by omega)
  have up : ∀ p, Legal a b c T p → Legal a b c (T.without C) p :=
    fun p h => ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2.1, Or.inl h.2.2.2.2.1, Or.inl h.2.2.2.2.2⟩
  obtain ⟨p, q, hp, ⟨s1, hs1, hi1, hn1⟩, _⟩ := h1.corridor i j hij hj ⟨rfl, rfl⟩
  have w := h1.connected i s0 s1 (by omega) (up s0 hs0) hi0 hs1 hi1
  have hpn : ¬Legal a b c T p := fun h => by
    obtain ⟨_, _, _, _, _, h, _⟩ := h0.only p h hp.holds.1.2
    exact h
  have : ∃ r s, (Legal a b c T r ∧ sign r = some i) ∧ Slide r s ∧ Legal a b c (T.without C) s ∧ ¬Legal a b c T s := by
    by_cases h : Legal a b c T s1
    · exact ⟨s1, p, ⟨h, hi1⟩, hn1, hp.holds.1.1, hpn⟩
    · obtain ⟨r, s, hr, hx, hb, hs, hy⟩ := w.leaves (X := Legal a b c T) hs0 h
      exact ⟨r, s, ⟨hx, hr.2⟩, hb, hs.1, hy⟩
  obtain ⟨r, s, hr, hb, hs, hns⟩ := this
  have hi : i < n := by omega
  obtain ⟨ha, hb', hc, hP, hQ, hR⟩ := hs
  have key : ∀ f g : Pose → Nat, (f r = f s ∧ g r = g s ∨ beside (f r) (g r) (f s) (g s)) →
      ¬Shade a b c n T sign f g (f s) (g s) → border (Shade a b c n T sign f g) (f s) (g s) := by
    intro f g h hn
    refine ⟨hn, f r, g r, ⟨i, hi, r, hr, rfl, rfl⟩, ?_⟩
    rcases h with ⟨e1, e2⟩ | h
    · exact absurd ⟨i, hi, r, hr, e1, e2⟩ hn
    · exact h
  by_cases hP' : T.P s.x s.y
  · by_cases hQ' : T.Q s.x s.z
    · by_cases hR' : T.R s.y s.z
      · exact absurd ⟨ha, hb', hc, hP', hQ', hR'⟩ hns
      · refine ⟨.vw s.y s.z, hR.resolve_left hR', hb', hc, key _ _ (slide_yz r s hb) ?_⟩
        rintro ⟨_, _, t, ht, e1, e2⟩
        have := ht.1.2.2.2.2.2
        rw [e1, e2] at this; exact hR' this
    · refine ⟨.uw s.x s.z, hQ.resolve_left hQ', ha, hc, key _ _ (slide_xz r s hb) ?_⟩
      rintro ⟨_, _, t, ht, e1, e2⟩
      have := ht.1.2.2.2.2.1
      rw [e1, e2] at this; exact hQ' this
  · refine ⟨.uv s.x s.y, hP.resolve_left hP', ha, hb', key _ _ (slide_xy r s hb) ?_⟩
    rintro ⟨_, _, t, ht, e1, e2⟩
    have := ht.1.2.2.2.1
    rw [e1, e2] at this; exact hP' this

end count

/-- Different pairs in different cells: the number of pairs that point into a plate is at most the number of marked cells. -/
theorem pairs_le {n A B : Nat} {M : Nat → Nat → Prop} (mk : Nat → Nat → Contact)
    (F : Nat → Nat → Contact) (hF : ∀ i j i' j', i < j → j < n → i' < j' → j' < n → F i j = F i' j' → i = i' ∧ j = j')
    (hM : ∀ i j x y, i < j → j < n → F i j = mk x y → x < A ∧ y < B ∧ M x y) :
    area n n (fun i j => ind (i < j ∧ ∃ x y, F i j = mk x y)) ≤ area A B (fun x y => ind (M x y)) := by
  have h1 : area n n (fun i j => ind (i < j ∧ ∃ x y, F i j = mk x y)) ≤
      area n n (fun i j => area A B (fun x y => ind (i < j ∧ F i j = mk x y))) := by
    refine area_mono fun i j _ hj => ?_
    by_cases h : i < j ∧ ∃ x y, F i j = mk x y
    · obtain ⟨h2, x, y, h3⟩ := h
      obtain ⟨hx, hy, _⟩ := hM i j x y h2 hj h3
      have := le_area (f := fun x y => ind (i < j ∧ F i j = mk x y)) hx hy
      simp only [] at this
      rw [ind_true (show i < j ∧ F i j = mk x y from ⟨h2, h3⟩)] at this
      exact Nat.le_trans (ind_le _) this
    · rw [ind_false h]; exact Nat.zero_le _
  have h2 : area n n (fun i j => area A B (fun x y => ind (i < j ∧ F i j = mk x y))) =
      area A B (fun x y => area n n (fun i j => ind (i < j ∧ F i j = mk x y))) := by
    unfold area
    rw [tally_congr fun i _ => tally_swap n A _]
    rw [tally_swap n A]
    refine tally_congr fun x _ => ?_
    rw [tally_congr fun i _ => tally_swap n B _]
    rw [tally_swap n B]
  rw [h2] at h1
  refine Nat.le_trans h1 (area_mono fun x y _ _ => ?_)
  by_cases hm : M x y
  · rw [ind_true hm]
    refine area_le (fun i j _ _ => ind_le _) fun i j i' j' _ hj _ hj' h h' => ?_
    have h := of_ind h
    have h' := of_ind h'
    exact hF i j i' j' h.1 hj h'.1 hj' (h.2.trans h'.2.symm)
  · rw [ind_false hm]
    refine Nat.le_trans (area_mono (g := fun _ _ => 0) fun i j _ hj => ?_) ?_
    · rw [ind_false fun h => hm (hM i j x y h.1 hj h.2).2.2]
      exact Nat.le_refl _
    · unfold area
      rw [tally_congr (g := fun _ => 0) fun i _ => tally_zero n, tally_zero]
      exact Nat.le_refl _

theorem count_pairs (n : Nat) : 2 * area n n (fun i j => ind (i < j)) + n = n * n := by
  have h1 : ∀ m k, m ≤ k → tally m (fun i => ind (i < k)) = m := by
    intro m k h
    rw [tally_congr (g := fun _ => 1) fun i hi => ind_true (show i < k by omega), tally_one]
  have h2 : ∀ m, 2 * tally m (fun j => tally n (fun i => ind (i < j))) + m = m * m ∨ n < m := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      by_cases hm : n < m + 1
      · exact Or.inr hm
      · refine Or.inl ?_
        have h3 : tally n (fun i => ind (i < m)) = m := by
          have h4 : ∀ N, m ≤ N → tally N (fun i => ind (i < m)) = m := by
            intro N hN
            induction N with
            | zero => show 0 = m; omega
            | succ N ihN =>
              by_cases hh : m = N + 1
              · exact hh ▸ h1 m m (Nat.le_refl _)
              · show tally N (fun i => ind (i < m)) + ind (N < m) = m
                rw [ihN (by omega), ind_false (show ¬N < m by omega)]; rfl
          exact h4 n (by omega)
        have h5 := ih.resolve_right (by omega)
        show 2 * (tally m (fun j => tally n (fun i => ind (i < j))) + tally n (fun i => ind (i < m))) + (m+1) = (m+1)*(m+1)
        rw [h3]
        have : (m+1)*(m+1) = m*m + 2*m + 1 := by simp [Nat.add_mul, Nat.mul_add]; omega
        omega
  have := (h2 n).resolve_right (by omega)
  unfold area
  rw [tally_swap]
  exact this

/-- The three plates have at least about three quarters of `n` squared cells. The contacts `C i j` belong to the pair `i < j`. -/
theorem plate_count {a b c n : Nat} (T : Tables) (sign : Pose → Option Nat) (C : Nat → Nat → Contact → Prop)
    (apart : ∀ i j i' j' k, i < j → i' < j' → C i j k → C i' j' k → i = i' ∧ j = j')
    (h0 : Plays (Legal a b c T) sign n fun _ _ => False)
    (h1 : ∀ i j, i < j → j < n → Plays (Legal a b c (T.without (C i j))) sign n fun s t => s = i ∧ t = j) :
    3 * (n * n) ≤ 4 * (a * b + a * c + b * c) + 15 * n := by
  have h2 : ∀ i j, ∃ k, i < j → j < n → C i j k ∧ Beside a b c n T sign k := by
    intro i j
    by_cases h : i < j ∧ j < n
    · obtain ⟨k, hk⟩ := contact_beside h.1 h.2 h0 (h1 i j h.1 h.2)
      exact ⟨k, fun _ _ => hk⟩
    · exact ⟨.uv 0 0, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  have ⟨F, hF⟩ : ∃ F : Nat → Nat → Contact, ∀ i j, i < j → j < n → C i j (F i j) ∧ Beside a b c n T sign (F i j) :=
    ⟨fun i j => Classical.choose (h2 i j), fun i j => Classical.choose_spec (h2 i j)⟩
  have inj : ∀ i j i' j', i < j → j < n → i' < j' → j' < n → F i j = F i' j' → i = i' ∧ j = j' := fun i j i' j' h3 h4 h5 h6 e =>
    apart i j i' j' (F i j) h3 h5 (hF i j h3 h4).1 (e ▸ (hF i' j' h5 h6).1)
  have b1 := pairs_le (A := a) (B := b) (M := border (Shade a b c n T sign Pose.x Pose.y)) Contact.uv F inj
    (fun i j x y h3 h4 e => by have := (hF i j h3 h4).2; rw [e] at this; exact this)
  have b2 := pairs_le (A := a) (B := c) (M := border (Shade a b c n T sign Pose.x Pose.z)) Contact.uw F inj
    (fun i j x y h3 h4 e => by have := (hF i j h3 h4).2; rw [e] at this; exact this)
  have b3 := pairs_le (A := b) (B := c) (M := border (Shade a b c n T sign Pose.y Pose.z)) Contact.vw F inj
    (fun i j x y h3 h4 e => by have := (hF i j h3 h4).2; rw [e] at this; exact this)
  have g1 := shade_good h0 a b Pose.x Pose.y (fun p h => ⟨h.1, h.2.1⟩) slide_xy
  have g2 := shade_good h0 a c Pose.x Pose.z (fun p h => ⟨h.1, h.2.2.1⟩) slide_xz
  have g3 := shade_good h0 b c Pose.y Pose.z (fun p h => ⟨h.2.1, h.2.2.1⟩) slide_yz
  have total : area n n (fun i j => ind (i < j)) ≤ area n n (fun i j => ind (i < j ∧ ∃ x y, F i j = .uv x y))
      + area n n (fun i j => ind (i < j ∧ ∃ x y, F i j = .uw x y)) + area n n (fun i j => ind (i < j ∧ ∃ x y, F i j = .vw x y)) := by
    rw [← area_add, ← area_add]
    refine area_mono fun i j _ _ => ?_
    by_cases h : i < j
    · rw [ind_true h]
      match F i j with
      | .uv x y => rw [ind_true (show i < j ∧ ∃ x' y', Contact.uv x y = .uv x' y' from ⟨h, x, y, rfl⟩)]; omega
      | .uw x y => rw [ind_true (show i < j ∧ ∃ x' y', Contact.uw x y = .uw x' y' from ⟨h, x, y, rfl⟩)]; omega
      | .vw x y => rw [ind_true (show i < j ∧ ∃ x' y', Contact.vw x y = .vw x' y' from ⟨h, x, y, rfl⟩)]; omega
    · rw [ind_false h]; exact Nat.zero_le _
  have := count_pairs n
  omega

/-- At least `3n/2 - 5` places in all. -/
theorem three_halves {a b c n : Nat} (T : Tables) (sign : Pose → Option Nat) (C : Nat → Nat → Contact → Prop)
    (apart : ∀ i j i' j' k, i < j → i' < j' → C i j k → C i' j' k → i = i' ∧ j = j')
    (h0 : Plays (Legal a b c T) sign n fun _ _ => False)
    (h1 : ∀ i j, i < j → j < n → Plays (Legal a b c (T.without (C i j))) sign n fun s t => s = i ∧ t = j) :
    3 * n ≤ 2 * (a + b + c) + 10 := by
  have h := plate_count T sign C apart h0 h1
  refine byContradiction fun hn => ?_
  have hn : 2 * (a + b + c) + 11 ≤ 3 * n := by omega
  have pos : 3 ≤ a + b + c := by
    obtain ⟨p, hp, _⟩ := h0.station 0 (by omega)
    have := hp.1; have := hp.2.1; have := hp.2.2.1
    omega
  have sq : 3 * (a * b + a * c + b * c) ≤ (a + b + c) * (a + b + c) := by
    have key : ∀ x y : Nat, 2 * (x * y) ≤ x * x + y * y := by
      intro x y
      rcases Nat.le_total x y with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d x]
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d y]
        omega
    have k1 := key a b
    have k2 := key a c
    have k3 := key b c
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b a, Nat.mul_comm c a, Nat.mul_comm c b]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  generalize a + b + c = s at *
  have e : (3 * n) * (3 * n) = (2 * s + 11 + d) * (2 * s + 11 + d) := by rw [hd]
  have e1 : (3 * n) * (3 * n) = 9 * (n * n) := by
    rw [Nat.mul_mul_mul_comm]
  have e2 : (2 * s + 11 + d) * (2 * s + 11 + d) = 4 * (s * s) + 2 * (d * s) * 2 + d * d + 44 * s + 22 * d + 121 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d]
    have : 2 * s * (2 * s) = 4 * (s * s) := by rw [Nat.mul_mul_mul_comm]
    have : 2 * s * d = 2 * (s * d) := by rw [Nat.mul_assoc]
    omega
  have : 0 ≤ d * d := Nat.zero_le _
  have : 0 ≤ d * s := Nat.zero_le _
  omega

end PlateCount
