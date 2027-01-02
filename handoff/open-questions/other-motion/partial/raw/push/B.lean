-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Small tools -/

theorem count_le {α : Type} {f g : α → Bool} : ∀ l : List α,
    (∀ a, a ∈ l → f a = true → g a = true) → l.countP f ≤ l.countP g
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have ih := count_le l fun b m => h b (List.mem_cons_of_mem _ m)
    have ha := h a (List.mem_cons_self _ _)
    rw [List.countP_cons, List.countP_cons]
    cases e : f a
    · simp; omega
    · simp [ha e]; exact ih

theorem count_lt {α : Type} {f g : α → Bool} : ∀ l : List α,
    (∀ a, a ∈ l → f a = true → g a = true) → (∃ a, a ∈ l ∧ g a = true ∧ f a = false) →
    l.countP f < l.countP g
  | [], _, ⟨_, m, _⟩ => absurd m (List.not_mem_nil _)
  | a :: l, h, ⟨b, m, hg, hf⟩ => by
    have le := count_le l fun b m => h b (List.mem_cons_of_mem _ m)
    have ha := h a (List.mem_cons_self _ _)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 m with e | m
    · subst e
      simp [hg, hf]; omega
    · have ih := count_lt l (fun b m => h b (List.mem_cons_of_mem _ m)) ⟨b, m, hg, hf⟩
      cases e : f a
      · simp; omega
      · simp [ha e]; exact ih

/-- A rule about whole numbers that holds from some number on has a least number. -/
theorem least {r : Int → Prop} (up : ∀ a b, r a → a ≤ b → r b) {lo hi : Int}
    (low : ∀ a, r a → lo ≤ a) (some : r hi) : ∃ b, ∀ a, r a ↔ b ≤ a := by
  have go : ∀ (n : Nat) (hi : Int), r hi → hi ≤ lo + n → ∃ b, ∀ a, r a ↔ b ≤ a := by
    intro n
    induction n with
    | zero =>
      intro hi h l
      exact ⟨hi, fun a => ⟨fun h' => by have := low a h'; omega, up _ _ h⟩⟩
    | succ n ih =>
      intro hi h l
      by_cases h' : r (hi - 1)
      · exact ih _ h' (by omega)
      · refine ⟨hi, fun a => ⟨fun ha => ?_, up _ _ h⟩⟩
        apply Classical.byContradiction
        intro lt
        exact h' (up _ _ ha (by omega))
  have := low hi some
  exact go (hi - lo).toNat hi some (by rw [Int.toNat_of_nonneg (by omega)]; omega)

theorem least_in [Heights H] {α : Type} (f : α → H) (c : α → Prop) : ∀ l : List α,
    (∃ a, a ∈ l ∧ c a) → ∃ a, a ∈ l ∧ c a ∧ ∀ b, b ∈ l → c b → f a ≤ f b
  | [], ⟨_, m, _⟩ => absurd m (List.not_mem_nil _)
  | a :: l, h => by
    by_cases rest : ∃ a, a ∈ l ∧ c a
    · obtain ⟨b, hb, cb, min⟩ := least_in f c l rest
      by_cases ca : c a ∧ f a ≤ f b
      · refine ⟨a, List.mem_cons_self _ _, ca.1, fun d hd cd => ?_⟩
        rcases List.mem_cons.1 hd with e | hd
        · rw [e]; exact (Heights.total _ _).elim id id
        · exact Heights.trans ca.2 (min d hd cd)
      · refine ⟨b, List.mem_cons_of_mem _ hb, cb, fun d hd cd => ?_⟩
        rcases List.mem_cons.1 hd with e | hd
        · subst e; exact (Heights.total _ _).resolve_right fun l => ca ⟨cd, l⟩
        · exact min d hd cd
    · obtain ⟨b, hb, cb⟩ := h
      have e : b = a := (List.mem_cons.1 hb).resolve_right fun m => rest ⟨b, m, cb⟩
      subst e
      refine ⟨b, List.mem_cons_self _ _, cb, fun d hd cd => ?_⟩
      have e := (List.mem_cons.1 hd).resolve_right fun m => rest ⟨d, m, cd⟩
      rw [e]; exact (Heights.total _ _).elim id id

/-! ### One slider on a humpy track -/

/-- The landscape is a track with `m` humps and `m + 1` wells. Its places are numbered from 0 to
`2 m`. Each place is next to the one before and the one after it. The even places are the wells. -/
def OnTrack [Heights H] (T : Springs H P) (m : Nat) : Prop :=
  ∃ number : T.Place → Nat, (∀ x y, number x = number y → x = y) ∧
    (∀ i, (∃ x, number x = i) ↔ i ≤ 2 * m) ∧
    (∀ x y, T.near x y ↔ number x + 1 = number y ∨ number y + 1 = number x) ∧
    ∀ x, (∃ p, x = T.well p) ↔ number x % 2 = 0

/-- A table of lowest passes. The pass from one well to a third one is at most as high as the
higher one of two passes over a second well. -/
structure Passes [Heights H] (E : P → H) (B : P → P → H) : Prop where
  symm : ∀ p q top, B p q ≤ top → B q p ≤ top
  join : ∀ p q r top, p ≠ r → p ≠ q → q ≠ r → B p q ≤ top → B q r ≤ top → B p r ≤ top
  high : ∀ p q, p ≠ q → ¬ B p q ≤ E p

/-- The wells of a list stand in a row such that the lowest pass between two wells is the highest
gap between them. -/
theorem in_row [Heights H] {E : P → H} {B : P → P → H} (pass : Passes E B) :
    ∀ (k : Nat) (l : List P), l.length ≤ k → l ≠ [] →
    ∃ (m : Nat) (pos : P → Nat) (at_ : Nat → P) (gap : Nat → H),
      (∀ x, x ∈ l → pos x ≤ m ∧ at_ (pos x) = x) ∧
      (∀ i, i ≤ m → at_ i ∈ l ∧ pos (at_ i) = i) ∧
      ∀ x y, x ∈ l → y ∈ l → pos x < pos y → ∀ top,
        (B x y ≤ top ↔ ∀ i, pos x ≤ i → i < pos y → gap i ≤ top) := by
  have dec : DecidableEq P := fun _ _ => Classical.propDecidable _
  intro k
  induction k with
  | zero =>
    intro l h ne
    cases l with
    | nil => exact absurd rfl ne
    | cons a l => simp at h
  | succ k ih =>
    intro l len ne
    by_cases two : ∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y
    · -- the closest pair
      obtain ⟨⟨p, q⟩, hpq, diff, min⟩ := least_in (fun x : P × P => B x.1 x.2)
        (fun x => x.1 ≠ x.2) (l.bind fun x => l.map fun y => (x, y)) (by
          obtain ⟨x, y, hx, hy, ne⟩ := two
          exact ⟨(x, y), List.mem_bind.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩, ne⟩)
      have diff : p ≠ q := diff
      have hpq : p ∈ l ∧ q ∈ l := by
        obtain ⟨x, hx, m⟩ := List.mem_bind.1 hpq
        obtain ⟨y, hy, e⟩ := List.mem_map.1 m
        cases e
        exact ⟨hx, hy⟩
      obtain ⟨hp, hq⟩ := hpq
      have min : ∀ x y, x ∈ l → y ∈ l → x ≠ y → ∀ top, B x y ≤ top → B p q ≤ top := by
        intro x y hx hy ne top le
        exact Heights.trans (min (x, y)
          (List.mem_bind.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩) ne) le
      -- everything sees `p` and `q` alike
      have twin : ∀ x, x ∈ l → x ≠ p → x ≠ q → ∀ top, B p x ≤ top ↔ B q x ≤ top := by
        intro x hx a b top
        constructor
        · intro h
          exact pass.join q p x top (Ne.symm b) (Ne.symm diff) (Ne.symm a)
            (pass.symm _ _ _ (min p x hp hx (Ne.symm a) top h)) h
        · intro h
          exact pass.join p q x top (Ne.symm a) diff (Ne.symm b) (min q x hq hx (Ne.symm b) top h) h
      have mem : ∀ x, x ∈ l.filter (fun x => decide (x ≠ p)) ↔ x ∈ l ∧ x ≠ p := by
        intro x; simp [List.mem_filter]
      have hq' := (mem q).2 ⟨hq, Ne.symm diff⟩
      have short : (l.filter (fun x => decide (x ≠ p))).length ≤ k := by
        have a : l.countP (fun x => decide (x ≠ p)) < l.countP (fun _ => true) :=
          count_lt l (fun _ _ _ => rfl) ⟨p, hp, rfl, by simp⟩
        have b : l.countP (fun _ => true) ≤ l.length := List.countP_le_length _
        rw [← List.countP_eq_length_filter]
        omega
      obtain ⟨m, pos, at_, gap, one, onto, law⟩ := ih _ short (List.ne_nil_of_mem hq')
      have law : ∀ x y, x ∈ l → y ∈ l → x ≠ p → y ≠ p → pos x < pos y → ∀ top,
          (B x y ≤ top ↔ ∀ i, pos x ≤ i → i < pos y → gap i ≤ top) := fun x y hx hy a b =>
        law x y ((mem x).2 ⟨hx, a⟩) ((mem y).2 ⟨hy, b⟩)
      have one : ∀ x, x ∈ l → x ≠ p → pos x ≤ m ∧ at_ (pos x) = x := fun x hx a =>
        one x ((mem x).2 ⟨hx, a⟩)
      have onto : ∀ i, i ≤ m → at_ i ∈ l ∧ at_ i ≠ p ∧ pos (at_ i) = i := fun i hi =>
        let ⟨a, b⟩ := onto i hi
        let ⟨a, c⟩ := (mem _).1 a
        ⟨a, c, b⟩
      have same : ∀ x, x ∈ l → x ≠ p → pos x = pos q → x = q := fun x hx a e => by
        rw [← (one x hx a).2, e, (one q hq (Ne.symm diff)).2]
      have hm := (one q hq (Ne.symm diff)).1
      refine ⟨m + 1, fun x => if x = p then pos q + 1 else if pos x ≤ pos q then pos x
          else pos x + 1, fun i => if i ≤ pos q then at_ i else if i = pos q + 1 then p
          else at_ (i - 1), fun i => if i < pos q then gap i else if i = pos q then B p q
          else gap (i - 1), ?_, ?_, ?_⟩
      · intro x hx
        by_cases e : x = p
        · simp only [if_pos e]
          refine ⟨by omega, ?_⟩
          rw [if_neg (by omega), e]; simp
        · simp only [if_neg e]
          obtain ⟨a, b⟩ := one x hx e
          by_cases c : pos x ≤ pos q
          · simp only [if_pos c]; exact ⟨by omega, b⟩
          · simp only [if_neg c]
            refine ⟨by omega, ?_⟩
            rw [if_neg (by omega), if_neg (by omega)]
            exact b
      · intro i hi
        by_cases c : i ≤ pos q
        · simp only [if_pos c]
          obtain ⟨a, b, d⟩ := onto i (by omega)
          refine ⟨a, ?_⟩
          rw [if_neg b, d, if_pos c]
        · by_cases c' : i = pos q + 1
          · subst c'
            simp only [if_neg c, if_pos]
            exact ⟨hp, trivial⟩
          · simp only [if_neg c, if_neg c']
            obtain ⟨a, b, d⟩ := onto (i - 1) (by omega)
            refine ⟨a, ?_⟩
            rw [if_neg b, d, if_neg (by omega)]
            omega
      · intro x y hx hy lt top
        by_cases ex : x = p
        · subst ex
          have ey : y ≠ x := by
            intro e; subst e; exact absurd lt (Nat.lt_irrefl _)
          simp only [if_pos, if_neg ey] at lt ⊢
          have far : ¬ pos y ≤ pos q := by
            intro h; rw [if_pos h] at lt; omega
          rw [if_neg far] at lt ⊢
          have yq : y ≠ q := by intro e; subst e; exact far (Nat.le_refl _)
          rw [twin y hy ey yq, law q y hq hy (Ne.symm diff) ey (by omega) top]
          constructor
          · intro h i a b
            rw [if_neg (by omega), if_neg (by omega)]
            exact h _ (by omega) (by omega)
          · intro h i a b
            have := h (i + 1) (by omega) (by omega)
            rw [if_neg (by omega), if_neg (by omega)] at this
            exact this
        · by_cases ey : y = p
          · subst ey
            simp only [if_pos, if_neg ex] at lt ⊢
            have near : pos x ≤ pos q := by
              apply Classical.byContradiction
              intro h; rw [if_neg h] at lt; omega
            rw [if_pos near] at lt ⊢
            by_cases xq : x = q
            · subst xq
              constructor
              · intro h i a b
                have e : i = pos x := by omega
                rw [if_neg (by omega), if_pos e]
                exact pass.symm _ _ _ h
              · intro h
                have := h (pos x) (Nat.le_refl _) (by omega)
                rw [if_neg (by omega), if_pos rfl] at this
                exact pass.symm _ _ _ this
            · have lt' : pos x < pos q := by
                have : pos x ≠ pos q := fun e => xq (same x hx ex e)
                omega
              have t := twin x hx ex xq top
              have t : B x y ≤ top ↔ B x q ≤ top :=
                ⟨fun h => pass.symm _ _ _ (t.1 (pass.symm _ _ _ h)),
                  fun h => pass.symm _ _ _ (t.2 (pass.symm _ _ _ h))⟩
              rw [t]
              constructor
              · intro h i a b
                by_cases c : i < pos q
                · rw [if_pos c]
                  exact (law x q hx hq ex (Ne.symm diff) lt' top).1 h i a c
                · rw [if_neg c, if_pos (by omega)]
                  exact min x q hx hq xq top h
              · intro h
                refine (law x q hx hq ex (Ne.symm diff) lt' top).2 fun i a b => ?_
                have := h i a (by omega)
                rwa [if_pos b] at this
          · simp only [if_neg ex, if_neg ey] at lt ⊢
            have lt' : pos x < pos y := by
              by_cases a : pos x ≤ pos q <;> by_cases b : pos y ≤ pos q <;>
                simp only [a, b, if_true, if_false] at lt <;> omega
            have xy : x ≠ y := by intro e; subst e; omega
            rw [law x y hx hy ex ey lt' top]
            by_cases b : pos y ≤ pos q
            · rw [if_pos b, if_pos (by omega : pos x ≤ pos q)]
              constructor
              · intro h i c d
                rw [if_pos (by omega)]; exact h i c d
              · intro h i c d
                have := h i c d
                rwa [if_pos (by omega)] at this
            · rw [if_neg b]
              by_cases a : pos x ≤ pos q
              · rw [if_pos a]
                constructor
                · intro h i c d
                  by_cases e : i < pos q
                  · rw [if_pos e]; exact h i c (by omega)
                  · by_cases e' : i = pos q
                    · rw [if_neg e, if_pos e']
                      exact min x y hx hy xy top ((law x y hx hy ex ey lt' top).2 h)
                    · rw [if_neg e, if_neg e']; exact h _ (by omega) (by omega)
                · intro h i c d
                  by_cases e : i < pos q
                  · have := h i c (by omega)
                    rwa [if_pos e] at this
                  · have := h (i + 1) (by omega) (by omega)
                    rwa [if_neg (by omega), if_neg (by omega)] at this
              · rw [if_neg a]
                constructor
                · intro h i c d
                  rw [if_neg (by omega), if_neg (by omega)]
                  exact h _ (by omega) (by omega)
                · intro h i c d
                  have := h (i + 1) (by omega) (by omega)
                  rwa [if_neg (by omega), if_neg (by omega)] at this
    · cases l with
      | nil => exact absurd rfl ne
      | cons a l =>
        have all : ∀ x, x ∈ a :: l → x = a := fun x hx =>
          Classical.byContradiction fun ne => two ⟨x, a, hx, List.mem_cons_self _ _, ne⟩
        refine ⟨0, fun _ => 0, fun _ => a, fun _ => E a, fun x hx => ⟨Nat.le_refl _, (all x hx).symm⟩,
          fun i hi => ⟨List.mem_cons_self _ _, (Nat.le_zero.1 hi).symm⟩, fun x y _ _ lt => absurd lt (by simp)⟩
