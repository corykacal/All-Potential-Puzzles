-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace ExchangeRates

variable {P X : Type}

/-! ### Puzzles and fair transformations -/

/-- A puzzle: positions, moves, a start and goals. Moves may be one-way. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  start : P
  goal : P → Prop

/-- A fair transformation between two puzzles. Start goes with start, goals go exactly with
goals, and every move on either side is answered by exactly one move on the other. -/
structure Fair (A : Puzzle X) (Z : Puzzle P) (R : X → P → Prop) : Prop where
  start : R A.start Z.start
  goal : ∀ x p, R x p → (A.goal x ↔ Z.goal p)
  forth : ∀ x p x', R x p → A.move x x' → ∃ p', Z.move p p' ∧ R x' p'
  back : ∀ x p p', R x p → Z.move p p' → ∃ x', A.move x x' ∧ R x' p'

/-- A complete list of the positions, each named once. -/
structure Listing (X : Type) where
  all : List X
  nodup : all.Nodup
  mem : ∀ x, x ∈ all

/-- `k` buttons. Every press is possible in every position, and every press can be undone. -/
structure Twisty (X : Type) (k : Nat) where
  press : Fin k → X → X
  undo : Fin k → X → X
  undo_press : ∀ b x, undo b (press b x) = x
  press_undo : ∀ b x, press b (undo b x) = x

/-- The puzzle of the buttons. Every press is a move. -/
def Twisty.puzzle {k : Nat} (B : Twisty X k) (start : X) (goal : X → Prop) : Puzzle X where
  move x y := ∃ b, B.press b x = y
  start := start
  goal := goal

theorem Twisty.inj {k : Nat} (B : Twisty X k) (b : Fin k) {x y : X}
    (h : B.press b x = B.press b y) : x = y := by
  rw [← B.undo_press b x, h, B.undo_press]

/-! ### Counting with lists -/

theorem filter_split (l : List X) (p : X → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [List.filter_cons, h] <;> omega

/-- Pigeonhole. A list without repetitions inside another list is not longer. -/
theorem nodup_le : ∀ {l m : List X}, l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nd, sub => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (sub a (List.mem_cons_self _ _))
    have nd' := List.nodup_cons.1 nd
    have h : l.length ≤ (u ++ v).length := nodup_le nd'.2 fun x hx => by
      have h1 := sub x (List.mem_cons_of_mem _ hx)
      have ne : x ≠ a := fun e => nd'.1 (e ▸ hx)
      simp only [List.mem_append, List.mem_cons] at h1 ⊢
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 ne
      · exact Or.inr h1
    simp only [List.length_cons, List.length_append] at h ⊢
    omega

theorem nodup_map {Y : Type} {f : X → Y} (inj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List X}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, nd => by
    have nd' := List.nodup_cons.1 nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map inj nd'.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    exact nd'.1 (inj _ _ e ▸ hb)

theorem nodup_join : ∀ {l m : List X}, l.Nodup → m.Nodup → (∀ a, a ∈ l → a ∈ m → False) →
    (l ++ m).Nodup
  | [], _, _, hm, _ => hm
  | a :: l, m, hl, hm, sep => by
    have hl' := List.nodup_cons.1 hl
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_join hl'.2 hm fun b h1 h2 => sep b (List.mem_cons_of_mem _ h1) h2⟩
    rcases List.mem_append.1 h with h | h
    · exact hl'.1 h
    · exact sep a (List.mem_cons_self _ _) h

/-- A one-to-one map that keeps a finite list `l` enters a part of `l` at least as often as the
part has members. -/
theorem enters {f : X → X} (inj : ∀ x y, f x = f y → x = y) {l : List X} (nd : l.Nodup)
    (keep : ∀ x, x ∈ l → f x ∈ l) (p : X → Bool) :
    (l.filter p).length ≤ (l.filter fun x => p (f x)).length := by
  have a := filter_split l p
  have b := filter_split l fun x => p (f x)
  have c : ((l.filter fun x => !p (f x)).map f).length ≤ (l.filter fun x => !p x).length := by
    refine nodup_le (nodup_map inj (nd.sublist (List.filter_sublist _))) fun y hy => ?_
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    subst e
    exact List.mem_filter.2 ⟨keep x h1, h2⟩
  rw [List.length_map] at c
  omega

def total : List Nat → Nat
  | [] => 0
  | a :: l => a + total l

theorem total_add {A : Type} (l : List A) (f g : A → Nat) :
    total (l.map fun a => f a + g a) = total (l.map f) + total (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, total, ih]; omega

theorem total_zero {A : Type} (l : List A) : total (l.map fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [List.map_cons, total, ih]

theorem total_ge {A : Type} (l : List A) (f : A → Nat) (c : Nat) (h : ∀ a, a ∈ l → c ≤ f a) :
    l.length * c ≤ total (l.map f) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self _ _)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, total, List.length_cons, Nat.succ_mul]
    omega

/-- Counting the same pairs by rows and by columns. -/
theorem swap_count {A : Type} (bs : List A) (l : List X) (q : A → X → Bool) :
    total (bs.map fun b => (l.filter (q b)).length) =
      total (l.map fun x => (bs.filter fun b => q b x).length) := by
  induction l with
  | nil => simp only [List.filter_nil, List.length_nil, total_zero, List.map_nil, total]
  | cons a l ih =>
    simp only [List.map_cons, total]
    rw [← ih]
    have h : ∀ bs : List A, total (bs.map fun b => ((a :: l).filter (q b)).length) =
        (bs.filter fun b => q b a).length + total (bs.map fun b => (l.filter (q b)).length) := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b bs ih2 =>
        simp only [List.map_cons, total, ih2]
        cases e : q b a <;> simp [List.filter_cons, e] <;> omega
    exact h bs

theorem total_le {A : Type} (l : List A) (f : A → Nat) (p : A → Bool) (c : Nat)
    (h0 : ∀ a, a ∈ l → p a = false → f a = 0) (h1 : ∀ a, a ∈ l → p a = true → f a ≤ c) :
    total (l.map f) ≤ (l.filter p).length * c := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have h2 := ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb))
      (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, total]
    cases e : p a
    · have := h0 a (List.mem_cons_self _ _) e
      rw [List.filter_cons_of_neg (by simp [e])]
      omega
    · have := h1 a (List.mem_cons_self _ _) e
      rw [List.filter_cons_of_pos e, List.length_cons, Nat.succ_mul]
      omega

/-- The numbers below `k`. -/
def fins : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => 0 :: (fins k).map Fin.succ

theorem fins_length : ∀ k, (fins k).length = k
  | 0 => rfl
  | k + 1 => by simp [fins, fins_length k]

theorem fins_mem : ∀ {k : Nat} (i : Fin k), i ∈ fins k
  | k + 1, ⟨0, _⟩ => List.mem_cons_self _ _
  | k + 1, ⟨i + 1, h⟩ => List.mem_cons_of_mem _
      (List.mem_map.2 ⟨⟨i, by omega⟩, fins_mem _, rfl⟩)

theorem fins_nodup : ∀ k, (fins k).Nodup
  | 0 => List.Pairwise.nil
  | k + 1 => by
    rw [fins, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map (fun x y e => Fin.succ_inj.1 e) (fins_nodup k)⟩
    obtain ⟨a, _, e⟩ := List.mem_map.1 h
    exact Fin.succ_ne_zero a e

/-! ### The price of a reset -/

/-- The ladder with `n` rungs. From every rung you may climb one rung or drop to the floor. At the
top a climb leaves you at the top, and on the floor a drop leaves you on the floor. The goal is the
top. -/
def ladder (n : Nat) : Puzzle (Fin (n + 1)) where
  move i j := j.val = 0 ∨ j.val = min (i.val + 1) n
  start := 0
  goal i := i.val = n

/-- The same ladder when only real changes count as moves. -/
def strictLadder (n : Nat) : Puzzle (Fin (n + 1)) where
  move i j := (j.val = 0 ∧ 0 < i.val) ∨ j.val = i.val + 1
  start := 0
  goal i := i.val = n

/-- The puzzle of the buttons when a press without effect does not count as a move. -/
def Twisty.changes {k : Nat} (B : Twisty X k) (start : X) (goal : X → Prop) : Puzzle X where
  move x y := x ≠ y ∧ ∃ b, B.press b x = y
  start := start
  goal := goal

/-- What the two ladders have in common. -/
structure Ladder (n : Nat) (Z : Puzzle (Fin (n + 1))) : Prop where
  start : Z.start = 0
  goal : ∀ i, Z.goal i ↔ i.val = n
  only : ∀ i j, Z.move i j → j.val = 0 ∨ j.val = min (i.val + 1) n
  climb : ∀ i j, j.val = i.val + 1 → Z.move i j
  drop : ∀ i, 0 < i.val → Z.move i 0

theorem ladder_ladder (n : Nat) : Ladder n (ladder n) where
  start := rfl
  goal _ := Iff.rfl
  only _ _ h := h
  climb i j h := Or.inr (by omega)
  drop _ _ := Or.inl rfl

theorem strict_ladder (n : Nat) : Ladder n (strictLadder n) where
  start := rfl
  goal _ := Iff.rfl
  only i j h := by rcases h with h | h <;> omega
  climb _ _ h := Or.inr h
  drop _ h := Or.inl ⟨rfl, h⟩

section reset

variable {k n : Nat} {A : Puzzle X} {Z : Puzzle (Fin (n + 1))} {R : X → Fin (n + 1) → Prop}

theorem top_reached (T : Ladder n Z) (F : Fair A Z R) :
    ∀ i, (h : i ≤ n) → ∃ x, R x ⟨i, by omega⟩
  | 0, _ => ⟨A.start, by have := F.start; rw [T.start] at this; exact this⟩
  | i + 1, h => by
    obtain ⟨x, hx⟩ := top_reached T F i (by omega)
    obtain ⟨y, _, hy⟩ := F.back x _ ⟨i + 1, by omega⟩ hx (T.climb _ _ rfl)
    exact ⟨y, hy⟩

/-- A position of the box stands for one rung only. The least number of moves to the goal tells
which one. -/
theorem one_rung (T : Ladder n Z) (F : Fair A Z R) :
    ∀ d x i j, i.val + d = n → R x i → R x j → j = i := by
  intro d
  induction d with
  | zero =>
    intro x i j e hi hj
    have h2 := (T.goal j).1 ((F.goal x j hj).1 ((F.goal x i hi).2 ((T.goal i).2 (by omega))))
    exact Fin.ext (by omega)
  | succ d ih =>
    intro x i j e hi hj
    have hin : i.val + 1 < n + 1 := by omega
    obtain ⟨y, m, hy⟩ := F.back x i ⟨i.val + 1, hin⟩ hi (T.climb _ _ rfl)
    obtain ⟨j', mj, hy'⟩ := F.forth x j y hj m
    have h := congrArg Fin.val (ih y _ j' (by simp only; omega) hy hy')
    simp only at h
    by_cases top : j.val = n
    · have g := (T.goal i).1 ((F.goal x i hi).1 ((F.goal x j hj).2 ((T.goal j).2 top)))
      omega
    · have := T.only _ _ mj
      have hj := j.isLt
      exact Fin.ext (by omega)

open Classical in
/-- The counting step. Every position that stands for rung `i` or higher has a press that drops, and
only such positions have a press that leads to rung `i + 1` or higher. -/
theorem step (T : Ladder n Z) (F : Fair A Z R) (B : Twisty X k)
    (press : ∀ b x, A.move x (B.press b x) ∨ B.press b x = x)
    (moves : ∀ x y, A.move x y → ∃ b, B.press b x = y)
    (L : List X) (nd : L.Nodup) (live : ∀ x, x ∈ L ↔ ∃ j, R x j)
    (i : Nat) (drop : ∀ j : Fin (n + 1), i ≤ j.val → Z.move j 0) (hi : i < n) :
    k * (L.filter fun x => decide (∃ j, R x j ∧ i + 1 ≤ j.val)).length ≤
      (L.filter fun x => decide (∃ j, R x j ∧ i ≤ j.val)).length * (k - 1) := by
  have one : ∀ x i j, R x i → R x j → j = i := fun x i j hi hj =>
    one_rung T F (n - i.val) x i j (by omega) hi hj
  have keep : ∀ b x, x ∈ L → B.press b x ∈ L := by
    intro b x hx
    obtain ⟨j, hj⟩ := (live x).1 hx
    rcases press b x with h | h
    · obtain ⟨j', _, hj'⟩ := F.forth x j _ hj h
      exact (live _).2 ⟨j', hj'⟩
    · rw [h]; exact hx
  have low := total_ge (fins k)
    (fun b => (L.filter fun x => decide (∃ j, R (B.press b x) j ∧ i + 1 ≤ j.val)).length)
    (L.filter fun x => decide (∃ j, R x j ∧ i + 1 ≤ j.val)).length
    fun b _ => enters (fun x y => B.inj b) nd (keep b)
      fun x => decide (∃ j, R x j ∧ i + 1 ≤ j.val)
  rw [fins_length, swap_count (fins k) L
    fun b x => decide (∃ j, R (B.press b x) j ∧ i + 1 ≤ j.val)] at low
  refine Nat.le_trans low (total_le L _ (fun x => decide (∃ j, R x j ∧ i ≤ j.val)) _ ?_ ?_)
  · intro x hx h
    obtain ⟨j, hj⟩ := (live x).1 hx
    have hlow : j.val < i := by
      apply Nat.lt_of_not_le
      intro h'
      exact (of_decide_eq_false h) ⟨j, hj, h'⟩
    rw [List.length_eq_zero, List.filter_eq_nil]
    intro b _ h2
    obtain ⟨j2, hj2, le⟩ := of_decide_eq_true h2
    rcases press b x with m | m
    · obtain ⟨j3, mj, hj3⟩ := F.forth x j _ hj m
      have := T.only _ _ mj
      have := one _ _ _ hj2 hj3
      subst this
      omega
    · rw [m] at hj2
      have := one _ _ _ hj2 hj
      subst this
      omega
  · intro x _ h
    obtain ⟨j, hj, le⟩ := of_decide_eq_true h
    obtain ⟨y, m, hy⟩ := F.back x j 0 hj (drop j le)
    obtain ⟨b, hb⟩ := moves x y m
    have hsplit := filter_split (fins k)
      fun b => decide (∃ j, R (B.press b x) j ∧ i + 1 ≤ j.val)
    rw [fins_length] at hsplit
    have hmem : b ∈ (fins k).filter
        fun b => !decide (∃ j, R (B.press b x) j ∧ i + 1 ≤ j.val) := by
      refine List.mem_filter.2 ⟨fins_mem b, ?_⟩
      have : ¬ ∃ j, R (B.press b x) j ∧ i + 1 ≤ j.val := by
        rintro ⟨j2, hj2, le2⟩
        rw [hb] at hj2
        have := one _ _ _ hy hj2
        subst this
        exact absurd le2 (by simp)
      simp [this]
    have := List.length_pos_of_mem hmem
    omega

open Classical in
theorem bound (T : Ladder n Z) (F : Fair A Z R) (B : Twisty X k) (X' : Listing X)
    (press : ∀ b x, A.move x (B.press b x) ∨ B.press b x = x)
    (moves : ∀ x y, A.move x y → ∃ b, B.press b x = y)
    (a : Nat) (drop : ∀ j : Fin (n + 1), a ≤ j.val → Z.move j 0) (ha : a ≤ n) :
    k ^ (n - a) ≤ X'.all.length * (k - 1) ^ (n - a) := by
  let L := X'.all.filter fun x => decide (∃ j, R x j)
  have nd : L.Nodup := X'.nodup.sublist (List.filter_sublist _)
  have live : ∀ x, x ∈ L ↔ ∃ j, R x j := fun x =>
    ⟨fun h => of_decide_eq_true (List.mem_filter.1 h).2,
      fun h => List.mem_filter.2 ⟨X'.mem x, decide_eq_true h⟩⟩
  let S := fun i => (L.filter fun x => decide (∃ j, R x j ∧ i ≤ j.val)).length
  have all : ∀ d, d ≤ n - a → k ^ d * S (a + d) ≤ S a * (k - 1) ^ d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 : k * S (a + d + 1) ≤ S (a + d) * (k - 1) :=
        step T F B press moves L nd live (a + d) (fun j hj => drop j (by omega)) (by omega)
      calc k ^ (d + 1) * S (a + (d + 1))
          = k ^ d * (k * S (a + d + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]; rfl
        _ ≤ k ^ d * (S (a + d) * (k - 1)) := Nat.mul_le_mul_left _ h2
        _ = (k ^ d * S (a + d)) * (k - 1) := by rw [Nat.mul_assoc]
        _ ≤ (S a * (k - 1) ^ d) * (k - 1) := Nat.mul_le_mul_right _ h1
        _ = S a * (k - 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
  have top := all (n - a) (Nat.le_refl _)
  have pos : 1 ≤ S (a + (n - a)) := by
    obtain ⟨x, hx⟩ := top_reached T F n (Nat.le_refl _)
    exact List.length_pos_of_mem (List.mem_filter.2
      ⟨(live x).2 ⟨_, hx⟩, decide_eq_true ⟨_, hx, by simp only; omega⟩⟩)
  have le : S a ≤ X'.all.length :=
    Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  calc k ^ (n - a) = k ^ (n - a) * 1 := (Nat.mul_one _).symm
    _ ≤ k ^ (n - a) * S (a + (n - a)) := Nat.mul_le_mul_left _ pos
    _ ≤ S a * (k - 1) ^ (n - a) := top
    _ ≤ _ := Nat.mul_le_mul_right _ le

end reset

/-- **The price of a reset.** Let `k` buttons be always possible and undoable, on finitely many
positions, and let every press be a move. If the box is fairly the ladder with `n` rungs, it has at
least `(k / (k - 1)) ^ n` positions. -/
theorem reset_price {k n : Nat} (B : Twisty X k) (X' : Listing X) (s : X) (g : X → Prop)
    (R : X → Fin (n + 1) → Prop) (F : Fair (B.puzzle s g) (ladder n) R) :
    k ^ n ≤ X'.all.length * (k - 1) ^ n :=
  bound (ladder_ladder n) F B X' (fun b _ => Or.inl ⟨b, rfl⟩) (fun _ _ h => h) 0
    (fun _ _ => Or.inl rfl) (Nat.zero_le _)

/-- Presses without effect save at most one factor. -/
theorem reset_price_idle {k n : Nat} (hn : 0 < n) (B : Twisty X k) (X' : Listing X) (s : X)
    (g : X → Prop) (R : X → Fin (n + 1) → Prop)
    (F : Fair (B.changes s g) (strictLadder n) R) :
    k ^ (n - 1) ≤ X'.all.length * (k - 1) ^ (n - 1) := by
  refine bound (strict_ladder n) F B X' (fun b x => ?_) (fun _ _ h => h.2) 1
    (fun j h => Or.inl ⟨rfl, h⟩) hn
  rcases Classical.em (B.press b x = x) with h | h
  · exact Or.inr h
  · exact Or.inl ⟨fun e => h e.symm, b, rfl⟩
