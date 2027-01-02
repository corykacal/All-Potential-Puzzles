-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Exchange rates between kinds of puzzles

A puzzle has positions, moves, a start and goals. Moves may be one-way. A fair transformation
(`Fair`) matches the positions of two puzzles. Start goes with start, goals go exactly with goals,
and one move on either side is answered by one move on the other. So solutions keep their lengths
and dead ends stay dead ends.

A box of buttons (`Twisty`) is a puzzle of another kind, like a twisty puzzle or a dial. Every
button can be pressed in every position, nothing is ever blocked, and every press can be undone.

What a puzzle player should take away. Blocking is never needed when moves can be undone: any maze
is fairly a box of buttons that always work, and the number of buttons is the greatest number of
doors of a room. Irreversible moves are another matter. They can be had from undoable buttons as
long as one can get back in several moves, but the price in positions can double with every step.
And a tilting tray cannot even be a one-way ring of three positions.

What is proved:

* `buttons_exact`. Take a finite puzzle whose moves can be undone and in which every position has a
  move. A box with `k` undoable buttons that is fairly this puzzle exists if and only if no position
  has more than `k` moves. The box can be made so that no press is ever idle and that it has one
  position for every move (a move and its undoing count as two). The button number `b` says: go out
  by door number `b`, counted from the door by which you came in.
* `undoable_buttons_iff`. A finite puzzle, with one-way moves allowed, is fairly some finite box of
  undoable buttons if and only if every move can be taken back by further moves.
* `reset_price`. The ladder with `n` rungs: climb one rung or drop to the floor. A box of `k`
  undoable buttons, every press a move, that is fairly the ladder has at least `(k / (k - 1)) ^ n`
  positions. `reset_price_idle` is the version where presses without effect are allowed.
* `reset_exact`. For two buttons the least number of positions is exactly `2 ^ n`. The box that
  attains it is a ring of `n` two-faced discs that is turned by one place, with or without a flip at
  the gate. The ladder itself has `n + 1` positions and two buttons that cannot be undone.
* `tray_returns` and `ring_gap`. In a tray that is tilted, every move is followed by some move that
  the next move takes back. So no tray is fairly a one-way ring of three or more positions, while
  one undoable button is.

What is not covered. Positions of a box may have to be counted in the thousands while the box has
few parts: the ring has `2 ^ n` positions and `n` discs. That the two laws in `Tray` hold for round
marbles is a written argument in research/universal/exchange_rates.md. Solids, friction and springs
are not treated.

What was known. That every connected graph with the same even number of moves everywhere is a graph
of undoable buttons is a theorem of Gross (1977). Counting doors from the door of arrival is the
rule of exploration sequences (Koucky). The counting of pairs by rows and columns is classical.
-/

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

/-! #### The ring of two-faced discs attains the price -/

/-- `n` two-faced discs in a row, the newest first. -/
def Discs : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Discs n

def Discs.init : {n : Nat} → Discs (n + 1) → Discs n
  | 0, _ => ()
  | _ + 1, (c, r) => (c, init r)

def Discs.last : {n : Nat} → Discs (n + 1) → Bool
  | 0, (c, _) => c
  | _ + 1, (_, r) => last r

def Discs.snoc : {n : Nat} → Discs n → Bool → Discs (n + 1)
  | 0, _, a => (a, ())
  | _ + 1, (c, r), a => (c, snoc r a)

theorem Discs.init_snoc : ∀ {n : Nat} (r : Discs n) (a : Bool), (r.snoc a).init = r
  | 0, _, _ => rfl
  | _ + 1, (c, r), a => congrArg (Prod.mk c) (init_snoc r a)

theorem Discs.last_snoc : ∀ {n : Nat} (r : Discs n) (a : Bool), (r.snoc a).last = a
  | 0, _, _ => rfl
  | _ + 1, (_, r), a => last_snoc r a

theorem Discs.snoc_last : ∀ {n : Nat} (x : Discs (n + 1)), x.init.snoc x.last = x
  | 0, (_, ()) => rfl
  | _ + 1, (c, r) => congrArg (Prod.mk c) (snoc_last r)

/-- The number of white discs in a row at the gate. -/
def Discs.run : {n : Nat} → Discs n → Nat
  | 0, _ => 0
  | _ + 1, (c, r) => if c then run r + 1 else 0

theorem Discs.run_le : ∀ {n : Nat} (x : Discs n), x.run ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, (c, r) => by
    have := run_le r
    cases c <;> simp [run]
    exact this

theorem Discs.run_init : ∀ {n : Nat} (x : Discs (n + 1)), x.init.run = min n x.run
  | 0, x => by simp [run]
  | n + 1, (c, r) => by
    have := run_init r
    cases c
    · simp [run, init]
    · simp only [run, init, if_pos, this]
      omega

def Discs.fill (b : Bool) : (n : Nat) → Discs n
  | 0 => ()
  | n + 1 => (b, fill b n)

theorem Discs.run_black : ∀ n, (fill false n).run = 0
  | 0 => rfl
  | _ + 1 => rfl

def Discs.all : (n : Nat) → List (Discs n)
  | 0 => [()]
  | n + 1 => (all n).map (Prod.mk true) ++ (all n).map (Prod.mk false)

theorem Discs.all_length : ∀ n, (all n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp only [all, List.length_append, List.length_map, all_length n]; omega

theorem Discs.all_mem : ∀ {n : Nat} (x : Discs n), x ∈ all n
  | 0, () => List.mem_cons_self _ _
  | n + 1, (c, r) => by
    cases c
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨r, all_mem r, rfl⟩))
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨r, all_mem r, rfl⟩))

theorem Discs.all_nodup : ∀ n, (all n).Nodup
  | 0 => List.nodup_cons.2 ⟨List.not_mem_nil _, List.Pairwise.nil⟩
  | n + 1 => by
    refine nodup_join (nodup_map (fun x y e => (Prod.mk.inj e).2) (all_nodup n))
      (nodup_map (fun x y e => (Prod.mk.inj e).2) (all_nodup n)) ?_
    intro a h1 h2
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, _, e⟩ := List.mem_map.1 h2
    exact absurd (Prod.mk.inj e).1 (by decide)

def discs (n : Nat) : Listing (Discs n) := ⟨Discs.all n, Discs.all_nodup n, Discs.all_mem⟩

/-- Two buttons. Both turn the ring by one place, so the last disc passes the gate and becomes the
first. Button 1 also flips it at the gate. -/
def ring (n : Nat) : Twisty (Discs (n + 1)) 2 where
  press b x := (xor x.last (b.val == 1), x.init)
  undo b x := x.2.snoc (xor x.1 (b.val == 1))
  undo_press b x := by
    show x.init.snoc (xor (xor x.last _) _) = x
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Discs.snoc_last]
  press_undo b x := by
    show (xor (x.2.snoc _).last _, (x.2.snoc _).init) = x
    rw [Discs.last_snoc, Discs.init_snoc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rfl

theorem ring_run (n : Nat) (b : Fin 2) (x : Discs (n + 1)) :
    ((ring n).press b x).run =
      if xor x.last (b.val == 1) then min (x.run + 1) (n + 1) else 0 := by
  show (if _ then x.init.run + 1 else 0) = _
  rw [Discs.run_init]
  split
  · exact (by omega : ∀ a : Nat, min n a + 1 = min (a + 1) (n + 1)) _
  · rfl

/-- **The ring is fairly the ladder.** -/
theorem ring_ladder (n : Nat) :
    Fair ((ring n).puzzle (Discs.fill false _) fun x => x.run = n + 1) (ladder (n + 1))
      (fun x i => x.run = i.val) where
  start := Discs.run_black _
  goal x p h := by show x.run = n + 1 ↔ p.val = n + 1; rw [h]
  forth := by
    rintro x p _ h ⟨b, rfl⟩
    have e := ring_run n b x
    refine ⟨⟨((ring n).press b x).run, Nat.lt_succ_of_le (Discs.run_le _)⟩, ?_, rfl⟩
    show ((ring n).press b x).run = 0 ∨ ((ring n).press b x).run = min (p.val + 1) (n + 1)
    simp only [e, ← h]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  back := by
    intro x p p' h m
    have pick : ∀ c : Bool, ∃ b : Fin 2, xor x.last (b.val == 1) = c := by
      intro c
      cases x.last <;> cases c
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    rcases m with m | m
    · obtain ⟨b, hb⟩ := pick false
      exact ⟨_, ⟨b, rfl⟩, by rw [ring_run, hb, m]; rfl⟩
    · obtain ⟨b, hb⟩ := pick true
      exact ⟨_, ⟨b, rfl⟩, by rw [ring_run, hb, m, h]; rfl⟩

/-- **Exactly `2 ^ n`.** A box of two always possible and undoable buttons, every press a move, that
is fairly the ladder with `n` rungs, exists with `m` positions only if `m` is at least `2 ^ n`, and
it exists with `2 ^ n` positions. Without the demand that a press can be undone `n + 1` positions
are enough, since climb and drop are two such buttons on the ladder itself. -/
theorem reset_exact (n : Nat) :
    (∀ (X : Type) (L : Listing X) (B : Twisty X 2) (s : X) (g : X → Prop)
      (R : X → Fin (n + 1) → Prop), Fair (B.puzzle s g) (ladder n) R → 2 ^ n ≤ L.all.length) ∧
    ∃ (X : Type) (L : Listing X) (B : Twisty X 2) (s : X) (g : X → Prop)
      (R : X → Fin (n + 1) → Prop), L.all.length = 2 ^ n ∧ Fair (B.puzzle s g) (ladder n) R := by
  refine ⟨fun X L B s g R F => by simpa using reset_price B L s g R F, ?_⟩
  match n with
  | 0 =>
    refine ⟨Unit, ⟨[()], List.nodup_cons.2 ⟨List.not_mem_nil _, List.Pairwise.nil⟩,
      fun _ => List.mem_cons_self _ _⟩, ⟨fun _ x => x, fun _ x => x, fun _ _ => rfl, fun _ _ => rfl⟩,
      (), fun _ => True, fun _ _ => True, rfl, trivial, ?_, ?_, ?_⟩
    · intro _ p _
      have : p.val = 0 := by omega
      exact ⟨fun _ => this, fun _ => trivial⟩
    · intro _ _ _ _ _; exact ⟨0, Or.inl rfl, trivial⟩
    · intro _ _ _ _ _; exact ⟨(), ⟨0, rfl⟩, trivial⟩
  | n + 1 => exact ⟨_, discs (n + 1), ring n, _, _, _, Discs.all_length _, ring_ladder n⟩

/-! ### Never an idle press -/

section doors

open Classical

/-- The place of `q` in a list, counted from 0. -/
noncomputable def pos : List P → P → Nat
  | [], _ => 0
  | a :: l, q => if q = a then 0 else pos l q + 1

/-- Entry number `i` of a list, or `d` if the list is too short. -/
def nth : List P → Nat → P → P
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, i + 1, d => nth l i d

theorem pos_lt : ∀ {l : List P} {q : P}, q ∈ l → pos l q < l.length
  | a :: l, q, h => by
    by_cases e : q = a
    · simp [pos, e]
    · have := pos_lt ((List.mem_cons.1 h).resolve_left e)
      simp only [pos, if_neg e, List.length_cons]
      omega

theorem nth_pos : ∀ {l : List P} {q : P} (d : P), q ∈ l → nth l (pos l q) d = q
  | a :: l, q, d, h => by
    by_cases e : q = a
    · simp [pos, e, nth]
    · simp only [pos, if_neg e, nth]
      exact nth_pos d ((List.mem_cons.1 h).resolve_left e)

theorem nth_mem : ∀ {l : List P} {i : Nat} (d : P), i < l.length → nth l i d ∈ l
  | a :: l, 0, _, _ => List.mem_cons_self _ _
  | _ :: l, i + 1, d, h => List.mem_cons_of_mem _ (nth_mem d (by simpa using h))

theorem pos_nth : ∀ {l : List P} {i : Nat} (d : P), l.Nodup → i < l.length → pos l (nth l i d) = i
  | a :: l, 0, _, _, _ => by simp [nth, pos]
  | a :: l, i + 1, d, nd, h => by
    have nd' := List.nodup_cons.1 nd
    have hi : i < l.length := by simpa using h
    have ne : nth l i d ≠ a := fun e => nd'.1 (e ▸ nth_mem d hi)
    simp only [nth, pos, if_neg ne, pos_nth d nd'.2 hi]

/-- Door number `i` after door `q`, going round. -/
noncomputable def turn (l : List P) (i : Nat) (q : P) : P :=
  nth l ((pos l q + i) % l.length) q

noncomputable def turnBack (l : List P) (i : Nat) (q : P) : P :=
  nth l ((pos l q + (l.length - i % l.length)) % l.length) q

theorem turn_mem {l : List P} {q : P} (i : Nat) (h : q ∈ l) : turn l i q ∈ l :=
  nth_mem _ (Nat.mod_lt _ (List.length_pos_of_mem h))

theorem turnBack_mem {l : List P} {q : P} (i : Nat) (h : q ∈ l) : turnBack l i q ∈ l :=
  nth_mem _ (Nat.mod_lt _ (List.length_pos_of_mem h))

theorem around (a i m : Nat) (h : a < m) :
    ((a + i) % m + (m - i % m)) % m = a ∧ ((a + (m - i % m)) % m + i) % m = a := by
  have hm : 0 < m := by omega
  have hi := Nat.mod_lt i hm
  have e : i = m * (i / m) + i % m := (Nat.div_add_mod i m).symm
  constructor
  · rw [Nat.mod_add_mod]
    have : a + i + (m - i % m) = a + m * (i / m + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [Nat.mod_add_mod]
    have : a + (m - i % m) + i = a + m * (i / m + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem back_turn {l : List P} {q : P} (nd : l.Nodup) (i : Nat) (h : q ∈ l) :
    turnBack l i (turn l i q) = q := by
  have hm := List.length_pos_of_mem h
  unfold turnBack
  rw [show pos l (turn l i q) = (pos l q + i) % l.length from pos_nth q nd (Nat.mod_lt _ hm),
    (around _ i _ (pos_lt h)).1]
  exact nth_pos _ h

theorem turn_back {l : List P} {q : P} (nd : l.Nodup) (i : Nat) (h : q ∈ l) :
    turn l i (turnBack l i q) = q := by
  have hm := List.length_pos_of_mem h
  unfold turn
  rw [show pos l (turnBack l i q) = (pos l q + (l.length - i % l.length)) % l.length from
    pos_nth q nd (Nat.mod_lt _ hm), (around _ i _ (pos_lt h)).2]
  exact nth_pos _ h

/-- From any door every door is reached by one turn of fewer than `l.length` doors. -/
theorem turn_onto {l : List P} {q r : P} (hq : q ∈ l) (hr : r ∈ l) :
    ∃ i, i < l.length ∧ turn l i q = r := by
  have h1 := pos_lt hq
  have h2 := pos_lt hr
  have hm : 0 < l.length := by omega
  refine ⟨(pos l r + (l.length - pos l q)) % l.length, Nat.mod_lt _ hm, ?_⟩
  unfold turn
  rw [Nat.add_mod_mod, show pos l q + (pos l r + (l.length - pos l q)) = pos l r + l.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  exact nth_pos _ hr

/-- Every move can be undone by one move. -/
def Puzzle.Undoable (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- No position has more than `k` different moves. -/
def Puzzle.Width (Z : Puzzle P) (k : Nat) : Prop :=
  ∀ p, ∀ l : List P, l.Nodup → (∀ q, q ∈ l → Z.move p q) → l.length ≤ k

noncomputable def exits (L : Listing P) (Z : Puzzle P) (p : P) : List P :=
  L.all.filter fun q => decide (Z.move p q)

theorem exits_mem {L : Listing P} {Z : Puzzle P} {p q : P} : q ∈ exits L Z p ↔ Z.move p q :=
  ⟨fun h => of_decide_eq_true (List.mem_filter.1 h).2,
    fun h => List.mem_filter.2 ⟨L.mem q, decide_eq_true h⟩⟩

theorem exits_nodup (L : Listing P) (Z : Puzzle P) (p : P) : (exits L Z p).Nodup :=
  L.nodup.sublist (List.filter_sublist _)

/-- A position of the never idle box: where the walker stands and through which door he came. -/
def Arrival (Z : Puzzle P) : Type := { a : P × P // Z.move a.1 a.2 }

/-- **The walker's buttons.** Button `b` says: count `b` doors on from the door through which you
came, and go through. -/
noncomputable def walker (L : Listing P) (Z : Puzzle P) (rev : Z.Undoable) (k : Nat) :
    Twisty (Arrival Z) k where
  press b a := ⟨(turn (exits L Z a.1.1) b.val a.1.2, a.1.1),
    rev _ _ (exits_mem.1 (turn_mem _ (exits_mem.2 a.2)))⟩
  undo b a := ⟨(a.1.2, turnBack (exits L Z a.1.2) b.val a.1.1),
    exits_mem.1 (turnBack_mem _ (exits_mem.2 (rev _ _ a.2)))⟩
  undo_press b a := Subtype.ext (Prod.ext rfl
    (back_turn (exits_nodup L Z _) b.val (exits_mem.2 a.2)))
  press_undo b a := Subtype.ext (Prod.ext
    (turn_back (exits_nodup L Z _) b.val (exits_mem.2 (rev _ _ a.2))) rfl)

/-- All pairs of entries of two lists. -/
def pairs (l m : List P) : List (P × P) := l.bind fun p => m.map (Prod.mk p)

theorem pairs_nodup {m : List P} (hm : m.Nodup) : ∀ {l : List P}, l.Nodup → (pairs l m).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, hl => by
    have hl' := List.nodup_cons.1 hl
    refine nodup_join (l := m.map (Prod.mk a)) (m := pairs l m)
      (nodup_map (fun x y e => (Prod.mk.inj e).2) hm) (pairs_nodup hm hl'.2) fun c h1 h2 => ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨p, hp, h⟩ := List.mem_bind.1 h2
    obtain ⟨y, _, e⟩ := List.mem_map.1 h
    exact hl'.1 ((Prod.mk.inj e).1 ▸ hp)

/-- The members of a list with a property, as a list of members of the subtype. -/
noncomputable def sub {Y : Type} (p : Y → Prop) : List Y → List { y // p y }
  | [] => []
  | a :: l => if h : p a then ⟨a, h⟩ :: sub p l else sub p l

theorem sub_mem {Y : Type} {p : Y → Prop} : ∀ {l : List Y} {y : { y // p y }}, y ∈ sub p l ↔ y.1 ∈ l
  | [], y => by simp [sub]
  | a :: l, y => by
    by_cases h : p a
    · simp only [sub, dif_pos h, List.mem_cons, sub_mem (l := l)]
      exact ⟨fun h => h.imp (congrArg Subtype.val) id, fun h => h.imp Subtype.ext id⟩
    · simp only [sub, dif_neg h, List.mem_cons, sub_mem (l := l)]
      exact ⟨Or.inr, fun e => e.resolve_left fun e => h (e ▸ y.2)⟩

theorem sub_nodup {Y : Type} {p : Y → Prop} : ∀ {l : List Y}, l.Nodup → (sub p l).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, hl => by
    have hl' := List.nodup_cons.1 hl
    by_cases h : p a
    · simp only [sub, dif_pos h, List.nodup_cons, sub_mem]
      exact ⟨hl'.1, sub_nodup hl'.2⟩
    · simp only [sub, dif_neg h]
      exact sub_nodup hl'.2

theorem sub_length {Y : Type} {p : Y → Prop} : ∀ l : List Y,
    (sub p l).length = (l.filter fun y => decide (p y)).length
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [sub, h, sub_length l]

/-- The number of moves of a finite puzzle. A move and its undoing count as two. -/
noncomputable def moves (L : Listing P) (Z : Puzzle P) : Nat :=
  ((pairs L.all L.all).filter fun a => decide (Z.move a.1 a.2)).length

noncomputable def arrivals (L : Listing P) (Z : Puzzle P) : Listing (Arrival Z) where
  all := sub (fun a : P × P => Z.move a.1 a.2) (pairs L.all L.all)
  nodup := sub_nodup (pairs_nodup L.nodup L.nodup)
  mem a := sub_mem.2 (List.mem_bind.2 ⟨a.1.1, L.mem _, List.mem_map.2 ⟨a.1.2, L.mem _, rfl⟩⟩)

end doors

/-- **Every reversible puzzle is a box of buttons that are always possible, never idle and
undoable, and the greatest number of moves at one position is the exact number of buttons.**
Take a finite puzzle whose moves can be undone and in which every position has a move. Let `k` be a
number. Two things are equivalent. First, no position has more than `k` moves. Second, there is a
finite box with `k` buttons and a reading, such that every press is possible in every position and
can be undone, every press is a move of the puzzle and changes the reading, and every move of the
puzzle is one press away. The box can be taken with one position for every move. -/
theorem buttons_exact (L : Listing P) (Z : Puzzle P) (rev : Z.Undoable)
    (changes : ∀ p, ¬ Z.move p p) (busy : ∀ p, ∃ q, Z.move p q) (k : Nat) :
    (Z.Width k → ∃ (X : Type) (L' : Listing X) (B : Twisty X k) (s : X) (g : X → Prop) (r : X → P),
      L'.all.length = moves L Z ∧ (∀ p, ∃ x, r x = p) ∧ (∀ b x, r (B.press b x) ≠ r x) ∧
      Fair (B.puzzle s g) Z fun x p => r x = p) ∧
    ((∃ (X : Type) (B : Twisty X k) (s : X) (g : X → Prop) (r : X → P),
      (∀ p, ∃ x, r x = p) ∧ Fair (B.puzzle s g) Z fun x p => r x = p) → Z.Width k) := by
  constructor
  · intro wide
    obtain ⟨q0, h0⟩ := busy Z.start
    refine ⟨Arrival Z, arrivals L Z, walker L Z rev k, ⟨(Z.start, q0), h0⟩,
      fun a => Z.goal a.1.1, fun a => a.1.1, sub_length _, fun p => ?_, fun b a e => ?_,
      rfl, fun a p h => by cases h; exact Iff.rfl, ?_, ?_⟩
    · obtain ⟨q, h⟩ := busy p
      exact ⟨⟨(p, q), h⟩, rfl⟩
    · have h := ((walker L Z rev k).press b a).2
      have e2 : ((walker L Z rev k).press b a).1.1 = ((walker L Z rev k).press b a).1.2 := e
      rw [e2] at h
      exact changes _ h
    · rintro a p _ rfl ⟨b, rfl⟩
      exact ⟨_, rev _ _ ((walker L Z rev k).press b a).2, rfl⟩
    · rintro a p p' rfl m
      obtain ⟨i, hi, e⟩ := turn_onto (exits_mem (L := L).2 a.2) (exits_mem (L := L).2 m)
      have hk : i < k := Nat.lt_of_lt_of_le hi
        (wide a.1.1 _ (exits_nodup L Z _) fun q h => exits_mem.1 h)
      exact ⟨(walker L Z rev k).press ⟨i, hk⟩ a, ⟨_, rfl⟩, e⟩
  · rintro ⟨X, B, s, g, r, onto, F⟩ p l nd all
    obtain ⟨x, hx⟩ := onto p
    have := nodup_le (m := (fins k).map fun b => r (B.press b x)) nd fun q hq => by
      obtain ⟨_, ⟨b, rfl⟩, e⟩ := F.back x p q hx (all q hq)
      exact List.mem_map.2 ⟨b, fins_mem b, e⟩
    rwa [List.length_map, fins_length] at this

/-! ### Which one-way puzzles are boxes of undoable buttons -/

/-- A solution with any number of moves. -/
inductive Route (Z : Puzzle P) : P → P → Prop
  | stay (p : P) : Route Z p p
  | go {p q r : P} : Z.move p q → Route Z q r → Route Z p r

/-- A route written as the list of its positions. -/
inductive Path (Z : Puzzle P) : P → List P → P → Prop
  | stay (p : P) : Path Z p [p] p
  | go {p q r : P} {l : List P} : Z.move p q → Path Z q l r → Path Z p (p :: l) r

/-- From any position of a path there is a path that is a tail of it. -/
theorem Path.tail {Z : Puzzle P} {p r : P} {l : List P} (w : Path Z p l r) :
    l.Nodup → ∀ q, q ∈ l → ∃ l', l'.Nodup ∧ Path Z q l' r := by
  induction w with
  | stay p =>
    intro nd q hq
    obtain rfl := List.mem_singleton.1 hq
    exact ⟨[q], nd, .stay q⟩
  | go m w ih =>
    intro nd q hq
    rcases List.mem_cons.1 hq with h | h
    · subst h; exact ⟨_, nd, .go m w⟩
    · exact ih (List.nodup_cons.1 nd).2 q h

/-- Every route can be shortened to one that repeats no position. -/
theorem Route.simple {Z : Puzzle P} {p r : P} (w : Route Z p r) :
    ∃ l, l.Nodup ∧ Path Z p l r := by
  induction w with
  | stay p => exact ⟨[p], List.nodup_cons.2 ⟨List.not_mem_nil _, List.Pairwise.nil⟩, .stay p⟩
  | @go p q r m _ ih =>
    obtain ⟨l, nd, w⟩ := ih
    rcases Classical.em (p ∈ l) with h | h
    · exact w.tail nd p h
    · exact ⟨p :: l, List.nodup_cons.2 ⟨h, nd⟩, .go m w⟩

/-- A one-to-one change of all positions with its inverse. -/
structure Turn (P : Type) where
  to : P → P
  back : P → P
  back_to : ∀ x, back (to x) = x
  to_back : ∀ x, to (back x) = x

open Classical in
noncomputable def swap (p q v : P) : P := if v = p then q else if v = q then p else v

theorem swap_swap (p q v : P) : swap p q (swap p q v) = v := by
  unfold swap
  by_cases h1 : v = p
  · subst h1
    by_cases h2 : q = v <;> simp [h2]
  · by_cases h2 : v = q
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- A path from `q` to `p` gives one wheel that turns `p` to `q`, moves every position along a move
or leaves it, and leaves everything off the path. -/
theorem wheel {Z : Puzzle P} {q p : P} {l : List P} (w : Path Z q l p) :
    l.Nodup → ∃ f : Turn P, f.to p = q ∧ (∀ v, v ∉ l → f.to v = v) ∧
      ∀ v, v ≠ p → f.to v = v ∨ Z.move v (f.to v) := by
  induction w with
  | stay p => exact fun _ => ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl,
      fun _ _ => Or.inl rfl⟩
  | @go q q1 p l m w ih =>
    intro nd
    obtain ⟨hq, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨f, top, off, along⟩ := ih nd'
    have hp : p ∈ l := by
      clear ih along off top nd nd' hq m
      induction w with
      | stay => exact List.mem_cons_self _ _
      | go _ _ ih => exact List.mem_cons_of_mem _ ih
    have ne : q ≠ p := fun e => hq (e ▸ hp)
    refine ⟨⟨fun v => f.to (swap p q v), fun v => swap p q (f.back v),
      fun v => by simp only [f.back_to, swap_swap], fun v => by simp only [swap_swap, f.to_back]⟩,
      ?_, ?_, ?_⟩
    · show f.to (swap p q p) = q
      have : swap p q p = q := by simp [swap]
      rw [this]; exact off q hq
    · intro v hv
      have h1 : v ≠ p := fun e => hv (e ▸ List.mem_cons_of_mem _ hp)
      have h2 : v ≠ q := fun e => hv (e ▸ List.mem_cons_self _ _)
      show f.to (swap p q v) = v
      have : swap p q v = v := by simp [swap, h1, h2]
      rw [this]; exact off v fun h => hv (List.mem_cons_of_mem _ h)
    · intro v hv
      show f.to (swap p q v) = v ∨ Z.move v (f.to (swap p q v))
      by_cases h2 : v = q
      · subst h2
        have : swap p v v = p := by simp [swap, hv]
        rw [this, top]; exact Or.inr m
      · have : swap p q v = v := by simp [swap, hv, h2]
        rw [this]; exact along v hv

def iter (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_add (f : X → X) : ∀ a b x, iter f (a + b) x = iter f b (iter f a x)
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega]; exact iter_add f a b (f x)

theorem iter_inj {f : X → X} (inj : ∀ x y, f x = f y → x = y) :
    ∀ n x y, iter f n x = iter f n y → x = y
  | 0, _, _, h => h
  | n + 1, x, y, h => inj _ _ (iter_inj inj n _ _ h)

/-- On finitely many positions a button that can be undone comes back when it is pressed again and
again. -/
theorem comes_back (L : Listing X) {f : X → X} (inj : ∀ u v, f u = f v → u = v) (x : X) :
    ∃ n, iter f (n + 1) x = x := by
  rcases Classical.em (∃ n, iter f (n + 1) x = x) with h | none
  · exact h
  · exfalso
    have nd : ∀ m, ((fins m).map fun i => iter f i.val x).Nodup := by
      intro m
      refine nodup_map (f := fun i : Fin m => iter f i.val x) (fun i j e => ?_) (fins_nodup m)
      have key : ∀ a b, a < b → iter f a x ≠ iter f b x := by
        intro a b hab e
        rw [show b = (b - a) + a by omega, iter_add] at e
        have := iter_inj inj a _ _ e
        exact none ⟨b - a - 1, by rw [show b - a - 1 + 1 = b - a by omega]; exact this.symm⟩
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact absurd e (key _ _ h)
      · exact Fin.ext h
      · exact absurd e.symm (key _ _ h)
    have := nodup_le (nd (L.all.length + 1)) fun y _ => L.mem y
    rw [List.length_map, fins_length] at this
    omega

/-- **Which puzzles are boxes of always possible, undoable buttons?** One-way moves are allowed.
Take a finite puzzle. Some finite box of finitely many buttons, each possible in every position and
each undoable, is fairly this puzzle under a reading if and only if every move can be taken back by
further moves. A press that changes nothing does not count as a move. Then one button for each move
is enough and the box has the same positions. -/
theorem undoable_buttons_iff (L : Listing P) (Z : Puzzle P) (changes : ∀ p, ¬ Z.move p p) :
    (∃ (X : Type) (_ : Listing X) (k : Nat) (B : Twisty X k) (s : X) (g : X → Prop) (r : X → P),
      (∀ p, ∃ x, r x = p) ∧ Fair (B.changes s g) Z fun x p => r x = p) ↔
    ∀ p q, Z.move p q → Route Z q p := by
  constructor
  · rintro ⟨X, L', k, B, s, g, r, onto, F⟩ p q m
    obtain ⟨x, hx⟩ := onto p
    obtain ⟨_, ⟨_, b, rfl⟩, hy⟩ := F.back x p q hx m
    obtain ⟨n, hn⟩ := comes_back L' (fun _ _ => B.inj b) x
    have walk : ∀ n y, Route Z (r y) (r (iter (B.press b) n y)) := by
      intro n
      induction n with
      | zero => exact fun y => .stay _
      | succ n ih =>
        intro y
        rcases Classical.em (B.press b y = y) with h | h
        · have := ih y
          simp only [iter]; rw [h]; exact this
        · obtain ⟨q', m', e⟩ := F.forth y _ _ rfl ⟨fun e => h e.symm, b, rfl⟩
          have := ih (B.press b y)
          simp only [iter]
          exact .go (e ▸ m') this
    have := walk n (B.press b x)
    rw [show iter (B.press b) n (B.press b x) = x from hn, hy, hx] at this
    exact this
  · intro rev
    have each : ∀ a : P × P, ∃ f : Turn P, (∀ v, f.to v = v ∨ Z.move v (f.to v)) ∧
        (Z.move a.1 a.2 → f.to a.1 = a.2) := by
      intro a
      rcases Classical.em (Z.move a.1 a.2) with m | m
      · obtain ⟨l, nd, w⟩ := (rev _ _ m).simple
        obtain ⟨f, top, _, along⟩ := wheel w nd
        refine ⟨f, fun v => ?_, fun _ => top⟩
        rcases Classical.em (v = a.1) with h | h
        · subst h; exact Or.inr (top ▸ m)
        · exact along v h
      · exact ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun _ => Or.inl rfl, fun h => absurd h m⟩
    let as := pairs L.all L.all
    let f : Fin as.length → Turn P := fun i => Classical.choose (each (as.get i))
    have hf := fun i => Classical.choose_spec (each (as.get i))
    refine ⟨P, L, as.length, ⟨fun i => (f i).to, fun i => (f i).back, fun i => (f i).back_to,
      fun i => (f i).to_back⟩, Z.start, Z.goal, id, fun p => ⟨p, rfl⟩, rfl,
      fun x p h => by cases h; exact Iff.rfl, ?_, ?_⟩
    · rintro x p _ rfl ⟨ne, i, rfl⟩
      exact ⟨_, ((hf i).1 x).resolve_left fun h => ne h.symm, rfl⟩
    · rintro x p p' rfl m
      have hm : (x, p') ∈ as := List.mem_bind.2 ⟨x, L.mem _, List.mem_map.2 ⟨p', L.mem _, rfl⟩⟩
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      have h := (hf i).2 (by rw [hi]; exact m)
      refine ⟨p', ⟨fun e => changes _ (e ▸ m), i, ?_⟩, rfl⟩
      calc (f i).to x = (f i).to (as.get i).1 := by rw [congrArg Prod.fst hi]
        _ = (as.get i).2 := h
        _ = p' := congrArg Prod.snd hi

/-! ### Tilting is different -/

/-- A tray that is tilted so that everything slides as far as it can. Every tilt has an opposite.
Tilting one way, back and the same way again gives what the first tilt gave, and a tilt that moved
something leaves room for its opposite to move something. Both hold for any number of round marbles
of one cell each between walls: every open run keeps its marbles in their order, and a tilt packs
them against one end. -/
structure Tray (X : Type) (k : Nat) where
  tilt : Fin k → X → X
  opposite : Fin k → Fin k
  again : ∀ d x, tilt d (tilt (opposite d) (tilt d x)) = tilt d x
  loose : ∀ d x, tilt d x ≠ x → tilt (opposite d) (tilt d x) ≠ tilt d x

/-- The puzzle of the tray. A tilt without effect is not a move. -/
def Tray.puzzle {k : Nat} (T : Tray X k) (start : X) (goal : X → Prop) : Puzzle X where
  move x y := x ≠ y ∧ ∃ d, T.tilt d x = y
  start := start
  goal := goal

/-- **After every move of a tray puzzle there is a move that the next move takes back.** -/
theorem tray_returns {k : Nat} (T : Tray X k) (s : X) (g : X → Prop) (Z : Puzzle P) (r : X → P)
    (onto : ∀ p, ∃ x, r x = p) (F : Fair (T.puzzle s g) Z fun x p => r x = p) :
    ∀ p q, Z.move p q → ∃ q', Z.move q q' ∧ Z.move q' q := by
  intro p q m
  obtain ⟨x, hx⟩ := onto p
  obtain ⟨_, ⟨ne, d, rfl⟩, hy⟩ := F.back x p q hx m
  have away := T.loose d x ne.symm
  obtain ⟨q1, m1, h1⟩ := F.forth (T.tilt d x) q (T.tilt (T.opposite d) (T.tilt d x)) hy
    ⟨away.symm, _, rfl⟩
  obtain ⟨q2, m2, h2⟩ := F.forth _ q1 (T.tilt d x) h1 ⟨away, d, T.again d x⟩
  exact ⟨q1, m1, by rw [← hy, show r (T.tilt d x) = q2 from h2]; exact m2⟩

/-- The one-way ring with `n + 3` positions. -/
def oneWayRing (n : Nat) : Puzzle (Fin (n + 3)) where
  move i j := j.val = (i.val + 1) % (n + 3)
  start := 0
  goal i := i.val = n + 2

/-- **No tray is a one-way ring of three or more positions, but one button that can be undone
is.** -/
theorem ring_gap (n : Nat) :
    (¬ ∃ (X : Type) (k : Nat) (T : Tray X k) (s : X) (g : X → Prop) (r : X → Fin (n + 3)),
      (∀ p, ∃ x, r x = p) ∧ Fair (T.puzzle s g) (oneWayRing n) fun x p => r x = p) ∧
    ∃ (B : Twisty (Fin (n + 3)) 1) (s : Fin (n + 3)) (g : Fin (n + 3) → Prop),
      Fair (B.puzzle s g) (oneWayRing n) fun x p => x = p := by
  constructor
  · rintro ⟨X, k, T, s, g, r, onto, F⟩
    obtain ⟨q', h1, h2⟩ := tray_returns T s g _ r onto F 0 ⟨1, by omega⟩
      (by show 1 = (0 + 1) % (n + 3); rw [Nat.mod_eq_of_lt (by omega)])
    have h1 : q'.val = (1 + 1) % (n + 3) := h1
    have h2 : 1 = (q'.val + 1) % (n + 3) := h2
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    rw [h1] at h2
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd h2 (by decide)
    · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
  · have pos : 0 < n + 3 := by omega
    have a : ∀ i : Fin (n + 3), ((i.val + 1) % (n + 3) + (n + 2)) % (n + 3) = i.val := by
      intro i
      rw [Nat.mod_add_mod, show i.val + 1 + (n + 2) = i.val + (n + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    have b : ∀ i : Fin (n + 3), ((i.val + (n + 2)) % (n + 3) + 1) % (n + 3) = i.val := by
      intro i
      rw [Nat.mod_add_mod, show i.val + (n + 2) + 1 = i.val + (n + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    refine ⟨⟨fun _ i => ⟨(i.val + 1) % (n + 3), Nat.mod_lt _ pos⟩,
      fun _ i => ⟨(i.val + (n + 2)) % (n + 3), Nat.mod_lt _ pos⟩,
      fun _ i => Fin.ext (a i), fun _ i => Fin.ext (b i)⟩, 0, fun i => i.val = n + 2,
      rfl, fun x p h => by cases h; exact Iff.rfl, ?_, ?_⟩
    · rintro x p _ rfl ⟨_, rfl⟩
      exact ⟨⟨(x.val + 1) % (n + 3), Nat.mod_lt _ pos⟩, rfl, rfl⟩
    · rintro x p p' rfl m; exact ⟨p', ⟨0, Fin.ext m.symm⟩, rfl⟩

end ExchangeRates

#print axioms ExchangeRates.buttons_exact
#print axioms ExchangeRates.undoable_buttons_iff
#print axioms ExchangeRates.reset_price
#print axioms ExchangeRates.reset_price_idle
#print axioms ExchangeRates.reset_exact
#print axioms ExchangeRates.ring_gap
