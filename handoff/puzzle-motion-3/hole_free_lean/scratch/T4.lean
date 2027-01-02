-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import T2
namespace HoleFreeBars
open Tracks
open PairGates (Machine Slide put put_same put_other put_slide put_self)

variable {I J K X : Type}


section Island

/-- The sum of the first `n` values. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => total n g + g n

theorem total_add (g h : Nat → Int) : ∀ n, total n (fun i => g i + h i) = total n g + total n h
  | 0 => rfl
  | n + 1 => by
    show total n (fun i => g i + h i) + (g n + h n) = total n g + g n + (total n h + h n)
    rw [total_add g h n]; omega

theorem total_zero {g : Nat → Int} : ∀ n, (∀ i, i < n → g i = 0) → total n g = 0
  | 0, _ => rfl
  | n + 1, h => by
    show total n g + g n = 0
    rw [total_zero n fun i l => h i (by omega), h n (by omega)]; rfl

theorem total_swap (g : Nat → Nat → Int) (m : Nat) :
    ∀ n, total n (fun i => total m (g i)) = total m fun j => total n fun i => g i j
  | 0 => (total_zero m fun _ _ => rfl).symm
  | n + 1 => by
    show total n (fun i => total m (g i)) + total m (g n) =
      total m fun j => total n (fun i => g i j) + g n j
    rw [total_swap g m n, total_add]

theorem total_drop {g u : Nat → Int} : ∀ n, (∀ i, i < n → g i = u i - u (i + 1)) →
    total n g = u 0 - u n
  | 0, _ => by show (0 : Int) = _; omega
  | n + 1, h => by
    show total n g + g n = _
    rw [total_drop n fun i l => h i (by omega), h n (by omega)]; omega

theorem total_one {g : Nat → Int} {k : Nat} : ∀ n, k < n → (∀ i, i < n → i ≠ k → g i = 0) →
    total n g = g k
  | 0, l, _ => absurd l (Nat.not_lt_zero _)
  | n + 1, l, h => by
    show total n g + g n = _
    by_cases e : n = k
    · subst e; rw [total_zero n fun i l' => h i (by omega) (by omega)]; omega
    · rw [total_one n (by omega) fun i l' => h i (by omega), h n (by omega) e]; omega

theorem total_same {g h : Nat → Int} : ∀ n, (∀ i, i < n → g i = h i) → total n g = total n h
  | 0, _ => rfl
  | n + 1, e => by
    show total n g + g n = total n h + h n
    rw [total_same n fun i l => e i (by omega), e n (by omega)]

/-- Without loops, a count along steps that respects squares is a difference of heights. -/
theorem height {A : Table X} [Nonempty X] (flat : Flat A) {w : X → X → Int}
    (h : Action A fun p q k => k + w p q) :
    ∃ g : X → Int, ∀ p q, A.ok p → A.ok q → A.step p q → w p q = g p - g q := by
  let f : X → X → Int → Int := fun p q k => k + w p q
  let C : X → X → Prop := fun p q => ∃ a, Walk A p a q
  let rep : X → X := fun p => Classical.epsilon (C p)
  have path : ∀ p, A.ok p → ∃ a, Walk A p a (rep p) := fun p o =>
    Classical.epsilon_spec (p := C p) ⟨p, [], .stop o⟩
  have pick : ∀ p, ∃ v : Int, ∀ a, Walk A p a (rep p) → act f p a 0 = v := by
    intro p
    by_cases o : ∃ a, Walk A p a (rep p)
    · obtain ⟨a, u⟩ := o
      exact ⟨act f p a 0, fun b u' => h.same (flat u' u) u.first 0⟩
    · exact ⟨0, fun a u => absurd ⟨a, u⟩ o⟩
  refine ⟨fun p => (pick p).choose, fun p q op oq s => ?_⟩
  have same : C p = C q := funext fun r => propext
    ⟨fun ⟨a, u⟩ => ⟨p :: a, .move oq (A.sym s) u⟩, fun ⟨a, u⟩ => ⟨q :: a, .move op s u⟩⟩
  have e : rep p = rep q := congrArg Classical.epsilon same
  obtain ⟨b, u⟩ := path q oq
  have e1 := (pick q).choose_spec b u
  have e2 := (pick p).choose_spec (q :: b) (by rw [e]; exact .move op s u)
  have e3 : act f p (q :: b) 0 = act f q b 0 + w p q := rfl
  show w p q = (pick p).choose - (pick q).choose
  omega

/-- The count of a step from row `b` to row `b'` in column `a`: crossings of the half line that
starts at the cell `(a0, b0)` and runs between two rows. -/
def jump (a0 b0 a b b' : Nat) : Int :=
  if a0 < a then (if b' ≤ b0 then 0 else 1) - (if b ≤ b0 then 0 else 1) else 0

theorem jump_same {a0 b0 a b : Nat} : jump a0 b0 a b b = 0 := by
  unfold jump; rw [Int.sub_self]; split <;> rfl

theorem jump_back {a0 b0 a b b' : Nat} : jump a0 b0 a b' b + jump a0 b0 a b b' = 0 := by
  unfold jump
  repeat' split
  all_goals omega

theorem jump_square {a0 b0 a a' b b' : Nat} (h : a' = a + 1 ∨ a = a' + 1)
    (k : b' = b + 1 ∨ b = b' + 1) (n1 : ¬ (a = a0 ∧ b = b0)) (n2 : ¬ (a = a0 ∧ b' = b0))
    (n3 : ¬ (a' = a0 ∧ b = b0)) (n4 : ¬ (a' = a0 ∧ b' = b0)) :
    jump a0 b0 a' b b' = jump a0 b0 a b b' := by
  unfold jump
  repeat' split
  all_goals omega

theorem jump_up {a0 b0 a b : Nat} :
    jump a0 b0 a b (b + 1) - jump a0 b0 (a + 1) b (b + 1) = if a = a0 ∧ b = b0 then -1 else 0 := by
  unfold jump
  repeat' split
  all_goals omega

variable {M : Machine I} {x y : I} {a0 b0 : Nat}

theorem jump_action (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (c : Closed M x y a0 b0) :
    Action (table M) fun p q k => k + jump a0 b0 (p x) (p y) (q y) := by
  have yx := Ne.symm xy
  have out : ∀ {p}, M.Legal p → ¬ (p x = a0 ∧ p y = b0) := by
    rintro p o ⟨rfl, rfl⟩; exact c.2.2 ⟨o.fit x y xy, o.fit y x yx⟩
  constructor
  · rintro p q _ _ ⟨a, s⟩ k
    show k + jump a0 b0 (q x) (q y) (p y) + jump a0 b0 (p x) (p y) (q y) = k
    rcases two a with rfl | rfl
    · rw [s.rest y yx, jump_same, jump_same]; omega
    · rw [s.rest x xy]
      have := @jump_back a0 b0 (p x) (p a) (q a); omega
  · have main : ∀ {p q r t}, M.Legal p → M.Legal q → M.Legal r → M.Legal t → Slide x p q →
        Slide y q r → Slide y p t → Slide x t r →
        jump a0 b0 (q x) (q y) (r y) + jump a0 b0 (p x) (p y) (q y) =
          jump a0 b0 (t x) (t y) (r y) + jump a0 b0 (p x) (p y) (t y) := by
      intro p q r t op oq or ot s1 s2 s3 s4
      have n1 := out op; have n2 := out oq; have n3 := out or; have n4 := out ot
      have e1 := s1.rest y yx; have e2 := s2.rest x xy; have e3 := s3.rest x xy
      have e4 := s4.rest y yx
      rw [e1, jump_same, e4, jump_same]
      have := jump_square (a0 := a0) (b0 := b0) s1.one s3.one n1 (by rw [← e3]; exact n4)
        (by rw [← e1]; exact n2) (by rw [← e2, ← e4]; exact n3)
      omega
    rintro p q r t op oq or ot ⟨a, b, ne, s1, s2, s3, s4⟩ k
    show k + jump a0 b0 (q x) (q y) (r y) + jump a0 b0 (p x) (p y) (q y) =
      k + jump a0 b0 (t x) (t y) (r y) + jump a0 b0 (p x) (p y) (t y)
    rcases two a with rfl | rfl
    · obtain rfl : b = y := (two b).resolve_left (Ne.symm ne)
      have := main op oq or ot s1 s2 s3 s4; omega
    · obtain rfl : b = x := (two b).resolve_right (Ne.symm ne)
      have := main op ot or oq s3 s4 s1 s2; omega

theorem side {T T' : Prop} [Decidable T] [Decidable T'] {z : Int} (h1 : T → ¬ T' → z = 0)
    (h2 : T' → ¬ T → z = 0) : (if T then z else 0) = if T' then z else 0 := by
  by_cases a : T <;> by_cases b : T'
  · rw [if_pos a, if_pos b]
  · rw [if_pos a, if_neg b, h1 a b]
  · rw [if_neg a, if_pos b, h2 b a]
  · rw [if_neg a, if_neg b]

open Classical in
/-- **An island gives a loop.** If some closed cell of the board of two bars does not reach the rim
through closed cells that share sides or corners, then the machine has a loop. -/
theorem island (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (c : Closed M x y a0 b0)
    (n : ¬ Tied M x y a0 b0) : ¬ Flat (table M) := by
  intro flat
  have yx := Ne.symm xy
  haveI : Nonempty (I → Nat) := ⟨fun _ => 0⟩
  obtain ⟨g, hg⟩ := height flat (jump_action (a0 := a0) (b0 := b0) xy two c)
  let In : Nat → Nat → Prop := fun a b => Closed M x y a b ∧ ¬ Tied M x y a b
  let Op : Nat → Nat → Prop := fun a b => M.Legal (cell x a b)
  let T : Nat → Nat → Prop := fun a b => In a b ∨ In (a + 1) b ∨ In a (b + 1) ∨ In (a + 1) (b + 1)
  let φ : Nat → Nat → Int := fun a b => g (cell x a b)
  let hz : Nat → Nat → Int := fun a b => φ a b - φ (a + 1) b
  let vt : Nat → Nat → Int := fun a b => φ a b - φ a (b + 1) - jump a0 b0 a b (b + 1)
  have inner : ∀ {a b}, In a b → (1 ≤ a ∧ a < M.top x) ∧ 1 ≤ b ∧ b < M.top y := by
    intro a b h
    have r : ¬ Rim M x y a b := fun r => h.2 (.rim h.1 r)
    have h1 := h.1.1; have h2 := h.1.2.1
    unfold Rim at r; omega
  have shut : ∀ {a b}, a ≤ M.top x → b ≤ M.top y → ¬ Op a b → Closed M x y a b := by
    intro a b l1 l2 no
    refine ⟨l1, l2, fun ⟨h1, h2⟩ => no ⟨fun k => ?_, fun i j ne => ?_⟩⟩
    · rcases two k with rfl | rfl
      · rw [cell_x]; exact l1
      · rw [cell_y xy]; exact l2
    · rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
      · exact absurd rfl ne
      · rw [cell_x, cell_y xy]; exact h1
      · rw [cell_x, cell_y xy]; exact h2
      · exact absurd rfl ne
  have near : ∀ {a b a' b'}, In a b → (a' = a ∨ a' = a + 1 ∨ a = a' + 1) →
      (b' = b ∨ b' = b + 1 ∨ b = b' + 1) → ¬ In a' b' → Op a' b' := by
    intro a b a' b' h h1 h2 no
    have i := inner h
    refine Classical.byContradiction fun o => ?_
    have c' := shut (by omega) (by omega) o
    have t : Tied M x y a' b' := Classical.byContradiction fun t => no ⟨c', t⟩
    by_cases e : a' = a ∧ b' = b
    · rw [e.1, e.2] at t; exact h.2 t
    · exact h.2 (.next h.1 (by unfold Near Beside; omega) t)
  have touch : ∀ {a b a' b'}, T a b → (a' = a ∨ a' = a + 1) → (b' = b ∨ b' = b + 1) →
      ¬ In a' b' → Op a' b' := by
    intro a b a' b' t h1 h2 no
    rcases t with t | t | t | t <;> exact near t (by omega) (by omega) no
  have hzero : ∀ {a b}, Op a b → Op (a + 1) b → hz a b = 0 := by
    intro a b o o'
    have := hg _ _ o o' ⟨x, .inl (by rw [cell_x, cell_x]), fun j ne => by
      obtain rfl := (two j).resolve_left ne
      rw [cell_y xy, cell_y xy]⟩
    rw [cell_y xy, cell_y xy, jump_same] at this
    show g _ - g _ = 0
    omega
  have vzero : ∀ {a b}, Op a b → Op a (b + 1) → vt a b = 0 := by
    intro a b o o'
    have := hg _ _ o o' ⟨y, .inl (by rw [cell_y xy, cell_y xy]), fun j ne => by
      obtain rfl := (two j).resolve_right ne
      rw [cell_x, cell_x]⟩
    rw [cell_x, cell_y xy, cell_y xy] at this
    show g _ - g _ - _ = 0
    omega
  let A := M.top x
  let B := M.top y
  -- the sum along the columns
  have s1 : total A (fun a => total B fun b => (if T a b then hz a b else 0) -
      if T a b then hz a (b + 1) else 0) = 0 := by
    refine total_zero _ fun a _ => ?_
    rw [total_drop (u := fun b => if T a b then hz a b else 0) B fun b _ => ?_]
    · have e1 : (if T a 0 then hz a 0 else 0) = 0 := by
        by_cases t : T a 0
        · rw [if_pos t]
          exact hzero (touch t (.inl rfl) (.inl rfl) fun h => by have := inner h; omega)
            (touch t (.inr rfl) (.inl rfl) fun h => by have := inner h; omega)
        · rw [if_neg t]
      have e2 : (if T a B then hz a B else 0) = 0 := by
        refine if_neg fun t => ?_
        rcases t with t | t | t | t <;> · have := inner t; omega
      show (if T a 0 then hz a 0 else 0) - (if T a B then hz a B else 0) = 0
      rw [e1, e2]; rfl
    · show _ - _ = _ - if T a (b + 1) then hz a (b + 1) else 0
      rw [side (T := T a b) (T' := T a (b + 1)) (z := hz a (b + 1))]
      · intro t t'
        exact hzero (touch t (.inl rfl) (.inr rfl) fun h => t' (.inl h))
          (touch t (.inr rfl) (.inr rfl) fun h => t' (.inr (.inl h)))
      · intro t t'
        exact hzero (touch t (.inl rfl) (.inl rfl) fun h => t' (.inr (.inr (.inl h))))
          (touch t (.inr rfl) (.inl rfl) fun h => t' (.inr (.inr (.inr h))))
  have s2 : total B (fun b => total A fun a => (if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0) = 0 := by
    refine total_zero _ fun b _ => ?_
    rw [total_drop (u := fun a => if T a b then vt a b else 0) A fun a _ => ?_]
    · have e1 : (if T 0 b then vt 0 b else 0) = 0 := by
        by_cases t : T 0 b
        · rw [if_pos t]
          exact vzero (touch t (.inl rfl) (.inl rfl) fun h => by have := inner h; omega)
            (touch t (.inl rfl) (.inr rfl) fun h => by have := inner h; omega)
        · rw [if_neg t]
      have e2 : (if T A b then vt A b else 0) = 0 := by
        refine if_neg fun t => ?_
        rcases t with t | t | t | t <;> · have := inner t; omega
      show (if T 0 b then vt 0 b else 0) - (if T A b then vt A b else 0) = 0
      rw [e1, e2]; rfl
    · show _ - _ = _ - if T (a + 1) b then vt (a + 1) b else 0
      rw [side (T := T a b) (T' := T (a + 1) b) (z := vt (a + 1) b)]
      · intro t t'
        exact vzero (touch t (.inr rfl) (.inl rfl) fun h => t' (.inl h))
          (touch t (.inr rfl) (.inr rfl) fun h => t' (.inr (.inr (.inl h))))
      · intro t t'
        exact vzero (touch t (.inl rfl) (.inl rfl) fun h => t' (.inr (.inl h)))
          (touch t (.inl rfl) (.inr rfl) fun h => t' (.inr (.inr (.inr h))))
  -- the same sum, square by square
  have here : In a0 b0 := ⟨c, n⟩
  have i0 := inner here
  rw [← total_swap] at s2
  have s3 := total_add (fun a => total B fun b => (if T a b then hz a b else 0) -
      if T a b then hz a (b + 1) else 0) (fun a => total B fun b => -((if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0)) A
  have neg : ∀ (g : Nat → Int) m, total m (fun b => - g b) = - total m g := by
    intro g m
    induction m with
    | zero => rfl
    | succ m ih => show total m (fun b => - g b) + - g m = - (total m g + g m); rw [ih]; omega
  have s4 : total A (fun a => total B fun b => -((if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0)) = 0 := by
    rw [total_same A fun a _ => neg (fun b => (if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0) B, neg, s2]; rfl
  rw [s1, s4, total_same A fun a _ => (total_add _ _ B).symm] at s3
  have cellsum : ∀ a b, ((if T a b then hz a b else 0) - if T a b then hz a (b + 1) else 0) +
      -((if T a b then vt a b else 0) - if T a b then vt (a + 1) b else 0) =
      if a = a0 ∧ b = b0 then -1 else 0 := by
    intro a b
    by_cases t : T a b
    · rw [if_pos t, if_pos t, if_pos t, if_pos t, ← @jump_up a0 b0 a b]
      show (φ a b - φ (a + 1) b) - (φ a (b + 1) - φ (a + 1) (b + 1)) +
        -((φ a b - φ a (b + 1) - jump a0 b0 a b (b + 1)) -
          (φ (a + 1) b - φ (a + 1) (b + 1) - jump a0 b0 (a + 1) b (b + 1))) = _
      omega
    · rw [if_neg t, if_neg t, if_neg t, if_neg t, if_neg]
      · rfl
      · rintro ⟨rfl, rfl⟩; exact t (.inl here)
  rw [total_same A fun a _ => total_same B fun b _ => cellsum a b,
    total_one A i0.1.2 fun a _ ne => total_zero B fun b _ => if_neg fun e => ne e.1,
    total_one B i0.2.2 fun b _ ne => if_neg fun e => ne e.2, if_pos ⟨rfl, rfl⟩] at s3
  omega

/-- **When two bars have a loop.** Exactly when their board has an island: a closed cell that does
not reach the rim through closed cells that share sides or corners. -/
theorem two_bars_loop (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) :
    HasLoop (table M) ↔ ∃ a b, Closed M x y a b ∧ ¬ Tied M x y a b := by
  constructor
  · intro l
    refine Classical.byContradiction fun no => l.not_flat (no_island M xy two fun a b c => ?_)
    exact Classical.byContradiction fun t => no ⟨a, b, c, t⟩
  · rintro ⟨a, b, c, t⟩
    refine Classical.byContradiction fun no => island M xy two c t ?_
    exact flat_of_closed fun x a w => Classical.byContradiction fun d => no ⟨x, a, w, d⟩

/-- Two bars with three positions each. The cells `(0, 0)` and `(1, 1)` are closed. -/
def corner : Machine Bool where
  top _ := 2
  ok _ _ a b := ¬ (a = b ∧ a ≤ 1)

/-- A loose cell need not give a loop: here `(1, 1)` touches the other wall at a corner only. -/
theorem corner_loose : ¬ OnePiece corner ∧ ¬ HasLoop (table corner) := by
  have shut : ∀ {a b}, Closed corner false true a b → a = b ∧ a ≤ 1 := by
    intro a b c
    exact Classical.byContradiction fun n => c.2.2 ⟨n, fun h => n ⟨h.1.symm, by omega⟩⟩
  have c0 : Closed corner false true 0 0 := ⟨by decide, by decide, fun h => h.1 ⟨rfl, by decide⟩⟩
  have c1 : Closed corner false true 1 1 := ⟨by decide, by decide, fun h => h.1 ⟨rfl, by decide⟩⟩
  constructor
  · intro whole
    cases whole false true (by decide) 1 1 c1 with
    | rim _ r => rcases r with r | r | r | r <;> exact absurd r (by decide)
    | next _ s t => have := shut t.closed; unfold Beside at s; omega
  · intro l
    obtain ⟨a, b, c, n⟩ :=
      (two_bars_loop corner (x := false) (y := true) (by decide) (by decide)).1 l
    obtain ⟨rfl, h⟩ := shut c
    refine n ?_
    by_cases e : a = 0
    · subst e; exact .rim c0 (.inl rfl)
    · obtain rfl : a = 1 := by omega
      exact .next c1 (.inr ⟨by omega, by omega⟩) (.rim c0 (.inl rfl))

end Island
#print axioms corner_loose
end HoleFreeBars
