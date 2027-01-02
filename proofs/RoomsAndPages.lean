/-!
# Every finite presentation as rooms and pages

WORK IN PROGRESS. The file `OneBodyLoops.lean` studies one loose part in a housing. Its closed
plays should form a group with one generator for each room and one relation for each page. The
rooms stand in a fixed order. A page opens some of the rooms. Its relation says that the product
of the generators of its open rooms, taken in the order of the rooms, is trivial.

This file is about the algebra only. The goal is a proof that every finite presentation of a
group can be brought into this form. Unproved so far: the comparison of the two presentations.

The method is the one of H. Tietze (1908): add a generator together with a relation that
defines it.
-/

namespace RoomsAndPages

/-! ## Groups -/

/-- A group. -/
class Grp (G : Type) extends Mul G where
  one : G
  inv : G → G
  mul_assoc' : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul' : ∀ a : G, one * a = a
  mul_one' : ∀ a : G, a * one = a
  inv_mul' : ∀ a : G, inv a * a = one
  mul_inv' : ∀ a : G, a * inv a = one

instance (G : Type) [Grp G] : OfNat G 1 := ⟨Grp.one⟩
local postfix:max "⁻¹" => Grp.inv

variable {G H : Type} [Grp G] [Grp H] {α : Type}

theorem mul_assoc (a b c : G) : a * b * c = a * (b * c) := Grp.mul_assoc' a b c
theorem one_mul (a : G) : 1 * a = a := Grp.one_mul' a
theorem mul_one (a : G) : a * 1 = a := Grp.mul_one' a
theorem inv_mul (a : G) : a⁻¹ * a = 1 := Grp.inv_mul' a
theorem mul_inv (a : G) : a * a⁻¹ = 1 := Grp.mul_inv' a

theorem inv_of_mul {a b : G} (h : a * b = 1) : b = a⁻¹ := by
  rw [← one_mul b, ← inv_mul a, mul_assoc, h, mul_one]

theorem inv_inv (a : G) : a⁻¹⁻¹ = a := (inv_of_mul (inv_mul a)).symm
theorem one_inv : (1 : G)⁻¹ = 1 := (inv_of_mul (one_mul 1)).symm

/-- A map that respects products. -/
def Hom (f : G → H) : Prop := ∀ a b, f (a * b) = f a * f b

theorem hom_one {f : G → H} (hf : Hom f) : f 1 = 1 := by
  have e : f 1 = f 1 * f 1 := by rw [← hf, one_mul]
  have h : (f 1)⁻¹ * f 1 = (f 1)⁻¹ * (f 1 * f 1) := congrArg _ e
  rw [← mul_assoc, inv_mul, one_mul] at h
  exact h.symm

theorem hom_inv {f : G → H} (hf : Hom f) (a : G) : f a⁻¹ = (f a)⁻¹ :=
  inv_of_mul (by rw [← hf, mul_inv, hom_one hf])

/-! ## Words

A word is a list of letters. A letter is a generator with a sign. The sign `true` stands for the
generator and `false` for its inverse. -/

/-- A list of generators with signs. -/
abbrev Word (α : Type) := List (α × Bool)

/-- The value of a letter when the generator `a` stands for `x a`. -/
def letter (x : α → G) (l : α × Bool) : G := if l.2 then x l.1 else (x l.1)⁻¹

/-- The value of a word, multiplied from left to right. -/
def eval (x : α → G) : Word α → G
  | [] => 1
  | l :: w => letter x l * eval x w

theorem eval_append (x : α → G) : ∀ u v : Word α, eval x (u ++ v) = eval x u * eval x v
  | [], v => (one_mul _).symm
  | l :: u, v => by
    show letter x l * eval x (u ++ v) = letter x l * eval x u * eval x v
    rw [eval_append x u v, mul_assoc]

theorem letter_not (x : α → G) (a : α) (e : Bool) : letter x (a, !e) = (letter x (a, e))⁻¹ := by
  cases e
  · exact (inv_inv _).symm
  · rfl

theorem hom_letter {f : G → H} (hf : Hom f) (x : α → G) (l : α × Bool) :
    f (letter x l) = letter (fun a => f (x a)) l := by
  obtain ⟨a, e⟩ := l
  cases e
  · exact hom_inv hf _
  · rfl

theorem hom_eval {f : G → H} (hf : Hom f) (x : α → G) : ∀ w : Word α, f (eval x w) = eval (fun a => f (x a)) w
  | [] => hom_one hf
  | l :: w => by
    show f (letter x l * eval x w) = letter _ l * eval _ w
    rw [hf, hom_letter hf, hom_eval hf x w]

/-! ## The congruence of a presentation -/

/-- Two words are the same when one can be turned into the other by finitely many changes. A change
puts in or takes out a generator next to its inverse, or a whole relation `r` with `R r`. -/
inductive Same (R : Word α → Prop) : Word α → Word α → Prop
  | refl (u : Word α) : Same R u u
  | symm {u v : Word α} : Same R u v → Same R v u
  | trans {u v w : Word α} : Same R u v → Same R v w → Same R u w
  | cancel (u v : Word α) (a : α) (e : Bool) : Same R (u ++ (a, e) :: (a, !e) :: v) (u ++ v)
  | rel (u v : Word α) {r : Word α} : R r → Same R (u ++ r ++ v) (u ++ v)

variable {R : Word α → Prop}

/-- The same words have the same value in every group where the relations hold. -/
theorem same_eval {x : α → G} (h : ∀ r, R r → eval x r = 1) {u v : Word α} (s : Same R u v) : eval x u = eval x v := by
  induction s with
  | refl u => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cancel u v a e =>
    rw [eval_append, eval_append]
    show _ * (letter x (a, e) * (letter x (a, !e) * eval x v)) = _
    rw [letter_not, ← mul_assoc (letter x (a, e)), mul_inv, one_mul]
  | rel u v hr => rw [eval_append, eval_append, eval_append, h _ hr, mul_one]

theorem Same.left {u v : Word α} (w : Word α) (s : Same R u v) : Same R (w ++ u) (w ++ v) := by
  induction s with
  | refl u => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | cancel u v a e => rw [← List.append_assoc, ← List.append_assoc]; exact .cancel _ _ _ _
  | rel u v hr =>
    have e := Same.rel (w ++ u) v hr
    simpa only [List.append_assoc] using e

theorem Same.right {u v : Word α} (w : Word α) (s : Same R u v) : Same R (u ++ w) (v ++ w) := by
  induction s with
  | refl u => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | cancel u v a e =>
    have e := Same.cancel (R := R) u (v ++ w) a e
    simpa only [List.append_assoc, List.cons_append] using e
  | rel u v hr =>
    have e := Same.rel u (v ++ w) hr
    simpa only [List.append_assoc] using e

/-- The word that undoes `w`. -/
def undo (w : Word α) : Word α := (w.map fun l => (l.1, !l.2)).reverse

theorem undo_cons (l : α × Bool) (w : Word α) : undo (l :: w) = undo w ++ [(l.1, !l.2)] := by
  simp only [undo, List.map_cons, List.reverse_cons]

theorem same_undo_right : ∀ w : Word α, Same R (w ++ undo w) []
  | [] => .refl _
  | (a, e) :: w => by
    rw [undo_cons]
    have h1 := ((same_undo_right w).right [(a, !e)]).left [(a, e)]
    have h2 := Same.cancel (R := R) [] [] a e
    have h3 := h1.trans h2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3

theorem same_undo_left : ∀ w : Word α, Same R (undo w ++ w) []
  | [] => .refl _
  | (a, e) :: w => by
    rw [undo_cons]
    have h2 := Same.cancel (R := R) (undo w) w a (!e)
    rw [Bool.not_not] at h2
    have h3 := h2.trans (same_undo_left w)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3

theorem Same.undo {u v : Word α} (s : Same R u v) : Same R (undo u) (undo v) := by
  have h1 := (s.symm.right (RoomsAndPages.undo v)).left (RoomsAndPages.undo u)
  have h2 := (same_undo_left (R := R) u).right (RoomsAndPages.undo v)
  have h3 := (same_undo_right (R := R) v).left (RoomsAndPages.undo u)
  rw [List.append_assoc] at h2
  rw [List.append_nil] at h3
  exact h3.symm.trans (h1.trans h2)

/-! ## The group of a presentation -/

/-- Words up to the congruence. -/
def setoid (R : Word α → Prop) : Setoid (Word α) := ⟨Same R, .refl, .symm, .trans⟩

/-- The group with the generators `α` and the relations `R`. Its elements are classes of words. -/
def Pres (R : Word α → Prop) : Type := Quotient (setoid R)

/-- The class of a word. -/
def cls (R : Word α → Prop) (w : Word α) : Pres R := Quotient.mk (setoid R) w

/-- Two words have the same class exactly when they are the same. -/
theorem cls_eq {u v : Word α} : cls R u = cls R v ↔ Same R u v :=
  ⟨fun h => Quotient.exact (s := setoid R) h, fun h => Quotient.sound (s := setoid R) h⟩

/-- Classes are multiplied by writing one word after the other. -/
instance : Grp (Pres R) where
  mul := Quotient.lift₂ (fun u v => cls R (u ++ v)) fun _ _ _ _ h h' => cls_eq.2 ((h.right _).trans (h'.left _))
  one := cls R []
  inv := Quotient.lift (fun u => cls R (undo u)) fun _ _ h => cls_eq.2 h.undo
  mul_assoc' := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (cls R) (List.append_assoc a b c)
  one_mul' := by
    rintro ⟨a⟩
    rfl
  mul_one' := by
    rintro ⟨a⟩
    exact congrArg (cls R) (List.append_nil a)
  inv_mul' := by
    rintro ⟨a⟩
    exact cls_eq.2 (same_undo_left a)
  mul_inv' := by
    rintro ⟨a⟩
    exact cls_eq.2 (same_undo_right a)

theorem cls_append (u v : Word α) : cls R (u ++ v) = cls R u * cls R v := rfl

theorem cls_letter (l : α × Bool) : letter (fun a => cls R [(a, true)]) l = cls R [l] := by
  obtain ⟨a, e⟩ := l
  cases e <;> rfl

/-- In the group of classes every word has its own class as value. -/
theorem eval_cls : ∀ w : Word α, eval (fun a => cls R [(a, true)]) w = cls R w
  | [] => rfl
  | l :: w => by
    show letter _ l * eval _ w = _
    rw [cls_letter, eval_cls w]
    rfl

/-- The relations hold in the group of classes. -/
theorem cls_rel {r : Word α} (hr : R r) : eval (fun a => cls R [(a, true)]) r = 1 := by
  rw [eval_cls]
  have e := Same.rel (R := R) [] [] hr
  rw [List.nil_append, List.append_nil] at e
  exact cls_eq.2 e

/-- Two words are the same exactly when they have the same value in every group in which the
relations hold. -/
theorem same_iff {u v : Word α} : Same R u v ↔
    ∀ (K : Type) [Grp K] (x : α → K), (∀ r, R r → eval x r = 1) → eval x u = eval x v := by
  refine ⟨fun s K _ x h => same_eval h s, fun h => cls_eq.1 ?_⟩
  have e := h (Pres R) (fun a => cls R [(a, true)]) fun r => cls_rel
  rwa [eval_cls, eval_cls] at e

/-! ## Rooms and pages

The rooms are numbered from `0`. There are `n` of them. The pages are `0`, ..., `m`, and `S j q`
says that page `j` opens room `q`. -/

open Classical in
/-- The product of the elements `x q` over the rooms `q < k` picked by `c`, from left to right. -/
noncomputable def pr (x : Nat → G) (c : Nat → Prop) : Nat → G
  | 0 => 1
  | k+1 => pr x c k * (if c k then x k else 1)

/-- All letters of all relations, one relation after the other. -/
def letters : List (Word α) → Word α
  | [] => []
  | r :: rs => r ++ letters rs

/-- The number of rooms: two for each of the `s` generators and one for each letter of a relation. -/
def rooms (s : Nat) (rels : List (Word (Fin s))) : Nat := 2 * s + (letters rels).length

/-- The last page: one page that opens no room, one for each generator, one for each letter of a
relation and one for each relation. -/
def pages (s : Nat) (rels : List (Word (Fin s))) : Nat := s + (letters rels).length + rels.length

/-- The page that opens the rooms `p` and `q`. -/
def two (p q : Nat) : Nat → Bool := fun r => r == p || r == q

/-- The page that opens the `l` rooms from room `a` on. -/
def run (a l : Nat) : Nat → Bool := fun r => a ≤ r && r < a + l

/-- One page for each generator. It opens the two rooms of the generator. -/
def genPages : Nat → List (Nat → Bool)
  | 0 => []
  | s+1 => genPages s ++ [two (2*s) (2*s+1)]

/-- One page for each letter of a word whose rooms start at `a`. It opens the room of the letter and
one of the two rooms of its generator. -/
def letterPages {s : Nat} (a : Nat) : Word (Fin s) → List (Nat → Bool)
  | [] => []
  | (g, e) :: w => two (if e then 2 * g.1 + 1 else 2 * g.1) a :: letterPages (a+1) w

/-- One page for each relation. It opens the rooms of the letters of the relation. The rooms of the
first relation start at `a`. -/
def relPages (a : Nat) : List (Word α) → List (Nat → Bool)
  | [] => []
  | r :: rs => run a r.length :: relPages (a + r.length) rs

/-- All pages but page `0`. -/
def pageList (s : Nat) (rels : List (Word (Fin s))) : List (Nat → Bool) :=
  genPages s ++ letterPages (2*s) (letters rels) ++ relPages (2*s) rels

/-- `opens s rels j q` says that page `j` opens room `q`. Page `0` opens no room. -/
def opens (s : Nat) (rels : List (Word (Fin s))) : Nat → Nat → Bool
  | 0, _ => false
  | j+1, q => match (pageList s rels)[j]? with
    | some P => P q
    | none => false

theorem genPages_length : ∀ s, (genPages s).length = s
  | 0 => rfl
  | s+1 => by rw [genPages, List.length_append, genPages_length s]; rfl

theorem letterPages_length {s : Nat} : ∀ (a : Nat) (w : Word (Fin s)), (letterPages a w).length = w.length
  | _, [] => rfl
  | a, (_, _) :: w => congrArg (· + 1) (letterPages_length (a+1) w)

theorem relPages_length : ∀ (a : Nat) (rels : List (Word α)), (relPages a rels).length = rels.length
  | _, [] => rfl
  | a, r :: rs => congrArg (· + 1) (relPages_length (a + r.length) rs)

theorem pageList_length (s : Nat) (rels : List (Word (Fin s))) : (pageList s rels).length = pages s rels := by
  rw [pageList, List.length_append, List.length_append, genPages_length, letterPages_length, relPages_length, pages]

/-- The cyclic group of order two has one generator `g` and the relation `g g`. It needs four rooms.
The pages open no room, rooms 0 and 1, rooms 1 and 2, rooms 1 and 3, and rooms 2 and 3. -/
example : rooms 1 [[(0, true), (0, true)]] = 4 ∧
    (List.range (pages 1 [[(0, true), (0, true)]] + 1)).map (fun j => (List.range 4).filter (opens 1 [[(0, true), (0, true)]] j))
      = [[], [0, 1], [1, 2], [1, 3], [2, 3]] := by decide

/-! ## Products over the open rooms -/

theorem pr_none {x : Nat → G} {c : Nat → Prop} : ∀ k, (∀ q, q < k → ¬ c q) → pr x c k = 1
  | 0, _ => rfl
  | k+1, h => by
    rw [pr, if_neg (h k (Nat.lt_succ_self k)), mul_one]
    exact pr_none k fun q hq => h q (by omega)

/-- When all rooms from `k` on are shut, the product ends at `k`. -/
theorem pr_stop {x : Nat → G} {c : Nat → Prop} {k : Nat} : ∀ n, k ≤ n → (∀ q, k ≤ q → q < n → ¬ c q) → pr x c n = pr x c k
  | 0, h, _ => by rw [Nat.le_zero.1 h]
  | n+1, h, hc => by
    rcases Nat.lt_or_ge k (n+1) with l | l
    · rw [pr, if_neg (hc n (by omega) (by omega)), mul_one]
      exact pr_stop n (by omega) fun q h1 h2 => hc q h1 (by omega)
    · rw [Nat.le_antisymm h l]

/-- A page with two open rooms. -/
theorem pr_two {x : Nat → G} {p q n : Nat} (h : p < q) (hq : q < n) : pr x (fun r => two p q r = true) n = x p * x q := by
  have t : ∀ r, two p q r = true ↔ r = p ∨ r = q := fun r => by simp [two]
  rw [pr_stop (k := q+1) n hq (fun r h1 _ => by rw [t]; omega), pr, if_pos ((t q).2 (.inr rfl)),
    pr_stop (k := p+1) q h (fun r h1 h2 => by rw [t]; omega), pr, if_pos ((t p).2 (.inl rfl)),
    pr_none p (fun r h => by rw [t]; omega), one_mul]

/-- The rooms `a`, `a+1`, ... carry the letters of the word when the generator `g` stands for `v g`. -/
def Fits (x : Nat → G) (v : α → G) : Nat → Word α → Prop
  | _, [] => True
  | a, l :: w => x a = letter v l ∧ Fits x v (a+1) w

theorem fits_append {x : Nat → G} {v : α → G} : ∀ (u w : Word α) (a : Nat),
    Fits x v a (u ++ w) ↔ Fits x v a u ∧ Fits x v (a + u.length) w
  | [], w, a => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | l :: u, w, a => by
    have e : a + (l :: u).length = a + 1 + u.length := by rw [List.length_cons]; omega
    show (_ ∧ Fits x v (a+1) (u ++ w)) ↔ (_ ∧ _) ∧ _
    rw [fits_append u w (a+1), e, and_assoc]

theorem fits_get {x : Nat → G} {v : α → G} : ∀ (w : Word α) (a : Nat),
    Fits x v a w ↔ ∀ i (h : i < w.length), x (a + i) = letter v w[i]
  | [], a => ⟨fun _ i h => absurd h (Nat.not_lt_zero i), fun _ => trivial⟩
  | l :: w, a => by
    show (_ ∧ Fits x v (a+1) w) ↔ _
    rw [fits_get w (a+1)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact h0
      | succ i =>
        have e := h i (Nat.lt_of_succ_lt_succ hi)
        rw [Nat.add_assoc, Nat.add_comm 1 i] at e
        exact e
    · intro h
      refine ⟨h 0 (Nat.succ_pos _), fun i hi => ?_⟩
      have e := h (i+1) (Nat.succ_lt_succ hi)
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact e

theorem pr_fits {x : Nat → G} {v : α → G} {c : Nat → Prop} : ∀ (w : Word α) (a : Nat), Fits x v a w →
    (∀ q, a ≤ q → q < a + w.length → c q) → pr x c (a + w.length) = pr x c a * eval v w
  | [], a, _, _ => (mul_one _).symm
  | l :: w, a, ⟨h, f⟩, hc => by
    have e : a + (l :: w).length = a + 1 + w.length := by rw [List.length_cons]; omega
    rw [e] at hc ⊢
    rw [pr_fits w (a+1) f (fun q h1 h2 => hc q (by omega) h2), pr, if_pos (hc a (Nat.le_refl a) (by omega)), h, mul_assoc]
    rfl

/-- A page that opens the rooms of the letters of a word. -/
theorem pr_run {x : Nat → G} {v : α → G} {w : Word α} {a n : Nat} (f : Fits x v a w) (h : a + w.length ≤ n) :
    pr x (fun q => run a w.length q = true) n = eval v w := by
  have t : ∀ r, run a w.length r = true ↔ a ≤ r ∧ r < a + w.length := fun r => by simp [run]
  rw [pr_stop n h (fun r h1 _ => by rw [t]; omega), pr_fits w a f (fun q h1 h2 => (t q).2 ⟨h1, h2⟩),
    pr_none a (fun r h => by rw [t]; omega), one_mul]

/-! ## What the pages say -/

/-- The relation of a page holds: the product over its open rooms is trivial. -/
def Holds (x : Nat → G) (n : Nat) (P : Nat → Bool) : Prop := pr x (fun q => P q = true) n = 1

theorem all_append {β : Type} {p : β → Prop} {u v : List β} : (∀ b ∈ u ++ v, p b) ↔ (∀ b ∈ u, p b) ∧ ∀ b ∈ v, p b :=
  ⟨fun h => ⟨fun b hb => h b (List.mem_append.2 (.inl hb)), fun b hb => h b (List.mem_append.2 (.inr hb))⟩,
    fun h b hb => (List.mem_append.1 hb).elim (h.1 b) (h.2 b)⟩

theorem all_cons {β : Type} {p : β → Prop} {a : β} {u : List β} : (∀ b ∈ a :: u, p b) ↔ p a ∧ ∀ b ∈ u, p b :=
  ⟨fun h => ⟨h a (List.mem_cons_self a u), fun b hb => h b (List.mem_cons_of_mem a hb)⟩,
    fun h b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · exact h.2 b hb⟩

/-- The generator pages make the second room of every generator the inverse of the first one. -/
theorem gen_hold {x : Nat → G} {n : Nat} : ∀ s, 2*s ≤ n →
    ((∀ P ∈ genPages s, Holds x n P) ↔ ∀ g, g < s → x (2*g+1) = (x (2*g))⁻¹)
  | 0, _ => ⟨fun _ g h => absurd h (Nat.not_lt_zero g), fun _ P h => absurd h (List.not_mem_nil P)⟩
  | s+1, h => by
    rw [genPages, all_append, gen_hold s (by omega), all_cons, Holds, pr_two (by omega) (by omega)]
    constructor
    · rintro ⟨h1, h2, -⟩ g hg
      rcases Nat.lt_or_ge g s with l | l
      · exact h1 g l
      · rw [show g = s by omega]; exact inv_of_mul h2
    · intro h
      exact ⟨fun g hg => h g (by omega), by rw [h s (by omega), mul_inv], fun P h => absurd h (List.not_mem_nil P)⟩

/-- Then the letter pages make every letter room carry its letter. -/
theorem letter_hold {s n : Nat} {x : Nat → G} (hx : ∀ g, g < s → x (2*g+1) = (x (2*g))⁻¹) : ∀ (w : Word (Fin s)) (a : Nat),
    2*s ≤ a → a + w.length ≤ n → ((∀ P ∈ letterPages a w, Holds x n P) ↔ Fits x (fun g => x (2*g.1)) a w)
  | [], _, _, _ => ⟨fun _ => trivial, fun _ P h => absurd h (List.not_mem_nil P)⟩
  | (g, e) :: w, a, h, hn => by
    rw [List.length_cons] at hn
    have hg := g.2
    have hl := hx g.1 hg
    rw [letterPages, all_cons, letter_hold hx w (a+1) (by omega) (by omega), Holds,
      pr_two (by split <;> omega) (by omega)]
    refine and_congr ?_ Iff.rfl
    cases e
    · show x (2*g.1) * x a = 1 ↔ x a = (x (2*g.1))⁻¹
      exact ⟨inv_of_mul, fun h => by rw [h, mul_inv]⟩
    · show x (2*g.1+1) * x a = 1 ↔ x a = x (2*g.1)
      rw [hl]
      exact ⟨fun h => by rw [inv_of_mul h, inv_inv], fun h => by rw [h, inv_mul]⟩

/-- Then the relation pages say that the relations hold. -/
theorem rel_hold {x : Nat → G} {v : α → G} {n : Nat} : ∀ (rels : List (Word α)) (a : Nat), Fits x v a (letters rels) →
    a + (letters rels).length ≤ n → ((∀ P ∈ relPages a rels, Holds x n P) ↔ ∀ r ∈ rels, eval v r = 1)
  | [], _, _, _ => ⟨fun _ r h => absurd h (List.not_mem_nil r), fun _ P h => absurd h (List.not_mem_nil P)⟩
  | r :: rels, a, f, h => by
    rw [letters, List.length_append] at h
    have f := (fits_append r (letters rels) a).1 f
    rw [relPages, all_cons, all_cons, rel_hold rels (a + r.length) f.2 (by omega), Holds, pr_run f.1 (by omega)]

theorem pages_list {s : Nat} {rels : List (Word (Fin s))} {x : Nat → G} {n : Nat} :
    (∀ j, j ≤ pages s rels → pr x (fun q => opens s rels j q = true) n = 1) ↔ ∀ P ∈ pageList s rels, Holds x n P := by
  have e : ∀ j (h : j < (pageList s rels).length), opens s rels (j+1) = (pageList s rels)[j] := fun j h => by
    funext q
    show (match (pageList s rels)[j]? with | some P => P q | none => false) = _
    rw [List.getElem?_eq_getElem h]
  rw [← pageList_length]
  constructor
  · intro h P hP
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    rw [← e j hj]
    exact h (j+1) hj
  · intro h j hj
    cases j with
    | zero => exact pr_none n fun q _ h => Bool.noConfusion h
    | succ j =>
      rw [e j hj]
      exact h _ (List.getElem_mem _ _ hj)

/-- All pages hold exactly when the second room of every generator carries the inverse of the first
one, every letter room carries its letter, and the relations hold for the first rooms. -/
theorem pages_hold {s : Nat} {rels : List (Word (Fin s))} {x : Nat → G} :
    (∀ j, j ≤ pages s rels → pr x (fun q => opens s rels j q = true) (rooms s rels) = 1) ↔
      (∀ g, g < s → x (2*g+1) = (x (2*g))⁻¹) ∧ Fits x (fun g : Fin s => x (2*g.1)) (2*s) (letters rels) ∧
        ∀ r ∈ rels, eval (fun g : Fin s => x (2*g.1)) r = 1 := by
  rw [pages_list, pageList, all_append, all_append, gen_hold s (show 2*s ≤ rooms s rels from Nat.le_add_right _ _), and_assoc]
  refine and_congr_right fun hx => ?_
  rw [letter_hold hx (letters rels) (2*s) (Nat.le_refl _) (show 2*s + (letters rels).length ≤ rooms s rels from Nat.le_refl _)]
  exact and_congr_right fun f => rel_hold rels (2*s) f (show 2*s + (letters rels).length ≤ rooms s rels from Nat.le_refl _)

end RoomsAndPages

#print axioms RoomsAndPages.same_iff
#print axioms RoomsAndPages.pages_hold
