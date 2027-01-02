/-!
# Every finite presentation as rooms and pages

One loose part can sit in a housing with rooms in a fixed order and with pages. A page opens some of
the rooms. The file `OneBodyLoops.lean` studies the closed plays of this part. Its goal is that they
form a group with one generator for each room and one relation for each page. The relation says that
the product of the generators of the open rooms, in the order of the rooms, is trivial.

This file proves the algebra that is left. Every finite presentation of a group can be brought into
this form. So as soon as the closed plays are known to form the group of the rooms and pages, one
loose part carries every finitely presented group of loops.

The rooms and pages are explicit. Let the presentation have `s` generators, `t` relations and `L`
letters in the relations together.

* There are `2 s + L` rooms. Rooms `2 g` and `2 g + 1` stand for the generator `g` and its inverse.
  Every letter of every relation has one more room, in the order of the relations.
* There are the pages `0`, ..., `s + L + t`. Page `0` opens no room. One page for each generator opens
  its two rooms. One page for each letter opens its room and the room of the opposite letter. One page
  for each relation opens the rooms of its letters.

What is proved:

* `words_match`. Words in the generators up to the given relations and words in the rooms up to the
  relations of the pages are the same. Two maps of words, letter by letter, respect the relations
  and undo each other.
* `rooms_and_pages`. A group with one generator for each room and one relation for each page is the
  group of the presentation. The generator `g` is the element of room `2 g`.
* `pages_and_rooms`. The other direction.
* `every_presentation` puts both together with the numbers of rooms and pages.
* `finite_iff_paged`. The groups that have the form of rooms and pages are exactly the groups with a
  finite presentation.
* `other_start`. The closed plays at another starting position have the same rooms and pages as soon
  as some play leads there. This is the usual change of the base point in a groupoid.
* `presents_iff`, `presents_iso` and `byPages_iff` compare the ways to say that a group has a given
  presentation. `pres_presents` shows that every presentation has its group.

The method is the one of H. Tietze (1908): add a generator together with a relation that defines it.

Not covered: that the closed plays of the loose part form the group of the rooms and pages. This is
the subject of `OneBodyLoops.lean`. The number of rooms and pages is not the smallest possible.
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

/-! ## The letter of a room -/

/-- The letter that a room stands for: a generator, its inverse, or a letter of a relation. -/
def stands {s : Nat} {rels : List (Word (Fin s))} (q : Fin (rooms s rels)) : Fin s × Bool :=
  if h : q.1 < 2*s then (⟨q.1/2, by omega⟩, q.1 % 2 == 0)
  else (letters rels)[q.1 - 2*s]'(by have h1 := q.2; unfold rooms at h1; omega)

/-- The value of every room when the generator `g` has the value `v g`. -/
def put {s : Nat} {rels : List (Word (Fin s))} (v : Fin s → G) (q : Nat) : G :=
  if h : q < rooms s rels then letter v (stands ⟨q, h⟩) else 1

/-- When all pages hold, every room carries its letter. -/
theorem room_value {s : Nat} {rels : List (Word (Fin s))} {x : Nat → G}
    (h : ∀ j, j ≤ pages s rels → pr x (fun q => opens s rels j q = true) (rooms s rels) = 1) (q : Fin (rooms s rels)) :
    x q.1 = letter (fun g : Fin s => x (2*g.1)) (stands q) := by
  obtain ⟨hx, f, -⟩ := pages_hold.1 h
  rw [stands]
  split
  · next l =>
    rcases Nat.mod_two_eq_zero_or_one q.1 with e | e
    · rw [e]
      show x q.1 = x (2*(q.1/2))
      rw [show 2*(q.1/2) = q.1 by omega]
    · rw [e]
      show x q.1 = (x (2*(q.1/2)))⁻¹
      rw [← hx (q.1/2) (by omega), show 2*(q.1/2)+1 = q.1 by omega]
  · next l =>
    have e := (fits_get (letters rels) (2*s)).1 f (q.1 - 2*s) (by have h1 := q.2; unfold rooms at h1; omega)
    rwa [show 2*s + (q.1 - 2*s) = q.1 by omega] at e

theorem stands_first {s : Nat} {rels : List (Word (Fin s))} (g : Fin s) (h : 2*g.1 < rooms s rels) :
    stands (⟨2*g.1, h⟩ : Fin (rooms s rels)) = (g, true) := by
  rw [stands, dif_pos (show 2*g.1 < 2*s by omega)]
  refine Prod.ext (Fin.ext ?_) ?_
  · show 2*g.1/2 = g.1
    omega
  · show (2*g.1 % 2 == 0) = true
    rw [show 2*g.1 % 2 = 0 by omega]
    rfl

theorem first_lt {s : Nat} {rels : List (Word (Fin s))} (g : Fin s) : 2*g.1 < rooms s rels := by
  have hg := g.2
  unfold rooms
  omega

theorem put_first {s : Nat} {rels : List (Word (Fin s))} (v : Fin s → G) (g : Fin s) : put (rels := rels) v (2*g.1) = v g := by
  rw [put, dif_pos (first_lt g), stands_first]
  rfl

/-- When the relations hold for `v`, all pages hold for the values of the rooms. -/
theorem put_hold {s : Nat} {rels : List (Word (Fin s))} {v : Fin s → G} (h : ∀ r ∈ rels, eval v r = 1) :
    ∀ j, j ≤ pages s rels → pr (put (rels := rels) v) (fun q => opens s rels j q = true) (rooms s rels) = 1 := by
  have e : (fun g : Fin s => put (rels := rels) v (2*g.1)) = v := funext (put_first v)
  refine pages_hold.2 ⟨fun g hg => ?_, ?_, by rw [e]; exact h⟩
  · have e1 : 2*g+1 < rooms s rels := by unfold rooms; omega
    have e2 := put_first (rels := rels) v ⟨g, hg⟩
    rw [e2, put, dif_pos e1, stands, dif_pos (show 2*g+1 < 2*s by omega)]
    have e3 : (⟨(2*g+1)/2, by omega⟩ : Fin s) = ⟨g, hg⟩ := Fin.ext (show (2*g+1)/2 = g by omega)
    show letter v (⟨(2*g+1)/2, _⟩, (2*g+1) % 2 == 0) = _
    rw [e3, show (2*g+1) % 2 = 1 by omega]
    rfl
  · rw [e, fits_get]
    intro i hi
    have e1 : 2*s+i < rooms s rels := by unfold rooms; omega
    rw [put, dif_pos e1, stands, dif_neg (show ¬ 2*s+i < 2*s by omega)]
    have e2 : 2*s+i-2*s = i := by omega
    simp only [e2]

/-! ## Two maps of words -/

/-- The open rooms of a page below `k`, in their order, as a word. -/
def pageWord (n : Nat) (P : Nat → Bool) : ∀ k, k ≤ n → Word (Fin n)
  | 0, _ => []
  | k+1, h => pageWord n P k (Nat.le_of_succ_le h) ++ (if P k then [(⟨k, h⟩, true)] else [])

theorem eval_pageWord {n : Nat} (x : Nat → G) (P : Nat → Bool) : ∀ k (h : k ≤ n),
    eval (fun q : Fin n => x q.1) (pageWord n P k h) = pr x (fun q => P q = true) k
  | 0, _ => rfl
  | k+1, h => by
    rw [pageWord, eval_append, eval_pageWord x P k, pr]
    congr 1
    split
    · exact mul_one _
    · rfl

/-- The relations between the rooms: one for each page. It is the word of the open rooms. -/
def PageRel (n m : Nat) (S : Nat → Nat → Bool) (w : Word (Fin n)) : Prop :=
  ∃ j, j ≤ m ∧ w = pageWord n (S j) n (Nat.le_refl n)

theorem pageRel_hold {n m : Nat} {S : Nat → Nat → Bool} {x : Nat → G} :
    (∀ r, PageRel n m S r → eval (fun q : Fin n => x q.1) r = 1) ↔ ∀ j, j ≤ m → pr x (fun q => S j q = true) n = 1 := by
  constructor
  · intro h j hj
    rw [← eval_pageWord x (S j) n (Nat.le_refl n)]
    exact h _ ⟨j, hj, rfl⟩
  · rintro h r ⟨j, hj, rfl⟩
    rw [eval_pageWord]
    exact h j hj

/-- From words in the generators to words in the rooms. A generator becomes its first room. -/
def toRooms {s : Nat} (rels : List (Word (Fin s))) (u : Word (Fin s)) : Word (Fin (rooms s rels)) :=
  u.map fun l => (⟨2*l.1.1, first_lt l.1⟩, l.2)

/-- From words in the rooms to words in the generators. A room becomes the letter it stands for. -/
def ofRooms {s : Nat} {rels : List (Word (Fin s))} (u : Word (Fin (rooms s rels))) : Word (Fin s) :=
  u.map fun l => ((stands l.1).1, l.2 == (stands l.1).2)

theorem eval_toRooms {s : Nat} {rels : List (Word (Fin s))} (x : Nat → G) : ∀ u : Word (Fin s),
    eval (fun q : Fin (rooms s rels) => x q.1) (toRooms rels u) = eval (fun g : Fin s => x (2*g.1)) u
  | [] => rfl
  | l :: u => congrArg (letter (fun g : Fin s => x (2*g.1)) l * ·) (eval_toRooms x u)

theorem letter_sign (v : α → G) (l : α × Bool) (e : Bool) : letter v (l.1, e == l.2) = letter (fun _ : Unit => letter v l) ((), e) := by
  obtain ⟨a, d⟩ := l
  cases e <;> cases d
  · exact (inv_inv _).symm
  · rfl
  · rfl
  · rfl

theorem eval_ofRooms {s : Nat} {rels : List (Word (Fin s))} {x : Nat → G}
    (h : ∀ j, j ≤ pages s rels → pr x (fun q => opens s rels j q = true) (rooms s rels) = 1) : ∀ u : Word (Fin (rooms s rels)),
    eval (fun g : Fin s => x (2*g.1)) (ofRooms u) = eval (fun q : Fin (rooms s rels) => x q.1) u
  | [] => rfl
  | l :: u => by
    show letter _ ((stands l.1).1, l.2 == (stands l.1).2) * eval _ (ofRooms u) = letter _ l * eval _ u
    rw [eval_ofRooms h u, letter_sign, ← room_value h l.1]
    rfl

/-- Going to the rooms and back changes nothing. -/
theorem ofRooms_toRooms {s : Nat} (rels : List (Word (Fin s))) : ∀ u : Word (Fin s), ofRooms (toRooms rels u) = u
  | [] => rfl
  | (g, e) :: u => by
    show ((stands (⟨2*g.1, first_lt g⟩ : Fin (rooms s rels))).1, e == (stands (⟨2*g.1, first_lt g⟩ : Fin (rooms s rels))).2)
      :: ofRooms (toRooms rels u) = _
    rw [stands_first, ofRooms_toRooms rels u]
    cases e <;> rfl

/-- The relations between the rooms that belong to a presentation: one for each page. -/
def RoomRel (s : Nat) (rels : List (Word (Fin s))) : Word (Fin (rooms s rels)) → Prop :=
  PageRel (rooms s rels) (pages s rels) (opens s rels)

/-- Values for the first `n` numbers, continued by `1`. -/
def spread {n : Nat} (x : Fin n → G) (q : Nat) : G := if h : q < n then x ⟨q, h⟩ else 1

theorem spread_eq {n : Nat} (x : Fin n → G) : (fun q : Fin n => spread x q.1) = x :=
  funext fun q => dif_pos q.2

/-- In the group of the rooms and pages all pages hold. -/
theorem room_cls {s : Nat} {rels : List (Word (Fin s))} : ∀ j, j ≤ pages s rels →
    pr (spread fun q => cls (RoomRel s rels) [(q, true)]) (fun q => opens s rels j q = true) (rooms s rels) = 1 :=
  pageRel_hold.1 fun r hr => by rw [spread_eq]; exact cls_rel hr

/-- The map to the rooms respects the relations. -/
theorem toRooms_same {s : Nat} {rels : List (Word (Fin s))} {u v : Word (Fin s)} (h : Same (· ∈ rels) u v) :
    Same (RoomRel s rels) (toRooms rels u) (toRooms rels v) := by
  have e := same_eval (pages_hold.1 (room_cls (rels := rels))).2.2 h
  rw [← eval_toRooms, ← eval_toRooms, spread_eq, eval_cls, eval_cls] at e
  exact cls_eq.1 e

/-- The map back respects the relations. -/
theorem ofRooms_same {s : Nat} {rels : List (Word (Fin s))} {u v : Word (Fin (rooms s rels))} (h : Same (RoomRel s rels) u v) :
    Same (· ∈ rels) (ofRooms u) (ofRooms v) := by
  have hv := put_hold (rels := rels) (v := fun g => cls (· ∈ rels) [(g, true)]) fun r hr => cls_rel hr
  have e := same_eval (pageRel_hold.2 hv) h
  rw [← eval_ofRooms hv, ← eval_ofRooms hv, funext (put_first _), eval_cls, eval_cls] at e
  exact cls_eq.1 e

/-- Going to the generators and back changes a word of rooms only by relations of pages. -/
theorem toRooms_ofRooms {s : Nat} {rels : List (Word (Fin s))} (w : Word (Fin (rooms s rels))) :
    Same (RoomRel s rels) (toRooms rels (ofRooms w)) w := by
  have e := (eval_toRooms (rels := rels) _ (ofRooms w)).trans (eval_ofRooms room_cls w)
  rw [spread_eq, eval_cls, eval_cls] at e
  exact cls_eq.1 e

/-- Words in the generators up to the given relations and words in the rooms up to the relations of
the pages are the same thing. Both maps work letter by letter, both respect the relations, and they
undo each other up to the relations. -/
theorem words_match (s : Nat) (rels : List (Word (Fin s))) :
    (∀ u v, toRooms rels (u ++ v) = toRooms rels u ++ toRooms rels v) ∧
    (∀ u v, ofRooms (rels := rels) (u ++ v) = ofRooms u ++ ofRooms v) ∧
    (∀ u v, Same (· ∈ rels) u v ↔ Same (RoomRel s rels) (toRooms rels u) (toRooms rels v)) ∧
    (∀ u v, Same (RoomRel s rels) u v ↔ Same (· ∈ rels) (ofRooms u) (ofRooms v)) ∧
    (∀ u, ofRooms (toRooms rels u) = u) ∧
    ∀ w, Same (RoomRel s rels) (toRooms rels (ofRooms w)) w := by
  refine ⟨fun u v => List.map_append _ u v, fun u v => List.map_append _ u v, fun u v => ⟨toRooms_same, fun h => ?_⟩,
    fun u v => ⟨ofRooms_same, fun h => ?_⟩, ofRooms_toRooms rels, toRooms_ofRooms⟩
  · have e := ofRooms_same h
    rwa [ofRooms_toRooms, ofRooms_toRooms] at e
  · exact (toRooms_ofRooms u).symm.trans ((toRooms_same h).trans (toRooms_ofRooms v))

/-! ## Groups given by a presentation -/

/-- `H` is the group with the generators `v a` and the relations `R`. The relations hold, every
element is the value of a word, and values of the generators in any other group where the relations
hold come from a map that respects products. -/
structure Presents (R : Word α → Prop) (v : α → H) : Prop where
  holds : ∀ r, R r → eval v r = 1
  made : ∀ h : H, ∃ w, eval v w = h
  maps : ∀ (K : Type) [Grp K] (y : α → K), (∀ r, R r → eval y r = 1) → ∃ f : H → K, Hom f ∧ ∀ a, f (v a) = y a

/-- Every presentation has its group: the classes of words. -/
theorem pres_presents : Presents R (fun a => cls R [(a, true)]) where
  holds _ := cls_rel
  made := by
    rintro ⟨w⟩
    exact ⟨w, eval_cls w⟩
  maps K _ y h := ⟨Quotient.lift (eval y) fun _ _ s => same_eval h s, by
    rintro ⟨a⟩ ⟨b⟩
    exact eval_append y a b, fun a => mul_one (y a)⟩

/-- The same statement in other words: every element is the value of a word, and two words have the
same value exactly when the relations turn one into the other. -/
theorem presents_iff {v : α → H} :
    Presents R v ↔ (∀ h : H, ∃ w, eval v w = h) ∧ ∀ u w, eval v u = eval v w ↔ Same R u w := by
  constructor
  · intro h
    refine ⟨h.made, fun u w => ⟨fun e => ?_, same_eval h.holds⟩⟩
    obtain ⟨f, hf, hv⟩ := h.maps (Pres R) (fun a => cls R [(a, true)]) fun _ => cls_rel
    have t : ∀ w, f (eval v w) = cls R w := fun w => by rw [hom_eval hf, funext hv, eval_cls]
    exact cls_eq.1 (by rw [← t u, ← t w, e])
  · rintro ⟨made, same⟩
    refine ⟨fun r hr => ?_, made, fun K _ y hy => ?_⟩
    · have e := Same.rel (R := R) [] [] hr
      rw [List.nil_append, List.append_nil] at e
      exact (same r []).2 e
    · have t : ∀ w, eval y (Classical.choose (made (eval v w))) = eval y w := fun w =>
        same_eval hy ((same _ _).1 (Classical.choose_spec (made (eval v w))))
      refine ⟨fun h => eval y (Classical.choose (made h)), fun a b => ?_, fun a => ?_⟩
      · obtain ⟨u, rfl⟩ := made a
        obtain ⟨w, rfl⟩ := made b
        show eval y (Classical.choose (made (eval v u * eval v w))) = _
        rw [← eval_append, t, eval_append, ← t u, ← t w]
      · have e := t [(a, true)]
        have e1 : eval v [(a, true)] = v a := mul_one (v a)
        rw [e1] at e
        exact e.trans (mul_one (y a))

/-- A group with the generators `v a` and the relations `R` is the group of classes of words. -/
theorem presents_iso {v : α → H} (h : Presents R v) : ∃ (f : H → Pres R) (g : Pres R → H), Hom f ∧ Hom g ∧
    (∀ a, g (f a) = a) ∧ (∀ c, f (g c) = c) ∧ ∀ w, f (eval v w) = cls R w := by
  obtain ⟨f, hf, hv⟩ := h.maps (Pres R) (fun a => cls R [(a, true)]) fun _ => cls_rel
  have t : ∀ w, f (eval v w) = cls R w := fun w => by rw [hom_eval hf, funext hv, eval_cls]
  refine ⟨f, Quotient.lift (eval v) fun _ _ s => same_eval h.holds s, hf, ?_, fun a => ?_, ?_, t⟩
  · rintro ⟨a⟩ ⟨b⟩
    exact eval_append v a b
  · obtain ⟨w, rfl⟩ := h.made a
    rw [t]
    rfl
  · rintro ⟨w⟩
    exact t w

/-- `H` is the group with one generator `x q` for each room `q < n` and one relation for each page
`j ≤ m`. The relation of page `j` says that the product over its open rooms is trivial. -/
structure ByPages (n m : Nat) (S : Nat → Nat → Bool) (x : Nat → H) : Prop where
  page : ∀ j, j ≤ m → pr x (fun q => S j q = true) n = 1
  made : ∀ h : H, ∃ w : Word (Fin n), eval (fun q => x q.1) w = h
  maps : ∀ (K : Type) [Grp K] (y : Nat → K), (∀ j, j ≤ m → pr y (fun q => S j q = true) n = 1) →
    ∃ f : H → K, Hom f ∧ ∀ q, q < n → f (x q) = y q

/-- This is the presentation by the words of the open rooms. -/
theorem byPages_iff {n m : Nat} {S : Nat → Nat → Bool} {x : Nat → H} :
    ByPages n m S x ↔ Presents (PageRel n m S) (fun q : Fin n => x q.1) := by
  constructor
  · intro h
    refine ⟨pageRel_hold.2 h.page, h.made, fun K _ y hy => ?_⟩
    obtain ⟨f, hf, e⟩ := h.maps K (spread y) (pageRel_hold.1 (by rw [spread_eq]; exact hy))
    exact ⟨f, hf, fun q => (e q.1 q.2).trans (dif_pos q.2)⟩
  · intro h
    refine ⟨pageRel_hold.1 h.holds, h.made, fun K _ y hy => ?_⟩
    obtain ⟨f, hf, e⟩ := h.maps K (fun q => y q.1) (pageRel_hold.2 hy)
    exact ⟨f, hf, fun q hq => e ⟨q, hq⟩⟩

/-! ## The theorem -/

/-- Take the rooms and pages of a presentation. A group with one generator for each room and one
relation for each page is the group of the presentation. The generator `g` is the element of
room `2 g`. -/
theorem rooms_and_pages {s : Nat} {rels : List (Word (Fin s))} {x : Nat → H}
    (h : ByPages (rooms s rels) (pages s rels) (opens s rels) x) : Presents (· ∈ rels) (fun g : Fin s => x (2*g.1)) where
  holds := (pages_hold.1 h.page).2.2
  made a := by
    obtain ⟨w, rfl⟩ := h.made a
    exact ⟨ofRooms w, eval_ofRooms h.page w⟩
  maps K _ y hy := by
    obtain ⟨f, hf, e⟩ := h.maps K (put (rels := rels) y) (put_hold hy)
    exact ⟨f, hf, fun g => by rw [e _ (first_lt g), put_first]⟩

/-- The other direction. A group with the given presentation has one generator for each room and one
relation for each page, when every room carries its letter. -/
theorem pages_and_rooms {s : Nat} {rels : List (Word (Fin s))} {v : Fin s → H} (h : Presents (· ∈ rels) v) :
    ByPages (rooms s rels) (pages s rels) (opens s rels) (put (rels := rels) v) where
  page := put_hold h.holds
  made a := by
    obtain ⟨w, rfl⟩ := h.made a
    exact ⟨toRooms rels w, by rw [eval_toRooms, funext (put_first v)]⟩
  maps K _ y hy := by
    obtain ⟨f, hf, e⟩ := h.maps K (fun g => y (2*g.1)) (pages_hold.1 hy).2.2
    refine ⟨f, hf, fun q hq => ?_⟩
    rw [put, dif_pos hq, hom_letter hf, funext e, ← room_value hy ⟨q, hq⟩]

/-- Every room is open on some page. -/
theorem room_opens {s : Nat} {rels : List (Word (Fin s))} {q : Nat} (h : q < rooms s rels) :
    ∃ j, j ≤ pages s rels ∧ opens s rels j q = true := by
  have find : ∀ P ∈ pageList s rels, P q = true → ∃ j, j ≤ pages s rels ∧ opens s rels j q = true := by
    intro P hP hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    refine ⟨j+1, by rw [← pageList_length]; exact hj, ?_⟩
    show (match (pageList s rels)[j]? with | some P => P q | none => false) = true
    rw [List.getElem?_eq_getElem hj]
    exact hq
  have gen : ∀ k, q < 2*k → ∃ P ∈ genPages k, P q = true := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h
      rcases Nat.lt_or_ge q (2*k) with l | l
      · obtain ⟨P, hP, e⟩ := ih l
        exact ⟨P, List.mem_append.2 (.inl hP), e⟩
      · refine ⟨two (2*k) (2*k+1), List.mem_append.2 (.inr (List.mem_cons_self _ _)), ?_⟩
        simp only [two, Bool.or_eq_true, beq_iff_eq]
        omega
  have let' : ∀ (w : Word (Fin s)) (a : Nat), a ≤ q → q < a + w.length → ∃ P ∈ letterPages a w, P q = true := by
    intro w
    induction w with
    | nil => intro a h1 h2; exact absurd h2 (Nat.not_lt.2 h1)
    | cons l w ih =>
      intro a h1 h2
      rw [List.length_cons] at h2
      rcases Nat.lt_or_ge a q with k | k
      · obtain ⟨P, hP, e⟩ := ih (a+1) k (by omega)
        exact ⟨P, List.mem_cons_of_mem _ hP, e⟩
      · refine ⟨_, List.mem_cons_self _ _, ?_⟩
        simp only [two, Bool.or_eq_true, beq_iff_eq]
        omega
  rcases Nat.lt_or_ge q (2*s) with l | l
  · obtain ⟨P, hP, e⟩ := gen s l
    exact find P (List.mem_append.2 (.inl (List.mem_append.2 (.inl hP)))) e
  · obtain ⟨P, hP, e⟩ := let' (letters rels) (2*s) l h
    exact find P (List.mem_append.2 (.inl (List.mem_append.2 (.inr hP)))) e

/-- Every finite presentation has rooms and pages. Let it have `s` generators and the relations
`rels` with `L` letters in all. There are `2 s + L` rooms and the pages `0`, ..., `s + L + t`, where
`t` is the number of relations. Page `0` opens no room, and every room is open on some page. Every
group with one generator for each room and one relation for each page is the group of the
presentation, and the group of the presentation has such generators. -/
theorem every_presentation (s : Nat) (rels : List (Word (Fin s))) : ∃ (n m : Nat) (S : Nat → Nat → Bool),
    n = 2 * s + (letters rels).length ∧ m = s + (letters rels).length + rels.length ∧
    (∀ q, S 0 q = false) ∧ (∀ q, q < n → ∃ j, j ≤ m ∧ S j q = true) ∧
    (∀ (H : Type) [Grp H] (x : Nat → H), ByPages n m S x → Presents (· ∈ rels) fun g : Fin s => x (2*g.1)) ∧
    ∀ (H : Type) [Grp H] (v : Fin s → H), Presents (· ∈ rels) v → ∃ x : Nat → H, (∀ g : Fin s, x (2*g.1) = v g) ∧ ByPages n m S x :=
  ⟨rooms s rels, pages s rels, opens s rels, rfl, rfl, fun _ => rfl, fun _ h => room_opens h, fun _ _ _ h => rooms_and_pages h,
    fun _ _ v h => ⟨put (rels := rels) v, put_first v, pages_and_rooms h⟩⟩

/-! ## Exactly the finitely presented groups -/

/-- The relations of the pages as a list. -/
def pageRels (n m : Nat) (S : Nat → Nat → Bool) : List (Word (Fin n)) :=
  (List.range (m+1)).map fun j => pageWord n (S j) n (Nat.le_refl n)

theorem mem_pageRels {n m : Nat} {S : Nat → Nat → Bool} {w : Word (Fin n)} : w ∈ pageRels n m S ↔ PageRel n m S w := by
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.1 h
    exact ⟨j, Nat.le_of_lt_succ (List.mem_range.1 hj), e.symm⟩
  · rintro ⟨j, hj, e⟩
    exact List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), e.symm⟩

/-- The group has a presentation with finitely many generators and finitely many relations. -/
def Finite (H : Type) [Grp H] : Prop := ∃ (s : Nat) (rels : List (Word (Fin s))) (v : Fin s → H), Presents (· ∈ rels) v

/-- The group has the form of rooms and pages. Page `0` opens no room, and every room is open on some page. -/
def Paged (H : Type) [Grp H] : Prop := ∃ (n m : Nat) (S : Nat → Nat → Bool) (x : Nat → H),
  (∀ q, S 0 q = false) ∧ (∀ q, q < n → ∃ j, j ≤ m ∧ S j q = true) ∧ ByPages n m S x

/-- The groups of rooms and pages are exactly the groups with a finite presentation. -/
theorem finite_iff_paged (H : Type) [Grp H] : Finite H ↔ Paged H := by
  constructor
  · rintro ⟨s, rels, v, h⟩
    obtain ⟨n, m, S, _, _, a, b, _, c⟩ := every_presentation s rels
    obtain ⟨x, _, hx⟩ := c H v h
    exact ⟨n, m, S, x, a, b, hx⟩
  · rintro ⟨n, m, S, x, _, _, h⟩
    refine ⟨n, pageRels n m S, fun q => x q.1, ?_⟩
    have e : (fun w => w ∈ pageRels n m S) = PageRel n m S := funext fun w => propext mem_pageRels
    show Presents (fun w => w ∈ pageRels n m S) _
    rw [e]
    exact byPages_iff.1 h

/-! ## Another starting position

The plays between any two positions, up to deformation, can be joined and reversed. They form a
groupoid. The closed plays at one position form a group in it. This group has the same rooms and pages at every
position that can be reached. -/

/-- Arrows between points that can be joined and reversed. -/
class Grpd (X : Type) (A : X → X → Type) where
  join : ∀ {P Q T : X}, A P Q → A Q T → A P T
  stay : ∀ P : X, A P P
  back : ∀ {P Q : X}, A P Q → A Q P
  join_assoc : ∀ {P Q T U : X} (a : A P Q) (b : A Q T) (c : A T U), join (join a b) c = join a (join b c)
  stay_join : ∀ {P Q : X} (a : A P Q), join (stay P) a = a
  join_stay : ∀ {P Q : X} (a : A P Q), join a (stay Q) = a
  back_join : ∀ {P Q : X} (a : A P Q), join (back a) a = stay Q
  join_back : ∀ {P Q : X} (a : A P Q), join a (back a) = stay P

open Grpd

variable {X : Type} {A : X → X → Type} [Grpd X A]

instance (b : X) : Grp (A b b) where
  mul := join
  one := stay b
  inv := back
  mul_assoc' := join_assoc
  one_mul' := stay_join
  mul_one' := join_stay
  inv_mul' := back_join
  mul_inv' := join_back

theorem back_back {P Q : X} (a : A P Q) : back (back a) = a := by
  rw [← join_stay (back (back a)), ← back_join a, ← join_assoc, back_join, stay_join]

/-- Go back along `c`, walk the closed play `a`, and come again along `c`. -/
def carry {b d : X} (c : A b d) (a : A b b) : A d d := join (back c) (join a c)

theorem carry_hom {b d : X} (c : A b d) : Hom (carry c) := by
  intro a e
  show join (back c) (join (join a e) c) = join (join (back c) (join a c)) (join (back c) (join e c))
  rw [join_assoc (back c), join_assoc a c, ← join_assoc c (back c), join_back, stay_join, join_assoc a e]

theorem carry_undo {b d : X} (c : A b d) (a : A b b) : carry (back c) (carry c a) = a := by
  show join (back (back c)) (join (join (back c) (join a c)) (back c)) = a
  rw [back_back, join_assoc (back c), join_assoc a c, join_back, join_stay, ← join_assoc, join_back, stay_join]

theorem carry_redo {b d : X} (c : A b d) (a : A d d) : carry c (carry (back c) a) = a := by
  have h := carry_undo (back c) a
  rwa [back_back] at h

/-- A one to one map onto another group that respects products carries the rooms along. -/
theorem byPages_map {n m : Nat} {S : Nat → Nat → Bool} {x : Nat → G} (h : ByPages n m S x) {f : G → H} {g : H → G}
    (hf : Hom f) (gf : ∀ a, g (f a) = a) (fg : ∀ b, f (g b) = b) : ByPages n m S (fun q => f (x q)) := by
  rw [byPages_iff, presents_iff] at h ⊢
  refine ⟨fun b => ?_, fun u w => ?_⟩
  · obtain ⟨w, e⟩ := h.1 (g b)
    exact ⟨w, by rw [← hom_eval hf, e, fg]⟩
  · rw [← h.2 u w, ← hom_eval hf, ← hom_eval hf]
    exact ⟨fun e => by rw [← gf (eval _ u), e, gf], fun e => by rw [e]⟩

/-- The closed plays at `d` have the same rooms and pages as those at `b` as soon as some play leads from `b` to `d`. -/
theorem other_start {n m : Nat} {S : Nat → Nat → Bool} {b d : X} (c : A b d) {x : Nat → A b b} (h : ByPages n m S x) :
    ByPages n m S (fun q => carry c (x q)) :=
  byPages_map h (carry_hom c) (carry_undo c) (carry_redo c)


end RoomsAndPages

#print axioms RoomsAndPages.same_iff
#print axioms RoomsAndPages.pages_hold
#print axioms RoomsAndPages.words_match
#print axioms RoomsAndPages.presents_iff
#print axioms RoomsAndPages.presents_iso
#print axioms RoomsAndPages.byPages_iff
#print axioms RoomsAndPages.rooms_and_pages
#print axioms RoomsAndPages.pages_and_rooms
#print axioms RoomsAndPages.every_presentation
#print axioms RoomsAndPages.finite_iff_paged
#print axioms RoomsAndPages.other_start
