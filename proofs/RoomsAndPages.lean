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

end RoomsAndPages

#print axioms RoomsAndPages.same_iff
