/-!
Unwinding plays of a machine whose rules concern one or two parts at a time.

A step is described by a letter: the part, the piece of track it crosses, and the direction. Two
letters are independent when they belong to different parts and the two parts are allowed in all
four combinations of their places. Everything about exchanging and cancelling steps can be read
off the letters, whatever the other parts are doing.
-/

namespace Unwind

/-! ## Words and exchanges -/

section Words

variable {α : Type} {ind : α → α → Prop}

/-- Independence is symmetric, and no letter is independent of itself. -/
structure Indep (ind : α → α → Prop) : Prop where
  symm : ∀ {a b}, ind a b → ind b a
  irrefl : ∀ a, ¬ ind a a

/-- Two words that differ by exchanging neighbours that are independent. -/
inductive Swap (ind : α → α → Prop) : List α → List α → Prop
  | refl (w) : Swap ind w w
  | head (a) {u v} : Swap ind u v → Swap ind (a :: u) (a :: v)
  | swap {a b} (w) : ind a b → Swap ind (a :: b :: w) (b :: a :: w)
  | trans {u v w} : Swap ind u v → Swap ind v w → Swap ind u w

/-- Take the first `a` out of a word, if every letter in front of it is independent of `a`. -/
def pull (ind : α → α → Prop) [DecidableRel ind] [DecidableEq α] (a : α) :
    List α → Option (List α)
  | [] => none
  | b :: w => if b = a then some w else if ind a b then (pull ind a w).map (b :: ·) else none

/-- Both results are missing, or both are there and agree up to exchanges. -/
inductive OSwap (ind : α → α → Prop) : Option (List α) → Option (List α) → Prop
  | none : OSwap ind none none
  | some {u v} : Swap ind u v → OSwap ind (some u) (some v)

theorem Swap.symm (I : Indep ind) {u v : List α} (h : Swap ind u v) : Swap ind v u := by
  induction h with
  | refl w => exact .refl w
  | head a _ ih => exact .head a ih
  | swap w h => exact .swap w (I.symm h)
  | trans _ _ h k => exact .trans k h

theorem Swap.length {u v : List α} (h : Swap ind u v) : u.length = v.length := by
  induction h with
  | refl w => rfl
  | head _ _ ih => simp only [List.length_cons, ih]
  | swap _ _ => rfl
  | trans _ _ h k => exact h.trans k

theorem Swap.mem {u v : List α} (h : Swap ind u v) (c : α) : c ∈ u ↔ c ∈ v := by
  induction h with
  | refl w => exact Iff.rfl
  | head a _ ih => simp only [List.mem_cons, ih]
  | swap w h =>
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | trans _ _ h k => exact h.trans k

theorem Swap.append_left (c : List α) {u v : List α} (h : Swap ind u v) :
    Swap ind (c ++ u) (c ++ v) := by
  induction c with
  | nil => exact h
  | cons a c ih => exact .head a ih

theorem Swap.append_right (c : List α) {u v : List α} (h : Swap ind u v) :
    Swap ind (u ++ c) (v ++ c) := by
  induction h with
  | refl w => exact .refl _
  | head a _ ih => exact .head a ih
  | swap w h => exact .swap _ h
  | trans _ _ h k => exact .trans h k

/-- A letter moves through a word of letters that are independent of it. -/
theorem Swap.through {a : α} : ∀ (x y : List α), (∀ b, b ∈ x → ind a b) →
    Swap ind (a :: (x ++ y)) (x ++ a :: y)
  | [], _, _ => .refl _
  | b :: x, y, h =>
    .trans (.swap _ (h b (List.mem_cons_self _ _)))
      (.head b (Swap.through x y fun c k => h c (List.mem_cons_of_mem _ k)))

theorem Swap.nil {u : List α} (h : Swap ind u []) : u = [] :=
  List.length_eq_zero.1 h.length

theorem OSwap.refl : ∀ o : Option (List α), OSwap ind o o
  | Option.none => .none
  | Option.some _ => .some (.refl _)

theorem OSwap.trans {o p q : Option (List α)} (h : OSwap ind o p) (k : OSwap ind p q) :
    OSwap ind o q := by
  cases h with
  | none => exact k
  | some h => cases k with
    | some k => exact .some (h.trans k)

theorem OSwap.map (b : α) {o p : Option (List α)} (h : OSwap ind o p) :
    OSwap ind (o.map (b :: ·)) (p.map (b :: ·)) := by
  cases h with
  | none => exact .none
  | some h => exact .some (.head b h)

theorem OSwap.left {u : List α} {p : Option (List α)} (h : OSwap ind (Option.some u) p) :
    ∃ v, p = Option.some v ∧ Swap ind u v := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem OSwap.left_none {p : Option (List α)} (h : OSwap ind Option.none p) :
    p = Option.none := by
  cases h; rfl

theorem Indep.ne (I : Indep ind) {a b : α} (h : ind a b) : b ≠ a := fun e =>
  I.irrefl a (by rw [e] at h; exact h)

variable [DecidableRel ind] [DecidableEq α]

theorem pull_same (a : α) (w : List α) : pull ind a (a :: w) = some w := by
  simp only [pull, if_true]

theorem pull_pass {a b : α} (w : List α) (ne : b ≠ a) (h : ind a b) :
    pull ind a (b :: w) = (pull ind a w).map (b :: ·) := by
  simp only [pull, if_neg ne, if_pos h]

theorem pull_stop {a b : α} (w : List α) (ne : b ≠ a) (h : ¬ ind a b) :
    pull ind a (b :: w) = none := by
  simp only [pull, if_neg ne, if_neg h]

/-- What is pulled out could have been brought to the front by exchanges. -/
theorem pull_swap (I : Indep ind) {a : α} : ∀ {w v : List α}, pull ind a w = some v →
    Swap ind w (a :: v)
  | [], _, h => by simp [pull] at h
  | b :: w, v, h => by
    by_cases e : b = a
    · subst e
      rw [pull_same] at h
      cases h; exact .refl _
    · by_cases k : ind a b
      · rw [pull_pass w e k] at h
        cases t : pull ind a w with
        | none => rw [t] at h; cases h
        | some u =>
          rw [t] at h; cases h
          exact .trans (.head b (pull_swap I t)) (.swap u (I.symm k))
      · rw [pull_stop w e k] at h; cases h

theorem pull_length (I : Indep ind) {a : α} {w v : List α} (h : pull ind a w = some v) :
    w.length = v.length + 1 := (pull_swap I h).length

theorem pull_mem (I : Indep ind) {a : α} {w v : List α} (h : pull ind a w = some v) : a ∈ w :=
  ((pull_swap I h).mem a).2 (List.mem_cons_self _ _)

/-- Pulling does not notice exchanges. -/
theorem pull_congr (I : Indep ind) (a : α) {w w' : List α} (h : Swap ind w w') :
    OSwap ind (pull ind a w) (pull ind a w') := by
  induction h with
  | refl w => exact .refl _
  | @head b u v h ih =>
    by_cases e : b = a
    · subst e; rw [pull_same, pull_same]; exact .some h
    · by_cases k : ind a b
      · rw [pull_pass u e k, pull_pass v e k]; exact ih.map b
      · rw [pull_stop u e k, pull_stop v e k]; exact .none
  | @swap b c w h =>
    by_cases e : b = a
    · subst e
      have nc := I.ne h
      rw [pull_same, pull_pass _ nc h, pull_same]; exact .refl _
    · by_cases f : c = a
      · subst f
        have hb := I.symm h
        rw [pull_same, pull_pass _ e hb, pull_same]; exact .refl _
      · by_cases k : ind a b
        · by_cases l : ind a c
          · rw [pull_pass _ e k, pull_pass _ f l, pull_pass _ f l, pull_pass _ e k]
            cases pull ind a w with
            | none => exact .none
            | some u => exact .some (.swap u h)
          · rw [pull_pass _ e k, pull_stop _ f l, pull_stop _ f l]; exact .none
        · rw [pull_stop _ e k]
          by_cases l : ind a c
          · rw [pull_pass _ f l, pull_stop _ e k]; exact .none
          · rw [pull_stop _ f l]; exact .none
  | trans _ _ h k => exact h.trans k

theorem pull_none (I : Indep ind) {a : α} {w w' : List α} (h : Swap ind w w')
    (n : pull ind a w = none) : pull ind a w' = none := by
  have := pull_congr I a h
  rw [n] at this
  exact this.left_none

theorem pull_some (I : Indep ind) {a : α} {w w' v : List α} (h : Swap ind w w')
    (n : pull ind a w = some v) : ∃ v', pull ind a w' = some v' ∧ Swap ind v v' := by
  have := pull_congr I a h
  rw [n] at this
  exact this.left

/-- No letter `a` of the word can reach its partner `σ a` further on. -/
def Clear (ind : α → α → Prop) [DecidableRel ind] [DecidableEq α] (σ : α → α) : List α → Prop
  | [] => True
  | a :: w => pull ind (σ a) w = none ∧ Clear ind σ w

/-- Exchanges keep a word clear. -/
theorem Clear.swap (I : Indep ind) {σ : α → α} (s : ∀ {a b}, ind a b → ind (σ a) b)
    {w w' : List α} (h : Swap ind w w') : Clear ind σ w → Clear ind σ w' := by
  induction h with
  | refl w => exact id
  | head a h ih => exact fun c => ⟨pull_none I h c.1, ih c.2⟩
  | @swap a b w h =>
    intro c
    obtain ⟨h1, h2, h3⟩ := c
    have h' := I.symm h
    rw [pull_pass w (I.ne (s h)) (s h)] at h1
    refine ⟨?_, ?_, h3⟩
    · rw [pull_pass w (I.ne (s h')) (s h'), h2]; rfl
    · cases t : pull ind (σ a) w with
      | none => rfl
      | some u => rw [t] at h1; cases h1
  | trans _ _ h k => exact fun c => k (h c)

theorem pull_append_none {a : α} : ∀ {x y : List α}, pull ind a (x ++ y) = none →
    pull ind a x = none
  | [], _, _ => rfl
  | b :: x, y, h => by
    by_cases e : b = a
    · subst e
      rw [List.cons_append, pull_same] at h; cases h
    · by_cases k : ind a b
      · rw [List.cons_append, pull_pass _ e k] at h
        rw [pull_pass _ e k]
        cases t : pull ind a (x ++ y) with
        | none => rw [pull_append_none t]; rfl
        | some u => rw [t] at h; cases h
      · exact pull_stop _ e k

theorem Clear.left {σ : α → α} : ∀ {x y : List α}, Clear ind σ (x ++ y) → Clear ind σ x
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨pull_append_none h.1, Clear.left h.2⟩

theorem Clear.right {σ : α → α} : ∀ {x y : List α}, Clear ind σ (x ++ y) → Clear ind σ y
  | [], _, h => h
  | _ :: _, _, h => Clear.right (σ := σ) h.2

end Words

/-! ## Letters with a direction, unwinding

`G` is the set of places where a step can happen, `com g h` says that steps at `g` and at `h` do
not disturb each other. A letter is a place with a direction. -/

section Letters

variable {G : Type} {com : G → G → Prop}

/-- The same step in the other direction. -/
def inv (a : G × Bool) : G × Bool := (a.1, !a.2)

/-- Letters are independent when their places are. -/
def free (com : G → G → Prop) (a b : G × Bool) : Prop := com a.1 b.1

instance [h : DecidableRel com] : DecidableRel (free com) := fun a b => h a.1 b.1

theorem inv_inv (a : G × Bool) : inv (inv a) = a := by
  cases a with
  | mk g s => cases s <;> rfl

theorem inv_ne (a : G × Bool) : inv a ≠ a := by
  cases a with
  | mk g s => cases s <;> simp [inv]

theorem free_indep (I : Indep com) : Indep (free com) := ⟨fun h => I.symm h, fun a => I.irrefl a.1⟩

theorem free_inv {a b : G × Bool} (h : free com a b) : free com (inv a) b := h

/-- Two words are of the same kind when one turns into the other by exchanging independent
neighbours and by inserting or deleting a step followed by its reverse. -/
inductive Same (com : G → G → Prop) : List (G × Bool) → List (G × Bool) → Prop
  | refl (w) : Same com w w
  | symm {u v} : Same com u v → Same com v u
  | trans {u v w} : Same com u v → Same com v w → Same com u w
  | head (a) {u v} : Same com u v → Same com (a :: u) (a :: v)
  | swap {a b} (w) : free com a b → Same com (a :: b :: w) (b :: a :: w)
  | cancel (a w) : Same com (a :: inv a :: w) w

theorem Swap.same {u v : List (G × Bool)} (h : Swap (free com) u v) : Same com u v := by
  induction h with
  | refl w => exact .refl w
  | head a _ ih => exact .head a ih
  | swap w h => exact .swap w h
  | trans _ _ h k => exact .trans h k

theorem Same.append_left (c : List (G × Bool)) {u v : List (G × Bool)} (h : Same com u v) :
    Same com (c ++ u) (c ++ v) := by
  induction c with
  | nil => exact h
  | cons a c ih => exact .head a ih

theorem Same.append_right (c : List (G × Bool)) {u v : List (G × Bool)} (h : Same com u v) :
    Same com (u ++ c) (v ++ c) := by
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ h k => exact .trans h k
  | head a _ ih => exact .head a ih
  | swap w h => exact .swap _ h
  | cancel a w => exact .cancel a _

/-- The play backwards: the reversed steps in reversed order. -/
def back (w : List (G × Bool)) : List (G × Bool) := (w.map inv).reverse

theorem back_cons (a : G × Bool) (w : List (G × Bool)) : back (a :: w) = back w ++ [inv a] := by
  simp [back]

theorem same_back (w : List (G × Bool)) : Same com (w ++ back w) [] := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    rw [back_cons]
    have h := Same.head (com := com) a (ih.append_right [inv a])
    rw [List.append_assoc] at h
    exact h.trans (.cancel a [])

theorem back_same (w : List (G × Bool)) : Same com (back w ++ w) [] := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    rw [back_cons, List.append_assoc]
    have h : Same com (inv a :: a :: w) w := by
      have := Same.cancel (com := com) (inv a) w
      rwa [inv_inv] at this
    exact (h.append_left (back w)).trans ih

variable [DecidableRel com] [DecidableEq G]

/-- Put the step `a` in front of a play. It cancels against the first reversed `a` that it can
reach through independent steps. Otherwise it stays. -/
def push (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (a : G × Bool)
    (w : List (G × Bool)) : List (G × Bool) :=
  match pull (free com) (inv a) w with
  | some v => v
  | none => a :: w

/-- Unwind a play by putting its steps together one by one, from the last to the first. -/
def unwind (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (w : List (G × Bool)) :
    List (G × Bool) := w.foldr (push com) []

/-- No step can reach its reverse. -/
abbrev Tight (com : G → G → Prop) [DecidableRel com] [DecidableEq G]
    (w : List (G × Bool)) : Prop := Clear (free com) inv w

theorem push_some {a : G × Bool} {w v : List (G × Bool)}
    (h : pull (free com) (inv a) w = some v) : push com a w = v := by
  simp only [push, h]

theorem push_none {a : G × Bool} {w : List (G × Bool)}
    (h : pull (free com) (inv a) w = none) : push com a w = a :: w := by
  simp only [push, h]

theorem unwind_cons (a : G × Bool) (w : List (G × Bool)) :
    unwind com (a :: w) = push com a (unwind com w) := rfl

theorem Tight.swap (I : Indep com) {w w' : List (G × Bool)} (h : Swap (free com) w w')
    (t : Tight com w) : Tight com w' := Clear.swap (free_indep I) free_inv h t

/-- Putting a step in front respects exchanges. -/
theorem push_congr (I : Indep com) (a : G × Bool) {w w' : List (G × Bool)}
    (h : Swap (free com) w w') : Swap (free com) (push com a w) (push com a w') := by
  cases t : pull (free com) (inv a) w with
  | none =>
    rw [push_none t, push_none (pull_none (free_indep I) h t)]
    exact .head a h
  | some v =>
    obtain ⟨v', t', k⟩ := pull_some (free_indep I) h t
    rw [push_some t, push_some t']
    exact k

theorem push_same (I : Indep com) (a : G × Bool) (w : List (G × Bool)) :
    Same com (a :: w) (push com a w) := by
  cases t : pull (free com) (inv a) w with
  | none => rw [push_none t]; exact .refl _
  | some v =>
    rw [push_some t]
    exact (Same.head a (pull_swap (free_indep I) t).same).trans (.cancel a v)

theorem push_length (I : Indep com) (a : G × Bool) (w : List (G × Bool)) :
    (push com a w).length = w.length + 1 ∨ (push com a w).length + 1 = w.length := by
  cases t : pull (free com) (inv a) w with
  | none => rw [push_none t]; exact Or.inl rfl
  | some v => rw [push_some t]; exact Or.inr (pull_length (free_indep I) t).symm

theorem push_tight (I : Indep com) (a : G × Bool) {w : List (G × Bool)} (h : Tight com w) :
    Tight com (push com a w) := by
  cases t : pull (free com) (inv a) w with
  | none => rw [push_none t]; exact ⟨t, h⟩
  | some v => rw [push_some t]; exact (h.swap I (pull_swap (free_indep I) t)).2

/-- Putting a step and then its reverse in front of a tight play changes nothing. -/
theorem push_push (I : Indep com) (a : G × Bool) {w : List (G × Bool)} (h : Tight com w) :
    Swap (free com) (push com (inv a) (push com a w)) w := by
  cases t : pull (free com) (inv a) w with
  | none =>
    rw [push_none t, push_some (v := w) (by rw [inv_inv]; exact pull_same a w)]
    exact .refl w
  | some v =>
    have k := pull_swap (free_indep I) t
    rw [push_some t, push_none (h.swap I k).1]
    exact k.symm (free_indep I)

/-- Independent steps can be put in front in either order. -/
theorem push_comm (I : Indep com) {a b : G × Bool} (ab : free com a b) (w : List (G × Bool)) :
    Swap (free com) (push com a (push com b w)) (push com b (push com a w)) := by
  have J := free_indep I
  have ba : free com b a := I.symm ab
  have ab' : free com (inv a) b := ab
  have ba' : free com (inv b) a := ba
  have ab'' : free com (inv a) (inv b) := ab
  have ba'' : free com (inv b) (inv a) := ba
  cases s : pull (free com) (inv a) w with
  | none =>
    cases t : pull (free com) (inv b) w with
    | none =>
      rw [push_none t, push_none s, push_none, push_none]
      · exact .swap w ab
      · rw [pull_pass w (J.ne ba') ba', t]; rfl
      · rw [pull_pass w (J.ne ab') ab', s]; rfl
    | some u =>
      have k := pull_none J (pull_swap J t) s
      rw [pull_pass u (J.ne ab'') ab''] at k
      have k' : pull (free com) (inv a) u = none := by
        cases e : pull (free com) (inv a) u with
        | none => rfl
        | some x => rw [e] at k; cases k
      rw [push_some t, push_none s, push_none k', push_some (v := a :: u)]
      · exact .refl _
      · rw [pull_pass w (J.ne ba') ba', t]; rfl
  | some v =>
    cases t : pull (free com) (inv b) w with
    | none =>
      have k := pull_none J (pull_swap J s) t
      rw [pull_pass v (J.ne ba'') ba''] at k
      have k' : pull (free com) (inv b) v = none := by
        cases e : pull (free com) (inv b) v with
        | none => rfl
        | some x => rw [e] at k; cases k
      rw [push_none t, push_some s, push_none k', push_some (v := b :: v)]
      · exact .refl _
      · rw [pull_pass w (J.ne ab') ab', s]; rfl
    | some u =>
      rw [push_some t, push_some s]
      obtain ⟨x, h1, h2⟩ := pull_some J (pull_swap J s) t
      rw [pull_pass v (J.ne ba'') ba''] at h1
      cases e : pull (free com) (inv b) v with
      | none => rw [e] at h1; cases h1
      | some y =>
        rw [e] at h1
        cases h1
        obtain ⟨z, h3, h4⟩ := pull_some J (h2.symm J) (pull_same (inv a) y)
        rw [push_some e, push_some h3]
        exact h4.symm J

theorem unwind_tight (I : Indep com) : ∀ w : List (G × Bool), Tight com (unwind com w)
  | [] => trivial
  | a :: w => push_tight I a (unwind_tight I w)

/-- Unwinding keeps the kind of a play. -/
theorem unwind_same (I : Indep com) : ∀ w : List (G × Bool), Same com w (unwind com w)
  | [] => .refl _
  | a :: w => (Same.head a (unwind_same I w)).trans (push_same I a _)

/-- Unwinding never makes a play longer. -/
theorem unwind_le (I : Indep com) : ∀ w : List (G × Bool), (unwind com w).length ≤ w.length
  | [] => Nat.le_refl _
  | a :: w => by
    have h := unwind_le I w
    have k := push_length I a (unwind com w)
    rw [unwind_cons, List.length_cons]
    omega

/-- Two plays of the same kind unwind to the same play up to exchanges. -/
theorem unwind_congr (I : Indep com) {u v : List (G × Bool)} (h : Same com u v) :
    Swap (free com) (unwind com u) (unwind com v) := by
  have J := free_indep I
  induction h with
  | refl w => exact .refl _
  | symm _ ih => exact ih.symm J
  | trans _ _ h k => exact h.trans k
  | head a _ ih => exact push_congr I a ih
  | swap w h => exact push_comm I h _
  | cancel a w =>
    have := push_push I (inv a) (unwind_tight I w)
    rwa [inv_inv] at this

/-- **Unwinding decides the kind.** -/
theorem same_iff (I : Indep com) {u v : List (G × Bool)} :
    Same com u v ↔ Swap (free com) (unwind com u) (unwind com v) :=
  ⟨unwind_congr I, fun h => (unwind_same I u).trans (h.same.trans (unwind_same I v).symm)⟩

/-- **Unwinding is shortest.** -/
theorem unwind_least (I : Indep com) {u v : List (G × Bool)} (h : Same com u v) :
    (unwind com u).length ≤ v.length := by
  rw [(unwind_congr I h).length]
  exact unwind_le I v

theorem same_nil (I : Indep com) {w : List (G × Bool)} : Same com w [] ↔ unwind com w = [] := by
  constructor
  · intro h
    exact (unwind_congr I h).nil
  · intro h
    have := unwind_same I w
    rwa [h] at this

/-- A tight play is its own unwinding. -/
theorem Tight.unwind : ∀ {w : List (G × Bool)}, Tight com w → unwind com w = w
  | [], _ => rfl
  | a :: w, h => by
    rw [unwind_cons, Tight.unwind (w := w) h.2, push_none h.1]

/-- A play that has the least length of its kind is tight, so it is its own unwinding. -/
theorem unwind_eq (I : Indep com) : ∀ {w : List (G × Bool)},
    (unwind com w).length = w.length → unwind com w = w
  | [], _ => rfl
  | a :: w, h => by
    have le := unwind_le I w
    have e : (unwind com w).length = w.length := by
      have k := push_length I a (unwind com w)
      rw [unwind_cons, List.length_cons] at h
      omega
    have ih := unwind_eq I e
    rw [unwind_cons, ih] at h ⊢
    cases t : pull (free com) (inv a) w with
    | none => exact push_none t
    | some v =>
      rw [push_some t] at h
      have := pull_length (free_indep I) t
      rw [List.length_cons] at h
      omega

/-- **Two shortest plays of the same kind differ by exchanges alone.** -/
theorem shortest_swap (I : Indep com) {u v : List (G × Bool)} (h : Same com u v)
    (hu : ∀ w, Same com u w → u.length ≤ w.length) (hv : v.length ≤ u.length) :
    Swap (free com) u v := by
  have k := unwind_congr I h
  have e1 : unwind com u = u := unwind_eq I
    (Nat.le_antisymm (unwind_le I u) (hu _ (unwind_same I u)))
  have e2 : unwind com v = v := by
    refine unwind_eq I (Nat.le_antisymm (unwind_le I v) ?_)
    rw [← k.length, e1]; exact hv
  rwa [e1, e2] at k

/-- A test whether two words are of the same kind. -/
def sameKind (com : G → G → Prop) [DecidableRel com] [DecidableEq G]
    (u v : List (G × Bool)) : Bool := (unwind com (u ++ back v)).isEmpty

/-- **The test is correct.** -/
theorem sameKind_iff (I : Indep com) {u v : List (G × Bool)} :
    sameKind com u v = true ↔ Same com u v := by
  rw [sameKind, List.isEmpty_iff, ← same_nil I]
  constructor
  · intro h
    have h1 : Same com ((u ++ back v) ++ v) u := by
      rw [List.append_assoc]
      have := (back_same (com := com) v).append_left u
      rwa [List.append_nil] at this
    exact h1.symm.trans (h.append_right v)
  · intro h
    exact (h.append_right (back v)).trans (same_back v)

end Letters

end Unwind
