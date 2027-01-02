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

/-! ## Machines whose rules concern one or two parts

Every part sits somewhere on a track. A track is made of pieces, each with a low and a high end,
so a straight bar with whole numbers as places, a ring and any graph are covered. One step moves
one part across one piece. -/

section Machines

variable {I V E : Type}

/-- `own i x` says that part `i` may be at `x`. `ok i j x y` says that `i` at `x` and `j` at `y`
may occur together. Both are arbitrary. -/
structure Machine (I V E : Type) where
  low : E → V
  high : E → V
  own : I → V → Prop
  ok : I → I → V → V → Prop

/-- A pose is legal when every part and every pair of parts is. -/
structure Machine.Legal (M : Machine I V E) (p : I → V) : Prop where
  one : ∀ i, M.own i (p i)
  two : ∀ i j, i ≠ j → M.ok i j (p i) (p j)

/-- A step: the part, the piece of track, and the direction, `true` for low to high. -/
abbrev Letter (I E : Type) := (I × E) × Bool

/-- The place that a step leaves. -/
def Machine.source (M : Machine I V E) (a : Letter I E) : V :=
  if a.2 then M.low a.1.2 else M.high a.1.2

/-- The place that a step reaches. -/
def Machine.target (M : Machine I V E) (a : Letter I E) : V :=
  if a.2 then M.high a.1.2 else M.low a.1.2

/-- The step `a` leads from the pose `p` to the pose `q`. -/
structure Machine.Step (M : Machine I V E) (p : I → V) (a : Letter I E) (q : I → V) : Prop where
  start : p a.1.1 = M.source a
  stop : q a.1.1 = M.target a
  rest : ∀ j, j ≠ a.1.1 → q j = p j

/-- A play from `p` to `q`, written as the list of its steps. All poses are legal. -/
inductive Machine.Play (M : Machine I V E) : (I → V) → List (Letter I E) → (I → V) → Prop
  | stop {p} : M.Legal p → M.Play p [] p
  | move {p q r a w} : M.Legal p → M.Step p a q → M.Play q w r → M.Play p (a :: w) r

/-- Two plays from `p` are of the same kind. A step and its reverse may be deleted or put in. Two
steps of different parts in a row may be exchanged when all four poses are legal. -/
inductive Machine.Deform (M : Machine I V E) :
    (I → V) → List (Letter I E) → List (Letter I E) → Prop
  | refl (p w) : M.Deform p w w
  | symm {p u v} : M.Deform p u v → M.Deform p v u
  | trans {p u v w} : M.Deform p u v → M.Deform p v w → M.Deform p u w
  | cons {p q a u v} : M.Legal q → M.Step p a q → M.Deform q u v → M.Deform p (a :: u) (a :: v)
  | back {p q a} (w) : M.Legal q → M.Step p a q → M.Deform p (a :: inv a :: w) w
  | square {p q r s a b} (w) : a.1.1 ≠ b.1.1 → M.Legal q → M.Legal r → M.Legal s →
      M.Step p a q → M.Step q b r → M.Step p b s → M.Step s a r →
      M.Deform p (a :: b :: w) (b :: a :: w)

/-- The same changes, but nothing may ever be put in. So no play on the way is longer than the
one before it. -/
inductive Machine.Shorten (M : Machine I V E) :
    (I → V) → List (Letter I E) → List (Letter I E) → Prop
  | refl (p w) : M.Shorten p w w
  | trans {p u v w} : M.Shorten p u v → M.Shorten p v w → M.Shorten p u w
  | cons {p q a u v} : M.Legal q → M.Step p a q → M.Shorten q u v →
      M.Shorten p (a :: u) (a :: v)
  | back {p q a} (w) : M.Legal q → M.Step p a q → M.Shorten p (a :: inv a :: w) w
  | square {p q r s a b} (w) : a.1.1 ≠ b.1.1 → M.Legal q → M.Legal r → M.Legal s →
      M.Step p a q → M.Step q b r → M.Step p b s → M.Step s a r →
      M.Shorten p (a :: b :: w) (b :: a :: w)

/-- Parts `i` at `x` and `j` at `y` are allowed together, asked in both orders. -/
def Machine.fit (M : Machine I V E) (i j : I) (x y : V) : Prop := M.ok i j x y ∧ M.ok j i y x

/-- Crossing the piece `g` and crossing the piece `h` do not disturb each other: the parts are
different and allowed together in all four combinations of the ends. -/
def Machine.com (M : Machine I V E) (g h : I × E) : Prop :=
  g.1 ≠ h.1 ∧
  M.fit g.1 h.1 (M.low g.2) (M.low h.2) ∧ M.fit g.1 h.1 (M.low g.2) (M.high h.2) ∧
  M.fit g.1 h.1 (M.high g.2) (M.low h.2) ∧ M.fit g.1 h.1 (M.high g.2) (M.high h.2)

instance {M : Machine I V E} [DecidableEq I] [∀ i j x y, Decidable (M.ok i j x y)] :
    DecidableRel M.com := fun g h => by
  unfold Machine.com Machine.fit; exact inferInstance

variable {M : Machine I V E} {p q r s : I → V} {a b : Letter I E} {u v w : List (Letter I E)}

theorem com_indep (M : Machine I V E) : Indep M.com := by
  refine ⟨?_, fun a h => h.1 rfl⟩
  rintro a b ⟨n, h1, h2, h3, h4⟩
  exact ⟨n.symm, ⟨h1.2, h1.1⟩, ⟨h3.2, h3.1⟩, ⟨h2.2, h2.1⟩, ⟨h4.2, h4.1⟩⟩

/-- Independence says that all four combinations of the ends of two steps are allowed. -/
theorem com_ends : M.com a.1 b.1 ↔ a.1.1 ≠ b.1.1 ∧
    M.fit a.1.1 b.1.1 (M.source a) (M.source b) ∧ M.fit a.1.1 b.1.1 (M.source a) (M.target b) ∧
    M.fit a.1.1 b.1.1 (M.target a) (M.source b) ∧ M.fit a.1.1 b.1.1 (M.target a) (M.target b) := by
  obtain ⟨g, x⟩ := a
  obtain ⟨h, y⟩ := b
  cases x <;> cases y <;> simp only [Machine.com, Machine.source, Machine.target] <;>
    constructor <;> rintro ⟨n, h1, h2, h3, h4⟩ <;> refine ⟨n, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem Machine.Legal.fit (h : M.Legal p) {i j : I} (n : i ≠ j) : M.fit i j (p i) (p j) :=
  ⟨h.two i j n, h.two j i n.symm⟩

theorem source_inv (a : Letter I E) : M.source (inv a) = M.target a := by
  obtain ⟨g, x⟩ := a
  cases x <;> rfl

theorem target_inv (a : Letter I E) : M.target (inv a) = M.source a := by
  obtain ⟨g, x⟩ := a
  cases x <;> rfl

theorem Machine.Step.inv (h : M.Step p a q) : M.Step q (inv a) p :=
  ⟨by rw [source_inv]; exact h.stop, by rw [target_inv]; exact h.start,
    fun j n => (h.rest j n).symm⟩

/-- The pose after a step is determined by the pose before it. -/
theorem Machine.Step.unique (h : M.Step p a q) (k : M.Step p a r) : q = r := by
  funext j
  by_cases e : j = a.1.1
  · subst e; rw [h.stop, k.stop]
  · rw [h.rest j e, k.rest j e]

/-- The fourth corner of a square, when it is allowed at all. -/
theorem corner [DecidableEq I] (n : a.1.1 ≠ b.1.1) (hp : M.Legal p) (hr : M.Legal r)
    (h : M.Step p a q) (k : M.Step q b r) (f : M.fit a.1.1 b.1.1 (M.source a) (M.target b)) :
    ∃ s, M.Legal s ∧ M.Step p b s ∧ M.Step s a r := by
  refine ⟨fun j => if j = b.1.1 then M.target b else p j, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i
    by_cases e : i = b.1.1
    · subst e; simp only [if_true]; rw [← k.stop]; exact hr.one _
    · simp only [if_neg e]; exact hp.one i
  · intro i j ij
    by_cases e : i = b.1.1
    · subst e
      have f' : ¬ j = b.1.1 := fun e => ij e.symm
      simp only [if_true, if_neg f']
      by_cases g : j = a.1.1
      · subst g; rw [h.start]; exact f.2
      · have : p j = r j := by rw [k.rest j f', h.rest j g]
        rw [this, ← k.stop]; exact hr.two _ _ ij
    · by_cases f' : j = b.1.1
      · subst f'
        simp only [if_true, if_neg e]
        by_cases g : i = a.1.1
        · subst g; rw [h.start]; exact f.1
        · have : p i = r i := by rw [k.rest i e, h.rest i g]
          rw [this, ← k.stop]; exact hr.two _ _ ij
      · simp only [if_neg e, if_neg f']; exact hp.two i j ij
  · rw [← k.start, h.rest _ n.symm]
  · simp only [if_true]
  · intro j e; simp only [if_neg e]
  · simp only [if_neg n]; exact h.start
  · rw [k.rest _ n]; exact h.stop
  · intro j e
    by_cases f' : j = b.1.1
    · subst f'; simp only [if_true]; exact k.stop
    · simp only [if_neg f']; rw [k.rest j f', h.rest j e]

/-- **Locality.** Let a play make the steps `a` and then `b` with different parts. Whether the
fourth corner of the square is legal depends on the two letters alone. -/
theorem corner_iff [DecidableEq I] (n : a.1.1 ≠ b.1.1) (hp : M.Legal p) (hq : M.Legal q)
    (hr : M.Legal r) (h : M.Step p a q) (k : M.Step q b r) :
    (∃ s, M.Legal s ∧ M.Step p b s ∧ M.Step s a r) ↔ M.com a.1 b.1 := by
  constructor
  · rintro ⟨s, hs, f, g⟩
    have n' := n.symm
    rw [com_ends]
    refine ⟨n, ?_, ?_, ?_, ?_⟩
    · have := hp.fit n
      rwa [h.start, ← h.rest _ n', k.start] at this
    · have := hs.fit n
      rwa [g.start, f.stop] at this
    · have := hq.fit n
      rwa [h.stop, k.start] at this
    · have := hr.fit n
      rwa [k.rest _ n, h.stop, k.stop] at this
  · intro c
    exact corner n hp hr h k (com_ends.1 c).2.2.1

theorem Machine.Play.first (h : M.Play p w q) : M.Legal p := by cases h <;> assumption

theorem Machine.Play.last (h : M.Play p w q) : M.Legal q := by
  induction h with
  | stop h => exact h
  | move _ _ _ ih => exact ih

theorem Machine.Play.append (h : M.Play p u q) (k : M.Play q v r) : M.Play p (u ++ v) r := by
  induction h with
  | stop _ => exact k
  | move hp h _ ih => exact .move hp h (ih k)

/-- The steps and the first pose determine the last one. -/
theorem Machine.Play.unique (h : M.Play p w q) : ∀ {r}, M.Play p w r → q = r := by
  induction h with
  | stop _ => intro r k; cases k; rfl
  | move _ h _ ih =>
    intro r k
    cases k with
    | move _ h' k => rw [← h.unique h'] at k; exact ih k

theorem Machine.Shorten.deform (h : M.Shorten p u v) : M.Deform p u v := by
  induction h with
  | refl p w => exact .refl p w
  | trans _ _ h k => exact .trans h k
  | cons hq h _ ih => exact .cons hq h ih
  | back w hq h => exact .back w hq h
  | square w n hq hr hs h k f g => exact .square w n hq hr hs h k f g

theorem Machine.Shorten.length (h : M.Shorten p u v) : v.length ≤ u.length := by
  induction h with
  | refl _ _ => exact Nat.le_refl _
  | trans _ _ h k => exact Nat.le_trans k h
  | cons _ _ _ ih => exact Nat.succ_le_succ ih
  | back w _ _ => simp only [List.length_cons]; omega
  | square w _ _ _ _ _ _ _ _ => exact Nat.le_refl _

/-- A deformation keeps the play legal and keeps its end. -/
theorem Machine.Deform.play (h : M.Deform p u v) : ∀ q, M.Play p u q ↔ M.Play p v q := by
  induction h with
  | refl _ _ => exact fun _ => Iff.rfl
  | symm _ ih => exact fun q => (ih q).symm
  | trans _ _ h k => exact fun q => (h q).trans (k q)
  | cons hq h _ ih =>
    intro q
    constructor
    · intro k
      cases k with
      | move hp h' k => rw [← h.unique h'] at k; exact .move hp h ((ih q).1 k)
    · intro k
      cases k with
      | move hp h' k => rw [← h.unique h'] at k; exact .move hp h ((ih q).2 k)
  | back w hq h =>
    intro q
    constructor
    · intro k
      cases k with
      | move hp h1 k =>
        cases k with
        | move _ h2 k =>
          rw [← h.unique h1] at h2
          rwa [← h.inv.unique h2] at k
    · intro k
      exact .move k.first h (.move hq h.inv k)
  | square w _ sq _ ss h k f g =>
    intro q
    constructor
    · intro t
      cases t with
      | move hp h1 t =>
        cases t with
        | move _ h2 t =>
          rw [← h.unique h1] at h2
          rw [← k.unique h2] at t
          exact .move hp f (.move ss g t)
    · intro t
      cases t with
      | move hp h1 t =>
        cases t with
        | move _ h2 t =>
          rw [← f.unique h1] at h2
          rw [← g.unique h2] at t
          exact .move hp h (.move sq k t)

/-- A deformation of plays only exchanges independent letters and cancels reversed ones. -/
theorem Machine.Deform.same [DecidableEq I] (h : M.Deform p u v) : M.Legal p → Same M.com u v := by
  induction h with
  | refl _ w => exact fun _ => .refl w
  | symm _ ih => exact fun l => (ih l).symm
  | trans _ _ h k => exact fun l => (h l).trans (k l)
  | cons hq _ _ ih => exact fun _ => .head _ (ih hq)
  | back w _ _ => exact fun _ => .cancel _ w
  | square w n hq hr hs h k f g =>
    exact fun hp => .swap w ((corner_iff n hp hq hr h k).1 ⟨_, hs, f, g⟩)

/-- **Exchanges are always legal.** Independent letters that follow each other in a legal play may
be exchanged. The new play is legal and has the same end. -/
theorem Machine.Play.swap [DecidableEq I] (h : Swap (free M.com) u v) :
    ∀ {p q}, M.Play p u q → M.Play p v q ∧ M.Shorten p u v := by
  induction h with
  | refl w => exact fun k => ⟨k, .refl _ _⟩
  | head a _ ih =>
    intro p q k
    cases k with
    | move hp h k => exact ⟨.move hp h (ih k).1, .cons k.first h (ih k).2⟩
  | @swap a b w c =>
    intro p q k
    cases k with
    | move hp h k =>
      cases k with
      | move hq h' k =>
        obtain ⟨s, hs, f, g⟩ := (corner_iff c.1 hp hq k.first h h').2 c
        exact ⟨.move hp f (.move hs g k), .square w c.1 hq k.first hs h h' f g⟩
  | trans _ _ h1 h2 =>
    intro p q k
    exact ⟨(h2 (h1 k).1).1, (h1 k).2.trans (h2 (h1 k).1).2⟩

/-- **Cancelling is always legal.** -/
theorem Machine.Play.cancel (k : M.Play p (a :: inv a :: w) q) :
    M.Play p w q ∧ M.Shorten p (a :: inv a :: w) w := by
  cases k with
  | move hp h k =>
    have s : M.Shorten p (a :: inv a :: w) w := .back w k.first h
    exact ⟨(s.deform.play q).1 (.move hp h k), s⟩

variable [DecidableEq I] [DecidableEq E] [DecidableRel M.com]

theorem Machine.Play.push (k : M.Play p (a :: w) q) :
    M.Play p (push M.com a w) q ∧ M.Shorten p (a :: w) (push M.com a w) := by
  cases t : pull (free M.com) (inv a) w with
  | none => rw [push_none t]; exact ⟨k, .refl _ _⟩
  | some v =>
    rw [push_some t]
    obtain ⟨k1, s1⟩ := k.swap (.head a (pull_swap (free_indep (com_indep M)) t))
    exact ⟨k1.cancel.1, s1.trans k1.cancel.2⟩

/-- **Unwinding a play.** The unwound play is legal, has the same ends, and is reached from the
given one by exchanges and cancellations alone. Nothing is ever put in. -/
theorem Machine.Play.unwind : ∀ {w : List (Letter I E)} {p}, M.Play p w q →
    M.Play p (unwind M.com w) q ∧ M.Shorten p w (unwind M.com w)
  | [], _, k => ⟨k, .refl _ _⟩
  | a :: w, p, k => by
    cases k with
    | move hp h k =>
      have ih := Machine.Play.unwind k
      have t := Machine.Play.push (.move hp h ih.1)
      exact ⟨t.1, .trans (.cons k.first h ih.2) t.2⟩

/-- Two plays that begin in the same pose deform into each other exactly when their words are of
the same kind. -/
theorem deform_iff_same (hu : M.Play p u q) (hv : M.Play p v r) :
    M.Deform p u v ↔ Same M.com u v := by
  refine ⟨fun h => h.same hu.first, fun h => ?_⟩
  obtain ⟨u1, u2⟩ := hu.unwind
  obtain ⟨_, v2⟩ := hv.unwind
  exact (u2.trans (u1.swap (unwind_congr (com_indep M) h)).2).deform.trans v2.deform.symm

/-- **Same kind.** Two plays from the same pose are of the same kind exactly when they unwind to
the same play up to exchanges. -/
theorem same_kind (hu : M.Play p u q) (hv : M.Play p v r) :
    M.Deform p u v ↔ Swap (free M.com) (unwind M.com u) (unwind M.com v) :=
  (deform_iff_same hu hv).trans (same_iff (com_indep M))

/-- **The shortest play of its kind.** -/
theorem shortest (h : M.Play p w q) (v : List (Letter I E)) (d : M.Deform p w v) :
    (unwind M.com w).length ≤ v.length :=
  unwind_least (com_indep M) (d.same h.first)

/-- **Closed plays.** A play that comes back can be shrunk to nothing exactly when it unwinds to
nothing. -/
theorem shrinks_iff (h : M.Play p w p) : M.Deform p w [] ↔ unwind M.com w = [] :=
  (deform_iff_same h (.stop h.first)).trans (same_nil (com_indep M))

/-- Any two shortest plays of one kind differ by exchanges alone, and every exchange is legal. -/
theorem shortest_unique (hu : M.Play p u q) (d : M.Deform p u v)
    (least : ∀ w, M.Deform p u w → u.length ≤ w.length) (le : v.length ≤ u.length) :
    Swap (free M.com) u v ∧ M.Shorten p u v := by
  have I := com_indep M
  have s := d.same hu.first
  have k := unwind_congr I s
  have e1 : unwind M.com u = u :=
    unwind_eq I (Nat.le_antisymm (unwind_le I u) (least _ hu.unwind.2.deform))
  have e2 : unwind M.com v = v := by
    refine unwind_eq I (Nat.le_antisymm (unwind_le I v) ?_)
    rw [← k.length, e1]; exact le
  rw [e1, e2] at k
  exact ⟨k, (hu.swap k).2⟩

/-- **A test that decides the question.** It uses only the two lists of steps. -/
theorem decides (hu : M.Play p u q) (hv : M.Play p v r) :
    sameKind M.com u v = true ↔ M.Deform p u v :=
  (sameKind_iff (com_indep M)).trans (deform_iff_same hu hv).symm

end Machines

end Unwind
