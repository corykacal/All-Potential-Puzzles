-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Unwinding plays of a machine whose rules concern one or two parts at a time.

Parts sit on tracks made of pieces, and a step moves one part across one piece. A step is described
by a letter: the part, the piece of track, and the direction. Two letters are independent when they
belong to different parts that are allowed together at all four combinations of the ends. All that
can be done by exchanging and cancelling steps can be read off the letters, whatever the other
parts are doing. The number of parts, the tracks and the rules are arbitrary.

Main statements about plays.
* `corner_iff`, `Machine.Play.swap`, `Machine.Play.cancel`: whether two steps can be exchanged
  depends on their letters alone, and exchanges and cancellations of letters keep a play legal.
* `Machine.Play.unwind`, `shortest`, `shortest_unique`: `unwind` reaches a shortest play of the same
  kind by exchanges and cancellations alone, and the other shortest plays differ by exchanges.
* `same_kind`, `shrinks_iff`, `decides`: it decides whether two plays from one pose are of the same
  kind and whether a closed play can be shrunk to nothing.
* `stacks_kind`, `work_le`: the version with one stack of marks for each place, and a bound on the
  number of comparisons.
* `counts_kind`: signed counts of patterns decide the kind as well.
* `repeat_shrinks`, `never_reverses`, `rounds_fixed`, `one_root`: a closed play that cannot be
  shrunk stays so when it is repeated, never slides into its own reverse or into another number of
  rounds, and has no second root.

The words of letters form a right-angled Artin group, and the statements about words alone are
known for these groups. The file is self-contained. See research/universal/unwind.md.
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
  | cons _ h _ ih =>
    intro q
    constructor
    · intro k
      cases k with
      | move hp h' k => rw [← h.unique h'] at k; exact .move hp h ((ih q).1 k)
    · intro k
      cases k with
      | move hp h' k => rw [← h.unique h'] at k; exact .move hp h ((ih q).2 k)
  | back w sq h =>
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
      exact .move k.first h (.move sq h.inv k)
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

/-! ## Stacks of marks

The quick way to unwind. Every place keeps a stack of marks. A step puts its direction on the stack
of its own place and a blank mark on the stack of every place that it disturbs. It cancels when the
top of its own stack shows the other direction, and then one mark is taken off each of these
stacks. The stacks that are left are the same for two plays exactly when the plays are of the same
kind. -/

section Stacks

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

/-- The marks that a play leaves at the place `g`. Steps independent of `g` leave none. -/
def marks (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (g : G) :
    List (G × Bool) → List (Option Bool)
  | [] => []
  | b :: w => if b.1 = g then some b.2 :: marks com g w
      else if com g b.1 then marks com g w else none :: marks com g w

/-- Put the step `a` on the stacks. -/
def feed (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (a : G × Bool)
    (s : G → List (Option Bool)) : G → List (Option Bool) :=
  if (s a.1).head? = some (some (!a.2)) then
    fun g => if a.1 = g then (s g).tail else if com g a.1 then s g else (s g).tail
  else fun g => if a.1 = g then some a.2 :: s g else if com g a.1 then s g else none :: s g

/-- The stacks that a play leaves, read from its last step to its first. -/
def pile (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (w : List (G × Bool)) :
    G → List (Option Bool) := w.foldr (feed com) fun _ => []

/-- A step changes only the stack of its own place and those of the places that it disturbs. -/
theorem feed_far {a : G × Bool} {g : G} (s : G → List (Option Bool)) (ne : a.1 ≠ g)
    (c : com g a.1) : feed com a s g = s g := by
  unfold feed
  by_cases h : (s a.1).head? = some (some (!a.2))
  · simp only [if_pos h, if_neg ne, if_pos c]
  · simp only [if_neg h, if_neg ne, if_pos c]

/-- Exchanges do not change the marks. -/
theorem marks_swap (I : Indep com) {u v : List (G × Bool)} (h : Swap (free com) u v) (g : G) :
    marks com g u = marks com g v := by
  induction h with
  | refl _ => rfl
  | head a _ ih => simp only [marks, ih]
  | @swap a b w h =>
    have ne := I.ne h
    by_cases e : a.1 = g
    · have f : b.1 ≠ g := fun f => ne (f.trans e.symm)
      have c : com g b.1 := e ▸ h
      simp only [marks, if_pos e, if_neg f, if_pos c]
    · by_cases f : b.1 = g
      · have c : com g a.1 := f ▸ I.symm h
        simp only [marks, if_pos f, if_neg e, if_pos c]
      · by_cases c : com g a.1 <;> by_cases d : com g b.1 <;> simp [marks, e, f, c, d]
  | trans _ _ h k => exact h.trans k

/-- The top mark at the place of `a` tells whether `a` can be pulled to the front. -/
theorem marks_top (I : Indep com) (a : G × Bool) : ∀ w : List (G × Bool),
    (marks com a.1 w).head? = some (some a.2) ↔ ∃ v, pull (free com) a w = some v
  | [] => by
    constructor
    · intro h; cases h
    · rintro ⟨_, h⟩; cases h
  | b :: w => by
    by_cases e : b.1 = a.1
    · by_cases f : b.2 = a.2
      · have h : b = a := Prod.ext e f
        subst h
        exact ⟨fun _ => ⟨w, pull_same b w⟩, fun _ => by simp only [marks, if_true]; rfl⟩
      · have h : b ≠ a := fun h => f (congrArg Prod.snd h)
        have c : ¬ free com a b := fun c => by
          have c' : com a.1 b.1 := c
          rw [e] at c'
          exact I.irrefl _ c'
        constructor
        · intro t
          simp only [marks, if_pos e, List.head?_cons] at t
          exact absurd (Option.some.inj (Option.some.inj t)) f
        · rintro ⟨v, t⟩
          rw [pull_stop w h c] at t; cases t
    · have h : b ≠ a := fun h => e (congrArg Prod.fst h)
      by_cases c : com a.1 b.1
      · simp only [marks, if_neg e, if_pos c]
        rw [marks_top I a w, pull_pass w h c]
        constructor
        · rintro ⟨v, t⟩; exact ⟨b :: v, by rw [t]; rfl⟩
        · rintro ⟨v, t⟩
          cases k : pull (free com) a w with
          | none => rw [k] at t; cases t
          | some u => exact ⟨u, rfl⟩
      · constructor
        · intro t
          simp only [marks, if_neg e, if_neg c, List.head?_cons] at t
          cases t
        · rintro ⟨v, t⟩
          rw [pull_stop w h c] at t; cases t

/-- **The stacks know the play up to exchanges.** -/
theorem marks_iff (I : Indep com) : ∀ {u v : List (G × Bool)},
    Swap (free com) u v ↔ ∀ g, marks com g u = marks com g v := by
  intro u v
  refine ⟨fun h g => marks_swap I h g, ?_⟩
  induction u generalizing v with
  | nil =>
    intro h
    cases v with
    | nil => exact .refl _
    | cons b v =>
      have := h b.1
      simp only [marks, if_true] at this
      cases this
  | cons a u ih =>
    intro h
    have top : (marks com a.1 v).head? = some (some a.2) := by
      rw [← h a.1]; simp only [marks, if_true]; rfl
    obtain ⟨v', k⟩ := (marks_top I a v).1 top
    have s := pull_swap (free_indep I) k
    refine (Swap.head a (ih fun g => ?_)).trans (s.symm (free_indep I))
    have e := (h g).trans (marks_swap I s g)
    by_cases x : a.1 = g
    · simp only [marks, if_pos x] at e
      exact (List.cons.inj e).2
    · by_cases c : com g a.1
      · simp only [marks, if_neg x, if_pos c] at e
        exact e
      · simp only [marks, if_neg x, if_neg c] at e
        exact (List.cons.inj e).2

/-- Feeding the stacks does what `push` does to the play. -/
theorem feed_push (I : Indep com) (a : G × Bool) (w : List (G × Bool)) :
    feed com a (fun g => marks com g w) = fun g => marks com g (push com a w) := by
  have t := marks_top I (inv a) w
  funext g
  cases k : pull (free com) (inv a) w with
  | none =>
    have h : ¬ (marks com a.1 w).head? = some (some (!a.2)) := fun h => by
      obtain ⟨v, k'⟩ := t.1 h
      rw [k] at k'; cases k'
    simp only [feed, if_neg h, push_none k, marks]
  | some v =>
    have h : (marks com a.1 w).head? = some (some (!a.2)) := t.2 ⟨v, k⟩
    have e := marks_swap I (pull_swap (free_indep I) k) g
    simp only [feed, if_pos h, push_some k]
    by_cases x : a.1 = g
    · rw [if_pos x, e]; simp only [marks, inv, if_pos x]; rfl
    · by_cases c : com g a.1
      · rw [if_neg x, if_pos c, e]; simp only [marks, inv, if_neg x, if_pos c]
      · rw [if_neg x, if_neg c, e]; simp only [marks, inv, if_neg x, if_neg c]; rfl

/-- The stacks are the marks of the unwound play. -/
theorem pile_eq (I : Indep com) : ∀ w : List (G × Bool),
    pile com w = fun g => marks com g (unwind com w)
  | [] => rfl
  | a :: w => by
    show feed com a (pile com w) = _
    rw [pile_eq I w, feed_push I a (unwind com w)]; rfl

/-- **Two plays are of the same kind exactly when they leave the same stacks.** -/
theorem same_pile (I : Indep com) {u v : List (G × Bool)} :
    Same com u v ↔ pile com u = pile com v := by
  rw [same_iff I, marks_iff I, pile_eq I, pile_eq I]
  exact ⟨fun h => funext h, fun h g => congrFun h g⟩

/-- A play can be shrunk to nothing exactly when it leaves every stack empty. -/
theorem empty_pile (I : Indep com) {w : List (G × Bool)} :
    Same com w [] ↔ ∀ g, pile com w g = [] := by
  rw [same_pile I]
  exact ⟨fun h g => by rw [h]; rfl, fun h => funext h⟩

/-- The number of letters that `pull` reads. -/
def reading {α : Type} (ind : α → α → Prop) [DecidableRel ind] [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | b :: w => if b = a then 1 else if ind a b then reading ind a w + 1 else 1

/-- The number of letters that `unwind` reads in all. -/
def work (com : G → G → Prop) [DecidableRel com] [DecidableEq G] : List (G × Bool) → Nat
  | [] => 0
  | a :: w => work com w + reading (free com) (inv a) (unwind com w)

theorem reading_le {α : Type} {ind : α → α → Prop} [DecidableRel ind] [DecidableEq α] (a : α) :
    ∀ w : List α, reading ind a w ≤ w.length
  | [] => Nat.le_refl _
  | b :: w => by
    have := reading_le (ind := ind) a w
    simp only [reading, List.length_cons]
    split
    · omega
    · split <;> omega

/-- **Cost.** A play of `L` steps is unwound with at most `L (L - 1) / 2` comparisons. -/
theorem work_le (I : Indep com) : ∀ w : List (G × Bool),
    2 * work com w ≤ w.length * (w.length - 1)
  | [] => Nat.le_refl _
  | a :: w => by
    have h := work_le I w
    have k := reading_le (ind := free com) (inv a) (unwind com w)
    have l := unwind_le I w
    simp only [work, List.length_cons, Nat.add_sub_cancel]
    have e : (w.length + 1) * w.length = w.length * (w.length - 1) + 2 * w.length := by
      cases w.length with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n, ← Nat.add_mul, Nat.mul_comm]
    omega

end Stacks

/-! ## Counting patterns

A pattern is a list of places. The count of a pattern in a play adds up all ways to find it among
the steps, up to exchanges, each with the product of the directions as its sign. Patterns in which
a place can reach itself are left out. These counts do not change under deformation, and together
they decide the kind. The lowest count that is not zero shows that a play cannot be undone by
repeating it or by sliding its start around. -/

section Counts

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

/-- No place of the pattern can reach an equal one further on. -/
abbrev Plain (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (t : List G) : Prop :=
  Clear com id t

/-- The signed count of the pattern `t` in a list of weighted places. The weight `e` stands for
`e` steps across the same place. -/
def count (com : G → G → Prop) [DecidableRel com] [DecidableEq G] : List (G × Int) → List G → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | (g, e) :: w, t => count com w t +
      match pull com g t with
      | some t' => e * count com w t'
      | none => 0

theorem count_some {g : G} {e : Int} {w : List (G × Int)} {t t' : List G}
    (h : pull com g t = some t') :
    count com ((g, e) :: w) t = count com w t + e * count com w t' := by
  simp only [count, h]

theorem count_none {g : G} {e : Int} {w : List (G × Int)} {t : List G}
    (h : pull com g t = none) : count com ((g, e) :: w) t = count com w t := by
  simp only [count, h, Int.add_zero]

theorem count_empty : ∀ w : List (G × Int), count com w [] = 1
  | [] => rfl
  | (g, e) :: w => by
    rw [count_none (show pull com g [] = none from rfl)]; exact count_empty w

theorem count_nil {t : List G} (h : t ≠ []) : count com [] t = 0 := by
  cases t with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem Plain.pull (I : Indep com) {g : G} {t t' : List G} (h : Plain com t)
    (k : pull com g t = some t') : Plain com t' ∧ Unwind.pull com g t' = none := by
  have := Clear.swap I (σ := id) id (pull_swap I k) h
  exact ⟨this.2, this.1⟩

theorem count_congr (I : Indep com) : ∀ (w : List (G × Int)) {t t' : List G}, Swap com t t' →
    count com w t = count com w t'
  | [], t, t', h => by
    have := h.length
    cases t <;> cases t' <;> simp_all [count]
  | (g, e) :: w, t, t', h => by
    cases k : pull com g t with
    | none =>
      rw [count_none k, count_none (pull_none I h k)]
      exact count_congr I w h
    | some u =>
      obtain ⟨u', k', l⟩ := pull_some I h k
      rw [count_some k, count_some k', count_congr I w h, count_congr I w l]

theorem count_head {g : G} {e : Int} {u v : List (G × Int)} (t : List G)
    (h : count com u t = count com v t)
    (k : ∀ t', pull com g t = some t' → count com u t' = count com v t') :
    count com ((g, e) :: u) t = count com ((g, e) :: v) t := by
  cases l : pull com g t with
  | none => rw [count_none l, count_none l, h]
  | some t' => rw [count_some l, count_some l, h, k t' l]

/-- Steps across the same place add up. -/
theorem count_merge (I : Indep com) {g : G} {e f : Int} {w : List (G × Int)} {t : List G}
    (h : Plain com t) :
    count com ((g, e) :: (g, f) :: w) t = count com ((g, e + f) :: w) t := by
  cases l : pull com g t with
  | none => rw [count_none l, count_none l, count_none l]
  | some t' =>
    rw [count_some l, count_some l, count_some l, count_none (h.pull I l).2, Int.add_mul,
      Int.add_assoc, Int.add_comm (f * _)]

theorem count_zero {g : G} {w : List (G × Int)} {t : List G} :
    count com ((g, 0) :: w) t = count com w t := by
  cases l : pull com g t with
  | none => rw [count_none l]
  | some t' => rw [count_some l, Int.zero_mul, Int.add_zero]

theorem pull_past (I : Indep com) {g h : G} (c : com g h) {t u : List G}
    (k : pull com h t = some u) (n : pull com g t = none) : pull com g u = none := by
  have := pull_none I (pull_swap I k) n
  rw [pull_pass u (I.ne c) c] at this
  cases e : pull com g u with
  | none => rfl
  | some x => rw [e] at this; cases this

theorem count_swap (I : Indep com) {g h : G} {e f : Int} (c : com g h) (w : List (G × Int))
    (t : List G) :
    count com ((g, e) :: (h, f) :: w) t = count com ((h, f) :: (g, e) :: w) t := by
  have c' := I.symm c
  cases k : pull com g t with
  | none =>
    rw [count_none k]
    cases l : pull com h t with
    | none => rw [count_none l, count_none l, count_none k]
    | some u => rw [count_some l, count_some l, count_none k, count_none (pull_past I c l k)]
  | some v =>
    rw [count_some k]
    cases l : pull com h t with
    | none =>
      rw [count_none l, count_none l, count_some k, count_none (pull_past I c' k l)]
    | some u =>
      obtain ⟨x, h1, h2⟩ := pull_some I (pull_swap I k) l
      rw [pull_pass v (I.ne c') c'] at h1
      cases m : pull com h v with
      | none => rw [m] at h1; cases h1
      | some y =>
        rw [m] at h1
        cases h1
        obtain ⟨z, h3, h4⟩ := pull_some I (h2.symm I) (pull_same g y)
        rw [count_some l, count_some m, count_some l, count_some k, count_some h3,
          count_congr I w h4]
        simp only [Int.mul_add, ← Int.mul_assoc, Int.mul_comm f e]
        omega

/-- The weight of a single step. -/
def unit (a : G × Bool) : G × Int := (a.1, if a.2 then 1 else -1)

/-- The counts of a play. -/
def reads (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (w : List (G × Bool))
    (t : List G) : Int := count com (w.map unit) t

theorem reads_cons (a : G × Bool) (w : List (G × Bool)) (t : List G) :
    reads com (a :: w) t = count com ((a.1, (unit a).2) :: w.map unit) t := rfl

/-- **Counts belong to the kind.** -/
theorem Same.reads (I : Indep com) {u v : List (G × Bool)} (h : Same com u v) :
    ∀ {t : List G}, Plain com t → reads com u t = reads com v t := by
  induction h with
  | refl w => exact fun _ => rfl
  | symm _ ih => exact fun p => (ih p).symm
  | trans _ _ h k => exact fun p => (h p).trans (k p)
  | head a _ ih => exact fun {t} p => count_head t (ih p) fun t' k => ih (p.pull I k).1
  | swap w h => exact fun {t} _ => count_swap I h _ t
  | cancel a w =>
    intro t p
    have z : (unit a).2 + (unit (inv a)).2 = 0 := by
      obtain ⟨g, x⟩ := a
      cases x <;> rfl
    have m := count_merge I (e := (unit a).2) (f := (unit (inv a)).2) (w := w.map unit)
      (g := a.1) p
    rw [z, count_zero] at m
    exact m

end Counts

/-! ### Counts of two plays in a row -/

section Splits

variable {G : Type} {com : G → G → Prop} [DecidableRel com]

/-- Add up `F` over all ways to split a pattern into a first and a second part. -/
def split (com : G → G → Prop) [DecidableRel com] : List G → (List G → List G → Int) → Int
  | [], F => F [] []
  | h :: t, F => split com t (fun x y => F (h :: x) y) +
      split com t (fun x y => if ∀ b, b ∈ x → com h b then F x (h :: y) else 0)

theorem add_eq {a b c d : Int} (h : a = c) (k : b = d) : a + b = c + d := by rw [h, k]

theorem add_four (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by omega

theorem split_congr : ∀ (t : List G) {F F' : List G → List G → Int},
    (∀ x y, Swap com t (x ++ y) → F x y = F' x y) → split com t F = split com t F'
  | [], _, _, h => h [] [] (.refl _)
  | a :: t, F, F', h => by
    refine add_eq (split_congr t fun x y k => h (a :: x) y (.head a k))
      (split_congr t fun x y k => ?_)
    by_cases c : ∀ b, b ∈ x → com a b
    · simp only [if_pos c]; exact h _ _ ((Swap.head a k).trans (.through x y c))
    · simp only [if_neg c]

theorem split_zero : ∀ t : List G, split com t (fun _ _ => 0) = 0
  | [] => rfl
  | a :: t => by
    unfold split
    simp only [ite_self, split_zero t, Int.add_zero]

theorem split_none (t : List G) {F : List G → List G → Int}
    (h : ∀ x y, Swap com t (x ++ y) → F x y = 0) : split com t F = 0 :=
  (split_congr t h).trans (split_zero t)

theorem split_add : ∀ (t : List G) (F F' : List G → List G → Int),
    split com t (fun x y => F x y + F' x y) = split com t F + split com t F'
  | [], _, _ => rfl
  | a :: t, F, F' => by
    have e : (fun x y => if ∀ b, b ∈ x → com a b then F x (a :: y) + F' x (a :: y) else 0) =
        fun x y => (if ∀ b, b ∈ x → com a b then F x (a :: y) else 0) +
          if ∀ b, b ∈ x → com a b then F' x (a :: y) else 0 := by
      funext x y
      by_cases c : ∀ b, b ∈ x → com a b
      · simp only [if_pos c]
      · simp only [if_neg c, Int.add_zero]
    exact (add_eq (split_add t (fun x y => F (a :: x) y) fun x y => F' (a :: x) y)
      ((congrArg (split com t) e).trans (split_add t _ _))).trans (add_four _ _ _ _)

theorem split_mul (e : Int) : ∀ (t : List G) (F : List G → List G → Int),
    split com t (fun x y => e * F x y) = e * split com t F
  | [], _ => rfl
  | a :: t, F => by
    have h : (fun x y => if ∀ b, b ∈ x → com a b then e * F x (a :: y) else 0) =
        fun x y => e * if ∀ b, b ∈ x → com a b then F x (a :: y) else 0 := by
      funext x y
      by_cases c : ∀ b, b ∈ x → com a b
      · simp only [if_pos c]
      · simp only [if_neg c, Int.mul_zero]
    exact (add_eq (split_mul e t fun x y => F (a :: x) y)
      ((congrArg (split com t) h).trans (split_mul e t _))).trans (Int.mul_add _ _ _).symm

/-- If two summands agree whenever the second part is not empty, the sums differ in one term. -/
theorem split_left : ∀ (t : List G) {F F' : List G → List G → Int},
    (∀ x y, y ≠ [] → Swap com t (x ++ y) → F x y = F' x y) →
    split com t F - split com t F' = F t [] - F' t []
  | [], _, _, _ => rfl
  | a :: t, F, F', h => by
    have h1 := split_left t (F := fun x y => F (a :: x) y) (F' := fun x y => F' (a :: x) y)
      fun x y n k => h (a :: x) y n (.head a k)
    have h2 : split com t (fun x y => if ∀ b, b ∈ x → com a b then F x (a :: y) else 0) =
        split com t (fun x y => if ∀ b, b ∈ x → com a b then F' x (a :: y) else 0) :=
      split_congr t fun x y k => by
        by_cases c : ∀ b, b ∈ x → com a b
        · simp only [if_pos c]
          exact h _ _ (List.cons_ne_nil _ _) ((Swap.head a k).trans (.through x y c))
        · simp only [if_neg c]
    show split com t _ + split com t _ - (split com t _ + split com t _) = _
    have r : ∀ a b c : Int, a + c - (b + c) = a - b := by intros; omega
    rw [h2, r]
    exact h1

theorem split_right : ∀ (t : List G) {F F' : List G → List G → Int},
    (∀ x y, x ≠ [] → Swap com t (x ++ y) → F x y = F' x y) →
    split com t F - split com t F' = F [] t - F' [] t
  | [], _, _, _ => rfl
  | a :: t, F, F', h => by
    have h1 : split com t (fun x y => F (a :: x) y) = split com t (fun x y => F' (a :: x) y) :=
      split_congr t fun x y k => h (a :: x) y (List.cons_ne_nil _ _) (.head a k)
    have h2 := split_right t
      (F := fun x y => if ∀ b, b ∈ x → com a b then F x (a :: y) else 0)
      (F' := fun x y => if ∀ b, b ∈ x → com a b then F' x (a :: y) else 0)
      fun x y n k => by
        by_cases c : ∀ b, b ∈ x → com a b
        · simp only [if_pos c]
          exact h _ _ n ((Swap.head a k).trans (.through x y c))
        · simp only [if_neg c]
    have none : ∀ b, b ∈ ([] : List G) → com a b := fun b k => absurd k (List.not_mem_nil b)
    simp only [if_pos none] at h2
    show split com t _ + split com t _ - (split com t _ + split com t _) = _
    have r : ∀ a b c : Int, c + a - (c + b) = a - b := by intros; omega
    rw [h1, r]
    exact h2

/-- If two summands agree whenever both parts are not empty, the sums differ in two terms. -/
theorem split_ends {t : List G} (ne : t ≠ []) {F F' : List G → List G → Int}
    (h : ∀ x y, x ≠ [] → y ≠ [] → Swap com t (x ++ y) → F x y = F' x y) :
    split com t F - split com t F' = (F t [] - F' t []) + (F [] t - F' [] t) := by
  cases t with
  | nil => exact absurd rfl ne
  | cons a t =>
    have h1 := split_left t (F := fun x y => F (a :: x) y) (F' := fun x y => F' (a :: x) y)
      fun x y n k => h (a :: x) y (List.cons_ne_nil _ _) n (.head a k)
    have h2 := split_right t
      (F := fun x y => if ∀ b, b ∈ x → com a b then F x (a :: y) else 0)
      (F' := fun x y => if ∀ b, b ∈ x → com a b then F' x (a :: y) else 0)
      fun x y n k => by
        by_cases c : ∀ b, b ∈ x → com a b
        · simp only [if_pos c]
          exact h _ _ n (List.cons_ne_nil _ _) ((Swap.head a k).trans (.through x y c))
        · simp only [if_neg c]
    have none : ∀ b, b ∈ ([] : List G) → com a b := fun b k => absurd k (List.not_mem_nil b)
    simp only [if_pos none] at h2
    have four : ∀ a b c d : Int, a + b - (c + d) = (a - c) + (b - d) := by intros; omega
    exact (four _ _ _ _).trans (add_eq h1 h2)

end Splits

section Products

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

/-- Pulling a place out of the first part of every splitting is the same as splitting the pattern
without it. -/
theorem split_pull (I : Indep com) (g : G) : ∀ (t : List G) (F : List G → List G → Int),
    split com t (fun x y => match pull com g x with | some x' => F x' y | none => 0) =
      match pull com g t with | some t' => split com t' F | none => 0
  | [], _ => rfl
  | a :: t, F => by
    by_cases e : a = g
    · subst e
      have h1 : split com t (fun x y => match pull com a (a :: x) with
          | some x' => F x' y | none => 0) = split com t F :=
        split_congr t fun x y _ => by rw [pull_same]
      have h2 : split com t (fun x y => if ∀ b, b ∈ x → com a b then
          (match pull com a x with | some x' => F x' (a :: y) | none => 0) else 0) = 0 := by
        refine split_none t fun x y _ => ?_
        by_cases c : ∀ b, b ∈ x → com a b
        · rw [if_pos c]
          cases k : pull com a x with
          | none => rfl
          | some x' => exact absurd (c a (pull_mem I k)) (I.irrefl a)
        · rw [if_neg c]
      rw [pull_same]
      exact (add_eq h1 h2).trans (Int.add_zero _)
    · by_cases c : com g a
      · have h1 : split com t (fun x y => match pull com g (a :: x) with
            | some x' => F x' y | none => 0) =
            match pull com g t with
            | some t' => split com t' (fun x y => F (a :: x) y) | none => 0 := by
          rw [← split_pull I g t fun x y => F (a :: x) y]
          refine split_congr t fun x y _ => ?_
          rw [pull_pass x e c]
          cases pull com g x <;> rfl
        have h2 : split com t (fun x y => if ∀ b, b ∈ x → com a b then
            (match pull com g x with | some x' => F x' (a :: y) | none => 0) else 0) =
            match pull com g t with
            | some t' => split com t' (fun x y =>
                if ∀ b, b ∈ x → com a b then F x (a :: y) else 0)
            | none => 0 := by
          rw [← split_pull I g t fun x y => if ∀ b, b ∈ x → com a b then F x (a :: y) else 0]
          refine split_congr t fun x y _ => ?_
          cases k : pull com g x with
          | none => simp only [ite_self]
          | some x' =>
            have m := (pull_swap I k).mem
            by_cases d : ∀ b, b ∈ x → com a b
            · have d' : ∀ b, b ∈ x' → com a b := fun b l =>
                d b ((m b).2 (List.mem_cons_of_mem _ l))
              simp only [if_pos d, if_pos d']
            · have d' : ¬ ∀ b, b ∈ x' → com a b := fun d' => d fun b l => by
                rcases List.mem_cons.1 ((m b).1 l) with l | l
                · subst l; exact I.symm c
                · exact d' b l
              simp only [if_neg d, if_neg d']
        refine (add_eq h1 h2).trans ?_
        rw [pull_pass t e c]
        cases pull com g t with
        | none => rfl
        | some t' => rfl
      · have h1 : split com t (fun x y => match pull com g (a :: x) with
            | some x' => F x' y | none => 0) = 0 :=
          split_none t fun x y _ => by rw [pull_stop x e c]
        have h2 : split com t (fun x y => if ∀ b, b ∈ x → com a b then
            (match pull com g x with | some x' => F x' (a :: y) | none => 0) else 0) = 0 := by
          refine split_none t fun x y _ => ?_
          by_cases d : ∀ b, b ∈ x → com a b
          · rw [if_pos d]
            cases k : pull com g x with
            | none => rfl
            | some x' => exact absurd (I.symm (d g (pull_mem I k))) c
          · rw [if_neg d]
        rw [pull_stop t e c]
        exact (add_eq h1 h2).trans (Int.add_zero _)

/-- Only the empty first part counts when the first play is empty. -/
theorem split_unit : ∀ (t : List G) (F : List G → Int),
    split com t (fun x y => count com [] x * F y) = F t
  | [], F => by
    show 1 * F [] = F []
    rw [Int.one_mul]
  | a :: t, F => by
    have h1 : split com t (fun x y => count com [] (a :: x) * F y) = 0 :=
      split_none t fun x y _ => by
        show 0 * F y = 0
        rw [Int.zero_mul]
    have h2 : split com t (fun x y => if ∀ b, b ∈ x → com a b then
        count com [] x * F (a :: y) else 0) = F (a :: t) := by
      refine Eq.trans ?_ (split_unit t fun y => F (a :: y))
      refine split_congr t fun x y _ => ?_
      cases x with
      | nil =>
        have none : ∀ b, b ∈ ([] : List G) → com a b := fun b k =>
          absurd k (List.not_mem_nil b)
        simp only [if_pos none]
      | cons b x =>
        show (if _ then 0 * F (a :: y) else 0) = 0 * F (a :: y)
        rw [Int.zero_mul, ite_self]
    exact (add_eq h1 h2).trans (Int.zero_add _)

/-- **Counts of two plays in a row.** -/
theorem count_append (I : Indep com) (v : List (G × Int)) : ∀ (u : List (G × Int)) (t : List G),
    count com (u ++ v) t = split com t fun x y => count com u x * count com v y
  | [], t => (split_unit t (count com v)).symm
  | (g, e) :: u, t => by
    have h : split com t (fun x y => count com ((g, e) :: u) x * count com v y) =
        split com t (fun x y => count com u x * count com v y) +
        split com t (fun x y => match pull com g x with
          | some x' => e * (count com u x' * count com v y) | none => 0) := by
      rw [← split_add]
      refine split_congr t fun x y _ => ?_
      cases k : pull com g x with
      | none => simp only [count_none k, Int.add_zero]
      | some x' => simp only [count_some k, Int.add_mul, Int.mul_assoc]
    rw [h, split_pull I g t fun x y => e * (count com u x * count com v y), List.cons_append]
    cases k : pull com g t with
    | none => rw [count_none k, count_append I v u t, Int.add_zero]
    | some t' =>
      rw [count_some k, count_append I v u t, count_append I v u t']
      simp only [split_mul]

/-- **The first difference adds up.** Let two pairs of plays agree on all patterns shorter than
`t`. Then the difference at `t` of the joined plays is the sum of the two differences. -/
theorem count_first (I : Indep com) {u u' v v' : List (G × Int)} {t : List G} (p : Plain com t)
    (ne : t ≠ [])
    (hu : ∀ x, Plain com x → x.length < t.length → count com u x = count com u' x)
    (hv : ∀ x, Plain com x → x.length < t.length → count com v x = count com v' x) :
    count com (u ++ v) t - count com (u' ++ v') t =
      (count com u t - count com u' t) + (count com v t - count com v' t) := by
  rw [count_append I, count_append I]
  have h := split_ends (com := com) ne (F := fun x y => count com u x * count com v y)
    (F' := fun x y => count com u' x * count com v' y) fun x y nx ny k => by
      have q := Clear.swap I (σ := id) id k p
      have l := k.length
      rw [List.length_append] at l
      have lx : 0 < x.length := List.length_pos.2 nx
      have ly : 0 < y.length := List.length_pos.2 ny
      show count com u x * count com v y = count com u' x * count com v' y
      rw [hu x q.left (by omega), hv y q.right (by omega)]
  simp only [count_empty, Int.mul_one, Int.one_mul] at h
  exact h

end Products

/-! ### The counts decide -/

section Faithful

variable {G : Type} {com : G → G → Prop}

/-- The steps that a weighted place stands for. -/
def run (x : G × Int) : List (G × Bool) := List.replicate x.2.natAbs (x.1, decide (0 < x.2))

/-- Write a list of weighted places as a list of steps. -/
def spell : List (G × Int) → List (G × Bool)
  | [] => []
  | x :: r => run x ++ spell r

theorem run_step (a : G × Bool) (e : Int) (z : List (G × Bool)) :
    Same com (a :: (run (a.1, e) ++ z)) (run (a.1, (unit a).2 + e) ++ z) := by
  obtain ⟨g, s⟩ := a
  have pos : ∀ f : Int, 0 < f → run (g, f) = List.replicate f.natAbs (g, true) := fun f h => by
    simp only [run, decide_eq_true h]
  have neg : ∀ f : Int, f ≤ 0 → run (g, f) = List.replicate f.natAbs (g, false) := fun f h => by
    simp only [run, decide_eq_false (Int.not_lt.2 h)]
  cases s
  · show Same com ((g, false) :: (run (g, e) ++ z)) (run (g, -1 + e) ++ z)
    by_cases h : 0 < e
    · have n : e.natAbs = (-1 + e).natAbs + 1 := by omega
      rw [pos e h, n, List.replicate_succ]
      have c := Same.cancel (com := com) (g, false)
        (List.replicate (-1 + e).natAbs (g, true) ++ z)
      refine c.trans ?_
      by_cases k : 0 < -1 + e
      · rw [pos _ k]; exact .refl _
      · have k0 : (-1 + e).natAbs = 0 := by omega
        rw [neg _ (by omega), k0]; exact .refl _
    · have n : (-1 + e).natAbs = e.natAbs + 1 := by omega
      rw [neg e (by omega), neg _ (by omega), n, List.replicate_succ]
      exact .refl _
  · show Same com ((g, true) :: (run (g, e) ++ z)) (run (g, 1 + e) ++ z)
    by_cases h : 0 ≤ e
    · have n : (1 + e).natAbs = e.natAbs + 1 := by omega
      rw [pos (1 + e) (by omega), n, List.replicate_succ]
      by_cases k : 0 < e
      · rw [pos e k]; exact .refl _
      · have k0 : e.natAbs = 0 := by omega
        rw [neg e (by omega), k0]; exact .refl _
    · have n : e.natAbs = (1 + e).natAbs + 1 := by omega
      rw [neg e (by omega), neg _ (by omega), n, List.replicate_succ]
      exact Same.cancel (com := com) (g, true) _

theorem Swap.blocks {α : Type} {ind : α → α → Prop} {y z : List α} : ∀ {x : List α},
    (∀ a, a ∈ x → ∀ b, b ∈ y → ind a b) → Swap ind (x ++ (y ++ z)) (y ++ (x ++ z))
  | [], _ => .refl _
  | a :: x, h =>
    .trans (.head a (Swap.blocks (x := x) fun c k => h c (List.mem_cons_of_mem _ k)))
      (.through y _ (h a (List.mem_cons_self _ _)))

/-- Weighted places are independent when the places are. -/
def apart (com : G → G → Prop) (x y : G × Int) : Prop := com x.1 y.1

theorem apart_indep (I : Indep com) : Indep (apart com) :=
  ⟨fun h => I.symm h, fun x => I.irrefl x.1⟩

theorem spell_swap {r r' : List (G × Int)} (h : Swap (apart com) r r') :
    Swap (free com) (spell r) (spell r') := by
  induction h with
  | refl _ => exact .refl _
  | head x _ ih => exact ih.append_left _
  | @swap x y w h =>
    refine Swap.blocks fun a k b l => ?_
    rw [List.eq_of_mem_replicate k, List.eq_of_mem_replicate l]
    exact h
  | trans _ _ h k => exact h.trans k

theorem places_swap {r r' : List (G × Int)} (h : Swap (apart com) r r') :
    Swap com (r.map Prod.fst) (r'.map Prod.fst) := by
  induction h with
  | refl _ => exact .refl _
  | head x _ ih => exact .head _ ih
  | swap w h => exact .swap _ h
  | trans _ _ h k => exact h.trans k

variable [DecidableRel com] [DecidableEq G]

theorem count_spread (I : Indep com) {r r' : List (G × Int)} (h : Swap (apart com) r r') :
    ∀ t, count com r t = count com r' t := by
  induction h with
  | refl _ => exact fun _ => rfl
  | head x _ ih => exact fun t => count_head t (ih t) fun t' _ => ih t'
  | swap w h => exact fun t => count_swap I h w t
  | trans _ _ h k => exact fun t => (h t).trans (k t)

/-- A place that can be pulled out of the pattern comes with its weight. -/
theorem find_weight (I : Indep com) {g : G} : ∀ {r : List (G × Int)} {t : List G},
    pull com g (r.map Prod.fst) = some t →
      ∃ e r', Swap (apart com) r ((g, e) :: r') ∧ r'.map Prod.fst = t
  | [], _, h => by cases h
  | (b, f) :: r, t, h => by
    rw [List.map_cons] at h
    by_cases e : b = g
    · subst e
      rw [pull_same] at h
      cases h
      exact ⟨f, r, .refl _, rfl⟩
    · by_cases c : com g b
      · rw [pull_pass _ e c] at h
        cases k : pull com g (r.map Prod.fst) with
        | none => rw [k] at h; cases h
        | some u =>
          rw [k] at h
          cases h
          obtain ⟨d, r', h1, h2⟩ := find_weight I k
          exact ⟨d, (b, f) :: r', (Swap.head _ h1).trans (.swap r' (I.symm c)), by
            rw [List.map_cons, h2]⟩
      · rw [pull_stop _ e c] at h; cases h

/-- Every play is of the same kind as a list of runs in which no place can reach itself. -/
theorem runs (I : Indep com) : ∀ w : List (G × Bool), ∃ r : List (G × Int),
    (∀ x, x ∈ r → x.2 ≠ 0) ∧ Plain com (r.map Prod.fst) ∧
    (∀ t, Plain com t → reads com w t = count com r t) ∧ Same com w (spell r)
  | [] => ⟨[], fun _ h => absurd h (List.not_mem_nil _), trivial, fun _ _ => rfl, .refl _⟩
  | a :: w => by
    obtain ⟨r, h1, h2, h3, h4⟩ := runs I w
    have up : ∀ t, Plain com t →
        reads com (a :: w) t = count com ((a.1, (unit a).2) :: r) t := fun t p =>
      count_head t (h3 t p) fun t' k => h3 t' (p.pull I k).1
    have unit_ne : (unit a).2 ≠ 0 := by
      obtain ⟨g, s⟩ := a
      cases s <;> simp [unit]
    cases k : pull com a.1 (r.map Prod.fst) with
    | none =>
      refine ⟨(a.1, (unit a).2) :: r, ?_, ⟨k, h2⟩, up, ?_⟩
      · intro x m
        rcases List.mem_cons.1 m with m | m
        · subst m; exact unit_ne
        · exact h1 x m
      · have s := run_step (com := com) a 0 (spell r)
        rw [Int.add_zero] at s
        exact (Same.head a h4).trans s
    | some u =>
      obtain ⟨e, r', k1, _⟩ := find_weight I k
      have q : Plain com (a.1 :: r'.map Prod.fst) := Clear.swap I (σ := id) id (places_swap k1) h2
      have s : Same com (a :: w) (run (a.1, (unit a).2 + e) ++ spell r') :=
        (Same.head a (h4.trans (spell_swap k1).same)).trans (run_step a e (spell r'))
      have c : ∀ t, Plain com t →
          reads com (a :: w) t = count com ((a.1, (unit a).2 + e) :: r') t := fun t p => by
        rw [up t p, ← count_merge I p]
        exact count_head t (count_spread I k1 t) fun t' _ => count_spread I k1 t'
      have m' : ∀ x, x ∈ r' → x.2 ≠ 0 := fun x l =>
        h1 x ((k1.mem x).2 (List.mem_cons_of_mem _ l))
      by_cases z : (unit a).2 + e = 0
      · rw [z] at s
        refine ⟨r', m', q.2, fun t p => ?_, s⟩
        rw [c t p, z, count_zero]
      · refine ⟨(a.1, (unit a).2 + e) :: r', ?_, q, c, s⟩
        intro x m
        rcases List.mem_cons.1 m with m | m
        · subst m; exact z
        · exact m' x m

/-- A pattern longer than the play does not occur. -/
theorem count_long (I : Indep com) : ∀ (r : List (G × Int)) (t : List G), r.length < t.length →
    count com r t = 0
  | [], t, h => count_nil fun e => by rw [e] at h; exact absurd h (Nat.lt_irrefl _)
  | (g, e) :: r, t, h => by
    rw [List.length_cons] at h
    cases k : pull com g t with
    | none => rw [count_none k, count_long I r t (by omega)]
    | some u =>
      have := pull_length I k
      rw [count_some k, count_long I r t (by omega), count_long I r u (by omega), Int.mul_zero]
      rfl

/-- The longest pattern is counted by the product of the weights. -/
theorem count_top (I : Indep com) : ∀ r : List (G × Int), (∀ x, x ∈ r → x.2 ≠ 0) →
    count com r (r.map Prod.fst) ≠ 0
  | [], _ => by rw [List.map_nil, count_empty]; decide
  | (g, e) :: r, h => by
    have ih := count_top I r fun x m => h x (List.mem_cons_of_mem _ m)
    rw [List.map_cons, count_some (pull_same g _), count_long I r _ (by simp), Int.zero_add]
    exact fun z => (Int.mul_eq_zero.1 z).elim (h (g, e) (List.mem_cons_self _ _)) ih

/-- A play without any pattern can be shrunk to nothing. -/
theorem no_patterns (I : Indep com) {w : List (G × Bool)}
    (h : ∀ t, Plain com t → t ≠ [] → reads com w t = 0) : Same com w [] := by
  obtain ⟨r, h1, h2, h3, h4⟩ := runs I w
  cases r with
  | nil => exact h4
  | cons x r =>
    have := h _ h2 (by simp)
    rw [h3 _ h2] at this
    exact absurd this (count_top I _ h1)

theorem reads_append (u v : List (G × Bool)) (t : List G) :
    reads com (u ++ v) t = count com (u.map unit ++ v.map unit) t := by
  rw [reads, List.map_append]

/-- **The pattern counts decide the kind.** -/
theorem counts_decide (I : Indep com) {u v : List (G × Bool)} :
    Same com u v ↔ ∀ t, Plain com t → reads com u t = reads com v t := by
  refine ⟨fun h _ p => h.reads I p, fun h => ?_⟩
  have z : Same com (u ++ back v) [] := by
    refine no_patterns I fun t p ne => ?_
    have e : reads com (u ++ back v) t = reads com (v ++ back v) t := by
      rw [reads_append, reads_append, count_append I, count_append I]
      refine split_congr t fun x y k => ?_
      have := h x (Clear.swap I (σ := id) id k p).left
      show count com (u.map unit) x * _ = count com (v.map unit) x * _
      rw [show count com (u.map unit) x = count com (v.map unit) x from this]
    rw [e, (same_back v).reads I p]
    exact count_nil ne
  have h1 : Same com ((u ++ back v) ++ v) u := by
    rw [List.append_assoc]
    have := (back_same (com := com) v).append_left u
    rwa [List.append_nil] at this
  exact h1.symm.trans (z.append_right v)

/-! ### Repeating a play and sliding its start -/

/-- The play `w` made `n` times in a row. -/
def again : Nat → List (G × Bool) → List (G × Bool)
  | 0, _ => []
  | n + 1, w => w ++ again n w

/-- No pattern shorter than `t` is counted in `w`. -/
def Low (com : G → G → Prop) [DecidableRel com] [DecidableEq G] (w : List (G × Bool))
    (t : List G) : Prop :=
  ∀ x, Plain com x → x ≠ [] → x.length < t.length → reads com w x = 0

theorem Low.agree {w : List (G × Bool)} {t : List G} (h : Low com w t) (x : List G)
    (p : Plain com x) (l : x.length < t.length) :
    count com (w.map unit) x = count com [] x := by
  by_cases e : x = []
  · subst e; rw [count_empty, count_empty]
  · rw [count_nil e]; exact h x p e l

theorem Low.left (I : Indep com) {w : List (G × Bool)} {t : List G} (h : Low com w t)
    (p : Plain com t) (ne : t ≠ []) (c : List (G × Bool)) :
    reads com (w ++ c) t = reads com w t + reads com c t := by
  have := count_first I (u := w.map unit) (u' := []) (v := c.map unit) (v' := c.map unit) p ne
    h.agree fun _ _ _ => rfl
  rw [reads_append, reads, reads]
  rw [count_nil ne, List.nil_append] at this
  omega

theorem Low.right (I : Indep com) {w : List (G × Bool)} {t : List G} (h : Low com w t)
    (p : Plain com t) (ne : t ≠ []) (c : List (G × Bool)) :
    reads com (c ++ w) t = reads com c t + reads com w t := by
  have := count_first I (u := c.map unit) (u' := c.map unit) (v := w.map unit) (v' := []) p ne
    (fun _ _ _ => rfl) h.agree
  rw [reads_append, reads, reads]
  rw [count_nil ne, List.append_nil] at this
  omega

theorem Low.shorter {w : List (G × Bool)} {t x : List G} (h : Low com w t)
    (l : x.length < t.length) : Low com w x :=
  fun y p ne m => h y p ne (Nat.lt_trans m l)

theorem Low.again (I : Indep com) {w : List (G × Bool)} {t : List G} (h : Low com w t)
    (p : Plain com t) (ne : t ≠ []) : ∀ n : Nat,
    reads com (again n w) t = n * reads com w t
  | 0 => by
    rw [show reads com (Unwind.again 0 w) t = 0 from count_nil ne]
    simp
  | n + 1 => by
    rw [Unwind.again, h.left I p ne, h.again I p ne n, Int.ofNat_succ, Int.add_mul, Int.one_mul,
      Int.add_comm]

theorem Low.back (I : Indep com) {w : List (G × Bool)} {t : List G} (h : Low com w t)
    (p : Plain com t) (ne : t ≠ []) : reads com (back w) t = - reads com w t := by
  have := h.left I p ne (Unwind.back w)
  rw [(same_back w).reads I p, show reads com [] t = 0 from count_nil ne] at this
  omega

theorem Low.of_back (I : Indep com) {w : List (G × Bool)} {t : List G} (h : Low com w t) :
    Low com (Unwind.back w) t := fun x p ne l => by
  rw [(h.shorter l).back I p ne, h x p ne l]; rfl

/-- A play whose patterns are all missing below each pattern is of the kind of no play. -/
theorem low_nil (I : Indep com) {w : List (G × Bool)}
    (h : ∀ t, Plain com t → t ≠ [] → Low com w t → reads com w t = 0) : Same com w [] := by
  have all : ∀ n (t : List G), t.length < n → Plain com t → t ≠ [] → reads com w t = 0 := by
    intro n
    induction n with
    | zero => exact fun t l => absurd l (Nat.not_lt_zero _)
    | succ n ih =>
      intro t l p ne
      exact h t p ne fun x q nx k => ih x (by omega) q nx
  exact no_patterns I fun t p ne => all _ t (Nat.lt_succ_self _) p ne

/-- **Sliding keeps the number of rounds.** If `m` rounds of `w` turn into `n` rounds of `w` when
the start is moved along `c`, then `m = n` or `w` can be shrunk to nothing. -/
theorem rounds (I : Indep com) {w c : List (G × Bool)} {m n : Nat} (ne : m ≠ n)
    (h : Same com (again m w ++ c) (c ++ again n w)) : Same com w [] := by
  refine low_nil I fun t p nt low => ?_
  have lows : ∀ k, Low com (again k w) t := fun k x q nx l => by
    rw [(low.shorter l).again I q nx k, low x q nx l, Int.mul_zero]
  have e := h.reads I p
  rw [(lows m).left I p nt, (lows n).right I p nt, low.again I p nt, low.again I p nt] at e
  have z : ((m : Int) - n) * reads com w t = 0 := by rw [Int.sub_mul]; omega
  rcases Int.mul_eq_zero.1 z with z | z
  · exact absurd (by omega) ne
  · exact z

/-- **No play slides into its reverse.** If `m` rounds of `w` turn into `n` rounds of the reverse
of `w` when the start is moved along `c`, and not both numbers are zero, then `w` can be shrunk to
nothing. -/
theorem no_flip (I : Indep com) {w c : List (G × Bool)} {m n : Nat} (pos : 0 < m + n)
    (h : Same com (again m w ++ c) (c ++ again n (back w))) : Same com w [] := by
  refine low_nil I fun t p nt low => ?_
  have lowb := low.of_back I
  have lows : Low com (again m w) t := fun x q nx l => by
    rw [(low.shorter l).again I q nx m, low x q nx l, Int.mul_zero]
  have lowsb : Low com (again n (back w)) t := fun x q nx l => by
    rw [(lowb.shorter l).again I q nx n, lowb x q nx l, Int.mul_zero]
  have e := h.reads I p
  rw [lows.left I p nt, lowsb.right I p nt, low.again I p nt, lowb.again I p nt,
    low.back I p nt] at e
  have z : ((m : Int) + n) * reads com w t = 0 := by
    rw [Int.add_mul]
    have := Int.mul_neg (n : Int) (reads com w t)
    omega
  rcases Int.mul_eq_zero.1 z with z | z
  · omega
  · exact z

/-- **Repeating.** A play that can be shrunk to nothing after `n` rounds can be shrunk at once. -/
theorem no_torsion (I : Indep com) {w : List (G × Bool)} {n : Nat} (pos : 0 < n)
    (h : Same com (again n w) []) : Same com w [] :=
  rounds I (c := []) (m := n) (n := 0) (by omega) (by
    rw [List.append_nil]; exact h)

/-- **Roots are unique.** If `n` rounds of `u` are of the kind of `n` rounds of `v`, then `u` is of
the kind of `v`. -/
theorem roots (I : Indep com) {u v : List (G × Bool)} {n : Nat} (pos : 0 < n)
    (h : Same com (again n u) (again n v)) : Same com u v := by
  refine (counts_decide I).2 ?_
  have all : ∀ m (t : List G), t.length < m → Plain com t → reads com u t = reads com v t := by
    intro m
    induction m with
    | zero => exact fun t l => absurd l (Nat.not_lt_zero _)
    | succ m ih =>
      intro t l p
      have low : ∀ x, Plain com x → x.length < t.length → reads com u x = reads com v x :=
        fun x q k => ih x (by omega) q
      have step : ∀ k : Nat, (∀ x, Plain com x → x.length < t.length →
          reads com (again k u) x = reads com (again k v) x) ∧
          (t ≠ [] → reads com (again k u) t - reads com (again k v) t =
            k * (reads com u t - reads com v t)) := by
        intro k
        induction k with
        | zero => exact ⟨fun _ _ _ => rfl, fun _ => by simp [again]⟩
        | succ k ihk =>
          have first : ∀ x, Plain com x → x ≠ [] → x.length ≤ t.length →
              reads com (again (k + 1) u) x - reads com (again (k + 1) v) x =
                (reads com u x - reads com v x) +
                (reads com (again k u) x - reads com (again k v) x) := fun x q nx le => by
            rw [again, again, reads_append, reads_append]
            exact count_first I q nx (fun y qy ly => low y qy (by omega))
              fun y qy ly => ihk.1 y qy (by omega)
          constructor
          · intro x q lx
            by_cases nx : x = []
            · subst nx; rw [reads, reads, count_empty, count_empty]
            · have := first x q nx (by omega)
              rw [low x q lx, ihk.1 x q lx] at this
              omega
          · intro nt
            rw [first t p nt (Nat.le_refl _), ihk.2 nt, Int.ofNat_succ, Int.add_mul, Int.one_mul,
              Int.add_comm]
      by_cases nt : t = []
      · subst nt; rw [reads, reads, count_empty, count_empty]
      · have e := (step n).2 nt
        rw [h.reads I p, Int.sub_self] at e
        rcases Int.mul_eq_zero.1 e.symm with z | z
        · omega
        · omega
  exact fun t p => all _ t (Nat.lt_succ_self _) p

end Faithful

/-! ## Closed plays of a machine -/

section Closed

variable {I V E : Type} {M : Machine I V E} {p q r : I → V} {a : Letter I E}
variable {u v w c : List (Letter I E)}

/-- Two closed plays, each with its first pose, that turn into each other when the play may be
deformed and its start may slide along the play. -/
inductive Machine.Around (M : Machine I V E) :
    (I → V) → List (Letter I E) → (I → V) → List (Letter I E) → Prop
  | deform {p u v} : M.Deform p u v → M.Around p u p v
  | turn {p q a w} : M.Legal p → M.Legal q → M.Step p a q → M.Around p (a :: w) q (w ++ [a])
  | symm {p u q v} : M.Around p u q v → M.Around q v p u
  | trans {p u q v r w} : M.Around p u q v → M.Around q v r w → M.Around p u r w

theorem Machine.Play.split : ∀ {u : List (Letter I E)} {p}, M.Play p (u ++ v) q →
    ∃ r, M.Play p u r ∧ M.Play r v q
  | [], _, h => ⟨_, .stop h.first, h⟩
  | _ :: _, _, h => by
    cases h with
    | move hp s h =>
      obtain ⟨r, h1, h2⟩ := Machine.Play.split h
      exact ⟨r, .move hp s h1, h2⟩

theorem Machine.Play.again (h : M.Play p w p) : ∀ n, M.Play p (again n w) p
  | 0 => .stop h.first
  | n + 1 => h.append (h.again n)

theorem Machine.Play.back (h : M.Play p w q) : M.Play q (back w) p := by
  induction h with
  | stop h => exact .stop h
  | move hp s k ih =>
    rw [back_cons]
    exact ih.append (.move k.first s.inv (.stop hp))

/-- Sliding the start keeps a play closed. -/
theorem Machine.Around.closed (h : M.Around p u q v) : M.Play p u p ↔ M.Play q v q := by
  induction h with
  | deform d => exact d.play _
  | @turn p q a w _ lq s =>
    constructor
    · intro k
      cases k with
      | move hp s' k =>
        rw [← s.unique s'] at k
        exact k.append (.move hp s (.stop lq))
    · intro k
      obtain ⟨r, k1, k2⟩ := k.split
      cases k2 with
      | move hr s' k2 =>
        cases k2
        rw [← s.inv.unique s'.inv] at k1 hr
        exact .move hr s k1
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

/-- The start slides along a legal play. -/
theorem Machine.Around.reach (h : M.Around p u q v) :
    (M.Legal p ↔ M.Legal q) ∧ (M.Legal p → ∃ c, M.Play p c q) := by
  induction h with
  | deform _ => exact ⟨Iff.rfl, fun l => ⟨[], .stop l⟩⟩
  | @turn _ _ a _ lp lq s => exact ⟨⟨fun _ => lq, fun _ => lp⟩, fun _ => ⟨[a], .move lp s (.stop lq)⟩⟩
  | symm _ ih =>
    refine ⟨ih.1.symm, fun l => ?_⟩
    obtain ⟨c, k⟩ := ih.2 (ih.1.2 l)
    exact ⟨_, k.back⟩
  | trans _ _ h k =>
    refine ⟨h.1.trans k.1, fun l => ?_⟩
    obtain ⟨c, k1⟩ := h.2 l
    obtain ⟨d, k2⟩ := k.2 (h.1.1 l)
    exact ⟨c ++ d, k1.append k2⟩

/-- **Sliding is as hard as reaching.** No play at `p` slides into no play at `q` exactly when some
play leads from `p` to `q`. -/
theorem rest_slides (l : M.Legal p) : M.Around p [] q [] ↔ ∃ c, M.Play p c q := by
  refine ⟨fun h => h.reach.2 l, ?_⟩
  rintro ⟨c, k⟩
  clear l
  induction k with
  | stop _ => exact .deform (.refl _ _)
  | @move p q r a w hp s k ih =>
    have hq := k.first
    have back : M.Deform q (inv a :: [a]) [] := by
      have := Machine.Deform.back (M := M) [] hp s.inv
      rwa [inv_inv] at this
    exact .trans (.deform (.symm (.back [] hq s)))
      (.trans (.turn hp hq s) (.trans (.deform back) ih))

variable [DecidableEq I]

/-- Sliding the start moves the whole play along some word. -/
theorem Machine.Around.slide (h : M.Around p u q v) : M.Play p u p →
    ∃ c, Same M.com (u ++ c) (c ++ v) := by
  induction h with
  | deform d => exact fun k => ⟨[], by rw [List.append_nil]; exact d.same k.first⟩
  | @turn _ _ a _ _ _ _ => exact fun _ => ⟨[a], .refl _⟩
  | @symm p u q v h ih =>
    intro k
    obtain ⟨c, e⟩ := ih (h.closed.2 k)
    refine ⟨Unwind.back c, ?_⟩
    have h1 : Same M.com (Unwind.back c ++ (u ++ c)) v := by
      have := (back_same (com := M.com) c).append_right v
      rw [List.append_assoc] at this
      exact (e.append_left _).trans this
    have h2 : Same M.com ((Unwind.back c ++ (u ++ c)) ++ Unwind.back c) (Unwind.back c ++ u) := by
      have := (same_back (com := M.com) c).append_left (Unwind.back c ++ u)
      rw [List.append_nil] at this
      simpa only [List.append_assoc] using this
    exact (h1.symm.append_right _).trans h2
  | @trans p u q v _ w h _ ih1 ih2 =>
    intro k
    obtain ⟨c, e⟩ := ih1 k
    obtain ⟨d, f⟩ := ih2 (h.closed.1 k)
    refine ⟨c ++ d, ?_⟩
    have h1 := e.append_right d
    have h2 := f.append_left c
    simp only [List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

theorem same_closed [DecidableEq E] [DecidableRel M.com] (h : M.Play p w p)
    (s : Same M.com w []) : M.Deform p w [] :=
  (deform_iff_same h (.stop h.first)).2 s

/-- **Stacks decide.** Two plays from one pose are of the same kind exactly when they leave the same
stacks of marks. -/
theorem stacks_kind [DecidableEq E] [DecidableRel M.com] (hu : M.Play p u q) (hv : M.Play p v r) :
    M.Deform p u v ↔ pile M.com u = pile M.com v :=
  (deform_iff_same hu hv).trans (same_pile (com_indep M))

/-- **Repeating never helps.** If `n` rounds of a closed play can be shrunk to nothing, one round
can be. -/
theorem repeat_shrinks [DecidableEq E] [DecidableRel M.com] (h : M.Play p w p) {n : Nat}
    (pos : 0 < n) (d : M.Deform p (again n w) []) : M.Deform p w [] :=
  same_closed h (no_torsion (com_indep M) pos (d.same h.first))

/-- **A closed play never slides into its own reverse,** unless it can be shrunk to nothing. The
same holds for `m` rounds of it and `n` rounds of its reverse. -/
theorem never_reverses [DecidableEq E] [DecidableRel M.com] (h : M.Play p w p) {m n : Nat}
    (pos : 0 < m + n) (d : M.Around p (again m w) p (again n (back w))) : M.Deform p w [] := by
  obtain ⟨c, e⟩ := d.slide (h.again m)
  exact same_closed h (no_flip (com_indep M) pos e)

/-- **The number of rounds is fixed.** If `m` rounds of a closed play slide into `n` rounds of it
with `m ≠ n`, it can be shrunk to nothing. -/
theorem rounds_fixed [DecidableEq E] [DecidableRel M.com] (h : M.Play p w p) {m n : Nat}
    (ne : m ≠ n) (d : M.Around p (again m w) p (again n w)) : M.Deform p w [] := by
  obtain ⟨c, e⟩ := d.slide (h.again m)
  exact same_closed h (rounds (com_indep M) ne e)

/-- **One root.** If `n` rounds of two closed plays from one pose are of the same kind, the two
plays are. -/
theorem one_root [DecidableEq E] [DecidableRel M.com] (hu : M.Play p u p) (hv : M.Play p v p)
    {n : Nat} (pos : 0 < n) (d : M.Deform p (again n u) (again n v)) : M.Deform p u v :=
  (deform_iff_same hu hv).2 (roots (com_indep M) pos (d.same hu.first))

/-- **Pattern counts decide.** Two plays from one pose are of the same kind exactly when all their
pattern counts agree. -/
theorem counts_kind [DecidableEq E] [DecidableRel M.com] (hu : M.Play p u q) (hv : M.Play p v r) :
    M.Deform p u v ↔ ∀ t, Plain M.com t → reads M.com u t = reads M.com v t :=
  (deform_iff_same hu hv).trans (counts_decide (com_indep M))

end Closed

/-! ## The worked example -/

section Example

/-- Two bars with the places 0, 1, 2 and one post that forbids only the pair `(x, x)`. -/
def post (x : Nat) : Machine Bool Nat Nat where
  low n := n
  high n := n + 1
  own _ y := y ≤ 2
  ok _ _ y z := ¬ (y = x ∧ z = x)

instance (x : Nat) : ∀ i j y z, Decidable ((post x).ok i j y z) := fun _ _ y z =>
  inferInstanceAs (Decidable (¬ (y = x ∧ z = x)))

/-- With the post at (2, 2) the play of the note unwinds to nothing. -/
example : unwind (post 2).com [((true, 0), true), ((false, 0), true), ((true, 1), true),
    ((true, 1), false), ((false, 1), true), ((true, 0), false), ((false, 1), false),
    ((false, 0), false)] = [] := by decide

/-- With the post at (1, 1) the play around it keeps all its eight steps. -/
example : (unwind (post 1).com [((true, 0), true), ((true, 1), true), ((false, 0), true),
    ((false, 1), true), ((true, 1), false), ((true, 0), false), ((false, 1), false),
    ((false, 0), false)]).length = 8 := by decide

end Example

end Unwind
