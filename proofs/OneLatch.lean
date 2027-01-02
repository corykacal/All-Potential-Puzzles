/-!
One latch joins reversible and one-way puzzles.

Prepend `PlatesOnRods.lean`.

In some puzzles every move can be reversed, as in the Rubik's Cube. Other puzzles have one-way
moves. A ball drops into a hole, or a part clicks into place. This file treats both kinds in one
theorem. A puzzle is a collection of positions with moves between them. A move may change as many
parts at once as it likes, and it may be one-way. A puzzle to solve also has a start and a goal
that can be reached. The theorems need neither of them, and `goals_alike` says what follows for the
goal.

The box. For every number N of positions, from 3 on, there is one closed box of loose solid blocks
that slide. Its plates have two places each. There is a switch plate for every ordered pair of
positions, a left row and a right row with one plate for every position, one latch plate and one
button plate. Some hidden plates and the rods of `PlatesOnRods.lean` hold them in order. The
switches are set before the play and then stay as they are. The latch works like the buckle of a
seat belt. It goes in at any time, and it comes out only while the button is in.

What is proved:

* `one_latch`. The box has 3 N^2 + 4 N - 8 solid parts and can be put together. For every puzzle
  with at most N positions, reversible or not, the switches can be set such that the box is this
  puzzle. It shows every position. Between any two full arrangements there is a play that changes
  the shown position exactly k times if and only if the puzzle has a solution with k moves. If the
  latch may also come out while the button is out, then the same box is the same puzzle with every
  move made reversible. So the latch is needed exactly when some move of the puzzle can't be
  reversed.
* `every_puzzle`. Every finite puzzle is such a box.
* `goals_alike`. The box has a solution exactly when the puzzle has one, the shortest solutions are
  equally long, and the box has no dead ends of its own.
* `one_way_needed`. A solid part that has slid can slide back. So no box of solid parts can make a
  one-way move as long as its house rules treat both directions alike. This holds for parts of any
  shape and number and for any way to read them.
* `switches_least`. Take any machine that plays all puzzles with N positions, each with its own
  setting of the switches. It has at least N (N - 1) switches. The box has exactly this number.
* `latch_plays` and `free_plays`. The same without solids, for pieces with two positions and rules.
* `rules_same`. The rules say it with at most three pieces each and N - 3 hidden pieces for each
  row.
* `slides_iff`. House rules about the shown plates mean the same for a box and for the puzzle that
  it shows. It holds for every box that shows a puzzle in the sense of `PlatesOnRods.lean`.

How the box works. While the latch is out we read the left row, and while it is in we read the
right row. Only one plate of the row that we read is on, and it shows the position. The other row
is free. The rods allow a plate u on the left and a plate v on the right to be on together only if
the switch from u to v is on. To move from u to v, turn on v in the right row and turn u off there.
This works when the switch allows it. Then push the latch in. Now the box shows v. Before the latch
comes out again the button has to go in, and while the button is in the rods allow nothing in the
right row that is not also on in the left row. So v goes on in the left row too, and when the latch
comes out both rows show v. The position changes when the latch goes in and at no other time. If
the latch could come out while the button is out, the left row could still hold u. Then the box
would step back from v to u. This is the same move in reverse, and it is the only new thing that
can happen.

The exact rule for the latch does not matter. `Latch` is the loosest rule and `Wheel` is the
strictest one. In `Wheel` latch and button move in one fixed order, as if a wheel with four stops
that turns only one way were pushing them. Every rule between the two gives the same puzzle.

What was known. Bosboom, Demaine and others, Walking through doors is hard, even without staircases
(2020, https://arxiv.org/abs/2006.01256), Theorem 2.4, show that doors which close behind a walker
simulate every finite gadget, one-way gadgets included. There a walker passes through many doors,
one for every state. Chung, Demaine and others, Gadgets and gizmos (2026,
https://arxiv.org/abs/2612.10147), treat such walks in general and single out the reversible ones.
Here nobody walks. The parts are the puzzle, one latch serves for all one-way moves, and the number
of moves is kept. For puzzles without one-way moves see `UniversalPuzzle.lean`. A targeted search
found no earlier source for one latch in all. That is not a proof that none exists.

What is not covered. The latch is a house rule. A spring, a pawl or the weight of the plate has to
do it in a real box, and its force is not treated. That the switches rest is also a house rule.
Nothing turns. Sliding in whole steps is treated, and free sliding with the latch rule is not. The
slides between two moves are not counted. The size follows the number of positions, which is far
too large for puzzles such as the Rubik's Cube. For reversible puzzles `SlimBox.lean` has a box
whose size follows the rules of the puzzle.
-/

namespace OneLatch
open PlatesOnRods

variable {I J P S : Type} {n m : Nat}

/-! ### Plays -/

/-- A play is a walk from one state to the next. The number counts how often the reading changes. -/
inductive Run (step : S → S → Prop) (read : S → P) (a : S) : Nat → S → Prop
  | stay : Run step read a 0 a
  | still {k b c} : Run step read a k b → step b c → read c = read b → Run step read a k c
  | turn {k b c} : Run step read a k b → step b c → read c ≠ read b →
      Run step read a (k + 1) c

section run

variable {step : S → S → Prop} {read : S → P} {a b c : S} {k l : Nat}

theorem Run.trans (p : Run step read a k b) (q : Run step read b l c) :
    Run step read a (k + l) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

theorem Run.one (h : step a b) (e : read b = read a) : Run step read a 0 b := .still .stay h e

theorem Run.then (p : Run step read a 0 b) (q : Run step read b 0 c) : Run step read a 0 c :=
  p.trans q

end run

/-- Two rows of positions are combined. Of the second row only the places in `l` are used. -/
def blend (B C : Fin m → Bool) (l : List (Fin m)) (v : Fin m) : Bool :=
  B v || (C v && decide (v ∈ l))

/-- Turning on more and more pieces of a row, and turning them off again. -/
theorem grow {step : S → S → Prop} {read : S → P} (f : (Fin m → Bool) → S)
    (good : (Fin m → Bool) → Prop)
    (one : ∀ C D, good C → good D → OneMove C D → step (f C) (f D) ∧ read (f D) = read (f C))
    (B C : Fin m → Bool)
    (ok : ∀ D, (∀ v, B v = true → D v = true) → (∀ v, D v = true → B v = true ∨ C v = true) →
      good D) :
    ∀ l : List (Fin m), Run step read (f B) 0 (f (blend B C l)) ∧
      Run step read (f (blend B C l)) 0 (f B)
  | [] => by
    have e : blend B C [] = B := by
      funext v
      simp [blend]
    rw [e]
    exact ⟨.stay, .stay⟩
  | v :: l => by
    obtain ⟨up, down⟩ := grow f good one B C ok l
    have fine : ∀ l, good (blend B C l) := fun l => ok _ (fun v h => by simp [blend, h])
      (fun v h => by
        simp only [blend, Bool.or_eq_true, Bool.and_eq_true] at h
        exact h.imp id And.left)
    by_cases h : blend B C (v :: l) v = blend B C l v
    · have e : blend B C (v :: l) = blend B C l := by
        funext w
        by_cases hw : w = v
        · rw [hw, h]
        · simp [blend, hw]
      rw [e]
      exact ⟨up, down⟩
    · have go : OneMove (blend B C l) (blend B C (v :: l)) :=
        ⟨v, h, fun w hw => by simp [blend, hw]⟩
      have back : OneMove (blend B C (v :: l)) (blend B C l) :=
        ⟨v, fun e => h e.symm, fun w hw => by simp [blend, hw]⟩
      obtain ⟨s, e⟩ := one _ _ (fine l) (fine (v :: l)) go
      obtain ⟨s', e'⟩ := one _ _ (fine (v :: l)) (fine l) back
      exact ⟨.still up s e, (Run.one s' e').then down⟩

/-- A row can be exchanged for another one. First the new pieces are turned on, and then the old
ones are turned off. -/
theorem exchange {step : S → S → Prop} {read : S → P} (f : (Fin m → Bool) → S)
    (good : (Fin m → Bool) → Prop)
    (one : ∀ C D, good C → good D → OneMove C D → step (f C) (f D) ∧ read (f D) = read (f C))
    (B C : Fin m → Bool)
    (ok : ∀ D, ((∀ v, B v = true → D v = true) ∨ (∀ v, C v = true → D v = true)) →
      (∀ v, D v = true → B v = true ∨ C v = true) → good D) :
    Run step read (f B) 0 (f C) := by
  have up := (grow f good one B C (fun D h h' => ok D (Or.inl h) h') (fins m)).1
  have down := (grow f good one C B (fun D h h' => ok D (Or.inr h) fun v hv => (h' v hv).symm)
    (fins m)).2
  have e : blend B C (fins m) = blend C B (fins m) := by
    funext v
    simp only [blend, fins_complete, decide_True, Bool.and_true]
    exact Bool.or_comm _ _
  rw [e] at up
  exact up.then down

/-! ### The machine -/

/-- The parts that carry the puzzle. The positions are numbered from 0 to `n + 2`. There are two
rows with one piece for every position, a latch and a button. The switch `switch u i` belongs to
the position `u` and to the `i`-th position other than `u`. -/
inductive Shown (n : Nat)
  | switch (u : Fin (n + 3)) (i : Fin (n + 2))
  | left (u : Fin (n + 3))
  | right (v : Fin (n + 3))
  | latch
  | button

/-- The `i`-th position other than `u`. -/
def other (u : Fin (n + 3)) (i : Fin (n + 2)) : Fin (n + 3) :=
  if i.val < u.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem other_ne (u : Fin (n + 3)) (i : Fin (n + 2)) : other u i ≠ u := by
  intro e
  have h := congrArg Fin.val e
  unfold other at h
  split at h <;> simp only at h <;> omega

theorem other_onto {u v : Fin (n + 3)} (ne : u ≠ v) : ∃ i, other u i = v := by
  have h : u.val ≠ v.val := fun e => ne (Fin.ext e)
  by_cases lt : v.val < u.val
  · refine ⟨⟨v.val, by omega⟩, ?_⟩
    unfold other
    rw [if_pos lt]
  · refine ⟨⟨v.val - 1, by omega⟩, Fin.ext ?_⟩
    unfold other
    rw [if_neg (by simp only; omega)]
    simp only
    omega

/-- The switches allow the step from `u` to `v`, or there is nothing to do. -/
def Linked (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u v : Fin (n + 3)) : Prop :=
  ∀ i, other u i = v → σ u i = true

theorem linked_self (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Linked σ u u :=
  fun i e => absurd e (other_ne u i)

/-- The legal states. -/
structure Legal (s : Shown n → Bool) : Prop where
  /-- A piece of the left row and a piece of the right row are on together only if their switch
  allows it. -/
  linked : ∀ u i, s (.left u) = true → s (.right (other u i)) = true → s (.switch u i) = true
  /-- Some piece of each row is on. -/
  someLeft : ∃ u, s (.left u) = true
  someRight : ∃ v, s (.right v) = true
  /-- While the latch is out, only one piece of the left row is on. -/
  oneLeft : s .latch = false → ∀ u v, s (.left u) = true → s (.left v) = true → u = v
  /-- While the latch is in, only one piece of the right row is on. -/
  oneRight : s .latch = true → ∀ u v, s (.right u) = true → s (.right v) = true → u = v
  /-- While the button is in, every position that is on in the right row is also on in the left
  row. -/
  home : s .button = true → ∀ v, s (.right v) = true → s (.left v) = true

/-- The first position that is on. -/
def first (f : Fin (n + 3) → Bool) : Fin (n + 3) :=
  ((fins (n + 3)).find? f).getD ⟨0, by omega⟩

theorem first_on {f : Fin (n + 3) → Bool} (h : ∃ u, f u = true) : f (first f) = true := by
  obtain ⟨u, hu⟩ := h
  unfold first
  cases e : (fins (n + 3)).find? f with
  | none => exact absurd hu (List.find?_eq_none.1 e u (fins_complete _ u))
  | some v => exact List.find?_some e

/-- The position that the machine shows. While the latch is out it is the one in the left row, and
while the latch is in it is the one in the right row. -/
def seen (s : Shown n → Bool) : Fin (n + 3) :=
  if s .latch then first fun v => s (.right v) else first fun u => s (.left u)

section legal

variable {s t : Shown n → Bool}

theorem Legal.left (h : Legal s) (out : s .latch = false) : s (.left (seen s)) = true := by
  have e : seen s = first fun u => s (.left u) := by
    unfold seen
    rw [out]
    rfl
  rw [e]
  exact first_on (f := fun u => s (.left u)) h.someLeft

theorem Legal.right (h : Legal s) (into : s .latch = true) : s (.right (seen s)) = true := by
  have e : seen s = first fun u => s (.right u) := by
    unfold seen
    rw [into]
    rfl
  rw [e]
  exact first_on (f := fun u => s (.right u)) h.someRight

theorem Legal.left_iff (h : Legal s) (out : s .latch = false) (u : Fin (n + 3)) :
    s (.left u) = true ↔ u = seen s :=
  ⟨fun hu => h.oneLeft out _ _ hu (h.left out), fun e => e ▸ h.left out⟩

theorem Legal.right_iff (h : Legal s) (into : s .latch = true) (v : Fin (n + 3)) :
    s (.right v) = true ↔ v = seen s :=
  ⟨fun hv => h.oneRight into _ _ hv (h.right into), fun e => e ▸ h.right into⟩

end legal

/-- The switches stay as they are. -/
def Kept (s t : Shown n → Bool) : Prop := ∀ u i, t (.switch u i) = s (.switch u i)

/-- **What one move can do.** The switches are left alone. Then the shown position stays, or the
latch goes in and the step is allowed by the switches, or the latch comes out while the button is
out. In the last case the same step is made backwards. -/
theorem seen_step {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t) (move : OneMove s t)
    (kept : Kept s t) :
    seen t = seen s ∨
      (s .latch = false ∧ t .latch = true ∧
        Linked (fun u i => s (.switch u i)) (seen s) (seen t)) ∨
      (s .latch = true ∧ t .latch = false ∧ s .button = false ∧
        Linked (fun u i => s (.switch u i)) (seen t) (seen s)) := by
  obtain ⟨x, hx, rest⟩ := move
  cases x with
  | switch u i => exact absurd (kept u i) hx
  | left u =>
    left
    have latch : t .latch = s .latch := rest _ (by simp)
    cases c : s .latch with
    | true =>
      have a := ht.right (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.right_iff c _).1 a
    | false =>
      -- Only one piece of the left row is on before and after, so no such piece has moved.
      exfalso
      have a := hs.left_iff c u
      have b := ht.left_iff (latch.trans c) u
      by_cases e : u = seen s
      · have e' : t (.left u) ≠ true := by
          rw [← a.2 e]
          exact hx
        have h := ht.left (latch.trans c)
        have ne : seen t ≠ u := fun h' => e' (h' ▸ h)
        rw [rest _ (by simpa using ne)] at h
        exact ne (((hs.left_iff c _).1 h).trans e.symm)
      · have off : s (.left u) = false := by
          cases h : s (.left u) with
          | false => rfl
          | true => exact absurd (a.1 h) e
        have on : t (.left u) = true := by
          cases h : t (.left u) with
          | true => rfl
          | false => exact absurd (h.trans off.symm) hx
        have h := hs.left c
        have ne : seen s ≠ u := fun h' => e h'.symm
        rw [← rest _ (by simpa using ne)] at h
        exact ne (((ht.left_iff (latch.trans c) _).1 h).trans (b.1 on).symm)
  | right u =>
    left
    have latch : t .latch = s .latch := rest _ (by simp)
    cases c : s .latch with
    | false =>
      have a := ht.left (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.left_iff c _).1 a
    | true =>
      exfalso
      have a := hs.right_iff c u
      have b := ht.right_iff (latch.trans c) u
      by_cases e : u = seen s
      · have e' : t (.right u) ≠ true := by
          rw [← a.2 e]
          exact hx
        have h := ht.right (latch.trans c)
        have ne : seen t ≠ u := fun h' => e' (h' ▸ h)
        rw [rest _ (by simpa using ne)] at h
        exact ne (((hs.right_iff c _).1 h).trans e.symm)
      · have off : s (.right u) = false := by
          cases h : s (.right u) with
          | false => rfl
          | true => exact absurd (a.1 h) e
        have on : t (.right u) = true := by
          cases h : t (.right u) with
          | true => rfl
          | false => exact absurd (h.trans off.symm) hx
        have h := hs.right c
        have ne : seen s ≠ u := fun h' => e h'.symm
        rw [← rest _ (by simpa using ne)] at h
        exact ne (((ht.right_iff (latch.trans c) _).1 h).trans (b.1 on).symm)
  | latch =>
    have same : ∀ x, x ≠ Shown.latch → t x = s x := rest
    cases c : s .latch with
    | false =>
      have c' : t .latch = true := by
        cases h : t .latch with
        | true => rfl
        | false => exact absurd (h.trans c.symm) hx
      refine Or.inr (Or.inl ⟨rfl, c', fun i e => ?_⟩)
      have a := ht.right c'
      rw [same _ (by simp)] at a
      exact hs.linked _ i (hs.left c) (e ▸ a)
    | true =>
      have c' : t .latch = false := by
        cases h : t .latch with
        | false => rfl
        | true => exact absurd (h.trans c.symm) hx
      cases d : s .button with
      | true =>
        left
        have a := hs.home d _ (hs.right c)
        rw [← same _ (by simp)] at a
        exact ((ht.left_iff c' _).1 a).symm
      | false =>
        refine Or.inr (Or.inr ⟨rfl, c', rfl, fun i e => ?_⟩)
        have a := ht.left c'
        rw [same _ (by simp)] at a
        exact hs.linked _ i a (e ▸ hs.right c)
  | button =>
    left
    have latch : t .latch = s .latch := rest _ (by simp)
    cases c : s .latch with
    | true =>
      have a := ht.right (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.right_iff c _).1 a
    | false =>
      have a := ht.left (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.left_iff c _).1 a

/-! ### House rules -/

/-- **The latch.** The switches stay as they are. The latch can go in at any time. It comes out only
while the button is in. -/
def Latch (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ (s .latch = true → t .latch = false → s .button = true)

/-- One round of the wheel. The first number is the latch and the second one is the button. -/
def next : Bool × Bool → Bool × Bool
  | (false, false) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, true)
  | (false, true) => (false, false)

/-- **The wheel.** A stricter rule. Latch and button are moved in one fixed order: latch in, button
in, latch out, button out. So they work like a wheel with four stops that turns only one way. -/
def Wheel (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ ((t .latch, t .button) = (s .latch, s .button) ∨
    (t .latch, t .button) = next (s .latch, s .button))

theorem wheel_latch {s t : Shown n → Bool} (h : Wheel s t) : Latch s t := by
  refine ⟨h.1, fun a b => ?_⟩
  have h := h.2
  rw [a, b] at h
  cases c : s .button with
  | true => rfl
  | false =>
    rw [c] at h
    simp [next] at h

/-- A legal move of one piece that obeys the rule `law`. -/
def Moves (law : (I → Bool) → (I → Bool) → Prop) (L : (I → Bool) → Prop) (s t : I → Bool) : Prop :=
  L s ∧ L t ∧ OneMove s t ∧ law s t

/-! ### The states that are used -/

/-- A state put together from its parts. -/
def state (σ : Fin (n + 3) → Fin (n + 2) → Bool) (A B : Fin (n + 3) → Bool) (p q : Bool) :
    Shown n → Bool
  | .switch u i => σ u i
  | .left u => A u
  | .right v => B v
  | .latch => p
  | .button => q

theorem state_eq (s : Shown n → Bool) :
    s = state (fun u i => s (.switch u i)) (fun u => s (.left u)) (fun v => s (.right v))
      (s .latch) (s .button) := by
  funext x
  cases x <;> rfl

/-- The row in which only `u` is on. -/
def only (u v : Fin (n + 3)) : Bool := decide (v = u)

theorem only_iff {u v : Fin (n + 3)} : only u v = true ↔ v = u := decide_eq_true_iff _

section runs

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u v : Fin (n + 3)} {A B : Fin (n + 3) → Bool}
  {q : Bool}

theorem legal_out (some : ∃ v, B v = true) (link : ∀ v, B v = true → Linked σ u v)
    (home : q = true → ∀ v, B v = true → v = u) : Legal (state σ (only u) B false q) where
  linked x i hx hi := by
    have e : x = u := only_iff.1 hx
    subst e
    exact link _ hi i rfl
  someLeft := ⟨u, only_iff.2 rfl⟩
  someRight := some
  oneLeft _ x y hx hy := (only_iff.1 hx).trans (only_iff.1 hy).symm
  oneRight h := absurd h (by simp [state])
  home hq v hv := only_iff.2 (home hq v hv)

theorem legal_in (some : ∃ u, A u = true) (link : ∀ u, A u = true → Linked σ u v)
    (home : q = true → A v = true) : Legal (state σ A (only v) true q) where
  linked x i hx hi := link x hx i (only_iff.1 hi)
  someLeft := some
  someRight := ⟨v, only_iff.2 rfl⟩
  oneLeft h := absurd h (by simp [state])
  oneRight _ x y hx hy := (only_iff.1 hx).trans (only_iff.1 hy).symm
  home hq x hx := by
    have e : x = v := only_iff.1 hx
    exact e ▸ home hq

theorem seen_out (h : Legal (state σ (only u) B false q)) : seen (state σ (only u) B false q) = u :=
  ((h.left_iff rfl u).1 (only_iff.2 rfl)).symm

theorem seen_in (h : Legal (state σ A (only v) true q)) : seen (state σ A (only v) true q) = v :=
  ((h.right_iff rfl v).1 (only_iff.2 rfl)).symm

variable {law : (Shown n → Bool) → (Shown n → Bool) → Prop} (wheel : ∀ s t, Wheel s t → law s t)
  (name : Fin (n + 3) → P)

/-- The reading of the machine. -/
def reading (name : Fin (n + 3) → P) (s : Shown n → Bool) : P := name (seen s)

/-- The state to which we always come back. Only `u` is on in both rows, and latch and button are
out. -/
def calm (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Shown n → Bool :=
  state σ (only u) (only u) false false

theorem link_to (x : Fin (n + 3)) (h : only v x = true) : Linked σ x v :=
  (only_iff.1 h) ▸ linked_self σ v

theorem link_from (x : Fin (n + 3)) (h : only v x = true) : Linked σ v x :=
  (only_iff.1 h) ▸ linked_self σ v

theorem some_only (v : Fin (n + 3)) : ∃ x, only v x = true := ⟨v, only_iff.2 rfl⟩

theorem calm_legal (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Legal (calm σ u) :=
  legal_out (some_only u) link_from (by simp)

theorem calm_seen (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : seen (calm σ u) = u :=
  seen_out (calm_legal σ u)

/-- A legal move that keeps the shown position. -/
theorem quiet {s t : Shown n → Bool} (h : Moves law Legal s t) (e : seen t = seen s) :
    Run (Moves law Legal) (reading name) s 0 t := .one h (congrArg name e)

include wheel

/-- While the latch and the button are out, the right row can be changed as one likes. -/
theorem edit_right {C : Fin (n + 3) → Bool} (hB : ∃ v, B v = true) (hC : ∃ v, C v = true)
    (linkB : ∀ v, B v = true → Linked σ u v) (linkC : ∀ v, C v = true → Linked σ u v) :
    Run (Moves law Legal) (reading name) (state σ (only u) B false false) 0
      (state σ (only u) C false false) := by
  refine exchange (fun D => state σ (only u) D false false)
    (fun D => (∃ v, D v = true) ∧ ∀ v, D v = true → Linked σ u v) ?_ B C ?_
  · intro D E hD hE ⟨x, hx, rest⟩
    have legal : ∀ D : Fin (n + 3) → Bool, ((∃ v, D v = true) ∧ ∀ v, D v = true → Linked σ u v) →
        Legal (state σ (only u) D false false) := fun D h => legal_out h.1 h.2 (by simp)
    refine ⟨⟨legal D hD, legal E hE, ⟨.right x, hx, ?_⟩,
      wheel _ _ ⟨fun _ _ => rfl, Or.inl rfl⟩⟩, ?_⟩
    · intro y hy
      cases y with
      | right y => exact rest y fun e => hy (by rw [e])
      | _ => rfl
    · show name _ = name _
      rw [seen_out (legal D hD), seen_out (legal E hE)]
  · intro D big small
    refine ⟨?_, fun v hv => (small v hv).elim (linkB v) (linkC v)⟩
    rcases big with h | h
    · obtain ⟨v, hv⟩ := hB
      exact ⟨v, h v hv⟩
    · obtain ⟨v, hv⟩ := hC
      exact ⟨v, h v hv⟩

/-- While the latch is in, the left row can be changed. With the button in, the shown position has
to stay on. -/
theorem edit_left {C : Fin (n + 3) → Bool} (hA : ∃ u, A u = true) (hC : ∃ u, C u = true)
    (linkA : ∀ u, A u = true → Linked σ u v) (linkC : ∀ u, C u = true → Linked σ u v)
    (homeA : q = true → A v = true) (homeC : q = true → C v = true) :
    Run (Moves law Legal) (reading name) (state σ A (only v) true q) 0
      (state σ C (only v) true q) := by
  refine exchange (fun D => state σ D (only v) true q)
    (fun D => (∃ u, D u = true) ∧ (∀ u, D u = true → Linked σ u v) ∧ (q = true → D v = true)) ?_
    A C ?_
  · intro D E hD hE ⟨x, hx, rest⟩
    have legal : ∀ D : Fin (n + 3) → Bool, ((∃ u, D u = true) ∧
        (∀ u, D u = true → Linked σ u v) ∧ (q = true → D v = true)) →
        Legal (state σ D (only v) true q) := fun D h => legal_in h.1 h.2.1 h.2.2
    refine ⟨⟨legal D hD, legal E hE, ⟨.left x, hx, ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inl rfl⟩⟩, ?_⟩
    · intro y hy
      cases y with
      | left y => exact rest y fun e => hy (by rw [e])
      | _ => rfl
    · show name _ = name _
      rw [seen_in (legal D hD), seen_in (legal E hE)]
  · intro D big small
    refine ⟨?_, fun v hv => (small v hv).elim (linkA v) (linkC v), fun hq => ?_⟩
    · rcases big with h | h
      · obtain ⟨v, hv⟩ := hA
        exact ⟨v, h v hv⟩
      · obtain ⟨v, hv⟩ := hC
        exact ⟨v, h v hv⟩
    · exact big.elim (fun h => h v (homeA hq)) (fun h => h v (homeC hq))

/-- The latch goes in. -/
theorem push_latch (link : Linked σ u v) :
    Moves law Legal (state σ (only u) (only v) false false)
      (state σ (only u) (only v) true false) := by
  refine ⟨legal_out (some_only v) (fun x hx => (only_iff.1 hx) ▸ link) (by simp),
    legal_in (some_only u) (fun x hx => (only_iff.1 hx) ▸ link) (by simp),
    ⟨.latch, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- The button goes in. -/
theorem push_button : Moves law Legal (state σ (only v) (only v) true false)
    (state σ (only v) (only v) true true) := by
  refine ⟨legal_in (some_only v) link_to (by simp),
    legal_in (some_only v) link_to fun _ => only_iff.2 rfl,
    ⟨.button, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- The latch comes out. -/
theorem free_latch : Moves law Legal (state σ (only v) (only v) true true)
    (state σ (only v) (only v) false true) := by
  refine ⟨legal_in (some_only v) link_to fun _ => only_iff.2 rfl,
    legal_out (some_only v) link_from fun _ x hx => only_iff.1 hx,
    ⟨.latch, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- The button comes out. -/
theorem free_button : Moves law Legal (state σ (only v) (only v) false true)
    (state σ (only v) (only v) false false) := by
  refine ⟨legal_out (some_only v) link_from fun _ x hx => only_iff.1 hx,
    legal_out (some_only v) link_from (by simp),
    ⟨.button, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- From `calm σ v` to the state in which the latch is in and the rows are as before. -/
theorem calm_in : Run (Moves law Legal) (reading name) (calm σ v) 0
    (state σ (only v) (only v) true false) :=
  quiet name (push_latch wheel (linked_self σ v))
    ((seen_in (push_latch wheel (linked_self σ v)).2.1).trans (calm_seen σ v).symm)

/-- From there the button and the latch bring us back. -/
theorem in_pressed : Run (Moves law Legal) (reading name) (state σ (only v) (only v) true false) 0
    (state σ (only v) (only v) true true) :=
  quiet name (push_button wheel) ((seen_in (push_button wheel).2.1).trans
    (seen_in (push_button wheel).1).symm)

theorem pressed_out : Run (Moves law Legal) (reading name) (state σ (only v) (only v) true true) 0
    (state σ (only v) (only v) false true) :=
  quiet name (free_latch wheel) ((seen_out (free_latch wheel).2.1).trans
    (seen_in (free_latch wheel).1).symm)

theorem out_calm : Run (Moves law Legal) (reading name) (state σ (only v) (only v) false true) 0
    (calm σ v) :=
  quiet name (free_button wheel) ((calm_seen σ v).trans (seen_out (free_button wheel).1).symm)

/-- **Every state can be put in order, and every state can be reached from there.** The shown
position stays the same all the time. -/
theorem settle {s : Shown n → Bool} (hs : Legal s) (hσ : ∀ u i, s (.switch u i) = σ u i) :
    Run (Moves law Legal) (reading name) s 0 (calm σ (seen s)) ∧
      Run (Moves law Legal) (reading name) (calm σ (seen s)) 0 s := by
  obtain ⟨v, hv⟩ : ∃ v, v = seen s := ⟨_, rfl⟩
  rw [← hv]
  have sw : (fun u i => s (.switch u i)) = σ := funext fun u => funext fun i => hσ u i
  cases p : s .latch with
  | false =>
    have left : (fun u => s (.left u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, hs.left_iff p u, only_iff, hv]
    have right : ∀ x, s (.right x) = true → Linked σ v x := fun x hx i e => by
      have h := hs.linked v i (by rw [hv]; exact hs.left p) (by rw [e]; exact hx)
      rw [← hσ]
      exact h
    cases q : s .button with
    | false =>
      have e := state_eq s
      rw [sw, left, p, q] at e
      rw [e]
      exact ⟨edit_right wheel name hs.someRight (some_only v) right link_from,
        edit_right wheel name (some_only v) hs.someRight link_from right⟩
    | true =>
      have only_right : (fun u => s (.right u)) = only v := by
        have sub : ∀ x, s (.right x) = true → x = v := fun x hx => by
          rw [hv]
          exact (hs.left_iff p x).1 (hs.home q x hx)
        funext x
        rw [Bool.eq_iff_iff, only_iff]
        refine ⟨sub x, fun e => ?_⟩
        obtain ⟨y, hy⟩ := hs.someRight
        rw [e, ← sub y hy]
        exact hy
      have e := state_eq s
      rw [sw, left, only_right, p, q] at e
      rw [e]
      exact ⟨out_calm wheel name, ((calm_in wheel name).then (in_pressed wheel name)).then
        (pressed_out wheel name)⟩
  | true =>
    have right : (fun u => s (.right u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, hs.right_iff p u, only_iff, hv]
    have left : ∀ x, s (.left x) = true → Linked σ x v := fun x hx i e => by
      have h := hs.linked x i hx (by rw [e, hv]; exact hs.right p)
      rw [← hσ]
      exact h
    cases q : s .button with
    | false =>
      have e := state_eq s
      rw [sw, right, p, q] at e
      rw [e]
      exact ⟨((edit_left wheel name hs.someLeft (some_only v) left link_to (by simp)
          (by simp)).then (in_pressed wheel name)).then
            ((pressed_out wheel name).then (out_calm wheel name)),
        (calm_in wheel name).then (edit_left wheel name (some_only v) hs.someLeft link_to left
          (by simp) (by simp))⟩
    | true =>
      have on : s (.left v) = true := hs.home q v (by rw [hv]; exact hs.right p)
      have e := state_eq s
      rw [sw, right, p, q] at e
      rw [e]
      exact ⟨(edit_left wheel name hs.someLeft (some_only v) left link_to (fun _ => on)
          (fun _ => only_iff.2 rfl)).then ((pressed_out wheel name).then (out_calm wheel name)),
        ((calm_in wheel name).then (in_pressed wheel name)).then
          (edit_left wheel name (some_only v) hs.someLeft link_to left
            (fun _ => only_iff.2 rfl) (fun _ => on))⟩

/-- **A step.** When the switches allow the step from `u` to `v`, the latch makes it. The reading
changes once, or not at all if the two positions have the same name. -/
theorem cross (link : Linked σ u v) :
    (name v = name u → Run (Moves law Legal) (reading name) (calm σ u) 0 (calm σ v)) ∧
      (name v ≠ name u → Run (Moves law Legal) (reading name) (calm σ u) 1 (calm σ v)) := by
  have go := push_latch (σ := σ) wheel link
  have before : reading name (state σ (only u) (only v) false false) = name u :=
    congrArg name (seen_out go.1)
  have after : reading name (state σ (only u) (only v) true false) = name v :=
    congrArg name (seen_in go.2.1)
  have first : Run (Moves law Legal) (reading name) (calm σ u) 0
      (state σ (only u) (only v) false false) :=
    edit_right wheel name (some_only u) (some_only v) link_from
      fun x hx => (only_iff.1 hx) ▸ link
  have last := (settle wheel name go.2.1 (σ := σ) fun _ _ => rfl).1
  rw [seen_in go.2.1] at last
  constructor
  · intro e
    exact (first.still go (by rw [before, after, e])).then last
  · intro e
    exact (first.turn go (by rw [before, after]; exact e)).trans last

end runs

/-- Without the latch the same step can be made backwards. -/
theorem cross_back {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u v : Fin (n + 3)}
    (name : Fin (n + 3) → P) (link : Linked σ u v) (ne : name u ≠ name v) :
    Run (Moves Kept Legal) (reading name) (calm σ v) 1 (calm σ u) := by
  have wheel : ∀ s t : Shown n → Bool, Wheel s t → Kept s t := fun _ _ h => h.1
  have go := push_latch (σ := σ) wheel link
  have before : reading name (state σ (only u) (only v) false false) = name u :=
    congrArg name (seen_out go.1)
  have after : reading name (state σ (only u) (only v) true false) = name v :=
    congrArg name (seen_in go.2.1)
  have first := (settle wheel name go.2.1 (σ := σ) fun _ _ => rfl).2
  have last := (settle wheel name go.1 (σ := σ) fun _ _ => rfl).1
  rw [seen_in go.2.1] at first
  rw [seen_out go.1] at last
  obtain ⟨x, hx, same⟩ := go.2.2.1
  have back : Moves Kept Legal (state σ (only u) (only v) true false)
      (state σ (only u) (only v) false false) :=
    ⟨go.2.1, go.1, ⟨x, fun e => hx e.symm, fun y hy => (same y hy).symm⟩, fun _ _ => rfl⟩
  have turn := Run.turn first back (by rw [before, after]; exact ne)
  exact turn.trans last

/-! ### The machine is the puzzle -/

/-- The puzzle in which every move of `Z` may also be made backwards. -/
def both (Z : Puzzle P) : Puzzle P where
  move p q := Z.move p q ∨ Z.move q p
  changes p h := h.elim (Z.changes p) (Z.changes p)

open Classical in
/-- The switches for the puzzle `Z`. A switch is on when its two positions have the same name or
when the puzzle has a move from the first one to the second one. -/
noncomputable def code (name : Fin (n + 3) → P) (Z : Puzzle P) (u : Fin (n + 3)) (i : Fin (n + 2)) :
    Bool :=
  decide (name u = name (other u i) ∨ Z.move (name u) (name (other u i)))

open Classical in
theorem code_linked {name : Fin (n + 3) → P} {Z : Puzzle P} {u v : Fin (n + 3)} :
    Linked (code name Z) u v ↔ name u = name v ∨ Z.move (name u) (name v) := by
  constructor
  · intro h
    by_cases e : u = v
    · exact Or.inl (congrArg name e)
    · obtain ⟨i, hi⟩ := other_onto e
      have on := of_decide_eq_true (h i hi)
      rw [hi] at on
      exact on
  · intro h i hi
    subst hi
    exact decide_eq_true h

/-- The switches of the state `s` are set to `σ`. -/
def Set (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Shown n → Bool) : Prop :=
  ∀ u i, s (.switch u i) = σ u i

/-- Every play is a solution. -/
theorem project {law : (Shown n → Bool) → (Shown n → Bool) → Prop} {σ} (name : Fin (n + 3) → P)
    (W : Puzzle P) (kept : ∀ s t, law s t → Kept s t)
    (one : ∀ s t, Set σ s → Moves law Legal s t → reading name t ≠ reading name s →
      W.move (reading name s) (reading name t))
    {s t : Shown n → Bool} {k : Nat} (hs : Set σ s)
    (p : Run (Moves law Legal) (reading name) s k t) :
    Set σ t ∧ W.Route (reading name s) k (reading name t) := by
  induction p with
  | stay => exact ⟨hs, .stay⟩
  | still _ h e ih => exact ⟨fun u i => (kept _ _ h.2.2.2 u i).trans (ih.1 u i), e ▸ ih.2⟩
  | turn _ h e ih =>
    exact ⟨fun u i => (kept _ _ h.2.2.2 u i).trans (ih.1 u i), .move ih.2 (one _ _ ih.1 h e)⟩

/-- Every solution can be played, from every state to every state. -/
theorem lift_route {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p)
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {W : Puzzle P}
    (same : ∀ u v, name u = name v → Linked σ u v)
    (one : ∀ u v, W.move (name u) (name v) →
      Run (Moves law Legal) (reading name) (calm σ u) 1 (calm σ v))
    {s t : Shown n → Bool} {k : Nat} (hs : Legal s) (ht : Legal t) (sσ : Set σ s) (tσ : Set σ t)
    (r : W.Route (reading name s) k (reading name t)) :
    Run (Moves law Legal) (reading name) s k t := by
  have reach : ∀ {k q}, W.Route (reading name s) k q →
      ∃ v, name v = q ∧ Run (Moves law Legal) (reading name) s k (calm σ v) := by
    intro k q r
    induction r with
    | stay => exact ⟨seen s, rfl, (settle wheel name hs sσ).1⟩
    | @move k q r _ step ih =>
      obtain ⟨v, hv, p⟩ := ih
      obtain ⟨w, hw⟩ := onto r
      rw [← hv, ← hw] at step
      exact ⟨w, hw, p.trans (one v w step)⟩
  obtain ⟨v, hv, p⟩ := reach r
  have link : Linked σ v (seen t) := same _ _ hv
  exact (p.trans ((cross wheel name link).1 hv.symm)).trans (settle wheel name ht tσ).2

/-- **With the latch the machine is the puzzle.** The puzzle may have one-way moves. Every rule
between the wheel and the latch will do. -/
theorem latch_plays {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) (latch : ∀ s t, law s t → Latch s t)
    {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P)
    {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t) (sσ : Set (code name Z) s)
    (tσ : Set (code name Z) t) (k : Nat) :
    Run (Moves law Legal) (reading name) s k t ↔
      Z.Route (reading name s) k (reading name t) := by
  constructor
  · refine fun p => (project name Z (fun s t h => (latch s t h).1) ?_ sσ p).2
    intro s t sσ ⟨hs, ht, move, obey⟩ ne
    have eq : (fun u i => s (.switch u i)) = code name Z :=
      funext fun u => funext fun i => sσ u i
    rcases seen_step hs ht move (latch s t obey).1 with h | ⟨_, _, h⟩ | ⟨a, b, c, _⟩
    · exact absurd (congrArg name h) ne
    · rw [eq] at h
      exact (code_linked.1 h).resolve_left fun e => ne e.symm
    · rw [(latch s t obey).2 a b] at c
      exact absurd c (by simp)
  · refine lift_route wheel onto (fun u v e => code_linked.2 (Or.inl e)) ?_ hs ht sσ tσ
    intro u v step
    exact (cross wheel name (code_linked.2 (Or.inr step))).2
      fun e => Z.changes _ (e ▸ step)

/-- **Without the latch the machine is the same puzzle with every move made reversible.** -/
theorem free_plays {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P)
    {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t) (sσ : Set (code name Z) s)
    (tσ : Set (code name Z) t) (k : Nat) :
    Run (Moves Kept Legal) (reading name) s k t ↔
      (both Z).Route (reading name s) k (reading name t) := by
  have wheel : ∀ s t : Shown n → Bool, Wheel s t → Kept s t := fun _ _ h => h.1
  constructor
  · refine fun p => (project name (both Z) (fun _ _ h => h) ?_ sσ p).2
    intro s t sσ ⟨hs, ht, move, obey⟩ ne
    have eq : (fun u i => s (.switch u i)) = code name Z :=
      funext fun u => funext fun i => sσ u i
    rcases seen_step hs ht move obey with h | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
    · exact absurd (congrArg name h) ne
    · rw [eq] at h
      exact Or.inl ((code_linked.1 h).resolve_left fun e => ne e.symm)
    · rw [eq] at h
      exact Or.inr ((code_linked.1 h).resolve_left ne)
  · refine lift_route wheel onto (fun u v e => code_linked.2 (Or.inl e)) ?_ hs ht sσ tσ
    intro u v step
    have ne : name v ≠ name u := fun e => (both Z).changes _ (e ▸ step)
    rcases step with step | step
    · exact (cross wheel name (code_linked.2 (Or.inr step))).2 ne
    · exact cross_back name (code_linked.2 (Or.inr step)) ne

/-! ### Short rules

"Some piece of this row is on" names many pieces. We cut it into rules on three pieces. Helper
piece `i` may be on only if some position after `i + 1` is on. -/

/-- The choice that says: some later position of the row will be on. At the start and at the end of
the row no helper is needed. -/
def carry (R : Fin (n + 3) → I) (M : Fin n → I) (i : Nat) : I × Bool :=
  if i = 0 then (R ⟨0, by omega⟩, false)
  else if h : i - 1 < n then (M ⟨i - 1, h⟩, true)
  else (R ⟨n + 2, by omega⟩, true)

/-- Rule number `i` of the chain. -/
def chain (R : Fin (n + 3) → I) (M : Fin n → I) (i : Fin (n + 1)) : Rule I :=
  [((carry R M i.val).1, !(carry R M i.val).2), (R ⟨i.val + 1, by omega⟩, true),
    carry R M (i.val + 1)]

/-- The chain of rules for a row `f` and helpers `c`. -/
def Links (f : Fin (n + 3) → Bool) (c : Fin n → Bool) : Prop :=
  (f ⟨0, by omega⟩ = false → f ⟨1, by omega⟩ = true ∨
    (if h : 0 < n then c ⟨0, h⟩ = true else f ⟨n + 2, by omega⟩ = true)) ∧
  ∀ i : Fin n, c i = true → f ⟨i.val + 2, by omega⟩ = true ∨
    (if h : i.val + 1 < n then c ⟨i.val + 1, h⟩ = true else f ⟨n + 2, by omega⟩ = true)

theorem chain_links {R : Fin (n + 3) → I} {M : Fin n → I} {s : I → Bool} :
    (∀ i, Holds (chain R M i) s) ↔ Links (fun u => s (R u)) fun i => s (M i) := by
  have flip : ∀ {a b : Bool}, a = !b ↔ ¬ a = b := by decide
  have read : ∀ i : Fin (n + 1), Holds (chain R M i) s ↔
      (s (carry R M i.val).1 = (carry R M i.val).2 →
        s (R ⟨i.val + 1, by omega⟩) = true ∨
          s (carry R M (i.val + 1)).1 = (carry R M (i.val + 1)).2) := by
    intro i
    constructor
    · rintro ⟨l, hl, e⟩ h
      simp only [chain, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact absurd h (flip.1 e)
      · exact Or.inl e
      · exact Or.inr e
    · intro h
      by_cases c : s (carry R M i.val).1 = (carry R M i.val).2
      · rcases h c with h | h
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), h⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)), h⟩
      · exact ⟨_, List.mem_cons_self _ _, flip.2 c⟩
  have up : ∀ i, (h : i < n) → carry R M (i + 1) = (M ⟨i, h⟩, true) := fun i h => by
    unfold carry
    rw [if_neg (Nat.succ_ne_zero i), dif_pos (show i + 1 - 1 < n from h)]
    rfl
  have top : ∀ i, ¬ i < n → carry R M (i + 1) = (R ⟨n + 2, by omega⟩, true) := fun i h => by
    unfold carry
    rw [if_neg (Nat.succ_ne_zero i), dif_neg (show ¬ i + 1 - 1 < n from h)]
  constructor
  · intro all
    constructor
    · have h := (read ⟨0, by omega⟩).1 (all _)
      intro a
      refine (h a).imp id fun b => ?_
      by_cases c : 0 < n
      · rw [dif_pos c]
        rw [show (⟨0, by omega⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, up 0 c] at b
        exact b
      · rw [dif_neg c]
        rw [show (⟨0, by omega⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, top 0 c] at b
        exact b
    · intro i a
      have h := (read ⟨i.val + 1, by omega⟩).1 (all _)
      simp only [up i.val i.isLt] at h
      refine (h a).imp id fun b => ?_
      by_cases c : i.val + 1 < n
      · rw [dif_pos c]
        rw [up _ c] at b
        exact b
      · rw [dif_neg c]
        rw [top _ c] at b
        exact b
  · intro ⟨h0, h1⟩ i
    refine (read i).2 ?_
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero =>
      intro a
      refine (h0 a).imp id fun b => ?_
      by_cases c : 0 < n
      · rw [dif_pos c] at b
        rw [show (⟨0, hi⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, up 0 c]
        exact b
      · rw [dif_neg c] at b
        rw [show (⟨0, hi⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, top 0 c]
        exact b
    | succ i =>
      have hi' : i < n := by omega
      simp only [up i hi']
      intro a
      refine (h1 ⟨i, hi'⟩ a).imp id fun b => ?_
      by_cases c : i + 1 < n
      · rw [dif_pos c] at b
        rw [up _ c]
        exact b
      · rw [dif_neg c] at b
        rw [top _ c]
        exact b

section links

variable {f g : Fin (n + 3) → Bool} {c d : Fin n → Bool}

/-- A helper that is on tells the truth. -/
theorem Links.later (h : Links f c) : ∀ (k : Nat) (i : Fin n), n ≤ i.val + k → c i = true →
    ∃ v : Fin (n + 3), i.val + 1 < v.val ∧ f v = true
  | 0, i, le, _ => absurd i.isLt (by omega)
  | k + 1, i, le, on => by
    rcases h.2 i on with a | a
    · exact ⟨_, Nat.lt_succ_self _, a⟩
    · by_cases lt : i.val + 1 < n
      · rw [dif_pos lt] at a
        obtain ⟨v, hv, fv⟩ := h.later k ⟨i.val + 1, lt⟩ (by simp only; omega) a
        exact ⟨v, by simp only at hv; omega, fv⟩
      · rw [dif_neg lt] at a
        exact ⟨_, by simp only; omega, a⟩

/-- The chain of rules says that some piece of the row is on. -/
theorem Links.some (h : Links f c) : ∃ u, f u = true := by
  cases e : f ⟨0, by omega⟩ with
  | true => exact ⟨_, e⟩
  | false =>
    rcases h.1 e with a | a
    · exact ⟨_, a⟩
    · by_cases pos : 0 < n
      · rw [dif_pos pos] at a
        obtain ⟨v, _, fv⟩ := h.later n ⟨0, pos⟩ (by simp only; omega) a
        exact ⟨v, fv⟩
      · rw [dif_neg pos] at a
        exact ⟨_, a⟩

/-- The helpers that point to the position `u`. -/
def toward (u : Fin (n + 3)) (i : Fin n) : Bool := decide (i.val + 1 < u.val)

/-- If `u` is on, its helpers satisfy the rules. -/
theorem links_toward {u : Fin (n + 3)} (on : f u = true) : Links f (toward u) := by
  constructor
  · intro off
    have pos : u.val ≠ 0 := by
      intro e
      have : u = ⟨0, by omega⟩ := Fin.ext e
      rw [this, off] at on
      exact absurd on (by simp)
    by_cases one : u.val = 1
    · left
      rw [← on]
      exact congrArg f (Fin.ext one.symm)
    · right
      by_cases h : 0 < n
      · rw [dif_pos h]
        exact decide_eq_true (by simp only; omega)
      · rw [dif_neg h, ← on]
        exact congrArg f (Fin.ext (by simp only; omega))
  · intro i hi
    have lt : i.val + 1 < u.val := of_decide_eq_true hi
    by_cases next : u.val = i.val + 2
    · left
      rw [← on]
      exact congrArg f (Fin.ext next.symm)
    · right
      by_cases h : i.val + 1 < n
      · rw [dif_pos h]
        exact decide_eq_true (by simp only; omega)
      · rw [dif_neg h, ← on]
        exact congrArg f (Fin.ext (by simp only; omega))

open Classical in
/-- From position `t` on the helpers say all that is true. Before that they are as in `c`. -/
noncomputable def raise (f : Fin (n + 3) → Bool) (c : Fin n → Bool) (t : Nat) (i : Fin n) : Bool :=
  if t ≤ i.val then decide (∃ v : Fin (n + 3), i.val + 1 < v.val ∧ f v = true) else c i

open Classical in
theorem raise_links (h : Links f c) (t : Nat) : Links f (raise f c t) := by
  have more : ∀ i : Fin n, c i = true → raise f c t i = true := by
    intro i on
    unfold raise
    by_cases le : t ≤ i.val
    · rw [if_pos le]
      exact decide_eq_true (h.later n i (by omega) on)
    · rw [if_neg le]
      exact on
  constructor
  · intro off
    refine (h.1 off).imp id fun a => ?_
    by_cases pos : 0 < n
    · rw [dif_pos pos] at a ⊢
      exact more _ a
    · rw [dif_neg pos] at a ⊢
      exact a
  · intro i on
    by_cases le : t ≤ i.val
    · unfold raise at on
      rw [if_pos le] at on
      obtain ⟨v, hv, fv⟩ := of_decide_eq_true on
      by_cases next : v.val = i.val + 2
      · left
        rw [← fv]
        exact congrArg f (Fin.ext next.symm)
      · right
        by_cases lt : i.val + 1 < n
        · rw [dif_pos lt]
          unfold raise
          rw [if_pos (by simp only; omega)]
          exact decide_eq_true ⟨v, by simp only; omega, fv⟩
        · rw [dif_neg lt, ← fv]
          exact congrArg f (Fin.ext (by simp only; omega))
    · have on' : c i = true := by
        unfold raise at on
        rwa [if_neg le] at on
      refine (h.2 i on').imp id fun a => ?_
      by_cases lt : i.val + 1 < n
      · rw [dif_pos lt] at a ⊢
        exact more _ a
      · rw [dif_neg lt] at a ⊢
        exact a

/-- All settings of the helpers that fit the row are joined by single moves. -/
theorem links_joined (hc : Links f c) (hd : Links f d) : ∃ k, Route (Links f) c k d := by
  have symm : ∀ {c d k}, Route (Links f) c k d → ∃ k, Route (Links f) d k c := by
    intro c d k r
    have glue : ∀ {a b e : Fin n → Bool} {k l : Nat}, Route (Links f) a k b →
        Route (Links f) b l e → Route (Links f) a (k + l) e := by
      intro a b e k l p q
      induction q with
      | stay _ => exact p
      | move _ m ok ih => exact .move ih m ok
    have finish : ∀ {a b : Fin n → Bool} {k : Nat}, Route (Links f) a k b → Links f b := by
      intro a b k p
      cases p <;> assumption
    induction r with
    | stay ok => exact ⟨0, .stay ok⟩
    | @move k y z before m ok ih =>
      obtain ⟨l, q⟩ := ih
      obtain ⟨i, hi, same⟩ := m
      have back : OneMove z y := ⟨i, fun e => hi e.symm, fun j hj => (same j hj).symm⟩
      exact ⟨_, glue (.move (.stay ok) back (finish before)) q⟩
  have glue : ∀ {a b e : Fin n → Bool} {k l : Nat}, Route (Links f) a k b →
      Route (Links f) b l e → Route (Links f) a (k + l) e := by
    intro a b e k l p q
    induction q with
    | stay _ => exact p
    | move _ m ok ih => exact .move ih m ok
  -- Raise the helpers one after the other, the last one first.
  have climb : ∀ {c : Fin n → Bool}, Links f c → ∀ k, k ≤ n →
      ∃ l, Route (Links f) c l (raise f c (n - k)) := by
    intro c hc k
    induction k with
    | zero =>
      intro _
      have e : raise f c (n - 0) = c := by
        funext i
        unfold raise
        rw [if_neg (by omega)]
      rw [e]
      exact ⟨0, .stay hc⟩
    | succ k ih =>
      intro le
      obtain ⟨l, r⟩ := ih (by omega)
      have lt : n - (k + 1) < n := by omega
      have other : ∀ j : Fin n, j ≠ ⟨n - (k + 1), lt⟩ →
          raise f c (n - (k + 1)) j = raise f c (n - k) j := by
        intro j hj
        have ne : j.val ≠ n - (k + 1) := fun e => hj (Fin.ext e)
        unfold raise
        by_cases h : n - k ≤ j.val
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      by_cases e : raise f c (n - (k + 1)) ⟨n - (k + 1), lt⟩ =
          raise f c (n - k) ⟨n - (k + 1), lt⟩
      · have same : raise f c (n - (k + 1)) = raise f c (n - k) := by
          funext j
          by_cases hj : j = ⟨n - (k + 1), lt⟩
          · rw [hj, e]
          · exact other j hj
        rw [same]
        exact ⟨l, r⟩
      · exact ⟨l + 1, .move r ⟨_, e, other⟩ (raise_links hc _)⟩
  have top : ∀ c d : Fin n → Bool, raise f c (n - n) = raise f d (n - n) := by
    intro c d
    funext i
    unfold raise
    rw [if_pos (by omega), if_pos (by omega)]
  obtain ⟨k, p⟩ := climb hc n (Nat.le_refl n)
  obtain ⟨l, q⟩ := climb hd n (Nat.le_refl n)
  obtain ⟨m, q'⟩ := symm q
  rw [top c d] at p
  exact ⟨_, glue p q'⟩

end links

/-! ### The list of rules -/

/-- All pairs of different numbers below `m`, each pair once. -/
def pairs : (m : Nat) → List (Fin m × Fin m)
  | 0 => []
  | m + 1 => ((fins m).map fun i => (⟨0, Nat.succ_pos m⟩, i.succ)) ++
      (pairs m).map fun p => (p.1.succ, p.2.succ)

theorem pairs_differ : ∀ (m : Nat) (p : Fin m × Fin m), p ∈ pairs m → p.1 ≠ p.2
  | 0, p, h => absurd h (List.not_mem_nil p)
  | m + 1, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
      intro e
      exact absurd (congrArg Fin.val e) (by simp)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      intro e
      exact pairs_differ m q hq (Fin.ext (by simpa using congrArg Fin.val e))

theorem pairs_all : ∀ (m : Nat) (u v : Fin m), u ≠ v → (u, v) ∈ pairs m ∨ (v, u) ∈ pairs m
  | 0, u, _, _ => u.elim0
  | m + 1, u, v, ne => by
    have here : ∀ v : Fin (m + 1), v.val ≠ 0 →
        ((⟨0, Nat.succ_pos m⟩, v) : Fin (m + 1) × Fin (m + 1)) ∈ pairs (m + 1) := by
      intro v hv
      refine List.mem_append.2 (Or.inl (List.mem_map.2 ⟨⟨v.val - 1, by omega⟩,
        fins_complete _ _, ?_⟩))
      exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_succ]; omega))
    by_cases hu : u.val = 0
    · have e : u = ⟨0, Nat.succ_pos m⟩ := Fin.ext hu
      rw [e]
      exact Or.inl (here v fun hv => ne (Fin.ext (hu.trans hv.symm)))
    · by_cases hv : v.val = 0
      · have e : v = ⟨0, Nat.succ_pos m⟩ := Fin.ext hv
        rw [e]
        exact Or.inr (here u hu)
      · have eu : u = Fin.succ ⟨u.val - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have ev : v = Fin.succ ⟨v.val - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have ne' : (⟨u.val - 1, by omega⟩ : Fin m) ≠ ⟨v.val - 1, by omega⟩ := by
          intro e
          have := congrArg Fin.val e
          simp only at this
          exact ne (Fin.ext (by omega))
        rcases pairs_all m _ _ ne' with h | h
        · left
          refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, h, ?_⟩))
          exact Prod.ext eu.symm ev.symm
        · right
          refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, h, ?_⟩))
          exact Prod.ext ev.symm eu.symm

theorem pairs_length : ∀ m : Nat, 2 * (pairs (m + 1)).length = (m + 1) * m
  | 0 => rfl
  | m + 1 => by
    have h := pairs_length m
    have e : (pairs (m + 2)).length = (m + 1) + (pairs (m + 1)).length := by
      show (((fins (m + 1)).map _) ++ (pairs (m + 1)).map _).length = _
      rw [List.length_append, List.length_map, List.length_map, fins_length]
    rw [e, Nat.mul_add, h, Nat.mul_comm (m + 1) m, ← Nat.add_mul, Nat.add_comm 2 m]

/-- The hidden helper pieces, one list for each row. -/
abbrev Helper (n : Nat) := Fin n ⊕ Fin n

/-- The switch of `u` and the `i`-th other position. -/
def linkRule (u : Fin (n + 3)) (i : Fin (n + 2)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl (.left u), false), (.inl (.right (other u i)), false), (.inl (.switch u i), true)]

/-- While the latch is out, `u` and `v` are not both on in the left row. -/
def leftRule (p : Fin (n + 3) × Fin (n + 3)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl (.left p.1), false), (.inl (.left p.2), false), (.inl .latch, true)]

/-- While the latch is in, `u` and `v` are not both on in the right row. -/
def rightRule (p : Fin (n + 3) × Fin (n + 3)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl (.right p.1), false), (.inl (.right p.2), false), (.inl .latch, false)]

/-- While the button is in, `v` is on in the right row only if it is on in the left row. -/
def homeRule (v : Fin (n + 3)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl .button, false), (.inl (.right v), false), (.inl (.left v), true)]

/-- All rules of the machine with `n + 3` positions. -/
def rules (n : Nat) : List (Rule (Shown n ⊕ Helper n)) :=
  ((fins (n + 3)).bind fun u => (fins (n + 2)).map (linkRule u)) ++
  ((pairs (n + 3)).map leftRule ++ ((pairs (n + 3)).map rightRule ++
  ((fins (n + 3)).map homeRule ++
  ((fins (n + 1)).map (chain (fun u => .inl (.left u)) fun i => .inr (.inl i)) ++
  (fins (n + 1)).map (chain (fun v => .inl (.right v)) fun i => .inr (.inr i))))))

theorem rules_small : ∀ c, c ∈ rules n → c.length ≤ 3 := by
  intro c hc
  simp only [rules, List.mem_append, List.mem_bind, List.mem_map] at hc
  rcases hc with ⟨u, _, i, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨i, _, rfl⟩ |
    ⟨i, _, rfl⟩ <;> exact Nat.le_refl 3

theorem rules_length : (rules n).length = 2 * ((n + 3) * (n + 2)) + 3 * n + 5 := by
  have bind : ∀ l : List (Fin (n + 3)),
      (l.bind fun u => (fins (n + 2)).map (linkRule u)).length = l.length * (n + 2) := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_map, fins_length, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  have h : 2 * (pairs (n + 3)).length = (n + 3) * (n + 2) := pairs_length (n + 2)
  simp only [rules, List.length_append, bind, List.length_map, fins_length]
  omega

/-- The rules that are not chains. -/
structure Core (s : Shown n → Bool) : Prop where
  linked : ∀ u i, s (.left u) = true → s (.right (other u i)) = true → s (.switch u i) = true
  oneLeft : s .latch = false → ∀ u v, s (.left u) = true → s (.left v) = true → u = v
  oneRight : s .latch = true → ∀ u v, s (.right u) = true → s (.right v) = true → u = v
  home : s .button = true → ∀ v, s (.right v) = true → s (.left v) = true

/-- A rule on three pieces that says: if the first two choices fail, the third one is met. -/
theorem holds_if {a b c : I × Bool} {s : I → Bool} :
    Holds [a, b, c] s ↔ (s a.1 ≠ a.2 → s b.1 ≠ b.2 → s c.1 = c.2) := by
  constructor
  · rintro ⟨l, hl, e⟩ ha hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact absurd e ha
    · exact absurd e hb
    · exact e
  · intro h
    by_cases ha : s a.1 = a.2
    · exact ⟨a, List.mem_cons_self _ _, ha⟩
    · by_cases hb : s b.1 = b.2
      · exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self _ _), hb⟩
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),
          h ha hb⟩

theorem written_iff {s : Shown n → Bool} {h : Helper n → Bool} :
    Written (rules n) s h ↔ Core s ∧ Links (fun u => s (.left u)) (fun i => h (.inl i)) ∧
      Links (fun v => s (.right v)) fun i => h (.inr i) := by
  have on : ∀ {b : Bool}, b ≠ false ↔ b = true := by decide
  have off : ∀ {b : Bool}, b ≠ true ↔ b = false := by decide
  have link : ∀ u i, Holds (linkRule u i) (join s h) ↔
      (s (.left u) = true → s (.right (other u i)) = true → s (.switch u i) = true) := by
    intro u i
    rw [linkRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  have left : ∀ p, Holds (leftRule p) (join s h) ↔
      (s (.left p.1) = true → s (.left p.2) = true → s .latch = true) := by
    intro p
    rw [leftRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  have right : ∀ p, Holds (rightRule p) (join s h) ↔
      (s (.right p.1) = true → s (.right p.2) = true → s .latch = false) := by
    intro p
    rw [rightRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  have home : ∀ v, Holds (homeRule v) (join s h) ↔
      (s .button = true → s (.right v) = true → s (.left v) = true) := by
    intro v
    rw [homeRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  constructor
  · intro all
    have mem : ∀ c, c ∈ rules n → Holds c (join s h) := all
    simp only [rules, List.mem_append, List.mem_bind, List.mem_map] at mem
    refine ⟨⟨fun u i => (link u i).1 (mem _ (Or.inl ⟨u, fins_complete _ u, i, fins_complete _ i,
      rfl⟩)), ?_, ?_, fun b v => (home v).1 (mem _ (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨v, fins_complete _ v, rfl⟩))))) b⟩, ?_, ?_⟩
    · intro out u v hu hv
      refine Classical.byContradiction fun ne => ?_
      have use : ∀ p, p ∈ pairs (n + 3) → s (.left p.1) = true → s (.left p.2) = true → False := by
        intro p hp a b
        have c := (left p).1 (mem _ (Or.inr (Or.inl ⟨p, hp, rfl⟩))) a b
        rw [out] at c
        exact absurd c (by simp)
      rcases pairs_all _ u v ne with h | h
      · exact use _ h hu hv
      · exact use _ h hv hu
    · intro into u v hu hv
      refine Classical.byContradiction fun ne => ?_
      have use : ∀ p, p ∈ pairs (n + 3) → s (.right p.1) = true → s (.right p.2) = true →
          False := by
        intro p hp a b
        have c := (right p).1 (mem _ (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))) a b
        rw [into] at c
        exact absurd c (by simp)
      rcases pairs_all _ u v ne with h | h
      · exact use _ h hu hv
      · exact use _ h hv hu
    · exact chain_links.1 fun i => mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, fins_complete _ i, rfl⟩)))))
    · exact chain_links.1 fun i => mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, fins_complete _ i, rfl⟩)))))
  · intro ⟨core, a, b⟩ c hc
    have a := chain_links (R := fun u => (.inl (.left u) : Shown n ⊕ Helper n))
      (M := fun i => .inr (.inl i)) (s := join s h) |>.2 a
    have b := chain_links (R := fun u => (.inl (.right u) : Shown n ⊕ Helper n))
      (M := fun i => .inr (.inr i)) (s := join s h) |>.2 b
    simp only [rules, List.mem_append, List.mem_bind, List.mem_map] at hc
    rcases hc with ⟨u, _, i, _, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨v, _, rfl⟩ | ⟨i, _, rfl⟩ |
      ⟨i, _, rfl⟩
    · exact (link u i).2 (core.linked u i)
    · refine (left p).2 fun hu hv => on.1 fun out => ?_
      exact pairs_differ _ p hp (core.oneLeft out _ _ hu hv)
    · refine (right p).2 fun hu hv => off.1 fun into => ?_
      exact pairs_differ _ p hp (core.oneRight into _ _ hu hv)
    · exact (home v).2 fun b => core.home b v
    · exact a i
    · exact b i

theorem legal_iff {s : Shown n → Bool} :
    Legal s ↔ Core s ∧ (∃ u, s (.left u) = true) ∧ ∃ v, s (.right v) = true :=
  ⟨fun h => ⟨⟨h.linked, h.oneLeft, h.oneRight, h.home⟩, h.someLeft, h.someRight⟩,
    fun ⟨a, b, c⟩ => ⟨a.linked, b, c, a.oneLeft, a.oneRight, a.home⟩⟩

/-! ### The helpers never get in the way -/

theorem join_eta {J K : Type} (h : J ⊕ K → Bool) :
    h = join (fun i => h (.inl i)) fun i => h (.inr i) := by
  funext i
  cases i <;> rfl

/-- The same position with other helpers is reached by moves of helpers alone. -/
theorem helpers_joined {s : Shown n → Bool} {h g : Helper n → Bool} (a : Written (rules n) s h)
    (b : Written (rules n) s g) : Play (Written (rules n)) s h 0 s g := by
  obtain ⟨core, al, ar⟩ := written_iff.1 a
  obtain ⟨_, bl, br⟩ := written_iff.1 b
  have fits : ∀ c d : Fin n → Bool, Links (fun u => s (.left u)) c →
      Links (fun v => s (.right v)) d → Written (rules n) s (join c d) := fun c d hc hd =>
    written_iff.2 ⟨core, hc, hd⟩
  have first : ∀ {c c' d : Fin n → Bool} {k : Nat}, Links (fun v => s (.right v)) d →
      Route (Links fun u => s (.left u)) c k c' →
      Play (Written (rules n)) s (join c d) 0 s (join c' d) := by
    intro c c' d k hd r
    induction r with
    | stay ok => exact .stay (fits _ _ ok hd)
    | move _ m ok ih =>
      obtain ⟨i, hi, same⟩ := m
      refine .hidden ih ⟨.inl i, hi, fun j hj => ?_⟩ (fits _ _ ok hd)
      cases j with
      | inl j => exact same j fun e => hj (by rw [e])
      | inr j => rfl
  have second : ∀ {c d d' : Fin n → Bool} {k : Nat}, Links (fun u => s (.left u)) c →
      Route (Links fun v => s (.right v)) d k d' →
      Play (Written (rules n)) s (join c d) 0 s (join c d') := by
    intro c d d' k hc r
    induction r with
    | stay ok => exact .stay (fits _ _ hc ok)
    | move _ m ok ih =>
      obtain ⟨i, hi, same⟩ := m
      refine .hidden ih ⟨.inr i, hi, fun j hj => ?_⟩ (fits _ _ hc ok)
      cases j with
      | inl j => rfl
      | inr j => exact same j fun e => hj (by rw [e])
  obtain ⟨k, p⟩ := links_joined al bl
  obtain ⟨l, q⟩ := links_joined ar br
  rw [join_eta h, join_eta g]
  exact (first ar p).trans (second bl q)

/-- If a row changes in one piece and some piece is on before and after, then one and the same piece
is on before and after. -/
theorem row_shared {f g : Fin (n + 3) → Bool} (hf : ∃ u, f u = true) (hg : ∃ u, g u = true)
    (near : ∀ u v, f u ≠ g u → f v ≠ g v → u = v) : ∃ u, f u = true ∧ g u = true := by
  obtain ⟨u, fu⟩ := hf
  obtain ⟨v, gv⟩ := hg
  cases gu : g u with
  | true => exact ⟨u, fu, gu⟩
  | false =>
    cases fv : f v with
    | true => exact ⟨v, fv, gv⟩
    | false =>
      have e : u = v := near u v (by rw [fu, gu]; simp) (by rw [fv, gv]; simp)
      rw [e, fv] at fu
      exact absurd fu (by simp)

/-- **The short rules say the same as the long ones.** Hidden helpers are free, and every solution
keeps its number of moves. -/
theorem rules_same : SamePuzzle (Legal (n := n)) (Written (rules n)) := by
  have fit : ∀ {s h}, Written (rules n) s h → Legal s := fun a => by
    obtain ⟨core, al, ar⟩ := written_iff.1 a
    exact legal_iff.2 ⟨core, al.some, ar.some⟩
  have fill : ∀ {s : Shown n → Bool} {u v : Fin (n + 3)}, Legal s → s (.left u) = true →
      s (.right v) = true → Written (rules n) s (join (toward u) (toward v)) := by
    intro s u v a hu hv
    exact written_iff.2 ⟨(legal_iff.1 a).1, links_toward (f := fun u => s (.left u)) hu,
      links_toward (f := fun v => s (.right v)) hv⟩
  have shared : ∀ {s t : Shown n → Bool}, Legal s → Legal t → OneMove s t →
      ∃ h, Written (rules n) s h ∧ Written (rules n) t h := by
    intro s t a b ⟨i, _, same⟩
    obtain ⟨u, su, tu⟩ := row_shared (f := fun u => s (.left u)) (g := fun u => t (.left u))
      a.someLeft b.someLeft fun u v hu hv => by
        have eu : Shown.left u = i := Classical.byContradiction fun ne => hu (same _ ne).symm
        have ev : Shown.left v = i := Classical.byContradiction fun ne => hv (same _ ne).symm
        exact Shown.left.inj (eu.trans ev.symm)
    obtain ⟨v, sv, tv⟩ := row_shared (f := fun u => s (.right u)) (g := fun u => t (.right u))
      a.someRight b.someRight fun u v hu hv => by
        have eu : Shown.right u = i := Classical.byContradiction fun ne => hu (same _ ne).symm
        have ev : Shown.right v = i := Classical.byContradiction fun ne => hv (same _ ne).symm
        exact Shown.right.inj (eu.trans ev.symm)
    exact ⟨_, fill a su sv, fill b tu tv⟩
  have finish : ∀ {s t : Shown n → Bool} {k : Nat}, Route Legal s k t → Legal t := by
    intro s t k r
    cases r <;> assumption
  refine ⟨fun s => ⟨fun a => ?_, fun ⟨h, a⟩ => fit a⟩, ?_⟩
  · obtain ⟨u, hu⟩ := a.someLeft
    obtain ⟨v, hv⟩ := a.someRight
    exact ⟨_, fill a hu hv⟩
  · intro k s h t g a b
    constructor
    · intro p
      clear b
      induction p with
      | stay a => exact .stay (fit a)
      | hidden _ _ _ ih => exact ih
      | visible _ m ok ih => exact .move ih m (fit ok)
    · intro r
      induction r generalizing g with
      | stay _ => exact helpers_joined a b
      | move r m ok ih =>
        obtain ⟨f, fs, ft⟩ := shared (finish r) ok m
        exact (Play.visible (ih f fs) m ft).trans (helpers_joined ft b)

/-! ### From the rules to the solid box -/

section boxes

variable {V : Type} {B : Box V} {law : (V → Bool) → (V → Bool) → Prop} {read : (V → Bool) → P}
  {a b c : B.Part → Place} {k : Nat}

/-- One part of the box slides by one cube. The box stays in order, and the shown parts obey the
rule `law`. -/
def Box.Slides (B : Box V) (law : (V → Bool) → (V → Bool) → Prop) (a b : B.Part → Place) : Prop :=
  B.Fits a ∧ B.Fits b ∧ (∃ p, Slide p a b) ∧ law (B.look a) (B.look b)

/-- Plays without visible slides obey every rule that allows to leave the shown parts alone. -/
theorem slides_still (refl : ∀ x, law x x) (p : B.Play a k b) (zero : k = 0) :
    Run (Box.Slides B law) (fun a => read (B.look a)) a 0 b ∧ B.look b = B.look a := by
  induction p with
  | stay _ => exact ⟨.stay, rfl⟩
  | @hidden k b c p before other move fits ih =>
    obtain ⟨t, e⟩ := ih zero
    have same := look_same move other
    exact ⟨.still t ⟨before.finish, fits, ⟨p, move⟩, by rw [same]; exact refl _⟩ (by rw [same]),
      same.trans e⟩
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- A play with one visible slide obeys the rule if the change that it shows does. -/
theorem slides_turn (refl : ∀ x, law x x) (p : B.Play a k b) (one : k = 1)
    (obeys : law (B.look a) (B.look b)) :
    (read (B.look b) = read (B.look a) →
        Run (Box.Slides B law) (fun a => read (B.look a)) a 0 b) ∧
      (read (B.look b) ≠ read (B.look a) →
        Run (Box.Slides B law) (fun a => read (B.look a)) a 1 b) := by
  induction p with
  | stay _ => exact absurd one (by omega)
  | @hidden k b c p before other move fits ih =>
    have same := look_same move other
    rw [same] at obeys
    obtain ⟨t, t'⟩ := ih one obeys
    have step : Box.Slides B law b c :=
      ⟨before.finish, fits, ⟨p, move⟩, by rw [same]; exact refl _⟩
    rw [same]
    exact ⟨fun e => .still (t e) step (by rw [same]), fun e => .still (t' e) step (by rw [same])⟩
  | @visible k b c v before move fits _ =>
    obtain ⟨t, e⟩ := slides_still (read := read) refl before (by omega)
    rw [← e] at obeys
    have step : Box.Slides B law b c := ⟨before.finish, fits, ⟨_, move⟩, obeys⟩
    rw [← e]
    exact ⟨fun h => .still t step h, fun h => .turn t step h⟩

/-- **A rule about the shown parts means the same for the box and for its puzzle.** -/
theorem slides_iff {R : (V → Bool) → Prop} (same : B.Same R) (refl : ∀ x, law x x)
    (fa : B.Fits a) (fb : B.Fits b) :
    Run (Box.Slides B law) (fun a => read (B.look a)) a k b ↔
      Run (Moves law R) read (B.look a) k (B.look b) := by
  constructor
  · intro p
    clear fb
    induction p with
    | stay => exact .stay
    | @still k b c _ h e ih =>
      obtain ⟨fb, fc, ⟨q, move⟩, ok⟩ := h
      by_cases shown : ∃ v, B.shown v = q
      · obtain ⟨v, rfl⟩ := shown
        have step := route_one ((same.solutions 1 b c _ _ fb fc (look_legal same fb).1
          (look_legal same fc).1).mp (.visible (.stay fb) move fc))
        exact .still ih ⟨(look_legal same fb).2, step.2, step.1, ok⟩ e
      · rw [look_same move fun v hv => shown ⟨v, hv⟩]
        exact ih
    | @turn k b c _ h e ih =>
      obtain ⟨fb, fc, ⟨q, move⟩, ok⟩ := h
      by_cases shown : ∃ v, B.shown v = q
      · obtain ⟨v, rfl⟩ := shown
        have step := route_one ((same.solutions 1 b c _ _ fb fc (look_legal same fb).1
          (look_legal same fc).1).mp (.visible (.stay fb) move fc))
        exact .turn ih ⟨(look_legal same fb).2, step.2, step.1, ok⟩ e
      · exact absurd (by simp only [look_same move fun v hv => shown ⟨v, hv⟩]) e
  · intro p
    have reach : ∀ {k t}, Run (Moves law R) read (B.look a) k t → ∀ b, B.Fits b → B.look b = t →
        Run (Box.Slides B law) (fun a => read (B.look a)) a k b := by
      intro k t p
      induction p with
      | stay =>
        intro b fb e
        have r : Route R (B.look a) 0 (B.look b) := by
          rw [e]
          exact .stay (look_legal same fa).2
        exact (slides_still refl ((same.solutions 0 a b _ _ fa fb (look_legal same fa).1
          (look_legal same fb).1).mpr r) rfl).1
      | @still k t u _ h e ih =>
        intro c fc ec
        obtain ⟨Rt, Ru, step, ok⟩ := h
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp Rt
        have lb := look_of rb
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay Rt) step Ru)
        have q := (slides_turn (law := law) (read := read) refl one rfl
          (by rw [ec, lb]; exact ok)).1 (by rw [ec, lb]; exact e)
        exact (ih b fb lb).trans q
      | @turn k t u _ h e ih =>
        intro c fc ec
        obtain ⟨Rt, Ru, step, ok⟩ := h
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp Rt
        have lb := look_of rb
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay Rt) step Ru)
        have q := (slides_turn (law := law) (read := read) refl one rfl
          (by rw [ec, lb]; exact ok)).2 (by rw [ec, lb]; exact e)
        exact (ih b fb lb).trans q
    exact reach p b fb rfl

end boxes

/-! ### One box for all puzzles with `n + 3` positions -/

/-- The list of the shown parts. -/
instance : Listed (Shown n) :=
  ⟨((fins (n + 3)).bind fun u => (fins (n + 2)).map (Shown.switch u)) ++
    ((fins (n + 3)).map .left ++ ((fins (n + 3)).map .right ++ [.latch, .button])), by
    intro x
    cases x with
    | switch u i =>
      exact List.mem_append.2 (Or.inl (List.mem_bind.2 ⟨u, fins_complete _ u,
        List.mem_map.2 ⟨i, fins_complete _ i, rfl⟩⟩))
    | left u =>
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl (List.mem_map.2
        ⟨u, fins_complete _ u, rfl⟩))))
    | right v =>
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_append.2
        (Or.inl (List.mem_map.2 ⟨v, fins_complete _ v, rfl⟩))))))
    | latch => simp
    | button => simp⟩

theorem size_shown : size (Shown n) = (n + 3) * (n + 2) + 2 * (n + 3) + 2 := by
  have bind : ∀ l : List (Fin (n + 3)),
      (l.bind fun u => (fins (n + 2)).map (Shown.switch u)).length = l.length * (n + 2) := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_map, fins_length, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  show (((fins (n + 3)).bind fun u => (fins (n + 2)).map (Shown.switch u)) ++
    ((fins (n + 3)).map .left ++ ((fins (n + 3)).map .right ++ [.latch, .button])) :
      List (Shown n)).length = _
  simp only [List.length_append, bind, List.length_map, fins_length, List.length_cons,
    List.length_nil]
  omega

/-- The box. It has one plate for every piece and one rod for every rule. -/
noncomputable abbrev latchBox (n : Nat) : Box (Shown n) := box (rules n)

/-- The position that the box shows. -/
noncomputable def place (name : Fin (n + 3) → P) (a : (latchBox n).Part → Place) : P :=
  reading name ((latchBox n).look a)

/-- An arrangement of the box in which the switch plates stand as `σ` says. -/
def Ready (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a : (latchBox n).Part → Place) : Prop :=
  (latchBox n).Fits a ∧ Set σ ((latchBox n).look a)

/-- The box with the house rule `law` is the puzzle `Z` when its switch plates stand as `σ` says.
It shows every position. Plays of the box are solutions of the puzzle and keep the number of
moves, from every arrangement to every arrangement. -/
structure Becomes (law : (Shown n → Bool) → (Shown n → Bool) → Prop)
    (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, Ready σ a ∧ place name a = p
  same : ∀ k a b, Ready σ a → Ready σ b →
    (Run (Box.Slides (latchBox n) law) (place name) a k b ↔
      Z.Route (place name a) k (place name b))

theorem box_same : (latchBox n).Same Legal :=
  (rules_box (rules n) rules_small rules_same).1

/-- From the machine to the box. -/
theorem becomes {law : (Shown n → Bool) → (Shown n → Bool) → Prop} {name : Fin (n + 3) → P}
    {Z : Puzzle P} (refl : ∀ x, law x x) (onto : ∀ p, ∃ u, name u = p)
    {σ : Fin (n + 3) → Fin (n + 2) → Bool}
    (plays : ∀ {s t : Shown n → Bool}, Legal s → Legal t → Set σ s → Set σ t → ∀ k,
      (Run (Moves law Legal) (reading name) s k t ↔ Z.Route (reading name s) k (reading name t))) :
    Becomes law σ name Z := by
  constructor
  · intro p
    obtain ⟨u, hu⟩ := onto p
    obtain ⟨a, fits, shown⟩ := (box_same.positions (calm σ u)).mp (calm_legal σ u)
    have look : (latchBox n).look a = calm σ u := look_of shown
    refine ⟨a, ⟨fits, fun v i => by rw [look]; rfl⟩, ?_⟩
    show name (seen ((latchBox n).look a)) = p
    rw [look, calm_seen, hu]
  · intro k a b ha hb
    exact (slides_iff (read := reading name) box_same refl ha.1 hb.1).trans
      (plays (look_legal box_same ha.1).2 (look_legal box_same hb.1).2 ha.2 hb.2 k)

theorem kept_refl (s : Shown n → Bool) : Kept s s := fun _ _ => rfl

theorem wheel_refl (s : Shown n → Bool) : Wheel s s := ⟨kept_refl s, Or.inl rfl⟩

/-- **With its latch the box is the puzzle.** Every puzzle with `n + 3` positions or fewer, also
one with moves that can't be reversed. -/
theorem latch_box {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) (latch : ∀ s t, law s t → Latch s t)
    {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Becomes law (code name Z) name Z :=
  becomes (fun s => wheel s s (wheel_refl s)) onto fun hs ht sσ tσ k =>
    latch_plays wheel latch onto Z hs ht sσ tσ k

/-- **Without its latch the box is the puzzle with every move made reversible.** -/
theorem free_box {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Becomes Kept (code name Z) name (both Z) :=
  becomes kept_refl onto fun hs ht sσ tσ k => free_plays onto Z hs ht sσ tσ k

/-- A setting turns the box into one puzzle only. -/
theorem Becomes.one {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {name : Fin (n + 3) → P} {Y Z : Puzzle P}
    (h : Becomes law σ name Y) (h' : Becomes law σ name Z) (p q : P) (m : Y.move p q) :
    Z.move p q := by
  obtain ⟨a, ha, ea⟩ := h.shows p
  obtain ⟨b, hb, eb⟩ := h.shows q
  have r := (h'.same 1 a b ha hb).mp ((h.same 1 a b ha hb).mpr (by
    rw [ea, eb]
    exact .move .stay m))
  rw [ea, eb] at r
  cases r with
  | move r m =>
    cases r
    exact m

/-- **The latch is needed exactly when some move can't be reversed.** -/
theorem free_iff {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Becomes Kept (code name Z) name Z ↔ Z.Undoable := by
  constructor
  · intro h p q m
    exact (free_box onto Z).one h q p (Or.inr m)
  · intro back
    have same : ∀ {k p q}, (both Z).Route p k q ↔ Z.Route p k q := by
      intro k p q
      constructor <;> intro r
      · induction r with
        | stay => exact .stay
        | move _ m ih => exact .move ih (m.elim id (back _ _))
      · induction r with
        | stay => exact .stay
        | move _ m ih => exact .move ih (Or.inl m)
    have h := free_box onto Z
    exact ⟨h.shows, fun k a b ha hb => (h.same k a b ha hb).trans same⟩

theorem box_parts : size (latchBox n).Part = 3 * ((n + 3) * (n + 3)) + 4 * n + 4 := by
  have h : (n + 3) * (n + 3) = (n + 3) * (n + 2) + (n + 3) := Nat.mul_succ _ _
  have h' : size (Helper n) = n + n := by rw [size_sum, size_fin]
  rw [(rules_box (rules n) rules_small rules_same).2.2.2, size_shown, h', rules_length, h]
  omega

/-- **One box with one latch for every puzzle with `N = n + 3` positions or fewer, reversible or
not.** The box has `3 N ^ 2 + 4 N - 8` solid parts, one connected block each. It can be put together
from above after one level cut. For every puzzle there is a setting of the switch plates such that
* the box with its latch is the puzzle, and the exact rule for the latch does not matter,
* the box without its latch is the puzzle with every move made reversible,
* so the latch is needed exactly when some move can't be reversed. -/
theorem one_latch (n : Nat) :
    size (latchBox n).Part = 3 * ((n + 3) * (n + 3)) + 4 * n + 4 ∧
    (∃ lo hi : Place, (latchBox n).Made lo hi) ∧
    (∀ a, (latchBox n).Fits a →
      (∀ p, Whole (piece (rules n) a p)) ∧ Lifts (piece (rules n) a) Piece.turn) ∧
    ∀ (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) → ∀ Z : Puzzle P,
      ∃ σ : Fin (n + 3) → Fin (n + 2) → Bool,
        (∀ law, (∀ s t, Wheel s t → law s t) → (∀ s t, law s t → Latch s t) →
          Becomes law σ name Z) ∧
        Becomes Kept σ name (both Z) ∧
        (Becomes Kept σ name Z ↔ Z.Undoable) :=
  ⟨box_parts, ⟨_, _, (rules_box (rules n) rules_small rules_same).2.2.1⟩,
    fun _ fits => box_opens rules_small fits, fun _ name onto Z =>
      ⟨code name Z, fun _ wheel latch => latch_box wheel latch onto Z, free_box onto Z,
        free_iff onto Z⟩⟩

/-- **Every finite puzzle is a box of solid blocks with one latch.** -/
theorem every_puzzle [Listed P] (p : P) (Z : Puzzle P) :
    ∃ (n : Nat) (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool),
      n = size P ∧ Becomes Latch σ name Z := by
  have onto : ∀ q, ∃ u : Fin (size P + 3), (Listed.all[u.val]?).getD p = q := by
    intro q
    obtain ⟨i, hi⟩ := List.mem_iff_get?.mp (Listed.complete q)
    have lt : i < size P := (List.getElem?_eq_some.mp (by rw [← List.get?_eq_getElem?]; exact hi)).1
    refine ⟨⟨i, by omega⟩, ?_⟩
    show (Listed.all[i]?).getD p = q
    rw [← List.get?_eq_getElem?, hi]
    rfl
  exact ⟨size P, _, _, rfl, latch_box (fun _ _ => wheel_latch) (fun _ _ h => h) onto Z⟩

/-- **The box is solved like the puzzle.** Take any arrangement and any goal. The box can reach the
goal with exactly `k` moves if and only if the puzzle can. So the box has a solution exactly when
the puzzle has one, the shortest solutions are equally long, and the only dead ends of the box are
the dead ends of the puzzle. -/
theorem goals_alike {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {name : Fin (n + 3) → P} {Z : Puzzle P}
    (h : Becomes law σ name Z) (goal : P → Prop) {a : (latchBox n).Part → Place} (ha : Ready σ a)
    (k : Nat) :
    (∃ b, Ready σ b ∧ goal (place name b) ∧
      Run (Box.Slides (latchBox n) law) (place name) a k b) ↔
      ∃ q, goal q ∧ Z.Route (place name a) k q := by
  constructor
  · intro ⟨b, hb, g, r⟩
    exact ⟨_, g, (h.same k a b ha hb).mp r⟩
  · intro ⟨q, g, r⟩
    obtain ⟨b, hb, e⟩ := h.shows q
    exact ⟨b, hb, e ▸ g, (h.same k a b ha hb).mpr (e.symm ▸ r)⟩

/-! ### Some part has to work one way only -/

/-- If every step can be made backwards, then every play can be. -/
theorem Run.back {step : S → S → Prop} {read : S → P} (fair : ∀ a b, step a b → step b a)
    {a b : S} {k : Nat} (p : Run step read a k b) : Run step read b k a := by
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    have q := (Run.one (fair _ _ h) e.symm).trans ih
    rwa [Nat.zero_add] at q
  | turn _ h e ih =>
    have q := (Run.turn .stay (fair _ _ h) fun c => e c.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- **Solid parts alone can't make a one-way move.** Take any box of solid parts and any house rule
that allows every slide also backwards. The parts may have any shape and any number. Take any
reading, and look only at the arrangements that we want. If the box is the puzzle `Z`, then all
moves of `Z` can be reversed. -/
theorem one_way_needed {V : Type} {B : Box V} {law : (V → Bool) → (V → Bool) → Prop}
    (fair : ∀ s t, law s t → law t s) {ready : (B.Part → Place) → Prop}
    {read : (B.Part → Place) → P} {Z : Puzzle P} (shows : ∀ p, ∃ a, ready a ∧ read a = p)
    (same : ∀ k a b, ready a → ready b →
      (Run (Box.Slides B law) read a k b ↔ Z.Route (read a) k (read b))) : Z.Undoable := by
  intro p q m
  obtain ⟨a, ha, rfl⟩ := shows p
  obtain ⟨b, hb, rfl⟩ := shows q
  have back := Run.back (fun a b ⟨fa, fb, ⟨p, move⟩, ok⟩ => ⟨fb, fa, ⟨p, slide_symm move⟩,
    fair _ _ ok⟩) ((same 1 a b ha hb).mpr (.move .stay m))
  have r := (same 1 b a hb ha).mp back
  cases r with
  | move r m =>
    cases r
    exact m

/-! ### The number of switches

`start`, `split_length`, `names_needed`, `settings`, `settings_length`, `mem_settings` and
`switches_for_words` are copied from `SwitchCount.lean`. -/

/-- The word that starts with the letter `b` and goes on with the word `x`. -/
def start {a : Nat} (b : Bool) (x : Fin a → Bool) : Fin (a + 1) → Bool := Fin.cases b x

/-- Every entry of a list passes a test or fails it. -/
theorem split_length {C : Type} (p : C → Bool) : ∀ l : List C,
    (l.filter p).length + (l.filter fun c => !p c).length = l.length
  | [] => rfl
  | c :: l => by
    have ih := split_length p l
    cases h : p c
    · rw [List.filter_cons_of_neg (by rw [h]; simp), List.filter_cons_of_pos (by rw [h]; rfl),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by rw [h]; simp),
        List.length_cons, List.length_cons]
      omega

open Classical in
/-- **Words need names.** There are `2 ^ a` words of `a` letters, each letter on or off. If
different words have different names, then a list with all the names has at least `2 ^ a`
entries. -/
theorem names_needed : ∀ (a : Nat) {C : Type} (f : (Fin a → Bool) → C) (all : List C),
    (∀ x y, f x = f y → x = y) → (∀ x, f x ∈ all) → 2 ^ a ≤ all.length
  | 0, _, f, all, _, mem => by
    have h := mem fun k => k.elim0
    cases all with
    | nil => exact absurd h (List.not_mem_nil _)
    | cons c l => rw [List.length_cons]; exact Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, C, f, all, inj, mem => by
    have tail : ∀ (b : Bool) (x y : Fin a → Bool), start b x = start b y → x = y := by
      intro b x y h
      funext i
      exact congrFun h i.succ
    have head : ∀ x y : Fin a → Bool, start true x ≠ start false y := by
      intro x y h
      exact Bool.noConfusion (congrFun h 0)
    let p : C → Bool := fun c => decide (∃ x, f (start true x) = c)
    have h1 := names_needed a (fun x => f (start true x)) (all.filter p)
      (fun x y h => tail _ _ _ (inj _ _ h))
      (fun x => List.mem_filter.2 ⟨mem _, decide_eq_true ⟨x, rfl⟩⟩)
    have h2 := names_needed a (fun x => f (start false x)) (all.filter fun c => !p c)
      (fun x y h => tail _ _ _ (inj _ _ h))
      (fun x => List.mem_filter.2 ⟨mem _, by
        have no : ¬ ∃ y, f (start true y) = f (start false x) :=
          fun ⟨y, h⟩ => head y x (inj _ _ h)
        show (!decide (∃ y, f (start true y) = f (start false x))) = true
        rw [decide_eq_false no]
        rfl⟩)
    have h3 := split_length p all
    rw [Nat.pow_succ]
    omega

open Classical in
/-- All settings of the switches in a list. Every other switch is off. -/
noncomputable def settings : List S → List (S → Bool)
  | [] => [fun _ => false]
  | a :: l => (settings l).map (fun f s => if s = a then false else f s) ++
      (settings l).map (fun f s => if s = a then true else f s)

theorem settings_length : ∀ l : List S, (settings l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    simp only [settings, List.length_append, List.length_map, List.length_cons, settings_length l,
      Nat.pow_succ]
    omega

open Classical in
/-- A setting is in the list when it only turns on switches of the list. -/
theorem mem_settings : ∀ (l : List S) (f : S → Bool), (∀ s, f s = true → s ∈ l) → f ∈ settings l
  | [], f, h => by
    have e : f = fun _ => false := by
      funext s
      cases hs : f s with
      | false => rfl
      | true => exact absurd (h s hs) (List.not_mem_nil _)
    rw [e]
    exact List.mem_cons_self _ _
  | a :: l, f, h => by
    have ih := mem_settings l (fun s => if s = a then false else f s) (by
      intro s hs
      have hs' : (if s = a then false else f s) = true := hs
      by_cases e : s = a
      · rw [if_pos e] at hs'
        exact Bool.noConfusion hs'
      · rw [if_neg e] at hs'
        exact (List.mem_cons.1 (h s hs')).resolve_left e)
    refine List.mem_append.2 ?_
    cases ha : f a with
    | false =>
      refine Or.inl (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]
    | true =>
      refine Or.inr (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]

/-- **Switches are needed for words.** If different words of `a` letters have different settings of
the switches, then there are at least `a` switches. -/
theorem switches_for_words [Listed S] {a : Nat} (f : (Fin a → Bool) → S → Bool)
    (inj : ∀ x y, f x = f y → x = y) : a ≤ size S := by
  have h := names_needed a f (settings Listed.all) inj
    (fun x => mem_settings _ _ fun s _ => Listed.complete s)
  rw [settings_length] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 h

theorem other_inj {u : Fin (n + 3)} {i j : Fin (n + 2)} (h : other u i = other u j) : i = j := by
  have e := congrArg Fin.val h
  unfold other at e
  apply Fin.ext
  split at e <;> split at e <;> simp only at e <;> omega

/-- The number of the `i`-th position other than `u`. -/
def slot (u : Fin (n + 3)) (i : Fin (n + 2)) : Fin ((n + 3) * (n + 2)) :=
  ⟨u.val * (n + 2) + i.val, by
    have h : (u.val + 1) * (n + 2) ≤ (n + 3) * (n + 2) := Nat.mul_le_mul_right _ u.isLt
    rw [Nat.succ_mul] at h
    omega⟩

theorem slot_onto (k : Fin ((n + 3) * (n + 2))) : ∃ u i, slot (n := n) u i = k := by
  have h := Nat.div_add_mod k.val (n + 2)
  refine ⟨⟨k.val / (n + 2), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm _ _))⟩,
    ⟨k.val % (n + 2), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
  show k.val / (n + 2) * (n + 2) + k.val % (n + 2) = k.val
  rw [Nat.mul_comm]
  exact h

/-- The puzzle that a table describes. -/
def wired (x : Fin ((n + 3) * (n + 2)) → Bool) : Puzzle (Fin (n + 3)) where
  move p q := ∃ i, other p i = q ∧ x (slot p i) = true
  changes p := fun ⟨i, e, _⟩ => other_ne p i e

theorem wired_inj {x y : Fin ((n + 3) * (n + 2)) → Bool}
    (h : ∀ p q, (wired x).move p q ↔ (wired y).move p q) : x = y := by
  funext k
  obtain ⟨u, i, rfl⟩ := slot_onto k
  have one : ∀ {x y : Fin ((n + 3) * (n + 2)) → Bool},
      (∀ p q, (wired x).move p q → (wired y).move p q) → x (slot u i) = true →
      y (slot u i) = true := by
    intro x y h on
    obtain ⟨j, e, on'⟩ := h u (other u i) ⟨i, rfl, on⟩
    exact other_inj e ▸ on'
  cases a : x (slot u i) with
  | true => exact (one (fun p q => (h p q).1) a).symm
  | false =>
    cases b : y (slot u i) with
    | false => rfl
    | true => exact absurd (one (fun p q => (h p q).2) b) (by rw [a]; simp)

/-- **No machine has fewer switches.** Let `plays σ Z` mean that some machine is the puzzle `Z` when
its switches stand as `σ` says. The machine may be anything at all. Every setting gives one puzzle
at most. If every puzzle on `N = n + 3` positions is played with some setting, then there are at
least `N (N - 1)` switches. Our box has exactly this number. -/
theorem switches_least [Listed S] (plays : (S → Bool) → Puzzle (Fin (n + 3)) → Prop)
    (one : ∀ {σ Y Z}, plays σ Y → plays σ Z → ∀ p q, Y.move p q → Z.move p q)
    (all : ∀ Z, ∃ σ, plays σ Z) : (n + 3) * (n + 2) ≤ size S := by
  refine switches_for_words (fun x => Classical.choose (all (wired x))) fun x y e => ?_
  have hx := Classical.choose_spec (all (wired x))
  have hy := Classical.choose_spec (all (wired y))
  have e' : Classical.choose (all (wired x)) = Classical.choose (all (wired y)) := e
  rw [e'] at hx
  exact wired_inj fun p q => ⟨one hx hy p q, one hy hx p q⟩

end OneLatch

#print axioms OneLatch.one_latch
#print axioms OneLatch.every_puzzle
#print axioms OneLatch.goals_alike
#print axioms OneLatch.one_way_needed
#print axioms OneLatch.switches_least
#print axioms OneLatch.latch_plays
#print axioms OneLatch.free_plays
#print axioms OneLatch.rules_same
#print axioms OneLatch.slides_iff
