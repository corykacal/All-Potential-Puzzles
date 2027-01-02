-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A snap with two landscapes is the latch.

Prepend `PlatesOnRods.lean`, `OneLatch.lean`, `Motion.lean` and `LimitedPush.lean`.

`OneLatch.lean` builds every finite puzzle from sliding solids and one latch. The latch goes in, and
it comes out only while a button is in. There the latch is a house rule. Here a spring does it. The
latch plate snaps between two wells, out and in. The landscape depends on the button, and the hand
can do only a limited work in each push.

* `latch_pair`. Exactly which two landscapes will do. With the button out the hand must get the
  latch in and must not get it out. With the button in the hand must get it out. Nothing else
  matters.
* `snap_box`. Two such landscapes exist, and the box of sliding solids with this snap plays every
  puzzle. Without the button the hand is too weak to open the latch.
* `one_landscape_box`. Latch and button together can also be one fixed landscape with four wells.

What is not covered. The button moves freely in the first two theorems. Energy that changes while
the button moves is not counted there. How a push reaches the latch plate inside the box is not
treated.
-/

namespace PushLatch
open PlatesOnRods OneLatch LimitedPush

variable {n : Nat}

/-- The latch plate snaps. `S b` is its landscape while the button is in place `b`. The well `true`
means that the latch is in. -/
def snapLaw (S : Bool → Springs Int Bool) (F : Int) (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ (t .latch ≠ s .latch →
    (S (s .button)).Snap ((S (s .button)).height ((S (s .button)).well (s .latch)) + F)
      (s .latch) (t .latch))

/-- The hand brings the latch from `v` to `w` while the button is in place `b`. -/
def Can (S : Bool → Springs Int Bool) (F : Int) (b v w : Bool) : Prop :=
  (S b).Snap ((S b).height ((S b).well v) + F) v w

/-- An arrangement with given places of latch and button. -/
def put (l b : Bool) : Shown n → Bool
  | .latch => l
  | .button => b
  | _ => false

/-- **Which pairs of landscapes are a latch.** -/
theorem latch_pair (S : Bool → Springs Int Bool) (F : Int) :
    ((∀ s t : Shown n → Bool, Wheel s t → snapLaw S F s t) ∧
      (∀ s t : Shown n → Bool, snapLaw S F s t → Latch s t)) ↔
    Can S F false false true ∧ Can S F true true false ∧ ¬ Can S F false true false := by
  constructor
  · intro ⟨a, b⟩
    refine ⟨?_, ?_, fun c => ?_⟩
    · exact (a (put false false) (put true false) ⟨fun _ _ => rfl, Or.inr rfl⟩).2
        (by simp [put])
    · exact (a (put true true) (put false true) ⟨fun _ _ => rfl, Or.inr rfl⟩).2
        (by simp [put])
    · have := (b (put true false) (put false false) ⟨fun _ _ => rfl, fun _ => c⟩).2 rfl rfl
      exact absurd this (by simp [put])
  · intro ⟨a, b, c⟩
    refine ⟨fun s t ⟨k, h⟩ => ⟨k, fun ne => ?_⟩, fun s t ⟨k, h⟩ => ⟨k, fun x y => ?_⟩⟩
    · rcases h with h | h
      · exact absurd (Prod.mk.inj h).1 ne
      · show Can S F (s .button) (s .latch) (t .latch)
        revert h ne
        cases s .latch <;> cases s .button <;> cases t .latch <;> cases t .button <;>
          simp [next, a, b]
    · have h := h (by rw [x, y]; decide)
      rw [x, y] at h
      cases e : s .button with
      | true => rfl
      | false => rw [e] at h; exact absurd h c

/-- Two landscapes that do it. With the button out the latch is one lower inside than outside. -/
theorem pair_exists : ∃ (S : Bool → Springs Int Bool) (F : Int),
    Can S F false false true ∧ Can S F true true false ∧ ¬ Can S F false true false := by
  obtain ⟨A, a, ha⟩ := humps (fun w : Bool => if w then (0 : Int) else 1) (fun _ _ => 2)
    (fun _ _ => rfl) (by intro a b _; revert a b; decide)
  obtain ⟨B, b, hb⟩ := humps (fun _ : Bool => (0 : Int)) (fun _ _ => 1)
    (fun _ _ => rfl) (by intro a b _; revert a b; decide)
  refine ⟨fun x => if x then B else A, 1, ?_, ?_, ?_⟩
  · exact (ha _ _ _ (by decide)).2 (by show 2 ≤ A.height (A.well false) + 1; rw [a]; decide)
  · exact (hb _ _ _ (by decide)).2 (by show 1 ≤ B.height (B.well true) + 1; rw [b]; decide)
  · intro h
    have := (ha _ _ _ (by decide)).1 h
    have this : 2 ≤ A.height (A.well true) + 1 := this
    rw [a] at this
    exact absurd this (by decide)

/-- **One snap and sliding solids play every finite puzzle.** -/
theorem snap_box (n : Nat) : ∃ (S : Bool → Springs Int Bool) (F : Int),
    ∀ (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) → ∀ Z : Puzzle P,
      ∃ σ : Fin (n + 3) → Fin (n + 2) → Bool, Becomes (snapLaw S F) σ name Z := by
  obtain ⟨S, F, h⟩ := pair_exists
  have h := (latch_pair (n := n) S F).2 h
  refine ⟨S, F, fun P name onto Z => ?_⟩
  obtain ⟨σ, a, _⟩ := (one_latch n).2.2.2 P name onto Z
  exact ⟨σ, a _ h.1 h.2⟩

/-- Latch and button move in one fixed landscape. Its wells are the four places of the two. -/
def fixedLaw (S : Springs Int (Bool × Bool)) (F : Int) (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ ((t .latch, t .button) = (s .latch, s .button) ∨
    S.Snap (S.height (S.well (s .latch, s .button)) + F) (s .latch, s .button)
      (t .latch, t .button))

/-- **Latch and button can be one fixed landscape.** One-way moves arise although nothing but the
hand changes anything. -/
theorem one_landscape_box (n : Nat) : ∃ (S : Springs Int (Bool × Bool)) (F : Int),
    ∀ (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) → ∀ Z : Puzzle P,
      ∃ σ : Fin (n + 3) → Fin (n + 2) → Bool, Becomes (fixedLaw S F) σ name Z := by
  obtain ⟨S, F, _, h⟩ := humps_play
    (fun v w : Bool × Bool => ¬ (v = (true, false) ∧ w.1 = false))
    (fun v => if v = (true, false) then 0 else 1) 1
    (fun (a, b) => by cases a <;> cases b <;> decide)
    (fun (a, b) => by cases a <;> cases b <;> decide)
    (fun (a, b) (c, d) => by cases a <;> cases b <;> cases c <;> cases d <;> decide)
  refine ⟨S, F, fun P name onto Z => ?_⟩
  obtain ⟨σ, a, _⟩ := (one_latch n).2.2.2 P name onto Z
  refine ⟨σ, a _ ?_ ?_⟩
  · intro s t ⟨k, w⟩
    refine ⟨k, w.imp id fun w => ?_⟩
    rw [w]
    refine (h _ _ ?_).2 ?_
    · cases s .latch <;> cases s .button <;> decide
    · cases s .latch <;> cases s .button <;> decide
  · intro s t ⟨k, w⟩
    refine ⟨k, fun x y => ?_⟩
    rcases w with w | w
    · have := (Prod.mk.inj w).1; rw [x, y] at this; exact absurd this (by decide)
    · have := (h _ _ (by rw [x, y]; simp)).1 w
      cases e : s .button with
      | true => rfl
      | false => rw [x, y, e] at this; exact absurd ⟨rfl, rfl⟩ this

end PushLatch

#print axioms PushLatch.latch_pair
#print axioms PushLatch.snap_box
#print axioms PushLatch.one_landscape_box
