-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One hidden magnet can be the latch of every finite puzzle.

Prepend `PlatesOnRods.lean` and `OneLatch.lean`.

`OneLatch.lean` plays every finite puzzle, also one with one-way moves, with a box of sliding solids
and one latch. The latch there is a house rule: it comes out only while the button is in. Here
nobody has to keep a rule. The latch plate is a magnet, and no hand touches it. A second magnet, the
driver, lies outside of the box and is moved by the hand. The driver pushes the latch in with
strength 2. The button plate pushes it out with strength 1. With no push the latch stays. The
number 2 and the number 1 stand for any strong and any weaker push (`latch_iff` in `Magnets.lean`).

What is proved:

* `Solids.same`. Take any box, or anything else with single slides, a latch and a button. Between
  states in which the magnet rests, the version with the magnet has the same plays as the version
  with the latch rule, with the same number of visible changes.
* `one_magnet`. So for every number N of positions from 3 on, one closed box of sliding solids with
  one magnet as its latch plate plays every puzzle with at most N positions after its switches are
  set, one-way moves included.

The magnet is in a hurry. It goes over as soon as it wants to and the solids leave room, and the
hand waits for that. It may also be held back by the solids for a while and go over later. The
proof covers both.

What was known. The box and its latch rule are those of `OneLatch.lean`. That a magnet with two
thresholds remembers is classical. No earlier source was found for the theorem. The search was
short.

What is not covered. The push is a fixed number and does not depend on distance. Friction is not
treated, nor the pull of the driver on other parts, nor the force that the hand needs. The button
plate is assumed to push the latch through the walls between them. That the switches rest is a house
rule as before. Nothing turns.
-/

namespace MagnetLatch
open PlatesOnRods OneLatch

variable {P S : Type} {n : Nat}

/-- The magnet wants to flip. The driver `p` pushes it on with strength 2, and the button pushes it
off with strength 1 (`Magnets.latch_iff`). `l` is the place of the magnet and `b` the button. -/
def Want (p l b : Bool) : Prop := (l = false ∧ p = true) ∨ (l = true ∧ p = false ∧ b = true)

/-- What a box of solids gives: states, single slides, and the places of its latch plate and of its
button plate. -/
structure Solids (S : Type) where
  slide : S → S → Prop
  latch : S → Bool
  button : S → Bool

/-- The magnet is at rest. It doesn't want to flip, or the solids hold it. -/
def Solids.Calm (B : Solids S) (s : S × Bool) : Prop :=
  Want s.2 (B.latch s.1) (B.button s.1) → ∀ t, B.slide s.1 t → B.latch t = B.latch s.1

/-- One step of the box whose latch plate is a magnet. The hand waits until the magnet rests. Then
it slides one part other than the latch, or it moves the driver outside of the box. The latch
slides only when the magnet wants to flip, and nobody touches it. -/
inductive Solids.Step (B : Solids S) : S × Bool → S × Bool → Prop
  | hand {s t p} : B.Calm (s, p) → B.slide s t → B.latch t = B.latch s → B.Step (s, p) (t, p)
  | driver {s p} : B.Calm (s, p) → B.Step (s, p) (s, !p)
  | magnet {s t p} : Want p (B.latch s) (B.button s) → B.slide s t → B.latch t ≠ B.latch s →
      B.Step (s, p) (t, p)

/-- A slide that obeys the rule of the latch. -/
def Solids.Ruled (B : Solids S) (s t : S) : Prop :=
  B.slide s t ∧ (B.latch s = true → B.latch t = false → B.button s = true)

/-- **The magnet keeps the rule of the latch.** -/
theorem Solids.keeps (B : Solids S) (read : S → P) {s t : S × Bool} {k : Nat}
    (p : Run B.Step (fun s => read s.1) s k t) : Run B.Ruled read s.1 k t.1 := by
  have one : ∀ {u v : S × Bool}, B.Step u v → u.1 = v.1 ∨ B.Ruled u.1 v.1 := by
    intro u v h
    cases h with
    | hand _ h e => exact .inr ⟨h, fun a b => by rw [e, a] at b; exact absurd b (by decide)⟩
    | driver => exact .inl rfl
    | magnet w h e =>
      refine .inr ⟨h, fun a _ => ?_⟩
      rcases w with ⟨w, _⟩ | ⟨_, _, w⟩
      · rw [a] at w; exact absurd w (by decide)
      · exact w
  induction p with
  | stay => exact .stay
  | @still k b c _ h e ih =>
    rcases one h with h | h
    · rw [← h]; exact ih
    · exact .still ih h e
  | @turn k b c _ h e ih =>
    rcases one h with h | h
    · exact absurd (by show read c.1 = read b.1; rw [h]) e
    · exact .turn ih h e

/-- **Whatever the latch can do, the magnet does.** -/
theorem Solids.does (B : Solids S) (read : S → P) {s t : S} {k : Nat}
    (p : Run B.Ruled read s k t) :
    Run B.Step (fun s => read s.1) (s, B.latch s) k (t, B.latch t) := by
  have calm : ∀ s, B.Calm (s, B.latch s) := fun s w => by
    rcases w with ⟨a, b⟩ | ⟨a, b, _⟩
    · exact absurd (a.symm.trans b) (by decide)
    · exact absurd (a.symm.trans b) (by decide)
  have one : ∀ {u v : S}, B.Ruled u v → (B.latch v = B.latch u ∧
      B.Step (u, B.latch u) (v, B.latch v)) ∨ (B.Step (u, B.latch u) (u, B.latch v) ∧
      B.Step (u, B.latch v) (v, B.latch v)) := by
    intro u v ⟨h, r⟩
    by_cases e : B.latch v = B.latch u
    · refine .inl ⟨e, ?_⟩
      rw [e]
      exact .hand (calm u) h e
    · have n : B.latch v = !B.latch u := by
        cases a : B.latch u <;> cases b : B.latch v <;> simp_all
      refine .inr ⟨?_, .magnet ?_ h e⟩
      · rw [n]; exact .driver (calm u)
      · cases a : B.latch u with
        | false => rw [a] at n; exact .inl ⟨rfl, n⟩
        | true => rw [a] at n; exact .inr ⟨rfl, n, r a n⟩
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    rcases one h with ⟨_, h⟩ | ⟨h, h'⟩
    · exact .still ih h e
    · exact .still (.still ih h rfl) h' e
  | turn _ h e ih =>
    rcases one h with ⟨_, h⟩ | ⟨h, h'⟩
    · exact .turn ih h e
    · exact .turn (.still ih h rfl) h' e

/-- From rest the driver alone can be brought to the place of the latch. -/
theorem Solids.ready (B : Solids S) (read : S → P) {s : S × Bool} (c : B.Calm s) :
    Run B.Step (fun s => read s.1) s 0 (s.1, B.latch s.1) ∧
      Run B.Step (fun s => read s.1) (s.1, B.latch s.1) 0 s := by
  obtain ⟨s, p⟩ := s
  by_cases e : p = B.latch s
  · subst e; exact ⟨.stay, .stay⟩
  · have n : B.latch s = !p := by cases p <;> cases h : B.latch s <;> simp_all
    have m : p = !B.latch s := by rw [n, Bool.not_not]
    refine ⟨.still .stay (by rw [n]; exact .driver c) rfl, .still .stay ?_ rfl⟩
    have h : B.Step (s, B.latch s) (s, !B.latch s) := .driver fun w => by
      rcases w with ⟨a, b⟩ | ⟨a, b, _⟩ <;> exact absurd (a.symm.trans b) (by decide)
    rw [← m] at h
    exact h

/-- **A magnet instead of the latch.** Between states in which the magnet rests, the box with the
magnet has the same plays as the box with the latch, with the same number of changes. -/
theorem Solids.same (B : Solids S) (read : S → P) {s t : S × Bool} {k : Nat} (cs : B.Calm s)
    (ct : B.Calm t) : Run B.Step (fun s => read s.1) s k t ↔ Run B.Ruled read s.1 k t.1 := by
  refine ⟨B.keeps read, fun p => ?_⟩
  have q := ((B.ready read cs).1.trans (B.does read p)).trans (B.ready read ct).2
  rwa [Nat.zero_add, Nat.add_zero] at q

/-- The box of `OneLatch.lean`. The switch plates stay as they are. -/
noncomputable def solids (n : Nat) : Solids ((latchBox n).Part → Place) where
  slide := Box.Slides (latchBox n) Kept
  latch a := (latchBox n).look a .latch
  button a := (latchBox n).look a .button

/-- **Solids and one magnet play every finite puzzle.** For every number of positions from 3 on
there is one closed box of sliding solids. Its latch plate is a magnet that no hand touches, and the
driver is a second magnet outside of the box. For every puzzle `Z` with at most `n + 3` positions,
also one with one-way moves, the switches can be set such that the box shows every position at rest,
and between any two states of rest it has a play with `k` changes exactly when the puzzle has a
solution with `k` moves. -/
theorem one_magnet (n : Nat) (name : Fin (n + 3) → P) (onto : ∀ p, ∃ u, name u = p)
    (Z : Puzzle P) : ∃ σ : Fin (n + 3) → Fin (n + 2) → Bool,
      (∀ p, ∃ s, Ready σ s.1 ∧ (solids n).Calm s ∧ place name s.1 = p) ∧
      ∀ k s t, Ready σ s.1 → Ready σ t.1 → (solids n).Calm s → (solids n).Calm t →
        (Run (solids n).Step (fun s => place name s.1) s k t ↔
          Z.Route (place name s.1) k (place name t.1)) := by
  have h := latch_box (law := Latch) (fun _ _ => wheel_latch) (fun _ _ h => h) onto Z
  refine ⟨code name Z, fun p => ?_, fun k s t hs ht cs ct => ?_⟩
  · obtain ⟨a, r, e⟩ := h.shows p
    refine ⟨(a, (solids n).latch a), r, fun w => ?_, e⟩
    rcases w with ⟨a, b⟩ | ⟨a, b, _⟩ <;> exact absurd (a.symm.trans b) (by decide)
  · refine ((solids n).same (place name) cs ct).trans ?_
    have law : (solids n).Ruled = Box.Slides (latchBox n) Latch := by
      funext a b
      apply propext
      constructor
      · intro ⟨⟨x, y, z, w⟩, r⟩; exact ⟨x, y, z, w, r⟩
      · intro ⟨x, y, z, w, r⟩; exact ⟨⟨x, y, z, w⟩, r⟩
    rw [law]
    exact h.same k s.1 t.1 hs ht

end MagnetLatch
#print axioms MagnetLatch.Solids.same
#print axioms MagnetLatch.one_magnet
