import PlatesOnRods
import CompactMachine

/-!
WORK IN PROGRESS. Everything stated below is proved. The theorem about motions in which every part
goes its own way at its own speed is not written yet.

A hand that pushes several parts at once cannot jump over a position.

`PlatesOnRods.lean` turns every finite puzzle whose moves can be undone into a closed box of plates
and hidden rods. The player looks at a reading of the plates, and the changes of this reading are
the moves of the puzzle. There one part slides at a time. In a real box a hand can push two plates
at once, and the reading could jump from one position to another that is several moves away. This
file gives every such puzzle a box in which this cannot happen.
-/

namespace NoSkips

open PlatesOnRods

variable {V P : Type}

/-! ### Play with pushes -/

/-- Play with pushes. In one push any group of parts slides by one cube in one direction and the
other parts stay. `k` is the number of pushes that change the reading. -/
inductive GroupTurns (B : Box V) (read : (V → Bool) → P) (a : B.Part → Place) :
    Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → GroupTurns B read a 0 a
  | still {k b c} (S : B.Part → Prop) : GroupTurns B read a k b → Push S b c → B.Fits c →
      read (B.look c) = read (B.look b) → GroupTurns B read a k c
  | turn {k b c} (S : B.Part → Prop) : GroupTurns B read a k b → Push S b c → B.Fits c →
      read (B.look c) ≠ read (B.look b) → GroupTurns B read a (k + 1) c

/-- The box is the puzzle even when parts are pushed together. Every position is shown by some
arrangement. Between any two arrangements there is a play with pushes that changes the reading
exactly `k` times if and only if the puzzle has a route of exactly `k` moves. -/
structure GroupPlays (B : Box V) (read : (V → Bool) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  same : ∀ k a b, B.Fits a → B.Fits b →
    (GroupTurns B read a k b ↔ Z.Route (read (B.look a)) k (read (B.look b)))

theorem GroupTurns.finish {B : Box V} {read : (V → Bool) → P} {a b : B.Part → Place} {k : Nat}
    (t : GroupTurns B read a k b) : B.Fits b := by
  cases t <;> assumption

/-- One slide is a push of one part. -/
theorem group_of_turns {B : Box V} {read : (V → Bool) → P} {a b : B.Part → Place} {k : Nat}
    (t : B.Turns read a k b) : GroupTurns B read a k b := by
  induction t with
  | stay ok => exact .stay ok
  | still _ move ok e ih => exact .still _ ih (slide_push move) ok e
  | turn _ move ok e ih => exact .turn _ ih (slide_push move) ok e

/-- Every plate that is up in `x` is up in `y`. -/
def Under (x y : V → Bool) : Prop := ∀ v, x v = true → y v = true

/-- All parts of a push go the same way. So a push only raises plates or only lowers plates. -/
theorem push_order {B : Box V} {R : (V → Bool) → Prop} (same : B.Same R) {S : B.Part → Prop}
    {b c : B.Part → Place} (fb : B.Fits b) (fc : B.Fits c) (push : Push S b c) :
    Under (B.look b) (B.look c) ∨ Under (B.look c) (B.look b) := by
  obtain ⟨d, _, go, rest⟩ := push
  have rb := (look_legal same fb).1
  have rc := (look_legal same fc).1
  have step : ∀ v, bit (B.look c v) = bit (B.look b v) + d.2.1 ∨
      bit (B.look c v) = bit (B.look b v) := by
    intro v
    by_cases h : S (B.shown v)
    · have e := go _ h
      rw [rb v, rc v] at e
      exact .inl (congrArg (fun p : Place => p.2.1) e)
    · have e := rest _ h
      rw [rb v, rc v] at e
      exact .inr (congrArg (fun p : Place => p.2.1) e)
  by_cases up : 0 ≤ d.2.1
  · refine .inl fun v hv => ?_
    have s := step v
    rw [hv] at s
    cases e : B.look c v with
    | true => rfl
    | false =>
      rw [e] at s
      simp only [bit, if_true, Bool.false_eq_true, if_false] at s
      omega
  · refine .inr fun v hv => ?_
    have s := step v
    rw [hv] at s
    cases e : B.look b v with
    | true => rfl
    | false =>
      rw [e] at s
      simp only [bit, if_true, Bool.false_eq_true, if_false] at s
      omega

/-! ### One plate for every position -/

section code

variable [Listed P]

/-- The plate of a position. -/
noncomputable def plate (p : P) : Fin (size P) := ⟨number p, number_lt p⟩

theorem plate_inj {p q : P} (h : plate p = plate q) : p = q :=
  number_inj p q (congrArg Fin.val h)

open Classical in
/-- The plates of `p` and `q` are up and all other plates are down. -/
noncomputable def pair (p q : P) (i : Fin (size P)) : Bool :=
  decide (i = plate p ∨ i = plate q)

theorem pair_up {p q r : P} : pair p q (plate r) = true ↔ r = p ∨ r = q := by
  unfold pair
  rw [decide_eq_true_iff]
  exact ⟨fun h => h.imp plate_inj plate_inj, fun h => h.imp (congrArg plate) (congrArg plate)⟩

theorem pair_comm (p q : P) : pair p q = pair q p :=
  funext fun _ => decide_eq_decide.mpr or_comm

/-- The legal settings of the plates. In a position one plate is up, the plate of this position.
In the middle of a move two plates are up, the plates of its two ends. -/
def Code (Z : Puzzle P) (x : Fin (size P) → Bool) : Prop :=
  ∃ p q, (p = q ∨ Z.move p q) ∧ x = pair p q

/-- The reading names a plate that is up. -/
def Names (Z : Puzzle P) (read : (Fin (size P) → Bool) → P) : Prop :=
  ∀ x, Code Z x → x (plate (read x)) = true

/-- **Two settings below one legal setting show the same position or the two ends of a move.**
At most two plates are up in the larger setting, and both readings name one of them. -/
theorem joined {Z : Puzzle P} (undo : Z.Undoable) {read : (Fin (size P) → Bool) → P}
    (names : Names Z read) {x y z : Fin (size P) → Bool} (cx : Code Z x) (cy : Code Z y)
    (cz : Code Z z) (xz : Under x z) (yz : Under y z) :
    read x = read y ∨ Z.move (read x) (read y) := by
  have ux := xz _ (names x cx)
  have uy := yz _ (names y cy)
  obtain ⟨p, q, pq, rfl⟩ := cz
  rcases pair_up.mp ux with ex | ex <;> rcases pair_up.mp uy with ey | ey <;> rw [ex, ey]
  · exact .inl rfl
  · exact pq
  · exact pq.elim (fun e => .inl e.symm) fun m => .inr (undo _ _ m)
  · exact .inl rfl

/-- **A push of any number of parts changes the reading by at most one move.** -/
theorem push_joined {Z : Puzzle P} (undo : Z.Undoable) {read : (Fin (size P) → Bool) → P}
    (names : Names Z read) {B : Box (Fin (size P))} (same : B.Same (Code Z)) {S : B.Part → Prop}
    {b c : B.Part → Place} (fb : B.Fits b) (fc : B.Fits c) (push : Push S b c) :
    read (B.look b) = read (B.look c) ∨ Z.move (read (B.look b)) (read (B.look c)) := by
  have lb := (look_legal same fb).2
  have lc := (look_legal same fc).2
  rcases push_order same fb fc push with h | h
  · exact joined undo names lb lc lc h fun _ u => u
  · exact joined undo names lb lc lb (fun _ u => u) h

end code

end NoSkips

#print axioms NoSkips.push_joined
