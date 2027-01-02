-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import OneLatch

namespace LatchBox

open PlatesOnRods
open OneLatch (Run Kept Latch Wheel Legal seen Linked Shown Helper reading code both latchBox rules
  Becomes)

/-! ### Two more parts for any box -/

/-- The two parts of the chamber. -/
inductive Extra
  | pawl
  | lifter
  deriving DecidableEq

open Extra

/-- The box `B` with more hollow and two more parts. The other parts stay as they are. -/
def addOn (B : Box V) (room pawl lifter : Solid) : Box V where
  Part := B.Part ⊕ Extra
  hollow x y z := B.hollow x y z ∨ room x y z
  shape
    | .inl p => B.shape p
    | .inr .pawl => pawl
    | .inr .lifter => lifter
  shown v := .inl (B.shown v)

/-- What is left of an arrangement when the two new parts are dropped. -/
def old (a : Q ⊕ Extra → Place) : Q → Place := fun q => a (.inl q)

/-- The old parts are arranged like `a`. The pawl is up when `p` holds, and the lifter is up when `e`
holds. -/
def stand (a : Q → Place) (p e : Bool) : Q ⊕ Extra → Place
  | .inl q => a q
  | .inr .pawl => (0, 0, bit p)
  | .inr .lifter => (0, 0, bit e)

theorem old_stand (a : Q → Place) (p e : Bool) : old (stand a p e) = a := rfl

/-- The plate `q` is in. -/
def In (a : Q → Place) (q : Q) : Prop := (a q).2.1 = 1

instance (a : Q → Place) (q : Q) : Decidable (In a q) := inferInstanceAs (Decidable (_ = _))

/-- **What the chamber does.** `Old` tells which arrangements of the old parts fit, and `New` tells
which arrangements of all parts fit. The pawl and the lifter have two places each. The pawl is down
only while the plate `l` is in and the lifter is down. The lifter is up only while the plate `b` is
in. The old parts notice nothing else. -/
structure Keeps (Old : (Q → Place) → Prop) (New : (Q ⊕ Extra → Place) → Prop) (l b : Q) : Prop where
  stands : ∀ a, New a → ∃ p e, a = stand (old a) p e
  fits : ∀ a p e, New (stand a p e) ↔
    Old a ∧ (p = false → In a l ∧ e = false) ∧ (e = true → In a b)

/-! ### The pawl follows its weight -/

/-- The pawl goes by `g` along the third axis. Nothing else moves. -/
def sink (g : Int) (a : Q ⊕ Extra → Place) : Q ⊕ Extra → Place
  | .inl q => a (.inl q)
  | .inr .pawl => ((a (.inr .pawl)).1, (a (.inr .pawl)).2.1, (a (.inr .pawl)).2.2 + g)
  | .inr .lifter => a (.inr .lifter)

/-- The parts fit and the pawl has no room to go on. The number `g` is -1 while the box stands
upright and 1 while it stands on its head. -/
def Rest (New : (Q ⊕ Extra → Place) → Prop) (g : Int) (a : Q ⊕ Extra → Place) : Prop :=
  New a ∧ ¬ New (sink g a)

/-- The pawl goes on by one cube after another while it has room. -/
inductive Fall (New : (Q ⊕ Extra → Place) → Prop) (g : Int) (a : Q ⊕ Extra → Place) :
    (Q ⊕ Extra → Place) → Prop
  | stay : Fall New g a a
  | drop {b} : Fall New g a b → New (sink g b) → Fall New g a (sink g b)

/-- The hand slides a group of parts together by one cube. The group may have any number of parts.
The pawl may come along, but the hand can't move the pawl alone. -/
def Hand (New : (Q ⊕ Extra → Place) → Prop) (a b : Q ⊕ Extra → Place) : Prop :=
  New a ∧ New b ∧ ∃ S : Q ⊕ Extra → Prop, Push S a b ∧ ∃ p, S p ∧ p ≠ .inr .pawl

/-- **One turn.** The hand makes one slide, and then the pawl falls as far as it can. -/
def Turn (New : (Q ⊕ Extra → Place) → Prop) (g : Int) (a c : Q ⊕ Extra → Place) : Prop :=
  ∃ b, Hand New a b ∧ Fall New g b c ∧ Rest New g c

theorem fall_old {New : (Q ⊕ Extra → Place) → Prop} {g : Int} {a b : Q ⊕ Extra → Place}
    (h : Fall New g a b) : old b = old a := by
  induction h with
  | stay => rfl
  | drop _ _ ih => exact ih

/-- The old parts in a group have slid in the same way. -/
theorem push_old {S : Q ⊕ Extra → Prop} {a b : Q ⊕ Extra → Place} (h : Push S a b) :
    Push (fun q => S (.inl q)) (old a) (old b) := by
  obtain ⟨d, near, go, rest⟩ := h
  exact ⟨d, near, fun q hq => go _ hq, fun q hq => rest _ hq⟩

/-- A group of old parts slides while the two new parts stay. -/
theorem push_stand {S : Q → Prop} {a c : Q → Place} (h : Push S a c) (p e : Bool) :
    Push (fun r : Q ⊕ Extra => ∃ q, r = .inl q ∧ S q) (stand a p e) (stand c p e) := by
  obtain ⟨d, near, go, rest⟩ := h
  refine ⟨d, near, ?_, ?_⟩
  · rintro _ ⟨q, rfl, hq⟩
    exact go q hq
  · intro r hr
    cases r with
    | inl q => exact rest q fun hq => hr ⟨q, rfl, hq⟩
    | inr x => cases x <;> rfl

/-- The hand slides some group of old parts. -/
def Slid (Old : (Q → Place) → Prop) (a c : Q → Place) : Prop :=
  Old a ∧ Old c ∧ ∃ S : Q → Prop, Push S a c

/-- The plate `l` may come out only while the plate `b` is in and stays in. -/
def Held (l b : Q) (a c : Q → Place) : Prop := In a l → ¬ In c l → In a b ∧ In c b

section chamber

variable {Old : (Q → Place) → Prop} {New : (Q ⊕ Extra → Place) → Prop} {l b : Q}

theorem sink_true (a : Q → Place) (e : Bool) : sink (-1) (stand a true e) = stand a false e := by
  funext r
  rcases r with q | _ | _ <;> rfl

theorem sink_false (a : Q → Place) (e : Bool) : sink 1 (stand a false e) = stand a true e := by
  funext r
  rcases r with q | _ | _ <;> rfl

/-- The pawl has no place below the lower one and none above the upper one. -/
theorem no_third (K : Keeps Old New l b) {a : Q → Place} {p e : Bool} {g : Int}
    (h : bit p + g ≠ 0 ∧ bit p + g ≠ 1) : ¬ New (sink g (stand a p e)) := by
  intro ok
  obtain ⟨p', e', h'⟩ := K.stands _ ok
  have z : bit p + g = bit p' := congrArg (fun c : Place => c.2.2) (congrFun h' (.inr .pawl))
  have := bit_or p'
  omega

/-- The place of the pawl at rest. It is up while the latch is out and while the lifter is up. -/
def top (l : Q) (a : Q → Place) (e : Bool) : Bool := !decide (In a l) || e

theorem top_false {a : Q → Place} {e : Bool} : top l a e = false ↔ In a l ∧ e = false := by
  unfold top
  cases e <;> simp

theorem top_true (a : Q → Place) : top l a true = true := by
  unfold top
  simp

/-- From every arrangement that fits, the pawl falls to its place of rest. -/
theorem fall_top (K : Keeps Old New l b) {a : Q → Place} {p e : Bool} (h : New (stand a p e)) :
    Fall New (-1) (stand a p e) (stand a (top l a e) e) := by
  cases ht : top l a e with
  | false =>
    cases p with
    | false => exact .stay
    | true =>
      have hn : New (stand a false e) :=
        (K.fits _ _ _).2 ⟨((K.fits _ _ _).1 h).1, fun _ => top_false.1 ht, ((K.fits _ _ _).1 h).2.2⟩
      rw [← sink_true] at hn ⊢
      exact .drop .stay hn
  | true =>
    cases p with
    | true => exact .stay
    | false =>
      have := top_false.2 (((K.fits _ _ _).1 h).2.1 rfl)
      rw [ht] at this
      exact Bool.noConfusion this

/-- These arrangements are at rest while the box stands upright. -/
theorem rest_top (K : Keeps Old New l b) {a : Q → Place} {e : Bool} (ha : Old a)
    (he : e = true → In a b) : Rest New (-1) (stand a (top l a e) e) := by
  refine ⟨(K.fits _ _ _).2 ⟨ha, top_false.1, he⟩, ?_⟩
  cases ht : top l a e with
  | false => exact no_third K (by decide)
  | true =>
    rw [sink_true]
    intro hn
    have := top_false.2 (((K.fits _ _ _).1 hn).2.1 rfl)
    rw [ht] at this
    exact Bool.noConfusion this

/-- There are no others. -/
theorem top_of_rest (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (h : Rest New (-1) x) :
    ∃ e, x = stand (old x) (top l (old x) e) e ∧ Old (old x) ∧ (e = true → In (old x) b) := by
  obtain ⟨p, e, hx⟩ := K.stands _ h.1
  have hn := h.1
  rw [hx] at hn
  have ok := (K.fits _ _ _).1 hn
  refine ⟨e, ?_, ok.1, ok.2.2⟩
  have tp : top l (old x) e = p := by
    cases p with
    | false => exact top_false.2 (ok.2.1 rfl)
    | true =>
      cases ht : top l (old x) e with
      | true => rfl
      | false =>
        have hs := h.2
        rw [hx, sink_true] at hs
        exact absurd ((K.fits _ _ _).2 ⟨ok.1, fun _ => top_false.1 ht, ok.2.2⟩) hs
  rw [tp]
  exact hx

/-- While the box stands on its head, the pawl is at rest exactly in its upper place. -/
theorem rest_up (K : Keeps Old New l b) {a : Q → Place} {e : Bool} (ha : Old a)
    (he : e = true → In a b) : Rest New 1 (stand a true e) :=
  ⟨(K.fits _ _ _).2 ⟨ha, fun h => Bool.noConfusion h, he⟩, no_third K (by decide)⟩

theorem up_of_rest (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (h : Rest New 1 x) :
    ∃ e, x = stand (old x) true e ∧ Old (old x) ∧ (e = true → In (old x) b) := by
  obtain ⟨p, e, hx⟩ := K.stands _ h.1
  have hn := h.1
  rw [hx] at hn
  have ok := (K.fits _ _ _).1 hn
  cases p with
  | true => exact ⟨e, hx, ok.1, ok.2.2⟩
  | false =>
    have hs := h.2
    rw [hx, sink_false] at hs
    exact absurd ((K.fits _ _ _).2 ⟨ok.1, fun h => Bool.noConfusion h, ok.2.2⟩) hs

/-- When the box is turned on its head, the pawl goes to its upper place. -/
theorem fall_up (K : Keeps Old New l b) {a : Q → Place} {p e : Bool} (h : New (stand a p e)) :
    Fall New 1 (stand a p e) (stand a true e) := by
  cases p with
  | true => exact .stay
  | false =>
    have hn : New (stand a true e) :=
      (K.fits _ _ _).2 ⟨((K.fits _ _ _).1 h).1, fun h => Bool.noConfusion h, ((K.fits _ _ _).1 h).2.2⟩
    rw [← sink_false] at hn ⊢
    exact .drop .stay hn

end chamber

end LatchBox
