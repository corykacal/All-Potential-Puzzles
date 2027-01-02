-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import OneLatch

/-!
# One closed box with one falling part

WORK IN PROGRESS. OneLatch.lean has a box of loose solid blocks that plays every finite puzzle with
at most `n + 3` positions, if its latch may come out only while the button is in. This rule is a
house rule there. This file adds a chamber with two more parts to the box, so that the blocks keep
the rule themselves. One of the two parts, the pawl, falls whenever it can. The other one, the
lifter, lifts the pawl. It can be up only while the plate of the button is in.

Proved so far, for every box and every chamber that does what `Keeps` says:

* `upright`. Play with the falling pawl is play with the old parts under one more rule. The plate of
  the latch comes out only while the plate of the button is in.
* `turned_over`, `turn_back`. With the box on its head the pawl does not hinder anything, and every
  turn can be undone.

Proved for every box of plates and rods:

* `chamber_works`. The chamber of this file does what `Keeps` says, for any two different plates. So
  the two new parts never stop an old part, apart from that one rule.

Unfinished. The next step is to put the chamber on the box of `one_latch` and to say which puzzle it
then plays, with exactly one part that falls.

To check this file by hand, put PlatesOnRods.lean and OneLatch.lean in front of it.
-/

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

/-! ### Turns and slides -/

theorem lifter_ne : (.inr .lifter : Q ⊕ Extra) ≠ .inr .pawl := by simp

/-- Every turn slides some old parts together, or none. -/
theorem slid_of_turn (K : Keeps Old New l b) {g : Int} {x z : Q ⊕ Extra → Place}
    (h : Turn New g x z) : Slid Old (old x) (old z) := by
  obtain ⟨y, ⟨nx, ny, S, push, -⟩, fall, -⟩ := h
  rw [fall_old fall]
  obtain ⟨p, e, hx⟩ := K.stands _ nx
  obtain ⟨p', e', hy⟩ := K.stands _ ny
  rw [hx] at nx
  rw [hy] at ny
  exact ⟨((K.fits _ _ _).1 nx).1, ((K.fits _ _ _).1 ny).1, _, push_old push⟩

/-- **The pawl keeps the latch.** From an arrangement at rest in the upright box the plate `l` comes
out only while the plate `b` is in and stays in. -/
theorem held_of_turn (K : Keeps Old New l b) {x z : Q ⊕ Extra → Place} (hx : Rest New (-1) x)
    (h : Turn New (-1) x z) : Held l b (old x) (old z) := by
  obtain ⟨y, ⟨nx, ny, S, ⟨d, -, go, rest⟩, -⟩, fall, -⟩ := h
  rw [fall_old fall]
  intro lin lout
  obtain ⟨e, ex, -, -⟩ := top_of_rest K hx
  obtain ⟨p', e', ey⟩ := K.stands _ ny
  have okx := nx
  have oky := ny
  rw [ex] at okx
  rw [ey] at oky
  have okx := (K.fits _ _ _).1 okx
  have oky := (K.fits _ _ _).1 oky
  have hS : S (.inl l) := Classical.byContradiction fun no => lout (by
    show (y (.inl l)).2.1 = 1
    rw [rest _ no]
    exact lin)
  have hd : d.2.1 ≠ 0 := by
    intro zero
    refine lout ?_
    have := congrArg (fun c : Place => c.2.1) (go _ hS)
    show (y (.inl l)).2.1 = 1
    have lin' : (x (.inl l)).2.1 = 1 := lin
    simp only at this
    omega
  have still : ∀ m : Extra, y (.inr m) = x (.inr m) := by
    intro m
    refine rest _ fun hm => hd ?_
    have h2 := congrArg (fun c : Place => c.2.1) (go _ hm)
    have a1 : (x (.inr m)).2.1 = 0 := by
      rw [ex]
      cases m <;> rfl
    have a2 : (y (.inr m)).2.1 = 0 := by
      rw [ey]
      cases m <;> rfl
    simp only at h2
    omega
  have pp : p' = top l (old x) e := by
    have := still .pawl
    rw [ex, ey] at this
    exact bit_inj (congrArg (fun c : Place => c.2.2) this)
  have ee : e' = e := by
    have := still .lifter
    rw [ex, ey] at this
    exact bit_inj (congrArg (fun c : Place => c.2.2) this)
  have pt : p' = true := by
    cases p' with
    | true => rfl
    | false => exact absurd (oky.2.1 rfl).1 lout
  have et : e = true := by
    cases e with
    | true => rfl
    | false =>
      have := top_false.2 ⟨lin, rfl⟩
      rw [← pp, pt] at this
      exact Bool.noConfusion this
  exact ⟨okx.2.2 et, oky.2.2 (ee.trans et)⟩

/-- The hand moves the lifter, up or down. Nothing else changes but the pawl. -/
theorem move_lifter (K : Keeps Old New l b) {a : Q → Place} {e e' : Bool} (ha : Old a)
    (he : e = true → In a b) (he' : e' = true → In a b) (ne : e' ≠ e) :
    Turn New (-1) (stand a (top l a e) e) (stand a (top l a e') e') := by
  have ok := (rest_top K ha he).1
  have goal := rest_top K ha he'
  cases e with
  | false =>
    cases e' with
    | false => exact absurd rfl ne
    | true =>
      refine ⟨stand a true true, ⟨ok, (K.fits _ _ _).2 ⟨ha, fun h => Bool.noConfusion h, he'⟩,
        fun r => r = .inr .lifter ∨ (r = .inr .pawl ∧ top l a false = false),
        ⟨(0, 0, 1), .inr (.inr ⟨rfl, rfl, .inl rfl⟩), ?_, ?_⟩, _, .inl rfl, lifter_ne⟩, ?_, goal⟩
      · rintro r (rfl | ⟨rfl, ht⟩)
        · rfl
        · show ((0, 0, bit true) : Place) = (0 + 0, 0 + 0, bit (top l a false) + 1)
          rw [ht]
          rfl
      · intro r hr
        rcases r with q | _ | _
        · rfl
        · have ht : top l a false = true := by
            cases h : top l a false with
            | true => rfl
            | false => exact absurd (.inr ⟨rfl, h⟩) hr
          show ((0, 0, bit true) : Place) = (0, 0, bit (top l a false))
          rw [ht]
        · exact absurd (.inl rfl) hr
      · exact fall_top K ((K.fits _ _ _).2 ⟨ha, fun h => Bool.noConfusion h, he'⟩)
  | true =>
    cases e' with
    | true => exact absurd rfl ne
    | false =>
      have mid : New (stand a true false) :=
        (K.fits _ _ _).2 ⟨ha, fun h => Bool.noConfusion h, he'⟩
      refine ⟨stand a true false, ⟨ok, mid, fun r => r = .inr .lifter,
        ⟨(0, 0, -1), .inr (.inr ⟨rfl, rfl, .inr (by decide)⟩), ?_, ?_⟩, _, rfl, lifter_ne⟩,
        fall_top K mid, goal⟩
      · rintro r rfl
        rfl
      · intro r hr
        rcases r with q | _ | _
        · rfl
        · show ((0, 0, bit true) : Place) = (0, 0, bit (top l a true))
          rw [top_true]
        · exact absurd rfl hr

/-- The hand slides old parts while the lifter stays. Before `l` comes out the lifter must be up. -/
theorem move_old (K : Keeps Old New l b) {S : Q → Prop} {a c : Q → Place} {e : Bool} (ha : Old a)
    (hc : Old c) (push : Push S a c) (some : ∃ q, S q) (he : e = true → In a b)
    (he' : e = true → In c b) (up : In a l → ¬ In c l → e = true) :
    Turn New (-1) (stand a (top l a e) e) (stand c (top l c e) e) := by
  have mid : New (stand c (top l a e) e) := by
    refine (K.fits _ _ _).2 ⟨hc, fun h => ?_, he'⟩
    obtain ⟨lin, he0⟩ := top_false.1 h
    refine ⟨Classical.byContradiction fun lout => ?_, he0⟩
    have := up lin lout
    rw [he0] at this
    exact Bool.noConfusion this
  obtain ⟨q, hq⟩ := some
  exact ⟨_, ⟨(rest_top K ha he).1, mid, _, push_stand push _ _, .inl q, ⟨q, rfl, hq⟩, by simp⟩,
    fall_top K mid, rest_top K hc he'⟩

/-- On its head the box lets the lifter move while the pawl stays up. -/
theorem move_lifter_up (K : Keeps Old New l b) {a : Q → Place} {e e' : Bool} (ha : Old a)
    (he : e = true → In a b) (he' : e' = true → In a b) (ne : e' ≠ e) :
    Turn New 1 (stand a true e) (stand a true e') := by
  refine ⟨stand a true e', ⟨(rest_up K ha he).1, (rest_up K ha he').1, fun r => r = .inr .lifter,
    ⟨(0, 0, bit e' - bit e), ?_, ?_, ?_⟩, _, rfl, lifter_ne⟩, .stay, rest_up K ha he'⟩
  · cases e <;> cases e'
    · exact absurd rfl ne
    · exact .inr (.inr ⟨rfl, rfl, .inl rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl, .inr rfl⟩)
    · exact absurd rfl ne
  · rintro r rfl
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show bit e' = bit e + (bit e' - bit e)
    omega
  · intro r hr
    rcases r with q | _ | _
    · rfl
    · rfl
    · exact absurd rfl hr

/-- On its head the box lets the old parts slide as if the two new parts were not there. Only the
lifter has to be down before the plate `b` comes out. -/
theorem move_old_up (K : Keeps Old New l b) {S : Q → Prop} {a c : Q → Place} {e : Bool}
    (ha : Old a) (hc : Old c) (push : Push S a c) (some : ∃ q, S q) (he : e = true → In a b)
    (he' : e = true → In c b) : Turn New 1 (stand a true e) (stand c true e) := by
  obtain ⟨q, hq⟩ := some
  exact ⟨_, ⟨(rest_up K ha he).1, (rest_up K hc he').1, _, push_stand push _ _, .inl q,
    ⟨q, rfl, hq⟩, by simp⟩, .stay, rest_up K hc he'⟩

/-- A group slides back. -/
theorem push_back {P : Type} {S : P → Prop} {a b : P → Place} (h : Push S a b) : Push S b a := by
  obtain ⟨d, near, go, rest⟩ := h
  refine ⟨(-d.1, -d.2.1, -d.2.2), ?_, ?_, fun p hp => (rest p hp).symm⟩
  · unfold Near at near ⊢
    simp only at near ⊢
    omega
  · intro p hp
    rw [go p hp]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- **On its head the box has no one-way turns.** The pawl is up and stays out of the way, so the
hand can take every turn back. -/
theorem turn_back (K : Keeps Old New l b) {x z : Q ⊕ Extra → Place} (hx : Rest New 1 x)
    (h : Turn New 1 x z) : Turn New 1 z x := by
  obtain ⟨y, ⟨nx, ny, S, ⟨d, near, go, rest⟩, r, hr, rn⟩, fall, hz⟩ := h
  obtain ⟨e, ex, -, -⟩ := up_of_rest K hx
  obtain ⟨e', ez, -, -⟩ := up_of_rest K hz
  have same : ∀ r, r ≠ .inr .pawl → z r = y r := by
    clear hz ez e' hr rn go rest ny
    intro r rn
    induction fall with
    | stay => rfl
    | drop _ _ ih =>
      rcases r with q | _ | _
      · exact ih
      · exact absurd rfl rn
      · exact ih
  have pawl : z (.inr .pawl) = x (.inr .pawl) := by
    rw [ex, ez]
    rfl
  refine ⟨x, ⟨hz.1, nx, fun r => S r ∧ r ≠ .inr .pawl, push_back ⟨d, near, ?_, ?_⟩, r, ⟨hr, rn⟩,
    rn⟩, .stay, hx⟩
  · intro r ⟨hr, rn⟩
    rw [same r rn]
    exact go r hr
  · intro r hr
    by_cases rn : r = .inr .pawl
    · rw [rn]
      exact pawl
    · rw [same r rn]
      exact rest r fun h => hr ⟨h, rn⟩

/-! ### Any number of turns -/

/-- A slide of the old parts is played in the upright box. First the lifter goes up if the plate `l`
is to come out, and otherwise it goes down. -/
theorem lift_slide (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (hx : Rest New (-1) x)
    {c : Q → Place} (h : Slid Old (old x) c) (held : Held l b (old x) c) :
    ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New (-1) x x') ∧ Rest New (-1) y ∧ old y = c ∧
      (y = x' ∨ Turn New (-1) x' y) := by
  obtain ⟨ha, hc, S, push⟩ := h
  by_cases some : ∃ q, S q
  case neg =>
    have e : old x = c := by
      obtain ⟨d, -, -, rest⟩ := push
      exact funext fun q => (rest q fun hq => some ⟨q, hq⟩).symm
    exact ⟨x, x, rfl, .inl rfl, hx, e, .inl rfl⟩
  case pos =>
    obtain ⟨e, ex, -, he⟩ := top_of_rest K hx
    have key : ∀ e', (e' = true → In (old x) b) → (e' = true → In c b) →
        (In (old x) l → ¬ In c l → e' = true) →
        ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New (-1) x x') ∧ Rest New (-1) y ∧ old y = c ∧
          (y = x' ∨ Turn New (-1) x' y) := by
      intro e' h1 h2 h3
      refine ⟨stand (old x) (top l (old x) e') e', stand c (top l c e') e', rfl, ?_,
        rest_top K hc h2, rfl, .inr (move_old K ha hc push some h1 h2 h3)⟩
      by_cases same : e' = e
      · rw [same]
        exact .inl ex.symm
      · refine .inr ?_
        have t := move_lifter K ha he h1 same
        rw [← ex] at t
        exact t
    by_cases out : In (old x) l ∧ ¬ In c l
    · have := held out.1 out.2
      exact key true (fun _ => this.1) (fun _ => this.2) fun _ _ => rfl
    · exact key false (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
        fun h1 h2 => absurd ⟨h1, h2⟩ out

/-- The same in the box on its head, for every slide of the old parts. -/
theorem lift_slide_up (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (hx : Rest New 1 x)
    {c : Q → Place} (h : Slid Old (old x) c) :
    ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New 1 x x') ∧ Rest New 1 y ∧ old y = c ∧
      (y = x' ∨ Turn New 1 x' y) := by
  obtain ⟨ha, hc, S, push⟩ := h
  by_cases some : ∃ q, S q
  case neg =>
    have e : old x = c := by
      obtain ⟨d, -, -, rest⟩ := push
      exact funext fun q => (rest q fun hq => some ⟨q, hq⟩).symm
    exact ⟨x, x, rfl, .inl rfl, hx, e, .inl rfl⟩
  case pos =>
    obtain ⟨e, ex, -, he⟩ := up_of_rest K hx
    have no : false = true → In (old x) b := fun h => Bool.noConfusion h
    have no' : false = true → In c b := fun h => Bool.noConfusion h
    refine ⟨stand (old x) true false, stand c true false, rfl, ?_, rest_up K hc no', rfl,
      .inr (move_old_up K ha hc push some no no')⟩
    by_cases same : false = e
    · rw [same]
      exact .inl ex.symm
    · refine .inr ?_
      have t := move_lifter_up K ha he no same
      rw [← ex] at t
      exact t

/-- Two arrangements at rest with the same old parts are joined by one turn. -/
theorem same_old (K : Keeps Old New l b) {x y : Q ⊕ Extra → Place} (hx : Rest New (-1) x)
    (hy : Rest New (-1) y) (e : old y = old x) : y = x ∨ Turn New (-1) x y := by
  obtain ⟨p, ex, ha, hp⟩ := top_of_rest K hx
  obtain ⟨q, ey, -, hq⟩ := top_of_rest K hy
  rw [e] at ey hq
  by_cases same : q = p
  · rw [same] at ey
    exact .inl (ey.trans ex.symm)
  · have t := move_lifter K ha hp hq same
    rw [← ex, ← ey] at t
    exact .inr t

theorem same_old_up (K : Keeps Old New l b) {x y : Q ⊕ Extra → Place} (hx : Rest New 1 x)
    (hy : Rest New 1 y) (e : old y = old x) : y = x ∨ Turn New 1 x y := by
  obtain ⟨p, ex, ha, hp⟩ := up_of_rest K hx
  obtain ⟨q, ey, -, hq⟩ := up_of_rest K hy
  rw [e] at ey hq
  by_cases same : q = p
  · rw [same] at ey
    exact .inl (ey.trans ex.symm)
  · have t := move_lifter_up K ha hp hq same
    rw [← ex, ← ey] at t
    exact .inr t

variable {P : Type}

/-- Turns that do not change the old parts are free. -/
theorem free_turn {g : Int} {H : (Q → Place) → (Q → Place) → Prop} (refl : ∀ a, H a a)
    (read : (Q → Place) → P) {x y : Q ⊕ Extra → Place} (e : old y = old x)
    (h : y = x ∨ Turn New g x y) :
    Run (fun a c => Turn New g a c ∧ H (old a) (old c)) (fun a => read (old a)) x 0 y := by
  rcases h with rfl | h
  · exact .stay
  · refine .one ⟨h, ?_⟩ (congrArg read e)
    rw [e]
    exact refl _

/-- Turns and slides give the same plays, if each turn is an allowed slide and each allowed slide can
be played. -/
theorem same_runs {g : Int} {H H' : (Q → Place) → (Q → Place) → Prop} (refl : ∀ a, H a a)
    (read : (Q → Place) → P)
    (down : ∀ x z, Rest New g x → Turn New g x z → H (old x) (old z) → H' (old x) (old z))
    (up : ∀ x c, Rest New g x → H' (old x) c → H (old x) c ∧
      ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New g x x') ∧ Rest New g y ∧ old y = c ∧
        (y = x' ∨ Turn New g x' y))
    (join : ∀ x y, Rest New g x → Rest New g y → old y = old x → y = x ∨ Turn New g x y)
    {x y : Q ⊕ Extra → Place} (hx : Rest New g x) (hy : Rest New g y) (k : Nat) :
    Run (fun a c => Turn New g a c ∧ H (old a) (old c)) (fun a => read (old a)) x k y ↔
      Run H' read (old x) k (old y) := by
  constructor
  · intro p
    have key : ∀ {k z}, Run (fun a c => Turn New g a c ∧ H (old a) (old c))
        (fun a => read (old a)) x k z → Rest New g z ∧ Run H' read (old x) k (old z) := by
      intro k z p
      induction p with
      | stay => exact ⟨hx, .stay⟩
      | still _ h e ih =>
        obtain ⟨_, _, _, r⟩ := h.1
        exact ⟨r, .still ih.2 (down _ _ ih.1 h.1 h.2) e⟩
      | turn _ h e ih =>
        obtain ⟨_, _, _, r⟩ := h.1
        exact ⟨r, .turn ih.2 (down _ _ ih.1 h.1 h.2) e⟩
    exact (key p).2
  · intro p
    have key : ∀ {k c}, Run H' read (old x) k c → ∃ z, Rest New g z ∧ old z = c ∧
        Run (fun a c => Turn New g a c ∧ H (old a) (old c)) (fun a => read (old a)) x k z := by
      intro k c p
      induction p with
      | stay => exact ⟨x, hx, rfl, .stay⟩
      | still _ h e ih =>
        obtain ⟨z, hz, rfl, q⟩ := ih
        obtain ⟨ok, x', y, e1, t1, hy, rfl, t2⟩ := up _ _ hz h
        refine ⟨y, hy, rfl, ?_⟩
        have q' := q.trans (free_turn (H := H) refl read e1 t1)
        rcases t2 with e2 | t2
        · rw [e2]
          exact q'
        · refine .still q' ⟨t2, ?_⟩ ?_
          · rw [e1]
            exact ok
          · show read (old y) = read (old x')
            rw [e1]
            exact e
      | turn _ h e ih =>
        obtain ⟨z, hz, rfl, q⟩ := ih
        obtain ⟨ok, x', y, e1, t1, hy, rfl, t2⟩ := up _ _ hz h
        refine ⟨y, hy, rfl, ?_⟩
        have q' := q.trans (free_turn (H := H) refl read e1 t1)
        have e' : read (old y) ≠ read (old x') := by
          rw [e1]
          exact e
        rcases t2 with e2 | t2
        · exact absurd (congrArg (fun z => read (old z)) e2) e'
        · refine .turn q' ⟨t2, ?_⟩ e'
          rw [e1]
          exact ok
    obtain ⟨z, hz, e, q⟩ := key p
    exact q.trans (free_turn refl read e.symm (join _ _ hz hy e.symm))

/-- **The chamber adds one rule.** The hand slides groups of parts in the upright box, and after each
slide the pawl falls as far as it can. A way through the arrangements at rest exists exactly if the
old parts alone can go the same way under one more rule: the plate `l` comes out only while the plate
`b` is in and stays in. The condition `H` is any further rule about the old parts that allows
standing still, and `read` is anything that is read off from the old parts. The number `k` counts how
often the reading changes. -/
theorem upright (K : Keeps Old New l b) {H : (Q → Place) → (Q → Place) → Prop}
    (refl : ∀ a, H a a) (read : (Q → Place) → P) {x y : Q ⊕ Extra → Place}
    (hx : Rest New (-1) x) (hy : Rest New (-1) y) (k : Nat) :
    Run (fun a c => Turn New (-1) a c ∧ H (old a) (old c)) (fun a => read (old a)) x k y ↔
      Run (fun a c => Slid Old a c ∧ Held l b a c ∧ H a c) read (old x) k (old y) :=
  same_runs refl read (fun _ _ hx t h => ⟨slid_of_turn K t, held_of_turn K hx t, h⟩)
    (fun _ _ hx h => ⟨h.2.2, lift_slide K hx h.1 h.2.1⟩) (fun _ _ => same_old K) hx hy k

/-- **On its head the box has its old rules.** The pawl is up and does not hinder any slide of the old
parts. -/
theorem turned_over (K : Keeps Old New l b) {H : (Q → Place) → (Q → Place) → Prop}
    (refl : ∀ a, H a a) (read : (Q → Place) → P) {x y : Q ⊕ Extra → Place}
    (hx : Rest New 1 x) (hy : Rest New 1 y) (k : Nat) :
    Run (fun a c => Turn New 1 a c ∧ H (old a) (old c)) (fun a => read (old a)) x k y ↔
      Run (fun a c => Slid Old a c ∧ H a c) read (old x) k (old y) :=
  same_runs refl read (fun _ _ _ t h => ⟨slid_of_turn K t, h⟩)
    (fun _ _ hx h => ⟨h.2, lift_slide_up K hx h.1⟩) (fun _ _ => same_old_up K) hx hy k

/-- **Turning the box over.** From every arrangement the pawl falls to a place of rest, and the old
parts stay where they are. So every arrangement of the old parts is at rest in some place of the two
new parts, upright and on its head. -/
theorem turn_over (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (h : New x) :
    (∃ y, Fall New (-1) x y ∧ Rest New (-1) y ∧ old y = old x) ∧
      ∃ y, Fall New 1 x y ∧ Rest New 1 y ∧ old y = old x := by
  obtain ⟨p, e, hx⟩ := K.stands _ h
  have h' := h
  rw [hx] at h'
  have ok := (K.fits _ _ _).1 h'
  refine ⟨⟨stand (old x) (top l (old x) e) e, ?_, rest_top K ok.1 ok.2.2, rfl⟩,
    ⟨stand (old x) true e, ?_, rest_up K ok.1 ok.2.2, rfl⟩⟩
  · have f := fall_top K h'
    rw [← hx] at f
    exact f
  · have f := fall_up K h'
    rw [← hx] at f
    exact f

/-- The pawl has one place of rest only. -/
theorem fall_unique (K : Keeps Old New l b) {g : Int} (hg : g = -1 ∨ g = 1)
    {x y z : Q ⊕ Extra → Place} (fy : Fall New g x y) (ry : Rest New g y)
    (fz : Fall New g x z) (rz : Rest New g z) : y = z := by
  have lifter : ∀ {w}, Fall New g x w → w (.inr .lifter) = x (.inr .lifter) := by
    intro w f
    induction f with
    | stay => rfl
    | drop _ _ ih => exact ih
  rcases hg with rfl | rfl
  · obtain ⟨e, ey, -, -⟩ := top_of_rest K ry
    obtain ⟨e', ez, -, -⟩ := top_of_rest K rz
    have same : e = e' := by
      have := (lifter fy).trans (lifter fz).symm
      rw [ey, ez] at this
      exact bit_inj (congrArg (fun c : Place => c.2.2) this)
    rw [fall_old fy] at ey
    rw [fall_old fz] at ez
    rw [ey, ez, same]
  · obtain ⟨e, ey, -, -⟩ := up_of_rest K ry
    obtain ⟨e', ez, -, -⟩ := up_of_rest K rz
    have same : e = e' := by
      have := (lifter fy).trans (lifter fz).symm
      rw [ey, ez] at this
      exact bit_inj (congrArg (fun c : Place => c.2.2) this)
    rw [fall_old fy] at ey
    rw [fall_old fz] at ez
    rw [ey, ez, same]

end chamber

/-! ### The chamber for a box of plates and rods

The box is the one of PlatesOnRods.lean. Its hollow ends at `x = 8 * rods` on the right, where every
plate has a full column of cubes. The chamber lies behind this end. Number `i` is the plate of the
latch and number `j` is the plate of the button. The plate of the latch fills the layer `3 i + 1`
while it is out and the layer `3 i + 2` while it is in. -/

/-- `y` lies between the layers of the two plates. -/
def Between (i j y : Int) : Prop :=
  (3 * i + 1 ≤ y ∧ y ≤ 3 * j + 1) ∨ (3 * j + 1 ≤ y ∧ y ≤ 3 * i + 1)

/-- The pawl in its lower place. A finger points down into the layer of the latch. Above the plates a
bar leads from the finger to the layer of the button. -/
def pawlShape (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 3 + D.plates - i ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ z = D.plates + 6) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ z = D.plates + 6)

/-- The lifter in its lower place. It is a hook in the layer of the button. The short end stands under
the plate of the button, and the long end stands under the bar of the pawl. -/
def lifterShape (D : Plan) (j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ z = -4) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 5)

/-- The hollow of the chamber. It is the room that the two parts need for their two places. -/
def chamberRoom (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 4 + D.plates - i ≤ z ∧ z ≤ D.plates + 7) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -3) ∨
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2)

/-- The box of a list of rules with the chamber for the plates `l` and `b`. -/
def latched (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Box V :=
  addOn (build code N F) (chamberRoom (plan code N F) (code l) (code b))
    (pawlShape (plan code N F) (code l) (code b)) (lifterShape (plan code N F) (code b))

/-- **The general lemma, as a statement.** In the box with the chamber the pawl and the lifter have
two places each, the pawl keeps the plate `l` and the lifter needs the plate `b`, and the old parts
have exactly their old places. -/
def ChamberWorks (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Prop :=
  Keeps (build code N F).Fits (latched code N F l b).Fits (.inl l) (.inl b)

/-! ### Where the parts can be -/

/-- A solid that lies in a hollow lies there with every one of its cubes. -/
theorem at_cell {s t : Solid} {d : Place} (h : ∀ x y z, Covers s d x y z → t x y z) {x y z : Int}
    (hs : s x y z) : t (x + d.1) (y + d.2.1) (z + d.2.2) := by
  refine h _ _ _ ?_
  unfold Covers
  rw [Int.add_sub_cancel, Int.add_sub_cancel, Int.add_sub_cancel]
  exact hs

/-- The old hollow ends at the right side, and it is not very high. -/
theorem old_bounds {D : Plan} {x y z : Int} (h : D.hollow x y z) :
    x ≤ 8 * D.rods ∧ -1 ≤ z ∧ z ≤ D.plates + 3 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Between two plates the old hollow has windows only. -/
theorem old_row {D : Plan} {x y z : Int} (h : D.hollow x y z) (hy : y % 3 = 0) :
    0 ≤ x ∧ x < 8 * D.rods ∧ 0 ≤ z ∧ z ≤ 1 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- To the left of the windows the old hollow consists of the chambers of the plates. -/
theorem old_left {D : Plan} {x y z : Int} (h : D.hollow x y z) (hx : x < 0) :
    0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ -1 - y / 3 ≤ x ∧ -1 ≤ z ∧ z ≤ 3 + D.plates - y / 3 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  all_goals exfalso; omega

/-- At the ends of the box and between the plates the old hollow has windows only. -/
theorem old_window {D : Plan} {x y z : Int} (h : D.hollow x y z)
    (hy : y = 0 ∨ y ≤ -2 ∨ 3 * D.plates + 2 ≤ y) : D.window x z := by
  unfold Plan.hollow at h
  rcases h with h | h | h | h | h
  · exfalso; omega
  · exact h.2.2.2
  · exfalso; omega
  · exact h.2.2
  · exact h.2.2

section room

variable {D : Plan} {i j : Int}

/-- The new room lies behind the right side. -/
theorem room_bounds {x y z : Int} (h : chamberRoom D i j x y z) :
    8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- The new room does not reach the ends of the box. -/
theorem room_deep (hi : 0 ≤ i ∧ i < D.plates) (hj : 0 ≤ j ∧ j < D.plates) {x y z : Int}
    (h : chamberRoom D i j x y z) : 1 ≤ y ∧ y ≤ 3 * D.plates - 2 := by
  unfold chamberRoom Between at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- Only the room for the bar leads across the layers between the plates. -/
theorem room_row {x y z : Int} (h : chamberRoom D i j x y z) (hy : y % 3 = 0) :
    x = 8 * D.rods + 2 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7 := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Above the plates the new room is the room for the pawl, and the long end of the lifter stands in
it. -/
theorem room_top {x y z : Int} (h : chamberRoom D i j x y z) (hz : D.plates + 6 ≤ z) :
    z ≤ D.plates + 7 ∧ (x ≠ 8 * D.rods + 2 → y = 3 * i + 1) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- Below the plates the new room is the room for the lifter. -/
theorem room_low (hi : i < D.plates) {x y z : Int} (h : chamberRoom D i j x y z) (hz : z ≤ -2) :
    -4 ≤ z ∧ y = 3 * j + 1 ∧ (x = 8 * D.rods + 1 → z ≤ -3) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- In the middle column of the new room there is no high place. -/
theorem room_middle {x y z : Int} (h : chamberRoom D i j x y z) (hx : x = 8 * D.rods + 1) :
    (y = 3 * i + 1 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨ (y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -3) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h
  · exfalso; omega
  · exact .inl ⟨h.2.2.1, h.2.2.2⟩
  · exfalso; omega
  · exfalso; omega
  · exact .inr ⟨h.2.2.1, h.2.2.2⟩
  · exfalso; omega

/-- In the last column of the new room there is a high place only in the layer of the button. -/
theorem room_last {x y z : Int} (h : chamberRoom D i j x y z) (hx : x = 8 * D.rods + 2) :
    y = 3 * j + 1 ∨ (D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h
  · exfalso; omega
  · exact .inr h.2.2.2
  · exact .inr h.2.2
  · exact .inl h.2.1
  · exact .inl h.2.2.1
  · exfalso; omega

/-- **The pawl has two places.** -/
theorem pawl_place (hi : 0 ≤ i ∧ i < D.plates) (ne : i ≠ j) (d : Place)
    (h : ∀ x y z, Covers (pawlShape D i j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) := by
  obtain ⟨dx, dy, dz⟩ := d
  have go := fun {x y z} => at_cell (x := x) (y := y) (z := z) h
  simp only at go ⊢
  have bar : ∃ y, Between i j y ∧ (y + dy) % 3 = 0 := by
    unfold Between
    by_cases lt : i < j
    · exact ⟨3 * i + 1 + (2 - dy) % 3, by omega, by omega⟩
    · exact ⟨3 * i + 1 - (1 + dy) % 3, by omega, by omega⟩
  obtain ⟨y, hy, hm⟩ := bar
  rcases go (.inr (.inr ⟨rfl, hy, rfl⟩)) with old | new
  · have a := old_row old hm
    have low : chamberRoom D i j (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz) := by
      refine (go (.inl ⟨rfl, rfl, by omega, by omega⟩)).resolve_left fun old' => ?_
      have := old_bounds old'
      omega
    have := room_bounds low
    exfalso
    omega
  · have a := room_row new hm
    have mid : chamberRoom D i j (8 * D.rods + dx) (3 * i + 1 + dy) (D.plates + 6 + dz) := by
      refine (go (.inl ⟨rfl, rfl, by omega, by omega⟩)).resolve_left fun old' => ?_
      have := old_bounds old'
      omega
    have b := room_top mid (by omega)
    have c := b.2 (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **The lifter has two places.** -/
theorem lifter_place (hi : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (lifterShape D j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) := by
  obtain ⟨dx, dy, dz⟩ := d
  have go := fun {x y z} => at_cell (x := x) (y := y) (z := z) h
  simp only at go ⊢
  have foot := go (x := 8 * D.rods) (y := 3 * j + 1) (z := -4) (.inl ⟨rfl, rfl, by omega, by omega⟩)
  have dz0 : 0 ≤ dz := by
    rcases foot with old | new
    · have := old_bounds old
      omega
    · by_cases low : -4 + dz ≤ -2
      · have := room_low hi new low
        omega
      · omega
  have head : chamberRoom D i j (8 * D.rods + 2 + dx) (3 * j + 1 + dy) (D.plates + 5 + dz) := by
    refine (go (.inr (.inr ⟨rfl, rfl, by omega, by omega⟩))).resolve_left fun old => ?_
    have := old_bounds old
    omega
  have dz2 : dz ≤ 2 := by
    by_cases high : D.plates + 6 ≤ D.plates + 5 + dz
    · have := (room_top head high).1
      omega
    · omega
  have foot : chamberRoom D i j (8 * D.rods + dx) (3 * j + 1 + dy) (-4 + dz) := by
    refine foot.resolve_left fun old => ?_
    have := old_bounds old
    omega
  have dy0 := (room_low hi foot (by omega)).2.1
  have dx0 : dx = 0 := by
    have a := room_bounds head
    have b := room_bounds foot
    omega
  have mid : chamberRoom D i j (8 * D.rods + 1 + dx) (3 * j + 1 + dy) (-4 + dz) := by
    refine (go (.inr (.inl ⟨by omega, by omega, rfl, rfl⟩))).resolve_left fun old => ?_
    have := old_bounds old
    omega
  have c := (room_low hi mid (by omega)).2.2 (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> omega


/-- A plate has a full left end, a full right end and full columns near them. -/
theorem plate_edge {k : Int} (k0 : 0 ≤ k) {x z : Int}
    (hx : x = -1 - k ∨ x = 8 * D.rods - 1 ∨ x = 8 * D.rods) (z0 : -1 ≤ z)
    (z1 : z ≤ 3 + D.plates - k) : D.plate k x (3 * k + 1) z := by
  refine ⟨rfl, ?_, ?_, z0, z1, ?_⟩
  · omega
  · omega
  · rcases hx with h | h | h
    · exact .inl (by omega)
    · by_cases m : x < 0
      · exact .inl m
      · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
    · exact .inr (.inl h)

/-- **A plate can't use the new room.** It has the two places that it had before. -/
theorem plate_new {k : Int} (hk : 0 ≤ k ∧ k < D.plates) (d : Place)
    (h : ∀ x y z, Covers (D.plate k) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have go := fun {x y z} => at_cell (x := x) (y := y) (z := z) h
  simp only at go ⊢
  have high : -1 ≤ 3 + (D.plates : Int) - k := by omega
  have middle : ¬ ∃ x, (x = 8 * (D.rods : Int) - 1 ∨ x = 8 * D.rods) ∧ x + dx = 8 * D.rods + 1 := by
    rintro ⟨x, hx, e⟩
    have hx' : x = -1 - k ∨ x = 8 * (D.rods : Int) - 1 ∨ x = 8 * D.rods := .inr hx
    have low := go (plate_edge hk.1 hx' (Int.le_refl (-1)) high)
    have top := go (plate_edge hk.1 hx' high (Int.le_refl _))
    have low := low.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have top := top.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have a := room_middle low e
    have b := room_middle top e
    omega
  by_cases pos : 1 ≤ dx
  · exfalso
    have low := go (plate_edge hk.1 (.inr (.inr rfl)) (Int.le_refl (-1)) high)
    have low := low.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have a := room_bounds low
    by_cases one : dx = 1
    · exact middle ⟨8 * D.rods, .inr rfl, by omega⟩
    · exact middle ⟨8 * D.rods - 1, .inl rfl, by omega⟩
  · have low := go (plate_edge hk.1 (.inl rfl) (Int.le_refl (-1)) high)
    have top := go (plate_edge hk.1 (.inl rfl) high (Int.le_refl _))
    have low := low.resolve_right fun new => by
      have := (room_bounds new).1
      omega
    have top := top.resolve_right fun new => by
      have := (room_bounds new).1
      omega
    have a := old_left low (by omega)
    have b := old_left top (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A rod is seven cubes wide at most. -/
theorem rod_span {r x y z : Int} (h : D.rod r x y z) : 8 * r ≤ x ∧ x ≤ 8 * r + 6 := by
  obtain ⟨-, h | h | h | h⟩ := h
  · have := h.1
    omega
  · have := h.2
    omega
  · have := h.2
    omega
  · have := h.2.2
    omega

/-- **A rod can't use the new room.** Its long core always passes a window or ends in a well, so the
rod stays to the left of the new room. -/
theorem rod_new (hi : 0 ≤ i ∧ i < D.plates) (hj : 0 ≤ j ∧ j < D.plates) {r : Int}
    (hr : 0 ≤ r ∧ r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z := by
  have core : ∃ y, -1 - r ≤ y ∧ y ≤ 3 * D.plates + D.rods - r ∧
      (y + d.2.1 = 0 ∨ y + d.2.1 ≤ -2 ∨ 3 * (D.plates : Int) + 2 ≤ y + d.2.1) := by
    by_cases a : -1 - r + d.2.1 ≤ -2
    · exact ⟨-1 - r, by omega, by omega, .inr (.inl a)⟩
    · by_cases b : -1 - r + d.2.1 ≤ 0
      · exact ⟨-d.2.1, by omega, by omega, .inl (by omega)⟩
      · exact ⟨3 * D.plates + D.rods - r, by omega, by omega, .inr (.inr (by omega))⟩
  obtain ⟨y, y0, y1, hy⟩ := core
  have cell : D.rod r (8 * r + 2) y 0 := ⟨rfl, .inl ⟨rfl, y0, y1⟩⟩
  have win := (at_cell h cell).resolve_right fun new => by
    have := room_deep hi hj new
    omega
  have win := old_window win hy
  unfold Plan.window at win
  intro u v w c
  refine (h u v w c).resolve_right fun new => ?_
  have a := rod_span c
  have b := (room_bounds new).1
  omega

/-! ### Which places go together -/

/-- The pawl fits into the hollow in both places. -/
theorem pawl_in (hi : 0 ≤ i ∧ i < D.plates) (p : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z) :
    D.hollow x y z ∨ chamberRoom D i j x y z := by
  have hp := bit_or p
  unfold Covers pawlShape at h
  simp only [Int.sub_zero] at h
  rcases h with h | h | h
  · by_cases low : z = 3 + D.plates - i
    · refine .inl (.inl ?_)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl ⟨h.1, h.2.1, by omega, by omega⟩)))

/-- The lifter fits into the hollow in both places. -/
theorem lifter_in (hj : 0 ≤ j ∧ j < D.plates) (e : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z) :
    D.hollow x y z ∨ chamberRoom D i j x y z := by
  have he := bit_or e
  unfold Covers lifterShape at h
  simp only [Int.sub_zero] at h
  rcases h with h | h | h
  · by_cases low : z = -1
    · refine .inl (.inl ?_)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · exact .inr (.inr (.inr (.inr (.inr (.inr (by omega))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
  · exact .inr (.inr (.inr (.inr (.inl (by omega)))))

/-- The pawl and a plate touch only in the layer of the latch, when the pawl is down and the latch is
out. -/
theorem pawl_plate {k : Int} (k0 : 0 ≤ k) (p s : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z) (h' : Covers (D.plate k) (0, bit s, 0) x y z) :
    k = i ∧ p = false ∧ s = false := by
  have hp := bit_or p
  have hs := bit_or s
  have e : ∀ c : Bool, bit c = 0 → c = false := by
    intro c
    cases c <;> simp [bit]
  unfold Covers pawlShape at h
  obtain ⟨a1, -, a3, -, a5, -⟩ := h'
  simp only [Int.sub_zero] at h a1 a3 a5
  rcases h with h | h | h
  · exact ⟨by omega, e p (by omega), e s (by omega)⟩
  · exfalso; omega
  · exfalso; omega

/-- The lifter and a plate touch only in the layer of the button, when the lifter is up and the button
is out. -/
theorem lifter_plate {k : Int} (e s : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z)
    (h' : Covers (D.plate k) (0, bit s, 0) x y z) : k = j ∧ e = true ∧ s = false := by
  have he := bit_or e
  have hs := bit_or s
  have f : ∀ c : Bool, bit c = 0 → c = false := by
    intro c
    cases c <;> simp [bit]
  have t : ∀ c : Bool, bit c = 1 → c = true := by
    intro c
    cases c <;> simp [bit]
  unfold Covers lifterShape at h
  obtain ⟨a1, -, a3, a4, -, -⟩ := h'
  simp only [Int.sub_zero] at h a1 a3 a4
  rcases h with h | h | h
  · exact ⟨by omega, t e (by omega), f s (by omega)⟩
  · exfalso; omega
  · exfalso; omega

/-- The pawl and the lifter touch only when the pawl is down and the lifter is up. -/
theorem pawl_lifter (ne : i ≠ j) (hi : i < D.plates) (p e : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z)
    (h' : Covers (lifterShape D j) (0, 0, bit e) x y z) : p = false ∧ e = true := by
  have hp := bit_or p
  have he := bit_or e
  have f : ∀ c : Bool, bit c = 0 → c = false := by
    intro c
    cases c <;> simp [bit]
  have t : ∀ c : Bool, bit c = 1 → c = true := by
    intro c
    cases c <;> simp [bit]
  unfold Covers pawlShape at h
  unfold Covers lifterShape at h'
  simp only [Int.sub_zero] at h h'
  rcases h with h | h | h
  · exfalso
    rcases h' with h' | h' | h' <;> omega
  · exfalso
    rcases h' with h' | h' | h' <;> omega
  · rcases h' with h' | h' | h'
    · exfalso; omega
    · exfalso; omega
    · exact ⟨f p (by omega), t e (by omega)⟩

/-- The two new parts are to the right of every rod. -/
theorem pawl_rod {r : Int} (hr : r < D.rods) (p : Bool) (u v : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z)
    (h' : Covers (D.rod r) (bit u, 0, bit v) x y z) : False := by
  have hu := bit_or u
  have a := rod_span h'
  unfold Covers pawlShape at h
  simp only [Int.sub_zero] at h a
  rcases h with h | h | h <;> omega

theorem lifter_rod {r : Int} (hr : r < D.rods) (e : Bool) (u v : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z)
    (h' : Covers (D.rod r) (bit u, 0, bit v) x y z) : False := by
  have hu := bit_or u
  have a := rod_span h'
  unfold Covers lifterShape at h
  simp only [Int.sub_zero] at h a
  rcases h with h | h | h <;> omega

end room

/-- A plate fits into the old hollow in both places. -/
theorem plate_in {D : Plan} {k : Int} (hk : 0 ≤ k ∧ k < D.plates) {d : Place}
    (hd : d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0) {x y z : Int}
    (h : Covers (D.plate k) d x y z) : D.hollow x y z := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  refine .inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A cell of a part that is moved up by `t`. -/
theorem covers_up {s : Solid} {x y z t : Int} (h : s x y (z - t)) : Covers s (0, 0, t) x y z := by
  unfold Covers
  simp only [Int.sub_zero]
  exact h

section works

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))} {l b : V ⊕ H}

/-- **The chamber works, for every box of plates and rods.** Take any list of rules with at most three
pieces each, and any two different plates `l` and `b`. In the box with the chamber every arrangement
that fits has the pawl and the lifter in one of two places each. Without them it is an arrangement of
the old box. The pawl is down only while `l` is in and the lifter is down, and the lifter is up only
while `b` is in. There are no other conditions. -/
theorem chamber_works (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) (ne : l ≠ b) : ChamberWorks code N F l b := by
  have plate : ∀ k, 0 ≤ (code k : Int) ∧ (code k : Int) < (plan code N F).plates := fun k =>
    ⟨Int.ofNat_nonneg _, Int.ofNat_lt.2 (lt k)⟩
  have rod : ∀ r : Fin F.length, 0 ≤ (r.val : Int) ∧ (r.val : Int) < (plan code N F).rods := fun r =>
    ⟨Int.ofNat_nonneg _, Int.ofNat_lt.2 r.isLt⟩
  have ne' : (code l : Int) ≠ code b := fun h => ne (inj _ _ (Int.ofNat.inj h))
  constructor
  · intro a ok
    have hp := pawl_place (plate l) ne' (a (.inr .pawl)) fun x y z c =>
      ok.inside (.inr .pawl) x y z c
    have he := lifter_place (plate l).2 (a (.inr .lifter)) fun x y z c =>
      ok.inside (.inr .lifter) x y z c
    refine ⟨decide ((a (.inr .pawl)).2.2 = 1), decide ((a (.inr .lifter)).2.2 = 1), ?_⟩
    funext r
    rcases r with q | _ | _
    · rfl
    · exact Prod.ext hp.1 (Prod.ext hp.2.1 (bit_of hp.2.2))
    · exact Prod.ext he.1 (Prod.ext he.2.1 (bit_of he.2.2))
  · intro a p e
    constructor
    · intro ok
      have o : (build code N F).Fits a := by
        refine ⟨fun q x y z c => ?_, fun q r ne x y z c c' =>
          ok.apart (.inl q) (.inl r) (fun h => ne (Sum.inl.inj h)) x y z c c'⟩
        cases q with
        | inl k =>
          exact plate_in (plate k) (plate_new (plate k) (a (.inl k)) fun x y z c =>
            ok.inside (.inl (.inl k)) x y z c) c
        | inr r =>
          exact rod_new (plate l) (plate b) (rod r) (a (.inr r)) (fun x y z c =>
            ok.inside (.inl (.inr r)) x y z c) x y z c
      obtain ⟨s, w, ea, -⟩ := (fits_iff inj lt small a).1 o
      have at_plate : ∀ k, a (.inl k) = (0, bit (s k), 0) := fun k => by rw [ea]; rfl
      have out : ∀ k, ¬ In a (.inl k) → a (.inl k) = (0, 0, 0) := by
        intro k no
        rw [at_plate]
        cases hs : s k with
        | false => rfl
        | true =>
          refine absurd ?_ no
          show (a (.inl k)).2.1 = 1
          rw [at_plate, hs]
          rfl
      have full : ∀ k (z : Int), -1 ≤ z → z ≤ 3 + (plan code N F).plates - code k →
          ¬ In a (.inl k) → Covers ((build code N F).shape (.inl k)) (a (.inl k))
            (8 * (plan code N F).rods) (3 * code k + 1) z := by
        intro k z z0 z1 no
        rw [out k no]
        refine covers_up ?_
        rw [Int.sub_zero]
        exact plate_edge (D := plan code N F) (plate k).1 (.inr (.inr rfl)) z0 z1
      have pk := plate l
      have pb := plate b
      refine ⟨o, fun hp => ⟨Classical.byContradiction fun no => ?_, ?_⟩, fun he =>
        Classical.byContradiction fun no => ?_⟩
      · refine ok.apart (.inr .pawl) (.inl (.inl l)) (by simp) _ _ _ ?_
          (full l (3 + (plan code N F).plates - code l) (by omega) (Int.le_refl _) no)
        subst hp
        refine covers_up ?_
        rw [show bit false = 0 from rfl, Int.sub_zero]
        exact .inl ⟨rfl, rfl, by omega, by omega⟩
      · cases e with
        | false => rfl
        | true =>
          exfalso
          refine ok.apart (.inr .pawl) (.inr .lifter) (fun h => by cases h) (8 * (plan code N F).rods + 2)
            (3 * code b + 1) ((plan code N F).plates + 6) ?_ ?_
          · subst hp
            refine covers_up ?_
            rw [show bit false = 0 from rfl, Int.sub_zero]
            refine .inr (.inr ⟨rfl, ?_, rfl⟩)
            unfold Between
            omega
          · refine covers_up ?_
            rw [show bit true = 1 from rfl]
            exact .inr (.inr ⟨rfl, rfl, by omega, by omega⟩)
      · subst he
        refine ok.apart (.inr .lifter) (.inl (.inl b)) (by simp) _ _ _ ?_
          (full b (-1) (Int.le_refl _) (by omega) no)
        refine covers_up ?_
        rw [show bit true = 1 from rfl]
        exact .inl ⟨rfl, rfl, by omega, by omega⟩
    · rintro ⟨o, hp, he⟩
      obtain ⟨s, w, ea, -⟩ := (fits_iff inj lt small a).1 o
      have sl : ∀ k, In a (.inl k) → s k = false → False := by
        intro k h hs
        have : (a (.inl k)).2.1 = 1 := h
        rw [ea] at this
        have : bit (s k) = 1 := this
        rw [hs] at this
        exact absurd this (by decide)
      have pawl_old : ∀ q x y z, Covers (pawlShape (plan code N F) (code l) (code b)) (0, 0, bit p)
          x y z → Covers ((build code N F).shape q) (a q) x y z → False := by
        intro q x y z c c'
        rw [ea] at c'
        cases q with
        | inl k =>
          obtain ⟨e1, e2, e3⟩ := pawl_plate (plate k).1 p (s k) c c'
          have : k = l := inj _ _ (Int.ofNat.inj e1)
          exact sl l (hp e2).1 (this ▸ e3)
        | inr r => exact pawl_rod (rod r).2 p (w r).1 (w r).2 c c'
      have lifter_old : ∀ q x y z, Covers (lifterShape (plan code N F) (code b)) (0, 0, bit e)
          x y z → Covers ((build code N F).shape q) (a q) x y z → False := by
        intro q x y z c c'
        rw [ea] at c'
        cases q with
        | inl k =>
          obtain ⟨e1, e2, e3⟩ := lifter_plate e (s k) c c'
          have : k = b := inj _ _ (Int.ofNat.inj e1)
          exact sl b (he e2) (this ▸ e3)
        | inr r => exact lifter_rod (rod r).2 e (w r).1 (w r).2 c c'
      have both : ∀ x y z, Covers (pawlShape (plan code N F) (code l) (code b)) (0, 0, bit p) x y z →
          Covers (lifterShape (plan code N F) (code b)) (0, 0, bit e) x y z → False := by
        intro x y z c c'
        obtain ⟨e1, e2⟩ := pawl_lifter ne' (plate l).2 p e c c'
        exact Bool.noConfusion ((hp e1).2.symm.trans e2)
      constructor
      · intro r x y z c
        rcases r with q | _ | _
        · exact .inl (o.inside q x y z c)
        · exact pawl_in (plate l) p c
        · exact lifter_in (plate b) e c
      · intro r r' ne x y z c c'
        rcases r with q | _ | _ <;> rcases r' with q' | _ | _
        · exact o.apart q q' (fun h => ne (congrArg _ h)) x y z c c'
        · exact pawl_old q x y z c' c
        · exact lifter_old q x y z c' c
        · exact pawl_old q' x y z c c'
        · exact absurd rfl ne
        · exact both x y z c c'
        · exact lifter_old q' x y z c c'
        · exact both x y z c' c
        · exact absurd rfl ne

end works

end LatchBox

#print axioms LatchBox.upright
#print axioms LatchBox.turned_over
#print axioms LatchBox.turn_back
#print axioms LatchBox.chamber_works
