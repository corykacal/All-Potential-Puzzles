-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import OneLatch

/-!
# What a pawl with real teeth has to do

OneLatch.lean plays every finite puzzle, also with one-way moves, on one box with a house rule. The
latch goes in at any time and comes out only while the button is in. FallingLatch.lean keeps this
rule with three dominoes that move by whole cubes. A printed latch has a ramp, a tooth, some play
and places half-way. This file says which sizes are good enough, and it joins the latch to the rows
of plates in OneLatch.lean.

The device. The latch slides by small steps from 0 to `stop`. Its tooth has a ramp in front, a flat
top and a steep face behind. The ramp lifts the pawl by at most one notch for each step. Once the
latch has passed `drop`, the pawl falls behind the tooth. When the latch is pulled back, the steep
face meets the pawl at `hold`. The button lifts the pawl over the tooth again. After every step of
the hand the pawl falls as far as it can. A spring above it does this in every position of the box,
and so does weight while the box stands upright.

Four sizes matter (`Good`):

* `tooth`. The tooth is at least two notches high.
* `backlash`. A latch that is pulled back against the pawl still holds the right row: `hold` lies
  beyond `rightFree`. The play from `hold` to `stop` may be as large as one likes.
* `click`. The pawl falls before the left row gets free: `drop` is at most `leftFree`.
* `release`. The button joins the two rows before the pawl can slip off the tooth.

What is proved:

* `never_back`. A step that takes the latch out needs a button that already lifts the pawl.
* `pawl_plays`. A box with such a latch plays every puzzle with at most `n + 3` positions. From any
  half-way place it reaches a station with `k` changes of the shown position exactly when the puzzle
  has a solution with `k` moves.
* `no_cheat`. Every play between any two places, also half-way ones, follows moves of the puzzle.
* `exact_limits`. All four conditions are needed. If one of them fails, the player can take back the
  move of the smallest one-way puzzle.
* `pinned_plays`, `way_home`. A pin that holds the pawl up makes every move reversible. So the owner
  can always take the puzzle back to its start.
* `pitch_fits`. In a row of teeth some tooth is good, however the row is placed, exactly when the
  pitch and the flat top fit between the two places at which the rows get free.

Limits. The latch, the button and the pawl move along fixed lines and do not tilt. The pawl is
faster than the hand. Forces, friction and wear are not part of the model. The rules of the two rows
and of the button are the ones from OneLatch.lean with the two places `rightFree` and `leftFree` at
which they start to hold. That printed plates and rods have such places is assumed. The play of a
latch with several teeth is not modeled, only the choice of one good tooth.

To check this file by hand, put PlatesOnRods.lean and OneLatch.lean in front of it.
-/

set_option autoImplicit false

namespace PawlLatch
open PlatesOnRods OneLatch

/-! ### The device -/

/-- The sizes of a latch with a pawl. All lengths are whole numbers of small steps, and heights are
whole numbers of notches. The latch stands at `x`, from 0 (out) to `stop` (in). The button stands at
`y`, from 0 (out) to `deep` (in). -/
structure Device where
  /-- Here the steep face of the tooth meets the fallen pawl when the latch is pulled. -/
  hold : Nat
  /-- From here on the raised pawl can fall when the latch is pushed in. -/
  drop : Nat
  stop : Nat
  /-- The height of the tooth. -/
  tall : Nat
  /-- The height of the tooth under the tip of the pawl while the latch stands before `hold`. -/
  need : Nat → Nat
  deep : Nat
  /-- The height to which the button lifts the pawl. -/
  lift : Nat → Nat
  /-- The right row is free while the latch stands at `rightFree` or before. -/
  rightFree : Nat
  /-- The left row is free while the latch stands at `leftFree` or beyond. -/
  leftFree : Nat
  /-- When the button stands beyond `homeFrom`, every position that is on in the right row is also on
  in the left row. -/
  homeFrom : Nat

/-- What every such device has, good or bad. The front of the tooth rises by at most one notch for
each step, so it can lift the pawl. The button lifts it in the same way and in the end high enough. -/
structure Shape (D : Device) : Prop where
  hold_pos : 0 < D.hold
  hold_drop : D.hold ≤ D.drop
  drop_stop : D.drop ≤ D.stop
  left_stop : D.leftFree ≤ D.stop
  home_deep : D.homeFrom < D.deep
  need_zero : D.need 0 = 0
  need_up : ∀ x, x + 1 < D.hold → D.need x ≤ D.need (x + 1) ∧ D.need (x + 1) ≤ D.need x + 1
  need_top : D.need (D.hold - 1) = D.tall
  lift_up : ∀ y, y < D.deep → D.lift y ≤ D.lift (y + 1) ∧ D.lift (y + 1) ≤ D.lift y + 1
  lift_deep : D.tall ≤ D.lift D.deep

/-- The three conditions on tooth, backlash and click. -/
structure Safe (D : Device) : Prop where
  /-- The steep face is higher than one notch, so a pull can't lift the pawl over it. -/
  tooth : 2 ≤ D.tall
  /-- A latch that is pulled back against the pawl still holds the right row. -/
  backlash : D.rightFree < D.hold
  /-- The pawl falls before the left row gets free. -/
  click : D.drop ≤ D.leftFree

/-- The fourth condition. The button joins the rows before the pawl can slip off the tooth. -/
structure Good (D : Device) extends Safe D : Prop where
  release : ∀ y, y ≤ D.deep → D.tall ≤ D.lift y + 1 → D.homeFrom < y

/-- Where latch, button and pawl stand. The pawl has the height `h` above its lowest place. -/
structure Spot where
  x : Nat
  y : Nat
  h : Nat

/-- No two solids overlap. Between `hold` and `drop` the pawl is either down behind the tooth or up on
its flat top. -/
def Fits (D : Device) (s : Spot) : Prop :=
  s.x ≤ D.stop ∧ s.y ≤ D.deep ∧ D.lift s.y ≤ s.h ∧ (s.x < D.hold → D.need s.x ≤ s.h) ∧
    (D.hold ≤ s.x → s.x < D.drop → s.h = 0 ∨ D.tall ≤ s.h)

/-- The spring or the weight of the pawl moves it down by one notch. -/
inductive Fall (D : Device) : Spot → Spot → Prop
  | one {x y h : Nat} : Fits D ⟨x, y, h⟩ → Fall D ⟨x, y, h + 1⟩ ⟨x, y, h⟩

inductive Falls (D : Device) (s : Spot) : Spot → Prop
  | stay : Falls D s s
  | more {t u : Spot} : Falls D s t → Fall D t u → Falls D s u

/-- The pawl has come to rest. -/
def Rest (D : Device) (s : Spot) : Prop := Fits D s ∧ ∀ t, ¬ Fall D s t

/-- A push leaves the pawl where it is, or lifts it by one notch if it is in the way. -/
def Pushed (D : Device) (s t : Spot) : Prop :=
  Fits D t ∧ (t.h = s.h ∨ (t.h = s.h + 1 ∧ ¬ Fits D ⟨t.x, t.y, s.h⟩))

/-- The hand moves the latch or the button by one step. -/
inductive Hand (D : Device) : Spot → Spot → Prop
  | latch {s t : Spot} : t.y = s.y → (t.x = s.x + 1 ∨ s.x = t.x + 1) → Pushed D s t → Hand D s t
  | button {s t : Spot} : t.x = s.x → (t.y = s.y + 1 ∨ s.y = t.y + 1) → Pushed D s t → Hand D s t

/-- One step of the hand. Then the pawl falls as far as it can, before the hand moves again. -/
def Turn (D : Device) (s t : Spot) : Prop :=
  Rest D s ∧ ∃ m, Hand D s m ∧ Falls D m t ∧ Rest D t

/-- The latch counts as in when it has passed `drop`, or when the pawl is down behind its tooth. -/
def clicked (D : Device) (s : Spot) : Bool :=
  decide (D.drop ≤ s.x ∨ (D.hold ≤ s.x ∧ s.h < D.tall))

/-- The button counts as in when it joins the rows. -/
def pressed (D : Device) (s : Spot) : Bool := decide (D.homeFrom < s.y)

section pawl

variable {D : Device} {s t : Spot}

theorem clicked_iff : clicked D s = true ↔ D.drop ≤ s.x ∨ (D.hold ≤ s.x ∧ s.h < D.tall) :=
  decide_eq_true_iff _

theorem clicked_not : clicked D s = false ↔ s.x < D.drop ∧ (D.hold ≤ s.x → D.tall ≤ s.h) := by
  rw [← Bool.not_eq_true, clicked_iff]
  omega

theorem pressed_iff : pressed D s = true ↔ D.homeFrom < s.y := decide_eq_true_iff _

/-- Falling does not change whether the latch is in. -/
theorem falls_same (two : 2 ≤ D.tall) (f : Falls D s t) :
    t.x = s.x ∧ t.y = s.y ∧ clicked D t = clicked D s := by
  induction f with
  | stay => exact ⟨rfl, rfl, rfl⟩
  | more _ f ih =>
    cases f with
    | @one x y h fits =>
      refine ⟨ih.1, ih.2.1, Eq.trans ?_ ih.2.2⟩
      have band := fits.2.2.2.2
      simp only at band
      rw [Bool.eq_iff_iff, clicked_iff, clicked_iff]
      simp only
      omega

/-- Beyond the tooth a resting pawl lies on the button. -/
theorem rest_behind (S : Shape D) (r : Rest D s) (far : D.drop ≤ s.x) : s.h = D.lift s.y := by
  obtain ⟨x, y, h⟩ := s
  obtain ⟨⟨a, b, c, _, _⟩, low⟩ := r
  simp only at far a b c ⊢
  cases h with
  | zero => omega
  | succ h =>
    by_cases e : h + 1 = D.lift y
    · exact e
    · have := S.hold_drop
      exact absurd (Fall.one (D := D) (x := x) (y := y) (h := h)
        ⟨a, b, by simp only; omega, by simp only; omega, by simp only; omega⟩) (low _)

/-- **The pawl holds.** If a step takes the latch out, the button was already lifting the pawl to the
top of the tooth, or to one notch below. -/
theorem never_back (S : Shape D) (two : 2 ≤ D.tall) (go : Turn D s t) (into : clicked D s = true)
    (out : clicked D t = false) : t.y = s.y ∧ D.tall ≤ D.lift s.y + 1 := by
  obtain ⟨r, m, hand, falls, _⟩ := go
  obtain ⟨_, ey, ec⟩ := falls_same two falls
  rw [ec] at out
  rw [clicked_iff] at into
  rw [clicked_not] at out
  have behind := rest_behind S r
  have top := S.need_top
  have hd := S.hold_drop
  have hp := S.hold_pos
  cases hand with
  | latch y x p =>
    obtain ⟨⟨_, _, _, front, _⟩, hh⟩ := p
    refine ⟨ey.trans y, ?_⟩
    have h : m.h ≤ s.h + 1 := by rcases hh with h | h <;> omega
    have tall : D.tall ≤ m.h := by
      by_cases c : D.hold ≤ m.x
      · exact out.2 c
      · have e : m.x = D.hold - 1 := by omega
        have f := front (by omega)
        rw [e, top] at f
        exact f
    by_cases far : D.drop ≤ s.x
    · have := behind far
      omega
    · -- The pawl is down behind the tooth, and one notch does not lift it over.
      have b := r.1.2.2.2.2 (by omega) (by omega)
      omega
  | button x y p =>
    obtain ⟨⟨_, _, _, _, band⟩, hh⟩ := p
    have b := r.1.2.2.2.2
    have b' := band
    exfalso
    rcases hh with h | h <;> omega

/-- A step of the button never changes whether the latch is in, and a step of the latch leaves the
button alone. -/
theorem turn_one (S : Shape D) (two : 2 ≤ D.tall) (go : Turn D s t) :
    t.y = s.y ∨ clicked D t = clicked D s := by
  obtain ⟨r, m, hand, falls, _⟩ := go
  obtain ⟨_, ey, ec⟩ := falls_same two falls
  cases hand with
  | latch y x p => exact Or.inl (ey.trans y)
  | button x y p =>
    refine Or.inr (ec.trans ?_)
    obtain ⟨⟨_, _, _, _, _⟩, hh⟩ := p
    have b := r.1.2.2.2.2
    rw [Bool.eq_iff_iff, clicked_iff, clicked_iff]
    have := S.hold_drop
    rcases hh with h | h <;> omega

/-! ### The way of the pawl -/

/-- The height of the pawl when the latch has come from the outside to `x`. -/
def up (D : Device) (x y : Nat) : Nat :=
  if x < D.hold then max (D.need x) (D.lift y)
  else if x < D.drop ∧ 2 ≤ D.tall then max D.tall (D.lift y) else D.lift y

theorem up_front {x : Nat} (h : x < D.hold) (y : Nat) : up D x y = max (D.need x) (D.lift y) :=
  if_pos h

theorem up_band {x : Nat} (h : D.hold ≤ x) (h' : x < D.drop) (two : 2 ≤ D.tall) (y : Nat) :
    up D x y = max D.tall (D.lift y) := by
  unfold up
  rw [if_neg (by omega), if_pos ⟨h', two⟩]

theorem up_far {x : Nat} (h : D.hold ≤ x) (h' : D.drop ≤ x ∨ D.tall ≤ 1) (y : Nat) :
    up D x y = D.lift y := by
  unfold up
  rw [if_neg (by omega), if_neg (by omega)]

def onWay (D : Device) (x y : Nat) : Spot := ⟨x, y, up D x y⟩

/-- Three parts of the way. -/
theorem parts (D : Device) (x : Nat) : x < D.hold ∨ (D.hold ≤ x ∧ x < D.drop ∧ 2 ≤ D.tall) ∨
    (D.hold ≤ x ∧ (D.drop ≤ x ∨ D.tall ≤ 1)) := by omega

theorem rest_way {x y : Nat} (hx : x ≤ D.stop) (hy : y ≤ D.deep) : Rest D (onWay D x y) := by
  rcases parts D x with h | ⟨h, h', two⟩ | ⟨h, h'⟩
  · have e := up_front h y
    refine ⟨⟨hx, hy, ?_, fun _ => ?_, fun a => ?_⟩, fun t f => ?_⟩
    · simp only [onWay]; omega
    · simp only [onWay]; omega
    · simp only [onWay] at a; omega
    · unfold onWay at f
      generalize hu : up D x y = k at f
      cases f with
      | one fits =>
        have a := fits.2.2.1
        have b := fits.2.2.2.1 h
        simp only at a b
        omega
  · have e := up_band h h' two y
    refine ⟨⟨hx, hy, ?_, fun a => ?_, fun _ _ => ?_⟩, fun t f => ?_⟩
    · simp only [onWay]; omega
    · simp only [onWay] at a; omega
    · simp only [onWay]; omega
    · unfold onWay at f
      generalize hu : up D x y = k at f
      cases f with
      | one fits =>
        have a := fits.2.2.1
        have b := fits.2.2.2.2 h h'
        simp only at a b
        omega
  · have e := up_far h h' y
    refine ⟨⟨hx, hy, ?_, fun a => ?_, fun _ b => ?_⟩, fun t f => ?_⟩
    · simp only [onWay]; omega
    · simp only [onWay] at a; omega
    · simp only [onWay] at b ⊢; omega
    · unfold onWay at f
      generalize hu : up D x y = k at f
      cases f with
      | one fits =>
        have a := fits.2.2.1
        simp only at a
        omega

/-- The pawl falls through heights at which nothing is in its way. -/
theorem falls_down {x y : Nat} : ∀ (k h : Nat), (∀ j, h ≤ j → j < h + k → Fits D ⟨x, y, j⟩) →
    Falls D ⟨x, y, h + k⟩ ⟨x, y, h⟩
  | 0, _, _ => .stay
  | k + 1, h, free => by
    have a := falls_down k (h + 1) fun j a b => free j (by omega) (by omega)
    rw [Nat.add_right_comm] at a
    exact .more a (.one (free h (by omega) (by omega)))

theorem falls_to {x y a b : Nat} (le : b ≤ a) (free : ∀ j, b ≤ j → j < a → Fits D ⟨x, y, j⟩) :
    Falls D ⟨x, y, a⟩ ⟨x, y, b⟩ := by
  have f := falls_down (D := D) (x := x) (y := y) (a - b) b fun j h h' => free j h (by omega)
  rwa [Nat.add_sub_cancel' le] at f

/-- At these places the pawl may have any height from its resting height on. -/
theorem fits_above {x y j : Nat} (hx : x ≤ D.stop) (hy : y ≤ D.deep)
    (h : x < D.hold ∨ (D.hold ≤ x ∧ (D.drop ≤ x ∨ D.tall ≤ 1))) (le : up D x y ≤ j) :
    Fits D ⟨x, y, j⟩ := by
  rcases h with h | ⟨h, h'⟩
  · have e := up_front h y
    refine ⟨hx, hy, ?_, fun _ => ?_, fun a => ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only at a; omega
  · have e := up_far h h' y
    refine ⟨hx, hy, ?_, fun a => ?_, fun _ b => ?_⟩
    · simp only; omega
    · simp only at a; omega
    · simp only at b ⊢; omega

section turns

variable {x y x' y' : Nat}

/-- Two neighbouring places. -/
def Near (x y x' y' : Nat) : Prop :=
  (y' = y ∧ (x' = x + 1 ∨ x = x' + 1)) ∨ (x' = x ∧ (y' = y + 1 ∨ y = y' + 1))

theorem hand_of {s m : Spot} (near : Near s.x s.y m.x m.y) (p : Pushed D s m) : Hand D s m := by
  rcases near with ⟨a, b⟩ | ⟨a, b⟩
  · exact .latch a b p
  · exact .button a b p

/-- A step on which the pawl stays or is pushed up by one notch. -/
theorem turn_rise (hx : x ≤ D.stop) (hy : y ≤ D.deep) (hx' : x' ≤ D.stop) (hy' : y' ≤ D.deep)
    (near : Near x y x' y') (le : up D x y ≤ up D x' y') (one : up D x' y' ≤ up D x y + 1) :
    Turn D (onWay D x y) (onWay D x' y') := by
  have goal := rest_way (D := D) hx' hy'
  refine ⟨rest_way hx hy, onWay D x' y', hand_of near ⟨goal.1, ?_⟩, .stay, goal⟩
  by_cases e : up D x' y' = up D x y
  · exact Or.inl e
  · refine Or.inr ⟨by simp only [onWay]; omega, fun f => ?_⟩
    -- Otherwise the pawl would rest lower.
    have f : Fits D ⟨x', y', up D x y⟩ := f
    have g := goal.2
    unfold onWay at g
    rw [show up D x' y' = up D x y + 1 by omega] at g
    exact g _ (.one f)

/-- A step after which the pawl falls. -/
theorem turn_sink (hx : x ≤ D.stop) (hy : y ≤ D.deep) (hx' : x' ≤ D.stop) (hy' : y' ≤ D.deep)
    (near : Near x y x' y') (le : up D x' y' ≤ up D x y)
    (free : x' < D.hold ∨ (D.hold ≤ x' ∧ (D.drop ≤ x' ∨ D.tall ≤ 1))) :
    Turn D (onWay D x y) (onWay D x' y') :=
  ⟨rest_way hx hy, ⟨x', y', up D x y⟩,
    hand_of near ⟨fits_above hx' hy' free le, Or.inl rfl⟩,
    falls_to le fun _ h _ => fits_above hx' hy' free h, rest_way hx' hy'⟩

/-- The latch can always be pushed in by one step. -/
theorem turn_in (S : Shape D) (hx : x < D.stop) (hy : y ≤ D.deep) :
    Turn D (onWay D x y) (onWay D (x + 1) y) := by
  have near : Near x y (x + 1) y := Or.inl ⟨rfl, Or.inl rfl⟩
  have hx0 : x ≤ D.stop := by omega
  have hx1 : x + 1 ≤ D.stop := hx
  have top := S.need_top
  rcases parts D (x + 1) with h | ⟨h, h', two⟩ | far
  · have e := up_front (show x < D.hold by omega) y
    have e' := up_front h y
    have := S.need_up x h
    exact turn_rise hx0 hy hx1 hy near (by omega) (by omega)
  · have e' := up_band h h' two y
    have e : up D x y = max D.tall (D.lift y) := by
      by_cases c : x < D.hold
      · have e := up_front c y
        rwa [show x = D.hold - 1 by omega, top, ← show x = D.hold - 1 by omega] at e
      · exact up_band (by omega) (by omega) two y
    exact turn_rise hx0 hy hx1 hy near (by omega) (by omega)
  · have e' := up_far far.1 far.2 y
    have low : D.lift y ≤ up D x y := (rest_way (D := D) hx0 hy).1.2.2.1
    exact turn_sink hx0 hy hx1 hy near (by omega) (Or.inr far)

/-- The latch can be pulled back as long as the pawl has not fallen, and also when the button lifts
the pawl to one notch below the top or higher. -/
theorem turn_out (S : Shape D) (hx : x < D.stop) (hy : y ≤ D.deep)
    (ok : x + 1 < D.drop ∨ D.tall ≤ D.lift y + 1) :
    Turn D (onWay D (x + 1) y) (onWay D x y) := by
  have near : Near (x + 1) y x y := Or.inl ⟨rfl, Or.inr rfl⟩
  have hx0 : x ≤ D.stop := by omega
  have hx1 : x + 1 ≤ D.stop := hx
  have top := S.need_top
  have hd := S.hold_drop
  rcases parts D x with h | ⟨h, h', two⟩ | far
  · have e := up_front h y
    by_cases c : x + 1 < D.hold
    · have e' := up_front c y
      have := S.need_up x c
      exact turn_sink hx1 hy hx0 hy near (by omega) (Or.inl h)
    · have k : x = D.hold - 1 := by omega
      have e : up D x y = max D.tall (D.lift y) := by
        rw [e, k, top]
      rcases parts D (x + 1) with h | ⟨h, h', two⟩ | far
      · exact absurd h c
      · have e' := up_band h h' two y
        exact turn_rise hx1 hy hx0 hy near (by omega) (by omega)
      · have e' := up_far far.1 far.2 y
        exact turn_rise hx1 hy hx0 hy near (by omega) (by omega)
  · have e := up_band h h' two y
    rcases parts D (x + 1) with h | ⟨h, h', two⟩ | far
    · omega
    · have e' := up_band h h' two y
      exact turn_rise hx1 hy hx0 hy near (by omega) (by omega)
    · have e' := up_far far.1 far.2 y
      exact turn_rise hx1 hy hx0 hy near (by omega) (by omega)
  · have e := up_far far.1 far.2 y
    have e' := up_far (D := D) (x := x + 1) (by omega) (by omega) y
    exact turn_rise hx1 hy hx0 hy near (by omega) (by omega)

/-- The button can be pushed in and let out where the pawl is not on the flat top of the tooth. -/
theorem turn_press (S : Shape D) (hx : x ≤ D.stop) (hy : y < D.deep)
    (free : x < D.hold ∨ (D.hold ≤ x ∧ (D.drop ≤ x ∨ D.tall ≤ 1))) :
    Turn D (onWay D x y) (onWay D x (y + 1)) ∧ Turn D (onWay D x (y + 1)) (onWay D x y) := by
  have hy0 : y ≤ D.deep := by omega
  have l := S.lift_up y hy
  have e : up D x y ≤ up D x (y + 1) ∧ up D x (y + 1) ≤ up D x y + 1 := by
    rcases free with h | ⟨h, h'⟩
    · have a := up_front h y
      have b := up_front h (y + 1)
      omega
    · have a := up_far h h' y
      have b := up_far h h' (y + 1)
      omega
  exact ⟨turn_rise hx hy0 hx hy (Or.inr ⟨rfl, Or.inl rfl⟩) e.1 e.2,
    turn_sink hx hy hx hy0 (Or.inr ⟨rfl, Or.inr rfl⟩) e.1 free⟩

/-- The pawl is down behind the tooth and the button is out. -/
theorem rest_caught (hx : D.hold ≤ x) (hx' : x ≤ D.stop) (hy : y ≤ D.deep) (low : D.lift y = 0) :
    Rest D ⟨x, y, 0⟩ := by
  refine ⟨⟨hx', hy, ?_, fun a => ?_, fun _ _ => Or.inl rfl⟩, fun t f => by cases f⟩
  · simp only; omega
  · simp only at a; omega

/-- Behind the tooth the latch has play. -/
theorem turn_caught (hx : D.hold ≤ x) (hx' : x < D.stop) (hy : y ≤ D.deep) (low : D.lift y = 0) :
    Turn D ⟨x, y, 0⟩ ⟨x + 1, y, 0⟩ ∧ Turn D ⟨x + 1, y, 0⟩ ⟨x, y, 0⟩ := by
  have a := rest_caught hx (Nat.le_of_lt hx') hy low
  have b := rest_caught (D := D) (x := x + 1) (by omega) hx' hy low
  exact ⟨⟨a, _, hand_of (m := ⟨x + 1, y, 0⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) ⟨b.1, Or.inl rfl⟩, .stay, b⟩,
    ⟨b, _, hand_of (m := ⟨x, y, 0⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) ⟨a.1, Or.inl rfl⟩, .stay, a⟩⟩

theorem clicked_way (two : 2 ≤ D.tall) :
    clicked D (onWay D x y) = decide (D.drop ≤ x) := by
  rw [Bool.eq_iff_iff, clicked_iff, decide_eq_true_iff]
  simp only [onWay]
  refine ⟨fun h => h.elim id fun ⟨a, _⟩ => ?_, Or.inl⟩
  by_cases c : D.drop ≤ x
  · exact c
  · have e := up_band a (by omega) two y
    omega

end turns

end pawl

/-! ### The box -/

section box

variable {n : Nat} {P : Type} {D : Device} {σ : Fin (n + 3) → Fin (n + 2) → Bool}

/-- The two rows of plates, and where latch, button and pawl stand. The switches are fixed. -/
structure Stand (n : Nat) where
  left : Fin (n + 3) → Bool
  right : Fin (n + 3) → Bool
  spot : Spot

/-- The state that we read. -/
def view (D : Device) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a : Stand n) : Shown n → Bool :=
  state σ a.left a.right (clicked D a.spot) (pressed D a.spot)

/-- What the solids allow. The rules about the rows are those of OneLatch.lean. But now the true
place of the latch and the button decides which of them are in force, also half-way. -/
structure Sound (D : Device) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a : Stand n) : Prop where
  rest : Rest D a.spot
  linked : ∀ u i, a.left u = true → a.right (other u i) = true → σ u i = true
  someLeft : ∃ u, a.left u = true
  someRight : ∃ v, a.right v = true
  oneLeft : a.spot.x < D.leftFree → ∀ u v, a.left u = true → a.left v = true → u = v
  oneRight : D.rightFree < a.spot.x → ∀ u v, a.right u = true → a.right v = true → u = v
  home : D.homeFrom < a.spot.y → ∀ v, a.right v = true → a.left v = true

/-- One step: the hand moves latch or button by a small step and the pawl falls, or it moves one
plate of a row. -/
inductive Step (D : Device) (σ : Fin (n + 3) → Fin (n + 2) → Bool) : Stand n → Stand n → Prop
  | turn {A B : Fin (n + 3) → Bool} {s t : Spot} : Sound D σ ⟨A, B, s⟩ → Sound D σ ⟨A, B, t⟩ →
      Turn D s t → Step D σ ⟨A, B, s⟩ ⟨A, B, t⟩
  | left {A A' B : Fin (n + 3) → Bool} {s : Spot} : Sound D σ ⟨A, B, s⟩ → Sound D σ ⟨A', B, s⟩ →
      OneMove A A' → Step D σ ⟨A, B, s⟩ ⟨A', B, s⟩
  | right {A B B' : Fin (n + 3) → Bool} {s : Spot} : Sound D σ ⟨A, B, s⟩ → Sound D σ ⟨A, B', s⟩ →
      OneMove B B' → Step D σ ⟨A, B, s⟩ ⟨A, B', s⟩

/-- The position of the puzzle that the box shows. -/
def shows (D : Device) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P)
    (a : Stand n) : P := reading name (view D σ a)

theorem view_legal (S : Shape D) (F : Safe D) {a : Stand n} (h : Sound D σ a) :
    Legal (view D σ a) := by
  refine ⟨h.linked, h.someLeft, h.someRight, fun out => h.oneLeft ?_, fun into => h.oneRight ?_,
    fun p => h.home (pressed_iff.1 p)⟩
  · have := clicked_not.1 out
    have := F.click
    omega
  · have := clicked_iff.1 into
    have := F.backlash
    have := S.hold_drop
    omega

/-- **Every step is a step of the rules, or nothing that we read has changed.** -/
theorem step_view (S : Shape D) (F : Safe D) {a b : Stand n} (h : Step D σ a b) :
    view D σ b = view D σ a ∨ (Moves Kept Legal (view D σ a) (view D σ b) ∧
      (clicked D a.spot = true → clicked D b.spot = false →
        b.spot.y = a.spot.y ∧ D.tall ≤ D.lift a.spot.y + 1)) := by
  cases h with
  | @turn A B s t hs ht go =>
    have ls := view_legal S F hs
    have lt := view_legal S F ht
    have back := never_back S F.tooth go
    by_cases c : clicked D t = clicked D s
    · by_cases p : pressed D t = pressed D s
      · exact Or.inl (by unfold view; simp only [c, p])
      · refine Or.inr ⟨⟨ls, lt, ⟨.button, p, fun j hj => ?_⟩, fun _ _ => rfl⟩, back⟩
        cases j <;> first | rfl | exact c | exact absurd rfl hj
    · have y : t.y = s.y := (turn_one S F.tooth go).resolve_right c
      refine Or.inr ⟨⟨ls, lt, ⟨.latch, c, fun j hj => ?_⟩, fun _ _ => rfl⟩, back⟩
      cases j <;> first | rfl | exact absurd rfl hj | (show pressed D t = pressed D s; unfold pressed; rw [y])
  | left hs ht m =>
    obtain ⟨u, hu, rest⟩ := m
    refine Or.inr ⟨⟨view_legal S F hs, view_legal S F ht, ⟨.left u, hu, fun j hj => ?_⟩,
      fun _ _ => rfl⟩, fun a b => ?_⟩
    · cases j with
      | left v => exact rest v fun e => hj (e ▸ rfl)
      | _ => rfl
    · rw [show clicked D _ = true from a] at b
      exact Bool.noConfusion b
  | right hs ht m =>
    obtain ⟨u, hu, rest⟩ := m
    refine Or.inr ⟨⟨view_legal S F hs, view_legal S F ht, ⟨.right u, hu, fun j hj => ?_⟩,
      fun _ _ => rfl⟩, fun a b => ?_⟩
    · cases j with
      | right v => exact rest v fun e => hj (e ▸ rfl)
      | _ => rfl
    · rw [show clicked D _ = true from a] at b
      exact Bool.noConfusion b

/-- A play of the box is a play of the rules. -/
theorem run_view {law : (Shown n → Bool) → (Shown n → Bool) → Prop} {name : Fin (n + 3) → P}
    (one : ∀ a b, Step D σ a b → view D σ b = view D σ a ∨
      Moves law Legal (view D σ a) (view D σ b)) {a b : Stand n} {k : Nat}
    (p : Run (Step D σ) (shows D σ name) a k b) :
    Run (Moves law Legal) (reading name) (view D σ a) k (view D σ b) := by
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    rcases one _ _ h with c | c
    · rw [c]; exact ih
    · exact .still ih c e
  | turn _ h e ih =>
    rcases one _ _ h with c | c
    · exact absurd (congrArg (reading name) c) e
    · exact .turn ih c e

/-! ### Stations -/

/-- The place of latch and button when both stand at an end. -/
def station (D : Device) (p q : Bool) : Spot :=
  onWay D (if p then D.stop else 0) (if q then D.deep else 0)

/-- The box at the stations that a state names. -/
def real (D : Device) (s : Shown n → Bool) : Stand n :=
  ⟨fun u => s (.left u), fun v => s (.right v), station D (s .latch) (s .button)⟩

theorem view_real (S : Shape D) (two : 2 ≤ D.tall) {s : Shown n → Bool} (sσ : OneLatch.Set σ s) :
    view D σ (real D s) = s := by
  have hp := S.hold_pos
  have hd := S.hold_drop
  have hs := S.drop_stop
  have hh := S.home_deep
  funext j
  cases j with
  | switch u i => exact (sσ u i).symm
  | left u => rfl
  | right v => rfl
  | latch =>
    show clicked D (station D _ _) = _
    unfold station
    rw [clicked_way two]
    cases s .latch
    · simp; omega
    · simpa using hs
  | button =>
    show pressed D (station D _ _) = _
    unfold station pressed onWay
    cases s .button
    · simp
    · simpa using hh

theorem end_x (S : Shape D) (p : Bool) : (if p then D.stop else 0) ≤ D.stop ∧
    ((if p then D.stop else 0) < D.hold ∨ (D.hold ≤ (if p then D.stop else 0) ∧
      (D.drop ≤ (if p then D.stop else 0) ∨ D.tall ≤ 1))) := by
  have hp := S.hold_pos
  have hd := S.hold_drop
  have hs := S.drop_stop
  cases p
  · exact ⟨Nat.zero_le _, Or.inl hp⟩
  · exact ⟨Nat.le_refl _, Or.inr ⟨Nat.le_trans hd hs, Or.inl hs⟩⟩

theorem end_y (D : Device) (q : Bool) : (if q then D.deep else 0) ≤ D.deep := by
  cases q
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- While one end of a move has the latch out and the other one in, the rows obey both rules. So the
latch may stand anywhere in between. -/
theorem sound_way {A B : Fin (n + 3) → Bool} {p q : Bool}
    (h : Legal (state σ A B p q)) {x y : Nat} (hx : x ≤ D.stop) (hy : y ≤ D.deep)
    (left : x < D.leftFree → p = false ∨ ∀ u v, A u = true → A v = true → u = v)
    (right : D.rightFree < x → p = true ∨ ∀ u v, B u = true → B v = true → u = v)
    (home : D.homeFrom < y → q = true) : Sound D σ ⟨A, B, onWay D x y⟩ :=
  ⟨rest_way hx hy, h.linked, h.someLeft, h.someRight,
    fun a => (left a).elim (fun e => h.oneLeft e) id,
    fun a => (right a).elim (fun e => h.oneRight e) id, fun a => h.home (home a)⟩

/-! ### Runs along a way -/

theorem along {S R : Type} {step : S → S → Prop} {read : S → R} (f : Nat → S) (a : Nat) :
    ∀ k, (∀ i, a ≤ i → i < a + k → step (f i) (f (i + 1)) ∧ read (f (i + 1)) = read (f i)) →
      Run step read (f a) 0 (f (a + k))
  | 0, _ => .stay
  | k + 1, h => by
    have r := along f a k fun i hi hk => h i hi (by omega)
    have g := h (a + k) (by omega) (by omega)
    exact .still r g.1 g.2

theorem along_back {S R : Type} {step : S → S → Prop} {read : S → R} (f : Nat → S) (a : Nat) :
    ∀ k, (∀ i, a ≤ i → i < a + k → step (f (i + 1)) (f i) ∧ read (f (i + 1)) = read (f i)) →
      Run step read (f (a + k)) 0 (f a)
  | 0, _ => .stay
  | k + 1, h => by
    have r := along_back f a k fun i hi hk => h i hi (by omega)
    have g := h (a + k) (by omega) (by omega)
    exact (Run.one g.1 g.2.symm).then r

theorem along_to {S R : Type} {step : S → S → Prop} {read : S → R} (f : Nat → S) {a b : Nat}
    (le : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → step (f i) (f (i + 1)) ∧ read (f (i + 1)) = read (f i)) :
    Run step read (f a) 0 (f b) := by
  have r := along f a (b - a) fun i hi hk => h i hi (by omega)
  rwa [Nat.add_sub_cancel' le] at r

theorem along_from {S R : Type} {step : S → S → Prop} {read : S → R} (f : Nat → S) {a b : Nat}
    (le : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → step (f (i + 1)) (f i) ∧ read (f (i + 1)) = read (f i)) :
    Run step read (f b) 0 (f a) := by
  have r := along_back f a (b - a) fun i hi hk => h i hi (by omega)
  rwa [Nat.add_sub_cancel' le] at r

/-- A play that counts one change of the reading exactly when the reading at its ends differs. -/
def Goes {S R : Type} (step : S → S → Prop) (read : S → R) (a b : S) : Prop :=
  (read b = read a → Run step read a 0 b) ∧ (read b ≠ read a → Run step read a 1 b)

theorem Goes.still {S R : Type} {step : S → S → Prop} {read : S → R} {a b : S}
    (r : Run step read a 0 b) (e : read b = read a) : Goes step read a b :=
  ⟨fun _ => r, fun h => absurd e h⟩

theorem Goes.one {S R : Type} {step : S → S → Prop} {read : S → R} {a b : S} (h : step a b) :
    Goes step read a b := ⟨fun e => .still .stay h e, fun e => .turn .stay h e⟩

theorem Goes.wrap {S R : Type} {step : S → S → Prop} {read : S → R} {a b c d : S}
    (r : Run step read a 0 b) (e : read b = read a) (g : Goes step read b c)
    (r' : Run step read c 0 d) (e' : read d = read c) : Goes step read a d := by
  refine ⟨fun h => (r.trans (g.1 ?_)).trans r', fun h => ?_⟩
  · rw [← e', h, e]
  · have x := (r.trans (g.2 fun h' => h (by rw [e', h', e]))).trans r'
    simpa using x

/-! ### Every step of the rules can be made -/

section lift

variable {name : Fin (n + 3) → P} {A B : Fin (n + 3) → Bool} {p q : Bool}

/-- What the box shows while the rows stand still. The button has no say. -/
theorem shows_way (two : 2 ≤ D.tall) (x y : Nat) (q : Bool) :
    shows D σ name ⟨A, B, onWay D x y⟩ =
      reading name (state σ A B (decide (D.drop ≤ x)) q) := by
  show reading name (state σ A B (clicked D (onWay D x y)) _) = _
  rw [clicked_way two]
  rfl

theorem latch_goes (S : Shape D) (F : Safe D) (out : Legal (state σ A B false q))
    (into : Legal (state σ A B true q)) :
    Goes (Step D σ) (shows D σ name) ⟨A, B, station D false q⟩ ⟨A, B, station D true q⟩ ∧
    (D.tall ≤ D.lift (if q then D.deep else 0) + 1 →
      Goes (Step D σ) (shows D σ name) ⟨A, B, station D true q⟩ ⟨A, B, station D false q⟩) := by
  have hp := S.hold_pos
  have hd := S.hold_drop
  have hs := S.drop_stop
  have hy := end_y D q
  have hq : D.homeFrom < (if q then D.deep else 0) → q = true := by cases q <;> simp
  show Goes (Step D σ) (shows D σ name) ⟨A, B, onWay D 0 _⟩ ⟨A, B, onWay D D.stop _⟩ ∧
    (_ → Goes (Step D σ) (shows D σ name) ⟨A, B, onWay D D.stop _⟩ ⟨A, B, onWay D 0 _⟩)
  generalize (if q then D.deep else 0) = y at hy hq ⊢
  let f : Nat → Stand n := fun x => ⟨A, B, onWay D x y⟩
  have ok : ∀ x, x ≤ D.stop → Sound D σ (f x) := fun x hx =>
    sound_way out hx hy (fun _ => Or.inl rfl) (fun _ => Or.inr (into.oneRight rfl)) hq
  have low : ∀ x, x < D.drop → shows D σ name (f x) = reading name (state σ A B false q) := by
    intro x hx
    rw [shows_way F.tooth x y q, decide_eq_false (by omega)]
  have high : ∀ x, D.drop ≤ x → shows D σ name (f x) = reading name (state σ A B true q) := by
    intro x hx
    rw [shows_way F.tooth x y q, decide_eq_true hx]
  have go : ∀ x, x < D.stop → Step D σ (f x) (f (x + 1)) := fun x hx =>
    .turn (ok x (Nat.le_of_lt hx)) (ok (x + 1) hx) (turn_in S hx hy)
  have e : D.drop - 1 + 1 = D.drop := by omega
  constructor
  · have one : Run (Step D σ) (shows D σ name) (f 0) 0 (f (D.drop - 1)) :=
      along_to (step := Step D σ) (read := shows D σ name) f (Nat.zero_le _) fun i _ hi =>
        ⟨go i (by omega), by rw [low _ (by omega), low _ (by omega)]⟩
    have two : Run (Step D σ) (shows D σ name) (f D.drop) 0 (f D.stop) :=
      along_to (step := Step D σ) (read := shows D σ name) f hs fun i hi hi' => ⟨go i hi', by rw [high _ (by omega), high _ hi]⟩
    have mid := go (D.drop - 1) (by omega)
    rw [e] at mid
    exact .wrap one ((low _ (by omega)).trans (low 0 (by omega)).symm) (.one mid) two
      ((high _ hs).trans (high _ (Nat.le_refl _)).symm)
  · intro free
    have back : ∀ x, x < D.stop → Step D σ (f (x + 1)) (f x) := fun x hx =>
      .turn (ok (x + 1) hx) (ok x (Nat.le_of_lt hx)) (turn_out S hx hy (Or.inr free))
    have one : Run (Step D σ) (shows D σ name) (f D.stop) 0 (f D.drop) :=
      along_from (step := Step D σ) (read := shows D σ name) f hs fun i hi hi' => ⟨back i hi', by rw [high _ (by omega), high _ hi]⟩
    have two : Run (Step D σ) (shows D σ name) (f (D.drop - 1)) 0 (f 0) :=
      along_from (step := Step D σ) (read := shows D σ name) f (Nat.zero_le _) fun i _ hi =>
        ⟨back i (by omega), by rw [low _ (by omega), low _ (by omega)]⟩
    have mid := back (D.drop - 1) (by omega)
    rw [e] at mid
    exact .wrap one ((high _ (Nat.le_refl _)).trans (high _ hs).symm) (.one mid) two
      ((low 0 (by omega)).trans (low _ (by omega)).symm)

/-- The button moves between its ends while the latch stands at one of its own ends. -/
theorem button_goes (S : Shape D) (F : Safe D) (press : Legal (state σ A B p true)) :
    Goes (Step D σ) (shows D σ name) ⟨A, B, station D p false⟩ ⟨A, B, station D p true⟩ ∧
      Goes (Step D σ) (shows D σ name) ⟨A, B, station D p true⟩ ⟨A, B, station D p false⟩ := by
  have hx := end_x S p
  have sl := S.left_stop
  have left : (if p then D.stop else 0) < D.leftFree → p = false := by
    cases p
    · simp
    · simp; omega
  have right : D.rightFree < (if p then D.stop else 0) → p = true := by cases p <;> simp
  show Goes (Step D σ) (shows D σ name) ⟨A, B, onWay D _ 0⟩ ⟨A, B, onWay D _ D.deep⟩ ∧
    Goes (Step D σ) (shows D σ name) ⟨A, B, onWay D _ D.deep⟩ ⟨A, B, onWay D _ 0⟩
  generalize (if p then D.stop else 0) = x at hx left right ⊢
  let f : Nat → Stand n := fun y => ⟨A, B, onWay D x y⟩
  have ok : ∀ y, y ≤ D.deep → Sound D σ (f y) := fun y hy =>
    sound_way press hx.1 hy (fun a => Or.inl (left a)) (fun a => Or.inl (right a)) fun _ => rfl
  have same : ∀ y y', shows D σ name (f y) = shows D σ name (f y') := fun y y' =>
    (shows_way F.tooth x y true).trans (shows_way F.tooth x y' true).symm
  have into : Run (Step D σ) (shows D σ name) (f 0) 0 (f D.deep) :=
    along_to (step := Step D σ) (read := shows D σ name) f (Nat.zero_le _) fun i _ hi => ⟨.turn (ok i (by omega)) (ok _ hi)
      (turn_press S hx.1 hi hx.2).1, same _ _⟩
  have out : Run (Step D σ) (shows D σ name) (f D.deep) 0 (f 0) :=
    along_from (step := Step D σ) (read := shows D σ name) f (Nat.zero_le _) fun i _ hi => ⟨.turn (ok _ hi) (ok i (by omega))
      (turn_press S hx.1 hi hx.2).2, same _ _⟩
  exact ⟨.still into (same _ _), .still out (same _ _)⟩

theorem set_state {s : Shown n → Bool} (sσ : OneLatch.Set σ s) :
    s = state σ (fun u => s (.left u)) (fun v => s (.right v)) (s .latch) (s .button) := by
  funext j
  cases j with
  | switch u i => exact sσ u i
  | _ => rfl

theorem sound_real (S : Shape D) {s : Shown n → Bool} (hs : Legal s) (sσ : OneLatch.Set σ s) :
    Sound D σ (real D s) := by
  have h := set_state sσ
  rw [h] at hs
  have sl := S.left_stop
  refine sound_way hs (end_x S _).1 (end_y D _) (fun a => Or.inl ?_) (fun a => Or.inl ?_)
    fun a => ?_
  · cases e : s .latch
    · rfl
    · rw [e] at a; simp at a; omega
  · cases e : s .latch
    · rw [e] at a; simp at a
    · rfl
  · cases e : s .button
    · rw [e] at a; simp at a
    · rfl

/-- **Every step of the rules can be made with the real latch.** The latch comes out only if the
button lifts the pawl. -/
theorem lift_one (S : Shape D) (F : Safe D) {s t : Shown n → Bool} (sσ : OneLatch.Set σ s)
    (m : Moves Kept Legal s t) (free : s .latch = true → t .latch = false →
      D.tall ≤ D.lift (if s .button then D.deep else 0) + 1) :
    Goes (Step D σ) (shows D σ name) (real D s) (real D t) := by
  obtain ⟨hs, ht, ⟨j, hj, rest⟩, kept⟩ := m
  have tσ : OneLatch.Set σ t := fun u i => (kept u i).trans (sσ u i)
  have rs := sound_real S hs sσ
  have rt := sound_real S ht tσ
  have es := set_state sσ
  have et := set_state tσ
  have left : (∀ u, j ≠ .left u) → (fun u => t (.left u)) = fun u => s (.left u) :=
    fun h => funext fun u => rest _ fun e => h u e.symm
  have right : (∀ u, j ≠ .right u) → (fun u => t (.right u)) = fun u => s (.right u) :=
    fun h => funext fun u => rest _ fun e => h u e.symm
  cases j with
  | switch u i => exact absurd (kept u i) hj
  | left u =>
    have eB := right (by simp)
    have el : t .latch = s .latch := rest _ (by simp)
    have eb : t .button = s .button := rest _ (by simp)
    unfold real at rs rt ⊢
    rw [eB, el, eb] at rt ⊢
    exact .one (.left rs rt ⟨u, hj, fun v hv => rest _ fun e => hv (by injection e)⟩)
  | right u =>
    have eA := left (by simp)
    have el : t .latch = s .latch := rest _ (by simp)
    have eb : t .button = s .button := rest _ (by simp)
    unfold real at rs rt ⊢
    rw [eA, el, eb] at rt ⊢
    exact .one (.right rs rt ⟨u, hj, fun v hv => rest _ fun e => hv (by injection e)⟩)
  | latch =>
    have eA := left (by simp)
    have eB := right (by simp)
    have eb : t .button = s .button := rest _ (by simp)
    unfold real
    rw [es] at hs
    rw [et] at ht
    rw [eA, eB, eb] at ht ⊢
    cases c : s .latch with
    | false =>
      have c' : t .latch = true := by
        cases h : t .latch with
        | true => rfl
        | false => exact absurd (h.trans c.symm) hj
      rw [c] at hs
      rw [c'] at ht ⊢
      exact (latch_goes S F hs ht).1
    | true =>
      have c' : t .latch = false := by
        cases h : t .latch with
        | false => rfl
        | true => exact absurd (h.trans c.symm) hj
      rw [c] at hs
      rw [c'] at ht ⊢
      exact (latch_goes S F ht hs).2 (free c c')
  | button =>
    have eA := left (by simp)
    have eB := right (by simp)
    have el : t .latch = s .latch := rest _ (by simp)
    unfold real
    rw [es] at hs
    rw [et] at ht
    rw [eA, eB, el] at ht ⊢
    cases c : s .button with
    | false =>
      have c' : t .button = true := by
        cases h : t .button with
        | true => rfl
        | false => exact absurd (h.trans c.symm) hj
      rw [c'] at ht ⊢
      exact (button_goes S F ht).1
    | true =>
      have c' : t .button = false := by
        cases h : t .button with
        | false => rfl
        | true => exact absurd (h.trans c.symm) hj
      rw [c] at hs
      rw [c']
      exact (button_goes S F hs).2

/-- A play of the rules is a play of the box. -/
theorem lift_run (S : Shape D) (F : Safe D) {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (kept : ∀ s t, law s t → Kept s t)
    (free : ∀ s t, law s t → s .latch = true → t .latch = false →
      D.tall ≤ D.lift (if s .button then D.deep else 0) + 1)
    {s t : Shown n → Bool} {k : Nat} (sσ : OneLatch.Set σ s)
    (r : Run (Moves law Legal) (reading name) s k t) :
    OneLatch.Set σ t ∧ Run (Step D σ) (shows D σ name) (real D s) k (real D t) := by
  have read : ∀ {s : Shown n → Bool}, OneLatch.Set σ s →
      shows D σ name (real D s) = reading name s := fun h =>
    congrArg (reading name) (view_real S F.tooth h)
  have next : ∀ {s t : Shown n → Bool}, OneLatch.Set σ s → Moves law Legal s t →
      OneLatch.Set σ t ∧ Goes (Step D σ) (shows D σ name) (real D s) (real D t) := fun sσ m =>
    ⟨fun u i => (kept _ _ m.2.2.2 u i).trans (sσ u i),
      lift_one S F sσ ⟨m.1, m.2.1, m.2.2.1, kept _ _ m.2.2.2⟩ (free _ _ m.2.2.2)⟩
  induction r with
  | stay => exact ⟨sσ, .stay⟩
  | still _ h e ih =>
    obtain ⟨bσ, ih⟩ := ih
    obtain ⟨cσ, g⟩ := next bσ h
    exact ⟨cσ, ih.trans (g.1 (by rw [read bσ, read cσ, e]))⟩
  | turn _ h e ih =>
    obtain ⟨bσ, ih⟩ := ih
    obtain ⟨cσ, g⟩ := next bσ h
    exact ⟨cσ, ih.trans (g.2 (by rw [read bσ, read cσ]; exact e))⟩

/-! ### Half-way places -/

/-- A resting pawl lies on what is under it, or it is down behind the tooth. -/
theorem rest_cases (S : Shape D) {s : Spot} (r : Rest D s) : s = onWay D s.x s.y ∨
    (D.hold ≤ s.x ∧ s.x < D.drop ∧ s.h = 0 ∧ D.lift s.y = 0) := by
  obtain ⟨x, y, h⟩ := s
  obtain ⟨fits, low⟩ := r
  have hd := S.hold_drop
  have fits := fits
  obtain ⟨a, b, c, d, e⟩ := fits
  simp only at a b c d e ⊢
  have sink : ∀ k, h = k + 1 → D.lift y ≤ k → (x < D.hold → D.need x ≤ k) →
      (D.hold ≤ x → x < D.drop → k = 0 ∨ D.tall ≤ k) → False := by
    intro k e a' b' c'
    subst e
    exact low _ (.one ⟨a, b, a', b', c'⟩)
  have done : h = up D x y → (⟨x, y, h⟩ : Spot) = onWay D x y := fun e => by rw [e]; rfl
  rcases parts D x with f | ⟨f, f', two⟩ | f
  · refine Or.inl (done ?_)
    have u := up_front f y
    have d := d f
    cases h with
    | zero => omega
    | succ k =>
      by_cases g : k + 1 = up D x y
      · exact g
      · exact (sink k rfl (by omega) (fun _ => by omega) (fun _ => by omega)).elim
  · have u := up_band f f' two y
    rcases e f f' with z | z
    · exact Or.inr ⟨f, f', z, by omega⟩
    · refine Or.inl (done ?_)
      cases h with
      | zero => omega
      | succ k =>
        by_cases g : k + 1 = up D x y
        · exact g
        · exact (sink k rfl (by omega) (fun _ => by omega) (fun _ _ => by omega)).elim
  · have u := up_far f.1 f.2 y
    refine Or.inl (done ?_)
    cases h with
    | zero => omega
    | succ k =>
      by_cases g : k + 1 = up D x y
      · exact g
      · exact (sink k rfl (by omega) (fun _ => by omega) (fun _ _ => by omega)).elim

/-- **From every half-way place the box can go to a station, and what it shows stays.** -/
theorem go_station (S : Shape D) (F : Safe D) {a : Stand n} (ha : Sound D σ a) :
    Run (Step D σ) (shows D σ name) a 0 (real D (view D σ a)) := by
  obtain ⟨A, B, s⟩ := a
  have legal := view_legal S F ha
  have hd := S.hold_drop
  have hs := S.drop_stop
  have hx : s.x ≤ D.stop := ha.rest.1.1
  have hy : s.y ≤ D.deep := ha.rest.1.2.1
  have q : D.homeFrom < s.y → pressed D s = true := fun h => pressed_iff.2 h
  -- First the latch goes to one of its ends.
  have slide : Run (Step D σ) (shows D σ name) ⟨A, B, s⟩ 0
      ⟨A, B, onWay D (if clicked D s then D.stop else 0) s.y⟩ := by
    cases c : clicked D s with
    | true =>
      have at' : D.hold ≤ s.x := by have := clicked_iff.1 c; omega
      have ok : ∀ x, s.x ≤ x → x ≤ D.stop → Sound D σ ⟨A, B, onWay D x s.y⟩ := fun x h h' =>
        sound_way legal h' hy (fun f => Or.inr (ha.oneLeft (show s.x < D.leftFree by omega)))
          (fun _ => Or.inl c) q
      have far : ∀ x, D.drop ≤ x → s.x ≤ x → x ≤ D.stop → Run (Step D σ) (shows D σ name)
          ⟨A, B, onWay D x s.y⟩ 0 ⟨A, B, onWay D D.stop s.y⟩ := fun x h h' h'' =>
        along_to (step := Step D σ) (read := shows D σ name) (fun x => ⟨A, B, onWay D x s.y⟩) h'' fun i hi hi' =>
          ⟨.turn (ok i (by omega) (by omega)) (ok _ (by omega) hi') (turn_in S hi' hy), by
            rw [shows_way F.tooth _ _ true, shows_way F.tooth _ _ true,
              decide_eq_true (show D.drop ≤ i + 1 by omega),
              decide_eq_true (show D.drop ≤ i by omega)]⟩
      rcases rest_cases S ha.rest with e | ⟨_, h', h0, l0⟩
      · have e : s = onWay D s.x s.y := e
        have f : D.drop ≤ s.x := by
          rw [e, clicked_way F.tooth] at c
          exact of_decide_eq_true c
        have r := far s.x f (Nat.le_refl _) hx
        rw [← e] at r
        exact r
      · have h0 : s.h = 0 := h0
        have l0 : D.lift s.y = 0 := l0
        have h' : s.x < D.drop := h'
        have top := up_far (D := D) (x := D.drop) hd (Or.inl (Nat.le_refl _)) s.y
        have okc : ∀ x, s.x ≤ x → x ≤ D.stop → Sound D σ ⟨A, B, ⟨x, s.y, 0⟩⟩ := fun x h hh =>
          { ok x h hh with rest := rest_caught (Nat.le_trans at' h) hh hy l0 }
        have seen' : ∀ x, s.x ≤ x → shows D σ name (⟨A, B, ⟨x, s.y, 0⟩⟩ : Stand n) =
            reading name (state σ A B true true) := by
          intro x h
          have e : clicked D ⟨x, s.y, 0⟩ = true :=
            clicked_iff.2 (Or.inr ⟨Nat.le_trans at' h, by have := F.tooth; show 0 < D.tall; omega⟩)
          show reading name (state σ A B (clicked D _) _) = _
          rw [e]
          rfl
        have r : Run (Step D σ) (shows D σ name) ⟨A, B, ⟨s.x, s.y, 0⟩⟩ 0
            ⟨A, B, ⟨D.drop, s.y, 0⟩⟩ :=
          along_to (step := Step D σ) (read := shows D σ name) (fun x => ⟨A, B, ⟨x, s.y, 0⟩⟩) (Nat.le_of_lt h') fun i hi hi' =>
            ⟨.turn (okc i hi (by omega)) (okc _ (by omega) (by omega))
              (turn_caught (Nat.le_trans at' hi) (by omega) hy l0).1,
              (seen' _ (by omega)).trans (seen' _ hi).symm⟩
        have e : (⟨D.drop, s.y, 0⟩ : Spot) = onWay D D.drop s.y := by
          unfold onWay
          rw [top, l0]
        have e' : s = ⟨s.x, s.y, 0⟩ := by rw [← h0]
        rw [e, ← e'] at r
        exact r.then (far D.drop (Nat.le_refl _) (Nat.le_of_lt h') hs)
    | false =>
      have f := clicked_not.1 c
      have e : s = onWay D s.x s.y := by
        rcases rest_cases S ha.rest with e | ⟨h, _, h0, _⟩
        · exact e
        · have h0 : s.h = 0 := h0
          have := f.2 h
          have := F.tooth
          omega
      have ok : ∀ x, x ≤ s.x → Sound D σ ⟨A, B, onWay D x s.y⟩ := fun x h =>
        sound_way legal (Nat.le_trans h hx) hy (fun _ => Or.inl c)
          (fun f => Or.inr (ha.oneRight (show D.rightFree < s.x by omega))) q
      have r : Run (Step D σ) (shows D σ name) ⟨A, B, onWay D s.x s.y⟩ 0
          ⟨A, B, onWay D 0 s.y⟩ :=
        along_from (step := Step D σ) (read := shows D σ name) (fun x => ⟨A, B, onWay D x s.y⟩) (Nat.zero_le _) fun i _ hi =>
          ⟨.turn (ok _ hi) (ok i (by omega)) (turn_out S (by omega) hy (Or.inl (by omega))), by
            rw [shows_way F.tooth _ _ true, shows_way F.tooth _ _ true,
              decide_eq_false (show ¬ D.drop ≤ i + 1 by omega),
              decide_eq_false (show ¬ D.drop ≤ i by omega)]⟩
      rw [← e] at r
      exact r
  -- Then the button goes to one of its ends.
  refine slide.then ?_
  show Run _ _ _ 0 ⟨A, B, onWay D (if clicked D s then D.stop else 0)
    (if pressed D s then D.deep else 0)⟩
  have sl := S.left_stop
  have ex := end_x S (clicked D s)
  have left : (if clicked D s then D.stop else 0) < D.leftFree → clicked D s = false := by
    cases clicked D s
    · simp
    · simp; omega
  have right : D.rightFree < (if clicked D s then D.stop else 0) → clicked D s = true := by
    cases clicked D s <;> simp
  generalize (if clicked D s then D.stop else 0) = x at ex left right ⊢
  have same : ∀ y y', shows D σ name (⟨A, B, onWay D x y⟩ : Stand n) =
      shows D σ name ⟨A, B, onWay D x y'⟩ := fun y y' =>
    (shows_way F.tooth x y true).trans (shows_way F.tooth x y' true).symm
  cases c : pressed D s with
  | true =>
    have ok : ∀ y, y ≤ D.deep → Sound D σ ⟨A, B, onWay D x y⟩ := fun y hy =>
      sound_way legal ex.1 hy (fun a => Or.inl (left a)) (fun a => Or.inl (right a)) fun _ => c
    show Run _ _ _ 0 ⟨A, B, onWay D x D.deep⟩
    exact along_to (step := Step D σ) (read := shows D σ name) (fun y => ⟨A, B, onWay D x y⟩) hy fun i _ hi' =>
      ⟨.turn (ok i (by omega)) (ok _ hi') (turn_press S ex.1 hi' ex.2).1, same _ _⟩
  | false =>
    have h : ¬ D.homeFrom < s.y := fun h => by rw [q h] at c; exact Bool.noConfusion c
    have ok : ∀ y, y ≤ s.y → Sound D σ ⟨A, B, onWay D x y⟩ := fun y hh =>
      sound_way legal ex.1 (Nat.le_trans hh hy) (fun a => Or.inl (left a))
        (fun a => Or.inl (right a)) fun f => absurd (Nat.lt_of_lt_of_le f hh) h
    show Run _ _ _ 0 ⟨A, B, onWay D x 0⟩
    exact along_from (step := Step D σ) (read := shows D σ name) (fun y => ⟨A, B, onWay D x y⟩) (Nat.zero_le _) fun i _ hi =>
      ⟨.turn (ok _ hi) (ok i (by omega)) (turn_press S ex.1 (by omega) ex.2).2, same _ _⟩

end lift

/-! ### The real latch plays every puzzle -/

/-- **With four conditions on its sizes the real latch does what the house rule asks.** The box may
start at any half-way place. It reaches a station `t` with `k` changes of the shown position exactly
when the puzzle has a solution with `k` moves. The puzzle may have one-way moves. -/
theorem pawl_plays (S : Shape D) (G : Good D) {name : Fin (n + 3) → P}
    (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) {a : Stand n} (ha : Sound D (code name Z) a)
    {t : Shown n → Bool} (ht : Legal t) (tσ : OneLatch.Set (code name Z) t) (k : Nat) :
    Run (Step D (code name Z)) (shows D (code name Z) name) a k (real D t) ↔
      Z.Route (shows D (code name Z) name a) k (reading name t) := by
  have la := view_legal S G.toSafe ha
  constructor
  · intro r
    have r := run_view (law := Latch) (fun a b h => ?_) r
    · rw [view_real S G.tooth tσ] at r
      exact (latch_plays (fun _ _ => wheel_latch) (fun _ _ h => h) onto Z la ht
        (fun _ _ => rfl) tσ k).1 r
    · refine (step_view S G.toSafe h).imp id fun ⟨m, back⟩ => ⟨m.1, m.2.1, m.2.2.1, m.2.2.2, ?_⟩
      intro i o
      have b := back i o
      have y : a.spot.y ≤ D.deep := by
        cases h with
        | turn hs _ _ => exact hs.rest.1.2.1
        | left hs _ _ => exact hs.rest.1.2.1
        | right hs _ _ => exact hs.rest.1.2.1
      exact pressed_iff.2 (G.release _ y b.2)
  · intro r
    have r := (latch_plays (law := Wheel) (fun _ _ h => h) (fun _ _ => wheel_latch) onto Z la ht
      (fun _ _ => rfl) tσ k).2 r
    have l := (lift_run (D := D) S G.toSafe (fun _ _ h => h.1) (fun s t w i o => ?_)
      (fun _ _ => rfl) r).2
    · simpa using (go_station S G.toSafe ha).trans l
    · rw [(wheel_latch w).2 i o]
      have := S.lift_deep
      show D.tall ≤ D.lift D.deep + 1
      omega

/-- **Nothing forbidden happens, not even half-way.** Every play from any place to any place follows
moves of the puzzle. -/
theorem no_cheat (S : Shape D) (G : Good D) {name : Fin (n + 3) → P}
    (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) {a b : Stand n} (ha : Sound D (code name Z) a)
    (hb : Sound D (code name Z) b) {k : Nat}
    (r : Run (Step D (code name Z)) (shows D (code name Z) name) a k b) :
    Z.Route (shows D (code name Z) name a) k (shows D (code name Z) name b) :=
  (pawl_plays S G onto Z ha (view_legal S G.toSafe hb) (fun _ _ => rfl) k).1
    (r.trans (go_station S G.toSafe hb))

/-! ### The owner's pin -/

/-- The same latch while a pin holds the pawl up. -/
def pinned (D : Device) : Device := { D with lift := fun _ => D.tall }

theorem pinned_shape (S : Shape D) : Shape (pinned D) :=
  { S with lift_up := fun _ _ => ⟨Nat.le_refl _, Nat.le_succ _⟩, lift_deep := Nat.le_refl _ }

theorem pinned_safe (F : Safe D) : Safe (pinned D) := ⟨F.tooth, F.backlash, F.click⟩

/-- **With the pin the box is the same puzzle with every move made reversible.** The button is not
needed for that. -/
theorem pinned_plays (S : Shape D) (F : Safe D) {name : Fin (n + 3) → P}
    (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) {a : Stand n}
    (ha : Sound (pinned D) (code name Z) a) {t : Shown n → Bool} (ht : Legal t)
    (tσ : OneLatch.Set (code name Z) t) (k : Nat) :
    Run (Step (pinned D) (code name Z)) (shows (pinned D) (code name Z) name) a k
      (real (pinned D) t) ↔
      (both Z).Route (shows (pinned D) (code name Z) name a) k (reading name t) := by
  have S := pinned_shape S
  have F := pinned_safe F
  have la := view_legal S F ha
  rw [show shows (pinned D) (code name Z) name a =
    reading name (view (pinned D) (code name Z) a) from rfl,
    ← free_plays onto Z la ht (fun _ _ => rfl) tσ k]
  constructor
  · intro r
    have r := run_view (law := Kept) (fun _ _ h => (step_view S F h).imp id And.left) r
    rwa [view_real S F.tooth tσ] at r
  · intro r
    have l := (lift_run S F (fun _ _ h => h) (fun _ _ _ _ _ => Nat.le_succ _)
      (fun _ _ => rfl) r).2
    simpa using (go_station S F ha).trans l

theorem route_then {Z : Puzzle P} {p q r : P} {j k : Nat} (a : Z.Route p j q)
    (b : Z.Route q k r) : ∃ l, Z.Route p l r := by
  induction b with
  | stay => exact ⟨_, a⟩
  | move _ m ih => exact ih.elim fun l h => ⟨_, .move h m⟩

/-- **The pin is a reset.** Whatever was played from `p` to `q`, with the pin in place there is a way
from `q` back to `p`. -/
theorem way_home {Z : Puzzle P} {p q : P} {k : Nat} (r : Z.Route p k q) :
    ∃ l, (both Z).Route q l p := by
  induction r with
  | stay => exact ⟨0, .stay⟩
  | move _ m ih =>
    exact ih.elim fun l h => route_then (.move .stay (Or.inr m)) h

/-! ### None of the four conditions can be left out -/

section limits

variable {u v w : Fin (n + 3)} {x y : Nat}

/-- There is a play, whatever it shows on the way. -/
def Reach (D : Device) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a b : Stand n) : Prop :=
  Run (Step D σ) (fun _ => ()) a 0 b

theorem reach_run {S R : Type} {step : S → S → Prop} {read : S → R} {a b : S} {k : Nat}
    (r : Run step (fun _ => ()) a k b) : ∃ k, Run step read a k b := by
  induction r with
  | stay => exact ⟨0, .stay⟩
  | @still _ b c _ h _ ih =>
    obtain ⟨j, r⟩ := ih
    exact (Classical.em (read c = read b)).elim (fun e => ⟨j, .still r h e⟩)
      fun e => ⟨j + 1, .turn r h e⟩
  | turn _ _ e _ => exact absurd rfl e

/-- Only `u` is on in the left row and only `v` in the right row. -/
theorem sound_only {s : Spot} (link : Linked σ u v) (r : Rest D s) (home : D.homeFrom < s.y → u = v) :
    Sound D σ ⟨only u, only v, s⟩ := by
  refine ⟨r, fun a i ha hb => ?_, some_only u, some_only v, fun _ a b ha hb => ?_,
    fun _ a b ha hb => ?_, fun h a ha => ?_⟩
  · have e : a = u := only_iff.1 ha
    have e' : other a i = v := only_iff.1 hb
    subst e
    exact link i e'
  · exact (only_iff.1 ha).trans (only_iff.1 hb).symm
  · exact (only_iff.1 ha).trans (only_iff.1 hb).symm
  · show only u a = true
    rw [home h]
    exact ha

/-- Where the left row is free, one plate can take the place of another. -/
theorem swap_left {s : Spot} (r : Rest D s) (far : D.leftFree ≤ s.x) (low : s.y ≤ D.homeFrom)
    (lu : Linked σ u w) (lv : Linked σ v w) :
    Reach D σ ⟨only v, only w, s⟩ ⟨only u, only w, s⟩ := by
  refine exchange (step := Step D σ) (read := fun _ => ()) (fun C => ⟨C, only w, s⟩) (fun C => Sound D σ ⟨C, only w, s⟩)
    (fun C C' h h' m => ⟨.left h h' m, rfl⟩) (only v) (only u) fun C some all => ?_
  refine ⟨r, fun a i ha hb => ?_, ?_, some_only w, fun h => ?_, fun _ a b ha hb => ?_, fun h => ?_⟩
  · have hb : other a i = w := only_iff.1 hb
    rcases all a ha with e | e
    · have e : a = v := only_iff.1 e
      subst e
      exact lv i hb
    · have e : a = u := only_iff.1 e
      subst e
      exact lu i hb
  · exact some.elim (fun h => ⟨v, h v (only_iff.2 rfl)⟩) fun h => ⟨u, h u (only_iff.2 rfl)⟩
  · exact absurd h (Nat.not_lt.2 far)
  · exact (only_iff.1 ha).trans (only_iff.1 hb).symm
  · exact absurd h (Nat.not_lt.2 low)

/-- Where the right row is free, one plate can take the place of another. -/
theorem swap_right {s : Spot} (r : Rest D s) (near : s.x ≤ D.rightFree) (low : s.y ≤ D.homeFrom)
    (lu : Linked σ w u) (lv : Linked σ w v) :
    Reach D σ ⟨only w, only v, s⟩ ⟨only w, only u, s⟩ := by
  refine exchange (step := Step D σ) (read := fun _ => ()) (fun C => ⟨only w, C, s⟩) (fun C => Sound D σ ⟨only w, C, s⟩)
    (fun C C' h h' m => ⟨.right h h' m, rfl⟩) (only v) (only u) fun C some all => ?_
  refine ⟨r, fun a i ha hb => ?_, some_only w, ?_, fun _ a b ha hb => ?_, fun h => ?_, fun h => ?_⟩
  · have ha : a = w := only_iff.1 ha
    subst ha
    rcases all _ hb with e | e
    · exact lv i (only_iff.1 e)
    · exact lu i (only_iff.1 e)
  · exact some.elim (fun h => ⟨v, h v (only_iff.2 rfl)⟩) fun h => ⟨u, h u (only_iff.2 rfl)⟩
  · exact (only_iff.1 ha).trans (only_iff.1 hb).symm
  · exact absurd h (Nat.not_lt.2 near)
  · exact absurd h (Nat.not_lt.2 low)

/-- The latch goes in while the rows rest. -/
theorem reach_in (S : Shape D) (link : Linked σ u v) (hy : y ≤ D.deep)
    (home : D.homeFrom < y → u = v) {a b : Nat} (le : a ≤ b) (hb : b ≤ D.stop) :
    Reach D σ ⟨only u, only v, onWay D a y⟩ ⟨only u, only v, onWay D b y⟩ :=
  along_to (step := Step D σ) (read := fun _ => ()) (fun x => ⟨only u, only v, onWay D x y⟩) le fun i _ hi' =>
    ⟨.turn (sound_only link (rest_way (by omega) hy) home)
      (sound_only link (rest_way (by omega) hy) home) (turn_in S (by omega) hy), rfl⟩

/-- The latch comes out while the rows rest. -/
theorem reach_out (S : Shape D) (link : Linked σ u v) (hy : y ≤ D.deep)
    (home : D.homeFrom < y → u = v) {b : Nat} (hb : b ≤ D.stop)
    (ok : b < D.drop ∨ D.tall ≤ D.lift y + 1) :
    Reach D σ ⟨only u, only v, onWay D b y⟩ ⟨only u, only v, onWay D 0 y⟩ :=
  along_from (step := Step D σ) (read := fun _ => ()) (fun x => ⟨only u, only v, onWay D x y⟩) (Nat.zero_le _) fun i _ hi =>
    ⟨.turn (sound_only link (rest_way (by omega) hy) home)
      (sound_only link (rest_way (by omega) hy) home)
      (turn_out S (by omega) hy (ok.imp (fun h => by omega) id)), rfl⟩

/-- The button goes in and comes out at either end of the latch. -/
theorem reach_press (S : Shape D) (link : Linked σ u v) (p : Bool) (hy : y ≤ D.deep)
    (home : D.homeFrom < y → u = v) :
    Reach D σ ⟨only u, only v, onWay D (if p then D.stop else 0) 0⟩
        ⟨only u, only v, onWay D (if p then D.stop else 0) y⟩ ∧
      Reach D σ ⟨only u, only v, onWay D (if p then D.stop else 0) y⟩
        ⟨only u, only v, onWay D (if p then D.stop else 0) 0⟩ := by
  have ex := end_x S p
  have ok : ∀ i, i ≤ y → Sound D σ ⟨only u, only v, onWay D (if p then D.stop else 0) i⟩ :=
    fun i hi => sound_only link (rest_way ex.1 (by omega)) fun h => home (Nat.lt_of_lt_of_le h hi)
  exact ⟨along_to (step := Step D σ) (read := fun _ => ()) (fun i => ⟨only u, only v, onWay D _ i⟩) (Nat.zero_le _) fun i _ hi =>
      ⟨.turn (ok i (by omega)) (ok _ hi) (turn_press S ex.1 (by omega) ex.2).1, rfl⟩,
    along_from (step := Step D σ) (read := fun _ => ()) (fun i => ⟨only u, only v, onWay D _ i⟩) (Nat.zero_le _) fun i _ hi =>
      ⟨.turn (ok _ hi) (ok i (by omega)) (turn_press S ex.1 (by omega) ex.2).2, rfl⟩⟩

theorem Reach.and {a b c : Stand n} (p : Reach D σ a b) (q : Reach D σ b c) : Reach D σ a c :=
  Run.then p q

/-- **Without one of the conditions the player can go back.** The puzzle has a move from `u` to `v`.
The box shows `v`, and the player brings it to `u`. -/
theorem cheat (S : Shape D) (zero : D.lift 0 = 0) (bad : ¬ Good D) (link : Linked σ u v) :
    Reach D σ ⟨only v, only v, onWay D 0 0⟩ ⟨only u, only u, onWay D 0 0⟩ := by
  have hd := S.hold_drop
  have hs := S.drop_stop
  have sl := S.left_stop
  have lv := linked_self σ v
  have lu := linked_self σ u
  have y0 : (0 : Nat) ≤ D.deep := Nat.zero_le _
  have h0 : ∀ {a b : Fin (n + 3)}, D.homeFrom < 0 → a = b := fun h => absurd h (Nat.not_lt_zero _)
  have start : Rest D (onWay D 0 0) := rest_way (Nat.zero_le _) y0
  have last : Reach D σ ⟨only u, only v, onWay D 0 0⟩ ⟨only u, only u, onWay D 0 0⟩ :=
    swap_right start (Nat.zero_le _) (Nat.zero_le _) lu link
  by_cases early : ∃ y, y ≤ D.deep ∧ D.tall ≤ D.lift y + 1 ∧ y ≤ D.homeFrom
  · -- The pawl slips before the button has joined the rows.
    obtain ⟨y, hy, slip, low⟩ := early
    have hh : ∀ {a b : Fin (n + 3)}, D.homeFrom < y → a = b := fun h =>
      absurd h (Nat.not_lt.2 low)
    exact (((((reach_in S lv y0 h0 (Nat.zero_le _) (Nat.le_refl _)).and
      (swap_left (rest_way (Nat.le_refl _) y0) sl (Nat.zero_le _) link lv)).and
      (reach_press S link true hy hh).1).and
      (reach_out S link hy hh (Nat.le_refl _) (Or.inr slip))).and
      (reach_press S link false hy hh).2).and last
  have two : 2 ≤ D.tall := by
    refine Decidable.byContradiction fun h => early ⟨0, y0, ?_, Nat.zero_le _⟩
    omega
  by_cases late : D.leftFree < D.drop
  · -- The left row is free before the pawl has fallen.
    have hx : D.leftFree ≤ D.stop := sl
    exact (((reach_in S lv y0 h0 (Nat.zero_le _) hx).and
      (swap_left (rest_way hx y0) (Nat.le_refl _) (Nat.zero_le _) link lv)).and
      (reach_out S link y0 h0 hx (Or.inl late))).and last
  by_cases loose : D.hold ≤ D.rightFree
  · -- The latch has so much play that the right row gets free behind the pawl.
    have far : ∀ x, D.drop ≤ x → onWay D x 0 = ⟨x, 0, 0⟩ := fun x h => by
      unfold onWay
      rw [up_far (by omega) (Or.inl h) 0, zero]
    have slack : ∀ {b : Fin (n + 3)}, Linked σ u b →
        Reach D σ ⟨only u, only b, ⟨D.stop, 0, 0⟩⟩ ⟨only u, only b, ⟨D.hold, 0, 0⟩⟩ ∧
        Reach D σ ⟨only u, only b, ⟨D.hold, 0, 0⟩⟩ ⟨only u, only b, ⟨D.stop, 0, 0⟩⟩ := by
      intro b lb
      have ok : ∀ x, D.hold ≤ x → x ≤ D.stop → Sound D σ ⟨only u, only b, ⟨x, 0, 0⟩⟩ :=
        fun x h h' => sound_only lb (rest_caught h h' y0 zero) h0
      exact ⟨along_from (step := Step D σ) (read := fun _ => ()) (fun x => ⟨only u, only b, ⟨x, 0, 0⟩⟩) (Nat.le_trans hd hs) fun i hi hi' =>
          ⟨.turn (ok _ (by omega) hi') (ok i hi (by omega)) (turn_caught hi hi' y0 zero).2, rfl⟩,
        along_to (step := Step D σ) (read := fun _ => ()) (fun x => ⟨only u, only b, ⟨x, 0, 0⟩⟩) (Nat.le_trans hd hs) fun i hi hi' =>
          ⟨.turn (ok i hi (by omega)) (ok _ (by omega) hi') (turn_caught hi hi' y0 zero).1, rfl⟩⟩
    have a := (reach_in S lv y0 h0 (Nat.zero_le _) (Nat.le_refl _)).and
      (swap_left (rest_way (Nat.le_refl _) y0) sl (Nat.zero_le _) link lv)
    have b := ((slack link).1.and (swap_right
      (rest_caught (Nat.le_refl _) (Nat.le_trans hd hs) y0 zero) loose (Nat.zero_le _) lu link)).and
      (slack lu).2
    rw [far D.stop hs] at a
    have c := a.and b
    rw [← far D.stop hs] at c
    have deep : D.deep ≤ D.deep := Nat.le_refl _
    have top := S.lift_deep
    exact ((c.and (reach_press S lu true deep fun _ => rfl).1).and
      (reach_out S lu deep (fun _ => rfl) (Nat.le_refl _) (Or.inr (by omega)))).and
      (reach_press S lu false deep fun _ => rfl).2
  exact absurd ⟨⟨two, by omega, by omega⟩, fun y hy slip =>
    Decidable.byContradiction fun h => early ⟨y, hy, slip, by omega⟩⟩ bad

/-- The box with this latch is the puzzle `Z`, read at the stations. -/
def Plays (D : Device) (name : Fin (n + 3) → P) (Z : Puzzle P) : Prop :=
  ∀ s t : Shown n → Bool, Legal s → Legal t → OneLatch.Set (code name Z) s →
    OneLatch.Set (code name Z) t → ∀ k,
      Run (Step D (code name Z)) (shows D (code name Z) name) (real D s) k (real D t) ↔
        Z.Route (reading name s) k (reading name t)

/-- Three positions and a single move, from 0 to 1. -/
def oneWay : Puzzle (Fin 3) := ⟨fun p q => p = 0 ∧ q = 1, fun p h => by
  have e : (0 : Fin 3) = 1 := h.1.symm.trans h.2
  exact absurd e (by decide)⟩

end limits

/-- **The four conditions are exactly what is needed.** A latch that is not good fails already for
the smallest one-way puzzle. A good one serves every puzzle, whatever the number of positions. -/
theorem exact_limits (S : Shape D) (zero : D.lift 0 = 0) :
    (Good D → ∀ (n : Nat) (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) →
      ∀ Z : Puzzle P, Plays D name Z) ∧
    (Plays (n := 0) D (fun u => u) oneWay → Good D) := by
  constructor
  · intro G n P name onto Z s t hs ht sσ tσ k
    have r := pawl_plays S G onto Z (sound_real S hs sσ) ht tσ k
    have e : shows D (code name Z) name (real D s) = reading name s :=
      congrArg (reading name) (view_real S G.tooth sσ)
    rw [e] at r
    exact r
  · intro plays
    refine Classical.byContradiction fun bad => ?_
    let σ := code (n := 0) (fun u => u) oneWay
    have link : Linked σ (0 : Fin 3) 1 := code_linked.2 (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨k, r⟩ := reach_run (read := shows D σ fun u => u) (cheat S zero bad link)
    have r := (plays (calm σ 1) (calm σ 0) (calm_legal σ 1) (calm_legal σ 0) (fun _ _ => rfl)
      (fun _ _ => rfl) k).1 r
    have e1 : reading (fun u => u) (calm σ (1 : Fin 3)) = 1 := calm_seen σ 1
    have e0 : reading (fun u => u) (calm σ (0 : Fin 3)) = 0 := calm_seen σ 0
    rw [e1, e0] at r
    have stuck : ∀ {k q}, oneWay.Route 1 k q → q = 1 := by
      intro k q r
      cases r with
      | stay => rfl
      | move _ m => exact m.2
    exact absurd (stuck r) (by decide)

end box

/-! ### A row of teeth -/

/-- **How fine a row of teeth has to be.** Teeth stand `pitch` steps apart, and the pawl falls `land`
steps behind the face of a tooth. Some tooth meets the conditions on backlash and click, however the
row is placed, exactly when a pitch and a land fit between the two free places of the rows. -/
theorem pitch_fits {pitch land rightFree leftFree : Nat} (pos : 0 < pitch) :
    (∀ first, 0 < first → first ≤ pitch → ∃ j,
      rightFree < first + pitch * j ∧ first + pitch * j + land ≤ leftFree) ↔
      rightFree + pitch + land ≤ leftFree := by
  constructor
  · intro all
    have split := Nat.div_add_mod rightFree pitch
    have small := Nat.mod_lt rightFree pos
    by_cases z : rightFree % pitch = 0
    · obtain ⟨j, above, below⟩ := all pitch pos (Nat.le_refl _)
      have more : rightFree / pitch < j + 1 := by
        refine Nat.lt_of_mul_lt_mul_left (a := pitch) ?_
        rw [Nat.mul_succ]
        omega
      have m := Nat.mul_le_mul_left pitch more
      rw [Nat.mul_succ, Nat.mul_succ] at m
      omega
    · obtain ⟨j, above, below⟩ := all (rightFree % pitch) (by omega) (by omega)
      have more : rightFree / pitch < j := by
        refine Nat.lt_of_mul_lt_mul_left (a := pitch) ?_
        omega
      have m := Nat.mul_le_mul_left pitch more
      rw [Nat.mul_succ] at m
      omega
  · intro fits first _ le
    refine ⟨(rightFree + pitch - first) / pitch, ?_⟩
    have split := Nat.div_add_mod (rightFree + pitch - first) pitch
    have small := Nat.mod_lt (rightFree + pitch - first) pos
    omega

end PawlLatch
