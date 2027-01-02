import UniversalBox

/-!
A falling domino makes a latch.

Solid blocks that only stop each other cannot make a one-way move. Every push can be pushed back
(`push_back`). A latch needs something more. This file shows that one small part with weight is
enough.

The latch is a hollow of eight cubes with three dominoes in it. The hand moves two of them, the bolt
and the button. The bolt slides to the side and the button slides up. The third domino is the pawl.
The hand does not touch it. It falls whenever there is room below it.

While the bolt is out, it lies under the pawl and holds it up. When the bolt goes in, the pawl falls
behind it and blocks the way back. The button lifts the pawl again. So the bolt goes in at any time,
and it comes out only while the button is in. This is the rule that OneLatch.lean calls `Latch`.

What is proved:

* `at_rest`. At first every domino may be shifted by any whole numbers. The arrangements that fit and
  in which the pawl cannot fall are exactly four. There is one for each choice of bolt out or in and
  button out or in.
* `falling_latch`. The hand pushes by one cube, and then the pawl falls as far as it can. This leads
  from one of the four arrangements to another exactly when one hand part changes its place and the
  bolt does not come out while the button is out.
* `push_back`. Without the fall every push can be undone. This holds for parts of any shape.

A push may take any group of parts along, as long as the bolt or the button is in the group. So the
button may lift the pawl.

The proof uses only that the pawl goes down whenever it can. It does not ask why. Weight does this
while the box stands upright. A spring above the pawl does it in every position of the box, but it
is one more part and it has to bend.

Limits. The parts move by whole cubes and do not turn. The bolt and the button are single dominoes
here. They are not yet joined to the plates of the box in OneLatch.lean. How the hand reaches the
bolt and the button from outside is not part of the model.
-/

namespace FallingLatch

open UniversalBox (Cells Place Legal Slide)

/-! ### Places and answers -/

theorem place_eq {p : Place} {x y z : Int} (hx : p.x = x) (hy : p.y = y) (hz : p.z = z) :
    p = ⟨x, y, z⟩ := by
  cases p; cases hx; cases hy; cases hz; rfl

theorem px {p q : Place} (h : p = q) : p.x = q.x := by rw [h]
theorem py {p q : Place} (h : p = q) : p.y = q.y := by rw [h]
theorem pz {p q : Place} (h : p = q) : p.z = q.z := by rw [h]

/-- Out is zero and in is one. -/
def bit (b : Bool) : Int := if b then 1 else 0

theorem bit01 (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem bit_inj {b c : Bool} (h : bit b = bit c) : b = c := by
  revert h
  cases b <;> cases c <;> decide

theorem bit_decide {e : Int} (h : e = 0 ∨ e = 1) : e = bit (decide (e = 1)) := by
  rcases h with h | h <;> subst h <;> rfl

/-! ### The hollow and the three dominoes -/

/-- The three dominoes. -/
inductive Domino | bolt | button | pawl
  deriving DecidableEq

open Domino

/-- The hollow of eight cubes. The third axis points up. -/
def room : Cells := fun x y z =>
  (x = 0 ∧ y = 0 ∧ 0 ≤ z ∧ z ≤ 1) ∨ (x = 0 ∧ y = 1 ∧ -2 ≤ z ∧ z ≤ 1) ∨
    (y = 0 ∧ z = 0 ∧ 0 ≤ x ∧ x ≤ 2)

/-- The dominoes, drawn with the bolt out, the button out and the pawl down. -/
def shape : Domino → Cells
  | bolt => fun x y z => 0 ≤ x ∧ x ≤ 1 ∧ y = 0 ∧ z = 0
  | button => fun x y z => x = 0 ∧ y = 1 ∧ -2 ≤ z ∧ z ≤ -1
  | pawl => fun x y z => x = 0 ∧ 0 ≤ y ∧ y ≤ 1 ∧ z = 0

/-- All three lie in the hollow and no two share a cube. Every shift of every domino is allowed. -/
abbrev Ok (a : Domino → Place) : Prop := Legal room shape a

/-- The bolt is in when `l` holds, the button is in when `b` holds, the pawl is up when `p` holds. -/
def stand (l b p : Bool) : Domino → Place
  | bolt => ⟨bit l, 0, 0⟩
  | button => ⟨0, 0, bit b⟩
  | pawl => ⟨0, 0, bit p⟩

theorem room_iff {x y z : Int} : room x y z ↔ (x = 0 ∧ y = 0 ∧ 0 ≤ z ∧ z ≤ 1) ∨
    (x = 0 ∧ y = 1 ∧ -2 ≤ z ∧ z ≤ 1) ∨ (y = 0 ∧ z = 0 ∧ 0 ≤ x ∧ x ≤ 2) := Iff.rfl

theorem bolt_cell {x y z : Int} (h : 0 ≤ x ∧ x ≤ 1 ∧ y = 0 ∧ z = 0) : shape bolt x y z := h
theorem button_cell {x y z : Int} (h : x = 0 ∧ y = 1 ∧ -2 ≤ z ∧ z ≤ -1) : shape button x y z := h
theorem pawl_cell {x y z : Int} (h : x = 0 ∧ 0 ≤ y ∧ y ≤ 1 ∧ z = 0) : shape pawl x y z := h

/-- Nothing else fits. The pawl may be down only while the bolt is in and the button is out. -/
theorem ok_stand {a : Domino → Place} (h : Ok a) :
    ∃ l b p, a = stand l b p ∧ (p = true ∨ (l = true ∧ b = false)) := by
  obtain ⟨fits, apart⟩ := h
  have b1 := room_iff.1 (fits bolt 0 0 0 (bolt_cell (by omega)))
  have b2 := room_iff.1 (fits bolt 1 0 0 (bolt_cell (by omega)))
  have u1 := room_iff.1 (fits button 0 1 (-2) (button_cell (by omega)))
  have u2 := room_iff.1 (fits button 0 1 (-1) (button_cell (by omega)))
  have p1 := room_iff.1 (fits pawl 0 0 0 (pawl_cell (by omega)))
  have p2 := room_iff.1 (fits pawl 0 1 0 (pawl_cell (by omega)))
  have c1 : ¬ ((a pawl).x - (a button).x = 0 ∧ (a pawl).y - (a button).y = 1 ∧
      -2 ≤ (a pawl).z - (a button).z ∧ (a pawl).z - (a button).z ≤ -1) := fun k =>
    apart pawl button (by decide) (a pawl).x (a pawl).y (a pawl).z
      (pawl_cell (by omega)) (button_cell k)
  have c2 : ¬ ((a pawl).x - (a button).x = 0 ∧ (a pawl).y + 1 - (a button).y = 1 ∧
      -2 ≤ (a pawl).z - (a button).z ∧ (a pawl).z - (a button).z ≤ -1) := fun k =>
    apart pawl button (by decide) (a pawl).x ((a pawl).y + 1) (a pawl).z
      (pawl_cell (by omega)) (button_cell k)
  have c3 : ¬ (0 ≤ (a pawl).x - (a bolt).x ∧ (a pawl).x - (a bolt).x ≤ 1 ∧
      (a pawl).y - (a bolt).y = 0 ∧ (a pawl).z - (a bolt).z = 0) := fun k =>
    apart pawl bolt (by decide) (a pawl).x (a pawl).y (a pawl).z
      (pawl_cell (by omega)) (bolt_cell k)
  have hb : ((a bolt).x = 0 ∨ (a bolt).x = 1) ∧ (a bolt).y = 0 ∧ (a bolt).z = 0 := by
    clear u1 u2 p1 p2 c1 c2 c3; omega
  have hp : (a pawl).x = 0 ∧ (a pawl).y = 0 ∧ ((a pawl).z = 0 ∨ (a pawl).z = 1) := by
    clear b1 b2 u1 u2 c1 c2 c3; omega
  have hu : (a button).x = 0 ∧ (a button).y = 0 ∧ ((a button).z = 0 ∨ (a button).z = 1) := by
    clear b1 b2 p1 p2 c3; omega
  have hk : (a pawl).z = 1 ∨ ((a bolt).x = 1 ∧ ¬ (a button).z = 1) := by
    clear b1 b2 p1 p2 u1 u2; omega
  refine ⟨decide ((a bolt).x = 1), decide ((a button).z = 1), decide ((a pawl).z = 1), ?_, ?_⟩
  · funext q
    cases q
    · exact place_eq (bit_decide hb.1) hb.2.1 hb.2.2
    · exact place_eq hu.1 hu.2.1 (bit_decide hu.2.2)
    · exact place_eq hp.1 hp.2.1 (bit_decide hp.2.2)
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    exact hk

theorem stand_ok {l b p : Bool} (h : p = true ∨ (l = true ∧ b = false)) : Ok (stand l b p) := by
  have h' : bit p = 1 ∨ (bit l = 1 ∧ bit b = 0) := by
    rcases h with h | ⟨h, k⟩
    · exact .inl (by rw [h]; rfl)
    · exact .inr ⟨by rw [h]; rfl, by rw [k]; rfl⟩
  have zl := bit01 l
  have zb := bit01 b
  have zp := bit01 p
  constructor
  · intro q x y z c
    cases q <;> simp only [shape, stand, room] at c ⊢ <;> omega
  · intro q r ne x y z c d
    cases q <;> cases r <;> first
      | exact ne rfl
      | (simp only [shape, stand] at c d <;> omega)

theorem stand_inj {l b p l' b' p' : Bool} (h : stand l b p = stand l' b' p') :
    l = l' ∧ b = b' ∧ p = p' :=
  ⟨bit_inj (px (congrFun h bolt)), bit_inj (pz (congrFun h button)), bit_inj (pz (congrFun h pawl))⟩

theorem stand_ok_iff {l b p : Bool} : Ok (stand l b p) ↔ p = true ∨ (l = true ∧ b = false) := by
  constructor
  · intro h
    obtain ⟨l', b', p', e, k⟩ := ok_stand h
    obtain ⟨e1, e2, e3⟩ := stand_inj e
    rw [e1, e2, e3]
    exact k
  · exact stand_ok

/-! ### The fall -/

/-- The pawl goes down by one cube. -/
def lower (a : Domino → Place) : Domino → Place
  | bolt => a bolt
  | button => a button
  | pawl => ⟨(a pawl).x, (a pawl).y, (a pawl).z - 1⟩

/-- The dominoes fit and the pawl cannot go down. -/
def Rest (a : Domino → Place) : Prop := Ok a ∧ ¬ Ok (lower a)

/-- The pawl falls cube by cube. -/
inductive Fall (a : Domino → Place) : (Domino → Place) → Prop
  | stay : Fall a a
  | drop {b} : Fall a b → Ok (lower b) → Fall a (lower b)

/-- The hand pushes by one cube. Any group of dominoes may go along, but the bolt or the button has
to be in it. -/
def Push (a b : Domino → Place) : Prop :=
  Ok a ∧ Ok b ∧ Slide a b ∧ (b bolt ≠ a bolt ∨ b button ≠ a button)

/-- One turn of the player. The hand pushes, and then the pawl falls until it rests. -/
def Turn (a c : Domino → Place) : Prop := ∃ b, Push a b ∧ Fall b c ∧ Rest c

/-- The pawl is down exactly when the bolt is in and the button is out. -/
def settled (l b : Bool) : Domino → Place := stand l b (!l || b)

theorem lower_up (l b : Bool) : lower (stand l b true) = stand l b false := by
  funext q
  cases q <;> rfl

theorem lower_down (l b : Bool) : ¬ Ok (lower (stand l b false)) := by
  intro h
  obtain ⟨l', b', p', e, _⟩ := ok_stand h
  have e : bit false - 1 = bit p' := pz (congrFun e pawl)
  have f : bit false = 0 := rfl
  have := bit01 p'
  omega

/-- **The arrangements at rest.** There is exactly one for every choice of the two hand parts. -/
theorem at_rest {a : Domino → Place} : Rest a ↔ ∃ l b, a = settled l b := by
  constructor
  · rintro ⟨ok, low⟩
    obtain ⟨l, b, p, e, h⟩ := ok_stand ok
    subst e
    cases p
    · rcases h with h | ⟨h, k⟩
      · exact absurd h (by decide)
      · subst h; subst k; exact ⟨true, false, rfl⟩
    · rw [lower_up, stand_ok_iff] at low
      refine ⟨l, b, ?_⟩
      cases l <;> cases b
      · rfl
      · rfl
      · exact absurd (.inr ⟨rfl, rfl⟩) low
      · rfl
  · rintro ⟨l, b, rfl⟩
    cases l <;> cases b
    · refine ⟨stand_ok (.inl rfl), ?_⟩
      show ¬ Ok (lower (stand false false true))
      rw [lower_up, stand_ok_iff]; decide
    · refine ⟨stand_ok (.inl rfl), ?_⟩
      show ¬ Ok (lower (stand false true true))
      rw [lower_up, stand_ok_iff]; decide
    · exact ⟨stand_ok (.inr ⟨rfl, rfl⟩), lower_down true false⟩
    · refine ⟨stand_ok (.inl rfl), ?_⟩
      show ¬ Ok (lower (stand true true true))
      rw [lower_up, stand_ok_iff]; decide

theorem settled_rest (l b : Bool) : Rest (settled l b) := at_rest.2 ⟨l, b, rfl⟩

theorem fall_keeps {a c : Domino → Place} (h : Fall a c) :
    c bolt = a bolt ∧ c button = a button := by
  induction h with
  | stay => exact ⟨rfl, rfl⟩
  | drop _ _ ih => exact ih

theorem fall_settled (l b : Bool) : Fall (stand l b true) (settled l b) := by
  cases l <;> cases b
  · exact .stay
  · exact .stay
  · have e : lower (stand true false true) = settled true false := lower_up true false
    have ok : Ok (lower (stand true false true)) := by rw [e]; exact (settled_rest true false).1
    have f := Fall.drop (.stay (a := stand true false true)) ok
    rw [e] at f
    exact f
  · exact .stay

/-! ### The pushes -/

theorem bolt_push {l b : Bool} (h : l = true → b = true) :
    Push (settled l b) (stand (!l) b true) := by
  refine ⟨(settled_rest l b).1, stand_ok (.inl rfl), ?_, .inl fun e => ?_⟩
  · cases l <;> cases b
    · exact ⟨1, 0, 0, by decide, fun q => by
        cases q <;> first | exact .inl rfl | exact .inr rfl⟩
    · exact ⟨1, 0, 0, by decide, fun q => by
        cases q <;> first | exact .inl rfl | exact .inr rfl⟩
    · exact absurd (h rfl) (by decide)
    · exact ⟨-1, 0, 0, by decide, fun q => by
        cases q <;> first | exact .inl rfl | exact .inr rfl⟩
  · have e : bit (!l) = bit l := px e
    cases l <;> exact absurd e (by decide)

theorem button_push (l b : Bool) : Push (settled l b) (stand l (!b) true) := by
  refine ⟨(settled_rest l b).1, stand_ok (.inl rfl), ?_, .inr fun e => ?_⟩
  · cases l <;> cases b
    · exact ⟨0, 0, 1, by decide, fun q => by
        cases q <;> first | exact .inl rfl | exact .inr rfl⟩
    · exact ⟨0, 0, -1, by decide, fun q => by
        cases q <;> first | exact .inl rfl | exact .inr rfl⟩
    · exact ⟨0, 0, 1, by decide, fun q => by
        cases q <;> first | exact .inl rfl | exact .inr rfl⟩
    · exact ⟨0, 0, -1, by decide, fun q => by
        cases q <;> first | exact .inl rfl | exact .inr rfl⟩
  · have e : bit (!b) = bit b := pz e
    cases b <;> exact absurd e (by decide)

/-- **One falling domino makes a latch.** A turn changes one of the two hand parts. Every such turn
is possible, except that the bolt does not come out while the button is out. -/
theorem falling_latch (l b l' b' : Bool) :
    Turn (settled l b) (settled l' b') ↔
      ((l' ≠ l ∧ b' = b) ∨ (l' = l ∧ b' ≠ b)) ∧ (l = true → l' = false → b = true) := by
  constructor
  · rintro ⟨mid, ⟨_, ok, ⟨dx, dy, dz, _, each⟩, moved⟩, fall, _⟩
    obtain ⟨m, n, q, e, hq⟩ := ok_stand ok
    subst e
    obtain ⟨fb, fu⟩ := fall_keeps fall
    have fb : bit l' = bit m := px fb
    have fu : bit b' = bit n := pz fu
    have hb : bit m = bit l ∨ (bit m = bit l + dx ∧ 0 = 0 + dy ∧ 0 = 0 + dz) := by
      rcases each bolt with e | e
      · exact .inl (px e)
      · exact .inr ⟨px e, py e, pz e⟩
    have hu : bit n = bit b ∨ (0 = 0 + dx ∧ 0 = 0 + dy ∧ bit n = bit b + dz) := by
      rcases each button with e | e
      · exact .inl (pz e)
      · exact .inr ⟨px e, py e, pz e⟩
    have hp : bit q = bit (!l || b) ∨
        (0 = 0 + dx ∧ 0 = 0 + dy ∧ bit q = bit (!l || b) + dz) := by
      rcases each pawl with e | e
      · exact .inl (pz e)
      · exact .inr ⟨px e, py e, pz e⟩
    have hm : bit m ≠ bit l ∨ bit n ≠ bit b := by
      rcases moved with h | h
      · exact .inl fun e => h (by show (⟨bit m, 0, 0⟩ : Place) = ⟨bit l, 0, 0⟩; rw [e])
      · exact .inr fun e => h (by show (⟨0, 0, bit n⟩ : Place) = ⟨0, 0, bit b⟩; rw [e])
    have hq' : bit q = 1 ∨ (bit m = 1 ∧ bit n = 0) := by
      rcases hq with h | ⟨h, k⟩
      · exact .inl (by rw [h]; rfl)
      · exact .inr ⟨by rw [h]; rfl, by rw [k]; rfl⟩
    have hr : bit l = 0 ∨ bit b = 1 ∨ bit (!l || b) = 0 := by cases l <;> cases b <;> decide
    have zl := bit01 l
    have zb := bit01 b
    have key : (bit l' ≠ bit l ∧ bit b' = bit b) ∨ (bit l' = bit l ∧ bit b' ≠ bit b) := by
      clear hp hq' hr; omega
    have key2 : bit l = 1 → bit l' = 0 → bit b = 1 := by
      intro x y; omega
    refine ⟨key.imp (fun h => ⟨fun e => h.1 (by rw [e]), bit_inj h.2⟩)
      (fun h => ⟨bit_inj h.1, fun e => h.2 (by rw [e])⟩), fun x y => ?_⟩
    have last := key2 (by rw [x]; rfl) (by rw [y]; rfl)
    exact bit_inj (show bit b = bit true from last)
  · rintro ⟨h | h, k⟩
    · have e : l' = !l := by
        have h := h.1
        revert h; clear k; cases l <;> cases l' <;> decide
      have e' := h.2
      subst e'
      subst e
      exact ⟨_, bolt_push (fun x => k x (by rw [x]; rfl)), fall_settled _ _, settled_rest _ _⟩
    · have e : b' = !b := by
        have h := h.2
        revert h; clear k; cases b <;> cases b' <;> decide
      have e' := h.1
      subst e'
      subst e
      exact ⟨_, button_push _ _, fall_settled _ _, settled_rest _ _⟩

/-- **Without the fall there is no latch.** Every push of solid parts can be pushed back. The parts
and the hollow may have any shape. -/
theorem push_back {P : Type} {room : Cells} {shape : P → Cells} {a b : P → Place}
    (h : Legal room shape a ∧ Legal room shape b ∧ Slide a b) :
    Legal room shape b ∧ Legal room shape a ∧ Slide b a := by
  obtain ⟨ok, ok', dx, dy, dz, one, each⟩ := h
  refine ⟨ok', ok, -dx, -dy, -dz, by omega, fun p => ?_⟩
  rcases each p with e | e
  · exact .inl e.symm
  · refine .inr (place_eq ?_ ?_ ?_)
    · have := px e; simp only at this; omega
    · have := py e; simp only at this; omega
    · have := pz e; simp only at this; omega

#print axioms at_rest
#print axioms falling_latch
#print axioms push_back

end FallingLatch
