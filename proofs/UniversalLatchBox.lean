import UniversalBox

/-!
# One closed box with one falling part for all small puzzles

WORK IN PROGRESS. UniversalBox.lean has one closed box of loose solid blocks for all puzzles of one
size. Only one loose key is exchanged from puzzle to puzzle. All its moves can be undone. This file
adds a side pocket with two small parts to the box. One of them, the pawl, falls whenever it can.
The other one, the lifter, lifts the pawl. Then the box is to play every finite puzzle with at most
N positions, also puzzles with moves that cannot be undone.

Proved so far, for every box of solid parts with a place for the pocket (`Port`):

* `chamber`. While the box stands, play with the falling pawl is play without the small parts under
  one law: the latch goes out only while the button is in. With the box on its head there is no law.
  The plays have the same number of visible moves, for every way to read the other parts.
* `legal_put`. The small parts hinder the two plates at the pocket in exactly two ways. The pawl can
  be down only while the latch is in and the lifter is down. The lifter can be up only while the
  button is in.
* `stowed_slide`. No push takes a small part out of the pocket.

Not proved yet:

* This one law and moves that can be undone play every finite puzzle with at most N positions, with
  exact lengths.
* The box of UniversalBox.lean has a place for the pocket, and the whole box can be put together.

Both open steps were tested by a program: the first one on all puzzles with one or two positions and
on 120 random puzzles with four positions, the second one on the real blocks for two plates.
-/

namespace UniversalLatchBox

open UniversalBox

/-! ## Plays and how they are counted -/

section Runs

variable {S T R R' : Type}

/-- `Run step read a k b`: the machine gets from `a` to `b`, and exactly `k` of its steps change what
is read. -/
inductive Run (step : S → S → Prop) (read : S → R) (a : S) : Nat → S → Prop
  | stay : Run step read a 0 a
  | still {k b c} : Run step read a k b → step b c → read c = read b → Run step read a k c
  | turn {k b c} : Run step read a k b → step b c → read c ≠ read b → Run step read a (k + 1) c

theorem Run.trans {step : S → S → Prop} {read : S → R} {a b c : S} {k l : Nat}
    (p : Run step read a k b) (q : Run step read b l c) : Run step read a (k + l) c := by
  induction q with
  | stay => exact p
  | still _ s e ih => exact .still ih s e
  | turn _ s e ih => exact .turn ih s e

theorem Run.zero {step : S → S → Prop} {read : S → R} {a b c : S} {k : Nat}
    (p : Run step read a 0 b) (q : Run step read b k c) : Run step read a k c := by
  have r := p.trans q
  rwa [Nat.zero_add] at r

/-- A machine that copies every single step of another one copies all its plays. -/
theorem Run.lift {step : S → S → Prop} {read : S → R} {step' : T → T → Prop} {read' : T → R'}
    (I : S → Prop) (f : S → T)
    (keep : ∀ a b, I a → step a b → I b ∧
      (read b = read a → Run step' read' (f a) 0 (f b)) ∧
      (read b ≠ read a → Run step' read' (f a) 1 (f b)))
    {a b : S} {k : Nat} (ia : I a) (p : Run step read a k b) :
    I b ∧ Run step' read' (f a) k (f b) := by
  induction p with
  | stay => exact ⟨ia, .stay⟩
  | still _ s e ih =>
    have t := keep _ _ ih.1 s
    exact ⟨t.1, ih.2.trans (t.2.1 e)⟩
  | turn _ s e ih =>
    have t := keep _ _ ih.1 s
    exact ⟨t.1, ih.2.trans (t.2.2 e)⟩

/-- If every step has a step back, then every play has a play back with the same count. -/
theorem Run.back {step step' : S → S → Prop} {read : S → R} (fair : ∀ a b, step a b → step' b a)
    {a b : S} {k : Nat} (p : Run step read a k b) : Run step' read b k a := by
  induction p with
  | stay => exact .stay
  | still _ s e ih => exact Run.zero (.still .stay (fair _ _ s) e.symm) ih
  | @turn k b c _ s e ih =>
    have q := (Run.turn .stay (fair _ _ s) fun c => e c.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at q

end Runs

/-! ## The chamber

The chamber is a flat pocket in the wall, one cell deep. It lies at the ends of the slots of two
plates. The box stands so that `y` points up. -/

section Chamber

variable {Q : Type}

/-- The pocket. It is a level hall of two rows, a narrow shaft over its right end, and a wider place
at the top of the shaft. -/
def nook (X Y Z : Int) : Cells := fun x y z => z = Z ∧
  ((X ≤ x ∧ x ≤ X + 3 ∧ Y ≤ y ∧ y ≤ Y + 1) ∨ (x = X + 3 ∧ Y ≤ y ∧ y ≤ Y + 6) ∨
    (x = X + 2 ∧ Y + 5 ≤ y ∧ y ≤ Y + 6))

/-- The part that falls: two cells side by side. -/
def pawl (X Y Z : Int) : Cells := fun x y z => z = Z ∧ y = Y + 5 ∧ X + 2 ≤ x ∧ x ≤ X + 3

/-- The hidden lifter: a foot of four cells and a post of five cells with one cell in common. -/
def lifter (X Y Z : Int) : Cells := fun x y z => z = Z ∧
  ((y = Y ∧ X ≤ x ∧ x ≤ X + 3) ∨ (x = X + 3 ∧ Y ≤ y ∧ y ≤ Y + 4))

/-- The hollow of a box with the pocket added. -/
def space (room : Cells) (X Y Z : Int) : Cells := fun x y z => room x y z ∨ nook X Y Z x y z

/-- The parts of a box and the two small parts. -/
inductive Added (Q : Type)
  | old (p : Q)
  | pawl
  | lifter

/-- The shapes of all parts. -/
def solid (shape : Q → Cells) (X Y Z : Int) : Added Q → Cells
  | .old p => shape p
  | .pawl => UniversalLatchBox.pawl X Y Z
  | .lifter => UniversalLatchBox.lifter X Y Z

/-- The pawl has moved by one cell in the direction in which it falls. That is down, or `+y` when
the box is turned over. -/
def lower (over : Bool) (a : Added Q → Place) : Added Q → Place
  | .old p => a (.old p)
  | .pawl => ⟨(a .pawl).x, (a .pawl).y + (if over then 1 else -1), (a .pawl).z⟩
  | .lifter => a .lifter

/-- Everything fits and the pawl can't fall. -/
def Rests (room : Cells) (shape : Added Q → Cells) (over : Bool) (a : Added Q → Place) : Prop :=
  Legal room shape a ∧ ¬ Legal room shape (lower over a)

/-- The pawl falls, cell by cell. -/
inductive Falls (room : Cells) (shape : Added Q → Cells) (over : Bool) (a : Added Q → Place) :
    (Added Q → Place) → Prop
  | stay : Falls room shape over a a
  | drop {b} : Falls room shape over a b → Legal room shape (lower over b) →
      Falls room shape over a (lower over b)

/-- One turn. The hand pushes any group of parts by one cell. Then the pawl falls until it
rests. -/
def Turn (room : Cells) (shape : Added Q → Cells) (over : Bool) (a c : Added Q → Place) : Prop :=
  ∃ b, Legal room shape a ∧ Legal room shape b ∧ Slide a b ∧ Falls room shape over b c ∧
    Rests room shape over c

/-- The small parts lie in their places in the pocket. Each is down or one cell up. -/
def put (a : Q → Place) (q l : Bool) : Added Q → Place
  | .old p => a p
  | .pawl => ⟨0, bit q, 0⟩
  | .lifter => ⟨0, bit l, 0⟩

/-- The two small parts lie in the pocket. -/
def Stowed (a : Added Q → Place) : Prop :=
  (∃ q, a .pawl = ⟨0, bit q, 0⟩) ∧ ∃ l, a .lifter = ⟨0, bit l, 0⟩

/-- What a box needs for the chamber. Two of its parts, the latch and the button, have two places
one cell apart. Their right edges pass through two slots at the place of the pocket. -/
structure Port (room : Cells) (shape : Q → Cells) (latch button : Q) (X Y Z : Int) : Prop where
  latch_at : ∀ a, Legal room shape a → ∃ b, a latch = ⟨bit b, 0, 0⟩
  button_at : ∀ a, Legal room shape a → ∃ b, a button = ⟨bit b, 0, 0⟩
  latch_end : shape latch X (Y + 5) Z ∧ shape latch (X + 1) (Y + 5) Z ∧
    ¬ shape latch (X + 2) (Y + 5) Z
  button_end : shape button (X - 1) (Y + 1) Z ∧ ¬ shape button X (Y + 1) Z
  wall : ∀ x y z, room x y z → X - 1 ≤ x → x ≤ X + 4 → Y - 1 ≤ y → y ≤ Y + 7 → Z - 1 ≤ z →
    z ≤ Z + 1 → (y = Y + 5 ∧ x ≤ X + 2) ∨ (y = Y + 1 ∧ x ≤ X)
  alone : ∀ a, Legal room shape a → ∀ p,
    (shape p (X + 2 - (a p).x) (Y + 5 - (a p).y) (Z - (a p).z) → p = latch) ∧
    (shape p (X - (a p).x) (Y + 1 - (a p).y) (Z - (a p).z) → p = button)
  same : ∀ p q, Fits (space room X Y Z) (shape p) q → Fits room (shape p) q

theorem bit_true : bit true = 1 := rfl
theorem bit_false : bit false = 0 := rfl

theorem put_old (a : Added Q → Place) (h : Stowed a) :
    ∃ q l, a = put (fun p => a (.old p)) q l := by
  obtain ⟨⟨q, hq⟩, l, hl⟩ := h
  refine ⟨q, l, funext fun p => ?_⟩
  cases p with
  | old p => rfl
  | pawl => exact hq
  | lifter => exact hl

theorem stowed_put (a : Q → Place) (q l : Bool) : Stowed (put a q l) := ⟨⟨q, rfl⟩, l, rfl⟩

variable {room : Cells} {shape : Q → Cells} {latch button : Q} {X Y Z : Int}

theorem legal_old (h : Port room shape latch button X Y Z) {a : Added Q → Place}
    (la : Legal (space room X Y Z) (solid shape X Y Z) a) :
    Legal room shape fun p => a (.old p) :=
  ⟨fun p => h.same p _ (la.1 (.old p)),
    fun p q ne => la.2 (.old p) (.old q) fun e => ne (Added.old.inj e)⟩

/-- **The rule of the chamber.** The small parts lie in the pocket. Everything fits exactly when the
old parts fit, a pawl that is down finds the latch in and the lifter down, and a lifter that is up
finds the button in. -/
theorem legal_put (h : Port room shape latch button X Y Z) {a : Q → Place} {q l : Bool} :
    Legal (space room X Y Z) (solid shape X Y Z) (put a q l) ↔
      Legal room shape a ∧ (q = false → (a latch).x = 0 ∧ l = false) ∧
        (l = true → (a button).x = 0) := by
  constructor
  · intro la
    have lo : Legal room shape a := legal_old h la
    obtain ⟨bl, el⟩ := h.latch_at a lo
    obtain ⟨bb, eb⟩ := h.button_at a lo
    refine ⟨lo, ?_, ?_⟩
    · intro hq
      subst hq
      constructor
      · cases bl with
        | false => rw [el]; rfl
        | true =>
          refine absurd ?_ (la.2 .pawl (.old latch) (fun e => nomatch e) (X + 2) (Y + 5) Z ?_)
          · show shape latch (X + 2 - (a latch).x) (Y + 5 - (a latch).y) (Z - (a latch).z)
            rw [el]
            show shape latch (X + 2 - 1) (Y + 5 - 0) (Z - 0)
            rw [show X + 2 - 1 = X + 1 by omega, Int.sub_zero, Int.sub_zero]
            exact h.latch_end.2.1
          · show Z - 0 = Z ∧ Y + 5 - 0 = Y + 5 ∧ X + 2 ≤ X + 2 - 0 ∧ X + 2 - 0 ≤ X + 3
            omega
      · cases l with
        | false => rfl
        | true =>
          refine absurd ?_ (la.2 .pawl .lifter (fun e => nomatch e) (X + 3) (Y + 5) Z ?_)
          · show Z - 0 = Z ∧ ((Y + 5 - 1 = Y ∧ X ≤ X + 3 - 0 ∧ X + 3 - 0 ≤ X + 3) ∨
              (X + 3 - 0 = X + 3 ∧ Y ≤ Y + 5 - 1 ∧ Y + 5 - 1 ≤ Y + 4))
            omega
          · show Z - 0 = Z ∧ Y + 5 - 0 = Y + 5 ∧ X + 2 ≤ X + 3 - 0 ∧ X + 3 - 0 ≤ X + 3
            omega
    · intro hl
      subst hl
      cases bb with
      | false => rw [eb]; rfl
      | true =>
        refine absurd ?_ (la.2 .lifter (.old button) (fun e => nomatch e) X (Y + 1) Z ?_)
        · show shape button (X - (a button).x) (Y + 1 - (a button).y) (Z - (a button).z)
          rw [eb]
          show shape button (X - 1) (Y + 1 - 0) (Z - 0)
          rw [Int.sub_zero, Int.sub_zero]
          exact h.button_end.1
        · show Z - 0 = Z ∧ ((Y + 1 - 1 = Y ∧ X ≤ X - 0 ∧ X - 0 ≤ X + 3) ∨
            (X - 0 = X + 3 ∧ Y ≤ Y + 1 - 1 ∧ Y + 1 - 1 ≤ Y + 4))
          omega
  · rintro ⟨lo, down, up⟩
    have one : ∀ b : Bool, (b = false ∧ bit b = 0) ∨ (b = true ∧ bit b = 1) := by
      intro b; cases b <;> simp [bit]
    -- the pawl meets no old part
    have pold : ∀ p, Apart (shape p) (a p) (pawl X Y Z) ⟨0, bit q, 0⟩ := by
      intro p x y z c e
      have r := lo.1 p _ _ _ c
      rw [show x - (a p).x + (a p).x = x by omega, show y - (a p).y + (a p).y = y by omega,
        show z - (a p).z + (a p).z = z by omega] at r
      have e' : z - 0 = Z ∧ y - bit q = Y + 5 ∧ X + 2 ≤ x - 0 ∧ x - 0 ≤ X + 3 := e
      have b := one q
      have w := h.wall x y z r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have q0 : q = false := by
        rcases b with b | b
        · exact b.1
        · omega
      have b0 : bit q = 0 := by rw [q0]; rfl
      have ex : x = X + 2 := by omega
      have ey : y = Y + 5 := by omega
      have ez : z = Z := by omega
      subst ex; subst ey; subst ez
      have pl := (h.alone a lo p).1 c
      subst pl
      obtain ⟨bl, el⟩ := h.latch_at a lo
      have x0 := (down q0).1
      rw [el] at c x0
      have x0' : bit bl = 0 := x0
      have c' : shape p (X + 2 - bit bl) (Y + 5 - 0) (z - 0) := c
      rw [x0', Int.sub_zero, Int.sub_zero, Int.sub_zero] at c'
      exact h.latch_end.2.2 c'
    have lold : ∀ p, Apart (shape p) (a p) (lifter X Y Z) ⟨0, bit l, 0⟩ := by
      intro p x y z c e
      have r := lo.1 p _ _ _ c
      rw [show x - (a p).x + (a p).x = x by omega, show y - (a p).y + (a p).y = y by omega,
        show z - (a p).z + (a p).z = z by omega] at r
      have e' : z - 0 = Z ∧ ((y - bit l = Y ∧ X ≤ x - 0 ∧ x - 0 ≤ X + 3) ∨
        (x - 0 = X + 3 ∧ Y ≤ y - bit l ∧ y - bit l ≤ Y + 4)) := e
      have b := one l
      have w := h.wall x y z r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have l1 : l = true := by
        rcases b with b | b
        · omega
        · exact b.1
      have b1 : bit l = 1 := by rw [l1]; rfl
      have ex : x = X := by omega
      have ey : y = Y + 1 := by omega
      have ez : z = Z := by omega
      subst ex; subst ey; subst ez
      have pl := (h.alone a lo p).2 c
      subst pl
      obtain ⟨bb, eb⟩ := h.button_at a lo
      have x0 := up l1
      rw [eb] at c x0
      have x0' : bit bb = 0 := x0
      have c' : shape p (x - bit bb) (Y + 1 - 0) (z - 0) := c
      rw [x0', Int.sub_zero, Int.sub_zero, Int.sub_zero] at c'
      exact h.button_end.2 c'
    have pl : Apart (pawl X Y Z) ⟨0, bit q, 0⟩ (lifter X Y Z) ⟨0, bit l, 0⟩ := by
      intro x y z c e
      have c' : z - 0 = Z ∧ y - bit q = Y + 5 ∧ X + 2 ≤ x - 0 ∧ x - 0 ≤ X + 3 := c
      have e' : z - 0 = Z ∧ ((y - bit l = Y ∧ X ≤ x - 0 ∧ x - 0 ≤ X + 3) ∨
        (x - 0 = X + 3 ∧ Y ≤ y - bit l ∧ y - bit l ≤ Y + 4)) := e
      rcases one q with b | b
      · have l0 := (down b.1).2
        have : bit l = 0 := by rw [l0]; rfl
        omega
      · have := one l
        omega
    refine ⟨fun p => ?_, fun p p' ne => ?_⟩
    · cases p with
      | old p => exact fun x y z c => Or.inl (lo.1 p x y z c)
      | pawl =>
        intro x y z c
        have c' : z = Z ∧ y = Y + 5 ∧ X + 2 ≤ x ∧ x ≤ X + 3 := c
        refine Or.inr ?_
        show z + 0 = Z ∧ ((X ≤ x + 0 ∧ x + 0 ≤ X + 3 ∧ Y ≤ y + bit q ∧ y + bit q ≤ Y + 1) ∨
          (x + 0 = X + 3 ∧ Y ≤ y + bit q ∧ y + bit q ≤ Y + 6) ∨
          (x + 0 = X + 2 ∧ Y + 5 ≤ y + bit q ∧ y + bit q ≤ Y + 6))
        have := one q
        omega
      | lifter =>
        intro x y z c
        have c' : z = Z ∧ ((y = Y ∧ X ≤ x ∧ x ≤ X + 3) ∨
          (x = X + 3 ∧ Y ≤ y ∧ y ≤ Y + 4)) := c
        refine Or.inr ?_
        show z + 0 = Z ∧ ((X ≤ x + 0 ∧ x + 0 ≤ X + 3 ∧ Y ≤ y + bit l ∧ y + bit l ≤ Y + 1) ∨
          (x + 0 = X + 3 ∧ Y ≤ y + bit l ∧ y + bit l ≤ Y + 6) ∨
          (x + 0 = X + 2 ∧ Y + 5 ≤ y + bit l ∧ y + bit l ≤ Y + 6))
        have := one l
        omega
    · cases p with
      | old p =>
        cases p' with
        | old p' => exact lo.2 p p' fun e => ne (congrArg _ e)
        | pawl => exact pold p
        | lifter => exact lold p
      | pawl =>
        cases p' with
        | old p' => exact (pold p').symm
        | pawl => exact absurd rfl ne
        | lifter => exact pl
      | lifter =>
        cases p' with
        | old p' => exact (lold p').symm
        | pawl => exact pl.symm
        | lifter => exact absurd rfl ne

end Chamber

/-! ### The small parts stay in the pocket -/

section Pocket

variable {Q : Type} {room : Cells} {shape : Q → Cells} {latch button : Q} {X Y Z : Int}

theorem bit_range (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

theorem bit_of {v : Int} (h : v = 0 ∨ v = 1) : ∃ b, v = bit b :=
  h.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩

/-- The free cells near the pocket. -/
theorem pocket (h : Port room shape latch button X Y Z) {x y z : Int}
    (r : space room X Y Z x y z)
    (near : X - 1 ≤ x ∧ x ≤ X + 4 ∧ Y - 1 ≤ y ∧ y ≤ Y + 7 ∧ Z - 1 ≤ z ∧ z ≤ Z + 1) :
    (y = Y + 5 ∧ x ≤ X + 2) ∨ (y = Y + 1 ∧ x ≤ X) ∨
      (z = Z ∧ x ≤ X + 3 ∧ Y ≤ y ∧ y ≤ Y + 1) ∨ (z = Z ∧ x = X + 3 ∧ Y ≤ y ∧ y ≤ Y + 6) ∨
      (z = Z ∧ x = X + 2 ∧ Y + 5 ≤ y ∧ y ≤ Y + 6) := by
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := near
  rcases r with r | ⟨e, r | r | r⟩
  · rcases h.wall x y z r x0 x1 y0 y1 z0 z1 with w | w
    · exact Or.inl w
    · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl ⟨e, r.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, r⟩)))

theorem six {dx dy dz : Int} (one : dx.natAbs + dy.natAbs + dz.natAbs = 1) :
    (dx = 1 ∧ dy = 0 ∧ dz = 0) ∨ (dx = -1 ∧ dy = 0 ∧ dz = 0) ∨ (dx = 0 ∧ dy = 1 ∧ dz = 0) ∨
      (dx = 0 ∧ dy = -1 ∧ dz = 0) ∨ (dx = 0 ∧ dy = 0 ∧ dz = 1) ∨ (dx = 0 ∧ dy = 0 ∧ dz = -1) := by
  have hx : dx = 0 ∨ dx = 1 ∨ dx = -1 := by omega
  have hy : dy = 0 ∨ dy = 1 ∨ dy = -1 := by omega
  have hz : dz = 0 ∨ dz = 1 ∨ dz = -1 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> revert one <;> decide

/-- Where a single push can take the pawl, and where it cannot. -/
theorem pawl_push (h : Port room shape latch button X Y Z) {q dx dy dz : Int}
    (hq : q = 0 ∨ q = 1) (one : dx.natAbs + dy.natAbs + dz.natAbs = 1)
    (f : Fits (space room X Y Z) (pawl X Y Z) ⟨dx, q + dy, dz⟩) :
    (dx = 0 ∧ dz = 0 ∧ (q + dy = 0 ∨ q + dy = 1)) ∨ (dx = -1 ∧ dz = 0 ∧ q + dy = 0) := by
  have c1 : space room X Y Z (X + 2 + dx) (Y + 5 + (q + dy)) (Z + dz) :=
    f (X + 2) (Y + 5) Z ⟨rfl, rfl, by omega, by omega⟩
  have c2 : space room X Y Z (X + 3 + dx) (Y + 5 + (q + dy)) (Z + dz) :=
    f (X + 3) (Y + 5) Z ⟨rfl, rfl, by omega, by omega⟩
  rcases six one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · rcases hq with rfl | rfl
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
  · rcases hq with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, Or.inr rfl⟩
    · exfalso
      rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · rcases hq with rfl | rfl
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
    · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega

/-- A single push can only raise or lower the lifter. -/
theorem lifter_push (h : Port room shape latch button X Y Z) {l dx dy dz : Int}
    (hl : l = 0 ∨ l = 1) (one : dx.natAbs + dy.natAbs + dz.natAbs = 1)
    (f : Fits (space room X Y Z) (lifter X Y Z) ⟨dx, l + dy, dz⟩) :
    dx = 0 ∧ dz = 0 ∧ (l + dy = 0 ∨ l + dy = 1) := by
  have c1 : space room X Y Z (X + dx) (Y + (l + dy)) (Z + dz) :=
    f X Y Z ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩
  have c2 : space room X Y Z (X + 3 + dx) (Y + (l + dy)) (Z + dz) :=
    f (X + 3) Y Z ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩
  have c3 : space room X Y Z (X + 3 + dx) (Y + 2 + (l + dy)) (Z + dz) :=
    f (X + 3) (Y + 2) Z ⟨rfl, Or.inr ⟨rfl, by omega, by omega⟩⟩
  rcases six one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · exfalso
    rcases pocket h c3 (by omega) with w | w | w | w | w <;> omega
  · rcases hl with rfl | rfl
    · exact ⟨rfl, rfl, Or.inr rfl⟩
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
  · rcases hl with rfl | rfl
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
    · exact ⟨rfl, rfl, Or.inl rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega

/-- No push takes a small part out of the pocket. -/
theorem stowed_slide (h : Port room shape latch button X Y Z) {a b : Added Q → Place}
    (sa : Stowed a) (lb : Legal (space room X Y Z) (solid shape X Y Z) b) (s : Slide a b) :
    Stowed b := by
  obtain ⟨⟨q, hq⟩, l, hl⟩ := sa
  obtain ⟨dx, dy, dz, one, move⟩ := s
  constructor
  · rcases move .pawl with e | e
    · exact ⟨q, e.trans hq⟩
    · rw [hq] at e
      have e' : b .pawl = ⟨dx, bit q + dy, dz⟩ := by
        rw [e]
        show (⟨0 + dx, bit q + dy, 0 + dz⟩ : Place) = _
        rw [Int.zero_add, Int.zero_add]
      have f := lb.1 .pawl
      rw [e'] at f
      rcases pawl_push h (bit_range q) one f with ⟨x0, z0, r⟩ | ⟨x0, z0, y0⟩
      · obtain ⟨q', r'⟩ := bit_of r
        exact ⟨q', by rw [e', x0, z0, r']⟩
      · exfalso
        have lo := legal_old h lb
        obtain ⟨bl, el⟩ := h.latch_at _ lo
        have el' : b (.old latch) = ⟨bit bl, 0, 0⟩ := el
        refine lb.2 (.old latch) .pawl (fun e => nomatch e) (X + 1) (Y + 5) Z ?_ ?_
        · rw [el']
          show shape latch (X + 1 - bit bl) (Y + 5 - 0) (Z - 0)
          rw [Int.sub_zero, Int.sub_zero]
          cases bl with
          | false =>
            rw [bit_false, Int.sub_zero]
            exact h.latch_end.2.1
          | true =>
            rw [bit_true, show X + 1 - 1 = X by omega]
            exact h.latch_end.1
        · rw [e', x0, z0, y0]
          show Z - 0 = Z ∧ Y + 5 - 0 = Y + 5 ∧ X + 2 ≤ X + 1 - -1 ∧ X + 1 - -1 ≤ X + 3
          omega
  · rcases move .lifter with e | e
    · exact ⟨l, e.trans hl⟩
    · rw [hl] at e
      have e' : b .lifter = ⟨dx, bit l + dy, dz⟩ := by
        rw [e]
        show (⟨0 + dx, bit l + dy, 0 + dz⟩ : Place) = _
        rw [Int.zero_add, Int.zero_add]
      have f := lb.1 .lifter
      rw [e'] at f
      obtain ⟨x0, z0, r⟩ := lifter_push h (bit_range l) one f
      obtain ⟨l', r'⟩ := bit_of r
      exact ⟨l', by rw [e', x0, z0, r']⟩

end Pocket

/-! ### Falling -/

section Fall

variable {Q : Type} {room : Cells} {shape : Q → Cells} {latch button : Q} {X Y Z : Int}

theorem lower_down (a : Q → Place) (l : Bool) : lower false (put a true l) = put a false l := by
  funext p; cases p <;> rfl

theorem lower_over (a : Q → Place) (l : Bool) : lower true (put a false l) = put a true l := by
  funext p; cases p <;> rfl

/-- A pawl in the pocket can fall only from its one place to the other. -/
theorem lower_legal (h : Port room shape latch button X Y Z) {over q l : Bool} {a : Q → Place} :
    Legal (space room X Y Z) (solid shape X Y Z) (lower over (put a q l)) →
      q = !over ∧ lower over (put a q l) = put a over l := by
  intro lb
  have s : Slide (put a q l) (lower over (put a q l)) := by
    cases over with
    | false =>
      refine ⟨0, -1, 0, by decide, fun p => ?_⟩
      cases p with
      | old p => exact Or.inl rfl
      | pawl => exact Or.inr rfl
      | lifter => exact Or.inl rfl
    | true =>
      refine ⟨0, 1, 0, by decide, fun p => ?_⟩
      cases p with
      | old p => exact Or.inl rfl
      | pawl => exact Or.inr rfl
      | lifter => exact Or.inl rfl
  obtain ⟨⟨q', e⟩, _⟩ := stowed_slide h (stowed_put a q l) lb s
  have y : bit q + (if over then 1 else -1) = bit q' := congrArg Place.y e
  cases over <;> cases q
  · exact absurd y (by cases q' <;> decide)
  · exact ⟨rfl, lower_down a l⟩
  · exact ⟨rfl, lower_over a l⟩
  · exact absurd y (by cases q' <;> decide)

theorem falls_put (h : Port room shape latch button X Y Z) {over q l : Bool} {a : Q → Place}
    {c : Added Q → Place}
    (f : Falls (space room X Y Z) (solid shape X Y Z) over (put a q l) c) :
    ∃ q', c = put a q' l := by
  induction f with
  | stay => exact ⟨q, rfl⟩
  | drop _ lb ih =>
    obtain ⟨q', e⟩ := ih
    rw [e] at lb ⊢
    exact ⟨over, (lower_legal h lb).2⟩

/-- When the pawl can't fall. -/
theorem rests_put (h : Port room shape latch button X Y Z) {over q l : Bool} {a : Q → Place} :
    Rests (space room X Y Z) (solid shape X Y Z) over (put a q l) ↔
      Legal (space room X Y Z) (solid shape X Y Z) (put a q l) ∧
      (q = (!over) → ¬ Legal (space room X Y Z) (solid shape X Y Z) (put a over l)) := by
  constructor
  · rintro ⟨la, no⟩
    refine ⟨la, fun e lb => no ?_⟩
    subst e
    cases over with
    | false => exact (lower_down a l).symm ▸ lb
    | true => exact (lower_over a l).symm ▸ lb
  · rintro ⟨la, no⟩
    refine ⟨la, fun lb => ?_⟩
    obtain ⟨e, e'⟩ := lower_legal h lb
    exact no e (e' ▸ lb)

/-! ### The law of the latch -/

/-- One step of the box without the small parts. It obeys the law of the latch while the box stands:
the latch goes out only while the button is in. When the box is turned over there is no law. -/
def Lawful (room : Cells) (shape : Q → Cells) (latch button : Q) (over : Bool)
    (a b : Q → Place) : Prop :=
  Legal room shape a ∧ Legal room shape b ∧ Slide a b ∧
    (over = false → (a latch).x = 0 → (b latch).x = 1 → (a button).x = 0 ∧ (b button).x = 0)

/-- **Every turn obeys the law**, and the small parts stay in the pocket. -/
theorem turn_old (h : Port room shape latch button X Y Z) {over : Bool} {a c : Added Q → Place}
    (sa : Stowed a) (ra : Rests (space room X Y Z) (solid shape X Y Z) over a)
    (t : Turn (space room X Y Z) (solid shape X Y Z) over a c) :
    Stowed c ∧ Lawful room shape latch button over (fun p => a (.old p))
      fun p => c (.old p) := by
  obtain ⟨b, la, lb, s, f, _⟩ := t
  have sb := stowed_slide h sa lb s
  obtain ⟨q1, l1, eb⟩ := put_old b sb
  obtain ⟨q, l, ea⟩ := put_old a sa
  have f' := f
  rw [eb] at f'
  obtain ⟨q', ec⟩ := falls_put h f'
  have old : (fun p => c (.old p)) = fun p => b (.old p) := by rw [ec]; rfl
  refine ⟨ec ▸ stowed_put _ _ _, legal_old h la, old ▸ legal_old h lb, ?_, ?_⟩
  · rw [old]
    obtain ⟨dx, dy, dz, one, move⟩ := s
    exact ⟨dx, dy, dz, one, fun p => move (.old p)⟩
  · rw [old]
    intro ho x0 x1
    subst ho
    have x0' : (a (.old latch)).x = 0 := x0
    have x1' : (b (.old latch)).x = 1 := x1
    obtain ⟨dx, dy, dz, one, move⟩ := s
    have hx : dx = 1 := by
      rcases move (.old latch) with e | e
      · rw [e] at x1'; omega
      · have e' := congrArg Place.x e
        have e'' : (b (.old latch)).x = (a (.old latch)).x + dx := e'
        omega
    have pa : a .pawl = ⟨0, bit q, 0⟩ := by rw [ea]; rfl
    have pb : b .pawl = ⟨0, bit q1, 0⟩ := by rw [eb]; rfl
    have ma : a .lifter = ⟨0, bit l, 0⟩ := by rw [ea]; rfl
    have mb : b .lifter = ⟨0, bit l1, 0⟩ := by rw [eb]; rfl
    have hq : q1 = q := by
      rcases move .pawl with e | e
      · rw [pa, pb] at e
        exact bit_inj (congrArg Place.y e)
      · rw [pa, pb] at e
        have e' : (0 : Int) = 0 + dx := congrArg Place.x e
        omega
    have hl : l1 = l := by
      rcases move .lifter with e | e
      · rw [ma, mb] at e
        exact bit_inj (congrArg Place.y e)
      · rw [ma, mb] at e
        have e' : (0 : Int) = 0 + dx := congrArg Place.x e
        omega
    subst hq; subst hl
    rw [ea] at la ra
    rw [eb] at lb
    have pla := (legal_put h).1 la
    have plb := (legal_put h).1 lb
    have q1t : q1 = true := by
      cases q1 with
      | true => rfl
      | false =>
        have x0'' : (b (.old latch)).x = 0 := (plb.2.1 rfl).1
        omega
    subst q1t
    have l1t : l1 = true := by
      cases l1 with
      | true => rfl
      | false =>
        exact absurd ((legal_put h).2 ⟨pla.1, fun _ => ⟨x0, rfl⟩, fun e => nomatch e⟩)
          (((rests_put h).1 ra).2 rfl)
    exact ⟨pla.2.2 l1t, plb.2.2 l1t⟩

end Fall

/-! ### Play with the small parts -/

section Calm

variable {Q : Type} {room : Cells} {shape : Q → Cells} {latch button : Q} {X Y Z : Int}

/-- The arrangement of the small parts from which play goes on: lifter down, and the pawl wherever it
rests. -/
def calm (latch : Q) (over : Bool) (a : Q → Place) : Added Q → Place :=
  put a (over || decide ((a latch).x = 1)) false

theorem bit_x {b : Bool} {p : Place} (e : p = ⟨bit b, 0, 0⟩) : p.x = 0 ∨ p.x = 1 := by
  rw [e]; exact bit_range b

theorem calm_rests (h : Port room shape latch button X Y Z) {over : Bool} {a : Q → Place}
    (la : Legal room shape a) :
    Rests (space room X Y Z) (solid shape X Y Z) over (calm latch over a) := by
  obtain ⟨bl, el⟩ := h.latch_at a la
  have rl := bit_x el
  refine (rests_put h).2 ⟨(legal_put h).2 ⟨la, ?_, (fun e => nomatch e)⟩, ?_⟩
  · intro e
    refine ⟨?_, rfl⟩
    cases over with
    | true => cases e
    | false =>
      rcases rl with r | r
      · exact r
      · rw [r] at e; cases e
  · intro e lb
    cases over with
    | true => cases e
    | false =>
      have x0 := (((legal_put h).1 lb).2.1 rfl).1
      rw [x0] at e
      cases e

/-- A push after which nothing falls. -/
theorem turn_of {over : Bool} {a c : Added Q → Place}
    (la : Legal (space room X Y Z) (solid shape X Y Z) a)
    (rc : Rests (space room X Y Z) (solid shape X Y Z) over c) (s : Slide a c) :
    Turn (space room X Y Z) (solid shape X Y Z) over a c :=
  ⟨c, la, rc.1, s, .stay, rc⟩

theorem slide_old {a b : Q → Place} (s : Slide a b) (q l : Bool) :
    Slide (put a q l) (put b q l) := by
  obtain ⟨dx, dy, dz, one, move⟩ := s
  refine ⟨dx, dy, dz, one, fun p => ?_⟩
  cases p with
  | old p => exact move p
  | pawl => exact Or.inl rfl
  | lifter => exact Or.inl rfl

/-- The hand may raise the lifter, and the pawl with it. -/
theorem slide_up (a : Q → Place) (q : Bool) : Slide (put a q false) (put a true true) := by
  refine ⟨0, 1, 0, by decide, fun p => ?_⟩
  cases p with
  | old p => exact Or.inl rfl
  | pawl =>
    cases q with
    | true => exact Or.inl rfl
    | false => exact Or.inr rfl
  | lifter => exact Or.inr rfl

theorem slide_down (a : Q → Place) (q : Bool) : Slide (put a q true) (put a q false) := by
  refine ⟨0, -1, 0, by decide, fun p => ?_⟩
  cases p with
  | old p => exact Or.inl rfl
  | pawl => exact Or.inl rfl
  | lifter => exact Or.inr rfl

/-- While the button is in, the lifter can go up and hold the pawl. -/
theorem raise (h : Port room shape latch button X Y Z) {over q : Bool} {a : Q → Place}
    (la : Legal (space room X Y Z) (solid shape X Y Z) (put a q false))
    (hb : (a button).x = 0) :
    Turn (space room X Y Z) (solid shape X Y Z) over (put a q false) (put a true true) := by
  have pla := (legal_put h).1 la
  refine turn_of la ((rests_put h).2 ⟨(legal_put h).2 ⟨pla.1, (fun e => nomatch e), fun _ => hb⟩,
    fun e lb => ?_⟩) (slide_up a q)
  cases over with
  | true => cases e
  | false => exact absurd (((legal_put h).1 lb).2.1 rfl).2 (by decide)

/-- When the lifter goes down, the pawl falls as far as the latch lets it. -/
theorem release (h : Port room shape latch button X Y Z) {over q : Bool} {a : Q → Place}
    (ra : Rests (space room X Y Z) (solid shape X Y Z) over (put a q true)) :
    Turn (space room X Y Z) (solid shape X Y Z) over (put a q true) (calm latch over a) := by
  have pla := (legal_put h).1 ra.1
  have q1 : q = true := by
    cases q with
    | true => rfl
    | false => exact absurd (pla.2.1 rfl).2 (by decide)
  subst q1
  have low : Legal (space room X Y Z) (solid shape X Y Z) (put a true false) :=
    (legal_put h).2 ⟨pla.1, (fun e => nomatch e), (fun e => nomatch e)⟩
  have rc := calm_rests h (over := over) pla.1
  obtain ⟨bl, el⟩ := h.latch_at a pla.1
  cases over with
  | true => exact ⟨_, ra.1, low, slide_down a true, .stay, rc⟩
  | false =>
    rcases bit_x el with r | r
    · have e : calm latch false a = put a false false := by
        show put a (false || decide ((a latch).x = 1)) false = _
        rw [r]; rfl
      rw [e] at rc ⊢
      refine ⟨_, ra.1, low, slide_down a true, ?_, rc⟩
      have l' := rc.1
      rw [← lower_down a false] at l' ⊢
      exact .drop .stay l'
    · have e : calm latch false a = put a true false := by
        show put a (false || decide ((a latch).x = 1)) false = _
        rw [r]; rfl
      rw [e] at rc ⊢
      exact ⟨_, ra.1, low, slide_down a true, .stay, rc⟩

section Reading

variable {W : Type}

/-- From every resting place of the small parts one gets to the calm one, and back, without a
change in what is read. -/
theorem to_calm (h : Port room shape latch button X Y Z) {over q l : Bool} {a : Q → Place}
    (read : (Q → Place) → W)
    (ra : Rests (space room X Y Z) (solid shape X Y Z) over (put a q l)) :
    Run (Turn (space room X Y Z) (solid shape X Y Z) over) (fun c => read fun p => c (.old p))
      (put a q l) 0 (calm latch over a) ∧
    Run (Turn (space room X Y Z) (solid shape X Y Z) over) (fun c => read fun p => c (.old p))
      (calm latch over a) 0 (put a q l) := by
  have pla := (legal_put h).1 ra.1
  cases l with
  | false =>
    have e : put a q false = calm latch over a := by
      show _ = put a (over || decide ((a latch).x = 1)) false
      have rr := ((rests_put h).1 ra).2
      obtain ⟨bl, el⟩ := h.latch_at a pla.1
      cases over with
      | true =>
        cases q with
        | true => rfl
        | false =>
          have up : Legal (space room X Y Z) (solid shape X Y Z) (put a true false) :=
            (legal_put h).2 ⟨pla.1, (fun e => nomatch e), (fun e => nomatch e)⟩
          exact absurd up (rr rfl)
      | false =>
        rcases bit_x el with r | r
        · rw [r]
          cases q with
          | false => rfl
          | true =>
            exact absurd ((legal_put h).2 ⟨pla.1, fun _ => ⟨r, rfl⟩, (fun e => nomatch e)⟩) (rr rfl)
        · rw [r]
          cases q with
          | true => rfl
          | false =>
            have := (pla.2.1 rfl).1
            omega
    rw [e]
    exact ⟨.stay, .stay⟩
  | true =>
    have q1 : q = true := by
      cases q with
      | true => rfl
      | false => exact absurd (pla.2.1 rfl).2 (by decide)
    subst q1
    exact ⟨.still .stay (release h ra) rfl,
      .still .stay (raise h (calm_rests h pla.1).1 (pla.2.2 rfl)) rfl⟩

/-- Every lawful step of the old parts can be made from calm to calm. -/
theorem calm_step (h : Port room shape latch button X Y Z) {over : Bool} {a b : Q → Place}
    (read : (Q → Place) → W) (s : Lawful room shape latch button over a b) :
    (read b = read a → Run (Turn (space room X Y Z) (solid shape X Y Z) over)
      (fun c => read fun p => c (.old p)) (calm latch over a) 0 (calm latch over b)) ∧
    (read b ≠ read a → Run (Turn (space room X Y Z) (solid shape X Y Z) over)
      (fun c => read fun p => c (.old p)) (calm latch over a) 1 (calm latch over b)) := by
  obtain ⟨la, lb, sl, law⟩ := s
  have ra := calm_rests h (over := over) la
  have rb := calm_rests h (over := over) lb
  obtain ⟨ba, ea⟩ := h.latch_at a la
  obtain ⟨bb, eb⟩ := h.latch_at b lb
  by_cases go : over = false ∧ (a latch).x = 0 ∧ (b latch).x = 1
  · obtain ⟨rfl, x0, x1⟩ := go
    obtain ⟨ha, hb⟩ := law rfl x0 x1
    have up := raise h (over := false) ra.1 ha
    have rest : Rests (space room X Y Z) (solid shape X Y Z) false (put b true true) :=
      (rests_put h).2 ⟨(legal_put h).2 ⟨lb, (fun e => nomatch e), fun _ => hb⟩, fun _ l' =>
        absurd (((legal_put h).1 l').2.1 rfl).2 (by decide)⟩
    have mid := turn_of up.choose_spec.2.2.2.2.1 rest (slide_old sl true true)
    have down := release h rest
    exact ⟨fun e => .still (.still (.still .stay up rfl) mid e) down rfl,
      fun e => .still (.turn (.still .stay up rfl) mid e) down rfl⟩
  · have one : Turn (space room X Y Z) (solid shape X Y Z) over (calm latch over a)
        (calm latch over b) := by
      by_cases same : (over || decide ((b latch).x = 1)) = (over || decide ((a latch).x = 1))
      · refine turn_of ra.1 rb ?_
        show Slide (put a (over || decide ((a latch).x = 1)) false)
          (put b (over || decide ((b latch).x = 1)) false)
        rw [same]
        exact slide_old sl _ _
      · have o : over = false := by
          cases over with
          | false => rfl
          | true => exact absurd rfl same
        subst o
        have x1 : (a latch).x = 1 := by
          rcases bit_x ea with r | r
          · rcases bit_x eb with r' | r'
            · rw [r, r'] at same; exact absurd rfl same
            · exact absurd ⟨rfl, r, r'⟩ go
          · exact r
        have x0 : (b latch).x = 0 := by
          rcases bit_x eb with r' | r'
          · exact r'
          · rw [x1, r'] at same; exact absurd rfl same
        have e1 : calm latch false a = put a true false := by
          show put a (false || decide ((a latch).x = 1)) false = _
          rw [x1]; rfl
        have e0 : calm latch false b = put b false false := by
          show put b (false || decide ((b latch).x = 1)) false = _
          rw [x0]; rfl
        rw [e1] at ra ⊢
        rw [e0] at rb ⊢
        have l' := rb.1
        refine ⟨put b true false, ra.1, (legal_put h).2 ⟨lb, (fun e => nomatch e),
          (fun e => nomatch e)⟩, slide_old sl _ _, ?_, rb⟩
        rw [← lower_down b false] at l' ⊢
        exact .drop .stay l'
    exact ⟨fun e => .still .stay one e, fun e => .turn .stay one e⟩

/-- **The chamber.** Two small parts in a side pocket, of which only the pawl falls, add exactly one
law to a box: while the box stands, the latch goes out only while the button is in. Everything else
stays as it was. This holds for every box with a port for the pocket. -/
theorem chamber (h : Port room shape latch button X Y Z) (over : Bool) (read : (Q → Place) → W)
    {a b : Added Q → Place} {k : Nat} (sa : Stowed a) (sb : Stowed b)
    (ra : Rests (space room X Y Z) (solid shape X Y Z) over a)
    (rb : Rests (space room X Y Z) (solid shape X Y Z) over b) :
    Run (Turn (space room X Y Z) (solid shape X Y Z) over) (fun c => read fun p => c (.old p))
        a k b ↔
      Run (Lawful room shape latch button over) read (fun p => a (.old p)) k
        fun p => b (.old p) := by
  constructor
  · intro p
    have q := Run.lift (step' := Lawful room shape latch button over) (read' := read)
      (fun c => Stowed c ∧ Rests (space room X Y Z) (solid shape X Y Z) over c)
      (fun c p => c (.old p)) (fun c d ic t => by
        have o := turn_old h ic.1 ic.2 t
        exact ⟨⟨o.1, t.choose_spec.2.2.2.2⟩, fun e => .still .stay o.2 e,
          fun e => .turn .stay o.2 e⟩) ⟨sa, ra⟩ p
    exact q.2
  · intro p
    have q := Run.lift (step' := Turn (space room X Y Z) (solid shape X Y Z) over)
      (read' := fun c => read fun p => c (.old p)) (fun _ => True) (calm latch over)
      (fun c d _ s => ⟨trivial, calm_step h read s⟩) trivial p
    obtain ⟨q1, l1, e1⟩ := put_old a sa
    obtain ⟨q2, l2, e2⟩ := put_old b sb
    rw [e1] at ra
    rw [e2] at rb
    have t1 := (to_calm h read ra).1
    have t2 := (to_calm h read rb).2
    rw [e1, e2]
    exact Run.zero t1 (q.2.trans t2)

end Reading

end Calm

#print axioms chamber
#print axioms legal_put
#print axioms stowed_slide

end UniversalLatchBox
