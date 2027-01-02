-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import UniversalBox
namespace UniversalLatchBox

open UniversalBox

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


/-! ### The small parts stay in the pocket -/

theorem bit_range (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

theorem bit_of {v : Int} (h : v = 0 ∨ v = 1) : ∃ b, v = bit b :=
  h.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩

/-- No push takes a small part out of the pocket. -/
theorem stowed_slide (h : Port room shape latch button X Y Z) {a b : Added Q → Place}
    (sa : Stowed a) (lb : Legal (space room X Y Z) (solid shape X Y Z) b) (s : Slide a b) :
    Stowed b := by
  obtain ⟨⟨q, hq⟩, l, hl⟩ := sa
  obtain ⟨dx, dy, dz, one, move⟩ := s
  have rq := bit_range q
  have rl := bit_range l
  constructor
  · rcases move .pawl with e | e
    · exact ⟨q, e.trans hq⟩
    · rw [hq] at e
      have e' : b .pawl = ⟨dx, bit q + dy, dz⟩ := by
        rw [e]
        show (⟨0 + dx, bit q + dy, 0 + dz⟩ : Place) = _
        rw [Int.zero_add, Int.zero_add]
      have c1 := lb.1 .pawl (X + 2) (Y + 5) Z ⟨rfl, rfl, by omega, by omega⟩
      have c2 := lb.1 .pawl (X + 3) (Y + 5) Z ⟨rfl, rfl, by omega, by omega⟩
      rw [e'] at c1 c2
      have w2 : ∀ x y z, space room X Y Z x y z → X - 1 ≤ x → x ≤ X + 4 → Y - 1 ≤ y →
          y ≤ Y + 7 → Z - 1 ≤ z → z ≤ Z + 1 →
          (y = Y + 5 ∧ x ≤ X + 2) ∨ (y = Y + 1 ∧ x ≤ X) ∨ (z = Z ∧
            ((X ≤ x ∧ x ≤ X + 3 ∧ Y ≤ y ∧ y ≤ Y + 1) ∨ (x = X + 3 ∧ Y ≤ y ∧ y ≤ Y + 6) ∨
            (x = X + 2 ∧ Y + 5 ≤ y ∧ y ≤ Y + 6))) := by
        intro x y z r x0 x1 y0 y1 z0 z1
        rcases r with r | r
        · rcases h.wall x y z r x0 x1 y0 y1 z0 z1 with w | w
          · exact Or.inl w
          · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr r)
      have d1 : (X + 2 + dx, Y + 5 + (bit q + dy), Z + dz) =
        (X + 2 + dx, Y + 5 + (bit q + dy), Z + dz) := rfl
      have g1 := w2 (X + 2 + dx) (Y + 5 + (bit q + dy)) (Z + dz) c1 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have g2 := w2 (X + 3 + dx) (Y + 5 + (bit q + dy)) (Z + dz) c2 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have key : (dx = 0 ∧ dz = 0 ∧ (bit q + dy = 0 ∨ bit q + dy = 1)) ∨
          (dx = -1 ∧ dz = 0 ∧ bit q + dy = 0) := by omega
      rcases key with ⟨x0, z0, r⟩ | ⟨x0, z0, y0⟩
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
      have c1 := lb.1 .lifter X Y Z ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩
      have c2 := lb.1 .lifter (X + 3) Y Z ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩
      have c3 := lb.1 .lifter (X + 3) (Y + 2) Z ⟨rfl, Or.inr ⟨rfl, by omega, by omega⟩⟩
      rw [e'] at c1 c2 c3
      have w2 : ∀ x y z, space room X Y Z x y z → X - 1 ≤ x → x ≤ X + 4 → Y - 1 ≤ y →
          y ≤ Y + 7 → Z - 1 ≤ z → z ≤ Z + 1 →
          (y = Y + 5 ∧ x ≤ X + 2) ∨ (y = Y + 1 ∧ x ≤ X) ∨ (z = Z ∧
            ((X ≤ x ∧ x ≤ X + 3 ∧ Y ≤ y ∧ y ≤ Y + 1) ∨ (x = X + 3 ∧ Y ≤ y ∧ y ≤ Y + 6) ∨
            (x = X + 2 ∧ Y + 5 ≤ y ∧ y ≤ Y + 6))) := by
        intro x y z r x0 x1 y0 y1 z0 z1
        rcases r with r | r
        · rcases h.wall x y z r x0 x1 y0 y1 z0 z1 with w | w
          · exact Or.inl w
          · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr r)
      have g1 := w2 (X + dx) (Y + (bit l + dy)) (Z + dz) c1 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have g2 := w2 (X + 3 + dx) (Y + (bit l + dy)) (Z + dz) c2 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have g3 := w2 (X + 3 + dx) (Y + 2 + (bit l + dy)) (Z + dz) c3 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have key : dx = 0 ∧ dz = 0 ∧ (bit l + dy = 0 ∨ bit l + dy = 1) := by omega
      obtain ⟨x0, z0, r⟩ := key
      obtain ⟨l', r'⟩ := bit_of r
      exact ⟨l', by rw [e', x0, z0, r']⟩


end Chamber

end UniversalLatchBox

