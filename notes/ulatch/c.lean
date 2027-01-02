-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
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
