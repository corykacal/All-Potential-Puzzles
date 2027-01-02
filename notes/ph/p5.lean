-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlateHandles
namespace PlateHandles
open PlatesOnRods
variable {V H I : Type}
--BEGIN
/-! ### Handles never touch each other, and the box can be put together -/

/-- A whole layer of free space lies between the two cubes. -/
def Spaced (a b : Place) : Prop :=
  a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1 ∨ a.2.1 + 2 ≤ b.2.1 ∨ b.2.1 + 2 ≤ a.2.1

theorem spaced_apart {a b : Place} (h : Spaced a b) : a ≠ b ∧ ¬ Near a b := by
  refine ⟨fun e => ?_, fun n => ?_⟩
  · subst e
    unfold Spaced at h
    omega
  · unfold Spaced at h
    unfold Near at n
    omega

section outside

variable [Listed V] [Listed H]

/-- **Different handles never touch.** Whatever places two parts have, a whole layer of free space
lies between their handles. -/
theorem handles_clear (F : List (Rule (V ⊕ H))) (K : Panel) {s t : V ⊕ H → Bool}
    {w u : Fin F.length → Bool × Bool} {p q : (V ⊕ H) ⊕ Fin F.length} (ne : p ≠ q) {a b : Place}
    (ha : At (Covers (K.grip number F.length p) (place s w p)) a)
    (hb : At (Covers (K.grip number F.length q) (place t u q)) b) : Spaced a b := by
  unfold Spaced
  cases p with
  | inl i =>
    have e := tab_cube K ha
    have o := bit_or (s i)
    cases q with
    | inl j =>
      have e' := tab_cube K hb
      have o' := bit_or (t j)
      have other : number i ≠ number j := fun h => ne (congrArg Sum.inl (number_inj i j h))
      omega
    | inr r =>
      have e' := peg_cube K hb
      omega
  | inr r =>
    have e := peg_cube K ha
    have o := bit_or (w r).1
    cases q with
    | inl j =>
      have e' := tab_cube K hb
      have o' := bit_or (t j)
      omega
    | inr v =>
      have e' := peg_cube K hb
      have o' := bit_or (u v).1
      have other : r.val ≠ v.val := fun h => ne (congrArg Sum.inr (Fin.ext h))
      omega

/-- Every column of a handle goes through a slot. -/
theorem grip_column (F : List (Rule (V ⊕ H))) (K : Panel) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} (p : (V ⊕ H) ⊕ Fin F.length) {x y z : Int}
    (h : Covers (K.grip number F.length p) (place s w p) x y z) :
    K.slot (size (V ⊕ H)) F.length x y (-2) := by
  cases p with
  | inl i =>
    obtain ⟨t, hy, l, r, -⟩ := tab_cube K h
    have o := bit_or (s i)
    have lt := number_lt i
    have e : y / 3 = (number i : Int) := by omega
    refine .inl ⟨rfl, by omega, by omega, by omega, ?_⟩
    rw [e]
    exact ⟨t, l, r⟩
  | inr r =>
    obtain ⟨t, hx, hy, -⟩ := peg_cube K h
    have o := bit_or (w r).1
    have e : x / 8 = (r.val : Int) := by omega
    refine .inr ⟨hy, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [e]
    exact t

/-- The walls of the box with slots. -/
def slotWalls (F : List (Rule (V ⊕ H))) (K : Panel) : Solid := fun x y z =>
  Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z ∧
    ¬ (handled F K).hollow x y z

theorem slotWalls_iff (F : List (Rule (V ⊕ H))) (K : Panel) (x y z : Int) :
    slotted (plan number (size (V ⊕ H)) F) K x y z ↔ slotWalls F K x y z :=
  ⟨fun h => ⟨h.1, fun c => c.elim h.2.1 fun c => c.elim h.2.2 fun c => c h.1⟩,
    fun h => ⟨h.1, fun c => h.2 (.inl c), fun c => h.2 (.inr (.inl c))⟩⟩

/-- The pieces of the opened box with handles while the parts lie as in `a`. The walls and the
plates are cut once, on the same level as in the closed box. -/
def handlePiece (F : List (Rule (V ⊕ H))) (K : Panel) (a : (box F).Part → Place) :
    Piece (V ⊕ H) (Fin F.length) → Solid
  | .lid => over (slotWalls F K)
  | .top i => Covers (over ((handled F K).shape (.inl i))) (a (.inl i))
  | .rod r => Covers ((handled F K).shape (.inr r)) (a (.inr r))
  | .base i => Covers (under ((handled F K).shape (.inl i))) (a (.inl i))
  | .tray => under (slotWalls F K)

/-- **The box with handles can be put together.** Every piece is one block. In every full
arrangement the lid, the upper halves of the plates, the rods with their pegs and the lower halves
of the plates with their tabs can be lifted straight up in this order. So the tray is filled from
above in the opposite order, and every handle goes down through its slot on the way. -/
theorem handles_open {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) (K : Panel)
    (good : K.Good F.length) {a : (box F).Part → Place} (fits : (box F).Fits a) :
    (∀ p, Whole (handlePiece F K a p)) ∧ Lifts (handlePiece F K a) Piece.turn := by
  have old := (box_opens small fits).2
  obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
  constructor
  · have W := slotted_whole (plan number (size (V ⊕ H)) F) K good
    have plates := fun i : V ⊕ H => plate_tab (plan number (size (V ⊕ H)) F) K good (number i)
      (by omega) (Int.ofNat_lt.mpr (number_lt i))
    rintro (_ | i | r | i | _)
    · exact whole_congr (fun x y z => and_congr_right fun _ => slotWalls_iff F K x y z) W.2.1
    · exact whole_covers _ (plates i).2.1
    · exact whole_covers _ (rod_peg (plan number (size (V ⊕ H)) F) K
        (plan_sound number_lt small) r.val (by omega) (Int.ofNat_lt.mpr r.isLt))
    · exact whole_covers _ (plates i).2.2
    · exact whole_congr (fun x y z => and_congr_right fun _ => slotWalls_iff F K x y z) W.2.2
  · have lane := fun {r x y z w} => @rod_lane (plan number (size (V ⊕ H)) F) r x y z w
    have split : ∀ p x y z, handlePiece F K (place s w) p x y z →
        piece F (place s w) p x y z ∨
        (∃ i, p = .base i ∧ Covers (K.tabs (number i)) (0, bit (s i), 0) x y z) ∨
        (∃ r, p = .rod r ∧ Covers (K.pegs (r.val : Int)) (bit (w r).1, 0, bit (w r).2) x y z) := by
      rintro (_ | i | r | i | _) x y z h
      · exact .inl ⟨h.1, h.2.1, fun c => h.2.2 (.inl c)⟩
      · rcases h with ⟨c, h | h⟩
        · exact .inl ⟨c, h⟩
        · have c : 1 ≤ z - 0 := c
          have := tab_cube K h
          omega
      · rcases h with h | h
        · exact .inl h
        · exact .inr (.inr ⟨r, rfl, h⟩)
      · rcases h with ⟨c, h | h⟩
        · exact .inl ⟨c, h⟩
        · exact .inr (.inl ⟨i, rfl, h⟩)
      · exact .inl ⟨h.1, h.2.1, fun c => h.2.2 (.inl c)⟩
    -- a handle on its way up meets no cube of the tray
    have tray : ∀ (p : (V ⊕ H) ⊕ Fin F.length) {x y z v : Int},
        Covers (K.grip number F.length p) (place s w p) x y v →
        handlePiece F K (place s w) .tray x y z → False := by
      intro p x y z v hp hq
      have cut : z ≤ 0 := hq.1
      have floor : -2 ≤ z := hq.2.1.2.2.2.2.1
      exact hq.2.2 ((slot_up (plan number (size (V ⊕ H)) F) K good (grip_column F K p hp)
        floor cut).elim (fun c => .inr (.inl c)) .inl)
    intro p q ne turn h x y z hp hq
    have hp := raised hp
    rcases split p _ _ _ hp with hp1 | ⟨i, rfl, tab⟩ | ⟨r, rfl, peg⟩
    · rcases split q _ _ _ hq with hq1 | ⟨j, rfl, tab⟩ | ⟨t, rfl, peg⟩
      · refine old p q ne turn h x y z ?_ hq1
        show piece F (place s w) p (x - 0) (y - 0) (z - h)
        rw [Int.sub_zero, Int.sub_zero]
        exact hp1
      · have e := tab_cube K tab
        cases p with
        | lid =>
          have cut : 1 ≤ z - (h : Int) := hp1.1
          omega
        | top i =>
          have cut : 1 ≤ z - (h : Int) - 0 := hp1.1
          omega
        | rod r =>
          have l := lane hp1
          have o := bit_or (w r).2
          omega
        | base i =>
          have b : -1 ≤ z - (h : Int) - 0 := hp1.2.2.2.2.1
          omega
        | tray => simp [Piece.turn] at turn
      · have e := peg_cube K peg
        have o := bit_or (w t).1
        have o' := bit_or (w t).2
        cases p with
        | lid =>
          have cut : 1 ≤ z - (h : Int) := hp1.1
          omega
        | top i =>
          have cut : 1 ≤ z - (h : Int) - 0 := hp1.1
          omega
        | rod r =>
          have l := lane hp1
          exact ne (congrArg Piece.rod (Fin.ext (by omega)))
        | _ => simp [Piece.turn] at turn
    · have e := tab_cube K tab
      have o := bit_or (s i)
      cases q with
      | base j =>
        have o' := bit_or (s j)
        have l : y - bit (s j) = 3 * (number j : Int) + 1 := by
          rcases hq.2 with c | c
          · exact c.1
          · exact c.2.1
        exact ne (congrArg Piece.base (number_inj i j (by omega)))
      | tray => exact tray (.inl i) tab hq
      | _ => simp [Piece.turn] at turn
    · have e := peg_cube K peg
      have o := bit_or (w r).1
      cases q with
      | rod t =>
        have o' := bit_or (w t).1
        have l : 8 * (t.val : Int) ≤ x ∧ x < 8 * (t.val : Int) + 8 := by
          rcases hq with c | c
          · have := lane c
            omega
          · have := peg_cube K c
            omega
        exact ne (congrArg Piece.rod (Fin.ext (by omega)))
      | base j =>
        have o' := bit_or (s j)
        have l : y - bit (s j) = 3 * (number j : Int) + 1 := by
          rcases hq.2 with c | c
          · exact c.1
          · exact c.2.1
        omega
      | tray => exact tray (.inr r) peg hq
      | _ => simp [Piece.turn] at turn

end outside
--END
end PlateHandles
