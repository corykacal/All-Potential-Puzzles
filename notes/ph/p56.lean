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

/-! ### What the player sees -/

/-- Some part covers this cube while the parts lie as in `a`. -/
def Filled (F : List (Rule (V ⊕ H))) (K : Panel) (a : (box F).Part → Place) (x y z : Int) : Prop :=
  ∃ p, Covers ((handled F K).shape p) (a p) x y z

/-- The cube lies outside the block of the walls. -/
def Outside (F : List (Rule (V ⊕ H))) (x y z : Int) : Prop :=
  ¬ Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z

/-- **The picture of the outside.** In a full arrangement the handles are all that stands outside
the walls. The tab of plate number `n` stands in row `3 n + 1` while the plate is in the position
`false` and in row `3 n + 2` while it is in the position `true`. The peg of rod number `r` stands
in row `-1`, in column `8 r + 4` or `8 r + 5`, and it sticks out one cube less while the rod is
up. -/
theorem outside_view {F : List (Rule (V ⊕ H))} (K : Panel) (good : K.Good F.length)
    {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool} (fits : (box F).Fits (place s w))
    {x y z : Int} (out : Outside F x y z) :
    Filled F K (place s w) x y z ↔
      (∃ i, K.tab (number i) ∧ y = 3 * number i + 1 + bit (s i) ∧ K.left (number i) ≤ x ∧
        x ≤ K.right (number i) ∧ -2 - K.reach ≤ z ∧ z ≤ -3) ∨
      (∃ r : Fin F.length, K.peg r.val ∧ x = 8 * r.val + 4 + bit (w r).1 ∧ y = -1 ∧
        -3 - K.reach + bit (w r).2 ≤ z ∧ z ≤ -3) := by
  have corner : ∀ x y z : Int,
      Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z ↔
      -1 - (size (V ⊕ H) : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * size (V ⊕ H) + F.length + 1 ∧ -2 ≤ z ∧ z ≤ size (V ⊕ H) + 4 := fun _ _ _ => Iff.rfl
  have deep : ∀ p : (V ⊕ H) ⊕ Fin F.length,
      Covers (K.grip number F.length p) (place s w p) x y z → z ≤ 0 → z ≤ -3 := by
    intro p h z0
    have bounds : -1 ≤ x ∧ x ≤ 8 * (F.length : Int) ∧ -1 ≤ y ∧
        y ≤ 3 * (size (V ⊕ H) : Int) := by
      rcases grip_column F K p h with ⟨-, h0, h1, -, t, l, r⟩ | c
      · have f := good.first _ t
        have g := good.last _ t
        omega
      · omega
    have not := mt (corner x y z).2 out
    omega
  constructor
  · rintro ⟨p, h | h⟩
    · have c := hollow_closed (plan number (size (V ⊕ H)) F) (fits.inside p x y z h)
      have e1 : ((plan number (size (V ⊕ H)) F).plates : Int) = size (V ⊕ H) := rfl
      have e2 : ((plan number (size (V ⊕ H)) F).rods : Int) = F.length := rfl
      rw [e1, e2] at c
      exact absurd ((corner x y z).2 (by omega)) out
    · have d := deep p h
      cases p with
      | inl i =>
        obtain ⟨t, hy, l, r, z1, z2⟩ := tab_cube K h
        exact .inl ⟨i, t, hy, l, r, z1, d (by omega)⟩
      | inr r =>
        obtain ⟨t, hx, hy, z1, z2⟩ := peg_cube K h
        have o := bit_or (w r).2
        exact .inr ⟨r, t, hx, hy, z1, d (by omega)⟩
  · rintro (⟨i, t, hy, l, r, z1, z2⟩ | ⟨r, t, hx, hy, z1, z2⟩)
    · refine ⟨.inl i, .inr ⟨t, ?_, ?_, ?_, ?_, ?_⟩⟩
      · show y - bit (s i) = 3 * (number i : Int) + 1
        omega
      · show K.left (number i) ≤ x - 0
        omega
      · show x - 0 ≤ K.right (number i)
        omega
      · show -2 - (K.reach : Int) ≤ z - 0
        omega
      · show z - 0 ≤ -2
        omega
    · have o := bit_or (w r).2
      refine ⟨.inr r, .inr ⟨t, ?_, ?_, ?_, ?_⟩⟩
      · show x - bit (w r).1 = 8 * (r.val : Int) + 4
        omega
      · show y - 0 = -1
        omega
      · show -3 - (K.reach : Int) ≤ z - bit (w r).2
        omega
      · show z - bit (w r).2 ≤ -1
        omega

/-- Every cube below the floor is outside. -/
theorem below_outside {F : List (Rule (V ⊕ H))} {x y z : Int} (h : z ≤ -3) : Outside F x y z :=
  fun c => by
    have c : -2 ≤ z := c.2.2.2.2.1
    omega

/-- **The position of a plate is read from outside.** Look at the cube just below the floor in the
first column of the tab and in row `3 n + 2`. It is taken exactly when the plate is in the position
`true`. -/
theorem seen_position {F : List (Rule (V ⊕ H))} (K : Panel) (good : K.Good F.length)
    (long : 1 ≤ K.reach) {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool}
    (fits : (box F).Fits (place s w)) (i : V ⊕ H) (t : K.tab (number i)) :
    Filled F K (place s w) (K.left (number i)) (3 * number i + 2) (-3) ↔ s i = true := by
  rw [outside_view K good fits (below_outside (Int.le_refl _))]
  have wide := good.wide _ t
  constructor
  · rintro (⟨j, -, hy, -⟩ | ⟨r, -, -, hy, -⟩)
    · have o := bit_or (s j)
      have e : i = j := number_inj i j (by omega)
      subst e
      exact bit_inj (b := true) (by show bit (s i) = 1; omega)
    · omega
  · intro h
    refine .inl ⟨i, t, ?_, Int.le_refl _, wide, by omega, Int.le_refl _⟩
    rw [h]
    show 3 * (number i : Int) + 2 = 3 * (number i : Int) + 1 + 1
    omega

/-- **From outside everything is known.** When every plate has a tab and every rod a peg, two full
arrangements that look the same from outside are the same. -/
theorem outside_tells {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) (K : Panel)
    (good : K.Good F.length) (long : 1 ≤ K.reach) (tabs : ∀ i, K.tab i) (pegs : ∀ r, K.peg r)
    {a b : (box F).Part → Place} (fa : (box F).Fits a) (fb : (box F).Fits b)
    (same : ∀ x y z, Outside F x y z → (Filled F K a x y z ↔ Filled F K b x y z)) : a = b := by
  obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fa
  obtain ⟨t, u, rfl, -⟩ := (fits_iff number_inj number_lt small b).1 fb
  have plates : ∀ i, s i = t i := by
    intro i
    have h := (seen_position K good long fa i (tabs _)).symm.trans
      ((same _ _ _ (below_outside (Int.le_refl _))).trans (seen_position K good long fb i (tabs _)))
    cases e : s i <;> cases e' : t i <;> simp_all
  have half : ∀ {s t : V ⊕ H → Bool} {w u : Fin F.length → Bool × Bool},
      (box F).Fits (place s w) → (box F).Fits (place t u) →
      (∀ x y z, Outside F x y z → (Filled F K (place s w) x y z ↔ Filled F K (place t u) x y z)) →
      ∀ r, bit (w r).1 = bit (u r).1 ∧ bit (u r).2 ≤ bit (w r).2 := by
    intro s t w u fa fb same r
    have o1 := bit_or (w r).1
    have o2 := bit_or (w r).2
    have out : Outside F (8 * r.val + 4 + bit (w r).1) (-1) (-3 - K.reach + bit (w r).2) :=
      below_outside (by omega)
    have h := (outside_view K good fb out).1 ((same _ _ _ out).1 ((outside_view K good fa out).2
      (.inr ⟨r, pegs _, rfl, rfl, Int.le_refl _, by omega⟩)))
    rcases h with ⟨i, -, hy, -⟩ | ⟨v, -, hx, -, hz, -⟩
    · have o := bit_or (t i)
      omega
    · have o3 := bit_or (u v).1
      have e : r = v := Fin.ext (by omega)
      subst e
      omega
  have rods : ∀ r, w r = u r := by
    intro r
    have h := half fa fb same r
    have h' := half fb fa (fun x y z o => (same x y z o).symm) r
    exact Prod.ext (bit_inj h.1) (bit_inj (by omega))
  have e : s = t := funext plates
  have e' : w = u := funext rods
  rw [e, e']

end outside

/-- A panel that is good for every list of rules. Every plate has a tab in column `-1`, every rod
has a peg, and every handle sticks out by at least `reach` cubes. The tabs stand in one line and
the pegs in another. -/
def plain (reach : Nat) : Panel where
  tab _ := True
  left _ := -1
  right _ := -1
  peg _ := True
  reach := reach

theorem plain_good (reach M : Nat) : (plain reach).Good M where
  first _ _ := Int.le_refl _
  wide _ _ := Int.le_refl _
  last _ _ := by
    show (-1 : Int) < 8 * M
    omega

/-- **The box of a list of short rules can be played from outside.** Take a list of rules with at
most three pieces each that writes down the puzzle `R`, and any good panel. The box with slots and
handles is the same puzzle as `R` for a player who starts with all parts in the box, and no play
takes a part out of it. The walls are one block and every part with its handle is one block. In
every full arrangement different handles are spaced, and the box can be taken apart by lifting one
piece after another straight up after the walls and plates were cut on one level. -/
theorem handles_box [Listed V] [Listed H] {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ H)))
    (small : ∀ c, c ∈ F → c.length ≤ 3) (same : SamePuzzle R (Written F)) (K : Panel)
    (good : K.Good F.length) :
    SameInside (handled F K) (InBox F) R ∧
    Whole (slotWalls F K) ∧ (∀ p, Whole ((handled F K).shape p)) ∧
    ∀ a, (handled F K).Fits a → InBox F a →
      (∀ p q, p ≠ q → ∀ c d, At (Covers (K.grip number F.length p) (a p)) c →
        At (Covers (K.grip number F.length q) (a q)) d → Spaced c d) ∧
      (∀ p, Whole (handlePiece F K a p)) ∧ Lifts (handlePiece F K a) Piece.turn := by
  refine ⟨handled_same F small same K good,
    whole_congr (slotWalls_iff F K) (slotted_whole (plan number (size (V ⊕ H)) F) K good).1, ?_,
    fun a fa ia => ?_⟩
  · rintro (i | r)
    · exact (plate_tab (plan number (size (V ⊕ H)) F) K good (number i) (by omega)
        (Int.ofNat_lt.mpr (number_lt i))).1
    · exact rod_peg (plan number (size (V ⊕ H)) F) K (plan_sound number_lt small) r.val (by omega)
        (Int.ofNat_lt.mpr r.isLt)
  · have fits := (handled_fits F K good a).1 ⟨fa, ia⟩
    refine ⟨?_, handles_open small K good fits⟩
    obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
    exact fun p q ne c d hc hd => handles_clear F K ne hc hd
--END
end PlateHandles
