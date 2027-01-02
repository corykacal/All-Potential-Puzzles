-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlateHandles
namespace PlateHandles
open PlatesOnRods
variable {V H I : Type}
--BEGIN
/-! ### Every piece stays one block -/

theorem way_mono {s t : Solid} (sub : ∀ x y z, s x y z → t x y z) {a b : Place}
    (w : Way s a b) : Way t a b := by
  induction w with
  | stay h => exact .stay (sub _ _ _ h)
  | step _ near inside ih => exact .step ih near (sub _ _ _ inside)

/-- A block stays one block when cubes are added and each of them is joined to it. -/
theorem whole_add {s t : Solid} (hs : Whole s)
    (h : ∀ a, At t a → ∃ b, At s b ∧ Way (fun x y z => s x y z ∨ t x y z) a b) :
    Whole fun x y z => s x y z ∨ t x y z := by
  obtain ⟨⟨c, hc⟩, way⟩ := hs
  have old : ∀ b, At s b → Way (fun x y z => s x y z ∨ t x y z) b c := fun b hb =>
    way_mono (fun _ _ _ h => .inl h) (way b c hb hc)
  refine whole_of_root c (.inl hc) fun a ha => ?_
  rcases ha with ha | ha
  · exact old a ha
  · obtain ⟨b, hb, w⟩ := h a ha
    exact w.trans (old b hb)

theorem whole_congr {s t : Solid} (e : ∀ x y z, s x y z ↔ t x y z) (h : Whole s) : Whole t := by
  have : s = t := funext fun x => funext fun y => funext fun z => propext (e x y z)
  exact this ▸ h

/-- Two halves that touch each other at the cut are one block. -/
theorem whole_halves {s : Solid} (up : Whole (over s)) (down : Whole (under s)) {x y : Int}
    (h0 : s x y 0) (h1 : s x y 1) : Whole s := by
  refine whole_of_root (x, y, 0) h0 ?_
  rintro ⟨a, b, c⟩ ha
  by_cases e : 1 ≤ c
  · have w := way_mono (t := s) (fun _ _ _ h => h.2)
      (up.2 (a, b, c) (x, y, 1) ⟨e, ha⟩ ⟨Int.le_refl 1, h1⟩)
    exact .step w (.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) h0
  · exact way_mono (t := s) (fun _ _ _ h => h.2)
      (down.2 (a, b, c) (x, y, 0) ⟨by show c ≤ 0; omega, ha⟩ ⟨Int.le_refl 0, h0⟩)

/-- A plate with its tab is one block, and so are its two halves. The whole tab belongs to the
lower half. -/
theorem plate_tab (D : Plan) (K : Panel) (good : K.Good D.rods) (i : Int) (i0 : 0 ≤ i)
    (iN : i < D.plates) :
    (Whole fun x y z => D.plate i x y z ∨ K.tabs i x y z) ∧
    Whole (over fun x y z => D.plate i x y z ∨ K.tabs i x y z) ∧
    Whole (under fun x y z => D.plate i x y z ∨ K.tabs i x y z) := by
  have row : ∀ {x y z : Int}, K.tabs i x y z → y = 3 * i + 1 ∧ z ≤ -2 ∧ D.plate i x y (-1) := by
    intro x y z h
    obtain ⟨t, hy, hl, hr, -, hz⟩ := h
    have f := good.first i t
    have l := good.last i t
    exact ⟨hy, hz, hy, by omega, by omega, by omega, by omega, .inr (.inr (.inl rfl))⟩
  have up : ∀ {x y z t : Int}, K.tabs i x y z → z ≤ t → t ≤ -2 → K.tabs i x y t := by
    intro x y z t h h1 h2
    obtain ⟨t, hy, hl, hr, hr', -⟩ := h
    exact ⟨t, hy, hl, hr, by omega, h2⟩
  have half := plate_halves D i i0 iN
  refine ⟨whole_add (plate_whole D i i0 iN) ?_, whole_congr ?_ half.1,
    whole_congr (s := fun x y z => under (D.plate i) x y z ∨ K.tabs i x y z) ?_
      (whole_add half.2 ?_)⟩
  · rintro ⟨x, y, z⟩ h
    have h : K.tabs i x y z := h
    have r := row h
    refine ⟨(x, y, -1), r.2.2, way_z fun t ht => ?_⟩
    by_cases e : t = -1
    · exact .inl (e ▸ r.2.2)
    · exact .inr (up h (by omega) (by omega))
  · intro x y z
    constructor
    · exact fun h => ⟨h.1, .inl h.2⟩
    · rintro ⟨c, h | h⟩
      · exact ⟨c, h⟩
      · have := (row h).2.1
        omega
  · intro x y z
    constructor
    · rintro (h | h)
      · exact ⟨h.1, .inl h.2⟩
      · have := (row h).2.1
        exact ⟨by omega, .inr h⟩
    · rintro ⟨c, h | h⟩
      · exact .inl ⟨c, h⟩
      · exact .inr h
  · rintro ⟨x, y, z⟩ h
    have h : K.tabs i x y z := h
    have r := row h
    refine ⟨(x, y, -1), ⟨by show (-1 : Int) ≤ 0; omega, r.2.2⟩, way_z fun t ht => ?_⟩
    by_cases e : t = -1
    · exact .inl ⟨by omega, e ▸ r.2.2⟩
    · exact .inr (up h (by omega) (by omega))

/-- A rod with its peg is one block. -/
theorem rod_peg (D : Plan) (K : Panel) (sound : D.Sound) (r : Int) (r0 : 0 ≤ r)
    (rM : r < D.rods) : Whole fun x y z => D.rod r x y z ∨ K.pegs r x y z := by
  refine whole_add (rod_whole D sound r r0 rM) ?_
  rintro ⟨x, y, z⟩ h
  obtain ⟨t, hx, hy, h1, h2⟩ := h
  simp only at hx hy h1 h2
  subst hx hy
  have foot : D.rod r (8 * r + 4) (-1) 0 := ⟨rfl, .inr (.inl ⟨.inl rfl, .inr rfl⟩)⟩
  refine ⟨(8 * r + 4, -1, 0), foot, way_z fun u hu => ?_⟩
  by_cases e : u = 0
  · exact .inl (e ▸ foot)
  · exact .inr ⟨t, rfl, rfl, by omega, by omega⟩

/-- The walls of a plan with the slots of the panel. -/
def slotted (D : Plan) (K : Panel) : Solid := fun x y z =>
  Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧ ¬ D.hollow x y z ∧
    ¬ K.slot D.plates D.rods x y z

/-- Above a cube of a slot everything up to height 0 is slot or hollow. -/
theorem slot_up (D : Plan) (K : Panel) (good : K.Good D.rods) {x y u z : Int}
    (h : K.slot D.plates D.rods x y u) (uz : u ≤ z) (z0 : z ≤ 0) :
    K.slot D.plates D.rods x y z ∨ D.hollow x y z := by
  rcases h with ⟨hu, h0, h1, h2, t, l, r⟩ | ⟨hy, h1, h2, h3, h4, h5, h6, p⟩
  · have a := good.first _ t
    have b := good.last _ t
    by_cases e : z = -2
    · exact .inl (.inl ⟨e, h0, h1, h2, t, l, r⟩)
    · exact .inr (.inl ⟨h0, h1, h2, by omega, by omega, by omega, by omega⟩)
  · by_cases e : z = 0
    · exact .inr (.inr (.inr (.inl ⟨.inl hy, h3, h4, by omega, h6, by omega, by omega⟩)))
    · exact .inl (.inr ⟨hy, by omega, by omega, h3, h4, h5, h6, p⟩)

/-- **The walls with slots are one block**, and so are their two halves. -/
theorem slotted_whole (D : Plan) (K : Panel) (good : K.Good D.rods) :
    Whole (slotted D K) ∧ Whole (over (slotted D K)) ∧ Whole (under (slotted D K)) := by
  have depth : ∀ {x y z : Int}, K.slot D.plates D.rods x y z → -2 ≤ z ∧ z ≤ -1 := by
    intro x y z h
    rcases h with h | h <;> omega
  have outer : ∀ {x y : Int}, ¬ D.hollow x y (-2) := by
    intro x y h
    have := hollow_closed D h
    omega
  have corner : ∀ x y z : Int, Inside (low D.plates D.rods) (high D.plates D.rods) x y z ↔
      -1 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  have row : ∀ {x y : Int}, y % 3 = 0 ∨ x = -1 - D.plates → y ≠ -1 ∨ x = -1 - D.plates →
      ¬ K.slot D.plates D.rods x y (-2) := by
    intro x y h h' s
    rcases s with ⟨-, h0, h1, h2, t, l, -⟩ | s
    · have a := good.first _ t
      omega
    · omega
  have lid : Whole (over (slotted D K)) := by
    refine whole_congr (fun x y z => ?_) (walls_halves D).1
    constructor
    · rintro ⟨c, i, h⟩
      refine ⟨c, i, h, fun s => ?_⟩
      have := depth s
      omega
    · rintro ⟨c, i, h, -⟩
      exact ⟨c, i, h⟩
  have tray : Whole (under (slotted D K)) := by
    refine whole_of_root (-1 - D.plates, 0, -2)
      ⟨by show (-2 : Int) ≤ 0; omega, (corner (-1 - D.plates) 0 (-2)).2 (by omega), outer,
        row (.inr rfl) (.inr rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, inside, solid, free⟩
    have cut : z ≤ 0 := cut
    have b := (corner x y z).1 inside
    have down : ∀ u, -2 ≤ u → u ≤ z →
        ¬ D.hollow x y u ∧ ¬ K.slot D.plates D.rods x y u := fun u _ uz =>
      ⟨fun h => solid (hollow_between D h (hollow_zero D h) uz cut),
        fun h => (slot_up D K good h uz cut).elim free solid⟩
    have next : ∃ v, (v = y ∨ v = y + 1 ∨ v = y - 1) ∧ v ≠ -1 ∧
        (v % 3 = 0 ∨ v < 0 ∨ 3 * D.plates ≤ v) ∧ -1 - (D.rods : Int) ≤ v ∧
        v ≤ 3 * D.plates + D.rods + 1 := by
      by_cases c : y = -1
      · exact ⟨0, by omega⟩
      · by_cases c0 : y % 3 = 0 ∨ y < 0 ∨ 3 * D.plates ≤ y
        · exact ⟨y, by omega⟩
        · by_cases c1 : y % 3 = 1
          · exact ⟨y - 1, by omega⟩
          · exact ⟨y + 1, by omega⟩
    obtain ⟨v, near, v1, v3, lo, hi⟩ := next
    have clear : ∀ u, ¬ K.slot D.plates D.rods u v (-2) := by
      intro u s
      rcases s with ⟨-, h0, h1, h2, -⟩ | s
      · omega
      · omega
    refine (((way_z (a := z) (b := -2) fun u hu => ?_).trans
      (way_y (a := y) (b := v) fun u hu => ?_)).trans
      (way_x (a := x) (b := -1 - D.plates) fun u hu => ?_)).trans
      (way_y (a := v) (b := 0) fun u hu => ?_)
    · have d := down u (by omega) (by omega)
      exact ⟨by omega, (corner x y u).2 (by omega), d.1, d.2⟩
    · have e : u = y ∨ u = v := by omega
      refine ⟨by omega, (corner x u _).2 (by omega), outer, ?_⟩
      rcases e with e | e
      · exact e ▸ (down (-2) (by omega) (by omega)).2
      · exact e ▸ clear x
    · exact ⟨by omega, (corner u v _).2 (by omega), outer, clear u⟩
    · exact ⟨by omega, (corner _ u _).2 (by omega), outer, row (.inr rfl) (.inr rfl)⟩
  have post : ∀ z : Int, 0 ≤ z → z ≤ 1 → slotted D K (-1 - D.plates) 0 z := by
    intro z z0 z1
    refine ⟨(corner _ _ _).2 (by omega), fun h => ?_, fun s => ?_⟩
    · unfold Plan.hollow Plan.window at h
      omega
    · have := depth s
      omega
  exact ⟨whole_halves lid tray (post 0 (by omega) (by omega)) (post 1 (by omega) (by omega)),
    lid, tray⟩
--END
end PlateHandles
