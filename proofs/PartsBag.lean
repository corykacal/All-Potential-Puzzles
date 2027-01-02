import PlatesOnRods

/-!
# One bag of parts builds every puzzle

WORK IN PROGRESS. Proved so far: the definitions compile, and the cubes of every solid are known.
Not proved yet: that the rack plays by its rules, and the number of copies.

The bag holds three shapes: a tile, a bar and a cube. For every list of rules with at most three
letters each, copies of the three shapes are joined face to face to a rack, to one plate for each
piece and to one rod for each rule. The shapes do not depend on the rules, on the number of pieces
or on the number of rules.
-/

namespace PartsBag

open PlatesOnRods

variable {V H I : Type}

/-! ### The bag -/

/-- The three shapes in the bag. -/
inductive Shape
  /-- five cubes wide, four cubes high, one cube thick, with a hole of five cubes -/
  | tile
  /-- three cubes in a row -/
  | bar
  /-- one cube -/
  | cube
  deriving DecidableEq

/-- The hole in a tile. It has two cubes in the lower row and three cubes in the upper row. -/
def Hole (x z : Int) : Prop := 1 ≤ z ∧ z ≤ 2 ∧ 1 ≤ x ∧ x ≤ z + 1

/-- The cubes of a shape. -/
def Shape.solid : Shape → Solid
  | .tile => fun x y z => y = 0 ∧ 0 ≤ x ∧ x ≤ 4 ∧ 0 ≤ z ∧ z ≤ 3 ∧ ¬ Hole x z
  | .bar => fun x y z => x = 0 ∧ z = 0 ∧ 0 ≤ y ∧ y ≤ 2
  | .cube => fun x y z => x = 0 ∧ y = 0 ∧ z = 0

/-- One copy of a shape, shifted to a place. -/
abbrev Copy := Shape × Place

/-- The cubes of a copy. -/
def cubes (c : Copy) : Solid := Covers c.1.solid c.2

/-- The solid made of the copies in a list. -/
def made (l : List Copy) : Solid := fun x y z => ∃ c, c ∈ l ∧ cubes c x y z

/-! ### The plan

Lane `r` is the strip from `5 r` to `5 r + 4`. It belongs to rod `r`. The plates and the walls are
rows of tiles, with one tile in each lane. Walls stand in the layers `0, 3, 6, ...`. Plate `i`
slides in the two layers between two walls. It is in the layer `3 i + 1` for the position `false`
and in the layer `3 i + 2` for the position `true`. -/

/-- A row of `L` tiles in the layer `y`. -/
def row (L : Nat) (y : Int) : List Copy :=
  (List.range L).map fun (r : Nat) => (.tile, 5 * (r : Int), y, 0)

/-- A straight stick of `N + 1` bars. It runs from the layer `-1` to the layer `3 N + 1`. -/
def stick (N : Nat) (x z : Int) : List Copy :=
  (List.range (N + 1)).map fun (j : Nat) => (.bar, x, 3 * (j : Int) - 1, z)

/-- The walls are `N + 1` rows of tiles. -/
def walls (N L : Nat) : List Copy := (List.range (N + 1)).bind fun (j : Nat) => row L (3 * (j : Int))

/-- Four sticks hold the walls together: left, right, below and above. -/
def rails (N L : Nat) : List Copy :=
  stick N (-1) 1 ++ (stick N (5 * L) 1 ++ (stick N 0 (-1) ++ stick N 0 4))

/-- The frame of the rack. It is open on all sides. -/
def frame (N L : Nat) : List Copy := rails N L ++ walls N L

/-- Plate `i` is a row of tiles. A plate that is shown has one more cube as a handle. -/
def plate (L : Nat) (i : Nat) (handle : Bool) : List Copy :=
  row L (3 * (i : Int) + 1) ++ if handle then [(.cube, -1, 3 * (i : Int) + 1, 3)] else []

/-- Where knob `k` sits beside the core of a rod: left, right or above. -/
def side : Nat → Int × Int
  | 0 => (-1, 0)
  | 1 => (1, 0)
  | _ => (0, 1)

/-- Knob `k` of rod `r` in the layer `y`. -/
def knob (r k : Nat) (y : Int) : Copy := (.cube, 5 * (r : Int) + 1 + (side k).1, y, 1 + (side k).2)

/-- One knob on each of the three sides. -/
def knobs (r : Nat) (y : Nat → Int) : List Copy := [knob r 0 (y 0), knob r 1 (y 1), knob r 2 (y 2)]

/-- The layer in which the plate of letter `k` is on the wrong side. -/
def wrong (code : I → Nat) (c : Rule I) (k : Nat) : Int :=
  match choice c k with
  | some l => 3 * (code l.1 : Int) + (if l.2 then 1 else 2)
  | none => 1

/-- Rod `r` is a stick with three knobs at each end and one knob for each letter of its rule. -/
def rod (code : I → Nat) (N r : Nat) (c : Rule I) : List Copy :=
  stick N (5 * (r : Int) + 1) 1 ++
    (knobs r (fun _ => -1) ++ (knobs r (fun _ => 3 * (N : Int) + 1) ++ knobs r (wrong code c)))

/-- The pieces that are shown are the ones that solve the puzzle. The others help. -/
def isShown : V ⊕ H → Bool
  | .inl _ => true
  | .inr _ => false

/-- The copies of each loose part. -/
def copies (code : V ⊕ H → Nat) (N L : Nat) (F : List (Rule (V ⊕ H))) :
    (V ⊕ H) ⊕ Fin F.length → List Copy
  | .inl i => plate L (code i) (isShown i)
  | .inr r => rod code N r.val (F.get r)

/-- The rack of a list of rules, with `L` lanes. Only the rods know the rules. -/
def rack (code : V ⊕ H → Nat) (N L : Nat) (F : List (Rule (V ⊕ H))) : Box V where
  Part := (V ⊕ H) ⊕ Fin F.length
  hollow := fun x y z => ¬ made (frame N L) x y z
  shape p := made (copies code N L F p)
  shown v := .inl (.inl v)

/-! ### The cubes of every solid -/

theorem made_append (l m : List Copy) (x y z : Int) :
    made (l ++ m) x y z ↔ made l x y z ∨ made m x y z := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl ⟨c, hc, h⟩
    · exact .inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append.mpr (.inl hc), h⟩
    · exact ⟨c, List.mem_append.mpr (.inr hc), h⟩

theorem row_iff (L : Nat) (y u v w : Int) : made (row L y) u v w ↔
    v = y ∧ 0 ≤ u ∧ u < 5 * L ∧ 0 ≤ w ∧ w ≤ 3 ∧ ¬ Hole (u % 5) w := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    have hr := List.mem_range.mp hr
    simp only [cubes, Covers, Shape.solid, Hole] at h ⊢
    omega
  · rintro ⟨rfl, h0, h1, h2, h3, h4⟩
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u / 5 by omega)
    refine ⟨_, List.mem_map.mpr ⟨q, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    simp only [cubes, Covers, Shape.solid, Hole] at h4 ⊢
    omega

theorem stick_iff (N : Nat) (x z u v w : Int) : made (stick N x z) u v w ↔
    u = x ∧ w = z ∧ -1 ≤ v ∧ v ≤ 3 * N + 1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    have hj := List.mem_range.mp hj
    simp only [cubes, Covers, Shape.solid] at h
    omega
  · rintro ⟨rfl, rfl, h0, h1⟩
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (v + 1) / 3 by omega)
    refine ⟨_, List.mem_map.mpr ⟨q, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    simp only [cubes, Covers, Shape.solid]
    omega

theorem walls_iff (N L : Nat) (u v w : Int) : made (walls N L) u v w ↔
    (v % 3 = 0 ∧ 0 ≤ v ∧ v ≤ 3 * N) ∧ 0 ≤ u ∧ u < 5 * L ∧ 0 ≤ w ∧ w ≤ 3 ∧ ¬ Hole (u % 5) w := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨j, hj, hc⟩ := List.mem_bind.mp hc
    have hj := List.mem_range.mp hj
    obtain ⟨rfl, rest⟩ := (row_iff L _ u v w).mp ⟨c, hc, h⟩
    exact ⟨by omega, rest⟩
  · rintro ⟨h, rest⟩
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v / 3 by omega)
    obtain ⟨c, hc, hw⟩ := (row_iff L (3 * (q : Int)) u v w).mpr ⟨by omega, rest⟩
    exact ⟨c, List.mem_bind.mpr ⟨_, List.mem_range.mpr (by omega), hc⟩, hw⟩

theorem frame_iff (N L : Nat) (u v w : Int) : made (frame N L) u v w ↔
    (-1 ≤ v ∧ v ≤ 3 * N + 1 ∧ ((u = -1 ∧ w = 1) ∨ (u = 5 * L ∧ w = 1) ∨ (u = 0 ∧ w = -1) ∨
      (u = 0 ∧ w = 4))) ∨
    ((v % 3 = 0 ∧ 0 ≤ v ∧ v ≤ 3 * N) ∧ 0 ≤ u ∧ u < 5 * L ∧ 0 ≤ w ∧ w ≤ 3 ∧ ¬ Hole (u % 5) w) := by
  simp only [frame, rails, made_append, stick_iff, walls_iff]
  constructor
  · rintro ((h | h | h | h) | h)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr h
  · rintro (⟨h1, h2, h | h | h | h⟩ | h)
    · exact .inl (.inl (by omega))
    · exact .inl (.inr (.inl (by omega)))
    · exact .inl (.inr (.inr (.inl (by omega))))
    · exact .inl (.inr (.inr (.inr (by omega))))
    · exact .inr h

theorem plate_iff (L i : Nat) (b : Bool) (u v w : Int) : made (plate L i b) u v w ↔
    v = 3 * i + 1 ∧ ((0 ≤ u ∧ u < 5 * L ∧ 0 ≤ w ∧ w ≤ 3 ∧ ¬ Hole (u % 5) w) ∨
      (b = true ∧ u = -1 ∧ w = 3)) := by
  rw [plate, made_append, row_iff]
  constructor
  · rintro (⟨hv, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨hv, .inl h⟩
    · cases b with
      | false => exact absurd hc (List.not_mem_nil _)
      | true =>
        obtain rfl := List.mem_singleton.mp hc
        simp only [cubes, Covers, Shape.solid] at h
        exact ⟨by omega, .inr ⟨rfl, by omega, by omega⟩⟩
  · rintro ⟨hv, h | ⟨rfl, hu, hw⟩⟩
    · exact .inl ⟨hv, h⟩
    · refine .inr ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp only [cubes, Covers, Shape.solid]
      omega

/-- The cube beside the core of rod `r` on side `k`. -/
def Beside (r k : Nat) (u w : Int) : Prop := u = 5 * r + 1 + (side k).1 ∧ w = 1 + (side k).2

theorem knobs_iff (r : Nat) (y : Nat → Int) (u v w : Int) : made (knobs r y) u v w ↔
    ∃ k, k ≤ 2 ∧ v = y k ∧ Beside r k u w := by
  have one : ∀ k, cubes (knob r k (y k)) u v w ↔ v = y k ∧ Beside r k u w := by
    intro k
    simp only [cubes, knob, Covers, Shape.solid, Beside]
    omega
  constructor
  · rintro ⟨c, hc, h⟩
    simp only [knobs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, by omega, (one 0).mp h⟩
    · exact ⟨1, by omega, (one 1).mp h⟩
    · exact ⟨2, by omega, (one 2).mp h⟩
  · rintro ⟨k, hk, h⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    refine ⟨knob r k (y k), ?_, (one k).mpr h⟩
    rcases hk with rfl | rfl | rfl <;> simp [knobs]

theorem rod_iff (code : I → Nat) (N r : Nat) (c : Rule I) (u v w : Int) :
    made (rod code N r c) u v w ↔ (u = 5 * r + 1 ∧ w = 1 ∧ -1 ≤ v ∧ v ≤ 3 * N + 1) ∨
      ∃ k, k ≤ 2 ∧ Beside r k u w ∧ (v = -1 ∨ v = 3 * N + 1 ∨ v = wrong code c k) := by
  simp only [rod, made_append, stick_iff, knobs_iff]
  constructor
  · rintro (h | ⟨k, hk, hv, h⟩ | ⟨k, hk, hv, h⟩ | ⟨k, hk, hv, h⟩)
    · exact .inl h
    · exact .inr ⟨k, hk, h, .inl hv⟩
    · exact .inr ⟨k, hk, h, .inr (.inl hv)⟩
    · exact .inr ⟨k, hk, h, .inr (.inr hv)⟩
  · rintro (h | ⟨k, hk, h, hv | hv | hv⟩)
    · exact .inl h
    · exact .inr (.inl ⟨k, hk, hv, h⟩)
    · exact .inr (.inr (.inl ⟨k, hk, hv, h⟩))
    · exact .inr (.inr (.inr ⟨k, hk, hv, h⟩))

end PartsBag
