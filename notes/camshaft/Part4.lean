-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import CamShaft

namespace CamShaft

open UniversalBox (Cells Place Fits Apart Legal Slide OneMove Route Face Path OnePiece one_piece Walls
  Layer Clear Steps Spread)

/-! ## The solids -/

/-- The sizes of a box and the places of its plates. Plate `i` lies in the plane `P i` and can slide
by `L` cells along `x`. The shaft can slide by `H` cells in both directions across the line. The
number `T i` tells where the tab of plate `i` sits. A tab is `M + 1` cells wide, and every plate has
its tab at another place, so a plate fits only into its own pocket. -/
structure Slots (V : Type) where
  L : Int
  H : Int
  E : Int
  M : Int
  P : V → Int
  T : V → Int
  long : 2 ≤ L
  high : 0 ≤ H
  first : ∀ i, 3 ≤ P i
  last : ∀ i, P i + L + 1 ≤ E
  gaps : ∀ {i j}, i ≠ j → P i + L + 2 ≤ P j ∨ P j + L + 2 ≤ P i
  tab0 : ∀ i, 0 ≤ T i
  tab1 : ∀ i, T i < M
  tab2 : M ≤ 2 * H + 3
  tabs : ∀ {i j}, T i = T j → i = j

section Solids

variable {V : Type} (S : Slots V)

/-- The room inside the walls: a tunnel for the core of the shaft, a wider tunnel for its cams, and a
pocket for every plate. -/
def room : Cells := fun x y z =>
  (0 ≤ x ∧ x ≤ S.E + 2 ∧ -S.H ≤ y ∧ y ≤ S.H ∧ -S.H ≤ z ∧ z ≤ S.H) ∨
  (2 ≤ x ∧ x ≤ S.E ∧ -(2 * S.H + 2) ≤ y ∧ y ≤ 2 * S.H + 2 ∧ -(2 * S.H + 2) ≤ z ∧
    z ≤ 2 * S.H + 2) ∨
  ∃ i, S.P i ≤ x ∧ x ≤ S.P i + S.L ∧
    ((-(2 * S.H + 3) ≤ y ∧ y ≤ 2 * S.H + 3 ∧ -(2 * S.H + 3) ≤ z ∧ z ≤ 2 * S.H + 3) ∨
     (y = 2 * S.H + 4 ∧ S.T i - S.M ≤ z ∧ z ≤ S.T i))

/-- The plate `i` is a closed square frame, one cell thick, with four pins that point inwards and a
tab on one side. -/
def ring (i : V) : Cells := fun x y z =>
  x = S.P i ∧
    ((-(2 * S.H + 3) ≤ y ∧ y ≤ 2 * S.H + 3 ∧ -(2 * S.H + 3) ≤ z ∧ z ≤ 2 * S.H + 3 ∧
        (y = 2 * S.H + 3 ∨ y = -(2 * S.H + 3) ∨ z = 2 * S.H + 3 ∨ z = -(2 * S.H + 3) ∨
         (y = 0 ∧ (S.H + 2 ≤ z ∨ z ≤ -(S.H + 2))) ∨ (z = 0 ∧ (S.H + 2 ≤ y ∨ y ≤ -(S.H + 2))))) ∨
     (y = 2 * S.H + 4 ∧ S.T i - S.M ≤ z ∧ z ≤ S.T i))

/-- The cams of the shaft in the slice that stands `d` cells behind the plane of plate `i`. The slices
for `d = 1` and `d = 1 - L` read the columns, all others read the rows. -/
def cam (R : (V → Bool) → Prop) (c : (V → Bool) → Int) (i : V) (d y z : Int) : Prop :=
  (d ≠ 1 ∧ d ≠ 1 - S.L ∧ -S.H ≤ y ∧ y ≤ 0 ∧
    ((1 ≤ z ∧ z ≤ S.H + 2 ∧ ¬ ∃ w, S.H + 2 - z ≤ w ∧ w ≤ S.H ∧ Open R c S.L i d (-y) w) ∨
     (d ≠ -S.L ∧ ∃ w a b, Gate R c i (-y) w a b ∧ -S.H - 1 - w ≤ z ∧ z ≤ -S.H - 1))) ∨
  ((d = 1 ∨ d = 1 - S.L) ∧ -S.H ≤ z ∧ z ≤ 0 ∧
    ((-(2 * S.H + 2) ≤ y ∧ y ≤ -S.H - 1 ∧
        ¬ ∃ w, 0 ≤ w ∧ w ≤ -S.H - 2 - y ∧ Open R c S.L i d w (-z)) ∨
     (d = 1 - S.L ∧ ∃ w a b, Gate R c i w (-z) a b ∧ 1 ≤ y ∧ y ≤ S.H + 1 - w)))

/-- The shaft is a square bar with cams on its four sides. It is the only part that depends on
`R`. -/
def shaft (R : (V → Bool) → Prop) (c : (V → Bool) → Int) : Cells := fun x y z =>
  (0 ≤ x ∧ x ≤ S.E + 1 ∧ -S.H ≤ y ∧ y ≤ 0 ∧ -S.H ≤ z ∧ z ≤ 0) ∨
  ∃ i d, x = S.P i - d ∧ -S.L ≤ d ∧ d ≤ 1 ∧ cam S R c i d y z

variable {S} {R : (V → Bool) → Prop} {c : (V → Bool) → Int}

theorem Slots.slot (S : Slots V) (i : V) : 2 ≤ S.L ∧ 0 ≤ S.H ∧ 3 ≤ S.P i ∧ S.P i + S.L + 1 ≤ S.E ∧
    0 ≤ S.T i ∧ S.T i < S.M ∧ S.M ≤ 2 * S.H + 3 :=
  ⟨S.long, S.high, S.first i, S.last i, S.tab0 i, S.tab1 i, S.tab2⟩

/-- Every slice around a plate belongs to one plate only. -/
theorem Slots.same (S : Slots V) {i j : V} {d e : Int} (h : S.P i - d = S.P j - e) (d0 : -S.L ≤ d)
    (d1 : d ≤ 1) (e0 : -S.L ≤ e) (e1 : e ≤ 1) : i = j ∧ d = e := by
  obtain rfl : i = j := Classical.byContradiction fun ij => by
    have := S.gaps ij
    omega
  exact ⟨rfl, by omega⟩

theorem room_box {x y z : Int} (h : room S x y z) : 0 ≤ x ∧ x ≤ S.E + 2 ∧ -(2 * S.H + 3) ≤ y ∧
    y ≤ 2 * S.H + 4 ∧ -(2 * S.H + 3) ≤ z ∧ z ≤ 2 * S.H + 3 := by
  have := S.high
  rcases h with h | h | ⟨i, h0, h1, h | h⟩
  · omega
  · omega
  · have := S.slot i
    omega
  · have := S.slot i
    omega

theorem room_tip {x y z : Int} (h : room S x y z) (h2 : x < 2) :
    -S.H ≤ y ∧ y ≤ S.H ∧ -S.H ≤ z ∧ z ≤ S.H := by
  rcases h with h | h | ⟨i, h0, _⟩
  · omega
  · omega
  · have := S.slot i
    omega

theorem room_tab {x y z : Int} (h : room S x y z) (hy : y = 2 * S.H + 4) :
    ∃ j, S.P j ≤ x ∧ x ≤ S.P j + S.L ∧ S.T j - S.M ≤ z ∧ z ≤ S.T j := by
  have := S.high
  rcases h with h | h | ⟨i, h0, h1, h | h⟩
  · omega
  · omega
  · omega
  · exact ⟨i, h0, h1, h.2⟩

/-- From every cell of the room a straight way leads to the middle plane `z = 0`. -/
theorem room_toward {x y z m : Int} (h : room S x y m)
    (t : (m ≤ z ∧ z ≤ 0) ∨ (0 ≤ z ∧ z ≤ m)) : room S x y z := by
  have := S.high
  rcases h with h | h | ⟨i, h0, h1, h | h⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨i, h0, h1, Or.inl (by omega)⟩)
  · have := S.slot i
    exact Or.inr (Or.inr ⟨i, h0, h1, Or.inr (by omega)⟩)

/-- **A plate fits only into its own pocket, and there it can slide by `L` cells.** -/
theorem ring_fits (i : V) (p : Place) :
    Fits (room S) (ring S i) p ↔ p = ⟨p.x, 0, 0⟩ ∧ 0 ≤ p.x ∧ p.x ≤ S.L := by
  obtain ⟨px, py, pz⟩ := p
  have f := S.slot i
  constructor
  · intro fit
    have a := room_box (fit (S.P i) (-(2 * S.H + 3)) 0 ⟨rfl, Or.inl (by omega)⟩)
    have b := fit (S.P i) (2 * S.H + 4) (S.T i) ⟨rfl, Or.inr (by omega)⟩
    have b' := fit (S.P i) (2 * S.H + 4) (S.T i - S.M) ⟨rfl, Or.inr (by omega)⟩
    have d := room_box (fit (S.P i) 0 (2 * S.H + 3) ⟨rfl, Or.inl (by omega)⟩)
    have e := room_box (fit (S.P i) 0 (-(2 * S.H + 3)) ⟨rfl, Or.inl (by omega)⟩)
    have b1 := room_box b
    simp only at a b b' d e b1
    obtain rfl : py = 0 := by omega
    obtain rfl : pz = 0 := by omega
    obtain ⟨j, j0, j1, j2, j3⟩ := room_tab b (by omega)
    obtain ⟨k, k0, k1, k2, k3⟩ := room_tab b' (by omega)
    obtain rfl : j = k := Classical.byContradiction fun jk => by
      have := S.gaps jk
      omega
    obtain rfl : i = j := S.tabs (by omega)
    exact ⟨rfl, by show 0 ≤ px; omega, by show px ≤ S.L; omega⟩
  · rintro ⟨e, h0, h1⟩ x y z ⟨hx, h⟩
    simp only [Place.mk.injEq] at e h0 h1
    obtain ⟨_, rfl, rfl⟩ := e
    refine Or.inr (Or.inr ⟨i, by show S.P i ≤ x + px; omega, by show x + px ≤ _; omega, ?_⟩)
    rcases h with h | h
    · exact Or.inl (by simp only; omega)
    · exact Or.inr (by simp only; omega)

theorem gate_bounds (num : Numbers c) (hH : S.H = 2 * c fun _ => true) {i : V} {Y Z : Int}
    {a b : V → Bool} (g : Gate R c i Y Z a b) : 0 ≤ Z ∧ Z ≤ Y ∧ Y ≤ S.H := by
  have := g.row
  have := g.col
  have := g.drop.le num
  have := num.nonneg b
  have := num.top a
  omega

/-- **The shaft fits exactly in two layers, each with `H + 1` rows and `H + 1` columns.** -/
theorem shaft_fits (num : Numbers c) (hH : S.H = 2 * c fun _ => true) (i0 : V) (p : Place) :
    Fits (room S) (shaft S R c) p ↔
      (p.x = 0 ∨ p.x = 1) ∧ (0 ≤ p.y ∧ p.y ≤ S.H) ∧ 0 ≤ p.z ∧ p.z ≤ S.H := by
  obtain ⟨px, py, pz⟩ := p
  have f := S.slot i0
  constructor
  · intro fit
    have a := fit 0 (-S.H) (-S.H) (Or.inl (by omega))
    have b := fit 0 0 0 (Or.inl (by omega))
    have d := room_box (fit (S.E + 1) 0 0 (Or.inl (by omega)))
    have b' := room_box b
    simp only at a b d b'
    have a1 := room_tip a (by omega)
    have b1 := room_tip b (by omega)
    simp only
    omega
  · rintro ⟨h0, h1, h2⟩ x y z h
    simp only at h0 h1 h2 ⊢
    rcases h with h | ⟨i, d, hx, d0, d1, h⟩
    · exact Or.inl (by omega)
    · have fi := S.slot i
      refine Or.inr (Or.inl ?_)
      rcases h with ⟨_, _, y0, y1, h | ⟨_, w, a, b, g, h⟩⟩ | ⟨_, z0, z1, h | ⟨_, w, a, b, g, h⟩⟩
      · omega
      · have := gate_bounds num hH g
        omega
      · omega
      · have := gate_bounds num hH g
        omega

theorem gate_row (num : Numbers c) {i : V} {Y Z w : Int} {a b a' b' : V → Bool}
    (g : Gate R c i Y w a b) (g' : Gate R c i Y Z a' b') : w = Z := by
  obtain rfl : a = a' := num.inj (by have := g.row; have := g'.row; omega)
  obtain rfl : b = b' := funext fun j => by
    by_cases ji : j = i
    · rw [ji, g.drop.after, g'.drop.after]
    · rw [g.drop.rest j ji, g'.drop.rest j ji]
  rw [g.col, g'.col]

theorem gate_col (num : Numbers c) {i : V} {Y Z w : Int} {a b a' b' : V → Bool}
    (g : Gate R c i w Z a b) (g' : Gate R c i Y Z a' b') : w = Y := by
  obtain rfl : b = b' := num.inj (by have := g.col; have := g'.col; omega)
  obtain rfl : a = a' := funext fun j => by
    by_cases ji : j = i
    · rw [ji, g.drop.before, g'.drop.before]
    · rw [← g.drop.rest j ji, g'.drop.rest j ji]
  rw [g.row, g'.row]

end Solids

end CamShaft
