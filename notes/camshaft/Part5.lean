-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import Part4

namespace CamShaft

open UniversalBox (Cells Place Fits Apart Legal Slide OneMove Route Face Path OnePiece one_piece Walls
  Layer Clear Steps Spread)

section Solids

variable {V : Type} {S : Slots V} {R : (V → Bool) → Prop} {c : (V → Bool) → Int}

/-- A cell of a plate that is not on its rim and not on its tab lies on a pin. -/
theorem ring_pin {i : V} {x y z : Int} (h : ring S i x y z) (y0 : -(2 * S.H + 3) < y)
    (y1 : y < 2 * S.H + 3) (z0 : -(2 * S.H + 3) < z) (z1 : z < 2 * S.H + 3) :
    (y = 0 ∧ (S.H + 2 ≤ z ∨ z ≤ -(S.H + 2))) ∨ (z = 0 ∧ (S.H + 2 ≤ y ∨ y ≤ -(S.H + 2))) := by
  have := h.2
  omega

/-- The bar and the cams of the shaft stay inside the rims. -/
theorem shaft_slice (num : Numbers c) (hH : S.H = 2 * c fun _ => true) {i : V} {d y z : Int}
    (d0 : -S.L ≤ d) (d1 : d ≤ 1) (h : shaft S R c (S.P i - d) y z) :
    (-S.H ≤ y ∧ y ≤ 0 ∧ -S.H ≤ z ∧ z ≤ 0) ∨ cam S R c i d y z := by
  rcases h with h | ⟨j, e, hx, e0, e1, h⟩
  · exact Or.inl h.2.2
  · obtain ⟨rfl, rfl⟩ := S.same hx d0 d1 e0 e1
    exact Or.inr h

/-- **The contact of a plate and the shaft.** The shaft stands `X - s` cells ahead of the plate, in
row `Y - u` and in column `Z - v`. They share no cell exactly when the table `Open` allows it. -/
theorem ring_shaft (num : Numbers c) (hH : S.H = 2 * c fun _ => true) (i : V)
    {s u v X Y Z : Int} (d0 : -S.L ≤ X - s) (d1 : X - s ≤ 1) (y0 : 0 ≤ Y - u) (y1 : Y - u ≤ S.H)
    (z0 : 0 ≤ Z - v) (z1 : Z - v ≤ S.H) :
    Apart (ring S i) ⟨s, u, v⟩ (shaft S R c) ⟨X, Y, Z⟩ ↔
      Open R c S.L i (X - s) (Y - u) (Z - v) := by
  have f := S.slot i
  constructor
  · intro ap
    have at_ : ∀ y z, ring S i (S.P i) y z → ¬ cam S R c i (X - s) (y + u - Y) (z + v - Z) := by
      intro y z h k
      refine ap (S.P i + s) (y + u) (z + v) ?_ (Or.inr ⟨i, X - s, by simp only; omega, d0, d1, k⟩)
      have e1 : S.P i + s - s = S.P i := by omega
      have e2 : y + u - u = y := by omega
      have e3 : z + v - v = z := by omega
      simp only [e1, e2, e3]
      exact h
    by_cases col : X - s = 1 ∨ X - s = 1 - S.L
    · have left := at_ (-(S.H + 2)) 0 ⟨rfl, Or.inl (by omega)⟩
      have right := at_ (S.H + 2) 0 ⟨rfl, Or.inl (by omega)⟩
      have ez : -(0 + v - Z) = Z - v := by omega
      have : ∃ w, 0 ≤ w ∧ w ≤ Y - u ∧ Open R c S.L i (X - s) w (Z - v) := by
        refine Classical.byContradiction fun no => left (Or.inr ⟨col, by omega, by omega,
          Or.inl ⟨by omega, by omega, fun ⟨w, w0, w1, o⟩ => no ⟨w, w0, by omega, ?_⟩⟩⟩)
        rwa [ez] at o
      obtain ⟨w, w0, w1, below, o⟩ := this
      rcases o with ⟨d, _⟩ | ⟨d, _⟩ | o | o | ⟨_, d2, a, b, g⟩
      · omega
      · omega
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl o))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl o)))⟩
      · by_cases e : w = Y - u
        · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, d2, a, b, e ▸ g⟩)))⟩
        · refine absurd (Or.inr ⟨col, by omega, by omega, Or.inr ⟨by omega, w, a, b, ?_, by omega,
            by omega⟩⟩) right
          rw [ez]
          exact g
    · have top := at_ 0 (S.H + 2) ⟨rfl, Or.inl (by omega)⟩
      have bot := at_ 0 (-(S.H + 2)) ⟨rfl, Or.inl (by omega)⟩
      have ey : -(0 + u - Y) = Y - u := by omega
      have : ∃ w, Z - v ≤ w ∧ w ≤ S.H ∧ Open R c S.L i (X - s) (Y - u) w := by
        refine Classical.byContradiction fun no => top (Or.inl ⟨by omega, by omega, by omega,
          by omega, Or.inl ⟨by omega, by omega, fun ⟨w, w0, w1, o⟩ => no ⟨w, by omega, w1, ?_⟩⟩⟩)
        rwa [ey] at o
      obtain ⟨w, w0, w1, below, o⟩ := this
      rcases o with o | o | ⟨d, _⟩ | ⟨d, _⟩ | ⟨d2, d3, a, b, g⟩
      · exact ⟨by omega, Or.inl o⟩
      · exact ⟨by omega, Or.inr (Or.inl o)⟩
      · omega
      · omega
      · by_cases e : w = Z - v
        · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨d2, d3, a, b, e ▸ g⟩)))⟩
        · refine absurd (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inr ⟨by omega, w, a, b,
            ?_, by omega, by omega⟩⟩) bot
          rw [ey]
          exact g
  · rintro ⟨below, o⟩ x y z cr cs
    have hx := cr.1
    simp only at cr cs hx
    have ex : x - X = S.P i - (X - s) := by omega
    rw [ex] at cs
    rcases shaft_slice num hH d0 d1 cs with h | h
    · have := cr.2
      omega
    · rcases h with ⟨n1, n2, k0, k1, ⟨k2, k3, no⟩ | ⟨n3, w, a, b, g, k2, k3⟩⟩ |
        ⟨col, k0, k1, ⟨k2, k3, no⟩ | ⟨n3, w, a, b, g, k2, k3⟩⟩
      · have pin := ring_pin cr (by omega) (by omega) (by omega) (by omega)
        have ey : -(y - Y) = Y - u := by omega
        refine no ⟨Z - v, by omega, z1, ?_⟩
        rw [ey]
        exact ⟨below, o⟩
      · have gb := gate_bounds num hH g
        have pin := ring_pin cr (by omega) (by omega) (by omega) (by omega)
        have ey : -(y - Y) = Y - u := by omega
        rw [ey] at g
        rcases o with ⟨_, x', _, e, q⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, _, a', b', g'⟩
        · obtain rfl : x' = a := num.inj (by have := g.row; omega)
          rw [g.drop.before] at q
          cases q
        · omega
        · omega
        · omega
        · have := gate_row num g g'
          omega
      · have pin := ring_pin cr (by omega) (by omega) (by omega) (by omega)
        have ez : -(z - Z) = Z - v := by omega
        refine no ⟨Y - u, y0, by omega, ?_⟩
        rw [ez]
        exact ⟨below, o⟩
      · have gb := gate_bounds num hH g
        have pin := ring_pin cr (by omega) (by omega) (by omega) (by omega)
        have ez : -(z - Z) = Z - v := by omega
        rw [ez] at g
        rcases o with ⟨d, _⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, y', _, e, q⟩ | ⟨_, _, a', b', g'⟩
        · omega
        · omega
        · omega
        · obtain rfl : y' = b := num.inj (by have := g.col; omega)
          rw [g.drop.after] at q
          cases q
        · have := gate_col num g g'
          omega

/-- Two plates never touch, because they stay in different planes. -/
theorem rings_apart {i j : V} (ij : i ≠ j) {s t u v u' v' : Int} (s0 : -1 ≤ s) (s1 : s ≤ S.L)
    (t0 : -1 ≤ t) (t1 : t ≤ S.L) : Apart (ring S i) ⟨s, u, v⟩ (ring S j) ⟨t, u', v'⟩ := by
  intro x y z h k
  have := S.gaps ij
  have a := h.1
  have b := k.1
  simp only at a b
  omega

/-! ## The arrangements of the parts -/

/-- The loose parts of the box. -/
inductive Part (V : Type) where
  | plate (i : V)
  | shaft

/-- The solid of every part. -/
def shape (S : Slots V) (R : (V → Bool) → Prop) (c : (V → Bool) → Int) : Part V → Cells
  | .plate i => ring S i
  | .shaft => shaft S R c

/-- The plates are pushed in by `s` cells and the shaft stands at `h`. -/
def arr (s : V → Int) (h : Place) : Part V → Place
  | .plate i => ⟨s i, 0, 0⟩
  | .shaft => h

/-- **The solids obey the cams.** The parts fit into the walls without sharing a cell exactly when
the plates stand in their pockets and the cams allow the place of the shaft. -/
theorem legal_iff (num : Numbers c) (hH : S.H = 2 * c fun _ => true) (i0 : V)
    (a : Part V → Place) :
    Legal (room S) (shape S R c) a ↔ ∃ s h, a = arr s h ∧ Stand R c S.L s h := by
  constructor
  · rintro ⟨fit, ap⟩
    have rf := fun i => (ring_fits (S := S) i (a (.plate i))).1 (fit (.plate i))
    have sf := (shaft_fits num hH i0 (a .shaft)).1 (fit .shaft)
    have e : a = arr (fun i => (a (.plate i)).x) (a .shaft) := by
      funext p
      cases p with
      | plate i => exact (rf i).1
      | shaft => rfl
    refine ⟨_, _, e, fun i => (rf i).2, sf.1, ⟨sf.2.1.1, sf.2.2.1⟩,
      ⟨hH ▸ sf.2.1.2, hH ▸ sf.2.2.2⟩, fun i => ?_⟩
    have h := ap (.plate i) .shaft (by simp)
    have r := rf i
    rw [r.1] at h
    have l := sf.1
    have := (ring_shaft (R := R) num hH i (s := (a (.plate i)).x) (u := 0) (v := 0)
      (X := (a .shaft).x) (Y := (a .shaft).y) (Z := (a .shaft).z) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).1 h
    simpa only [Int.sub_zero] using this
  · rintro ⟨s, h, rfl, st⟩
    have hi := st.high
    have lo := st.low
    have la := st.layer
    rw [← hH] at hi
    have con : ∀ i, Apart (ring S i) ⟨s i, 0, 0⟩ (shaft S R c) h := fun i => by
      have b := st.between i
      refine (ring_shaft num hH i (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).2 ?_
      simpa only [Int.sub_zero] using st.cams i
    refine ⟨fun p => ?_, fun p q pq => ?_⟩
    · cases p with
      | plate i => exact (ring_fits i _).2 ⟨rfl, st.between i⟩
      | shaft => exact (shaft_fits num hH i0 h).2 ⟨la, ⟨lo.1, hi.1⟩, lo.2, hi.2⟩
    · cases p with
      | plate i =>
        cases q with
        | plate j =>
          have b := st.between i
          have b' := st.between j
          exact rings_apart (fun e => pq (by rw [e])) (by omega) (by omega) (by omega) (by omega)
        | shaft => exact con i
      | shaft =>
        cases q with
        | plate j => exact (con j).symm
        | shaft => exact absurd rfl pq

end Solids

end CamShaft
