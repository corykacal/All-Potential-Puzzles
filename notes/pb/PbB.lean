-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PbA

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

/-! ## Printed pieces

From here to the end of this part the kit is arbitrary. It has any number of pieces of any shape.
Some are held and the others are loose. -/

section Prints

open GridMotion (Line Legal Ride Continuous mark snap loose Bond lower lt)
open GridMotion.Line (le le_trans zero shift shift_zero shift_shift shift_mono shift_le whole
  whole_mono whole_shift)

variable {P T : Type} {m r : Int} {skin : P → Int} {piece print : P → Cells} {M : P → Prop}

/-- Every cube of the planned pieces is cut into `m` small cubes per side. The print of a piece stays
inside the enlarged piece. In every large cube it fills everything except for a skin. The skin may
be different for every piece. It is thinner than half a cube, and the skins of two pieces together
are at most `r` small cubes thick. So rounded corners and edges are allowed. -/
def Printed (m r : Int) (piece print : P → Cells) : Prop :=
  ∃ skin : P → Int,
    (∀ p x y z, print p x y z → piece p (x / m) (y / m) (z / m)) ∧
    (∀ p a b c, piece p a b c → ∀ x y z, (m * a + skin p ≤ x ∧ x < m * a + m - skin p) →
      (m * b + skin p ≤ y ∧ y < m * b + m - skin p) →
      (m * c + skin p ≤ z ∧ z < m * c + m - skin p) → print p x y z) ∧
    (∀ p, 2 * skin p < m) ∧ ∀ p q, p ≠ q → skin p + skin q ≤ r

/-- All pieces without their skins. -/
def trims (m : Int) (skin : P → Int) (piece : P → Cells) : P → Cells := fun p =>
  trim m (skin p) (piece p)

/-- Skins that are never negative and thinner than half a cube. Two of them fill at most the gap. -/
def Skins (m r : Int) (skin : P → Int) : Prop :=
  (∀ p, 0 ≤ skin p ∧ 2 * skin p < m) ∧ ∀ p q, p ≠ q → skin p + skin q ≤ r

/-- Trimmed pieces are an example of printed pieces. -/
theorem trims_printed (s : Skins m r skin) : Printed m r piece (trims m skin piece) :=
  ⟨skin, fun p _ _ _ h => trim_inside (s.1 p).1 h,
    fun _ _ _ _ h _ _ _ hx hy hz => trim_filled h hx hy hz, fun p => (s.1 p).2, s.2⟩

/-- Two pieces reach into each other along an axis by at most their two skins. -/
def Snug [Line T] (m : Int) (skin : P → Int) (piece : P → Cells) (a : P → Axis → T) : Prop :=
  ∀ p q c d, p ≠ q → solid piece p c → solid piece q d →
    ∃ v, le (shift (a p v) (m * (c v + 1))) (shift (a q v) (m * d v + (skin p + skin q))) ∨
      le (shift (a q v) (m * (d v + 1))) (shift (a p v) (m * c v + (skin p + skin q)))

theorem Snug.loose [Line T] (gap : ∀ p q, p ≠ q → skin p + skin q ≤ r) {a : P → Axis → T}
    (h : Snug m skin piece a) : Legal (loose m r (solids (solid piece))) a :=
  GridMotion.legal_loose.2 fun p q c d ne hc hd =>
    have g := gap p q ne
    let ⟨v, o⟩ := h p q c d ne hc hd
    ⟨v, o.imp (fun l => le_trans l (shift_le _ (by omega)))
      fun l => le_trans l (shift_le _ (by omega))⟩

/-- If prints do not meet, then the planned pieces reach into each other by at most the skins. -/
theorem filled_snug [Continuum T] (filled : ∀ p a b c, piece p a b c → ∀ x y z,
      (m * a + skin p ≤ x ∧ x < m * a + m - skin p) →
      (m * b + skin p ≤ y ∧ y < m * b + m - skin p) →
      (m * c + skin p ≤ z ∧ z < m * c + m - skin p) → print p x y z)
    (thick : ∀ p, 2 * skin p < m) {a : P → Axis → T} (ok : Legal (solids (solid print)) a) :
    Snug m skin piece a := by
  intro p q c d ne hc hd
  refine Classical.byContradiction fun none => ?_
  have pick := fun v => GridMotion.overlap (s := a p v) (t := a q v) (D := m * c v) (E := m * d v)
    (thick p) (thick q) (Int.le_refl (skin p + skin q))
    (fun h => none ⟨v, Or.inl (by rwa [Int.mul_add, Int.mul_one])⟩)
    (fun h => none ⟨v, Or.inr (by rwa [Int.mul_add, Int.mul_one])⟩)
  obtain ⟨i, hi⟩ := Classical.axiomOfChoice pick
  obtain ⟨j, hj⟩ := Classical.axiomOfChoice hi
  obtain ⟨v, h | h⟩ := GridMotion.legal_solids.1 ok p q i j ne
    (filled p _ _ _ hc _ _ _ (hj .x).1 (hj .y).1 (hj .z).1)
    (filled q _ _ _ hd _ _ _ (hj .x).2.1 (hj .y).2.1 (hj .z).2.1)
  · exact (hj v).2.2.1 h
  · exact (hj v).2.2.2 h

/-- Two small cubes at the distance zero can be replaced by large cubes that reach far enough into
each other. Only large cubes within the skins of the small cubes are used. -/
theorem large_cubes {c d e f : Int} (he : 0 ≤ e) (hf : 0 ≤ f) (room : 2 * (e + f) < m) :
    ∃ i j, (-e ≤ i ∧ i ≤ e) ∧ (-f ≤ j ∧ j ≤ f) ∧
      c + 1 + m * ((d + j) / m) + (e + f) ≤ d + m * ((c + i) / m) + m ∧
      d + 1 + m * ((c + i) / m) + (e + f) ≤ c + m * ((d + j) / m) + m := by
  have pos : 0 < m := by omega
  have hc := cube_spec pos c
  have hd := cube_spec pos d
  have up : ∀ q : Int, m * (q + 1) = m * q + m := fun q => by rw [Int.mul_add, Int.mul_one]
  have down : ∀ q : Int, m * (q - 1) = m * q - m := fun q => by rw [Int.mul_sub, Int.mul_one]
  by_cases far : (c - m * (c / m)) - (d - m * (d / m)) ≥ m - (e + f)
  · by_cases high : m * (c / m) + m ≤ c + e
    · refine ⟨e, 0, by omega, by omega, ?_⟩
      rw [cube_up (q := c / m) ⟨high, by omega⟩, Int.add_zero, up]
      omega
    · refine ⟨0, -f, by omega, by omega, ?_⟩
      rw [cube_down (c := d + -f) (q := d / m) (by omega), Int.add_zero, down]
      omega
  · by_cases far' : (d - m * (d / m)) - (c - m * (c / m)) ≥ m - (e + f)
    · by_cases high : m * (d / m) + m ≤ d + f
      · refine ⟨0, f, by omega, by omega, ?_⟩
        rw [cube_up (q := d / m) ⟨high, by omega⟩, Int.add_zero, up]
        omega
      · refine ⟨-e, 0, by omega, by omega, ?_⟩
        rw [cube_down (c := c + -e) (q := c / m) (by omega), Int.add_zero, down]
        omega
    · refine ⟨0, 0, by omega, by omega, ?_⟩
      rw [Int.add_zero, Int.add_zero]
      omega

/-- **Trimmed pieces do not meet exactly when the planned pieces reach into each other by at most
their skins.** -/
theorem trims_snug [Continuum T] (s : Skins m r skin) (room : 2 * r < m) {a : P → Axis → T} :
    Legal (solids (solid (trims m skin piece))) a ↔ Snug m skin piece a := by
  constructor
  · exact filled_snug (fun _ _ _ _ h _ _ _ hx hy hz => trim_filled h hx hy hz) fun p => (s.1 p).2
  · intro h
    refine GridMotion.legal_solids.2 fun p q c d ne hc hd => ?_
    have low := (s.1 p).1
    have low' := (s.1 q).1
    have gap := s.2 p q ne
    have pick := fun v => large_cubes (m := m) (c := c v) (d := d v) low low' (by omega)
    obtain ⟨i, hi⟩ := Classical.axiomOfChoice pick
    obtain ⟨j, hj⟩ := Classical.axiomOfChoice hi
    obtain ⟨v, l | l⟩ := h p q (fun v => (c v + i v) / m) (fun v => (d v + j v) / m) ne
      (hc _ _ _ (hj .x).1 (hj .y).1 (hj .z).1) (hd _ _ _ (hj .x).2.1 (hj .y).2.1 (hj .z).2.1)
    · refine ⟨v, Or.inl ?_⟩
      rw [GridMotion.shift_le_shift, Int.mul_add, Int.mul_one] at l
      rw [GridMotion.shift_le_shift]
      have := (hj v).2.2.1
      exact le_trans (shift_le _ (by omega)) l
    · refine ⟨v, Or.inr ?_⟩
      rw [GridMotion.shift_le_shift, Int.mul_add, Int.mul_one] at l
      rw [GridMotion.shift_le_shift]
      have := (hj v).2.2.2
      exact le_trans (shift_le _ (by omega)) l

#print axioms trims_snug

end Prints

end PrintedBox
