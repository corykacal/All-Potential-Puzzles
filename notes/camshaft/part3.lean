-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ## Every allowed move can be played -/

/-- Where the plates stand when the box shows `x`. -/
def ends (L : Int) (x : V → Bool) : V → Int := fun i => if x i then L else 0

theorem ends_out {L : Int} {x : V → Bool} {i : V} (e : x i = false) : ends L x i = 0 := by
  simp [ends, e]

theorem ends_in {L : Int} {x : V → Bool} {i : V} (e : x i = true) : ends L x i = L := by
  simp [ends, e]

theorem ends_reads (hL : 2 ≤ L) (x : V → Bool) (j : V) : Reads L x (ends L x) j := by
  constructor
  · intro e
    cases q : x j
    · rfl
    · rw [ends_in q] at e
      omega
  · intro e
    cases q : x j
    · rw [ends_out q] at e
      omega
    · rfl

/-- The plates at their ends show only one position. -/
theorem ends_only (r : Reads L y (ends L x) i) : y i = x i := by
  cases q : x i
  · exact r.1 (ends_out q)
  · exact r.2 (ends_in q)

theorem Numbers.nonneg (num : Numbers c) (x : V → Bool) : 0 ≤ c x := by
  have := num.mono (x := fun _ => false) (y := x) fun i h => by cases h
  have := num.zero
  omega

theorem Numbers.top (num : Numbers c) (x : V → Bool) : c x ≤ c (fun _ => true) :=
  num.mono fun _ _ => rfl

theorem Drop.le (d : Drop i x y) (num : Numbers c) : c y ≤ c x := by
  refine num.mono fun j yj => ?_
  by_cases ji : j = i
  · rw [ji]
    exact d.before
  · rw [← d.rest j ji]
    exact yj

/-- In layer 0 the shaft can slide along the row of `x`. -/
theorem stand_row (num : Numbers c) (hL : 2 ≤ L) (r : R x) {Z : Int} (z0 : 0 ≤ Z)
    (z1 : Z ≤ 2 * c x) : Stand R c L (ends L x) ⟨0, 2 * c x, Z⟩ where
  between i := by
    cases q : x i
    · rw [ends_out q]
      omega
    · rw [ends_in q]
      omega
  layer := Or.inl rfl
  low := ⟨by show 0 ≤ 2 * c x; omega, z0⟩
  high := by
    have := num.top x
    exact ⟨by show 2 * c x ≤ _; omega, by show Z ≤ _; omega⟩
  cams i := by
    refine ⟨z1, ?_⟩
    show (0 - ends L x i = 0 ∧ _) ∨ _
    cases q : x i
    · exact Or.inl ⟨by rw [ends_out q]; omega, x, r, rfl, q⟩
    · exact Or.inr (Or.inl ⟨by show 0 - ends L x i = -L; rw [ends_in q]; omega, x, r, rfl, q⟩)

/-- In layer 1 the shaft can slide along the column of `y`. -/
theorem stand_col (num : Numbers c) (hL : 2 ≤ L) (r : R y) {Y : Int} (y0 : 2 * c y ≤ Y)
    (y1 : Y ≤ 2 * c (fun _ => true)) : Stand R c L (ends L y) ⟨1, Y, 2 * c y⟩ where
  between i := by
    cases q : y i
    · rw [ends_out q]
      omega
    · rw [ends_in q]
      omega
  layer := Or.inr rfl
  low := by
    have := num.nonneg y
    exact ⟨by show 0 ≤ Y; omega, by show 0 ≤ 2 * c y; omega⟩
  high := ⟨y1, by show 2 * c y ≤ _; omega⟩
  cams i := by
    refine ⟨y0, Or.inr (Or.inr ?_)⟩
    cases q : y i
    · exact Or.inl ⟨by show 1 - ends L y i = 1; rw [ends_out q]; omega, y, r, rfl, q⟩
    · exact Or.inr (Or.inl ⟨by show 1 - ends L y i = 1 - L; rw [ends_in q], y, r, rfl, q⟩)

/-- At a gate the plate `i` can stand anywhere between its two ends. -/
theorem stand_gate (num : Numbers c) (hL : 2 ≤ L) (rx : R x) (ry : R y) (d : Drop i x y)
    (others : ∀ j, j ≠ i → s j = ends L x j) (t0 : 0 ≤ s i) (t1 : s i ≤ L) :
    Stand R c L s ⟨0, 2 * c x, 2 * c y⟩ := by
  have le := d.le num
  have n0 := num.nonneg y
  have row := stand_row num hL rx (Z := 2 * c y) (by omega) (by omega)
  refine ⟨fun j => ?_, row.layer, row.low, row.high, fun j => ?_⟩
  · by_cases ji : j = i
    · rw [ji]
      exact ⟨t0, t1⟩
    · rw [others j ji]
      exact row.between j
  · by_cases ji : j = i
    · subst ji
      refine ⟨by show 2 * c y ≤ 2 * c x; omega, ?_⟩
      by_cases full : s j = L
      · exact Or.inr (Or.inl ⟨by show 0 - s j = -L; omega, x, rx, rfl, d.before⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by show -L < 0 - s j; omega, by show 0 - s j < 1; omega, x, y, rx, ry, rfl, rfl, d⟩)))
    · have := row.cams j
      rw [← others j ji] at this
      exact this

/-- A box whose plates all stand at their ends shows an allowed position. -/
theorem Stand.full (st : Stand R c L (ends L m) h) (num : Numbers c) (hL : 2 ≤ L) (i0 : V) :
    Knows R c L m (ends L m) h := by
  by_cases g : ∃ i x y, Gate R c i h.y h.z x y
  · obtain ⟨i, x, y, g⟩ := g
    have others : ∀ j, j ≠ i → x j = m j := fun j ji => ends_only (g.reads num hL st ji)
    have new : m = x ∨ m = y := by
      cases q : m i
      · refine Or.inr (funext fun j => ?_)
        by_cases ji : j = i
        · rw [ji, q, g.drop.after]
        · rw [g.drop.rest j ji, others j ji]
      · refine Or.inl (funext fun j => ?_)
        by_cases ji : j = i
        · rw [ji, q, g.drop.before]
        · rw [others j ji]
    refine ⟨?_, Or.inr (Or.inr ⟨i, x, y, g, new⟩), ends_reads hL m⟩
    rcases new with rfl | rfl
    · exact g.big
    · exact g.small
  · rcases st.layer with h0 | h1
    · obtain ⟨x, r, e⟩ := st.row num hL i0 h0
      obtain rfl : x = m := funext fun j => ends_only (st.row_reads num hL g h0 e j)
      exact ⟨r, Or.inl ⟨h0, e⟩, ends_reads hL x⟩
    · obtain ⟨y, r, e⟩ := st.col num hL i0 h1
      obtain rfl : y = m := funext fun j => ends_only (st.col_reads num hL g h1 e j)
      exact ⟨r, Or.inr (Or.inl ⟨h1, e⟩), ends_reads hL y⟩

/-- The places that the shaft can take while the box shows `m`. -/
def Shafts (R : (V → Bool) → Prop) (c : (V → Bool) → Int) (L : Int) (m : V → Bool) : Cells :=
  fun x y z => Stand R c L (ends L m) ⟨x, y, z⟩

/-- **The shaft finds home.** While the box shows `m`, the shaft alone can slide to the crossing of
the row and the column of `m`. -/
theorem Stand.home (st : Stand R c L (ends L m) h) (num : Numbers c) (hL : 2 ≤ L) (i0 : V) :
    Path (Shafts R c L m) h ⟨0, 2 * c m, 2 * c m⟩ := by
  have k := st.full num hL i0
  have n0 := num.nonneg m
  have n1 := num.top m
  have rows : ∀ Z, 0 ≤ Z → Z ≤ 2 * c m →
      Path (Shafts R c L m) ⟨0, 2 * c m, Z⟩ ⟨0, 2 * c m, 2 * c m⟩ := fun Z z0 z1 =>
    .alongZ fun t ht => stand_row num hL k.allowed (by omega) (by omega)
  have cols : ∀ Y, 2 * c m ≤ Y → Y ≤ 2 * c (fun _ => true) →
      Path (Shafts R c L m) ⟨1, Y, 2 * c m⟩ ⟨0, 2 * c m, 2 * c m⟩ := fun Y y0 y1 => by
    refine (Path.alongY (b := 2 * c m) fun t ht =>
      stand_col num hL k.allowed (by omega) (by omega)).trans (.alongX fun t ht => ?_)
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · exact stand_row num hL k.allowed (by omega) (by omega)
    · exact stand_col num hL k.allowed (by omega) (by omega)
  have turn : ∀ {X X' Y Z : Int}, (X = 0 ∨ X = 1) → (X' = 0 ∨ X' = 1) →
      Shafts R c L m X Y Z → Shafts R c L m X' Y Z → Path (Shafts R c L m) ⟨X, Y, Z⟩ ⟨X', Y, Z⟩ :=
    fun {X X' Y Z} h0 h1 a b => .alongX fun t ht => by
      have : t = X ∨ t = X' := by omega
      rcases this with rfl | rfl
      · exact a
      · exact b
  obtain ⟨X, Y, Z⟩ := h
  have low := st.low
  have high := st.high
  have below := (st.cams i0).1
  have layer := st.layer
  simp only at low high below layer
  rcases k.place with ⟨e0, e⟩ | ⟨e1, e⟩ | ⟨i, x, y, g, o⟩
  · simp only at e0 e
    subst e0 e
    exact rows Z low.2 below
  · simp only at e1 e
    subst e1 e
    exact cols Y below high.1
  · have row := g.row
    have col := g.col
    have le := g.drop.le num
    have y0 := num.nonneg y
    have x1 := num.top x
    simp only at row col
    subst row col
    rcases o with rfl | rfl
    · exact (turn layer (.inl rfl) st (stand_row num hL g.big (by omega) (by omega))).trans
        (rows _ (by omega) (by omega))
    · exact (turn layer (.inr rfl) st (stand_col num hL g.small (by omega) (by omega))).trans
        (cols _ (by omega) (by omega))

end Cams

end CamShaft

#print axioms CamShaft.Stand.next
#print axioms CamShaft.Stand.home
