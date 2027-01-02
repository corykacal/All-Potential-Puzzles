/-!
# One box for every puzzle

WORK IN PROGRESS. Still unproved here: the full theorem `universal_box`.
-/

namespace UniversalBox

/-! ## Solids made of unit cells -/

/-- A set of unit cells of space. -/
abbrev Cells := Int → Int → Int → Prop

/-- Where a part is: how far it has moved from its starting place along the three axes. -/
structure Place where
  x : Int
  y : Int
  z : Int

/-- The part `C` moved to the place `p` stays inside `room`. -/
def Fits (room C : Cells) (p : Place) : Prop :=
  ∀ x y z, C x y z → room (x + p.x) (y + p.y) (z + p.z)

/-- The part `C` at the place `p` and the part `D` at the place `q` share no cell. -/
def Apart (C : Cells) (p : Place) (D : Cells) (q : Place) : Prop :=
  ∀ x y z, C (x - p.x) (y - p.y) (z - p.z) → ¬ D (x - q.x) (y - q.y) (z - q.z)

/-- The two places of a plate, as numbers. -/
def bit (b : Bool) : Int := if b then 1 else 0

theorem bit_cases (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

theorem bit_inj {b c : Bool} (h : bit b = bit c) : b = c := by
  cases b <;> cases c <;> simp_all [bit]

/-! ## The shapes

`n` is the number of plates and `V` the number of docks. Plate `i` lies in the layer `y = 4 i`.
The comb has a tooth for every plate and a pin at its far end. The key is a sheet with a pin for
every plate. -/

/-- The empty space inside the box. Everything else is solid. -/
def room (n V : Int) : Cells := fun x y z =>
  (y % 4 = 0 ∧ 0 ≤ y ∧ y < 4 * n ∧ -4 ≤ x ∧ 2 * x ≤ 4 * V + 6 + y ∧ 0 ≤ z ∧
    4 * z ≤ 4 * V + 12 + 4 * n - y) ∨
  (y % 4 ≠ 0 ∧ -2 ≤ y ∧ y < 4 * n ∧ 0 ≤ x ∧ x ≤ 2 * V - 2 ∧ -1 ≤ z ∧ z ≤ 1) ∨
  (0 ≤ x ∧ x ≤ 2 * V - 2 ∧ -4 ≤ y ∧ y ≤ 4 * n + 4 ∧ z = -1) ∨
  (0 ≤ x ∧ x ≤ 2 * V - 2 ∧ -1 ≤ z ∧ z ≤ V + 2 ∧
    (y = 4 * n + 4 ∨ (y = 4 * n + 5 ∧ x % 2 = 0))) ∨
  (y % 4 ≠ 0 ∧ -1 ≤ y ∧ y < 4 * n ∧ -5 ≤ x ∧ x ≤ -2 ∧ 3 ≤ z ∧ z ≤ V + 2) ∨
  (x = -5 ∧ -1 ≤ y ∧ y ≤ 4 * n + 4 ∧ 3 ≤ z ∧ z ≤ V + 2) ∨
  (-5 ≤ x ∧ x ≤ 2 * V - 1 ∧ 4 * n + 1 ≤ y ∧ y ≤ 4 * n + 4 ∧ 3 ≤ z ∧ z ≤ 2 * V + 2 ∧
    ¬ (x = -2 ∧ z = V + 2 ∧ y ≤ 4 * n + 2))

/-- The holes of a plate. `D v b` says that dock `v` allows this plate at the place `b`. Each
allowed pair gives one hole for the comb and one hole for the key. -/
def Hole (V : Int) (D : Int → Bool → Prop) (x z : Int) : Prop :=
  ∃ v b, 0 ≤ v ∧ v < V ∧ D v b ∧ ((x = 2 * v - bit b ∧ z = 1) ∨ (x = -2 - bit b ∧ z = 3 + v))

/-- Plate `i`, one cell thick. -/
def plate (n V i : Int) (D : Int → Bool → Prop) : Cells := fun x y z =>
  (y = 4 * i ∧ -4 ≤ x ∧ x ≤ 2 * V + 2 + 2 * i ∧ 0 ≤ z ∧ z ≤ V + 3 + n - i) ∧ ¬ Hole V D x z

/-- The comb. It is the same for every puzzle. -/
def comb (n V : Int) : Cells := fun x y z =>
  x = 0 ∧ ((z = -1 ∧ -4 ≤ y ∧ y ≤ 4 * n + 4) ∨
    (y % 4 = 2 ∧ -2 ≤ y ∧ y ≤ 4 * n - 6 ∧ -1 ≤ z ∧ z ≤ 1) ∨
    (y % 4 = 3 ∧ -1 ≤ y ∧ y ≤ 4 * n - 5 ∧ z = 1) ∨
    (y = 4 * n + 4 ∧ -1 ≤ z ∧ z ≤ V + 2) ∨
    (y = 4 * n + 3 ∧ z = V + 2))

/-- The key. Only its slots depend on the puzzle. `good v` says that dock `v` shows only allowed
positions. -/
def key (n V : Int) (good : Int → Prop) : Cells := fun x y z =>
  (x = -5 ∧ z = 3 ∧ 3 ≤ y ∧ y ≤ 4 * n + 4) ∨
  (z = 3 ∧ y % 4 = 3 ∧ 3 ≤ y ∧ y ≤ 4 * n - 1 ∧ -5 ≤ x ∧ x ≤ -2) ∨
  (z = 3 ∧ x = -2 ∧ y % 4 ≠ 0 ∧ 1 ≤ y ∧ y ≤ 4 * n - 1) ∨
  ((-5 ≤ x ∧ x ≤ 2 * V - 1 ∧ 3 ≤ z ∧ z ≤ V + 3 ∧ (y = 4 * n + 3 ∨ y = 4 * n + 4)) ∧
    ¬ (x = -2 ∧ z ≤ V + 2 ∧ good (V + 2 - z)) ∧
    ¬ (y = 4 * n + 4 ∧ z ≤ V + 2 ∧ x % 2 = 0 ∧ 0 ≤ x ∧ x ≤ 2 * V - 2 ∧ good (x / 2)))

/-! ## Where the parts fit -/

theorem room_left {n V x y z : Int} (h : room n V x y z) : -5 ≤ x := by
  rcases h with h | h | h | h | h | h | h <;> omega

/-- Far to the right there is only the space of a plate. -/
theorem room_right {n V x y z : Int} (hV : 1 ≤ V) (h : room n V x y z) (far : 2 * V ≤ x) :
    y % 4 = 0 ∧ 0 ≤ y ∧ y < 4 * n ∧ 2 * x ≤ 4 * V + 6 + y ∧ 0 ≤ z := by
  rcases h with h | h | h | h | h | h | h <;> omega

/-- In the layer of a plate there is the space of the plate, the groove below it and the gap for
the spine of the key. -/
theorem room_layer {n V x y z : Int} (h : room n V x y z) (h4 : y % 4 = 0)
    (h1 : y < 4 * n) (hz : 0 ≤ z) :
    (-4 ≤ x ∧ 4 * z ≤ 4 * V + 12 + 4 * n - y) ∨ (x = -5 ∧ z ≤ V + 2) := by
  rcases h with h | h | h | h | h | h | h <;> omega

/-- A plate fits in exactly two places. -/
theorem plate_fits {n V i : Int} {D : Int → Bool → Prop} (hV : 1 ≤ V) (h0 : 0 ≤ i) (h1 : i < n)
    (p : Place) : Fits (room n V) (plate n V i D) p ↔ (p.x = 0 ∨ p.x = 1) ∧ p.y = 0 ∧ p.z = 0 := by
  obtain ⟨a, b, c⟩ := p
  constructor
  · intro f
    have low : ∀ x, ¬ Hole V D x 0 := by
      rintro x ⟨v, b, _, _, _, h | h⟩ <;> omega
    have side : ∀ z, ¬ Hole V D (-4) z := by
      rintro z ⟨v, b, _, _, _, h | h⟩ <;> rcases bit_cases b with e | e <;> omega
    have f1 := f (-4) (4 * i) 0 ⟨by omega, low _⟩
    have f2 := f (2 * V + 2 + 2 * i) (4 * i) 0 ⟨by omega, low _⟩
    have f3 := f (-4) (4 * i) (V + 3 + n - i) ⟨by omega, side _⟩
    have l := room_left f1
    have r := room_right hV f2 (by simp only at l ⊢; omega)
    have g1 := room_layer f1 r.1 r.2.2.1 r.2.2.2.2
    have g3 := room_layer f3 r.1 r.2.2.1 (by simp only at r ⊢; omega)
    simp only at l r g1 g3 ⊢
    omega
  · rintro ⟨hx, hy, hz⟩ x y z ⟨h, _⟩
    simp only at hx hy hz ⊢
    exact Or.inl (by omega)

theorem room_ends {n V x y z : Int} (hn : 0 ≤ n) (h : room n V x y z) :
    -4 ≤ y ∧ y ≤ 4 * n + 5 ∧ (y ≤ -3 → z = -1 ∧ 0 ≤ x ∧ x ≤ 2 * V - 2) ∧
      (y = 4 * n + 5 → x % 2 = 0) := by
  rcases h with h | h | h | h | h | h | h <;> omega

/-- The comb slides to the right, and at every second place it can dock. -/
theorem comb_fits {n V : Int} (hn : 0 ≤ n) (hV : 1 ≤ V) (p : Place) :
    Fits (room n V) (comb n V) p ↔
      p.z = 0 ∧ 0 ≤ p.x ∧ p.x ≤ 2 * V - 2 ∧ (p.y = 0 ∨ (p.y = 1 ∧ p.x % 2 = 0)) := by
  obtain ⟨a, b, c⟩ := p
  constructor
  · intro f
    have f1 := room_ends hn (f 0 (-4) (-1) ⟨rfl, by omega⟩)
    have f2 := room_ends hn (f 0 (4 * n + 4) (-1) ⟨rfl, by omega⟩)
    simp only at f1 f2 ⊢
    omega
  · rintro ⟨hz, h0, h1, hy⟩ x y z ⟨hx, h⟩
    simp only at hz h0 h1 hy ⊢
    subst hx hz
    rcases h with h | h | h | h | h
    · by_cases e : y + b = 4 * n + 5
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · rcases hy with hy | hy
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rcases hy with hy | hy
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))

theorem room_edge {n V y z : Int} (hV : 1 ≤ V) (h : room n V (2 * V - 1) y z) :
    (y % 4 = 0 ∧ y < 4 * n) ∨ (4 * n + 1 ≤ y ∧ y ≤ 4 * n + 4 ∧ 3 ≤ z ∧ z ≤ 2 * V + 2) := by
  rcases h with h | h | h | h | h | h | h <;> omega

theorem room_pin {n V y : Int} (h0 : 4 * n + 1 ≤ y) (h1 : y ≤ 4 * n + 2) :
    ¬ room n V (-2) y (V + 2) := by
  intro h
  rcases h with h | h | h | h | h | h | h <;> omega

/-- The key slides up and down, and where its slot meets the pin of the box it can be pushed in.
The slots sit at the good docks. -/
theorem key_fits {n V : Int} {good : Int → Prop} (hV : 1 ≤ V) (p : Place) :
    Fits (room n V) (key n V good) p ↔
      p.x = 0 ∧ 0 ≤ p.z ∧ p.z ≤ V - 1 ∧ (p.y = 0 ∨ ((p.y = -1 ∨ p.y = -2) ∧ good p.z)) := by
  obtain ⟨a, b, c⟩ := p
  constructor
  · intro f
    have cell : ∀ x y z, -5 ≤ x ∧ x ≤ 2 * V - 1 ∧ 3 ≤ z ∧ z ≤ V + 3 ∧
        (y = 4 * n + 3 ∨ y = 4 * n + 4) → (x = -5 ∨ x = 2 * V - 1) → key n V good x y z := by
      intro x y z h e
      refine Or.inr (Or.inr (Or.inr ⟨h, ?_, ?_⟩))
      · rintro ⟨h, _⟩; omega
      · rintro ⟨_, _, h, _⟩; omega
    have l := room_left (f (-5) (4 * n + 4) 3 (cell _ _ _ (by omega) (by omega)))
    have f1 := f (2 * V - 1) (4 * n + 4) 3 (cell _ _ _ (by omega) (by omega))
    have f2 := f (2 * V - 1) (4 * n + 3) 3 (cell _ _ _ (by omega) (by omega))
    have f3 := f (2 * V - 1) (4 * n + 3) (V + 3) (cell _ _ _ (by omega) (by omega))
    simp only at l f1 f2 f3 ⊢
    have ha : a = 0 := by
      by_cases far : 1 ≤ a
      · have r1 := room_right hV f1 (by omega)
        have r2 := room_right hV f2 (by omega)
        omega
      · omega
    subst ha
    simp only [Int.add_zero] at f1 f2 f3
    have e1 := room_edge hV f1
    have e2 := room_edge hV f2
    have e3 := room_edge hV f3
    have box : 0 ≤ c ∧ c ≤ V - 1 ∧ -2 ≤ b ∧ b ≤ 0 := by omega
    refine ⟨rfl, box.1, box.2.1, ?_⟩
    by_cases hb : b = 0
    · exact Or.inl hb
    · refine Or.inr ⟨by omega, Classical.byContradiction fun bad => ?_⟩
      have f4 := f (-2) (4 * n + 3) (V + 2 - c) (Or.inr (Or.inr (Or.inr ⟨by omega, by
        rintro ⟨_, _, g⟩
        exact bad (by rwa [show V + 2 - (V + 2 - c) = c by omega] at g), by
        rintro ⟨h, _⟩; omega⟩)))
      simp only [Int.add_zero, show V + 2 - c + c = V + 2 by omega] at f4
      exact room_pin (by omega) (by omega) f4
  · rintro ⟨hx, h0, h1, hy⟩ x y z h
    simp only at hx h0 h1 hy ⊢
    subst hx
    have hb : b = 0 ∨ b = -1 ∨ b = -2 := by
      rcases hy with h | ⟨h | h, _⟩ <;> omega
    rcases h with h | h | h | ⟨h, slot, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · by_cases e : (y + b) % 4 = 0
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      rintro ⟨e1, e2, e3⟩
      rcases hy with hy | ⟨_, g⟩
      · omega
      · exact slot ⟨by omega, by omega, by rwa [show V + 2 - z = c by omega]⟩

/-! ## Where two parts touch -/

/-- Two plates never touch. They lie in different layers. -/
theorem plates_apart {n V i j : Int} {D E : Int → Bool → Prop} (hij : i ≠ j) (a b : Int) :
    Apart (plate n V i D) ⟨a, 0, 0⟩ (plate n V j E) ⟨b, 0, 0⟩ := by
  rintro x y z ⟨h, _⟩ ⟨g, _⟩
  simp only at h g
  omega

/-- While the comb is docked at place `2 w`, a plate must be where dock `w` allows it. -/
theorem plate_comb {n V i w c : Int} {D : Int → Bool → Prop} (h0 : 0 ≤ i) (h1 : i < n)
    (w0 : 0 ≤ w) (w1 : w < V) {h : Int} (hc : c = 0 ∨ (c = 1 ∧ h = 2 * w)) (b : Bool) :
    Apart (plate n V i D) ⟨bit b, 0, 0⟩ (comb n V) ⟨h, c, 0⟩ ↔ (c = 1 → D w b) := by
  have hb := bit_cases b
  constructor
  · intro f e
    subst e
    have eh : h = 2 * w := by omega
    subst eh
    have g := f (2 * w) (4 * i) 1
    simp only [Int.sub_zero, Int.sub_self] at g
    refine Classical.byContradiction fun bad => g ⟨by omega, ?_⟩
      ⟨rfl, Or.inr (Or.inr (Or.inl (by omega)))⟩
    rintro ⟨v, b', _, _, d, e | e⟩
    · have := bit_cases b'
      have ev : v = w := by omega
      subst ev
      exact bad (bit_inj (show bit b' = bit b by omega) ▸ d)
    · omega
  · rintro f x y z ⟨p, hole⟩ ⟨q0, q⟩
    simp only [Int.sub_zero] at p hole q0 q
    have ez : z = 1 ∧ c = 1 := by
      rcases q with q | q | q | q | q <;> omega
    obtain ⟨ez, ec⟩ := ez
    exact hole ⟨w, b, w0, w1, f ec, Or.inl (by omega)⟩

/-- While the key is pushed in at height `s`, a plate must be where dock `s` allows it. -/
theorem plate_key {n V i s k : Int} {D : Int → Bool → Prop} {good : Int → Prop} (h0 : 0 ≤ i)
    (h1 : i < n) (s0 : 0 ≤ s) (s1 : s < V) (hk : k = 0 ∨ k = 1 ∨ k = 2) (b : Bool) :
    Apart (plate n V i D) ⟨bit b, 0, 0⟩ (key n V good) ⟨0, -k, s⟩ ↔ (k ≠ 0 → D s b) := by
  have hb := bit_cases b
  constructor
  · intro f e
    have g := f (-2) (4 * i) (3 + s)
    simp only [Int.sub_zero] at g
    refine Classical.byContradiction fun bad => g ⟨by omega, ?_⟩
      (Or.inr (Or.inr (Or.inl (by omega))))
    rintro ⟨v, b', _, _, d, e | e⟩
    · omega
    · have := bit_cases b'
      have ev : v = s := by omega
      subst ev
      exact bad (bit_inj (show bit b' = bit b by omega) ▸ d)
  · rintro f x y z ⟨p, hole⟩ q
    simp only [Int.sub_zero] at p hole q
    have ez : x = -2 ∧ z = 3 + s ∧ k ≠ 0 := by
      rcases q with q | q | q | ⟨q, _⟩ <;> omega
    obtain ⟨ex, ez, ek⟩ := ez
    exact hole ⟨s, b, s0, s1, f ek, Or.inr (by omega)⟩

/-- The comb and the key cannot both be out. If only one of them is in by one step, the comb
stands at a good dock. -/
theorem comb_key {n V h c s k : Int} {good : Int → Prop} (h0 : 0 ≤ h) (h1 : h ≤ 2 * V - 2)
    (hc : c = 0 ∨ c = 1) (s0 : 0 ≤ s) (s1 : s < V)
    (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    Apart (comb n V) ⟨h, c, 0⟩ (key n V good) ⟨0, -k, s⟩ ↔
      c + k ≠ 0 ∧ (c + k = 1 → h % 2 = 0 ∧ good (h / 2)) := by
  constructor
  · intro f
    have tip : comb n V 0 (4 * n + 3) (V + 2) :=
      ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
    have g := f h (4 * n + 3 + c) (V + 2)
    simp only [Int.sub_zero, Int.sub_self, Int.add_sub_cancel] at g
    have g := g tip
    refine ⟨fun e => g (Or.inr (Or.inr (Or.inr ⟨by omega, by rintro ⟨e, _⟩; omega,
      by rintro ⟨e, _⟩; omega⟩))), fun e => ?_⟩
    refine Classical.byContradiction fun bad => g (Or.inr (Or.inr (Or.inr ⟨by omega, by
      rintro ⟨e, _⟩; omega, ?_⟩)))
    rintro ⟨_, _, e1, _, _, e2⟩
    exact bad ⟨e1, e2⟩
  · rintro ⟨e0, e1⟩ x y z ⟨q0, q⟩ r
    simp only [Int.sub_zero] at q0 q r
    have ex : x = h := by omega
    subst ex
    have sheet : (y + k = 4 * n + 3 ∨ y + k = 4 * n + 4) ∧ 3 ≤ z ∧
        ¬ (y + k = 4 * n + 4 ∧ z - s ≤ V + 2 ∧ x % 2 = 0 ∧ 0 ≤ x ∧ x ≤ 2 * V - 2 ∧
          good (x / 2)) := by
      rcases r with r | r | r | ⟨r, _, r'⟩
      · omega
      · omega
      · omega
      · rw [show y - -k = y + k by omega] at r r'
        exact ⟨r.2.2.2.2, by omega, r'⟩
    obtain ⟨l, z3, slot⟩ := sheet
    have pin : y = 4 * n + 3 + c ∧ z = V + 2 ∧ c + k = 1 := by
      rcases q with q | q | q | q | q <;> omega
    obtain ⟨ey, ez, ck⟩ := pin
    exact slot ⟨by omega, by omega, (e1 ck).1, h0, h1, (e1 ck).2⟩

end UniversalBox
