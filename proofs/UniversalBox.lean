/-!
# One box for every puzzle

Take a closed box with `n` flat plates. Every plate slides between two places. The plates are the
pieces that the player sees. Two more parts lie loose inside the box, a comb and a key. The box,
the plates and the comb never change. Only the key is exchanged.

The theorem `universal_box` says that this one kit makes every puzzle with `n` pieces that have
two places each. Name any set `R` of allowed positions. Then there is a key for it. The box with
this key shows exactly the positions in `R`. For every number `k`, the player can get from one
position to another with exactly `k` plate moves when the puzzle `R` has a route with `k` moves,
and only then. Moves of the comb and the key are free and are not counted.

All parts are solids made of unit cubes. Every part is one connected piece, and so are the walls of
the box. Two parts never share a cell, and no part leaves the room inside the box. A move slides one
part by one cell along one axis. Parts do not turn.

The box can be built. Two flat cuts divide its walls into three layers, a base, a ring and a lid. Put
the three layers and the loose parts on a table, as far apart as you like. Then single slides put
them together to the closed box, with any position of `R` showing.

## How it works

A dock is a pair of positions that are equal or one move apart. Every plate has one hole for the
comb and one hole for the key at each dock that allows its place. So the comb can enter dock `v`
when the plates show one of the two positions of dock `v`, and only then. The same is true of the
key.

The comb and the key get in each other's way. The comb can only leave the plates while the key is
pushed in, and the key can only come out while the comb is in. So one of them always holds the
plates, and the plates always show a position of some dock. While one part holds the plates, the
other one travels to any other dock that shows the same position. When both are in docks that show
the same two positions, one plate is free to slide from one position to the other.

The key has two slots for every dock that shows only positions in `R`. Without the first slot the
key cannot enter the dock. Without the second slot the comb cannot be the only part that holds
the plates there. These slots are the only thing that depends on `R`.

## The steps of the proof

* `legal_iff`: the parts fit together exactly in the arrangements that the text above describes.
* `same_puzzle`: playing the box is playing the puzzle, for every list of docks.
* `docks`: there is a finite list with all the docks.
* `plate_piece`, `comb_piece` and `key_piece`: every part is one piece.
* `walls_piece`: the walls of the box are one piece. From every cell of the walls except a short stop
  a straight way out of the block is free (`way_out`).
* `base_piece`, `ring_piece` and `lid_piece`: every layer of the walls is one piece.
* `comes_apart`: the solids leave the box straight upwards in the order lid, key, plates, ring and
  comb. The comb has to let go of the plates before they can leave, and it goes back into its
  dock before the ring leaves.
* `box_opens`: the box can be put together with any legal position inside.

The list has `2 ^ n * (n + 1)` docks. A list that names each move once has `2 ^ n + n * 2 ^ (n - 1)`
docks and works as well. No kit of this kind stays small. There are `2 ^ (2 ^ n)` sets of
positions and each of them needs its own key, so the room must have at least `2 ^ n` cells.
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

/-! ## Puzzles -/

/-- One piece changes its place and the others stay. -/
def OneMove {I : Type} (x y : I → Bool) : Prop :=
  ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A solution of the puzzle `R` with exactly `k` moves. Every position on the way is allowed. -/
inductive Route {I : Type} (R : (I → Bool) → Prop) (x : I → Bool) : Nat → (I → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k y z} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z

theorem Route.finish {I : Type} {R : (I → Bool) → Prop} {x y : I → Bool} {k : Nat}
    (r : Route R x k y) : R y := by
  cases r <;> assumption

/-! ## The machine -/

/-- The loose parts: `n` plates, the comb and the key. -/
inductive Part (n : Nat) where
  | plate (i : Fin n)
  | comb
  | key

/-- All parts are inside the room and no two of them share a cell. -/
def Legal {P : Type} (room : Cells) (shape : P → Cells) (a : P → Place) : Prop :=
  (∀ p, Fits room (shape p) (a p)) ∧ ∀ p q, p ≠ q → Apart (shape p) (a p) (shape q) (a q)

/-- One step. Any group of parts moves together by one cell along one axis and the others stay. -/
def Slide {P : Type} (a b : P → Place) : Prop :=
  ∃ dx dy dz : Int, dx.natAbs + dy.natAbs + dz.natAbs = 1 ∧
    ∀ p, b p = a p ∨ b p = ⟨(a p).x + dx, (a p).y + dy, (a p).z + dz⟩

/-- A play with exactly `k` visible steps. A step is visible when a plate changes its place. The
comb and the key are hidden inside the box, and their steps are not counted. -/
inductive Play {n : Nat} (room : Cells) (shape : Part n → Cells) (a : Part n → Place) :
    Nat → (Part n → Place) → Prop
  | stay : Legal room shape a → Play room shape a 0 a
  | hidden {k b c} : Play room shape a k b → Slide b c → Legal room shape c →
      (∀ i, c (.plate i) = b (.plate i)) → Play room shape a k c
  | visible {k b c} : Play room shape a k b → Slide b c → Legal room shape c →
      (∃ i, c (.plate i) ≠ b (.plate i)) → Play room shape a (k + 1) c

theorem Play.trans {n : Nat} {room : Cells} {shape : Part n → Cells} {a b c : Part n → Place}
    {k l : Nat} (p : Play room shape a k b) (q : Play room shape b l c) :
    Play room shape a (k + l) c := by
  induction q with
  | stay _ => exact p
  | hidden _ s ok same ih => exact .hidden ih s ok same
  | visible _ s ok new ih => exact .visible ih s ok new

/-- The shapes of the parts. -/
def shape {n : Nat} (V : Int) (D : Int → Fin n → Bool → Prop) (good : Int → Prop) :
    Part n → Cells
  | .plate i => plate n V i.val fun v => D v i
  | .comb => comb n V
  | .key => key n V good

/-- A state of the machine in numbers. -/
structure State (n : Nat) where
  /-- the places of the plates -/
  x : Fin n → Bool
  /-- how far the comb has gone along its groove -/
  h : Int
  /-- `1` when the comb is docked and `0` when it is free -/
  c : Int
  /-- the height of the key -/
  s : Int
  /-- how far the key is pushed in -/
  k : Int

/-- The places of all parts in a state. -/
def arr {n : Nat} (t : State n) : Part n → Place
  | .plate i => ⟨bit (t.x i), 0, 0⟩
  | .comb => ⟨t.h, t.c, 0⟩
  | .key => ⟨0, -t.k, t.s⟩

/-- The states in which all parts fit together. -/
structure Ok {n : Nat} (V : Int) (D : Int → Fin n → Bool → Prop) (good : Int → Prop)
    (t : State n) : Prop where
  h0 : 0 ≤ t.h
  h1 : t.h ≤ 2 * V - 2
  c01 : t.c = 0 ∨ t.c = 1
  s0 : 0 ≤ t.s
  s1 : t.s < V
  k012 : t.k = 0 ∨ t.k = 1 ∨ t.k = 2
  docked : t.c = 1 → t.h % 2 = 0 ∧ ∀ i, D (t.h / 2) i (t.x i)
  pushed : t.k ≠ 0 → good t.s ∧ ∀ i, D t.s i (t.x i)
  held : t.c + t.k ≠ 0 ∧ (t.c + t.k = 1 → t.h % 2 = 0 ∧ good (t.h / 2))

theorem Apart.symm {C E : Cells} {p q : Place} (h : Apart C p E q) : Apart E q C p :=
  fun x y z e c => h x y z c e

/-- The arrangements in which everything fits are exactly the states above. -/
theorem legal_iff {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} {good : Int → Prop}
    (hV : 1 ≤ V) (a : Part n → Place) :
    Legal (room n V) (shape V D good) a ↔ ∃ t, Ok V D good t ∧ a = arr t := by
  have hi : ∀ i : Fin n, (0 : Int) ≤ i.val ∧ (i.val : Int) < n := fun i => by
    have := i.isLt
    omega
  constructor
  · rintro ⟨fits, apart⟩
    have fp := fun i : Fin n => (plate_fits hV (hi i).1 (hi i).2 _).1 (fits (.plate i))
    have fc := (comb_fits (by omega) hV _).1 (fits .comb)
    have fk := (key_fits hV _).1 (fits .key)
    let t : State n := ⟨fun i => decide ((a (.plate i)).x = 1), (a .comb).x, (a .comb).y,
      (a .key).z, -(a .key).y⟩
    have same : a = arr t := by
      funext p
      cases p with
      | plate i =>
        have := fp i
        show a (.plate i) = ⟨bit (decide ((a (.plate i)).x = 1)), 0, 0⟩
        rcases h : a (.plate i) with ⟨u, v, w⟩
        rw [h] at this
        simp only at this ⊢
        obtain ⟨e, rfl, rfl⟩ := this
        rcases e with rfl | rfl <;> rfl
      | comb =>
        show a .comb = ⟨(a .comb).x, (a .comb).y, 0⟩
        rw [← fc.1]
      | key =>
        show a .key = ⟨0, - -(a .key).y, (a .key).z⟩
        rw [Int.neg_neg, ← fk.1]
    have c01 : t.c = 0 ∨ t.c = 1 := by
      show (a .comb).y = 0 ∨ (a .comb).y = 1
      omega
    have even : t.c = 1 → t.h = 2 * (t.h / 2) := by
      show (a .comb).y = 1 → (a .comb).x = 2 * ((a .comb).x / 2)
      omega
    have k012 : t.k = 0 ∨ t.k = 1 ∨ t.k = 2 := by
      show -(a .key).y = 0 ∨ -(a .key).y = 1 ∨ -(a .key).y = 2
      omega
    have s0 : 0 ≤ t.s := fk.2.1
    have s1 : t.s < V := by
      show (a .key).z < V
      omega
    have h0 : 0 ≤ t.h := fc.2.1
    have h1 : t.h ≤ 2 * V - 2 := fc.2.2.1
    refine ⟨t, ⟨h0, h1, c01, s0, s1, k012, fun e => ⟨by have := even e; omega, fun i => ?_⟩,
      fun e => ⟨?_, fun i => ?_⟩, ?_⟩, same⟩
    · have := apart (.plate i) .comb (by simp)
      rw [same] at this
      exact (plate_comb (hi i).1 (hi i).2 (by omega) (by omega)
        (c01.imp id fun e => ⟨e, even e⟩) _).1 this e
    · rcases fk.2.2.2 with h | h
      · exact absurd (show -(a .key).y = 0 by omega) e
      · exact h.2
    · have := apart (.plate i) .key (by simp)
      rw [same] at this
      exact (plate_key (hi i).1 (hi i).2 s0 s1 k012 _).1 this e
    · have := apart .comb .key (by simp)
      rw [same] at this
      exact (comb_key h0 h1 c01 s0 s1 k012).1 this
  · rintro ⟨t, ok, rfl⟩
    have pc : ∀ i, Apart (shape V D good (.plate i)) (arr t (.plate i))
        (shape V D good .comb) (arr t .comb) := fun i =>
      (plate_comb (w := t.h / 2) (hi i).1 (hi i).2 (by have := ok.h0; omega)
        (by have := ok.h1; omega)
        (ok.c01.imp id fun e => ⟨e, by have := (ok.docked e).1; omega⟩) _).2
        fun e => (ok.docked e).2 i
    have pk : ∀ i, Apart (shape V D good (.plate i)) (arr t (.plate i))
        (shape V D good .key) (arr t .key) := fun i =>
      (plate_key (hi i).1 (hi i).2 ok.s0 ok.s1 ok.k012 _).2 fun e => (ok.pushed e).2 i
    have ck : Apart (shape V D good .comb) (arr t .comb) (shape V D good .key) (arr t .key) :=
      (comb_key ok.h0 ok.h1 ok.c01 ok.s0 ok.s1 ok.k012).2 ok.held
    constructor
    · intro p
      cases p with
      | plate i => exact (plate_fits hV (hi i).1 (hi i).2 _).2 ⟨bit_cases _, rfl, rfl⟩
      | comb =>
        refine (comb_fits (by omega) hV _).2 ⟨rfl, ok.h0, ok.h1, ?_⟩
        exact ok.c01.imp id fun e => ⟨e, (ok.docked e).1⟩
      | key =>
        refine (key_fits hV _).2 ⟨rfl, ok.s0, by have := ok.s1; show t.s ≤ V - 1; omega, ?_⟩
        show -t.k = 0 ∨ (-t.k = -1 ∨ -t.k = -2) ∧ good t.s
        by_cases e : t.k = 0
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by have := ok.k012; omega, (ok.pushed e).1⟩
    · intro p q ne
      cases p <;> cases q
      · rename_i i j
        refine plates_apart (fun e => ne ?_) _ _
        rw [Fin.ext (Int.ofNat.inj e)]
      · exact pc _
      · exact pk _
      · exact (pc _).symm
      · exact absurd rfl ne
      · exact ck
      · exact (pk _).symm
      · exact ck.symm
      · exact absurd rfl ne

/-! ## The docks -/

/-- Every dock shows one position, or two positions that are one move apart. Every such pair has
a dock. -/
structure Docks {n : Nat} (V : Int) (D : Int → Fin n → Bool → Prop) : Prop where
  pos : 1 ≤ V
  two : ∀ v, 0 ≤ v → v < V → ∃ x y, (y = x ∨ OneMove x y) ∧
    ∀ z, (∀ i, D v i (z i)) ↔ z = x ∨ z = y
  all : ∀ x y, (y = x ∨ OneMove x y) → ∃ v, 0 ≤ v ∧ v < V ∧
    ∀ z, (∀ i, D v i (z i)) ↔ z = x ∨ z = y

/-- A dock is good when it shows only allowed positions. -/
def Good {n : Nat} (D : Int → Fin n → Bool → Prop) (R : (Fin n → Bool) → Prop) (v : Int) : Prop :=
  ∀ z, (∀ i, D v i (z i)) → R z

theorem OneMove.symm {I : Type} {x y : I → Bool} (m : OneMove x y) : OneMove y x := by
  obtain ⟨i, d, s⟩ := m
  exact ⟨i, Ne.symm d, fun j h => (s j h).symm⟩

/-- Two different positions in one dock are one move apart. -/
theorem Docks.near {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} (d : Docks V D) {v : Int}
    (v0 : 0 ≤ v) (v1 : v < V) {x y : Fin n → Bool} (hx : ∀ i, D v i (x i))
    (hy : ∀ i, D v i (y i)) (ne : ∃ i, y i ≠ x i) : OneMove x y := by
  obtain ⟨p, q, pq, both⟩ := d.two v v0 v1
  have differ : y ≠ x := fun e => by
    obtain ⟨i, h⟩ := ne
    exact h (congrFun e i)
  rcases (both x).1 hx with rfl | rfl <;> rcases (both y).1 hy with rfl | rfl
  · exact absurd rfl differ
  · exact pq.resolve_left differ
  · exact (pq.resolve_left (Ne.symm differ)).symm
  · exact absurd rfl differ

/-! ## Hidden moves -/

section Machine

variable {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} {good : Int → Prop}

/-- One hidden step. The comb or the key moves by one. -/
def Near (t u : State n) : Prop :=
  u.x = t.x ∧ (u.h - t.h).natAbs + (u.c - t.c).natAbs + (u.s - t.s).natAbs +
    (u.k - t.k).natAbs = 1

theorem Near.symm {t u : State n} (h : Near t u) : Near u t :=
  ⟨h.1.symm, by have := h.2; omega⟩

/-- Hidden steps one after the other. -/
inductive Hid (V : Int) (D : Int → Fin n → Bool → Prop) (good : Int → Prop) (t : State n) :
    State n → Prop
  | refl : Ok V D good t → Hid V D good t t
  | step {u w} : Hid V D good t u → Near u w → Ok V D good w → Hid V D good t w

theorem Hid.finish {t u : State n} (h : Hid V D good t u) : Ok V D good u := by
  cases h <;> assumption

theorem Hid.trans {t u w : State n} (h : Hid V D good t u) (g : Hid V D good u w) :
    Hid V D good t w := by
  induction g with
  | refl _ => exact h
  | step _ m ok ih => exact .step ih m ok

theorem Hid.symm {t u : State n} (h : Hid V D good t u) : Hid V D good u t := by
  induction h with
  | refl ok => exact .refl ok
  | step h m ok ih => exact (Hid.step (.refl ok) m.symm h.finish).trans ih

/-- A part can slide through a whole range of places that all fit. -/
theorem Hid.run (f : Int → State n) (near : ∀ m, Near (f m) (f (m + 1))) {lo hi : Int}
    (ok : ∀ m, lo ≤ m → m ≤ hi → Ok V D good (f m)) {a b : Int} (a0 : lo ≤ a) (a1 : a ≤ hi)
    (b0 : lo ≤ b) (b1 : b ≤ hi) : Hid V D good (f a) (f b) := by
  have up : ∀ (d : Nat) (a : Int), lo ≤ a → a + d ≤ hi → Hid V D good (f a) (f (a + d)) := by
    intro d
    induction d with
    | zero =>
      intro a h g
      rw [show a + ((0 : Nat) : Int) = a by omega] at g ⊢
      exact .refl (ok a h g)
    | succ d ih =>
      intro a h g
      have := ih a h (by omega)
      rw [show a + ((d + 1 : Nat) : Int) = a + d + 1 by omega] at g ⊢
      exact .step this (near _) (ok _ (by omega) g)
  by_cases h : a ≤ b
  · have e := Int.toNat_of_nonneg (show 0 ≤ b - a by omega)
    have := up (b - a).toNat a a0 (by omega)
    rwa [show a + ((b - a).toNat : Int) = b by omega] at this
  · have e := Int.toNat_of_nonneg (show 0 ≤ a - b by omega)
    have := up (a - b).toNat b b0 (by omega)
    rw [show b + ((a - b).toNat : Int) = a by omega] at this
    exact this.symm

/-- The comb docked at dock `e` and the key pushed in at height `e`. -/
def rest (e : Int) (x : Fin n → Bool) : State n := ⟨x, 2 * e, 1, e, 2⟩

/-- Hidden moves bring every setting to rest at any good dock that shows the position. -/
theorem to_rest {t : State n} (ok : Ok V D good t) {e : Int} (e0 : 0 ≤ e) (e1 : e < V)
    (ge : good e) (de : ∀ i, D e i (t.x i)) : Hid V D good t (rest e t.x) := by
  obtain ⟨x, h, c, s, k⟩ := t
  have he : 2 * e % 2 = 0 ∧ 2 * e / 2 = e := by omega
  have h0 := ok.h0
  have h1 := ok.h1
  have s0 := ok.s0
  have s1 := ok.s1
  simp only at de h0 h1 s0 s1
  -- with the key fully in at a dock that shows `x`, the comb can go to dock `e`
  have carry : ∀ r, 0 ≤ r → r < V → good r → (∀ i, D r i (x i)) → ∀ c, (c = 0 ∨ c = 1) →
      (c = 1 → h % 2 = 0 ∧ ∀ i, D (h / 2) i (x i)) →
      Hid V D good ⟨x, h, c, r, 2⟩ ⟨x, 2 * e, 1, r, 2⟩ := by
    intro r r0 r1 gr dr c hc dock
    have free : ∀ m, 0 ≤ m → m ≤ 2 * V - 2 → Ok V D good ⟨x, m, 0, r, 2⟩ := fun m m0 m1 =>
      ⟨m0, m1, Or.inl rfl, r0, r1, Or.inr (Or.inr rfl), fun e => absurd e (by simp),
        fun _ => ⟨gr, dr⟩, by simp, fun e => absurd e (by simp)⟩
    have first : Hid V D good ⟨x, h, c, r, 2⟩ ⟨x, h, 0, r, 2⟩ := by
      rcases hc with rfl | rfl
      · exact .refl (free h h0 h1)
      · exact .step (.refl ⟨h0, h1, Or.inr rfl, r0, r1, Or.inr (Or.inr rfl), dock,
          fun _ => ⟨gr, dr⟩, by simp, fun e => absurd e (by simp)⟩)
          ⟨rfl, by simp only; omega⟩ (free h h0 h1)
    have second : Hid V D good ⟨x, h, 0, r, 2⟩ ⟨x, 2 * e, 0, r, 2⟩ :=
      Hid.run (fun m => ⟨x, m, 0, r, 2⟩) (fun m => ⟨rfl, by simp only; omega⟩) free h0 h1
        (by omega) (by omega)
    exact (first.trans second).step ⟨rfl, by simp only; omega⟩
      ⟨by simp only; omega, by simp only; omega, Or.inr rfl, r0, r1, Or.inr (Or.inr rfl),
        fun _ => ⟨he.1, by simpa only [he.2] using de⟩, fun _ => ⟨gr, dr⟩, by simp,
        fun e => absurd e (by simp)⟩
  -- with the comb docked at a good dock that shows `x`, the key can go to height `e`
  have lift : ∀ w, 0 ≤ w → w ≤ 2 * V - 2 → w % 2 = 0 → good (w / 2) →
      (∀ i, D (w / 2) i (x i)) → ∀ r, 0 ≤ r → r < V →
      Hid V D good ⟨x, w, 1, r, 0⟩ ⟨x, w, 1, e, 2⟩ := by
    intro w w0 w1 we gw dw r r0 r1
    have out : ∀ m, 0 ≤ m → m ≤ V - 1 → Ok V D good ⟨x, w, 1, m, 0⟩ := fun m m0 m1 =>
      ⟨w0, w1, Or.inr rfl, m0, by simp only; omega, Or.inl rfl, fun _ => ⟨we, dw⟩,
        fun e => absurd rfl e, by simp, fun _ => ⟨we, gw⟩⟩
    have first : Hid V D good ⟨x, w, 1, r, 0⟩ ⟨x, w, 1, e, 0⟩ :=
      Hid.run (fun m => ⟨x, w, 1, m, 0⟩) (fun m => ⟨rfl, by simp only; omega⟩) out r0
        (by omega) e0 (by omega)
    refine (first.step (w := ⟨x, w, 1, e, 1⟩) ⟨rfl, by simp only; omega⟩ ?_).step
      ⟨rfl, by simp only; omega⟩ ?_
    · exact ⟨w0, w1, Or.inr rfl, e0, e1, Or.inr (Or.inl rfl), fun _ => ⟨we, dw⟩,
        fun _ => ⟨ge, de⟩, by simp, fun e => absurd e (by simp)⟩
    · exact ⟨w0, w1, Or.inr rfl, e0, e1, Or.inr (Or.inr rfl), fun _ => ⟨we, dw⟩,
        fun _ => ⟨ge, de⟩, by simp, fun e => absurd e (by simp)⟩
  by_cases hk : k = 0
  · -- the key is out, so the comb is docked at a good dock
    subst hk
    have hc : c = 1 := by
      have := ok.held.1
      have := ok.c01
      simp only at *
      omega
    subst hc
    have dock := ok.docked rfl
    have gw := (ok.held.2 rfl).2
    exact (lift h h0 h1 dock.1 gw dock.2 s s0 s1).trans
      (carry e e0 e1 ge de 1 (Or.inr rfl) fun _ => dock)
  · -- the key is in, so its dock is good
    have push := ok.pushed hk
    have full : Hid V D good ⟨x, h, c, s, k⟩ ⟨x, h, c, s, 2⟩ := by
      rcases ok.k012 with e | e | e
      · exact absurd e hk
      · simp only at e
        subst e
        exact .step (.refl ok) ⟨rfl, by simp only; omega⟩
          ⟨h0, h1, ok.c01, s0, s1, Or.inr (Or.inr rfl), ok.docked, fun _ => push,
            by have := ok.c01; simp only at *; omega,
            fun e => by have := ok.c01; simp only at *; omega⟩
      · simp only at e
        subst e
        exact .refl ok
    have moved := full.trans (carry s s0 s1 push.1 push.2 c ok.c01 ok.docked)
    have back : Hid V D good ⟨x, 2 * e, 1, s, 2⟩ ⟨x, 2 * e, 1, s, 0⟩ := by
      refine (Hid.step (u := ⟨x, 2 * e, 1, s, 2⟩) (w := ⟨x, 2 * e, 1, s, 1⟩)
        (.refl moved.finish) ⟨rfl, by simp only; omega⟩ ?_).step ⟨rfl, by simp only; omega⟩ ?_
      · exact ⟨by simp only; omega, by simp only; omega, Or.inr rfl, s0, s1,
          Or.inr (Or.inl rfl), fun _ => ⟨he.1, by simpa only [he.2] using de⟩, fun _ => push,
          by simp, fun e => absurd e (by simp)⟩
      · exact ⟨by simp only; omega, by simp only; omega, Or.inr rfl, s0, s1, Or.inl rfl,
          fun _ => ⟨he.1, by simpa only [he.2] using de⟩, fun e => absurd rfl e, by simp,
          fun _ => ⟨he.1, by simpa only [he.2] using ge⟩⟩
    exact (moved.trans back).trans (lift (2 * e) (by omega) (by omega) he.1
      (by simpa only [he.2] using ge) (by simpa only [he.2] using de) s s0 s1)

end Machine

/-! ## Playing the box is playing the puzzle -/

section Game

variable {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} {R : (Fin n → Bool) → Prop}

/-- A hidden step moves the comb or the key by one cell. -/
theorem Near.slide {t u : State n} (h : Near t u) : Slide (arr t) (arr u) := by
  obtain ⟨x, h1, c, s, k⟩ := t
  obtain ⟨x', h1', c', s', k'⟩ := u
  obtain ⟨ex, e⟩ := h
  simp only at ex e
  subst ex
  by_cases a : h1' = h1 ∧ c' = c
  · obtain ⟨rfl, rfl⟩ := a
    refine ⟨0, k - k', s' - s, by omega, fun p => ?_⟩
    cases p with
    | plate i => exact Or.inl rfl
    | comb => exact Or.inl rfl
    | key =>
      refine Or.inr ?_
      show (⟨0, -k', s'⟩ : Place) = ⟨0 + 0, -k + (k - k'), s + (s' - s)⟩
      congr 1 <;> omega
  · refine ⟨h1' - h1, c' - c, 0, by omega, fun p => ?_⟩
    have a2 : s' = s ∧ k' = k := by omega
    obtain ⟨rfl, rfl⟩ := a2
    cases p with
    | plate i => exact Or.inl rfl
    | key => exact Or.inl rfl
    | comb =>
      refine Or.inr ?_
      show (⟨h1', c', 0⟩ : Place) = ⟨h1 + (h1' - h1), c + (c' - c), 0 + 0⟩
      congr 1 <;> omega

theorem Hid.play {good : Int → Prop} (hV : 1 ≤ V) {t u : State n} (h : Hid V D good t u) :
    Play (room n V) (shape V D good) (arr t) 0 (arr u) := by
  induction h with
  | refl ok => exact .stay ((legal_iff hV _).2 ⟨_, ok, rfl⟩)
  | step _ m ok ih =>
    refine .hidden ih m.slide ((legal_iff hV _).2 ⟨_, ok, rfl⟩) fun i => ?_
    show (⟨bit _, 0, 0⟩ : Place) = ⟨bit _, 0, 0⟩
    rw [m.1]

/-- In a state where everything fits, the plates show an allowed position. -/
theorem Ok.fit {t : State n} (ok : Ok V D (Good D R) t) : R t.x := by
  by_cases h : t.k = 0
  · have c1 : t.c = 1 := by
      have := ok.held.1
      have := ok.c01
      omega
    exact (ok.held.2 (by omega)).2 _ (ok.docked c1).2
  · exact (ok.pushed h).1 _ (ok.pushed h).2

/-- A good dock that shows `x` and `y`, for two allowed positions that are equal or one move
apart. -/
theorem Docks.pair (d : Docks V D) {x y : Fin n → Bool} (rx : R x) (ry : R y)
    (m : y = x ∨ OneMove x y) :
    ∃ e, 0 ≤ e ∧ e < V ∧ Good D R e ∧ (∀ i, D e i (x i)) ∧ ∀ i, D e i (y i) := by
  obtain ⟨e, e0, e1, h⟩ := d.all x y m
  refine ⟨e, e0, e1, fun z hz => ?_, (h x).2 (Or.inl rfl), (h y).2 (Or.inr rfl)⟩
  rcases (h z).1 hz with rfl | rfl
  · exact rx
  · exact ry

/-- At rest everything fits. -/
theorem rest_ok {good : Int → Prop} {e : Int} (e0 : 0 ≤ e) (e1 : e < V) (ge : good e)
    {x : Fin n → Bool} (de : ∀ i, D e i (x i)) : Ok V D good (rest e x) := by
  have he : 2 * e % 2 = 0 ∧ 2 * e / 2 = e := by omega
  exact ⟨by simp only [rest]; omega, by simp only [rest]; omega, Or.inr rfl, e0, e1,
    Or.inr (Or.inr rfl), fun _ => ⟨he.1, by simpa only [rest, he.2] using de⟩,
    fun _ => ⟨ge, de⟩, by simp [rest], fun h => absurd h (by simp [rest])⟩

/-- A step that moves a plate is a legal move of the puzzle, even if other parts move with it. -/
theorem slide_move (d : Docks V D) {t u : State n} (ot : Ok V D (Good D R) t)
    (ou : Ok V D (Good D R) u) (s : Slide (arr t) (arr u)) (ne : ∃ i, u.x i ≠ t.x i) :
    OneMove t.x u.x := by
  obtain ⟨dx, dy, dz, one, go⟩ := s
  obtain ⟨i, hi⟩ := ne
  -- the plate moves to the left or to the right
  have hx : dx ≠ 0 := by
    rcases go (.plate i) with h | h
    · exact absurd (bit_inj (congrArg Place.x h)) hi
    · intro e
      refine hi (bit_inj ?_)
      have : bit (u.x i) = bit (t.x i) + dx := congrArg Place.x h
      omega
  have hy : dy = 0 ∧ dz = 0 := by omega
  obtain ⟨rfl, rfl⟩ := hy
  -- so the key stays
  have hk : u.k = t.k ∧ u.s = t.s := by
    rcases go .key with h | h
    · have a : -u.k = -t.k := congrArg Place.y h
      have b : u.s = t.s := congrArg Place.z h
      omega
    · have a : (0 : Int) = 0 + dx := congrArg Place.x h
      omega
  -- and the comb stays docked or stays free
  have hc : u.c = t.c ∧ (u.h = t.h ∨ u.h = t.h + dx) := by
    rcases go .comb with h | h
    · have a : u.h = t.h := congrArg Place.x h
      have b : u.c = t.c := congrArg Place.y h
      omega
    · have a : u.h = t.h + dx := congrArg Place.x h
      have b : u.c = t.c + 0 := congrArg Place.y h
      omega
  by_cases k0 : t.k = 0
  · -- the comb is docked at the same place before and after
    have c1 : t.c = 1 := by
      have := ot.held.1
      have := ot.c01
      omega
    have a := ot.docked c1
    have b := ou.docked (by omega)
    have e : u.h = t.h := by omega
    rw [e] at b
    exact d.near (by have := ot.h0; omega) (by have := ot.h1; omega) a.2 b.2 ⟨i, hi⟩
  · have a := ot.pushed k0
    have b := ou.pushed (by omega)
    rw [hk.2] at b
    exact d.near ot.s0 ot.s1 a.2 b.2 ⟨i, hi⟩

/-- Every play of the box is a solution of the puzzle with the same number of moves. -/
theorem play_route (d : Docks V D) {t : State n} (ot : Ok V D (Good D R) t) {k : Nat}
    {b : Part n → Place} (p : Play (room n V) (shape V D (Good D R)) (arr t) k b) :
    ∃ u, Ok V D (Good D R) u ∧ b = arr u ∧ Route R t.x k u.x := by
  induction p with
  | stay _ => exact ⟨t, ot, rfl, .stay ot.fit⟩
  | hidden _ _ ok same ih =>
    obtain ⟨u, _, rfl, r⟩ := ih
    obtain ⟨w, ow, rfl⟩ := (legal_iff d.pos _).1 ok
    have e : w.x = u.x := funext fun i => bit_inj (congrArg Place.x (same i))
    exact ⟨w, ow, rfl, e ▸ r⟩
  | visible _ s ok new ih =>
    obtain ⟨u, ou, rfl, r⟩ := ih
    obtain ⟨w, ow, rfl⟩ := (legal_iff d.pos _).1 ok
    have ne : ∃ i, w.x i ≠ u.x i := by
      obtain ⟨i, h⟩ := new
      refine ⟨i, fun e => h ?_⟩
      show (⟨bit (w.x i), 0, 0⟩ : Place) = ⟨bit (u.x i), 0, 0⟩
      rw [e]
    exact ⟨w, ow, rfl, .move r (slide_move d ou ow s ne) ow.fit⟩

/-- Any two settings that show the same position are joined by hidden moves. -/
theorem joined (d : Docks V D) {t u : State n} (ot : Ok V D (Good D R) t)
    (ou : Ok V D (Good D R) u) (e : t.x = u.x) :
    Play (room n V) (shape V D (Good D R)) (arr t) 0 (arr u) := by
  obtain ⟨r, r0, r1, g, a, b⟩ := d.pair ot.fit ou.fit (Or.inl e.symm)
  have h := to_rest ot r0 r1 g a
  have h' := to_rest ou r0 r1 g b
  rw [← e] at h'
  exact (h.trans h'.symm).play d.pos

/-- One step of a plate, with the comb and the key at rest at a dock that shows both positions. -/
theorem rest_slide {x y : Fin n → Bool} (m : OneMove x y) (e : Int) :
    Slide (arr (rest e x)) (arr (rest e y)) := by
  obtain ⟨i, hi, same⟩ := m
  have hb : bit (y i) - bit (x i) = 1 ∨ bit (y i) - bit (x i) = -1 := by
    have h1 := bit_cases (x i)
    have h2 := bit_cases (y i)
    have h3 : bit (y i) ≠ bit (x i) := fun h => hi (bit_inj h)
    omega
  refine ⟨bit (y i) - bit (x i), 0, 0, by omega, fun p => ?_⟩
  cases p with
  | comb => exact Or.inl rfl
  | key => exact Or.inl rfl
  | plate j =>
    by_cases h : j = i
    · subst h
      refine Or.inr ?_
      show (⟨bit (y j), 0, 0⟩ : Place) = ⟨bit (x j) + (bit (y j) - bit (x j)), 0 + 0, 0 + 0⟩
      congr 1
      omega
    · refine Or.inl ?_
      show (⟨bit (y j), 0, 0⟩ : Place) = ⟨bit (x j), 0, 0⟩
      rw [same j h]

/-- Every solution of the puzzle can be played on the box with the same number of moves, from
every setting to every setting. -/
theorem route_play (d : Docks V D) {t : State n} (ot : Ok V D (Good D R) t) {k : Nat}
    {y : Fin n → Bool} (r : Route R t.x k y) : ∀ u, Ok V D (Good D R) u → u.x = y →
    Play (room n V) (shape V D (Good D R)) (arr t) k (arr u) := by
  induction r with
  | stay _ => exact fun u ou e => joined d ot ou e.symm
  | @move k y z r m rz ih =>
    rintro u ou rfl
    obtain ⟨e, e0, e1, g, a, b⟩ := d.pair r.finish rz (Or.inr m)
    have oa := rest_ok e0 e1 g a
    have ob := rest_ok e0 e1 g b
    have p := ih (rest e y) oa rfl
    have q : Play (room n V) (shape V D (Good D R)) (arr t) (k + 1) (arr (rest e u.x)) := by
      refine .visible p (rest_slide m e) ((legal_iff d.pos _).2 ⟨_, ob, rfl⟩) ?_
      obtain ⟨i, hi, _⟩ := m
      exact ⟨i, fun h => hi (bit_inj (congrArg Place.x h))⟩
    exact q.trans (joined d ob ou rfl)

/-- The plates show the position `x`. -/
def Reads (a : Part n → Place) (x : Fin n → Bool) : Prop := ∀ i, a (.plate i) = ⟨bit (x i), 0, 0⟩

/-- The box with the key for `R` is the same puzzle as `R`. -/
theorem same_puzzle (d : Docks V D) (R : (Fin n → Bool) → Prop) :
    (∀ a, Legal (room n V) (shape V D (Good D R)) a → ∃ x, R x ∧ Reads a x) ∧
    (∀ x, R x → ∃ a, Legal (room n V) (shape V D (Good D R)) a ∧ Reads a x) ∧
    ∀ a b x y k, Legal (room n V) (shape V D (Good D R)) a →
      Legal (room n V) (shape V D (Good D R)) b → Reads a x → Reads b y →
      (Play (room n V) (shape V D (Good D R)) a k b ↔ Route R x k y) := by
  have read : ∀ {t : State n} {x}, Reads (arr t) x → t.x = x := fun h =>
    funext fun i => bit_inj (congrArg Place.x (h i))
  refine ⟨fun a la => ?_, fun x rx => ?_, fun a b x y k la lb hx hy => ?_⟩
  · obtain ⟨t, ok, rfl⟩ := (legal_iff d.pos _).1 la
    exact ⟨t.x, ok.fit, fun _ => rfl⟩
  · obtain ⟨e, e0, e1, g, a, _⟩ := d.pair rx rx (Or.inl rfl)
    exact ⟨arr (rest e x), (legal_iff d.pos _).2 ⟨_, rest_ok e0 e1 g a, rfl⟩, fun _ => rfl⟩
  · obtain ⟨t, ot, rfl⟩ := (legal_iff d.pos _).1 la
    obtain ⟨u, ou, rfl⟩ := (legal_iff d.pos _).1 lb
    obtain rfl := read hx
    obtain rfl := read hy
    constructor
    · intro p
      obtain ⟨w, _, e, r⟩ := play_route d ot p
      have : w.x = u.x := funext fun i => bit_inj (congrArg (fun q : Part n → Place =>
        (q (.plate i)).x) e).symm
      exact this ▸ r
    · exact fun r => route_play d ot r u ou rfl

end Game

/-! ## The docks exist -/

/-- All plates. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_complete : ∀ (n : Nat) (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fins]
    · simp only [fins, List.mem_cons, List.mem_map]
      exact Or.inr ⟨j, fins_complete n j, rfl⟩

/-- All positions. -/
def positions : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (positions n).bind fun p =>
      [fun i => Fin.cases (motive := fun _ => Bool) false p i,
       fun i => Fin.cases (motive := fun _ => Bool) true p i]

theorem positions_complete : ∀ (n : Nat) (p : Fin n → Bool), p ∈ positions n
  | 0, p => by
    have e : p = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_cons_self _ _
  | n + 1, p => by
    refine List.mem_bind.2 ⟨fun i => p i.succ, positions_complete n _, ?_⟩
    have e : p = fun i => Fin.cases (motive := fun _ => Bool) (p 0) (fun i => p i.succ) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    cases h : p 0 with
    | false => rw [h] at e; rw [e]; exact List.mem_cons_self _ _
    | true => rw [h] at e; rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)

/-- The position after plate `i` has moved. -/
def flip {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !x j else x j

theorem flip_move {n : Nat} (x : Fin n → Bool) (i : Fin n) : OneMove x (flip x i) :=
  ⟨i, by simp [flip], fun j h => by simp [flip, h]⟩

theorem move_flip {n : Nat} {x y : Fin n → Bool} (m : OneMove x y) : ∃ i, y = flip x i := by
  obtain ⟨i, d, s⟩ := m
  refine ⟨i, funext fun j => ?_⟩
  by_cases h : j = i
  · subst h
    revert d
    simp only [flip, if_true]
    cases x j <;> cases y j <;> simp
  · simp only [flip, if_neg h]
    exact s j h

/-- Every position with itself and with every position one move away. -/
def pairs (n : Nat) : List ((Fin n → Bool) × (Fin n → Bool)) :=
  (positions n).bind fun x => (x, x) :: (fins n).map fun i => (x, flip x i)

theorem mem_pairs {n : Nat} (x y : Fin n → Bool) :
    (x, y) ∈ pairs n ↔ y = x ∨ OneMove x y := by
  simp only [pairs, List.mem_bind, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨z, _, h | ⟨i, _, h⟩⟩
    · exact Or.inl ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm)
    · have a : z = x := congrArg Prod.fst h
      have b : flip z i = y := congrArg Prod.snd h
      subst a
      exact Or.inr (b ▸ flip_move z i)
  · rintro (rfl | m)
    · exact ⟨y, positions_complete n y, Or.inl rfl⟩
    · obtain ⟨i, rfl⟩ := move_flip m
      exact ⟨x, positions_complete n x, Or.inr ⟨i, fins_complete n i, rfl⟩⟩

/-- Dock `v` allows plate `i` at both of its places in pair `v`. -/
def Dock {n : Nat} (v : Int) (i : Fin n) (b : Bool) : Prop :=
  ∃ p, (pairs n)[v.toNat]? = some p ∧ (b = p.1 i ∨ b = p.2 i)

theorem dock_iff {n : Nat} {v : Int} {x y : Fin n → Bool} (at_ : (pairs n)[v.toNat]? = some (x, y))
    (m : y = x ∨ OneMove x y) (z : Fin n → Bool) : (∀ i, Dock v i (z i)) ↔ z = x ∨ z = y := by
  have one : ∀ i b, Dock v i b ↔ b = x i ∨ b = y i := by
    intro i b
    constructor
    · rintro ⟨p, h, c⟩
      rw [at_] at h
      cases h
      exact c
    · exact fun c => ⟨(x, y), at_, c⟩
  constructor
  · intro h
    have h' := fun i => (one i _).1 (h i)
    rcases m with rfl | ⟨i, _, s⟩
    · exact Or.inl (funext fun i => (h' i).elim id id)
    · rcases h' i with e | e
      · refine Or.inl (funext fun j => ?_)
        by_cases c : j = i
        · rw [c]; exact e
        · exact (h' j).elim id fun q => q.trans (s j c)
      · refine Or.inr (funext fun j => ?_)
        by_cases c : j = i
        · rw [c]; exact e
        · exact (h' j).elim (fun q => q.trans (s j c).symm) id
  · rintro (rfl | rfl) i
    · exact (one i _).2 (Or.inl rfl)
    · exact (one i _).2 (Or.inr rfl)

/-- There is a finite list of docks for every number of plates. -/
theorem docks (n : Nat) : Docks (n := n) (pairs n).length Dock where
  pos := by
    have h := (mem_pairs (n := n) (fun _ => false) _).2 (Or.inl rfl)
    have := List.length_pos_of_mem h
    omega
  two := by
    intro v v0 v1
    have e := Int.toNat_of_nonneg v0
    have h : v.toNat < (pairs n).length := by omega
    refine ⟨((pairs n)[v.toNat]).1, ((pairs n)[v.toNat]).2, ?_, ?_⟩
    · exact (mem_pairs _ _).1 (List.getElem_mem _ _ h)
    · exact dock_iff (List.getElem?_eq_getElem h) ((mem_pairs _ _).1 (List.getElem_mem _ _ h))
  all := by
    intro x y m
    obtain ⟨k, h, e⟩ := List.getElem_of_mem ((mem_pairs x y).2 m)
    refine ⟨k, by omega, by omega, dock_iff ?_ m⟩
    rw [Int.toNat_ofNat, List.getElem?_eq_getElem h, e]

/-! ## Every part is one piece -/

/-- Two cells share a face. -/
def Face (a b : Place) : Prop :=
  (b.x - a.x).natAbs + (b.y - a.y).natAbs + (b.z - a.z).natAbs = 1

/-- A path of cells of `C`. Each cell shares a face with the next one. -/
inductive Path (C : Cells) (a : Place) : Place → Prop
  | start : C a.x a.y a.z → Path C a a
  | step {b c} : Path C a b → Face b c → C c.x c.y c.z → Path C a c

/-- The cells form one connected piece. -/
def OnePiece (C : Cells) : Prop :=
  (∃ x y z, C x y z) ∧ ∀ a b : Place, C a.x a.y a.z → C b.x b.y b.z → Path C a b

theorem Path.finish {C : Cells} {a b : Place} (h : Path C a b) : C b.x b.y b.z := by
  cases h <;> assumption

theorem Path.trans {C : Cells} {a b c : Place} (h : Path C a b) (g : Path C b c) :
    Path C a c := by
  induction g with
  | start _ => exact h
  | step _ f ok ih => exact .step ih f ok

theorem Path.symm {C : Cells} {a b : Place} (h : Path C a b) : Path C b a := by
  induction h with
  | start ok => exact .start ok
  | step h f ok ih =>
    exact (Path.step (.start ok) (by unfold Face at f ⊢; omega) h.finish).trans ih

/-- A straight row of cells. -/
theorem Path.run {C : Cells} (f : Int → Place) (face : ∀ m, Face (f m) (f (m + 1))) {a b : Int}
    (ok : ∀ m, (a ≤ m ∧ m ≤ b) ∨ (b ≤ m ∧ m ≤ a) → C (f m).x (f m).y (f m).z) :
    Path C (f a) (f b) := by
  have up : ∀ (d : Nat) (a : Int), (∀ m, a ≤ m → m ≤ a + d → C (f m).x (f m).y (f m).z) →
      Path C (f a) (f (a + d)) := by
    intro d
    induction d with
    | zero =>
      intro a h
      rw [show a + ((0 : Nat) : Int) = a by omega]
      exact .start (h a (by omega) (by omega))
    | succ d ih =>
      intro a h
      have := ih a fun m m0 m1 => h m m0 (by omega)
      rw [show a + ((d + 1 : Nat) : Int) = a + d + 1 by omega]
      exact .step this (face _) (h _ (by omega) (by omega))
  by_cases h : a ≤ b
  · have e := Int.toNat_of_nonneg (show 0 ≤ b - a by omega)
    have := up (b - a).toNat a fun m m0 m1 => ok m (by omega)
    rwa [show a + ((b - a).toNat : Int) = b by omega] at this
  · have e := Int.toNat_of_nonneg (show 0 ≤ a - b by omega)
    have := up (a - b).toNat b fun m m0 m1 => ok m (by omega)
    rw [show b + ((a - b).toNat : Int) = a by omega] at this
    exact this.symm

theorem Path.alongX {C : Cells} {a b y z : Int}
    (ok : ∀ m, (a ≤ m ∧ m ≤ b) ∨ (b ≤ m ∧ m ≤ a) → C m y z) : Path C ⟨a, y, z⟩ ⟨b, y, z⟩ :=
  Path.run (fun m => ⟨m, y, z⟩) (fun m => by simp only [Face]; omega) ok

theorem Path.alongY {C : Cells} {a b x z : Int}
    (ok : ∀ m, (a ≤ m ∧ m ≤ b) ∨ (b ≤ m ∧ m ≤ a) → C x m z) : Path C ⟨x, a, z⟩ ⟨x, b, z⟩ :=
  Path.run (fun m => ⟨x, m, z⟩) (fun m => by simp only [Face]; omega) ok

theorem Path.alongZ {C : Cells} {a b x y : Int}
    (ok : ∀ m, (a ≤ m ∧ m ≤ b) ∨ (b ≤ m ∧ m ≤ a) → C x y m) : Path C ⟨x, y, a⟩ ⟨x, y, b⟩ :=
  Path.run (fun m => ⟨x, y, m⟩) (fun m => by simp only [Face]; omega) ok

/-- Cells that are all joined to one of them form one piece. -/
theorem one_piece {C : Cells} (b : Place) (hb : C b.x b.y b.z)
    (h : ∀ x y z, C x y z → Path C ⟨x, y, z⟩ b) : OnePiece C :=
  ⟨⟨_, _, _, hb⟩, fun _ _ hp hq => (h _ _ _ hp).trans (h _ _ _ hq).symm⟩

theorem hole_place {V : Int} {D : Int → Bool → Prop} {x z : Int} (h : Hole V D x z) :
    (z = 1 ∧ -1 ≤ x) ∨ (3 ≤ z ∧ (x = -2 ∨ x = -3)) := by
  obtain ⟨v, b, v0, _, _, h⟩ := h
  have := bit_cases b
  omega

/-- A plate is one piece, whatever holes it has. -/
theorem plate_piece {n V i : Int} (D : Int → Bool → Prop) (hV : 1 ≤ V) (h0 : 0 ≤ i) (h1 : i < n) :
    OnePiece (plate n V i D) := by
  have full : ∀ x z, -4 ≤ x → x ≤ 2 * V + 2 + 2 * i → 0 ≤ z → z ≤ V + 3 + n - i →
      ¬ ((z = 1 ∧ -1 ≤ x) ∨ (3 ≤ z ∧ (x = -2 ∨ x = -3))) → plate n V i D x (4 * i) z :=
    fun x z x0 x1 z0 z1 no => ⟨⟨rfl, x0, x1, z0, z1⟩, fun h => no (hole_place h)⟩
  have edge : ∀ z, 0 ≤ z → z ≤ V + 3 + n - i →
      Path (plate n V i D) ⟨-4, 4 * i, z⟩ ⟨-4, 4 * i, 0⟩ := fun z z0 z1 =>
    .alongZ fun m hm => full _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have middle : ∀ x z, -1 ≤ x → x ≤ 2 * V + 2 + 2 * i → 2 ≤ z → z ≤ V + 3 + n - i →
      Path (plate n V i D) ⟨x, 4 * i, z⟩ ⟨-4, 4 * i, 0⟩ := fun x z x0 x1 z0 z1 =>
    ((Path.alongZ (b := 2) fun m hm =>
      full _ _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (.alongX (b := -4) fun m hm =>
        full _ _ (by omega) (by omega) (by omega) (by omega) (by omega))).trans
      (edge 2 (by omega) (by omega))
  have base : plate n V i D (-4) (4 * i) 0 :=
    full _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  refine one_piece ⟨-4, 4 * i, 0⟩ base fun x y z h => ?_
  have cell := h
  obtain ⟨⟨rfl, x0, x1, z0, z1⟩, no⟩ := h
  by_cases low : z ≤ 1
  · refine (Path.alongZ (b := 0) fun m hm => ?_).trans (.alongX fun m hm =>
      full _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    by_cases e : m = z
    · rw [e]; exact cell
    · exact full _ _ x0 x1 (by omega) (by omega) (by omega)
  · by_cases two : z = 2
    · subst two
      exact (Path.alongX (b := -4) fun m hm =>
        full _ _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (edge 2 (by omega) z1)
    · by_cases right : -1 ≤ x
      · exact middle x z right x1 (by omega) z1
      · by_cases slot : x = -2
        · subst slot
          refine (Path.alongX (b := -1) fun m hm => ?_).trans
            (middle (-1) z (by omega) (by omega) (by omega) z1)
          by_cases e : m = -2
          · rw [e]; exact cell
          · exact full _ _ (by omega) (by omega) z0 z1 (by omega)
        · refine (Path.alongX (b := -4) fun m hm => ?_).trans (edge z z0 z1)
          by_cases e : m = x
          · rw [e]; exact cell
          · exact full _ _ (by omega) (by omega) z0 z1 (by omega)

/-- The comb is one piece. -/
theorem comb_piece {n V : Int} (hn : 0 ≤ n) (hV : 1 ≤ V) : OnePiece (comb n V) := by
  have spine : ∀ y, -4 ≤ y → y ≤ 4 * n + 4 → Path (comb n V) ⟨0, y, -1⟩ ⟨0, -4, -1⟩ :=
    fun y y0 y1 => .alongY fun m hm => ⟨rfl, Or.inl (by omega)⟩
  have arm : ∀ y z, y % 4 = 2 → -2 ≤ y → y ≤ 4 * n - 6 → -1 ≤ z → z ≤ 1 →
      Path (comb n V) ⟨0, y, z⟩ ⟨0, -4, -1⟩ := fun y z e y0 y1 z0 z1 =>
    (Path.alongZ (b := -1) fun m hm => ⟨rfl, Or.inr (Or.inl (by omega))⟩).trans
      (spine y (by omega) (by omega))
  have post : ∀ z, -1 ≤ z → z ≤ V + 2 →
      Path (comb n V) ⟨0, 4 * n + 4, z⟩ ⟨0, -4, -1⟩ := fun z z0 z1 =>
    (Path.alongZ (b := -1) fun m hm =>
      ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩).trans (spine _ (by omega) (by omega))
  have base : comb n V 0 (-4) (-1) := ⟨rfl, Or.inl (by omega)⟩
  refine one_piece ⟨0, -4, -1⟩ base fun x y z h => ?_
  obtain ⟨rfl, h | h | h | h | h⟩ := h
  · obtain ⟨rfl, y0, y1⟩ := h
    exact spine y y0 y1
  · exact arm y z h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · obtain ⟨e, y0, y1, rfl⟩ := h
    refine (Path.alongY (b := y - 1) fun m hm => ⟨rfl, ?_⟩).trans
      (arm (y - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega))
    by_cases c : m = y
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))
  · obtain ⟨rfl, z0, z1⟩ := h
    exact post z z0 z1
  · obtain ⟨rfl, rfl⟩ := h
    refine (Path.alongY (b := 4 * n + 4) fun m hm => ⟨rfl, ?_⟩).trans
      (post (V + 2) (by omega) (by omega))
    by_cases c : m = 4 * n + 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))

/-- Every key is one piece. -/
theorem key_piece {n V : Int} (good : Int → Prop) (hn : 0 ≤ n) (hV : 1 ≤ V) :
    OnePiece (key n V good) := by
  have spine : ∀ y, 3 ≤ y → y ≤ 4 * n + 4 → Path (key n V good) ⟨-5, y, 3⟩ ⟨-5, 3, 3⟩ :=
    fun y y0 y1 => .alongY fun m hm => Or.inl (by omega)
  have arm : ∀ x y, y % 4 = 3 → 3 ≤ y → y ≤ 4 * n - 1 → -5 ≤ x → x ≤ -2 →
      Path (key n V good) ⟨x, y, 3⟩ ⟨-5, 3, 3⟩ := fun x y e y0 y1 x0 x1 =>
    (Path.alongX (b := -5) fun m hm => Or.inr (Or.inl (by omega))).trans
      (spine y y0 (by omega))
  -- the cells of the lower sheet that no slot can reach
  have full : ∀ x z, -5 ≤ x → x ≤ 2 * V - 1 → 3 ≤ z → z ≤ V + 3 → (x ≠ -2 ∨ z = V + 3) →
      key n V good x (4 * n + 3) z := fun x z x0 x1 z0 z1 c =>
    Or.inr (Or.inr (Or.inr ⟨⟨x0, x1, z0, z1, Or.inl rfl⟩, by omega, by omega⟩))
  have side : ∀ z, 3 ≤ z → z ≤ V + 3 → Path (key n V good) ⟨-5, 4 * n + 3, z⟩ ⟨-5, 3, 3⟩ :=
    fun z z0 z1 => (Path.alongZ (b := 3) fun m hm =>
      full _ _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (spine _ (by omega) (by omega))
  have sheet : ∀ x z, key n V good x (4 * n + 3) z → -5 ≤ x → x ≤ 2 * V - 1 → 3 ≤ z →
      z ≤ V + 3 → Path (key n V good) ⟨x, 4 * n + 3, z⟩ ⟨-5, 3, 3⟩ := by
    intro x z cell x0 x1 z0 z1
    by_cases right : -1 ≤ x
    · exact ((Path.alongZ (b := V + 3) fun m hm =>
        full _ _ x0 x1 (by omega) (by omega) (by omega)).trans
        (.alongX (b := -5) fun m hm =>
          full _ _ (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (side _ (by omega) (by omega))
    · refine (Path.alongX (b := -5) fun m hm => ?_).trans (side z z0 z1)
      by_cases e : m = x
      · rw [e]; exact cell
      · exact full _ _ (by omega) (by omega) z0 z1 (by omega)
  have base : key n V good (-5) 3 3 := Or.inl (by omega)
  refine one_piece ⟨-5, 3, 3⟩ base fun x y z h => ?_
  have cell := h
  rcases h with h | h | h | ⟨⟨x0, x1, z0, z1, hy⟩, s1, s2⟩
  · obtain ⟨rfl, rfl, y0, y1⟩ := h
    exact spine y y0 y1
  · obtain ⟨rfl, e, y0, y1, x0, x1⟩ := h
    exact arm x y e y0 y1 x0 x1
  · obtain ⟨rfl, rfl, e, y0, y1⟩ := h
    refine (Path.alongY (b := y + (3 - y % 4)) fun m hm => ?_).trans
      (arm (-2) (y + (3 - y % 4)) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · rcases hy with rfl | rfl
    · exact sheet x z cell x0 x1 z0 z1
    · have below : key n V good x (4 * n + 3) z :=
        Or.inr (Or.inr (Or.inr ⟨⟨x0, x1, z0, z1, Or.inl rfl⟩, s1, by omega⟩))
      refine (Path.alongY (b := 4 * n + 3) fun m hm => ?_).trans (sheet x z below x0 x1 z0 z1)
      by_cases e : m = 4 * n + 4
      · rw [e]; exact cell
      · rw [show m = 4 * n + 3 by omega]; exact below

/-! ## The walls -/

/-- The parts of the kit: `n` plates, the comb and a key. -/
def parts {n : Nat} (plates : Fin n → Cells) (comb key : Cells) : Part n → Cells
  | .plate i => plates i
  | .comb => comb
  | .key => key

/-- The walls of the box: a solid block with the room cut out of it. The block reaches `N` cells
from the middle in every direction. -/
def Walls (N : Nat) (room : Cells) : Cells := fun x y z =>
  (x.natAbs ≤ N ∧ y.natAbs ≤ N ∧ z.natAbs ≤ N) ∧ ¬ room x y z

theorem room_bound {n V x y z : Int} (hn : 0 ≤ n) (hV : 1 ≤ V) (h : room n V x y z) :
    -5 ≤ x ∧ x ≤ 2 * V + 2 * n + 3 ∧ -4 ≤ y ∧ y ≤ 4 * n + 5 ∧ -1 ≤ z ∧ z ≤ 2 * V + n + 3 := by
  rcases h with h | h | h | h | h | h | h <;> omega

/-- A wall cell in the layer of a plate has a free way out to the right or up. -/
theorem way_plate {n V x y z : Int} (y0 : y % 4 = 0) (y2 : y < 4 * n) (x1 : -5 < x)
    (z1 : -1 < z) (y1 : 0 ≤ y) (no : ¬ room n V x y z) :
    (∀ m, z < m → ¬ room n V x y m) ∨ (∀ m, x < m → ¬ room n V m y z) := by
  have n1 : ¬ (y % 4 = 0 ∧ 0 ≤ y ∧ y < 4 * n ∧ -4 ≤ x ∧ 2 * x ≤ 4 * V + 6 + y ∧ 0 ≤ z ∧
    4 * z ≤ 4 * V + 12 + 4 * n - y) := fun h => no (.inl h)
  by_cases c : 4 * V + 6 + y < 2 * x
  · refine .inr fun m _ r => ?_
    clear n1
    rcases r with r | r | r | r | r | r | r <;> omega
  · have c' : 4 * V + 12 + 4 * n - y < 4 * z := by omega
    refine .inl fun m hm r => ?_
    clear n1
    rcases r with r | r | r | r | r | r | r <;> omega

/-- A wall cell between two plates has a free way out up or down. -/
theorem way_gap {n V x y z : Int} (y0 : y % 4 ≠ 0) (y2 : y < 4 * n) (x1 : -5 < x)
    (z1 : -1 < z) (no : ¬ room n V x y z) :
    (∀ m, z < m → ¬ room n V x y m) ∨ (∀ m, m < z → ¬ room n V x y m) := by
  by_cases c : x ≤ -2 ∧ z ≤ 2
  · refine .inr fun m hm r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases d : y < -2
  · refine .inl fun m _ r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases e : 0 ≤ x
  · by_cases f : x ≤ 2 * V - 2
    · have n2 : ¬ (y % 4 ≠ 0 ∧ -2 ≤ y ∧ y < 4 * n ∧ 0 ≤ x ∧ x ≤ 2 * V - 2 ∧ -1 ≤ z ∧ z ≤ 1) :=
        fun h => no (.inr (.inl h))
      have g : 1 < z := by omega
      refine .inl fun m hm r => ?_
      clear n2
      rcases r with r | r | r | r | r | r | r <;> omega
    · refine .inl fun m _ r => ?_
      rcases r with r | r | r | r | r | r | r <;> omega
  by_cases f : x = -1 ∨ y = -2
  · refine .inl fun m _ r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  have n5 : ¬ (y % 4 ≠ 0 ∧ -1 ≤ y ∧ y < 4 * n ∧ -5 ≤ x ∧ x ≤ -2 ∧ 3 ≤ z ∧ z ≤ V + 2) :=
    fun h => no (.inr (.inr (.inr (.inr (.inl h)))))
  have g : V + 2 < z := by omega
  refine .inl fun m hm r => ?_
  clear n5
  rcases r with r | r | r | r | r | r | r <;> omega

/-- A wall cell in the last layer has a free way up. -/
theorem way_last {n V x y z : Int} (y2 : y = 4 * n + 5) (no : ¬ room n V x y z)
    (z1 : -1 < z) : ∀ m, z < m → ¬ room n V x y m := by
  have n4 : ¬ (0 ≤ x ∧ x ≤ 2 * V - 2 ∧ -1 ≤ z ∧ z ≤ V + 2 ∧
    (y = 4 * n + 4 ∨ (y = 4 * n + 5 ∧ x % 2 = 0))) :=
    fun h => no (.inr (.inr (.inr (.inl h))))
  intro m hm r
  rcases r with r | r | r | r | r | r | r
  · omega
  · omega
  · omega
  · exact n4 ⟨r.1, r.2.1, by omega, by omega, .inr ⟨y2, by omega⟩⟩
  · omega
  · omega
  · omega

/-- A wall cell between the plates and the last layer has a free way out, or it belongs to the
stop of the key. -/
theorem way_far {n V x y z : Int} (hV : 1 ≤ V) (y1 : 4 * n < y) (y2 : y ≤ 4 * n + 4)
    (x1 : -5 < x) (z1 : -1 < z) (no : ¬ room n V x y z) :
    (∀ m, z < m → ¬ room n V x y m) ∨ (∀ m, m < z → ¬ room n V x y m) ∨
    (∀ m, x < m → ¬ room n V m y z) ∨ (x = -2 ∧ z = V + 2 ∧ y ≤ 4 * n + 2) := by
  by_cases c : 2 * V ≤ x ∨ 2 * V + 2 < z
  · refine .inl fun m hm r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases d : x < 0 ∧ z ≤ 2
  · refine .inr (.inl fun m hm r => ?_)
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases e : z ≤ 2
  · have n4 : ¬ (0 ≤ x ∧ x ≤ 2 * V - 2 ∧ -1 ≤ z ∧ z ≤ V + 2 ∧
      (y = 4 * n + 4 ∨ (y = 4 * n + 5 ∧ x % 2 = 0))) :=
      fun h => no (.inr (.inr (.inr (.inl h))))
    have f : y < 4 * n + 4 ∨ x = 2 * V - 1 := by omega
    refine .inr (.inr (.inl fun m hm r => ?_))
    clear n4
    rcases r with r | r | r | r | r | r | r <;> omega
  · have n7 : ¬ (-5 ≤ x ∧ x ≤ 2 * V - 1 ∧ 4 * n + 1 ≤ y ∧ y ≤ 4 * n + 4 ∧ 3 ≤ z ∧ z ≤ 2 * V + 2 ∧
      ¬ (x = -2 ∧ z = V + 2 ∧ y ≤ 4 * n + 2)) :=
      fun h => no (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    exact .inr (.inr (.inr (by omega)))

/-- From every cell of the walls a straight way out is free, except from the stop of the key. -/
theorem way_out {n V x y z : Int} (hn : 0 ≤ n) (hV : 1 ≤ V) (no : ¬ room n V x y z) :
    (∀ m, z < m → ¬ room n V x y m) ∨ (∀ m, m < z → ¬ room n V x y m) ∨
    (∀ m, x < m → ¬ room n V m y z) ∨ (∀ m, m < x → ¬ room n V m y z) ∨
    (x = -2 ∧ z = V + 2 ∧ 4 * n ≤ y ∧ y ≤ 4 * n + 2) := by
  by_cases c1 : x ≤ -5
  · exact .inr (.inr (.inr (.inl fun m hm r => by have := room_bound hn hV r; omega)))
  by_cases c2 : z ≤ -1
  · exact .inr (.inl fun m hm r => by have := room_bound hn hV r; omega)
  by_cases c3 : y ≤ 4 * n - 1
  · by_cases c4 : y % 4 = 0
    · by_cases c5 : 0 ≤ y
      · rcases way_plate c4 (by omega) (by omega) (by omega) c5 no with h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
      · refine .inl fun m hm r => ?_
        rcases r with r | r | r | r | r | r | r <;> omega
    · rcases way_gap c4 (by omega) (by omega) (by omega) no with h | h
      · exact .inl h
      · exact .inr (.inl h)
  by_cases c4 : y = 4 * n ∨ 4 * n + 5 < y
  · refine .inl fun m hm r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases c5 : y = 4 * n + 5
  · exact .inl (way_last c5 no (by omega))
  rcases way_far hV (by omega) (by omega) (by omega) (by omega) no with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr ⟨h.1, h.2.1, by omega, h.2.2⟩)))

/-- No wall floats free inside the box. -/
theorem walls_piece {n V : Int} {N : Nat} (hn : 0 ≤ n) (hV : 1 ≤ V)
    (hN : (N : Int) = 2 * V + 4 * n + 9) : OnePiece (Walls N (room n V)) := by
  have out : ∀ x y z, x.natAbs ≤ N → y.natAbs ≤ N → z.natAbs ≤ N →
      ¬ (-5 ≤ x ∧ x ≤ 2 * V + 2 * n + 3 ∧ -4 ≤ y ∧ y ≤ 4 * n + 5 ∧ -1 ≤ z ∧
        z ≤ 2 * V + n + 3) → Walls N (room n V) x y z :=
    fun x y z hx hy hz no => ⟨⟨hx, hy, hz⟩, fun h => no (room_bound hn hV h)⟩
  -- every cell with a free way straight out of the block is joined to one corner
  have corner : ∀ y : Int, y.natAbs ≤ N →
      Path (Walls N (room n V)) ⟨N, y, N⟩ ⟨N, N, N⟩ := fun y hy =>
    .alongY fun m hm => out _ _ _ (by omega) (by omega) (by omega) (by omega)
  have up : ∀ x y z, Walls N (room n V) x y z → (∀ m, z < m → ¬ room n V x y m) →
      Path (Walls N (room n V)) ⟨x, y, z⟩ ⟨N, N, N⟩ := by
    intro x y z h free
    obtain ⟨⟨hx, hy, hz⟩, no⟩ := h
    refine ((Path.alongZ (b := N) fun m hm => ?_).trans
      (.alongX (b := N) fun m hm => out _ _ _ (by omega) hy (by omega) (by omega))).trans
      (corner y hy)
    refine ⟨⟨hx, hy, by omega⟩, ?_⟩
    by_cases e : m = z
    · rw [e]; exact no
    · exact free m (by omega)
  have right : ∀ x y z, Walls N (room n V) x y z → (∀ m, x < m → ¬ room n V m y z) →
      Path (Walls N (room n V)) ⟨x, y, z⟩ ⟨N, N, N⟩ := by
    intro x y z h free
    obtain ⟨⟨hx, hy, hz⟩, no⟩ := h
    refine ((Path.alongX (b := N) fun m hm => ?_).trans
      (.alongZ (b := N) fun m hm => out _ _ _ (by omega) hy (by omega) (by omega))).trans
      (corner y hy)
    refine ⟨⟨by omega, hy, hz⟩, ?_⟩
    by_cases e : m = x
    · rw [e]; exact no
    · exact free m (by omega)
  have left : ∀ x y z, Walls N (room n V) x y z → (∀ m, m < x → ¬ room n V m y z) →
      Path (Walls N (room n V)) ⟨x, y, z⟩ ⟨N, N, N⟩ := by
    intro x y z h free
    obtain ⟨⟨hx, hy, hz⟩, no⟩ := h
    refine (Path.alongX (b := -N) fun m hm => ?_).trans (up (-N) y z
      (out _ _ _ (by omega) hy hz (by omega)) fun m _ r => ?_)
    · refine ⟨⟨by omega, hy, hz⟩, ?_⟩
      by_cases e : m = x
      · rw [e]; exact no
      · exact free m (by omega)
    · have := room_bound hn hV r
      omega
  have down : ∀ x y z, Walls N (room n V) x y z → (∀ m, m < z → ¬ room n V x y m) →
      Path (Walls N (room n V)) ⟨x, y, z⟩ ⟨N, N, N⟩ := by
    intro x y z h free
    obtain ⟨⟨hx, hy, hz⟩, no⟩ := h
    refine (Path.alongZ (b := -N) fun m hm => ?_).trans (right x y (-N)
      (out _ _ _ hx hy (by omega) (by omega)) fun m _ r => ?_)
    · refine ⟨⟨hx, hy, by omega⟩, ?_⟩
      by_cases e : m = z
      · rw [e]; exact no
      · exact free m (by omega)
    · have := room_bound hn hV r
      omega
  refine one_piece ⟨N, N, N⟩ (out _ _ _ (by simp) (by simp) (by simp) (by simp only; omega))
    fun x y z cell => ?_
  rcases way_out hn hV cell.2 with h | h | h | h | h
  · exact up x y z cell h
  · exact down x y z cell h
  · exact right x y z cell h
  · exact left x y z cell h
  · -- the stop is joined to the wall behind the last plate
    obtain ⟨rfl, rfl, y1, y2⟩ := h
    have stop : ∀ m : Int, 4 * n ≤ m → m ≤ 4 * n + 2 → Walls N (room n V) (-2) m (V + 2) := by
      intro m m1 m2
      refine ⟨⟨by omega, by omega, by omega⟩, fun r => ?_⟩
      rcases r with r | r | r | r | r | r | r <;> omega
    refine (Path.alongY (b := 4 * n) fun m hm => stop m (by omega) (by omega)).trans
      (up _ _ _ (stop (4 * n) (by omega) (by omega)) fun m _ r => ?_)
    rcases r with r | r | r | r | r | r | r <;> omega

/-! ## Taking solids apart -/

/-- No two pieces share a cell. -/
def Clear {P : Type} (piece : P → Cells) (a : P → Place) : Prop :=
  ∀ p q, p ≠ q → Apart (piece p) (a p) (piece q) (a q)

/-- Work on a table. One piece at a time slides by one cell along one axis. No two pieces ever
share a cell. -/
inductive Steps {P : Type} (piece : P → Cells) (a : P → Place) : (P → Place) → Prop
  | start : Clear piece a → Steps piece a a
  | slide {b c} (p : P) : Steps piece a b → Face (b p) (c p) → (∀ q, q ≠ p → c q = b q) →
      Clear piece c → Steps piece a c

theorem Steps.finish {P : Type} {piece : P → Cells} {a b : P → Place} (h : Steps piece a b) :
    Clear piece b := by
  cases h <;> assumption

theorem Steps.trans {P : Type} {piece : P → Cells} {a b c : P → Place} (h : Steps piece a b)
    (g : Steps piece b c) : Steps piece a c := by
  induction g with
  | start _ => exact h
  | slide p _ face same ok ih => exact .slide p ih face same ok

theorem Steps.symm {P : Type} {piece : P → Cells} {a b : P → Place} (h : Steps piece a b) :
    Steps piece b a := by
  induction h with
  | start ok => exact .start ok
  | slide p before face same ok ih =>
    refine Steps.trans (.slide p (.start ok) ?_ (fun q hq => (same q hq).symm) before.finish) ih
    simp only [Face] at face ⊢
    omega

/-- The pieces lie far apart. Any two of them have more than `gap` empty layers between them. -/
def Spread {P : Type} (piece : P → Cells) (gap : Nat) (a : P → Place) : Prop :=
  ∀ p q, p ≠ q → ∀ x y z u v w, piece p x y z → piece q u v w →
    (z + (a p).z + gap < w + (a q).z) ∨ (w + (a q).z + gap < z + (a p).z)

/-- The part `C` at the place `p` can go up as far as we like without touching `D` at the place
`q`. -/
def Over (C : Cells) (p : Place) (D : Cells) (q : Place) : Prop :=
  ∀ m : Int, 0 ≤ m → Apart C ⟨p.x, p.y, p.z + m⟩ D q

section Lift

variable {P : Type} {piece : P → Cells} {rank : P → Int} {N S : Int}

/-- The arrangement `a` with every piece of rank `t` or more lifted to its own height. -/
def lifted (rank : P → Int) (S : Int) (a : P → Place) (t : Int) : P → Place := fun p =>
  if t ≤ rank p then ⟨(a p).x, (a p).y, (a p).z + S * rank p⟩ else a p

/-- All pieces lie between the heights `-N` and `N`. -/
def Low (N : Int) (piece : P → Cells) (a : P → Place) : Prop :=
  ∀ p x y z, piece p x y z → -N ≤ z + (a p).z ∧ z + (a p).z ≤ N

theorem stride {S r r' : Int} (hS : 0 ≤ S) (h : r < r') : S * r + S ≤ S * r' := by
  have := Int.mul_le_mul_of_nonneg_left (show r + 1 ≤ r' by omega) hS
  rwa [Int.mul_add, Int.mul_one] at this

theorem lifted_clear {a : P → Place} {t : Int} (inj : ∀ p q, rank p = rank q → p = q)
    (low : Low N piece a) (hN : 0 ≤ N) (hS : 2 * N < S) (ht : 1 ≤ t)
    (apart : ∀ p q, p ≠ q → rank p < t → rank q < t → Apart (piece p) (a p) (piece q) (a q)) :
    Clear piece (lifted rank S a t) := by
  intro p q pq x y z hp hq
  simp only [lifted] at hp hq
  by_cases cp : t ≤ rank p
  · rw [if_pos cp] at hp
    have l := low _ _ _ _ hp
    simp only at l
    have s := stride (S := S) (by omega) (show 0 < rank p by omega)
    rw [Int.mul_zero] at s
    by_cases cq : t ≤ rank q
    · rw [if_pos cq] at hq
      have l' := low _ _ _ _ hq
      simp only at l'
      rcases Int.lt_or_gt_of_ne fun e => pq (inj p q e) with c | c
      · have := stride (S := S) (by omega) c
        omega
      · have := stride (S := S) (by omega) c
        omega
    · rw [if_neg cq] at hq
      have l' := low _ _ _ _ hq
      omega
  · rw [if_neg cp] at hp
    have l := low _ _ _ _ hp
    by_cases cq : t ≤ rank q
    · rw [if_pos cq] at hq
      have l' := low _ _ _ _ hq
      simp only at l'
      have s := stride (S := S) (by omega) (show 0 < rank q by omega)
      rw [Int.mul_zero] at s
      omega
    · rw [if_neg cq] at hq
      exact apart p q pq (by omega) (by omega) x y z hp hq

/-- The piece of rank `t` goes up when nothing of lower rank is above it. -/
theorem lift_next {a : P → Place} {t : Int} (inj : ∀ p q, rank p = rank q → p = q)
    (low : Low N piece a) (hN : 0 ≤ N) (hS : 2 * N < S) (ht : 1 ≤ t)
    (apart : ∀ p q, p ≠ q → rank p ≤ t → rank q ≤ t → Apart (piece p) (a p) (piece q) (a q))
    (over : ∀ p q, rank p = t → rank q < t → Over (piece p) (a p) (piece q) (a q)) :
    Steps piece (lifted rank S a (t + 1)) (lifted rank S a t) := by
  have clear : Clear piece (lifted rank S a (t + 1)) :=
    lifted_clear inj low hN hS (by omega) fun p q pq hp hq => apart p q pq (by omega) (by omega)
  have s0 := stride (S := S) (by omega) (show 0 < t by omega)
  rw [Int.mul_zero] at s0
  by_cases ex : ∃ p, rank p = t
  · obtain ⟨p, hp⟩ := ex
    -- the piece `p` at the height `m`, all others as before
    let f : Int → P → Place := fun m q =>
      if rank q = t then ⟨(a q).x, (a q).y, (a q).z + m⟩ else lifted rank S a (t + 1) q
    have f0 : f 0 = lifted rank S a (t + 1) := by
      funext q
      by_cases c : rank q = t
      · simp only [f, if_pos c, lifted, if_neg (show ¬ t + 1 ≤ rank q by omega), Int.add_zero]
      · simp only [f, if_neg c]
    have f1 : f (S * t) = lifted rank S a t := by
      funext q
      by_cases c : rank q = t
      · simp only [f, lifted, c, Int.le_refl, if_true]
      · simp only [f, if_neg c, lifted]
        by_cases d : t + 1 ≤ rank q
        · rw [if_pos d, if_pos (by omega)]
        · rw [if_neg d, if_neg (by omega)]
    have half : ∀ m : Int, 0 ≤ m → m ≤ S * t → ∀ q, rank q ≠ t →
        Apart (piece p) (f m p) (piece q) (f m q) := by
      intro m m0 m1 q hq x y z hp' hq'
      simp only [f, if_pos hp] at hp'
      simp only [f, if_neg hq, lifted] at hq'
      by_cases c : t + 1 ≤ rank q
      · rw [if_pos c] at hq'
        have l := low _ _ _ _ hp'
        have l' := low _ _ _ _ hq'
        have := stride (S := S) (by omega) (show t < rank q by omega)
        simp only at l l'
        omega
      · rw [if_neg c] at hq'
        exact over p q hp (by omega) m m0 x y z hp' hq'
    have all : ∀ m : Int, 0 ≤ m → m ≤ S * t → Clear piece (f m) := by
      intro m m0 m1 q r qr
      by_cases cq : rank q = t
      · obtain rfl := inj q p (by omega)
        exact half m m0 m1 r fun e => qr (inj _ _ (by omega))
      · by_cases cr : rank r = t
        · obtain rfl := inj r p (by omega)
          exact fun x y z h h' => half m m0 m1 q cq x y z h' h
        · have := clear q r qr
          simpa only [f, if_neg cq, if_neg cr] using this
    have run : ∀ m : Nat, (m : Int) ≤ S * t → Steps piece (f 0) (f m) := by
      intro m
      induction m with
      | zero => exact fun _ => .start (all 0 (by omega) (by omega))
      | succ m ih =>
        intro hm
        refine .slide p (ih (by omega)) ?_ (fun q hq => ?_) (all _ (by omega) hm)
        · simp only [f, if_pos hp, Face]
          omega
        · have : rank q ≠ t := fun e => hq (inj _ _ (by omega))
          simp only [f, if_neg this]
    have e := Int.toNat_of_nonneg (show 0 ≤ S * t by omega)
    have last := run (S * t).toNat (by omega)
    rwa [e, f0, f1] at last
  · have e : lifted rank S a t = lifted rank S a (t + 1) := by
      funext q
      simp only [lifted]
      have : rank q ≠ t := fun e => ex ⟨q, e⟩
      by_cases d : t + 1 ≤ rank q
      · rw [if_pos d, if_pos (by omega)]
      · rw [if_neg d, if_neg (by omega)]
    rw [e]
    exact .start clear

/-- The pieces of the ranks from `t` up to `t + k` go up one after another, the highest first. -/
theorem lift_all {a : P → Place} {t : Int} (inj : ∀ p q, rank p = rank q → p = q)
    (low : Low N piece a) (hN : 0 ≤ N) (hS : 2 * N < S) (ht : 1 ≤ t) (k : Nat)
    (apart : ∀ p q, p ≠ q → rank p < t + k → rank q < t + k →
      Apart (piece p) (a p) (piece q) (a q))
    (over : ∀ p q, t ≤ rank p → rank p < t + k → rank q < rank p →
      Over (piece p) (a p) (piece q) (a q)) :
    Steps piece (lifted rank S a (t + k)) (lifted rank S a t) := by
  induction k with
  | zero =>
    have e : t + ((0 : Nat) : Int) = t := by omega
    rw [e]
    exact .start (lifted_clear inj low hN hS ht fun p q pq hp hq =>
      apart p q pq (by omega) (by omega))
  | succ k ih =>
    have e : t + ((k + 1 : Nat) : Int) = (t + k) + 1 := by omega
    rw [e]
    exact (lift_next inj low hN hS (by omega)
      (fun p q pq hp hq => apart p q pq (by omega) (by omega))
      (fun p q hp hq => over p q (by omega) (by omega) (by omega))).trans
      (ih (fun p q pq hp hq => apart p q pq (by omega) (by omega))
        fun p q hp hp' hq => over p q hp (by omega) hq)

/-- A piece that is not lifted yet moves by one cell. -/
theorem move_low {a b : P → Place} {t : Int} (p : P) (hp : rank p < t)
    (face : Face (a p) (b p)) (same : ∀ q, q ≠ p → b q = a q)
    (ca : Clear piece (lifted rank S a t)) (cb : Clear piece (lifted rank S b t)) :
    Steps piece (lifted rank S a t) (lifted rank S b t) := by
  refine .slide p (.start ca) ?_ (fun q hq => ?_) cb
  · simp only [lifted, if_neg (show ¬ t ≤ rank p by omega)]
    exact face
  · simp only [lifted, same q hq]

/-- When every piece has its own height, the pieces lie far apart. -/
theorem lifted_spread {a : P → Place} (gap : Nat) (inj : ∀ p q, rank p = rank q → p = q)
    (low : Low N piece a) (hS : 2 * N + gap < S) (pos : ∀ p, 0 ≤ rank p) :
    Spread piece gap (lifted rank S a 1) := by
  have high : ∀ p, (lifted rank S a 1 p).z = (a p).z + S * rank p := by
    intro p
    simp only [lifted]
    by_cases c : 1 ≤ rank p
    · rw [if_pos c]
    · have := pos p
      rw [if_neg c, show rank p = 0 by omega, Int.mul_zero, Int.add_zero]
  intro p q pq x y z u v w hp hq
  rw [high, high]
  have l := low _ _ _ _ hp
  have l' := low _ _ _ _ hq
  rcases Int.lt_or_gt_of_ne fun e => pq (inj p q e) with c | c
  · have := stride (S := S) (by omega) c
    omega
  · have := stride (S := S) (by omega) c
    omega

end Lift

/-! ## The walls in three flat layers -/

/-- The part of the walls between two heights. -/
def Layer (N : Nat) (room : Cells) (lo hi : Int) : Cells := fun x y z =>
  Walls N room x y z ∧ lo ≤ z ∧ z ≤ hi

/-- A room cell above the height `3` has room cells under it, except over the stop of the key. -/
theorem room_down {n V x y z m : Int} (h : room n V x y m) (z3 : 3 ≤ z) (zm : z ≤ m) :
    room n V x y z ∨ (x = -2 ∧ z = V + 2 ∧ 4 * n + 1 ≤ y ∧ y ≤ 4 * n + 2) := by
  rcases h with h | h | h | h | h | h | h
  · exact .inl (.inl (by omega))
  · omega
  · omega
  · exact .inl (.inr (.inr (.inr (.inl (by omega)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl (by omega))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))
  · by_cases c : x = -2 ∧ z = V + 2 ∧ y ≤ 4 * n + 2
    · exact .inr (by omega)
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (by omega)))))))

section Layers

variable {n V : Int} {N : Nat}

theorem outside (hn : 0 ≤ n) (hV : 1 ≤ V) {x y z : Int} (hx : x.natAbs ≤ N) (hy : y.natAbs ≤ N)
    (hz : z.natAbs ≤ N) (no : ¬ (-5 ≤ x ∧ x ≤ 2 * V + 2 * n + 3 ∧ -4 ≤ y ∧ y ≤ 4 * n + 5 ∧
      -1 ≤ z ∧ z ≤ 2 * V + n + 3)) : Walls N (room n V) x y z :=
  ⟨⟨hx, hy, hz⟩, fun h => no (room_bound hn hV h)⟩

/-- The layer on top is one piece. -/
theorem lid_piece (hn : 0 ≤ n) (hV : 1 ≤ V) (hN : (N : Int) = 2 * V + 4 * n + 9) :
    OnePiece (Layer N (room n V) 3 N) := by
  have top : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N → Layer N (room n V) 3 N x y N :=
    fun x y hx hy => ⟨outside hn hV hx hy (by omega) (by omega), by omega, by omega⟩
  have up : ∀ x y z, Layer N (room n V) 3 N x y z → (∀ m, z < m → ¬ room n V x y m) →
      Path (Layer N (room n V) 3 N) ⟨x, y, z⟩ ⟨N, N, N⟩ := by
    intro x y z h free
    obtain ⟨⟨⟨hx, hy, _⟩, no⟩, z3, _⟩ := h
    refine ((Path.alongZ (b := N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, ?_⟩, by omega, by omega⟩).trans
      (.alongX (b := N) fun m hm => top _ _ (by omega) hy)).trans
      (.alongY (b := N) fun m hm => top _ _ (by omega) (by omega))
    by_cases e : m = z
    · rw [e]; exact no
    · exact free m (by omega)
  refine one_piece ⟨N, N, N⟩ (top _ _ (by simp) (by simp)) fun x y z cell => ?_
  by_cases c : x = -2 ∧ z = V + 2 ∧ 4 * n + 1 ≤ y ∧ y ≤ 4 * n + 2
  · obtain ⟨rfl, rfl, y1, y2⟩ := c
    have stop : ∀ m : Int, 4 * n ≤ m → m ≤ 4 * n + 2 →
        Layer N (room n V) 3 N (-2) m (V + 2) := by
      intro m m1 m2
      refine ⟨⟨⟨by omega, by omega, by omega⟩, fun r => ?_⟩, by omega, by omega⟩
      rcases r with r | r | r | r | r | r | r <;> omega
    refine (Path.alongY (b := 4 * n) fun m hm => stop m (by omega) (by omega)).trans
      (up _ _ _ (stop (4 * n) (by omega) (by omega)) fun m _ r => ?_)
    rcases r with r | r | r | r | r | r | r <;> omega
  · exact up x y z cell fun m hm r =>
      (room_down r cell.2.1 (by omega)).elim cell.1.2 c

/-- The layer at the bottom is one piece. -/
theorem base_piece (hn : 0 ≤ n) (hV : 1 ≤ V) (hN : (N : Int) = 2 * V + 4 * n + 9) :
    OnePiece (Layer N (room n V) (-N) (-1)) := by
  have bottom : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N →
      Layer N (room n V) (-N) (-1) x y (-N) :=
    fun x y hx hy => ⟨outside hn hV hx hy (by omega) (by omega), by omega, by omega⟩
  refine one_piece ⟨N, N, -N⟩ (bottom _ _ (by simp) (by simp)) fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, _⟩, no⟩, _, z1⟩ := cell
  refine ((Path.alongZ (b := -N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, ?_⟩, by omega, by omega⟩).trans
    (.alongX (b := N) fun m hm => bottom _ _ (by omega) hy)).trans
    (.alongY (b := N) fun m hm => bottom _ _ (by omega) (by omega))
  by_cases e : m = z
  · rw [e]; exact no
  · exact fun r => by have := room_bound hn hV r; omega

/-- From a wall cell beside the plates a way straight out to the side is free. -/
theorem way_side (hV : 1 ≤ V) {x y z : Int} (z0 : 0 ≤ z) (z2 : z ≤ 2) (no : ¬ room n V x y z) :
    (∀ m, x < m → ¬ room n V m y z) ∨ (∀ m, m < x → ¬ room n V m y z) ∨
    (∀ m, y < m → ¬ room n V x m z) := by
  by_cases c1 : x < 0
  · by_cases c2 : y % 4 = 0 ∧ 0 ≤ y ∧ y < 4 * n
    · have n1 : ¬ (y % 4 = 0 ∧ 0 ≤ y ∧ y < 4 * n ∧ -4 ≤ x ∧ 2 * x ≤ 4 * V + 6 + y ∧ 0 ≤ z ∧
        4 * z ≤ 4 * V + 12 + 4 * n - y) := fun h => no (.inl h)
      have : x < -4 := by omega
      clear n1
      refine .inr (.inl fun m hm r => ?_)
      rcases r with r | r | r | r | r | r | r <;> omega
    · refine .inr (.inl fun m hm r => ?_)
      rcases r with r | r | r | r | r | r | r <;> omega
  by_cases c2 : y % 4 = 0 ∧ 0 ≤ y ∧ y < 4 * n
  · have n1 : ¬ (y % 4 = 0 ∧ 0 ≤ y ∧ y < 4 * n ∧ -4 ≤ x ∧ 2 * x ≤ 4 * V + 6 + y ∧ 0 ≤ z ∧
      4 * z ≤ 4 * V + 12 + 4 * n - y) := fun h => no (.inl h)
    have : 4 * V + 6 + y < 2 * x := by omega
    clear n1
    refine .inl fun m hm r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases c3 : 2 * V - 2 < x
  · refine .inl fun m hm r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases c4 : y = 4 * n + 5
  · refine .inr (.inr fun m hm r => ?_)
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases c5 : y % 4 ≠ 0 ∧ -2 ≤ y ∧ y < 4 * n
  · have n2 : ¬ (y % 4 ≠ 0 ∧ -2 ≤ y ∧ y < 4 * n ∧ 0 ≤ x ∧ x ≤ 2 * V - 2 ∧ -1 ≤ z ∧ z ≤ 1) :=
      fun h => no (.inr (.inl h))
    have : z = 2 := by omega
    clear n2
    refine .inl fun m _ r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega
  by_cases c6 : y = 4 * n + 4
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) no
  · refine .inl fun m _ r => ?_
    rcases r with r | r | r | r | r | r | r <;> omega

/-- The layer in the middle is one piece. -/
theorem ring_piece (hn : 0 ≤ n) (hV : 1 ≤ V) (hN : (N : Int) = 2 * V + 4 * n + 9) :
    OnePiece (Layer N (room n V) 0 2) := by
  have face : ∀ x y z : Int, x.natAbs ≤ N → y.natAbs ≤ N → 0 ≤ z → z ≤ 2 →
      (x.natAbs = N ∨ y = N) → Layer N (room n V) 0 2 x y z :=
    fun x y z hx hy z0 z2 out =>
      ⟨outside hn hV hx hy (by omega) (by omega), z0, z2⟩
  have right : ∀ y z : Int, y.natAbs ≤ N → 0 ≤ z → z ≤ 2 →
      Path (Layer N (room n V) 0 2) ⟨N, y, z⟩ ⟨N, N, 0⟩ := fun y z hy z0 z2 =>
    (Path.alongZ (b := 0) fun m hm => face _ _ _ (by omega) hy (by omega) (by omega)
      (by omega)).trans
      (.alongY fun m hm => face _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  have back : ∀ x z : Int, x.natAbs ≤ N → 0 ≤ z → z ≤ 2 →
      Path (Layer N (room n V) 0 2) ⟨x, N, z⟩ ⟨N, N, 0⟩ := fun x z hx z0 z2 =>
    (Path.alongX (b := N) fun m hm => face _ _ _ (by omega) (by omega) z0 z2 (.inr rfl)).trans
      (right N z (by omega) z0 z2)
  refine one_piece ⟨N, N, 0⟩ (face _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp))
    fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, hz⟩, no⟩, z0, z2⟩ := cell
  rcases way_side hV z0 z2 no with free | free | free
  · refine (Path.alongX (b := N) fun m hm => ⟨⟨⟨by omega, hy, hz⟩, ?_⟩, z0, z2⟩).trans
      (right y z hy z0 z2)
    by_cases e : m = x
    · rw [e]; exact no
    · exact free m (by omega)
  · refine ((Path.alongX (b := -N) fun m hm => ⟨⟨⟨by omega, hy, hz⟩, ?_⟩, z0, z2⟩).trans
      (.alongY (b := N) fun m hm => face _ _ _ (by omega) (by omega) z0 z2 (by omega))).trans
      (back (-N) z (by omega) z0 z2)
    by_cases e : m = x
    · rw [e]; exact no
    · exact free m (by omega)
  · refine (Path.alongY (b := N) fun m hm => ⟨⟨⟨hx, by omega, hz⟩, ?_⟩, z0, z2⟩).trans
      (back x z hx z0 z2)
    by_cases e : m = y
    · rw [e]; exact no
    · exact free m (by omega)

end Layers

/-! ## Putting the box together -/

/-- The solids on the table: three layers of the walls and the loose parts. -/
inductive Piece (n : Nat) where
  | base
  | ring
  | lid
  | part (p : Part n)

/-- The shapes of the solids. The layers meet at two flat cuts. -/
def kit {n : Nat} (N : Nat) (room : Cells) (shape : Part n → Cells) : Piece n → Cells
  | .base => Layer N room (-N) (-1)
  | .ring => Layer N room 0 2
  | .lid => Layer N room 3 N
  | .part p => shape p

/-- The closed box with its loose parts at the places `a`. -/
def closed {n : Nat} (a : Part n → Place) : Piece n → Place
  | .part p => a p
  | _ => ⟨0, 0, 0⟩

/-- The order in which the solids go into the box. -/
def rank {n : Nat} : Piece n → Int
  | .base => 0
  | .part .comb => 1
  | .ring => 2
  | .part (.plate i) => 3 + i.val
  | .part .key => n + 3
  | .lid => n + 4

theorem rank_inj {n : Nat} : ∀ p q : Piece n, rank p = rank q → p = q := by
  intro p q h
  rcases p with _ | _ | _ | (i | _ | _) <;> rcases q with _ | _ | _ | (j | _ | _) <;>
    simp only [rank] at h <;> first | rfl | (exfalso; omega) | skip
  have : i = j := Fin.ext (by omega)
  rw [this]

theorem rank_pos {n : Nat} (p : Piece n) : 0 ≤ rank p := by
  rcases p with _ | _ | _ | (i | _ | _) <;> simp only [rank] <;> omega

section Kit

variable {n : Nat} {N : Nat} {room : Cells} {C : Part n → Cells}

/-- Parts that fit in the room do not touch the walls. -/
theorem layer_apart {lo hi : Int} {p : Part n} {a : Part n → Place}
    (fit : Fits room (C p) (a p)) : Apart (Layer N room lo hi) ⟨0, 0, 0⟩ (C p) (a p) := by
  intro x y z w c
  have := fit _ _ _ c
  simp only [Int.sub_add_cancel] at this
  simp only [Int.sub_zero] at w
  exact w.1.2 this

theorem layers_apart {l h l' h' : Int} (no : h < l' ∨ h' < l) :
    Apart (Layer N room l h) ⟨0, 0, 0⟩ (Layer N room l' h') ⟨0, 0, 0⟩ := by
  intro x y z w w'
  have := w.2
  have := w'.2
  omega

/-- Solids of the closed box share no cell when the loose parts among them fit together. -/
theorem kit_apart {a : Part n → Place} (A : Part n → Prop)
    (fit : ∀ p, A p → Fits room (C p) (a p))
    (apart : ∀ p q, A p → A q → p ≠ q → Apart (C p) (a p) (C q) (a q)) :
    ∀ p q, p ≠ q → (∀ r, p = .part r → A r) → (∀ r, q = .part r → A r) →
      Apart (kit N room C p) (closed a p) (kit N room C q) (closed a q) := by
  intro p q pq hp hq
  rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q
  · exact absurd rfl pq
  · exact layers_apart (by omega)
  · exact layers_apart (by omega)
  · exact layer_apart (fit q (hq q rfl))
  · exact layers_apart (by omega)
  · exact absurd rfl pq
  · exact layers_apart (by omega)
  · exact layer_apart (fit q (hq q rfl))
  · exact layers_apart (by omega)
  · exact layers_apart (by omega)
  · exact absurd rfl pq
  · exact layer_apart (fit q (hq q rfl))
  · exact (layer_apart (fit p (hp p rfl))).symm
  · exact (layer_apart (fit p (hp p rfl))).symm
  · exact (layer_apart (fit p (hp p rfl))).symm
  · exact apart p q (hp p rfl) (hq q rfl) fun e => pq (congrArg _ e)

end Kit

section Assembly

variable {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} {good : Int → Prop} {N : Nat}

/-- Every part inside the room can be lifted off the base. -/
theorem over_base {C : Cells} {p : Place} (hV : 1 ≤ V) (fit : Fits (room n V) C p) :
    Over C p (Layer N (room n V) (-N) (-1)) ⟨0, 0, 0⟩ := by
  intro m m0 x y z c w
  simp only at c w
  have f := fit _ _ _ c
  have b := room_bound (by omega) hV f
  obtain ⟨⟨_, no⟩, _, z1⟩ := w
  have e : z - (p.z + m) + p.z = z := by omega
  rw [e, Int.sub_add_cancel, Int.sub_add_cancel] at f
  simp only [Int.sub_zero] at no
  exact no f

/-- The lid can be lifted off a part that has no cell over the stop of the key. -/
theorem lid_over {C : Cells} {p : Place} (fit : Fits (room n V) C p)
    (free : ∀ y z, C (-2 - p.x) (y - p.y) z → 4 * (n : Int) + 1 ≤ y → y ≤ 4 * n + 2 → False) :
    Over (Layer N (room n V) 3 N) ⟨0, 0, 0⟩ C p := by
  intro m m0 x y z w c
  have f := fit _ _ _ c
  rw [Int.sub_add_cancel, Int.sub_add_cancel, Int.sub_add_cancel] at f
  simp only [Int.sub_zero] at w
  rcases room_down f w.2.1 (by omega) with r | ⟨rfl, _, y1, y2⟩
  · exact w.1.2 r
  · exact free _ _ c y1 y2

end Assembly

section Assembly

variable {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} {good : Int → Prop} {N : Nat}

/-- Below the docked comb there is only room, down to the height `0`. -/
theorem comb_low {n V v x y z m : Int} (v0 : 0 ≤ v) (v1 : v < V)
    (c : comb n V (x - 2 * v) (y - 1) z) (m0 : 0 ≤ m) (hm : m ≤ z) : room n V x y m := by
  obtain ⟨hx, c⟩ := c
  rcases c with c | c | c | c | c
  · omega
  · exact .inr (.inl (by omega))
  · exact .inl (by omega)
  · exact .inr (.inr (.inr (.inl (by omega))))
  · exact .inr (.inr (.inr (.inl (by omega))))

/-- The ring can be lifted off the docked comb. -/
theorem ring_over_comb {v : Int} (v0 : 0 ≤ v) (v1 : v < V) :
    Over (Layer N (room n V) 0 2) ⟨0, 0, 0⟩ (comb n V) ⟨2 * v, 1, 0⟩ := by
  intro m m0 x y z w c
  simp only [Int.sub_zero] at w c
  exact w.1.2 (comb_low v0 v1 c w.2.1 (by omega))

/-- The key can be lifted off the docked comb, because its sheet has a slot over the tooth. -/
theorem key_over_comb {v s : Int} (v0 : 0 ≤ v) (v1 : v < V) (gv : good v) (s0 : 0 ≤ s) :
    Over (key n V good) ⟨0, -0, s⟩ (comb n V) ⟨2 * v, 1, 0⟩ := by
  intro m m0 x y z k c
  simp only [Int.sub_zero, Int.neg_zero] at k c
  obtain ⟨hx, c⟩ := c
  rcases k with k | k | k | ⟨k, _, no⟩
  · omega
  · omega
  · omega
  · refine no ?_
    have e : x / 2 = v := by omega
    have : y = 4 * n + 4 ∧ z = V + 2 := by omega
    exact ⟨this.1, by omega, by omega, by omega, by omega, by rw [e]; exact gv⟩

/-- The key can be lifted off every plate. -/
theorem key_over_plate {E : Int → Bool → Prop} {s i b : Int} (b0 : 0 ≤ b)
    (i1 : i < n) : Over (key n V good) ⟨0, -0, s⟩ (plate n V i E) ⟨b, 0, 0⟩ := by
  intro m _ x y z k c
  simp only [Int.sub_zero, Int.neg_zero] at k c
  have c := c.1
  rcases k with k | k | k | ⟨k, _⟩ <;> omega

/-- A plate can be lifted out of its slot in the ring. -/
theorem plate_over_ring {E : Int → Bool → Prop} {i b : Int} (hV : 1 ≤ V) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (i0 : 0 ≤ i) (i1 : i < n) :
    Over (plate n V i E) ⟨b, 0, 0⟩ (Layer N (room n V) 0 2) ⟨0, 0, 0⟩ := by
  intro m _ x y z c w
  simp only [Int.sub_zero] at w c
  have c := c.1
  have := w.2
  exact w.1.2 (.inl (by omega))

/-- A plate can be lifted off the comb when the comb is not docked. -/
theorem plate_over_comb {E : Int → Bool → Prop} {i b h : Int} (i1 : i < n) :
    Over (plate n V i E) ⟨b, 0, 0⟩ (comb n V) ⟨h, 0, 0⟩ := by
  intro m m0 x y z c w
  simp only [Int.sub_zero] at w c
  have c := c.1
  obtain ⟨_, w⟩ := w
  rcases w with w | w | w | w | w <;> omega

theorem plate_over_plate {E F : Int → Bool → Prop} {i j b c : Int} (ij : i ≠ j) :
    Over (plate n V i E) ⟨b, 0, 0⟩ (plate n V j F) ⟨c, 0, 0⟩ := by
  intro m _ x y z h g
  have h := h.1
  have g := g.1
  simp only at h g
  omega

theorem layer_over_layer {l h l' h' : Int} (le : h' < l) :
    Over (Layer N (room n V) l h) ⟨0, 0, 0⟩ (Layer N (room n V) l' h') ⟨0, 0, 0⟩ := by
  intro m m0 x y z w w'
  have := w.2
  have := w'.2
  simp only at *
  omega

theorem key_over_ring {p : Place} (hp : 0 ≤ p.z) :
    Over (key n V good) p (Layer N (room n V) 0 2) ⟨0, 0, 0⟩ := by
  intro m m0 x y z k w
  have := w.2
  simp only at k this
  rcases k with k | k | k | ⟨k, _⟩ <;> omega

/-- All solids of the closed box are in the block. -/
theorem kit_low {C : Part n → Cells} {a : Part n → Place} (hV : 1 ≤ V)
    (hN : (N : Int) = 2 * V + 4 * n + 9) (fit : ∀ p, Fits (room n V) (C p) (a p)) :
    Low N (kit N (room n V) C) (closed a) := by
  intro p x y z h
  rcases p with _ | _ | _ | p
  · have := h.1.1
    have := h.2
    simp only [closed]
    omega
  · have := h.1.1
    have := h.2
    simp only [closed]
    omega
  · have := h.1.1
    have := h.2
    simp only [closed]
    omega
  · have := room_bound (by omega) hV (fit p _ _ _ h)
    simp only [closed]
    omega

end Assembly

section Chain

variable {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} {good : Int → Prop} {N : Nat}

/-- The comb is docked and the key is pulled back. -/
def ready (v : Int) (x : Fin n → Bool) : State n := ⟨x, 2 * v, 1, v, 0⟩

/-- The comb has let go as well. This is a state of the box without its key. -/
def loose (v : Int) (x : Fin n → Bool) : State n := ⟨x, 2 * v, 0, v, 0⟩

theorem ready_ok {v : Int} (v0 : 0 ≤ v) (v1 : v < V) (gv : good v) {x : Fin n → Bool}
    (dv : ∀ i, D v i (x i)) : Ok V D good (ready v x) := by
  have hv : 2 * v % 2 = 0 ∧ 2 * v / 2 = v := by omega
  exact ⟨by simp only [ready]; omega, by simp only [ready]; omega, Or.inr rfl, v0, v1, Or.inl rfl,
    fun _ => ⟨hv.1, by simpa only [ready, hv.2] using dv⟩, fun h => absurd rfl h,
    by simp [ready], fun _ => ⟨hv.1, by simpa only [ready, hv.2] using gv⟩⟩

theorem loose_ok {v : Int} (v0 : 0 ≤ v) (v1 : v < V) (gv : good v) {x : Fin n → Bool}
    (dv : ∀ i, D v i (x i)) : Ok V D good (⟨x, 2 * v, 0, v, 2⟩ : State n) :=
  ⟨by simp only; omega, by simp only; omega, Or.inl rfl, v0, v1, Or.inr (Or.inr rfl),
    fun h => absurd h (by simp), fun _ => ⟨gv, dv⟩, by simp, fun h => absurd h (by simp)⟩

theorem ok_legal (hV : 1 ≤ V) {t : State n} (ok : Ok V D good t) :
    Legal (room n V) (shape V D good) (arr t) :=
  (legal_iff hV _).2 ⟨t, ok, rfl⟩

/-- From the closed box with the comb docked and the key pulled back every solid can be taken
straight up and away. -/
theorem comes_apart (hV : 1 ≤ V) (hN : (N : Int) = 2 * V + 4 * n + 9) {v : Int} (v0 : 0 ≤ v)
    (v1 : v < V) (gv : good v) {x : Fin n → Bool} (dv : ∀ i, D v i (x i)) (gap : Nat) :
    ∃ b, Spread (kit N (room n V) (shape V D good)) gap b ∧
      Steps (kit N (room n V) (shape V D good)) (closed (arr (ready v x))) b := by
  have l1 := ok_legal hV (ready_ok (good := good) v0 v1 gv dv)
  have l0 := ok_legal hV (loose_ok (good := good) v0 v1 gv dv)
  have same : ∀ p : Part n, p ≠ .key →
      arr (⟨x, 2 * v, 0, v, 2⟩ : State n) p = arr (loose v x) p := by
    intro p hp
    cases p <;> first | rfl | exact absurd rfl hp
  have bits : ∀ i, 0 ≤ bit (x i) ∧ bit (x i) ≤ 1 := by
    intro i
    cases x i <;> simp [bit]
  generalize hK : kit N (room n V) (shape V D good) = K
  -- the two places of the closed box that are used
  have low1 : Low N K (closed (arr (ready v x))) := hK ▸ kit_low hV hN l1.1
  have low0 : Low N K (closed (arr (loose v x))) := by
    intro p
    by_cases hp : p = .part .comb
    · subst hp
      have := (hK ▸ kit_low hV hN l0.1 : Low N K _) (.part .comb)
      exact this
    · have e : closed (arr (loose v x)) p = closed (arr (ready v x)) p := by
        rcases p with _ | _ | _ | (i | _ | _) <;> first | rfl | exact absurd rfl hp
      rw [e]
      exact low1 p
  have apart1 : ∀ p q, p ≠ q →
      Apart (K p) (closed (arr (ready v x)) p) (K q) (closed (arr (ready v x)) q) := by
    intro p q pq
    rw [← hK]
    exact kit_apart (fun _ => True) (fun p _ => l1.1 p) (fun p q _ _ h => l1.2 p q h) p q pq
      (fun _ _ => trivial) fun _ _ => trivial
  have apart0 : ∀ p q, p ≠ q → rank p < (n : Int) + 3 → rank q < (n : Int) + 3 →
      Apart (K p) (closed (arr (loose v x)) p) (K q) (closed (arr (loose v x)) q) := by
    intro p q pq hp hq
    rw [← hK]
    refine kit_apart (fun p => p ≠ .key) (fun p h => same p h ▸ l0.1 p)
      (fun p q h h' e => same p h ▸ same q h' ▸ l0.2 p q e) p q pq ?_ ?_
    · rintro r rfl rfl
      simp only [rank] at hp
      omega
    · rintro r rfl rfl
      simp only [rank] at hq
      omega
  have face : Face (closed (arr (ready v x)) (.part .comb)) (closed (arr (loose v x)) (.part .comb)) := by
    simp [Face, closed, arr, ready, loose]
  have others : ∀ q : Piece n, q ≠ .part .comb →
      closed (arr (loose v x)) q = closed (arr (ready v x)) q := by
    intro q hq
    rcases q with _ | _ | _ | (i | _ | _) <;> first | rfl | exact absurd rfl hq
  -- the order in which the solids leave
  have hN0 : (0 : Int) ≤ N := by omega
  generalize hS : 2 * (N : Int) + gap + 1 = S
  have hS2 : 2 * (N : Int) < S := by omega
  have top : lifted rank S (closed (arr (ready v x))) ((n : Int) + 3 + (2 : Nat)) =
      closed (arr (ready v x)) := by
    funext p
    refine if_neg ?_
    rcases p with _ | _ | _ | (i | _ | _) <;> simp only [rank] <;> omega
  have first : Steps K (lifted rank S (closed (arr (ready v x))) ((n : Int) + 3 + (2 : Nat)))
      (lifted rank S (closed (arr (ready v x))) ((n : Int) + 3)) := by
    refine lift_all rank_inj low1 hN0 hS2 (by omega) 2 (fun p q h _ _ => apart1 p q h) ?_
    intro p q hp _ hq
    rw [← hK]
    rcases p with _ | _ | _ | (i | _ | _)
    · simp only [rank] at hp; omega
    · simp only [rank] at hp; omega
    · rcases q with _ | _ | _ | q
      · exact layer_over_layer (by omega)
      · exact layer_over_layer (by omega)
      · exact absurd hq (Int.lt_irrefl _)
      · refine lid_over (l1.1 q) fun y z c y1 y2 => ?_
        rcases q with j | _ | _
        · have c := c.1
          simp only [closed, arr] at c
          omega
        · have c := c.1
          simp only [closed, arr, ready] at c
          omega
        · simp only [closed, arr, ready] at c
          rcases c with c | c | c | ⟨c, _⟩ <;> omega
    · simp only [rank] at hp; omega
    · simp only [rank] at hp; omega
    · rcases q with _ | _ | _ | (j | _ | _)
      · exact over_base hV (l1.1 .key)
      · exact key_over_ring v0
      · simp only [rank] at hq; omega
      · exact key_over_plate (bits j).1 (by omega)
      · exact key_over_comb v0 v1 gv v0
      · exact absurd hq (Int.lt_irrefl _)
  have second : Steps K (lifted rank S (closed (arr (ready v x))) ((n : Int) + 3))
      (lifted rank S (closed (arr (loose v x))) ((n : Int) + 3)) :=
    move_low (.part .comb) (by simp only [rank]; omega) face others
      (lifted_clear rank_inj low1 hN0 hS2 (by omega) fun p q h _ _ => apart1 p q h)
      (lifted_clear rank_inj low0 hN0 hS2 (by omega) apart0)
  have third : Steps K (lifted rank S (closed (arr (loose v x))) (3 + (n : Nat)))
      (lifted rank S (closed (arr (loose v x))) 3) := by
    refine lift_all rank_inj low0 hN0 hS2 (by omega) n
      (fun p q h hp hq => apart0 p q h (by omega) (by omega)) ?_
    intro p q hp hp' hq
    rw [← hK]
    rcases p with _ | _ | _ | (i | _ | _)
    · simp only [rank] at hp; omega
    · simp only [rank] at hp; omega
    · simp only [rank] at hp'; omega
    · rcases q with _ | _ | _ | (j | _ | _)
      · exact over_base hV (l0.1 (.plate i))
      · exact plate_over_ring hV (bits i).1 (bits i).2 (by omega) (by omega)
      · simp only [rank] at hq; omega
      · refine plate_over_plate fun e => ?_
        simp only [rank] at hq
        omega
      · exact plate_over_comb (by omega)
      · simp only [rank] at hq; omega
    · simp only [rank] at hp; omega
    · simp only [rank] at hp'; omega
  have fourth : Steps K (lifted rank S (closed (arr (loose v x))) 3)
      (lifted rank S (closed (arr (ready v x))) 3) :=
    (move_low (.part .comb) (by simp only [rank]; omega) face others
      (lifted_clear rank_inj low1 hN0 hS2 (by omega) fun p q h _ _ => apart1 p q h)
      (lifted_clear rank_inj low0 hN0 hS2 (by omega) fun p q h hp hq =>
        apart0 p q h (by omega) (by omega))).symm
  have fifth : Steps K (lifted rank S (closed (arr (ready v x))) (1 + (2 : Nat)))
      (lifted rank S (closed (arr (ready v x))) 1) := by
    refine lift_all rank_inj low1 hN0 hS2 (by omega) 2 (fun p q h _ _ => apart1 p q h) ?_
    intro p q hp hp' hq
    rw [← hK]
    rcases p with _ | _ | _ | (i | _ | _)
    · simp only [rank] at hp; omega
    · rcases q with _ | _ | _ | (j | _ | _)
      · exact layer_over_layer (by omega)
      · exact absurd hq (Int.lt_irrefl _)
      · simp only [rank] at hq; omega
      · simp only [rank] at hq; omega
      · exact ring_over_comb v0 v1
      · simp only [rank] at hq; omega
    · simp only [rank] at hp'; omega
    · simp only [rank] at hp'; omega
    · rcases q with _ | _ | _ | (j | _ | _)
      · exact over_base hV (l1.1 .comb)
      · simp only [rank] at hq; omega
      · simp only [rank] at hq; omega
      · simp only [rank] at hq; omega
      · exact absurd hq (Int.lt_irrefl _)
      · simp only [rank] at hq; omega
    · simp only [rank] at hp'; omega
  rw [top] at first
  rw [Int.add_comm 3 (n : Int)] at third
  refine ⟨_, lifted_spread (S := S) gap rank_inj low1 (by omega) rank_pos, ?_⟩
  exact (((first.trans second).trans third).trans fourth).trans fifth

end Chain

section Steps

variable {n : Nat} {V : Int} {D : Int → Fin n → Bool → Prop} {good : Int → Prop} {N : Nat}

theorem closed_clear (hV : 1 ≤ V) {t : State n} (ok : Ok V D good t) :
    Clear (kit N (room n V) (shape V D good)) (closed (arr t)) := by
  have l := ok_legal hV ok
  exact fun p q pq => kit_apart (fun _ => True) (fun p _ => l.1 p) (fun p q _ _ h => l.2 p q h)
    p q pq (fun _ _ => trivial) fun _ _ => trivial

/-- A hidden move of the closed box pushes one loose part by one cell. -/
theorem Hid.steps (hV : 1 ≤ V) {t u : State n} (h : Hid V D good t u) :
    Steps (kit N (room n V) (shape V D good)) (closed (arr t)) (closed (arr u)) := by
  induction h with
  | refl ok => exact .start (closed_clear hV ok)
  | @step u w _ near ok ih =>
    obtain ⟨x, h1, c, s, k⟩ := u
    obtain ⟨x', h1', c', s', k'⟩ := w
    obtain ⟨ex, e⟩ := near
    simp only at ex e
    subst ex
    by_cases a : h1' = h1 ∧ c' = c
    · refine ih.slide (.part .key) ?_ ?_ (closed_clear hV ok)
      · simp only [Face, closed, arr]
        omega
      · intro q hq
        obtain ⟨rfl, rfl⟩ := a
        rcases q with _ | _ | _ | (i | _ | _) <;> first | rfl | exact absurd rfl hq
    · have a2 : s' = s ∧ k' = k := by omega
      refine ih.slide (.part .comb) ?_ ?_ (closed_clear hV ok)
      · simp only [Face, closed, arr]
        omega
      · intro q hq
        obtain ⟨rfl, rfl⟩ := a2
        rcases q with _ | _ | _ | (i | _ | _) <;> first | rfl | exact absurd rfl hq

/-- The box with any legal position inside can be put together from solids that lie as far
apart as we like. -/
theorem box_opens (hV : 1 ≤ V) (hN : (N : Int) = 2 * V + 4 * n + 9)
    {R : (Fin n → Bool) → Prop} (d : Docks V D) {a : Part n → Place}
    (l : Legal (room n V) (shape V D (Good D R)) a) (gap : Nat) :
    ∃ b, Spread (kit N (room n V) (shape V D (Good D R))) gap b ∧
      Steps (kit N (room n V) (shape V D (Good D R))) b (closed a) := by
  obtain ⟨t, ok, rfl⟩ := (legal_iff hV a).1 l
  obtain ⟨v, v0, v1, gv, dv, _⟩ := d.pair ok.fit ok.fit (.inl rfl)
  obtain ⟨b, far, way⟩ := comes_apart (N := N) hV hN v0 v1 gv dv gap
  have here := to_rest ok v0 v1 gv dv
  have there := to_rest (ready_ok v0 v1 gv dv) v0 v1 gv dv
  exact ⟨b, far, ((here.trans there.symm).steps hV |>.trans way).symm⟩

end Steps

/-! ## The theorem -/

/-- The room is closed. It lies inside a solid block and does not reach the surface of the block.
The walls around it are one piece. Two flat cuts divide them into three layers, and every layer is
one piece as well. -/
def Boxed (N : Nat) (room : Cells) : Prop :=
  (∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N) ∧
    OnePiece (Walls N room) ∧ OnePiece (Layer N room (-N) (-1)) ∧
    OnePiece (Layer N room 0 2) ∧ OnePiece (Layer N room 3 N)

/-- **One box for every puzzle.** One box with `n` plates and a comb is enough for every set `R` of
positions of `n` pieces with two places each. Only the key depends on `R`. The box shows exactly
the positions in `R`, and its plates can move exactly as the puzzle allows, move for move. The
closed box can be put together from single pieces that start as far apart as we like. -/
theorem universal_box (n : Nat) :
    ∃ (N : Nat) (space : Cells) (plates : Fin n → Cells) (comb : Cells),
      Boxed N space ∧ (∀ i, OnePiece (plates i)) ∧ OnePiece comb ∧
      ∀ R : (Fin n → Bool) → Prop, ∃ key : Cells, OnePiece key ∧
        (∀ a, Legal space (parts plates comb key) a → ∃ x, R x ∧ Reads a x) ∧
        (∀ x, R x → ∃ a, Legal space (parts plates comb key) a ∧ Reads a x) ∧
        (∀ a b x y k, Legal space (parts plates comb key) a →
          Legal space (parts plates comb key) b → Reads a x → Reads b y →
          (Play space (parts plates comb key) a k b ↔ Route R x k y)) ∧
        ∀ a, Legal space (parts plates comb key) a → ∀ gap : Nat, ∃ far,
          Spread (kit N space (parts plates comb key)) gap far ∧
          Steps (kit N space (parts plates comb key)) far (closed a) := by
  have d := docks n
  have hV : (1 : Int) ≤ (pairs n).length := by have := d.pos; omega
  refine ⟨2 * (pairs n).length + 4 * n + 9, room n (pairs n).length,
    fun i => plate n (pairs n).length i fun v b => Dock v i b, comb n (pairs n).length, ?_,
    fun i => plate_piece _ hV (by omega) (by omega),
    comb_piece (by omega) hV, fun R => ⟨key n (pairs n).length (Good Dock R),
      key_piece _ (by omega) hV, ?_⟩⟩
  · refine ⟨fun x y z h => ?_, walls_piece (by omega) hV (by omega),
      base_piece (by omega) hV (by omega), ring_piece (by omega) hV (by omega),
      lid_piece (by omega) hV (by omega)⟩
    have := room_bound (by omega) hV h
    omega
  · have e : parts (fun i : Fin n => plate n (pairs n).length i fun v b => Dock v i b)
        (comb n (pairs n).length) (key n (pairs n).length (Good Dock R)) =
        shape (n := n) (pairs n).length Dock (Good Dock R) := by
      funext p
      cases p <;> rfl
    rw [e]
    obtain ⟨shows, all, play⟩ := same_puzzle d R
    exact ⟨shows, all, play, fun a l gap => box_opens hV (by omega) d l gap⟩

end UniversalBox

#print axioms UniversalBox.universal_box
