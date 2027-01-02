-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import OneLatch

namespace LatchBox

open PlatesOnRods

/-! ### Two more parts for any box -/

/-- The two parts of the chamber. -/
inductive Extra
  | pawl
  | lifter
  deriving DecidableEq

open Extra

/-- The box `B` with more hollow and two more parts. The other parts stay as they are. -/
def addOn (B : Box V) (room pawl lifter : Solid) : Box V where
  Part := B.Part ⊕ Extra
  hollow x y z := B.hollow x y z ∨ room x y z
  shape
    | .inl p => B.shape p
    | .inr .pawl => pawl
    | .inr .lifter => lifter
  shown v := .inl (B.shown v)

/-- What is left of an arrangement when the two new parts are dropped. -/
def old (a : Q ⊕ Extra → Place) : Q → Place := fun q => a (.inl q)

/-- The old parts are arranged like `a`. The pawl is up when `p` holds, and the lifter is up when `e`
holds. -/
def stand (a : Q → Place) (p e : Bool) : Q ⊕ Extra → Place
  | .inl q => a q
  | .inr .pawl => (0, 0, bit p)
  | .inr .lifter => (0, 0, bit e)

theorem old_stand (a : Q → Place) (p e : Bool) : old (stand a p e) = a := rfl

/-- The plate `q` is in. -/
def In (a : Q → Place) (q : Q) : Prop := (a q).2.1 = 1

instance (a : Q → Place) (q : Q) : Decidable (In a q) := inferInstanceAs (Decidable (_ = _))

/-- **What the chamber does.** `Old` tells which arrangements of the old parts fit, and `New` tells
which arrangements of all parts fit. The pawl and the lifter have two places each. The pawl is down
only while the plate `l` is in and the lifter is down. The lifter is up only while the plate `b` is
in. The old parts notice nothing else. -/
structure Keeps (Old : (Q → Place) → Prop) (New : (Q ⊕ Extra → Place) → Prop) (l b : Q) : Prop where
  stands : ∀ a, New a → ∃ p e, a = stand (old a) p e
  fits : ∀ a p e, New (stand a p e) ↔
    Old a ∧ (p = false → In a l ∧ e = false) ∧ (e = true → In a b)

/-- `y` lies between the layers of the two plates. -/
def Between (i j y : Int) : Prop :=
  (3 * i + 1 ≤ y ∧ y ≤ 3 * j + 1) ∨ (3 * j + 1 ≤ y ∧ y ≤ 3 * i + 1)

/-- The pawl in its lower place. A finger points down into the layer of the latch. Above the plates a
bar leads from the finger to the layer of the button. -/
def pawlShape (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 3 + D.plates - i ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ z = D.plates + 6) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ z = D.plates + 6)

/-- The lifter in its lower place. It is a hook in the layer of the button. The short end stands under
the plate of the button, and the long end stands under the bar of the pawl. -/
def lifterShape (D : Plan) (j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ z = -4) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 5)

/-- The hollow of the chamber. It is the room that the two parts need for their two places. -/
def chamberRoom (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 4 + D.plates - i ≤ z ∧ z ≤ D.plates + 7) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -3) ∨
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2)


/-! ### Where the parts can be -/

/-- A solid that lies in a hollow lies there with every one of its cubes. -/
theorem at_cell {s t : Solid} {d : Place} (h : ∀ x y z, Covers s d x y z → t x y z) {x y z : Int}
    (hs : s x y z) : t (x + d.1) (y + d.2.1) (z + d.2.2) := by
  refine h _ _ _ ?_
  unfold Covers
  rw [Int.add_sub_cancel, Int.add_sub_cancel, Int.add_sub_cancel]
  exact hs

/-- The old hollow ends at the right side, and it is not very high. -/
theorem old_bounds {D : Plan} {x y z : Int} (h : D.hollow x y z) :
    x ≤ 8 * D.rods ∧ -1 ≤ z ∧ z ≤ D.plates + 3 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Between two plates the old hollow has windows only. -/
theorem old_row {D : Plan} {x y z : Int} (h : D.hollow x y z) (hy : y % 3 = 0) :
    0 ≤ x ∧ x < 8 * D.rods ∧ 0 ≤ z ∧ z ≤ 1 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- To the left of the windows the old hollow consists of the chambers of the plates. -/
theorem old_left {D : Plan} {x y z : Int} (h : D.hollow x y z) (hx : x < 0) :
    0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ -1 - y / 3 ≤ x ∧ -1 ≤ z ∧ z ≤ 3 + D.plates - y / 3 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  all_goals exfalso; omega

/-- At the ends of the box and between the plates the old hollow has windows only. -/
theorem old_window {D : Plan} {x y z : Int} (h : D.hollow x y z)
    (hy : y = 0 ∨ y ≤ -2 ∨ 3 * D.plates + 2 ≤ y) : D.window x z := by
  unfold Plan.hollow at h
  rcases h with h | h | h | h | h
  · exfalso; omega
  · exact h.2.2.2
  · exfalso; omega
  · exact h.2.2
  · exact h.2.2

section room

variable {D : Plan} {i j : Int}

/-- The new room lies behind the right side. -/
theorem room_bounds {x y z : Int} (h : chamberRoom D i j x y z) :
    8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- The new room does not reach the ends of the box. -/
theorem room_deep (hi : 0 ≤ i ∧ i < D.plates) (hj : 0 ≤ j ∧ j < D.plates) {x y z : Int}
    (h : chamberRoom D i j x y z) : 1 ≤ y ∧ y ≤ 3 * D.plates - 2 := by
  unfold chamberRoom Between at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- Only the room for the bar leads across the layers between the plates. -/
theorem room_row {x y z : Int} (h : chamberRoom D i j x y z) (hy : y % 3 = 0) :
    x = 8 * D.rods + 2 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7 := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Above the plates the new room is the room for the pawl, and the long end of the lifter stands in
it. -/
theorem room_top {x y z : Int} (h : chamberRoom D i j x y z) (hz : D.plates + 6 ≤ z) :
    z ≤ D.plates + 7 ∧ (x ≠ 8 * D.rods + 2 → y = 3 * i + 1) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- Below the plates the new room is the room for the lifter. -/
theorem room_low (hi : i < D.plates) {x y z : Int} (h : chamberRoom D i j x y z) (hz : z ≤ -2) :
    -4 ≤ z ∧ y = 3 * j + 1 ∧ (x = 8 * D.rods + 1 → z ≤ -3) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- In the middle column of the new room there is no high place. -/
theorem room_middle {x y z : Int} (h : chamberRoom D i j x y z) (hx : x = 8 * D.rods + 1) :
    (y = 3 * i + 1 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨ (y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -3) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h
  · exfalso; omega
  · exact .inl ⟨h.2.2.1, h.2.2.2⟩
  · exfalso; omega
  · exfalso; omega
  · exact .inr ⟨h.2.2.1, h.2.2.2⟩
  · exfalso; omega

/-- In the last column of the new room there is a high place only in the layer of the button. -/
theorem room_last {x y z : Int} (h : chamberRoom D i j x y z) (hx : x = 8 * D.rods + 2) :
    y = 3 * j + 1 ∨ (D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h
  · exfalso; omega
  · exact .inr h.2.2.2
  · exact .inr h.2.2
  · exact .inl h.2.1
  · exact .inl h.2.2.1
  · exfalso; omega

axiom pawl_place (hi : 0 ≤ i ∧ i < D.plates) (ne : i ≠ j) (d : Place)
    (h : ∀ x y z, Covers (pawlShape D i j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1)

axiom lifter_place (hi : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (lifterShape D j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1)

/-- A plate has a full left end, a full right end and full columns near them. -/
theorem plate_edge {k : Int} (k0 : 0 ≤ k) {x z : Int}
    (hx : x = -1 - k ∨ x = 8 * D.rods - 1 ∨ x = 8 * D.rods) (z0 : -1 ≤ z)
    (z1 : z ≤ 3 + D.plates - k) : D.plate k x (3 * k + 1) z := by
  refine ⟨rfl, ?_, ?_, z0, z1, ?_⟩
  · omega
  · omega
  · rcases hx with h | h | h
    · exact .inl (by omega)
    · by_cases m : x < 0
      · exact .inl m
      · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
    · exact .inr (.inl h)

/-- **A plate can't use the new room.** It has the two places that it had before. -/
theorem plate_new {k : Int} (hk : 0 ≤ k ∧ k < D.plates) (d : Place)
    (h : ∀ x y z, Covers (D.plate k) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have go := fun {x y z} => at_cell (x := x) (y := y) (z := z) h
  simp only at go ⊢
  have high : -1 ≤ 3 + (D.plates : Int) - k := by omega
  have middle : ¬ ∃ x, (x = 8 * (D.rods : Int) - 1 ∨ x = 8 * D.rods) ∧ x + dx = 8 * D.rods + 1 := by
    rintro ⟨x, hx, e⟩
    have hx' : x = -1 - k ∨ x = 8 * (D.rods : Int) - 1 ∨ x = 8 * D.rods := .inr hx
    have low := go (plate_edge hk.1 hx' (Int.le_refl (-1)) high)
    have top := go (plate_edge hk.1 hx' high (Int.le_refl _))
    have low := low.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have top := top.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have a := room_middle low e
    have b := room_middle top e
    omega
  by_cases pos : 1 ≤ dx
  · exfalso
    have low := go (plate_edge hk.1 (.inr (.inr rfl)) (Int.le_refl (-1)) high)
    have low := low.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have a := room_bounds low
    by_cases one : dx = 1
    · exact middle ⟨8 * D.rods, .inr rfl, by omega⟩
    · exact middle ⟨8 * D.rods - 1, .inl rfl, by omega⟩
  · have low := go (plate_edge hk.1 (.inl rfl) (Int.le_refl (-1)) high)
    have top := go (plate_edge hk.1 (.inl rfl) high (Int.le_refl _))
    have low := low.resolve_right fun new => by
      have := (room_bounds new).1
      omega
    have top := top.resolve_right fun new => by
      have := (room_bounds new).1
      omega
    have a := old_left low (by omega)
    have b := old_left top (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A rod is seven cubes wide at most. -/
theorem rod_span {r x y z : Int} (h : D.rod r x y z) : 8 * r ≤ x ∧ x ≤ 8 * r + 6 := by
  obtain ⟨-, h | h | h | h⟩ := h
  · have := h.1
    omega
  · have := h.2
    omega
  · have := h.2
    omega
  · have := h.2.2
    omega

/-- **A rod can't use the new room.** Its long core always passes a window or ends in a well, so the
rod stays to the left of the new room. -/
theorem rod_new (hi : 0 ≤ i ∧ i < D.plates) (hj : 0 ≤ j ∧ j < D.plates) {r : Int}
    (hr : 0 ≤ r ∧ r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z := by
  have core : ∃ y, -1 - r ≤ y ∧ y ≤ 3 * D.plates + D.rods - r ∧
      (y + d.2.1 = 0 ∨ y + d.2.1 ≤ -2 ∨ 3 * (D.plates : Int) + 2 ≤ y + d.2.1) := by
    by_cases a : -1 - r + d.2.1 ≤ -2
    · exact ⟨-1 - r, by omega, by omega, .inr (.inl a)⟩
    · by_cases b : -1 - r + d.2.1 ≤ 0
      · exact ⟨-d.2.1, by omega, by omega, .inl (by omega)⟩
      · exact ⟨3 * D.plates + D.rods - r, by omega, by omega, .inr (.inr (by omega))⟩
  obtain ⟨y, y0, y1, hy⟩ := core
  have cell : D.rod r (8 * r + 2) y 0 := ⟨rfl, .inl ⟨rfl, y0, y1⟩⟩
  have win := (at_cell h cell).resolve_right fun new => by
    have := room_deep hi hj new
    omega
  have win := old_window win hy
  unfold Plan.window at win
  intro u v w c
  refine (h u v w c).resolve_right fun new => ?_
  have a := rod_span c
  have b := (room_bounds new).1
  omega

axiom pawl_in (hi : 0 ≤ i ∧ i < D.plates) (p : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z) :
    D.hollow x y z ∨ chamberRoom D i j x y z

axiom lifter_in (hj : 0 ≤ j ∧ j < D.plates) (e : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z) :
    D.hollow x y z ∨ chamberRoom D i j x y z

axiom pawl_plate {k : Int} (k0 : 0 ≤ k) (p s : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z) (h' : Covers (D.plate k) (0, bit s, 0) x y z) :
    k = i ∧ p = false ∧ s = false

axiom lifter_plate {k : Int} (e s : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z)
    (h' : Covers (D.plate k) (0, bit s, 0) x y z) : k = j ∧ e = true ∧ s = false

axiom pawl_lifter (ne : i ≠ j) (hi : i < D.plates) (p e : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z)
    (h' : Covers (lifterShape D j) (0, 0, bit e) x y z) : p = false ∧ e = true

axiom pawl_rod {r : Int} (hr : r < D.rods) (p : Bool) (u v : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z)
    (h' : Covers (D.rod r) (bit u, 0, bit v) x y z) : False

axiom lifter_rod {r : Int} (hr : r < D.rods) (e : Bool) (u v : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z)
    (h' : Covers (D.rod r) (bit u, 0, bit v) x y z) : False

end room
/-- The box of a list of rules with the chamber for the plates `l` and `b`. -/
def latched (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Box V :=
  addOn (build code N F) (chamberRoom (plan code N F) (code l) (code b))
    (pawlShape (plan code N F) (code l) (code b)) (lifterShape (plan code N F) (code b))

/-- **The general lemma, as a statement.** In the box with the chamber the pawl and the lifter have
two places each, the pawl keeps the plate `l` and the lifter needs the plate `b`, and the old parts
have exactly their old places. -/
def ChamberWorks (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Prop :=
  Keeps (build code N F).Fits (latched code N F l b).Fits (.inl l) (.inl b)

/-- A plate fits into the old hollow in both places. -/
theorem plate_in {D : Plan} {k : Int} (hk : 0 ≤ k ∧ k < D.plates) {d : Place}
    (hd : d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0) {x y z : Int}
    (h : Covers (D.plate k) d x y z) : D.hollow x y z := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  refine .inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A cell of a part that is moved up by `t`. -/
theorem covers_up {s : Solid} {x y z t : Int} (h : s x y (z - t)) : Covers s (0, 0, t) x y z := by
  unfold Covers
  simp only [Int.sub_zero]
  exact h

section works

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))} {l b : V ⊕ H}

/-- **The chamber works, for every box of plates and rods.** Take any list of rules with at most three
pieces each, and any two different plates `l` and `b`. In the box with the chamber every arrangement
that fits has the pawl and the lifter in one of two places each. Without them it is an arrangement of
the old box. The pawl is down only while `l` is in and the lifter is down, and the lifter is up only
while `b` is in. There are no other conditions. -/
theorem chamber_works (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) (ne : l ≠ b) : ChamberWorks code N F l b := by
  have plate : ∀ k, 0 ≤ (code k : Int) ∧ (code k : Int) < (plan code N F).plates := fun k =>
    ⟨Int.ofNat_nonneg _, Int.ofNat_lt.2 (lt k)⟩
  have rod : ∀ r : Fin F.length, 0 ≤ (r.val : Int) ∧ (r.val : Int) < (plan code N F).rods := fun r =>
    ⟨Int.ofNat_nonneg _, Int.ofNat_lt.2 r.isLt⟩
  have ne' : (code l : Int) ≠ code b := fun h => ne (inj _ _ (Int.ofNat.inj h))
  constructor
  · intro a ok
    have hp := pawl_place (plate l) ne' (a (.inr .pawl)) fun x y z c =>
      ok.inside (.inr .pawl) x y z c
    have he := lifter_place (plate l).2 (a (.inr .lifter)) fun x y z c =>
      ok.inside (.inr .lifter) x y z c
    refine ⟨decide ((a (.inr .pawl)).2.2 = 1), decide ((a (.inr .lifter)).2.2 = 1), ?_⟩
    funext r
    rcases r with q | _ | _
    · rfl
    · exact Prod.ext hp.1 (Prod.ext hp.2.1 (bit_of hp.2.2))
    · exact Prod.ext he.1 (Prod.ext he.2.1 (bit_of he.2.2))
  · intro a p e
    constructor
    · intro ok
      have o : (build code N F).Fits a := by
        refine ⟨fun q x y z c => ?_, fun q r ne x y z c c' =>
          ok.apart (.inl q) (.inl r) (fun h => ne (Sum.inl.inj h)) x y z c c'⟩
        cases q with
        | inl k =>
          exact plate_in (plate k) (plate_new (plate k) (a (.inl k)) fun x y z c =>
            ok.inside (.inl (.inl k)) x y z c) c
        | inr r =>
          exact rod_new (plate l) (plate b) (rod r) (a (.inr r)) (fun x y z c =>
            ok.inside (.inl (.inr r)) x y z c) x y z c
      obtain ⟨s, w, ea, -⟩ := (fits_iff inj lt small a).1 o
      have at_plate : ∀ k, a (.inl k) = (0, bit (s k), 0) := fun k => by rw [ea]; rfl
      have out : ∀ k, ¬ In a (.inl k) → a (.inl k) = (0, 0, 0) := by
        intro k no
        rw [at_plate]
        cases hs : s k with
        | false => rfl
        | true =>
          refine absurd ?_ no
          show (a (.inl k)).2.1 = 1
          rw [at_plate, hs]
          rfl
      have full : ∀ k (z : Int), -1 ≤ z → z ≤ 3 + (plan code N F).plates - code k →
          ¬ In a (.inl k) → Covers ((build code N F).shape (.inl k)) (a (.inl k))
            (8 * (plan code N F).rods) (3 * code k + 1) z := by
        intro k z z0 z1 no
        rw [out k no]
        refine covers_up ?_
        rw [Int.sub_zero]
        exact plate_edge (D := plan code N F) (plate k).1 (.inr (.inr rfl)) z0 z1
      have pk := plate l
      have pb := plate b
      refine ⟨o, fun hp => ⟨Classical.byContradiction fun no => ?_, ?_⟩, fun he =>
        Classical.byContradiction fun no => ?_⟩
      · refine ok.apart (.inr .pawl) (.inl (.inl l)) (by simp) _ _ _ ?_
          (full l (3 + (plan code N F).plates - code l) (by omega) (Int.le_refl _) no)
        subst hp
        refine covers_up ?_
        rw [show bit false = 0 from rfl, Int.sub_zero]
        exact .inl ⟨rfl, rfl, by omega, by omega⟩
      · cases e with
        | false => rfl
        | true =>
          exfalso
          refine ok.apart (.inr .pawl) (.inr .lifter) (fun h => by cases h) (8 * (plan code N F).rods + 2)
            (3 * code b + 1) ((plan code N F).plates + 6) ?_ ?_
          · subst hp
            refine covers_up ?_
            rw [show bit false = 0 from rfl, Int.sub_zero]
            refine .inr (.inr ⟨rfl, ?_, rfl⟩)
            unfold Between
            omega
          · refine covers_up ?_
            rw [show bit true = 1 from rfl]
            exact .inr (.inr ⟨rfl, rfl, by omega, by omega⟩)
      · subst he
        refine ok.apart (.inr .lifter) (.inl (.inl b)) (by simp) _ _ _ ?_
          (full b (-1) (Int.le_refl _) (by omega) no)
        refine covers_up ?_
        rw [show bit true = 1 from rfl]
        exact .inl ⟨rfl, rfl, by omega, by omega⟩
    · rintro ⟨o, hp, he⟩
      obtain ⟨s, w, ea, -⟩ := (fits_iff inj lt small a).1 o
      have sl : ∀ k, In a (.inl k) → s k = false → False := by
        intro k h hs
        have : (a (.inl k)).2.1 = 1 := h
        rw [ea] at this
        have : bit (s k) = 1 := this
        rw [hs] at this
        exact absurd this (by decide)
      have pawl_old : ∀ q x y z, Covers (pawlShape (plan code N F) (code l) (code b)) (0, 0, bit p)
          x y z → Covers ((build code N F).shape q) (a q) x y z → False := by
        intro q x y z c c'
        rw [ea] at c'
        cases q with
        | inl k =>
          obtain ⟨e1, e2, e3⟩ := pawl_plate (plate k).1 p (s k) c c'
          have : k = l := inj _ _ (Int.ofNat.inj e1)
          exact sl l (hp e2).1 (this ▸ e3)
        | inr r => exact pawl_rod (rod r).2 p (w r).1 (w r).2 c c'
      have lifter_old : ∀ q x y z, Covers (lifterShape (plan code N F) (code b)) (0, 0, bit e)
          x y z → Covers ((build code N F).shape q) (a q) x y z → False := by
        intro q x y z c c'
        rw [ea] at c'
        cases q with
        | inl k =>
          obtain ⟨e1, e2, e3⟩ := lifter_plate e (s k) c c'
          have : k = b := inj _ _ (Int.ofNat.inj e1)
          exact sl b (he e2) (this ▸ e3)
        | inr r => exact lifter_rod (rod r).2 e (w r).1 (w r).2 c c'
      have both : ∀ x y z, Covers (pawlShape (plan code N F) (code l) (code b)) (0, 0, bit p) x y z →
          Covers (lifterShape (plan code N F) (code b)) (0, 0, bit e) x y z → False := by
        intro x y z c c'
        obtain ⟨e1, e2⟩ := pawl_lifter ne' (plate l).2 p e c c'
        exact Bool.noConfusion ((hp e1).2.symm.trans e2)
      constructor
      · intro r x y z c
        rcases r with q | _ | _
        · exact .inl (o.inside q x y z c)
        · exact pawl_in (plate l) p c
        · exact lifter_in (plate b) e c
      · intro r r' ne x y z c c'
        rcases r with q | _ | _ <;> rcases r' with q' | _ | _
        · exact o.apart q q' (fun h => ne (congrArg _ h)) x y z c c'
        · exact pawl_old q x y z c' c
        · exact lifter_old q x y z c' c
        · exact pawl_old q' x y z c c'
        · exact absurd rfl ne
        · exact both x y z c c'
        · exact lifter_old q' x y z c c'
        · exact both x y z c' c
        · exact absurd rfl ne

end works

end LatchBox
