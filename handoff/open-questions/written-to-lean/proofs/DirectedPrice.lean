-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import ScalarMeter

/-!
Directed prices read from one meter, and the four-point limit for every reading.

A meter shows one number for every pose. A motion is charged `up` for each
unit that the number rises and `down` for each unit that it falls. The travel
is the charge with both rates equal to one.

What is proved.

The price formula.
* `least_price`: in any class of walks from a to b, twice the least price is
  (up + down) times the least travel plus (up - down) times the difference of
  the readings at b and a. The class can be any set of walks. `same_best`:
  the same walks are cheapest for both charges, if some rate is positive.
* `P_formula`, `classP_formula`: the same for all walks from a to b, and for
  the walks that deform to a given one. `round_trip`, `price_difference`:
  there and back costs (up + down) times the least travel, and the two
  directions differ by a difference of potentials.
* `Group.least_price`: the formula for readings in any ordered commutative
  group, such as the rational or real numbers, and for any two additive rates.

The four-point limit for every reading.
* `four_point_places`: in a region without holes take any integers at the
  vertices and spread them linearly over edges and triangles. The least travel
  D of straight moves satisfies
  D x z + D y w <= max (D x y + D z w) (D y z + D x w).
* `class_four_point_places`: the same class by class, for four walks that form
  a closed walk which shrinks to a point. The region may have holes elsewhere.
* `D_finer`: stopping at fractions of a unit of height does not reduce the
  least travel.
* `corner_walks_fail`: if walks may only follow edges and the reading may jump
  along an edge, the inequality can fail in a filled square.

What directed prices cannot do.
* `price_four_point`, `one_way_four_point`: directed prices obey the same limit.
* `places_square_no_price`, `places_polygon_no_price`: in a region without
  holes no reading with any two rates gives the states of a commuting square,
  or the corners of a polygon with four or more sides, prices in the order of
  their word distances. So no increasing price list and no readout, rounded or
  not, can work (`ranks_of_scale`, `ranks_of_readout`).
  `filled_square_no_price` and `filled_polygon_no_price` are definite examples.
* `filled_relation_no_price`: one filled polygon in any region already excludes
  exact prices class by class.
* `J_difference`, `one_way_cycle`: with several readings at once the two
  directions still differ by a difference of potentials. So a command that only
  turns forward through n >= 3 states, with price 1 forward and n - 1 for the
  same step back, has no such meter in any region.

What the definitions mean. `Region`, `Walk`, `travel`, `Deform`, `D` and
`SimplyConnected` are those of ScalarMeter.lean. A region is given by
vertices, edges and filled triangles. A `Place` is a closed cell (a vertex, an
edge or a triangle) with a height that the linear reading takes on it. It
stands for all points of the cell at that height. Moving among them costs
nothing. In `places R f` a move joins two places in one closed cell and is
charged for the change of height. So a walk in `places R f` is a path made of
straight pieces.

Why the limit is true. Cut each straight move into moves of height one. Two
walks with the same ends inside one cell deform to each other, so the cut
region has no hole if the region has none. Then `ScalarMeter.four_point`
applies. For the version class by class the same is done in the covering region,
whose vertices are classes of walks.

What is not covered. Motions are chains of straight moves in a triangulated
region with integer readings at the vertices and whole or fractional stops. A
rational reading on finitely many vertices becomes an integer one by a change
of unit. Continuous motions, curved readings and the triangulation of a real
pose region are not in Lean. Readings that show an angle on a circle are not
treated. `Group.least_price` assumes that a least travel exists. For integer
readings it always does.

See research/universal/one_dial.md.
-/

namespace DirectedPrice

open ScalarMeter

universe u v

variable {V : Type u} {R : Region V} {f : V → Int} {a b c d x y z w : V}

/-! ### The price of one walk -/

/-- The total upward movement of the reading f along a walk. -/
def rise (f : V → Int) : {a b : V} → Walk R a b → Nat
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => (f b - f a).toNat + rise f p

/-- The total downward movement of the reading f along a walk. -/
def fall (f : V → Int) : {a b : V} → Walk R a b → Nat
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => (f a - f b).toNat + fall f p

/-- The directed price. Each unit up costs `up` and each unit down costs
`down`. -/
def price (f : V → Int) (up down : Nat) (p : Walk R a b) : Nat :=
  up * rise f p + down * fall f p

theorem climb (s t : Int) :
    ((t - s).toNat : Int) = if s ≤ t then t - s else 0 := by
  rw [Int.toNat_eq_max]
  split <;> omega

theorem rise_add_fall (p : Walk R a b) : rise f p + fall f p = travel f p := by
  induction p with
  | stay _ => rfl
  | @step a b c _ p ih =>
    have h1 := climb (f a) (f b)
    have h2 := climb (f b) (f a)
    simp only [rise, fall, travel]
    split at h1 <;> split at h2 <;> omega

theorem rise_sub_fall (p : Walk R a b) :
    (rise f p : Int) - fall f p = f b - f a := by
  induction p with
  | stay _ => simp [rise, fall]
  | @step a b c _ p ih =>
    have h1 := climb (f a) (f b)
    have h2 := climb (f b) (f a)
    simp only [rise, fall]
    split at h1 <;> split at h2 <;> omega

/-- Twice the price is the sum of the rates times the travel, plus the
difference of the rates times the change of the reading. -/
theorem two_price (up down : Nat) (p : Walk R a b) :
    2 * (price f up down p : Int)
      = (up + down) * travel f p + (up - down) * (f b - f a) := by
  have h1 := rise_add_fall (f := f) p
  have h2 := rise_sub_fall (f := f) p
  have h3 : (travel f p : Int) = rise f p + fall f p := by omega
  rw [h3, ← h2]
  simp only [price, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.sub_mul,
    Int.mul_add, Int.mul_sub]
  omega

/-- With equal rates the price is the rate times the travel. -/
theorem price_same (r : Nat) (p : Walk R a b) :
    price f r r p = r * travel f p := by
  rw [price, ← Nat.mul_add, rise_add_fall]

/-! ### The least price over a class of walks -/

/-- m is the least value of g on the members of the class C. -/
def Least {α : Type u} (C : α → Prop) (g : α → Nat) (m : Nat) : Prop :=
  (∃ p, C p ∧ g p = m) ∧ ∀ p, C p → m ≤ g p

theorem Least.exists {α : Type u} {C : α → Prop} (g : α → Nat)
    (some_p : ∃ p, C p) : ∃ m, Least C g m := by
  obtain ⟨p, hp⟩ := some_p
  obtain ⟨m, hm, low⟩ :=
    least_exists (fun m => ∃ p, C p ∧ g p = m) _ ⟨p, hp, rfl⟩
  exact ⟨m, hm, fun q hq => low _ ⟨q, hq, rfl⟩⟩

theorem Least.unique {α : Type u} {C : α → Prop} {g : α → Nat} {m n : Nat}
    (h : Least C g m) (k : Least C g n) : m = n := by
  obtain ⟨⟨p, hp, ep⟩, low⟩ := h
  obtain ⟨⟨q, hq, eq⟩, low'⟩ := k
  have := low q hq
  have := low' p hp
  omega

/-- For two walks with the same ends, less travel means a lower price. -/
theorem price_le (up down : Nat) {p q : Walk R a b}
    (h : travel f p ≤ travel f q) :
    price f up down p ≤ price f up down q := by
  have h1 := two_price (f := f) up down p
  have h2 := two_price (f := f) up down q
  have h3 : ((up : Int) + down) * travel f p ≤ (up + down) * travel f q :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-- If some rate is positive, a lower price means less travel. -/
theorem travel_le {up down : Nat} (pos : 0 < up + down) {p q : Walk R a b}
    (h : price f up down p ≤ price f up down q) :
    travel f p ≤ travel f q := by
  have h1 := two_price (f := f) up down p
  have h2 := two_price (f := f) up down q
  have h3 : ((up : Int) + down) * travel f p ≤ (up + down) * travel f q := by
    omega
  have := Int.le_of_mul_le_mul_left h3 (by omega)
  omega

/-- **The price formula.** Take any class C of walks from a to b. If m is the
least travel in C and n is the least directed price in C, then
2 n = (up + down) m + (up - down) (f b - f a). -/
theorem least_price (C : Walk R a b → Prop) (up down : Nat) {m n : Nat}
    (hm : Least C (travel f) m) (hn : Least C (price f up down) n) :
    2 * (n : Int) = (up + down) * m + (up - down) * (f b - f a) := by
  obtain ⟨⟨p, hp, ep⟩, low⟩ := hm
  obtain ⟨⟨q, hq, eq⟩, low'⟩ := hn
  have h1 := price_le (f := f) up down (p := p) (q := q) (by rw [ep]; exact low q hq)
  have h2 := low' p hp
  have h3 := two_price (f := f) up down p
  have h4 : price f up down p = n := by omega
  rw [← ep, ← h4, h3]

/-- Both prices are least on the same walks of the class. -/
theorem same_best (C : Walk R a b → Prop) {up down : Nat}
    (pos : 0 < up + down) (p : Walk R a b) :
    (∀ q, C q → price f up down p ≤ price f up down q) ↔
      ∀ q, C q → travel f p ≤ travel f q :=
  ⟨fun h q hq => travel_le pos (h q hq), fun h q hq => price_le _ _ (h q hq)⟩

/-! ### The least price over all walks, and over one class of walks -/

open Classical in
/-- The least value of g on the class C, and 0 if C is empty. -/
noncomputable def least {α : Type u} (C : α → Prop) (g : α → Nat) : Nat :=
  if h : ∃ m, Least C g m then Classical.choose h else 0

theorem least_spec {α : Type u} {C : α → Prop} (g : α → Nat)
    (some_p : ∃ p, C p) : Least C g (least C g) := by
  have h := Least.exists g some_p
  have e : least C g = Classical.choose h := by
    unfold least
    rw [dif_pos h]
  rw [e]
  exact Classical.choose_spec h

/-- The least directed price over all walks from x to y. -/
noncomputable def P (R : Region V) (f : V → Int) (up down : Nat) (x y : V) :
    Nat :=
  least (fun _ : Walk R x y => True) (price f up down)

/-- The least travel over all walks that deform to p. -/
noncomputable def classD (f : V → Int) (p : Walk R x y) : Nat :=
  least (fun q => Deform q p) (travel f)

/-- The least directed price over all walks that deform to p. -/
noncomputable def classP (f : V → Int) (up down : Nat) (p : Walk R x y) :
    Nat :=
  least (fun q => Deform q p) (price f up down)

theorem D_least (p : Walk R x y) :
    Least (fun _ : Walk R x y => True) (travel f) (D R f x y) := by
  obtain ⟨⟨q, hq⟩, low⟩ := D_spec (f := f) p
  exact ⟨⟨q, trivial, hq⟩, fun q _ => low q⟩

theorem P_least (up down : Nat) (p : Walk R x y) :
    Least (fun _ : Walk R x y => True) (price f up down) (P R f up down x y) :=
  least_spec _ ⟨p, trivial⟩

theorem classD_least (p : Walk R x y) :
    Least (fun q => Deform q p) (travel f) (classD f p) :=
  least_spec _ ⟨p, .refl p⟩

theorem classP_least (up down : Nat) (p : Walk R x y) :
    Least (fun q => Deform q p) (price f up down) (classP f up down p) :=
  least_spec _ ⟨p, .refl p⟩

/-- **Directed prices.** The least price is a symmetric distance plus a
difference of potentials. -/
theorem P_formula (up down : Nat) (joined : Nonempty (Walk R x y)) :
    2 * (P R f up down x y : Int)
      = (up + down) * D R f x y + (up - down) * (f y - f x) := by
  obtain ⟨p⟩ := joined
  exact least_price _ up down (D_least p) (P_least up down p)

/-- The same inside one class of walks that deform to each other. -/
theorem classP_formula (up down : Nat) (p : Walk R x y) :
    2 * (classP f up down p : Int)
      = (up + down) * classD f p + (up - down) * (f y - f x) :=
  least_price _ up down (classD_least p) (classP_least up down p)

theorem D_symm' (joined : Nonempty (Walk R x y)) : D R f x y = D R f y x := by
  obtain ⟨p⟩ := joined
  obtain ⟨q, hq⟩ := (D_spec (f := f) p).1
  obtain ⟨r, hr⟩ := (D_spec (f := f) p.back).1
  have h1 := D_le (f := f) q.back
  have h2 := D_le (f := f) r.back
  rw [travel_back] at h1 h2
  omega

/-- There and back costs the sum of the rates times the least travel. -/
theorem round_trip (up down : Nat) (joined : Nonempty (Walk R x y)) :
    P R f up down x y + P R f up down y x = (up + down) * D R f x y := by
  have h1 := P_formula (f := f) up down joined
  have h2 := P_formula (f := f) up down (x := y) (y := x)
    (joined.elim fun p => ⟨p.back⟩)
  rw [← D_symm' joined] at h2
  have h3 : ((up : Int) - down) * (f x - f y)
      = - ((up - down) * (f y - f x)) := by
    rw [← Int.mul_neg, Int.neg_sub]
  have h4 : ((P R f up down x y + P R f up down y x : Nat) : Int)
      = ((up + down) * D R f x y : Nat) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_add]
    omega
  exact Int.ofNat.inj h4

/-- The two directions differ by a difference of potentials. So these
differences add up to zero around every cycle of vertices. -/
theorem price_difference (up down : Nat) (joined : Nonempty (Walk R x y)) :
    (P R f up down x y : Int) - P R f up down y x
      = (up - down) * (f y - f x) := by
  have h1 := P_formula (f := f) up down joined
  have h2 := P_formula (f := f) up down (x := y) (y := x)
    (joined.elim fun p => ⟨p.back⟩)
  rw [← D_symm' joined] at h2
  have h3 : ((up : Int) - down) * (f x - f y)
      = - ((up - down) * (f y - f x)) := by
    rw [← Int.mul_neg, Int.neg_sub]
  omega

/-! ### Deformation and joining of walks -/

theorem append_stay (p : Walk R a b) : p.append (.stay b) = p := by
  induction p with
  | stay _ => rfl
  | step _ _ ih => simp only [Walk.append, ih]

theorem append_assoc (p : Walk R a b) (q : Walk R b c) (r : Walk R c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | stay _ => rfl
  | step _ _ ih => simp only [Walk.append, ih]

theorem deform_left {p p' : Walk R a b} (h : Deform p p') :
    ∀ {c : V} (q : Walk R b c), Deform (p.append q) (p'.append q) := by
  induction h with
  | refl _ => intro c q; exact .refl _
  | symm _ ih => intro c q; exact (ih q).symm
  | trans _ _ ih1 ih2 => intro c q; exact (ih1 q).trans (ih2 q)
  | later h _ ih => intro c q; exact .later h (ih q)
  | backtrack h p => intro c q; exact .backtrack h (p.append q)
  | push t p => intro c q; exact .push t (p.append q)

theorem deform_right (p : Walk R a b) {q q' : Walk R b c} (h : Deform q q') :
    Deform (p.append q) (p.append q') := by
  induction p with
  | stay _ => exact h
  | step k _ ih => exact .later k (ih h)

theorem back_cancel (p : Walk R a b) (q : Walk R b c) :
    Deform (p.back.append (p.append q)) q := by
  induction p with
  | stay _ => exact .refl _
  | step h p ih =>
    simp only [Walk.back, append_assoc, Walk.append]
    exact (deform_right _ (.backtrack (R.symm h) (p.append q))).trans (ih q)

theorem cancel_left (p : Walk R a b) {q q' : Walk R b c}
    (h : Deform (p.append q) (p.append q')) : Deform q q' :=
  (back_cancel p q).symm.trans ((deform_right _ h).trans (back_cancel p q'))

/-! ### Closed cells, places and straight moves -/

/-- The names of the corners of one closed cell. A cell is a vertex, an edge
or a filled triangle. Names are repeated for the first two. -/
inductive Cell (R : Region V) : V → V → V → Prop
  | vertex (a : V) : Cell R a a a
  | edge {a b : V} (h : R.Adj a b) : Cell R a b b
  | face {a b c : V} (t : R.Tri a b c) : Cell R a b c

/-- The reading takes the value h somewhere on the cell with corners a, b
and c, if it is spread linearly over the cell. -/
def Takes (f : V → Int) (a b c : V) (h : Int) : Prop :=
  (f a ≤ h ∨ f b ≤ h ∨ f c ≤ h) ∧ (h ≤ f a ∨ h ≤ f b ∨ h ≤ f c)

/-- A place is a closed cell with a height that the reading takes on it. It
stands for the points of the cell at that height. They form one point, a
segment or the whole cell, and moving among them costs nothing. -/
structure Place (R : Region V) (f : V → Int) where
  a : V
  b : V
  c : V
  cell : Cell R a b c
  height : Int
  takes : Takes f a b c height

/-- v is one of the corners a, b and c. -/
def On (a b c v : V) : Prop := v = a ∨ v = b ∨ v = c

/-- The cell of p is the cell a b c or a part of its rim. -/
def Place.In (a b c : V) (p : Place R f) : Prop :=
  On a b c p.a ∧ On a b c p.b ∧ On a b c p.c

/-- The region of places. A straight move joins two places that lie in one
closed cell, whatever their heights. A triangle of straight moves is filled
if all of it lies in one closed cell. -/
def places (R : Region V) (f : V → Int) : Region (Place R f) where
  Adj p q := ∃ a b c, Cell R a b c ∧ p.In a b c ∧ q.In a b c
  Tri p q r := ∃ a b c, Cell R a b c ∧ p.In a b c ∧ q.In a b c ∧ r.In a b c
  symm := fun ⟨a, b, c, k, hp, hq⟩ => ⟨a, b, c, k, hq, hp⟩
  first := fun ⟨a, b, c, k, hp, hq, _⟩ => ⟨a, b, c, k, hp, hq⟩
  second := fun ⟨a, b, c, k, _, hq, hr⟩ => ⟨a, b, c, k, hq, hr⟩
  third := fun ⟨a, b, c, k, hp, _, hr⟩ => ⟨a, b, c, k, hp, hr⟩

/-- The reading on places. -/
def level (p : Place R f) : Int := p.height

def Near (p q : Place R f) : Prop := (level p - level q).natAbs ≤ 1

theorem Near.symm {p q : Place R f} (h : Near p q) : Near q p := by
  unfold Near at *; omega

/-- The same region with only the moves that change the height by at most
one. -/
def unit (R : Region V) (f : V → Int) : Region (Place R f) where
  Adj p q := (places R f).Adj p q ∧ Near p q
  Tri p q r := (places R f).Tri p q r ∧ Near p q ∧ Near q r ∧ Near p r
  symm := fun ⟨h, n⟩ => ⟨(places R f).symm h, n.symm⟩
  first := fun ⟨t, h, _, _⟩ => ⟨(places R f).first t, h⟩
  second := fun ⟨t, _, h, _⟩ => ⟨(places R f).second t, h⟩
  third := fun ⟨t, _, _, h⟩ => ⟨(places R f).third t, h⟩

theorem unit_slow : Slow (unit R f) level := fun _ _ h => h.2

/-! ### All unit walks inside one closed cell deform to each other -/

section InCell

variable (k : Cell R a b c)

theorem on_a : On a b c a := Or.inl rfl
theorem on_b : On a b c b := Or.inr (Or.inl rfl)
theorem on_c : On a b c c := Or.inr (Or.inr rfl)

/-- The place of the cell itself at a given height. -/
def slice (h : Int) (t : Takes f a b c h) : Place R f := ⟨a, b, c, k, h, t⟩

theorem slice_in (h : Int) (t : Takes f a b c h) :
    (slice k h t).In a b c := ⟨on_a, on_b, on_c⟩

theorem In.low {p : Place R f} (hp : p.In a b c) :
    f a ≤ level p ∨ f b ≤ level p ∨ f c ≤ level p := by
  obtain ⟨h1, h2, h3⟩ := hp
  have t := p.takes.1
  unfold level
  rcases t with t | t | t
  · rcases h1 with e | e | e <;> rw [e] at t <;> simp [t]
  · rcases h2 with e | e | e <;> rw [e] at t <;> simp [t]
  · rcases h3 with e | e | e <;> rw [e] at t <;> simp [t]

theorem In.high {p : Place R f} (hp : p.In a b c) :
    level p ≤ f a ∨ level p ≤ f b ∨ level p ≤ f c := by
  obtain ⟨h1, h2, h3⟩ := hp
  have t := p.takes.2
  unfold level
  rcases t with t | t | t
  · rcases h1 with e | e | e <;> rw [e] at t <;> simp [t]
  · rcases h2 with e | e | e <;> rw [e] at t <;> simp [t]
  · rcases h3 with e | e | e <;> rw [e] at t <;> simp [t]

/-- The next height on the way from p to q. -/
def toward (s t : Int) : Int := if s < t then s + 1 else s - 1

theorem toward_takes {p q : Place R f} (hp : p.In a b c) (hq : q.In a b c)
    (far : ¬ Near p q) : Takes f a b c (toward (level p) (level q)) := by
  have h1 := In.low hp
  have h2 := In.low hq
  have h3 := In.high hp
  have h4 := In.high hq
  unfold Near at far
  unfold toward Takes
  split <;> omega

open Classical in
/-- The standard walk from p to q inside one cell. It changes the height one
unit at a time. -/
noncomputable def ladder (p q : Place R f) (hp : p.In a b c) (hq : q.In a b c) :
    Walk (unit R f) p q :=
  if near : Near p q then .step ⟨⟨a, b, c, k, hp, hq⟩, near⟩ (.stay q)
  else
    have t := toward_takes hp hq near
    .step (b := slice k _ t)
      ⟨⟨a, b, c, k, hp, slice_in k _ t⟩, by
        unfold Near level slice toward; simp only; split <;> omega⟩
      (ladder (slice k _ t) q (slice_in k _ t) hq)
termination_by (level p - level q).natAbs
decreasing_by
  unfold Near at near
  simp only [level, slice, toward] at *
  split <;> omega

theorem ladder_near {p q : Place R f} (hp : p.In a b c) (hq : q.In a b c)
    (near : Near p q) :
    ladder k p q hp hq = .step ⟨⟨a, b, c, k, hp, hq⟩, near⟩ (.stay q) := by
  rw [ladder, dif_pos near]

theorem ladder_far {p q : Place R f} (hp : p.In a b c) (hq : q.In a b c)
    (far : ¬ Near p q) {h : Int} (e : toward (level p) (level q) = h)
    (t : Takes f a b c h) (j : (unit R f).Adj p (slice k h t)) :
    ladder k p q hp hq
      = .step j (ladder k (slice k h t) q (slice_in k h t) hq) := by
  subst e
  rw [ladder, dif_neg far]

/-- All places of a walk lie in one closed cell. -/
def Inside (a b c : V) : {p q : Place R f} → Walk (unit R f) p q → Prop
  | _, _, .stay p => p.In a b c
  | p, _, .step _ w => p.In a b c ∧ Inside a b c w

theorem Inside.start {p q : Place R f} {w : Walk (unit R f) p q}
    (h : Inside a b c w) : p.In a b c := by
  cases w with
  | stay _ => exact h
  | step _ _ => exact h.1

theorem Inside.finish {p q : Place R f} {w : Walk (unit R f) p q}
    (h : Inside a b c w) : q.In a b c := by
  induction w with
  | stay _ => exact h
  | step _ _ ih => exact ih h.2

theorem Inside.append {p q r : Place R f} {w : Walk (unit R f) p q}
    {w' : Walk (unit R f) q r} (h : Inside a b c w) (h' : Inside a b c w') :
    Inside a b c (w.append w') := by
  induction w with
  | stay _ => exact h'
  | step _ _ ih => exact ⟨h.1, ih h.2 h'⟩

theorem near_refl (p : Place R f) : Near p p := by unfold Near; omega

include k

theorem in_adj {p q : Place R f} (hp : p.In a b c) (hq : q.In a b c)
    (n : Near p q) : (unit R f).Adj p q := ⟨⟨a, b, c, k, hp, hq⟩, n⟩

/-- Cut a corner inside one cell. -/
theorem cut {p q r s : Place R f} (hp : p.In a b c) (hq : q.In a b c)
    (hr : r.In a b c) (h1 : (unit R f).Adj p q) (h2 : (unit R f).Adj q r)
    (h3 : (unit R f).Adj p r) (w : Walk (unit R f) r s) :
    Deform (.step h1 (.step h2 w)) (.step h3 w) :=
  .push (R := unit R f) ⟨⟨a, b, c, k, hp, hq, hr⟩, h1.2, h2.2, h3.2⟩ w

/-- One step followed by the standard walk deforms to the standard walk. -/
theorem ladder_step {p p' q : Place R f} (hp : p.In a b c)
    (hp' : p'.In a b c) (hq : q.In a b c) (j : (unit R f).Adj p p') :
    Deform (.step j (ladder k p' q hp' hq)) (ladder k p q hp hq) := by
  have jn : Near p p' := j.2
  by_cases n : Near p q
  · rw [ladder_near k hp hq n]
    by_cases n' : Near p' q
    · rw [ladder_near k hp' hq n']
      exact cut k hp hp' hq _ _ _ _
    · have t := toward_takes hp' hq n'
      have l : level (slice k _ t) = toward (level p') (level q) := rfl
      have j1 : (unit R f).Adj p' (slice k _ t) := in_adj k hp' (slice_in k _ t) (by
        unfold Near at *; rw [l]; unfold toward; split <;> omega)
      have j2 : (unit R f).Adj p (slice k _ t) := in_adj k hp (slice_in k _ t) (by
        unfold Near at *; rw [l]; unfold toward; split <;> omega)
      have j3 : Near (slice k _ t) q := by
        unfold Near at *; rw [l]; unfold toward; split <;> omega
      rw [ladder_far k hp' hq n' rfl t j1, ladder_near k _ hq j3]
      exact (cut k hp hp' (slice_in k _ t) _ _ j2 _).trans
        (cut k hp (slice_in k _ t) hq _ _ _ _)
  · have t := toward_takes hp hq n
    have l : level (slice k _ t) = toward (level p) (level q) := rfl
    have j1 : (unit R f).Adj p (slice k _ t) := in_adj k hp (slice_in k _ t) (by
      unfold Near at *; rw [l]; unfold toward; split <;> omega)
    rw [ladder_far k hp hq n rfl t j1]
    by_cases n' : Near p' q
    · -- p' is next to q
      have j3 : Near (slice k _ t) q := by
        unfold Near at *; rw [l]; unfold toward; split <;> omega
      have j4 : (unit R f).Adj p' (slice k _ t) := in_adj k hp' (slice_in k _ t) (by
        unfold Near at *; rw [l]; unfold toward; split <;> omega)
      rw [ladder_near k hp' hq n', ladder_near k _ hq j3]
      exact (Deform.later _ (cut k hp' (slice_in k _ t) hq j4 _ _ _)).symm.trans
        (cut k hp hp' (slice_in k _ t) _ _ _ _)
    · have t' := toward_takes hp' hq n'
      have l' : level (slice k _ t') = toward (level p') (level q) := rfl
      have j1' : (unit R f).Adj p' (slice k _ t') :=
        in_adj k hp' (slice_in k _ t') (by
          unfold Near at *; rw [l']; unfold toward; split <;> omega)
      by_cases e : level p' = level p
      · -- both have the same next place
        have e' : toward (level p') (level q) = toward (level p) (level q) := by
          rw [e]
        have j4 : (unit R f).Adj p' (slice k _ t) := in_adj k hp' (slice_in k _ t) (by
          unfold Near at *; rw [l]; unfold toward; split <;> omega)
        rw [ladder_far k hp' hq n' e' t j4]
        exact cut k hp hp' (slice_in k _ t) _ _ _ _
      · by_cases closer : (level p' - level q).natAbs < (level p - level q).natAbs
        · -- p' is level with the next place of p
          have e' : toward (level (slice k _ t)) (level q)
              = toward (level p') (level q) := by
            have : level p' = toward (level p) (level q) := by
              unfold Near at *; unfold toward; split <;> omega
            rw [l, this]
          have n2 : ¬ Near (slice k _ t) q := by
            have : level p' = toward (level p) (level q) := by
              unfold Near at *; unfold toward; split <;> omega
            unfold Near at *; rw [l, ← this]; exact n'
          have j4 : (unit R f).Adj p' (slice k _ t) := in_adj k hp' (slice_in k _ t) (by
            unfold Near at *; rw [l]; unfold toward; split <;> omega)
          have j5 : (unit R f).Adj (slice k _ t) (slice k _ t') :=
            in_adj k (slice_in k _ t) (slice_in k _ t') (by
              unfold Near at *; rw [l, l', ← e', l]; unfold toward
              split <;> split <;> omega)
          rw [ladder_far k hp' hq n' rfl t' j1',
            ladder_far k (slice_in k _ t) hq n2 e' t' j5]
          exact (Deform.later _ (cut k hp' (slice_in k _ t) (slice_in k _ t')
            j4 _ _ _)).symm.trans (cut k hp hp' (slice_in k _ t) _ _ _ _)
        · -- the next place of p' is level with p
          have e0 : toward (level p') (level q) = level p := by
            unfold Near at *; unfold toward; split <;> omega
          have e' : toward (level (slice k _ t')) (level q)
              = toward (level p) (level q) := by rw [l', e0]
          have n2 : ¬ Near (slice k _ t') q := by
            unfold Near at *; rw [l', e0]; exact n
          have j4 : (unit R f).Adj p (slice k _ t') := in_adj k hp (slice_in k _ t') (by
            unfold Near at *; rw [l', e0]; omega)
          have j5 : (unit R f).Adj (slice k _ t') (slice k _ t) :=
            in_adj k (slice_in k _ t') (slice_in k _ t) (by
              unfold Near at *; rw [l, l', e0]; unfold toward
              split <;> omega)
          rw [ladder_far k hp' hq n' rfl t' j1',
            ladder_far k (slice_in k _ t') hq n2 e' t j5]
          exact (cut k hp hp' (slice_in k _ t') _ _ j4 _).trans
            (cut k hp (slice_in k _ t') (slice_in k _ t) _ _ _ _)

theorem inside_ladder {p q : Place R f} (w : Walk (unit R f) p q)
    (h : Inside a b c w) :
    Deform (w.append (ladder k q q h.finish h.finish))
      (ladder k p q h.start h.finish) := by
  induction w with
  | stay _ => exact .refl _
  | step j w ih =>
    exact (Deform.later j (ih h.2)).trans (ladder_step k h.1 h.2.start _ j)

theorem ladder_self {p : Place R f} (hp : p.In a b c) :
    Deform (ladder k p p hp hp) (.stay p) := by
  rw [ladder_near k hp hp (near_refl p)]
  have j := in_adj k hp hp (near_refl p)
  exact (cut k hp hp hp j j j _).symm.trans (.backtrack j _)

/-- Two unit walks with the same ends inside one closed cell deform to each
other. -/
theorem inside_deform {p q : Place R f} {w w' : Walk (unit R f) p q}
    (h : Inside a b c w) (h' : Inside a b c w') : Deform w w' := by
  have one : ∀ {w : Walk (unit R f) p q} (h : Inside a b c w),
      Deform w (ladder k p q h.start h.finish) := by
    intro w h
    have h1 := inside_ladder k w h
    have h2 := deform_right w (ladder_self k h.finish)
    rw [append_stay] at h2
    exact h2.symm.trans h1
  exact (one h).trans (one h').symm

end InCell

/-! ### Unit moves and straight moves give the same least travel -/

/-- A unit walk is a walk of straight moves. -/
def coarse : {p q : Place R f} → Walk (unit R f) p q → Walk (places R f) p q
  | _, _, .stay p => .stay p
  | _, _, .step h w => .step h.1 (coarse w)

theorem travel_coarse {p q : Place R f} (w : Walk (unit R f) p q) :
    travel level (coarse w) = travel level w := by
  induction w with
  | stay _ => rfl
  | step _ _ ih => simp only [coarse, travel, ih]

theorem travel_ladder (k : Cell R a b c) :
    ∀ (n : Nat) {p q : Place R f} (hp : p.In a b c) (hq : q.In a b c),
      (level p - level q).natAbs ≤ n →
      travel level (ladder k p q hp hq) = (level p - level q).natAbs := by
  intro n
  induction n with
  | zero =>
    intro p q hp hq h
    rw [ladder_near k hp hq (by unfold Near; omega)]
    simp only [travel]; omega
  | succ n ih =>
    intro p q hp hq h
    by_cases near : Near p q
    · rw [ladder_near k hp hq near]
      simp only [travel]; omega
    · have t := toward_takes hp hq near
      have l : level (slice k _ t) = toward (level p) (level q) := rfl
      have j : (unit R f).Adj p (slice k _ t) :=
        in_adj k hp (slice_in k _ t) (by
          unfold Near at *; rw [l]; unfold toward; split <;> omega)
      rw [ladder_far k hp hq near rfl t j]
      simp only [travel]
      unfold Near at near
      rw [ih _ _ (by rw [l]; unfold toward; split <;> omega), l]
      unfold toward
      split <;> omega

theorem ladder_inside (k : Cell R a b c) :
    ∀ (n : Nat) {p q : Place R f} (hp : p.In a b c) (hq : q.In a b c),
      (level p - level q).natAbs ≤ n →
      Inside a b c (ladder k p q hp hq) := by
  intro n
  induction n with
  | zero =>
    intro p q hp hq h
    rw [ladder_near k hp hq (by unfold Near; omega)]
    exact ⟨hp, hq⟩
  | succ n ih =>
    intro p q hp hq h
    by_cases near : Near p q
    · rw [ladder_near k hp hq near]
      exact ⟨hp, hq⟩
    · have t := toward_takes hp hq near
      have l : level (slice k _ t) = toward (level p) (level q) := rfl
      have j : (unit R f).Adj p (slice k _ t) :=
        in_adj k hp (slice_in k _ t) (by
          unfold Near at *; rw [l]; unfold toward; split <;> omega)
      rw [ladder_far k hp hq near rfl t j]
      unfold Near at near
      exact ⟨hp, ih _ _ (by rw [l]; unfold toward; split <;> omega)⟩

theorem ladder_in (k : Cell R a b c) {p q : Place R f} (hp : p.In a b c)
    (hq : q.In a b c) : Inside a b c (ladder k p q hp hq) :=
  ladder_inside k _ hp hq (Nat.le_refl _)

/-- A walk of straight moves can be cut into unit moves. -/
theorem refine_walk {p q : Place R f} (w : Walk (places R f) p q) :
    ∃ w' : Walk (unit R f) p q, travel level w' = travel level w := by
  induction w with
  | stay p => exact ⟨.stay p, rfl⟩
  | @step p q r h w ih =>
    obtain ⟨w', e⟩ := ih
    obtain ⟨a, b, c, k, hp, hq⟩ := h
    refine ⟨(ladder k p q hp hq).append w', ?_⟩
    rw [travel_append, travel_ladder k _ hp hq (Nat.le_refl _), e]
    rfl

theorem D_unit {p q : Place R f} (joined : Nonempty (Walk (places R f) p q)) :
    D (places R f) level p q = D (unit R f) level p q := by
  obtain ⟨w⟩ := joined
  obtain ⟨w1, e1⟩ := (D_spec (f := level) w).1
  obtain ⟨w2, e2⟩ := refine_walk w1
  have h1 := D_le (f := level) w2
  obtain ⟨w3, e3⟩ := (D_spec (f := level) w2).1
  have h2 := D_le (f := level) (coarse w3)
  rw [travel_coarse] at h2
  omega

/-! ### The region of places has no hole if the region has none -/

theorem takes_vertex (v : V) : Takes f v v v (f v) := by
  unfold Takes; omega

/-- A vertex as a place. -/
def corner (R : Region V) (f : V → Int) (v : V) : Place R f :=
  ⟨v, v, v, .vertex v, f v, takes_vertex v⟩

theorem corner_in {v : V} (h : On a b c v) : (corner R f v).In a b c :=
  ⟨h, h, h⟩

/-- An edge of the region as a walk of unit moves. -/
noncomputable def along (h : R.Adj a b) :
    Walk (unit R f) (corner R f a) (corner R f b) :=
  ladder (.edge h) _ _ (corner_in on_a) (corner_in on_b)

theorem Inside.part {a' b' c' : V} {p q : Place R f}
    {w : Walk (unit R f) p q} (h : Inside a b c w) (ha : On a' b' c' a)
    (hb : On a' b' c' b) (hc : On a' b' c' c) : Inside a' b' c' w := by
  have on : ∀ {v}, On a b c v → On a' b' c' v := by
    intro v hv
    rcases hv with e | e | e <;> rw [e] <;> assumption
  induction w with
  | stay _ => exact ⟨on h.1, on h.2.1, on h.2.2⟩
  | step _ _ ih => exact ⟨⟨on h.1.1, on h.1.2.1, on h.1.2.2⟩, ih h.2⟩

theorem along_in {a' b' c' : V} (h : R.Adj a b) (ha : On a' b' c' a)
    (hb : On a' b' c' b) : Inside a' b' c' (along (f := f) h) :=
  Inside.part (ladder_in _ _ _) ha hb hb

noncomputable def lift (f : V → Int) : {a b : V} → Walk R a b →
    Walk (unit R f) (corner R f a) (corner R f b)
  | _, _, .stay a => .stay _
  | _, _, .step h p => (along h).append (lift f p)

theorem lift_append (p : Walk R a b) (q : Walk R b c) :
    lift f (p.append q) = (lift f p).append (lift f q) := by
  induction p with
  | stay _ => rfl
  | step _ _ ih => simp only [Walk.append, lift, ih, append_assoc]

theorem lift_deform {p q : Walk R a b} (h : Deform p q) :
    Deform (lift f p) (lift f q) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later h _ ih => exact deform_right _ ih
  | @backtrack a b c h p =>
    simp only [lift]
    rw [← append_assoc]
    exact deform_left (q := lift f p) (p' := .stay _)
      (inside_deform (.edge h)
        ((along_in h on_a on_b).append (along_in (R.symm h) on_b on_a))
        (show Inside a b b (.stay (corner R f a)) from corner_in on_a))
  | @push a b c d t p =>
    simp only [lift]
    rw [← append_assoc]
    exact deform_left (q := lift f p)
      (inside_deform (.face t)
        ((along_in (R.first t) on_a on_b).append
          (along_in (R.second t) on_b on_c))
        (along_in (R.third t) on_a on_c))

/-- The way from the first corner of a cell to a place of the cell. -/
noncomputable def home (p : Place R f) : Walk (unit R f) (corner R f p.a) p :=
  ladder p.cell _ _ (corner_in on_a) ⟨on_a, on_b, on_c⟩

theorem home_in {p : Place R f} (h : p.In a b c) : Inside a b c (home p) :=
  Inside.part (ladder_in _ _ _) h.1 h.2.1 h.2.2

/-- Two corners of one cell are equal or joined by an edge. -/
theorem corners_near (k : Cell R a b c) {u v : V} (hu : On a b c u)
    (hv : On a b c v) : u = v ∨ R.Adj u v := by
  cases k with
  | vertex =>
    left
    rcases hu with e | e | e <;> rcases hv with e' | e' | e' <;> rw [e, e']
  | edge h =>
    have h' := R.symm h
    rcases hu with e | e | e <;> rcases hv with e' | e' | e' <;>
      subst e <;> subst e' <;> first | exact Or.inl rfl | exact Or.inr (by assumption)
  | face t =>
    have h1 := R.first t
    have h2 := R.second t
    have h3 := R.third t
    have h1' := R.symm h1
    have h2' := R.symm h2
    have h3' := R.symm h3
    rcases hu with e | e | e <;> rcases hv with e' | e' | e' <;>
      subst e <;> subst e' <;> first | exact Or.inl rfl | exact Or.inr (by assumption)

/-- Every unit walk follows a walk of the region up to deformation. -/
theorem follow {p q : Place R f} (w : Walk (unit R f) p q) :
    ∃ r : Walk R p.a q.a,
      Deform ((home p).append w) ((lift f r).append (home q)) := by
  induction w with
  | stay p =>
    refine ⟨.stay _, ?_⟩
    rw [append_stay]
    exact .refl _
  | @step p p' q j w ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨⟨a, b, c, k, hp, hp'⟩, n⟩ := j
    have one : ∃ s : Walk R p.a p'.a, Inside a b c (lift f s) := by
      rcases corners_near k hp.1 hp'.1 with e | e
      · rw [← e]
        exact ⟨.stay _, corner_in hp.1⟩
      · exact ⟨.step e (.stay _),
          (along_in e hp.1 hp'.1).append (corner_in hp'.1)⟩
    obtain ⟨s, hs⟩ := one
    have j : (unit R f).Adj p p' := ⟨⟨a, b, c, k, hp, hp'⟩, n⟩
    refine ⟨s.append r, ?_⟩
    have h1 : Deform ((home p).append (.step j (.stay p')))
        ((lift f s).append (home p')) :=
      inside_deform k ((home_in hp).append ⟨hp, hp'⟩) (hs.append (home_in hp'))
    have h2 := deform_left h1 w
    rw [append_assoc, append_assoc] at h2
    rw [lift_append, append_assoc]
    exact h2.trans (deform_right _ hr)

/-- If the region has no hole, neither has the region of places. -/
theorem unit_simply_connected (sc : SimplyConnected R) :
    SimplyConnected (unit R f) where
  joined p q := by
    obtain ⟨r⟩ := sc.joined p.a q.a
    exact ⟨(home p).back.append ((lift f r).append (home q))⟩
  contract p w := by
    obtain ⟨r, hr⟩ := follow w
    have h1 := lift_deform (f := f) (sc.contract _ r)
    have h2 := hr.trans (deform_left h1 (home p))
    apply cancel_left (home p)
    rw [append_stay]
    exact h2

theorem places_joined (sc : SimplyConnected R) (p q : Place R f) :
    Nonempty (Walk (places R f) p q) :=
  (unit_simply_connected sc).joined p q |>.elim fun w => ⟨coarse w⟩

/-- **The four-point inequality for every reading.** Spread any integer
reading on the vertices linearly over the edges and triangles of a region
without holes. Then the least travel over straight moves satisfies the
four-point inequality of a tree. -/
theorem four_point_places (sc : SimplyConnected R) (f : V → Int)
    (x y z w : Place R f) :
    D (places R f) level x z + D (places R f) level y w
      ≤ max (D (places R f) level x y + D (places R f) level z w)
          (D (places R f) level y z + D (places R f) level x w) := by
  have j := places_joined (f := f) sc
  rw [D_unit (j x z), D_unit (j y w), D_unit (j x y), D_unit (j z w),
    D_unit (j y z), D_unit (j x w)]
  exact four_point (unit_simply_connected sc) unit_slow x y z w

/-! ### Directed prices obey the same limit -/

/-- The four-point inequality of a tree for a table of distances. -/
def FourPoint {W : Type u} (S : W → W → Nat) : Prop :=
  ∀ x y z w, S x z + S y w ≤ max (S x y + S z w) (S y z + S x w)

/-- If the least travel obeys the four-point inequality, so does the directed
price of the way there and back. -/
theorem price_four_point (joined : ∀ x y, Nonempty (Walk R x y))
    (four : FourPoint (D R f)) (up down : Nat) :
    FourPoint fun x y => P R f up down x y + P R f up down y x := by
  intro x y z w
  have h := Nat.mul_le_mul_left (up + down) (four x y z w)
  have e : ∀ p q r s : Nat, (up + down) * max (p + q) (r + s)
      = max ((up + down) * p + (up + down) * q)
          ((up + down) * r + (up + down) * s) := by
    intro p q r s
    rw [← Nat.mul_add, ← Nat.mul_add]
    rcases Nat.le_total (p + q) (r + s) with h | h
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left _ h)]
    · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_left _ h)]
  rw [e, Nat.mul_add] at h
  simp only [round_trip up down (joined _ _)]
  exact h

/-- The one-way form. Send x to z and y to w. Either exchanging the two goals
is no dearer, or the four trips there and back compare as in a tree. -/
theorem one_way_four_point (joined : ∀ x y, Nonempty (Walk R x y))
    (four : FourPoint (D R f)) (up down : Nat) (x y z w : V) :
    P R f up down x z + P R f up down y w
        ≤ P R f up down x w + P R f up down y z ∨
      (P R f up down x z + P R f up down z x)
          + (P R f up down y w + P R f up down w y)
        ≤ (P R f up down x y + P R f up down y x)
          + (P R f up down z w + P R f up down w z) := by
  have h := price_four_point joined four up down x y z w
  simp only at h
  have d1 := price_difference (f := f) up down (joined x z)
  have d2 := price_difference (f := f) up down (joined y w)
  have d3 := price_difference (f := f) up down (joined x w)
  have d4 := price_difference (f := f) up down (joined y z)
  rw [Int.mul_sub] at d1 d2 d3 d4
  omega

/-- The price puts the word distances in the right order. A longer distance
has a strictly higher price. This follows from any increasing price list and
from any readout of the price that gives the distance, rounded or not. -/
def Ranks {S : Type v} (T : S → S → Nat) (Q : S → S → Nat) : Prop :=
  ∀ s t s' t', T s t < T s' t' → Q s t < Q s' t'

theorem ranks_of_scale {S : Type v} {T Q : S → S → Nat} {F : Nat → Nat}
    (up : Increasing F) (h : ∀ s t, Q s t = F (T s t)) : Ranks T Q := by
  intro s t s' t' lt
  rw [h, h]
  exact up _ _ lt

theorem ranks_of_readout {S : Type v} {T Q : S → S → Nat} {F : Nat → Nat}
    (up : Nondecreasing F) (h : ∀ s t, F (Q s t) = T s t) : Ranks T Q := by
  intro s t s' t' lt
  apply up.lt
  rw [h, h]
  exact lt

theorem ranks_both {S : Type v} {T Q : S → S → Nat}
    (sym : ∀ s t, T s t = T t s) (h : Ranks T Q) :
    Ranks T fun s t => Q s t + Q t s := by
  intro s t s' t' lt
  have h1 := h s t s' t' lt
  have h2 := h t s t' s' (by rw [sym t s, sym t' s']; exact lt)
  simp only
  omega

theorem square_core {S : State → State → Nat} (four : FourPoint S) :
    ¬ Ranks apart S := by
  intro less
  have key := four (false, false) (true, false) (true, true) (false, true)
  have h1 := less (false, false) (true, false) (false, false) (true, true) (by decide)
  have h2 := less (true, true) (false, true) (true, false) (false, true) (by decide)
  have h3 := less (true, false) (true, true) (false, false) (true, true) (by decide)
  have h4 := less (false, false) (false, true) (true, false) (false, true) (by decide)
  omega

/-- The distance between corners i and j along the rim of an m-gon. -/
def rimDistance (m : Nat) (i j : Fin m) : Nat := around m i j

theorem polygon_core {m : Nat} (big : 4 ≤ m) {S : Fin m → Fin m → Nat}
    (four : FourPoint S) (sym : ∀ i j, S i j = S j i) :
    ¬ Ranks (rimDistance m) S := by
  intro less
  have less : ∀ i j k l : Fin m, around m i j < around m k l → S i j < S k l := less
  have bound : ∀ i, i < m → ∀ k, k < m → turn m i k < m := by
    intro i hi k hk; unfold turn; split <;> omega
  obtain ⟨i, hi, top⟩ := largest (fun i => if h : i < m then
    S ⟨i, h⟩ ⟨turn m i (m/2), bound i h _ (by omega)⟩ else 0) m (by omega)
  have b1 := bound i hi 1 (by omega)
  have b2 := bound i hi (m/2) (by omega)
  have b3 := bound i hi (m/2+1) (by omega)
  have e1 : around m i (turn m i 1) = 1 := by
    unfold turn around; split <;> omega
  have e2 : around m (turn m i (m/2)) (turn m i (m/2+1)) = 1 := by
    unfold turn around; split <;> split <;> omega
  have e3 : around m (turn m i 1) (turn m i (m/2)) = m/2 - 1 := by
    unfold turn around; split <;> split <;> omega
  have e4 : around m i (turn m i (m/2)) = m/2 := by
    unfold turn around; split <;> omega
  have e5 : around m (turn m i 1) (turn m i (m/2+1)) = m/2 := by
    unfold turn around; split <;> split <;> omega
  have key := four ⟨i, hi⟩ ⟨_, b1⟩ ⟨_, b2⟩ ⟨_, b3⟩
  have u1 := less ⟨i, hi⟩ ⟨_, b1⟩ ⟨i, hi⟩ ⟨_, b2⟩ (by simp only; omega)
  have u2 := less ⟨_, b2⟩ ⟨_, b3⟩ ⟨_, b1⟩ ⟨_, b3⟩ (by simp only; omega)
  have u3 := less ⟨_, b1⟩ ⟨_, b2⟩ ⟨_, b1⟩ ⟨_, b3⟩ (by simp only; omega)
  have u4 : S ⟨i, hi⟩ ⟨_, b3⟩ ≤ S ⟨i, hi⟩ ⟨_, b2⟩ := by
    by_cases even : m = 2 * (m/2)
    · have e6 : around m i (turn m i (m/2+1)) = m/2 - 1 := by
        unfold turn around; split <;> omega
      exact Nat.le_of_lt (less ⟨i, hi⟩ ⟨_, b3⟩ ⟨i, hi⟩ ⟨_, b2⟩ (by simp only; omega))
    · have back : turn m (turn m i (m/2+1)) (m/2) = i := by
        unfold turn; split <;> split <;> omega
      have := top _ b3
      simp only [b3, hi, dif_pos, back] at this
      rw [sym]
      exact this
  omega

theorem apart_comm (s t : State) : apart s t = apart t s := by
  unfold apart; simp only [eq_comm]

theorem rimDistance_comm (m : Nat) (i j : Fin m) :
    rimDistance m i j = rimDistance m j i := by
  unfold rimDistance around; omega

/-- **No directed price for a commuting square.** Let the least travel of the
reading obey the four-point inequality. Put the four states of two one-use
commands at any four vertices, and choose any rates up and down. Then the
directed prices do not even put the word distances 1 and 2 in order. -/
theorem square_no_price (joined : ∀ x y, Nonempty (Walk R x y))
    (four : FourPoint (D R f)) (up down : Nat) (seat : State → V) :
    ¬ Ranks apart fun s t => P R f up down (seat s) (seat t) := fun h =>
  square_core
    (S := fun s t => P R f up down (seat s) (seat t) + P R f up down (seat t) (seat s))
    (fun x y z w => price_four_point joined four up down (seat x) (seat y) (seat z) (seat w))
    (ranks_both apart_comm h)

/-- **No directed price for a polygon** with four or more sides. -/
theorem polygon_no_price (joined : ∀ x y, Nonempty (Walk R x y))
    (four : FourPoint (D R f)) (up down : Nat) {m : Nat} (big : 4 ≤ m)
    (seat : Fin m → V) :
    ¬ Ranks (rimDistance m) fun i j => P R f up down (seat i) (seat j) := fun h =>
  polygon_core big
    (S := fun i j => P R f up down (seat i) (seat j) + P R f up down (seat j) (seat i))
    (fun x y z w => price_four_point joined four up down (seat x) (seat y) (seat z) (seat w))
    (fun _ _ => Nat.add_comm _ _) (ranks_both (rimDistance_comm m) h)

/-- The four-point inequality for the setting of `ScalarMeter`. -/
theorem slow_four_point (sc : SimplyConnected R) (slow : Slow R f) :
    FourPoint (D R f) := four_point sc slow

/-- The same for every reading with straight moves. -/
theorem places_four_point (sc : SimplyConnected R) (f : V → Int) :
    FourPoint (D (places R f) level) := four_point_places sc f

/-- In a region without holes no reading gives the four states of a commuting
square directed prices in the order of their word distances. -/
theorem places_square_no_price (sc : SimplyConnected R) (f : V → Int)
    (up down : Nat) (seat : State → Place R f) :
    ¬ Ranks apart fun s t => P (places R f) level up down (seat s) (seat t) :=
  square_no_price (places_joined sc) (places_four_point sc f) up down seat

/-- The same for the corners of a polygon with four or more sides. -/
theorem places_polygon_no_price (sc : SimplyConnected R) (f : V → Int)
    (up down : Nat) {m : Nat} (big : 4 ≤ m) (seat : Fin m → Place R f) :
    ¬ Ranks (rimDistance m)
      fun i j => P (places R f) level up down (seat i) (seat j) :=
  polygon_no_price (places_joined sc) (places_four_point sc f) up down big seat

/-- The square of `ScalarMeter.rim`, filled from a center. Any reading and any
two rates fail at its four corners. -/
theorem filled_square_no_price (f : Option State → Int) (up down : Nat) :
    ¬ Ranks apart fun s t => P (places (cone rim) f) level up down
      (corner _ f (some s)) (corner _ f (some t)) :=
  places_square_no_price (cone_simply_connected rim) f up down _

/-- The m-gon filled from a center. Any reading and any two rates fail at its
corners. -/
theorem filled_polygon_no_price {m : Nat} (big : 4 ≤ m)
    (f : Option (Fin m) → Int) (up down : Nat) :
    ¬ Ranks (rimDistance m) fun i j => P (places (cone (ring m)) f) level up down
      (corner _ f (some i)) (corner _ f (some j)) :=
  places_polygon_no_price (cone_simply_connected (ring m)) f up down big _

/-! ### Several readings and a one-way cycle -/

/-- A meter with several readings, each with its own two rates. -/
abbrev Meter (V : Type u) := List ((V → Int) × Nat × Nat)

/-- The sum of the directed prices of all readings. -/
def total : Meter V → {a b : V} → Walk R a b → Nat
  | [], _, _, _ => 0
  | (f, up, down) :: L, _, _, p => price f up down p + total L p

/-- The potential of a meter. -/
def potential : Meter V → V → Int
  | [], _ => 0
  | (f, up, down) :: L, v => (up - down) * f v + potential L v

theorem total_back (L : Meter V) (p : Walk R a b) :
    (total L p : Int) - total L p.back = potential L b - potential L a := by
  induction L with
  | nil => simp [total, potential]
  | cons m L ih =>
    obtain ⟨f, up, down⟩ := m
    have h1 := two_price (f := f) up down p
    have h2 := two_price (f := f) up down p.back
    rw [travel_back] at h2
    rw [Int.mul_sub] at h1 h2
    simp only [total, potential]
    omega

/-- The least total price over all walks from x to y. -/
noncomputable def J (R : Region V) (L : Meter V) (x y : V) : Nat :=
  least (fun _ : Walk R x y => True) (total L)

/-- The least prices of the two directions differ by a difference of
potentials, also for several readings together. -/
theorem J_difference (L : Meter V) (joined : Nonempty (Walk R x y)) :
    (J R L x y : Int) - J R L y x = potential L y - potential L x := by
  obtain ⟨p⟩ := joined
  obtain ⟨⟨q, _, hq⟩, low⟩ := least_spec (C := fun _ : Walk R x y => True) (total L) ⟨p, trivial⟩
  obtain ⟨⟨r, _, hr⟩, low'⟩ := 
    least_spec (C := fun _ : Walk R y x => True) (total L) ⟨p.back, trivial⟩
  have h1 := low r.back trivial
  have h2 := low' q.back trivial
  have h3 := total_back L q
  have h4 := total_back L r
  unfold J
  omega

/-- **A one-way cycle has no such meter.** Take n ≥ 3 states in a cycle. One
step forward costs c and the same step back costs n - 1 times as much, as for
a command that only turns forward. No number of readings with any rates gives
these prices, in any region, filled or not. -/
theorem one_way_cycle (joined : ∀ x y, Nonempty (Walk R x y)) (L : Meter V)
    {n c : Nat} (big : 3 ≤ n) (pos : 0 < c) (seat : Nat → V)
    (closed : seat n = seat 0) :
    ¬ ∀ i, i < n → J R L (seat i) (seat (i+1)) = c ∧
      J R L (seat (i+1)) (seat i) = (n - 1) * c := by
  intro h
  have gain : 2 * c ≤ (n - 1) * c := Nat.mul_le_mul_right c (by omega)
  have down : ∀ i, i ≤ n →
      potential L (seat i) + i ≤ potential L (seat 0) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨h2, h3⟩ := h i (by omega)
      have h4 := J_difference L (joined (seat i) (seat (i+1)))
      omega
  have := down n (Nat.le_refl n)
  rw [closed] at this
  omega

/-! ### Finer heights change nothing

Whole heights are enough. Cut every unit of height into N parts. The heights
are then the whole values of the reading N f. -/

/-- The sum of g 0, ..., g (n-1). -/
def sum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum g n + g n

theorem sum_shift (t : Int) (N n : Nat) :
    sum (fun s => (t + 1 + s) / N) n
      = sum (fun s => (t + s) / N) n + (t + n) / N - t / N := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have e : t + 1 + (n : Int) = t + ((n + 1 : Nat) : Int) := by omega
    simp only [sum, ih, e]
    omega

theorem sum_next (t : Int) {N : Nat} (pos : 0 < N) :
    sum (fun s => (t + 1 + s) / N) N = sum (fun s => (t + s) / N) N + 1 := by
  rw [sum_shift]
  have := Int.add_mul_ediv_right t 1 (c := (N : Int)) (by omega)
  rw [Int.one_mul] at this
  omega

theorem sum_add (t : Int) {N : Nat} (pos : 0 < N) (k : Nat) :
    sum (fun s => (t + k + s) / N) N = sum (fun s => (t + s) / N) N + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : t + ((k + 1 : Nat) : Int) = t + k + 1 := by omega
    rw [e, sum_next _ pos, ih]
    omega

theorem sum_sub (g h : Nat → Int) (n : Nat) :
    sum (fun s => h s - g s) n = sum h n - sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_congr {g h : Nat → Int} (e : ∀ s, g s = h s) (n : Nat) :
    sum g n = sum h n := by
  have : g = h := funext e
  rw [this]

/-- Round two heights in all N ways. The gaps add up to the gap. -/
theorem sum_gap (t t' : Int) {N : Nat} (pos : 0 < N) :
    sum (fun s => (((t + s) / N - (t' + s) / N).natAbs : Int)) N
      = (t - t').natAbs := by
  have one : ∀ (t : Int) (k : Nat),
      sum (fun s => (t + k + s) / N - (t + s) / N) N = k := by
    intro t k
    rw [sum_sub, sum_add _ pos]
    omega
  have mono : ∀ (t : Int) (k s : Nat), (t + s) / N ≤ (t + k + s) / (N : Int) :=
    fun t k s => Int.ediv_le_ediv (by omega) (by omega)
  rcases Int.le_total t t' with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t' - t by omega)
    have e : t' = t + k := by omega
    subst e
    rw [sum_congr (h := fun s => (t + k + s) / N - (t + s) / N), one]
    · omega
    · intro s
      have := mono t k s
      omega
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t - t' by omega)
    have e : t = t' + k := by omega
    subst e
    rw [sum_congr (h := fun s => (t' + k + s) / N - (t' + s) / N), one]
    · omega
    · intro s
      have := mono t' k s
      omega

/-- The reading with every unit cut into N parts. -/
def finer (N : Nat) (f : V → Int) : V → Int := fun v => N * f v

theorem round_low {N : Nat} (pos : 0 < N) (s : Nat) {m h : Int}
    (l : N * m ≤ h) : m ≤ (h + s) / N := by
  apply Int.le_ediv_of_mul_le (by omega)
  rw [Int.mul_comm]
  omega

theorem round_high {N : Nat} {s : Nat} (lt : s < N) {m h : Int}
    (l : h ≤ N * m) : (h + s) / N ≤ m := by
  apply Int.le_of_lt_add_one
  apply Int.ediv_lt_of_lt_mul (by omega)
  rw [Int.add_mul, Int.mul_comm, Int.one_mul]
  omega

/-- A place seen on the finer scale. -/
def Place.scale (N : Nat) (p : Place R f) : Place R (finer N f) where
  a := p.a
  b := p.b
  c := p.c
  cell := p.cell
  height := N * p.height
  takes := by
    have m : ∀ {s t : Int}, s ≤ t → (N : Int) * s ≤ N * t :=
      fun h => Int.mul_le_mul_of_nonneg_left h (by omega)
    exact ⟨p.takes.1.imp m (Or.imp m m), p.takes.2.imp m (Or.imp m m)⟩

/-- Round a fine place to a whole height. There are N ways. -/
def Place.round {N : Nat} {s : Nat} (lt : s < N) (p : Place R (finer N f)) :
    Place R f where
  a := p.a
  b := p.b
  c := p.c
  cell := p.cell
  height := (p.height + s) / N
  takes :=
    have pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le s) lt
    ⟨p.takes.1.imp (round_low pos s) (Or.imp (round_low pos s) (round_low pos s)),
      p.takes.2.imp (round_high lt) (Or.imp (round_high lt) (round_high lt))⟩

theorem round_scale {N : Nat} {s : Nat} (lt : s < N) (p : Place R f) :
    (p.scale N).round lt = p := by
  have e : ((N : Int) * p.height + s) / N = p.height := by
    have h1 := round_low (N := N) (by omega) s (Int.le_refl (N * p.height))
    have h2 := round_high lt (Int.le_refl (N * p.height))
    omega
  cases p with
  | mk a b c cell height takes =>
    simp only [Place.scale, Place.round] at e ⊢
    simp only [e]

theorem scale_adj (N : Nat) {p q : Place R f} (h : (places R f).Adj p q) :
    (places R (finer N f)).Adj (p.scale N) (q.scale N) := by
  obtain ⟨a, b, c, k, hp, hq⟩ := h
  exact ⟨a, b, c, k, hp, hq⟩

theorem round_adj {N s : Nat} (lt : s < N) {p q : Place R (finer N f)}
    (h : (places R (finer N f)).Adj p q) :
    (places R f).Adj (p.round lt) (q.round lt) := by
  obtain ⟨a, b, c, k, hp, hq⟩ := h
  exact ⟨a, b, c, k, hp, hq⟩

theorem scale_walk (N : Nat) {p q : Place R f} (w : Walk (places R f) p q) :
    ∃ w' : Walk (places R (finer N f)) (p.scale N) (q.scale N),
      travel level w' = N * travel level w := by
  induction w with
  | stay p => exact ⟨.stay _, rfl⟩
  | @step p q r h w ih =>
    obtain ⟨w', e⟩ := ih
    refine ⟨.step (scale_adj N h) w', ?_⟩
    simp only [travel, e, level, Place.scale, Nat.mul_add]
    rw [← Int.mul_sub, Int.natAbs_mul, Int.natAbs_ofNat]

def roundWalk {N s : Nat} (lt : s < N) : {p q : Place R (finer N f)} →
    Walk (places R (finer N f)) p q → Walk (places R f) (p.round lt) (q.round lt)
  | _, _, .stay _ => .stay _
  | _, _, .step h w => .step (round_adj lt h) (roundWalk lt w)

theorem round_walk {N : Nat} (pos : 0 < N) {p q : Place R (finer N f)}
    (w : Walk (places R (finer N f)) p q) :
    sum (fun s => if lt : s < N then (travel level (roundWalk lt w) : Int) else 0) N
      = travel level w := by
  have add : ∀ (g h : Nat → Int) (n : Nat),
      sum (fun s => g s + h s) n = sum g n + sum h n := by
    intro g h n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sum, ih]; omega
  have cong : ∀ {g h : Nat → Int} (n : Nat), (∀ s, s < n → g s = h s) →
      sum g n = sum h n := by
    intro g h n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro e
      simp only [sum]
      rw [ih fun s hs => e s (by omega), e n (by omega)]
  induction w with
  | stay _ =>
    rw [cong (h := fun _ => 0) N]
    · simp only [travel]
      have : ∀ n, sum (fun _ => 0) n = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp only [sum, ih]; rfl
      rw [this]; rfl
    · intro s hs
      simp [hs, roundWalk, travel]
  | @step p p' q h w ih =>
    have e := sum_gap (level p) (level p') pos
    rw [cong (h := fun s => (((level p + s) / N - (level p' + s) / N).natAbs : Int)
      + (if lt : s < N then (travel level (roundWalk lt w) : Int) else 0)) N, add, e, ih]
    · simp only [travel]; omega
    · intro s hs
      simp only [hs, dif_pos, roundWalk, travel]
      rfl

theorem sum_least {g : Nat → Int} {m : Int} (n : Nat) (low : ∀ s, s < n → m ≤ g s) :
    n * m ≤ sum g n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have h1 := ih fun s hs => low s (by omega)
    have h2 := low n (by omega)
    simp only [sum, Int.natCast_add, Int.add_mul]
    omega

/-- **Finer heights do not help.** Allow straight moves to stop at all heights
that are multiples of 1/N. The least travel between two places stays the
same. Measured in units of 1/N it is N times as large. -/
theorem D_finer {N : Nat} (pos : 0 < N) {p q : Place R f}
    (joined : Nonempty (Walk (places R f) p q)) :
    D (places R (finer N f)) level (p.scale N) (q.scale N)
      = N * D (places R f) level p q := by
  obtain ⟨w⟩ := joined
  obtain ⟨w1, e1⟩ := (D_spec (f := level) w).1
  obtain ⟨w2, e2⟩ := scale_walk N w1
  have h1 := D_le (f := level) w2
  obtain ⟨w3, e3⟩ := (D_spec (f := level) w2).1
  have h2 := round_walk pos w3
  have h3 := sum_least (m := D (places R f) level p q) N
    (g := fun s => if lt : s < N then (travel level (roundWalk lt w3) : Int) else 0)
    (by
      intro s lt
      simp only [lt, dif_pos]
      have h := D_le (f := level) (roundWalk lt w3)
      have e : D (places R f) level ((p.scale N).round lt) ((q.scale N).round lt)
          = D (places R f) level p q := by rw [round_scale, round_scale]
      omega)
  rw [e1] at e2
  rw [h2, e3, ← Int.natCast_mul] at h3
  omega

/-! ### Walks along edges alone are not enough -/

/-- A reading on the filled square. -/
def skew : Option State → Int
  | some (true, false) => 1
  | some (false, true) => -1
  | none => 1
  | _ => 0

/-- The travel needed to leave the corner (false, false) along edges. -/
def skewGap : Option State → Int
  | some (false, false) => 0
  | some (true, true) => 2
  | _ => 1

/-- **Why places are needed.** If walks may only follow edges and the reading
may change by more than one along an edge, the four-point inequality can
fail, even in a filled square. -/
theorem corner_walks_fail : ¬ FourPoint (D (cone rim) skew) := by
  intro four
  have key := four (some (false, false)) (some (true, false))
    (some (true, true)) (some (false, true))
  have side : ∀ s t : State, apart s t = 1 →
      D (cone rim) skew (some s) (some t) ≤ (skew (some s) - skew (some t)).natAbs := by
    intro s t h
    have j : (cone rim).Adj (some s) (some t) := h
    have := D_le (f := skew) (.step j (.stay _))
    simpa only [travel, Nat.add_zero] using this
  have h1 := side (false, false) (true, false) rfl
  have h2 := side (true, true) (false, true) rfl
  have h3 := side (true, false) (true, true) rfl
  have h4 := side (false, false) (false, true) rfl
  have joined := (cone_simply_connected rim).joined
  obtain ⟨p, hp⟩ := joined (some (true, false)) (some (false, true)) |>.elim
    fun p => (D_spec (f := skew) p).1
  have h5 := gap_le_travel (f := skew) p
  obtain ⟨q, hq⟩ := joined (some (false, false)) (some (true, true)) |>.elim
    fun p => (D_spec (f := skew) p).1
  have edge : ∀ s t : Option State, (cone rim).Adj s t →
      (skewGap s - skewGap t).natAbs ≤ (skew s - skew t).natAbs := by
    intro s t h
    rcases s with _ | ⟨s1, s2⟩ <;> rcases t with _ | ⟨t1, t2⟩
    · decide
    · clear h; revert t1 t2; decide
    · clear h; revert s1 s2; decide
    · have k : apart (s1, s2) (t1, t2) = 1 := h
      clear h
      revert k
      revert s1 s2 t1 t2
      decide
  have slower : ∀ {s t : Option State} (r : Walk (cone rim) s t),
      (skewGap s - skewGap t).natAbs ≤ travel skew r := by
    intro s t r
    induction r with
    | stay _ => simp [travel]
    | step h _ ih =>
      have := edge _ _ h
      simp only [travel]
      omega
  have h6 := slower q
  simp only [skew, skewGap] at h1 h2 h3 h4 h5 h6
  simp at h1 h2 h3 h4 h5 h6
  omega

/-! ### Readings and rates of any kind

The price formula does not need whole numbers. The reading may take values in
any commutative group with a total order that fits the addition, such as the
rational or the real numbers. A rate is any additive map that keeps
nonnegative values nonnegative, such as multiplication by a nonnegative
number. -/

/-- A commutative group with a total order that fits the addition. -/
class OrderedGroup (G : Type v) extends Add G, Neg G,
    OfNat G (nat_lit 0), LE G where
  add_assoc : ∀ a b c : G, a + b + c = a + (b + c)
  add_comm : ∀ a b : G, a + b = b + a
  zero_add : ∀ a : G, 0 + a = a
  neg_add : ∀ a : G, -a + a = 0
  le_trans : ∀ {a b c : G}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : G}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : G, a ≤ b ∨ b ≤ a
  add_le : ∀ {a b : G} (c : G), a ≤ b → c + a ≤ c + b

instance : OrderedGroup Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  add_le c h := Int.add_le_add_left h c

/-- A rate turns an amount of movement into a price. -/
structure Rate (G H : Type v) [OrderedGroup G] [OrderedGroup H] where
  of : G → H
  add : ∀ s t, of (s + t) = of s + of t
  keep : ∀ s, 0 ≤ s → 0 ≤ of s

/-- Whole prices per unit are rates. -/
def wholeRate (n : Nat) : Rate Int Int where
  of s := n * s
  add := Int.mul_add _
  keep _ h := Int.mul_nonneg (by omega) h

namespace Group

variable {G H : Type v} [OrderedGroup G] [OrderedGroup H]

instance : Std.Associative (α := G) (· + ·) := ⟨OrderedGroup.add_assoc⟩
instance : Std.Commutative (α := G) (· + ·) := ⟨OrderedGroup.add_comm⟩

theorem add_zero (s : G) : s + 0 = s := by
  rw [OrderedGroup.add_comm, OrderedGroup.zero_add]

theorem add_neg (s : G) : s + -s = 0 := by
  rw [OrderedGroup.add_comm, OrderedGroup.neg_add]

theorem cancel {r s t : G} (h : r + s = r + t) : s = t := by
  have : -r + (r + s) = -r + (r + t) := by rw [h]
  rwa [← OrderedGroup.add_assoc, ← OrderedGroup.add_assoc,
    OrderedGroup.neg_add, OrderedGroup.zero_add, OrderedGroup.zero_add] at this

theorem le_refl (s : G) : s ≤ s := (OrderedGroup.le_total s s).elim id id

theorem le_cancel {r s t : G} (h : r + s ≤ r + t) : s ≤ t := by
  have := OrderedGroup.add_le (-r) h
  rwa [← OrderedGroup.add_assoc, ← OrderedGroup.add_assoc,
    OrderedGroup.neg_add, OrderedGroup.zero_add, OrderedGroup.zero_add] at this

theorem add_le_add {p q r s : G} (h : p ≤ q) (k : r ≤ s) : p + r ≤ q + s := by
  have h1 := OrderedGroup.add_le p k
  have h2 := OrderedGroup.add_le s h
  rw [OrderedGroup.add_comm s p, OrderedGroup.add_comm s q] at h2
  exact OrderedGroup.le_trans h1 h2

theorem half_le {s t : G} (h : s + s ≤ t + t) : s ≤ t := by
  rcases OrderedGroup.le_total s t with k | k
  · exact k
  · have h1 := OrderedGroup.le_trans h (OrderedGroup.add_le t k)
    rw [OrderedGroup.add_comm t s] at h1
    exact le_cancel h1

open Classical in
/-- The upward part of a change. -/
noncomputable def up (s : G) : G := if 0 ≤ s then s else 0

theorem up_down (s : G) : up s = up (-s) + s := by
  have flip : ∀ {s : G}, 0 ≤ s → -s ≤ 0 := by
    intro s h
    have := OrderedGroup.add_le (-s) h
    rwa [add_zero, OrderedGroup.neg_add] at this
  unfold up
  by_cases h : 0 ≤ s <;> by_cases k : 0 ≤ -s
  · have e' : -s = 0 := OrderedGroup.le_antisymm (flip h) k
    rw [if_pos h, if_pos k, e', OrderedGroup.zero_add]
  · rw [if_pos h, if_neg k, OrderedGroup.zero_add]
  · rw [if_neg h, if_pos k, OrderedGroup.neg_add]
  · exfalso
    have h1 := (OrderedGroup.le_total 0 s).resolve_left h
    have h2 := OrderedGroup.add_le (-s) h1
    rw [add_zero, OrderedGroup.neg_add] at h2
    exact k h2

/-- The total upward movement of g along a walk. -/
noncomputable def rise (g : V → G) : {a b : V} → Walk R a b → G
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => up (g b + -g a) + rise g p

/-- The total downward movement of g along a walk. -/
noncomputable def fall (g : V → G) : {a b : V} → Walk R a b → G
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => up (-(g b + -g a)) + fall g p

/-- The travel is the total movement up and down. -/
noncomputable def travel (g : V → G) (p : Walk R a b) : G := rise g p + fall g p

/-- The directed price with a rate for each direction. -/
noncomputable def price (g : V → G) (A B : Rate G H) (p : Walk R a b) : H :=
  A.of (rise g p) + B.of (fall g p)

theorem rise_fall (g : V → G) (p : Walk R a b) :
    rise g p + g a = fall g p + g b := by
  induction p with
  | stay _ => rfl
  | @step a b c _ p ih =>
    have h := up_down (g b + -g a)
    simp only [rise, fall]
    rw [h]
    have e : g b + -g a + g a = g b := by
      rw [OrderedGroup.add_assoc, OrderedGroup.neg_add, add_zero]
    calc up (-(g b + -g a)) + (g b + -g a) + rise g p + g a
        = up (-(g b + -g a)) + (rise g p + (g b + -g a + g a)) := by ac_rfl
      _ = up (-(g b + -g a)) + fall g p + g c := by rw [e, ih]; ac_rfl

/-- Twice the price, with every term on the side where it is added. -/
theorem two_price (g : V → G) (A B : Rate G H) (p : Walk R a b) :
    price g A B p + price g A B p + (A.of (g a) + B.of (g b))
      = A.of (travel g p) + B.of (travel g p) + (A.of (g b) + B.of (g a)) := by
  have h1 : A.of (rise g p) + A.of (g a) = A.of (fall g p) + A.of (g b) := by
    rw [← A.add, ← A.add, rise_fall]
  have h2 : B.of (rise g p) + B.of (g a) = B.of (fall g p) + B.of (g b) := by
    rw [← B.add, ← B.add, rise_fall]
  simp only [price, travel, A.add, B.add]
  calc _ = A.of (rise g p) + B.of (fall g p) + B.of (fall g p) + B.of (g b)
          + (A.of (rise g p) + A.of (g a)) := by ac_rfl
    _ = A.of (rise g p) + B.of (fall g p) + A.of (fall g p) + A.of (g b)
          + (B.of (fall g p) + B.of (g b)) := by rw [h1]; ac_rfl
    _ = _ := by rw [← h2]; ac_rfl

/-- m is the least value of g on the class C. -/
def Least {α : Type u} (C : α → Prop) (g : α → G) (m : G) : Prop :=
  (∃ p, C p ∧ g p = m) ∧ ∀ p, C p → m ≤ g p

theorem rate_mono (A : Rate G H) {s t : G} (h : s ≤ t) : A.of s ≤ A.of t := by
  have h1 := OrderedGroup.add_le (-s) h
  rw [OrderedGroup.neg_add] at h1
  have h2 := OrderedGroup.add_le (A.of s) (A.keep _ h1)
  rw [add_zero, ← A.add, ← OrderedGroup.add_assoc, add_neg,
    OrderedGroup.zero_add] at h2
  exact h2

/-- **The price formula for any reading and any two rates.** Let m be the least
travel in a class C of walks from a to b. Then C has a least price n, and
2 n = A m + B m + (A - B) (g b - g a). The differences are written without
subtraction. -/
theorem least_price (C : Walk R a b → Prop) (g : V → G) (A B : Rate G H) {m : G}
    (hm : Least C (travel g) m) :
    ∃ n, Least C (price g A B) n ∧
      n + n + (A.of (g a) + B.of (g b))
        = A.of m + B.of m + (A.of (g b) + B.of (g a)) := by
  obtain ⟨⟨p, hp, ep⟩, low⟩ := hm
  refine ⟨price g A B p, ⟨⟨p, hp, rfl⟩, ?_⟩, by rw [two_price, ep]⟩
  intro q hq
  have h1 : travel g p ≤ travel g q := by rw [ep]; exact low q hq
  have h2 := add_le_add (add_le_add (rate_mono A h1) (rate_mono B h1))
    (le_refl (A.of (g b) + B.of (g a)))
  rw [← two_price, ← two_price,
    OrderedGroup.add_comm _ (A.of (g a) + B.of (g b)),
    OrderedGroup.add_comm _ (A.of (g a) + B.of (g b))] at h2
  exact half_le (le_cancel h2)

end Group

/-! ### Class by class: the covering region

Now the region may have holes. Walks are compared only with walks that deform
to them. The covering region has one vertex for each vertex v and each class
of walks from a fixed start o to v. It has no hole. -/

/-- Walks from o to v up to deformation. -/
def classes (R : Region V) (o v : V) : Setoid (Walk R o v) where
  r := Deform
  iseqv := ⟨.refl, .symm, .trans⟩

abbrev Class (R : Region V) (o v : V) := Quotient (classes R o v)

variable {o : V}

/-- Continue a class of walks along a walk. -/
def extend (s : Class R o a) (r : Walk R a b) : Class R o b :=
  Quotient.liftOn s (fun p => Quotient.mk (classes R o b) (p.append r))
    fun _ _ h => Quotient.sound (s := classes R o b) (deform_left h r)

theorem extend_stay (s : Class R o a) : extend s (.stay a) = s := by
  induction s using Quotient.ind with
  | _ p => simp only [extend, Quotient.liftOn, Quotient.mk, Quot.liftOn, append_stay]

theorem extend_append (s : Class R o a) (p : Walk R a b) (q : Walk R b c) :
    extend (extend s p) q = extend s (p.append q) := by
  induction s using Quotient.ind with
  | _ r => simp only [extend, Quotient.liftOn, Quotient.mk, Quot.liftOn, append_assoc]

theorem extend_deform (s : Class R o a) {p q : Walk R a b} (h : Deform p q) :
    extend s p = extend s q := by
  induction s using Quotient.ind with
  | _ r => exact Quotient.sound (s := classes R o b) (deform_right r h)

theorem extend_exact (s : Class R o a) {p q : Walk R a b}
    (h : extend s p = extend s q) : Deform p q := by
  induction s using Quotient.ind with
  | _ r => exact cancel_left r (Quotient.exact (s := classes R o b) h)

/-- One step as a walk. -/
def hop (h : R.Adj a b) : Walk R a b := .step h (.stay b)

/-- The covering region. -/
def cover (R : Region V) (o : V) : Region (Σ v, Class R o v) where
  Adj s t := ∃ h : R.Adj s.1 t.1, extend s.2 (hop h) = t.2
  Tri s t r := ∃ k : R.Tri s.1 t.1 r.1,
    extend s.2 (hop (R.first k)) = t.2 ∧ extend t.2 (hop (R.second k)) = r.2
  symm := by
    intro s t ⟨h, e⟩
    refine ⟨R.symm h, ?_⟩
    rw [← e, extend_append, ← extend_stay s.2, extend_append]
    exact extend_deform _ (.backtrack h _)
  first := fun ⟨k, e, _⟩ => ⟨R.first k, e⟩
  second := fun ⟨k, _, e⟩ => ⟨R.second k, e⟩
  third := by
    intro s t r ⟨k, e, e'⟩
    refine ⟨R.third k, ?_⟩
    rw [← e', ← e, extend_append]
    exact (extend_deform _ (.push k _)).symm

theorem cover_adj {s t : Σ v, Class R o v} (h : (cover R o).Adj s t) :
    R.Adj s.1 t.1 := by
  obtain ⟨h, _⟩ := h
  exact h

/-- Forget the class. -/
def down : {s t : Σ v, Class R o v} → Walk (cover R o) s t → Walk R s.1 t.1
  | _, _, .stay _ => .stay _
  | _, _, .step h p => .step (cover_adj h) (down p)

theorem down_extend {s t : Σ v, Class R o v} (p : Walk (cover R o) s t) :
    extend s.2 (down p) = t.2 := by
  induction p with
  | stay _ => exact extend_stay _
  | step h p ih =>
    have e : extend _ (hop (cover_adj h)) = _ := h.elim fun _ e => e
    rw [← ih, ← e, extend_append]
    rfl

theorem down_travel {s t : Σ v, Class R o v} (p : Walk (cover R o) s t) :
    travel (fun s => f s.1) p = travel f (down p) := by
  induction p with
  | stay _ => rfl
  | step _ _ ih => simp only [down, travel, ih]

theorem raise (r : Walk R a b) : ∀ (s : Class R o a) (t : Class R o b),
    extend s r = t → ∃ p : Walk (cover R o) ⟨a, s⟩ ⟨b, t⟩, down p = r := by
  induction r with
  | stay a =>
    intro s t e
    rw [extend_stay] at e
    subst e
    exact ⟨.stay _, rfl⟩
  | @step a b c h r ih =>
    intro s t e
    obtain ⟨p, hp⟩ := ih (extend s (hop h)) t (by rw [extend_append]; exact e)
    have j : (cover R o).Adj ⟨a, s⟩ ⟨b, extend s (hop h)⟩ := ⟨h, rfl⟩
    exact ⟨.step j p, by rw [← hp]; rfl⟩

theorem down_inj {s t : Σ v, Class R o v} (p : Walk (cover R o) s t) :
    ∀ q : Walk (cover R o) s t, down p = down q → p = q := by
  induction p with
  | stay s =>
    intro q e
    cases q with
    | stay _ => rfl
    | step h q => simp [down] at e
  | @step s m t h p ih =>
    intro q e
    cases q with
    | stay _ => simp [down] at e
    | @step _ m' _ h' q =>
      obtain ⟨m, k⟩ := m
      obtain ⟨m', k'⟩ := m'
      simp only [down, Walk.step.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1
      have e3 : k = k' := by
        obtain ⟨_, e⟩ := h
        obtain ⟨_, e'⟩ := h'
        exact e.symm.trans e'
      subst e3
      rw [ih q (eq_of_heq e2)]

theorem down_step {s : Class R o a} {t : Class R o c} {h : R.Adj a b}
    {r : Walk R b c} {p : Walk (cover R o) ⟨a, s⟩ ⟨c, t⟩}
    (e : down p = .step h r) :
    ∃ q : Walk (cover R o) ⟨b, extend s (hop h)⟩ ⟨c, t⟩, down q = r ∧
      p = .step ⟨h, rfl⟩ q := by
  have e1 := down_extend p
  rw [e] at e1
  obtain ⟨q, hq⟩ := raise r (extend s (hop h)) t (by rw [extend_append]; exact e1)
  exact ⟨q, hq, down_inj _ _ (by rw [e, ← hq]; rfl)⟩

theorem raise_deform {p q : Walk R a b} (h : Deform p q) :
    ∀ (s : Class R o a) (t : Class R o b)
      (p' q' : Walk (cover R o) ⟨a, s⟩ ⟨b, t⟩),
      down p' = p → down q' = q → Deform p' q' := by
  induction h with
  | refl _ =>
    intro s t p' q' e e'
    rw [down_inj p' q' (e.trans e'.symm)]
    exact .refl _
  | symm _ ih => intro s t p' q' e e'; exact (ih s t q' p' e' e).symm
  | trans h _ ih1 ih2 =>
    intro s t p' q' e e'
    have e1 := down_extend p'
    rw [e] at e1
    obtain ⟨r, hr⟩ := raise _ s t ((extend_deform s h).symm.trans e1)
    exact (ih1 s t p' r e hr).trans (ih2 s t r q' hr e')
  | later h _ ih =>
    intro s t p' q' e e'
    obtain ⟨p1, h1, e1⟩ := down_step e
    obtain ⟨q1, h2, e2⟩ := down_step e'
    rw [e1, e2]
    exact .later _ (ih _ t p1 q1 h1 h2)
  | @backtrack a b c h p =>
    intro s t p' q' e e'
    have j : (cover R o).Adj ⟨a, s⟩ ⟨b, extend s (hop h)⟩ := ⟨h, rfl⟩
    have e1 : p' = .step j (.step ((cover R o).symm j) q') :=
      down_inj _ _ (by rw [e, ← e']; rfl)
    rw [e1]
    exact .backtrack j q'
  | @push a b c d k p =>
    intro s t p' q' e e'
    obtain ⟨p1, h1, e1⟩ := down_step e
    obtain ⟨p2, h2, e2⟩ := down_step h1
    have tri : (cover R o).Tri ⟨a, s⟩ ⟨b, extend s (hop (R.first k))⟩
        ⟨c, extend (extend s (hop (R.first k))) (hop (R.second k))⟩ :=
      ⟨k, rfl, rfl⟩
    have e3 : q' = .step ((cover R o).third tri) p2 :=
      down_inj _ _ (by rw [e', ← h2]; rfl)
    rw [e1, e2, e3]
    exact .push tri p2

/-- The covering region has no hole. -/
theorem cover_simply_connected (R : Region V) (o : V) :
    SimplyConnected (cover R o) where
  joined := by
    have from_start : ∀ s : Σ v, Class R o v, Nonempty (Walk (cover R o)
        ⟨o, Quotient.mk (classes R o o) (.stay o)⟩ s) := by
      intro ⟨v, s⟩
      induction s using Quotient.ind with
      | _ p =>
        obtain ⟨q, _⟩ := raise p (Quotient.mk (classes R o o) (.stay o))
          (Quotient.mk (classes R o v) p) rfl
        exact ⟨q⟩
    intro s t
    obtain ⟨p⟩ := from_start s
    obtain ⟨q⟩ := from_start t
    exact ⟨p.back.append q⟩
  contract := by
    intro ⟨v, s⟩ p
    have e := down_extend p
    have h : Deform (down p) (.stay v) :=
      extend_exact s (e.trans (extend_stay s).symm)
    exact raise_deform h s s p (.stay _) rfl rfl

/-- The least travel in the covering region is the least travel in a class. -/
theorem cover_D {s : Class R o a} {t : Class R o b} (p : Walk R a b)
    (e : extend s p = t) :
    D (cover R o) (fun s => f s.1) ⟨a, s⟩ ⟨b, t⟩ = classD f p := by
  obtain ⟨p', _⟩ := raise p s t e
  obtain ⟨⟨q, hq⟩, low⟩ := D_spec (f := fun s : Σ v, Class R o v => f s.1) p'
  obtain ⟨⟨r, hr, er⟩, low'⟩ := classD_least (f := f) p
  obtain ⟨r', hr'⟩ := raise r s t ((extend_deform s hr).trans e)
  have h1 := low r'
  have h2 := low' (down q) (extend_exact s ((down_extend q).trans e.symm))
  rw [down_travel, hr'] at h1
  rw [down_travel] at hq
  omega

/-- **The four-point inequality class by class.** Four walks A, B, C and E
form a closed walk that deforms to a point. The region may have holes
elsewhere. Then the least travels in the classes of the four sides and of the
two ways across obey the four-point inequality. -/
theorem class_four_point (slow : Slow R f) (A : Walk R x y) (B : Walk R y z)
    (C : Walk R z w) (E : Walk R w x)
    (filled : Deform (A.append (B.append (C.append E))) (.stay x)) :
    classD f (A.append B) + classD f (B.append C)
      ≤ max (classD f A + classD f C) (classD f B + classD f E) := by
  let s : Class R x x := Quotient.mk (classes R x x) (.stay x)
  have key := four_point (f := fun s : Σ v, Class R x v => f s.1)
    (cover_simply_connected R x) (fun _ _ h => slow _ _ (cover_adj h))
    ⟨x, s⟩ ⟨y, extend s A⟩ ⟨z, extend (extend s A) B⟩
    ⟨w, extend (extend (extend s A) B) C⟩
  have e : extend (extend (extend (extend s A) B) C) E = s := by
    rw [extend_append, extend_append, extend_append,
      extend_deform s filled, extend_stay]
  rw [D_symm (cover_simply_connected R x) ⟨x, s⟩ ⟨w, _⟩] at key
  rw [cover_D A rfl, cover_D B rfl, cover_D C rfl, cover_D E e,
    cover_D (A.append B) (extend_append _ _ _).symm,
    cover_D (B.append C) (extend_append _ _ _).symm] at key
  exact key

/-! ### Class by class for every reading -/

/-- v is a corner of the cell of p or of the cell of q. -/
def Used (p q : Place R f) (v : V) : Prop :=
  On p.a p.b p.c v ∨ On q.a q.b q.c v

theorem pair_hull {p q : Place R f} {u v : V} (e : u = v ∨ R.Adj u v)
    (all : ∀ t, Used p q t → t = u ∨ t = v) :
    ∃ a b c, Cell R a b c ∧ Used p q a ∧ Used p q b ∧ Used p q c ∧
      p.In a b c ∧ q.In a b c := by
  have one : ∀ t, (∀ s, Used p q s → s = t) →
      ∃ a b c, Cell R a b c ∧ Used p q a ∧ Used p q b ∧ Used p q c ∧
        p.In a b c ∧ q.In a b c := by
    intro t h
    have u : Used p q t := by rw [← h p.a (Or.inl on_a)]; exact Or.inl on_a
    have g : ∀ s, Used p q s → On t t t s := fun s hs => Or.inl (h s hs)
    exact ⟨t, t, t, .vertex t, u, u, u,
      ⟨g _ (Or.inl on_a), g _ (Or.inl on_b), g _ (Or.inl on_c)⟩,
      ⟨g _ (Or.inr on_a), g _ (Or.inr on_b), g _ (Or.inr on_c)⟩⟩
  by_cases hu : Used p q u
  · by_cases hv : Used p q v
    · rcases e with e | e
      · subst e
        exact one u fun s hs => (all s hs).elim id id
      · have g : ∀ s, Used p q s → On u v v s := fun s hs =>
          (all s hs).elim Or.inl fun h => Or.inr (Or.inl h)
        exact ⟨u, v, v, .edge e, hu, hv, hv,
          ⟨g _ (Or.inl on_a), g _ (Or.inl on_b), g _ (Or.inl on_c)⟩,
          ⟨g _ (Or.inr on_a), g _ (Or.inr on_b), g _ (Or.inr on_c)⟩⟩
    · exact one u fun s hs => (all s hs).elim id
        fun h => absurd (h ▸ hs) hv
  · exact one v fun s hs => (all s hs).elim (fun h => absurd (h ▸ hs) hu) id

/-- Two places in one closed cell lie in a smallest one. -/
theorem hull {p q : Place R f} (k : Cell R a b c) (hp : p.In a b c)
    (hq : q.In a b c) :
    ∃ a b c, Cell R a b c ∧ Used p q a ∧ Used p q b ∧ Used p q c ∧
      p.In a b c ∧ q.In a b c := by
  have all : ∀ s, Used p q s → On a b c s := by
    intro s hs
    rcases hs with (e | e | e) | (e | e | e) <;> rw [e]
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
    · exact hq.1
    · exact hq.2.1
    · exact hq.2.2
  by_cases ha : Used p q a
  · by_cases hb : Used p q b
    · by_cases hc : Used p q c
      · exact ⟨a, b, c, k, ha, hb, hc, hp, hq⟩
      · exact pair_hull (corners_near k on_a on_b) fun s hs => by
          rcases all s hs with e | e | e
          · exact Or.inl e
          · exact Or.inr e
          · exact absurd (e ▸ hs) hc
    · exact pair_hull (corners_near k on_a on_c) fun s hs => by
        rcases all s hs with e | e | e
        · exact Or.inl e
        · exact absurd (e ▸ hs) hb
        · exact Or.inr e
  · exact pair_hull (corners_near k on_b on_c) fun s hs => by
      rcases all s hs with e | e | e
      · exact absurd (e ▸ hs) ha
      · exact Or.inl e
      · exact Or.inr e

theorem used_on {p q : Place R f} (hp : p.In a b c) (hq : q.In a b c) {v : V}
    (h : Used p q v) : On a b c v := by
  rcases h with (e | e | e) | (e | e | e) <;> rw [e]
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2
  · exact hq.1
  · exact hq.2.1
  · exact hq.2.2

/-- A straight move has a standard form in unit moves. Inside every cell that
contains the move it deforms to every other form. -/
theorem fine_exists {p q : Place R f} (h : (places R f).Adj p q) :
    ∃ w : Walk (unit R f) p q,
      travel level w = (level p - level q).natAbs ∧
      ∀ a b c, p.In a b c → q.In a b c → Inside a b c w := by
  obtain ⟨a, b, c, k, hp, hq⟩ := h
  obtain ⟨a', b', c', k', ua, ub, uc, hp', hq'⟩ := hull k hp hq
  exact ⟨ladder k' p q hp' hq', travel_ladder k' _ _ _ (Nat.le_refl _),
    fun _ _ _ ip iq => (ladder_in k' hp' hq').part (used_on ip iq ua)
      (used_on ip iq ub) (used_on ip iq uc)⟩

noncomputable def fineStep {p q : Place R f} (h : (places R f).Adj p q) :
    Walk (unit R f) p q := Classical.choose (fine_exists h)

theorem fineStep_travel {p q : Place R f} (h : (places R f).Adj p q) :
    travel level (fineStep h) = (level p - level q).natAbs :=
  (Classical.choose_spec (fine_exists h)).1

theorem fineStep_in {p q : Place R f} (h : (places R f).Adj p q)
    (hp : p.In a b c) (hq : q.In a b c) : Inside a b c (fineStep h) :=
  (Classical.choose_spec (fine_exists h)).2 _ _ _ hp hq

/-- Cut all straight moves into unit moves. -/
noncomputable def fine : {p q : Place R f} → Walk (places R f) p q →
    Walk (unit R f) p q
  | _, _, .stay _ => .stay _
  | _, _, .step h w => (fineStep h).append (fine w)

theorem fine_travel {p q : Place R f} (w : Walk (places R f) p q) :
    travel level (fine w) = travel level w := by
  induction w with
  | stay _ => rfl
  | step h w ih => simp only [fine, travel_append, fineStep_travel, ih, travel]

theorem fine_append {p q r : Place R f} (w : Walk (places R f) p q)
    (w' : Walk (places R f) q r) :
    fine (w.append w') = (fine w).append (fine w') := by
  induction w with
  | stay _ => rfl
  | step _ _ ih => simp only [Walk.append, fine, ih, append_assoc]

theorem fine_deform {p q : Place R f} {w w' : Walk (places R f) p q}
    (h : Deform w w') : Deform (fine w) (fine w') := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later h _ ih => exact deform_right _ ih
  | @backtrack p q r h w =>
    obtain ⟨a, b, c, k, hp, hq⟩ := id h
    simp only [fine]
    rw [← append_assoc]
    exact deform_left (p' := .stay _)
      (inside_deform k ((fineStep_in h hp hq).append (fineStep_in _ hq hp))
        (show Inside a b c (.stay p) from hp)) (fine w)
  | @push p q r s t w =>
    obtain ⟨a, b, c, k, hp, hq, hr⟩ := id t
    simp only [fine]
    rw [← append_assoc]
    exact deform_left
      (inside_deform k ((fineStep_in _ hp hq).append (fineStep_in _ hq hr))
        (fineStep_in _ hp hr)) (fine w)

theorem coarse_deform {p q : Place R f} {w w' : Walk (unit R f) p q}
    (h : Deform w w') : Deform (coarse w) (coarse w') := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later h _ ih => exact .later _ ih
  | backtrack h w => exact .backtrack h.1 (coarse w)
  | push t w => exact .push t.1 (coarse w)

theorem coarse_append {p q r : Place R f} (w : Walk (unit R f) p q)
    (w' : Walk (unit R f) q r) :
    coarse (w.append w') = (coarse w).append (coarse w') := by
  induction w with
  | stay _ => rfl
  | step _ _ ih => simp only [Walk.append, coarse, ih]

theorem coarse_inside (k : Cell R a b c) {p q : Place R f}
    {w : Walk (unit R f) p q} (h : Inside a b c w) :
    ∀ j : (places R f).Adj p q, Deform (coarse w) (hop j) := by
  induction w with
  | stay p =>
    intro j
    have hp : p.In a b c := h
    have t : (places R f).Tri p p p := ⟨a, b, c, k, hp, hp, hp⟩
    exact (Deform.backtrack j (.stay p)).symm.trans (.push t _)
  | @step p q r h' w ih =>
    intro j
    have hr := h.2.finish
    have t : (places R f).Tri p q r := ⟨a, b, c, k, h.1, h.2.start, hr⟩
    exact (Deform.later h'.1 (ih h.2 ((places R f).second t))).trans (.push t _)

theorem coarse_fine {p q : Place R f} (w : Walk (places R f) p q) :
    Deform (coarse (fine w)) w := by
  induction w with
  | stay _ => exact .refl _
  | step h w ih =>
    obtain ⟨a, b, c, k, hp, hq⟩ := id h
    simp only [fine, coarse_append]
    exact (deform_left (coarse_inside k (fineStep_in h hp hq) h) _).trans
      (.later h ih)

theorem classD_fine {p q : Place R f} (w : Walk (places R f) p q) :
    classD level (fine w) = classD level w := by
  obtain ⟨⟨r, hr, er⟩, low⟩ := classD_least (f := level) w
  obtain ⟨⟨s, hs, es⟩, low'⟩ := classD_least (f := level) (fine w)
  have h1 := low (coarse s) ((coarse_deform hs).trans (coarse_fine w))
  have h2 := low' (fine r) (fine_deform hr)
  rw [travel_coarse] at h1
  rw [fine_travel] at h2
  omega

/-- **The general four-point theorem.** Take any region, with or without
holes, and any integer reading on its vertices, spread linearly. Four walks
of straight moves A, B, C and E form a closed walk that deforms to a point.
Then the least travels in the classes of the four sides and of the two ways
across obey the four-point inequality. -/
theorem class_four_point_places {x y z w : Place R f}
    (A : Walk (places R f) x y) (B : Walk (places R f) y z)
    (C : Walk (places R f) z w) (E : Walk (places R f) w x)
    (filled : Deform (A.append (B.append (C.append E))) (.stay x)) :
    classD level (A.append B) + classD level (B.append C)
      ≤ max (classD level A + classD level C)
          (classD level B + classD level E) := by
  have h := fine_deform filled
  rw [fine_append, fine_append, fine_append] at h
  have key := class_four_point unit_slow (fine A) (fine B) (fine C) (fine E) h
  rw [← fine_append, ← fine_append] at key
  simp only [classD_fine] at key
  exact key

/-! ### Directed prices class by class -/

theorem back_append (p : Walk R a b) (q : Walk R b c) :
    (p.append q).back = q.back.append p.back := by
  induction p with
  | stay _ => simp only [Walk.append, Walk.back, append_stay]
  | step _ _ ih => simp only [Walk.append, Walk.back, ih, append_assoc]

theorem back_back (p : Walk R a b) : p.back.back = p := by
  induction p with
  | stay _ => rfl
  | step _ _ ih => simp only [Walk.back, back_append, ih, Walk.append]

theorem deform_back {p q : Walk R a b} (h : Deform p q) :
    Deform p.back q.back := by
  have h1 : Deform (q.append q.back) (.stay a) := by
    have := back_cancel q.back (.stay a)
    rwa [back_back, append_stay] at this
  have h2 := deform_right p.back ((deform_left h q.back).trans h1)
  rw [append_stay] at h2
  exact h2.symm.trans (back_cancel p q.back)

theorem classD_back (p : Walk R a b) : classD f p.back = classD f p := by
  obtain ⟨⟨r, hr, er⟩, low⟩ := classD_least (f := f) p
  obtain ⟨⟨s, hs, es⟩, low'⟩ := classD_least (f := f) p.back
  have h3 := deform_back hs
  rw [back_back] at h3
  have h1 := low s.back h3
  have h2 := low' r.back (deform_back hr)
  rw [travel_back] at h1 h2
  omega

/-- The least price in the class of p and the least price of the way back in
the same class add up to the sum of the rates times the least travel. -/
theorem class_round_trip (up down : Nat) (p : Walk R a b) :
    classP f up down p + classP f up down p.back = (up + down) * classD f p := by
  have h1 := classP_formula (f := f) up down p
  have h2 := classP_formula (f := f) up down p.back
  rw [classD_back] at h2
  have h4 : ((classP f up down p + classP f up down p.back : Nat) : Int)
      = ((up + down) * classD f p : Nat) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_add]
    rw [Int.mul_sub] at h1 h2
    omega
  exact Int.ofNat.inj h4

/-- **One filled polygon is enough.** Let n ≥ 4 and h = n/2. Cut the rim of a
filled n-gon into arcs of 1, h - 1, 1 and n - h - 1 steps. The region may have
holes elsewhere. No reading, no two rates and no strictly increasing price
list F give these four arcs and the two arcs of h steps across them their
prices class by class, in both directions. For n = 4 this is a filled
commuting square. -/
theorem filled_relation_no_price {x y z w : Place R f}
    (A : Walk (places R f) x y) (B : Walk (places R f) y z)
    (C : Walk (places R f) z w) (E : Walk (places R f) w x)
    (filled : Deform (A.append (B.append (C.append E))) (.stay x))
    (up down : Nat) {n : Nat} (big : 4 ≤ n) {F : Nat → Nat} (inc : Increasing F) :
    let Cost := fun {p q : Place R f} (r : Walk (places R f) p q) (k : Nat) =>
      classP level up down r = F k ∧ classP level up down r.back = F k
    ¬ (Cost A 1 ∧ Cost B (n/2 - 1) ∧ Cost C 1 ∧ Cost E (n - n/2 - 1) ∧
      Cost (A.append B) (n/2) ∧ Cost (B.append C) (n/2)) := by
  intro Cost ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨e1, e2⟩, ⟨s1, s2⟩, ⟨t1, t2⟩⟩
  have key := Nat.mul_le_mul_left (up + down)
    (class_four_point_places A B C E filled)
  have ra := class_round_trip (f := level) up down A
  have rb := class_round_trip (f := level) up down B
  have rc := class_round_trip (f := level) up down C
  have re := class_round_trip (f := level) up down E
  have rs := class_round_trip (f := level) up down (A.append B)
  have rt := class_round_trip (f := level) up down (B.append C)
  have i1 := inc 1 (n/2) (by omega)
  have i2 := inc (n/2 - 1) (n/2) (by omega)
  have i3 := inc.nondecreasing (n - n/2 - 1) (n/2) (by omega)
  rcases Nat.le_total (classD level A + classD level C)
      (classD level B + classD level E) with h | h
  · rw [Nat.max_eq_right h, Nat.mul_add, Nat.mul_add] at key
    omega
  · rw [Nat.max_eq_left h, Nat.mul_add, Nat.mul_add] at key
    omega

end DirectedPrice
