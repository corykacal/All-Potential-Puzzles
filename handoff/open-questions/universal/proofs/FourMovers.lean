-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FourSelectors

/-!
Four loose movers for every finite simplicial complex of dimension at most two, as displacements.
Three movers stand at t1 u(a), t2 u(b), t3 u(c) for faces a, b, c with one, two and three corners, and the fourth
stands at (t1, t2, t3). Numbers come from any ordered field `R`.
* `four_movers`: directions and sizes exist for every complex, and the poses that pass all tests are exactly the
  copy of the complex and a finite list of arms, each attached at one corner of the complex.
* `step_close`: a straight piece of a play stays in one simplex or on one arm.
* `read_off`: a play from one corner to another reads off as an edge walk that is at most as long as the travel.
Missing: the play along a given edge walk with travel equal to its length, which would make the least travel equal
to the shortest walk. Solid bodies, trims and the retraction are only on paper, see
research/universal/fewer_selectors.md.
-/
namespace FourMovers
open FourSelectors

variable {R : Type} [Num R]

/-! ## Small facts about the field -/

theorem mul_nonneg {a b : R} (h : 0 ≤ a) (g : 0 ≤ b) : 0 ≤ a * b := Num.mul_nonneg' _ _ h g
theorem mul_pos {a b : R} (h : 0 < a) (g : 0 < b) : 0 < a * b := by
  have e := mul_lt_left h g
  rwa [mul_zero] at e
theorem lt_trans {a b c : R} (h : a < b) (g : b < c) : a < c := lt_of_lt_of_le h (le_of_lt g)
theorem le_trans {a b c : R} (h : a ≤ b) (g : b ≤ c) : a ≤ c := Num.le_trans' _ _ _ h g
theorem pos_of_ne {a : R} (h : 0 ≤ a) (g : a ≠ 0) : 0 < a := fun k => g (Num.le_antisymm' _ _ k h)
theorem ne_of_pos {a : R} (h : 0 < a) : a ≠ 0 := fun e => ne_of_lt h e.symm
theorem eq_or_pos {a : R} (h : 0 ≤ a) : a = 0 ∨ 0 < a :=
  (Classical.em (a = 0)).imp id (pos_of_ne h)

theorem mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases Classical.em (a = 0) with e | e
  · exact .inl e
  · refine .inr ?_
    have k := Num.mul_inv' a e
    have : Num.inv a * (a * b) = 0 := by rw [h, mul_zero]
    have l : Num.inv a * (a * b) = (a * Num.inv a) * b := by ring
    rw [l, k, ← one_eq, one_mul] at this
    exact this

theorem mul_cancel {a b c : R} (h : a ≠ 0) (e : a * b = a * c) : b = c := by
  have : a * (b - c) = 0 := by lin
  rcases mul_eq_zero this with g | g
  · exact absurd g h
  · lin

/-- The reciprocal. -/
def rec' (a : R) : R := Num.inv a
theorem mul_rec {a : R} (h : a ≠ 0) : a * rec' a = 1 := by rw [one_eq]; exact Num.mul_inv' a h
theorem rec_pos {a : R} (h : 0 < a) : 0 < rec' a := by
  intro k
  have e := mul_rec (ne_of_pos h)
  have : 0 ≤ a * (0 - rec' a) := mul_nonneg (le_of_lt h) (by lin)
  have z : (0:R) ≤ 1 := zero_le_one
  have o : (0:R) < 1 := fun q => Num.zero_ne_one' (R := R) (by
    have := Num.le_antisymm' _ _ z q
    rw [one_eq] at this; exact this)
  lin
theorem one_pos : (0:R) < 1 := by
  intro q
  have z : (0:R) ≤ 1 := zero_le_one
  have := Num.le_antisymm' _ _ z q
  rw [one_eq] at this; exact Num.zero_ne_one' this

theorem mul_le {a b c : R} (h : 0 ≤ a) (g : b ≤ c) : a * b ≤ a * c := mul_le_left h g

/-- From `a * b ≤ a * c` with `a` positive. -/
theorem le_of_mul {a b c : R} (h : 0 < a) (g : a * b ≤ a * c) : b ≤ c := by
  refine Classical.byContradiction fun k => ?_
  have : a * c < a * b := mul_lt_left h k
  exact this g

/-- Finitely many numbers have an upper bound. -/
theorem above : ∀ l : List R, ∃ M : R, 0 ≤ M ∧ ∀ x ∈ l, x ≤ M
  | [] => ⟨0, le_refl _, fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨M, h0, h⟩ := above l
    rcases Num.le_total' a M with g | g
    · exact ⟨M, h0, fun x hx => by
        rcases List.mem_cons.mp hx with e | e
        · exact e ▸ g
        · exact h x e⟩
    · exact ⟨a, le_trans h0 g, fun x hx => by
        rcases List.mem_cons.mp hx with e | e
        · exact e ▸ le_refl _
        · exact le_trans (h x e) g⟩

/-- Finitely many positive numbers have a positive lower bound. -/
theorem below : ∀ l : List R, (∀ x ∈ l, 0 < x) → ∃ m : R, 0 < m ∧ ∀ x ∈ l, m ≤ x
  | [], _ => ⟨1, one_pos, fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: l, p => by
    obtain ⟨m, h0, h⟩ := below l fun x hx => p x (List.mem_cons_of_mem _ hx)
    rcases Num.le_total' a m with g | g
    · exact ⟨a, p a (List.mem_cons_self _ _), fun x hx => by
        rcases List.mem_cons.mp hx with e | e
        · exact e ▸ le_refl _
        · exact le_trans g (h x e)⟩
    · exact ⟨m, h0, fun x hx => by
        rcases List.mem_cons.mp hx with e | e
        · exact e ▸ g
        · exact h x e⟩

/-- An interval always has a smaller interval that misses finitely many given points. -/
theorem gap : ∀ (l : List R) (a b : R), a < b → ∃ c d : R, a ≤ c ∧ c < d ∧ d ≤ b ∧
    ∀ x ∈ l, ¬ (c < x ∧ x < d)
  | [], a, b, h => ⟨a, b, le_refl _, h, le_refl _, fun _ h => absurd h (List.not_mem_nil _)⟩
  | y :: l, a, b, h => by
    obtain ⟨c, d, h1, h2, h3, h4⟩ := gap l a b h
    rcases Classical.em (c < y ∧ y < d) with g | g
    · refine ⟨y, d, by lin, g.2, h3, fun x hx k => ?_⟩
      rcases List.mem_cons.mp hx with e | e
      · rw [e] at k; exact lt_irrefl _ k.1
      · exact h4 x e ⟨lt_trans g.1 k.1, k.2⟩
    · refine ⟨c, d, h1, h2, h3, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact g
      · exact h4 x e

def half : R := rec' 2
theorem two_pos : (0:R) < 2 := by lin [one_pos (R := R)]
theorem half_eq : (2:R) * half = 1 := mul_rec (ne_of_pos two_pos)

/-- Every open interval has a point outside a given finite list. -/
theorem dodge (l : List R) {a b : R} (h : a < b) : ∃ x, a < x ∧ x < b ∧ x ∉ l := by
  obtain ⟨c, d, h1, h2, h3, h4⟩ := gap l a b h
  have e := half_eq (R := R)
  have p := rec_pos (two_pos (R := R))
  have k1 : c < half * (c + d) := by
    have : half * (2 * c) < half * (c + d) := mul_lt_left p (by lin)
    lin [mulEQ e c]
  have k2 : half * (c + d) < d := by
    have : half * (c + d) < half * (2 * d) := mul_lt_left p (by lin)
    lin [mulEQ e d]
  exact ⟨half * (c + d), by lin, by lin, fun hx => h4 _ hx ⟨k1, k2⟩⟩


/-! ## Vectors, faces and the complex -/

/-- A vector in space. Its three coordinates belong to vertices, edges and triangles. -/
@[ext] structure Vec (R : Type) where
  x : R
  y : R
  z : R

instance : Sub (Vec R) := ⟨fun p q => ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩⟩
instance : HMul R (Vec R) (Vec R) := ⟨fun a p => ⟨a * p.x, a * p.y, a * p.z⟩⟩
instance : OfNat (Vec R) 0 := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem sub_x (p q : Vec R) : (p - q).x = p.x - q.x := rfl
@[simp] theorem sub_y (p q : Vec R) : (p - q).y = p.y - q.y := rfl
@[simp] theorem sub_z (p q : Vec R) : (p - q).z = p.z - q.z := rfl
@[simp] theorem mul_x (a : R) (p : Vec R) : (a * p).x = a * p.x := rfl
@[simp] theorem mul_y (a : R) (p : Vec R) : (a * p).y = a * p.y := rfl
@[simp] theorem mul_z (a : R) (p : Vec R) : (a * p).z = a * p.z := rfl
@[simp] theorem zero_x : (0 : Vec R).x = 0 := rfl
@[simp] theorem zero_y : (0 : Vec R).y = 0 := rfl
@[simp] theorem zero_z : (0 : Vec R).z = 0 := rfl

def det (p q r : Vec R) : R :=
  p.x * (q.y * r.z - q.z * r.y) - p.y * (q.x * r.z - q.z * r.x) + p.z * (q.x * r.y - q.y * r.x)

theorem det_zero {p q r : Vec R} {a b c : R} (d : det p q r ≠ 0)
    (e1 : a * p.x + b * q.x + c * r.x = 0) (e2 : a * p.y + b * q.y + c * r.y = 0)
    (e3 : a * p.z + b * q.z + c * r.z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : det p q r * a = 0 := by
    unfold det
    lin [mulEQ e1 (q.y * r.z - q.z * r.y), mulEQ e2 (q.x * r.z - q.z * r.x),
      mulEQ e3 (q.x * r.y - q.y * r.x)]
  have h2 : det p q r * b = 0 := by
    unfold det
    lin [mulEQ e1 (p.y * r.z - p.z * r.y), mulEQ e2 (p.x * r.z - p.z * r.x),
      mulEQ e3 (p.x * r.y - p.y * r.x)]
  have h3 : det p q r * c = 0 := by
    unfold det
    lin [mulEQ e1 (p.y * q.z - p.z * q.y), mulEQ e2 (p.x * q.z - p.z * q.x),
      mulEQ e3 (p.x * q.y - p.y * q.x)]
  exact ⟨(mul_eq_zero h1).resolve_left d, (mul_eq_zero h2).resolve_left d,
    (mul_eq_zero h3).resolve_left d⟩

/-- A face is the increasing list of its corners. -/
abbrev Face := List Nat

/-- A finite simplicial complex of dimension at most two, given by all its faces. -/
structure Complex where
  faces : List Face
  sorted : ∀ f ∈ faces, f.Pairwise (· < ·)
  size : ∀ f ∈ faces, 1 ≤ f.length ∧ f.length ≤ 3
  closed : ∀ f ∈ faces, ∀ g : Face, g ≠ [] → g.Sublist f → g ∈ faces

/-- The faces with `i` corners. -/
def Kind (K : Complex) (i : Nat) (f : Face) : Prop := f ∈ K.faces ∧ f.length = i

/-- The three pairs of selectors. -/
inductive Pair | p12 | p13 | p23
deriving DecidableEq

def Pair.lo : Pair → Nat
  | .p12 => 1 | .p13 => 1 | .p23 => 2
def Pair.hi : Pair → Nat
  | .p12 => 2 | .p13 => 3 | .p23 => 3

/-! ## The mechanism -/

section
open Classical
noncomputable def max2 (a b : R) : R := if a ≤ b then b else a
noncomputable def min2 (a b : R) : R := if a ≤ b then a else b
end

theorem max2_spec (a b : R) : a ≤ max2 a b ∧ b ≤ max2 a b ∧ (max2 a b = a ∨ max2 a b = b) := by
  unfold max2
  split
  · next h => exact ⟨h, le_refl _, .inr rfl⟩
  · next h => exact ⟨le_refl _, le_of_lt h, .inl rfl⟩

theorem min2_spec (a b : R) : min2 a b ≤ a ∧ min2 a b ≤ b ∧ (min2 a b = a ∨ min2 a b = b) := by
  unfold min2
  split
  · next h => exact ⟨le_refl _, h, .inl rfl⟩
  · next h => exact ⟨le_of_lt h, le_refl _, .inr rfl⟩

/-- A narrow bump on the quarter plane. On a ray whose first share `x/(x+y)` is in the list it
equals `n (x+y)`. It falls to zero quickly on both sides of that ray. -/
noncomputable def bump (n : R) : List R → R → R → R
  | [], _, _ => 0
  | r :: rs, x, y => max2 (bump n rs x y)
      (min2 (n * (x + y) + ((1 - r) * x - r * y)) (n * (x + y) - ((1 - r) * x - r * y)))

/-- All the data of one mechanism. -/
structure Design (R : Type) where
  /-- the direction of every face -/
  u : Face → Vec R
  /-- the shares at which the stroke of a pair is cut down -/
  cut : Pair → List R
  /-- the width of the cuts -/
  n : R
  /-- the depth of the cuts -/
  l : Pair → R
  /-- the extra height in the middle of a triangle -/
  h : R

/-- The height. The mass mover stays where it equals one. -/
noncomputable def Design.height (d : Design R) (t : Vec R) : R :=
  t.x + t.y + t.z + d.l .p12 * bump d.n (d.cut .p12) t.x t.y
    + d.l .p13 * bump d.n (d.cut .p13) t.x t.z + d.l .p23 * bump d.n (d.cut .p23) t.y t.z
    + d.h * min2 t.x (min2 t.y t.z)

/-- The strokes that the test of a pair allows. Every condition is a half plane that contains
zero, so this is a finite union of convex polygons that contain zero. -/
def Design.Stroke (d : Design R) (p : Pair) (x y : R) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ ∀ r ∈ d.cut p,
    x + y + d.l p * (d.n * (x + y) + ((1 - r) * x - r * y)) ≤ 1 ∨
    x + y + d.l p * (d.n * (x + y) - ((1 - r) * x - r * y)) ≤ 1

/-- A test of a selector against the room. It allows one segment from zero for every face. -/
def Ray (K : Complex) (d : Design R) (i : Nat) (q : Vec R) : Prop :=
  q = 0 ∨ ∃ v, Kind K i v ∧ ∃ x : R, 0 ≤ x ∧ x ≤ 1 ∧ q = x * d.u v

/-- A test between two selectors. It allows zero, the segments from zero of each of the two
selectors, and for every pair of nested faces `a` and `b` the image of the allowed strokes
under `(x, y) ↦ x u_a - y u_b`. -/
def Diff (K : Complex) (d : Design R) (p : Pair) (q : Vec R) : Prop :=
  q = 0 ∨ (∃ v, Kind K p.lo v ∧ ∃ x : R, 0 ≤ x ∧ x ≤ 1 ∧ q = x * d.u v) ∨
  (∃ w, Kind K p.hi w ∧ ∃ y : R, 0 ≤ y ∧ y ≤ 1 ∧ q = 0 - y * d.u w) ∨
  ∃ a b, Kind K p.lo a ∧ Kind K p.hi b ∧ a ⊆ b ∧
    ∃ x y : R, d.Stroke p x y ∧ q = x * d.u a - y * d.u b

/-- A pose is the displacement of each of the four movers from its place at the start. -/
@[ext] structure Pose (R : Type) where
  U1 : Vec R
  U2 : Vec R
  U3 : Vec R
  C : Vec R

/-- The poses that pass all contact tests. -/
structure Passes (K : Complex) (d : Design R) (p : Pose R) : Prop where
  ray1 : Ray K d 1 p.U1
  ray2 : Ray K d 2 p.U2
  ray3 : Ray K d 3 p.U3
  plane1 : p.C.x = p.U1.x
  plane2 : p.C.y = p.U2.y
  plane3 : p.C.z = p.U3.z
  mass : 0 ≤ p.C.x ∧ 0 ≤ p.C.y ∧ 0 ≤ p.C.z ∧ d.height p.C = 1
  diff12 : Diff K d .p12 (p.U1 - p.U2)
  diff13 : Diff K d .p13 (p.U1 - p.U3)
  diff23 : Diff K d .p23 (p.U2 - p.U3)

/-! ## Wrong pairs that look like right pairs -/

structure Rec (R : Type) where
  v : Face
  w : Face
  a : Face
  b : Face
  s : R
  r : R
  m : R

/-- The wrong pair `v, w` with the shares `s` and `1-s` gives the same displacement as the
right pair `a, b` with the shares `r` and `1-r` and the total stroke `m`. -/
structure Clash (K : Complex) (u : Face → Vec R) (p : Pair) (ρ : Rec R) : Prop where
  kv : Kind K p.lo ρ.v
  kw : Kind K p.hi ρ.w
  ka : Kind K p.lo ρ.a
  kb : Kind K p.hi ρ.b
  bad : ¬ ρ.v ⊆ ρ.w
  good : ρ.a ⊆ ρ.b
  s0 : 0 < ρ.s
  s1 : ρ.s < 1
  r0 : 0 < ρ.r
  r1 : ρ.r < 1
  m0 : 0 < ρ.m
  eq : ρ.s * u ρ.v - (1 - ρ.s) * u ρ.w = (ρ.m * ρ.r) * u ρ.a - (ρ.m * (1 - ρ.r)) * u ρ.b

/-- What is asked of the directions. `exists_generic` shows that every complex has such
directions with all coordinates between zero and one. -/
structure Generic (K : Complex) (u : Face → Vec R) : Prop where
  one : ∀ f, Kind K 1 f → (u f).x = 1
  two : ∀ f, Kind K 2 f → (u f).y = 1
  three : ∀ f, Kind K 3 f → (u f).z = 1
  /-- two directions are never parallel -/
  ind2 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, a ≠ b → ∀ x y : R, x * u a = y * u b → x = 0 ∧ y = 0
  /-- three directions never lie in one plane -/
  ind3 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, ∀ c ∈ K.faces, a ≠ b → a ≠ c → b ≠ c →
    det (u a) (u b) (u c) ≠ 0
  /-- no share of a wrong pair is also a share of a right pair -/
  apart : ∀ p ρ ρ', Clash K u p ρ → Clash K u p ρ' → ρ.s ≠ ρ'.r
  /-- where wrong pairs of the first two kinds meet, the third pair has no cut -/
  free : ∀ ρ ρ' ρ'', Clash K u .p12 ρ → Clash K u .p13 ρ' → Clash K u .p23 ρ'' →
    (1 - ρ''.r) * (ρ'.s * (1 - ρ.s)) ≠ ρ''.r * (ρ.s * (1 - ρ'.s))

/-- The largest height on the standard triangle if the third pair is left out. -/
def Design.top (d : Design R) : R := 1 + d.n * d.l .p12 + d.n * d.l .p13 + d.h

/-- The stroke limit of a pair at a cut is `1 / (1 + l n)`. This is its denominator. -/
def Design.e (d : Design R) (p : Pair) : R := 1 + d.l p * d.n

/-- The sizes are chosen one after the other: the width of the cuts, the depth for the pair of
vertex and edge, the height, the depth for vertex and triangle, and last the depth for edge and
triangle. -/
structure Fits (K : Complex) (d : Design R) : Prop where
  gen : Generic K d.u
  cut : ∀ p r, r ∈ d.cut p ↔ ∃ ρ, Clash K d.u p ρ ∧ ρ.r = r
  n0 : 0 < d.n
  n1 : 4 * d.n ≤ 1
  l0 : ∀ p, 0 ≤ d.l p
  h0 : 0 ≤ d.h
  nr : ∀ p ρ, Clash K d.u p ρ → 4 * d.n ≤ ρ.r ∧ 4 * d.n ≤ 1 - ρ.r
  na : ∀ p ρ ρ', Clash K d.u p ρ → Clash K d.u p ρ' → d.n ≤ ρ.s - ρ'.r ∨ d.n ≤ ρ'.r - ρ.s
  nf : ∀ ρ ρ' ρ'', Clash K d.u .p12 ρ → Clash K d.u .p13 ρ' → Clash K d.u .p23 ρ'' →
    d.n ≤ (1 - ρ''.r) * (ρ'.s * (1 - ρ.s)) - ρ''.r * (ρ.s * (1 - ρ'.s)) ∨
    d.n ≤ ρ''.r * (ρ.s * (1 - ρ'.s)) - (1 - ρ''.r) * (ρ'.s * (1 - ρ.s))
  big : ∀ p ρ, Clash K d.u p ρ → 1 < d.e p * ρ.m
  h12 : ∀ ρ, Clash K d.u .p12 ρ → d.e .p12 * ρ.m ≤ d.h * (d.n * (ρ.s * (1 - ρ.s)))
  h13 : ∀ ρ ρ', Clash K d.u .p12 ρ → Clash K d.u .p13 ρ' → 1 + d.h < d.e .p13 * ρ'.m * ρ.s
  h23a : ∀ ρ ρ', Clash K d.u .p12 ρ → Clash K d.u .p23 ρ' → d.top < d.e .p23 * ρ'.m * (1 - ρ.s)
  h23b : ∀ ρ ρ', Clash K d.u .p13 ρ → Clash K d.u .p23 ρ' → d.top < d.e .p23 * ρ'.m * (1 - ρ.s)
  h23c : ∀ ρ, Clash K d.u .p23 ρ → d.top < d.e .p23 * ρ.m * d.n

/-! ## The bumps -/

theorem bump_nonneg (n : R) (x y : R) : ∀ rs, 0 ≤ bump n rs x y
  | [] => le_refl _
  | _ :: rs => le_trans (bump_nonneg n x y rs) (max2_spec _ _).1

theorem bump_le {n x y : R} (h : 0 ≤ n * (x + y)) : ∀ rs, bump n rs x y ≤ n * (x + y)
  | [] => h
  | r :: rs => by
    have i := bump_le h rs
    unfold bump
    have a := max2_spec (bump n rs x y)
      (min2 (n * (x + y) + ((1 - r) * x - r * y)) (n * (x + y) - ((1 - r) * x - r * y)))
    have b := min2_spec (n * (x + y) + ((1 - r) * x - r * y)) (n * (x + y) - ((1 - r) * x - r * y))
    rcases a.2.2 with e | e <;> rw [e]
    · exact i
    · rcases Num.le_total' ((1 - r) * x) (r * y) with g | g
      · lin [b.1]
      · lin [b.2.1]

theorem bump_ge {n x y r : R} (e : (1 - r) * x = r * y) : ∀ rs, r ∈ rs → n * (x + y) ≤ bump n rs x y
  | [], h => absurd h (List.not_mem_nil _)
  | q :: rs, h => by
    unfold bump
    have a := max2_spec (bump n rs x y)
      (min2 (n * (x + y) + ((1 - q) * x - q * y)) (n * (x + y) - ((1 - q) * x - q * y)))
    rcases List.mem_cons.mp h with rfl | g
    · have b := min2_spec (n * (x + y) + ((1 - r) * x - r * y)) (n * (x + y) - ((1 - r) * x - r * y))
      refine le_trans ?_ a.2.1
      rcases b.2.2 with f | f <;> rw [f] <;> lin
    · exact le_trans (bump_ge e rs g) a.1

theorem bump_at {n x y r : R} {rs : List R} (h : 0 ≤ n * (x + y)) (e : (1 - r) * x = r * y)
    (m : r ∈ rs) : bump n rs x y = n * (x + y) :=
  Num.le_antisymm' _ _ (bump_le h rs) (bump_ge e rs m)

theorem bump_zero {n x y : R} : ∀ rs : List R,
    (∀ r ∈ rs, n * (x + y) ≤ (1 - r) * x - r * y ∨ n * (x + y) ≤ r * y - (1 - r) * x) →
    bump n rs x y = 0
  | [], _ => rfl
  | r :: rs, h => by
    have i := bump_zero rs fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold bump
    rw [i]
    have a := max2_spec (0 : R)
      (min2 (n * (x + y) + ((1 - r) * x - r * y)) (n * (x + y) - ((1 - r) * x - r * y)))
    have b := min2_spec (n * (x + y) + ((1 - r) * x - r * y)) (n * (x + y) - ((1 - r) * x - r * y))
    rcases a.2.2 with e | e
    · exact e
    · refine Num.le_antisymm' _ _ ?_ a.1
      rw [e]
      rcases h r (List.mem_cons_self _ _) with g | g
      · lin [b.2.1]
      · lin [b.1]

theorem max2_scale {c : R} (h : 0 ≤ c) (a b : R) : max2 (c * a) (c * b) = c * max2 a b := by
  have p := max2_spec (c * a) (c * b)
  have q := max2_spec a b
  have q1 := mul_le h q.1
  have q2 := mul_le h q.2.1
  refine Num.le_antisymm' _ _ ?_ ?_
  · rcases p.2.2 with e | e <;> rw [e] <;> assumption
  · rcases q.2.2 with e | e <;> rw [e]
    · exact p.1
    · exact p.2.1

theorem min2_scale {c : R} (h : 0 ≤ c) (a b : R) : min2 (c * a) (c * b) = c * min2 a b := by
  have p := min2_spec (c * a) (c * b)
  have q := min2_spec a b
  have q1 := mul_le h q.1
  have q2 := mul_le h q.2.1
  refine Num.le_antisymm' _ _ ?_ ?_
  · rcases q.2.2 with e | e <;> rw [e]
    · exact p.1
    · exact p.2.1
  · rcases p.2.2 with e | e <;> rw [e] <;> assumption

theorem bump_scale {c : R} (h : 0 ≤ c) (n x y : R) : ∀ rs,
    bump n rs (c * x) (c * y) = c * bump n rs x y
  | [] => (mul_zero c).symm
  | r :: rs => by
    unfold bump
    rw [bump_scale h n x y rs, ← max2_scale h, ← min2_scale h]
    congr 2 <;> ring

theorem height_scale (d : Design R) {c : R} (h : 0 ≤ c) (t : Vec R) :
    d.height (c * t) = c * d.height t := by
  unfold Design.height
  simp only [mul_x, mul_y, mul_z]
  rw [bump_scale h, bump_scale h, bump_scale h, min2_scale h, min2_scale h]
  ring

theorem stroke_iff (d : Design R) (p : Pair) (h : 0 ≤ d.l p) (x y : R) :
    d.Stroke p x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y + d.l p * bump d.n (d.cut p) x y ≤ 1 := by
  have key : ∀ rs : List R, (x + y ≤ 1 ∧ ∀ r ∈ rs,
      x + y + d.l p * (d.n * (x + y) + ((1 - r) * x - r * y)) ≤ 1 ∨
      x + y + d.l p * (d.n * (x + y) - ((1 - r) * x - r * y)) ≤ 1) ↔
      x + y + d.l p * bump d.n rs x y ≤ 1 := by
    intro rs
    induction rs with
    | nil =>
      constructor
      · intro h
        have := h.1
        show x + y + d.l p * 0 ≤ 1
        lin
      · intro h
        refine ⟨?_, fun _ h => absurd h (List.not_mem_nil _)⟩
        have h : x + y + d.l p * 0 ≤ 1 := h
        lin
    | cons r rs ih =>
      unfold bump
      have a := max2_spec (bump d.n rs x y)
        (min2 (d.n * (x + y) + ((1 - r) * x - r * y)) (d.n * (x + y) - ((1 - r) * x - r * y)))
      have b := min2_spec (d.n * (x + y) + ((1 - r) * x - r * y))
        (d.n * (x + y) - ((1 - r) * x - r * y))
      constructor
      · intro g
        have i := ih.mp ⟨g.1, fun q hq => g.2 q (List.mem_cons_of_mem _ hq)⟩
        rcases a.2.2 with e | e <;> rw [e]
        · exact i
        · rcases g.2 r (List.mem_cons_self _ _) with k | k
          · exact le_trans (add_le (le_refl _) (mul_le h b.1)) k
          · exact le_trans (add_le (le_refl _) (mul_le h b.2.1)) k
      · intro g
        have i := ih.mpr (le_trans (add_le (le_refl _) (mul_le h a.1)) g)
        refine ⟨i.1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with e | e
        · rw [e]
          have k := le_trans (add_le (le_refl (x + y)) (mul_le h a.2.1)) g
          rcases b.2.2 with f | f <;> rw [f] at k
          · exact .inl k
          · exact .inr k
        · exact i.2 q e
  unfold Design.Stroke
  rw [key]

/-! ## What one pair test allows -/

theorem lo_ne_hi (p : Pair) : p.lo ≠ p.hi := by cases p <;> decide

theorem kind_ne {K : Complex} {i j : Nat} {a b : Face} (h : Kind K i a) (g : Kind K j b)
    (e : i ≠ j) : a ≠ b := fun k => e (by rw [← h.2, ← g.2, k])

/-- A pair test holds for the strokes `x` and `y` of the faces `v` and `w` up to the height `H`:
a stroke is zero, the faces are nested, or the wrong pair looks like a right pair with room. -/
def OK (K : Complex) (d : Design R) (p : Pair) (v w : Face) (x y H : R) : Prop :=
  x = 0 ∨ y = 0 ∨ v ⊆ w ∨ ∃ ρ, Clash K d.u p ρ ∧ ρ.v = v ∧ ρ.w = w ∧ (1 - ρ.s) * x = ρ.s * y ∧
    d.e p * ρ.m * (x + y) ≤ H

theorem pair_iff {K : Complex} {d : Design R} (F : Fits K d) (p : Pair) (v w : Face) {x y : R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (kv : 0 < x → Kind K p.lo v) (kw : 0 < y → Kind K p.hi w)
    (hs : x + y + d.l p * bump d.n (d.cut p) x y ≤ 1) :
    Diff K d p (x * d.u v - y * d.u w) ↔ OK K d p v w x y 1 := by
  have hb := mul_nonneg (F.l0 p) (bump_nonneg d.n x y (d.cut p))
  constructor
  · intro h
    unfold OK
    rcases eq_or_pos hx with x0 | x0
    · exact .inl x0
    rcases eq_or_pos hy with y0 | y0
    · exact .inr (.inl y0)
    rcases Classical.em (v ⊆ w) with vw | vw
    · exact .inr (.inr (.inl vw))
    have kv := kv x0
    have kw := kw y0
    have nvw := kind_ne kv kw (lo_ne_hi p)
    rcases h with e | ⟨a, ka, z, _, _, e⟩ | ⟨b, kb, z, _, _, e⟩ |
      ⟨a, b, ka, kb, ab, x', y', st, e⟩
    · have k := F.gen.ind2 v kv.1 w kw.1 nvw x y (by
        have ex := congrArg Vec.x e
        have ey := congrArg Vec.y e
        have ez := congrArg Vec.z e
        simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] at ex ey ez
        ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
      exact absurd k.1 (ne_of_pos x0)
    · have ex := congrArg Vec.x e
      have ey := congrArg Vec.y e
      have ez := congrArg Vec.z e
      simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
      rcases Classical.em (a = v) with av | av
      · subst av
        have k := F.gen.ind2 a kv.1 w kw.1 nvw (x - z) y (by
          ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
        exact absurd k.2 (ne_of_pos y0)
      · have k := det_zero (a := x) (b := -y) (c := -z)
          (F.gen.ind3 v kv.1 w kw.1 a ka.1 nvw (Ne.symm av)
            (kind_ne kw ka (Ne.symm (lo_ne_hi p)))) (by lin) (by lin) (by lin)
        exact absurd k.1 (ne_of_pos x0)
    · have ex := congrArg Vec.x e
      have ey := congrArg Vec.y e
      have ez := congrArg Vec.z e
      simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] at ex ey ez
      rcases Classical.em (b = w) with bw | bw
      · subst bw
        have k := F.gen.ind2 v kv.1 b kw.1 nvw x (y - z) (by
          ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
        exact absurd k.1 (ne_of_pos x0)
      · have k := det_zero (a := x) (b := -y) (c := z)
          (F.gen.ind3 v kv.1 w kw.1 b kb.1 nvw (kind_ne kv kb (lo_ne_hi p)) (Ne.symm bw))
          (by lin) (by lin) (by lin)
        exact absurd k.1 (ne_of_pos x0)
    · have ex := congrArg Vec.x e
      have ey := congrArg Vec.y e
      have ez := congrArg Vec.z e
      simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
      obtain ⟨x0', y0', st⟩ := (stroke_iff d p (F.l0 p) x' y').mp st
      rcases Classical.em (a = v) with av | av
      · subst av
        rcases Classical.em (b = w) with bw | bw
        · exact absurd (bw ▸ ab) vw
        · have k := det_zero (a := x - x') (b := -y) (c := y')
            (F.gen.ind3 a kv.1 w kw.1 b kb.1 nvw (kind_ne kv kb (lo_ne_hi p)) (Ne.symm bw))
            (by lin) (by lin) (by lin)
          have := k.2.1
          exact absurd (show y = 0 by lin) (ne_of_pos y0)
      rcases Classical.em (b = w) with bw | bw
      · subst bw
        have k := det_zero (a := x) (b := y' - y) (c := -x')
            (F.gen.ind3 v kv.1 b kw.1 a ka.1 nvw (Ne.symm av)
              (kind_ne kw ka (Ne.symm (lo_ne_hi p)))) (by lin) (by lin) (by lin)
        exact absurd k.1 (ne_of_pos x0)
      have x1 : 0 < x' := pos_of_ne x0' fun z => by
        rw [z] at ex ey ez
        have k := det_zero (a := x) (b := -y) (c := y')
          (F.gen.ind3 v kv.1 w kw.1 b kb.1 nvw (kind_ne kv kb (lo_ne_hi p)) (Ne.symm bw))
          (by lin) (by lin) (by lin)
        exact ne_of_pos x0 k.1
      have y1 : 0 < y' := pos_of_ne y0' fun z => by
        rw [z] at ex ey ez
        have k := det_zero (a := x) (b := -y) (c := -x')
          (F.gen.ind3 v kv.1 w kw.1 a ka.1 nvw (Ne.symm av)
            (kind_ne kw ka (Ne.symm (lo_ne_hi p)))) (by lin) (by lin) (by lin)
        exact ne_of_pos x0 k.1
      have S0 : 0 < x + y := by lin
      have S1 : 0 < x' + y' := by lin
      have c0 := rec_pos S0
      have c1 := rec_pos S1
      have ce := mul_rec (ne_of_pos S0)
      have ce' := mul_rec (ne_of_pos S1)
      generalize hc : rec' (x + y) = c at *
      generalize hc' : rec' (x' + y') = c' at *
      have i1 : 1 - c * x = c * y := by lin
      have i2 : c * (x' + y') * (c' * x') = c * x' := by lin [mulEQ ce' (c * x')]
      have i3 : 1 - c' * x' = c' * y' := by lin
      have i4 : c * (x' + y') * (c' * y') = c * y' := by lin [mulEQ ce' (c * y')]
      have cl : Clash K d.u p ⟨v, w, a, b, c * x, c' * x', c * (x' + y')⟩ := by
        refine ⟨kv, kw, ka, kb, vw, ab, mul_pos c0 x0, ?_, mul_pos c1 x1, ?_, mul_pos c0 S1, ?_⟩
        · show c * x < 1
          lin [mul_pos c0 y0]
        · show c' * x' < 1
          lin [mul_pos c1 y1]
        · show (c * x) * d.u v - (1 - c * x) * d.u w =
            (c * (x' + y') * (c' * x')) * d.u a - (c * (x' + y') * (1 - c' * x')) * d.u b
          rw [i1, i3, i2, i4]
          ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z]
          · lin [mulEQ ex c]
          · lin [mulEQ ey c]
          · lin [mulEQ ez c]
      refine .inr (.inr (.inr ⟨_, cl, rfl, rfl, ?_, ?_⟩))
      · show (1 - c * x) * x = c * x * y
        rw [i1]; ring
      · show d.e p * (c * (x' + y')) * (x + y) ≤ 1
        have b := bump_at (n := d.n) (x := x') (y := y') (r := c' * x') (rs := d.cut p)
          (mul_nonneg (le_of_lt F.n0) (le_of_lt S1)) (by rw [i3]; ring) ((F.cut p _).mpr ⟨_, cl, rfl⟩)
        rw [b] at st
        unfold Design.e
        lin [mulEQ ce ((1 + d.l p * d.n) * (x' + y'))]
  · intro h
    unfold OK at h
    have x1 : x ≤ 1 := by lin
    have y1 : y ≤ 1 := by lin
    rcases eq_or_pos hx with x0 | x0
    · rcases eq_or_pos hy with y0 | y0
      · left
        rw [x0, y0]
        ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
      · right; right; left
        refine ⟨w, kw y0, y, hy, y1, ?_⟩
        rw [x0]
        ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    rcases eq_or_pos hy with y0 | y0
    · right; left
      refine ⟨v, kv x0, x, hx, x1, ?_⟩
      rw [y0]
      ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] <;> ring
    rcases h with z | z | vw | ⟨ρ, cl, rfl, rfl, e, m⟩
    · exact absurd z (ne_of_pos x0)
    · exact absurd z (ne_of_pos y0)
    · right; right; right
      exact ⟨v, w, kv x0, kw y0, vw, x, y, (stroke_iff d p (F.l0 p) x y).mpr ⟨hx, hy, hs⟩, rfl⟩
    · right; right; right
      have S0 : 0 < x + y := by lin
      have r1 : 0 < 1 - ρ.r := pos_sub cl.r1
      have q0 := mul_pos S0 cl.m0
      refine ⟨ρ.a, ρ.b, cl.ka, cl.kb, cl.good, (x + y) * ρ.m * ρ.r, (x + y) * ρ.m * (1 - ρ.r),
        (stroke_iff d p (F.l0 p) _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact le_of_lt (mul_pos q0 cl.r0)
      · exact le_of_lt (mul_pos q0 r1)
      · have su : (x + y) * ρ.m * ρ.r + (x + y) * ρ.m * (1 - ρ.r) = (x + y) * ρ.m := by ring
        rw [bump_at (r := ρ.r) _ (by ring) ((F.cut p _).mpr ⟨_, cl, rfl⟩), su]
        · unfold Design.e at m
          lin
        · rw [su]; exact mul_nonneg (le_of_lt F.n0) (le_of_lt q0)
      · have ex := congrArg Vec.x cl.eq
        have ey := congrArg Vec.y cl.eq
        have ez := congrArg Vec.z cl.eq
        simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
        have xs : x = (x + y) * ρ.s := by lin
        have ys : y = (x + y) * (1 - ρ.s) := by lin
        generalize x + y = S at *
        subst xs ys
        ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z]
        · lin [mulEQ ex S]
        · lin [mulEQ ey S]
        · lin [mulEQ ez S]

/-! ## Labelled points and the poses they name -/

/-- Three masses and a face for each of them. -/
structure Pt (R : Type) where
  m : Vec R
  a : Face
  b : Face
  c : Face

/-- The masses are shares of one. -/
def Simplex (t : Vec R) : Prop := 0 ≤ t.x ∧ 0 ≤ t.y ∧ 0 ≤ t.z ∧ t.x + t.y + t.z = 1

/-- Positive masses sit on faces of the right size. -/
def Labels (K : Complex) (t : Vec R) (a b c : Face) : Prop :=
  (0 < t.x → Kind K 1 a) ∧ (0 < t.y → Kind K 2 b) ∧ (0 < t.z → Kind K 3 c)

/-- The labels of positive masses are nested. -/
def Nested (t : Vec R) (a b c : Face) : Prop :=
  (0 < t.x → 0 < t.y → a ⊆ b) ∧ (0 < t.x → 0 < t.z → a ⊆ c) ∧ (0 < t.y → 0 < t.z → b ⊆ c)

/-- A point of the complex in its barycentric subdivision. Its corners are a vertex, an edge and
a triangle, each contained in the next, and some of the three may be missing. -/
def InComplex (K : Complex) (q : Pt R) : Prop :=
  Simplex q.m ∧ Labels K q.m q.a q.b q.c ∧ Nested q.m q.a q.b q.c

/-- The pose in which the selectors show the faces `a, b, c` with the strokes `t`. -/
def pose (d : Design R) (t : Vec R) (a b c : Face) : Pose R :=
  ⟨t.x * d.u a, t.y * d.u b, t.z * d.u c, t⟩

/-- The pose of a labelled point. The masses are divided by the height. -/
noncomputable def place (d : Design R) (q : Pt R) : Pose R :=
  pose d (rec' (d.height q.m) * q.m) q.a q.b q.c

section Heights
variable {K : Complex} {d : Design R}

theorem n_sum {d : Design R} (F : Fits K d) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ d.n * (x + y) := mul_nonneg (le_of_lt F.n0) (by lin)

theorem min3_nonneg {x y z : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ min2 x (min2 y z) := by
  have a := min2_spec x (min2 y z)
  have b := min2_spec y z
  rcases a.2.2 with e | e <;> rw [e]
  · exact hx
  · rcases b.2.2 with f | f <;> rw [f] <;> assumption

theorem height_ge (F : Fits K d) {t : Vec R} (hx : 0 ≤ t.x) (hy : 0 ≤ t.y) (hz : 0 ≤ t.z) :
    t.x + t.y + d.l .p12 * bump d.n (d.cut .p12) t.x t.y ≤ d.height t ∧
    t.x + t.z + d.l .p13 * bump d.n (d.cut .p13) t.x t.z ≤ d.height t ∧
    t.y + t.z + d.l .p23 * bump d.n (d.cut .p23) t.y t.z ≤ d.height t ∧
    t.x + t.y + t.z ≤ d.height t := by
  have a := mul_nonneg (F.l0 .p12) (bump_nonneg d.n t.x t.y (d.cut .p12))
  have b := mul_nonneg (F.l0 .p13) (bump_nonneg d.n t.x t.z (d.cut .p13))
  have c := mul_nonneg (F.l0 .p23) (bump_nonneg d.n t.y t.z (d.cut .p23))
  have e := mul_nonneg F.h0 (min3_nonneg hx hy hz)
  unfold Design.height
  refine ⟨?_, ?_, ?_, ?_⟩ <;> lin

theorem height_pos (F : Fits K d) {t : Vec R} (h : Simplex t) : 0 < d.height t := by
  have := (height_ge F h.1 h.2.1 h.2.2.1).2.2.2
  lin [h.2.2.2, one_pos (R := R)]

/-- Near the first axis there is no cut. -/
theorem flat_x (F : Fits K d) (p : Pair) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1 + d.n) * y ≤ 3 * d.n * x) : bump d.n (d.cut p) x y = 0 := by
  refine bump_zero _ fun r hr => .inl ?_
  obtain ⟨ρ, cl, rfl⟩ := (F.cut p r).mp hr
  have a := mulLE (F.nr p ρ cl).2 hx
  have b := mulLE (le_of_lt cl.r1) hy
  lin

theorem flat_y (F : Fits K d) (p : Pair) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1 + d.n) * x ≤ 3 * d.n * y) : bump d.n (d.cut p) x y = 0 := by
  refine bump_zero _ fun r hr => .inr ?_
  obtain ⟨ρ, cl, rfl⟩ := (F.cut p r).mp hr
  have a := mulLE (F.nr p ρ cl).1 hy
  have b := mulLE (le_of_lt cl.r0) hx
  lin

/-- On the ray of a wrong pair there is no cut. -/
theorem flat_s (F : Fits K d) {p : Pair} {ρ : Rec R} (cl : Clash K d.u p ρ) {x y : R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (1 - ρ.s) * x = ρ.s * y) : bump d.n (d.cut p) x y = 0 := by
  refine bump_zero _ fun r hr => ?_
  obtain ⟨ρ', cl', rfl⟩ := (F.cut p r).mp hr
  have s : 0 ≤ x + y := by lin
  rcases F.na p ρ ρ' cl cl' with g | g
  · left; lin [mulLE g s]
  · right; lin [mulLE g s]

theorem height_le (F : Fits K d) {t : Vec R} (h : Simplex t)
    (b : bump d.n (d.cut .p23) t.y t.z = 0) : d.height t ≤ d.top := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  have a1 := mul_le (F.l0 .p12) (bump_le (n_sum F hx hy) (d.cut .p12))
  have a2 := mul_le (F.l0 .p13) (bump_le (n_sum F hx hz) (d.cut .p13))
  have n1 := mul_nonneg (F.l0 .p12) (mul_nonneg (le_of_lt F.n0) hz)
  have n2 := mul_nonneg (F.l0 .p13) (mul_nonneg (le_of_lt F.n0) hy)
  have a3 : d.h * min2 t.x (min2 t.y t.z) ≤ d.h * 1 :=
    mul_le F.h0 (le_trans (min2_spec _ _).1 (by lin))
  have z : t.z = 1 - t.x - t.y := by lin
  have y : t.y = 1 - t.x - t.z := by lin
  have e1 : d.l .p12 * (d.n * (t.x + t.y)) + d.l .p12 * (d.n * t.z) = d.n * d.l .p12 := by
    rw [z]; ring
  have e2 : d.l .p13 * (d.n * (t.x + t.z)) + d.l .p13 * (d.n * t.y) = d.n * d.l .p13 := by
    rw [y]; ring
  unfold Design.height Design.top
  rw [b]
  lin

theorem min3_zero {x y z : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x = 0 ∨ y = 0 ∨ z = 0) :
    min2 x (min2 y z) = 0 := by
  refine Num.le_antisymm' _ _ ?_ (min3_nonneg hx hy hz)
  have a := min2_spec x (min2 y z)
  have b := min2_spec y z
  rcases h with e | e | e
  · exact le_trans a.1 (le_of_eq e)
  · exact le_trans a.2.1 (le_trans b.1 (le_of_eq e))
  · exact le_trans a.2.1 (le_trans b.2.1 (le_of_eq e))

/-- On a side of the triangle every wrong pair of that side fails. -/
theorem side12 (F : Fits K d) {t : Vec R} (h : Simplex t) {ρ : Rec R} (cl : Clash K d.u .p12 ρ)
    (e : (1 - ρ.s) * t.x = ρ.s * t.y) (z : t.z = 0)
    (ok : d.e .p12 * ρ.m * (t.x + t.y) ≤ d.height t) : False := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  have n0 := F.n0
  have hh : d.height t = 1 := by
    unfold Design.height
    rw [flat_s F cl hx hy e, flat_x F .p13 hx hz (by rw [z]; lin [mulLE (le_of_lt n0) hx]),
      flat_x F .p23 hy hz (by rw [z]; lin [mulLE (le_of_lt n0) hy]), min3_zero hx hy hz (.inr (.inr z))]
    lin
  have s : t.x + t.y = 1 := by lin
  rw [hh, s] at ok
  lin [F.big _ _ cl]

theorem side13 (F : Fits K d) {t : Vec R} (h : Simplex t) {ρ : Rec R} (cl : Clash K d.u .p13 ρ)
    (e : (1 - ρ.s) * t.x = ρ.s * t.z) (z : t.y = 0)
    (ok : d.e .p13 * ρ.m * (t.x + t.z) ≤ d.height t) : False := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  have n0 := F.n0
  have hh : d.height t = 1 := by
    unfold Design.height
    rw [flat_s F cl hx hz e, flat_x F .p12 hx hy (by rw [z]; lin [mulLE (le_of_lt n0) hx]),
      flat_y F .p23 hy hz (by rw [z]; lin [mulLE (le_of_lt n0) hz]), min3_zero hx hy hz (.inr (.inl z))]
    lin
  have s : t.x + t.z = 1 := by lin
  rw [hh, s] at ok
  lin [F.big _ _ cl]

theorem side23 (F : Fits K d) {t : Vec R} (h : Simplex t) {ρ : Rec R} (cl : Clash K d.u .p23 ρ)
    (e : (1 - ρ.s) * t.y = ρ.s * t.z) (z : t.x = 0)
    (ok : d.e .p23 * ρ.m * (t.y + t.z) ≤ d.height t) : False := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  have n0 := F.n0
  have hh : d.height t = 1 := by
    unfold Design.height
    rw [flat_s F cl hy hz e, flat_y F .p12 hx hy (by rw [z]; lin [mulLE (le_of_lt n0) hy]),
      flat_y F .p13 hx hz (by rw [z]; lin [mulLE (le_of_lt n0) hz]), min3_zero hx hy hz (.inl z)]
    lin
  have s : t.y + t.z = 1 := by lin
  rw [hh, s] at ok
  lin [F.big _ _ cl]

/-- Two wrong pairs never pass together: vertex with edge and vertex with triangle. -/
theorem two12 (F : Fits K d) {t : Vec R} (h : Simplex t) {ρ ρ' : Rec R}
    (cl : Clash K d.u .p12 ρ) (cl' : Clash K d.u .p13 ρ')
    (e : (1 - ρ.s) * t.x = ρ.s * t.y) (e' : (1 - ρ'.s) * t.x = ρ'.s * t.z)
    (ok : d.e .p13 * ρ'.m * (t.x + t.z) ≤ d.height t) : False := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  have p := mul_pos cl.s0 cl'.s0
  have b : bump d.n (d.cut .p23) t.y t.z = 0 := by
    refine bump_zero _ fun r hr => ?_
    obtain ⟨ρ'', cl'', rfl⟩ := (F.cut _ _).mp hr
    have q : ρ'.s * (1 - ρ.s) + ρ.s * (1 - ρ'.s) ≤ 1 := by
      lin [mulLE (le_of_lt cl.s1) (le_of_lt cl'.s1), mulLE (le_of_lt cl.s0) (le_of_lt cl'.s0)]
    have hy' : ρ.s * ρ'.s * t.y = ρ'.s * (1 - ρ.s) * t.x := by lin [mulEQ e ρ'.s]
    have hz' : ρ.s * ρ'.s * t.z = ρ.s * (1 - ρ'.s) * t.x := by lin [mulEQ e' ρ.s]
    have k := mul_le (mul_nonneg (le_of_lt F.n0) hx) q
    have left : ρ.s * ρ'.s * (d.n * (t.y + t.z)) =
        d.n * t.x * (ρ'.s * (1 - ρ.s) + ρ.s * (1 - ρ'.s)) := by
      lin [mulEQ hy' d.n, mulEQ hz' d.n]
    rcases F.nf ρ ρ' ρ'' cl cl' cl'' with g | g
    · left
      refine le_of_mul p ?_
      have right : ρ.s * ρ'.s * ((1 - ρ''.r) * t.y - ρ''.r * t.z) =
        t.x * ((1 - ρ''.r) * (ρ'.s * (1 - ρ.s)) - ρ''.r * (ρ.s * (1 - ρ'.s))) := by
        lin [mulEQ hy' (1 - ρ''.r), mulEQ hz' ρ''.r]
      rw [left, right]
      have := mul_le hx g
      lin
    · right
      refine le_of_mul p ?_
      have right : ρ.s * ρ'.s * (ρ''.r * t.z - (1 - ρ''.r) * t.y) =
        t.x * (ρ''.r * (ρ.s * (1 - ρ'.s)) - (1 - ρ''.r) * (ρ'.s * (1 - ρ.s))) := by
        lin [mulEQ hy' (1 - ρ''.r), mulEQ hz' ρ''.r]
      rw [left, right]
      have := mul_le hx g
      lin
  have hh : d.height t ≤ 1 + d.h := by
    have a3 : d.h * min2 t.x (min2 t.y t.z) ≤ d.h * 1 :=
      mul_le F.h0 (le_trans (min2_spec _ _).1 (by lin))
    unfold Design.height
    rw [flat_s F cl hx hy e, flat_s F cl' hx hz e', b]
    lin
  have s : ρ.s ≤ t.x + t.z := by lin [mulLE (le_of_lt cl.s1) hz, mulEQ hs ρ.s]
  have E : 0 ≤ d.e .p13 * ρ'.m := by lin [F.big _ _ cl', one_pos (R := R)]
  lin [mul_le E s, F.h13 ρ ρ' cl cl']

/-- Two wrong pairs never pass together if one of them is an edge with a triangle. -/
theorem two23 (F : Fits K d) {t : Vec R} (h : Simplex t) {ρ : Rec R}
    (cl : Clash K d.u .p23 ρ) (e : (1 - ρ.s) * t.y = ρ.s * t.z)
    (ok : d.e .p23 * ρ.m * (t.y + t.z) ≤ d.height t) :
    (∀ ρ', Clash K d.u .p12 ρ' → (1 - ρ'.s) * t.x ≠ ρ'.s * t.y) ∧
    (∀ ρ', Clash K d.u .p13 ρ' → (1 - ρ'.s) * t.x ≠ ρ'.s * t.z) := by
  have hh := height_le F h (flat_s F cl h.2.1 h.2.2.1 e)
  obtain ⟨hx, hy, hz, hs⟩ := h
  have E : 0 ≤ d.e .p23 * ρ.m := by lin [F.big _ _ cl, one_pos (R := R)]
  constructor
  · intro ρ' cl' e'
    have s : 1 - ρ'.s ≤ t.y + t.z := by lin [mulLE (le_of_lt cl'.s0) hz, mulEQ hs ρ'.s]
    lin [mul_le E s, F.h23a ρ' ρ cl' cl]
  · intro ρ' cl' e'
    have s : 1 - ρ'.s ≤ t.y + t.z := by lin [mulLE (le_of_lt cl'.s0) hy, mulEQ hs ρ'.s]
    lin [mul_le E s, F.h23b ρ' ρ cl' cl]

/-- A wrong pair of a vertex and an edge passes on one interval that starts at the triangle. -/
theorem arm12 (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p12 ρ) {x : R} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : d.e .p12 * ρ.m * x ≤ d.height ⟨ρ.s * x, (1 - ρ.s) * x, 1 - x⟩ ↔
      x * (d.h + d.e .p12 * ρ.m) ≤ 1 + d.h := by
  have s0 := cl.s0
  have s1 := pos_sub cl.s1
  have big := F.big _ _ cl
  have n0 := F.n0
  have q0 := mul_pos s0 s1
  have q1 := mul_pos n0 q0
  have hh := F.h12 ρ cl
  have hx : 0 ≤ ρ.s * x := mul_nonneg (le_of_lt s0) h0
  have hy : 0 ≤ (1 - ρ.s) * x := mul_nonneg (le_of_lt s1) h0
  have hz : 0 ≤ 1 - x := by lin
  have q2 : ρ.s * (1 - ρ.s) ≤ 1 := by lin [mulLE (le_of_lt s0) (le_of_lt s0)]
  have q3 : d.n * (ρ.s * (1 - ρ.s)) ≤ d.n * 1 := mul_le (le_of_lt n0) q2
  have n1 := F.n1
  generalize d.e .p12 * ρ.m = E at *
  rcases Num.le_total' (1 - x) (d.n * (ρ.s * (1 - ρ.s))) with g | g
  · -- close to the side the height is linear
    have x34 : 3 ≤ 4 * x := by lin
    have a1 : 1 - x ≤ ρ.s * x := by
      lin [mulLE x34 (le_of_lt s0), mulLE n1 (le_of_lt q0), mulLE (le_of_lt s0) (le_of_lt s0)]
    have a2 : 1 - x ≤ (1 - ρ.s) * x := by
      lin [mulLE x34 (le_of_lt s1), mulLE n1 (le_of_lt q0), mulLE (le_of_lt s1) (le_of_lt s1)]
    have m1 : min2 ((1 - ρ.s) * x) (1 - x) = 1 - x := by
      have b := min2_spec ((1 - ρ.s) * x) (1 - x)
      refine Num.le_antisymm' _ _ b.2.1 ?_
      rcases b.2.2 with f | f <;> rw [f]
      · exact a2
      · exact le_refl _
    have m2 : min2 (ρ.s * x) (1 - x) = 1 - x := by
      have b := min2_spec (ρ.s * x) (1 - x)
      refine Num.le_antisymm' _ _ b.2.1 ?_
      rcases b.2.2 with f | f <;> rw [f]
      · exact a1
      · exact le_refl _
    have key : ∀ y : R, 0 < y → d.n * (ρ.s * (1 - ρ.s)) ≤ d.n * y →
        (1 + d.n) * (1 - x) ≤ 3 * d.n * (y * x) := by
      intro y y0 hy
      have k1 := mulLE (le_trans g hy) (show (0:R) ≤ 1 + d.n by lin [one_pos (R := R)])
      have k2 := mulLE x34 (le_of_lt (mul_pos n0 y0))
      have k3 := mulLE n1 (le_of_lt (mul_pos n0 y0))
      lin [mul_pos n0 y0]
    have hH : d.height ⟨ρ.s * x, (1 - ρ.s) * x, 1 - x⟩ = 1 + d.h * (1 - x) := by
      unfold Design.height
      simp only
      rw [flat_s F cl hx hy (by ring),
        flat_x F .p13 hx hz (key _ s0 (by lin [mulLE (le_of_lt n0) (mul_nonneg (le_of_lt s0) (le_of_lt s0))])),
        flat_x F .p23 hy hz (key _ s1 (by lin [mulLE (le_of_lt n0) (mul_nonneg (le_of_lt s1) (le_of_lt s1))])),
        m1, m2]
      ring
    rw [hH]
    constructor <;> intro k <;> lin
  · -- farther inside the height is large enough
    have E0 : 0 ≤ E := by lin [one_pos (R := R)]
    have hg := mul_le F.h0 g
    have Ex : E * x ≤ E := by lin [mulLE E0 h1]
    have both : E * x ≤ d.h * (1 - x) := le_trans Ex (le_trans hh hg)
    constructor
    · intro _
      lin
    · intro _
      have b0 := mul_nonneg (F.l0 .p12) (bump_nonneg d.n (ρ.s * x) ((1 - ρ.s) * x) (d.cut .p12))
      have b1 := mul_nonneg (F.l0 .p13) (bump_nonneg d.n (ρ.s * x) (1 - x) (d.cut .p13))
      have b2 := mul_nonneg (F.l0 .p23) (bump_nonneg d.n ((1 - ρ.s) * x) (1 - x) (d.cut .p23))
      have m : E * x ≤ d.h * min2 (ρ.s * x) (min2 ((1 - ρ.s) * x) (1 - x)) := by
        have a := min2_spec (ρ.s * x) (min2 ((1 - ρ.s) * x) (1 - x))
        have b := min2_spec ((1 - ρ.s) * x) (1 - x)
        have wide : ∀ y : R, 0 < y → d.n * (ρ.s * (1 - ρ.s)) ≤ y → E * x ≤ d.h * (y * x) := by
          intro y _ hy
          have k1 := mulLE (le_trans hh (mul_le F.h0 hy)) h0
          lin
        rcases a.2.2 with f | f <;> rw [f]
        · exact wide _ s0 (by lin [mulLE (le_of_lt s0) (le_of_lt s0), q3, mulLE n1 (le_of_lt q0), one_pos (R := R), mul_pos n0 s0, mulLE n1 (le_of_lt s0), mulLE (le_of_lt n0) (le_of_lt (mul_pos s0 s0))])
        · rcases b.2.2 with f | f <;> rw [f]
          · exact wide _ s1 (by lin [mulLE n1 (le_of_lt s1), mulLE (le_of_lt n0) (le_of_lt (mul_pos s1 s1))])
          · exact both
      unfold Design.height
      simp only
      lin [one_pos (R := R)]

/-- A wrong pair of an edge and a triangle passes on one interval that starts at the vertex. -/
theorem arm23 (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p23 ρ) {x : R} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : d.e .p23 * ρ.m * x ≤ d.height ⟨1 - x, ρ.s * x, (1 - ρ.s) * x⟩ ↔
      x * (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s)) ≤ 1 := by
  have s0 := cl.s0
  have s1 := pos_sub cl.s1
  have big := F.h23c _ cl
  have n0 := F.n0
  have n1 := F.n1
  have hx : 0 ≤ ρ.s * x := mul_nonneg (le_of_lt s0) h0
  have hy : 0 ≤ (1 - ρ.s) * x := mul_nonneg (le_of_lt s1) h0
  have hz : 0 ≤ 1 - x := by lin
  have E1 := F.big _ _ cl
  have mu := min2_spec ρ.s (1 - ρ.s)
  have mu0 : 0 ≤ min2 ρ.s (1 - ρ.s) := by
    rcases mu.2.2 with f | f <;> rw [f]
    · exact le_of_lt s0
    · exact le_of_lt s1
  have hms := min2_scale h0 ρ.s (1 - ρ.s)
  generalize d.e .p23 * ρ.m = E at *
  generalize min2 ρ.s (1 - ρ.s) = M at *
  rcases Num.le_total' x d.n with g | g
  · have key : ∀ y : R, 0 < y → y ≤ 1 → (1 + d.n) * (y * x) ≤ 3 * d.n * (1 - x) := by
      intro y y0 hy
      have k0 : y * x ≤ x := by lin [mulLE h0 hy]
      have k1 := mul_le (show (0:R) ≤ 1 + d.n by lin [one_pos (R := R)]) (le_trans k0 g)
      have k2 := mulLE (le_trans g (show d.n ≤ d.n from le_refl _)) (le_of_lt n0)
      have k3 := mulLE n1 (le_of_lt n0)
      lin
    have m1 : min2 (1 - x) (min2 (ρ.s * x) ((1 - ρ.s) * x)) = M * x := by
      have f : min2 (ρ.s * x) ((1 - ρ.s) * x) = M * x := by
        rw [show ρ.s * x = x * ρ.s by ring, show (1 - ρ.s) * x = x * (1 - ρ.s) by ring, hms]
        ring
      rw [f]
      have b := min2_spec (1 - x) (M * x)
      refine Num.le_antisymm' _ _ b.2.1 ?_
      rcases b.2.2 with f | f <;> rw [f]
      · have : M * x ≤ x := by lin [mulLE h0 (show M ≤ 1 by lin)]
        lin
      · exact le_refl _
    have hH : d.height ⟨1 - x, ρ.s * x, (1 - ρ.s) * x⟩ = 1 + d.h * (M * x) := by
      unfold Design.height
      simp only
      rw [flat_s F cl hx hy (by ring), flat_x F .p12 hz hx (key _ s0 (le_of_lt cl.s1)),
        flat_x F .p13 hz hy (key _ s1 (by lin)), m1]
      ring
    rw [hH]
    constructor <;> intro k <;> lin
  · have hb := height_le F (t := ⟨1 - x, ρ.s * x, (1 - ρ.s) * x⟩) ⟨hz, hx, hy, by
        show 1 - x + ρ.s * x + (1 - ρ.s) * x = 1
        ring⟩ (flat_s F cl hx hy (by
        show (1 - ρ.s) * (ρ.s * x) = ρ.s * ((1 - ρ.s) * x)
        ring))
    have E0 : 0 ≤ E := by lin [one_pos (R := R)]
    have a := mul_le E0 g
    have t1 : 1 + d.h ≤ d.top := by
      unfold Design.top
      lin [mul_nonneg (le_of_lt n0) (F.l0 .p12), mul_nonneg (le_of_lt n0) (F.l0 .p13)]
    have c1 : d.n * (d.h * M) ≤ d.h := by
      have p1 := mul_le F.h0 (show M ≤ 1 by lin)
      have p2 := mul_le (le_of_lt n0) p1
      have p3 := mulLE (show d.n ≤ 1 by lin) F.h0
      lin
    have P : 1 < d.n * (E - d.h * M) := by lin
    have Q : 0 ≤ E - d.h * M := by
      refine Classical.byContradiction fun k => ?_
      have := mul_lt_left n0 k
      lin [one_pos (R := R)]
    constructor <;> intro k
    · lin
    · lin [mulLE g Q]

end Heights

/-! ## The exact solution set -/

section Solutions
variable {K : Complex} {d : Design R}

theorem ok_scale {p : Pair} {v w : Face} {x y H k : R} (k0 : 0 < k) (hk : H * k = 1) :
    OK K d p v w (k * x) (k * y) 1 ↔ OK K d p v w x y H := by
  have z : ∀ {a : R}, k * a = 0 ↔ a = 0 :=
    ⟨fun h => (mul_eq_zero h).resolve_left (ne_of_pos k0), fun h => by rw [h, mul_zero]⟩
  unfold OK
  rw [z, z]
  constructor
  · rintro (h | h | h | ⟨ρ, cl, rv, rw', e, m⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨ρ, cl, rv, rw', mul_cancel (ne_of_pos k0) (by lin), ?_⟩))
      refine le_of_mul k0 ?_
      lin
  · rintro (h | h | h | ⟨ρ, cl, rv, rw', e, m⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨ρ, cl, rv, rw', by lin [mulEQ e k], ?_⟩))
      lin [mul_le (le_of_lt k0) m]

/-- The tests of a labelled pose reduce to the three pair conditions. -/
theorem passes_pose (F : Fits K d) {t : Vec R} {a b c : Face} (hx : 0 ≤ t.x) (hy : 0 ≤ t.y)
    (hz : 0 ≤ t.z) (hh : d.height t = 1) (lab : Labels K t a b c) :
    Passes K d (pose d t a b c) ↔ OK K d .p12 a b t.x t.y 1 ∧ OK K d .p13 a c t.x t.z 1 ∧
      OK K d .p23 b c t.y t.z 1 := by
  have ge := height_ge F hx hy hz
  rw [hh] at ge
  have i12 := pair_iff F .p12 a b hx hy lab.1 lab.2.1 ge.1
  have i13 := pair_iff F .p13 a c hx hz lab.1 lab.2.2 ge.2.1
  have i23 := pair_iff F .p23 b c hy hz lab.2.1 lab.2.2 ge.2.2.1
  have ray : ∀ (i : Nat) (s : R) (f : Face), 0 ≤ s → s ≤ 1 → (0 < s → Kind K i f) →
      Ray K d i (s * d.u f) := by
    intro i s f h0 h1 k
    rcases eq_or_pos h0 with e | e
    · left
      rw [e]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · exact .inr ⟨f, k e, s, h0, h1, rfl⟩
  constructor
  · intro h
    exact ⟨i12.mp h.diff12, i13.mp h.diff13, i23.mp h.diff23⟩
  · intro h
    refine ⟨ray 1 _ _ hx (by lin) lab.1, ray 2 _ _ hy (by lin) lab.2.1,
      ray 3 _ _ hz (by lin) lab.2.2, ?_, ?_, ?_, ⟨hx, hy, hz, hh⟩,
      i12.mpr h.1, i13.mpr h.2.1, i23.mpr h.2.2⟩
    · show t.x = t.x * (d.u a).x
      rcases eq_or_pos hx with e | e
      · rw [e, zero_mul]
      · rw [F.gen.one _ (lab.1 e), mul_one]
    · show t.y = t.y * (d.u b).y
      rcases eq_or_pos hy with e | e
      · rw [e, zero_mul]
      · rw [F.gen.two _ (lab.2.1 e), mul_one]
    · show t.z = t.z * (d.u c).z
      rcases eq_or_pos hz with e | e
      · rw [e, zero_mul]
      · rw [F.gen.three _ (lab.2.2 e), mul_one]

theorem place_iff (F : Fits K d) {q : Pt R} (hs : Simplex q.m) (lab : Labels K q.m q.a q.b q.c) :
    Passes K d (place d q) ↔ OK K d .p12 q.a q.b q.m.x q.m.y (d.height q.m) ∧
      OK K d .p13 q.a q.c q.m.x q.m.z (d.height q.m) ∧
      OK K d .p23 q.b q.c q.m.y q.m.z (d.height q.m) := by
  have H0 := height_pos F hs
  have k0 := rec_pos H0
  have hk := mul_rec (ne_of_pos H0)
  have pos : ∀ {s : R}, 0 < rec' (d.height q.m) * s → 0 ≤ s → 0 < s := by
    intro s h g
    refine pos_of_ne g fun e => ?_
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  have i := passes_pose F (t := rec' (d.height q.m) * q.m) (a := q.a) (b := q.b) (c := q.c)
    (mul_nonneg (le_of_lt k0) hs.1) (mul_nonneg (le_of_lt k0) hs.2.1)
    (mul_nonneg (le_of_lt k0) hs.2.2.1)
    (by rw [height_scale d (le_of_lt k0), ← hk]; ring)
    ⟨fun h => lab.1 (pos h hs.1), fun h => lab.2.1 (pos h hs.2.1), fun h => lab.2.2 (pos h hs.2.2.1)⟩
  unfold place
  rw [i]
  simp only [mul_x, mul_y, mul_z]
  rw [ok_scale k0 hk, ok_scale k0 hk, ok_scale k0 hk]

/-- Every pose that passes comes from a labelled point of the standard triangle. -/
theorem passes_form (F : Fits K d) {p : Pose R} (h : Passes K d p) :
    ∃ q : Pt R, Simplex q.m ∧ Labels K q.m q.a q.b q.c ∧ p = place d q := by
  obtain ⟨⟨U1x, U1y, U1z⟩, ⟨U2x, U2y, U2z⟩, ⟨U3x, U3y, U3z⟩, ⟨Cx, Cy, Cz⟩⟩ := p
  obtain ⟨r1, r2, r3, e1, e2, e3, ⟨hx, hy, hz, hh⟩, -, -, -⟩ := h
  simp only at e1 e2 e3 hx hy hz
  subst e1 e2 e3
  have f1 : ∃ a, (0 < Cx → Kind K 1 a) ∧ (⟨Cx, U1y, U1z⟩ : Vec R) = Cx * d.u a := by
    rcases r1 with e | ⟨v, k, x, x0, x1, e⟩
    · have := congrArg Vec.x e
      simp only [zero_x] at this
      refine ⟨[], fun h => absurd this (ne_of_pos h), ?_⟩
      rw [show (⟨Cx, U1y, U1z⟩ : Vec R) = 0 from e, this]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · have := congrArg Vec.x e
      simp only [mul_x] at this
      rw [F.gen.one v k, mul_one] at this
      exact ⟨v, fun _ => k, by rw [this]; rw [← this]; exact e.trans (by rw [this])⟩
  have f2 : ∃ b, (0 < Cy → Kind K 2 b) ∧ (⟨U2x, Cy, U2z⟩ : Vec R) = Cy * d.u b := by
    rcases r2 with e | ⟨v, k, x, x0, x1, e⟩
    · have := congrArg Vec.y e
      simp only [zero_y] at this
      refine ⟨[], fun h => absurd this (ne_of_pos h), ?_⟩
      rw [show (⟨U2x, Cy, U2z⟩ : Vec R) = 0 from e, this]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · have := congrArg Vec.y e
      simp only [mul_y] at this
      rw [F.gen.two v k, mul_one] at this
      exact ⟨v, fun _ => k, by rw [this]; rw [← this]; exact e.trans (by rw [this])⟩
  have f3 : ∃ c, (0 < Cz → Kind K 3 c) ∧ (⟨U3x, U3y, Cz⟩ : Vec R) = Cz * d.u c := by
    rcases r3 with e | ⟨v, k, x, x0, x1, e⟩
    · have := congrArg Vec.z e
      simp only [zero_z] at this
      refine ⟨[], fun h => absurd this (ne_of_pos h), ?_⟩
      rw [show (⟨U3x, U3y, Cz⟩ : Vec R) = 0 from e, this]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · have := congrArg Vec.z e
      simp only [mul_z] at this
      rw [F.gen.three v k, mul_one] at this
      exact ⟨v, fun _ => k, by rw [this]; rw [← this]; exact e.trans (by rw [this])⟩
  obtain ⟨a, ka, ea⟩ := f1
  obtain ⟨b, kb, eb⟩ := f2
  obtain ⟨c, kc, ec⟩ := f3
  have sum0 : 0 ≤ Cx + Cy + Cz := by lin
  have sum : 0 < Cx + Cy + Cz := pos_of_ne sum0 fun e => by
    have t0 : (⟨Cx, Cy, Cz⟩ : Vec R) = (0 : R) * (⟨Cx, Cy, Cz⟩ : Vec R) := by
      ext <;> simp only [mul_x, mul_y, mul_z] <;> lin
    rw [t0, height_scale d (le_refl _), zero_mul] at hh
    exact ne_of_lt one_pos hh
  have k0 := rec_pos sum
  have hk := mul_rec (ne_of_pos sum)
  have hk' := mul_rec (ne_of_pos k0)
  have pos : ∀ {s : R}, 0 < rec' (Cx + Cy + Cz) * s → 0 ≤ s → 0 < s := by
    intro s h g
    refine pos_of_ne g fun e => ?_
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  refine ⟨⟨rec' (Cx + Cy + Cz) * (⟨Cx, Cy, Cz⟩ : Vec R), a, b, c⟩, ⟨mul_nonneg (le_of_lt k0) hx,
    mul_nonneg (le_of_lt k0) hy, mul_nonneg (le_of_lt k0) hz, ?_⟩,
    ⟨fun h => ka (pos h hx), fun h => kb (pos h hy), fun h => kc (pos h hz)⟩, ?_⟩
  · simp only [mul_x, mul_y, mul_z]
    lin
  · unfold place pose
    rw [height_scale d (le_of_lt k0), hh, mul_one]
    have back : ∀ s : R, rec' (rec' (Cx + Cy + Cz)) * (rec' (Cx + Cy + Cz) * s) = s := by
      intro s
      lin [mulEQ hk' s]
    simp only [mul_x, mul_y, mul_z, back]
    rw [ea, eb, ec]
    congr 1
    ext <;> simp only [mul_x, mul_y, mul_z, back]

/-- An extra arm. `top ρ f` has the wrong pair vertex and edge of `ρ` and starts at the
triangle `f`. `foot ρ f` has the wrong pair edge and triangle of `ρ` and starts at the vertex `f`. -/
inductive Spur (R : Type)
  | top (ρ : Rec R) (f : Face)
  | foot (ρ : Rec R) (f : Face)

/-- The face at which the arm is attached. -/
def Spur.base : Spur R → Face
  | .top _ f => f
  | .foot _ f => f

/-- The arm belongs to the mechanism. The third face is nested with both faces of the wrong pair. -/
def Spur.Ok (K : Complex) (d : Design R) : Spur R → Prop
  | .top ρ f => Clash K d.u .p12 ρ ∧ Kind K 3 f ∧ ρ.v ⊆ f ∧ ρ.w ⊆ f
  | .foot ρ f => Clash K d.u .p23 ρ ∧ Kind K 1 f ∧ f ⊆ ρ.v ∧ f ⊆ ρ.w

/-- The length of the arm, as a share of the way to the opposite side. -/
noncomputable def Spur.len (d : Design R) : Spur R → R
  | .top ρ _ => (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m)
  | .foot ρ _ => rec' (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s))

/-- The labelled point at the place `x` of the arm. -/
def Spur.point : Spur R → R → Pt R
  | .top ρ f, x => ⟨⟨ρ.s * x, (1 - ρ.s) * x, 1 - x⟩, ρ.v, ρ.w, f⟩
  | .foot ρ f, x => ⟨⟨1 - x, ρ.s * x, (1 - ρ.s) * x⟩, f, ρ.v, ρ.w⟩

theorem foot_pos (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p23 ρ) :
    1 < d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s) := by
  have big := F.h23c _ cl
  have n0 := F.n0
  have n1 := F.n1
  have o := one_pos (R := R)
  have mu : d.h * min2 ρ.s (1 - ρ.s) ≤ d.h * 1 :=
    mul_le F.h0 (le_trans (min2_spec ρ.s (1 - ρ.s)).1 (le_of_lt cl.s1))
  have E1 := F.big _ _ cl
  have t1 : 1 + d.h ≤ d.top := by
    unfold Design.top
    lin [mul_nonneg (le_of_lt n0) (F.l0 .p12), mul_nonneg (le_of_lt n0) (F.l0 .p13)]
  have := mulLE (show d.n ≤ 1 by lin) (show 0 ≤ d.e .p23 * ρ.m by lin)
  lin

/-- Every arm has positive length and stops before the opposite side. -/
theorem spur_len (F : Fits K d) {S : Spur R} (h : S.Ok K d) : 0 < S.len d ∧ S.len d < 1 := by
  cases S with
  | top ρ f =>
    have o := one_pos (R := R)
    have big := F.big _ _ h.1
    have h0 := F.h0
    have p : 0 < d.h + d.e .p12 * ρ.m := by lin
    have q := rec_pos p
    have e := mul_rec (ne_of_pos p)
    show 0 < (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m) ∧ (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m) < 1
    have := mul_lt_left q big
    exact ⟨mul_pos (by lin) q, by lin⟩
  | foot ρ f =>
    have p := foot_pos F h.1
    have p0 : 0 < d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s) := by lin
    have q := rec_pos p0
    have e := mul_rec (ne_of_pos p0)
    refine ⟨q, ?_⟩
    show rec' (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s)) < 1
    have := mul_lt_left q p
    lin

theorem top_len (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p12 ρ) (f : Face) {x : R} :
    x ≤ Spur.len d (.top ρ f) ↔ x * (d.h + d.e .p12 * ρ.m) ≤ 1 + d.h := by
  have big := F.big _ _ cl
  have h0 := F.h0
  have o := one_pos (R := R)
  have p : 0 < d.h + d.e .p12 * ρ.m := by lin
  have q := rec_pos p
  have e := mul_rec (ne_of_pos p)
  show x ≤ (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m) ↔ _
  constructor <;> intro k
  · lin [mul_le (le_of_lt p) k, mulEQ e (1 + d.h)]
  · lin [mul_le (le_of_lt q) k, mulEQ e x]

theorem foot_len (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p23 ρ) (f : Face) {x : R} :
    x ≤ Spur.len d (.foot ρ f) ↔ x * (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s)) ≤ 1 := by
  have o := one_pos (R := R)
  have p := foot_pos F cl
  have p0 : 0 < d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s) := by lin
  have q := rec_pos p0
  have e := mul_rec (ne_of_pos p0)
  show x ≤ rec' (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s)) ↔ _
  constructor <;> intro k
  · lin [mul_le (le_of_lt p0) k]
  · lin [mul_le (le_of_lt q) k, mulEQ e x]

theorem spur_simplex {S : Spur R} (h : S.Ok K d) {x : R} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Simplex (S.point x).m ∧ Labels K (S.point x).m (S.point x).a (S.point x).b (S.point x).c := by
  cases S with
  | top ρ f =>
    have s0 := h.1.s0
    have s1 := pos_sub h.1.s1
    refine ⟨⟨mul_nonneg (le_of_lt s0) h0, mul_nonneg (le_of_lt s1) h0, by
      show 0 ≤ 1 - x
      lin, by
      show ρ.s * x + (1 - ρ.s) * x + (1 - x) = 1
      ring⟩, fun _ => h.1.kv, fun _ => h.1.kw, fun _ => h.2.1⟩
  | foot ρ f =>
    have s0 := h.1.s0
    have s1 := pos_sub h.1.s1
    refine ⟨⟨by
      show 0 ≤ 1 - x
      lin, mul_nonneg (le_of_lt s0) h0, mul_nonneg (le_of_lt s1) h0, by
      show 1 - x + ρ.s * x + (1 - ρ.s) * x = 1
      ring⟩, fun _ => h.2.1, fun _ => h.1.kv, fun _ => h.1.kw⟩

/-- The point `q` lies on an arm. -/
def OnSpur (K : Complex) (d : Design R) (q : Pt R) : Prop :=
  ∃ S : Spur R, S.Ok K d ∧ ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ q = S.point x

/-- The three pair conditions hold exactly on the complex and on the arms. -/
theorem classify (F : Fits K d) {q : Pt R} (hs : Simplex q.m) (lab : Labels K q.m q.a q.b q.c) :
    Passes K d (place d q) ↔ InComplex K q ∨ OnSpur K d q := by
  rw [place_iff F hs lab]
  constructor
  · rintro ⟨o12, o13, o23⟩
    obtain ⟨⟨mx, my, mz⟩, a, b, c⟩ := q
    have hs' := hs
    obtain ⟨hx, hy, hz, sum⟩ := hs'
    simp only at hx hy hz sum lab o12 o13 o23
    unfold OK at o12 o13 o23
    rcases Classical.em (0 < my → 0 < mz → b ⊆ c) with g23 | g23
    · rcases Classical.em (0 < mx → 0 < my → a ⊆ b) with g12 | g12
      · rcases Classical.em (0 < mx → 0 < mz → a ⊆ c) with g13 | g13
        · exact .inl ⟨hs, lab, g12, g13, g23⟩
        · exfalso
          have x0 : 0 < mx := Classical.byContradiction fun k => g13 fun h => absurd h k
          have z0 : 0 < mz := Classical.byContradiction fun k => g13 fun _ h => absurd h k
          have ac : ¬ a ⊆ c := fun k => g13 fun _ _ => k
          rcases eq_or_pos hy with y0 | y0
          · rcases o13 with e | e | e | ⟨ρ, cl, rfl, rfl, e, m⟩
            · exact ne_of_pos x0 e
            · exact ne_of_pos z0 e
            · exact ac e
            · exact side13 F hs cl e y0 m
          · exact ac fun _ h => g23 y0 z0 (g12 x0 y0 h)
      · have x0 : 0 < mx := Classical.byContradiction fun k => g12 fun h => absurd h k
        have y0 : 0 < my := Classical.byContradiction fun k => g12 fun _ h => absurd h k
        have ab : ¬ a ⊆ b := fun k => g12 fun _ _ => k
        rcases o12 with e | e | e | ⟨ρ, cl, rfl, rfl, e, m⟩
        · exact absurd e (ne_of_pos x0)
        · exact absurd e (ne_of_pos y0)
        · exact absurd e ab
        rcases eq_or_pos hz with z0 | z0
        · exact (side12 F hs cl e z0 m).elim
        have ac : ρ.v ⊆ c := by
          rcases o13 with e' | e' | e' | ⟨ρ', cl', -, -, e', m'⟩
          · exact absurd e' (ne_of_pos x0)
          · exact absurd e' (ne_of_pos z0)
          · exact e'
          · exact (two12 F hs cl cl' e e' m').elim
        refine .inr ⟨.top ρ c, ⟨cl, lab.2.2 z0, ac, g23 y0 z0⟩, mx + my, by lin, ?_, ?_⟩
        · rw [top_len F cl]
          refine (arm12 F cl (by lin) (by lin)).mp ?_
          have q : (⟨ρ.s * (mx + my), (1 - ρ.s) * (mx + my), 1 - (mx + my)⟩ : Vec R) = ⟨mx, my, mz⟩ := by
            ext <;> simp only <;> lin
          rw [q]
          exact m
        · show (⟨⟨mx, my, mz⟩, ρ.v, ρ.w, c⟩ : Pt R) =
            ⟨⟨ρ.s * (mx + my), (1 - ρ.s) * (mx + my), 1 - (mx + my)⟩, ρ.v, ρ.w, c⟩
          congr 1
          ext <;> simp only <;> lin
    · have y0 : 0 < my := Classical.byContradiction fun k => g23 fun h => absurd h k
      have z0 : 0 < mz := Classical.byContradiction fun k => g23 fun _ h => absurd h k
      have bc : ¬ b ⊆ c := fun k => g23 fun _ _ => k
      rcases o23 with e | e | e | ⟨ρ, cl, rfl, rfl, e, m⟩
      · exact absurd e (ne_of_pos y0)
      · exact absurd e (ne_of_pos z0)
      · exact absurd e bc
      have two := two23 F hs cl e m
      rcases eq_or_pos hx with x0 | x0
      · exact (side23 F hs cl e x0 m).elim
      have ab : a ⊆ ρ.v := by
        rcases o12 with e' | e' | e' | ⟨ρ', cl', -, -, e', _⟩
        · exact absurd e' (ne_of_pos x0)
        · exact absurd e' (ne_of_pos y0)
        · exact e'
        · exact absurd e' (two.1 ρ' cl')
      have ac : a ⊆ ρ.w := by
        rcases o13 with e' | e' | e' | ⟨ρ', cl', -, -, e', _⟩
        · exact absurd e' (ne_of_pos x0)
        · exact absurd e' (ne_of_pos z0)
        · exact e'
        · exact absurd e' (two.2 ρ' cl')
      refine .inr ⟨.foot ρ a, ⟨cl, lab.1 x0, ab, ac⟩, my + mz, by lin, ?_, ?_⟩
      · rw [foot_len F cl]
        refine (arm23 F cl (by lin) (by lin)).mp ?_
        have q : (⟨1 - (my + mz), ρ.s * (my + mz), (1 - ρ.s) * (my + mz)⟩ : Vec R) = ⟨mx, my, mz⟩ := by
          ext <;> simp only <;> lin
        rw [q]
        exact m
      · show (⟨⟨mx, my, mz⟩, a, ρ.v, ρ.w⟩ : Pt R) =
          ⟨⟨1 - (my + mz), ρ.s * (my + mz), (1 - ρ.s) * (my + mz)⟩, a, ρ.v, ρ.w⟩
        congr 1
        ext <;> simp only <;> lin
  · rintro (⟨-, -, h12, h13, h23⟩ | ⟨S, ok, x, x0, x1, rfl⟩)
    · have good : ∀ {p : Pair} {v w : Face} {s t H : R}, 0 ≤ s → 0 ≤ t → (0 < s → 0 < t → v ⊆ w) →
          OK K d p v w s t H := by
        intro p v w s t H hs ht h
        rcases eq_or_pos hs with e | e
        · exact .inl e
        rcases eq_or_pos ht with f | f
        · exact .inr (.inl f)
        exact .inr (.inr (.inl (h e f)))
      exact ⟨good hs.1 hs.2.1 h12, good hs.1 hs.2.2.1 h13, good hs.2.1 hs.2.2.1 h23⟩
    · have l1 := (spur_len F ok).2
      cases S with
      | top ρ f =>
        refine ⟨.inr (.inr (.inr ⟨ρ, ok.1, rfl, rfl, ?_, ?_⟩)), .inr (.inr (.inl ok.2.2.1)),
          .inr (.inr (.inl ok.2.2.2))⟩
        · show (1 - ρ.s) * (ρ.s * x) = ρ.s * ((1 - ρ.s) * x)
          ring
        · show d.e .p12 * ρ.m * (ρ.s * x + (1 - ρ.s) * x) ≤ d.height ⟨ρ.s * x, (1 - ρ.s) * x, 1 - x⟩
          rw [show ρ.s * x + (1 - ρ.s) * x = x by ring]
          exact (arm12 F ok.1 x0 (by lin)).mpr ((top_len F ok.1 f).mp x1)
      | foot ρ f =>
        refine ⟨.inr (.inr (.inl ok.2.2.1)), .inr (.inr (.inl ok.2.2.2)),
          .inr (.inr (.inr ⟨ρ, ok.1, rfl, rfl, ?_, ?_⟩))⟩
        · show (1 - ρ.s) * (ρ.s * x) = ρ.s * ((1 - ρ.s) * x)
          ring
        · show d.e .p23 * ρ.m * (ρ.s * x + (1 - ρ.s) * x) ≤ d.height ⟨1 - x, ρ.s * x, (1 - ρ.s) * x⟩
          rw [show ρ.s * x + (1 - ρ.s) * x = x by ring]
          exact (arm23 F ok.1 x0 (by lin)).mpr ((foot_len F ok.1 f).mp x1)

/-- **The exact solution set.** A pose passes all tests exactly when it is the pose of a point of
the complex or the pose of a point on one of the arms. -/
theorem solution_set (F : Fits K d) (p : Pose R) : Passes K d p ↔
    (∃ q, InComplex K q ∧ p = place d q) ∨
    ∃ S : Spur R, S.Ok K d ∧ ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ p = place d (S.point x) := by
  constructor
  · intro h
    obtain ⟨q, hs, lab, rfl⟩ := passes_form F h
    rcases (classify F hs lab).mp h with k | ⟨S, ok, x, x0, x1, rfl⟩
    · exact .inl ⟨q, k, rfl⟩
    · exact .inr ⟨S, ok, x, x0, x1, rfl⟩
  · rintro (⟨q, h, rfl⟩ | ⟨S, ok, x, x0, x1, rfl⟩)
    · exact (classify F h.1 h.2.1).mpr (.inl h)
    · have l := (spur_len F ok).2
      have h := spur_simplex ok x0 (by lin)
      exact (classify F h.1 h.2).mpr (.inr ⟨S, ok, x, x0, x1, rfl⟩)

end Solutions

/-! ## There are finitely many arms and the sizes can be chosen -/

section Finite

def prod {A B : Type} (L : List A) (M : List B) : List (A × B) := L.bind fun a => M.map (Prod.mk a)

theorem mem_prod {A B : Type} {L : List A} {M : List B} {a : A} {b : B} (ha : a ∈ L) (hb : b ∈ M) :
    (a, b) ∈ prod L M :=
  List.mem_bind.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

open Classical in
theorem sublist {A : Type} (P : A → Prop) (L : List A) (h : ∀ a, P a → a ∈ L) :
    ∃ M : List A, ∀ a, a ∈ M ↔ P a :=
  ⟨L.filter fun a => decide (P a), fun a => by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun p => ⟨h a p, p⟩⟩⟩

theorem fibers {A B : Type} (P : A → B → Prop) (uniq : ∀ a b b', P a b → P a b' → b = b') :
    ∀ L : List A, ∃ M : List (A × B), ∀ a b, a ∈ L → P a b → (a, b) ∈ M
  | [] => ⟨[], fun _ _ h => absurd h (List.not_mem_nil _)⟩
  | a :: L => by
    obtain ⟨M, h⟩ := fibers P uniq L
    rcases Classical.em (∃ b, P a b) with ⟨b, hb⟩ | n
    · refine ⟨(a, b) :: M, fun a' b' h' p => ?_⟩
      rcases List.mem_cons.mp h' with e | e
      · subst e
        rw [uniq _ _ _ p hb]
        exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (h a' b' e p)
    · refine ⟨M, fun a' b' h' p => ?_⟩
      rcases List.mem_cons.mp h' with e | e
      · subst e
        exact absurd ⟨b', p⟩ n
      · exact h a' b' e p

variable {K : Complex}

theorem clash_ne {u : Face → Vec R} (ind3 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, ∀ c ∈ K.faces,
    a ≠ b → a ≠ c → b ≠ c → det (u a) (u b) (u c) ≠ 0) {p : Pair} {ρ : Rec R}
    (c : Clash K u p ρ) : ρ.v ≠ ρ.a ∧ ρ.w ≠ ρ.b := by
  have ex := congrArg Vec.x c.eq
  have ey := congrArg Vec.y c.eq
  have ez := congrArg Vec.z c.eq
  simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
  have nvw := kind_ne c.kv c.kw (lo_ne_hi p)
  have s0 := c.s0
  have s1 := pos_sub c.s1
  constructor
  · intro e
    rw [← e] at ex ey ez
    have wb : ρ.w ≠ ρ.b := fun f => c.bad (by rw [e, f]; exact c.good)
    have k := det_zero (a := ρ.s - ρ.m * ρ.r) (b := -(1 - ρ.s)) (c := ρ.m * (1 - ρ.r))
      (ind3 _ c.kv.1 _ c.kw.1 _ c.kb.1 nvw (kind_ne c.kv c.kb (lo_ne_hi p)) wb)
      (by lin) (by lin) (by lin)
    have := k.2.1
    lin
  · intro e
    rw [← e] at ex ey ez
    have va : ρ.v ≠ ρ.a := fun f => c.bad (by rw [e, f]; exact c.good)
    have k := det_zero (a := ρ.s) (b := ρ.m * (1 - ρ.r) - (1 - ρ.s)) (c := -(ρ.m * ρ.r))
      (ind3 _ c.kv.1 _ c.kw.1 _ c.ka.1 nvw va (kind_ne c.kw c.ka (Ne.symm (lo_ne_hi p))))
      (by lin) (by lin) (by lin)
    have := k.1
    lin

/-- The shares and the stroke of a wrong pair are fixed by the four faces. -/
theorem clash_unique {u : Face → Vec R} (G : Generic K u) {p : Pair} {v w a b : Face}
    {s r m s' r' m' : R} (c : Clash K u p ⟨v, w, a, b, s, r, m⟩)
    (c' : Clash K u p ⟨v, w, a, b, s', r', m'⟩) : s = s' ∧ r = r' ∧ m = m' := by
  have ne := clash_ne G.ind3 c
  have ex := congrArg Vec.x c.eq
  have ey := congrArg Vec.y c.eq
  have ez := congrArg Vec.z c.eq
  have ex' := congrArg Vec.x c'.eq
  have ey' := congrArg Vec.y c'.eq
  have ez' := congrArg Vec.z c'.eq
  simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez ex' ey' ez'
  have k := det_zero (a := s * (1 - s') - s' * (1 - s))
    (b := m' * r' * (1 - s) - m * r * (1 - s'))
    (c := m * (1 - r) * (1 - s') - m' * (1 - r') * (1 - s))
    (G.ind3 _ c.kv.1 _ c.ka.1 _ c.kb.1 ne.1 (kind_ne c.kv c.kb (lo_ne_hi p))
      (kind_ne c.ka c.kb (lo_ne_hi p)))
    (by lin [mulEQ ex (1 - s'), mulEQ ex' (1 - s)]) (by lin [mulEQ ey (1 - s'), mulEQ ey' (1 - s)])
    (by lin [mulEQ ez (1 - s'), mulEQ ez' (1 - s)])
  have es : s = s' := by lin [k.1]
  subst es
  have s1 : (1 - s : R) ≠ 0 := ne_of_pos (pos_sub c.s1)
  have e1 : m' * r' = m * r := mul_cancel s1 (by lin [k.2.1])
  have e2 : m * (1 - r) = m' * (1 - r') := mul_cancel s1 (by lin [k.2.2])
  have em : m = m' := by lin
  subst em
  exact ⟨rfl, (mul_cancel (ne_of_pos c.m0) e1).symm, rfl⟩

/-- A complex has finitely many wrong pairs that look like right pairs. -/
theorem clash_list {u : Face → Vec R} (G : Generic K u) (p : Pair) :
    ∃ L : List (Rec R), ∀ ρ, ρ ∈ L ↔ Clash K u p ρ := by
  obtain ⟨M, h⟩ := fibers (A := (Face × Face) × (Face × Face)) (B := R × R × R)
    (fun q t => Clash K u p ⟨q.1.1, q.1.2, q.2.1, q.2.2, t.1, t.2.1, t.2.2⟩)
    (fun q t t' c c' => by
      have k := clash_unique G c c'
      exact Prod.ext k.1 (Prod.ext k.2.1 k.2.2))
    (prod (prod K.faces K.faces) (prod K.faces K.faces))
  refine sublist _ (M.map fun q => ⟨q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2, q.2.1, q.2.2.1, q.2.2.2⟩) ?_
  intro ρ c
  exact List.mem_map.mpr ⟨(((ρ.v, ρ.w), (ρ.a, ρ.b)), (ρ.s, ρ.r, ρ.m)),
    h _ _ (mem_prod (mem_prod c.kv.1 c.kw.1) (mem_prod c.ka.1 c.kb.1)) c, rfl⟩

/-- The mechanism has finitely many arms. -/
theorem spur_list {d : Design R} (G : Generic K d.u) :
    ∃ L : List (Spur R), ∀ S, S ∈ L ↔ S.Ok K d := by
  obtain ⟨A, ha⟩ := clash_list G .p12
  obtain ⟨B, hb⟩ := clash_list G .p23
  refine sublist _ ((prod A K.faces).map (fun q => .top q.1 q.2) ++
    (prod B K.faces).map (fun q => .foot q.1 q.2)) ?_
  intro S h
  cases S with
  | top ρ f =>
    exact List.mem_append_left _
      (List.mem_map.mpr ⟨(ρ, f), mem_prod ((ha ρ).mpr h.1) h.2.1.1, rfl⟩)
  | foot ρ f =>
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨(ρ, f), mem_prod ((hb ρ).mpr h.1) h.2.1.1, rfl⟩)

/-- One depth handles finitely many demands. -/
theorem steep {n : R} (n0 : 0 < n) (L : List (R × R)) (h : ∀ q ∈ L, 0 < q.1) :
    ∃ l : R, 0 ≤ l ∧ ∀ q ∈ L, q.2 < (1 + l * n) * q.1 := by
  obtain ⟨l, l0, hl⟩ := above (L.map fun q => rec' (n * q.1) * q.2)
  refine ⟨l, l0, fun q hq => ?_⟩
  have p := mul_pos n0 (h q hq)
  have e := mul_rec (ne_of_pos p)
  have k := mul_le (le_of_lt p) (hl _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  lin [h q hq, mulEQ e q.2]

theorem far {n x : R} (h : n ≤ max2 x (0 - x)) : n ≤ x ∨ n ≤ 0 - x := by
  rcases (max2_spec x (0 - x)).2.2 with e | e <;> rw [e] at h
  · exact .inl h
  · exact .inr h

theorem far_pos {x : R} (h : x ≠ 0) : 0 < max2 x (0 - x) := by
  have a := max2_spec x (0 - x)
  refine pos_of_ne (by lin) fun e => h ?_
  rw [e] at a
  lin

/-- **The sizes can be chosen** for every choice of generic directions. -/
theorem exists_sizes {u : Face → Vec R} (G : Generic K u) :
    ∃ d : Design R, d.u = u ∧ Fits K d := by
  obtain ⟨A, hA⟩ := clash_list G .p12
  obtain ⟨B, hB⟩ := clash_list G .p13
  obtain ⟨C, hC⟩ := clash_list G .p23
  have all : ∃ L : Pair → List (Rec R), (∀ p ρ, ρ ∈ L p ↔ Clash K u p ρ) ∧
      L .p12 = A ∧ L .p13 = B ∧ L .p23 = C :=
    ⟨fun | .p12 => A | .p13 => B | .p23 => C, fun p => by cases p <;> assumption, rfl, rfl, rfl⟩
  obtain ⟨L, hL, rfl, rfl, rfl⟩ := all
  -- the width of the cuts
  let near (p : Pair) : List R := (L p).map (fun ρ => ρ.r) ++ (L p).map (fun ρ => 1 - ρ.r) ++
    (prod (L p) (L p)).map fun q => max2 (q.1.s - q.2.r) (0 - (q.1.s - q.2.r))
  let cross (q : Rec R × Rec R × Rec R) : R :=
    (1 - q.2.2.r) * (q.2.1.s * (1 - q.1.s)) - q.2.2.r * (q.1.s * (1 - q.2.1.s))
  let meet : List R := (prod (L .p12) (prod (L .p13) (L .p23))).map fun q =>
    max2 (cross q) (0 - cross q)
  have nearpos : ∀ p, ∀ x ∈ near p, 0 < x := by
    intro p x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
        exact ((hL p ρ).mp hρ).r0
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
        exact pos_sub ((hL p ρ).mp hρ).r1
    · obtain ⟨⟨ρ, ρ'⟩, hρ, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
      cases e
      refine far_pos fun e => G.apart p ρ ρ' ((hL p ρ).mp ha) ((hL p ρ').mp hb) ?_
      have e : ρ.s - ρ'.r = 0 := e
      lin
  have meetpos : ∀ x ∈ meet, 0 < x := by
    intro x hx
    obtain ⟨⟨ρ, ρ', ρ''⟩, hρ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
    cases e
    obtain ⟨a, hb, hc⟩ := List.mem_bind.mp hb
    obtain ⟨b, hc, e⟩ := List.mem_map.mp hc
    cases e
    refine far_pos fun e => G.free ρ ρ' ρ'' ((hL _ ρ).mp ha) ((hL _ ρ').mp hb) ((hL _ ρ'').mp hc) ?_
    have e : (1 - ρ''.r) * (ρ'.s * (1 - ρ.s)) - ρ''.r * (ρ.s * (1 - ρ'.s)) = 0 := e
    lin
  obtain ⟨m, m0, hm⟩ := below (1 :: (near .p12 ++ near .p13 ++ near .p23 ++ meet)) (by
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact one_pos
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact nearpos _ x hx
        · exact nearpos _ x hx
      · exact nearpos _ x hx
    · exact meetpos x hx)
  have hm1 : m ≤ 1 := hm 1 (List.mem_cons_self _ _)
  have hmn : ∀ p, ∀ x ∈ near p, m ≤ x := by
    intro p x hx
    refine hm x (List.mem_cons_of_mem _ ?_)
    cases p <;> simp only [List.mem_append] <;> simp only [hx, true_or, or_true]
  have hmm : ∀ x ∈ meet, m ≤ x := by
    intro x hx
    refine hm x (List.mem_cons_of_mem _ ?_)
    simp only [List.mem_append, hx, or_true]
  have he := half_eq (R := R)
  have h0 := rec_pos (two_pos (R := R))
  have hn0 : 0 < half * (half * m) := mul_pos h0 (mul_pos h0 m0)
  have hn4 : 4 * (half * (half * m)) = m := by
    lin [mulEQ he m, mulEQ he (half * m)]
  generalize half * (half * m) = n at *
  have nm : n ≤ m := by lin
  -- the depth for vertex and edge
  obtain ⟨l1, l10, hl1⟩ := steep hn0 ((L .p12).map fun ρ => (ρ.m, 1)) (by
    intro q hq
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
    exact ((hL _ ρ).mp hρ).m0)
  -- the height in the middle
  obtain ⟨h, hh0, hh⟩ := above ((L .p12).map fun ρ =>
    rec' (n * (ρ.s * (1 - ρ.s))) * ((1 + l1 * n) * ρ.m))
  -- the depth for vertex and triangle
  obtain ⟨l2, l20, hl2⟩ := steep hn0 ((L .p13).map (fun ρ => (ρ.m, 1)) ++
    (prod (L .p12) (L .p13)).map fun q => (q.2.m * q.1.s, 1 + h)) (by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
      exact ((hL _ ρ).mp hρ).m0
    · obtain ⟨⟨ρ, ρ'⟩, hρ, rfl⟩ := List.mem_map.mp hq
      obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
      cases e
      exact mul_pos ((hL _ ρ').mp hb).m0 ((hL _ ρ).mp ha).s0)
  -- the depth for edge and triangle
  obtain ⟨l3, l30, hl3⟩ := steep hn0 ((L .p23).map (fun ρ => (ρ.m, 1)) ++
    (prod (L .p12 ++ L .p13) (L .p23)).map (fun q => (q.2.m * (1 - q.1.s), 1 + n * l1 + n * l2 + h)) ++
    (L .p23).map (fun ρ => (ρ.m * n, 1 + n * l1 + n * l2 + h))) (by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
        exact ((hL _ ρ).mp hρ).m0
      · obtain ⟨⟨ρ, ρ'⟩, hρ, rfl⟩ := List.mem_map.mp hq
        obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
        cases e
        refine mul_pos ((hL _ ρ').mp hb).m0 (pos_sub ?_)
        rcases List.mem_append.mp ha with ha | ha
        · exact ((hL _ ρ).mp ha).s1
        · exact ((hL _ ρ).mp ha).s1
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
      exact mul_pos ((hL _ ρ).mp hρ).m0 hn0)
  refine ⟨⟨u, fun p => (L p).map fun ρ => ρ.r, n, fun | .p12 => l1 | .p13 => l2 | .p23 => l3, h⟩,
    rfl, ?_⟩
  refine ⟨G, ?_, hn0, by show 4 * n ≤ 1; lin, ?_, hh0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p r
    show r ∈ (L p).map _ ↔ _
    rw [List.mem_map]
    exact ⟨fun ⟨ρ, a, b⟩ => ⟨ρ, (hL p ρ).mp a, b⟩, fun ⟨ρ, a, b⟩ => ⟨ρ, (hL p ρ).mpr a, b⟩⟩
  · intro p; cases p <;> assumption
  · intro p ρ c
    have c := (hL p ρ).mpr c
    show 4 * n ≤ _ ∧ 4 * n ≤ _
    rw [hn4]
    exact ⟨hmn p _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ρ, c, rfl⟩))),
      hmn p _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ρ, c, rfl⟩)))⟩
  · intro p ρ ρ' c c'
    have k := hmn p _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod ((hL p ρ).mpr c) ((hL p ρ').mpr c'), rfl⟩))
    show n ≤ _ ∨ n ≤ _
    rcases far (le_trans nm k) with g | g
    · exact .inl g
    · right
      have g : n ≤ 0 - (ρ.s - ρ'.r) := g
      lin
  · intro ρ ρ' ρ'' c c' c''
    have k := hmm _ (List.mem_map.mpr ⟨(ρ, ρ', ρ''), mem_prod ((hL _ ρ).mpr c)
      (mem_prod ((hL _ ρ').mpr c') ((hL _ ρ'').mpr c'')), rfl⟩)
    show n ≤ _ ∨ n ≤ _
    rcases far (le_trans nm k) with g | g
    · exact .inl g
    · right
      have g : n ≤ 0 - ((1 - ρ''.r) * (ρ'.s * (1 - ρ.s)) - ρ''.r * (ρ.s * (1 - ρ'.s))) := g
      lin
  · intro p ρ c
    have c := (hL p ρ).mpr c
    cases p with
    | p12 => exact hl1 _ (List.mem_map.mpr ⟨ρ, c, rfl⟩)
    | p13 => exact hl2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨ρ, c, rfl⟩))
    | p23 => exact hl3 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ρ, c, rfl⟩)))
  · intro ρ c
    have k := hh _ (List.mem_map.mpr ⟨ρ, (hL _ ρ).mpr c, rfl⟩)
    have p := mul_pos hn0 (mul_pos c.s0 (pos_sub c.s1))
    have e := mul_rec (ne_of_pos p)
    have q := mul_le (le_of_lt p) k
    show (1 + l1 * n) * ρ.m ≤ h * (n * (ρ.s * (1 - ρ.s)))
    lin [mulEQ e ((1 + l1 * n) * ρ.m)]
  · intro ρ ρ' c c'
    have k := hl2 _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod ((hL _ ρ).mpr c) ((hL _ ρ').mpr c'), rfl⟩))
    have k : 1 + h < (1 + l2 * n) * (ρ'.m * ρ.s) := k
    show 1 + h < (1 + l2 * n) * ρ'.m * ρ.s
    lin
  · intro ρ ρ' c c'
    have k := hl3 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod (List.mem_append_left _ ((hL _ ρ).mpr c)) ((hL _ ρ').mpr c'), rfl⟩)))
    have k : 1 + n * l1 + n * l2 + h < (1 + l3 * n) * (ρ'.m * (1 - ρ.s)) := k
    show 1 + n * l1 + n * l2 + h < (1 + l3 * n) * ρ'.m * (1 - ρ.s)
    lin
  · intro ρ ρ' c c'
    have k := hl3 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod (List.mem_append_right _ ((hL _ ρ).mpr c)) ((hL _ ρ').mpr c'), rfl⟩)))
    have k : 1 + n * l1 + n * l2 + h < (1 + l3 * n) * (ρ'.m * (1 - ρ.s)) := k
    show 1 + n * l1 + n * l2 + h < (1 + l3 * n) * ρ'.m * (1 - ρ.s)
    lin
  · intro ρ c
    have k := hl3 _ (List.mem_append_right _ (List.mem_map.mpr ⟨ρ, (hL _ ρ).mpr c, rfl⟩))
    have k : 1 + n * l1 + n * l2 + h < (1 + l3 * n) * (ρ.m * n) := k
    show 1 + n * l1 + n * l2 + h < (1 + l3 * n) * ρ.m * n
    lin

end Finite

/-! ## Generic directions exist for every complex -/

section Directions

/-- The value of a polynomial in one variable, lowest coefficient first. -/
def ev : List R → R → R
  | [], _ => 0
  | c :: cs, t => c + t * ev cs t

def addL : List R → List R → List R
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q => (a + b) :: addL p q

theorem ev_add (t : R) : ∀ p q : List R, ev (addL p q) t = ev p t + ev q t
  | [], q => by
    show ev q t = 0 + ev q t
    rw [zero_add]
  | a :: p, [] => by
    show ev (a :: p) t = ev (a :: p) t + 0
    rw [add_zero]
  | a :: p, b :: q => by
    show a + b + t * ev (addL p q) t = a + t * ev p t + (b + t * ev q t)
    rw [ev_add t p q]
    ring

theorem ev_scale (c t : R) : ∀ p : List R, ev (p.map (c * ·)) t = c * ev p t
  | [] => (mul_zero c).symm
  | a :: p => by
    show c * a + t * ev (p.map (c * ·)) t = c * (a + t * ev p t)
    rw [ev_scale c t p]
    ring

def mulL : List R → List R → List R
  | [], _ => []
  | a :: p, q => addL (q.map (a * ·)) (0 :: mulL p q)

theorem ev_mul (t : R) : ∀ p q : List R, ev (mulL p q) t = ev p t * ev q t
  | [], q => (zero_mul _).symm
  | a :: p, q => by
    show ev (addL (q.map (a * ·)) (0 :: mulL p q)) t = (a + t * ev p t) * ev q t
    rw [ev_add, ev_scale]
    show a * ev q t + (0 + t * ev (mulL p q) t) = _
    rw [ev_mul t p q]
    ring

/-- The quotient by the factor `t - r`. -/
def quo (r : R) : List R → List R
  | [] => []
  | _ :: cs => addL cs ((quo r cs).map (r * ·))

theorem quo_eq (r t : R) : ∀ cs, ev cs t - ev cs r = (t - r) * ev (quo r cs) t
  | [] => by
    show (0:R) - 0 = (t - r) * 0
    ring
  | c :: cs => by
    show c + t * ev cs t - (c + r * ev cs r) = (t - r) * ev (addL cs ((quo r cs).map (r * ·))) t
    rw [ev_add, ev_scale]
    lin [mulEQ (quo_eq r t cs) r]

theorem addL_len : ∀ p q : List R, ∀ n, p.length ≤ n → q.length ≤ n → (addL p q).length ≤ n
  | [], _, _, _, h => h
  | _ :: _, [], _, h, _ => h
  | _ :: p, _ :: q, n, h, g => by
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ n => exact Nat.succ_le_succ (addL_len p q n (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ g))

theorem quo_len (r : R) : ∀ cs n, cs.length ≤ n + 1 → (quo r cs).length ≤ n
  | [], _, _ => Nat.zero_le _
  | _ :: cs, n, h => by
    refine addL_len _ _ _ (Nat.le_of_succ_le_succ h) ?_
    rw [List.length_map]
    cases n with
    | zero =>
      have : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ h))
      rw [this]
      exact Nat.le_refl _
    | succ n => exact Nat.le_succ_of_le (quo_len r cs n (Nat.le_of_succ_le_succ h))

/-- A polynomial that is not zero everywhere has finitely many roots. -/
theorem roots : ∀ (n : Nat) (cs : List R), cs.length ≤ n → (∃ t, ev cs t ≠ 0) →
    ∃ l : List R, ∀ t, ev cs t = 0 → t ∈ l
  | 0, cs, h, ⟨t, g⟩ => by
    have : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    rw [this] at g
    exact absurd rfl g
  | n + 1, cs, h, ⟨t, g⟩ => by
    rcases Classical.em (∃ r, ev cs r = 0) with ⟨r, hr⟩ | no
    · have e : ∀ t, ev cs t = (t - r) * ev (quo r cs) t := fun t => by
        have := quo_eq r t cs
        rw [hr] at this
        lin
      obtain ⟨l, hl⟩ := roots n (quo r cs) (quo_len r cs n h) ⟨t, fun z => g (by rw [e, z, mul_zero])⟩
      refine ⟨r :: l, fun t ht => ?_⟩
      rw [e] at ht
      rcases mul_eq_zero ht with k | k
      · have : t = r := by lin
        rw [this]
        exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (hl t k)
    · exact ⟨[], fun t ht => absurd ⟨t, ht⟩ no⟩

/-- The point at the share `t` of the way from `u` to `p`, for every face. -/
def mix (u p : Face → Vec R) (t : R) : Face → Vec R := fun f =>
  ⟨(u f).x + t * ((p f).x - (u f).x), (u f).y + t * ((p f).y - (u f).y), (u f).z + t * ((p f).z - (u f).z)⟩

theorem mix_zero (u p : Face → Vec R) : mix u p 0 = u := by
  funext f
  unfold mix
  ext <;> simp only <;> ring

theorem mix_one (u p : Face → Vec R) : mix u p 1 = p := by
  funext f
  unfold mix
  ext <;> simp only <;> ring

/-- A function of the directions that is a polynomial along every line. -/
def Poly (g : (Face → Vec R) → R) : Prop := ∀ u p, ∃ cs : List R, ∀ t, g (mix u p t) = ev cs t

theorem Poly.add {g h : (Face → Vec R) → R} (a : Poly g) (b : Poly h) : Poly fun u => g u + h u := by
  intro u p
  obtain ⟨cs, hc⟩ := a u p
  obtain ⟨ds, hd⟩ := b u p
  exact ⟨addL cs ds, fun t => by show g _ + h _ = _; rw [ev_add, hc, hd]⟩

theorem Poly.mul {g h : (Face → Vec R) → R} (a : Poly g) (b : Poly h) : Poly fun u => g u * h u := by
  intro u p
  obtain ⟨cs, hc⟩ := a u p
  obtain ⟨ds, hd⟩ := b u p
  exact ⟨mulL cs ds, fun t => by show g _ * h _ = _; rw [ev_mul, hc, hd]⟩

theorem Poly.sub {g h : (Face → Vec R) → R} (a : Poly g) (b : Poly h) : Poly fun u => g u - h u := by
  intro u p
  obtain ⟨cs, hc⟩ := a u p
  obtain ⟨ds, hd⟩ := b u p
  refine ⟨addL cs (ds.map ((-1) * ·)), fun t => ?_⟩
  show g _ - h _ = _
  rw [ev_add, ev_scale, hc, hd]
  ring

theorem Poly.px (f : Face) : Poly (R := R) fun u => (u f).x := fun u p =>
  ⟨[(u f).x, (p f).x - (u f).x], fun t => by
    show _ + _ = _ + t * (_ + t * 0)
    ring⟩
theorem Poly.py (f : Face) : Poly (R := R) fun u => (u f).y := fun u p =>
  ⟨[(u f).y, (p f).y - (u f).y], fun t => by
    show _ + _ = _ + t * (_ + t * 0)
    ring⟩
theorem Poly.pz (f : Face) : Poly (R := R) fun u => (u f).z := fun u p =>
  ⟨[(u f).z, (p f).z - (u f).z], fun t => by
    show _ + _ = _ + t * (_ + t * 0)
    ring⟩

theorem Poly.det (a b c : Face) : Poly (R := R) fun u => FourMovers.det (u a) (u b) (u c) :=
  (((Poly.px a).mul (((Poly.py b).mul (Poly.pz c)).sub ((Poly.pz b).mul (Poly.py c)))).sub
    ((Poly.py a).mul (((Poly.px b).mul (Poly.pz c)).sub ((Poly.pz b).mul (Poly.px c))))).add
    ((Poly.pz a).mul (((Poly.px b).mul (Poly.py c)).sub ((Poly.py b).mul (Poly.px c))))

/-- The coordinate that belongs to the size of a face equals one. -/
def Slice (K : Complex) (u : Face → Vec R) : Prop :=
  (∀ f, Kind K 1 f → (u f).x = 1) ∧ (∀ f, Kind K 2 f → (u f).y = 1) ∧ (∀ f, Kind K 3 f → (u f).z = 1)

/-- All coordinates are positive and at most one. -/
def Box (K : Complex) (u : Face → Vec R) : Prop := ∀ f ∈ K.faces,
  (0 < (u f).x ∧ 0 < (u f).y ∧ 0 < (u f).z) ∧
  (f.length ≠ 1 → (u f).x < 1) ∧ (f.length ≠ 2 → (u f).y < 1) ∧ (f.length ≠ 3 → (u f).z < 1)

theorem mix_slice {K : Complex} {u p : Face → Vec R} (hu : Slice K u) (hp : Slice K p) (t : R) :
    Slice K (mix u p t) := by
  refine ⟨fun f k => ?_, fun f k => ?_, fun f k => ?_⟩ <;> unfold mix <;> simp only
  · rw [hu.1 f k, hp.1 f k]; ring
  · rw [hu.2.1 f k, hp.2.1 f k]; ring
  · rw [hu.2.2 f k, hp.2.2 f k]; ring

/-- A statement that holds for all small positive numbers. -/
def Soon (P : R → Prop) : Prop := ∃ e : R, 0 < e ∧ ∀ t, 0 < t → t < e → P t

theorem Soon.and {P Q : R → Prop} (h : Soon P) (g : Soon Q) : Soon fun t => P t ∧ Q t := by
  obtain ⟨a, a0, ha⟩ := h
  obtain ⟨b, b0, hb⟩ := g
  rcases Num.le_total' a b with k | k
  · exact ⟨a, a0, fun t t0 h => ⟨ha t t0 h, hb t t0 (lt_of_lt_of_le h k)⟩⟩
  · exact ⟨b, b0, fun t t0 h => ⟨ha t t0 (lt_of_lt_of_le h k), hb t t0 h⟩⟩

theorem Soon.all {A : Type} {P : A → R → Prop} : ∀ L : List A, (∀ a ∈ L, Soon (P a)) →
    Soon fun t => ∀ a ∈ L, P a t
  | [], _ => ⟨1, one_pos, fun _ _ _ _ h => absurd h (List.not_mem_nil _)⟩
  | a :: L, h => by
    obtain ⟨e, e0, he⟩ := (h a (List.mem_cons_self _ _)).and
      (Soon.all L fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨e, e0, fun t t0 ht b hb => ?_⟩
    rcases List.mem_cons.mp hb with k | k
    · rw [k]; exact (he t t0 ht).1
    · exact (he t t0 ht).2 b k

theorem Soon.pos {a : R} (b : R) (h : 0 < a) : Soon fun t => 0 < a + t * b := by
  rcases Num.le_total' 0 b with g | g
  · refine ⟨1, one_pos, fun t t0 _ => ?_⟩
    have := mul_nonneg (le_of_lt t0) g
    show 0 < a + t * b
    lin
  · have p : 0 < 1 - b := by lin [one_pos (R := R)]
    have q := rec_pos p
    have e := mul_rec (ne_of_pos p)
    refine ⟨a * rec' (1 - b), mul_pos h q, fun t t0 ht => ?_⟩
    have := mul_lt_left p ht
    have k : (1 - b) * (a * rec' (1 - b)) = a := by lin [mulEQ e a]
    rw [k] at this
    show 0 < a + t * b
    lin

theorem Soon.lt {a : R} (b : R) (h : a < 1) : Soon fun t => a + t * (b - a) < 1 := by
  obtain ⟨e, e0, he⟩ := Soon.pos (a := 1 - a) (a - b) (pos_sub h)
  exact ⟨e, e0, fun t t0 ht => by
    have := he t t0 ht
    show a + t * (b - a) < 1
    lin⟩

theorem mix_box {K : Complex} {u : Face → Vec R} (p : Face → Vec R) (h : Box K u) :
    Soon fun t => Box K (mix u p t) := by
  refine Soon.all K.faces fun f hf => ?_
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h f hf
  have orr : ∀ {A : Prop} {P : R → Prop}, (A → Soon P) → Soon fun t => A → P t := by
    intro A P g
    rcases Classical.em A with k | k
    · obtain ⟨e, e0, he⟩ := g k
      exact ⟨e, e0, fun t t0 ht _ => he t t0 ht⟩
    · exact ⟨1, one_pos, fun _ _ _ a => absurd a k⟩
  exact ((Soon.pos _ h1).and ((Soon.pos _ h2).and (Soon.pos _ h3))).and
    ((orr fun k => Soon.lt _ (h4 k)).and ((orr fun k => Soon.lt _ (h5 k)).and
      (orr fun k => Soon.lt _ (h6 k))))

/-- A demand on the directions that can be met alone. -/
def Mild (K : Complex) (g : (Face → Vec R) → R) : Prop :=
  Poly g ∧ ∃ p, Slice K p ∧ g p ≠ 0

/-- Finitely many demands that can be met one at a time can be met together in the box. -/
theorem together {K : Complex} {u : Face → Vec R} (hs : Slice K u) (hb : Box K u) :
    ∀ L : List ((Face → Vec R) → R), (∀ g ∈ L, Mild K g) →
      ∃ u : Face → Vec R, Slice K u ∧ Box K u ∧ ∀ g ∈ L, g u ≠ 0
  | [], _ => ⟨u, hs, hb, fun _ h => absurd h (List.not_mem_nil _)⟩
  | g :: L, h => by
    obtain ⟨u, us, ub, ul⟩ := together hs hb L fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨_, p, ps, pg⟩ := h g (List.mem_cons_self _ _)
    have bad : ∀ M : List ((Face → Vec R) → R), (∀ f ∈ M, f ∈ g :: L) →
        ∃ l : List R, ∀ f ∈ M, ∀ t, f (mix u p t) = 0 → t ∈ l := by
      intro M
      induction M with
      | nil => exact fun _ => ⟨[], fun _ h => absurd h (List.not_mem_nil _)⟩
      | cons f M ih =>
        intro hM
        obtain ⟨l, hl⟩ := ih fun f hf => hM f (List.mem_cons_of_mem _ hf)
        have hf := hM f (List.mem_cons_self _ _)
        obtain ⟨cs, hc⟩ := (h f hf).1 u p
        have nz : ∃ t, ev cs t ≠ 0 := by
          rcases List.mem_cons.mp hf with e | e
          · exact ⟨1, by rw [← hc, mix_one, e]; exact pg⟩
          · exact ⟨0, by rw [← hc, mix_zero]; exact ul f e⟩
        obtain ⟨l', hl'⟩ := roots _ cs (Nat.le_refl _) nz
        refine ⟨l' ++ l, fun f' hf' t ht => ?_⟩
        rcases List.mem_cons.mp hf' with e | e
        · rw [e, hc] at ht
          exact List.mem_append_left _ (hl' t ht)
        · exact List.mem_append_right _ (hl f' e t ht)
    obtain ⟨l, hl⟩ := bad (g :: L) fun _ h => h
    obtain ⟨e, e0, he⟩ := mix_box p ub
    obtain ⟨t, t0, te, tl⟩ := dodge l e0
    exact ⟨mix u p t, mix_slice us ps t, he t t0 te, fun f hf z => tl (hl f hf t z)⟩

/-! ### A curve on which three points are dependent only if their numbers add up to zero -/

/-- The direction with the number `x`, scaled so that the coordinate of its size is one. -/
noncomputable def curve (x : Face → R) (f : Face) : Vec R :=
  if f.length = 1 then ⟨1, x f, x f * (x f * x f)⟩
  else if f.length = 2 then ⟨rec' (x f), 1, x f * x f⟩
  else ⟨rec' (x f * (x f * x f)), rec' (x f * x f), 1⟩

theorem curve_slice (K : Complex) (x : Face → R) : Slice K (curve x) := by
  refine ⟨fun f k => ?_, fun f k => ?_, fun f k => ?_⟩ <;> unfold curve <;> rw [k.2] <;> rfl

theorem curve_form (x : Face → R) (f : Face) (h : x f ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ (curve x f).x = c ∧ (curve x f).y = c * x f ∧
      (curve x f).z = c * (x f * (x f * x f)) := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  have rne : ∀ {a : R}, a ≠ 0 → rec' a ≠ 0 := by
    intro a h k
    have := mul_rec h
    rw [k, mul_zero] at this
    exact ne_of_lt one_pos this
  unfold curve
  split
  · exact ⟨1, ne_of_pos one_pos, rfl, (one_mul _).symm, (one_mul _).symm⟩
  split
  · have e := mul_rec h
    refine ⟨rec' (x f), rne h, rfl, ?_, ?_⟩
    · show (1 : R) = rec' (x f) * x f
      lin
    · show x f * x f = rec' (x f) * (x f * (x f * x f))
      lin [mulEQ e (x f * x f)]
  · have h2 := ne h h
    have h3 := ne h h2
    have e2 := mul_rec h2
    have e3 := mul_rec h3
    refine ⟨rec' (x f * (x f * x f)), rne h3, rfl, ?_, by
      show (1 : R) = rec' (x f * (x f * x f)) * (x f * (x f * x f))
      lin⟩
    show rec' (x f * x f) = _
    refine mul_cancel h2 ?_
    rw [e2]
    lin

theorem curve_det (x : Face → R) {f g h : Face} (hf : x f ≠ 0) (hg : x g ≠ 0) (hh : x h ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ det (curve x f) (curve x g) (curve x h) =
      c * ((x g - x f) * ((x h - x f) * ((x h - x g) * (x f + x g + x h)))) := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  obtain ⟨a, a0, ax, ay, az⟩ := curve_form x f hf
  obtain ⟨b, b0, bx, by', bz⟩ := curve_form x g hg
  obtain ⟨c, c0, cx, cy, cz⟩ := curve_form x h hh
  refine ⟨a * (b * c), ne a0 (ne b0 c0), ?_⟩
  unfold det
  rw [ax, ay, az, bx, by', bz, cx, cy, cz]
  ring

/-- The faces can be numbered without repetition. -/
theorem numbering (L : List Face) : ∃ N : Face → Nat, ∀ a ∈ L, ∀ b ∈ L, N a = N b → a = b := by
  induction L with
  | nil => exact ⟨fun _ => 0, fun _ h => absurd h (List.not_mem_nil _)⟩
  | cons x L ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨fun a => if a = x then 0 else N a + 1, fun a ha b hb e => ?_⟩
    rcases Classical.em (a = x) with g | g <;> rcases Classical.em (b = x) with k | k
    · rw [g, k]
    · simp only [g, k, if_true, if_false] at e
      exact absurd e (by omega)
    · simp only [g, k, if_true, if_false] at e
      exact absurd e (by omega)
    · simp only [g, k, if_false] at e
      exact h a ((List.mem_cons.mp ha).resolve_left g) b ((List.mem_cons.mp hb).resolve_left k) (by omega)

theorem nat_inj {m n : Nat} (h : (nat m : R) = nat n) : m = n := by
  have up : ∀ a b : Nat, a < b → (nat a : R) < nat b := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have e : (nat (a + k + 1) : R) = nat a + nat (k + 1) := by rw [Nat.add_assoc, nat_add]
    rw [e]
    have := nat_pos (R := R) k
    lin
  rcases Nat.lt_trichotomy m n with g | g | g
  · exact absurd h (ne_of_lt (up _ _ g))
  · exact g
  · exact absurd h.symm (ne_of_lt (up _ _ g))

/-- All numbers positive: no three directions are dependent and no two are parallel. -/
theorem plain_curve (K : Complex) : ∃ p : Face → Vec R, Slice K p ∧
    (∀ a ∈ K.faces, ∀ b ∈ K.faces, a ≠ b → (p a).x * (p b).y - (p a).y * (p b).x ≠ 0) ∧
    ∀ a ∈ K.faces, ∀ b ∈ K.faces, ∀ c ∈ K.faces, a ≠ b → a ≠ c → b ≠ c → det (p a) (p b) (p c) ≠ 0 := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  obtain ⟨N, hN⟩ := numbering K.faces
  let x : Face → R := fun f => nat (N f + 1)
  have x0 : ∀ f, 0 < x f := fun f => nat_pos _
  have xi : ∀ a ∈ K.faces, ∀ b ∈ K.faces, a ≠ b → x b - x a ≠ 0 := by
    intro a ha b hb h e
    have : (nat (N a + 1) : R) = nat (N b + 1) := by
      have e : (nat (N b + 1) : R) - nat (N a + 1) = 0 := e
      lin
    exact h (hN a ha b hb (by have := nat_inj this; omega))
  refine ⟨curve x, curve_slice K x, ?_, ?_⟩
  · intro a ha b hb h
    obtain ⟨c, c0, cx, cy, _⟩ := curve_form x a (ne_of_pos (x0 a))
    obtain ⟨e, e0, ex, ey, _⟩ := curve_form x b (ne_of_pos (x0 b))
    rw [cx, cy, ex, ey, show c * (e * x b) - c * x a * e = c * (e * (x b - x a)) by ring]
    exact ne c0 (ne e0 (xi a ha b hb h))
  · intro a ha b hb c hc h1 h2 h3
    obtain ⟨k, k0, e⟩ := curve_det x (ne_of_pos (x0 a)) (ne_of_pos (x0 b)) (ne_of_pos (x0 c))
    rw [e]
    refine ne k0 (ne (xi a ha b hb h1) (ne (xi a ha c hc h2) (ne (xi b hb c hc h3) (ne_of_pos ?_))))
    lin [x0 a, x0 b, x0 c]

/-- One chosen triple can be made dependent while all other triples stay independent. -/
theorem bent_curve (K : Complex) {v a b : Face} (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b) :
    ∃ p : Face → Vec R, Slice K p ∧ det (p v) (p a) (p b) = 0 ∧
    ∀ f ∈ K.faces, ∀ g ∈ K.faces, ∀ h ∈ K.faces, f ≠ g → f ≠ h → g ≠ h →
      (¬ (f = v ∨ f = a ∨ f = b) ∨ ¬ (g = v ∨ g = a ∨ g = b) ∨ ¬ (h = v ∨ h = a ∨ h = b)) →
      det (p f) (p g) (p h) ≠ 0 := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  have o := one_pos (R := R)
  obtain ⟨N, hN⟩ := numbering K.faces
  let x : Face → R := fun f => if f = v then 1 else if f = a then 2 else if f = b then -3
    else nat (N f) + 4
  have xv : x v = 1 := if_pos rfl
  have xa : x a = 2 := (if_neg (Ne.symm va)).trans (if_pos rfl)
  have xb : x b = -3 := (if_neg (Ne.symm vb)).trans ((if_neg (Ne.symm ab)).trans (if_pos rfl))
  have xo : ∀ f, ¬ (f = v ∨ f = a ∨ f = b) → x f = nat (N f) + 4 := fun f h =>
    (if_neg fun e => h (.inl e)).trans ((if_neg fun e => h (.inr (.inl e))).trans
      (if_neg fun e => h (.inr (.inr e))))
  have xo4 : ∀ f, ¬ (f = v ∨ f = a ∨ f = b) → 4 ≤ x f := fun f h => by
    rw [xo f h]
    lin [nat_nonneg (R := R) (N f)]
  have xnb : ∀ f, f ≠ b → 1 ≤ x f := by
    intro f h
    rcases Classical.em (f = v ∨ f = a ∨ f = b) with (e | e | e) | e
    · rw [e, xv]; exact le_refl _
    · rw [e, xa]; lin
    · exact absurd e h
    · lin [xo4 f e]
  have xall : ∀ f, -3 ≤ x f := by
    intro f
    rcases Classical.em (f = b) with e | e
    · rw [e, xb]; exact le_refl _
    · lin [xnb f e]
  have x0 : ∀ f, x f ≠ 0 := by
    intro f
    rcases Classical.em (f = b) with e | e
    · rw [e, xb]; intro k; lin
    · intro k; lin [xnb f e]
  have xi : ∀ f ∈ K.faces, ∀ g ∈ K.faces, f ≠ g → x g - x f ≠ 0 := by
    intro f hf g hg h e
    rcases Classical.em (f = v ∨ f = a ∨ f = b) with k | k <;>
      rcases Classical.em (g = v ∨ g = a ∨ g = b) with l | l
    · rcases k with rfl | rfl | rfl <;> rcases l with rfl | rfl | rfl <;>
        first
        | exact absurd rfl h
        | (rw [xv, xa] at e; lin)
        | (rw [xv, xb] at e; lin)
        | (rw [xa, xb] at e; lin)
    · have := xo4 g l
      rcases k with rfl | rfl | rfl
      · rw [xv] at e; lin
      · rw [xa] at e; lin
      · rw [xb] at e; lin
    · have := xo4 f k
      rcases l with rfl | rfl | rfl
      · rw [xv] at e; lin
      · rw [xa] at e; lin
      · rw [xb] at e; lin
    · rw [xo f k, xo g l] at e
      exact h (hN f hf g hg (nat_inj (R := R) (by lin)))
  refine ⟨curve x, curve_slice K x, ?_, ?_⟩
  · obtain ⟨k, _, e⟩ := curve_det x (x0 v) (x0 a) (x0 b)
    rw [e, xv, xa, xb]
    ring
  · intro f hf g hg h hh fg fh gh out
    obtain ⟨k, k0, e⟩ := curve_det x (x0 f) (x0 g) (x0 h)
    rw [e]
    refine ne k0 (ne (xi f hf g hg fg) (ne (xi f hf h hh fh) (ne (xi g hg h hh gh) (ne_of_pos ?_))))
    have duo : ∀ s t : Face, s ≠ t → -2 ≤ x s + x t := by
      intro s t st
      rcases Classical.em (s = b) with e | e
      · have := xnb t fun k => st (by rw [e, k])
        lin [xall s]
      · lin [xnb s e, xall t]
    rcases out with k | k | k
    · lin [xo4 f k, duo g h gh]
    · lin [xo4 g k, duo f h fh]
    · lin [xo4 h k, duo f g fg]

end Directions

section Existence
variable {K : Complex}

theorem clash_ratio {u : Face → Vec R} {p : Pair} {ρ : Rec R} (c : Clash K u p ρ) :
    ρ.s * det (u ρ.v) (u ρ.a) (u ρ.b) = (1 - ρ.s) * det (u ρ.w) (u ρ.a) (u ρ.b) ∧
    ρ.r * det (u ρ.a) (u ρ.v) (u ρ.w) = (1 - ρ.r) * det (u ρ.b) (u ρ.v) (u ρ.w) := by
  have ex := congrArg Vec.x c.eq
  have ey := congrArg Vec.y c.eq
  have ez := congrArg Vec.z c.eq
  simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
  generalize u ρ.v = v at *
  generalize u ρ.w = w at *
  generalize u ρ.a = a at *
  generalize u ρ.b = b at *
  constructor
  · unfold det
    lin [mulEQ ex (a.y * b.z - a.z * b.y), mulEQ ey (a.x * b.z - a.z * b.x),
      mulEQ ez (a.x * b.y - a.y * b.x)]
  · refine mul_cancel (ne_of_pos c.m0) ?_
    unfold det
    lin [mulEQ ex (v.y * w.z - v.z * w.y), mulEQ ey (v.x * w.z - v.z * w.x),
      mulEQ ez (v.x * w.y - v.y * w.x)]

theorem mild2 {a b : Face} (ha : a ∈ K.faces) (hb : b ∈ K.faces) (h : a ≠ b) :
    Mild (R := R) K fun u => (u a).x * (u b).y - (u a).y * (u b).x := by
  obtain ⟨p, s, h2, _⟩ := plain_curve (R := R) K
  exact ⟨((Poly.px a).mul (Poly.py b)).sub ((Poly.py a).mul (Poly.px b)), p, s, h2 a ha b hb h⟩

theorem mild3 {a b c : Face} (ha : a ∈ K.faces) (hb : b ∈ K.faces) (hc : c ∈ K.faces)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Mild (R := R) K fun u => det (u a) (u b) (u c) := by
  obtain ⟨p, s, _, h⟩ := plain_curve (R := R) K
  exact ⟨Poly.det a b c, p, s, h a ha b hb c hc h1 h2 h3⟩

/-- The demand that a share of a wrong pair differs from a share of a right pair. -/
def apartD (v w a b v' w' a' b' : Face) (u : Face → Vec R) : R :=
  det (u v) (u a) (u b) * det (u b') (u v') (u w') - det (u w) (u a) (u b) * det (u a') (u v') (u w')

theorem ne_mul {a b : R} (h : a ≠ 0) (g : b ≠ 0) : a * b ≠ 0 := fun k => (mul_eq_zero k).elim h g

theorem mild_apart {i j : Nat} (ij : i ≠ j) {v w a b v' w' a' b' : Face}
    (kv : Kind K i v) (kw : Kind K j w) (ka : Kind K i a) (kb : Kind K j b)
    (kv' : Kind K i v') (kw' : Kind K j w') (ka' : Kind K i a') (kb' : Kind K j b')
    (va : v ≠ a) (wb : w ≠ b) (va' : v' ≠ a') (wb' : w' ≠ b') (bad : ¬ v ⊆ w) (good : a' ⊆ b') :
    Mild (R := R) K (apartD v w a b v' w' a' b') := by
  have ne {f g : Face} (hf : Kind K i f) (hg : Kind K j g) : f ≠ g := kind_ne hf hg ij
  have en {f g : Face} (hf : Kind K j f) (hg : Kind K i g) : f ≠ g := kind_ne hf hg (Ne.symm ij)
  refine ⟨((Poly.det _ _ _).mul (Poly.det _ _ _)).sub ((Poly.det _ _ _).mul (Poly.det _ _ _)), ?_⟩
  rcases Classical.em ((a' = v ∨ a' = a ∨ a' = b) ∧ (v' = v ∨ v' = a ∨ v' = b) ∧
    (w' = v ∨ w' = a ∨ w' = b)) with ⟨h1, _, h3⟩ | out
  · -- the same three faces: bend the other triple
    have g1 : a' = v ∨ a' = a := h1.imp id fun h => h.resolve_right (ne ka' kb)
    have g3 : w' = b := (h3.resolve_left (en kw' kv)).resolve_left (en kw' ka)
    subst g3
    obtain ⟨p, s, z, h⟩ := bent_curve (R := R) K (en kw ka) wb (ne ka kb)
    refine ⟨p, s, ?_⟩
    have V := h v kv.1 a ka.1 w' kb.1 va (ne kv kb) (ne ka kb)
      (.inl fun o => o.elim (ne kv kw) fun o => o.elim va (ne kv kb))
    have B := h b' kb'.1 v' kv'.1 w' kb.1 (en kb' kv') (Ne.symm wb') (ne kv' kb) (by
      rcases Classical.em (b' = w) with e | e
      · refine .inr (.inl fun o => ?_)
        have v'a : v' = a := (o.resolve_left (ne kv' kw)).resolve_right (ne kv' kb)
        have a'v : a' = v := g1.resolve_right fun k => va' (by rw [v'a, k])
        exact bad (by rw [← a'v, ← e]; exact good)
      · exact .inl fun o => o.elim e fun o => o.elim (en kb' ka) (Ne.symm wb'))
    unfold apartD
    rw [z, zero_mul]
    intro k
    exact ne_mul V B (by lin)
  · obtain ⟨p, s, z, h⟩ := bent_curve (R := R) K va (ne kv kb) (ne ka kb)
    refine ⟨p, s, ?_⟩
    have W := h w kw.1 a ka.1 b kb.1 (en kw ka) wb (ne ka kb)
      (.inl fun o => o.elim (en kw kv) fun o => o.elim (en kw ka) wb)
    have A := h a' ka'.1 v' kv'.1 w' kw'.1 (Ne.symm va') (ne ka' kw') (ne kv' kw') (by
      refine Classical.byContradiction fun k => out ⟨?_, ?_, ?_⟩
      · exact Classical.byContradiction fun o => k (.inl o)
      · exact Classical.byContradiction fun o => k (.inr (.inl o))
      · exact Classical.byContradiction fun o => k (.inr (.inr o)))
    unfold apartD
    rw [z, zero_mul]
    intro k
    exact ne_mul W A (by lin)

/-- The demand that three lines of the three pairs do not meet. -/
def freeD (v w a b v' w' a' b' v'' w'' a'' b'' : Face) (u : Face → Vec R) : R :=
  det (u v) (u a) (u b) * (det (u w') (u a') (u b') * det (u a'') (u v'') (u w'')) -
    det (u b'') (u v'') (u w'') * (det (u w) (u a) (u b) * det (u v') (u a') (u b'))

theorem mild_free {v w a b v' w' a' b' v'' w'' a'' b'' : Face}
    (kv : Kind K 1 v) (kw : Kind K 2 w) (ka : Kind K 1 a) (kb : Kind K 2 b)
    (kv' : Kind K 1 v') (ka' : Kind K 1 a') (kb' : Kind K 3 b')
    (kv'' : Kind K 2 v'') (kw'' : Kind K 3 w'') (kb'' : Kind K 3 b'')
    (va : v ≠ a) (wb : w ≠ b) (va' : v' ≠ a') (wb'' : w'' ≠ b'') :
    Mild (R := R) K (freeD v w a b v' w' a' b' v'' w'' a'' b'') := by
  have ne {i j : Nat} {f g : Face} (hf : Kind K i f) (hg : Kind K j g) (h : i ≠ j := by decide) :
    f ≠ g := kind_ne hf hg h
  refine ⟨((Poly.det _ _ _).mul ((Poly.det _ _ _).mul (Poly.det _ _ _))).sub
    ((Poly.det _ _ _).mul ((Poly.det _ _ _).mul (Poly.det _ _ _))), ?_⟩
  obtain ⟨p, s, z, h⟩ := bent_curve (R := R) K va (ne kv kb) (ne ka kb)
  refine ⟨p, s, ?_⟩
  have W := h w kw.1 a ka.1 b kb.1 (ne kw ka) wb (ne ka kb)
    (.inl fun o => o.elim (ne kw kv) fun o => o.elim (ne kw ka) wb)
  have V' := h v' kv'.1 a' ka'.1 b' kb'.1 va' (ne kv' kb') (ne ka' kb')
    (.inr (.inr fun o => o.elim (ne kb' kv) fun o => o.elim (ne kb' ka) (ne kb' kb)))
  have B := h b'' kb''.1 v'' kv''.1 w'' kw''.1 (ne kb'' kv'') (Ne.symm wb'') (ne kv'' kw'')
    (.inl fun o => o.elim (ne kb'' kv) fun o => o.elim (ne kb'' ka) (ne kb'' kb))
  unfold freeD
  rw [z, zero_mul]
  intro k
  exact ne_mul B (ne_mul W V') (by lin)

open Classical in
theorem collect {I : Type} (Q : List I) (f : I → (Face → Vec R) → R) :
    ∃ L : List ((Face → Vec R) → R), (∀ g ∈ L, Mild K g) ∧ ∀ i ∈ Q, Mild K (f i) → f i ∈ L :=
  ⟨(Q.map f).filter fun g => decide (Mild K g), fun g h => by
    rw [List.mem_filter, decide_eq_true_eq] at h
    exact h.2, fun i hi m => by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_map.mpr ⟨i, hi, rfl⟩, m⟩⟩

/-- **Generic directions exist** for every complex, with all coordinates positive and at most one. -/
theorem exists_generic (K : Complex) : ∃ u : Face → Vec R, Box K u ∧ Generic K u := by
  have he := half_eq (R := R)
  have h0 := rec_pos (two_pos (R := R))
  have h1 : (half : R) < 1 := by
    show rec' 2 < (1 : R)
    have he : (2 : R) * rec' 2 = 1 := he
    lin
  let F2 := prod K.faces K.faces
  let F4 := prod F2 F2
  obtain ⟨L2, m2, i2⟩ := collect (R := R) (K := K) F2 fun q u =>
    (u q.1).x * (u q.2).y - (u q.1).y * (u q.2).x
  obtain ⟨L3, m3, i3⟩ := collect (R := R) (K := K) (prod K.faces F2) fun q u =>
    det (u q.1) (u q.2.1) (u q.2.2)
  obtain ⟨L8, m8, i8⟩ := collect (R := R) (K := K) (prod F4 F4) fun q =>
    apartD q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2
  obtain ⟨L12, m12, i12⟩ := collect (R := R) (K := K) (prod F4 (prod F4 F4)) fun q =>
    freeD q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1.1 q.2.1.1.2 q.2.1.2.1 q.2.1.2.2
      q.2.2.1.1 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2
  let u0 : Face → Vec R := fun f => ⟨if f.length = 1 then 1 else half,
    if f.length = 2 then 1 else half, if f.length = 3 then 1 else half⟩
  have u0s : Slice K u0 := ⟨fun f k => if_pos k.2, fun f k => if_pos k.2, fun f k => if_pos k.2⟩
  have u0b : Box K u0 := by
    intro f _
    have pos : ∀ n : Nat, (0 : R) < if f.length = n then 1 else half := by
      intro n
      split
      · exact one_pos
      · exact h0
    refine ⟨⟨pos 1, pos 2, pos 3⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · show (if f.length = 1 then (1 : R) else half) < 1
      rw [if_neg h]; exact h1
    · show (if f.length = 2 then (1 : R) else half) < 1
      rw [if_neg h]; exact h1
    · show (if f.length = 3 then (1 : R) else half) < 1
      rw [if_neg h]; exact h1
  obtain ⟨u, us, ub, hu⟩ := together u0s u0b (L2 ++ L3 ++ L8 ++ L12) (by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact m2 g hg
        · exact m3 g hg
      · exact m8 g hg
    · exact m12 g hg)
  have ind3 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, ∀ c ∈ K.faces, a ≠ b → a ≠ c → b ≠ c →
      det (u a) (u b) (u c) ≠ 0 := by
    intro a ha b hb c hc h1 h2 h3
    exact hu _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (i3 (a, (b, c)) (mem_prod ha (mem_prod hb hc)) (mild3 ha hb hc h1 h2 h3)))))
  have ind2 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, a ≠ b → ∀ x y : R, x * u a = y * u b → x = 0 ∧ y = 0 := by
    intro a ha b hb h x y e
    have k := hu _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (i2 (a, b) (mem_prod ha hb) (mild2 ha hb h)))))
    have ex := congrArg Vec.x e
    have ey := congrArg Vec.y e
    simp only [mul_x, mul_y] at ex ey k
    constructor
    · refine (mul_eq_zero (a := (u a).x * (u b).y - (u a).y * (u b).x) ?_).resolve_left k
      lin [mulEQ ex (u b).y, mulEQ ey (u b).x]
    · refine (mul_eq_zero (a := (u a).x * (u b).y - (u a).y * (u b).x) ?_).resolve_left k
      lin [mulEQ ex (u a).y, mulEQ ey (u a).x]
  have diff {p : Pair} {ρ : Rec R} (c : Clash K u p ρ) := clash_ne ind3 c
  refine ⟨u, ub, us.1, us.2.1, us.2.2, ind2, ind3, ?_, ?_⟩
  · intro p ρ ρ' c c' e
    have k := hu _ (List.mem_append_left _ (List.mem_append_right _ (i8
      (((ρ.v, ρ.w), (ρ.a, ρ.b)), ((ρ'.v, ρ'.w), (ρ'.a, ρ'.b)))
      (mem_prod (mem_prod (mem_prod c.kv.1 c.kw.1) (mem_prod c.ka.1 c.kb.1))
        (mem_prod (mem_prod c'.kv.1 c'.kw.1) (mem_prod c'.ka.1 c'.kb.1)))
      (mild_apart (lo_ne_hi p) c.kv c.kw c.ka c.kb c'.kv c'.kw c'.ka c'.kb (diff c).1 (diff c).2
        (diff c').1 (diff c').2 c.bad c'.good))))
    apply k
    have a := (clash_ratio c).1
    have b := (clash_ratio c').2
    rw [← e] at b
    show apartD ρ.v ρ.w ρ.a ρ.b ρ'.v ρ'.w ρ'.a ρ'.b u = 0
    unfold apartD
    refine (mul_eq_zero (a := ρ.s) ?_).resolve_left (ne_of_pos c.s0)
    lin [mulEQ a (det (u ρ'.b) (u ρ'.v) (u ρ'.w)), mulEQ b (det (u ρ.w) (u ρ.a) (u ρ.b))]
  · intro ρ ρ' ρ'' c c' c'' e
    have k := hu _ (List.mem_append_right _ (i12
      (((ρ.v, ρ.w), (ρ.a, ρ.b)), (((ρ'.v, ρ'.w), (ρ'.a, ρ'.b)), ((ρ''.v, ρ''.w), (ρ''.a, ρ''.b))))
      (mem_prod (mem_prod (mem_prod c.kv.1 c.kw.1) (mem_prod c.ka.1 c.kb.1))
        (mem_prod (mem_prod (mem_prod c'.kv.1 c'.kw.1) (mem_prod c'.ka.1 c'.kb.1))
          (mem_prod (mem_prod c''.kv.1 c''.kw.1) (mem_prod c''.ka.1 c''.kb.1))))
      (mild_free c.kv c.kw c.ka c.kb c'.kv c'.ka c'.kb c''.kv c''.kw c''.kb (diff c).1 (diff c).2
        (diff c').1 (diff c'').2)))
    apply k
    have a := (clash_ratio c).1
    have b := (clash_ratio c').1
    have g := (clash_ratio c'').2
    show freeD ρ.v ρ.w ρ.a ρ.b ρ'.v ρ'.w ρ'.a ρ'.b ρ''.v ρ''.w ρ''.a ρ''.b u = 0
    unfold freeD
    generalize det (u ρ.v) (u ρ.a) (u ρ.b) = V at *
    generalize det (u ρ.w) (u ρ.a) (u ρ.b) = W at *
    generalize det (u ρ'.v) (u ρ'.a) (u ρ'.b) = V' at *
    generalize det (u ρ'.w) (u ρ'.a) (u ρ'.b) = W' at *
    generalize det (u ρ''.a) (u ρ''.v) (u ρ''.w) = A at *
    generalize det (u ρ''.b) (u ρ''.v) (u ρ''.w) = B at *
    refine (mul_eq_zero (a := ρ.s * (1 - ρ'.s) * ρ''.r) ?_).resolve_left
      (ne_mul (ne_mul (ne_of_pos c.s0) (ne_of_pos (pos_sub c'.s1))) (ne_of_pos c''.r0))
    have step1 : ρ.s * V * ((1 - ρ'.s) * W') * (ρ''.r * A) =
        (1 - ρ.s) * W * (ρ'.s * V') * ((1 - ρ''.r) * B) := by rw [a, ← b, g]
    have step2 := mulEQ e (W * (V' * B))
    lin

/-- **The mechanism exists.** Every complex has directions in the unit cube and sizes that fit. -/
theorem exists_mechanism (K : Complex) : ∃ d : Design R, Box K d.u ∧ Fits K d := by
  obtain ⟨u, b, g⟩ := exists_generic (R := R) K
  obtain ⟨d, rfl, f⟩ := exists_sizes g
  exact ⟨d, b, f⟩

end Existence

/-! ## The copy of the complex and the way the arms are attached -/

section Shape
variable {K : Complex} {d : Design R}

/-- Two labelled points are the same point if they agree in the masses and in the faces of all
positive masses. -/
def Same (q q' : Pt R) : Prop :=
  q.m = q'.m ∧ (0 < q.m.x → q.a = q'.a) ∧ (0 < q.m.y → q.b = q'.b) ∧ (0 < q.m.z → q.c = q'.c)

theorem Same.symm {q q' : Pt R} (h : Same q q') : Same q' q := by
  obtain ⟨e, a, b, c⟩ := h
  exact ⟨e.symm, fun k => (a (e ▸ k)).symm, fun k => (b (e ▸ k)).symm, fun k => (c (e ▸ k)).symm⟩

theorem Same.trans {q q' q'' : Pt R} (h : Same q q') (g : Same q' q'') : Same q q'' := by
  obtain ⟨e, a, b, c⟩ := h
  obtain ⟨e', a', b', c'⟩ := g
  exact ⟨e.trans e', fun k => (a k).trans (a' (e ▸ k)), fun k => (b k).trans (b' (e ▸ k)),
    fun k => (c k).trans (c' (e ▸ k))⟩

theorem place_same {q q' : Pt R} (hs : Simplex q.m) (h : Same q q') : place d q = place d q' := by
  obtain ⟨e, a, b, c⟩ := h
  have same : ∀ (s : R) (f g : Face), 0 ≤ s → (0 < s → f = g) →
      rec' (d.height q'.m) * s * d.u f = rec' (d.height q'.m) * s * d.u g := by
    intro s f g h0 h
    rcases eq_or_pos h0 with k | k
    · rw [k, mul_zero]
      ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
    · rw [h k]
  unfold place pose
  rw [← e]
  simp only [mul_x, mul_y, mul_z]
  rw [e] at hs a b c ⊢
  rw [same _ _ _ hs.1 a, same _ _ _ hs.2.1 b, same _ _ _ hs.2.2.1 c]

/-- Different labelled points give different poses. -/
theorem place_inj (F : Fits K d) {q q' : Pt R} (hs : Simplex q.m) (hlab : Labels K q.m q.a q.b q.c)
    (hs' : Simplex q'.m) (lab' : Labels K q'.m q'.a q'.b q'.c) (h : place d q = place d q') :
    Same q q' := by
  have k0 := rec_pos (height_pos F hs)
  have k0' := rec_pos (height_pos F hs')
  have h1 := congrArg Pose.U1 h
  have h2 := congrArg Pose.U2 h
  have h3 := congrArg Pose.U3 h
  have hc := congrArg Pose.C h
  simp only [place, pose] at h1 h2 h3 hc
  generalize rec' (d.height q.m) = k at *
  generalize rec' (d.height q'.m) = k' at *
  have cx := congrArg Vec.x hc
  have cy := congrArg Vec.y hc
  have cz := congrArg Vec.z hc
  simp only [mul_x, mul_y, mul_z] at cx cy cz h1 h2 h3
  have kk : k = k' := by lin [mulEQ hs.2.2.2 k, mulEQ hs'.2.2.2 k']
  subst kk
  have ex := mul_cancel (ne_of_pos k0) cx
  have ey := mul_cancel (ne_of_pos k0) cy
  have ez := mul_cancel (ne_of_pos k0) cz
  have lab : ∀ (i : Nat) (s s' : R) (f f' : Face), s = s' → (0 < s → Kind K i f) →
      (0 < s' → Kind K i f') → k * s * d.u f = k * s' * d.u f' → 0 < s → f = f' := by
    intro i s s' f f' e hf hf' eq h0
    refine Classical.byContradiction fun ne => ?_
    have := F.gen.ind2 f (hf h0).1 f' (hf' (e ▸ h0)).1 ne (k * s) (k * s') eq
    exact ne_of_pos (mul_pos k0 h0) this.1
  refine ⟨?_, lab 1 _ _ _ _ ex hlab.1 lab'.1 h1,
    lab 2 _ _ _ _ ey hlab.2.1 lab'.2.1 h2,
    lab 3 _ _ _ _ ez hlab.2.2 lab'.2.2 h3⟩
  ext
  · exact ex
  · exact ey
  · exact ez

/-- The corner of the subdivision that belongs to a face. -/
def corner (f : Face) : Pt R :=
  ⟨⟨if f.length = 1 then 1 else 0, if f.length = 2 then 1 else 0, if f.length = 3 then 1 else 0⟩, f, f, f⟩

theorem corner_cases {f : Face} (hf : f ∈ K.faces) :
    (Kind K 1 f ∧ (corner (R := R) f).m = ⟨1, 0, 0⟩) ∨ (Kind K 2 f ∧ (corner (R := R) f).m = ⟨0, 1, 0⟩) ∨
    (Kind K 3 f ∧ (corner (R := R) f).m = ⟨0, 0, 1⟩) := by
  have s := K.size f hf
  have : f.length = 1 ∨ f.length = 2 ∨ f.length = 3 := by omega
  unfold corner
  rcases this with e | e | e <;> simp only [e]
  · exact .inl ⟨⟨hf, e⟩, rfl⟩
  · exact .inr (.inl ⟨⟨hf, e⟩, rfl⟩)
  · exact .inr (.inr ⟨⟨hf, e⟩, rfl⟩)

theorem corner_in {f : Face} (hf : f ∈ K.faces) : InComplex K (corner (R := R) f) := by
  have o := one_pos (R := R)
  have l := le_refl (0 : R)
  refine ⟨?_, ?_, fun _ _ => List.Subset.refl f, fun _ _ => List.Subset.refl f,
    fun _ _ => List.Subset.refl f⟩
  · rcases corner_cases (R := R) hf with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact ⟨le_of_lt o, l, l, by show (1:R) + 0 + 0 = 1; ring⟩
    · exact ⟨l, le_of_lt o, l, by show (0:R) + 1 + 0 = 1; ring⟩
    · exact ⟨l, l, le_of_lt o, by show (0:R) + 0 + 1 = 1; ring⟩
  · rcases corner_cases (R := R) hf with ⟨k, e⟩ | ⟨k, e⟩ | ⟨k, e⟩ <;> rw [e]
    · exact ⟨fun _ => k, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun _ => k, fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => k⟩

theorem spur_base {S : Spur R} (h : S.Ok K d) : S.base ∈ K.faces := by
  cases S with
  | top ρ f => exact h.2.1.1
  | foot ρ f => exact h.2.1.1

/-- An arm starts at the corner of its base. -/
theorem spur_start {S : Spur R} (h : S.Ok K d) : Same (S.point 0) (corner S.base) := by
  cases S with
  | top ρ f =>
    have e : (corner (R := R) f).m = ⟨0, 0, 1⟩ := by
      unfold corner
      simp only [h.2.1.2]
      rfl
    have e' : (Spur.point (.top ρ f) 0 : Pt R).m = ⟨0, 0, 1⟩ := by
      show (⟨ρ.s * 0, (1 - ρ.s) * 0, 1 - 0⟩ : Vec R) = _
      ext <;> simp only <;> ring
    refine ⟨e'.trans e.symm, ?_, ?_, fun _ => rfl⟩ <;> rw [e'] <;> exact fun h => absurd h (lt_irrefl _)
  | foot ρ f =>
    have e : (corner (R := R) f).m = ⟨1, 0, 0⟩ := by
      unfold corner
      simp only [h.2.1.2]
      rfl
    have e' : (Spur.point (.foot ρ f) 0 : Pt R).m = ⟨1, 0, 0⟩ := by
      show (⟨1 - 0, ρ.s * 0, (1 - ρ.s) * 0⟩ : Vec R) = _
      ext <;> simp only <;> ring
    refine ⟨e'.trans e.symm, fun _ => rfl, ?_, ?_⟩ <;> rw [e'] <;> exact fun h => absurd h (lt_irrefl _)

/-- Beyond its start an arm has three positive masses. -/
theorem spur_inner (F : Fits K d) {S : Spur R} (h : S.Ok K d) {x : R} (x0 : 0 < x)
    (x1 : x ≤ S.len d) : 0 < (S.point x).m.x ∧ 0 < (S.point x).m.y ∧ 0 < (S.point x).m.z := by
  have l := (spur_len F h).2
  have z : 0 < 1 - x := by lin
  cases S with
  | top ρ f => exact ⟨mul_pos h.1.s0 x0, mul_pos (pos_sub h.1.s1) x0, z⟩
  | foot ρ f => exact ⟨z, mul_pos h.1.s0 x0, mul_pos (pos_sub h.1.s1) x0⟩

/-- Beyond its start an arm never meets the complex. -/
theorem spur_off (F : Fits K d) {S : Spur R} (h : S.Ok K d) {x : R} (x0 : 0 < x)
    (x1 : x ≤ S.len d) {q : Pt R} (hq : InComplex K q) : place d q ≠ place d (S.point x) := by
  intro e
  have l := (spur_len F h).2
  have s := spur_simplex h (le_of_lt x0) (show x ≤ 1 by lin)
  have p := spur_inner F h x0 x1
  obtain ⟨em, ea, eb, ec⟩ := place_inj F s.1 s.2 hq.1 hq.2.1 e.symm
  rw [em] at p ea eb ec
  have ea := ea p.1
  have eb := eb p.2.1
  have ec := ec p.2.2
  cases S with
  | top ρ f =>
    apply h.1.bad
    have := hq.2.2.1 p.1 p.2.1
    rw [← ea, ← eb] at this
    exact this
  | foot ρ f =>
    apply h.1.bad
    have := hq.2.2.2.2 p.2.1 p.2.2
    rw [← eb, ← ec] at this
    exact this

/-- Two arms that meet beyond the start of one of them run along the same line from the same
corner. The shorter one is then a part of the longer one. -/
theorem spur_meet (F : Fits K d) {S S' : Spur R} (h : S.Ok K d) (h' : S'.Ok K d) {x x' : R}
    (x0 : 0 < x) (x1 : x ≤ S.len d) (x0' : 0 ≤ x') (x1' : x' ≤ S'.len d)
    (e : place d (S.point x) = place d (S'.point x')) :
    x = x' ∧ S.base = S'.base ∧ S.point = S'.point := by
  have l := (spur_len F h).2
  have l' := (spur_len F h').2
  have s := spur_simplex h (le_of_lt x0) (show x ≤ 1 by lin)
  have s' := spur_simplex h' x0' (show x' ≤ 1 by lin)
  have p := spur_inner F h x0 x1
  obtain ⟨em, ea, eb, ec⟩ := place_inj F s.1 s.2 s'.1 s'.2 e
  have ea := ea p.1
  have eb := eb p.2.1
  have ec := ec p.2.2
  have ex := congrArg Vec.x em
  have ey := congrArg Vec.y em
  have ez := congrArg Vec.z em
  cases S with
  | top ρ f =>
    cases S' with
    | top ρ' f' =>
      have ex : ρ.s * x = ρ'.s * x' := ex
      have ey : (1 - ρ.s) * x = (1 - ρ'.s) * x' := ey
      have xx : x = x' := by lin
      subst xx
      have ss : ρ.s = ρ'.s := by
        have : x * ρ.s = x * ρ'.s := by lin
        exact mul_cancel (ne_of_pos x0) this
      have ea : ρ.v = ρ'.v := ea
      have eb : ρ.w = ρ'.w := eb
      have ec : f = f' := ec
      refine ⟨rfl, ec, ?_⟩
      funext y
      unfold Spur.point
      simp only [ss, ea, eb, ec]
    | foot ρ' f' =>
      have ea : ρ.v = f' := ea
      have eb : ρ.w = ρ'.v := eb
      exact absurd (by rw [ea, eb]; exact h'.2.2.1) h.1.bad
  | foot ρ f =>
    cases S' with
    | top ρ' f' =>
      have eb : ρ.v = ρ'.w := eb
      have ec : ρ.w = f' := ec
      exact absurd (by rw [eb, ec]; exact h'.2.2.2) h.1.bad
    | foot ρ' f' =>
      have ey : ρ.s * x = ρ'.s * x' := ey
      have ez : (1 - ρ.s) * x = (1 - ρ'.s) * x' := ez
      have xx : x = x' := by lin
      subst xx
      have ss : ρ.s = ρ'.s := by
        have : x * ρ.s = x * ρ'.s := by lin
        exact mul_cancel (ne_of_pos x0) this
      have ea : f = f' := ea
      have eb : ρ.v = ρ'.v := eb
      have ec : ρ.w = ρ'.w := ec
      refine ⟨rfl, ea, ?_⟩
      funext y
      unfold Spur.point
      simp only [ss, ea, eb, ec]

/-- **Four movers for every complex.** For every finite simplicial complex of dimension at most two
there are directions in the unit cube, sizes, and a finite list of arms such that

* the poses that pass all tests are the poses of the points of the complex and the points of
  the arms, and nothing else,
* different points of the complex have different poses,
* each arm has a positive length, starts at a corner of the complex and never meets the complex again,
* two arms that meet beyond their start run along the same line from the same corner. -/
theorem four_movers (K : Complex) : ∃ (d : Design R) (L : List (Spur R)), Box K d.u ∧ Fits K d ∧
    (∀ p, Passes K d p ↔ (∃ q, InComplex K q ∧ p = place d q) ∨
      ∃ S ∈ L, ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ p = place d (S.point x)) ∧
    (∀ q q', InComplex K q → InComplex K q' → (place d q = place d q' ↔ Same q q')) ∧
    (∀ S ∈ L, 0 < S.len d ∧ S.base ∈ K.faces ∧ place d (S.point 0) = place d (corner S.base) ∧
      ∀ x, 0 < x → x ≤ S.len d → ∀ q, InComplex K q → place d q ≠ place d (S.point x)) ∧
    (∀ S ∈ L, ∀ S' ∈ L, ∀ x x', 0 < x → x ≤ S.len d → 0 ≤ x' → x' ≤ S'.len d →
      place d (S.point x) = place d (S'.point x') → x = x' ∧ S.base = S'.base ∧ S.point = S'.point) := by
  obtain ⟨d, b, F⟩ := exists_mechanism (R := R) K
  obtain ⟨L, hL⟩ := spur_list F.gen
  refine ⟨d, L, b, F, fun p => ?_, fun q q' h h' => ?_, fun S hS => ?_, fun S hS S' hS' x x' => ?_⟩
  · rw [solution_set F]
    constructor
    · rintro (h | ⟨S, ok, h⟩)
      · exact .inl h
      · exact .inr ⟨S, (hL S).mpr ok, h⟩
    · rintro (h | ⟨S, ok, h⟩)
      · exact .inl h
      · exact .inr ⟨S, (hL S).mp ok, h⟩
  · exact ⟨place_inj F h.1 h.2.1 h'.1 h'.2.1, place_same h.1⟩
  · have ok := (hL S).mp hS
    exact ⟨(spur_len F ok).1, spur_base ok, place_same (spur_simplex ok (le_refl _)
      (le_of_lt one_pos)).1 (spur_start ok), fun x x0 x1 q hq => spur_off F ok x0 x1 hq⟩
  · exact spur_meet F ((hL S).mp hS) ((hL S').mp hS')

end Shape

/-! ## Travel

A play is a polygonal path of poses. Each straight piece consists of poses that pass all tests.
The reading of a pose is the point of the complex that it shows. On an arm this is the corner
where the arm starts. Travel is measured on the reading, as half of the sum of the changes of all
masses. So an edge has length one. -/

section Travel
variable {K : Complex} {d : Design R}

/-- The pose at the share `t` of the straight way from `p` to `q`. -/
def line (p q : Pose R) (t : R) : Pose R :=
  let g := fun a b : Vec R => (⟨(1 - t) * a.x + t * b.x, (1 - t) * a.y + t * b.y, (1 - t) * a.z + t * b.z⟩ : Vec R)
  ⟨g p.U1 q.U1, g p.U2 q.U2, g p.U3 q.U3, g p.C q.C⟩

/-- All four movers go straight from `p` to `q`, at speeds in a fixed ratio, and pass all tests
on the way. -/
def Straight (K : Complex) (d : Design R) (p q : Pose R) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → Passes K d (line p q t)

/-- The pose `p` shows the point `q` of the complex. -/
def Reads (K : Complex) (d : Design R) (p : Pose R) (q : Pt R) : Prop :=
  InComplex K q ∧ (p = place d q ∨
    ∃ S : Spur R, S.Ok K d ∧ ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ p = place d (S.point x) ∧ q = corner S.base)

theorem reads_exists (F : Fits K d) {p : Pose R} (h : Passes K d p) : ∃ q, Reads K d p q := by
  rcases (solution_set F p).mp h with ⟨q, hq, e⟩ | ⟨S, ok, x, x0, x1, e⟩
  · exact ⟨q, hq, .inl e⟩
  · exact ⟨_, corner_in (spur_base ok), .inr ⟨S, ok, x, x0, x1, e, rfl⟩⟩

theorem spur_zero {S : Spur R} (ok : S.Ok K d) : place d (S.point 0) = place d (corner S.base) :=
  place_same (spur_simplex ok (le_refl _) (le_of_lt one_pos)).1 (spur_start ok)

theorem reads_unique (F : Fits K d) {p : Pose R} {q q' : Pt R} (h : Reads K d p q)
    (h' : Reads K d p q') : Same q q' := by
  obtain ⟨hq, h⟩ := h
  obtain ⟨hq', h'⟩ := h'
  have inj := fun e : place d q = place d q' => place_inj F hq.1 hq.2.1 hq'.1 hq'.2.1 e
  rcases h with e | ⟨S, ok, x, x0, x1, e, rfl⟩ <;> rcases h' with e' | ⟨S', ok', x', x0', x1', e', rfl⟩
  · exact inj (e.symm.trans e')
  · rcases eq_or_pos x0' with z | z
    · rw [z, spur_zero ok'] at e'
      exact inj (e.symm.trans e')
    · exact absurd (e.symm.trans e') (spur_off F ok' z x1' hq)
  · rcases eq_or_pos x0 with z | z
    · rw [z, spur_zero ok] at e
      exact inj (e.symm.trans e')
    · exact absurd (e'.symm.trans e) (spur_off F ok z x1 hq')
  · rcases eq_or_pos x0 with z | z
    · rw [z, spur_zero ok] at e
      rcases eq_or_pos x0' with z' | z'
      · rw [z', spur_zero ok'] at e'
        exact inj (e.symm.trans e')
      · exact absurd (e.symm.trans e') (spur_off F ok' z' x1' hq)
    · have b := (spur_meet F ok ok' z x1 x0' x1' (e.symm.trans e')).2.1
      rw [b]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

open Classical in
/-- The point of the complex that a pose shows. -/
noncomputable def reading (K : Complex) (d : Design R) (p : Pose R) : Pt R :=
  if h : ∃ q, Reads K d p q then choose h else ⟨0, [], [], []⟩

theorem reading_spec (F : Fits K d) {p : Pose R} (h : Passes K d p) : Reads K d p (reading K d p) := by
  unfold reading
  rw [dif_pos (reads_exists F h)]
  exact Classical.choose_spec (reads_exists F h)

/-- The distance of two numbers. -/
noncomputable def dist (s t : R) : R := max2 (s - t) (t - s)

/-- The change of the mass on one size. Masses on different faces do not cancel. -/
noncomputable def change (f g : Face) (s t : R) : R := if f = g then dist s t else s + t

/-- Half of the sum of all changes of masses. -/
noncomputable def away (q q' : Pt R) : R := half * (change q.a q'.a q.m.x q'.m.x +
  change q.b q'.b q.m.y q'.m.y + change q.c q'.c q.m.z q'.m.z)

/-- Two points lie in one simplex of the subdivision, with the corners `a, b, c`. -/
def Close (K : Complex) (q q' : Pt R) (a b c : Face) : Prop :=
  (0 < q.m.x → q.a = a) ∧ (0 < q'.m.x → q'.a = a) ∧ (0 < q.m.y → q.b = b) ∧ (0 < q'.m.y → q'.b = b) ∧
  (0 < q.m.z → q.c = c) ∧ (0 < q'.m.z → q'.c = c) ∧
  ((0 < q.m.x ∨ 0 < q'.m.x) → (0 < q.m.y ∨ 0 < q'.m.y) → a ⊆ b) ∧
  ((0 < q.m.x ∨ 0 < q'.m.x) → (0 < q.m.z ∨ 0 < q'.m.z) → a ⊆ c) ∧
  ((0 < q.m.y ∨ 0 < q'.m.y) → (0 < q.m.z ∨ 0 < q'.m.z) → b ⊆ c)

theorem close_same {q q' : Pt R} (h : InComplex K q) (e : Same q q') : Close K q q' q.a q.b q.c := by
  obtain ⟨em, ea, eb, ec⟩ := e
  obtain ⟨_, _, n1, n2, n3⟩ := h
  refine ⟨fun _ => rfl, fun k => (ea (em ▸ k)).symm, fun _ => rfl, fun k => (eb (em ▸ k)).symm,
    fun _ => rfl, fun k => (ec (em ▸ k)).symm, ?_, ?_, ?_⟩
  · rw [← em]
    exact fun h g => n1 (h.elim id id) (g.elim id id)
  · rw [← em]
    exact fun h g => n2 (h.elim id id) (g.elim id id)
  · rw [← em]
    exact fun h g => n3 (h.elim id id) (g.elim id id)

/-- Every pose that passes is a selector pose with strokes on a surface of height one. -/
theorem passes_strokes (F : Fits K d) {p : Pose R} (h : Passes K d p) : ∃ t a b c,
    p = pose d t a b c ∧ 0 ≤ t.x ∧ 0 ≤ t.y ∧ 0 ≤ t.z ∧ Labels K t a b c ∧
    ∃ k : R, 0 < k ∧ Simplex (k * t) ∧ p = place d ⟨k * t, a, b, c⟩ := by
  obtain ⟨q, hs, lab, e⟩ := passes_form F h
  have H := height_pos F hs
  have k0 := rec_pos H
  have hk := mul_rec (ne_of_pos H)
  have pos : ∀ {s : R}, 0 < rec' (d.height q.m) * s → 0 ≤ s → 0 < s := by
    intro s h g
    refine pos_of_ne g fun e => ?_
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  have back : d.height q.m * (rec' (d.height q.m) * q.m) = q.m := by
    ext <;> simp only [mul_x, mul_y, mul_z]
    · lin [mulEQ hk q.m.x]
    · lin [mulEQ hk q.m.y]
    · lin [mulEQ hk q.m.z]
  refine ⟨rec' (d.height q.m) * q.m, q.a, q.b, q.c, e, mul_nonneg (le_of_lt k0) hs.1,
    mul_nonneg (le_of_lt k0) hs.2.1, mul_nonneg (le_of_lt k0) hs.2.2.1,
    ⟨fun h => lab.1 (pos h hs.1), fun h => lab.2.1 (pos h hs.2.1), fun h => lab.2.2 (pos h hs.2.2.1)⟩,
    d.height q.m, H, ?_, ?_⟩
  · rw [back]; exact hs
  · rw [back]; exact e

/-- If two strokes of one selector and their middle are strokes on single faces, then the face is
the same. -/
theorem same_face (F : Fits K d) {i : Nat} {s s' r : R} {f f' g : Face} (h0 : 0 ≤ s) (h0' : 0 ≤ s')
    (r0 : 0 ≤ r) (kf : 0 < s → Kind K i f) (kf' : 0 < s' → Kind K i f') (kg : 0 < r → Kind K i g)
    (hr : 2 * r = s + s')
    (e1 : 2 * (r * (d.u g).x) = s * (d.u f).x + s' * (d.u f').x)
    (e2 : 2 * (r * (d.u g).y) = s * (d.u f).y + s' * (d.u f').y)
    (e3 : 2 * (r * (d.u g).z) = s * (d.u f).z + s' * (d.u f').z) :
    (0 < s → f = g) ∧ (0 < s' → f' = g) := by
  have rp : 0 < s ∨ 0 < s' → 0 < r := by
    rintro (h | h) <;> lin
  have two : ∀ {s s' : R} {f f' : Face}, 0 < s → s' = 0 → (0 < s → Kind K i f) → 2 * r = s + s' →
      2 * (r * (d.u g).x) = s * (d.u f).x + s' * (d.u f').x →
      2 * (r * (d.u g).y) = s * (d.u f).y + s' * (d.u f').y →
      2 * (r * (d.u g).z) = s * (d.u f).z + s' * (d.u f').z → f = g := by
    intro s s' f f' h z kf hr e1 e2 e3
    refine Classical.byContradiction fun ne => ?_
    have hr0 : 0 < r := by lin
    rw [z] at e1 e2 e3
    have := F.gen.ind2 f (kf h).1 g (kg hr0).1 ne s (2 * r) (by
      ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
    exact ne_of_pos h this.1
  rcases eq_or_pos h0 with z | z
  · exact ⟨fun h => absurd z (ne_of_pos h), fun h => two (f' := f) h z kf' (by lin) (by lin) (by lin) (by lin)⟩
  rcases eq_or_pos h0' with z' | z'
  · exact ⟨fun h => two h z' kf hr e1 e2 e3, fun h => absurd z' (ne_of_pos h)⟩
  have hr0 := rp (.inl z)
  have both : ∀ {s s' : R} {f f' : Face}, 0 < s → 0 < s' → (0 < s → Kind K i f) → (0 < s' → Kind K i f') →
      2 * r = s + s' → 2 * (r * (d.u g).x) = s * (d.u f).x + s' * (d.u f').x →
      2 * (r * (d.u g).y) = s * (d.u f).y + s' * (d.u f').y →
      2 * (r * (d.u g).z) = s * (d.u f).z + s' * (d.u f').z → f = g := by
    intro s s' f f' h h' kf kf' hr e1 e2 e3
    refine Classical.byContradiction fun ne => ?_
    rcases Classical.em (f' = g) with k | k
    · subst k
      have := F.gen.ind2 f (kf h).1 f' (kg hr0).1 ne s (2 * r - s') (by
        ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
      exact ne_of_pos h this.1
    · rcases Classical.em (f = f') with l | l
      · subst l
        have := F.gen.ind2 f (kf h).1 g (kg hr0).1 ne (s + s') (2 * r) (by
          ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
        have := this.1
        lin
      · have := det_zero (a := s) (b := s') (c := -(2 * r))
          (F.gen.ind3 f (kf h).1 f' (kf' h').1 g (kg hr0).1 l ne k) (by lin) (by lin) (by lin)
        exact ne_of_pos h this.1
  exact ⟨fun _ => both z z' kf kf' hr e1 e2 e3,
    fun _ => both z' z kf' kf (by lin) (by lin) (by lin) (by lin)⟩

/-- One of finitely many linear functions vanishes everywhere if at every place between zero and
one some function of the list vanishes. -/
theorem linear_zero (L : List (R × R)) (h : ∀ t : R, 0 < t → t < 1 → ∃ q ∈ L, q.1 + t * q.2 = 0) :
    ∃ q ∈ L, q.1 = 0 ∧ q.2 = 0 := by
  have bad : ∀ M : List (R × R), ∃ l : List R, ∀ q ∈ M, ¬ (q.1 = 0 ∧ q.2 = 0) →
      ∀ t, q.1 + t * q.2 = 0 → t ∈ l := by
    intro M
    induction M with
    | nil => exact ⟨[], fun _ h => absurd h (List.not_mem_nil _)⟩
    | cons q M ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨(0 - q.1) * rec' q.2 :: l, fun p hp np t ht => ?_⟩
      rcases List.mem_cons.mp hp with e | e
      · subst e
        rcases Classical.em (p.2 = 0) with z | z
        · rw [z] at ht
          exact absurd ⟨by lin, z⟩ np
        · have k := mul_rec z
          have : t = (0 - p.1) * rec' p.2 := by
            refine mul_cancel z ?_
            lin [mulEQ k p.1]
          rw [← this]
          exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (hl p e np t ht)
  obtain ⟨l, hl⟩ := bad L
  obtain ⟨t, t0, t1, tl⟩ := dodge l (one_pos (R := R))
  obtain ⟨q, hq, e⟩ := h t t0 t1
  exact ⟨q, hq, Classical.byContradiction fun n => tl (hl q hq n t e)⟩

/-- A pose on the line of an arm shows the corner of that arm. `i` tells whether the wrong pair is
vertex and edge or edge and triangle. -/
theorem arm_reads (F : Fits K d) {t : Vec R} {a b c : Face} (h : Passes K d (pose d t a b c))
    (hx : 0 ≤ t.x) (hy : 0 ≤ t.y) (hz : 0 ≤ t.z) (lab : Labels K t a b c) {k : R} (k0 : 0 < k)
    (hk : Simplex (k * t)) (e : pose d t a b c = place d ⟨k * t, a, b, c⟩) :
    (¬ a ⊆ b → (0 < t.x ↔ 0 < t.y) → c ∈ K.faces ∧ Reads K d (pose d t a b c) (corner c)) ∧
    (¬ b ⊆ c → (0 < t.y ↔ 0 < t.z) → a ∈ K.faces ∧ Reads K d (pose d t a b c) (corner a)) := by
  have up : ∀ {s : R}, 0 ≤ s → (0 < k * s ↔ 0 < s) := by
    intro s h
    refine ⟨fun g => pos_of_ne h fun z => ?_, mul_pos k0⟩
    rw [z, mul_zero] at g
    exact lt_irrefl _ g
  have lab' : Labels K (k * t) a b c :=
    ⟨fun h => lab.1 ((up hx).mp h), fun h => lab.2.1 ((up hy).mp h), fun h => lab.2.2 ((up hz).mp h)⟩
  have cls := (classify F (q := ⟨k * t, a, b, c⟩) hk lab').mp (e ▸ h)
  have sum : k * t.x + k * t.y + k * t.z = 1 := hk.2.2.2
  have o := one_pos (R := R)
  constructor
  · intro ab iff
    rcases eq_or_pos hx with x0 | x0
    · have y0 : t.y = 0 := (eq_or_pos hy).resolve_right fun h => absurd x0 (ne_of_pos (iff.mpr h))
      have z1 : k * t.z = 1 := by
        rw [x0, y0] at sum
        lin
      have zp : 0 < t.z := (up hz).mp (by rw [z1]; exact o)
      have kc := lab.2.2 zp
      refine ⟨kc.1, corner_in kc.1, .inl (e.trans (place_same hk ⟨?_, ?_, ?_, fun _ => rfl⟩))⟩
      · show k * t = (corner c).m
        unfold corner
        simp only [kc.2]
        ext <;> simp only [mul_x, mul_y, mul_z]
        · rw [x0, mul_zero]; rfl
        · rw [y0, mul_zero]; rfl
        · rw [z1]; rfl
      · exact fun h => absurd x0 (ne_of_pos ((up hx).mp h))
      · exact fun h => absurd y0 (ne_of_pos ((up hy).mp h))
    · have y0 := iff.mp x0
      rcases cls with q | ⟨S, ok, x, s0, s1, eq⟩
      · exact absurd (q.2.2.1 (mul_pos k0 x0) (mul_pos k0 y0)) ab
      · cases S with
        | top ρ f =>
          have ec : c = f := congrArg Pt.c eq
          subst ec
          exact ⟨ok.2.1.1, corner_in ok.2.1.1, .inr ⟨_, ok, x, s0, s1, by rw [e, eq], rfl⟩⟩
        | foot ρ f =>
          have ea : a = f := congrArg Pt.a eq
          have eb : b = ρ.v := congrArg Pt.b eq
          exact absurd (by rw [ea, eb]; exact ok.2.2.1) ab
  · intro bc iff
    rcases eq_or_pos hy with y0 | y0
    · have z0 : t.z = 0 := (eq_or_pos hz).resolve_right fun h => absurd y0 (ne_of_pos (iff.mpr h))
      have x1 : k * t.x = 1 := by
        rw [y0, z0] at sum
        lin
      have xp : 0 < t.x := (up hx).mp (by rw [x1]; exact o)
      have ka := lab.1 xp
      refine ⟨ka.1, corner_in ka.1, .inl (e.trans (place_same hk ⟨?_, fun _ => rfl, ?_, ?_⟩))⟩
      · show k * t = (corner a).m
        unfold corner
        simp only [ka.2]
        ext <;> simp only [mul_x, mul_y, mul_z]
        · rw [x1]; rfl
        · rw [y0, mul_zero]; rfl
        · rw [z0, mul_zero]; rfl
      · exact fun h => absurd y0 (ne_of_pos ((up hy).mp h))
      · exact fun h => absurd z0 (ne_of_pos ((up hz).mp h))
    · have z0 := iff.mp y0
      rcases cls with q | ⟨S, ok, x, s0, s1, eq⟩
      · exact absurd (q.2.2.2.2 (mul_pos k0 y0) (mul_pos k0 z0)) bc
      · cases S with
        | foot ρ f =>
          have ea : a = f := congrArg Pt.a eq
          subst ea
          exact ⟨ok.2.1.1, corner_in ok.2.1.1, .inr ⟨_, ok, x, s0, s1, by rw [e, eq], rfl⟩⟩
        | top ρ f =>
          have eb : b = ρ.w := congrArg Pt.b eq
          have ec : c = f := congrArg Pt.c eq
          exact absurd (by rw [eb, ec]; exact ok.2.2.2) bc

end Travel

section Steps
variable {K : Complex} {d : Design R}

def blend (t t' : Vec R) (r : R) : Vec R :=
  ⟨(1 - r) * t.x + r * t'.x, (1 - r) * t.y + r * t'.y, (1 - r) * t.z + r * t'.z⟩

theorem line_pose (t t' : Vec R) (a b c : Face) (r : R) :
    line (pose d t a b c) (pose d t' a b c) r = pose d (blend t t' r) a b c := by
  unfold line pose blend
  congr 1 <;> ext <;> simp only [mul_x, mul_y, mul_z] <;> ring

theorem line_zero (p q : Pose R) : line p q 0 = p := by
  unfold line
  ext <;> simp only <;> ring

theorem line_one (p q : Pose R) : line p q 1 = q := by
  unfold line
  ext <;> simp only <;> ring

theorem pose_congr {t : Vec R} {a b c a' b' c' : Face} (hx : 0 ≤ t.x) (hy : 0 ≤ t.y) (hz : 0 ≤ t.z)
    (ea : 0 < t.x → a = a') (eb : 0 < t.y → b = b') (ec : 0 < t.z → c = c') :
    pose d t a b c = pose d t a' b' c' := by
  have same : ∀ (s : R) (f g : Face), 0 ≤ s → (0 < s → f = g) → s * d.u f = s * d.u g := by
    intro s f g h0 h
    rcases eq_or_pos h0 with k | k
    · rw [k]
      ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
    · rw [h k]
  unfold pose
  rw [same _ _ _ hx ea, same _ _ _ hy eb, same _ _ _ hz ec]

/-- A selector pose with equal faces shows its own point if the faces are nested. -/
theorem nested_reads {t : Vec R} {a b c : Face} {k : R} (k0 : 0 < k)
    (hx : 0 ≤ t.x) (hy : 0 ≤ t.y) (hz : 0 ≤ t.z) (lab : Labels K t a b c) (hk : Simplex (k * t))
    (e : pose d t a b c = place d ⟨k * t, a, b, c⟩) (n : Nested t a b c) :
    Reads K d (pose d t a b c) ⟨k * t, a, b, c⟩ := by
  have up : ∀ {s : R}, 0 ≤ s → (0 < k * s → 0 < s) := by
    intro s h g
    refine pos_of_ne h fun z => ?_
    rw [z, mul_zero] at g
    exact lt_irrefl _ g
  exact ⟨⟨hk, ⟨fun h => lab.1 (up hx h), fun h => lab.2.1 (up hy h), fun h => lab.2.2 (up hz h)⟩,
    ⟨fun h g => n.1 (up hx h) (up hy g), fun h g => n.2.1 (up hx h) (up hz g),
      fun h g => n.2.2 (up hy h) (up hz g)⟩⟩, .inl e⟩

/-- **A straight piece of a play stays in one simplex or on one arm.** In both cases the two
points that its ends show lie in one simplex. -/
theorem step_close (F : Fits K d) {p q : Pose R} (h : Straight K d p q) {q0 q1 : Pt R}
    (r0 : Reads K d p q0) (r1 : Reads K d q q1) : ∃ a b c, Close K q0 q1 a b c := by
  have o := one_pos (R := R)
  have he := half_eq (R := R)
  have h0 := rec_pos (two_pos (R := R))
  have h0 : (0 : R) < half := h0
  have h1 : (half : R) < 1 := by lin
  have hp : Passes K d p := line_zero p q ▸ h 0 (le_refl _) (le_of_lt o)
  have hq : Passes K d q := line_one p q ▸ h 1 (le_of_lt o) (le_refl _)
  have hm := h half (le_of_lt h0) (le_of_lt h1)
  obtain ⟨t, a, b, c, rfl, tx, ty, tz, lab, k, k0, hk, e⟩ := passes_strokes F hp
  obtain ⟨t', a', b', c', rfl, tx', ty', tz', lab', k', k0', hk', e'⟩ := passes_strokes F hq
  obtain ⟨m, A, B, C, em, mx, my, mz, labm, -⟩ := passes_strokes F hm
  have cC := congrArg Pose.C em
  have c1 := congrArg Pose.U1 em
  have c2 := congrArg Pose.U2 em
  have c3 := congrArg Pose.U3 em
  simp only [line, pose] at cC c1 c2 c3
  have dbl : ∀ {x y z : R}, (1 - half) * x + half * y = z → 2 * z = x + y := by
    intro x y z h
    rw [← h]
    lin [mulEQ he x, mulEQ he y]
  have sx := dbl (congrArg Vec.x cC)
  have sy := dbl (congrArg Vec.y cC)
  have sz := dbl (congrArg Vec.z cC)
  have fA := same_face F tx tx' mx lab.1 lab'.1 labm.1 sx (dbl (congrArg Vec.x c1))
    (dbl (congrArg Vec.y c1)) (dbl (congrArg Vec.z c1))
  have fB := same_face F ty ty' my lab.2.1 lab'.2.1 labm.2.1 sy (dbl (congrArg Vec.x c2))
    (dbl (congrArg Vec.y c2)) (dbl (congrArg Vec.z c2))
  have fC := same_face F tz tz' mz lab.2.2 lab'.2.2 labm.2.2 sz (dbl (congrArg Vec.x c3))
    (dbl (congrArg Vec.y c3)) (dbl (congrArg Vec.z c3))
  clear em cC c1 c2 c3 hm
  -- use the faces of the middle for both ends
  have Lp : Labels K t A B C := ⟨fun h => fA.1 h ▸ lab.1 h, fun h => fB.1 h ▸ lab.2.1 h,
    fun h => fC.1 h ▸ lab.2.2 h⟩
  have Lq : Labels K t' A B C := ⟨fun h => fA.2 h ▸ lab'.1 h, fun h => fB.2 h ▸ lab'.2.1 h,
    fun h => fC.2 h ▸ lab'.2.2 h⟩
  have pp := pose_congr (d := d) tx ty tz fA.1 fB.1 fC.1
  have pq := pose_congr (d := d) tx' ty' tz' fA.2 fB.2 fC.2
  have up : ∀ {k s : R}, 0 < k → 0 ≤ s → (0 < k * s → 0 < s) := by
    intro k s k0 h g
    refine pos_of_ne h fun z => ?_
    rw [z, mul_zero] at g
    exact lt_irrefl _ g
  have e : pose d t A B C = place d ⟨k * t, A, B, C⟩ := by
    rw [← pp, e]
    exact place_same hk ⟨rfl, fun h => fA.1 (up k0 tx h), fun h => fB.1 (up k0 ty h),
      fun h => fC.1 (up k0 tz h)⟩
  have e' : pose d t' A B C = place d ⟨k' * t', A, B, C⟩ := by
    rw [← pq, e']
    exact place_same hk' ⟨rfl, fun h => fA.2 (up k0' tx' h), fun h => fB.2 (up k0' ty' h),
      fun h => fC.2 (up k0' tz' h)⟩
  rw [pp] at r0 hp h
  rw [pq] at r1 hq h
  have mid : ∀ r : R, 0 < r → r < 1 → 0 ≤ (blend t t' r).x ∧ 0 ≤ (blend t t' r).y ∧ 0 ≤ (blend t t' r).z ∧
      (0 < t.x ∨ 0 < t'.x → 0 < (blend t t' r).x) ∧ (0 < t.y ∨ 0 < t'.y → 0 < (blend t t' r).y) ∧
      (0 < t.z ∨ 0 < t'.z → 0 < (blend t t' r).z) ∧ Labels K (blend t t' r) A B C ∧
      Passes K d (pose d (blend t t' r) A B C) := by
    intro r r0 r1
    have r1' := pos_sub r1
    have nn : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 ≤ (1 - r) * x + r * y := by
      intro x y hx hy
      have := mul_nonneg (le_of_lt r1') hx
      have := mul_nonneg (le_of_lt r0) hy
      lin
    have pp : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → (0 < x ∨ 0 < y) → 0 < (1 - r) * x + r * y := by
      intro x y hx hy h
      have a := mul_nonneg (le_of_lt r1') hx
      have b := mul_nonneg (le_of_lt r0) hy
      rcases h with h | h
      · have := mul_pos r1' h; lin
      · have := mul_pos r0 h; lin
    have back : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 < (1 - r) * x + r * y → 0 < x ∨ 0 < y := by
      intro x y hx hy h
      rcases eq_or_pos hx with z | z
      · rcases eq_or_pos hy with w | w
        · rw [z, w] at h
          exact absurd (by ring) (ne_of_pos h)
        · exact .inr w
      · exact .inl z
    refine ⟨nn tx tx', nn ty ty', nn tz tz', pp tx tx', pp ty ty', pp tz tz',
      ⟨fun h => (back tx tx' h).elim Lp.1 Lq.1, fun h => (back ty ty' h).elim Lp.2.1 Lq.2.1,
        fun h => (back tz tz' h).elim Lp.2.2 Lq.2.2⟩, ?_⟩
    rw [← line_pose]
    exact h r (le_of_lt r0) (le_of_lt r1)
  have inner : ∀ r : R, 0 < r → r < 1 → OK K d .p12 A B (blend t t' r).x (blend t t' r).y 1 ∧
      OK K d .p13 A C (blend t t' r).x (blend t t' r).z 1 ∧
      OK K d .p23 B C (blend t t' r).y (blend t t' r).z 1 := by
    intro r r0 r1
    obtain ⟨n1, n2, n3, -, -, -, L, P⟩ := mid r r0 r1
    exact (passes_pose F n1 n2 n3 P.mass.2.2.2 L).mp P
  -- a wrong pair that is used all the way keeps its shares
  have keep : ∀ (p : Pair) (f g : Face) (x y x' y' : R), 0 ≤ x → 0 ≤ y → 0 ≤ x' → 0 ≤ y' → ¬ f ⊆ g →
      (∀ r, 0 < r → r < 1 → 0 < (1 - r) * x + r * x') → (∀ r, 0 < r → r < 1 → 0 < (1 - r) * y + r * y') →
      (∀ r, 0 < r → r < 1 → OK K d p f g ((1 - r) * x + r * x') ((1 - r) * y + r * y') 1) →
      (0 < x ↔ 0 < y) ∧ (0 < x' ↔ 0 < y') := by
    intro p f g x y x' y' x0 y0 x0' y0' bad px py ok
    obtain ⟨L, hL⟩ := clash_list F.gen p
    obtain ⟨z, hz, z1, z2⟩ := linear_zero (L.map fun ρ => ((1 - ρ.s) * x - ρ.s * y,
      ((1 - ρ.s) * x' - ρ.s * y') - ((1 - ρ.s) * x - ρ.s * y))) (by
      intro r r0 r1
      rcases ok r r0 r1 with z | z | z | ⟨ρ, cl, _, _, e, _⟩
      · exact absurd z (ne_of_pos (px r r0 r1))
      · exact absurd z (ne_of_pos (py r r0 r1))
      · exact absurd z bad
      · refine ⟨_, List.mem_map.mpr ⟨ρ, (hL ρ).mpr cl, rfl⟩, ?_⟩
        show (1 - ρ.s) * x - ρ.s * y + r * (((1 - ρ.s) * x' - ρ.s * y') - ((1 - ρ.s) * x - ρ.s * y)) = 0
        lin)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hz
    have cl := (hL ρ).mp hρ
    have s0 := cl.s0
    have s1 := pos_sub cl.s1
    simp only at z1 z2
    have iff : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → (1 - ρ.s) * x = ρ.s * y → (0 < x ↔ 0 < y) := by
      intro x y hx hy e
      constructor
      · intro h
        refine pos_of_ne hy fun z => ?_
        rw [z, mul_zero] at e
        exact ne_mul (ne_of_pos s1) (ne_of_pos h) e
      · intro h
        refine pos_of_ne hx fun z => ?_
        rw [z, mul_zero] at e
        exact ne_mul (ne_of_pos s0) (ne_of_pos h) e.symm
    exact ⟨iff x0 y0 (by lin), iff x0' y0' (by lin)⟩
  have aP := arm_reads F hp tx ty tz Lp k0 hk e
  have aQ := arm_reads F hq tx' ty' tz' Lq k0' hk' e'
  have meet : ∀ {f : Face}, Reads K d (pose d t A B C) (corner f) →
      Reads K d (pose d t' A B C) (corner f) → ∃ a b c, Close K q0 q1 a b c := fun h h' =>
    ⟨_, _, _, close_same r0.1 ((reads_unique F r0 h).trans (reads_unique F h' r1))⟩
  rcases Classical.em ((0 < t.x ∨ 0 < t'.x) → (0 < t.y ∨ 0 < t'.y) → A ⊆ B) with g12 | g12
  · rcases Classical.em ((0 < t.y ∨ 0 < t'.y) → (0 < t.z ∨ 0 < t'.z) → B ⊆ C) with g23 | g23
    · rcases Classical.em ((0 < t.x ∨ 0 < t'.x) → (0 < t.z ∨ 0 < t'.z) → A ⊆ C) with g13 | g13
      · -- all faces are nested
        have S0 := reads_unique F r0 (nested_reads k0 tx ty tz Lp hk e
          ⟨fun h g => g12 (.inl h) (.inl g), fun h g => g13 (.inl h) (.inl g), fun h g => g23 (.inl h) (.inl g)⟩)
        have S1 := reads_unique F r1 (nested_reads k0' tx' ty' tz' Lq hk' e'
          ⟨fun h g => g12 (.inr h) (.inr g), fun h g => g13 (.inr h) (.inr g), fun h g => g23 (.inr h) (.inr g)⟩)
        refine ⟨A, B, C, S0.2.1, S1.2.1, S0.2.2.1, S1.2.2.1, S0.2.2.2, S1.2.2.2, ?_, ?_, ?_⟩ <;>
          rw [S0.1, S1.1]
        · exact fun h g => g12 (h.imp (up k0 tx) (up k0' tx')) (g.imp (up k0 ty) (up k0' ty'))
        · exact fun h g => g13 (h.imp (up k0 tx) (up k0' tx')) (g.imp (up k0 tz) (up k0' tz'))
        · exact fun h g => g23 (h.imp (up k0 ty) (up k0' ty')) (g.imp (up k0 tz) (up k0' tz'))
      · -- only vertex and triangle are wrong: this cannot pass
        exfalso
        have x0 : 0 < t.x ∨ 0 < t'.x := Classical.byContradiction fun k => g13 fun h => absurd h k
        have z0 : 0 < t.z ∨ 0 < t'.z := Classical.byContradiction fun k => g13 fun _ h => absurd h k
        have AC : ¬ A ⊆ C := fun k => g13 fun _ _ => k
        have ny : ¬ (0 < t.y ∨ 0 < t'.y) := fun y0 => AC fun _ h => g23 y0 z0 (g12 x0 y0 h)
        have y1 : t.y = 0 := (eq_or_pos ty).resolve_right fun h => ny (.inl h)
        have y2 : t'.y = 0 := (eq_or_pos ty').resolve_right fun h => ny (.inr h)
        obtain ⟨n1, n2, n3, p1, -, p3, L, P⟩ := mid half h0 h1
        have p1 := p1 x0
        have p3 := p3 z0
        have yz : (blend t t' half).y = 0 := by
          show (1 - half) * t.y + half * t'.y = 0
          rw [y1, y2]; ring
        rcases (solution_set F _).mp P with ⟨q, qc, eq⟩ | ⟨S, ok, x, s0, s1, eq⟩
        · obtain ⟨m', a1, b1, c1, e1, w1, w2, w3, l1, κ, κ0, hκ, e2⟩ := passes_strokes F P
          have hc : blend t t' half = m' := congrArg Pose.C e1
          subst hc
          have sm : Same (⟨κ * blend t t' half, A, B, C⟩ : Pt R) q := by
            have lb : Labels K (κ * blend t t' half) A B C :=
              ⟨fun h => L.1 (up κ0 n1 h), fun h => L.2.1 (up κ0 n2 h), fun h => L.2.2 (up κ0 n3 h)⟩
            refine place_inj F hκ lb qc.1 qc.2.1 ?_
            rw [← eq]
            have : d.height (κ * blend t t' half) = κ := by
              have one : d.height (blend t t' half) = 1 := P.mass.2.2.2
              rw [height_scale d (le_of_lt κ0), one, mul_one]
            unfold place
            rw [this]
            have r := mul_rec (ne_of_pos κ0)
            congr 1
            ext <;> simp only [mul_x, mul_y, mul_z]
            · lin [mulEQ r (blend t t' half).x]
            · lin [mulEQ r (blend t t' half).y]
            · lin [mulEQ r (blend t t' half).z]
          have X : 0 < κ * (blend t t' half).x := mul_pos κ0 p1
          have Z : 0 < κ * (blend t t' half).z := mul_pos κ0 p3
          have n := qc.2.2.2.1 (sm.1 ▸ X) (sm.1 ▸ Z)
          rw [← sm.2.1 X, ← sm.2.2.2 Z] at n
          exact AC n
        · have hc := congrArg Pose.C eq
          simp only [pose, place] at hc
          have hy := congrArg Vec.y hc
          have hx := congrArg Vec.x hc
          have hz := congrArg Vec.z hc
          simp only [mul_x, mul_y, mul_z] at hx hy hz
          have sl := (spur_len F ok).2
          have H0 := rec_pos (height_pos F (spur_simplex ok s0 (by lin)).1)
          generalize rec' (d.height (S.point x).m) = κ at *
          rw [yz] at hy
          rw [hx] at p1
          rw [hz] at p3
          have sy : (S.point x).m.y = 0 := (mul_eq_zero hy.symm).resolve_left (ne_of_pos H0)
          rcases eq_or_pos s0 with w | w
          · rw [w] at p1 p3
            cases S with
            | top ρ f =>
              have : κ * (ρ.s * 0) = 0 := by ring
              exact lt_irrefl _ (this ▸ (show 0 < κ * (ρ.s * 0) from p1))
            | foot ρ f =>
              have : κ * ((1 - ρ.s) * 0) = 0 := by ring
              exact lt_irrefl _ (this ▸ (show 0 < κ * ((1 - ρ.s) * 0) from p3))
          · exact ne_of_pos (spur_inner F ok w s1).2.1 sy
    · have y0 : 0 < t.y ∨ 0 < t'.y := Classical.byContradiction fun k => g23 fun h => absurd h k
      have z0 : 0 < t.z ∨ 0 < t'.z := Classical.byContradiction fun k => g23 fun _ h => absurd h k
      have BC : ¬ B ⊆ C := fun k => g23 fun _ _ => k
      have ks := keep .p23 B C t.y t.z t'.y t'.z ty tz ty' tz' BC
        (fun r a b => (mid r a b).2.2.2.2.1 y0) (fun r a b => (mid r a b).2.2.2.2.2.1 z0)
        (fun r a b => (inner r a b).2.2)
      exact meet (aP.2 BC ks.1).2 (aQ.2 BC ks.2).2
  · have x0 : 0 < t.x ∨ 0 < t'.x := Classical.byContradiction fun k => g12 fun h => absurd h k
    have y0 : 0 < t.y ∨ 0 < t'.y := Classical.byContradiction fun k => g12 fun _ h => absurd h k
    have AB : ¬ A ⊆ B := fun k => g12 fun _ _ => k
    have ks := keep .p12 A B t.x t.y t'.x t'.y tx ty tx' ty' AB
      (fun r a b => (mid r a b).2.2.2.1 x0) (fun r a b => (mid r a b).2.2.2.2.1 y0)
      (fun r a b => (inner r a b).1)
    exact meet (aP.1 AB ks.1).2 (aQ.1 AB ks.2).2

end Steps


/-! ### Plays, walks and the price -/

section Price
variable {K : Complex} {d : Design R}

/-- A play is a list of poses after the first one. Each leads straight to the next. -/
def Play (K : Complex) (d : Design R) : Pose R → List (Pose R) → Prop
  | p, [] => Passes K d p
  | p, q :: ps => Straight K d p q ∧ Play K d q ps

/-- The last entry of a list with a first entry in front. -/
def final {A : Type} : A → List A → A
  | a, [] => a
  | _, b :: l => final b l

/-- The travel of a play, measured on its reading. -/
noncomputable def travel (K : Complex) (d : Design R) : Pose R → List (Pose R) → R
  | _, [] => 0
  | p, q :: ps => away (reading K d p) (reading K d q) + travel K d q ps

/-- The face `f` is a corner of the smallest simplex that contains the point `q`. -/
def At (q : Pt R) (f : Face) : Prop :=
  (0 < q.m.x ∧ f = q.a) ∨ (0 < q.m.y ∧ f = q.b) ∨ (0 < q.m.z ∧ f = q.c)

/-- A list of faces follows a play if at every pose its entry is a corner of the smallest simplex
that contains the reading. -/
def Follow (K : Complex) (d : Design R) : Pose R → List (Pose R) → Face → List Face → Prop
  | p, [], f, [] => At (reading K d p) f
  | p, q :: ps, f, g :: fs => At (reading K d p) f ∧ Follow K d q ps g fs
  | _, _, _, _ => False

/-- Two faces are equal or joined by an edge of the subdivision. -/
def Near (f g : Face) : Prop := f ⊆ g ∨ g ⊆ f

theorem Near.symm {f g : Face} (h : Near f g) : Near g f := Or.symm h
theorem Near.refl (f : Face) : Near f f := .inl (List.Subset.refl f)

/-- A walk along edges. It may stand still. -/
def Walk (K : Complex) : Face → List Face → Prop
  | f, [] => f ∈ K.faces
  | f, g :: fs => f ∈ K.faces ∧ Near f g ∧ Walk K g fs

open Classical in
/-- The number of edges that a walk uses. -/
noncomputable def edges : Face → List Face → Nat
  | _, [] => 0
  | f, g :: fs => (if f = g then 0 else 1) + edges g fs

/-- Two walks are in one class if one is changed into the other by these steps and their
reverses: leave out a repeated entry, or replace two sides of a triangle by the third. The
triangle may be flat, so going back at once over an edge can be left out as well. -/
inductive Alike : List Face → List Face → Prop
  | refl (l) : Alike l l
  | symm {l m} : Alike l m → Alike m l
  | trans {l m n} : Alike l m → Alike m n → Alike l n
  | idle (l f r) : Alike (l ++ f :: f :: r) (l ++ f :: r)
  | cut (l f g h r) : Near f g → Near g h → Near f h → Alike (l ++ f :: g :: h :: r) (l ++ f :: h :: r)

theorem Alike.cons {l m : List Face} (x : Face) (h : Alike l m) : Alike (x :: l) (x :: m) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | idle l f r => exact .idle (x :: l) f r
  | cut l f g h r a b c => exact .cut (x :: l) f g h r a b c

theorem Alike.append {l m : List Face} (r : List Face) (h : Alike l m) : Alike (l ++ r) (m ++ r) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | idle l f s =>
    have := Alike.idle l f (s ++ r)
    rwa [show l ++ f :: f :: (s ++ r) = l ++ f :: f :: s ++ r by simp,
      show l ++ f :: (s ++ r) = l ++ f :: s ++ r by simp] at this
  | cut l f g h s a b c =>
    have := Alike.cut l f g h (s ++ r) a b c
    rwa [show l ++ f :: g :: h :: (s ++ r) = l ++ f :: g :: h :: s ++ r by simp,
      show l ++ f :: h :: (s ++ r) = l ++ f :: h :: s ++ r by simp] at this

/-- All corners of two points in one simplex are pairwise near. -/
theorem close_near {q q' : Pt R} {a b c : Face} (h : Close K q q' a b c) {f g : Face}
    (hf : At q f ∨ At q' f) (hg : At q g ∨ At q' g) : Near f g := by
  obtain ⟨a1, a2, b1, b2, c1, c2, n1, n2, n3⟩ := h
  have norm : ∀ {f}, At q f ∨ At q' f → ((0 < q.m.x ∨ 0 < q'.m.x) ∧ f = a) ∨
      ((0 < q.m.y ∨ 0 < q'.m.y) ∧ f = b) ∨ ((0 < q.m.z ∨ 0 < q'.m.z) ∧ f = c) := by
    rintro f ((⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩) | (⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩))
    · exact .inl ⟨.inl h, e.trans (a1 h)⟩
    · exact .inr (.inl ⟨.inl h, e.trans (b1 h)⟩)
    · exact .inr (.inr ⟨.inl h, e.trans (c1 h)⟩)
    · exact .inl ⟨.inr h, e.trans (a2 h)⟩
    · exact .inr (.inl ⟨.inr h, e.trans (b2 h)⟩)
    · exact .inr (.inr ⟨.inr h, e.trans (c2 h)⟩)
  rcases norm hf with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases norm hg with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact .refl _
  · exact .inl (n1 x y)
  · exact .inl (n2 x y)
  · exact .inr (n1 y x)
  · exact .refl _
  · exact .inl (n3 x y)
  · exact .inr (n2 y x)
  · exact .inr (n3 y x)
  · exact .refl _

theorem at_face {q : Pt R} (h : InComplex K q) {f : Face} (a : At q f) : f ∈ K.faces := by
  rcases a with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (h.2.1.1 x).1
  · exact (h.2.1.2.1 x).1
  · exact (h.2.1.2.2 x).1

theorem play_first (h : ∀ p q, Straight K d p q → Passes K d p) {p : Pose R} {ps : List (Pose R)}
    (g : Play K d p ps) : Passes K d p := by
  cases ps with
  | nil => exact g
  | cons q ps => exact h p q g.1

theorem straight_first {p q : Pose R} (h : Straight K d p q) : Passes K d p :=
  line_zero p q ▸ h 0 (le_refl _) (le_of_lt one_pos)

theorem follow_head {p : Pose R} {ps f fs} (h : Follow K d p ps f fs) : At (reading K d p) f := by
  cases ps <;> cases fs
  · exact h
  · exact h.elim
  · exact h.elim
  · exact h.1

/-- Whatever follows a play is a walk. -/
theorem follow_walk (F : Fits K d) : ∀ (ps : List (Pose R)) {p f fs}, Play K d p ps →
    Follow K d p ps f fs → Walk K f fs
  | [], p, f, [], h, g => at_face (reading_spec F h).1 g
  | [], _, _, _ :: _, _, g => g.elim
  | _ :: _, _, _, [], _, g => g.elim
  | q :: ps, p, f, g :: fs, ⟨h, hs⟩, ⟨a, b⟩ => by
    have hp := reading_spec F (straight_first h)
    have hq := reading_spec F (play_first (fun _ _ => straight_first) hs)
    obtain ⟨_, _, _, c⟩ := step_close F h hp hq
    exact ⟨at_face hp.1 a, close_near c (.inl a) (.inr (follow_head b)), follow_walk F ps hs b⟩

/-- **All walks that follow one play are in one class.** The class of a play is the class of any
walk that follows it. -/
theorem follow_alike (F : Fits K d) : ∀ (ps : List (Pose R)) {p f fs g gs}, Play K d p ps →
    Follow K d p ps f fs → Follow K d p ps g gs → Alike (g :: f :: fs) (g :: gs ++ [final f fs])
  | [], p, f, [], g, [], _, _, _ => .refl _
  | [], _, _, _ :: _, _, _, _, h, _ => h.elim
  | [], _, _, [], _, _ :: _, _, _, h => h.elim
  | _ :: _, _, _, [], _, _, _, h, _ => h.elim
  | _ :: _, _, _, _ :: _, _, [], _, _, h => h.elim
  | q :: ps, p, f, f' :: fs, g, g' :: gs, ⟨h, hs⟩, ⟨a, a'⟩, ⟨b, b'⟩ => by
    obtain ⟨_, _, _, c⟩ := step_close F h (reading_spec F (straight_first h))
      (reading_spec F (play_first (fun _ _ => straight_first) hs))
    have ha := follow_head a'
    have hb := follow_head b'
    have n {u v} := close_near c (f := u) (g := v)
    have e1 : Alike (g :: f :: f' :: fs) (g :: f' :: fs) :=
      .cut [] g f f' fs (n (.inl b) (.inl a)) (n (.inl a) (.inr ha)) (n (.inl b) (.inr ha))
    have e2 : Alike (g :: g' :: f' :: fs) (g :: f' :: fs) :=
      .cut [] g g' f' fs (n (.inl b) (.inr hb)) (n (.inr hb) (.inr ha)) (n (.inl b) (.inr ha))
    exact e1.trans (e2.symm.trans ((follow_alike F ps hs a' b').cons g))

theorem final_mem {A : Type} (a : A) : ∀ l : List A, ∃ l', a :: l = l' ++ [final a l]
  | [] => ⟨[], rfl⟩
  | b :: l => by
    obtain ⟨l', e⟩ := final_mem b l
    exact ⟨a :: l', congrArg (a :: ·) e⟩

/-- Two walks that follow the same play and have the same ends are in one class. -/
theorem follow_class (F : Fits K d) {ps : List (Pose R)} {p f fs gs} (hp : Play K d p ps)
    (h : Follow K d p ps f fs) (g : Follow K d p ps f gs) (e : final f fs = final f gs) :
    Alike (f :: fs) (f :: gs) := by
  have a := follow_alike F ps hp h g
  have b : Alike (f :: f :: fs) (f :: fs) := .idle [] f fs
  obtain ⟨l, hl⟩ := final_mem f gs
  rw [e] at a
  have c : Alike (f :: gs ++ [final f gs]) (f :: gs) := by
    have := Alike.idle l (final f gs) []
    rw [← hl] at this
    rwa [show f :: gs ++ [final f gs] = l ++ final f gs :: final f gs :: [] by rw [hl]; simp]
  exact b.symm.trans (a.trans c)

theorem dist_spec (s t : R) : s - t ≤ dist s t ∧ t - s ≤ dist s t := ⟨(max2_spec _ _).1, (max2_spec _ _).2.1⟩

theorem change_ge {f g : Face} {s t : R} (h0 : 0 ≤ s) (h1 : 0 ≤ t) :
    s - t ≤ change f g s t ∧ t - s ≤ change f g s t := by
  unfold change
  split
  · exact dist_spec s t
  · exact ⟨by lin, by lin⟩

/-- The cost inequality for one step. `x, y, z` are the masses before and `x', y', z'` the masses
after the step. -/
theorem step_cost {x y z x' y' z' u v w a b c a' b' c' m : R}
    (s : x + y + z = 1) (s' : x' + y' + z' = 1)
    (hx : x - x' ≤ u ∧ x' - x ≤ u) (hy : y - y' ≤ v ∧ y' - y ≤ v) (hz : z - z' ≤ w ∧ z' - z ≤ w)
    (ha : a = m ∨ a = m + 1) (hb : b = m ∨ b = m + 1) (hc : c = m ∨ c = m + 1)
    (ga : a * x' ≤ a' * x') (gb : b * y' ≤ b' * y') (gc : c * z' ≤ c' * z') :
    a * x + b * y + c * z ≤ half * (u + v + w) + (a' * x' + b' * y' + c' * z') := by
  have he := half_eq (R := R)
  have h0 : (0 : R) < half := rec_pos two_pos
  refine le_trans ?_ (add_le (le_refl _) (add_le (add_le ga gb) gc))
  have goal : 2 * (a * x + b * y + c * z) ≤ 2 * (half * (u + v + w) + (a * x' + b * y' + c * z')) := by
    have e : 2 * (half * (u + v + w) + (a * x' + b * y' + c * z')) =
        u + v + w + 2 * (a * x' + b * y' + c * z') := by lin [mulEQ he (u + v + w)]
    rw [e]
    have sm := mulEQ s m
    have sm' := mulEQ s' m
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> lin
  exact le_of_mul two_pos goal

/-- **Reading off a short walk.** From every corner of the point that a play shows at its start
there is a walk that follows the play to its end, and the average of their lengths, weighted
by the masses, is at most the travel. -/
theorem read_costs (F : Fits K d) {g : Face} : ∀ (ps : List (Pose R)) {p}, Play K d p ps →
    Same (reading K d (final p ps)) (corner g) → ∃ na nb nc : Nat,
      (0 < (reading K d p).m.x → ∃ fs, Follow K d p ps (reading K d p).a fs ∧
        final (reading K d p).a fs = g ∧ edges (reading K d p).a fs ≤ na) ∧
      (0 < (reading K d p).m.y → ∃ fs, Follow K d p ps (reading K d p).b fs ∧
        final (reading K d p).b fs = g ∧ edges (reading K d p).b fs ≤ nb) ∧
      (0 < (reading K d p).m.z → ∃ fs, Follow K d p ps (reading K d p).c fs ∧
        final (reading K d p).c fs = g ∧ edges (reading K d p).c fs ≤ nc) ∧
      nat na * (reading K d p).m.x + nat nb * (reading K d p).m.y + nat nc * (reading K d p).m.z ≤
        travel K d p ps
  | [], p, _, e => by
    refine ⟨0, 0, 0, fun h => ⟨[], .inl ⟨h, rfl⟩, e.2.1 h, Nat.le_refl _⟩,
      fun h => ⟨[], .inr (.inl ⟨h, rfl⟩), e.2.2.1 h, Nat.le_refl _⟩,
      fun h => ⟨[], .inr (.inr ⟨h, rfl⟩), e.2.2.2 h, Nat.le_refl _⟩, ?_⟩
    show (0 : R) * _ + 0 * _ + 0 * _ ≤ 0
    lin
  | q :: ps, p, ⟨h, hs⟩, e => by
    have hp := reading_spec F (straight_first h)
    have hq := reading_spec F (play_first (fun _ _ => straight_first) hs)
    obtain ⟨A, B, C, c⟩ := step_close F h hp hq
    obtain ⟨na, nb, nc, fa, fb, fc, cost⟩ := read_costs F ps hs e
    obtain ⟨⟨px, py, pz, ps1⟩, _, _⟩ := hp.1
    obtain ⟨⟨qx, qy, qz, qs1⟩, _, _⟩ := hq.1
    have tr : travel K d p (q :: ps) =
      away (reading K d p) (reading K d q) + travel K d q ps := rfl
    have fol : ∀ {f fs}, Follow K d p (q :: ps) f fs = (match fs with
      | [] => False
      | g :: fs => At (reading K d p) f ∧ Follow K d q ps g fs) := by
      intro f fs
      cases fs <;> rfl
    rw [tr]
    unfold away
    generalize reading K d p = P at *
    generalize reading K d q = Q at *
    have ca := change_ge (f := P.a) (g := Q.a) px qx
    have cb := change_ge (f := P.b) (g := Q.b) py qy
    have cc := change_ge (f := P.c) (g := Q.c) pz qz
    -- the cheapest corner after the step
    have best : ∃ (m : Nat) (f : Face) (fs : List Face), At Q f ∧ Follow K d q ps f fs ∧
        final f fs = g ∧ edges f fs ≤ m ∧ (0 < Q.m.x → m ≤ na) ∧ (0 < Q.m.y → m ≤ nb) ∧
        (0 < Q.m.z → m ≤ nc) := by
      have opt : ∀ (L : List (Nat × Face)), (∀ r ∈ L, At Q r.2 ∧ ∃ fs, Follow K d q ps r.2 fs ∧
          final r.2 fs = g ∧ edges r.2 fs ≤ r.1) → L ≠ [] → ∃ r ∈ L, ∀ r' ∈ L, r.1 ≤ r'.1 := by
        intro L
        induction L with
        | nil => exact fun _ h => absurd rfl h
        | cons r L ih =>
          intro hL _
          rcases Classical.em (L = []) with z | z
          · subst z
            exact ⟨r, List.mem_cons_self _ _, fun r' h => by
              rcases List.mem_cons.mp h with k | k
              · rw [k]; exact Nat.le_refl _
              · exact absurd k (List.not_mem_nil _)⟩
          · obtain ⟨r0, h0, h1⟩ := ih (fun r h => hL r (List.mem_cons_of_mem _ h)) z
            rcases Nat.le_total r.1 r0.1 with k | k
            · exact ⟨r, List.mem_cons_self _ _, fun r' h => by
                rcases List.mem_cons.mp h with l | l
                · rw [l]; exact Nat.le_refl _
                · exact Nat.le_trans k (h1 r' l)⟩
            · exact ⟨r0, List.mem_cons_of_mem _ h0, fun r' h => by
                rcases List.mem_cons.mp h with l | l
                · rw [l]; exact k
                · exact h1 r' l⟩
      obtain ⟨L, hL⟩ := sublist (fun r : Nat × Face => (0 < Q.m.x ∧ r = (na, Q.a)) ∨
        (0 < Q.m.y ∧ r = (nb, Q.b)) ∨ (0 < Q.m.z ∧ r = (nc, Q.c))) [(na, Q.a), (nb, Q.b), (nc, Q.c)] (by
        rintro r (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp)
      have all : ∀ r ∈ L, At Q r.2 ∧ ∃ fs, Follow K d q ps r.2 fs ∧ final r.2 fs = g ∧
          edges r.2 fs ≤ r.1 := by
        intro r hr
        rcases (hL r).mp hr with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact ⟨.inl ⟨h, rfl⟩, fa h⟩
        · exact ⟨.inr (.inl ⟨h, rfl⟩), fb h⟩
        · exact ⟨.inr (.inr ⟨h, rfl⟩), fc h⟩
      have some : L ≠ [] := by
        intro z
        have no : ∀ r, ¬ r ∈ L := by rw [z]; exact fun _ => List.not_mem_nil _
        have x0 := (eq_or_pos qx).resolve_right fun h => no _ ((hL (na, Q.a)).mpr (.inl ⟨h, rfl⟩))
        have y0 := (eq_or_pos qy).resolve_right fun h => no _ ((hL (nb, Q.b)).mpr (.inr (.inl ⟨h, rfl⟩)))
        have z0 := (eq_or_pos qz).resolve_right fun h => no _ ((hL (nc, Q.c)).mpr (.inr (.inr ⟨h, rfl⟩)))
        rw [x0, y0, z0] at qs1
        lin [one_pos (R := R)]
      obtain ⟨r, hr, low⟩ := opt L all some
      obtain ⟨a, fs, f1, f2, f3⟩ := all r hr
      exact ⟨r.1, r.2, fs, a, f1, f2, f3, fun h => low (na, Q.a) ((hL _).mpr (.inl ⟨h, rfl⟩)),
        fun h => low (nb, Q.b) ((hL _).mpr (.inr (.inl ⟨h, rfl⟩))),
        fun h => low (nc, Q.c) ((hL _).mpr (.inr (.inr ⟨h, rfl⟩)))⟩
    obtain ⟨m, f, fs, af, ff, fg, fm, ma, mb, mc⟩ := best
    -- every corner before the step: stay on the same face if that is cheapest, else go to `f`
    have pick : ∀ (s t : R) (k k' : Face) (n : Nat), 0 ≤ t → (0 < s → At P k) → (0 < t → At Q k') →
        (0 < s → 0 < t → k = k') → (0 < t → m ≤ n) →
        (0 < t → ∃ gs, Follow K d q ps k' gs ∧ final k' gs = g ∧ edges k' gs ≤ n) →
        ∃ n' : Nat, (n' = m ∨ n' = m + 1) ∧ (nat n' : R) * t ≤ nat n * t ∧
          (0 < s → ∃ gs, Follow K d p (q :: ps) k gs ∧ final k gs = g ∧ edges k gs ≤ n') := by
      intro s t k k' n t0 ak _ same low fol'
      rcases Classical.em (0 < t ∧ n = m) with ⟨t1, nm⟩ | no
      · refine ⟨m, .inl rfl, by rw [nm]; exact le_refl _, fun s0 => ?_⟩
        obtain ⟨gs, g1, g2, g3⟩ := fol' t1
        rw [← same s0 t1] at g1 g2 g3
        refine ⟨k :: gs, by rw [fol]; exact ⟨ak s0, g1⟩, g2, ?_⟩
        show (if k = k then 0 else 1) + edges k gs ≤ m
        rw [if_pos rfl]
        omega
      · refine ⟨m + 1, .inr rfl, ?_, fun s0 => ?_⟩
        · rcases eq_or_pos t0 with z | z
          · rw [z, mul_zero, mul_zero]; exact le_refl _
          · have l := low z
            have l' : n ≠ m := fun e => no ⟨z, e⟩
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (show m < n by omega)
            have e : (nat (m + j + 1) : R) = nat (m + 1) + nat j := by
              rw [show m + j + 1 = (m + 1) + j by omega, nat_add]
            rw [e, add_mul]
            have := mul_nonneg (nat_nonneg (R := R) j) t0
            lin
        · refine ⟨f :: fs, by rw [fol]; exact ⟨ak s0, ff⟩, fg, ?_⟩
          show (if k = f then 0 else 1) + edges f fs ≤ m + 1
          split <;> omega
    obtain ⟨n1, o1, g1, w1⟩ := pick P.m.x Q.m.x P.a Q.a na qx (fun h => .inl ⟨h, rfl⟩)
      (fun h => .inl ⟨h, rfl⟩) (fun h h' => (c.1 h).trans (c.2.1 h').symm) ma fa
    obtain ⟨n2, o2, g2, w2⟩ := pick P.m.y Q.m.y P.b Q.b nb qy (fun h => .inr (.inl ⟨h, rfl⟩))
      (fun h => .inr (.inl ⟨h, rfl⟩)) (fun h h' => (c.2.2.1 h).trans (c.2.2.2.1 h').symm) mb fb
    obtain ⟨n3, o3, g3, w3⟩ := pick P.m.z Q.m.z P.c Q.c nc qz (fun h => .inr (.inr ⟨h, rfl⟩))
      (fun h => .inr (.inr ⟨h, rfl⟩)) (fun h h' => (c.2.2.2.2.1 h).trans (c.2.2.2.2.2.1 h').symm) mc fc
    have up : ∀ {n : Nat}, n = m ∨ n = m + 1 → (nat n : R) = nat m ∨ (nat n : R) = nat m + 1 := by
      rintro n (rfl | rfl)
      · exact .inl rfl
      · refine .inr ?_
        rw [one_eq]; rfl
    exact ⟨n1, n2, n3, w1, w2, w3, le_trans (step_cost ps1 qs1 ca cb cc (up o1) (up o2) (up o3) g1 g2 g3)
      (add_le (le_refl _) cost)⟩

/-- A pose that shows the corner of a face. -/
def Shows (K : Complex) (d : Design R) (p : Pose R) (f : Face) : Prop :=
  Same (reading K d p) (corner f)

/-- **A play reads off as an edge walk that is at most as long as the travel.** The walk follows the
play, so it is in the class of the play. -/
theorem read_off (F : Fits K d) {p : Pose R} {ps : List (Pose R)} {f g : Face} (hf : f ∈ K.faces)
    (h : Play K d p ps) (hp : Shows K d p f) (hq : Shows K d (final p ps) g) :
    ∃ fs, Follow K d p ps f fs ∧ Walk K f fs ∧ final f fs = g ∧ nat (edges f fs) ≤ travel K d p ps := by
  obtain ⟨na, nb, nc, fa, fb, fc, cost⟩ := read_costs F ps h hq
  have o := one_pos (R := R)
  have mono : ∀ {m n : Nat}, m ≤ n → (nat m : R) ≤ nat n := by
    intro m n h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [nat_add]
    lin [nat_nonneg (R := R) k]
  obtain ⟨em, ea, eb, ec⟩ := hp
  rcases corner_cases (R := R) hf with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at em <;>
    rw [em] at fa fb fc cost ea eb ec
  · obtain ⟨fs, f1, f2, f3⟩ := fa o
    have ea : (reading K d p).a = f := ea o
    rw [ea] at f1 f2 f3
    refine ⟨fs, f1, follow_walk F ps h f1, f2, le_trans (mono f3) (le_trans (le_of_eq ?_) cost)⟩
    show nat na = nat na * 1 + nat nb * 0 + nat nc * (0 : R)
    ring
  · obtain ⟨fs, f1, f2, f3⟩ := fb o
    have eb : (reading K d p).b = f := eb o
    rw [eb] at f1 f2 f3
    refine ⟨fs, f1, follow_walk F ps h f1, f2, le_trans (mono f3) (le_trans (le_of_eq ?_) cost)⟩
    show nat nb = nat na * 0 + nat nb * 1 + nat nc * (0 : R)
    ring
  · obtain ⟨fs, f1, f2, f3⟩ := fc o
    have ec : (reading K d p).c = f := ec o
    rw [ec] at f1 f2 f3
    refine ⟨fs, f1, follow_walk F ps h f1, f2, le_trans (mono f3) (le_trans (le_of_eq ?_) cost)⟩
    show nat nc = nat na * 0 + nat nb * 0 + nat nc * (1 : R)
    ring

end Price

end FourMovers

#print axioms FourMovers.four_movers
#print axioms FourMovers.step_close
#print axioms FourMovers.read_off
