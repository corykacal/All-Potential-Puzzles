-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FourSelectors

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
    rcases h with e | ⟨a, ka, z, z0, z1, e⟩ | ⟨b, kb, z, z0, z1, e⟩ |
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
end FourMovers
