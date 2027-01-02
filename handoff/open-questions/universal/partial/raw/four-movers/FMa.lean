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
end FourMovers
