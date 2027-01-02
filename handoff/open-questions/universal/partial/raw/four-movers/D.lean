-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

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
