-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Where a partial turn can stop

Prepend `FourSelectors.lean`. It supplies ordered fields and the tactics `ring` and `lin`.

One layer of a twisty puzzle is turned partway. At which angles can another layer turn? This file proves
that the angles form a finite list which is read from the axes and depths of the cuts.

**Model.** The surface of a ball is cut along circles. A cut is a circle `p · axis = height` and its cap
is the side `p · axis > height`. Points have coordinates in any ordered field, for example the real
numbers. All axes have one squared length `N`, so `N = 1` is no restriction over the real numbers, and
`N = 2` gives the Helicopter Cube whole coordinates. `turn N a c s` is the rotation about `a` whose cosine is `c` and
whose sine is `s` times the length of `a`. A position is given by its *walls*, the points where pieces
are apart. At the start these are all points of all circles. A turn carries the walls inside its cap along
(`after`). A turn is `Open` when every point of its circle is a wall.

**Proved here.**

* `three_points`: two circles that share three points are one circle, with the same axis and depth or with
  both reversed.
* `stop_carries`, for any position: if a turn of cap `i` leaves the part of circle `j` inside the cap on
  walls, then it has carried one of the present circles exactly onto circle `j`.
* `next_exact`, the exact test in any position: turn `j` is open after turn `i` exactly when its circle
  outside cap `i` was wall, and some present circle is carried onto circle `j` and was wall inside cap `i`.
* `start_exact` and `start_read`: from the start no condition on arcs is left. Turn `j` opens exactly when
  some cut of the puzzle has the same depth and the same distance from the turned axis, and the turn goes by
  the angle between the two axes as seen along that axis. `Read` spells this out by products of the axes.
* `next_stops` and `reach_stops`: after any `n` open turns by any angles all next stops belong to a list of
  `2 m m 2^n` angles for `m` cuts.
* `outside_free` and `axis_free`: a turn has no effect on turn `j` if circle `j` does not enter its cap or if
  both share the axis. So every pair without effect is covered.
* `helicopter`: for twelve edge axes of a cube and every depth at which neighbors overlap, the stops from the
  start are exactly 0, 180, ±70.53 and ±109.47 degrees, with cosines 1, -1, 1/3 and -1/3.
  `helicopter_matrix` shows the turn by 70.53 degrees as a matrix of fractions with denominator 3.
  `helicopter_overlap` shows that the assumption on the depth can be met.

**How this gives the statement about solid puzzles, written only** (research/universal/turning_stops.md).
Pieces are the connected parts of the ball without its walls. Then no piece crosses a cut exactly when the
whole cut is wall (Lemma 1 there). In a solid ball look at its surface: a turn can only be open if the circle
in which its cut meets the surface is wall. So the finite list holds for every shape of the cuts inside. That
the list is exact is proved for planes and for cones with the tip at the center, by the same steps with
patches in place of arcs. Shapes other than a ball are treated there as a ball with material removed.

**Not covered.** Which turns can be made at the same moment. Regions inside one another are allowed here, but
the walk between stops in StopLists.lean needs that caps cross or are apart.

Nearest earlier results: designers of puzzles list such stops for each axis system, for example M. Galla for
the Jumble Prism. No statement or proof of the general rule was found.
-/

namespace TurningStops
open FourSelectors

variable {K : Type} [Num K]
set_option linter.unusedSectionVars false

/-! ## Vectors and turns -/

/-- A vector with three coordinates. -/
structure V (K : Type) where
  x : K
  y : K
  z : K

def dot (a b : V K) : K := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : V K) : V K :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def scale (e : K) (a : V K) : V K := ⟨e * a.x, e * a.y, e * a.z⟩
def sub (a b : V K) : V K := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- The turn about the axis `a` of squared length `N`. The angle has the cosine `c`, and `s` is its
sine divided by the length of `a`. So `c * c + N * (s * s) = 1`. -/
def turn (N : K) (a : V K) (c s : K) (p : V K) : V K :=
  let k := (1 - c) * Num.inv N * dot a p
  ⟨c * p.x + s * (cross a p).x + k * a.x,
   c * p.y + s * (cross a p).y + k * a.y,
   c * p.z + s * (cross a p).z + k * a.z⟩

/-- `c` and `s` belong to one angle about an axis of squared length `N`. -/
def Angle (N c s : K) : Prop := c * c + N * (s * s) = 1


/-- Writes everything in coordinates and compares the two polynomials. -/
macro "vec" : tactic => `(tactic| (simp only [turn, dot, cross, scale, sub]; ring))

theorem ext {a b : V K} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

theorem inv_mul {N : K} (h : N ≠ 0) : N * Num.inv N = 1 := by
  rw [Num.mul_inv' N h, one_eq]

theorem eq_of_mul {a b c : K} (h : c ≠ 0) (g : c * a = c * b) : a = b := by
  have e : c * (a - b) = 0 := by lin [g]
  refine Classical.byContradiction fun n => mul_ne h (fun k => n ?_) e
  lin [k]

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases Num.le_total' (0 : K) a with h | h
  · exact Num.mul_nonneg' _ _ h h
  · have g := mulLE h h
    lin [g]

theorem sq_zero {a : K} (h : a * a = 0) : a = 0 :=
  Classical.byContradiction fun n => mul_ne n n h

theorem dot_comm (a b : V K) : dot a b = dot b a := by unfold dot; ring

theorem zero_of_dot {a : V K} (h : dot a a = 0) : a = ⟨0, 0, 0⟩ := by
  unfold dot at h
  have h1 := sq_nonneg a.x
  have h2 := sq_nonneg a.y
  have h3 := sq_nonneg a.z
  refine ext (sq_zero ?_) (sq_zero ?_) (sq_zero ?_)
  · lin
  · lin
  · lin

/-- The square of the sine, solved for. -/
theorem sine_sq {N c s : K} (hN : N ≠ 0) (h : Angle N c s) :
    s * s = (1 - c * c) * Num.inv N := by
  have w := inv_mul hN
  unfold Angle at h
  have e := mulEQ h (Num.inv N)
  have f := mulEQ w (s * s)
  lin [e, f]

/-- A turn keeps all lengths and angles. -/
theorem turn_dot {N c s : K} {a : V K} (hN : N ≠ 0) (ha : dot a a = N) (h : Angle N c s)
    (p q : V K) : dot (turn N a c s p) (turn N a c s q) = dot p q := by
  have w := inv_mul hN
  have g := sine_sq hN h
  generalize hw : Num.inv N = m at *
  have key : dot (turn N a c s p) (turn N a c s q) =
      c * c * dot p q + s * s * (dot a a * dot p q - dot a p * dot a q)
        + dot a p * dot a q * (2 * c * ((1 - c) * m) + (1 - c) * m * ((1 - c) * m) * dot a a) := by
    simp only [turn, dot, cross, scale, sub, hw]
    ring
  rw [key, ha, g]
  have e1 := mulEQ w ((1 - c * c) * dot p q)
  have e2 := mulEQ w ((1 - c) * (1 - c) * m * (dot a p * dot a q))
  lin [e1, e2]

/-- A turn keeps its axis. -/
theorem turn_axis {N : K} {a : V K} (c s : K) (hN : N ≠ 0) (ha : dot a a = N) :
    turn N a c s a = a := by
  have w := inv_mul hN
  refine ext ?_ ?_ ?_ <;>
  · simp only [turn, cross, ha]
    first
    | (have e := mulEQ w ((1 - c) * a.x); lin [e])
    | (have e := mulEQ w ((1 - c) * a.y); lin [e])
    | (have e := mulEQ w ((1 - c) * a.z); lin [e])

theorem angle_neg {N c s : K} (h : Angle N c s) : Angle N c (-s) := by
  unfold Angle at *; lin [h]

/-- The turn back undoes the turn. -/
theorem turn_back {N c s : K} {a : V K} (hN : N ≠ 0) (ha : dot a a = N) (h : Angle N c s)
    (p : V K) : turn N a c s (turn N a c (-s) p) = p := by
  have w := inv_mul hN
  have g := sine_sq hN h
  generalize hw : Num.inv N = m at *
  have key : ∀ (u ax : K), c * (c * u) + s * s * (dot a a * u - dot a p * ax)
      + dot a p * ax * (2 * c * ((1 - c) * m) + (1 - c) * m * ((1 - c) * m) * dot a a) = u := by
    intro u ax
    rw [ha, g]
    have e1 := mulEQ w ((1 - c * c) * u)
    have e2 := mulEQ w ((1 - c) * (1 - c) * m * (dot a p * ax))
    lin [e1, e2]
  refine ext ?_ ?_ ?_
  · rw [← key p.x a.x]; simp only [turn, dot, cross, scale, sub, hw]; ring
  · rw [← key p.y a.y]; simp only [turn, dot, cross, scale, sub, hw]; ring
  · rw [← key p.z a.z]; simp only [turn, dot, cross, scale, sub, hw]; ring

theorem neg_neg' (s : K) : - - s = s := by ring

theorem turn_forth {N c s : K} {a : V K} (hN : N ≠ 0) (ha : dot a a = N) (h : Angle N c s)
    (p : V K) : turn N a c (-s) (turn N a c s p) = p := by
  have e := turn_back hN ha (angle_neg h) p
  rwa [neg_neg'] at e

/-- Turning a point back against an axis is the same as turning the axis. -/
theorem dot_turn {N c s : K} {a : V K} (hN : N ≠ 0) (ha : dot a a = N) (h : Angle N c s)
    (p b : V K) : dot (turn N a c (-s) p) b = dot p (turn N a c s b) := by
  rw [← turn_dot hN ha h (turn N a c (-s) p) b, turn_back hN ha h]

theorem turn_scale (N : K) (a : V K) (c s e : K) (p : V K) :
    turn N a c s (scale e p) = scale e (turn N a c s p) := by
  refine ext ?_ ?_ ?_ <;> · vec

/-! ## Circles on the ball -/

/-- A cut of the unit ball: the circle of points `p` with `p · axis = height`. -/
structure Cut (K : Type) where
  axis : V K
  height : K

/-- `p` is a point of the unit sphere on the circle of `q`. -/
def On (q : Cut K) (p : V K) : Prop := dot p p = 1 ∧ dot p q.axis = q.height

/-- `p` is a point of the unit sphere strictly inside the cap of `q`. -/
def Cap (q : Cut K) (p : V K) : Prop := dot p p = 1 ∧ q.height < dot p q.axis

/-- Two cuts are the same circle. The axis may be reversed together with the height. -/
def Same (q r : Cut K) : Prop :=
  ∃ e : K, (e = 1 ∨ e = -1) ∧ q.axis = scale e r.axis ∧ q.height = e * r.height

theorem same_on {q r : Cut K} (h : Same q r) {p : V K} (g : On q p) : On r p := by
  obtain ⟨e, he, h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  refine ⟨g1, ?_⟩
  have f : dot p (scale e r.axis) = e * dot p r.axis := by vec
  rw [h1, h2, f] at g2
  rcases he with he | he <;> subst he <;> lin [g2]

/-- **Three points fix a circle.** Two circles on the sphere whose axes have the same length and which
share three different points are equal. -/
theorem three_points {N : K} (hN : N ≠ 0) {q r : Cut K} (hq : dot q.axis q.axis = N)
    (hr : dot r.axis r.axis = N) {x y z : V K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (qx : On q x) (qy : On q y) (qz : On q z) (rx : On r x) (ry : On r y) (rz : On r z) :
    Same q r := by
  obtain ⟨xx, qx⟩ := qx
  obtain ⟨yy, qy⟩ := qy
  obtain ⟨zz, qz⟩ := qz
  have rx := rx.2
  have ry := ry.2
  have rz := rz.2
  generalize ha : q.axis = a at *
  generalize hb : r.axis = b at *
  -- the two sides of the triangle and the direction across both
  let u := sub y x
  let v := sub z x
  let n := cross u v
  have au : dot a u = 0 := by
    have : dot a u = dot y a - dot x a := by simp only [u]; vec
    rw [this]; lin [qx, qy]
  have av : dot a v = 0 := by
    have : dot a v = dot z a - dot x a := by simp only [v]; vec
    rw [this]; lin [qx, qz]
  have bu : dot b u = 0 := by
    have : dot b u = dot y b - dot x b := by simp only [u]; vec
    rw [this]; lin [rx, ry]
  have bv : dot b v = 0 := by
    have : dot b v = dot z b - dot x b := by simp only [v]; vec
    rw [this]; lin [rx, rz]
  -- an axis across both sides is a multiple of `n`
  have along : ∀ a : V K, dot a a = N → dot a u = 0 → dot a v = 0 →
      scale N n = scale (dot a n) a := by
    intro a ha h1 h2
    have e : ∀ t : V K, cross t (scale 1 n) = sub (scale (dot t v) u) (scale (dot t u) v) := by
      intro t
      refine ext ?_ ?_ ?_ <;> · simp only [n]; vec
    have f := e a
    rw [h1, h2] at f
    have fx : (cross a n).x = 0 := by
      have := congrArg V.x f; simp only [cross, scale, sub] at this ⊢; lin [this]
    have fy : (cross a n).y = 0 := by
      have := congrArg V.y f; simp only [cross, scale, sub] at this ⊢; lin [this]
    have fz : (cross a n).z = 0 := by
      have := congrArg V.z f; simp only [cross, scale, sub] at this ⊢; lin [this]
    simp only [cross] at fx fy fz
    rw [← ha]
    refine ext ?_ ?_ ?_ <;> simp only [scale, dot]
    · lin [mulEQ fy a.z, mulEQ fz a.y]
    · lin [mulEQ fx a.z, mulEQ fz a.x]
    · lin [mulEQ fx a.y, mulEQ fy a.x]
  have na := along a hq au av
  have nb := along b hr bu bv
  -- the three points are not on one line
  have nn : n ≠ ⟨0, 0, 0⟩ := by
    intro h
    have uu : dot u u + 2 * dot x u = 0 := by
      have : dot u u + 2 * dot x u = dot y y - dot x x := by simp only [u]; vec
      rw [this]; lin [xx, yy]
    have vv : dot v v + 2 * dot x v = 0 := by
      have : dot v v + 2 * dot x v = dot z z - dot x x := by simp only [v]; vec
      rw [this]; lin [xx, zz]
    have hx := congrArg V.x h
    have hy := congrArg V.y h
    have hz := congrArg V.z h
    dsimp only at hx hy hz
    have lag : dot u u * dot v v - dot u v * dot u v = n.x * n.x + n.y * n.y + n.z * n.z := by
      simp only [n]; vec
    have across : ∀ t : V K, dot u u * dot t v - dot u v * dot t u =
        n.x * (u.y * t.z - u.z * t.y) + n.y * (u.z * t.x - u.x * t.z) + n.z * (u.x * t.y - u.y * t.x) := by
      intro t; simp only [n]; vec
    have e1 := across x
    rw [hx, hy, hz] at e1 lag
    have u0 : dot u u ≠ 0 := by
      intro k
      have := zero_of_dot k
      have kx := congrArg V.x this
      have ky := congrArg V.y this
      have kz := congrArg V.z this
      simp only [u, sub] at kx ky kz
      exact hxy (ext (by lin [kx]) (by lin [ky]) (by lin [kz]))
    have e2 : dot u u * dot v v = dot u u * dot u v := by
      lin [e1, mulEQ uu (dot u v), mulEQ vv (dot u u)]
    have e3 := eq_of_mul u0 e2
    have v0 : dot v v ≠ 0 := by
      intro k
      have := zero_of_dot k
      have kx := congrArg V.x this
      have ky := congrArg V.y this
      have kz := congrArg V.z this
      simp only [v, sub] at kx ky kz
      exact hxz (ext (by lin [kx]) (by lin [ky]) (by lin [kz]))
    have e4 : dot v v * dot u u = dot v v * dot v v := by
      rw [← e3] at lag
      lin [lag]
    have e5 := eq_of_mul v0 e4
    have e6 : dot (sub u v) (sub u v) = 0 := by
      have : dot (sub u v) (sub u v) = dot u u + dot v v - 2 * dot u v := by vec
      rw [this]; lin [e3, e5]
    have := zero_of_dot e6
    have kx := congrArg V.x this
    have ky := congrArg V.y this
    have kz := congrArg V.z this
    simp only [u, v, sub] at kx ky kz
    exact hyz (ext (by lin [kx]) (by lin [ky]) (by lin [kz]))
  have ab : scale (dot a n) a = scale (dot b n) b := na.symm.trans nb
  have an0 : dot a n ≠ 0 := by
    intro k
    rw [k] at na
    apply nn
    have kx := congrArg V.x na
    have ky := congrArg V.y na
    have kz := congrArg V.z na
    simp only [scale] at kx ky kz
    refine ext (eq_of_mul hN ?_) (eq_of_mul hN ?_) (eq_of_mul hN ?_)
    · show N * n.x = N * 0; lin [kx]
    · show N * n.y = N * 0; lin [ky]
    · show N * n.z = N * 0; lin [kz]
  have kx := congrArg V.x ab
  have ky := congrArg V.y ab
  have kz := congrArg V.z ab
  simp only [scale] at kx ky kz
  have sq : dot a n * dot a n = dot b n * dot b n := by
    have h1 : dot (scale (dot a n) a) (scale (dot a n) a) = dot a n * dot a n * dot a a := by
      generalize dot a n = l; vec
    have h2 : dot (scale (dot b n) b) (scale (dot b n) b) = dot b n * dot b n * dot b b := by
      generalize dot b n = l; vec
    rw [ab, h2, hq, hr] at h1
    apply eq_of_mul hN
    lin [h1]
  have split : dot b n = dot a n ∨ dot b n = -dot a n := by
    have e : (dot b n - dot a n) * (dot b n + dot a n) = 0 := by lin [sq]
    rcases Classical.em (dot b n - dot a n = 0) with h | h
    · exact .inl (by lin [h])
    · refine .inr ?_
      have : dot b n + dot a n = 0 := Classical.byContradiction fun k => mul_ne h k e
      lin [this]
  have finish : ∀ e : K, (e = 1 ∨ e = -1) → dot b n = e * dot a n → Same q r := by
    intro e he h
    rw [h] at kx ky kz
    have hab : a = scale e b := by
      refine ext (eq_of_mul an0 ?_) (eq_of_mul an0 ?_) (eq_of_mul an0 ?_) <;> simp only [scale]
      · lin [kx]
      · lin [ky]
      · lin [kz]
    refine ⟨e, he, by rw [ha, hb]; exact hab, ?_⟩
    rw [← qx, ← rx, hab]
    vec
  rcases split with h | h
  · exact finish 1 (.inl rfl) (by rw [h]; ring)
  · exact finish (-1) (.inr rfl) (by rw [h]; ring)

/-! ## Many points on an arc -/

theorem mul_nn {a b : K} (h : 0 ≤ a) (g : 0 ≤ b) : 0 ≤ a * b := Num.mul_nonneg' _ _ h g

theorem inv_pos {a : K} (h : 0 < a) : 0 < Num.inv a := by
  intro g
  have e := inv_mul (ne_of_lt h).symm
  have k := mul_le_left (le_of_lt h) g
  have l := zero_lt_one (R := K)
  lin [e, k, l]

theorem nat_lt_ne {m n : Nat} (h : m < n) : (nat m : K) ≠ nat n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rw [nat_add]
  have g := nat_pos (R := K) k
  intro e
  lin [g, e]

theorem nat_inj {m n : Nat} (h : (nat m : K) = nat n) : m = n := by
  rcases Nat.lt_trichotomy m n with g | g | g
  · exact absurd h (nat_lt_ne g)
  · exact g
  · exact absurd h.symm (nat_lt_ne g)

/-- A polynomial that is positive at zero stays positive for small arguments. -/
theorem small {d : K} (hd : 0 < d) (B C : K) :
    ∃ r, 0 < r ∧ ∀ t, 0 < t → t ≤ r → 0 < d + t * B + t * t * C := by
  let M := 1 + B * B + C * C
  have b2 := sq_nonneg B
  have c2 := sq_nonneg C
  have hM : 0 < 2 * M + d := by
    have := zero_lt_one (R := K)
    simp only [M]; lin
  refine ⟨d * Num.inv (2 * M + d), ?_, ?_⟩
  · have := mul_lt_left hd (inv_pos hM)
    rwa [mul_zero] at this
  · intro t t0 ht
    have e := mul_le_left (le_of_lt hM) ht
    have w := inv_mul (ne_of_lt hM).symm
    have f : (2 * M + d) * t ≤ d := by lin [e, mulEQ w d]
    have Mb : 0 ≤ B + M := by
      have h := sq_nonneg (2 * B + 1)
      have := zero_lt_one (R := K)
      simp only [M]; lin [h]
    have Mc : 0 ≤ C + M := by
      have h := sq_nonneg (2 * C + 1)
      have := zero_lt_one (R := K)
      simp only [M]; lin [h]
    have M0 : 0 ≤ M := by
      have := zero_lt_one (R := K)
      simp only [M]; lin
    have tp := le_of_lt t0
    have t1 : t ≤ 1 := by
      rcases lt_or_ge 1 t with h | h
      · have k1 := mul_lt_left hd h
        have k2 := mul_nn M0 tp
        exact absurd k1 (by
          intro _
          lin [f, k1, k2])
      · exact h
    have g1 := mul_nn tp Mb
    have g2 := mul_nn (mul_nn tp tp) Mc
    have g3 := mul_nn (mul_nn tp M0) (sub_nonneg t1)
    have g4 := mul_lt_left hd t0
    lin only [f, g1, g2, g3, g4]

/-- An angle is determined by where it takes one point off the axis. -/
theorem turn_inj {N c s c' s' : K} {b p : V K} (hN : N ≠ 0) (hb : dot b b = N)
    (off : N * dot p p - dot b p * dot b p ≠ 0)
    (h : turn N b c s p = turn N b c' s' p) : c = c' ∧ s = s' := by
  have w := inv_mul hN
  have h1 := congrArg (fun v => dot v p) h
  have h2 := congrArg (fun v => dot v (cross b p)) h
  have e1 : ∀ c s : K, N * dot (turn N b c s p) p =
      c * (N * dot p p) + N * Num.inv N * ((1 - c) * (dot b p * dot b p)) := by
    intro c s; vec
  have e2 : ∀ c s : K, dot (turn N b c s p) (cross b p) =
      s * (dot b b * dot p p - dot b p * dot b p) := by
    intro c s; vec
  dsimp only at h1 h2
  rw [e2, e2, hb] at h2
  have h1 : N * dot (turn N b c s p) p = N * dot (turn N b c' s' p) p := by rw [h1]
  rw [e1, e1, w] at h1
  exact ⟨eq_of_mul off (by lin [h1]), eq_of_mul off (by lin [h2])⟩

theorem axis_pos {N : K} {b : V K} (hN : N ≠ 0) (hb : dot b b = N) : 0 < N := by
  have h1 := sq_nonneg b.x
  have h2 := sq_nonneg b.y
  have h3 := sq_nonneg b.z
  intro h
  apply hN
  unfold dot at hb
  lin

/-- A circle that enters an open cap has infinitely many points there. -/
theorem many_points {N : K} (hN : N ≠ 0) {i j : Cut K} (hj : dot j.axis j.axis = N)
    (proper : j.height * j.height < N) {p : V K} (on : On j p) (cap : Cap i p) :
    ∃ f : Nat → V K, (∀ n, On j (f n) ∧ Cap i (f n)) ∧ ∀ m n, f m = f n → m = n := by
  obtain ⟨pp, pj⟩ := on
  have cap := cap.2
  have N0 := axis_pos hN hj
  have w := inv_mul hN
  obtain ⟨r, r0, hr⟩ := small (pos_sub cap) (2 * dot (cross j.axis p) i.axis)
    (2 * (j.height * dot j.axis i.axis) - N * dot p i.axis - N * i.height)
  let t : Nat → K := fun n => r * Num.inv (nat (n + 1))
  let D : Nat → K := fun n => 1 + N * (t n * t n)
  let c : Nat → K := fun n => (1 - N * (t n * t n)) * Num.inv (D n)
  let s : Nat → K := fun n => 2 * t n * Num.inv (D n)
  have t0 : ∀ n, 0 < t n := by
    intro n
    have := mul_lt_left r0 (inv_pos (nat_pos (R := K) n))
    rwa [mul_zero] at this
  have t1 : ∀ n, t n ≤ r := by
    intro n
    have a1 := inv_mul (ne_of_lt (nat_pos (R := K) n)).symm
    have a2 := nat_nonneg (R := K) n
    have a3 := le_of_lt (inv_pos (nat_pos (R := K) n))
    have a4 := mul_nn a2 a3
    have a5 : (nat (n + 1) : K) = nat n + 1 := by rw [one_eq]; rfl
    rw [a5] at a1 a3 a4
    have a6 : Num.inv (nat n + 1 : K) ≤ 1 := by lin only [a1, a4]
    have a7 := mul_le_left (le_of_lt r0) a6
    simp only [t, a5]
    lin only [a7]
  have D0 : ∀ n, 0 < D n := by
    intro n
    have a1 := mul_nn (le_of_lt N0) (sq_nonneg (t n))
    have a2 := zero_lt_one (R := K)
    simp only [D]; lin only [a1, a2]
  have Dw : ∀ n, D n * Num.inv (D n) = 1 := fun n => inv_mul (ne_of_lt (D0 n)).symm
  have ang : ∀ n, Angle N (c n) (s n) := by
    intro n
    unfold Angle
    have e : c n * c n + N * (s n * s n) = (D n * Num.inv (D n)) * (D n * Num.inv (D n)) := by
      simp only [c, s]
      generalize Num.inv (D n) = m
      simp only [D]; ring
    rw [e, Dw n]; ring
  refine ⟨fun n => turn N j.axis (c n) (s n) p, fun n => ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · show dot (turn N j.axis (c n) (s n) p) (turn N j.axis (c n) (s n) p) = 1
    rw [turn_dot hN hj (ang n), pp]
  · show dot (turn N j.axis (c n) (s n) p) j.axis = j.height
    have e := turn_dot hN hj (ang n) p j.axis
    rw [turn_axis _ _ hN hj] at e
    rw [e, pj]
  · show dot (turn N j.axis (c n) (s n) p) (turn N j.axis (c n) (s n) p) = 1
    rw [turn_dot hN hj (ang n), pp]
  · show i.height < dot (turn N j.axis (c n) (s n) p) i.axis
    have g := hr (t n) (t0 n) (t1 n)
    have g := mul_lt_left (inv_pos (D0 n)) g
    rw [mul_zero] at g
    have e : Num.inv (D n) * (dot p i.axis - i.height + t n * (2 * dot (cross j.axis p) i.axis)
          + t n * t n * (2 * (j.height * dot j.axis i.axis) - N * dot p i.axis - N * i.height)) =
        dot (turn N j.axis (c n) (s n) p) i.axis - i.height := by
      have k : (1 - c n) * Num.inv N = 2 * (t n * t n) * Num.inv (D n) := by
        have a1 := Dw n
        have a2 : 1 - c n = 2 * N * (t n * t n) * Num.inv (D n) := by
          simp only [c]
          generalize Num.inv (D n) = m at *
          simp only [D] at a1
          lin only [a1]
        rw [a2]
        generalize Num.inv (D n) = m at *
        lin only [mulEQ w (2 * (t n * t n) * m)]
      have e1 : dot (turn N j.axis (c n) (s n) p) i.axis = c n * dot p i.axis
          + s n * dot (cross j.axis p) i.axis
          + (1 - c n) * Num.inv N * (dot p j.axis * dot j.axis i.axis) := by vec
      rw [e1, k, pj]
      have a1 := mulEQ (Dw n) i.height
      simp only [c, s]
      generalize Num.inv (D n) = m at *
      simp only [D] at a1
      generalize dot (cross j.axis p) i.axis = l at *
      lin only [a1]
    rw [e] at g
    lin only [g]
  · intro m n h
    have off : N * dot p p - dot j.axis p * dot j.axis p ≠ 0 := by
      rw [dot_comm j.axis p, pp, pj]
      intro e
      lin only [e, proper]
    obtain ⟨h1, h2⟩ := turn_inj hN hj off h
    have half : ∀ n, s n = t n * (1 + c n) ∧ 1 + c n = 2 * Num.inv (D n) := by
      intro n
      have a1 := Dw n
      have : 1 + c n = 2 * Num.inv (D n) := by
        simp only [c]
        generalize Num.inv (D n) = m at *
        simp only [D] at a1
        lin only [a1]
      refine ⟨?_, this⟩
      rw [this]; simp only [s]; ring
    have h3 := (half m).1
    rw [h1, h2, (half n).1] at h3
    have h4 : 1 + c n ≠ 0 := by
      rw [(half n).2]
      have := inv_pos (D0 n)
      intro e
      lin only [e, this]
    have h5 : t n = t m := eq_of_mul h4 (by lin only [h3])
    have h6 : Num.inv (nat (n + 1) : K) = Num.inv (nat (m + 1)) := eq_of_mul (ne_of_lt r0).symm h5
    have b1 := inv_mul (ne_of_lt (nat_pos (R := K) n)).symm
    have b2 := inv_mul (ne_of_lt (nat_pos (R := K) m)).symm
    have b3 : Num.inv (nat (n + 1) : K) ≠ 0 := (ne_of_lt (inv_pos (nat_pos n))).symm
    have h7 : (nat (m + 1) : K) = nat (n + 1) := by
      apply eq_of_mul b3
      rw [← h6] at b2
      lin only [b1, b2]
    have := nat_inj h7
    omega

/-- If each of infinitely many points lies on one of finitely many circles, then one of the circles
carries three of them. -/
theorem three_on_one (Q : List (Cut K)) : ∀ f : Nat → V K, (∀ n, ∃ q ∈ Q, On q (f n)) →
    ∃ q ∈ Q, ∃ k l m, k < l ∧ l < m ∧ On q (f k) ∧ On q (f l) ∧ On q (f m) := by
  induction Q with
  | nil =>
    intro f h
    obtain ⟨q, hq, _⟩ := h 0
    exact nomatch hq
  | cons q Q ih =>
    intro f h
    rcases Classical.em (∀ M, ∃ n, M ≤ n ∧ On q (f n)) with g | g
    · obtain ⟨k, _, hk⟩ := g 0
      obtain ⟨l, kl, hl⟩ := g (k + 1)
      obtain ⟨m, lm, hm⟩ := g (l + 1)
      exact ⟨q, List.mem_cons_self _ _, k, l, m, by omega, by omega, hk, hl, hm⟩
    · obtain ⟨M, hM⟩ := Classical.not_forall.mp g
      obtain ⟨r, hr, k, l, m, kl, lm, a, b, c⟩ := ih (fun n => f (n + M)) (by
        intro n
        obtain ⟨r, hr, on⟩ := h (n + M)
        rcases List.mem_cons.mp hr with e | e
        · subst e
          exact absurd ⟨n + M, Nat.le_add_left _ _, on⟩ hM
        · exact ⟨r, e, on⟩)
      exact ⟨r, List.mem_cons_of_mem _ hr, k + M, l + M, m + M, by omega, by omega, a, b, c⟩

/-! ## Positions, and when a turn is open -/

/-- The walls at the start: all circles run through. -/
def start (cuts : List (Cut K)) (p : V K) : Prop := ∃ q ∈ cuts, On q p

/-- The walls after turn `i`. A point in the cap is a wall if the point it came from was one. -/
def after (N : K) (W : V K → Prop) (i : Cut K) (c s : K) (p : V K) : Prop :=
  (Cap i p ∧ W (turn N i.axis c (-s) p)) ∨ (¬ Cap i p ∧ W p)

/-- Turn `j` is open: its whole circle is wall, so it passes through no piece. -/
def Open (W : V K → Prop) (j : Cut K) : Prop := ∀ p, On j p → W p

/-- Circle `j` has a point strictly inside cap `i`. -/
def Enters (j i : Cut K) : Prop := ∃ p, On j p ∧ Cap i p

/-- The walls lie on the circles of a list. -/
def Covered (W : V K → Prop) (Q : List (Cut K)) : Prop := ∀ p, W p → ∃ q ∈ Q, On q p

/-- The circle `q` after a turn about the axis of `i`. -/
def moved (N : K) (i : Cut K) (c s : K) (q : Cut K) : Cut K := ⟨turn N i.axis c s q.axis, q.height⟩

/-- A usable cut: an axis of squared length `N` and a circle that is not a single point. -/
structure Good (N : K) (q : Cut K) : Prop where
  size : dot q.axis q.axis = N
  proper : q.height * q.height < N

theorem on_moved {N c s : K} {i q : Cut K} (hN : N ≠ 0) (hi : dot i.axis i.axis = N)
    (h : Angle N c s) (p : V K) : On (moved N i c s q) p ↔ On q (turn N i.axis c (-s) p) := by
  unfold On moved
  dsimp only
  rw [turn_dot hN hi (angle_neg h) p p, dot_turn hN hi h p q.axis]

theorem cap_back {N c s : K} {i : Cut K} (hN : N ≠ 0) (hi : dot i.axis i.axis = N)
    (h : Angle N c s) (p : V K) : Cap i (turn N i.axis c (-s) p) ↔ Cap i p := by
  unfold Cap
  rw [turn_dot hN hi (angle_neg h) p p, dot_turn hN hi h, turn_axis _ _ hN hi]

theorem same_symm {q r : Cut K} (h : Same q r) : Same r q := by
  obtain ⟨e, he, h1, h2⟩ := h
  refine ⟨e, he, ?_, ?_⟩
  · rw [h1]
    rcases he with he | he <;> subst he <;> refine ext ?_ ?_ ?_ <;> vec
  · rw [h2]
    rcases he with he | he <;> subst he <;> ring

theorem scale_scale (e : K) (he : e = 1 ∨ e = -1) (a : V K) : scale e (scale e a) = a := by
  rcases he with he | he <;> subst he <;> refine ext ?_ ?_ ?_ <;> vec

/-- **The list, in any position.** The walls lie on finitely many circles. Turn `i` goes by some
angle. If afterwards the part of circle `j` inside cap `i` is wall, then the turn has carried one of
the finitely many circles exactly onto circle `j`. -/
theorem stop_carries {N c s : K} (hN : N ≠ 0) {W : V K → Prop} {Q : List (Cut K)}
    (cover : Covered W Q) (sizes : ∀ q ∈ Q, dot q.axis q.axis = N) {i j : Cut K}
    (hi : dot i.axis i.axis = N) (hj : Good N j) (h : Angle N c s) (enters : Enters j i)
    (fits : ∀ p, On j p → Cap i p → after N W i c s p) :
    ∃ q ∈ Q, Same (moved N i c s q) j := by
  obtain ⟨p, on, cap⟩ := enters
  obtain ⟨f, hf, inj⟩ := many_points hN hj.size hj.proper on cap
  let g : Nat → V K := fun n => turn N i.axis c (-s) (f n)
  have wall : ∀ n, ∃ q ∈ Q, On q (g n) := by
    intro n
    rcases fits _ (hf n).1 (hf n).2 with k | k
    · exact cover _ k.2
    · exact absurd (hf n).2 k.1
  obtain ⟨q, hq, k, l, m, kl, lm, a1, a2, a3⟩ := three_on_one Q g wall
  let j' : Cut K := ⟨turn N i.axis c (-s) j.axis, j.height⟩
  have on' : ∀ n, On j' (g n) := by
    intro n
    have e := (hf n).1
    refine ⟨?_, ?_⟩
    · rw [turn_dot hN hi (angle_neg h)]; exact e.1
    · show dot (turn N i.axis c (-s) (f n)) (turn N i.axis c (-s) j.axis) = j.height
      rw [turn_dot hN hi (angle_neg h)]; exact e.2
  have ne : ∀ {m n}, m < n → g m ≠ g n := by
    intro m n lt e
    have e := congrArg (turn N i.axis c s) e
    simp only [g] at e
    rw [turn_back hN hi h, turn_back hN hi h] at e
    have := inj _ _ e
    omega
  have sj : dot j'.axis j'.axis = N := by
    show dot (turn N i.axis c (-s) j.axis) (turn N i.axis c (-s) j.axis) = N
    rw [turn_dot hN hi (angle_neg h)]; exact hj.size
  obtain ⟨e, he, h1, h2⟩ := three_points hN (sizes q hq) sj (ne kl) (ne (Nat.lt_trans kl lm)) (ne lm)
    a1 a2 a3 (on' k) (on' l) (on' m)
  refine ⟨q, hq, e, he, ?_, h2⟩
  show turn N i.axis c s q.axis = scale e j.axis
  rw [h1, turn_scale]
  show scale e (turn N i.axis c s (turn N i.axis c (-s) j.axis)) = _
  rw [turn_back hN hi h]

/-- **The exact test in any position.** After turn `i`, turn `j` is open exactly when the part of
circle `j` outside cap `i` was wall, and one of the present circles is carried onto circle `j` and its
part inside cap `i` was wall. -/
theorem next_exact {N c s : K} (hN : N ≠ 0) {W : V K → Prop} {Q : List (Cut K)}
    (cover : Covered W Q) (sizes : ∀ q ∈ Q, dot q.axis q.axis = N) {i j : Cut K}
    (hi : dot i.axis i.axis = N) (hj : Good N j) (h : Angle N c s) (enters : Enters j i) :
    Open (after N W i c s) j ↔
      (∀ p, On j p → ¬ Cap i p → W p) ∧
      ∃ q ∈ Q, Same (moved N i c s q) j ∧ ∀ p, On q p → Cap i p → W p := by
  constructor
  · intro o
    refine ⟨fun p on out => ?_, ?_⟩
    · rcases o p on with k | k
      · exact absurd k.1 out
      · exact k.2
    · obtain ⟨q, hq, sm⟩ := stop_carries hN cover sizes hi hj h enters (fun p on _ => o p on)
      refine ⟨q, hq, sm, fun p on cap => ?_⟩
      have back := turn_forth hN hi h p
      have on' : On j (turn N i.axis c s p) := by
        apply same_on sm
        rw [on_moved hN hi h, back]; exact on
      have cap' : Cap i (turn N i.axis c s p) := by
        rw [← cap_back hN hi h, back]; exact cap
      rcases o _ on' with k | k
      · rw [back] at k; exact k.2
      · exact absurd cap' k.1
  · rintro ⟨out, q, _, sm, ins⟩ p on
    rcases Classical.em (Cap i p) with cap | cap
    · refine .inl ⟨cap, ins _ ?_ ?_⟩
      · rw [← on_moved hN hi h]; exact same_on (same_symm sm) on
      · rw [cap_back hN hi h]; exact cap
    · exact .inr ⟨cap, out p on cap⟩

theorem start_covered (cuts : List (Cut K)) : Covered (start cuts) cuts := fun _ h => h

/-- **From the start the list is exact.** Turn `j` is open after turn `i` exactly when the turn carries
one of the circles of the puzzle onto circle `j`. No condition on arcs is left. -/
theorem start_exact {N c s : K} (hN : N ≠ 0) {cuts : List (Cut K)} (good : ∀ q ∈ cuts, Good N q)
    {i j : Cut K} (hi : i ∈ cuts) (hj : j ∈ cuts) (h : Angle N c s) (enters : Enters j i) :
    Open (after N (start cuts) i c s) j ↔ ∃ q ∈ cuts, Same (moved N i c s q) j := by
  rw [next_exact hN (start_covered cuts) (fun q hq => (good q hq).size) (good i hi).size (good j hj) h
    enters]
  constructor
  · rintro ⟨_, q, hq, sm, _⟩; exact ⟨q, hq, sm⟩
  · rintro ⟨q, hq, sm⟩
    exact ⟨fun p on _ => ⟨j, hj, on⟩, q, hq, sm, fun p on _ => ⟨q, hq, on⟩⟩

/-! ## Reading the angle from the axes -/

/-- `q` can be carried to `j` about `a` with the sign `e`, and `c`, `s` is the angle between the two
axes as seen along `a`. Nothing here mentions a turn or a piece. -/
def Read (N : K) (a : V K) (q j : Cut K) (c s : K) : Prop :=
  ∃ e : K, (e = 1 ∨ e = -1) ∧ q.height = e * j.height ∧ dot a q.axis = e * dot a j.axis ∧
    (N * N - dot a q.axis * dot a q.axis) * c =
      N * (e * dot q.axis j.axis) - dot a q.axis * dot a q.axis ∧
    (N * N - dot a q.axis * dot a q.axis) * s = e * dot a (cross q.axis j.axis)

theorem lagrange (a b : V K) :
    dot (cross a b) (cross a b) = dot a a * dot b b - dot a b * dot a b := by vec

/-- Two axes of equal length are parallel exactly when this number is zero. -/
theorem room {N : K} (hN : N ≠ 0) {a b : V K} (ha : dot a a = N) (hb : dot b b = N)
    (h1 : a ≠ b) (h2 : a ≠ scale (-1) b) : N * N - dot a b * dot a b ≠ 0 := by
  intro h
  have l := lagrange a b
  rw [ha, hb, h] at l
  have z := zero_of_dot l
  have zx := congrArg V.x z
  have zy := congrArg V.y z
  have zz := congrArg V.z z
  simp only [cross] at zx zy zz
  have key : scale N b = scale (dot a b) a := by
    rw [← ha]
    refine ext ?_ ?_ ?_ <;> simp only [scale, dot]
    · lin only [mulEQ zy a.z, mulEQ zz a.y]
    · lin only [mulEQ zx a.z, mulEQ zz a.x]
    · lin only [mulEQ zx a.y, mulEQ zy a.x]
  have sq : (N - dot a b) * (N + dot a b) = 0 := by lin only [h]
  have kx := congrArg V.x key
  have ky := congrArg V.y key
  have kz := congrArg V.z key
  simp only [scale] at kx ky kz
  rcases Classical.em (N - dot a b = 0) with k | k
  · apply h1
    have k : dot a b = N := by lin only [k]
    rw [k] at kx ky kz
    exact ext (eq_of_mul hN kx.symm) (eq_of_mul hN ky.symm) (eq_of_mul hN kz.symm)
  · apply h2
    have k : N + dot a b = 0 := Classical.byContradiction fun g => mul_ne k g sq
    have k : dot a b = -N := by lin only [k]
    rw [k] at kx ky kz
    refine ext (eq_of_mul hN ?_) (eq_of_mul hN ?_) (eq_of_mul hN ?_) <;> simp only [scale]
    · lin only [kx]
    · lin only [ky]
    · lin only [kz]

/-- **The protractor rule.** A turn by the angle `c`, `s` about `i` carries circle `q` onto circle `j`
exactly when the two axes have equal distance from the axis of `i` and equal depth, and the angle
between them around that axis is `c`, `s`. -/
theorem carries_iff_read {N c s : K} (hN : N ≠ 0) {i q j : Cut K} (hi : dot i.axis i.axis = N)
    (hq : dot q.axis q.axis = N) (hj : dot j.axis j.axis = N)
    (off1 : i.axis ≠ j.axis) (off2 : i.axis ≠ scale (-1) j.axis) (h : Angle N c s) :
    Same (moved N i c s q) j ↔ Read N i.axis q j c s := by
  have w := inv_mul hN
  have rm := room hN hi hj off1 off2
  generalize ha : i.axis = a at *
  have proj : dot a (turn N a c s q.axis) = dot a q.axis := by
    have e := turn_dot hN hi h a q.axis
    rwa [turn_axis _ _ hN hi] at e
  have e1 : N * dot (turn N a c s q.axis) q.axis = c * (N * dot q.axis q.axis)
      + N * Num.inv N * ((1 - c) * (dot a q.axis * dot a q.axis)) := by vec
  have e2 : dot (turn N a c s q.axis) (cross a q.axis) =
      s * (dot a a * dot q.axis q.axis - dot a q.axis * dot a q.axis) := by vec
  rw [w, hq] at e1
  rw [hi, hq] at e2
  constructor
  · rintro ⟨e, he, h1, h2⟩
    have h1 : turn N a c s q.axis = scale e j.axis := by
      have : turn N i.axis c s q.axis = scale e j.axis := h1
      rwa [ha] at this
    rw [h1] at proj e1 e2
    refine ⟨e, he, h2, ?_, ?_, ?_⟩
    · rw [← proj]; vec
    · have k : dot (scale e j.axis) q.axis = e * dot q.axis j.axis := by vec
      rw [k] at e1
      lin only [e1]
    · have k : dot (scale e j.axis) (cross a q.axis) = e * dot a (cross q.axis j.axis) := by vec
      rw [k] at e2
      lin only [e2]
  · rintro ⟨e, he, h2, h3, h4, h5⟩
    refine ⟨e, he, ?_, h2⟩
    show turn N i.axis c s q.axis = scale e j.axis
    rw [ha]
    -- the difference is perpendicular to three independent directions
    let v := sub (turn N a c s q.axis) (scale e j.axis)
    have v1 : dot v a = 0 := by
      have k : dot v a = dot a (turn N a c s q.axis) - e * dot a j.axis := by
        simp only [v]; generalize turn N a c s q.axis = r; vec
      rw [k, proj, h3]; ring
    have v2 : dot v q.axis = 0 := by
      have k : dot v q.axis = dot (turn N a c s q.axis) q.axis - e * dot q.axis j.axis := by
        simp only [v]; generalize turn N a c s q.axis = r; vec
      rw [k]
      apply eq_of_mul hN
      lin only [e1, h4]
    have v3 : dot v (cross a q.axis) = 0 := by
      have k : dot v (cross a q.axis) = dot (turn N a c s q.axis) (cross a q.axis)
          - e * dot a (cross q.axis j.axis) := by
        simp only [v]; generalize turn N a c s q.axis = r; vec
      rw [k, e2]
      lin only [h5]
    have rm' : dot (cross a q.axis) (cross a q.axis) ≠ 0 := by
      rw [lagrange, hi, hq, h3]
      have k : e * dot a j.axis * (e * dot a j.axis) = dot a j.axis * dot a j.axis := by
        rcases he with he | he <;> subst he <;> ring
      rw [k]; exact rm
    have v0 : dot v v = 0 := by
      have k : dot (cross a q.axis) (cross a q.axis) * dot v v =
          dot v (cross a q.axis) * dot v (cross a q.axis)
          + dot v a * (dot v a * dot q.axis q.axis - dot v q.axis * dot a q.axis)
          + dot v q.axis * (dot v q.axis * dot a a - dot v a * dot a q.axis) := by
        generalize v = u; generalize q.axis = b; vec
      apply eq_of_mul rm'
      rw [k, v1, v2, v3]; ring
    have z := zero_of_dot v0
    have zx := congrArg V.x z
    have zy := congrArg V.y z
    have zz := congrArg V.z z
    simp only [v, sub] at zx zy zz
    exact ext (by lin only [zx]) (by lin only [zy]) (by lin only [zz])

/-- The start list, read from the axes and depths alone. -/
theorem start_read {N c s : K} (hN : N ≠ 0) {cuts : List (Cut K)} (good : ∀ q ∈ cuts, Good N q)
    {i j : Cut K} (hi : i ∈ cuts) (hj : j ∈ cuts) (off1 : i.axis ≠ j.axis)
    (off2 : i.axis ≠ scale (-1) j.axis) (h : Angle N c s) (enters : Enters j i) :
    Open (after N (start cuts) i c s) j ↔ ∃ q ∈ cuts, Read N i.axis q j c s := by
  rw [start_exact hN good hi hj h enters]
  constructor <;> rintro ⟨q, hq, k⟩ <;> refine ⟨q, hq, ?_⟩
  · exact (carries_iff_read hN (good i hi).size (good q hq).size (good j hj).size off1 off2 h).mp k
  · exact (carries_iff_read hN (good i hi).size (good q hq).size (good j hj).size off1 off2 h).mpr k

/-! ## The finite list -/

/-- The angle from `q` to `e * j` around the axis `a`. -/
def angleOf (N : K) (a : V K) (q j : Cut K) (e : K) : K × K :=
  let r := Num.inv (N * N - dot a q.axis * dot a q.axis)
  ((N * (e * dot q.axis j.axis) - dot a q.axis * dot a q.axis) * r,
    e * dot a (cross q.axis j.axis) * r)

/-- All angles between a present circle and a cut of the puzzle around the axis `a`. -/
def stopList (N : K) (a : V K) (Q cuts : List (Cut K)) : List (K × K) :=
  cuts.bind fun j => Q.bind fun q => [angleOf N a q j 1, angleOf N a q j (-1)]

theorem bind_length {A B : Type} (f : A → List B) (k : Nat) (h : ∀ a, (f a).length = k) :
    ∀ l : List A, (l.bind f).length = l.length * k
  | [] => by simp
  | a :: l => by
    rw [List.bind_cons, List.length_append, h, bind_length f k h l, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem stopList_length (N : K) (a : V K) (Q cuts : List (Cut K)) :
    (stopList N a Q cuts).length = cuts.length * (Q.length * 2) := by
  unfold stopList
  refine bind_length _ _ (fun j => ?_) cuts
  exact bind_length (fun q => [angleOf N a q j 1, angleOf N a q j (-1)]) 2 (fun _ => rfl) Q

/-- **Finitely many next stops.** In a position whose walls lie on the circles `Q`, the angles at which
turn `i` opens a turn that it can block all belong to one list that is computed from the axes. -/
theorem next_stops {N : K} (hN : N ≠ 0) {W : V K → Prop} {Q cuts : List (Cut K)}
    (cover : Covered W Q) (sizes : ∀ q ∈ Q, dot q.axis q.axis = N) (good : ∀ q ∈ cuts, Good N q)
    {i : Cut K} (hi : i ∈ cuts) {c s : K} (h : Angle N c s) {j : Cut K} (hj : j ∈ cuts)
    (off1 : i.axis ≠ j.axis) (off2 : i.axis ≠ scale (-1) j.axis) (enters : Enters j i)
    (fits : ∀ p, On j p → Cap i p → after N W i c s p) : (c, s) ∈ stopList N i.axis Q cuts := by
  obtain ⟨q, hq, sm⟩ := stop_carries hN cover sizes (good i hi).size (good j hj) h enters fits
  have rd := (carries_iff_read hN (good i hi).size (sizes q hq) (good j hj).size off1 off2 h).mp sm
  obtain ⟨e, he, _, h3, h4, h5⟩ := rd
  have rm := room hN (good i hi).size (good j hj).size off1 off2
  have k : e * dot i.axis j.axis * (e * dot i.axis j.axis) = dot i.axis j.axis * dot i.axis j.axis := by
    rcases he with he | he <;> subst he <;> ring
  rw [← k, ← h3] at rm
  have w := inv_mul rm
  have eq : (c, s) = angleOf N i.axis q j e := by
    unfold angleOf
    dsimp only
    rw [← h4, ← h5]
    generalize N * N - dot i.axis q.axis * dot i.axis q.axis = d at *
    refine Prod.ext ?_ ?_ <;> dsimp only
    · lin only [mulEQ w c]
    · lin only [mulEQ w s]
  unfold stopList
  refine List.mem_bind.mpr ⟨j, hj, List.mem_bind.mpr ⟨q, hq, ?_⟩⟩
  rw [eq]
  rcases he with he | he <;> subst he <;> simp

/-- The positions that a play of `n` turns can reach. Every turn is open when it is made and goes by
any angle. -/
inductive Reach (N : K) (cuts : List (Cut K)) : Nat → (V K → Prop) → Prop
  | start : Reach N cuts 0 (start cuts)
  | turn {n W i c s} : Reach N cuts n W → i ∈ cuts → Open W i → Angle N c s →
      Reach N cuts (n + 1) (after N W i c s)

/-- After `n` turns the walls lie on at most `m * 2 ^ n` circles. -/
theorem reach_covered {N : K} (hN : N ≠ 0) {cuts : List (Cut K)} (good : ∀ q ∈ cuts, Good N q)
    {n : Nat} {W : V K → Prop} (r : Reach N cuts n W) :
    ∃ Q : List (Cut K), Q.length = cuts.length * 2 ^ n ∧ (∀ q ∈ Q, dot q.axis q.axis = N) ∧
      Covered W Q := by
  induction r with
  | start => exact ⟨cuts, by simp, fun q hq => (good q hq).size, start_covered cuts⟩
  | @turn n W i c s _ hi _ h ih =>
    obtain ⟨Q, len, sizes, cover⟩ := ih
    refine ⟨Q ++ Q.map (moved N i c s), ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_map, len, Nat.pow_succ, ← Nat.mul_assoc]; omega
    · intro q hq
      rcases List.mem_append.mp hq with k | k
      · exact sizes q k
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp k
        show dot (turn N i.axis c s r.axis) (turn N i.axis c s r.axis) = N
        rw [turn_dot hN (good i hi).size h]; exact sizes r hr
    · rintro p (⟨_, k⟩ | ⟨_, k⟩)
      · obtain ⟨q, hq, on⟩ := cover _ k
        exact ⟨moved N i c s q, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)),
          (on_moved hN (good i hi).size h p).mpr on⟩
      · obtain ⟨q, hq, on⟩ := cover _ k
        exact ⟨q, List.mem_append.mpr (.inl hq), on⟩

/-- **Every reachable position has a finite list of next stops**, with at most `2 m² 2ⁿ` entries after
`n` turns, however these turns were stopped. -/
theorem reach_stops {N : K} (hN : N ≠ 0) {cuts : List (Cut K)} (good : ∀ q ∈ cuts, Good N q)
    {n : Nat} {W : V K → Prop} (r : Reach N cuts n W) {i : Cut K} (hi : i ∈ cuts) :
    ∃ L : List (K × K), L.length = cuts.length * (cuts.length * 2 ^ n * 2) ∧
      ∀ c s, Angle N c s → ∀ j ∈ cuts, i.axis ≠ j.axis → i.axis ≠ scale (-1) j.axis → Enters j i →
        Open (after N W i c s) j → (c, s) ∈ L := by
  obtain ⟨Q, len, sizes, cover⟩ := reach_covered hN good r
  refine ⟨stopList N i.axis Q cuts, by rw [stopList_length, len], ?_⟩
  intro c s h j hj off1 off2 enters o
  exact next_stops hN cover sizes good hi h hj off1 off2 enters (fun p on _ => o p on)

/-! ## The pairs without stops -/

/-- If circle `j` does not enter cap `i`, turn `i` has no effect on turn `j`. -/
theorem outside_free (N : K) (W : V K → Prop) {i j : Cut K} (c s : K) (h : ¬ Enters j i) :
    Open (after N W i c s) j ↔ Open W j := by
  have out : ∀ p, On j p → ¬ Cap i p := fun p on cap => h ⟨p, on, cap⟩
  constructor
  · intro o p on
    rcases o p on with k | k
    · exact absurd k.1 (out p on)
    · exact k.2
  · exact fun o p on => .inr ⟨out p on, o p on⟩

/-- If the two turns share their axis, turn `i` has no effect on turn `j`. -/
theorem axis_free {N c s : K} (hN : N ≠ 0) (W : V K → Prop) {i j : Cut K}
    (hi : dot i.axis i.axis = N) (h : Angle N c s) {e : K}
    (same : j.axis = scale e i.axis) : Open (after N W i c s) j ↔ Open W j := by
  have fix : ∀ c s, turn N i.axis c s j.axis = j.axis := by
    intro c s; rw [same, turn_scale, turn_axis _ _ hN hi]
  have on : ∀ p, On j (turn N i.axis c (-s) p) ↔ On j p := by
    intro p
    have e := on_moved (q := j) hN hi h p
    rw [← e]; unfold moved; rw [fix]
  constructor
  · intro o p hp
    rcases Classical.em (Cap i p) with cap | cap
    · have back := turn_forth hN hi h p
      have hp' : On j (turn N i.axis c s p) := by rw [← on, back]; exact hp
      have cap' : Cap i (turn N i.axis c s p) := by rw [← cap_back hN hi h, back]; exact cap
      rcases o _ hp' with k | k
      · rw [back] at k; exact k.2
      · exact absurd cap' k.1
    · rcases o p hp with k | k
      · exact absurd k.1 cap
      · exact k.2
  · intro o p hp
    rcases Classical.em (Cap i p) with cap | cap
    · exact .inl ⟨cap, o _ ((on p).mpr hp)⟩
    · exact .inr ⟨cap, o p hp⟩

/-! ## The Helicopter Cube

Twelve edge axes of a cube, as vectors like `(1, 1, 0)` of squared length 2, all with one depth. -/

def edge (h : K) (x y z : K) : Cut K := ⟨⟨x, y, z⟩, h⟩

/-- The twelve cuts of the Helicopter Cube. -/
def heli (h : K) : List (Cut K) :=
  [edge h 1 1 0, edge h 1 (-1) 0, edge h (-1) 1 0, edge h (-1) (-1) 0,
   edge h 1 0 1, edge h 1 0 (-1), edge h (-1) 0 1, edge h (-1) 0 (-1),
   edge h 0 1 1, edge h 0 1 (-1), edge h 0 (-1) 1, edge h 0 (-1) (-1)]

/-- The six angles 0, 180, ±70.53 and ±109.47 degrees: the cosine is 1, -1, 1/3 or -1/3. For the axis
`(1, 1, 0)` the number `s` is the sine divided by the square root of 2. -/
def Six (c s : K) : Prop :=
  (c = 1 ∧ s = 0) ∨ (c = -1 ∧ s = 0) ∨ (3 * c = 1 ∧ 3 * s = 2) ∨ (3 * c = 1 ∧ 3 * s = -2) ∨
    (3 * c = -1 ∧ 3 * s = 2) ∨ (3 * c = -1 ∧ 3 * s = -2)

theorem heli_good {h : K} (hh : h * h < 2) : ∀ q ∈ heli h, Good 2 q := by
  intro q hq
  refine ⟨?_, ?_⟩
  · simp only [heli, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
      simp only [edge, dot] <;> ring
  · simp only [heli, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> exact hh

theorem two_ne : (2 : K) ≠ 0 := by
  have := zero_lt_one (R := K)
  intro e; lin only [e, this]

macro "six" : tactic => `(tactic| first
  | exact absurd rfl ‹(_ : V _) ≠ _›
  | (exfalso; lin only [‹_ ∧ _›])
  | exact .inl ⟨by lin only [‹_ ∧ _›], by lin only [‹_ ∧ _›]⟩
  | exact .inr (.inl ⟨by lin only [‹_ ∧ _›], by lin only [‹_ ∧ _›]⟩)
  | exact .inr (.inr (.inl ⟨by lin only [‹_ ∧ _›], by lin only [‹_ ∧ _›]⟩))
  | exact .inr (.inr (.inr (.inl ⟨by lin only [‹_ ∧ _›], by lin only [‹_ ∧ _›]⟩)))
  | exact .inr (.inr (.inr (.inr (.inl ⟨by lin only [‹_ ∧ _›], by lin only [‹_ ∧ _›]⟩))))
  | exact .inr (.inr (.inr (.inr (.inr ⟨by lin only [‹_ ∧ _›], by lin only [‹_ ∧ _›]⟩)))))

/-- The protractor gives only the six angles. -/
theorem heli_read {h c s : K} {q j : Cut K} (hq : q ∈ heli h) (hj : j ∈ heli h)
    (off1 : (edge h 1 1 0).axis ≠ j.axis) (off2 : (edge h 1 1 0).axis ≠ scale (-1) j.axis)
    (r : Read 2 (edge h 1 1 0).axis q j c s) : Six c s := by
  have one := zero_lt_one (R := K)
  have ne3 : j.axis ≠ scale (-1) (edge h 1 1 0).axis := by
    intro e; apply off2; rw [e, scale_scale _ (.inr rfl)]
  obtain ⟨e, he, -, r⟩ := r
  simp only [heli, List.mem_cons, List.mem_nil_iff, or_false] at hq hj
  rcases hj with g | g | g | g | g | g | g | g | g | g | g | g <;> subst g
  · exact absurd rfl off1
  case inr.inr.inr.inl =>
    refine absurd ?_ ne3
    refine ext ?_ ?_ ?_ <;> simp only [edge, scale] <;> ring
  all_goals
    rcases hq with g | g | g | g | g | g | g | g | g | g | g | g <;> subst g <;>
    rcases he with g | g <;> subst g <;>
    (simp only [edge, dot, cross] at r
     have r := And.intro one r
     clear off1 off2 ne3
     unfold Six
     six)

theorem heli_mem {h : K} :
    edge h 1 1 0 ∈ heli h ∧ edge h 1 0 1 ∈ heli h ∧ edge h 1 0 (-1) ∈ heli h ∧
      edge h 0 1 1 ∈ heli h ∧ edge h 0 1 (-1) ∈ heli h := by
  simp only [heli, List.mem_cons, true_or, or_true, and_self]

/-- The mirror `z ↦ -z` keeps the turned axis and exchanges two of its neighbors. -/
theorem mirror_enters {h : K} (e : Enters (edge h 1 0 1) (edge h 1 1 0)) :
    Enters (edge h 1 0 (-1)) (edge h 1 1 0) := by
  obtain ⟨p, ⟨a1, a2⟩, b1, b2⟩ := e
  refine ⟨⟨p.x, p.y, -p.z⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [dot, edge] at a1 a2 b1 b2 ⊢
  · lin only [a1]
  · lin only [a2]
  · lin only [a1]
  · lin only [b2]

theorem not_parallel (h z : K) :
    (edge h 1 1 0).axis ≠ (edge h 1 0 z).axis ∧ (edge h 1 1 0).axis ≠ scale (-1) (edge h 1 0 z).axis := by
  have one := zero_lt_one (R := K)
  constructor <;> intro e <;> have e := congrArg V.y e <;> simp only [edge, scale] at e <;>
    lin only [e, one]

/-- **The Helicopter Cube from the start.** Let the cuts be deep enough for neighbors to overlap and let
one edge layer turn by any angle. Some other edge layer that it can block is open exactly when the angle
is 0, 180, ±70.53 or ±109.47 degrees. -/
theorem helicopter {h c s : K} (hh : h * h < 2) (overlap : Enters (edge h 1 0 1) (edge h 1 1 0))
    (ang : Angle 2 c s) :
    (∃ j ∈ heli h, (edge h 1 1 0).axis ≠ j.axis ∧ (edge h 1 1 0).axis ≠ scale (-1) j.axis ∧
      Enters j (edge h 1 1 0) ∧ Open (after 2 (start (heli h)) (edge h 1 1 0) c s) j) ↔ Six c s := by
  have good := heli_good hh
  obtain ⟨m0, m1, m2, m3, m4⟩ := heli_mem (h := h)
  constructor
  · rintro ⟨j, hj, off1, off2, ent, o⟩
    obtain ⟨q, hq, r⟩ := (start_read two_ne good m0 hj off1 off2 ang ent).mp o
    exact heli_read hq hj off1 off2 r
  · intro six
    have go : ∀ z : K, edge h 1 0 z ∈ heli h → Enters (edge h 1 0 z) (edge h 1 1 0) →
        (∃ q ∈ heli h, Read 2 (edge h 1 1 0).axis q (edge h 1 0 z) c s) →
        ∃ j ∈ heli h, (edge h 1 1 0).axis ≠ j.axis ∧ (edge h 1 1 0).axis ≠ scale (-1) j.axis ∧
          Enters j (edge h 1 1 0) ∧ Open (after 2 (start (heli h)) (edge h 1 1 0) c s) j := by
      intro z mem ent rd
      obtain ⟨o1, o2⟩ := not_parallel h z
      exact ⟨_, mem, o1, o2, ent, (start_read two_ne good m0 mem o1 o2 ang ent).mpr rd⟩
    have ent' := mirror_enters overlap
    rcases six with k | k | k | k | k | k
    · refine go 1 m1 overlap ⟨_, m1, 1, .inl rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [edge, dot, cross] <;> lin only [k]
    · refine go 1 m1 overlap ⟨_, m4, 1, .inl rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [edge, dot, cross] <;> lin only [k]
    · refine go 1 m1 overlap ⟨_, m3, 1, .inl rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [edge, dot, cross] <;> lin only [k]
    · refine go (-1) m2 ent' ⟨_, m4, 1, .inl rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [edge, dot, cross] <;> lin only [k]
    · refine go (-1) m2 ent' ⟨_, m1, 1, .inl rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [edge, dot, cross] <;> lin only [k]
    · refine go 1 m1 overlap ⟨_, m2, 1, .inl rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [edge, dot, cross] <;> lin only [k]

/-- The stop at 70.53 degrees is a rotation with fractions as entries: a third of the matrix with the
rows (2, 1, 2), (1, 2, -2), (-2, 2, 1). -/
theorem helicopter_matrix {c s : K} (hc : 3 * c = 1) (hs : 3 * s = 2) (p : V K) :
    scale 3 (turn 2 ⟨1, 1, 0⟩ c s p) =
      ⟨2 * p.x + p.y + 2 * p.z, p.x + 2 * p.y - 2 * p.z, -2 * p.x + 2 * p.y + p.z⟩ := by
  have w := inv_mul (two_ne (K := K))
  have k : 3 * ((1 - c) * Num.inv 2) = 1 := by
    apply eq_of_mul (two_ne (K := K))
    lin only [mulEQ w (3 * (1 - c)), hc]
  refine ext ?_ ?_ ?_ <;> simp only [turn, scale, dot, cross] <;>
    generalize (1 - c) * Num.inv 2 = m at *
  · lin only [mulEQ hc p.x, mulEQ hs p.z, mulEQ k (p.x + p.y)]
  · lin only [mulEQ hc p.y, mulEQ hs p.z, mulEQ k (p.x + p.y)]
  · lin only [mulEQ hc p.z, mulEQ hs p.x, mulEQ hs p.y]

/-- The assumption of `helicopter` is met, for example, at the depth 8/7, where the radius of the caps is
about 36 degrees. The common point is (6/7, 3/7, 2/7). -/
theorem helicopter_overlap : ∃ h : K, 7 * h = 8 ∧ h * h < 2 ∧ Enters (edge h 1 0 1) (edge h 1 1 0) := by
  have seven : (0 : K) < 7 := nat_pos 6
  have w := inv_mul (ne_of_lt seven).symm
  have pos := inv_pos seven
  generalize Num.inv (7 : K) = m at *
  have w2 := mulEQ w (7 * m)
  have sq : 49 * (m * m) = 1 := by lin only [w, w2]
  refine ⟨8 * m, by lin only [w], ?_, ⟨6 * m, 3 * m, 2 * m⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    try simp only [dot, edge]
  · have := zero_lt_one (R := K)
    lin only [sq, this]
  · lin only [sq]
  · ring
  · lin only [sq]
  · lin only [pos]

end TurningStops

#print axioms TurningStops.three_points
#print axioms TurningStops.stop_carries
#print axioms TurningStops.next_exact
#print axioms TurningStops.start_read
#print axioms TurningStops.reach_stops
#print axioms TurningStops.outside_free
#print axioms TurningStops.axis_free
#print axioms TurningStops.helicopter
#print axioms TurningStops.helicopter_matrix
#print axioms TurningStops.helicopter_overlap
