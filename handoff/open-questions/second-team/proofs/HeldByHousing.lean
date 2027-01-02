-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A bar in a snug channel can hardly turn.

The bar is a box of size 2l by 400 by 200 units, with l at least 800. It lies in a straight channel
of size 410 by 210 units, so there are 5 units of play on each side. A pose is a place and three
directions with whole-number coordinates at a scale N. N is free, so the scale can be as fine as one
likes.

What is proved:

* `placement`. A map that keeps all squared distances between the points of the bar is such a pose.
* `Rigid.rows`. If the three directions have length N and right angles, so do the three rows.
* `capture`. Suppose all eight corners of the bar lie in the channel and between its end walls, and
  the turn is not coarse: no direction is off by more than a half and none points backwards. Then the
  turn is tiny. It moves an end of the bar by at most 6 units, the roll is at most 1/30, and the
  middle of the bar is within 6 units of its place in a pure slide.

What is not proved here. That a continuous motion can't jump from a tiny turn to a coarse one is a
short argument on paper: between the two there are no poses. Two bars that meet at a crossing, and
machines made of many bars, are not in this file. See held_by_housing.md. Lean 4.12, core only.
-/
namespace HeldByHousing

/-! ### Arithmetic -/

/-- Multiply out and sort every product. -/
macro "expand" : tactic => `(tactic|
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *)

theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rwa [Int.neg_mul_neg] at this

/-- If `x` and `y` are at most `A` and `B` in size, then `x * y` is at most `A * B` in size. -/
theorem product_bound {x y A B : Int} (hx : -A ≤ x ∧ x ≤ A) (hy : -B ≤ y ∧ y ≤ B) :
    -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  have h1 := Int.mul_nonneg (show 0 ≤ A - x by omega) (show 0 ≤ B + y by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ A + x by omega) (show 0 ≤ B - y by omega)
  have h3 := Int.mul_nonneg (show 0 ≤ A - x by omega) (show 0 ≤ B - y by omega)
  have h4 := Int.mul_nonneg (show 0 ≤ A + x by omega) (show 0 ≤ B + y by omega)
  clear hx hy
  expand
  omega

/-- A positive factor can be dropped from both sides. -/
theorem drop {n a b : Int} (hn : 0 < n) (h : n * a ≤ n * b) : a ≤ b :=
  Int.le_of_mul_le_mul_left h hn

/-- The size of a number, as an integer. -/
abbrev mag (x : Int) : Int := (x.natAbs : Int)

theorem mag_square (x : Int) : mag x * mag x = x * x := by
  rcases Int.le_total 0 x with h | h
  · rw [show mag x = x by simp only [mag]; omega]
  · rw [show mag x = -x by simp only [mag]; omega, Int.neg_mul_neg]

theorem mag_mul (x y : Int) : mag (x * y) = mag x * mag y := by
  simp only [mag, Int.natAbs_mul, Int.ofNat_mul]

/-! ### Points and placements -/

/-- A point or a direction with whole coordinates. -/
@[ext] structure Vec where
  x : Int
  y : Int
  z : Int

def dot (a b : Vec) : Int := a.x * b.x + a.y * b.y + a.z * b.z

/-- Where a bar is. Lengths inside the bar are counted in units. Places in space are counted in
steps of `1 / N` of a unit. `p` is the place of the middle of the bar. `a`, `b` and `c` say where
one unit along the bar, across the bar and up goes. -/
structure Pose where
  p : Vec
  a : Vec
  b : Vec
  c : Vec

/-- The point of the bar with coordinates `(u, v, w)`. -/
def Pose.at (g : Pose) (u v w : Int) : Vec :=
  ⟨g.p.x + u * g.a.x + v * g.b.x + w * g.c.x,
   g.p.y + u * g.a.y + v * g.b.y + w * g.c.y,
   g.p.z + u * g.a.z + v * g.b.z + w * g.c.z⟩

/-- Lengths and right angles are kept. -/
structure Rigid (N : Int) (g : Pose) : Prop where
  aa : dot g.a g.a = N * N
  bb : dot g.b g.b = N * N
  cc : dot g.c g.c = N * N
  ab : dot g.a g.b = 0
  ac : dot g.a g.c = 0
  bc : dot g.b g.c = 0

/-- The same facts for the rows: `a.x, b.x, c.x` and so on. -/
structure Rows (N : Int) (g : Pose) : Prop where
  yy : g.a.y * g.a.y + g.b.y * g.b.y + g.c.y * g.c.y = N * N
  zz : g.a.z * g.a.z + g.b.z * g.b.z + g.c.z * g.c.z = N * N
  yz : g.a.y * g.a.z + g.b.y * g.b.z + g.c.y * g.c.z = 0

/-- The combination of the three directions with the weights `i, j, k`. -/
def mix (g : Pose) (i j k : Int) : Vec :=
  ⟨i * g.a.x + j * g.b.x + k * g.c.x, i * g.a.y + j * g.b.y + k * g.c.y,
   i * g.a.z + j * g.b.z + k * g.c.z⟩

theorem dot_mix (g : Pose) (i j k : Int) (v : Vec) :
    dot (mix g i j k) v = i * dot g.a v + j * dot g.b v + k * dot g.c v := by
  simp only [dot, mix]
  expand
  omega

theorem dot_comm (a b : Vec) : dot a b = dot b a := by
  simp only [dot, Int.mul_comm]

theorem mix_square {N : Int} {g : Pose} (r : Rigid N g) (i j k : Int) :
    dot (mix g i j k) (mix g i j k) = N * N * (i * i + j * j + k * k) := by
  have h1 : dot g.a (mix g i j k) = i * (N * N) := by
    rw [dot_comm, dot_mix, r.aa, dot_comm g.b, r.ab, dot_comm g.c, r.ac]; omega
  have h2 : dot g.b (mix g i j k) = j * (N * N) := by
    rw [dot_comm, dot_mix, r.ab, r.bb, dot_comm g.c, r.bc]; omega
  have h3 : dot g.c (mix g i j k) = k * (N * N) := by
    rw [dot_comm, dot_mix, r.ac, r.bc, r.cc]; omega
  rw [dot_mix, h1, h2, h3]
  clear h1 h2 h3 r
  expand

/-- The vector with the weights of one row, minus `N * N` times the unit vector of that row. Its
square is `N * N * (N * N - S)` where `S` is the square of the row. -/
theorem row_gap {N : Int} {g : Pose} (r : Rigid N g) :
    (let d := mix g g.a.x g.b.x g.c.x
     (d.x - N * N) * (d.x - N * N) + d.y * d.y + d.z * d.z = N * N * (N * N - d.x)) ∧
    (let d := mix g g.a.y g.b.y g.c.y
     d.x * d.x + (d.y - N * N) * (d.y - N * N) + d.z * d.z = N * N * (N * N - d.y)) ∧
    (let d := mix g g.a.z g.b.z g.c.z
     d.x * d.x + d.y * d.y + (d.z - N * N) * (d.z - N * N) = N * N * (N * N - d.z)) := by
  have h1 := mix_square r g.a.x g.b.x g.c.x
  have h2 := mix_square r g.a.y g.b.y g.c.y
  have h3 := mix_square r g.a.z g.b.z g.c.z
  have e1 : (mix g g.a.x g.b.x g.c.x).x = g.a.x * g.a.x + g.b.x * g.b.x + g.c.x * g.c.x := rfl
  have e2 : (mix g g.a.y g.b.y g.c.y).y = g.a.y * g.a.y + g.b.y * g.b.y + g.c.y * g.c.y := rfl
  have e3 : (mix g g.a.z g.b.z g.c.z).z = g.a.z * g.a.z + g.b.z * g.b.z + g.c.z * g.c.z := rfl
  rw [← e1] at h1
  rw [← e2] at h2
  rw [← e3] at h3
  clear e1 e2 e3 r
  revert h1 h2 h3
  generalize mix g g.a.x g.b.x g.c.x = d1
  generalize mix g g.a.y g.b.y g.c.y = d2
  generalize mix g g.a.z g.b.z g.c.z = d3
  generalize N * N = M
  intro h1 h2 h3
  simp only [dot] at *
  refine ⟨?_, ?_, ?_⟩
  · clear h2 h3; expand; omega
  · clear h1 h3; expand; omega
  · clear h1 h2; expand; omega

/-- **Rows.** If the three directions keep lengths and right angles, so do the three rows. -/
theorem Rigid.rows {N : Int} {g : Pose} (hN : 0 < N) (r : Rigid N g) : Rows N g := by
  obtain ⟨gx, gy, gz⟩ := row_gap r
  have hNN : 0 < N * N := Int.mul_pos hN hN
  simp only at gx gy gz
  have sum : (mix g g.a.x g.b.x g.c.x).x + (mix g g.a.y g.b.y g.c.y).y
      + (mix g g.a.z g.b.z g.c.z).z = 3 * (N * N) := by
    have := r.aa; have := r.bb; have := r.cc
    simp only [dot, mix] at *
    omega
  have ey : (mix g g.a.y g.b.y g.c.y).y = g.a.y * g.a.y + g.b.y * g.b.y + g.c.y * g.c.y := rfl
  have ez : (mix g g.a.z g.b.z g.c.z).z = g.a.z * g.a.z + g.b.z * g.b.z + g.c.z * g.c.z := rfl
  have eyz : (mix g g.a.z g.b.z g.c.z).y = g.a.y * g.a.z + g.b.y * g.b.z + g.c.y * g.c.z := by
    simp only [mix, Int.mul_comm]
  generalize mix g g.a.x g.b.x g.c.x = d1 at *
  generalize mix g g.a.y g.b.y g.c.y = d2 at *
  generalize mix g g.a.z g.b.z g.c.z = d3 at *
  have le : ∀ s : Int, 0 ≤ N * N * (N * N - s) → s ≤ N * N := by
    intro s h
    have h' : N * N * 0 ≤ N * N * (N * N - s) := by rw [Int.mul_zero]; exact h
    have := drop hNN h'
    omega
  have lx := le d1.x (by rw [← gx]; have := square_nonneg (d1.x - N * N)
                         have := square_nonneg d1.y; have := square_nonneg d1.z; omega)
  have ly := le d2.y (by rw [← gy]; have := square_nonneg (d2.y - N * N)
                         have := square_nonneg d2.x; have := square_nonneg d2.z; omega)
  have lz := le d3.z (by rw [← gz]; have := square_nonneg (d3.z - N * N)
                         have := square_nonneg d3.x; have := square_nonneg d3.y; omega)
  have hy : d2.y = N * N := by omega
  have hz : d3.z = N * N := by omega
  refine ⟨by omega, by omega, ?_⟩
  rw [hz, Int.sub_self, Int.mul_zero] at gz
  have s1 := square_nonneg d3.x
  have s2 := square_nonneg d3.y
  have zero : d3.y * d3.y = 0 := by omega
  rw [← eyz]
  rcases Int.mul_eq_zero.mp zero with h | h <;> exact h

/-! ### A map that keeps distances is a placement -/

/-- The square of the distance. -/
def far (a b : Vec) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y) + (a.z - b.z) * (a.z - b.z)

def sub (a b : Vec) : Vec := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- **Keeping distances is enough.** Let `f` send the points of a bar with whole coordinates to
places. If every squared distance is kept, up to the scale `N`, then `f` is a rigid placement. -/
theorem placement {N : Int} (f : Int → Int → Int → Vec)
    (keep : ∀ u v w u' v' w', far (f u v w) (f u' v' w') =
      N * N * ((u - u') * (u - u') + (v - v') * (v - v') + (w - w') * (w - w'))) :
    ∃ g : Pose, Rigid N g ∧ ∀ u v w, f u v w = g.at u v w := by
  have half : ∀ a b : Vec, dot a b + dot a b = dot a a + dot b b - far a b := by
    intro a b; simp only [dot, far]; expand; omega
  have shift : ∀ a b o : Vec, far (sub a o) (sub b o) = far a b := by
    intro a b o; simp only [far, sub]
    rw [show a.x - o.x - (b.x - o.x) = a.x - b.x by omega,
      show a.y - o.y - (b.y - o.y) = a.y - b.y by omega,
      show a.z - o.z - (b.z - o.z) = a.z - b.z by omega]
  have self : ∀ a o : Vec, dot (sub a o) (sub a o) = far a o := fun a o => rfl
  let o := f 0 0 0
  have inner : ∀ u v w u' v' w', dot (sub (f u v w) o) (sub (f u' v' w') o)
      = N * N * (u * u' + v * v' + w * w') := by
    intro u v w u' v' w'
    have h := half (sub (f u v w) o) (sub (f u' v' w') o)
    rw [shift, self, self, keep, keep, keep] at h
    simp only [Int.sub_zero] at h
    generalize N * N = M at h ⊢
    generalize dot (sub (f u v w) o) (sub (f u' v' w') o) = d at h ⊢
    clear keep half shift self
    expand
    omega
  let g : Pose := ⟨o, sub (f 1 0 0) o, sub (f 0 1 0) o, sub (f 0 0 1) o⟩
  have rigid : Rigid N g := by
    constructor <;> (simp only [g]; rw [inner]; simp)
  refine ⟨g, rigid, fun u v w => ?_⟩
  have zero : ∀ d : Vec, dot d d = 0 → d = ⟨0, 0, 0⟩ := by
    intro d h
    simp only [dot] at h
    have h1 := square_nonneg d.x
    have h2 := square_nonneg d.y
    have h3 := square_nonneg d.z
    have e : ∀ t : Int, t * t = 0 → t = 0 := fun t h => (Int.mul_eq_zero.mp h).elim id id
    exact Vec.ext (e _ (by omega)) (e _ (by omega)) (e _ (by omega))
  have gap := zero (sub (sub (f u v w) o) (mix g u v w)) (by
    have sq := mix_square rigid u v w
    have own := inner u v w u v w
    have cross : dot (mix g u v w) (sub (f u v w) o) = N * N * (u * u + v * v + w * w) := by
      rw [dot_mix]
      simp only [g]
      rw [inner, inner, inner]
      generalize N * N = M
      clear sq own rigid inner self shift half keep
      simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
      expand
    have h := half (sub (f u v w) o) (mix g u v w)
    rw [own, sq, dot_comm, cross] at h
    have e : ∀ a b : Vec, dot (sub a b) (sub a b) = far a b := fun a b => rfl
    rw [e]
    omega)
  have hx := congrArg Vec.x gap
  have hy := congrArg Vec.y gap
  have hz := congrArg Vec.z gap
  simp only [sub, mix] at hx hy hz
  apply Vec.ext
  · show _ = o.x + _ + _ + _; simp only [g, sub] at *; omega
  · show _ = o.y + _ + _ + _; simp only [g, sub] at *; omega
  · show _ = o.z + _ + _ + _; simp only [g, sub] at *; omega

/-! ### One bar in its channel

A bar body is `2 * l` units long, 400 wide and 200 high. Its channel is 410 wide and 210 high. So
there are 5 units of air on every side. -/

theorem self_le {N t : Int} (hN : 0 < N) (ht : 0 ≤ t) (h : t * t ≤ N * N) : t ≤ N := by
  by_cases lt : N < t
  · have h1 := Int.mul_lt_mul_of_pos_left lt hN
    have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt lt) ht
    rw [Int.mul_comm t N] at h2
    omega
  · omega

/-- **Height.** `X`, `Y`, `G` are the sizes of the three entries of the height row. If the turned
body fits under the lid and the turn is not coarse, the turn is small. -/
theorem capture_height {N l X Y G : Int} (hN : 0 < N) (hl : 800 ≤ l)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hG : 0 ≤ G) (unit : X * X + Y * Y + G * G = N * N)
    (fit : l * X + 200 * Y + 100 * G ≤ 105 * N) (cX : 2 * X ≤ N) (cY : 2 * Y ≤ N) :
    150 * X ≤ N ∧ 30 * Y ≤ N ∧ l * X + 195 * Y ≤ 5 * N + X ∧ 500 * G ≥ 499 * N ∧ G ≤ N := by
  have sX := square_nonneg X
  have sY := square_nonneg Y
  have GN : G ≤ N := self_le hN hG (by omega)
  have g1 : G * G ≤ N * G := Int.mul_le_mul_of_nonneg_right GN hG
  have f1 := Int.mul_le_mul_of_nonneg_left fit (Int.le_of_lt hN)
  have f2 : N * (l * X) + 200 * (N * Y) + 100 * (N * G) ≤ 105 * (N * N) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm N 200, Int.mul_left_comm N 100,
      Int.mul_left_comm N 105] at f1
    exact f1
  have lX : 800 * X ≤ l * X := Int.mul_le_mul_of_nonneg_right hl hX
  have x1 := Int.mul_le_mul_of_nonneg_right cX hX
  have y1 := Int.mul_le_mul_of_nonneg_right cY hY
  rw [Int.mul_assoc] at x1 y1
  have first : l * X + 150 * Y ≤ 5 * N + 50 * X := drop hN (by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm N 150, Int.mul_left_comm N 5,
      Int.mul_left_comm N 50]
    omega)
  have X' : 150 * X ≤ N := by omega
  have Y' : 30 * Y ≤ N := by omega
  have x2 := Int.mul_le_mul_of_nonneg_right X' hX
  have y2 := Int.mul_le_mul_of_nonneg_right Y' hY
  rw [Int.mul_assoc] at x2 y2
  have second : l * X + 195 * Y ≤ 5 * N + X := drop hN (by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm N 195, Int.mul_left_comm N 5]
    omega)
  have lower : N * (499 * N) ≤ N * (500 * G) := by
    rw [Int.mul_left_comm N 499, Int.mul_left_comm N 500]
    have xN := Int.mul_le_mul_of_nonneg_left X' (Int.le_of_lt hN)
    have yN := Int.mul_le_mul_of_nonneg_left Y' (Int.le_of_lt hN)
    rw [Int.mul_left_comm N 150] at xN
    rw [Int.mul_left_comm N 30] at yN
    omega
  exact ⟨X', Y', second, drop hN lower, GN⟩

/-- **Width.** `R1`, `R2`, `R3` are the sizes of the entries of the width row. -/
theorem capture_width {N l R1 R2 R3 X Y G : Int} (hN : 0 < N) (hl : 800 ≤ l)
    (h1 : 0 ≤ R1) (h2 : 0 ≤ R2) (h3 : 0 ≤ R3) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (unit : R1 * R1 + R2 * R2 + R3 * R3 = N * N)
    (right : R3 * G ≤ R1 * X + R2 * Y)
    (fit : l * R1 + 200 * R2 + 100 * R3 ≤ 205 * N) (c1 : 2 * R1 ≤ N)
    (X' : 150 * X ≤ N) (Y' : 195 * Y ≤ 5 * N) (G' : 500 * G ≥ 499 * N) :
    140 * R1 ≤ N ∧ 30 * R3 ≤ N ∧ l * R1 ≤ 5 * N + 2 * R1 ∧ 500 * R2 ≥ 499 * N ∧ R2 ≤ N := by
  have N0 := Int.le_of_lt hN
  have s1 := square_nonneg R1
  have s2 := square_nonneg R2
  have s3 := square_nonneg R3
  have N2 : R2 ≤ N := self_le hN h2 (by omega)
  have g2 : R2 * R2 ≤ N * R2 := Int.mul_le_mul_of_nonneg_right N2 h2
  -- the third entry
  have a1 := Int.mul_le_mul_of_nonneg_right c1 hX
  have a2 := Int.mul_le_mul_of_nonneg_right N2 hY
  have a3 := Int.mul_le_mul_of_nonneg_left G' h3
  rw [Int.mul_assoc] at a1
  rw [Int.mul_left_comm R3 499, Int.mul_left_comm R3 500, Int.mul_comm R3 N] at a3
  have third : 499 * R3 ≤ 250 * X + 500 * Y := drop hN (by
    rw [Int.mul_add, Int.mul_left_comm N 499, Int.mul_left_comm N 250, Int.mul_left_comm N 500]
    omega)
  have R3' : 30 * R3 ≤ N := by omega
  -- the first entry
  have f1 := Int.mul_le_mul_of_nonneg_left fit N0
  have f2 : N * (l * R1) + 200 * (N * R2) + 100 * (N * R3) ≤ 205 * (N * N) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm N 200, Int.mul_left_comm N 100,
      Int.mul_left_comm N 205] at f1
    exact f1
  have l1 : 800 * R1 ≤ l * R1 := Int.mul_le_mul_of_nonneg_right hl h1
  have x1 := Int.mul_le_mul_of_nonneg_right c1 h1
  have y1 := Int.mul_le_mul_of_nonneg_right R3' h3
  rw [Int.mul_assoc] at x1 y1
  have p3 := Int.mul_nonneg N0 h3
  have first : l * R1 ≤ 5 * N + 100 * R1 := drop hN (by
    rw [Int.mul_add, Int.mul_left_comm N 5, Int.mul_left_comm N 100]
    omega)
  have R1' : 140 * R1 ≤ N := by omega
  have x2 := Int.mul_le_mul_of_nonneg_right R1' h1
  rw [Int.mul_assoc] at x2
  have second : l * R1 ≤ 5 * N + 2 * R1 := drop hN (by
    rw [Int.mul_add, Int.mul_left_comm N 5, Int.mul_left_comm N 2]
    omega)
  have lower : N * (499 * N) ≤ N * (500 * R2) := by
    rw [Int.mul_left_comm N 499, Int.mul_left_comm N 500]
    have xN := Int.mul_le_mul_of_nonneg_left R1' N0
    have yN := Int.mul_le_mul_of_nonneg_left R3' N0
    rw [Int.mul_left_comm N 140] at xN
    rw [Int.mul_left_comm N 30] at yN
    omega
  exact ⟨R1', R3', second, drop hN lower, N2⟩

/-- The eight corners of the body. -/
def Pose.corner (g : Pose) (l : Int) (i j k : Bool) : Vec :=
  g.at (cond i l (-l)) (cond j 200 (-200)) (cond k 100 (-100))

/-- The turn is not coarse: no direction is off by more than a half, and none points backwards. -/
structure Near (N : Int) (g : Pose) : Prop where
  ay : 2 * mag g.a.y ≤ N
  az : 2 * mag g.a.z ≤ N
  bz : 2 * mag g.b.z ≤ N
  ax : 0 < g.a.x
  bY : 0 < g.b.y
  cz : 0 < g.c.z

/-- A bar that the housing holds. The turn is so small that it moves an end by at most 6 units. -/
structure Held (N l T : Int) (g : Pose) : Prop where
  ay : mag (l * g.a.y) ≤ 6 * N
  az : mag (l * g.a.z) ≤ 6 * N
  bx : mag (l * g.b.x) ≤ 6 * N
  cx : mag (l * g.c.x) ≤ 6 * N
  bz : 30 * mag g.b.z ≤ N
  cy : 30 * mag g.c.y ≤ N
  ax : 10 * (l * N) ≤ 10 * (l * g.a.x) + N ∧ g.a.x ≤ N
  bY : 499 * N ≤ 500 * g.b.y ∧ g.b.y ≤ N
  cz : 499 * N ≤ 500 * g.c.z ∧ g.c.z ≤ N
  px : -6 * N ≤ g.p.x ∧ g.p.x ≤ (T + 6) * N
  py : mag g.p.y ≤ 6 * N
  pz : mag g.p.z ≤ 6 * N

theorem mag_scale {l x : Int} (hl : 0 ≤ l) : mag (l * x) = l * mag x := by
  rw [mag_mul]
  congr 1
  simp only [mag]
  omega

/-- **Capture.** All eight corners of the body lie in the channel, between the end walls, and the
bar is not turned coarsely. Then it is held: the turn is tiny. -/
theorem capture {N l T : Int} {g : Pose} (hN : 0 < N) (hl : 800 ≤ l) (r : Rigid N g)
    (near : Near N g)
    (cross : ∀ i j k, mag (g.corner l i j k).y ≤ 205 * N ∧ mag (g.corner l i j k).z ≤ 105 * N)
    (ends : ∀ i j k, -((l + 5) * N) ≤ (g.corner l i j k).x ∧ (g.corner l i j k).x ≤ (l + T + 5) * N) :
    Held N l T g := by
  have rows := r.rows hN
  have l0 : 0 ≤ l := by omega
  -- widths of the turned body
  have wy : mag g.p.y + l * mag g.a.y + 200 * mag g.b.y + 100 * mag g.c.y ≤ 205 * N := by
    rw [← mag_scale l0]
    have h := fun i j k => (cross i j k).1
    simp only [Pose.corner, Pose.at] at h
    have h1 := h true true true; have h2 := h true true false
    have h3 := h true false true; have h4 := h true false false
    have h5 := h false true true; have h6 := h false true false
    have h7 := h false false true; have h8 := h false false false
    simp only [cond, Int.neg_mul] at h1 h2 h3 h4 h5 h6 h7 h8
    clear h cross ends rows near r
    simp only [mag] at *
    omega
  have wz : mag g.p.z + l * mag g.a.z + 200 * mag g.b.z + 100 * mag g.c.z ≤ 105 * N := by
    rw [← mag_scale l0]
    have h := fun i j k => (cross i j k).2
    simp only [Pose.corner, Pose.at] at h
    have h1 := h true true true; have h2 := h true true false
    have h3 := h true false true; have h4 := h true false false
    have h5 := h false true true; have h6 := h false true false
    have h7 := h false false true; have h8 := h false false false
    simp only [cond, Int.neg_mul] at h1 h2 h3 h4 h5 h6 h7 h8
    clear h cross ends rows near r wy
    simp only [mag] at *
    omega
  have pos : ∀ x : Int, 0 ≤ mag x := fun x => by simp only [mag]; omega
  have pY := pos g.p.y
  have pZ := pos g.p.z
  -- height
  obtain ⟨X', Y', XY, G', GN⟩ := capture_height hN hl (pos g.a.z) (pos g.b.z) (pos g.c.z)
    (by rw [mag_square, mag_square, mag_square]; exact rows.zz) (by omega) near.az near.bz
  -- width
  have right : mag g.c.y * mag g.c.z ≤ mag g.a.y * mag g.a.z + mag g.b.y * mag g.b.z := by
    rw [← mag_mul, ← mag_mul, ← mag_mul]
    have := rows.yz
    simp only [mag]
    omega
  have lX0 : 800 * mag g.a.z ≤ l * mag g.a.z := Int.mul_le_mul_of_nonneg_right hl (pos _)
  obtain ⟨R1', R3', R1l, R2', R2N⟩ := capture_width hN hl (pos g.a.y) (pos g.b.y) (pos g.c.y)
    (pos g.a.z) (pos g.b.z) (by rw [mag_square, mag_square, mag_square]; exact rows.yy) right
    (by omega) near.ay X' (by have := pos g.a.z; omega) G'
  have ax := near.ax
  have bY := near.bY
  have cz := near.cz
  have eb : mag g.b.y = g.b.y := by simp only [mag]; omega
  have ec : mag g.c.z = g.c.z := by simp only [mag]; omega
  rw [eb] at R2' R2N wy right
  rw [ec] at G' GN wz
  have lR0 : 800 * mag g.a.y ≤ l * mag g.a.y := Int.mul_le_mul_of_nonneg_right hl (pos _)
  -- the direction along the bar
  have aa := r.aa
  simp only [dot] at aa
  have sx := square_nonneg g.a.x
  have axN : g.a.x ≤ N := self_le hN (Int.le_of_lt ax) (by
    have := square_nonneg g.a.y; have := square_nonneg g.a.z; omega)
  have N0 := Int.le_of_lt hN
  have ay2 : 140 * (g.a.y * g.a.y) ≤ N * mag g.a.y := by
    rw [← mag_square, ← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right R1' (pos _)
  have az2 : 150 * (g.a.z * g.a.z) ≤ N * mag g.a.z := by
    rw [← mag_square, ← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right X' (pos _)
  have ax2 : g.a.x * g.a.x ≤ N * g.a.x := Int.mul_le_mul_of_nonneg_right axN (Int.le_of_lt ax)
  have short : 2100 * N ≤ 2100 * g.a.x + 15 * mag g.a.y + 14 * mag g.a.z := drop hN (by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm N 2100, Int.mul_left_comm N 2100,
      Int.mul_left_comm N 15, Int.mul_left_comm N 14]
    omega)
  have long := Int.mul_le_mul_of_nonneg_left short l0
  rw [Int.mul_add, Int.mul_add, Int.mul_left_comm l 2100, Int.mul_left_comm l 2100,
    Int.mul_left_comm l 15, Int.mul_left_comm l 14] at long
  -- the two entries left over
  have b1 : mag g.a.x = g.a.x := by simp only [mag]; omega
  have leftB : g.a.x * mag g.b.x ≤ mag g.a.y * g.b.y + mag g.a.z * mag g.b.z := by
    rw [← eb, ← mag_mul, ← mag_mul]
    have h := r.ab
    simp only [dot] at h
    have e : g.a.x * mag g.b.x = mag (g.a.x * g.b.x) := by rw [mag_mul, b1]
    rw [e]
    simp only [mag]
    omega
  have leftC : g.a.x * mag g.c.x ≤ mag g.a.y * mag g.c.y + mag g.a.z * g.c.z := by
    rw [← ec, ← mag_mul, ← mag_mul]
    have h := r.ac
    simp only [dot] at h
    have e : g.a.x * mag g.c.x = mag (g.a.x * g.c.x) := by rw [mag_mul, b1]
    rw [e]
    simp only [mag]
    omega
  have big : 99 * N ≤ 100 * g.a.x := by omega
  have t1 : mag g.a.y * g.b.y ≤ N * mag g.a.y := by
    rw [Int.mul_comm N]; exact Int.mul_le_mul_of_nonneg_left R2N (pos _)
  have t2 : 30 * (mag g.a.z * mag g.b.z) ≤ N * mag g.a.z := by
    rw [Int.mul_comm N, ← Int.mul_left_comm]; exact Int.mul_le_mul_of_nonneg_left Y' (pos _)
  have t3 : 30 * (mag g.a.y * mag g.c.y) ≤ N * mag g.a.y := by
    rw [Int.mul_comm N, ← Int.mul_left_comm]; exact Int.mul_le_mul_of_nonneg_left R3' (pos _)
  have t4 : mag g.a.z * g.c.z ≤ N * mag g.a.z := by
    rw [Int.mul_comm N]; exact Int.mul_le_mul_of_nonneg_left GN (pos _)
  have u1 := Int.mul_le_mul_of_nonneg_right big (pos g.b.x)
  have u2 := Int.mul_le_mul_of_nonneg_right big (pos g.c.x)
  rw [Int.mul_assoc, Int.mul_assoc] at u1 u2
  have sB : 2970 * mag g.b.x ≤ 3000 * mag g.a.y + 100 * mag g.a.z := drop hN (by
    rw [Int.mul_add, Int.mul_left_comm N 2970, Int.mul_left_comm N 3000, Int.mul_left_comm N 100]
    omega)
  have sC : 2970 * mag g.c.x ≤ 100 * mag g.a.y + 3000 * mag g.a.z := drop hN (by
    rw [Int.mul_add, Int.mul_left_comm N 2970, Int.mul_left_comm N 3000, Int.mul_left_comm N 100]
    omega)
  have lB := Int.mul_le_mul_of_nonneg_left sB l0
  have lC := Int.mul_le_mul_of_nonneg_left sC l0
  rw [Int.mul_add, Int.mul_left_comm l 2970, Int.mul_left_comm l 3000, Int.mul_left_comm l 100]
    at lB lC
  have pb := pos g.b.z
  have pc := pos g.c.y
  have pd := pos g.a.y
  have pe := pos g.a.z
  have bx : l * mag g.b.x ≤ 6 * N := by omega
  have cx : l * mag g.c.x ≤ 6 * N := by omega
  have ends1 := (ends false (decide (g.b.x < 0)) (decide (g.c.x < 0))).1
  have ends2 := (ends true (decide (0 < g.b.x)) (decide (0 < g.c.x))).2
  have px : -6 * N ≤ g.p.x ∧ g.p.x ≤ (T + 6) * N := by
    simp only [Int.add_mul] at ends1 ends2 ⊢
    simp only [Pose.corner, Pose.at, cond, Int.neg_mul] at ends1 ends2
    have lbx : mag (l * g.b.x) = l * mag g.b.x := mag_scale l0
    have long' : 10 * (l * N) ≤ 10 * (l * g.a.x) + N := by omega
    constructor
    · by_cases h1 : g.b.x < 0 <;> by_cases h2 : g.c.x < 0 <;>
        simp only [h1, h2, decide_True, decide_False] at ends1 <;> omega
    · by_cases h1 : 0 < g.b.x <;> by_cases h2 : 0 < g.c.x <;>
        simp only [h1, h2, decide_True, decide_False] at ends2 <;> omega
  exact {
    ay := by rw [mag_scale l0]; omega
    az := by rw [mag_scale l0]; omega
    bx := by rw [mag_scale l0]; exact bx
    cx := by rw [mag_scale l0]; exact cx
    bz := Y'
    cy := R3'
    ax := ⟨by omega, axN⟩
    bY := ⟨R2', R2N⟩
    cz := ⟨G', GN⟩
    px := px
    py := by omega
    pz := by omega }
