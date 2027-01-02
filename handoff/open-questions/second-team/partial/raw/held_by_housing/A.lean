-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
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
