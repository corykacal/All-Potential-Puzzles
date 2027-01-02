-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
When does a part move if a finger pushes it?

The other files about mechanisms let every part move freely. Here the parts rub. A part is a stiff
plate in a straight guide. A finger pushes it beside its middle line, something resists, and the
guide holds it at two corners. Each corner can press with any force `N` and rub with any force up to
`u / v` times `N`. The fraction `u / v` is the friction number. Motion is slow, so a part that stays
still is a part whose forces balance.

What is proved:

* `held_iff`. The exact condition for a plate to stay still. The corners are `G` apart along the
  guide and `W` across it. A finger pushes with `P` at distance `a` from the middle line, and a load
  `Q` resists at distance `q` on the other side. The plate can stay still exactly when
  `v G (P - Q) ≤ 2 u (a P + q Q)` or `v G < u W`. So it moves for a large enough push when
  `G > 2 a u / v` and `G >= W u / v` (`moves`), and otherwise there are arbitrarily large pushes that
  do not move it (`sticks`).
* `grip_rule`. The same with the gap. A block of length `L` and width `B` that leans in a channel of
  width `C` has `G * G + C * C = L * L + B * B`.
* `jam_free_iff`. A finite list of pushes can all be made with one bounded force exactly when every
  push in the list keeps both rules. Take all legal pushes of a puzzle from all its arrangements.
* `side_handle_jams`. A plate that is one cube thick and `8 M + 2` cubes wide, as in
  `PlatesOnRods.lean`, moves across its own plane. Pushed at its side edge it jams however hard one
  pushes, as soon as the friction number is at least `1 / (8 M + 2)`.
* `slope_most`, `slope_moves` and `slope_jams`. One part drives another at a right angle through a
  sloped face. All three surfaces rub. The ratio of the forces is at most `price / room`. If `room`
  is not positive, no push is strong enough.
* `two_way_slope`. A slope through which either part can drive the other exists exactly when
  `u u + 2 u v < v v`, which says that the friction number is less than the square root of 2 minus 1.
* `contact_work` and `stage_work`. A sloped face takes its share of the work, whatever its slope. At
  most `v / (v + 2 u)` of the work gets through the face alone, and at most
  `((v - u) / (v + u)) ^ 2` if both guides rub as well.
* `row_of_slopes`, `row_least`, `row_power` and `row_line`. Parts in a row that drive each other. The
  push grows like a power of the ratio, and only in proportion to the number of parts when the ratio is one.
  `work_row` gives the growth of the work.
* `tree_most`. A part may drive several others. What counts is the longest row of parts that drive
  each other. The number of parts enters only through the sum of their drags.
* `three_at_two`, `two_at_three` and `one_at_four`. With slopes of 45 degrees, equal drags and a push of
  22 times the drag of one part, a row of three parts moves at friction 1/5, two at 3/10 and one at 2/5.

Where it comes from. The balance at two corners is classical, see `two_corner_friction` in
index/known.md, and so is the wedge with friction. The linear program in lab/push_force.py finds the
same limits without using any of these formulas.

Not covered. The parts are flat pictures of plates. They do not bend. Tilt out of the plane,
forces of a sudden knock and friction that grows with time at rest are not treated. That the two corners of a
turned block are as far apart as `grip_rule` says is a fact about a rectangle. It is proved in
research/background/push_force.md and not here.
-/

set_option autoImplicit false

namespace PushForce

/-! ### Multiplying out -/

theorem twice (x : Int) : 2 * x = x + x := by omega
theorem order (a b : Int) : a < b ∨ b ≤ a := by omega

/-- Multiply everything out and sort the factors, so that `omega` sees equal products as equal. -/
macro "spread" : tactic => `(tactic| (
  try simp only [twice] at *
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *))

theorem from_product {a b : Int} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  rcases order b 0 with hb | hb
  · have := Int.mul_neg_of_pos_of_neg ha hb; omega
  · exact hb

/-! ### One plate in a guide -/

/-- The plate can stay still. Two corners, `G` apart along the guide and `W` across it, press with the
same force `N / m`, because nothing else acts across the guide. They rub with `S / m` and `T / m`, in
either direction and with at most `u / v` times the pressure. The last line is the balance of forces
along the guide and the balance of turning. `m` is a common denominator, so the forces can be any
fractions. -/
def Held (u v G W a q P Q : Int) : Prop :=
  ∃ m N S T : Int, 0 < m ∧ 0 ≤ N ∧ (-(u * N) ≤ v * S ∧ v * S ≤ u * N) ∧
    (-(u * N) ≤ v * T ∧ v * T ≤ u * N) ∧
    S + T = m * (P - Q) ∧ 2 * (N * G) = 2 * (m * (a * P + q * Q)) + W * (T - S)

/-- If the corners are far enough apart for the width, a plate that stays still is pushed only weakly. -/
theorem held_most {u v G W a q P Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hW : 0 ≤ W)
    (wide : u * W ≤ v * G) (h : Held u v G W a q P Q) :
    v * G * (P - Q) ≤ 2 * (u * (a * P + q * Q)) := by
  obtain ⟨m, N, S, T, hm, _, ⟨s1, s2⟩, ⟨t1, t2⟩, sum, turn⟩ := h
  generalize P - Q = D at *
  generalize a * P + q * Q = M at *
  have e1 : v * S + v * T = v * (m * D) := by rw [← sum, Int.mul_add]
  have k1 : 0 ≤ W * (2 * (u * N) - v * (m * D) - (v * T - v * S)) :=
    Int.mul_nonneg hW (by omega)
  have k2 : 0 ≤ (v * G - u * W) * (2 * (u * N) - v * (m * D)) :=
    Int.mul_nonneg (by omega) (by omega)
  have k3 := Int.mul_nonneg hu k1
  have e3 : u * (v * (2 * (N * G))) = u * (v * (2 * (m * M) + W * (T - S))) := by rw [turn]
  have key : 0 ≤ (v * m) * (2 * (u * M) - v * G * D) := by
    clear e1 k1 s1 s2 t1 t2 wide sum turn
    spread
    omega
  have := from_product (Int.mul_pos hv hm) key
  omega

/-- Up to the limit the two corners can share the load and hold the plate. -/
theorem held_low {u v G W a q P Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hG : 0 < G) (more : Q ≤ P)
    (moment : 0 ≤ a * P + q * Q)
    (h : v * G * (P - Q) ≤ 2 * (u * (a * P + q * Q))) : Held u v G W a q P Q := by
  have k : 0 ≤ v * (G * (P - Q)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have k' : 0 ≤ u * (a * P + q * Q) := Int.mul_nonneg hu moment
  refine ⟨2 * G, 2 * (a * P + q * Q), G * (P - Q), G * (P - Q), by omega, by omega, ?_, ?_, ?_, ?_⟩
  all_goals
    generalize P - Q = D at *
    generalize a * P + q * Q = M at *
  · constructor <;> (spread; omega)
  · constructor <;> (spread; omega)
  · spread
  · rw [Int.sub_self, Int.mul_zero]; spread; omega

/-- A plate that is too short for its width can be squeezed between two corners. One rubs forward
and one backward, and the squeeze holds any push. -/
theorem held_wedge {u v G W a q P Q : Int} (hv : 0 < v) (hu : 0 ≤ u)
    (more : Q ≤ P) (wide : v * G < u * W)
    (h : 2 * (u * (a * P + q * Q)) < v * G * (P - Q)) : Held u v G W a q P Q := by
  have hD : 0 ≤ P - Q := by omega
  unfold Held
  generalize P - Q = D at *
  generalize a * P + q * Q = M at *
  have k1 : 0 ≤ (u * W - v * G) * D := Int.mul_nonneg (by omega) hD
  have big : 0 ≤ u * (W * D - 2 * M) := by
    clear wide; spread; omega
  have up : 0 < u := by
    rcases order 0 u with h' | h'
    · exact h'
    · exfalso
      have e : u = 0 := by omega
      subst e
      rw [Int.sub_mul] at k1
      simp only [Int.zero_mul, Int.mul_zero] at *
      omega
  have hN : 0 ≤ W * D - 2 * M := from_product up big
  refine ⟨2 * (u * W - v * G), v * (W * D - 2 * M), 2 * (u * W - v * G) * D - u * (W * D - 2 * M),
    u * (W * D - 2 * M), by omega, Int.mul_nonneg (by omega) hN, ?_, ?_, ?_, ?_⟩
  · have a1 : 0 ≤ v * ((u * W - v * G) * D) := Int.mul_nonneg (by omega) k1
    have a2 : 0 ≤ v * (v * G * D - 2 * (u * M)) := Int.mul_nonneg (by omega) (by omega)
    clear k1 big hN h wide
    constructor <;> (spread; omega)
  · have a1 : 0 ≤ v * (u * (W * D - 2 * M)) := Int.mul_nonneg (by omega) big
    clear k1 big hN h wide
    constructor <;> (spread; omega)
  · omega
  · clear k1 big hN h wide
    spread; omega

/-- The exact condition for a plate that can stay still. -/
theorem held_iff {u v G W a q P Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hG : 0 < G) (hW : 0 ≤ W)
    (more : Q ≤ P) (moment : 0 ≤ a * P + q * Q) :
    Held u v G W a q P Q ↔
      v * G * (P - Q) ≤ 2 * (u * (a * P + q * Q)) ∨ v * G < u * W := by
  constructor
  · intro h
    rcases order (v * G) (u * W) with w | w
    · exact .inr w
    · exact .inl (held_most hv hu hW w h)
  · intro h
    rcases order (2 * (u * (a * P + q * Q))) (v * G * (P - Q)) with l | l
    · rcases h with h | h
      · omega
      · exact held_wedge hv hu more h l
    · exact held_low hv hu hG more moment l

/-- A plate with a good guide moves when the push is more than
`Q (v G + 2 u q) / (v G - 2 u a)`, however it leaned at the start. -/
theorem moves {u v G W a q P Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hW : 0 ≤ W)
    (wide : u * W ≤ v * G) (enough : Q * (v * G + 2 * (u * q)) < P * (v * G - 2 * (u * a))) :
    ¬ Held u v G W a q P Q := by
  intro h
  have := held_most hv hu hW wide h
  clear h wide
  spread
  omega

/-- With a handle too far out, or a guide too short for the width, there are pushes as large as one
likes that do not move the plate. -/
theorem sticks {u v G W a q Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hG : 0 < G) (hW : 0 ≤ W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hQ : 0 ≤ Q) (bad : v * G ≤ 2 * (u * a) ∨ v * G < u * W) (F : Int) :
    ∃ P, F ≤ P ∧ Held u v G W a q P Q := by
  refine ⟨max F Q, Int.le_max_left F Q, ?_⟩
  have big : Q ≤ max F Q := Int.le_max_right F Q
  generalize max F Q = P at *
  have m1 : 0 ≤ a * P := Int.mul_nonneg ha (by omega)
  have m2 : 0 ≤ q * Q := Int.mul_nonneg hq hQ
  rw [held_iff hv hu hG hW big (by omega)]
  rcases bad with bad | bad
  · left
    have k1 : 0 ≤ (2 * (u * a) - v * G) * P := Int.mul_nonneg (by omega) (by omega)
    have k2 : 0 ≤ u * (q * Q) := Int.mul_nonneg hu m2
    have k3 : 0 ≤ v * (G * Q) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hQ)
    clear m1 m2 bad
    spread
    omega
  · exact .inr bad

/-! ### All pushes of a puzzle -/

/-- One push of one part, as the plate sees it. -/
structure Push where
  /-- distance of the two corners along the guide -/
  G : Int
  /-- distance of the two corners across the guide -/
  W : Int
  /-- distance of the finger from the middle line -/
  a : Int
  /-- distance of the load from the middle line, on the other side -/
  q : Int
  /-- load: weight, a click, and parts that are dragged along -/
  Q : Int

/-- The numbers of a push that makes sense. -/
structure Push.Real (p : Push) : Prop where
  guide : 0 < p.G
  width : 0 ≤ p.W
  hand : 0 ≤ p.a
  side : 0 ≤ p.q
  load : 0 ≤ p.Q

/-- One force is enough: no push in the list can be held against it or against more. -/
def JamFree (u v : Int) (pushes : List Push) : Prop :=
  ∃ F : Int, ∀ p, p ∈ pushes → ∀ P, F ≤ P → ¬ Held u v p.G p.W p.a p.q P p.Q

/-- A force that is enough for a good push. -/
theorem one_bound {u v : Int} (hv : 0 < v) (hu : 0 ≤ u) (p : Push) (r : p.Real)
    (near : 2 * (u * p.a) < v * p.G) (wide : u * p.W ≤ v * p.G) (P : Int)
    (h : p.Q * (v * p.G + 2 * (u * p.q)) < P) : ¬ Held u v p.G p.W p.a p.q P p.Q := by
  apply moves hv hu r.width wide
  have k1 : 0 ≤ p.Q * (v * p.G + 2 * (u * p.q)) :=
    Int.mul_nonneg r.load (by
      have := Int.mul_nonneg (Int.le_of_lt hv) (Int.le_of_lt r.guide)
      have := Int.mul_nonneg hu r.side
      omega)
  have k2 : 0 ≤ P * (v * p.G - 2 * (u * p.a) - 1) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_sub, Int.mul_one] at k2
  omega

/-- All pushes can be made with one bounded force exactly when every guide is longer than twice
the friction number times the distance of the finger, and at least the friction number times the
width. -/
theorem jam_free_iff {u v : Int} (hv : 0 < v) (hu : 0 ≤ u) (pushes : List Push)
    (real : ∀ p, p ∈ pushes → p.Real) :
    JamFree u v pushes ↔
      ∀ p, p ∈ pushes → 2 * (u * p.a) < v * p.G ∧ u * p.W ≤ v * p.G := by
  constructor
  · rintro ⟨F, free⟩ p hp
    have r := real p hp
    rcases order (2 * (u * p.a)) (v * p.G) with n | n
    · rcases order (v * p.G) (u * p.W) with w | w
      · obtain ⟨P, hP, held⟩ := sticks hv hu r.guide r.width r.hand r.side r.load (.inr w) F
        exact absurd held (free p hp P hP)
      · exact ⟨n, w⟩
    · obtain ⟨P, hP, held⟩ := sticks hv hu r.guide r.width r.hand r.side r.load (.inl n) F
      exact absurd held (free p hp P hP)
  · intro good
    induction pushes with
    | nil => exact ⟨0, fun p hp => by cases hp⟩
    | cons p rest ih =>
      obtain ⟨F, free⟩ := ih (fun p hp => real p (.tail _ hp)) (fun p hp => good p (.tail _ hp))
      refine ⟨max F (p.Q * (v * p.G + 2 * (u * p.q)) + 1), fun r hr P hP => ?_⟩
      have l := Int.le_trans (Int.le_max_left F (p.Q * (v * p.G + 2 * (u * p.q)) + 1)) hP
      have l' := Int.le_trans (Int.le_max_right F (p.Q * (v * p.G + 2 * (u * p.q)) + 1)) hP
      cases hr with
      | head =>
        have g := good p (.head _)
        exact one_bound hv hu p (real p (.head _)) g.1 g.2 P (by omega)
      | tail _ hr => exact free r hr P l

/-- The handle rule with the gap. `L` and `B` are the length and width of the block, `C` is the
width of the channel, and `G` is the distance of the two corners along the channel. -/
theorem grip_rule {u v L B C G a : Int} (hv : 0 < v) (hu : 0 ≤ u) (ha : 0 ≤ a) (hG : 0 ≤ G)
    (turned : G * G + C * C = L * L + B * B) :
    2 * (u * a) < v * G ↔
      2 * (u * a) * (2 * (u * a)) + v * v * (C * C) < v * v * (L * L) + v * v * (B * B) := by
  have x : 0 ≤ 2 * (u * a) := by have := Int.mul_nonneg hu ha; omega
  have y : 0 ≤ v * G := Int.mul_nonneg (by omega) hG
  have e : v * G * (v * G) + v * v * (C * C) = v * v * (L * L) + v * v * (B * B) := by
    have := congrArg (v * v * ·) turned
    simp only [Int.mul_add] at this
    rw [← this]
    congr 1
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  generalize 2 * (u * a) = X at *
  generalize v * G = Y at *
  constructor
  · intro h
    have := Int.mul_pos (show 0 < Y - X by omega) (show 0 < Y + X by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y X] at this
    omega
  · intro h
    rcases order X Y with l | l
    · exact l
    · have := Int.mul_le_mul l l y x
      omega

/-- The plates of `PlatesOnRods.lean`. Lengths are in half cubes: one cube thick, at least
`8 M + 2` cubes wide for `M` rods, pushed at a side edge. -/
theorem side_handle_jams {u v q Q : Int} (M : Nat) (hv : 0 < v) (hu : 0 ≤ u)
    (rough : v ≤ u * (8 * M + 2)) (hq : 0 ≤ q) (hQ : 0 ≤ Q) (F : Int) :
    ∃ P, F ≤ P ∧ Held u v 2 (16 * M + 4) (8 * M + 2) q P Q :=
  sticks hv hu (by omega) (by omega) (by omega) hq hQ (.inl (by omega)) F

/-! ### One part drives another through a sloped face -/

/-- The driven part moves `p` while the driver moves `s`, at a right angle. The sideways push on the
driven part counts `h / g` times as pressure on its guide. This is 1 when the push meets the guide
between its ends, and more when it meets the part outside its guide. -/
structure Slope where
  p : Int
  s : Int
  g : Int
  h : Int

/-- What friction leaves of the push. If it is not positive, the slope locks. -/
def Slope.room (w : Slope) (u v : Int) : Int :=
  w.g * (v * (v * w.s - u * w.p)) - u * (w.h * (v * w.p + u * w.s))

/-- The push that the driver needs, for a load equal to `room`. -/
def Slope.price (w : Slope) (u v : Int) : Int :=
  w.g * (u * (v * w.s - u * w.p) + v * (v * w.p + u * w.s))

/-- Both parts can stay still under the push `P` on the driver and the load `Q` on the driven part. The
face presses with `N` and rubs with `T`. So the driver is pushed back by `N p + T s` and the driven
part forward by `N s - T p`, up to a common factor. `X` and `Y` are the sizes of these two forces. They
press on the guides, which rub with `B` and `A`. -/
def Slope.Held (w : Slope) (u v P Q : Int) : Prop :=
  ∃ m N T A B X Y : Int, 0 < m ∧ 0 ≤ N ∧ (-(u * N) ≤ v * T ∧ v * T ≤ u * N) ∧
    (X = N * w.p + T * w.s ∨ X = -(N * w.p + T * w.s)) ∧ 0 ≤ X ∧
    (Y = N * w.s - T * w.p ∨ Y = -(N * w.s - T * w.p)) ∧ 0 ≤ Y ∧
    (-(u * Y) ≤ v * A ∧ v * A ≤ u * Y) ∧
    (-(u * (w.h * X)) ≤ v * (w.g * B) ∧ v * (w.g * B) ≤ u * (w.h * X)) ∧
    m * P = N * w.p + T * w.s + A ∧ m * Q = N * w.s - T * w.p - B


/-- While both parts stay still, the push is at most `price / room` times the load. -/
theorem slope_most (w : Slope) {u v P Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hp : 0 ≤ w.p)
    (hs : 0 ≤ w.s) (hg : 0 < w.g) (hh : 0 ≤ w.h) (room : 0 < w.room u v)
    (held : w.Held u v P Q) : P * w.room u v ≤ Q * w.price u v := by
  obtain ⟨m, N, T, A, B, X, Y, hm, hN, ⟨t1, t2⟩, hX, X0, hY, Y0, ⟨_, a2⟩, ⟨_, b2⟩, push, load⟩ :=
    held
  obtain ⟨p, s, g, h⟩ := w
  simp only [Slope.room, Slope.price] at *
  have f1 : v * X ≤ N * (v * p + u * s) := by
    have i1 : 0 ≤ (u * N - v * T) * s := Int.mul_nonneg (by omega) hs
    have i2 : 0 ≤ (v * T + u * N) * s := Int.mul_nonneg (by omega) hs
    have i3 : 0 ≤ v * (N * p) := Int.mul_nonneg (by omega) (Int.mul_nonneg hN hp)
    rcases hX with e | e <;> subst e <;> (clear push load room b2 a2 hY t1 t2; spread; omega)
  have f1' : v * (N * p + T * s) ≤ N * (v * p + u * s) := by
    have i1 : 0 ≤ (u * N - v * T) * s := Int.mul_nonneg (by omega) hs
    clear push load room b2 a2 hY hX t1 t2 f1
    spread; omega
  have f2 : N * (v * s - u * p) ≤ v * (N * s - T * p) := by
    have i1 : 0 ≤ (u * N - v * T) * p := Int.mul_nonneg (by omega) hp
    clear push load room b2 a2 hY hX t1 t2 f1 f1'
    spread; omega
  have r2 : 0 ≤ v * p + u * s := by
    have := Int.mul_nonneg (Int.le_of_lt hv) hp
    have := Int.mul_nonneg hu hs
    omega
  generalize N * p + T * s = H at *
  generalize N * s - T * p = V at *
  generalize v * s - u * p = R at *
  generalize v * p + u * s = R' at *
  have r1 : 0 < R := by
    rcases order 0 R with c | c
    · exact c
    · exfalso
      have j1 : 0 ≤ g * (v * (-R)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      have j2 : 0 ≤ u * (h * R') := Int.mul_nonneg hu (Int.mul_nonneg hh r2)
      rw [Int.mul_neg, Int.mul_neg] at j1
      omega
  have V0 : 0 ≤ V := by
    have : 0 ≤ v * V := by have := Int.mul_nonneg hN (Int.le_of_lt r1); omega
    exact from_product hv this
  have eY : Y = V := by omega
  subst eY
  have c1 : 0 ≤ v * (Y * R' - X * R) := by
    have i1 : 0 ≤ (v * Y - N * R) * R' := Int.mul_nonneg (by omega) r2
    have i2 : 0 ≤ (N * R' - v * X) * R := Int.mul_nonneg (by omega) (by omega)
    clear push load room b2 a2 hY hX t1 t2 f1 f1' f2
    spread; omega
  have c2 : 0 ≤ v * (Y * R' - H * R) := by
    have i1 : 0 ≤ (v * Y - N * R) * R' := Int.mul_nonneg (by omega) r2
    have i2 : 0 ≤ (N * R' - v * H) * R := Int.mul_nonneg (by omega) (by omega)
    clear push load room b2 a2 hY hX t1 t2 f1 f1' f2 c1
    spread; omega
  have c1 := from_product hv c1
  have c2 := from_product hv c2
  have eB : B = Y - m * Q := by omega
  have eA : A = m * P - H := by omega
  subst eB eA
  -- the follower
  have d1 : 0 ≤ g * (v * (m * Q * R)) - Y * (g * (v * R) - u * (h * R')) := by
    have i1 : 0 ≤ (u * (h * X) - v * (g * (Y - m * Q))) * R := Int.mul_nonneg (by omega) (by omega)
    have i2 : 0 ≤ u * (h * (Y * R' - X * R)) := Int.mul_nonneg hu (Int.mul_nonneg hh c1)
    clear push load room b2 a2 hY hX t1 t2 f1 f1' f2 c1 c2
    spread; omega
  -- the driver
  have d2 : 0 ≤ Y * (u * R + v * R') - v * (m * P * R) := by
    have i1 : 0 ≤ (u * Y - v * (m * P - H)) * R := Int.mul_nonneg (by omega) (by omega)
    have i2 : 0 ≤ v * (Y * R' - H * R) := Int.mul_nonneg (by omega) c2
    clear push load room b2 a2 hY hX t1 t2 f1 f1' f2 c1 c2 d1
    spread; omega
  have sum0 : 0 ≤ u * R + v * R' := by
    have := Int.mul_nonneg hu (Int.le_of_lt r1)
    have := Int.mul_nonneg (Int.le_of_lt hv) r2
    omega
  have key : 0 ≤ (v * m * R) * (Q * (g * (u * R + v * R')) - P * (g * (v * R) - u * (h * R'))) := by
    have i1 := Int.mul_nonneg d1 sum0
    have i2 := Int.mul_nonneg d2 (Int.le_of_lt room)
    clear push load room b2 a2 hY hX t1 t2 f1 f1' f2 c1 c2 d1 d2 sum0
    generalize u * R + v * R' = Z at *
    generalize g * (v * R) - u * (h * R') = K at *
    spread; omega
  have := from_product (Int.mul_pos (Int.mul_pos hv hm) r1) key
  omega

/-- A slope that is too steep locks. Every push that is strong enough to outweigh the load through
friction on the guide can be held, and there is no upper end. -/
theorem slope_jams (w : Slope) {u v P Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hp : 0 < w.p)
    (hs : 0 < w.s) (hg : 0 < w.g) (hh : 0 ≤ w.h) (steep : w.room u v ≤ 0) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hard : w.g * (v * Q) ≤ u * (w.h * P)) : w.Held u v P Q := by
  obtain ⟨p, s, g, h⟩ := w
  simp only [Slope.room, Slope.Held] at *
  have r2 : 0 < v * p + u * s := by
    have := Int.mul_pos hv hp
    have := Int.mul_nonneg hu (Int.le_of_lt hs)
    omega
  rcases order (v * s - u * p) 0 with c | c
  · have q0 : 0 < p * p + s * s := by
      have := Int.mul_pos hp hp
      have := Int.mul_pos hs hs
      omega
    have sP : 0 ≤ s * P := Int.mul_nonneg (by omega) hP
    have pP : 0 ≤ p * P := Int.mul_nonneg (by omega) hP
    refine ⟨p * p + s * s, p * P, s * P, 0, -((p * p + s * s) * Q), (p * p + s * s) * P, 0,
      q0, pP, ⟨?_, ?_⟩, .inl ?_, Int.mul_nonneg (by omega) hP, .inl ?_, by omega, by simp, ⟨?_, ?_⟩,
      ?_, ?_⟩
    · have := Int.mul_nonneg (Int.le_of_lt hv) sP
      have := Int.mul_nonneg hu pP
      omega
    · have i : 0 ≤ (u * p - v * s) * P := Int.mul_nonneg (by omega) hP
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc] at i
      omega
    · clear steep hard c r2 q0; spread
    · clear steep hard c r2 q0; spread; omega
    · have i : 0 ≤ (p * p + s * s) * (u * (h * P) - g * (v * Q)) := Int.mul_nonneg (by omega) (by omega)
      clear steep hard c r2 q0; spread; omega
    · have i : 0 ≤ v * (g * ((p * p + s * s) * Q)) := Int.mul_nonneg (by omega)
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hQ))
      have j : 0 ≤ u * (h * ((p * p + s * s) * P)) := Int.mul_nonneg hu
        (Int.mul_nonneg hh (Int.mul_nonneg (by omega) hP))
      rw [Int.mul_neg, Int.mul_neg]
      omega
    · clear steep hard c r2 q0; spread; omega
    · clear steep hard c r2 q0; spread; omega
  · have vP : 0 ≤ v * P := Int.mul_nonneg (by omega) hP
    have uP : 0 ≤ u * P := Int.mul_nonneg hu hP
    have a0 : 0 ≤ P * (v * p + u * s) := Int.mul_nonneg hP (by omega)
    have b0 : 0 ≤ P * (v * s - u * p) := Int.mul_nonneg hP c
    have i1 : 0 ≤ v * (u * P) := Int.mul_nonneg (by omega) uP
    refine ⟨v * p + u * s, v * P, u * P, 0, P * (v * s - u * p) - (v * p + u * s) * Q,
      P * (v * p + u * s), P * (v * s - u * p), r2, vP, ⟨?_, ?_⟩, .inl ?_, a0, .inl ?_, b0,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Int.mul_left_comm u v P]; omega
    · rw [Int.mul_left_comm u v P]; omega
    · clear steep hard c r2 vP uP a0 b0 i1; spread
    · clear steep hard c r2 vP uP a0 b0 i1; spread
    · have := Int.mul_nonneg hu b0; omega
    · have := Int.mul_nonneg hu b0; omega
    · have i : 0 ≤ (v * p + u * s) * (u * (h * P) - g * (v * Q)) := Int.mul_nonneg (by omega) (by omega)
      have j : 0 ≤ v * (g * (P * (v * s - u * p))) := Int.mul_nonneg (by omega)
        (Int.mul_nonneg (by omega) b0)
      generalize v * s - u * p = R at *
      generalize v * p + u * s = R' at *
      clear steep hard c r2 vP uP a0 b0 i1; spread; omega
    · have i : 0 ≤ P * (u * (h * (v * p + u * s)) - g * (v * (v * s - u * p))) :=
        Int.mul_nonneg hP (by omega)
      have j : 0 ≤ v * (g * ((v * p + u * s) * Q)) := Int.mul_nonneg (by omega)
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hQ))
      generalize v * s - u * p = R at *
      generalize v * p + u * s = R' at *
      clear steep hard c r2 vP uP a0 b0 i1; spread; omega
    · clear steep hard c r2 vP uP a0 b0 i1; spread; omega
    · generalize v * p + u * s = R' at *
      clear steep hard c r2 vP uP a0 b0 i1; spread; omega

/-- Some slope lets either part drive the other exactly when the friction number is less than the
square root of 2 minus 1, about 0.414. The slope of 45 degrees then works. -/
theorem two_way_slope {u v : Int} :
    (∃ p s, 0 < p ∧ 0 < s ∧ 0 < (Slope.mk p s 1 1).room u v ∧ 0 < (Slope.mk s p 1 1).room u v) ↔
      u * u + 2 * (u * v) < v * v := by
  constructor
  · rintro ⟨p, s, hp, hs, a, b⟩
    simp only [Slope.room, Int.one_mul] at a b
    rcases order (u * u + 2 * (u * v)) (v * v) with c | c
    · exact c
    · exfalso
      have i : 0 ≤ (p + s) * (u * u + 2 * (u * v) - v * v) := Int.mul_nonneg (by omega) (by omega)
      clear c
      spread; omega
  · intro h
    refine ⟨1, 1, by omega, by omega, ?_, ?_⟩ <;>
    · simp only [Slope.room, Int.one_mul, Int.mul_one]
      spread; omega

theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  rcases order x 0 with h | h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg h h

/-- A face that slides under full friction passes on at most `v / (v + 2 u)` of the work, whatever
its slope and even if nothing else rubs. -/
theorem contact_work {u v p s N T : Int} (hv : 0 < v) (hu : 0 ≤ u) (hN : 0 ≤ N)
    (rub : v * T = u * N) :
    (v + 2 * u) * ((N * s - T * p) * p) ≤ v * ((N * p + T * s) * s) := by
  have k : 0 ≤ v * (v * ((N * p + T * s) * s) - (v + 2 * u) * ((N * s - T * p) * p)) := by
    have i1 : 0 ≤ N * (u * (v * ((s - p) * (s - p)))) :=
      Int.mul_nonneg hN (Int.mul_nonneg hu (Int.mul_nonneg (by omega) (square_nonneg _)))
    have i2 : 0 ≤ N * (u * (u * (p * p))) :=
      Int.mul_nonneg hN (Int.mul_nonneg hu (Int.mul_nonneg hu (square_nonneg _)))
    have e1 := congrArg (· * (v * (s * s))) rub
    have e2 := congrArg (· * (v * (p * p))) rub
    have e3 := congrArg (· * (u * (p * p))) rub
    simp only at e1 e2 e3
    clear rub
    spread; omega
  have := from_product hv k
  omega

/-- If the guides of both parts rub as well, at most `((v - u) / (v + u)) ^ 2` of the work gets
through. The difference of the two sides is a square, and it is zero for the best slope
`p / s = (v - u) / (v + u)`. -/
theorem stage_work {u v p s N T A B : Int} (hv : 0 < v) (hu : 0 ≤ u) (hN : 0 ≤ N)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (rub : v * T = u * N)
    (bed : u * (N * s - T * p) ≤ v * A) (guide : u * (N * p + T * s) ≤ v * B) :
    (v + u) * (v + u) * ((N * s - T * p - B) * p) ≤
      (v - u) * (v - u) * ((N * p + T * s + A) * s) := by
  have hv2 : 0 < v * v := Int.mul_pos hv hv
  -- forces times v * v
  have eH : v * (N * p + T * s) = N * (v * p + u * s) := by
    have := congrArg (· * s) rub; simp only at this; clear bed guide rub; spread; omega
  have eV : v * (N * s - T * p) = N * (v * s - u * p) := by
    have := congrArg (· * p) rub; simp only at this; clear bed guide rub eH; spread; omega
  generalize N * p + T * s = H at *
  generalize N * s - T * p = V at *
  have a1 : N * (v * (v * p + u * s) + u * (v * s - u * p)) ≤ v * v * (H + A) := by
    have i : 0 ≤ v * (v * A - u * V) := Int.mul_nonneg (by omega) (by omega)
    have j1 := congrArg (v * ·) eH
    have j2 := congrArg (u * ·) eV
    simp only at j1 j2
    clear bed guide rub eH eV
    spread; omega
  have a2 : v * v * (V - B) ≤ N * (v * (v * s - u * p) - u * (v * p + u * s)) := by
    have i : 0 ≤ v * (v * B - u * H) := Int.mul_nonneg (by omega) (by omega)
    have j1 := congrArg (v * ·) eV
    have j2 := congrArg (u * ·) eH
    simp only at j1 j2
    clear bed guide rub eH eV a1
    spread; omega
  generalize H + A = P at *
  generalize V - B = Q at *
  have k : 0 ≤ (v * v) * ((v - u) * (v - u) * (P * s) - (v + u) * (v + u) * (Q * p)) := by
    have i1 : 0 ≤ ((v - u) * (v - u)) * ((v * v * P - N * (v * (v * p + u * s) + u * (v * s - u * p))) * s) :=
      Int.mul_nonneg (square_nonneg _) (Int.mul_nonneg (by omega) hs)
    have i2 : 0 ≤ ((v + u) * (v + u)) * ((N * (v * (v * s - u * p) - u * (v * p + u * s)) - v * v * Q) * p) :=
      Int.mul_nonneg (square_nonneg _) (Int.mul_nonneg (by omega) hp)
    have i3 : 0 ≤ N * (u * (v * (((v - u) * s - (v + u) * p) * ((v - u) * s - (v + u) * p)))) :=
      Int.mul_nonneg hN (Int.mul_nonneg hu (Int.mul_nonneg (by omega) (square_nonneg _)))
    clear a1 a2 eH eV bed guide rub hv2
    spread; omega
  have := from_product hv2 k
  omega

/-- A stronger push moves them. -/
theorem slope_moves (w : Slope) {u v P Q : Int} (hv : 0 < v) (hu : 0 ≤ u) (hp : 0 ≤ w.p)
    (hs : 0 ≤ w.s) (hg : 0 < w.g) (hh : 0 ≤ w.h) (room : 0 < w.room u v)
    (enough : Q * w.price u v < P * w.room u v) : ¬ w.Held u v P Q := by
  intro held
  have := slope_most w hv hu hp hs hg hh room held
  omega

/-! ### Many parts -/

/-- The push on the first of `n` parts in a row, in units of one drag and multiplied by `b ^ (n - 1)`. Each
part needs `a / b` times the push that it passes on. -/
def rowForce (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => a * rowForce a b n + b ^ n

/-- Parts in a row that can stay still. Part `i` gets the push `X i`, has the drag `d` and passes
`X (i + 1)` on. -/
theorem row_most {a b d : Nat} (n : Nat) (X : Nat → Nat) (last : X n = 0)
    (next : ∀ i, i < n → b * X i ≤ b * d + a * X (i + 1)) :
    b ^ n * X 0 ≤ b * (d * rowForce a b n) := by
  induction n generalizing X with
  | zero => simp [last]
  | succ n ih =>
    have h := ih (fun i => X (i + 1)) last (fun i hi => next (i + 1) (by omega))
    have h0 := next 0 (by omega)
    have h1 := Nat.mul_le_mul_left (b ^ n) h0
    have h2 := Nat.mul_le_mul_left a h
    simp only [rowForce, Nat.pow_succ, Nat.mul_add] at *
    have e1 : b ^ n * (b * X 0) = b ^ n * b * X 0 := by rw [Nat.mul_assoc]
    have e2 : b ^ n * (a * X (0 + 1)) = a * (b ^ n * X (0 + 1)) := by rw [Nat.mul_left_comm]
    have e3 : b ^ n * (b * d) = b * (d * b ^ n) := by
      rw [Nat.mul_left_comm, Nat.mul_comm (b ^ n) d]
    have e4 : a * (b * (d * rowForce a b n)) = b * (d * (a * rowForce a b n)) := by
      rw [Nat.mul_left_comm a b, Nat.mul_left_comm a d]
    omega

/-- A row of `n` parts in which each drives the next through the same sloped face. -/
theorem row_of_slopes (w : Slope) {u v : Int} {a b d : Nat} (hv : 0 < v) (hu : 0 ≤ u)
    (hp : 0 ≤ w.p) (hs : 0 ≤ w.s) (hg : 0 < w.g) (hh : 0 ≤ w.h) (hb : 0 < b)
    (room : w.room u v = b) (price : w.price u v = a) (n : Nat) (X : Nat → Nat) (last : X n = 0)
    (held : ∀ i, i < n → w.Held u v ((X i : Int) - d) (X (i + 1))) :
    b ^ n * X 0 ≤ b * (d * rowForce a b n) := by
  apply row_most n X last
  intro i hi
  have h := slope_most w hv hu hp hs hg hh (by omega) (held i hi)
  rw [room, price, Int.sub_mul] at h
  have : ((b * X i : Nat) : Int) ≤ ((b * d + a * X (i + 1) : Nat) : Int) := by
    push_cast
    rw [Int.mul_comm (b : Int) (X i), Int.mul_comm (b : Int) d, Int.mul_comm (a : Int)]
    omega
  exact Int.ofNat_le.mp this

/-- If every part needs at least its share, so does the row. -/
theorem row_least {a b d : Nat} (n : Nat) (X : Nat → Nat) (last : X n = 0)
    (next : ∀ i, i < n → b * d + a * X (i + 1) ≤ b * X i) :
    b * (d * rowForce a b n) ≤ b ^ n * X 0 := by
  induction n generalizing X with
  | zero => simp [rowForce]
  | succ n ih =>
    have h := ih (fun i => X (i + 1)) last (fun i hi => next (i + 1) (by omega))
    have h0 := next 0 (by omega)
    have h1 := Nat.mul_le_mul_left (b ^ n) h0
    have h2 := Nat.mul_le_mul_left a h
    simp only [rowForce, Nat.pow_succ, Nat.mul_add] at *
    have e1 : b ^ n * (b * X 0) = b ^ n * b * X 0 := by rw [Nat.mul_assoc]
    have e2 : b ^ n * (a * X (0 + 1)) = a * (b ^ n * X (0 + 1)) := by rw [Nat.mul_left_comm]
    have e3 : b ^ n * (b * d) = b * (d * b ^ n) := by
      rw [Nat.mul_left_comm, Nat.mul_comm (b ^ n) d]
    have e4 : a * (b * (d * rowForce a b n)) = b * (d * (a * rowForce a b n)) := by
      rw [Nat.mul_left_comm a b, Nat.mul_left_comm a d]
    omega

/-- Parts that push each other straight ahead have the ratio one. The push is the sum of the drags. -/
theorem row_line (b n : Nat) : b * rowForce b b n = n * b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rowForce, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    rw [ih, Nat.mul_comm b (b ^ n), Nat.mul_left_comm, Nat.mul_comm b (b ^ n)]

/-- With `n + 1` parts the push contains the ratio to the power `n`. -/
theorem row_power (a b n : Nat) : a ^ n ≤ rowForce a b (n + 1) := by
  induction n with
  | zero => simp [rowForce]
  | succ n ih =>
    have := Nat.mul_le_mul_left a ih
    rw [rowForce, Nat.pow_succ, Nat.mul_comm (a ^ n)]
    omega

/-- Work along a row of sloped faces. `E i` is the work that reaches part `i`. What the first part is given
exceeds what the last one gets by the factor `(1 + 2 u / v) ^ n` or more. -/
theorem work_row {u v : Nat} (n : Nat) (E : Nat → Nat)
    (step : ∀ i, i < n → (v + 2 * u) * E (i + 1) ≤ v * E i) :
    (v + 2 * u) ^ n * E n ≤ v ^ n * E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    have h1 := Nat.mul_le_mul_left ((v + 2 * u) ^ n) (step n (by omega))
    have h2 := Nat.mul_le_mul_left v h
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (v + 2 * u) ^ n * (v + 2 * u) * E (n + 1)
        = (v + 2 * u) ^ n * ((v + 2 * u) * E (n + 1)) := by rw [Nat.mul_assoc]
      _ ≤ (v + 2 * u) ^ n * (v * E n) := h1
      _ = v * ((v + 2 * u) ^ n * E n) := by rw [Nat.mul_left_comm]
      _ ≤ v * (v ^ n * E 0) := h2
      _ = v ^ n * v * E 0 := by rw [← Nat.mul_assoc, Nat.mul_comm v]

/-- Parts that drive other parts. `part d t s` is a part with drag `d` that drives all of `t`, beside
the parts `s` that are driven together with it. -/
inductive Driven where
  | none : Driven
  | part (drag : Nat) (next : Driven) (beside : Driven) : Driven

/-- The sum of all drags. -/
def Driven.drags : Driven → Nat
  | none => 0
  | part d t s => d + t.drags + s.drags

/-- The number of parts in the longest row in which each drives the next. -/
def Driven.depth : Driven → Nat
  | none => 0
  | part _ t s => max (t.depth + 1) s.depth

/-- The pushes `X` under which all these parts can stay still. What a part passes on costs it `a / b`
times as much. -/
inductive Driven.Holds (a b : Nat) : Driven → Nat → Prop
  | none : Driven.Holds a b .none 0
  | part {d t s X Y Z} : Driven.Holds a b t Y → b * X ≤ b * d + a * Y → Driven.Holds a b s Z →
      Driven.Holds a b (.part d t s) (X + Z)

/-- The push is at most the sum of all drags times the ratio to the power `D`, where `D + 1` parts are the
longest row. So many parts side by side cost only their drags. -/
theorem tree_most {a b : Nat} (hb : 0 < b) (ab : b ≤ a) {t : Driven} {X : Nat} (h : t.Holds a b X) :
    ∀ D, t.depth ≤ D + 1 → b ^ D * X ≤ a ^ D * t.drags := by
  induction h with
  | none => intro D _; simp [Driven.drags]
  | @part d t s X Y Z ht hX _ iht ihs =>
    intro D hD
    have l1 : t.depth + 1 ≤ D + 1 := Nat.le_trans (Nat.le_max_left _ _) hD
    have l2 : s.depth ≤ D + 1 := Nat.le_trans (Nat.le_max_right _ _) hD
    have h2 := ihs D l2
    have p : b ^ D ≤ a ^ D := Nat.pow_le_pow_left ab D
    have h1 : b ^ D * X ≤ a ^ D * (d + t.drags) := by
      cases D with
      | zero =>
        have : t.depth = 0 := by omega
        have y : Y = 0 := by
          cases ht with
          | none => rfl
          | part _ _ _ => simp [Driven.depth] at this; omega
        subst y
        simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero] at *
        exact Nat.le_trans (Nat.le_of_mul_le_mul_left hX hb) (Nat.le_add_right _ _)
      | succ D =>
        have h3 := iht D (by omega)
        have k1 := Nat.mul_le_mul_left (b ^ D) hX
        have k2 := Nat.mul_le_mul_left a h3
        have k3 := Nat.mul_le_mul_right d p
        simp only [Nat.pow_succ, Nat.mul_add] at *
        have e1 : b ^ D * (b * X) = b ^ D * b * X := by rw [Nat.mul_assoc]
        have e2 : b ^ D * (b * d) = b ^ D * b * d := by rw [Nat.mul_assoc]
        have e3 : b ^ D * (a * Y) = a * (b ^ D * Y) := by rw [Nat.mul_left_comm]
        have e4 : a * (a ^ D * t.drags) = a ^ D * a * t.drags := by
          rw [← Nat.mul_assoc, Nat.mul_comm a]
        omega
    simp only [Driven.drags, Nat.mul_add] at *
    omega

/-- Friction 1/5 and 45 degrees: the ratio is 17/7. -/
theorem three_at_two : rowForce 17 7 3 ≤ 22 * 7 ^ 2 ∧ 22 * 7 ^ 3 < rowForce 17 7 4 := by decide
/-- Friction 3/10 and 45 degrees: the ratio is 151/31. -/
theorem two_at_three : rowForce 151 31 2 ≤ 22 * 31 ∧ 22 * 31 ^ 2 < rowForce 151 31 3 := by decide
/-- Friction 2/5 and 45 degrees: the ratio is 41. -/
theorem one_at_four : rowForce 41 1 1 ≤ 22 ∧ 22 < rowForce 41 1 2 := by decide
/-- These ratios are those of `Slope.price` and `Slope.room`.  -/
theorem ratios :
    (Slope.mk 1 1 1 1).price 1 5 * 7 = 17 * (Slope.mk 1 1 1 1).room 1 5 ∧
      (Slope.mk 1 1 1 1).price 3 10 * 31 = 151 * (Slope.mk 1 1 1 1).room 3 10 ∧
      (Slope.mk 1 1 1 1).price 2 5 = 41 * (Slope.mk 1 1 1 1).room 2 5 := by decide

end PushForce
