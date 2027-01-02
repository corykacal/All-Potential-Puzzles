/-!
Three flat mazes play every finite graph.

Prepend `StepGraphs.lean`.

A machine has one pose `(x, y, z)` in the integers. One step changes one coordinate by one. A pose is
legal when the pair `(x, y)` lies in one flat maze, the pair `(x, z)` lies in a second flat maze and
the pair `(y, z)` passes `Gate`. `Gate` is one fixed rule that does not depend on the graph.

* `Drawing` is a set of arcs over a line, on up to four pages, with heights that keep the arcs of a
  page apart. `Drawing.reading` and `Drawing.sharp` say that the machine cut from a drawing is the
  graph of the drawing: every spine point is a tree of poses, every arc is a path of poses, and no
  legal square exists.
* `Drawing.wide` gives the heights for any family of arcs without crossings.
* `weave` draws every finite graph, with each vertex drawn as a long strand.
* `three_mazes` is the universal statement and `three_mazes_plain` says it without `Reading`.

What is proved here concerns integer triples. The solid parts are not formalized.
-/
namespace ThreeMazes
open StepGraphs

/-! ## The fixed gate -/

/-- The fixed rule between `y` and `z`. Exactly one of them is home, or the pair is one of
    three corners of the ring around `(0,0)`. The corner `(-1,-1)` is missing. -/
def Gate (y z : Int) : Prop :=
  (y ≠ 0 ∧ z = 0) ∨ (y = 0 ∧ z ≠ 0) ∨ (y = 1 ∧ z = 1) ∨ (y = 1 ∧ z = -1) ∨ (y = -1 ∧ z = 1)

/-! ## Book drawings -/

inductive Page
  | up | down | front | back
deriving DecidableEq, Repr

/-- The pose at height `t` on a page, above the place `x` of the spine. -/
def spot : Page → Int → Int → Pos
  | .up, x, t => ⟨x, t, 0⟩
  | .down, x, t => ⟨x, -t, 0⟩
  | .front, x, t => ⟨x, 0, t⟩
  | .back, x, t => ⟨x, 0, -t⟩

/-- Arcs on four pages over the spine points `0, ..., points - 1`. The heights make arcs on the
    same page disjoint. In particular two arcs on one page never cross. -/
structure Drawing where
  points : Nat
  Arc : Type
  left : Arc → Nat
  right : Arc → Nat
  page : Arc → Page
  height : Arc → Nat
  /-- spine points with a door to the back page even if no arc on that page ends there -/
  rear : Nat → Prop
  order : ∀ i, left i < right i
  inside : ∀ i, right i < points
  high : ∀ i, 3 ≤ height i
  clear : ∀ i j, i ≠ j → page i = page j →
    (left i < left j ∧ left j < right i) ∨ (left i < right j ∧ right j < right i) →
      height j + 2 ≤ height i
  twin : ∀ i j, i ≠ j → page i = page j → left i = left j → right i = right j →
    height i + 2 ≤ height j ∨ height j + 2 ≤ height i

theorem spot_x (g : Page) (x t : Int) : (spot g x t).x = x := by cases g <;> rfl

theorem spot_inj {g g' : Page} {x x' t t' : Int} (h : spot g x t = spot g' x' t')
    (one : 1 ≤ t) (one' : 1 ≤ t') : g = g' ∧ x = x' ∧ t = t' := by
  cases g <;> cases g' <;> simp only [spot, Pos.mk.injEq] at h <;>
    first
    | exact ⟨rfl, by omega, by omega⟩
    | (exfalso; omega)

/-- No pose of a page has both `y` and `z` away from home. -/
theorem spot_ne (g : Page) (x t x' y z : Int) (hy : y ≠ 0) (hz : z ≠ 0) :
    spot g x t ≠ ⟨x', y, z⟩ := by
  intro h
  cases g <;> simp only [spot, Pos.mk.injEq] at h <;> omega

namespace Drawing
variable (D : Drawing)

/-- The slot at spine point `p`: the door at height one and the legs of the arcs ending there. -/
def leg (g : Page) (p : Nat) (t : Int) : Prop :=
  (t = 1 ∧ (g = .back → D.rear p)) ∨
  ∃ i, D.page i = g ∧ (D.left i = p ∨ D.right i = p) ∧ 1 ≤ t ∧ t ≤ D.height i

/-- The flat maze of one page: the slots at the spine points and the bars between them. -/
def maze (g : Page) (x t : Int) : Prop :=
  (∃ p : Nat, p < D.points ∧ x = 2 * p ∧ D.leg g p t) ∨
  ∃ i, D.page i = g ∧ 2 * (D.left i : Int) < x ∧ x < 2 * D.right i ∧ t = D.height i

/-- The maze between `x` and `y`: the highway `y = 0`, one page above it and one below. -/
def Rxy (x y : Int) : Prop :=
  0 ≤ x ∧ x + 1 < 2 * D.points ∧ (y = 0 ∨ D.maze .up x y ∨ D.maze .down x (-y))

/-- The maze between `x` and `z`, with the other two pages. -/
def Rxz (x z : Int) : Prop :=
  0 ≤ x ∧ x + 1 < 2 * D.points ∧ (z = 0 ∨ D.maze .front x z ∨ D.maze .back x (-z))

/-- The legal poses of the machine built from a drawing. -/
def legal : Pos → Prop := Legal D.Rxy D.Rxz Gate

/-- The poses at spine point `p`: its four slots and the corners of the gate that join them. -/
def station (p : Nat) (c : Pos) : Prop :=
  p < D.points ∧ ((∃ g t, D.leg g p t ∧ c = spot g (2 * p) t) ∨
    c = ⟨2 * p, 1, 1⟩ ∨ c = ⟨2 * p, -1, 1⟩ ∨ (c = ⟨2 * p, 1, -1⟩ ∧ D.leg .back p 1))

/-- The poses strictly inside the arc `i`. -/
def corridor (i : D.Arc) (c : Pos) : Prop :=
  2 * (D.left i : Int) < c.x ∧ c.x < 2 * D.right i ∧ c = spot (D.page i) c.x (D.height i)

variable {D}

theorem leg_pos {g p t} (h : D.leg g p t) : 1 ≤ t := by
  rcases h with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ <;> omega

theorem leg_down {g p t s} (h : D.leg g p t) (one : 1 ≤ s) (le : s ≤ t) : D.leg g p s := by
  rcases h with ⟨h, k⟩ | ⟨i, a, b, _, u⟩
  · exact Or.inl ⟨by omega, k⟩
  · exact Or.inr ⟨i, a, b, one, by omega⟩

theorem leg_one {g p} (h : g ≠ .back) : D.leg g p 1 := Or.inl ⟨rfl, fun e => absurd e h⟩

theorem leg_top {i : D.Arc} {p} (e : D.left i = p ∨ D.right i = p) :
    D.leg (D.page i) p (D.height i) := by
  have := D.high i
  exact Or.inr ⟨i, rfl, e, by omega, Int.le_refl _⟩

theorem maze_pos {g x t} (h : D.maze g x t) : 1 ≤ t := by
  rcases h with ⟨_, _, _, h⟩ | ⟨i, _, _, _, h⟩
  · exact leg_pos h
  · have := D.high i; omega

/-- Height one is reached only by the doors. -/
theorem maze_one {g x} (h : D.maze g x 1) : ∃ p : Nat, p < D.points ∧ x = 2 * p ∧ D.leg g p 1 := by
  rcases h with h | ⟨i, _, _, _, h⟩
  · exact h
  · have := D.high i; omega

/-! ### Every legal pose is at one place, and every pose of a place is legal -/

theorem spot_legal {g} {x t : Int} (x0 : 0 ≤ x) (x1 : x + 1 < 2 * D.points) (m : D.maze g x t) :
    D.legal (spot g x t) := by
  have t1 := maze_pos m
  have n0 : t ≠ 0 := by omega
  have n1 : -t ≠ 0 := by omega
  cases g
  · exact ⟨⟨x0, x1, Or.inr (Or.inl m)⟩, ⟨x0, x1, Or.inl rfl⟩, Or.inl ⟨n0, rfl⟩⟩
  · exact ⟨⟨x0, x1, Or.inr (Or.inr ((Int.neg_neg t).symm ▸ m))⟩, ⟨x0, x1, Or.inl rfl⟩,
      Or.inl ⟨n1, rfl⟩⟩
  · exact ⟨⟨x0, x1, Or.inl rfl⟩, ⟨x0, x1, Or.inr (Or.inl m)⟩, Or.inr (Or.inl ⟨rfl, n0⟩)⟩
  · exact ⟨⟨x0, x1, Or.inl rfl⟩, ⟨x0, x1, Or.inr (Or.inr ((Int.neg_neg t).symm ▸ m))⟩,
      Or.inr (Or.inl ⟨rfl, n1⟩)⟩

theorem station_legal {p c} (h : D.station p c) : D.legal c := by
  obtain ⟨hp, h⟩ := h
  have x0 : (0 : Int) ≤ 2 * p := by omega
  have x1 : (2 * p + 1 : Int) < 2 * D.points := by omega
  have m : ∀ {g t}, D.leg g p t → D.maze g (2 * p) t := fun h => Or.inl ⟨p, hp, rfl, h⟩
  have up : D.Rxy (2 * p) 1 := ⟨x0, x1, Or.inr (Or.inl (m (leg_one (by decide))))⟩
  have front : D.Rxz (2 * p) 1 := ⟨x0, x1, Or.inr (Or.inl (m (leg_one (by decide))))⟩
  rcases h with ⟨g, t, l, rfl⟩ | rfl | rfl | ⟨rfl, l⟩
  · exact spot_legal x0 x1 (m l)
  · exact ⟨up, front, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨⟨x0, x1, Or.inr (Or.inr (m (leg_one (by decide))))⟩, front,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  · exact ⟨up, ⟨x0, x1, Or.inr (Or.inr (m l))⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

theorem corridor_mid {i : D.Arc} {x : Int} (lo : 2 * (D.left i : Int) < x)
    (hi : x < 2 * D.right i) : D.corridor i (spot (D.page i) x (D.height i)) := by
  unfold corridor
  rw [spot_x]
  exact ⟨lo, hi, rfl⟩

theorem corridor_legal {i c} (h : D.corridor i c) : D.legal c := by
  obtain ⟨lo, hi, e⟩ := h
  have ins := D.inside i
  rw [e]
  exact spot_legal (by omega) (by omega) (Or.inr ⟨i, rfl, lo, hi, rfl⟩)

theorem cover {c} (h : D.legal c) : (∃ p, D.station p c) ∨ ∃ i, D.corridor i c := by
  obtain ⟨⟨x0, x1, hy⟩, ⟨_, _, hz⟩, g⟩ := h
  obtain ⟨x, y, z⟩ := c
  simp only at x0 x1 hy hz g
  have page : ∀ {g t}, D.maze g x t → (∃ p, D.station p (spot g x t)) ∨
      ∃ i, D.corridor i (spot g x t) := by
    rintro g t (⟨p, hp, rfl, l⟩ | ⟨i, rfl, lo, hi, rfl⟩)
    · exact Or.inl ⟨p, hp, Or.inl ⟨g, t, l, rfl⟩⟩
    · exact Or.inr ⟨i, corridor_mid lo hi⟩
  rcases g with ⟨y0, rfl⟩ | ⟨rfl, z0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hy with hy | hy | hy
    · exact absurd hy y0
    · exact page hy
    · have := page hy; simpa only [spot, Int.neg_neg] using this
  · rcases hz with hz | hz | hz
    · exact absurd hz z0
    · exact page hz
    · have := page hz; simpa only [spot, Int.neg_neg] using this
  · rcases hy with hy | hy | hy
    · exact absurd hy (by decide)
    · obtain ⟨p, hp, rfl, _⟩ := maze_one hy
      exact Or.inl ⟨p, hp, Or.inr (Or.inl rfl)⟩
    · exact absurd (maze_pos hy) (by decide)
  · rcases hz with hz | hz | hz
    · exact absurd hz (by decide)
    · exact absurd (maze_pos hz) (by decide)
    · obtain ⟨p, hp, rfl, l⟩ := maze_one hz
      exact Or.inl ⟨p, hp, Or.inr (Or.inr (Or.inr ⟨rfl, l⟩))⟩
  · rcases hz with hz | hz | hz
    · exact absurd hz (by decide)
    · obtain ⟨p, hp, rfl, _⟩ := maze_one hz
      exact Or.inl ⟨p, hp, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact absurd (maze_pos hz) (by decide)

/-! ### Arcs on one page keep their distance -/

theorem station_x {p c} (h : D.station p c) : c.x = 2 * p := by
  rcases h.2 with ⟨g, t, _, rfl⟩ | rfl | rfl | ⟨rfl, _⟩
  · exact spot_x ..
  all_goals rfl

/-- A pose of a station that lies on a page is in the slot of that page. -/
theorem station_spot {p g x t} (h : D.station p (spot g x t)) (one : 1 ≤ t) :
    x = 2 * p ∧ D.leg g p t := by
  rcases h.2 with ⟨g', t', l, e⟩ | e | e | ⟨e, _⟩
  · obtain ⟨rfl, rfl, rfl⟩ := spot_inj e one (leg_pos l)
    exact ⟨rfl, l⟩
  all_goals exact absurd e (spot_ne _ _ _ _ _ _ (by decide) (by decide))

/-- A slot strictly under an arc stays at least two below it. -/
theorem leg_low {i p t} (h : D.leg (D.page i) p t) (lo : D.left i < p) (hi : p < D.right i) :
    t + 2 ≤ D.height i := by
  have h3 := D.high i
  rcases h with ⟨h, _⟩ | ⟨j, e, ends, _, le⟩
  · omega
  · have ne : i ≠ j := by intro e; subst e; omega
    have := D.clear i j ne e.symm (by omega)
    omega

theorem overlap {i j} (ne : i ≠ j) (pg : D.page i = D.page j) (a : D.left i < D.right j)
    (b : D.left j < D.right i) :
    D.height i + 2 ≤ D.height j ∨ D.height j + 2 ≤ D.height i := by
  have c := D.clear i j ne pg
  have c' := D.clear j i (Ne.symm ne) pg.symm
  have t := D.twin i j ne pg
  omega

/-- The neighbours of a pose at height two or more that pass the gate stay on its page. -/
theorem near_spot {c g x t} (n : Near c (spot g x t)) (gate : Gate c.y c.z) (two : 2 ≤ t) :
    ∃ x' t', c = spot g x' t' ∧
      ((t' = t ∧ (x' = x + 1 ∨ x = x' + 1)) ∨ (x' = x ∧ (t' = t + 1 ∨ t = t' + 1))) := by
  obtain ⟨a, b, c⟩ := c
  cases g <;> simp only [spot, Near, Gate] at n gate
  · exact ⟨a, b, by simp only [spot, Pos.mk.injEq, true_and]; omega, by omega⟩
  · exact ⟨a, -b, by simp only [spot, Pos.mk.injEq, true_and]; omega, by omega⟩
  · exact ⟨a, c, by simp only [spot, Pos.mk.injEq, true_and, and_true]; omega, by omega⟩
  · exact ⟨a, -c, by simp only [spot, Pos.mk.injEq, true_and]; omega, by omega⟩

theorem apart {p i c} (h : D.station p c) (k : D.corridor i c) : False := by
  obtain ⟨lo, hi, e⟩ := k
  have h3 := D.high i
  rw [e] at h
  obtain ⟨hx, l⟩ := station_spot h (by omega)
  have := leg_low l (by omega) (by omega)
  omega

theorem corridor_inj {i j c} (h : D.corridor i c) (k : D.corridor j c) : i = j := by
  obtain ⟨lo, hi, e⟩ := h
  obtain ⟨lo', hi', e'⟩ := k
  have h3 := D.high i
  have h3' := D.high j
  obtain ⟨pg, _, ht⟩ := spot_inj (e.symm.trans e') (by omega) (by omega)
  refine Classical.byContradiction fun ne => ?_
  have := overlap ne pg (by omega) (by omega)
  omega

/-! ### Steps between places -/

theorem station_step {p q c d} (h : D.station p c) (k : D.station q d) (n : Near c d) : p = q := by
  have a := station_x h
  have b := station_x k
  unfold Near at n
  omega

theorem corridor_step {i j c d} (h : D.corridor i c) (k : D.corridor j d) (n : Near c d) :
    i = j := by
  have gate := (corridor_legal h).2.2
  obtain ⟨lo, hi, e⟩ := h
  obtain ⟨lo', hi', e'⟩ := k
  have h3 := D.high i
  have h3' := D.high j
  rw [e'] at n
  obtain ⟨x, t, f, m⟩ := near_spot n gate (by omega)
  obtain ⟨pg, hx, ht⟩ := spot_inj (e.symm.trans f) (by omega) (by omega)
  refine Classical.byContradiction fun ne => ?_
  have := overlap ne pg (by omega) (by omega)
  omega

/-- A station and the inside of an arc meet only where the arc ends at the station. -/
theorem mouth {p i c d} (h : D.station p c) (k : D.corridor i d) (n : Near c d) :
    (p = D.left i ∧ c = spot (D.page i) (2 * D.left i) (D.height i) ∧
      d = spot (D.page i) (2 * D.left i + 1) (D.height i)) ∨
    (p = D.right i ∧ c = spot (D.page i) (2 * D.right i) (D.height i) ∧
      d = spot (D.page i) (2 * D.right i - 1) (D.height i)) := by
  have gate := (station_legal h).2.2
  obtain ⟨lo, hi, e⟩ := k
  have h3 := D.high i
  rw [e] at n
  obtain ⟨x, t, f, m⟩ := near_spot n gate (by omega)
  rw [f] at h
  obtain ⟨hx, l⟩ := station_spot h (by omega)
  have low := leg_low l
  have ord := D.order i
  rcases m with ⟨rfl, m⟩ | ⟨m, m'⟩
  · by_cases pl : p = D.left i
    · refine Or.inl ⟨pl, ?_, ?_⟩
      · rw [f, hx, pl]
      · rw [e, show d.x = 2 * D.left i + 1 by omega]
    · have pr : p = D.right i := by omega
      refine Or.inr ⟨pr, ?_, ?_⟩
      · rw [f, hx, pr]
      · rw [e, show d.x = 2 * D.right i - 1 by omega]
  · have := low (by omega) (by omega)
    omega

end Drawing

theorem spot_along {g : Page} {x x' t : Int} (h : x' = x + 1 ∨ x = x' + 1) :
    Near (spot g x t) (spot g x' t) := by
  cases g <;> exact near_x h

theorem spot_climb {g : Page} {x t t' : Int} (h : t' = t + 1 ∨ t = t' + 1) :
    Near (spot g x t) (spot g x t') := by
  cases g
  · exact near_y h
  · exact near_y (by omega)
  · exact near_z h
  · exact near_z (by omega)

/-- Number of steps along the gate from a pose to the corner `y = z = 1`. -/
def rise (c : Pos) : Nat := (c.y - 1).natAbs + (c.z - 1).natAbs

theorem rise_spot {g : Page} {x x' t t' : Int} (one : 1 ≤ t') (lt : t' < t) :
    rise (spot g x' t') < rise (spot g x t) := by
  cases g <;> simp only [rise, spot] <;> omega

/-- In the gate at most one neighbour is closer to the corner. -/
theorem rise_one {y z a b a' b' : Int} (h : Gate y z) (h1 : Gate a b) (h2 : Gate a' b')
    (n1 : (z = b ∧ (a = y + 1 ∨ y = a + 1)) ∨ (y = a ∧ (b = z + 1 ∨ z = b + 1)))
    (n2 : (z = b' ∧ (a' = y + 1 ∨ y = a' + 1)) ∨ (y = a' ∧ (b' = z + 1 ∨ z = b' + 1)))
    (l1 : (a - 1).natAbs + (b - 1).natAbs < (y - 1).natAbs + (z - 1).natAbs)
    (l2 : (a' - 1).natAbs + (b' - 1).natAbs < (y - 1).natAbs + (z - 1).natAbs) :
    a = a' ∧ b = b' := by
  unfold Gate at *
  rcases n1 with ⟨rfl, n1⟩ | ⟨rfl, n1⟩ <;> rcases n2 with ⟨rfl, n2⟩ | ⟨rfl, n2⟩
  · omega
  · exfalso; omega
  · exfalso; omega
  · omega

namespace Drawing
variable {D : Drawing}

/-! ### Stations and corridors are trees -/

theorem station_tree {p} (hp : p < D.points) : Tree Near (D.station p) := by
  refine Tree.of_rank Near.symm rise ⟨2 * p, 1, 1⟩ ⟨hp, Or.inr (Or.inl rfl)⟩ ?_ ?_ ?_
  · -- one step towards the corner
    intro c h ne
    have slot : ∀ {g t}, D.leg g p t → D.station p (spot g (2 * p) t) :=
      fun l => ⟨hp, Or.inl ⟨_, _, l, rfl⟩⟩
    rcases h.2 with ⟨g, t, l, rfl⟩ | rfl | rfl | ⟨rfl, _⟩
    · have one := leg_pos l
      by_cases e : t = 1
      · subst e
        cases g
        · exact ⟨⟨2 * p, 1, 1⟩, ⟨hp, Or.inr (Or.inl rfl)⟩, near_z (Or.inl rfl),
            (by decide : 0 < 1)⟩
        · exact ⟨⟨2 * p, -1, 1⟩, ⟨hp, Or.inr (Or.inr (Or.inl rfl))⟩, near_z (Or.inl rfl),
            (by decide : 2 < 3)⟩
        · exact ⟨⟨2 * p, 1, 1⟩, ⟨hp, Or.inr (Or.inl rfl)⟩, near_y (Or.inl rfl),
            (by decide : 0 < 1)⟩
        · exact ⟨⟨2 * p, 1, -1⟩, ⟨hp, Or.inr (Or.inr (Or.inr ⟨rfl, l⟩))⟩, near_y (Or.inl rfl),
            (by decide : 2 < 3)⟩
      · exact ⟨spot g (2 * p) (t - 1), slot (leg_down l (by omega) (by omega)),
          spot_climb (by omega), rise_spot (by omega) (by omega)⟩
    · exact absurd rfl ne
    · exact ⟨spot .front (2 * p) 1, slot (leg_one (by decide)), near_y (Or.inl rfl),
        (by decide : 1 < 2)⟩
    · exact ⟨spot .up (2 * p) 1, slot (leg_one (by decide)), near_z (Or.inl rfl),
        (by decide : 1 < 2)⟩
  · intro c d e hc hd he n1 n2 l1 l2
    have x1 := station_x hc
    have x2 := station_x hd
    have x3 := station_x he
    have := rise_one (station_legal hc).2.2 (station_legal hd).2.2 (station_legal he).2.2
      (by unfold Near at n1; omega) (by unfold Near at n2; omega) l1 l2
    exact Pos.eq (by omega) this.1 this.2
  · intro c d hc hd n
    have x1 := station_x hc
    have x2 := station_x hd
    unfold Near at n
    unfold rise
    omega

theorem corridor_tree (i : D.Arc) : Tree Near (D.corridor i) := by
  have ord := D.order i
  refine Tree.of_rank Near.symm (fun c => (c.x - 2 * D.left i).natAbs)
    (spot (D.page i) (2 * D.left i + 1) (D.height i)) (corridor_mid (by omega) (by omega)) ?_ ?_ ?_
  · rintro c ⟨lo, hi, e⟩ ne
    have far : c.x ≠ 2 * D.left i + 1 := fun h => ne (by rw [e, h])
    refine ⟨spot (D.page i) (c.x - 1) (D.height i), corridor_mid (by omega) (by omega), ?_, ?_⟩
    · have := spot_along (g := D.page i) (x := c.x) (x' := c.x - 1) (t := D.height i) (by omega)
      rwa [← e] at this
    · simp only [spot_x]; omega
  · rintro c d e ⟨lo, _, _⟩ ⟨lo1, _, hd⟩ ⟨lo2, _, he⟩ n1 n2 l1 l2
    simp only at l1 l2
    have : d.x = e.x := by unfold Near at n1 n2; omega
    rw [hd, he, this]
  · rintro c d ⟨lo, _, hc⟩ ⟨lo1, _, hd⟩ n
    have : c.x ≠ d.x := fun h => n.ne (by rw [hc, hd, h])
    simp only
    omega

/-! ### No two coordinates are ever free at the same time -/

/-- A step that keeps `x` happens inside a station. -/
theorem upright {c d} (h : D.legal c) (k : D.legal d) (n : Near c d) (x : c.x = d.x) :
    ∃ p, D.station p c ∧ D.station p d := by
  rcases cover h with ⟨p, h⟩ | ⟨i, h⟩ <;> rcases cover k with ⟨q, k⟩ | ⟨j, k⟩
  · exact ⟨p, h, station_step h k n ▸ k⟩
  · rcases mouth h k n with ⟨_, e, f⟩ | ⟨_, e, f⟩ <;> rw [e, f, spot_x, spot_x] at x <;> omega
  · rcases mouth k h n.symm with ⟨_, e, f⟩ | ⟨_, e, f⟩ <;> rw [e, f, spot_x, spot_x] at x <;> omega
  · have := corridor_step h k n
    subst this
    exact absurd (by rw [h.2.2, k.2.2, x]) n.ne

/-- A step keeps `x`, or it keeps both `y` and `z`. -/
theorem step_cases {c d : Pos} (n : Near c d) :
    c.x = d.x ∨ (c.y = d.y ∧ c.z = d.z ∧ (d.x = c.x + 1 ∨ c.x = d.x + 1)) := by
  unfold Near at n; omega

/-- A square with a step that keeps `x` is degenerate. -/
theorem flat_upright {c d e f} (hc : D.legal c) (hd : D.legal d) (he : D.legal e) (hf : D.legal f)
    (cd : Near c d) (de : Near d e) (cf : Near c f) (fe : Near f e) (x : c.x = d.x) :
    c = e ∨ d = f := by
  obtain ⟨p, c1, d1⟩ := upright hc hd cd x
  have cx := station_x c1
  rcases step_cases de with x1 | ⟨y1, z1, x1⟩
  · rcases step_cases cf with x2 | ⟨y2, z2, x2⟩
    · -- all four poses are at one spine point
      obtain ⟨q, d2, e1⟩ := upright hd he de x1
      obtain ⟨r, c2, f1⟩ := upright hc hf cf x2
      have pq : q = p := by have := station_x d2; omega
      have pr : r = p := by have := station_x c2; omega
      subst pq; subst pr
      exact (station_tree c1.1).no_square (fun _ n => n.ne rfl) c1 d1 e1 f1 cd cf fe de.symm
    · rcases step_cases fe with _ | ⟨y3, z3, _⟩
      · exfalso; omega
      · exact Or.inl (Pos.eq (by omega) (y2.trans y3) (z2.trans z3))
  · rcases step_cases fe with x3 | ⟨y3, z3, _⟩
    · rcases step_cases cf with _ | ⟨_, _, _⟩
      · omega
      · obtain ⟨q, f1, _⟩ := upright hf he fe x3
        have := station_x f1
        omega
    · rcases step_cases cf with _ | ⟨y2, z2, _⟩
      · exact Or.inr (Pos.eq (by omega) (y1.trans y3.symm) (z1.trans z3.symm))
      · exact absurd (Pos.eq x ((y2.trans y3).trans y1.symm) ((z2.trans z3).trans z1.symm)) cd.ne

/-- No four legal poses form a square of steps, so no pose ever lets two bars move
    independently. -/
theorem flat {c d e f} (hc : D.legal c) (hd : D.legal d) (he : D.legal e) (hf : D.legal f)
    (cd : Near c d) (de : Near d e) (cf : Near c f) (fe : Near f e) : c = e ∨ d = f := by
  rcases step_cases cd with x | ⟨y1, z1, x1⟩
  · exact flat_upright hc hd he hf cd de cf fe x
  rcases step_cases de with x | ⟨y2, z2, x2⟩
  · exact (flat_upright he hd hc hf de.symm cd.symm fe.symm cf.symm x.symm).imp Eq.symm id
  rcases step_cases cf with x | ⟨y3, z3, x3⟩
  · exact (flat_upright hc hf he hd cf fe cd de x).imp id Eq.symm
  rcases step_cases fe with x | ⟨_, _, x4⟩
  · exact (flat_upright he hf hc hd fe.symm cf.symm de.symm cd.symm x.symm).imp Eq.symm Eq.symm
  by_cases x : c.x = e.x
  · exact Or.inl (Pos.eq x (y1.trans y2) (z1.trans z2))
  · exact Or.inr (Pos.eq (by omega) (y1.symm.trans y3) (z1.symm.trans z3))

end Drawing

/-! ### A drawing reads as its own graph -/

/-- The graph of a drawing: spine points and arcs. -/
def Drawing.graph (D : Drawing) : Graph where
  V := { p : Nat // p < D.points }
  E := D.Arc
  tail := fun i => ⟨D.left i, Nat.lt_trans (D.order i) (D.inside i)⟩
  head := fun i => ⟨D.right i, D.inside i⟩

def Drawing.cells (D : Drawing) : Place D.graph → Pos → Prop
  | .station p => D.station p.val
  | .corridor i => D.corridor i

def Drawing.inner (D : Drawing) (i : D.Arc) : Bool → Pos
  | true => spot (D.page i) (2 * D.right i - 1) (D.height i)
  | false => spot (D.page i) (2 * D.left i + 1) (D.height i)

def Drawing.outer (D : Drawing) (i : D.Arc) : Bool → Pos
  | true => spot (D.page i) (2 * D.right i) (D.height i)
  | false => spot (D.page i) (2 * D.left i) (D.height i)

/-- The machine of a drawing reads as the graph of the drawing. -/
def Drawing.reading (D : Drawing) : Reading Near D.legal D.graph where
  cells := D.cells
  inner := D.inner
  outer := D.outer
  legal := by
    intro q c h
    cases q with
    | station p => exact Drawing.station_legal h
    | corridor i => exact Drawing.corridor_legal h
  cover := by
    intro c h
    rcases Drawing.cover h with ⟨p, h⟩ | ⟨i, h⟩
    · exact ⟨.station ⟨p, h.1⟩, h⟩
    · exact ⟨.corridor i, h⟩
  apart := by
    intro q r c h k
    cases q with
    | station p =>
      cases r with
      | station q =>
        have := Drawing.station_x h
        have := Drawing.station_x k
        exact congrArg Place.station (Subtype.ext (by omega))
      | corridor i => exact (Drawing.apart h k).elim
    | corridor i =>
      cases r with
      | station q => exact (Drawing.apart k h).elim
      | corridor j => exact congrArg Place.corridor (Drawing.corridor_inj h k)
  inner_mem := by
    intro i b
    have := D.order i
    cases b
    · exact Drawing.corridor_mid (by omega) (by omega)
    · exact Drawing.corridor_mid (by omega) (by omega)
  outer_mem := by
    intro i b
    cases b
    · exact ⟨Nat.lt_trans (D.order i) (D.inside i), Or.inl ⟨_, _, Drawing.leg_top (Or.inl rfl), rfl⟩⟩
    · exact ⟨D.inside i, Or.inl ⟨_, _, Drawing.leg_top (Or.inr rfl), rfl⟩⟩
  mouth := by
    intro i b
    cases b
    · exact spot_along (by omega)
    · exact spot_along (by omega)
  sound := by
    intro q r c d h k n
    cases q with
    | station p =>
      cases r with
      | station q => exact Or.inl (congrArg Place.station (Subtype.ext (Drawing.station_step h k n)))
      | corridor i =>
        rcases Drawing.mouth h k n with ⟨_, e, f⟩ | ⟨_, e, f⟩
        · exact Or.inr (Or.inr ⟨i, false, e, f⟩)
        · exact Or.inr (Or.inr ⟨i, true, e, f⟩)
    | corridor i =>
      cases r with
      | station q =>
        rcases Drawing.mouth k h n.symm with ⟨_, e, f⟩ | ⟨_, e, f⟩
        · exact Or.inr (Or.inl ⟨i, false, f, e⟩)
        · exact Or.inr (Or.inl ⟨i, true, f, e⟩)
      | corridor j => exact Or.inl (congrArg Place.corridor (Drawing.corridor_step h k n))
  ends := by
    intro i h
    have := D.order i
    have e := congrArg Pos.x h.2
    simp only [Drawing.outer, spot_x] at e
    omega

/-- Every spine point and every arc is a tree of poses, and no legal square exists. -/
theorem Drawing.sharp (D : Drawing) : D.reading.Sharp := by
  refine ⟨?_, Drawing.flat⟩
  intro q
  cases q with
  | station p => exact Drawing.station_tree p.property
  | corridor i => exact Drawing.corridor_tree i


/-! ### Heights for arcs without crossings -/

/-- Any arcs without crossings can be given heights: an arc of length `l` runs at height `2l+1`.
    Two arcs on one page must not share both ends. -/
def Drawing.wide (points : Nat) (Arc : Type) (left right : Arc → Nat) (page : Arc → Page)
    (order : ∀ i, left i < right i) (inside : ∀ i, right i < points)
    (crossing : ∀ i j, page i = page j → ¬ (left i < left j ∧ left j < right i ∧ right i < right j))
    (distinct : ∀ i j, page i = page j → left i = left j → right i = right j → i = j) :
    Drawing where
  points := points
  Arc := Arc
  left := left
  right := right
  page := page
  height i := 2 * (right i - left i) + 1
  rear := fun _ => True
  order := order
  inside := inside
  high := by intro i; have := order i; simp only; omega
  clear := by
    intro i j ne pg under
    have a := order i
    have b := order j
    have c := crossing i j pg
    have c' := crossing j i pg.symm
    have d := distinct i j pg
    simp only
    have : ¬ (left i = left j ∧ right i = right j) := fun h => ne (d h.1 h.2)
    omega
  twin := fun i j ne pg l r => absurd (distinct i j pg l r) ne

/-! ### Two small machines that no flat maze can imitate -/

/-- A drawing given as a list of arcs `(left, right, page)`, with the heights of `Drawing.wide`. -/
def table (points : Nat) (l : List (Nat × Nat × Page))
    (order : ∀ i : Fin l.length, (l.get i).1 < (l.get i).2.1)
    (inside : ∀ i : Fin l.length, (l.get i).2.1 < points)
    (crossing : ∀ i j : Fin l.length, (l.get i).2.2 = (l.get j).2.2 →
      ¬ ((l.get i).1 < (l.get j).1 ∧ (l.get j).1 < (l.get i).2.1 ∧ (l.get i).2.1 < (l.get j).2.1))
    (distinct : ∀ i j : Fin l.length, (l.get i).2.2 = (l.get j).2.2 → (l.get i).1 = (l.get j).1 →
      (l.get i).2.1 = (l.get j).2.1 → i = j) : Drawing :=
  Drawing.wide points (Fin l.length) (fun i => (l.get i).1) (fun i => (l.get i).2.1)
    (fun i => (l.get i).2.2) order inside crossing distinct

/-- All ten pairs of five points. -/
def five : Drawing :=
  table 5 [(0, 1, .up), (1, 2, .up), (2, 3, .up), (3, 4, .up), (1, 3, .up), (0, 3, .up),
    (0, 4, .up), (2, 4, .down), (1, 4, .down), (0, 2, .front)]
    (by decide) (by decide) (by decide) (by decide)

/-- Three houses `0, 3, 5` and three wells `1, 2, 4`, each house joined to each well. -/
def wells : Drawing :=
  table 6 [(0, 1, .up), (2, 3, .up), (3, 4, .up), (4, 5, .up), (1, 3, .up), (1, 5, .up),
    (0, 2, .down), (2, 5, .down), (0, 4, .front)]
    (by decide) (by decide) (by decide) (by decide)

instance existsFin {n : Nat} (p : Fin n → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (¬ ∀ i, ¬ p i)
    ⟨fun h => Classical.byContradiction fun k => h fun i q => k ⟨i, q⟩, fun ⟨i, q⟩ h => h i q⟩

/-- **The complete graph on five vertices.** The machine `five` has five stations, and each pair of
    stations is joined by exactly one corridor. -/
theorem complete_five : (∀ a b : Fin 5, a < b → ∃ i : Fin 10, (five.left i = a ∧ five.right i = b) ∧
      ∀ j : Fin 10, five.left j = a ∧ five.right j = b → j = i) ∧
    ∃ R : Reading Near (Legal five.Rxy five.Rxz Gate) five.graph, R.Sharp :=
  ⟨by decide, five.reading, five.sharp⟩

/-- **Three houses and three wells.** -/
theorem three_wells : (∀ a ∈ [0, 3, 5], ∀ b ∈ [1, 2, 4], ∃ i : Fin 9,
      (wells.left i = min a b ∧ wells.right i = max a b) ∧
      ∀ j : Fin 9, wells.left j = min a b ∧ wells.right j = max a b → j = i) ∧
    ∃ R : Reading Near (Legal wells.Rxy wells.Rxz Gate) wells.graph, R.Sharp :=
  ⟨by decide, wells.reading, wells.sharp⟩

/-! ## Every finite graph has a drawing on three pages -/

/-- Offset of the strand `v` inside block `s`. Every layer of nested arcs reverses the order. -/
def lane (n s v : Nat) : Nat := if s % 2 = 0 then v else n - 1 - v

/-- Spine point of the strand `v` in block `s`. -/
def knot (n s v : Nat) : Nat := s * n + lane n s v

theorem lane_lt {n s v : Nat} (h : v < n) : lane n s v < n := by
  unfold lane; split <;> omega

theorem lane_next {n s v : Nat} (h : v < n) : lane n (s + 1) v = n - 1 - lane n s v := by
  unfold lane
  by_cases e : s % 2 = 0
  · rw [if_pos e, if_neg (by omega)]
  · rw [if_neg e, if_pos (by omega)]; omega

theorem lane_twice {n s v : Nat} (h : v < n) : lane n s (lane n s v) = v := by
  unfold lane; split <;> omega

theorem lane_inj {n s v w : Nat} (hv : v < n) (hw : w < n) (h : lane n s v = lane n s w) : v = w := by
  rw [← lane_twice (s := s) hv, h, lane_twice hw]

theorem block_le {n s t : Nat} (h : s < t) : s * n + n ≤ t * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem knot_block {n s v : Nat} (h : v < n) : s * n ≤ knot n s v ∧ knot n s v < s * n + n := by
  have := lane_lt (s := s) h
  unfold knot; omega

theorem knot_inj {n s t v w : Nat} (hv : v < n) (hw : w < n) (h : knot n s v = knot n t w) :
    v = w ∧ s = t := by
  have a := knot_block (s := s) hv
  have b := knot_block (s := t) hw
  have e : s = t := by
    rcases Nat.lt_trichotomy s t with l | l | l
    · have := block_le (n := n) l; omega
    · exact l
    · have := block_le (n := n) l; omega
  subst e
  unfold knot at h
  exact ⟨lane_inj (s := s) hv hw (by omega), rfl⟩

/-- Arcs of the drawing: strand arcs between consecutive blocks, and one link for each edge. -/
inductive Wire (n m : Nat)
  | strand (s : Fin (2 * m)) (v : Fin n)
  | link (e : Fin m)

/-- The woven drawing of a graph with vertices `0, ..., n-1` and edges `0, ..., m-1`.

    There are `2m+1` blocks of `n` spine points. The strand of each vertex runs through all
    blocks on nested arcs, alternately on the upper and the lower page. The edge `e` is one arc of
    height three on the front page from the strand of its tail in block `2e` to the strand of its
    head in block `2e+1`. The back page stays empty. -/
def weave (n m : Nat) (tail head : Fin m → Fin n) : Drawing where
  points := (2 * m + 1) * n
  Arc := Wire n m
  left
    | .strand s v => knot n s v
    | .link e => knot n (2 * e) (tail e)
  right
    | .strand s v => knot n (s + 1) v
    | .link e => knot n (2 * e + 1) (head e)
  page
    | .strand s _ => if s.val % 2 = 0 then .up else .down
    | .link _ => .front
  height
    | .strand s v => 2 * (n - lane n s v) + 1
    | .link _ => 3
  rear := fun _ => False
  order := by
    intro i
    cases i with
    | strand s v =>
      have a := knot_block (s := s) v.isLt
      have b := knot_block (s := s + 1) v.isLt
      rw [Nat.succ_mul] at b
      simp only
      omega
    | link e =>
      have a := knot_block (s := 2 * e) (tail e).isLt
      have b := knot_block (s := 2 * e + 1) (head e).isLt
      rw [Nat.succ_mul] at b
      simp only
      omega
  inside := by
    intro i
    cases i with
    | strand s v =>
      have a := knot_block (s := s + 1) v.isLt
      have b := block_le (n := n) (show s.val + 1 < 2 * m + 1 by omega)
      simp only
      omega
    | link e =>
      have a := knot_block (s := 2 * e + 1) (head e).isLt
      have b := block_le (n := n) (show 2 * e.val + 1 < 2 * m + 1 by omega)
      simp only
      omega
  high := by
    intro i
    cases i with
    | strand s v =>
      have := lane_lt (s := s) v.isLt
      simp only
      omega
    | link e => exact Nat.le_refl _
  clear := by
    intro i j ne pg under
    cases i with
    | strand s v =>
      cases j with
      | strand t w =>
        have a := knot_block (s := s) v.isLt
        have b := knot_block (s := t) w.isLt
        have a' := knot_block (s := s + 1) v.isLt
        have b' := knot_block (s := t + 1) w.isLt
        rw [Nat.succ_mul] at a' b'
        have same : s.val % 2 = t.val % 2 := by
          simp only at pg
          by_cases x : s.val % 2 = 0 <;> by_cases y : t.val % 2 = 0 <;> simp [x, y] at pg <;> omega
        simp only at under ⊢
        rcases Nat.lt_trichotomy s.val t.val with l | l | l
        · have := block_le (n := n) (show s.val + 1 < t.val by omega)
          rw [Nat.succ_mul] at this
          omega
        · have e : s = t := Fin.ext l
          subst e
          have n1 := lane_next (s := s) v.isLt
          have n2 := lane_next (s := s) w.isLt
          have l1 := lane_lt (s := s) v.isLt
          have l2 := lane_lt (s := s) w.isLt
          unfold knot at under
          omega
        · have := block_le (n := n) (show t.val + 1 < s.val by omega)
          rw [Nat.succ_mul] at this
          omega
      | link f => simp only at pg; split at pg <;> exact Page.noConfusion pg
    | link e =>
      cases j with
      | strand t w => simp only at pg; split at pg <;> exact Page.noConfusion pg
      | link f =>
        have a := knot_block (s := 2 * e) (tail e).isLt
        have a' := knot_block (s := 2 * e + 1) (head e).isLt
        have b := knot_block (s := 2 * f) (tail f).isLt
        have b' := knot_block (s := 2 * f + 1) (head f).isLt
        rw [Nat.succ_mul] at a' b'
        simp only at under ⊢
        rcases Nat.lt_trichotomy e.val f.val with l | l | l
        · have := block_le (n := n) (show 2 * e.val + 1 < 2 * f.val by omega)
          rw [Nat.succ_mul] at this
          omega
        · exact absurd (congrArg Wire.link (Fin.ext l)) ne
        · have := block_le (n := n) (show 2 * f.val + 1 < 2 * e.val by omega)
          rw [Nat.succ_mul] at this
          omega
  twin := by
    intro i j ne pg le _
    cases i with
    | strand s v =>
      cases j with
      | strand t w =>
        obtain ⟨a, b⟩ := knot_inj v.isLt w.isLt le
        exact absurd (by rw [Fin.ext a, Fin.ext b]) ne
      | link f => simp only at pg; split at pg <;> exact Page.noConfusion pg
    | link e =>
      cases j with
      | strand t w => simp only at pg; split at pg <;> exact Page.noConfusion pg
      | link f =>
        have := (knot_inj (tail e).isLt (tail f).isLt le).2
        exact absurd (congrArg Wire.link (Fin.ext (by omega))) ne

/-! ### The strands of the woven drawing shrink to the graph -/

theorem knot_lt {n m s v : Nat} (hs : s ≤ 2 * m) (hv : v < n) : knot n s v < (2 * m + 1) * n := by
  have a := knot_block (s := s) hv
  have b := block_le (n := n) (show s < 2 * m + 1 by omega)
  omega

/-- Every spine point lies on a strand. -/
theorem knot_onto {n m p : Nat} (h : p < (2 * m + 1) * n) :
    ∃ s v, s ≤ 2 * m ∧ v < n ∧ p = knot n s v := by
  have pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · subst e; simp at h
    · exact e
  have r := Nat.mod_lt p pos
  have d : p / n < 2 * m + 1 := (Nat.div_lt_iff_lt_mul pos).mpr h
  refine ⟨p / n, lane n (p / n) (p % n), by omega, lane_lt r, ?_⟩
  unfold knot
  rw [lane_twice r, Nat.mul_comm]
  exact (Nat.div_add_mod p n).symm

/-- The woven drawing shrinks to the graph it was made from. -/
def weave_strands (n m : Nat) (tail head : Fin m → Fin n) :
    Strands (weave n m tail head).graph (finite n m tail head) where
  len := 2 * m
  point := fun (v : Fin n) s => ⟨knot n (min s (2 * m)) v, knot_lt (Nat.min_le_right _ _) v.isLt⟩
  arc := fun v s h => .strand ⟨s, h⟩ v
  link e := .link e
  arc_tail := by
    intro v s h
    apply Subtype.ext
    simp only [Drawing.graph, weave, Nat.min_eq_left (Nat.le_of_lt h)]
  arc_head := by
    intro v s h
    apply Subtype.ext
    simp only [Drawing.graph, weave, Nat.min_eq_left (Nat.succ_le_of_lt h)]
  link_tail := by
    intro (e : Fin m)
    have le : 2 * e.val ≤ 2 * m := by omega
    refine ⟨2 * e, le, Subtype.ext ?_⟩
    simp only [Drawing.graph, weave, finite, Nat.min_eq_left le]
  link_head := by
    intro (e : Fin m)
    have le : 2 * e.val + 1 ≤ 2 * m := by omega
    refine ⟨2 * e + 1, le, Subtype.ext ?_⟩
    simp only [Drawing.graph, weave, finite, Nat.min_eq_left le]
  points := by
    rintro ⟨p, h⟩
    obtain ⟨s, v, hs, hv, rfl⟩ := knot_onto h
    refine ⟨(⟨v, hv⟩ : Fin n), s, hs, Subtype.ext ?_⟩
    simp only [Nat.min_eq_left hs]
  arcs := by
    intro i
    cases i with
    | strand s v => exact Or.inl ⟨v, s.val, s.isLt, rfl⟩
    | link e => exact Or.inr ⟨e, rfl⟩
  point_inj := by
    intro (v : Fin n) (w : Fin n) s t hs ht h
    have h := congrArg Subtype.val h
    simp only [Nat.min_eq_left hs, Nat.min_eq_left ht] at h
    obtain ⟨a, b⟩ := knot_inj v.isLt w.isLt h
    exact ⟨Fin.ext a, b⟩
  link_inj := Wire.link.inj
  link_arc := Wire.noConfusion


/-! ### The machine is small in both mazes -/

namespace Drawing
variable {D : Drawing}

theorem maze_low {g x t} {h : Nat} (m : D.maze g x t) (one : 1 ≤ h)
    (le : ∀ i, D.page i = g → D.height i ≤ h) : t ≤ h := by
  rcases m with ⟨_, _, _, ⟨_, _⟩ | ⟨i, pg, _, _, _⟩⟩ | ⟨i, pg, _, _, _⟩
  · omega
  · have := le i pg; omega
  · have := le i pg; omega

/-- A page without arcs and without spare doors is empty. -/
theorem maze_back {x t} (none : ∀ i, D.page i ≠ .back) (rear : ∀ p, ¬ D.rear p) :
    ¬ D.maze .back x t := by
  rintro (⟨p, _, _, ⟨_, r⟩ | ⟨i, pg, _⟩⟩ | ⟨i, pg, _⟩)
  · exact rear p (r rfl)
  · exact none i pg
  · exact none i pg

end Drawing

section Bounds
variable {n m : Nat} {tail head : Fin m → Fin n} {x y z : Int}

/-- In the first maze `y` stays within `2n+1` of the highway. -/
theorem weave_xy (h : (weave n m tail head).Rxy x y) :
    0 ≤ x ∧ x ≤ 2 * ((2 * m + 1) * n : Nat) - 2 ∧ -(2 * n + 1) ≤ y ∧ y ≤ 2 * n + 1 := by
  obtain ⟨x0, x1, h⟩ := h
  have low : ∀ g, g ≠ .front → ∀ i, (weave n m tail head).page i = g →
      (weave n m tail head).height i ≤ 2 * n + 1 := by
    intro g ne i pg
    cases i with
    | strand s v => simp only [weave]; omega
    | link e => exact absurd pg.symm ne
  simp only [weave] at x1
  refine ⟨x0, by omega, ?_⟩
  rcases h with h | h | h
  · omega
  · have a := Drawing.maze_pos h
    have b := Drawing.maze_low h (by omega) (low _ (by decide))
    omega
  · have a := Drawing.maze_pos h
    have b := Drawing.maze_low h (by omega) (low _ (by decide))
    omega

/-- In the second maze `z` has only four positions, for every graph. -/
theorem weave_xz (h : (weave n m tail head).Rxz x z) :
    0 ≤ x ∧ x ≤ 2 * ((2 * m + 1) * n : Nat) - 2 ∧ 0 ≤ z ∧ z ≤ 3 := by
  obtain ⟨x0, x1, h⟩ := h
  simp only [weave] at x1
  refine ⟨x0, by omega, ?_⟩
  rcases h with h | h | h
  · omega
  · have a := Drawing.maze_pos h
    have b := Drawing.maze_low (h := 3) h (by omega) (by
      intro i pg
      cases i with
      | strand s v => simp only [weave] at pg; split at pg <;> exact Page.noConfusion pg
      | link e => exact Nat.le_refl _)
    omega
  · refine absurd h (Drawing.maze_back ?_ fun _ h => h)
    intro i pg
    cases i with
    | strand s v => simp only [weave] at pg; split at pg <;> exact Page.noConfusion pg
    | link e => exact Page.noConfusion pg

end Bounds

/-! ## The universal statement -/

/-- **Three flat mazes play every finite graph.** Take any graph with vertices `0, ..., n-1` and
    edges `0, ..., m-1`. Loops and parallel edges are allowed. There are two flat mazes `Rxy` and
    `Rxz`, both finite, so that the machine with the fixed rule `Gate` reads as that graph: each
    vertex is a tree of poses, each edge is a tree of poses with exactly one step to the station
    at each of its two ends, every legal pose belongs to one of them, and no legal square exists. -/
theorem three_mazes (n m : Nat) (tail head : Fin m → Fin n) :
    ∃ Rxy Rxz : Int → Int → Prop,
      (∀ x y, Rxy x y → 0 ≤ x ∧ x ≤ 2 * ((2 * m + 1) * n : Nat) - 2 ∧
        -(2 * n + 1) ≤ y ∧ y ≤ 2 * n + 1) ∧
      (∀ x z, Rxz x z → 0 ≤ x ∧ x ≤ 2 * ((2 * m + 1) * n : Nat) - 2 ∧ 0 ≤ z ∧ z ≤ 3) ∧
      ∃ R : Reading Near (Legal Rxy Rxz Gate) (finite n m tail head), R.Sharp :=
  ⟨_, _, fun _ _ => weave_xy, fun _ _ => weave_xz,
    (weave_strands n m tail head).merge (weave n m tail head).reading,
    (weave_strands n m tail head).merge_sharp Near.symm (weave n m tail head).sharp⟩

/-- The same in elementary words. There are disjoint nonempty sets of legal poses, one for each
    vertex, and a player gets from one to another without entering a third exactly when the two
    vertices are joined by an edge. -/
theorem three_mazes_plain (n m : Nat) (tail head : Fin m → Fin n) :
    ∃ (Rxy Rxz : Int → Int → Prop) (station : Fin n → Pos → Prop),
      (∀ v, ∃ c, station v c) ∧
      (∀ v c, station v c → Legal Rxy Rxz Gate c) ∧
      (∀ v w c, station v c → station w c → v = w) ∧
      ∀ u v c d, station u c → station v d →
        (Path Near (fun x => Legal Rxy Rxz Gate x ∧ ∀ w, station w x → w = u ∨ w = v) c d ↔
          u = v ∨ ∃ e, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)) := by
  obtain ⟨Rxy, Rxz, _, _, R, sharp⟩ := three_mazes n m tail head
  have ex := sharp.exact Near.symm
  exact ⟨Rxy, Rxz, fun v => R.cells (.station v), fun v => (ex.simple _).some,
    fun _ _ h => R.legal h, fun _ _ _ h k => Place.station.inj (R.apart h k),
    fun u v c d h k => R.neighbours ex Near.symm h k⟩

end ThreeMazes
