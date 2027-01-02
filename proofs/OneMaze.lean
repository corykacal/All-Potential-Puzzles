/-!
One flat maze and two identical combs play every finite graph.

Prepend `StepGraphs.lean`.

A machine has one pose `(x, y, z)` in the integers. One step changes one coordinate by one. Here two
of the three pair rules are fixed for all graphs, and both are the same comb: `Comb y z` between `y`
and `z`, and the comb upside down, `Comb x (2 - z)`, between `x` and `z`. Only the flat maze `Board`
for `(x, y)` depends on the graph, and `z` has three positions. `TwoPositions.lean` shows that two
positions are not enough.

The board is a street map. The vertex `v` owns the avenue `x = 4v + 1`, the edge `e` owns the street
`y = 4e + 1`, and each edge adds two single cells, one for its tail and one for its head. At `z = 0`
the player drives along avenues, at `z = 2` along streets, and only the single cells allow `z = 1`.
So the board is the incidence table of the graph.

`one_maze` is the universal statement and `one_maze_plain` says it without `Reading`. What is proved
here concerns integer triples. The solid parts are not formalized.
-/
namespace OneMaze
open StepGraphs

/-! ## One comb, used twice, and one board -/

/-- The fixed comb. Row `0` is open, row `1` has pairs of holes, row `2` misses every fourth hole. -/
def Comb (t h : Int) : Prop := h = 0 ∨ (h = 1 ∧ 2 ≤ t % 4) ∨ (h = 2 ∧ t % 4 ≠ 0)

/-! ## A staircase of poses is a tree -/

/-- Number of steps from the corner `x = y = 0`, `z = 2`. -/
def rank (c : Pos) : Nat := (c.x + c.y + 2 - c.z).natAbs

def Inside (c : Pos) : Prop := 0 ≤ c.x ∧ 0 ≤ c.y ∧ c.z ≤ 2

theorem rank_ne {c d : Pos} (n : Near c d) (h : Inside c) (k : Inside d) : rank c ≠ rank d := by
  unfold Near at n; unfold Inside at h k; unfold rank; omega

theorem lower {c d : Pos} (n : Near c d) (h : Inside c) (k : Inside d) (l : rank d < rank c) :
    d = ⟨c.x - 1, c.y, c.z⟩ ∨ d = ⟨c.x, c.y - 1, c.z⟩ ∨ d = ⟨c.x, c.y, c.z + 1⟩ := by
  unfold Inside at h k
  unfold rank at l
  rcases n with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
  · exact Or.inl (Pos.eq (by simp only; omega) a.symm b.symm)
  · exact Or.inr (Or.inl (Pos.eq a.symm (by simp only; omega) b.symm))
  · exact Or.inr (Or.inr (Pos.eq a.symm b.symm (by simp only; omega)))

/-- A set of poses is a tree if every pose except the root can go down `x`, down `y` or up `z`
    inside the set, and no pose can do two of these. -/
theorem staircase {S : Pos → Prop} (r : Pos) (hr : S r) (box : ∀ {c}, S c → Inside c)
    (down : ∀ {x y z}, S ⟨x, y, z⟩ → (⟨x, y, z⟩ : Pos) ≠ r →
      S ⟨x - 1, y, z⟩ ∨ S ⟨x, y - 1, z⟩ ∨ S ⟨x, y, z + 1⟩)
    (one : ∀ {x y z}, S ⟨x, y, z⟩ → (S ⟨x - 1, y, z⟩ → ¬ S ⟨x, y - 1, z⟩) ∧
      (S ⟨x - 1, y, z⟩ → ¬ S ⟨x, y, z + 1⟩) ∧ (S ⟨x, y - 1, z⟩ → ¬ S ⟨x, y, z + 1⟩)) :
    Tree Near S := by
  refine Tree.of_rank Near.symm rank r hr ?_ ?_ fun hc hd n => rank_ne n (box hc) (box hd)
  · rintro ⟨x, y, z⟩ hc ne
    have i := box hc
    rcases down hc ne with h | h | h
    · have j := box h
      refine ⟨_, h, near_x (by omega), ?_⟩
      unfold Inside at i j; unfold rank; simp only at i j ⊢; omega
    · have j := box h
      refine ⟨_, h, near_y (by omega), ?_⟩
      unfold Inside at i j; unfold rank; simp only at i j ⊢; omega
    · have j := box h
      refine ⟨_, h, near_z (by omega), ?_⟩
      unfold Inside at i j; unfold rank; simp only at i j ⊢; omega
  · rintro ⟨x, y, z⟩ d e hc hd he n1 n2 l1 l2
    obtain ⟨o1, o2, o3⟩ := one hc
    rcases lower n1 (box hc) (box hd) l1 with h1 | h1 | h1 <;>
      rcases lower n2 (box hc) (box he) l2 with h2 | h2 | h2 <;>
      subst h1 <;> subst h2
    · rfl
    · exact absurd he (o1 hd)
    · exact absurd he (o2 hd)
    · exact absurd hd (o1 he)
    · rfl
    · exact absurd he (o3 hd)
    · exact absurd hd (o2 he)
    · exact absurd hd (o3 he)
    · rfl

/-! ## The board of a graph -/

/-- What every board looks like when the graph is forgotten: avenues, streets and two kinds of
    single cells. -/
def Plan (x y : Int) : Prop :=
  x % 4 = 1 ∨ y % 4 = 1 ∨ (x % 4 = 2 ∧ y % 4 = 3) ∨ (x % 4 = 3 ∧ y % 4 = 2)

theorem corner_low {x y : Int} (h : Plan x y) (h1 : Plan (x - 1) y) (h2 : Plan x (y - 1))
    (a : x % 4 ≠ 0) (b : (x - 1) % 4 ≠ 0) : False := by
  unfold Plan at h h1 h2; omega

theorem corner_high {x y : Int} (h : Plan x y) (h1 : Plan (x - 1) y) (h2 : Plan x (y - 1))
    (a : y % 4 ≠ 0) (b : (y - 1) % 4 ≠ 0) : False := by
  unfold Plan at h h1 h2; omega

section Machine
variable {n m : Nat} (tail head : Fin m → Fin n)

/-- The flat maze of a graph: avenues, streets and two single cells for each edge. -/
def Board (x y : Int) : Prop :=
  0 ≤ x ∧ x ≤ 4 * n ∧ 0 ≤ y ∧ y ≤ 4 * m ∧ (x % 4 = 1 ∨ y % 4 = 1 ∨
    ∃ e : Fin m, (x = 4 * (tail e).val + 2 ∧ y = 4 * e.val + 3) ∨
      (x = 4 * (head e).val + 3 ∧ y = 4 * e.val + 2))

/-- The legal poses of the machine. -/
def legal : Pos → Prop := Legal (Board tail head) (fun x z => Comb x (2 - z)) Comb

/-- The station of `v`: the low poses at its avenue. -/
def station (v : Nat) (c : Pos) : Prop := legal tail head c ∧ c.z = 0 ∧ c.x / 4 = v

/-- The corridor of `e`: the middle and high poses at its street. -/
def corridor (e : Nat) (c : Pos) : Prop := legal tail head c ∧ c.z ≠ 0 ∧ c.y / 4 = e

variable {tail head}

/-! ### Which poses are legal -/

theorem plan {x y : Int} (h : Board tail head x y) : Plan x y := by
  obtain ⟨-, -, -, -, h | h | ⟨e, h⟩⟩ := h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · unfold Plan; omega

theorem low {x y : Int} : legal tail head ⟨x, y, 0⟩ ↔ Board tail head x y ∧ x % 4 ≠ 0 := by
  constructor
  · rintro ⟨b, a, -⟩
    exact ⟨b, by simp only [Comb] at a; omega⟩
  · rintro ⟨b, a⟩
    exact ⟨b, Or.inr (Or.inr ⟨rfl, a⟩), Or.inl rfl⟩

theorem high {x y : Int} : legal tail head ⟨x, y, 2⟩ ↔ Board tail head x y ∧ y % 4 ≠ 0 := by
  constructor
  · rintro ⟨b, -, a⟩
    exact ⟨b, by simp only [Comb] at a; omega⟩
  · rintro ⟨b, a⟩
    exact ⟨b, Or.inl rfl, Or.inr (Or.inr ⟨rfl, a⟩)⟩

/-- The middle poses are the single cells. -/
theorem middle {x y : Int} : legal tail head ⟨x, y, 1⟩ ↔
    ∃ e : Fin m, (x = 4 * (tail e).val + 2 ∧ y = 4 * e.val + 3) ∨
      (x = 4 * (head e).val + 3 ∧ y = 4 * e.val + 2) := by
  constructor
  · rintro ⟨⟨-, -, -, -, b⟩, a, a'⟩
    simp only [Comb] at a a' b
    have a : 2 ≤ x % 4 := by omega
    have a' : 2 ≤ y % 4 := by omega
    rcases b with b | b | b
    · omega
    · omega
    · exact b
  · rintro ⟨e, h⟩
    have h1 := (tail e).isLt
    have h2 := (head e).isLt
    have h3 := e.isLt
    have a : 2 ≤ x % 4 := by omega
    have a' : 2 ≤ y % 4 := by omega
    have b : Board tail head x y :=
      ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr ⟨e, h⟩)⟩
    exact ⟨b, Or.inr (Or.inl ⟨rfl, a⟩), Or.inr (Or.inl ⟨rfl, a'⟩)⟩

/-- Every legal pose is low, middle or high. -/
theorem level {c : Pos} (h : legal tail head c) : c.z = 0 ∨ c.z = 1 ∨ c.z = 2 := by
  have := h.2.2
  unfold Comb at this
  omega

theorem inside {c : Pos} (h : legal tail head c) : Inside c := by
  have := level h
  exact ⟨h.1.1, h.1.2.2.1, by omega⟩

/-! ### Stations and corridors are trees -/

/-- Avenues and streets are low wherever `x` is not a multiple of four. -/
theorem put_low {v : Nat} {x y : Int} (hv : v < n) (y0 : 0 ≤ y) (y1 : y ≤ 4 * m) (xv : x / 4 = v)
    (a : x % 4 ≠ 0) (b : x % 4 = 1 ∨ y % 4 = 1) : station tail head v ⟨x, y, 0⟩ :=
  ⟨low.mpr ⟨⟨by omega, by omega, y0, y1, b.imp id Or.inl⟩, a⟩, rfl, xv⟩

/-- Avenues and streets are high wherever `y` is not a multiple of four. -/
theorem put_high {e : Nat} {x y : Int} (he : e < m) (x0 : 0 ≤ x) (x1 : x ≤ 4 * n) (ye : y / 4 = e)
    (a : y % 4 ≠ 0) (b : x % 4 = 1 ∨ y % 4 = 1) : corridor tail head e ⟨x, y, 2⟩ :=
  ⟨high.mpr ⟨⟨x0, x1, by omega, by omega, b.imp id Or.inl⟩, a⟩, (by decide : (2 : Int) ≠ 0), ye⟩

theorem station_tree {v : Nat} (hv : v < n) : Tree Near (station tail head v) := by
  refine staircase ⟨4 * v + 1, 0, 0⟩ (put_low hv (Int.le_refl _) (by omega) (by omega) (by omega)
    (Or.inl (by omega))) (fun h => inside h.1) ?_ ?_
  · rintro x y z ⟨l, z0, xv⟩ ne
    simp only at z0 xv
    subst z0
    obtain ⟨b, a⟩ := low.mp l
    have p := plan b
    obtain ⟨-, -, y0, y1, -⟩ := b
    unfold Plan at p
    by_cases left : x % 4 = 1 ∨ (x % 4 = 3 ∧ y % 4 = 2)
    · have y2 : y ≠ 0 := by
        rintro rfl
        exact ne (by rw [show x = 4 * v + 1 by omega])
      exact Or.inr (Or.inl (put_low hv (by omega) (by omega) xv a (by omega)))
    · exact Or.inl (put_low hv y0 y1 (by omega) (by omega) (by omega))
  · rintro x y z ⟨l, z0, -⟩
    simp only at z0
    subst z0
    obtain ⟨b, a⟩ := low.mp l
    have top : ¬ station tail head v ⟨x, y, 0 + 1⟩ := fun k =>
      absurd k.2.1 (by decide : ¬ (0 + 1 : Int) = 0)
    refine ⟨fun h k => ?_, fun _ => top, fun _ => top⟩
    obtain ⟨b1, a1⟩ := low.mp h.1
    exact corner_low (plan b) (plan b1) (plan (low.mp k.1).1) a a1

theorem corridor_tree {e : Nat} (he : e < m) : Tree Near (corridor tail head e) := by
  refine staircase ⟨0, 4 * e + 1, 2⟩ (put_high he (Int.le_refl _) (by omega) (by omega) (by omega)
    (Or.inr (by omega))) (fun h => inside h.1) ?_ ?_
  · rintro x y z ⟨l, z0, ye⟩ ne
    simp only at z0 ye
    rcases level l with r | r | r <;> simp only at r
    · exact absurd r z0
    · -- a middle pose goes up
      subst r
      have a : y % 4 ≠ 0 := by
        obtain ⟨f, k⟩ := middle.mp l
        omega
      exact Or.inr (Or.inr ⟨high.mpr ⟨l.1, a⟩, (by decide : (2 : Int) ≠ 0), ye⟩)
    · subst r
      obtain ⟨b, a⟩ := high.mp l
      have p := plan b
      obtain ⟨x0, x1, -, -, -⟩ := b
      unfold Plan at p
      by_cases left : y % 4 = 1 ∨ (x % 4 = 2 ∧ y % 4 = 3)
      · have x2 : x ≠ 0 := by
          rintro rfl
          exact ne (by rw [show y = 4 * e + 1 by omega])
        exact Or.inl (put_high he (by omega) (by omega) ye a (by omega))
      · exact Or.inr (Or.inl (put_high he x0 x1 (by omega) (by omega) (by omega)))
  · rintro x y z ⟨l, z0, -⟩
    simp only at z0
    rcases level l with r | r | r <;> simp only at r
    · exact absurd r z0
    · subst r
      obtain ⟨f, k⟩ := middle.mp l
      refine ⟨fun h _ => ?_, fun h _ => ?_, fun h _ => ?_⟩
      · obtain ⟨g, k'⟩ := middle.mp h.1
        omega
      · obtain ⟨g, k'⟩ := middle.mp h.1
        omega
      · obtain ⟨g, k'⟩ := middle.mp h.1
        omega
    · subst r
      obtain ⟨b, a⟩ := high.mp l
      have top : ¬ corridor tail head e ⟨x, y, 2 + 1⟩ := by
        intro k
        have := level k.1
        simp only at this
        omega
      refine ⟨fun h k => ?_, fun _ => top, fun _ => top⟩
      obtain ⟨b2, a2⟩ := high.mp k.1
      exact corner_high (plan b) (plan (high.mp h.1).1) (plan b2) a a2

/-! ## The machine reads as the graph -/

theorem low_step {v w c d} (h : station tail head v c) (k : station tail head w d)
    (n : Near c d) : v = w := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨x', y', z'⟩ := d
  obtain ⟨l, rfl, xv⟩ := h
  obtain ⟨l', rfl, xv'⟩ := k
  have a := (low.mp l).2
  have a' := (low.mp l').2
  simp only [Near] at n xv xv'
  omega

theorem high_step {e f c d} (h : corridor tail head e c) (k : corridor tail head f d)
    (n : Near c d) : e = f := by
  obtain ⟨⟨-, -, a⟩, z, y⟩ := h
  obtain ⟨⟨-, -, a'⟩, z', y'⟩ := k
  have a : c.y % 4 ≠ 0 := by unfold Comb at a; omega
  have a' : d.y % 4 ≠ 0 := by unfold Comb at a'; omega
  unfold Near at n
  omega

/-- A station and a corridor meet only at the single cells. -/
theorem mixed_step {v} {e : Fin m} {c d} (h : station tail head v c)
    (k : corridor tail head e.val d) (n : Near c d) :
    (c = ⟨4 * (tail e).val + 2, 4 * e.val + 3, 0⟩ ∧ d = ⟨4 * (tail e).val + 2, 4 * e.val + 3, 1⟩) ∨
    (c = ⟨4 * (head e).val + 3, 4 * e.val + 2, 0⟩ ∧ d = ⟨4 * (head e).val + 3, 4 * e.val + 2, 1⟩) := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨x', y', z'⟩ := d
  obtain ⟨-, rfl, -⟩ := h
  obtain ⟨l, z0, ye⟩ := k
  have lev := level l
  simp only [Near] at n z0 ye lev
  have one : z' = 1 := by omega
  subst one
  have e1 : x = x' := by omega
  have e2 : y = y' := by omega
  subst e1; subst e2
  obtain ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := middle.mp l
  · have : f = e := Fin.ext (by omega)
    subst this
    exact Or.inl ⟨rfl, rfl⟩
  · have : f = e := Fin.ext (by omega)
    subst this
    exact Or.inr ⟨rfl, rfl⟩

/-- Single cells are never neighbours. -/
theorem middle_alone {c d} (h : legal tail head c) (k : legal tail head d) (n : Near c d)
    (z : c.z = 1) : d.z ≠ 1 := by
  obtain ⟨x, y, z'⟩ := c
  obtain ⟨x', y', z''⟩ := d
  simp only at z ⊢
  subst z
  rintro rfl
  obtain ⟨e, h⟩ := middle.mp h
  obtain ⟨f, k⟩ := middle.mp k
  simp only [Near] at n
  omega

/-- No legal square contains a step between a low pose and a single cell. -/
theorem no_lift {c d e f} (hc : legal tail head c) (he : legal tail head e)
    (hf : legal tail head f) (cd : Near c d) (de : Near d e) (cf : Near c f) (fe : Near f e)
    (u : c.z = 1) (l : d.z = 0) : c = e ∨ d = f := by
  have a := middle_alone hc hf cf u
  have b : e.z = 1 → f.z ≠ 1 := fun z => middle_alone he hf fe.symm z
  have e0 := level he
  have f0 := level hf
  have x1 : c.x = d.x := by unfold Near at cd; omega
  have y1 : c.y = d.y := by unfold Near at cd; omega
  by_cases z : e.z = 1
  · refine Or.inl (Pos.eq ?_ ?_ (u.trans z.symm)) <;> unfold Near at de <;> omega
  · have z2 : e.z = 0 := by unfold Near at de; omega
    have z3 : f.z = 0 := by unfold Near at cf fe; omega
    refine Or.inr (Pos.eq ?_ ?_ (l.trans z3.symm)) <;> unfold Near at cf <;> omega

def cells : Place (finite n m tail head) → Pos → Prop
  | .station (v : Fin n) => station tail head v.val
  | .corridor (e : Fin m) => corridor tail head e.val

/-- The machine reads as the graph. -/
def reading (tail head : Fin m → Fin n) :
    Reading Near (legal tail head) (finite n m tail head) where
  cells := cells
  inner := fun (e : Fin m) b => match b with
    | true => ⟨4 * (head e).val + 3, 4 * e.val + 2, 1⟩
    | false => ⟨4 * (tail e).val + 2, 4 * e.val + 3, 1⟩
  outer := fun (e : Fin m) b => match b with
    | true => ⟨4 * (head e).val + 3, 4 * e.val + 2, 0⟩
    | false => ⟨4 * (tail e).val + 2, 4 * e.val + 3, 0⟩
  legal := by
    intro q c h
    cases q with
    | station v => exact h.1
    | corridor e => exact h.1
  cover := by
    rintro ⟨x, y, z⟩ h
    by_cases z0 : z = 0
    · subst z0
      obtain ⟨b, a⟩ := low.mp h
      obtain ⟨b0, b1, -, -, -⟩ := b
      exact ⟨.station (⟨(x / 4).natAbs, by omega⟩ : Fin n), h, rfl, by simp only; omega⟩
    · have a := h.2.2
      obtain ⟨-, -, b0, b1, -⟩ := h.1
      simp only [Comb] at a b0 b1
      exact ⟨.corridor (⟨(y / 4).natAbs, by omega⟩ : Fin m), h, z0, by simp only; omega⟩
  apart := by
    intro q r c h k
    cases q with
    | station v =>
      cases r with
      | station w =>
        have a := h.2.2; have b := k.2.2
        exact congrArg Place.station (Fin.ext (by omega))
      | corridor e => exact absurd h.2.1 k.2.1
    | corridor e =>
      cases r with
      | station w => exact absurd k.2.1 h.2.1
      | corridor f =>
        have a := h.2.2; have b := k.2.2
        exact congrArg Place.corridor (Fin.ext (by omega))
  inner_mem := by
    intro (e : Fin m) b
    cases b
    · exact ⟨middle.mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩, (by decide : (1 : Int) ≠ 0), by simp only; omega⟩
    · exact ⟨middle.mpr ⟨e, Or.inr ⟨rfl, rfl⟩⟩, (by decide : (1 : Int) ≠ 0), by simp only; omega⟩
  outer_mem := by
    intro (e : Fin m) b
    cases b
    · show station tail head (tail e).val _
      exact ⟨low.mpr ⟨(middle.mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩).1, by omega⟩, rfl, by simp only; omega⟩
    · show station tail head (head e).val _
      exact ⟨low.mpr ⟨(middle.mpr ⟨e, Or.inr ⟨rfl, rfl⟩⟩).1, by omega⟩, rfl, by simp only; omega⟩
  mouth := by
    intro e b
    cases b <;> exact near_z (Or.inr rfl)
  sound := by
    intro q r c d h k n
    cases q with
    | station v =>
      cases r with
      | station w => exact Or.inl (congrArg Place.station (Fin.ext (low_step h k n)))
      | corridor e =>
        rcases mixed_step h k n with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inr (Or.inr ⟨e, false, e1, e2⟩)
        · exact Or.inr (Or.inr ⟨e, true, e1, e2⟩)
    | corridor e =>
      cases r with
      | station w =>
        rcases mixed_step k h n.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inr (Or.inl ⟨e, false, e2, e1⟩)
        · exact Or.inr (Or.inl ⟨e, true, e2, e1⟩)
      | corridor f => exact Or.inl (congrArg Place.corridor (Fin.ext (high_step h k n)))
  ends := by
    intro e h
    have := congrArg Pos.y h.1
    simp only at this
    omega

/-- Every station and every corridor is a tree of poses, and no legal square exists. -/
theorem sharp (tail head : Fin m → Fin n) : (reading tail head).Sharp := by
  have tree : ∀ q, Tree Near ((reading tail head).cells q) := by
    intro q
    cases q with
    | station v => exact station_tree v.isLt
    | corridor e => exact corridor_tree e.isLt
  refine ⟨tree, ?_⟩
  intro c d e f hc hd he hf cd de cf fe
  refine Classical.byContradiction fun no => ?_
  have s1 : c ≠ e := fun h => no (Or.inl h)
  have s2 : d ≠ f := fun h => no (Or.inr h)
  -- each step of a square stays at one place
  have stay : ∀ {a b a' b'}, legal tail head a → legal tail head b → legal tail head a' →
      legal tail head b' → Near a b → Near b b' → Near a a' → Near a' b' → a ≠ b' → b ≠ a' →
      ∀ {q}, (reading tail head).cells q a → (reading tail head).cells q b := by
    intro a b a' b' ha hb ha' hb' n1 n2 n3 n4 d1 d2 q k
    obtain ⟨r, l⟩ := (reading tail head).cover hb
    rcases (reading tail head).sound k l n1 with e1 | ⟨i, t, e1, e2⟩ | ⟨i, t, e1, e2⟩
    · exact e1 ▸ l
    · have u : a.z = 1 := by rw [e1]; cases t <;> rfl
      have v : b.z = 0 := by rw [e2]; cases t <;> rfl
      exact ((no_lift ha hb' ha' n1 n2 n3 n4 u v).elim d1 d2).elim
    · have u : b.z = 1 := by rw [e2]; cases t <;> rfl
      have v : a.z = 0 := by rw [e1]; cases t <;> rfl
      exact ((no_lift hb ha' hb' n1.symm n3 n2 n4.symm u v).elim d2 d1).elim
  obtain ⟨q, k⟩ := (reading tail head).cover hc
  have k1 := stay hc hd hf he cd de cf fe s1 s2 k
  have k2 := stay hc hf hd he cf fe cd de s1 (Ne.symm s2) k
  have k3 := stay hd he hc hf de fe.symm cd.symm cf s2 (Ne.symm s1) k1
  exact ((tree q).no_square (fun _ n => n.ne rfl) k k1 k3 k2 cd cf fe de.symm).elim s1 s2

/-! ## The universal statement -/

/-- **One flat maze and two identical combs play every finite graph.** Take any graph with vertices
    `0, ..., n-1` and edges `0, ..., m-1`. Loops and parallel edges are allowed. There is a finite
    flat maze `Rxy` so that the machine with the fixed comb, used twice, reads as that graph. Every
    vertex and every edge is a tree of poses, and no legal square exists. The third bar has three
    positions. -/
theorem one_maze (n m : Nat) (tail head : Fin m → Fin n) :
    ∃ Rxy : Int → Int → Prop,
      (∀ x y, Rxy x y → 0 ≤ x ∧ x ≤ 4 * n ∧ 0 ≤ y ∧ y ≤ 4 * m) ∧
      (∀ c, Legal Rxy (fun x z => Comb x (2 - z)) Comb c → 0 ≤ c.z ∧ c.z ≤ 2) ∧
      ∃ R : Reading Near (Legal Rxy (fun x z => Comb x (2 - z)) Comb) (finite n m tail head),
        R.Sharp := by
  refine ⟨Board tail head, ?_, ?_, reading tail head, sharp tail head⟩
  · rintro x y ⟨h1, h2, h3, h4, -⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro c h
    have := level (show legal tail head c from h)
    omega

/-- The same in elementary words. There are disjoint nonempty sets of legal poses, one for each
    vertex, and a player gets from one to another without entering a third exactly when the two
    vertices are joined by an edge. -/
theorem one_maze_plain (n m : Nat) (tail head : Fin m → Fin n) :
    ∃ (Rxy : Int → Int → Prop) (station : Fin n → Pos → Prop),
      (∀ v, ∃ c, station v c) ∧
      (∀ v c, station v c → Legal Rxy (fun x z => Comb x (2 - z)) Comb c) ∧
      (∀ v w c, station v c → station w c → v = w) ∧
      ∀ u v c d, station u c → station v d →
        (Path Near (fun x => Legal Rxy (fun x z => Comb x (2 - z)) Comb x ∧
            ∀ w, station w x → w = u ∨ w = v) c d ↔
          u = v ∨ ∃ e, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)) := by
  obtain ⟨Rxy, _, _, R, sh⟩ := one_maze n m tail head
  have ex := sh.exact Near.symm
  exact ⟨Rxy, fun v => R.cells (.station v), fun v => (ex.simple _).some,
    fun _ _ h => R.legal h, fun _ _ _ h k => Place.station.inj (R.apart h k),
    fun u v c d h k => R.neighbours ex Near.symm h k⟩

end Machine
end OneMaze
