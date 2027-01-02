-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A
namespace OneLever
open Motion
variable {P V I J : Type}

/-! ### Every table of contacts is made of blocks -/

/-- From cube to cube inside a solid. -/
inductive Way (s : Solid) (a : Cell) : Cell → Prop
  | stay : s a → Way s a a
  | step {b c} (w : Axis) : Way s a b → (c = w.go 1 b ∨ c = w.go (-1) b) → s c → Way s a c

/-- The solid is one connected piece. -/
def Whole (s : Solid) : Prop := ∀ a b, s a → s b → Way s a b

theorem Way.trans {s : Solid} {a b c : Cell} (p : Way s a b) (q : Way s b c) : Way s a c := by
  induction q with
  | stay => exact p
  | step w _ n h ih => exact .step w ih n h

theorem Way.inside {s : Solid} {a b : Cell} (p : Way s a b) : s a := by
  induction p with
  | stay h => exact h
  | step _ _ _ _ ih => exact ih

theorem Way.symm {s : Solid} {a b : Cell} (p : Way s a b) : Way s b a := by
  induction p with
  | stay h => exact .stay h
  | @step b c w q n h ih =>
    have e : Way s c b := .step w (.stay h) (by
      rcases n with n | n
      · exact .inr (Axis.go_back _ _ _ _ n)
      · exact .inl (Axis.go_back _ _ _ _ n)) (by cases q <;> assumption)
    exact e.trans ih

/-- A straight row of cubes. -/
theorem Way.row {s : Solid} (w : Axis) (a : Cell) : ∀ n : Nat,
    (∀ t : Int, 0 ≤ t → t ≤ n → s (w.go t a)) → Way s a (w.go n a)
  | 0, h => by
    have e : w.go (0 : Nat) a = a := by cases w <;> ext <;> simp [Axis.go]
    have := h 0 (by omega) (by omega)
    have e' : w.go 0 a = a := e
    rw [e'] at this
    rw [e]; exact .stay this
  | n + 1, h => by
    refine .step w (Way.row w a n fun t h0 h1 => h t h0 (by omega)) (.inl ?_)
      (h _ (by omega) (by omega))
    cases w <;> ext <;> simp [Axis.go] <;> omega

theorem Way.to {s : Solid} (w : Axis) (a b : Cell) (n : Int) (h0 : 0 ≤ n) (e : b = w.go n a)
    (h : ∀ t : Int, 0 ≤ t → t ≤ n → s (w.go t a)) : Way s a b := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [e]; exact Way.row w a m h

/-- A forbidden displacement. The parts `i` and `j` may not stand such that the place of `i` minus
the place of `j` is `(dx, dz)`. The walls count as the part `none`. -/
structure Test (I : Type) where
  i : Option I
  j : Option I
  dx : Int
  dz : Int

/-- The data of a box. All parts get numbers, and the walls have the largest one. -/
structure Plan (I : Type) where
  num : Option I → Int
  size : Int
  tests : List (Test I)
  low : ∀ m, 0 ≤ num m
  last : ∀ m, num m ≤ num none
  apart : ∀ m m', m ≠ m' → num m + 1 ≤ num m' ∨ num m' + 1 ≤ num m
  pos : 1 ≤ size
  short : ∀ t ∈ tests, -size ≤ t.dx ∧ t.dx ≤ size ∧ -size ≤ t.dz ∧ t.dz ≤ size

namespace Plan
variable (D : Plan I)

/-- The column of a part. -/
def col (m : Option I) : Int := 10 * D.size * D.num m

def wide : Int := 10 * D.size

def high : Int := 3 * D.tests.length

/-- The first part of a test reaches out in its own layer and ends in a pin. -/
def ArmI (m : Option I) (n : Int) (c : Cell) : Prop :=
  (c.y = 3 * n ∧ (c.x = D.col m ∧ 0 ≤ c.z ∧ c.z ≤ D.wide ∨
    c.z = D.wide ∧ -D.wide ≤ c.x ∧ c.x ≤ D.col m)) ∨
  (c.y = 3 * n + 1 ∧ c.x = -D.wide ∧ c.z = D.wide)

/-- The second part comes from the other side. Its pin is off by the forbidden displacement. -/
def ArmJ (m : Option I) (n dx dz : Int) (c : Cell) : Prop :=
  (c.y = 3 * n + 2 ∧ (c.x = D.col m ∧ 0 ≤ c.z ∧ c.z ≤ D.wide + dz ∨
    c.z = D.wide + dz ∧ -D.wide + dx ≤ c.x ∧ c.x ≤ D.col m)) ∨
  (c.y = 3 * n + 1 ∧ c.x = -D.wide + dx ∧ c.z = D.wide + dz)

def Spine (m : Option I) (c : Cell) : Prop :=
  c.x = D.col m ∧ c.z = 0 ∧ 0 ≤ c.y ∧ c.y ≤ D.high

/-- A part is a column with an arm for every test that names it. -/
def shape (m : Option I) : Solid := fun c => D.Spine m c ∨
  ∃ (n : Nat) (t : Test I), D.tests[n]? = some t ∧
    (t.i = m ∧ D.ArmI m n c ∨ t.j = m ∧ D.ArmJ m n t.dx t.dz c)

/-- The floor and the lid. -/
def Cover (c : Cell) : Prop :=
  (c.y = -1 ∨ c.y = D.high + 1) ∧ -D.wide ≤ c.x ∧ c.x ≤ D.col none + D.wide ∧
    -D.wide ≤ c.z ∧ c.z ≤ D.wide

def wall : Solid := fun c => D.shape none c ∨ D.Cover c

theorem col_apart {m m' : Option I} (h : m ≠ m') :
    D.col m + D.wide ≤ D.col m' ∨ D.col m' + D.wide ≤ D.col m := by
  have key : ∀ a b : Int, a + 1 ≤ b → 10 * D.size * a + 10 * D.size ≤ 10 * D.size * b := by
    intro a b h
    have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 10 * D.size by have := D.pos; omega)
    rwa [Int.mul_add, Int.mul_one] at this
  rcases D.apart m m' h with h | h
  · exact .inl (key _ _ h)
  · exact .inr (key _ _ h)

theorem col_low (m : Option I) : 0 ≤ D.col m :=
  Int.mul_nonneg (by have := D.pos; omega) (D.low m)

theorem col_last (m : Option I) : D.col m ≤ D.col none :=
  Int.mul_le_mul_of_nonneg_left (D.last m) (by have := D.pos; omega)

theorem index {n : Nat} {t : Test I} (h : D.tests[n]? = some t) :
    3 * (n : Int) + 3 ≤ D.high ∧ t ∈ D.tests := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some.1 h
  refine ⟨?_, e ▸ List.getElem_mem ..⟩
  unfold high; omega

/-- A part stands at `(x, z)` in the plane in which it slides. -/
def Near (D : Plan I) (x z : Int) : Prop := -D.size ≤ x ∧ x ≤ D.size ∧ -D.size ≤ z ∧ z ≤ D.size

/-- A test is hit. -/
def Hit (D : Plan I) (i j : Option I) (dx dz : Int) : Prop := (⟨i, j, dx, dz⟩ : Test I) ∈ D.tests

/-- **Two parts collide exactly when a test says so.** -/
theorem meet_iff {m m' : Option I} (ne : m ≠ m') {x z x' z' : Int} (h : D.Near x z)
    (h' : D.Near x' z') : Meet ((D.shape m).at ⟨x, 0, z⟩) ((D.shape m').at ⟨x', 0, z'⟩) ↔
      D.Hit m m' (x - x') (z - z') ∨ D.Hit m' m (x' - x) (z' - z) := by
  have pos := D.pos
  have hw : D.wide = 10 * D.size := rfl
  have far := D.col_apart ne
  have l := D.col_low m
  have l' := D.col_low m'
  unfold Near at h h'
  constructor
  · rintro ⟨⟨cx, cy, cz⟩, a, b⟩
    simp only [Solid.at, shape, Spine] at a b
    rcases a with a | ⟨n, t, ht, a⟩ <;> rcases b with b | ⟨n', t', ht', b⟩
    · omega
    · have s := D.short t' (D.index ht').2
      rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;> simp only [ArmI, ArmJ] at b <;> omega
    · have s := D.short t (D.index ht).2
      rcases a with ⟨_, a⟩ | ⟨_, a⟩ <;> simp only [ArmI, ArmJ] at a <;> omega
    · have s := D.short t (D.index ht).2
      have s' := D.short t' (D.index ht').2
      have same : n = n' := by
        rcases a with ⟨_, a⟩ | ⟨_, a⟩ <;> rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;>
          simp only [ArmI, ArmJ] at a b <;> omega
      subst same
      rw [ht] at ht'
      cases ht'
      rcases a with ⟨e, a⟩ | ⟨e, a⟩ <;> rcases b with ⟨e', b⟩ | ⟨e', b⟩
      · exact absurd (e.symm.trans e') ne
      · left
        simp only [ArmI, ArmJ] at a b
        have : t = ⟨m, m', x - x', z - z'⟩ := by
          cases t; simp only at e e' a b ⊢; subst e; subst e'
          congr 1 <;> omega
        show _ ∈ D.tests
        rw [← this]; exact (D.index ht).2
      · right
        simp only [ArmI, ArmJ] at a b
        have : t = ⟨m', m, x' - x, z' - z⟩ := by
          cases t; simp only at e e' a b ⊢; subst e; subst e'
          congr 1 <;> omega
        show _ ∈ D.tests
        rw [← this]; exact (D.index ht).2
      · exact absurd (e.symm.trans e') ne
  · rintro (k | k) <;> obtain ⟨n, hn⟩ := List.getElem?_of_mem k
    · refine ⟨⟨-D.wide + x, 3 * n + 1, D.wide + z⟩, .inr ⟨n, _, hn, .inl ⟨rfl, .inr ?_⟩⟩,
        .inr ⟨n, _, hn, .inr ⟨rfl, .inr ?_⟩⟩⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
    · refine ⟨⟨-D.wide + x', 3 * n + 1, D.wide + z'⟩, .inr ⟨n, _, hn, .inr ⟨rfl, .inr ?_⟩⟩,
        .inr ⟨n, _, hn, .inl ⟨rfl, .inr ?_⟩⟩⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

/-- Between the floor and the lid the walls are only the part `none`. -/
theorem wall_iff {i : I} {x z : Int} (h : D.Near x z) :
    Meet D.wall ((D.shape (some i)).at ⟨x, 0, z⟩) ↔
      D.Hit none (some i) (-x) (-z) ∨ D.Hit (some i) none x z := by
  have pos := D.pos
  have key := D.meet_iff (m := none) (m' := some i) (by simp) (x := 0) (z := 0)
    (by unfold Near; omega) h
  simp only [Int.zero_sub, Int.sub_zero] at key
  rw [← key]
  constructor
  · rintro ⟨c, a | a, b⟩
    · exact ⟨c, by simpa [Solid.at] using a, b⟩
    · exfalso
      obtain ⟨a, -⟩ := a
      have lay : 0 ≤ c.y ∧ c.y ≤ D.high := by
        simp only [Solid.at, shape, Spine] at b
        rcases b with b | ⟨n, t, ht, b⟩
        · omega
        · have := (D.index ht).1
          rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;> simp only [ArmI, ArmJ] at b <;> omega
      omega
  · rintro ⟨c, a, b⟩
    exact ⟨c, .inl (by simpa [Solid.at] using a), b⟩

/-- No part can leave its layers. -/
theorem wall_stops {i : I} {x y z : Int} (h : D.Near x z) (off : y = 1 ∨ y = -1) :
    Meet D.wall ((D.shape (some i)).at ⟨x, y, z⟩) := by
  have pos := D.pos
  have l := D.col_low (some i)
  have l' := D.col_last (some i)
  have hw : D.wide = 10 * D.size := rfl
  have hh : 0 ≤ D.high := by unfold high; omega
  unfold Near at h
  rcases off with rfl | rfl
  · refine ⟨⟨D.col (some i) + x, D.high + 1, z⟩, .inr ⟨.inr rfl, ?_, ?_, ?_, ?_⟩,
      .inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only <;> omega
  · refine ⟨⟨D.col (some i) + x, -1, z⟩, .inr ⟨.inl rfl, ?_, ?_, ?_, ?_⟩,
      .inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only <;> omega

/-- A row of cubes of a part. The cells are given by what changes along the axis. -/
theorem row_x {s : Solid} {x x' y z : Int} (h : x ≤ x')
    (fill : ∀ t, x ≤ t → t ≤ x' → s ⟨t, y, z⟩) : Way s ⟨x, y, z⟩ ⟨x', y, z⟩ :=
  Way.to .x _ _ (x' - x) (by omega) (by simp only [Axis.go]; ext <;> simp; omega)
    fun t h0 h1 => fill (x + t) (by omega) (by omega)

theorem row_y {s : Solid} {x y y' z : Int} (h : y ≤ y')
    (fill : ∀ t, y ≤ t → t ≤ y' → s ⟨x, t, z⟩) : Way s ⟨x, y, z⟩ ⟨x, y', z⟩ :=
  Way.to .y _ _ (y' - y) (by omega) (by simp only [Axis.go]; ext <;> simp; omega)
    fun t h0 h1 => fill (y + t) (by omega) (by omega)

theorem row_z {s : Solid} {x y z z' : Int} (h : z ≤ z')
    (fill : ∀ t, z ≤ t → t ≤ z' → s ⟨x, y, t⟩) : Way s ⟨x, y, z⟩ ⟨x, y, z'⟩ :=
  Way.to .z _ _ (z' - z) (by omega) (by simp only [Axis.go]; ext <;> simp; omega)
    fun t h0 h1 => fill (z + t) (by omega) (by omega)

theorem whole_of_root {s : Solid} (r : Cell) (h : ∀ c, s c → Way s r c) : Whole s :=
  fun a b ha hb => (h a ha).symm.trans (h b hb)

/-- From the foot of its column to every cube of a part. -/
theorem shape_root (m : Option I) (c : Cell) (h : D.shape m c) :
    Way (D.shape m) ⟨D.col m, 0, 0⟩ c := by
  have pos := D.pos
  have l := D.col_low m
  have hw : D.wide = 10 * D.size := rfl
  have spine : ∀ y, 0 ≤ y → y ≤ D.high → Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨D.col m, y, 0⟩ :=
    fun y h0 h1 => row_y h0 fun t ht ht' => .inl ⟨rfl, rfl, ht, by simp only; omega⟩
  obtain ⟨x, y, z⟩ := c
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨n, t, ht, h⟩
  · simp only at h1 h2 h3 h4
    subst h1; subst h2
    exact spine y h3 h4
  · have hi := (D.index ht).1
    have s := D.short t (D.index ht).2
    rcases h with ⟨e, h⟩ | ⟨e, h⟩
    · have up : ∀ z, 0 ≤ z → z ≤ D.wide → Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨D.col m, 3 * n, z⟩ :=
        fun z h0 h1 => (spine (3 * n) (by omega) (by omega)).trans
          (row_z h0 fun u hu hu' => .inr ⟨n, t, ht, .inl ⟨e, .inl ⟨rfl, .inl ⟨rfl, hu, by
            simp only; omega⟩⟩⟩⟩)
      have far : ∀ x, -D.wide ≤ x → x ≤ D.col m →
          Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨x, 3 * n, D.wide⟩ :=
        fun x h0 h1 => (up D.wide (by omega) (by omega)).trans (row_x h1 fun u hu hu' =>
          .inr ⟨n, t, ht, .inl ⟨e, .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, hu'⟩⟩⟩⟩).symm
      rcases h with ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3⟩ <;>
        simp only at h1 h2 h3 <;> subst h1 <;> subst h2
      · exact up z h3 h4
      · exact far x h3 h4
      · subst h3
        refine (far _ (by omega) (by omega)).trans (row_y (by omega) fun u hu hu' => ?_)
        refine .inr ⟨n, t, ht, .inl ⟨e, ?_⟩⟩
        rcases (by omega : u = 3 * n ∨ u = 3 * n + 1) with rfl | rfl
        · exact .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, by simp only; omega⟩⟩
        · exact .inr ⟨rfl, rfl, rfl⟩
    · have up : ∀ z, 0 ≤ z → z ≤ D.wide + t.dz →
          Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨D.col m, 3 * n + 2, z⟩ :=
        fun z h0 h1 => (spine (3 * n + 2) (by omega) (by omega)).trans
          (row_z h0 fun u hu hu' => .inr ⟨n, t, ht, .inr ⟨e, .inl ⟨rfl, .inl ⟨rfl, hu, by
            simp only; omega⟩⟩⟩⟩)
      have far : ∀ x, -D.wide + t.dx ≤ x → x ≤ D.col m →
          Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨x, 3 * n + 2, D.wide + t.dz⟩ :=
        fun x h0 h1 => (up _ (by omega) (by omega)).trans (row_x h1 fun u hu hu' =>
          .inr ⟨n, t, ht, .inr ⟨e, .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, hu'⟩⟩⟩⟩).symm
      rcases h with ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3⟩ <;>
        simp only at h1 h2 h3 <;> subst h1 <;> subst h2
      · exact up z h3 h4
      · exact far x h3 h4
      · subst h3
        refine (far _ (by omega) (by omega)).trans (row_y (by omega) fun u hu hu' => ?_).symm
        refine .inr ⟨n, t, ht, .inr ⟨e, ?_⟩⟩
        rcases (by omega : u = 3 * n + 2 ∨ u = 3 * n + 1) with rfl | rfl
        · exact .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, by simp only; omega⟩⟩
        · exact .inr ⟨rfl, rfl, rfl⟩

theorem shape_whole (m : Option I) : Whole (D.shape m) := whole_of_root _ (D.shape_root m)

theorem Way.mono {s s' : Solid} (h : ∀ c, s c → s' c) {a b : Cell} (p : Way s a b) :
    Way s' a b := by
  induction p with
  | stay k => exact .stay (h _ k)
  | step w _ n k ih => exact .step w ih n (h _ k)

/-- The walls with the floor and the lid are one connected piece. -/
theorem wall_whole : Whole D.wall := by
  have pos := D.pos
  have l := D.col_low none
  have hw : D.wide = 10 * D.size := rfl
  have hh : 0 ≤ D.high := by unfold high; omega
  refine whole_of_root ⟨D.col none, 0, 0⟩ ?_
  rintro ⟨x, y, z⟩ (h | ⟨h1, h2, h3, h4, h5⟩)
  · exact Way.mono (fun _ => .inl) (D.shape_root none _ h)
  · simp only at h1 h2 h3 h4 h5
    have across : ∀ y', y' = -1 ∨ y' = D.high + 1 →
        Way D.wall ⟨D.col none, y', 0⟩ ⟨x, y', z⟩ := by
      intro y' hy
      have cov : ∀ u v, -D.wide ≤ u → u ≤ D.col none + D.wide → -D.wide ≤ v → v ≤ D.wide →
          D.wall ⟨u, y', v⟩ := fun u v a b c d => .inr ⟨hy, a, b, c, d⟩
      have one : Way D.wall ⟨D.col none, y', 0⟩ ⟨x, y', 0⟩ := by
        by_cases h : D.col none ≤ x
        · exact row_x h fun t _ _ => cov _ _ (by omega) (by omega) (by omega) (by omega)
        · exact (row_x (by omega) fun t _ _ =>
            cov _ _ (by omega) (by omega) (by omega) (by omega)).symm
      refine one.trans ?_
      by_cases h : 0 ≤ z
      · exact row_z h fun t _ _ => cov _ _ (by omega) (by omega) (by omega) (by omega)
      · exact (row_z (by omega) fun t _ _ =>
          cov _ _ (by omega) (by omega) (by omega) (by omega)).symm
    have col : ∀ t, -1 ≤ t → t ≤ D.high + 1 → D.wall ⟨D.col none, t, 0⟩ := by
      intro t a b
      by_cases e : 0 ≤ t ∧ t ≤ D.high
      · exact .inl (.inl ⟨rfl, rfl, e.1, e.2⟩)
      · exact .inr ⟨by simp only; omega, by simp only; omega, by simp only; omega,
          by simp only; omega, by simp only; omega⟩
    rcases h1 with rfl | rfl
    · exact (row_y (by omega) fun t _ _ => col t (by omega) (by omega)).symm.trans
        (across _ (.inl rfl))
    · exact (row_y (by omega) fun t _ _ => col t (by omega) (by omega)).trans
        (across _ (.inr rfl))

end Plan
end OneLever
