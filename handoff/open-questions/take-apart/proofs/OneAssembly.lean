-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Every take-apart puzzle has a twin with exactly one assembly.

Take any puzzle with at most `2^b` parts made of unit cubes. Cut every cube into small cubes, `6b + 17` to
a side, and cut one small groove into each part. This can be done such that the new parts move and
collide exactly as the old ones, step by step, and fit together in only one way.

* `one_assembly`: the theorem. Parts may be turned in all 24 ways when they are put together.
* `visible_marks`: if every part has a face on the outside of the shape, all grooves can be put there.
* `mark_test`: a test for a generator. If only the middle small cubes are carved and no turned mark of a
  part fits into the marks, there is exactly one assembly.
* `solid`: why the motion stays the same. Two big cubes that overlap share a small cube that is not
  in the middle of either.

Not covered: the smallest side that works, and grooves in parts that are printed with a gap.
-/

namespace OneAssembly

/-! ## Cubes, turns and placements -/

/-- The three axes. -/
inductive Ax where
  | x | y | z
  deriving DecidableEq

/-- A cube of the grid, or a shift by whole cubes. -/
@[ext] structure V where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

/-- The coordinate along one axis. -/
def V.at (v : V) : Ax → Int
  | .x => v.x
  | .y => v.y
  | .z => v.z

/-- Shift one cube by another. -/
def V.add (v w : V) : V := ⟨v.x + w.x, v.y + w.y, v.z + w.z⟩

/-- `true` keeps a number, `false` changes its sign. -/
def sg (s : Bool) (a : Int) : Int := if s then a else -a

/-- A turn sends each axis to an axis, with a sign. The first new coordinate is the old coordinate
along `a`, with sign `p`, and so on. Only those with determinant one are turns. -/
structure Turn where
  a : Ax
  b : Ax
  c : Ax
  p : Bool
  q : Bool
  r : Bool
  deriving DecidableEq

def Turn.ax (t : Turn) : Ax → Ax
  | .x => t.a
  | .y => t.b
  | .z => t.c

def Turn.sign (t : Turn) : Ax → Bool
  | .x => t.p
  | .y => t.q
  | .z => t.r

/-- The entry of the matrix in one row and one column. -/
def Turn.entry (t : Turn) (i j : Ax) : Int := if t.ax i = j then sg (t.sign i) 1 else 0

/-- The determinant of the matrix. -/
def Turn.det (t : Turn) : Int :=
  t.entry .x .x * (t.entry .y .y * t.entry .z .z - t.entry .y .z * t.entry .z .y)
  - t.entry .x .y * (t.entry .y .x * t.entry .z .z - t.entry .y .z * t.entry .z .x)
  + t.entry .x .z * (t.entry .y .x * t.entry .z .y - t.entry .y .y * t.entry .z .x)

/-- Turn a cube about the origin. -/
def Turn.on (t : Turn) (v : V) : V := ⟨sg t.p (v.at t.a), sg t.q (v.at t.b), sg t.r (v.at t.c)⟩

/-- A placement: one of the 24 turns of the cube and then a shift. -/
structure Move where
  t : Turn
  proper : t.det = 1
  s : V

/-- Where a placement puts a cube. -/
def Move.on (g : Move) (v : V) : V := (g.t.on v).add g.s

/-! ### The 24 turns -/

def axes : List Ax := [.x, .y, .z]
def signs : List Bool := [true, false]

def allTurns : List Turn :=
  axes.bind fun a => axes.bind fun b => axes.bind fun c =>
    signs.bind fun p => signs.bind fun q => signs.map fun r => ⟨a, b, c, p, q, r⟩

def turns : List Turn := allTurns.filter fun t => t.det == 1

theorem turns_length : turns.length = 24 := by decide

theorem mem_allTurns (t : Turn) : t ∈ allTurns := by
  rcases t with ⟨a, b, c, p, q, r⟩
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> decide

theorem mem_turns {t : Turn} (h : t.det = 1) : t ∈ turns := by
  unfold turns
  rw [List.mem_filter]
  exact ⟨mem_allTurns t, by simp [h]⟩

theorem det_turns {t : Turn} (h : t ∈ turns) : t.det = 1 := by
  unfold turns at h
  rw [List.mem_filter] at h
  simpa using h.2

def Turn.one : Turn := ⟨.x, .y, .z, true, true, true⟩

/-- First `u`, then `t`. -/
def Turn.mul (t u : Turn) : Turn :=
  ⟨u.ax t.a, u.ax t.b, u.ax t.c,
    t.p == u.sign t.a, t.q == u.sign t.b, t.r == u.sign t.c⟩

set_option maxRecDepth 100000 in
theorem mul_mem : ∀ t ∈ turns, ∀ u ∈ turns, (t.mul u).det = 1 := by decide

set_option maxRecDepth 100000 in
theorem inv_mem : ∀ t ∈ turns, ∃ u ∈ turns, t.mul u = .one ∧ u.mul t = .one := by decide

theorem sg_sg (s r : Bool) (a : Int) : sg s (sg r a) = sg (s == r) a := by
  cases s <;> cases r <;> simp [sg]

theorem sg_add (s : Bool) (a b : Int) : sg s (a + b) = sg s a + sg s b := by
  cases s <;> simp [sg] <;> omega

theorem on_at (u : Turn) (v : V) (a : Ax) : (u.on v).at a = sg (u.sign a) (v.at (u.ax a)) := by
  cases a <;> rfl

theorem add_at (v w : V) (a : Ax) : (v.add w).at a = v.at a + w.at a := by cases a <;> rfl

theorem mul_on (t u : Turn) (v : V) : (t.mul u).on v = t.on (u.on v) := by
  show V.mk _ _ _ = V.mk (sg t.p ((u.on v).at t.a)) (sg t.q ((u.on v).at t.b)) (sg t.r ((u.on v).at t.c))
  simp only [on_at, sg_sg, Turn.mul]

theorem on_add (t : Turn) (v w : V) : t.on (v.add w) = (t.on v).add (t.on w) := by
  show V.mk (sg t.p ((v.add w).at t.a)) (sg t.q ((v.add w).at t.b)) (sg t.r ((v.add w).at t.c)) = V.mk _ _ _
  simp only [add_at, sg_add, Turn.on]

theorem one_on (v : V) : Turn.one.on v = v := rfl

theorem add_assoc (u v w : V) : (u.add v).add w = u.add (v.add w) := by
  simp only [V.add, V.mk.injEq]; omega

/-- First `h`, then `g`. -/
def Move.comp (g h : Move) : Move :=
  ⟨g.t.mul h.t, mul_mem _ (mem_turns g.proper) _ (mem_turns h.proper), (g.t.on h.s).add g.s⟩

theorem comp_on (g h : Move) (v : V) : (g.comp h).on v = g.on (h.on v) := by
  simp only [Move.comp, Move.on, mul_on, on_add, add_assoc]

/-- Leave everything where it is. -/
def Move.stay : Move := ⟨.one, by decide, ⟨0, 0, 0⟩⟩

theorem stay_on (v : V) : Move.stay.on v = v := by
  simp [Move.stay, Move.on, one_on, V.add]

/-- A shift without a turn. -/
def Move.shift (s : V) : Move := ⟨.one, by decide, s⟩

theorem exists_inv (g : Move) : ∃ h : Move, (∀ v, h.on (g.on v) = v) ∧ ∀ v, g.on (h.on v) = v := by
  obtain ⟨u, hu, e1, e2⟩ := inv_mem _ (mem_turns g.proper)
  refine ⟨⟨u, det_turns hu, u.on ⟨-g.s.x, -g.s.y, -g.s.z⟩⟩, fun v => ?_, fun v => ?_⟩
  · simp only [Move.on, on_add, ← mul_on, e2, one_on, add_assoc]
    rw [← on_add]
    have : g.s.add ⟨-g.s.x, -g.s.y, -g.s.z⟩ = ⟨0, 0, 0⟩ := by simp [V.add]; omega
    rw [this]
    have : u.on ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by
      rcases u with ⟨a, b, c, p, q, r⟩
      cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> rfl
    rw [this]; simp [V.add]
  · simp only [Move.on, on_add, ← mul_on, e1, one_on, add_assoc]
    simp [V.add]
    cases v; simp; omega

/-- To prove something for all placements, prove it for each of the 24 turns. -/
theorem each_turn {C : Turn → Prop} (h : ∀ t ∈ turns, C t) {t : Turn} (p : t.det = 1) : C t :=
  h t (mem_turns p)

/-! ## Big cubes cut into small ones -/

/-- The big cube that contains a small cube, when big cubes are `m` small cubes wide. -/
def cube (m : Int) (v : V) : V := ⟨v.x / m, v.y / m, v.z / m⟩

/-- A set of big cubes, cut into small cubes. -/
def Big (m : Int) (P : V → Prop) (v : V) : Prop := P (cube m v)

/-- The side of a big cube that belongs to `L`. -/
def side (L : Nat) : Int := 3 * L + 2

/-- A middle value. -/
def Mv (L : Nat) (a : Int) : Prop := L + 1 ≤ a ∧ a ≤ 2 * L

/-- A small cube is middle if one of its three places inside its big cube is a middle value. -/
def Mid (L : Nat) (v : V) : Prop :=
  Mv L (v.x % side L) ∨ Mv L (v.y % side L) ∨ Mv L (v.z % side L)

theorem side_pos (L : Nat) : 0 < side L := by unfold side; omega

theorem divmod (m a : Int) (h : 0 < m) : m * (a / m) + a % m = a ∧ 0 ≤ a % m ∧ a % m < m :=
  ⟨Int.ediv_add_emod a m, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩

theorem div_eq {m a q r : Int} (h : a = m * q + r) (h0 : 0 ≤ r) (h1 : r < m) :
    a / m = q ∧ a % m = r := by
  have hm : 0 < m := by omega
  subst h
  constructor
  · rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1]; omega
  · rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem div_iff {m a q : Int} (h : 0 < m) : a / m = q ↔ m * q ≤ a ∧ a < m * q + m := by
  constructor
  · intro e; have := divmod m a h; rw [e] at this; omega
  · intro ⟨h0, h1⟩; exact (div_eq (r := a - m * q) (by omega) (by omega) (by omega)).1

/-- The big cube with lowest corner `A`. -/
def In (m : Int) (A v : V) : Prop :=
  (A.x ≤ v.x ∧ v.x < A.x + m) ∧ (A.y ≤ v.y ∧ v.y < A.y + m) ∧ (A.z ≤ v.z ∧ v.z < A.z + m)

def MidAt (L : Nat) (A v : V) : Prop :=
  Mv L (v.x - A.x) ∨ Mv L (v.y - A.y) ∨ Mv L (v.z - A.z)

/-- One axis of a placed big cube. -/
theorem placed_axis (L : Nat) (s : Bool) (q e : Int) : ∃ A : Int, ∀ a : Int,
    (a / side L = q ↔ A ≤ sg s a + e ∧ sg s a + e < A + side L) ∧
    (a / side L = q → (Mv L (a % side L) ↔ Mv L (sg s a + e - A))) := by
  have hm := side_pos L
  cases s
  · refine ⟨- (side L * q) - side L + 1 + e, fun a => ⟨?_, fun h => ?_⟩⟩
    · rw [div_iff hm]; simp only [sg, Bool.false_eq_true, if_false]; omega
    · have := divmod (side L) a hm; rw [h] at this
      simp only [sg, Bool.false_eq_true, if_false, Mv]; unfold side at *; omega
  · refine ⟨side L * q + e, fun a => ⟨?_, fun h => ?_⟩⟩
    · rw [div_iff hm]; simp only [sg, if_true]; omega
    · have := divmod (side L) a hm; rw [h] at this
      simp only [sg, if_true, Mv]; omega

theorem axes_differ {t : Turn} (h : t.det = 1) : t.a ≠ t.b ∧ t.b ≠ t.c ∧ t.a ≠ t.c :=
  each_turn (C := fun t => t.a ≠ t.b ∧ t.b ≠ t.c ∧ t.a ≠ t.c) (by decide) h

/-- A placed big cube is again a big cube, and its middle small cubes are middle again. -/
theorem placed (L : Nat) (g : Move) (c : V) : ∃ A : V, ∀ v,
    (cube (side L) v = c ↔ In (side L) A (g.on v)) ∧
    (cube (side L) v = c → (Mid L v ↔ MidAt L A (g.on v))) := by
  rcases g with ⟨t, ht, s⟩
  have ne := axes_differ ht
  rcases c with ⟨c1, c2, c3⟩
  rcases t with ⟨a, b, c, p, q, r⟩
  obtain ⟨A1, h1⟩ := placed_axis L p ((V.mk c1 c2 c3).at a) s.x
  obtain ⟨A2, h2⟩ := placed_axis L q ((V.mk c1 c2 c3).at b) s.y
  obtain ⟨A3, h3⟩ := placed_axis L r ((V.mk c1 c2 c3).at c) s.z
  refine ⟨⟨A1, A2, A3⟩, fun v => ?_⟩
  have k1 := h1 (v.at a)
  have k2 := h2 (v.at b)
  have k3 := h3 (v.at c)
  clear h1 h2 h3
  simp only [Move.on, Turn.on, V.add, In, MidAt, cube, Mid, V.mk.injEq]
  rw [← k1.1, ← k2.1, ← k3.1]
  replace k1 := k1.2; replace k2 := k2.2; replace k3 := k3.2
  clear ht
  cases a <;> cases b <;> cases c <;>
    first
    | exact absurd rfl ne.1
    | exact absurd rfl ne.2.1
    | exact absurd rfl ne.2.2
    | (constructor
       · constructor
         · rintro ⟨a, b, c⟩; exact ⟨by assumption, by assumption, by assumption⟩
         · rintro ⟨a, b, c⟩; exact ⟨by assumption, by assumption, by assumption⟩
       · rintro ⟨a, b, c⟩
         have k1 := k1 (by assumption)
         have k2 := k2 (by assumption)
         have k3 := k3 (by assumption)
         rw [← k1, ← k2, ← k3]
         constructor
         · rintro (h | h | h)
           · first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
           · first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
           · first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
         · rintro (h | h | h)
           · first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
           · first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
           · first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h))

/-- On one axis two overlapping intervals of length `3L+2` share a place that is a middle value in
neither of them. -/
theorem overlap_axis (L : Nat) (A B y : Int) (h1 : A ≤ y ∧ y < A + side L)
    (h2 : B ≤ y ∧ y < B + side L) :
    ∃ y', (A ≤ y' ∧ y' < A + side L) ∧ (B ≤ y' ∧ y' < B + side L) ∧ ¬ Mv L (y' - A) ∧
      ¬ Mv L (y' - B) := by
  unfold side Mv at *
  by_cases h : A ≤ B
  · by_cases c : Mv L (A + side L - 1 - B)
    · exact ⟨A + 2 * L + 1, by unfold Mv side at c; omega⟩
    · exact ⟨A + side L - 1, by unfold Mv side at *; omega⟩
  · by_cases c : Mv L (B + side L - 1 - A)
    · exact ⟨B + 2 * L + 1, by unfold Mv side at c; omega⟩
    · exact ⟨B + side L - 1, by unfold Mv side at *; omega⟩

/-- **Solid lemma.** Two placed big cubes that overlap share a small cube that is middle in neither. -/
theorem solid (L : Nat) (g h : Move) (v w : V) (e : g.on v = h.on w) :
    ∃ v' w', cube (side L) v' = cube (side L) v ∧ cube (side L) w' = cube (side L) w ∧
      ¬ Mid L v' ∧ ¬ Mid L w' ∧ g.on v' = h.on w' := by
  obtain ⟨A, hA⟩ := placed L g (cube (side L) v)
  obtain ⟨B, hB⟩ := placed L h (cube (side L) w)
  have a := (hA v).1.1 rfl
  have b := (hB w).1.1 rfl
  rw [← e] at b
  obtain ⟨y1, p1, q1, r1, s1⟩ := overlap_axis L _ _ _ a.1 b.1
  obtain ⟨y2, p2, q2, r2, s2⟩ := overlap_axis L _ _ _ a.2.1 b.2.1
  obtain ⟨y3, p3, q3, r3, s3⟩ := overlap_axis L _ _ _ a.2.2 b.2.2
  obtain ⟨g', _, hg⟩ := exists_inv g
  obtain ⟨h', _, hh⟩ := exists_inv h
  have iv : In (side L) A (g.on (g'.on ⟨y1, y2, y3⟩)) := by rw [hg]; exact ⟨p1, p2, p3⟩
  have iw : In (side L) B (h.on (h'.on ⟨y1, y2, y3⟩)) := by rw [hh]; exact ⟨q1, q2, q3⟩
  have cv := (hA _).1.2 iv
  have cw := (hB _).1.2 iw
  refine ⟨_, _, cv, cw, fun m => ?_, fun m => ?_, by rw [hg, hh]⟩
  · have := ((hA _).2 cv).1 m
    rw [hg] at this
    rcases this with h | h | h
    · exact r1 h
    · exact r2 h
    · exact r3 h
  · have := ((hB _).2 cw).1 m
    rw [hh] at this
    rcases this with h | h | h
    · exact s1 h
    · exact s2 h
    · exact s3 h

/-! ## Carved parts -/

/-- `Q` is the full part `P` after some middle small cubes have been taken away. -/
structure Carved (L : Nat) (P Q : V → Prop) : Prop where
  inside : ∀ v, Q v → Big (side L) P v
  middle : ∀ v, Big (side L) P v → ¬ Q v → Mid L v

/-- Two placed sets share a small cube. -/
def Hit (Q R : V → Prop) (g h : Move) : Prop := ∃ v w, Q v ∧ R w ∧ g.on v = h.on w

/-- Carving away middle small cubes changes no collision, whatever the turns. -/
theorem same_hits {L : Nat} {P P' Q Q' : V → Prop} (hQ : Carved L P Q) (hQ' : Carved L P' Q')
    (g h : Move) : Hit Q Q' g h ↔ Hit (Big (side L) P) (Big (side L) P') g h := by
  constructor
  · rintro ⟨v, w, a, b, e⟩; exact ⟨v, w, hQ.inside v a, hQ'.inside w b, e⟩
  · rintro ⟨v, w, a, b, e⟩
    obtain ⟨v', w', c, d, nv, nw, e'⟩ := solid L g h v w e
    have a' : Big (side L) P v' := by unfold Big; rw [c]; exact a
    have b' : Big (side L) P' w' := by unfold Big; rw [d]; exact b
    exact ⟨v', w', Classical.byContradiction fun n => nv (hQ.middle _ a' n),
      Classical.byContradiction fun n => nw (hQ'.middle _ b' n), e'⟩

/-- The mark of a part: what was carved away. -/
def Gone (L : Nat) (P Q : V → Prop) (v : V) : Prop := Big (side L) P v ∧ ¬ Q v

/-- Placements of all parts that fill the target and do not overlap. -/
structure Fills {n : Nat} (Q : Fin n → V → Prop) (T : V → Prop) (g : Fin n → Move) : Prop where
  apart : ∀ i j, i ≠ j → ¬ Hit (Q i) (Q j) (g i) (g j)
  cover : ∀ y, T y ↔ ∃ i v, Q i v ∧ (g i).on v = y

/-- In every assembly the mark of each part lands in the union of the marks at home. -/
theorem marks_land {n L : Nat} {P Q : Fin n → V → Prop} (hQ : ∀ i, Carved L (P i) (Q i))
    {g : Fin n → Move}
    (f : Fills Q (fun v => ∃ i, Q i v) g) (i : Fin n) (v : V) (m : Gone L (P i) (Q i) v) :
    ∃ k, Gone L (P k) (Q k) ((g i).on v) := by
  have inT : ∃ k, Big (side L) (P k) ((g i).on v) := by
    obtain ⟨v', w', c, d, nv, _, e'⟩ := solid L (g i) Move.stay v ((g i).on v) (stay_on _).symm
    have a' : Big (side L) (P i) v' := by unfold Big; rw [c]; exact m.1
    have q : Q i v' := Classical.byContradiction fun n => nv ((hQ i).middle _ a' n)
    obtain ⟨k, hk⟩ := (f.cover ((g i).on v')).2 ⟨i, v', q, rfl⟩
    refine ⟨k, ?_⟩
    have := (hQ k).inside _ hk
    rw [e', stay_on] at this
    unfold Big at *; rw [← d]; exact this
  obtain ⟨k, hk⟩ := inT
  refine ⟨k, hk, fun q => ?_⟩
  obtain ⟨j, w, qw, e⟩ := (f.cover _).1 ⟨k, q⟩
  by_cases ij : i = j
  · subst ij
    obtain ⟨h, hh, _⟩ := exists_inv (g i)
    have : w = v := by rw [← hh w, e, hh]
    subst this; exact m.2 qw
  · exact f.apart i j ij ((same_hits (hQ i) (hQ j) _ _).2 ⟨v, w, m.1, (hQ j).inside _ qw, e.symm⟩)

/-- **The mark test.** Carve only middle small cubes. If no placement except the identity sends the
mark of a part into the union of the marks, there is exactly one assembly. -/
theorem mark_test {n L : Nat} {P Q : Fin n → V → Prop} (hQ : ∀ i, Carved L (P i) (Q i))
    (home : ∀ i j v, P i v → P j v → i = j)
    (test : ∀ (i : Fin n) (g : Move), (∀ v, Gone L (P i) (Q i) v → ∃ k, Gone L (P k) (Q k) (g.on v)) →
      ∀ v, g.on v = v) (g : Fin n → Move) :
    Fills Q (fun v => ∃ i, Q i v) g ↔ ∀ i v, (g i).on v = v := by
  constructor
  · intro f i
    exact test i (g i) (marks_land hQ f i)
  · intro e
    refine ⟨fun i j ij => ?_, fun y => ?_⟩
    · rintro ⟨v, w, a, b, h⟩
      rw [e, e] at h; subst h
      exact ij (home i j _ ((hQ i).inside _ a) ((hQ j).inside _ b))
    · constructor
      · rintro ⟨i, h⟩; exact ⟨i, y, h, e i y⟩
      · rintro ⟨i, v, h, h'⟩; rw [e] at h'; subst h'; exact ⟨i, h⟩

/-! ## Connected parts -/

/-- The six unit shifts. -/
def units : List V := [⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, -1⟩]

/-- Two cubes share a face. -/
def Beside (u v : V) : Prop := ∃ d, d ∈ units ∧ v = u.add d

/-- A walk through faces inside a set of cubes. -/
inductive Path (S : V → Prop) : V → V → Prop where
  | stop {v} : S v → Path S v v
  | step {u v w} : S u → Beside u v → Path S v w → Path S u w

/-- Every two cubes of the set are joined by a walk inside it. -/
def Connected (S : V → Prop) : Prop := ∀ u v, S u → S v → Path S u v

theorem Path.trans {S : V → Prop} {u v w : V} (a : Path S u v) (b : Path S v w) : Path S u w := by
  induction a with
  | stop _ => exact b
  | step h k _ ih => exact .step h k (ih b)

theorem Beside.symm {u v : V} (h : Beside u v) : Beside v u := by
  obtain ⟨d, hd, rfl⟩ := h
  simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases u with ⟨a, b, c⟩
  rcases hd with h | h | h | h | h | h <;> subst h
  · exact ⟨⟨-1, 0, 0⟩, by decide, by simp [V.add]; omega⟩
  · exact ⟨⟨1, 0, 0⟩, by decide, by simp [V.add]; omega⟩
  · exact ⟨⟨0, -1, 0⟩, by decide, by simp [V.add]; omega⟩
  · exact ⟨⟨0, 1, 0⟩, by decide, by simp [V.add]; omega⟩
  · exact ⟨⟨0, 0, -1⟩, by decide, by simp [V.add]; omega⟩
  · exact ⟨⟨0, 0, 1⟩, by decide, by simp [V.add]; omega⟩

theorem Path.first {S : V → Prop} {u v : V} (a : Path S u v) : S u := by
  cases a <;> assumption

theorem Path.symm {S : V → Prop} {u v : V} (a : Path S u v) : Path S v u := by
  induction a with
  | stop h => exact .stop h
  | step h k p ih => exact ih.trans (.step p.first k.symm (.stop h))

/-- A straight walk. -/
theorem line {S : V → Prop} (f : Int → V) (hf : ∀ k, Beside (f (k + 1)) (f k)) (a : Int) (n : Nat)
    (h : ∀ k, a ≤ k → k ≤ a + n → S (f k)) : Path S (f (a + n)) (f a) := by
  induction n with
  | zero => simpa using Path.stop (h a (by omega) (by omega))
  | succ n ih =>
    have e : a + ((n + 1 : Nat) : Int) = (a + n) + 1 := by omega
    rw [e]
    exact .step (h _ (by omega) (by omega)) (hf _) (ih fun k p q => h k p (by omega))

theorem line_to {S : V → Prop} (f : Int → V) (hf : ∀ k, Beside (f (k + 1)) (f k)) {a b : Int}
    (ab : a ≤ b) (h : ∀ k, a ≤ k → k ≤ b → S (f k)) : Path S (f b) (f a) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
  have := line f hf a n (S := S) fun k p q => h k p (by omega)
  have e : a + (n : Int) = b := by omega
  rwa [e] at this

/-! ## The groove -/

/-- The groove of a part, on the top face of the big cube at the origin. It has a straight spine,
two more cubes at a right angle at one end, and one tooth for each binary digit, on one side of the
spine or the other. -/
def Groove (b : Nat) (u : Nat → Bool) (v : V) : Prop :=
  v.z = side (2 * b + 5) - 1 ∧
    ((v.y = 2 * b + 8 ∧ 2 * b + 6 ≤ v.x ∧ v.x ≤ 4 * b + 8) ∨
     (v.x = 2 * b + 6 ∧ (v.y = 2 * b + 9 ∨ v.y = 2 * b + 10)) ∨
     ∃ j : Nat, j < b ∧ v.x = 2 * b + 2 * j + 8 ∧ v.y = if u j then (2 * b + 9 : Int) else 2 * b + 7)

/-- The same without the exact sides of the teeth. -/
def Loose (b : Nat) (v : V) : Prop :=
  v.z = side (2 * b + 5) - 1 ∧
    ((v.y = 2 * b + 8 ∧ 2 * b + 6 ≤ v.x ∧ v.x ≤ 4 * b + 8) ∨
     (v.x = 2 * b + 6 ∧ (v.y = 2 * b + 9 ∨ v.y = 2 * b + 10)) ∨
     (2 * b + 8 ≤ v.x ∧ v.x ≤ 4 * b + 6 ∧ (v.y = 2 * b + 9 ∨ v.y = 2 * b + 7)))

theorem Groove.loose {b : Nat} {u : Nat → Bool} {v : V} (h : Groove b u v) : Loose b v := by
  obtain ⟨z, h | h | ⟨j, lt, x, y⟩⟩ := h
  · exact ⟨z, .inl h⟩
  · exact ⟨z, .inr (.inl h)⟩
  · refine ⟨z, .inr (.inr ⟨by omega, by omega, ?_⟩)⟩
    cases h : u j <;> simp [h] at y <;> omega

/-- The coordinate shift that brings the big cube at the origin to place `q`, after a flip or not. -/
def off (m q : Int) (s : Bool) : Int := if s then m * q else m * q + m - 1

/-- Turn the big cube at the origin and put it at the big place `c`. -/
def frame (m : Int) (t : Turn) (h : t.det = 1) (c : V) : Move :=
  ⟨t, h, ⟨off m c.x t.p, off m c.y t.q, off m c.z t.r⟩⟩

theorem frame_axis {m : Int} (h : 0 < m) (s : Bool) (q a : Int) :
    (sg s a + off m q s) / m = sg s (a / m) + q ∧
    (sg s a + off m q s) % m = if s then a % m else m - 1 - a % m := by
  have := divmod m a h
  cases s
  · simp only [sg, off, Bool.false_eq_true, if_false]
    refine div_eq ?_ (by omega) (by omega)
    rw [Int.mul_add, Int.mul_neg]; omega
  · simp only [sg, off, if_true]
    refine div_eq ?_ (by omega) (by omega)
    rw [Int.mul_add]; omega

theorem cube_at (m : Int) (v : V) (a : Ax) : (cube m v).at a = v.at a / m := by cases a <;> rfl

theorem frame_cube {m : Int} (hm : 0 < m) (t : Turn) (h : t.det = 1) (c v : V) :
    cube m ((frame m t h c).on v) = (t.on (cube m v)).add c := by
  simp only [cube, frame, Move.on, V.add, Turn.on, (frame_axis hm _ _ _).1]
  show _ = V.mk (sg t.p ((cube m v).at t.a) + _) (sg t.q ((cube m v).at t.b) + _)
    (sg t.r ((cube m v).at t.c) + _)
  simp only [cube_at]

theorem on_zero (t : Turn) : t.on ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by
  rcases t with ⟨a, b, c, p, q, r⟩
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> rfl

theorem Loose.home {b : Nat} {v : V} (h : Loose b v) : cube (side (2 * b + 5)) v = ⟨0, 0, 0⟩ := by
  obtain ⟨z, h⟩ := h
  have e : side (2 * b + 5) = 6 * b + 17 := by unfold side; omega
  generalize side (2 * b + 5) = m at *
  subst e
  simp only [cube, V.mk.injEq]
  exact ⟨(div_eq (r := v.x) (by omega) (by omega) (by omega)).1,
    (div_eq (r := v.y) (by omega) (by omega) (by omega)).1,
    (div_eq (r := v.z) (by omega) (by omega) (by omega)).1⟩

/-- The values that a small cube of a groove can have inside its big cube. -/
def Ok (L : Nat) (r : Int) : Prop := r = 0 ∨ r = side L - 1 ∨ Mv L r

theorem Loose.ok {b : Nat} {v : V} (h : Loose b v) (a : Ax) :
    Ok (2 * b + 5) (v.at a % side (2 * b + 5)) ∧
    (a ≠ .z → Mv (2 * b + 5) (v.at a % side (2 * b + 5))) := by
  obtain ⟨z, h⟩ := h
  have e : side (2 * b + 5) = 6 * b + 17 := by unfold side; omega
  unfold Ok Mv
  generalize side (2 * b + 5) = m at *
  subst e
  cases a
  · have := (div_eq (m := 6 * b + 17) (a := v.x) (q := 0) (r := v.x) (by omega) (by omega) (by omega)).2
    simp only [V.at, this]; omega
  · have := (div_eq (m := 6 * b + 17) (a := v.y) (q := 0) (r := v.y) (by omega) (by omega) (by omega)).2
    simp only [V.at, this]; omega
  · have := (div_eq (m := 6 * b + 17) (a := v.z) (q := 0) (r := v.z) (by omega) (by omega) (by omega)).2
    simp only [V.at, this, ne_eq, not_true_eq_false, false_implies, and_true]; omega

theorem frame_ok {b : Nat} (t : Turn) (h : t.det = 1) (c : V) {v : V} (g : Loose b v) (a : Ax) :
    Ok (2 * b + 5) (((frame (side (2 * b + 5)) t h c).on v).at a % side (2 * b + 5)) := by
  have hm := side_pos (2 * b + 5)
  have key : ∀ (s : Bool) (q : Int) (a : Ax),
      Ok (2 * b + 5) ((sg s (v.at a) + off (side (2 * b + 5)) q s) % side (2 * b + 5)) := by
    intro s q a
    have := (g.ok a).1
    rw [(frame_axis hm _ _ _).2]
    cases s
    · simp only [Bool.false_eq_true, if_false]; unfold Ok Mv side at *; omega
    · simpa using this
  cases a
  · exact key _ _ _
  · exact key _ _ _
  · exact key _ _ _

theorem frame_mid {b : Nat} (t : Turn) (h : t.det = 1) (c : V) {v : V} (g : Loose b v) :
    Mid (2 * b + 5) ((frame (side (2 * b + 5)) t h c).on v) := by
  have hm := side_pos (2 * b + 5)
  have key : ∀ (s : Bool) (q : Int) (a : Ax), a ≠ .z →
      Mv (2 * b + 5) ((sg s (v.at a) + off (side (2 * b + 5)) q s) % side (2 * b + 5)) := by
    intro s q a ha
    have := (g.ok a).2 ha
    rw [(frame_axis hm _ _ _).2]
    cases s
    · simp only [Bool.false_eq_true, if_false]; unfold Mv side at *; omega
    · simpa using this
  have ne := axes_differ h
  by_cases e : t.a = .z
  · exact .inr (.inl (key _ _ _ fun e' => ne.1 (e.trans e'.symm)))
  · exact .inl (key _ _ _ e)

/-! ### A straight run of three stays in one big cube -/

theorem run_axis {L : Nat} (hL : 1 ≤ L) (a e : Int) (he : e = 0 ∨ e = 1 ∨ e = -1) (h0 : Ok L (a % side L))
    (h1 : Ok L ((a + e) % side L)) (h2 : Ok L ((a + e + e) % side L)) :
    (a + e) / side L = a / side L ∧ (a + e + e) / side L = a / side L := by
  have hm := side_pos L
  have sd : side L = 3 * L + 2 := rfl
  have d := divmod (side L) a hm
  generalize hq : a / side L = q at *
  generalize a % side L = r at *
  rcases he with rfl | rfl | rfl
  · simp [hq]
  · by_cases c : r + 1 < side L
    · have k := div_eq (m := side L) (a := a + 1) (q := q) (r := r + 1) (by omega) (by omega) c
      rw [k.2] at h1
      by_cases c' : r + 2 < side L
      · exact ⟨k.1, (div_eq (r := r + 2) (by omega) (by omega) c').1⟩
      · exfalso; simp only [Ok, Mv] at h0 h1 h2; omega
    · have k := div_eq (m := side L) (a := a + 1 + 1) (q := q + 1) (r := 1)
        (by rw [Int.mul_add]; omega) (by omega) (by unfold side; omega)
      rw [k.2] at h2
      exfalso; simp only [Ok, Mv] at h0 h1 h2; omega
  · by_cases c : 0 ≤ r - 1
    · have k := div_eq (m := side L) (a := a + -1) (q := q) (r := r - 1) (by omega) c (by omega)
      rw [k.2] at h1
      by_cases c' : 0 ≤ r - 2
      · exact ⟨k.1, (div_eq (r := r - 2) (by omega) c' (by omega)).1⟩
      · exfalso; simp only [Ok, Mv] at h0 h1 h2; omega
    · have k := div_eq (m := side L) (a := a + -1 + -1) (q := q - 1) (r := side L - 2)
        (by rw [Int.mul_sub]; omega) (by unfold side; omega) (by omega)
      rw [k.2] at h2
      exfalso; simp only [Ok, Mv] at h0 h1 h2; omega

theorem run {L : Nat} (hL : 1 ≤ L) (v d : V) (hd : ∀ a, d.at a = 0 ∨ d.at a = 1 ∨ d.at a = -1)
    (h0 : ∀ a, Ok L (v.at a % side L)) (h1 : ∀ a, Ok L ((v.add d).at a % side L))
    (h2 : ∀ a, Ok L (((v.add d).add d).at a % side L)) :
    cube (side L) (v.add d) = cube (side L) v ∧
    cube (side L) ((v.add d).add d) = cube (side L) v := by
  have k := fun a => run_axis hL (v.at a) (d.at a) (hd a) (h0 a) (by rw [← add_at]; exact h1 a)
    (by rw [← add_at, ← add_at]; exact h2 a)
  constructor
  · exact V.ext (k .x).1 (k .y).1 (k .z).1
  · exact V.ext (k .x).2 (k .y).2 (k .z).2

theorem small_steps : ∀ t ∈ turns, ∀ d ∈ units, ∀ a ∈ axes,
    (t.on d).at a = 0 ∨ (t.on d).at a = 1 ∨ (t.on d).at a = -1 := by decide

theorem move_add (g : Move) (v d : V) : g.on (v.add d) = (g.on v).add (g.t.on d) := by
  simp only [Move.on, on_add]
  simp only [V.add, V.mk.injEq]; omega

set_option maxHeartbeats 2000000 in
/-- A placement that sends the spine and its end into a groove is the identity. -/
theorem pinned {b : Nat} (hb : 1 ≤ b) (g : Move) (z : Int)
    (h0 : Loose b (g.on ⟨2 * b + 6, 2 * b + 8, z⟩)) (h1 : Loose b (g.on ⟨4 * b + 8, 2 * b + 8, z⟩))
    (h2 : Loose b (g.on ⟨2 * b + 6, 2 * b + 9, z⟩)) (h3 : Loose b (g.on ⟨2 * b + 6, 2 * b + 10, z⟩))
    (hz : z = side (2 * b + 5) - 1) (v : V) : g.on v = v := by
  rcases g with ⟨t, ht, ⟨s1, s2, s3⟩⟩
  unfold Loose at *
  rw [← hz] at *
  clear hz
  simp only [Move.on, V.add] at *
  rcases t with ⟨a, b', c, p, q, r⟩
  cases a <;> cases b' <;> cases c <;> cases p <;> cases q <;> cases r <;>
    first
    | exact absurd ht (by decide)
    | (clear ht
       simp only [Turn.on, V.at, sg, if_true, Bool.false_eq_true, if_false] at *
       first
       | (exfalso; omega)
       | (ext <;> (simp only []; omega)))

/-! ## The twin -/

section twin

variable {n b : Nat} (P : Fin n → V → Prop) (c : Fin n → V) (t : Fin n → Turn)
  (ht : ∀ i, (t i).det = 1)

/-- The side of a big cube of the twin. -/
abbrev wide (b : Nat) : Int := side (2 * b + 5)

/-- How the groove at the origin is brought to the chosen face of part `i`. -/
def spot (i : Fin n) : Move := frame (wide b) (t i) (ht i) (c i)

/-- The binary digits of the number of a part. -/
def digits (i : Fin n) (j : Nat) : Bool := i.val.testBit j

/-- The carved part. -/
def twin (i : Fin n) (v : V) : Prop :=
  Big (wide b) (P i) v ∧ ¬ ∃ p, Groove b (digits i) p ∧ (spot (b := b) c t ht i).on p = v

theorem spot_cube (i : Fin n) {p : V} (h : Loose b p) :
    cube (wide b) ((spot (b := b) c t ht i).on p) = c i := by
  unfold spot
  rw [frame_cube (side_pos _), h.home, on_zero]
  simp [V.add]

theorem twin_carved (i : Fin n) : Carved (2 * b + 5) (P i) (twin (b := b) P c t ht i) := by
  refine ⟨fun v h => h.1, fun v h k => ?_⟩
  have : ∃ p, Groove b (digits i) p ∧ (spot (b := b) c t ht i).on p = v :=
    Classical.byContradiction fun n => k ⟨h, n⟩
  obtain ⟨p, hp, rfl⟩ := this
  exact frame_mid _ _ _ hp.loose

variable {P c t ht}

theorem gone_iff (hc : ∀ i, P i (c i)) (i : Fin n) (v : V) :
    Gone (2 * b + 5) (P i) (twin (b := b) P c t ht i) v ↔
      ∃ p, Groove b (digits i) p ∧ (spot (b := b) c t ht i).on p = v := by
  constructor
  · intro ⟨h, k⟩; exact Classical.byContradiction fun n => k ⟨h, n⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, fun k => k.2 ⟨p, hp, rfl⟩⟩
    unfold Big; rw [spot_cube _ _ _ _ hp.loose]; exact hc i

/-- The mark test holds for the grooves. -/
theorem groove_test (hb : 1 ≤ b) (hn : n ≤ 2 ^ b) (home : ∀ i j v, P i v → P j v → i = j)
    (hc : ∀ i, P i (c i)) (i : Fin n) (g : Move)
    (land : ∀ v, Gone (2 * b + 5) (P i) (twin (b := b) P c t ht i) v →
      ∃ k, Gone (2 * b + 5) (P k) (twin (b := b) P c t ht k) (g.on v)) (v : V) : g.on v = v := by
  -- where the groove at the origin goes
  have land' : ∀ p, Groove b (digits i) p → ∃ k p', Groove b (digits k) p' ∧
      (spot (b := b) c t ht k).on p' = (g.comp (spot (b := b) c t ht i)).on p := by
    intro p hp
    obtain ⟨k, hk⟩ := land _ ((gone_iff hc i _).2 ⟨p, hp, rfl⟩)
    obtain ⟨p', h1, h2⟩ := (gone_iff hc k _).1 hk
    exact ⟨k, p', h1, by rw [comp_on]; exact h2⟩
  generalize hG : g.comp (spot (b := b) c t ht i) = G at land'
  have ok : ∀ p, Groove b (digits i) p → ∀ a, Ok (2 * b + 5) ((G.on p).at a % side (2 * b + 5)) := by
    intro p hp a
    obtain ⟨k, p', h1, h2⟩ := land' p hp
    rw [← h2]; exact frame_ok _ _ _ h1.loose a
  have three : ∀ p d, d ∈ units → Groove b (digits i) p → Groove b (digits i) (p.add d) →
      Groove b (digits i) ((p.add d).add d) →
      cube (wide b) (G.on (p.add d)) = cube (wide b) (G.on p) ∧
      cube (wide b) (G.on ((p.add d).add d)) = cube (wide b) (G.on p) := by
    intro p d hd h0 h1 h2
    have := run (L := 2 * b + 5) (by omega) (G.on p) (G.t.on d)
      (fun a => small_steps _ (mem_turns G.proper) _ hd a (by cases a <;> decide)) (ok _ h0)
      (by rw [← move_add]; exact ok _ h1) (by rw [← move_add, ← move_add]; exact ok _ h2)
    rwa [← move_add, ← move_add] at this
  let z : Int := side (2 * b + 5) - 1
  let S : Int → V := fun x => ⟨2 * b + 6 + x, 2 * b + 8, z⟩
  have inS : ∀ x : Int, 0 ≤ x → x ≤ 2 * b + 2 → Groove b (digits i) (S x) := fun x h0 h1 =>
    ⟨rfl, .inl ⟨rfl, by simp only [S]; omega, by simp only [S]; omega⟩⟩
  have Sadd : ∀ x, (S x).add ⟨1, 0, 0⟩ = S (x + 1) := by
    intro x; simp only [S, V.add, V.mk.injEq]; omega
  have tr : ∀ x : Int, 0 ≤ x → x ≤ 2 * b →
      cube (wide b) (G.on (S (x + 1))) = cube (wide b) (G.on (S x)) ∧
      cube (wide b) (G.on (S (x + 1 + 1))) = cube (wide b) (G.on (S x)) := by
    intro x h0 h1
    have := three (S x) ⟨1, 0, 0⟩ (by decide) (inS _ h0 (by omega))
      (by rw [Sadd]; exact inS _ (by omega) (by omega))
      (by rw [Sadd, Sadd]; exact inS _ (by omega) (by omega))
    rwa [Sadd, Sadd] at this
  have spine : ∀ k : Nat, k ≤ 2 * b + 2 → cube (wide b) (G.on (S k)) = cube (wide b) (G.on (S 0)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      by_cases e : k ≤ 2 * b
      · exact (tr k (by omega) (by omega)).1
      · have h1 := tr (k - 1) (by omega) (by omega)
        have e1 : (k : Int) - 1 + 1 = k := by omega
        rw [e1] at h1
        have e2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [e2, h1.1, h1.2]
  have g0 : Groove b (digits i) ⟨2 * b + 6, 2 * b + 8, z⟩ := ⟨rfl, .inl ⟨rfl, by simp, by simp; omega⟩⟩
  have g1 : Groove b (digits i) ⟨4 * b + 8, 2 * b + 8, z⟩ :=
    ⟨rfl, .inl ⟨rfl, by simp; omega, by simp⟩⟩
  have g2 : Groove b (digits i) ⟨2 * b + 6, 2 * b + 9, z⟩ := ⟨rfl, .inr (.inl ⟨rfl, .inl rfl⟩)⟩
  have g3 : Groove b (digits i) ⟨2 * b + 6, 2 * b + 10, z⟩ := ⟨rfl, .inr (.inl ⟨rfl, .inr rfl⟩)⟩
  have up := three ⟨2 * b + 6, 2 * b + 8, z⟩ ⟨0, 1, 0⟩ (by decide) g0
    (by have : (V.mk (2 * b + 6) (2 * b + 8) z).add ⟨0, 1, 0⟩ = ⟨2 * b + 6, 2 * b + 9, z⟩ := by
          simp only [V.add, V.mk.injEq]; omega
        rw [this]; exact g2)
    (by have : ((V.mk (2 * b + 6) (2 * b + 8) z).add ⟨0, 1, 0⟩).add ⟨0, 1, 0⟩
            = ⟨2 * b + 6, 2 * b + 10, z⟩ := by simp only [V.add, V.mk.injEq]; omega
        rw [this]; exact g3)
  have e2 : (V.mk (2 * b + 6) (2 * b + 8) z).add ⟨0, 1, 0⟩ = ⟨2 * b + 6, 2 * b + 9, z⟩ := by
    simp only [V.add, V.mk.injEq]; omega
  have e3 : (V.mk (2 * b + 6) (2 * b + 9) z).add ⟨0, 1, 0⟩ = ⟨2 * b + 6, 2 * b + 10, z⟩ := by
    simp only [V.add, V.mk.injEq]; omega
  rw [e2, e3] at up
  have c1 : cube (wide b) (G.on ⟨4 * b + 8, 2 * b + 8, z⟩)
      = cube (wide b) (G.on ⟨2 * b + 6, 2 * b + 8, z⟩) := by
    have h := spine (2 * b + 2) (by omega)
    have a1 : S ((2 * b + 2 : Nat) : Int) = ⟨4 * b + 8, 2 * b + 8, z⟩ :=
      V.ext (by show 2 * (b : Int) + 6 + ((2 * b + 2 : Nat) : Int) = 4 * b + 8; omega) rfl rfl
    have a2 : S 0 = ⟨2 * b + 6, 2 * b + 8, z⟩ :=
      V.ext (by show 2 * (b : Int) + 6 + 0 = 2 * b + 6; omega) rfl rfl
    rwa [a1, a2] at h
  -- all in the groove of one part
  obtain ⟨k, p0, q0, r0⟩ := land' _ g0
  have same : ∀ p, Groove b (digits i) p →
      cube (wide b) (G.on p) = cube (wide b) (G.on ⟨2 * b + 6, 2 * b + 8, z⟩) →
      ∃ p', Groove b (digits k) p' ∧ (spot (b := b) c t ht k).on p' = G.on p := by
    intro p hp e
    obtain ⟨k', p', h1, h2⟩ := land' p hp
    have : c k' = c k := by
      rw [← spot_cube (b := b) c t ht k' h1.loose, ← spot_cube (b := b) c t ht k q0.loose, h2, r0, e]
    have : k' = k := home k' k (c k) (this ▸ hc k') (hc k)
    subst this; exact ⟨p', h1, h2⟩
  obtain ⟨F', F1, F2⟩ := exists_inv (spot (b := b) c t ht k)
  have pull : ∀ p, (∃ p', Groove b (digits k) p' ∧ (spot (b := b) c t ht k).on p' = G.on p) →
      Groove b (digits k) ((F'.comp G).on p) := by
    rintro p ⟨p', h1, h2⟩
    rw [comp_on, ← h2, F1]; exact h1
  have idH := pinned hb (F'.comp G) z (pull _ (same _ g0 rfl)).loose (pull _ (same _ g1 c1)).loose
    (pull _ (same _ g2 up.1)).loose (pull _ (same _ g3 up.2)).loose rfl
  have GF : ∀ p, G.on p = (spot (b := b) c t ht k).on p := by
    intro p
    have := idH p
    rw [comp_on] at this
    rw [← F2 (G.on p), this]
  -- the teeth tell the number of the part
  have bits : ∀ j : Nat, j < b → digits i j = digits k j := by
    intro j hj
    have gt : Groove b (digits i)
        ⟨2 * b + 2 * j + 8, if digits i j then (2 * b + 9 : Int) else 2 * b + 7, z⟩ :=
      ⟨rfl, .inr (.inr ⟨j, hj, rfl, rfl⟩)⟩
    have gk := pull _ (same _ gt (by rw [GF, GF, spot_cube _ _ _ _ gt.loose, spot_cube _ _ _ _ g0.loose]))
    rw [idH] at gk
    obtain ⟨_, h | h | ⟨j', _, h1, h2⟩⟩ := gk
    · exfalso; cases h' : digits i j <;> simp [h'] at h <;> omega
    · exfalso; have := h.1; simp at this; omega
    · simp at h1 h2
      have : j' = j := by omega
      subst this
      cases h' : digits i j' <;> cases h'' : digits k j' <;> simp [h', h''] at h2 ⊢ <;> omega
  have ik : i = k := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < b
    · exact bits j hj
    · have big : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have hi : i.val < 2 ^ j := Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hn big)
      have hk : k.val < 2 ^ j := Nat.lt_of_lt_of_le k.isLt (Nat.le_trans hn big)
      rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hk]
  subst ik
  have := GF (F'.on v)
  rw [← hG, comp_on, F2] at this
  exact this

end twin

section whole

variable {n b : Nat} {P : Fin n → V → Prop} {c : Fin n → V} {t : Fin n → Turn}
  {ht : ∀ i, (t i).det = 1}

/-! ### A carved part is connected -/

theorem dx (y z k : Int) : Beside ⟨k + 1, y, z⟩ ⟨k, y, z⟩ :=
  ⟨⟨-1, 0, 0⟩, by decide, by simp only [V.add, V.mk.injEq]; omega⟩
theorem dy (x z k : Int) : Beside ⟨x, k + 1, z⟩ ⟨x, k, z⟩ :=
  ⟨⟨0, -1, 0⟩, by decide, by simp only [V.add, V.mk.injEq]; omega⟩
theorem dz (x y k : Int) : Beside ⟨x, y, k + 1⟩ ⟨x, y, k⟩ :=
  ⟨⟨0, 0, -1⟩, by decide, by simp only [V.add, V.mk.injEq]; omega⟩

theorem home_iff {m : Int} (hm : 0 < m) (v : V) : cube m v = ⟨0, 0, 0⟩ ↔
    (0 ≤ v.x ∧ v.x < m) ∧ (0 ≤ v.y ∧ v.y < m) ∧ (0 ≤ v.z ∧ v.z < m) := by
  simp only [cube, V.mk.injEq, div_iff hm, Int.mul_zero, Int.zero_add]

/-- In the big cube at the origin every small cube outside the groove has a way to the corner. -/
theorem to_corner {u : Nat → Bool} {S : V → Prop}
    (hS : ∀ p, cube (wide b) p = ⟨0, 0, 0⟩ → ¬ Groove b u p → S p) (p : V) (hp : S p)
    (h0 : cube (wide b) p = ⟨0, 0, 0⟩) : Path S p ⟨0, 0, 0⟩ := by
  have hm := side_pos (2 * b + 5)
  have big : 3 ≤ wide b := by unfold wide side; omega
  have hw : wide b = side (2 * b + 5) := rfl
  rw [home_iff hm] at h0
  have low : ∀ x y z : Int, 0 ≤ x → x < wide b → 0 ≤ y → y < wide b → 0 ≤ z → z < wide b - 1 →
      S ⟨x, y, z⟩ := by
    intro x y z h1 h2 h3 h4 h5 h6
    refine hS _ ((home_iff hm _).2 ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, by show z < _; omega⟩⟩) fun g => ?_
    have := g.1
    simp only at this; unfold wide at *; omega
  have rest : ∀ x y z : Int, 0 ≤ x → x < wide b → 0 ≤ y → y < wide b → 0 ≤ z → z < wide b - 1 →
      Path S ⟨x, y, z⟩ ⟨0, 0, 0⟩ := by
    intro x y z h1 h2 h3 h4 h5 h6
    refine (line_to (fun k => ⟨k, y, z⟩) (dx y z) h1 fun k p q => low _ _ _ p (by omega) h3 h4 h5 h6).trans ?_
    refine (line_to (fun k => ⟨0, k, z⟩) (dy 0 z) h3 fun k p q => low _ _ _ (by omega) (by omega) p (by omega) h5 h6).trans ?_
    exact line_to (fun k => ⟨0, 0, k⟩) (dz 0 0) h5 fun k p q => low _ _ _ (by omega) (by omega) (by omega) (by omega) p (by omega)
  rcases p with ⟨x, y, z⟩
  simp only at h0
  by_cases top : z < wide b - 1
  · exact rest x y z h0.1.1 h0.1.2 h0.2.1.1 h0.2.1.2 h0.2.2.1 top
  · have e : z = (z - 1) + 1 := by omega
    rw [e]
    exact .step (e ▸ hp) (dz x y (z - 1))
      (rest x y (z - 1) h0.1.1 h0.1.2 h0.2.1.1 h0.2.1.2 (by omega) (by omega))

theorem turn_units : ∀ t ∈ turns, ∀ d ∈ units, t.on d ∈ units := by decide

theorem Path.move {S R : V → Prop} (g : Move) (h : ∀ p, S p → R (g.on p)) {u v : V}
    (a : Path S u v) : Path R (g.on u) (g.on v) := by
  induction a with
  | stop s => exact .stop (h _ s)
  | step s k _ ih =>
    obtain ⟨d, hd, rfl⟩ := k
    exact .step (h _ s) ⟨_, turn_units _ (mem_turns g.proper) d hd, move_add g _ d⟩ ih

theorem frame_mem {m : Int} (hm : 0 < m) (t : Turn) (h : t.det = 1) (c v : V) (e : cube m v = c) :
    ∃ p, cube m p = ⟨0, 0, 0⟩ ∧ (frame m t h c).on p = v := by
  obtain ⟨g, h1, h2⟩ := exists_inv (frame m t h c)
  refine ⟨g.on v, ?_, h2 v⟩
  have := frame_cube hm t h c (g.on v)
  rw [h2, e] at this
  have z : t.on (cube m (g.on v)) = ⟨0, 0, 0⟩ := by
    generalize t.on (cube m (g.on v)) = w at this
    cases w; cases c
    simp only [V.add, V.mk.injEq] at *; omega
  obtain ⟨u, _, _, e2⟩ := inv_mem _ (mem_turns h)
  have := congrArg u.on z
  rw [← mul_on, e2, on_zero] at this
  exact this

/-- Inside one big cube. -/
theorem same_cube (i : Fin n) (v w : V) (hv : twin (b := b) P c t ht i v)
    (hw : twin (b := b) P c t ht i w) (e : cube (wide b) w = cube (wide b) v) :
    Path (twin (b := b) P c t ht i) v w := by
  have hm := side_pos (2 * b + 5)
  have core : ∀ F : Move, (∀ q, cube (wide b) q = cube (wide b) v →
        ∃ p, cube (wide b) p = ⟨0, 0, 0⟩ ∧ F.on p = q) →
      (∀ p, cube (wide b) p = ⟨0, 0, 0⟩ → ¬ Groove b (digits i) p →
        twin (b := b) P c t ht i (F.on p)) → Path (twin (b := b) P c t ht i) v w := by
    intro F mem fre
    obtain ⟨p, p0, rfl⟩ := mem v rfl
    obtain ⟨q, q0, rfl⟩ := mem w e
    have a := (to_corner (S := fun p => twin (b := b) P c t ht i (F.on p)) fre p hv p0).move F
      (R := twin (b := b) P c t ht i) fun _ h => h
    have b := (to_corner (S := fun p => twin (b := b) P c t ht i (F.on p)) fre q hw q0).move F
      (R := twin (b := b) P c t ht i) fun _ h => h
    exact a.trans b.symm
  by_cases h : cube (wide b) v = c i
  · refine core (spot (b := b) c t ht i) (fun q hq => frame_mem hm _ _ _ _ (hq.trans h)) ?_
    intro p hp g
    have cc : cube (wide b) ((spot (b := b) c t ht i).on p) = c i := by
      unfold spot; rw [frame_cube hm, hp, on_zero]; simp [V.add]
    refine ⟨?_, ?_⟩
    · unfold Big; rw [cc, ← h]; exact hv.1
    · rintro ⟨p', g', e'⟩
      obtain ⟨F, f1, _⟩ := exists_inv (spot (b := b) c t ht i)
      have := congrArg F.on e'
      rw [f1, f1] at this
      subst this; exact g g'
  · refine core (frame (wide b) .one (by decide) (cube (wide b) v))
      (fun q hq => frame_mem hm _ _ _ _ hq) ?_
    intro p hp _
    have cc : cube (wide b) ((frame (wide b) .one (by decide) (cube (wide b) v)).on p)
        = cube (wide b) v := by
      rw [frame_cube hm, hp, on_zero]; simp [V.add]
    refine ⟨?_, ?_⟩
    · unfold Big; rw [cc]; exact hv.1
    · rintro ⟨p', g', e'⟩
      have := spot_cube (b := b) c t ht i g'.loose
      rw [e', cc] at this
      exact h this

theorem unit_parts : ∀ d ∈ units, (d.x = 0 ∨ d.x = 1 ∨ d.x = -1) ∧
    (d.y = 0 ∨ d.y = 1 ∨ d.y = -1) ∧ (d.z = 0 ∨ d.z = 1 ∨ d.z = -1) := by decide

/-- From one big cube to the next. -/
theorem next_cube (i : Fin n) (v w : V) (hv : twin (b := b) P c t ht i v)
    (hw : twin (b := b) P c t ht i w) (e : Beside (cube (wide b) v) (cube (wide b) w)) :
    Path (twin (b := b) P c t ht i) v w := by
  have hm := side_pos (2 * b + 5)
  have big : wide b = 6 * b + 17 := by unfold wide side; omega
  obtain ⟨d, hd, e⟩ := e
  let f : Int → Int → Int := fun q s => wide b * q + if s = 1 then wide b - 1 else 0
  have hf : ∀ q s, f q s / wide b = q ∧ (f q s % wide b = 0 ∨ f q s % wide b = wide b - 1) := by
    intro q s
    by_cases h : s = 1
    · have := div_eq (m := wide b) (a := f q s) (q := q) (r := wide b - 1)
        (by simp only [f, h, if_true]) (by omega) (by omega)
      exact ⟨this.1, .inr this.2⟩
    · have := div_eq (m := wide b) (a := f q s) (q := q) (r := 0)
        (by simp only [f, h, if_false]) (by omega) (by omega)
      exact ⟨this.1, .inl this.2⟩
  have hf' : ∀ q s, s = 0 ∨ s = 1 ∨ s = -1 → (f q s + s) / wide b = q + s ∧
      ((f q s + s) % wide b = 0 ∨ (f q s + s) % wide b = wide b - 1) := by
    intro q s hs
    rcases hs with rfl | rfl | rfl
    · simpa using hf q 0
    · have := div_eq (m := wide b) (a := f q 1 + 1) (q := q + 1) (r := 0)
        (by simp only [f, if_true, Int.mul_add]; omega) (by omega) (by omega)
      exact ⟨this.1, .inl this.2⟩
    · have := div_eq (m := wide b) (a := f q (-1) + -1) (q := q + -1) (r := wide b - 1)
        (by simp only [f, Int.mul_add]; simp; omega) (by omega) (by omega)
      exact ⟨this.1, .inr this.2⟩
  have notmid : ∀ r : Int, r = 0 ∨ r = wide b - 1 → ¬ Mv (2 * b + 5) r := by
    intro r hr; unfold Mv; omega
  have du : (d.x = 0 ∨ d.x = 1 ∨ d.x = -1) ∧ (d.y = 0 ∨ d.y = 1 ∨ d.y = -1) ∧
      (d.z = 0 ∨ d.z = 1 ∨ d.z = -1) := unit_parts d hd
  generalize hA : cube (wide b) v = A at *
  let p : V := ⟨f A.x d.x, f A.y d.y, f A.z d.z⟩
  have cp : cube (wide b) p = A := V.ext (hf _ _).1 (hf _ _).1 (hf _ _).1
  have cq : cube (wide b) (p.add d) = A.add d :=
    V.ext (hf' _ _ du.1).1 (hf' _ _ du.2.1).1 (hf' _ _ du.2.2).1
  have mem : ∀ q : V, Big (wide b) (P i) q → ¬ Mid (2 * b + 5) q → twin (b := b) P c t ht i q :=
    fun q h k => Classical.byContradiction fun n => k ((twin_carved P c t ht i).middle q h n)
  have hp : twin (b := b) P c t ht i p := mem p (by unfold Big; rw [cp, ← hA]; exact hv.1) (by
    rintro (h | h | h)
    · exact notmid _ (hf _ _).2 h
    · exact notmid _ (hf _ _).2 h
    · exact notmid _ (hf _ _).2 h)
  have hq : twin (b := b) P c t ht i (p.add d) := mem _ (by unfold Big; rw [cq, ← e]; exact hw.1) (by
    rintro (h | h | h)
    · exact notmid _ (hf' _ _ du.1).2 h
    · exact notmid _ (hf' _ _ du.2.1).2 h
    · exact notmid _ (hf' _ _ du.2.2).2 h)
  refine (same_cube i v p hv hp (by rw [cp, hA])).trans (.step hp ⟨d, hd, rfl⟩ ?_)
  exact same_cube i _ w hq hw (by rw [cq, e])

theorem twin_connected (i : Fin n) (h : Connected (P i)) : Connected (twin (b := b) P c t ht i) := by
  have go : ∀ A B, Path (P i) A B → ∀ v w, twin (b := b) P c t ht i v → twin (b := b) P c t ht i w →
      cube (wide b) v = A → cube (wide b) w = B → Path (twin (b := b) P c t ht i) v w := by
    intro A B p
    induction p with
    | stop _ => intro v w hv hw e1 e2; exact same_cube i v w hv hw (e2.trans e1.symm)
    | @step A C B _ k p ih =>
      intro v w hv hw e1 e2
      -- a corner small cube of the next big cube
      have hm := side_pos (2 * b + 5)
      have hC := p.first
      let q : V := ⟨wide b * C.x + 0, wide b * C.y + 0, wide b * C.z + 0⟩
      have d := fun a : Int => div_eq (m := wide b) (a := wide b * a + 0) (q := a) (r := 0) rfl
        (by omega) hm
      have cq : cube (wide b) q = C := V.ext (d _).1 (d _).1 (d _).1
      have hq : twin (b := b) P c t ht i q := Classical.byContradiction fun nq => by
        have := (twin_carved P c t ht i).middle q (by unfold Big; rw [cq]; exact hC) nq
        unfold Mid at this
        rw [(d C.x).2, (d C.y).2, (d C.z).2] at this
        unfold Mv at this; omega
      exact (next_cube i v q hv hq (by rw [e1, cq]; exact k)).trans (ih q w hq hw cq e2)
  exact fun u v hu hv => go _ _ (h _ _ hu.1 hv.1) u v hu hv rfl rfl

/-! ### Where the grooves are -/

/-- The small cube `v` lies in the big cube `c`, directly behind the face of `c` in direction `d`. -/
def Behind (m : Int) (c d v : V) : Prop := cube m v = c ∧ cube m (v.add d) = c.add d

theorem faces : ∀ d ∈ units, ∃ t ∈ turns, t.on ⟨0, 0, 1⟩ = d := by decide

theorem groove_behind (i : Fin n) {p : V} (h : Groove b (digits i) p) :
    Behind (wide b) (c i) ((t i).on ⟨0, 0, 1⟩) ((spot (b := b) c t ht i).on p) := by
  have hm := side_pos (2 * b + 5)
  refine ⟨spot_cube _ _ _ _ h.loose, ?_⟩
  have e : ((spot (b := b) c t ht i).on p).add ((t i).on ⟨0, 0, 1⟩)
      = (spot (b := b) c t ht i).on (p.add ⟨0, 0, 1⟩) := (move_add _ _ _).symm
  rw [e]
  unfold spot
  rw [frame_cube hm]
  have h0 := h.loose.home
  rw [home_iff hm] at h0
  have z := h.1
  have : cube (wide b) (p.add ⟨0, 0, 1⟩) = ⟨0, 0, 1⟩ := by
    simp only [cube, V.add, V.mk.injEq, div_iff hm]; unfold wide at *; omega
  rw [this]
  simp only [V.add, V.mk.injEq]; omega

end whole

/-! ## Plays -/

/-- A state of the puzzle: which parts are still there, and how far each has been shifted. -/
structure State (n : Nat) where
  here : Fin n → Prop
  at' : Fin n → V

/-- One step for parts `Q` in the window `W`. Some of the present parts are shifted together by one
small cube. Afterwards no two of them overlap. Parts that are then outside the window are put
aside. Any part can be declared fixed by `free`. -/
def Step {n : Nat} (free : Fin n → Prop) (W : V → Prop) (Q : Fin n → V → Prop) (s s' : State n) :
    Prop :=
  ∃ (G : Fin n → Prop) (d : V), d ∈ units ∧ (∀ i, G i → s.here i ∧ free i) ∧
    (∀ i, (G i → s'.at' i = (s.at' i).add d) ∧ (¬ G i → s'.at' i = s.at' i)) ∧
    (∀ i j, i ≠ j → s.here i → s.here j →
      ¬ Hit (Q i) (Q j) (.shift (s'.at' i)) (.shift (s'.at' j))) ∧
    ∀ i, s'.here i ↔ s.here i ∧ Hit (Q i) W (.shift (s'.at' i)) .stay

/-- A play of `k` steps. -/
inductive Play {n : Nat} (free : Fin n → Prop) (W : V → Prop) (Q : Fin n → V → Prop) :
    Nat → State n → State n → Prop where
  | stop (s) : Play free W Q 0 s s
  | step {k s s' s''} : Step free W Q s s' → Play free W Q k s' s'' → Play free W Q (k + 1) s s''

/-- **Every take-apart puzzle has a twin with one assembly.** Take `n ≤ 2^b` parts without common
cubes. Choose for every part `i` one of its cubes `c i` and a face of this cube, in direction `d i`.
Cut every cube into small cubes, `6b+17` to a side. Then a groove can be cut into each chosen face so
that the new parts `Q` have these properties.

* Only small cubes directly behind the chosen faces are removed.
* A connected part stays connected.
* Two new parts collide in exactly the same placements as the two full parts, also turned ones.
* So the plays are the same step by step, for every window made of big cubes and every choice of
  fixed parts.
* If the new parts are placed so that they fill the union of their home places without overlap, then
  every part is at home and not turned. -/
theorem one_assembly {n b : Nat} (hb : 1 ≤ b) (hn : n ≤ 2 ^ b) (P : Fin n → V → Prop)
    (home : ∀ i j v, P i v → P j v → i = j) (c d : Fin n → V) (hc : ∀ i, P i (c i))
    (hd : ∀ i, d i ∈ units) :
    ∃ Q : Fin n → V → Prop,
      (∀ i v, Q i v → Big (6 * b + 17) (P i) v) ∧
      (∀ i v, Big (6 * b + 17) (P i) v → ¬ Q i v → Behind (6 * b + 17) (c i) (d i) v) ∧
      (∀ i, Connected (P i) → Connected (Q i)) ∧
      (∀ i j g h, Hit (Q i) (Q j) g h ↔
        Hit (Big (6 * b + 17) (P i)) (Big (6 * b + 17) (P j)) g h) ∧
      (∀ free W k s s', Play free (Big (6 * b + 17) W) Q k s s' ↔
        Play free (Big (6 * b + 17) W) (fun i => Big (6 * b + 17) (P i)) k s s') ∧
      ∀ g : Fin n → Move, Fills Q (fun v => ∃ i, Q i v) g ↔ ∀ i v, (g i).on v = v := by
  have hm : (6 * b + 17 : Int) = side (2 * b + 5) := by unfold side; omega
  rw [hm]
  have ch : ∀ i, ∃ t : Turn, t.det = 1 ∧ t.on ⟨0, 0, 1⟩ = d i := fun i => by
    obtain ⟨t, h1, h2⟩ := faces _ (hd i); exact ⟨t, det_turns h1, h2⟩
  let t := fun i => Classical.choose (ch i)
  have ht : ∀ i, (t i).det = 1 := fun i => (Classical.choose_spec (ch i)).1
  have hf : ∀ i, (t i).on ⟨0, 0, 1⟩ = d i := fun i => (Classical.choose_spec (ch i)).2
  have car := twin_carved (b := b) P c t ht
  have hits : ∀ i j g h, Hit (twin (b := b) P c t ht i) (twin (b := b) P c t ht j) g h ↔
      Hit (Big (side (2 * b + 5)) (P i)) (Big (side (2 * b + 5)) (P j)) g h :=
    fun i j g h => same_hits (car i) (car j) g h
  refine ⟨twin (b := b) P c t ht, fun i => (car i).inside, fun i v h k => ?_,
    fun i => twin_connected i, hits, fun free W k s s' => ?_, mark_test car home
      (groove_test hb hn home hc)⟩
  · obtain ⟨p, hp, rfl⟩ := (gone_iff hc i v).1 ⟨h, k⟩
    rw [← hf i]; exact groove_behind i hp
  · have full : Carved (2 * b + 5) W (Big (side (2 * b + 5)) W) := ⟨fun _ h => h, fun _ h k => absurd h k⟩
    have st : ∀ s s', Step free (Big (side (2 * b + 5)) W) (twin (b := b) P c t ht) s s' ↔
        Step free (Big (side (2 * b + 5)) W) (fun i => Big (side (2 * b + 5)) (P i)) s s' := by
      intro s s'
      unfold Step
      simp only [hits, fun i g h => same_hits (car i) full g h]
    constructor
    · intro p
      induction p with
      | stop s => exact .stop s
      | step h _ ih => exact .step ((st _ _).1 h) ih
    · intro p
      induction p with
      | stop s => exact .stop s
      | step h _ ih => exact .step ((st _ _).2 h) ih

/-- **The marks can be seen.** If every part has a cube with a face on the outside of the shape, all
grooves can be put on the outside: beyond every removed small cube the old shape ends. So nothing
is hidden in the new shape, and it has exactly one assembly. -/
theorem visible_marks {n b : Nat} (hb : 1 ≤ b) (hn : n ≤ 2 ^ b) (P : Fin n → V → Prop)
    (home : ∀ i j v, P i v → P j v → i = j)
    (shows : ∀ i, ∃ c d, P i c ∧ d ∈ units ∧ ∀ j, ¬ P j (c.add d)) :
    ∃ Q : Fin n → V → Prop,
      (∀ i v, Q i v → Big (6 * b + 17) (P i) v) ∧
      (∀ i v, Big (6 * b + 17) (P i) v → ¬ Q i v →
        ∃ d, d ∈ units ∧ ∀ j, ¬ Big (6 * b + 17) (P j) (v.add d)) ∧
      (∀ i, Connected (P i) → Connected (Q i)) ∧
      (∀ i j g h, Hit (Q i) (Q j) g h ↔
        Hit (Big (6 * b + 17) (P i)) (Big (6 * b + 17) (P j)) g h) ∧
      ∀ g : Fin n → Move, Fills Q (fun v => ∃ i, Q i v) g ↔ ∀ i v, (g i).on v = v := by
  let c := fun i => Classical.choose (shows i)
  have h1 := fun i => Classical.choose_spec (shows i)
  let d := fun i => Classical.choose (h1 i)
  have h2 := fun i => Classical.choose_spec (h1 i)
  obtain ⟨Q, a1, a2, a3, a4, _, a5⟩ := one_assembly hb hn P home c d (fun i => (h2 i).1)
    fun i => (h2 i).2.1
  refine ⟨Q, a1, fun i v h k => ⟨d i, (h2 i).2.1, fun j => ?_⟩, a3, a4, a5⟩
  unfold Big
  rw [(a2 i v h k).2]
  exact (h2 i).2.2 j

end OneAssembly
