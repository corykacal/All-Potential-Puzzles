-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace CrossbarTriangle

/-! ### Axes and solids -/

/-- The three directions of space. There is one family of plates for each. -/
inductive Axis where
  | x
  | y
  | z
  deriving DecidableEq

/-- The next direction in the ring x, y, z. -/
def next : Axis → Axis
  | .x => .y
  | .y => .z
  | .z => .x

theorem next_thrice (F : Axis) : next (next (next F)) = F := by cases F <;> rfl

theorem next_ne (F : Axis) : next F ≠ F := by cases F <;> decide

theorem next_next_ne (F : Axis) : next (next F) ≠ F := by cases F <;> decide

theorem next_inj {F G : Axis} (h : next F = next G) : F = G := by
  cases F <;> cases G <;> first | rfl | cases h

theorem ring (F G : Axis) : G = F ∨ G = next F ∨ F = next G := by
  cases F <;> cases G <;> simp [next]

theorem every (F x : Axis) : x = F ∨ x = next F ∨ x = next (next F) := by
  cases F <;> cases x <;> simp [next]

/-- A unit cube, or a shift by whole cubes. -/
abbrev Cell := Axis → Int

/-- A solid made of unit cubes. -/
abbrev Solid := Cell → Prop

/-- A solid written in the axes of the family `F`. The plates of the family slide along `u`. -/
def turn (F : Axis) (S : Int → Int → Int → Prop) : Solid :=
  fun c => S (c F) (c (next F)) (c (next (next F)))

/-- The shift by `t` along the axis `F` and by `d` along the next axis. -/
def shift (F : Axis) (t d : Int) : Cell :=
  fun x => if x = F then t else if x = next F then d else 0

theorem shift_u (F : Axis) (t d : Int) : shift F t d F = t := if_pos rfl

theorem shift_v (F : Axis) (t d : Int) : shift F t d (next F) = d := by
  unfold shift
  rw [if_neg (next_ne F), if_pos rfl]

theorem shift_w (F : Axis) (t d : Int) : shift F t d (next (next F)) = 0 := by
  unfold shift
  rw [if_neg (next_next_ne F), if_neg (next_ne (next F))]

/-- The cube with the numbers `u`, `v`, `w` in the axes of the family `F`. -/
def spot (F : Axis) (u v w : Int) : Cell :=
  fun x => if x = F then u else if x = next F then v else w

theorem spot_u (F : Axis) (u v w : Int) : spot F u v w F = u := if_pos rfl

theorem spot_v (F : Axis) (u v w : Int) : spot F u v w (next F) = v := by
  unfold spot
  rw [if_neg (next_ne F), if_pos rfl]

theorem spot_w (F : Axis) (u v w : Int) : spot F u v w (next (next F)) = w := by
  unfold spot
  rw [if_neg (next_next_ne F), if_neg (next_ne (next F))]

/-! ### The design -/

/-- `n` stops for every plate, `m` plates in each family, walls `g` cubes thick, and a table for
every two plates of different families. `bad F i j a b` says that plate `i` of the family `F` may
not be at stop `a` while plate `j` of the next family is at stop `b`. -/
structure Design where
  n : Nat
  m : Nat
  g : Nat
  thick : 0 < g
  bad : Axis → Fin m → Fin m → Int → Int → Prop

variable (B : Design)

/-- From one plate to the next plate of the family. -/
def Design.W : Int := B.n + 3

/-- The place of the first field of studs. -/
def Design.e : Int := B.n + 4

/-- The width of all fields. -/
def Design.R : Int := B.m * B.W

/-- The walls start here. -/
def Design.X : Int := B.e + B.R

/-- The walls end here. -/
def Design.T : Int := B.X + B.g

/-- The parts reach this far to the other side. -/
def Design.D : Int := 2 + B.R

variable {B}

/-- The place of plate `i` in its family. -/
def band (i : Fin B.m) : Int := i.val * B.W

theorem band_low (i : Fin B.m) : 0 ≤ band i :=
  Int.mul_nonneg (by omega) (by unfold Design.W; omega)

theorem band_step {i j : Nat} (h : i < j) : (i : Int) * B.W + B.W ≤ j * B.W := by
  have : ((i : Int) + 1) * B.W ≤ j * B.W :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by unfold Design.W; omega)
  rwa [Int.add_mul, Int.one_mul] at this

theorem band_high (i : Fin B.m) : band i + B.W ≤ B.R := band_step i.isLt

theorem band_apart {i j : Fin B.m} (h : i ≠ j) :
    band i + B.W ≤ band j ∨ band j + B.W ≤ band i := by
  rcases Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e)) with l | l
  · exact .inl (band_step l)
  · exact .inr (band_step l)

theorem band_near {i j : Fin B.m} (h : band i < band j + B.W) (h' : band j < band i + B.W) :
    i = j := Classical.byContradiction fun ne => by
  rcases band_apart ne with l | l <;> omega

variable (B)

/-- A place in a field is closed when it is forbidden by the table or lies on the rim. -/
def Design.Closed (F : Axis) (i j : Fin B.m) (s t : Int) : Prop :=
  s < 0 ∨ (B.n : Int) ≤ s ∨ t < 0 ∨ (B.n : Int) ≤ t ∨ B.bad F i j s t

/-- The flat part that runs through the slit in the wall. -/
def Design.shelf (i : Fin B.m) (u v w : Int) : Prop :=
  -B.D ≤ u ∧ u < B.T ∧ 3 ≤ v ∧ v ≤ B.e + band i + B.n ∧ -2 - band i ≤ w ∧ w ≤ -1 - band i

/-- The block that carries the studs. -/
def Design.fin (i : Fin B.m) (u v w : Int) : Prop :=
  -B.D ≤ u ∧ u ≤ 0 ∧ B.e - 1 + band i ≤ v ∧ v ≤ B.e + band i + B.n ∧ -2 - band i ≤ w ∧ w ≤ -1

/-- One stud, two cubes high, for every closed place of every field. -/
def Design.stud (F : Axis) (i : Fin B.m) (u v w : Int) : Prop :=
  ∃ (j : Fin B.m) (s t : Int), -1 ≤ s ∧ s ≤ B.n ∧ -1 ≤ t ∧ t ≤ B.n ∧ B.Closed F i j s t ∧
    u = -2 - band j - s ∧ v = B.e + band i + t ∧ 0 ≤ w ∧ w ≤ 1

/-- The finger of plate `i` that feels plate `k` of the family before. It runs through the plate
in a groove and looks out by two cubes. -/
def Design.finger (i k : Fin B.m) (u v w : Int) : Prop :=
  u = B.e + band k ∧ 1 ≤ v ∧ v ≤ B.e + band i + B.n ∧ w = -2 - band i

/-- A plate without its fingers. -/
def Design.body (F : Axis) (i : Fin B.m) (u v w : Int) : Prop :=
  (B.shelf i u v w ∧ ∀ k : Fin B.m, ¬ (u = B.e + band k ∧ w = -2 - band i)) ∨
    B.fin i u v w ∨ B.stud F i u v w

/-- A whole plate. -/
def Design.plate (F : Axis) (i : Fin B.m) (u v w : Int) : Prop :=
  B.body F i u v w ∨ ∃ k, B.finger i k u v w

/-- One wall, with a slit for every plate of the family. -/
def Design.wall (u v w : Int) : Prop :=
  B.X ≤ u ∧ u < B.T ∧ 2 ≤ v ∧ v < B.T ∧ -B.D ≤ w ∧ w < B.T ∧
    ∀ i : Fin B.m, ¬ (3 ≤ v ∧ v ≤ B.e + band i + B.n ∧ -2 - band i ≤ w ∧ w ≤ -1 - band i)

/-- The fixed frame is three walls that meet in a corner. -/
def Design.frame : Solid := fun c => ∃ F, turn F B.wall c

/-- The parts of the finished puzzle. -/
inductive Part (B : Design) where
  | frame
  | plate (F : Axis) (i : Fin B.m)

/-- The parts of the kit. The fingers are still loose. -/
inductive Piece (B : Design) where
  | frame
  | body (F : Axis) (i : Fin B.m)
  | finger (F : Axis) (i k : Fin B.m)

def Design.solid : Part B → Solid
  | .frame => B.frame
  | .plate F i => turn F (B.plate F i)

def Design.kit : Piece B → Solid
  | .frame => B.frame
  | .body F i => turn F (B.body F i)
  | .finger F i k => turn F (B.finger i k)

variable {B}

/-- No two solids share a cube. This is the law of GridMotion.lean (`legal_whole`). -/
def Clear {P : Type} (shape : P → Solid) (g : P → Cell) : Prop :=
  ∀ p q c d, p ≠ q → shape p c → shape q d → ¬ ∀ x, g p x + c x = g q x + d x

/-- The stop of every plate. -/
abbrev Stops (B : Design) := Axis → Fin B.m → Int

/-- Every plate at its stop. -/
def seat (a : Stops B) : Part B → Cell
  | .frame => fun _ => 0
  | .plate F i => shift F (a F i) 0

/-- The kit. Bodies are at the stops `a`, and every finger is pulled out of its plate by `d`. -/
def lay (a : Stops B) (d : Axis → Fin B.m → Fin B.m → Int) : Piece B → Cell
  | .frame => fun _ => 0
  | .body F i => shift F (a F i) 0
  | .finger F i k => shift F (a F i) (d F i k)

/-- Every plate is at one of its stops. -/
def InRange (a : Stops B) : Prop := ∀ F i, 0 ≤ a F i ∧ a F i < B.n

/-- The tables allow the stops. -/
def Allowed (a : Stops B) : Prop := ∀ F i j, ¬ B.bad F i j (a F i) (a (next F) j)

/-! ### Nothing else touches -/

/-- The plain numbers behind the letters. -/
theorem sizes (B : Design) : B.W = B.n + 3 ∧ B.e = B.n + 4 ∧ B.X = B.e + B.R ∧ B.T = B.X + B.g ∧
    B.D = 2 + B.R ∧ 0 < B.g := ⟨rfl, rfl, rfl, rfl, rfl, B.thick⟩

/-- Everything of a plate without fingers lies below height two, beyond 3 and before the walls of
the other families. At the heights 0 and 1 there are only studs. -/
theorem body_zone {F : Axis} {i : Fin B.m} {u v w : Int} (h : B.body F i u v w) :
    w ≤ 1 ∧ 3 ≤ v ∧ v < B.X ∧ (0 ≤ w → B.stud F i u v w) := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have l := band_low i
  have r := band_high i
  rcases h with ⟨h, _⟩ | h | h
  · obtain ⟨_, _, _, _, _, _⟩ := h
    exact ⟨by omega, by omega, by omega, by omega⟩
  · obtain ⟨_, _, _, _, _, _⟩ := h
    exact ⟨by omega, by omega, by omega, by omega⟩
  · refine ⟨?_, ?_, ?_, fun _ => h⟩ <;> (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := h; omega)

/-- Bodies of different families never meet, wherever they are along their ways. -/
theorem bodies_apart {F : Axis} {i j : Fin B.m} {x x' y y' z : Int} (h : B.body F i x y z)
    (h' : B.body (next F) j y' z x') : False := by
  have a := (body_zone h).1
  have b := (body_zone h').2.1
  omega

/-- A finger meets the studs of its partner only where the table forbids it. -/
theorem finger_body {F : Axis} {i j k : Fin B.m} {a b d x y z : Int} (ha : 0 ≤ a) (an : a < B.n)
    (hb : 0 ≤ b) (bn : b < B.n) (hd : 0 ≤ d) (h : B.body F i (x - a) y z)
    (h' : B.finger j k (y - b) (z - d) x) : d = 0 ∧ k = i ∧ B.bad F i j a b := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  obtain ⟨z1, _, _, low⟩ := body_zone h
  obtain ⟨h1, h2, h3, h4⟩ := h'
  obtain ⟨j', s, t, s0, sn, t0, tn, c, e1, e2, _, _⟩ := low (by omega)
  have same : j' = j := band_near (by omega) (by omega)
  have same' : k = i := band_near (by omega) (by omega)
  subst same same'
  have es : s = a := by omega
  have et : t = b := by omega
  subst es et
  refine ⟨by omega, rfl, ?_⟩
  rcases c with c | c | c | c | c
  · omega
  · omega
  · omega
  · omega
  · exact c

/-- A finger does not meet a body of the next family. -/
theorem finger_next {F : Axis} {i j k : Fin B.m} {x y z y' x' : Int} (h : B.finger i k x y z)
    (h' : B.body (next F) j y' z x') : False := by
  have l := band_low i
  have := (body_zone h').2.1
  obtain ⟨_, _, _, _⟩ := h
  omega

/-- Fingers of different families never meet. -/
theorem fingers_apart {i j k l : Fin B.m} {d x y z y' : Int} (hd : 0 ≤ d) (h : B.finger i k x y z)
    (h' : B.finger j l y' (z - d) x) : False := by
  have l := band_low i
  obtain ⟨_, _, _, _⟩ := h
  obtain ⟨_, _, _, _⟩ := h'
  omega

/-- Two bodies of one family never meet, wherever they are along their way. -/
theorem body_body {F : Axis} {i j : Fin B.m} (ne : i ≠ j) {u u' v w : Int} (h : B.body F i u v w)
    (h' : B.body F j u' v w) : False := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have li := band_low i
  have lj := band_low j
  have ap := band_apart ne
  rcases h with ⟨⟨_, _, _, _, _, _⟩, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ <;>
  rcases h' with ⟨⟨_, _, _, _, _, _⟩, _⟩ | ⟨_, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ <;> omega

/-- A finger does not meet a body of its own family. It lies in the groove of its own plate. -/
theorem finger_own {F : Axis} {i j k : Fin B.m} {a b v v' w u : Int} (ha : 0 ≤ a) (bn : b < B.n)
    (same : i = j → a = b) (h : B.finger i k (u - a) v' w) (h' : B.body F j (u - b) v w) :
    False := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have li := band_low i
  have lj := band_low j
  have lk := band_low k
  obtain ⟨h1, _, _, h4⟩ := h
  rcases h' with ⟨⟨_, _, _, _, _, _⟩, free⟩ | ⟨_, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  · by_cases e : i = j
    · subst e
      have := same rfl
      exact free k ⟨by omega, h4⟩
    · rcases band_apart e with l | l <;> omega
  · omega
  · omega

/-- Two fingers of one family never meet. -/
theorem finger_finger {i j k l : Fin B.m} {a b v v' w u : Int} (same : i = j → a = b)
    (h : B.finger i k (u - a) v w) (h' : B.finger j l (u - b) v' w) : i = j ∧ k = l := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  obtain ⟨h1, _, _, h4⟩ := h
  obtain ⟨h1', _, _, h4'⟩ := h'
  have e : i = j := band_near (by omega) (by omega)
  have := same e
  exact ⟨e, band_near (by omega) (by omega)⟩

/-- A body does not meet the wall of its family, since it runs through its slit. -/
theorem body_wall {F : Axis} {i : Fin B.m} {a u v w : Int} (an : a < B.n)
    (h : B.body F i (u - a) v w) (h' : B.wall u v w) : False := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have top := band_high i
  have low := band_low i
  obtain ⟨_, _, _, _, _, _, free⟩ := h'
  rcases h with ⟨⟨_, _, _, _, _, _⟩, _⟩ | ⟨_, _, _, _, _, _⟩ |
    ⟨j, _, _, _, _, _, _, _, _, _, _, _⟩
  · exact free i ⟨by omega, by omega, by omega, by omega⟩
  · omega
  · have := band_low j
    omega

/-- A body does not meet the wall of the next family. -/
theorem body_wall_next {F : Axis} {i : Fin B.m} {u v w : Int}
    (h : B.body F i u v w) (h' : B.wall v w u) : False := by
  have := body_zone h
  obtain ⟨_, _, _, _, _, _, _⟩ := h'
  omega

/-- A body does not meet the wall of the family before. -/
theorem body_wall_last {F : Axis} {i : Fin B.m} {u v w : Int}
    (h : B.body F i u v w) (h' : B.wall w u v) : False := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have := body_zone h
  have := band_low i
  have := band_high i
  obtain ⟨_, _, _, _, _, _, _⟩ := h'
  omega

/-- A finger meets no wall. -/
theorem finger_wall {i k : Fin B.m} {a v u w : Int} (an : a < B.n)
    (h : B.finger i k (u - a) v w) (h' : B.wall u v' w ∨ B.wall v' w u ∨ B.wall w u v') : False := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have top := band_high i
  have low := band_low i
  have topk := band_high k
  obtain ⟨_, _, _, _⟩ := h
  rcases h' with ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ <;> omega
