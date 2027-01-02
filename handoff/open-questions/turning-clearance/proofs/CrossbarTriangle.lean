-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Three families of plates lock in a closed triangle.

One family of plates slides along x, one along y and one along z. Every two plates of different
families cross in one field of studs, and the studs carry any table of forbidden pairs of stops.
With one plate in each family this is a ring of three plates, each crossing the other two.

The design, in the axes `u, v, w` of a family (`u` is its way, then the next axis, then the third):
a plate is a flat shelf that runs through a slit in the wall of its family, a thicker block with
studs on top, and one finger for every plate of the family before. Family x keeps to `y ≥ 3, z ≤ 1`,
family y to `z ≥ 3, x ≤ 1` and family z to `x ≥ 3, y ≤ 1`, apart from the fingers. These three
wedges are disjoint, and each is carried to itself by its own slide. So no travel can bring two
plates together except where a finger of one meets the studs of the other.

What is proved, for every number of stops `n`, plates `m`, wall thickness `g` and all tables:
* `fits_iff`: at their stops the parts are disjoint exactly when no table forbids the position.
* `slides_iff`: single slides by one cube are the moves of the puzzle, with the same count.
* `walk_iff`: groups of plates sliding in any directions reach nothing more. `Walk` and `Clear` are
  the walk and the law of GridMotion.lean, so its theorems add continuous sliding and small gaps.
* `parts_whole`: the frame, every plate and every plate without fingers are connected.
* `bodies_slide` and `kit_fits`: every legal position can be put together by straight slides, when
  the fingers are pushed in last.
* `trio_locked` and `pocket_example`: with the fingers fixed to the plates this can be impossible.
  If every finger sits in a pocket, no slides change how the three plates lie to each other.
* `measures` and `edge`: everything stays in a cube with edge `2m(n+3) + 2n + 5 + g`.
* `triangle` puts the first five together.

Parts slide and never turn. What holds the fingers in the plates, friction and strength are not
treated.
-/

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

/-! ### The kit and the finished puzzle -/

theorem turn_shift (F : Axis) (S : Int → Int → Int → Prop) (t d : Int) (o : Cell) :
    turn F S (fun x => o x - shift F t d x) ↔
      S (o F - t) (o (next F) - d) (o (next (next F))) := by
  unfold turn
  simp only [shift_u, shift_v, shift_w, Int.sub_zero]

/-- The same law, said for one cube of space at a time. -/
theorem clear_iff {P : Type} {shape : P → Solid} {g : P → Cell} :
    Clear shape g ↔ ∀ p q, p ≠ q → ∀ o : Cell, shape p (fun x => o x - g p x) →
      shape q (fun x => o x - g q x) → False := by
  constructor
  · intro h p q ne o hp hq
    exact h p q _ _ ne hp hq fun x => by omega
  · intro h p q c d ne hp hq same
    have e : (fun x => g p x + c x - g p x) = c := funext fun x => by omega
    have e' : (fun x => g p x + c x - g q x) = d := funext fun x => by
      have := same x
      omega
    exact h p q ne (fun x => g p x + c x) (e.symm ▸ hp) (e'.symm ▸ hq)

theorem frame_walls (F : Axis) {o : Cell} (h : B.frame o) :
    B.wall (o F) (o (next F)) (o (next (next F))) ∨
      B.wall (o (next F)) (o (next (next F))) (o F) ∨
      B.wall (o (next (next F))) (o F) (o (next F)) := by
  obtain ⟨G, h⟩ := h
  rcases every F G with e | e | e <;> subst e
  · exact .inl h
  · exact .inr (.inl (by rw [turn, next_thrice] at h; exact h))
  · exact .inr (.inr (by rw [turn, next_thrice] at h; exact h))

theorem body_frame {F : Axis} {i : Fin B.m} {a : Int} (an : a < B.n) {o : Cell} (h : B.frame o)
    (h' : B.body F i (o F - a) (o (next F)) (o (next (next F)))) : False := by
  rcases frame_walls F h with h | h | h
  · exact body_wall an h' h
  · have := body_zone h'
    obtain ⟨_, _, _, _, _, _, _⟩ := h
    omega
  · have := body_zone h'
    obtain ⟨_, _, _, _, _, _, _⟩ := h
    obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
    have := band_low i
    have := band_high i
    omega

theorem bodies_meet {F G : Axis} {i j : Fin B.m} {a b : Int} {o : Cell}
    (h : B.body F i (o F - a) (o (next F)) (o (next (next F))))
    (h' : B.body G j (o G - b) (o (next G)) (o (next (next G)))) : F = G ∧ i = j := by
  rcases ring F G with e | e | e <;> subst e
  · exact ⟨rfl, Classical.byContradiction fun ne => body_body ne h h'⟩
  · rw [next_thrice] at h'
    exact (bodies_apart h h').elim
  · rw [next_thrice] at h
    exact (bodies_apart h' h).elim

/-- The parts without the loose fingers. -/
def Design.bare : Part B → Solid
  | .frame => B.frame
  | .plate F i => turn F (B.body F i)

/-- Bodies come in lengthwise. Each one is free all the way, wherever the others are. -/
theorem bodies_slide {a : Stops B} (top : ∀ F i, a F i < B.n) : Clear B.bare (seat a) := by
  rw [clear_iff]
  intro p q ne o hp hq
  cases p with
  | frame =>
    cases q with
    | frame => exact ne rfl
    | plate F i =>
      have hq := (turn_shift F (B.body F i) (a F i) 0 o).1 hq
      rw [Int.sub_zero] at hq
      have e : (fun x => o x - seat a (.frame : Part B) x) = o := funext fun x => Int.sub_zero _
      exact body_frame (top F i) (show B.frame o from e ▸ hp) hq
  | plate F i =>
    have hp := (turn_shift F (B.body F i) (a F i) 0 o).1 hp
    rw [Int.sub_zero] at hp
    cases q with
    | frame =>
      have e : (fun x => o x - seat a (.frame : Part B) x) = o := funext fun x => Int.sub_zero _
      exact body_frame (top F i) (show B.frame o from e ▸ hq) hp
    | plate G j =>
      have hq := (turn_shift G (B.body G j) (a G j) 0 o).1 hq
      rw [Int.sub_zero] at hq
      obtain ⟨rfl, rfl⟩ := bodies_meet hp hq
      exact ne rfl

/-- What a finger can meet, when its pull is not negative. -/
theorem finger_meets {F G : Axis} {i j k : Fin B.m} {a b d : Int} {o : Cell}
    (ha : 0 ≤ a) (an : a < B.n) (hb : 0 ≤ b) (bn : b < B.n) (hd : 0 ≤ d)
    (same : F = G → i = j → a = b)
    (h : B.finger i k (o F - a) (o (next F) - d) (o (next (next F))))
    (h' : B.body G j (o G - b) (o (next G)) (o (next (next G)))) :
    F = next G ∧ k = j ∧ d = 0 ∧ B.bad G j i b a := by
  rcases ring F G with e | e | e <;> subst e
  · exact (finger_own ha bn (same rfl) h h').elim
  · rw [next_thrice] at h'
    obtain ⟨_, _, _, h4⟩ := h
    have := (body_zone h').2.1
    have := band_low i
    omega
  · rw [next_thrice] at h
    obtain ⟨d0, e, bad⟩ := finger_body hb bn ha an hd h' h
    exact ⟨rfl, e, d0, bad⟩

theorem fingers_meet {F G : Axis} {i j k l : Fin B.m} {a b d d' : Int} {o : Cell}
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (same : F = G → i = j → a = b)
    (h : B.finger i k (o F - a) (o (next F) - d) (o (next (next F))))
    (h' : B.finger j l (o G - b) (o (next G) - d') (o (next (next G)))) :
    F = G ∧ i = j ∧ k = l := by
  rcases ring F G with e | e | e <;> subst e
  · obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
    obtain ⟨h1, _, _, h4⟩ := h
    obtain ⟨h1', _, _, h4'⟩ := h'
    have e : i = j := band_near (by omega) (by omega)
    have := same rfl e
    exact ⟨rfl, e, band_near (by omega) (by omega)⟩
  · rw [next_thrice] at h'
    obtain ⟨_, _, _, _⟩ := h
    obtain ⟨_, _, _, _⟩ := h'
    have := band_low i
    omega
  · rw [next_thrice] at h
    obtain ⟨_, _, _, _⟩ := h
    obtain ⟨_, _, _, _⟩ := h'
    have := band_low j
    omega

theorem finger_frame {F : Axis} {i k : Fin B.m} {a d : Int} (an : a < B.n) {o : Cell}
    (h : B.frame o) (h' : B.finger i k (o F - a) (o (next F) - d) (o (next (next F)))) : False := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have top := band_high i
  have low := band_low i
  have topk := band_high k
  obtain ⟨_, _, _, _⟩ := h'
  rcases frame_walls F h with ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _⟩ <;> omega

/-- **The kit fits.** All bodies are at their stops, and every finger is pulled out of its plate by
any distance from zero on. Nothing touches, as long as the fingers at forbidden places are out. -/
theorem kit_fits {a : Stops B} {d : Axis → Fin B.m → Fin B.m → Int} (r : InRange a)
    (pull : ∀ F i k, 0 ≤ d F i k)
    (out : ∀ F i j, B.bad F i j (a F i) (a (next F) j) → d (next F) j i ≠ 0) :
    Clear B.kit (lay a d) := by
  have still : ∀ o : Cell, (fun x => o x - lay a d (.frame : Piece B) x) = o := fun o =>
    funext fun x => Int.sub_zero _
  have fb : ∀ F i G j k (o : Cell),
      B.finger i k (o F - a F i) (o (next F) - d F i k) (o (next (next F))) →
      B.body G j (o G - a G j) (o (next G)) (o (next (next G))) → False := by
    intro F i G j k o h h'
    obtain ⟨e, e', z, bad⟩ := finger_meets (r F i).1 (r F i).2 (r G j).1 (r G j).2 (pull F i k)
      (fun e e' => by subst e e'; rfl) h h'
    subst e e'
    exact out _ _ _ bad z
  rw [clear_iff]
  intro p q ne o hp hq
  cases p with
  | frame =>
    have hp : B.frame o := still o ▸ hp
    cases q with
    | frame => exact ne rfl
    | body F i =>
      have hq := (turn_shift F (B.body F i) (a F i) 0 o).1 hq
      rw [Int.sub_zero] at hq
      exact body_frame (r F i).2 hp hq
    | finger F i k => exact finger_frame (r F i).2 hp ((turn_shift F (B.finger i k) (a F i) (d F i k) o).1 hq)
  | body F i =>
    have hp := (turn_shift F (B.body F i) (a F i) 0 o).1 hp
    rw [Int.sub_zero] at hp
    cases q with
    | frame => exact body_frame (r F i).2 (show B.frame o from still o ▸ hq) hp
    | body G j =>
      have hq := (turn_shift G (B.body G j) (a G j) 0 o).1 hq
      rw [Int.sub_zero] at hq
      obtain ⟨rfl, rfl⟩ := bodies_meet hp hq
      exact ne rfl
    | finger G j k => exact fb _ _ _ _ _ o ((turn_shift G (B.finger j k) (a G j) (d G j k) o).1 hq) hp
  | finger F i k =>
    have hp := (turn_shift F (B.finger i k) (a F i) (d F i k) o).1 hp
    cases q with
    | frame => exact finger_frame (r F i).2 (show B.frame o from still o ▸ hq) hp
    | body G j =>
      have hq := (turn_shift G (B.body G j) (a G j) 0 o).1 hq
      rw [Int.sub_zero] at hq
      exact fb _ _ _ _ _ o hp hq
    | finger G j l =>
      have hq := (turn_shift G (B.finger j l) (a G j) (d G j l) o).1 hq
      obtain ⟨rfl, rfl, rfl⟩ := fingers_meet (pull F i k) (pull G j l)
        (fun e e' => by subst e e'; rfl) hp hq
      exact ne rfl

/-- A closed place stops the finger. The stop `s` may lie one step outside the range. -/
theorem closed_hits {g : Part B → Cell} {F : Axis} {i j : Fin B.m} {s b : Int} (s0 : -1 ≤ s)
    (sn : s ≤ B.n) (b0 : 0 ≤ b) (bn : b < B.n) (c : B.Closed F i j s b)
    (h : g (.plate F i) = shift F s 0) (h' : g (.plate (next F) j) = shift (next F) b 0) :
    ¬ Clear B.solid g := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have := band_low i
  have := band_low j
  intro free
  refine (clear_iff.1 free) (.plate F i) (.plate (next F) j)
    (fun e => next_ne F (Part.plate.inj e).1.symm) (spot F (-2 - band j) (B.e + band i + b) 1) ?_ ?_
  · rw [h]
    refine (turn_shift F (B.plate F i) s 0 _).2 ?_
    rw [spot_u, spot_v, spot_w]
    exact .inl (.inr (.inr ⟨j, s, b, s0, sn, by omega, by omega, c, by omega, by omega, by omega,
      by omega⟩))
  · rw [h']
    refine (turn_shift (next F) (B.plate (next F) j) b 0 _).2 ?_
    rw [next_thrice, spot_u, spot_v, spot_w]
    exact .inr ⟨i, by omega, by omega, by omega, by omega⟩

/-- **The plates fit exactly when the tables allow it.** -/
theorem fits_iff {a : Stops B} (r : InRange a) : Clear B.solid (seat a) ↔ Allowed a := by
  constructor
  · intro free F i j bad
    exact closed_hits (by have := r F i; omega) (by have := r F i; omega) (r (next F) j).1
      (r (next F) j).2 (.inr (.inr (.inr (.inr bad)))) rfl rfl free
  · intro ok
    have kit := clear_iff.1 (kit_fits (d := fun _ _ _ => 0) r (fun _ _ _ => Int.le_refl 0)
      fun F i j bad => (ok F i j bad).elim)
    have pieces : ∀ F i (o : Cell), B.solid (.plate F i) (fun x => o x - seat a (.plate F i) x) →
        ∃ p, (p = .body F i ∨ ∃ k, p = .finger F i k) ∧
          B.kit p (fun x => o x - lay a (fun _ _ _ => 0) p x) := by
      intro F i o h
      rcases h with h | ⟨k, h⟩
      · exact ⟨.body F i, .inl rfl, h⟩
      · exact ⟨.finger F i k, .inr ⟨k, rfl⟩, h⟩
    rw [clear_iff]
    intro p q ne o hp hq
    cases p with
    | frame =>
      cases q with
      | frame => exact ne rfl
      | plate G j =>
        obtain ⟨q, kind, hq⟩ := pieces G j o hq
        refine kit .frame q ?_ o hp hq
        rcases kind with e | ⟨_, e⟩ <;> subst e <;> exact fun e => nomatch e
    | plate F i =>
      obtain ⟨p, kind, hp⟩ := pieces F i o hp
      cases q with
      | frame =>
        refine kit p .frame ?_ o hp hq
        rcases kind with e | ⟨_, e⟩ <;> subst e <;> exact fun e => nomatch e
      | plate G j =>
        obtain ⟨q, kind', hq⟩ := pieces G j o hq
        refine kit p q ?_ o hp hq
        intro e
        subst e
        rcases kind with e | ⟨_, e⟩ <;> subst e <;> rcases kind' with e | ⟨_, e⟩ <;> cases e <;>
          exact ne rfl

/-! ### Motion -/

/-- A whole step, as in GridMotion.lean. A group of parts in `M` slides by one cube along one axis,
and the other parts stand still. -/
def Step {P : Type} (M : P → Prop) (g h : P → Cell) : Prop :=
  ∃ (S : P → Prop) (x : Axis) (e : Int), (e = 1 ∨ e = -1) ∧ (∃ p, S p) ∧ (∀ p, S p → M p) ∧
    (∀ p, S p → h p x = g p x + e) ∧ ∀ p y, (S p → y ≠ x) → h p y = g p y

/-- A walk of whole steps. Nothing may touch before, between and after the steps. -/
inductive Walk {P : Type} (shape : P → Solid) (M : P → Prop) (g : P → Cell) :
    Nat → (P → Cell) → Prop
  | stay : Clear shape g → Walk shape M g 0 g
  | step {n h k} : Walk shape M g n h → Step M h k → Clear shape k → Walk shape M g (n + 1) k

/-- One part slides by one cube. -/
def Slide {P : Type} (M : P → Prop) (g h : P → Cell) : Prop :=
  ∃ (p : P) (x : Axis) (e : Int), (e = 1 ∨ e = -1) ∧ M p ∧ h p x = g p x + e ∧
    ∀ q y, (q = p → y ≠ x) → h q y = g q y

/-- A walk in which one part moves at a time. -/
inductive Slides {P : Type} (shape : P → Solid) (M : P → Prop) (g : P → Cell) :
    Nat → (P → Cell) → Prop
  | stay : Clear shape g → Slides shape M g 0 g
  | step {n h k} : Slides shape M g n h → Slide M h k → Clear shape k →
      Slides shape M g (n + 1) k

/-- The frame stands still. Every plate may move in any direction. -/
def Loose (p : Part B) : Prop := p ≠ .frame

/-- A legal position of the puzzle. -/
def Legal (a : Stops B) : Prop := InRange a ∧ Allowed a

/-- One plate goes to the next stop, forward or back. -/
def Move (a b : Stops B) : Prop :=
  ∃ F i, (b F i = a F i + 1 ∨ b F i = a F i + -1) ∧ ∀ G j, (G = F → j ≠ i) → b G j = a G j

/-- A play of the puzzle with pairwise tables. -/
inductive Play (a : Stops B) : Nat → Stops B → Prop
  | stay : Legal a → Play a 0 a
  | move {k b c} : Play a k b → Move b c → Legal c → Play a (k + 1) c

theorem shelf_plate {F : Axis} {i : Fin B.m} {u v w : Int} (h : B.shelf i u v w) :
    B.plate F i u v w := by
  rcases Classical.em (∃ k : Fin B.m, u = B.e + band k ∧ w = -2 - band i) with ⟨k, e⟩ | no
  · obtain ⟨_, _, _, _, _, _⟩ := h
    exact .inr ⟨k, e.1, by omega, by omega, e.2⟩
  · exact .inl (.inl ⟨h, fun k e => no ⟨k, e⟩⟩)

/-- The slit lets its plate slide along, but not to a side, up or down. -/
theorem slit_holds {g : Part B → Cell} {F : Axis} {i : Fin B.m} {a d l : Int} (a0 : 0 ≤ a)
    (an : a < B.n) (fix : g .frame = fun _ => 0) (hu : g (.plate F i) F = a)
    (hv : g (.plate F i) (next F) = d) (hw : g (.plate F i) (next (next F)) = l)
    (off : (d = 1 ∨ d = -1) ∧ l = 0 ∨ d = 0 ∧ (l = 1 ∨ l = -1)) : ¬ Clear B.solid g := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have low := band_low i
  have top := band_high i
  have key : ∀ v w : Int, B.shelf i (B.X - a) (v - d) (w - l) → B.wall B.X v w →
      ¬ Clear B.solid g := by
    intro v w hp hq free
    refine (clear_iff.1 free) (.plate F i) .frame (fun e => nomatch e) (spot F B.X v w) ?_ ?_
    · show B.plate F i (spot F B.X v w F - g (.plate F i) F)
        (spot F B.X v w (next F) - g (.plate F i) (next F))
        (spot F B.X v w (next (next F)) - g (.plate F i) (next (next F)))
      rw [hu, hv, hw, spot_u, spot_v, spot_w]
      exact shelf_plate hp
    · rw [fix]
      refine ⟨F, ?_⟩
      show B.wall (spot F B.X v w F - 0) (spot F B.X v w (next F) - 0)
        (spot F B.X v w (next (next F)) - 0)
      rw [spot_u, spot_v, spot_w, Int.sub_zero, Int.sub_zero, Int.sub_zero]
      exact hq
  have other : ∀ j : Fin B.m, j = i ∨ band i + B.W ≤ band j ∨ band j + B.W ≤ band i := fun j =>
    (Classical.em (j = i)).imp id fun ne => (band_apart ne).symm
  rcases off with ⟨e | e, e'⟩ | ⟨e', e | e⟩ <;> subst e e'
  · refine key (B.e + band i + B.n + 1) (-1 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> omega
  · refine key 2 (-1 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> omega
  · refine key 3 (0 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> try omega
    rcases other j with e | e
    · subst e; omega
    · omega
  · refine key 3 (-3 - band i) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j h => ?_⟩ <;> try omega
    rcases other j with e | e
    · subst e; omega
    · omega

open Classical in
/-- The stops after a group of plates of the family `F` has moved by `e`. -/
noncomputable def after (a : Stops B) (S : Part B → Prop) (F : Axis) (e : Int) : Stops B :=
  fun G i => if G = F ∧ S (.plate G i) then a G i + e else a G i

/-- Whatever group of plates slides by one cube in whatever direction, only plates of one family
move, each to its next stop, and the new position is legal again. -/
theorem step_seat {a : Stops B} (r : InRange a) {h : Part B → Cell} (st : Step Loose (seat a) h)
    (free : Clear B.solid h) : ∃ (F : Axis) (a' : Stops B), h = seat a' ∧ Legal a' ∧
      (∀ G, G ≠ F → a' G = a G) ∧
      ((∀ i, a' F i = a F i ∨ a' F i = a F i + 1) ∨ (∀ i, a' F i = a F i ∨ a' F i = a F i + -1)) := by
  obtain ⟨S, x, e, he, _, mov, go, rest⟩ := st
  have fix : h .frame = fun _ => 0 := funext fun y => rest .frame y fun s => (mov _ s rfl).elim
  have along : ∀ F i, S (.plate F i) → x = F := by
    intro F i s
    have hx := go _ s
    have hr := fun y (ne : y ≠ x) => rest (.plate F i) y fun _ => ne
    rcases every F x with c | c | c
    · exact c
    · subst c
      refine (slit_holds (F := F) (d := e) (l := 0) (r F i).1 (r F i).2 fix (i := i) ?_ ?_ ?_
        (.inl ⟨he, rfl⟩) free).elim
      · rw [hr F (next_ne F).symm]; exact shift_u _ _ _
      · rw [hx, show seat a (.plate F i) (next F) = 0 from shift_v _ _ _, Int.zero_add]
      · rw [hr _ (next_ne (next F))]; exact shift_w _ _ _
    · subst c
      refine (slit_holds (F := F) (d := 0) (l := e) (r F i).1 (r F i).2 fix (i := i) ?_ ?_ ?_
        (.inr ⟨rfl, he⟩) free).elim
      · rw [hr F (next_next_ne F).symm]; exact shift_u _ _ _
      · rw [hr _ (next_ne (next F)).symm]; exact shift_v _ _ _
      · rw [hx, show seat a (.plate F i) (next (next F)) = 0 from shift_w _ _ _, Int.zero_add]
  have same : h = seat (after a S x e) := by
    funext p y
    cases p with
    | frame => exact congrFun fix y
    | plate F i =>
      by_cases s : S (.plate F i)
      · have c := along F i s
        subst c
        have up : after a S x e x i = a x i + e := if_pos ⟨rfl, s⟩
        by_cases c : y = x
        · subst c
          rw [go _ s]
          show shift y (a y i) 0 y + e = shift y (after a S y e y i) 0 y
          rw [shift_u, shift_u, up]
        · rw [rest _ y fun _ => c]
          show shift x (a x i) 0 y = shift x (after a S x e x i) 0 y
          unfold shift
          rw [if_neg c, if_neg c]
      · rw [rest _ y fun s' => (s s').elim]
        have up : after a S x e F i = a F i := if_neg fun c => s c.2
        show shift F (a F i) 0 y = shift F (after a S x e F i) 0 y
        rw [up]
  have off : ∀ G, G ≠ x → after a S x e G = a G := fun G ne =>
    funext fun i => if_neg fun c => ne c.1
  have on : ∀ i, after a S x e x i = a x i ∨ after a S x e x i = a x i + e := fun i => by
    by_cases s : S (.plate x i)
    · exact .inr (if_pos ⟨rfl, s⟩)
    · exact .inl (if_neg fun c => s c.2)
  have range : InRange (after a S x e) := by
    intro F i
    by_cases c : F = x
    · subst c
      have := r F i
      have step := on i
      have partner : after a S F e (next F) i = a (next F) i := congrFun (off _ (next_ne F)) i
      refine Classical.byContradiction fun out => ?_
      refine closed_hits (s := after a S F e F i) (by omega) (by omega) (r (next F) i).1
        (r (next F) i).2 (i := i) (j := i) (F := F) (B := B) ?_ rfl ?_ (same ▸ free)
      · rcases (by omega : after a S F e F i < 0 ∨ 0 ≤ after a S F e F i) with l | l
        · exact .inl l
        · exact .inr (.inl (by omega))
      · show shift (next F) (after a S F e (next F) i) 0 = _
        rw [partner]
    · rw [off F c]
      exact r F i
  refine ⟨x, after a S x e, same, ⟨range, (fits_iff range).1 (same ▸ free)⟩, off, ?_⟩
  rcases he with c | c <;> subst c
  · exact .inl on
  · exact .inr on

theorem Play.finish {a b : Stops B} {k : Nat} (p : Play a k b) : Legal b := by
  cases p with
  | stay h => exact h
  | move _ _ h => exact h

theorem Play.trans {a b c : Stops B} {k l : Nat} (p : Play a k b) (q : Play b l c) :
    Play a (k + l) c := by
  induction q with
  | stay => exact p
  | move _ m h ih => exact .move ih m h

/-- Plates of one family that move together can also go one after the other. -/
theorem one_by_one {a b : Stops B} {F : Axis} {e : Int} (he : e = 1 ∨ e = -1) (ha : Legal a)
    (hb : Legal b) (off : ∀ G, G ≠ F → b G = a G) (on : ∀ i, b F i = a F i ∨ b F i = a F i + e) :
    ∃ k, Play a k b := by
  let mix : Nat → Stops B := fun t G i => if G = F ∧ i.val < t then b G i else a G i
  have mixed : ∀ t G i, mix t G i = a G i ∨ mix t G i = b G i := by
    intro t G i
    by_cases c : G = F ∧ i.val < t
    · exact .inr (if_pos c)
    · exact .inl (if_neg c)
  have far : ∀ t G, G ≠ F → mix t G = a G := fun t G ne => funext fun i => if_neg fun c => ne c.1
  have legal : ∀ t, Legal (mix t) := by
    intro t
    constructor
    · intro G i
      rcases mixed t G i with c | c <;> rw [c]
      · exact ha.1 G i
      · exact hb.1 G i
    · intro G i j
      by_cases c : G = F
      · subst c
        rw [far t _ (next_ne G)]
        rcases mixed t G i with c | c <;> rw [c]
        · exact ha.2 G i j
        · rw [← off _ (next_ne G)]
          exact hb.2 G i j
      · rw [far t G c]
        rcases mixed t (next G) j with d | d <;> rw [d]
        · exact ha.2 G i j
        · rw [← off G c]
          exact hb.2 G i j
  have step : ∀ t, ∃ k, Play a k (mix t) := by
    intro t
    induction t with
    | zero =>
      have : mix 0 = a := funext fun G => funext fun i => if_neg fun c => absurd c.2 (Nat.not_lt_zero _)
      exact ⟨0, by rw [this]; exact .stay ha⟩
    | succ t ih =>
      obtain ⟨k, p⟩ := ih
      by_cases same : mix (t + 1) = mix t
      · exact ⟨k, by rw [same]; exact p⟩
      · by_cases lt : t < B.m
        · refine ⟨k + 1, .move p ⟨F, ⟨t, lt⟩, ?_, ?_⟩ (legal _)⟩
          · have l : mix (t + 1) F ⟨t, lt⟩ = b F ⟨t, lt⟩ := if_pos ⟨rfl, Nat.lt_succ_self t⟩
            have l' : mix t F ⟨t, lt⟩ = a F ⟨t, lt⟩ := if_neg fun c => absurd c.2 (Nat.lt_irrefl t)
            rw [l, l']
            rcases on ⟨t, lt⟩ with c | c
            · refine (same (funext fun G => funext fun i => ?_)).elim
              by_cases d : G = F ∧ i.val = t
              · obtain ⟨d, d'⟩ := d
                subst d
                have : i = ⟨t, lt⟩ := Fin.ext d'
                subst this
                rw [l, l', c]
              · show (if _ then _ else _) = (if _ then _ else _)
                by_cases q : G = F ∧ i.val < t
                · rw [if_pos ⟨q.1, by omega⟩, if_pos q]
                · rw [if_neg (fun w => q ⟨w.1, by have := w.2; have : i.val ≠ t := fun z => d ⟨w.1, z⟩; omega⟩),
                    if_neg q]
            · rcases he with z | z <;> subst z
              · exact .inl c
              · exact .inr c
          · intro G j ne
            show (if _ then _ else _) = (if _ then _ else _)
            by_cases q : G = F ∧ j.val < t
            · rw [if_pos ⟨q.1, by omega⟩, if_pos q]
            · rw [if_neg (fun w => q ⟨w.1, by
                have := w.2
                have : j.val ≠ t := fun z => ne w.1 (Fin.ext z)
                omega⟩), if_neg q]
        · refine (same (funext fun G => funext fun i => ?_)).elim
          show (if _ then _ else _) = (if _ then _ else _)
          have := i.isLt
          by_cases q : G = F ∧ i.val < t
          · rw [if_pos ⟨q.1, by omega⟩, if_pos q]
          · rw [if_neg (fun w => q ⟨w.1, by omega⟩), if_neg q]
  obtain ⟨k, p⟩ := step B.m
  have : mix B.m = b := funext fun G => by
    by_cases c : G = F
    · subst c
      exact funext fun i => if_pos ⟨rfl, i.isLt⟩
    · rw [far _ G c, off G c]
  exact ⟨k, this ▸ p⟩

theorem seat_inj {a b : Stops B} (h : seat a = seat b) : a = b := by
  funext F i
  have := congrFun (congrFun h (.plate F i)) F
  simpa only [seat, shift_u] using this

theorem move_slide {a b : Stops B} (m : Move a b) : Slide Loose (seat a) (seat b) := by
  obtain ⟨F, i, st, rest⟩ := m
  have other : ∀ q y, (q = .plate F i → y ≠ F) → seat b q y = seat a q y := by
    intro q y ne
    cases q with
    | frame => rfl
    | plate G j =>
      by_cases c : G = F ∧ j = i
      · obtain ⟨rfl, rfl⟩ := c
        have ne := ne rfl
        show shift _ _ 0 y = shift _ _ 0 y
        unfold shift
        rw [if_neg ne, if_neg ne]
      · show shift G (b G j) 0 y = shift G (a G j) 0 y
        rw [rest G j fun e e' => c ⟨e, e'⟩]
  refine ⟨.plate F i, F, b F i - a F i, by omega, (fun e => nomatch e), ?_, other⟩
  show shift F (b F i) 0 F = shift F (a F i) 0 F + _
  rw [shift_u, shift_u]
  omega

theorem slide_step {P : Type} {M : P → Prop} {g h : P → Cell} (s : Slide M g h) : Step M g h := by
  obtain ⟨p, x, e, he, hp, go, rest⟩ := s
  exact ⟨(· = p), x, e, he, ⟨p, rfl⟩, fun q c => c ▸ hp, fun q c => c ▸ go, rest⟩

theorem slide_move {a b : Stops B} (s : Slide Loose (seat a) (seat b)) : Move a b := by
  obtain ⟨p, x, e, he, hp, go, rest⟩ := s
  cases p with
  | frame => exact (hp rfl).elim
  | plate F i =>
    have c : x = F := Classical.byContradiction fun c => by
      have : shift F (b F i) 0 x = shift F (a F i) 0 x + e := go
      unfold shift at this
      rw [if_neg c, if_neg c] at this
      split at this <;> omega
    subst c
    have up : b x i = a x i + e := by
      have : shift x (b x i) 0 x = shift x (a x i) 0 x + e := go
      rwa [shift_u, shift_u] at this
    refine ⟨x, i, by omega, fun G j ne => ?_⟩
    have := rest (.plate G j) G fun c => by
      obtain ⟨e, e'⟩ := Part.plate.inj c
      exact (ne e e').elim
    simpa only [seat, shift_u] using this

/-- **Slides are moves.** From a legal position the parts reach an arrangement by exactly `k`
slides of one part by one cube exactly when it is a legal position that the puzzle reaches with
exactly `k` moves. -/
theorem slides_iff {a : Stops B} (ok : Legal a) {k : Nat} {h : Part B → Cell} :
    Slides B.solid Loose (seat a) k h ↔ ∃ b, h = seat b ∧ Play a k b := by
  constructor
  · intro w
    induction w with
    | stay => exact ⟨a, rfl, .stay ok⟩
    | step _ s c ih =>
      obtain ⟨b, rfl, p⟩ := ih
      obtain ⟨_, a', rfl, legal, _, _⟩ := step_seat p.finish.1 (slide_step s) c
      exact ⟨a', rfl, .move p (slide_move s) legal⟩
  · rintro ⟨b, rfl, p⟩
    induction p with
    | stay h => exact .stay ((fits_iff h.1).2 h.2)
    | move _ m h ih => exact .step ih (move_slide m) ((fits_iff h.1).2 h.2)

/-- **Groups gain nothing.** Any plates may slide together in any direction. They reach exactly the
legal positions that the puzzle reaches. By `glide_iff_whole` of GridMotion.lean the same holds for
continuous sliding of all plates at once. -/
theorem walk_iff {a : Stops B} (ok : Legal a) {h : Part B → Cell} :
    (∃ k, Walk B.solid Loose (seat a) k h) ↔ ∃ b k, h = seat b ∧ Play a k b := by
  constructor
  · rintro ⟨k, w⟩
    induction w with
    | stay => exact ⟨a, 0, rfl, .stay ok⟩
    | step _ s c ih =>
      obtain ⟨b, k, rfl, p⟩ := ih
      obtain ⟨F, a', rfl, legal, off, on⟩ := step_seat p.finish.1 s c
      obtain ⟨l, q⟩ : ∃ l, Play b l a' := by
        rcases on with on | on
        · exact one_by_one (.inl rfl) p.finish legal off on
        · exact one_by_one (.inr rfl) p.finish legal off on
      exact ⟨a', k + l, rfl, p.trans q⟩
  · rintro ⟨b, k, rfl, p⟩
    refine ⟨k, ?_⟩
    have s := (slides_iff ok).2 ⟨b, rfl, p⟩
    clear p
    generalize seat b = h at s
    induction s with
    | stay c => exact .stay c
    | step _ s c ih => exact .step ih (slide_step s) c

/-! ### Every part is one piece -/

/-- Two cubes that share a face. -/
def Near (b c : Cell) : Prop := ∃ x, (c x = b x + 1 ∨ c x = b x - 1) ∧ ∀ y, y ≠ x → c y = b y

/-- A way from cube to cube inside a solid. -/
inductive Way (S : Solid) (a : Cell) : Cell → Prop
  | stay : S a → Way S a a
  | step {b c} : Way S a b → Near b c → S c → Way S a c

/-- The solid is one connected piece. -/
def Whole (S : Solid) : Prop := (∃ a, S a) ∧ ∀ a b, S a → S b → Way S a b

theorem Way.start {S : Solid} {a b : Cell} (w : Way S a b) : S a := by
  induction w with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Way.trans {S : Solid} {a b c : Cell} (v : Way S a b) (w : Way S b c) : Way S a c := by
  induction w with
  | stay => exact v
  | step _ n h ih => exact .step ih n h

theorem near_symm {b c : Cell} (h : Near b c) : Near c b := by
  obtain ⟨x, e, rest⟩ := h
  exact ⟨x, by omega, fun y ne => (rest y ne).symm⟩

theorem Way.symm {S : Solid} {a b : Cell} (w : Way S a b) : Way S b a := by
  induction w with
  | stay h => exact .stay h
  | step v n h ih => exact (Way.step (.stay h) (near_symm n) (by
      cases v with
      | stay h => exact h
      | step _ _ h => exact h)).trans ih

theorem whole_of {S : Solid} (c : Cell) (hc : S c) (h : ∀ a, S a → Way S a c) : Whole S :=
  ⟨⟨c, hc⟩, fun a b ha hb => (h a ha).trans (h b hb).symm⟩

/-- The cube with its number on the axis `x` changed to `t`. -/
def put (c : Cell) (x : Axis) (t : Int) : Cell := fun y => if y = x then t else c y

theorem put_same (c : Cell) (x : Axis) (t : Int) : put c x t x = t := if_pos rfl

theorem put_other (c : Cell) {x y : Axis} (t : Int) (h : y ≠ x) : put c x t y = c y := if_neg h

/-- A straight way. -/
theorem run {S : Solid} (c : Cell) (x : Axis) (t : Int)
    (h : ∀ s, (c x ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ c x) → S (put c x s)) : Way S c (put c x t) := by
  have self : put c x (c x) = c := funext fun y => by
    by_cases e : y = x
    · subst e; exact put_same _ _ _
    · exact put_other _ _ e
  have up : ∀ k : Nat, ∀ s, (s = c x + k ∨ s = c x - k) →
      (∀ r, (c x ≤ r ∧ r ≤ s) ∨ (s ≤ r ∧ r ≤ c x) → S (put c x r)) → Way S c (put c x s) := by
    intro k
    induction k with
    | zero =>
      intro s e h
      have e : s = c x := by omega
      subst e
      have := h _ (.inl ⟨Int.le_refl _, Int.le_refl _⟩)
      rw [self] at this ⊢
      exact .stay this
    | succ k ih =>
      intro s e h
      rcases e with e | e
      · refine .step (ih (s - 1) (.inl (by omega)) fun r q => h r (by omega)) ⟨x, .inl ?_, ?_⟩
          (h s (by omega))
        · rw [put_same, put_same]; omega
        · intro y ne; rw [put_other _ _ ne, put_other _ _ ne]
      · refine .step (ih (s + 1) (.inr (by omega)) fun r q => h r (by omega)) ⟨x, .inr ?_, ?_⟩
          (h s (by omega))
        · rw [put_same, put_same]; omega
        · intro y ne; rw [put_other _ _ ne, put_other _ _ ne]
  exact up (t - c x).natAbs t (by omega) h

theorem turn_u (F : Axis) (S : Int → Int → Int → Prop) (c : Cell) (t : Int) :
    turn F S (put c F t) ↔ S t (c (next F)) (c (next (next F))) := by
  unfold turn
  rw [put_same, put_other _ _ (next_ne F), put_other _ _ (next_next_ne F)]

theorem turn_v (F : Axis) (S : Int → Int → Int → Prop) (c : Cell) (t : Int) :
    turn F S (put c (next F) t) ↔ S (c F) t (c (next (next F))) := by
  unfold turn
  rw [put_same, put_other _ _ (next_ne F).symm, put_other _ _ (next_ne (next F))]

theorem turn_w (F : Axis) (S : Int → Int → Int → Prop) (c : Cell) (t : Int) :
    turn F S (put c (next (next F)) t) ↔ S (c F) (c (next F)) t := by
  unfold turn
  rw [put_same, put_other _ _ (next_next_ne F).symm, put_other _ _ (next_ne (next F)).symm]

theorem put_three (F : Axis) (c : Cell) (u v w : Int) :
    put (put (put c (next (next F)) w) F u) (next F) v = spot F u v w := by
  funext x
  rcases every F x with e | e | e <;> subst e
  · rw [put_other _ _ (next_ne _).symm, put_same, spot_u]
  · rw [put_same, spot_v]
  · rw [put_other _ _ (next_ne _), put_other _ _ (next_next_ne _), put_same, spot_w]

/-- From every cube of a body there is a way to one cube on its keel. -/
theorem body_way (F : Axis) (i : Fin B.m) (c : Cell) (h : turn F (B.body F i) c) :
    Way (turn F (B.body F i)) c (spot F 0 (B.e + band i) (-1 - band i)) := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have low := band_low i
  have top := band_high i
  have one : ∀ s, (c (next (next F)) ≤ s ∧ s ≤ -1 - band i) ∨
      (-1 - band i ≤ s ∧ s ≤ c (next (next F))) →
      turn F (B.body F i) (put c (next (next F)) s) := by
    intro s hs
    refine (turn_w _ _ _ _).2 ?_
    rcases h with ⟨⟨_, _, _, _, _, _⟩, free⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨j, s', t, _, _, _, _, hc, _, _, _, _⟩
    · by_cases e : s = c (next (next F))
      · rw [e]
        exact .inl ⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption⟩, free⟩
      · exact .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          fun k => by omega⟩
    · exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
    · by_cases e : 0 ≤ s
      · exact .inr (.inr ⟨j, s', t, by omega, by omega, by omega, by omega, hc, by omega, by omega,
          by omega, by omega⟩)
      · have := band_low j
        have := band_high j
        exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  have facts : -B.D ≤ c F ∧ c F < B.T ∧ 3 ≤ c (next F) ∧ c (next F) ≤ B.e + band i + B.n := by
    rcases h with ⟨⟨_, _, _, _, _, _⟩, _⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨j, _, _, _, _, _, _, _, _, _, _, _⟩
    · omega
    · omega
    · have := band_low j
      have := band_high j
      omega
  have shelf : ∀ u v, -B.D ≤ u → u < B.T → 3 ≤ v → v ≤ B.e + band i + B.n →
      B.body F i u v (-1 - band i) := fun u v _ _ _ _ =>
    .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, fun k => by omega⟩
  refine ((run c _ _ one).trans (run _ F 0 fun s hs => ?_)).trans ?_
  · rw [put_other _ _ (next_next_ne F).symm] at hs
    refine (turn_u _ _ _ _).2 ?_
    rw [put_same, put_other _ _ (next_ne (next F)).symm]
    exact shelf _ _ (by omega) (by omega) (by omega) (by omega)
  · rw [← put_three F c]
    refine run _ (next F) _ fun s hs => ?_
    rw [put_other _ _ (next_ne F), put_other _ _ (next_ne (next F)).symm] at hs
    refine (turn_v _ _ _ _).2 ?_
    rw [put_same, put_other _ _ (next_next_ne F), put_same]
    exact shelf _ _ (by omega) (by omega) (by omega) (by omega)

theorem keel (F : Axis) (i : Fin B.m) :
    turn F (B.body F i) (spot F 0 (B.e + band i) (-1 - band i)) := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have low := band_low i
  have top := band_high i
  unfold turn
  rw [spot_u, spot_v, spot_w]
  exact .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, fun k => by omega⟩

theorem Way.mono {S S' : Solid} (h : ∀ c, S c → S' c) {a b : Cell} (w : Way S a b) :
    Way S' a b := by
  induction w with
  | stay c => exact .stay (h _ c)
  | step _ n c ih => exact .step ih n (h _ c)

theorem frame_whole : Whole B.frame := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have pos : 0 ≤ B.R := Int.mul_nonneg (by omega) (by omega)
  have corner : ∀ F, spot F B.X B.X B.X = fun _ => B.X := fun F => funext fun x => by
    unfold spot
    split
    · rfl
    · split <;> rfl
  have root : B.wall B.X B.X B.X := ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    fun i h => by
      have := band_high i
      omega⟩
  refine whole_of (fun _ => B.X) ⟨.x, root⟩ ?_
  · intro c ⟨F, h⟩
    refine Way.mono (S := turn F B.wall) (fun c h => ⟨F, h⟩) ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, free⟩ := h
    have high : ∀ u w, B.X ≤ u → u < B.T → -B.D ≤ w → w < B.T → B.wall u B.X w :=
      fun u w _ _ _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => by
        have := band_high i
        omega⟩
    by_cases low : c (next F) = 2
    · -- below the slits: first up to the corner height, then across
      rw [← corner F, ← put_three F c]
      have one : Way (turn F B.wall) c (put c (next (next F)) B.X) := by
        refine run c _ _ fun s hs => (turn_w _ _ _ _).2 ?_
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => by omega⟩
      have tall : ∀ u v, B.X ≤ u → u < B.T → 2 ≤ v → v < B.T → B.wall u v B.X :=
        fun u v _ _ _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => by
          have := band_low i
          omega⟩
      refine (one.trans (run _ F B.X fun s hs => ?_)).trans ?_
      · rw [put_other _ _ (next_next_ne F).symm] at hs
        refine (turn_u _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_ne (next F)).symm]
        exact tall _ _ (by omega) (by omega) (by omega) (by omega)
      · refine run _ (next F) _ fun s hs => ?_
        rw [put_other _ _ (next_ne F), put_other _ _ (next_ne (next F)).symm] at hs
        refine (turn_v _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_next_ne F), put_same]
        exact tall _ _ (by omega) (by omega) (by omega) (by omega)
    · -- beside the slits: first out along the rows, or between two rows
      have one : Way (turn F B.wall) c (put c (next F) B.X) := by
        refine run c _ _ fun s hs => (turn_v _ _ _ _).2 ?_
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun i h => ?_⟩
        have := band_high i
        have := free i
        omega
      have shape : put (put (put c (next F) B.X) (next (next F)) B.X) F B.X = fun _ => B.X := by
        funext x
        rcases every F x with e | e | e <;> subst e
        · exact put_same _ _ _
        · rw [put_other _ _ (next_ne _), put_other _ _ (next_ne _).symm, put_same]
        · rw [put_other _ _ (next_next_ne _), put_same]
      refine (one.trans (run _ (next (next F)) B.X fun s hs => ?_)).trans ?_
      · rw [put_other _ _ (next_ne (next F))] at hs
        refine (turn_w _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_ne F).symm]
        exact high _ _ (by omega) (by omega) (by omega) (by omega)
      · have last := run (S := turn F B.wall)
          (put (put c (next F) B.X) (next (next F)) B.X) F B.X fun s hs => by
            rw [put_other _ _ (next_next_ne F).symm, put_other _ _ (next_ne F).symm] at hs
            refine (turn_u _ _ _ _).2 ?_
            rw [put_same, put_other _ _ (next_ne (next F)).symm, put_same]
            exact high _ _ (by omega) (by omega) (by omega) (by omega)
        rwa [shape] at last

/-- **The frame, every plate and every plate without fingers are one piece each.** -/
theorem parts_whole : (∀ p, Whole (B.solid p)) ∧ ∀ p, Whole (B.bare p) := by
  have bare : ∀ F i, Whole (turn F (B.body F i)) := fun F i =>
    whole_of _ (keel F i) (body_way F i)
  refine ⟨fun p => ?_, fun p => ?_⟩
  · cases p with
    | frame => exact frame_whole
    | plate F i =>
      refine whole_of (S := turn F (B.plate F i)) _ (.inl (keel F i)) fun c h => ?_
      have sub : ∀ c, turn F (B.body F i) c → turn F (B.plate F i) c := fun c h => .inl h
      rcases h with h | ⟨k, h⟩
      · exact (body_way F i c h).mono sub
      · obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
        have low := band_low i
        have top := band_high k
        have lowk := band_low k
        obtain ⟨h1, h2, h3, h4⟩ := h
        have one : Way (turn F (B.plate F i)) c (put c (next F) (B.e + band i)) :=
          run c _ _ fun s hs => (turn_v _ _ _ _).2 (.inr ⟨k, h1, by omega, by omega, h4⟩)
        have keel' : turn F (B.body F i)
            (put (put c (next F) (B.e + band i)) (next (next F)) (-1 - band i)) := by
          refine (turn_w _ _ _ _).2 ?_
          rw [put_same, put_other _ _ (next_ne F).symm]
          exact .inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            fun k => by omega⟩
        refine (one.trans (run _ (next (next F)) (-1 - band i) fun s hs => ?_)).trans
          ((body_way F i _ keel').mono sub)
        rw [put_other _ _ (next_ne (next F))] at hs
        refine (turn_w _ _ _ _).2 ?_
        rw [put_same, put_other _ _ (next_ne F).symm]
        by_cases e : s = -2 - band i
        · exact .inr ⟨k, h1, by omega, by omega, e⟩
        · exact .inl (.inl ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
            fun k => by omega⟩)
  · cases p with
    | frame => exact frame_whole
    | plate F i => exact bare F i

/-! ### Plates in one piece lock each other -/

/-- One plate of every family, without the frame. -/
def Design.trio (pick : Axis → Fin B.m) : Axis → Solid := fun F => turn F (B.plate F (pick F))

/-- The finger of every plate sits in a pocket: the four places around it are closed. -/
def Pocket (pick : Axis → Fin B.m) (a : Axis → Int) : Prop :=
  ∀ F, ∀ e, e = 1 ∨ e = -1 →
    B.Closed F (pick F) (pick (next F)) (a F + e) (a (next F)) ∧
    B.Closed F (pick F) (pick (next F)) (a F) (a (next F) + e)

/-- A step along one of the two directions of a field, between two plates in a pocket. -/
theorem pocket_hits {pick : Axis → Fin B.m} {a : Axis → Int} (ra : ∀ F, 0 ≤ a F ∧ a F < B.n)
    (pocket : Pocket pick a) {g : Axis → Cell} {F : Axis} {v : Cell} {p q : Int}
    (step : (p = 1 ∨ p = -1) ∧ q = 0 ∨ p = 0 ∧ (q = 1 ∨ q = -1))
    (h : ∀ y, g F y = shift F (a F + p) q y + v y)
    (h' : ∀ y, g (next F) y = shift (next F) (a (next F)) 0 y + v y) : ¬ Clear (B.trio pick) g := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have l1 := band_low (pick F)
  have l2 := band_low (pick (next F))
  have r1 := ra F
  have r2 := ra (next F)
  intro free
  have hu := h F
  have hv := h (next F)
  have hw := h (next (next F))
  have hu' := h' F
  have hv' := h' (next F)
  have hw' := h' (next (next F))
  rw [shift_u] at hu hv'
  rw [shift_v] at hv hw'
  rw [shift_w] at hw
  have z := shift_w (next F) (a (next F)) 0
  rw [next_thrice] at z
  rw [z] at hu'
  refine free F (next F) (spot F (-2 - band (pick (next F)) - a F - p)
    (B.e + band (pick F) + a (next F) - q) 1)
    (spot F (-2 - band (pick (next F))) (B.e + band (pick F)) 1) (next_ne F).symm ?_ ?_ ?_
  · show B.plate F (pick F) _ _ _
    rw [spot_u, spot_v, spot_w]
    refine .inl (.inr (.inr ⟨pick (next F), a F + p, a (next F) - q, by omega, by omega, by omega,
      by omega, ?_, by omega, by omega, by omega, by omega⟩))
    rcases step with ⟨e, e'⟩ | ⟨e', e⟩
    · subst e'
      rw [Int.sub_zero]
      exact (pocket F p e).1
    · subst e'
      rw [Int.add_zero, Int.sub_eq_add_neg]
      exact (pocket F (-q) (by omega)).2
  · show B.plate (next F) (pick (next F)) _ _ _
    rw [next_thrice, spot_u, spot_v, spot_w]
    exact .inr ⟨pick F, by omega, by omega, by omega, by omega⟩
  · intro y
    rcases every F y with e | e | e <;> subst e
    · rw [spot_u, spot_u]; omega
    · rw [spot_v, spot_v]; omega
    · rw [spot_w, spot_w]; omega

/-- **Plates in one piece cannot be put together around pockets.** Take one finished plate of each
family, without any frame, and let every finger sit in a pocket. Then no slides, of one plate or of
two at once, ever change how the three plates lie to each other. All three can only move as one. -/
theorem trio_locked {pick : Axis → Fin B.m} {a : Axis → Int} (ra : ∀ F, 0 ≤ a F ∧ a F < B.n)
    (pocket : Pocket pick a) {k : Nat} {g : Axis → Cell}
    (w : Walk (B.trio pick) (fun _ => True) (fun F => shift F (a F) 0) k g) :
    ∃ v : Cell, ∀ F y, g F y = shift F (a F) 0 y + v y := by
  induction w with
  | stay => exact ⟨fun _ => 0, fun F y => (Int.add_zero _).symm⟩
  | @step n g h _ st free ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨S, x, e, he, _, _, go, rest⟩ := st
    have decide : ∀ F, Decidable (S F) := fun F => Classical.propDecidable _
    have moves : ∀ F y, h F y = g F y + if y = x then (if S F then e else 0) else 0 := by
      intro F y
      by_cases c : y = x
      · subst c
        rw [if_pos rfl]
        by_cases s : S F
        · rw [if_pos s]; exact go F s
        · rw [if_neg s, Int.add_zero]; exact rest F y fun s' => (s s').elim
      · rw [if_neg c, Int.add_zero]
        exact rest F y fun _ => c
    -- two neighbours in the ring cannot part along the two directions of their field
    have pair : ∀ F, x = F ∨ x = next F → (S F ↔ S (next F)) := by
      intro F hx
      refine Classical.byContradiction fun no => ?_
      -- the shift of the second plate becomes the common one
      let t : Int := if S (next F) then e else 0
      let d : Int := (if S F then e else 0) - t
      have hd : d = 1 ∨ d = -1 := by
        show (if S F then e else 0) - (if S (next F) then e else 0) = 1 ∨
          (if S F then e else 0) - (if S (next F) then e else 0) = -1
        by_cases s : S F <;> by_cases s' : S (next F)
        · exact (no ⟨fun _ => s', fun _ => s⟩).elim
        · rw [if_pos s, if_neg s']; omega
        · rw [if_neg s, if_pos s']; omega
        · exact (no ⟨fun c => (s c).elim, fun c => (s' c).elim⟩).elim
      have both : ∀ y, h (next F) y = shift (next F) (a (next F)) 0 y +
          (v y + if y = x then t else 0) := by
        intro y
        rw [moves, hv]
        show _ + _ + (if y = x then t else 0) = _
        omega
      have first : ∀ y, h F y = shift F (a F) 0 y + (if y = x then d else 0) +
          (v y + if y = x then t else 0) := by
        intro y
        rw [moves, hv]
        by_cases c : y = x
        · rw [if_pos c, if_pos c, if_pos c]
          show _ = _ + ((if S F then e else 0) - t) + _
          omega
        · rw [if_neg c, if_neg c, if_neg c]
          omega
      rcases hx with c | c
      · refine pocket_hits (F := F) (p := d) (q := 0) (v := fun y => v y + if y = x then t else 0)
          ra pocket (.inl ⟨hd, rfl⟩) (fun y => ?_) both free
        rw [first]
        congr 1
        rcases every F y with q | q | q <;> subst q
        · rw [shift_u, shift_u, if_pos c.symm]
        · rw [shift_v, shift_v, if_neg (c ▸ next_ne F), Int.add_zero]
        · rw [shift_w, shift_w, if_neg (c ▸ next_next_ne F), Int.add_zero]
      · refine pocket_hits (F := F) (p := 0) (q := d) (v := fun y => v y + if y = x then t else 0)
          ra pocket (.inr ⟨rfl, hd⟩) (fun y => ?_) both free
        rw [first]
        congr 1
        rcases every F y with q | q | q <;> subst q
        · rw [shift_u, shift_u, if_neg (c ▸ (next_ne _).symm)]
        · rw [shift_v, shift_v, if_pos c.symm, Int.zero_add]
        · rw [shift_w, shift_w, if_neg (c ▸ next_ne (next F)), Int.add_zero]
    have all : ∀ F, S F ↔ S x := by
      intro F
      have one := pair x (.inl rfl)
      have two := pair (next (next x)) (.inr (next_thrice x).symm)
      rw [next_thrice] at two
      rcases every x F with c | c | c <;> subst c
      · exact Iff.rfl
      · exact one.symm
      · exact two
    refine ⟨fun y => v y + if y = x then (if S x then e else 0) else 0, fun F y => ?_⟩
    rw [moves, hv]
    have : (if S F then e else 0) = (if S x then e else 0) := by
      by_cases s : S x
      · rw [if_pos s, if_pos ((all F).2 s)]
      · rw [if_neg s, if_neg fun c => s ((all F).1 c)]
    rw [this]
    show _ = _ + (v y + if y = x then (if S x then e else 0) else 0)
    omega

/-- Such pockets exist. Let every table allow only the two stops `0` and `0`. Then the finished
plates fit at the stops `0`, and no slides can bring them there or take them apart. -/
theorem pocket_example (B : Design) (stops : 0 < B.n) (i : Fin B.m)
    (only : ∀ F i j s t, B.bad F i j s t ↔ ¬ (s = 0 ∧ t = 0)) :
    Clear (B.trio fun _ => i) (fun F => shift F 0 0) ∧
    ∀ k g, Walk (B.trio fun _ => i) (fun _ => True) (fun F => shift F 0 0) k g →
      ∃ v : Cell, ∀ F y, g F y = shift F 0 0 y + v y := by
  constructor
  · have r : InRange (B := B) fun _ _ => 0 := fun F i => ⟨Int.le_refl 0, Int.ofNat_lt.2 stops⟩
    have fit := (fits_iff r).2 fun F i j c => (only _ _ _ _ _).1 c ⟨rfl, rfl⟩
    intro F G c d ne hc hd
    exact fit (.plate F i) (.plate G i) c d (fun e => ne (Part.plate.inj e).1) hc hd
  · intro k g w
    refine trio_locked (a := fun _ => 0) (fun _ => ⟨Int.le_refl 0, Int.ofNat_lt.2 stops⟩) (fun F e he => ?_) w
    exact ⟨.inr (.inr (.inr (.inr ((only _ _ _ _ _).2 fun c => by
        have : (0 : Int) + e = 0 := c.1
        omega)))),
      .inr (.inr (.inr (.inr ((only _ _ _ _ _).2 fun c => by
        have : (0 : Int) + e = 0 := c.2
        omega))))⟩

/-! ### Size and summary -/

/-- All parts stay in a cube with edge `D + T + n - 1`, which is `2m(n+3) + 2n + 5 + g`. -/
theorem measures (stops : 0 < B.n) {a : Stops B} (r : InRange a) (p : Part B) (c : Cell)
    (h : B.solid p c) (x : Axis) :
    -B.D ≤ seat a p x + c x ∧ seat a p x + c x < B.T + B.n - 1 := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have pos : 0 ≤ B.R := Int.mul_nonneg (by omega) (by omega)
  cases p with
  | frame =>
    obtain ⟨F, h⟩ := h
    obtain ⟨_, _, _, _, _, _, _⟩ := h
    have stay : seat a (.frame : Part B) x = 0 := rfl
    rw [stay]
    rcases every F x with e | e | e <;> subst e <;> omega
  | plate F i =>
    have low := band_low i
    have top := band_high i
    have := r F i
    have all : -B.D ≤ c F ∧ c F < B.T ∧ 0 ≤ c (next F) ∧ c (next F) < B.T ∧
        -B.D ≤ c (next (next F)) ∧ c (next (next F)) < B.T := by
      rcases h with (⟨⟨_, _, _, _, _, _⟩, _⟩ | ⟨_, _, _, _, _, _⟩ |
        ⟨j, _, _, _, _, _, _, _, _, _, _, _⟩) | ⟨k, _, _, _, _⟩
      · omega
      · omega
      · have := band_low j
        have := band_high j
        omega
      · have := band_low k
        have := band_high k
        omega
    have su : seat a (.plate F i) F = a F i := shift_u _ _ _
    have sv : seat a (.plate F i) (next F) = 0 := shift_v _ _ _
    have sw : seat a (.plate F i) (next (next F)) = 0 := shift_w _ _ _
    rcases every F x with e | e | e <;> subst e
    · rw [su]; omega
    · rw [sv]; omega
    · rw [sw]; omega

theorem edge (B : Design) :
    B.D + B.T + B.n - 1 = 2 * (B.m * (B.n + 3)) + 2 * B.n + 5 + B.g := by
  obtain ⟨hW, he, hX, hT, hD, hg⟩ := sizes B
  have : B.R = B.m * (B.n + 3) := rfl
  omega

/-- **Three crossing families lock in a closed triangle, for every choice of tables.** There are
`n` stops, `m` plates in each of three families and walls of any thickness `g`. Every two plates of
different families have their own table of forbidden pairs of stops.

1. At their stops the parts are disjoint exactly when no table forbids the position.
2. Single slides by one cube match the moves of the puzzle, and their numbers agree.
3. Sliding any groups of plates in any directions reaches nothing more.
4. The frame and every plate are one piece each, also before the fingers are put in.
5. Every legal position can be put together. First the plates without fingers come in lengthwise
   from any distance. Then the fingers are pushed in from any distance. Nothing touches. -/
theorem triangle (n m g : Nat) (thick : 0 < g)
    (bad : Axis → Fin m → Fin m → Int → Int → Prop) :
    let B : Design := ⟨n, m, g, thick, bad⟩
    (∀ a : Stops B, InRange a → (Clear B.solid (seat a) ↔ Allowed a)) ∧
    (∀ a b : Stops B, Legal a → ∀ k,
      (Slides B.solid Loose (seat a) k (seat b) ↔ Play a k b)) ∧
    (∀ a b : Stops B, Legal a →
      ((∃ k, Walk B.solid Loose (seat a) k (seat b)) ↔ ∃ k, Play a k b)) ∧
    ((∀ p, Whole (B.solid p)) ∧ ∀ p, Whole (B.bare p)) ∧
    (∀ a : Stops B, Legal a →
      (∀ far : Axis → Fin m → Nat, Clear B.bare (seat fun F i => a F i - far F i)) ∧
      ∀ far : Axis → Fin m → Fin m → Nat, Clear B.kit (lay a fun F i k => far F i k)) := by
  intro B
  refine ⟨fun a r => fits_iff r, fun a b ok k => ?_, fun a b ok => ?_, parts_whole, fun a ok => ?_⟩
  · rw [slides_iff ok]
    constructor
    · rintro ⟨b', e, p⟩
      exact seat_inj e ▸ p
    · exact fun p => ⟨b, rfl, p⟩
  · rw [walk_iff ok]
    constructor
    · rintro ⟨b', k, e, p⟩
      exact ⟨k, seat_inj e ▸ p⟩
    · exact fun ⟨k, p⟩ => ⟨b, k, rfl, p⟩
  · refine ⟨fun far => bodies_slide fun F i => ?_, fun far => kit_fits ok.1 (fun F i k => ?_)
      fun F i j c => (ok.2 F i j c).elim⟩
    · have := (ok.1 F i).2
      show a F i - (far F i : Int) < B.n
      omega
    · exact Int.ofNat_nonneg _

end CrossbarTriangle

#print axioms CrossbarTriangle.triangle
#print axioms CrossbarTriangle.slides_iff
#print axioms CrossbarTriangle.walk_iff
#print axioms CrossbarTriangle.trio_locked
#print axioms CrossbarTriangle.pocket_example
#print axioms CrossbarTriangle.measures
#print axioms CrossbarTriangle.edge
