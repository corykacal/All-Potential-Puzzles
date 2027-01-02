-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import StepGraphs

/-!
Every finite graph is the map of moves of three joined rods in a box whose three flat mazes are each in
one piece.

Prepend `StepGraphs.lean`.

A machine has one pose `(x, y, z)` in the whole numbers. One step changes one coordinate by one. A
pose is legal when its three shadows lie in the open cells of the three faces. A face is in one piece
(`OnePiece`) when its open cells are connected and every wall cell reaches the rim through wall cells
that share sides, so no piece of wall falls out of a plate that is cut right through.

* `table_cube`: take a table with `p` columns, `q` rows and any set of marks. Three explicit faces
  with `2p + 3`, `4p - 1` and `3q - 1` positions are in one piece and play exactly the graph that has
  one vertex for every row and column and one edge for every mark.
* `whole_faces`: every graph with `n` vertices, without loops and without two edges that have the same
  start and the same end, is played with `2n + 3`, `4n - 1` and `3n - 1` positions. The first two faces
  depend on `n` only. Every simple graph is of this kind.
* `simple_plain`: the same for a simple graph in elementary words, without `Reading`.
* `every_graph`: every finite graph, also with loops and parallel edges, with `n + m` in place of `n`
  for `m` edges.

To play a graph means the sharp readings of `StepGraphs.lean`. The legal poses fall apart into one tree
for each vertex and one tree for each edge. A step leaves a tree only at the two ends of an edge, and
no four legal poses form a square of steps.

Not proved here: that the sizes are least, the smaller numbers of the note for a graph with loops or
with three parallel edges, the smaller table from a vertex cover, the second design with lanes from
both sides, the version with loose walls, the lower bound on the area, and the statement that one face
without a hole allows nothing but graphs. Rods with thickness, the bending of long fingers of wall and
anything printed are outside this file.

Written proof: research/universal/hole_free.md, section "The pocket cube".
-/
set_option autoImplicit false
namespace PocketCube
open StepGraphs

/-- Unfold the conditions of a measure and compare. -/
local macro "ifs" : tactic => `(tactic| (dsimp only; repeat' split) <;> omega)

/-! ## The three faces -/

/-- Tooth `i` of the first face on line `x`, for a table with `p` columns. It starts at `y = 2i`,
    runs across on line `2p + 1 - 2i` and continues at `y = 2i + 2p`. -/
def Tooth (p i x y : Int) : Prop :=
  (x < 2 * p + 1 - 2 * i ∧ y = 2 * i) ∨ (x = 2 * p + 1 - 2 * i ∧ 2 * i ≤ y ∧ y ≤ 2 * i + 2 * p) ∨
  (2 * p + 1 - 2 * i < x ∧ y = 2 * i + 2 * p)

/-- The first face, for `(x, y)`: a bar on line `0` with `p` teeth. -/
def Teeth (p x y : Int) : Prop :=
  (x = 0 ∧ 0 ≤ y ∧ y ≤ 2 * p - 2) ∨
  (1 ≤ x ∧ x ≤ 2 * p + 2 ∧ ∃ i, 0 ≤ i ∧ i < p ∧ Tooth p i x y)

/-- The second face, for `(x, z)`: a bar on line `2p + 2` with `q` fingers. -/
def Fingers (p q x z : Int) : Prop :=
  0 ≤ x ∧ x ≤ 2 * p + 2 ∧ 0 ≤ z ∧ z ≤ 3 * q - 2 ∧
  ((x = 2 * p + 2 ∧ z ≤ 3 * q - 3) ∨ ((x = 0 ∨ x = 2) ∧ z % 3 ≠ 2) ∨ (x = 1 ∧ z % 3 = 1) ∨
    (3 ≤ x ∧ x ≤ 2 * p + 1 ∧ z % 3 = 0))

/-- The third face, for `(y, z)`: `q` lanes into one room, and one pocket for each mark of the
    table. Column `i` and row `j` are marked when `M i j`. -/
def Pockets (p q : Int) (M : Int → Int → Prop) (y z : Int) : Prop :=
  0 ≤ y ∧ y ≤ 4 * p - 2 ∧ 0 ≤ z ∧ z ≤ 3 * q - 2 ∧
  ((2 * p ≤ y ∧ z ≤ 3 * q - 3) ∨ (y < 2 * p ∧ z % 3 = 0) ∨
    (y < 2 * p ∧ y % 2 = 0 ∧ z % 3 = 1 ∧ M (y / 2) (z / 3)))

/-! ## Faces in one piece -/

/-- Two cells of a drawing share a side. -/
def Side (a b : Int × Int) : Prop :=
  (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨ (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))

/-- A face with `w` by `h` cells is in one piece. Everything outside is rim. The open region is
    connected, and from every wall cell one reaches the rim through wall cells. -/
structure OnePiece (w h : Int) (F : Int → Int → Prop) : Prop where
  fits : ∀ {a b}, F a b → 0 ≤ a ∧ a < w ∧ 0 ≤ b ∧ b < h
  open_joined : ∀ {c d : Int × Int}, F c.1 c.2 → F d.1 d.2 → Path Side (fun c => F c.1 c.2) c d
  wall_held : ∀ {c : Int × Int}, ¬ F c.1 c.2 → ∃ d : Int × Int,
    ¬ (0 ≤ d.1 ∧ d.1 < w ∧ 0 ≤ d.2 ∧ d.2 < h) ∧ Path Side (fun c => ¬ F c.1 c.2) c d

theorem Side.symm {a b} (h : Side a b) : Side b a := by unfold Side at *; omega

/-- Walk down a measure inside a set until the target is reached. -/
theorem descend {S E : Int × Int → Prop} (rank : Int × Int → Nat)
    (down : ∀ c, S c → E c ∨ ∃ d, S d ∧ Side c d ∧ rank d < rank c) :
    ∀ c, S c → ∃ d, E d ∧ Path Side S c d := by
  have key : ∀ n c, rank c < n → S c → ∃ d, E d ∧ Path Side S c d := by
    intro n
    induction n with
    | zero => intro c h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro c h hc
      rcases down c hc with e | ⟨d, hd, a, lt⟩
      · exact ⟨c, e, .here hc⟩
      obtain ⟨e, he, k⟩ := ih d (by omega) hd
      exact ⟨e, he, .step hc a k⟩
  exact fun c => key _ c (Nat.lt_succ_self _)

theorem right (a b : Int) : Side (a, b) (a + 1, b) := Or.inl ⟨rfl, Or.inl rfl⟩
theorem left (a b : Int) : Side (a, b) (a - 1, b) := Or.inl ⟨rfl, Or.inr (Int.sub_add_cancel a 1).symm⟩
theorem above (a b : Int) : Side (a, b) (a, b + 1) := Or.inr ⟨rfl, Or.inl rfl⟩
theorem below (a b : Int) : Side (a, b) (a, b - 1) := Or.inr ⟨rfl, Or.inr (Int.sub_add_cancel b 1).symm⟩

/-- `F` and its complement are followed down two measures, towards one open cell and to the rim. -/
theorem OnePiece.of_ranks {w h : Int} {F : Int → Int → Prop}
    (fits : ∀ {a b}, F a b → 0 ≤ a ∧ a < w ∧ 0 ≤ b ∧ b < h) (r : Int × Int)
    (up dn : Int → Int → Nat)
    (free : ∀ a b, F a b → (a, b) = r ∨ (F (a + 1) b ∧ up (a + 1) b < up a b) ∨
      (F (a - 1) b ∧ up (a - 1) b < up a b) ∨ (F a (b + 1) ∧ up a (b + 1) < up a b) ∨
      (F a (b - 1) ∧ up a (b - 1) < up a b))
    (wall : ∀ a b, ¬ F a b → ¬ (0 ≤ a ∧ a < w ∧ 0 ≤ b ∧ b < h) ∨
      (¬ F (a + 1) b ∧ dn (a + 1) b < dn a b) ∨ (¬ F (a - 1) b ∧ dn (a - 1) b < dn a b) ∨
      (¬ F a (b + 1) ∧ dn a (b + 1) < dn a b) ∨ (¬ F a (b - 1) ∧ dn a (b - 1) < dn a b)) :
    OnePiece w h F := by
  have root : ∀ c : Int × Int, F c.1 c.2 → Path Side (fun c => F c.1 c.2) c r := by
    intro c hc
    obtain ⟨d, rfl, k⟩ := descend (S := fun c => F c.1 c.2) (E := fun c => c = r) (fun c => up c.1 c.2) (by
      rintro ⟨a, b⟩ h
      rcases free a b h with e | h | h | h | h
      · exact .inl e
      · exact .inr ⟨(a + 1, b), h.1, right a b, h.2⟩
      · exact .inr ⟨(a - 1, b), h.1, left a b, h.2⟩
      · exact .inr ⟨(a, b + 1), h.1, above a b, h.2⟩
      · exact .inr ⟨(a, b - 1), h.1, below a b, h.2⟩) c hc
    exact k
  refine ⟨fits, fun hc hd => (root _ hc).trans ((root _ hd).symm Side.symm), fun {c} hc => ?_⟩
  exact descend (S := fun c => ¬ F c.1 c.2) (fun c => dn c.1 c.2) (by
    rintro ⟨a, b⟩ h
    rcases wall a b h with e | h | h | h | h
    · exact .inl e
    · exact .inr ⟨(a + 1, b), h.1, right a b, h.2⟩
    · exact .inr ⟨(a - 1, b), h.1, left a b, h.2⟩
    · exact .inr ⟨(a, b + 1), h.1, above a b, h.2⟩
    · exact .inr ⟨(a, b - 1), h.1, below a b, h.2⟩) c hc

/-- The first face is in one piece. From a wall cell go on towards the last line, or sideways when
    a tooth lies ahead. -/
theorem teeth_whole {p : Int} : OnePiece (2 * p + 3) (4 * p - 1) (Teeth p) := by
  refine .of_ranks (fun h => ?_) (0, 0) (fun a b => (a + b).natAbs)
    (fun a b => (6 * p + 3 - a - b).natAbs) (fun a b h => ?_) fun a b h => ?_
  · unfold Teeth Tooth at h
    rcases h with h | ⟨_, _, i, h⟩ <;> omega
  · rcases h with h | ⟨h1, h2, i, h3, h4, h⟩
    · by_cases e : b = 0
      · exact .inl (by rw [h.1, e])
      exact .inr (.inr (.inr (.inr ⟨.inl (by omega), by dsimp only; omega⟩)))
    unfold Tooth at h
    by_cases e : a = 2 * p + 1 - 2 * i ∧ 2 * i < b
    · exact .inr (.inr (.inr (.inr ⟨.inr ⟨h1, h2, i, h3, h4, by unfold Tooth; omega⟩, by dsimp only; omega⟩)))
    refine .inr (.inr (.inl ⟨?_, by dsimp only; omega⟩))
    by_cases one : a = 1
    · exact .inl (by omega)
    exact .inr ⟨by omega, by omega, i, h3, h4, by unfold Tooth; omega⟩
  by_cases out : ¬ (0 ≤ a ∧ a < 2 * p + 3 ∧ 0 ≤ b ∧ b < 4 * p - 1)
  · exact .inl out
  by_cases h1 : Teeth p (a + 1) b
  · by_cases h2 : Teeth p a (b + 1)
    · exfalso
      have no : ∀ i, 0 ≤ i → i < p → 1 ≤ a → ¬ Tooth p i a b := fun i u v w t =>
        h (.inr ⟨w, by omega, i, u, v, t⟩)
      have zero : ¬ (a = 0 ∧ 0 ≤ b ∧ b ≤ 2 * p - 2) := fun t => h (.inl t)
      rcases h1 with h1 | ⟨_, _, i, i0, i1, h1⟩
      · omega
      rcases h2 with h2 | ⟨_, _, k, k0, k1, h2⟩
      · unfold Tooth at h1; omega
      have a1 : 1 ≤ a := by omega
      have n1 := no i i0 i1 a1
      have n2 := no k k0 k1 a1
      unfold Tooth at h1 h2 n1 n2
      omega
    exact .inr (.inr (.inr (.inl ⟨h2, by dsimp only; omega⟩)))
  exact .inr (.inl ⟨h1, by dsimp only; omega⟩)

/-- The second face is in one piece. -/
theorem fingers_whole {p q : Int} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    OnePiece (2 * p + 3) (3 * q - 1) (Fingers p q) := by
  refine .of_ranks (fun h => ?_) (2 * p + 2, 0)
    (fun a b => if a = 2 * p + 2 then b.natAbs else
      (3 * q + 3 * (2 * p + 2 - a) + (if a = 0 then 1 - b % 3 else if a = 2 then b % 3 else 0)).natAbs)
    (fun a b => (2 * (a + 1) + (if b % 3 = 2 then 0 else 1)).natAbs) (fun a b h => ?_) fun a b h => ?_
  · unfold Fingers at h; omega
  · unfold Fingers at h
    by_cases last : a = 2 * p + 2
    · by_cases e : b = 0
      · exact .inl (by rw [last, e])
      exact .inr (.inr (.inr (.inr ⟨by unfold Fingers; omega, by ifs⟩)))
    by_cases e0 : a = 0
    · by_cases e1 : b % 3 = 0
      · exact .inr (.inr (.inr (.inl ⟨by unfold Fingers; omega, by ifs⟩)))
      exact .inr (.inl ⟨by unfold Fingers; omega, by ifs⟩)
    by_cases e2 : a = 2 ∧ b % 3 = 1
    · exact .inr (.inr (.inr (.inr ⟨by unfold Fingers; omega, by ifs⟩)))
    exact .inr (.inl ⟨by unfold Fingers; omega, by ifs⟩)
  by_cases out : ¬ (0 ≤ a ∧ a < 2 * p + 3 ∧ 0 ≤ b ∧ b < 3 * q - 1)
  · exact .inl out
  unfold Fingers at h ⊢
  by_cases e : b % 3 = 2
  · exact .inr (.inr (.inl ⟨by omega, by ifs⟩))
  by_cases e0 : b % 3 = 0
  · exact .inr (.inr (.inr (.inr ⟨by omega, by ifs⟩)))
  exact .inr (.inr (.inr (.inl ⟨by omega, by ifs⟩)))

/-- The third face is in one piece, whatever the marks are. -/
theorem pockets_whole {p q : Int} (hq : 1 ≤ q) (M : Int → Int → Prop) :
    OnePiece (4 * p - 1) (3 * q - 1) (Pockets p q M) := by
  refine .of_ranks (fun h => ?_) (2 * p, 0)
    (fun a b => if a < 2 * p then (3 * q + 1 + (2 * p - a) + b % 3).natAbs else (a - 2 * p + b).natAbs)
    (fun a b => (2 * (a + 1) + (if b % 3 = 2 then 0 else 1)).natAbs) (fun a b h => ?_) fun a b h => ?_
  · obtain ⟨h1, h2, h3, h4, _⟩ := h
    omega
  · obtain ⟨h1, h2, h3, h4, h⟩ := h
    by_cases lane : a < 2 * p
    · by_cases e : b % 3 = 0
      · refine .inr (.inl ⟨⟨by omega, by omega, h3, h4, ?_⟩, by ifs⟩)
        by_cases k : a + 1 < 2 * p
        · exact .inr (.inl ⟨k, e⟩)
        exact .inl ⟨by omega, by omega⟩
      have e1 : b % 3 = 1 := by omega
      exact .inr (.inr (.inr (.inr ⟨⟨h1, h2, by omega, by omega, .inr (.inl ⟨lane, by omega⟩)⟩, by ifs⟩)))
    have h5 : b ≤ 3 * q - 3 := by omega
    by_cases k : a = 2 * p
    · by_cases e : b = 0
      · exact .inl (by rw [k, e])
      exact .inr (.inr (.inr (.inr ⟨⟨h1, h2, by omega, by omega, .inl ⟨by omega, by omega⟩⟩, by ifs⟩)))
    exact .inr (.inr (.inl ⟨⟨by omega, by omega, h3, h4, .inl ⟨by omega, h5⟩⟩, by ifs⟩))
  by_cases out : ¬ (0 ≤ a ∧ a < 4 * p - 1 ∧ 0 ≤ b ∧ b < 3 * q - 1)
  · exact .inl out
  by_cases room : 2 * p ≤ a
  · have e : b = 3 * q - 2 := Classical.byContradiction fun ne =>
      h ⟨by omega, by omega, by omega, by omega, .inl ⟨room, by omega⟩⟩
    exact .inr (.inr (.inr (.inl ⟨fun k => by have := k.2.2.2.1; omega, by ifs⟩)))
  have e0 : b % 3 ≠ 0 := fun e => h ⟨by omega, by omega, by omega, by omega, .inr (.inl ⟨by omega, e⟩)⟩
  have two : ∀ a b, a < 2 * p → b % 3 = 2 → ¬ Pockets p q M a b := by
    rintro a b u v ⟨_, _, _, _, k | k | k⟩ <;> omega
  by_cases e : b % 3 = 2
  · exact .inr (.inr (.inl ⟨two _ _ (by omega) e, by ifs⟩))
  exact .inr (.inr (.inr (.inl ⟨two _ _ (by omega) (by omega), by ifs⟩)))

/-! ## Trees of poses -/

/-- A set of poses is a tree if every pose except the root can go up `x`, down `z`, or along `y` in
    a fixed direction inside the set, and no pose can do two of these. -/
theorem slope {S : Pos → Prop} (t : Int) (ht : t = 1 ∨ t = -1) (k : Int) (r : Pos) (hr : S r)
    (box : ∀ {c}, S c → 0 ≤ k - c.x + t * c.y + c.z)
    (down : ∀ {x y z}, S ⟨x, y, z⟩ → (⟨x, y, z⟩ : Pos) ≠ r →
      S ⟨x + 1, y, z⟩ ∨ S ⟨x, y - t, z⟩ ∨ S ⟨x, y, z - 1⟩)
    (one : ∀ {x y z}, S ⟨x, y, z⟩ → (S ⟨x + 1, y, z⟩ → ¬ S ⟨x, y - t, z⟩) ∧
      (S ⟨x + 1, y, z⟩ → ¬ S ⟨x, y, z - 1⟩) ∧ (S ⟨x, y - t, z⟩ → ¬ S ⟨x, y, z - 1⟩)) :
    Tree Near S := by
  have lower : ∀ {c d : Pos}, Near c d → S c → S d →
      (k - d.x + t * d.y + d.z).natAbs < (k - c.x + t * c.y + c.z).natAbs →
      d = ⟨c.x + 1, c.y, c.z⟩ ∨ d = ⟨c.x, c.y - t, c.z⟩ ∨ d = ⟨c.x, c.y, c.z - 1⟩ := by
    intro c d n hc hd l
    have i := box hc
    have j := box hd
    rcases ht with rfl | rfl <;> rcases n with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
    · exact .inl (Pos.eq (by simp only; omega) a.symm b.symm)
    · exact .inr (.inl (Pos.eq a.symm (by simp only; omega) b.symm))
    · exact .inr (.inr (Pos.eq a.symm b.symm (by simp only; omega)))
    · exact .inl (Pos.eq (by simp only; omega) a.symm b.symm)
    · exact .inr (.inl (Pos.eq a.symm (by simp only; omega) b.symm))
    · exact .inr (.inr (Pos.eq a.symm b.symm (by simp only; omega)))
  refine Tree.of_rank Near.symm (fun c => (k - c.x + t * c.y + c.z).natAbs) r hr ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hc ne
    have i := box hc
    rcases down hc ne with h | h | h
    · have j := box h
      refine ⟨_, h, near_x (.inl rfl), ?_⟩
      simp only at i j ⊢; omega
    · have j := box h
      refine ⟨_, h, near_y (by omega), ?_⟩
      simp only at i j ⊢
      rcases ht with rfl | rfl <;> omega
    · have j := box h
      refine ⟨_, h, near_z (by omega), ?_⟩
      simp only at i j ⊢; omega
  · rintro ⟨x, y, z⟩ d e hc hd he n1 n2 l1 l2
    obtain ⟨o1, o2, o3⟩ := one hc
    rcases lower n1 hc hd l1 with h1 | h1 | h1 <;>
      rcases lower n2 hc he l2 with h2 | h2 | h2 <;>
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
  · intro c d hc hd n
    have i := box hc
    have j := box hd
    unfold Near at n
    rcases ht with rfl | rfl <;> simp only <;> omega

theorem single (c : Pos) : Tree Near (fun d => d = c) :=
  Tree.of_rank Near.symm (fun _ => 0) c rfl (fun h n => absurd h n)
    (fun _ h k _ _ _ _ => h.trans k.symm) fun h k n => absurd (h.trans k.symm) n.ne

/-! ## The machine of a table -/

section Table
variable {p q : Nat} (M : Fin p → Fin q → Prop)

/-- The table as a relation between integers. -/
def mark (i j : Int) : Prop := ∃ (a : Fin p) (b : Fin q), i = a.val ∧ j = b.val ∧ M a b

def legal : Pos → Prop := Legal (Teeth p) (Fingers p q) (Pockets p q (mark M))

/-- Row `j` is the lane at `x = 0` with a stub at every mark. -/
def Row (j : Int) (c : Pos) : Prop :=
  c.x = 0 ∧ 0 ≤ c.y ∧ c.y ≤ 2 * p - 2 ∧
    (c.z = 3 * j ∨ (c.z = 3 * j + 1 ∧ c.y % 2 = 0 ∧ mark M (c.y / 2) j))

/-- Column `i` is the lane at `x = 2p + 2` with its tooth across every finger. -/
def Column (i : Int) (c : Pos) : Prop :=
  2 ≤ c.x ∧ c.x ≤ 2 * p + 2 ∧ Tooth p i c.x c.y ∧
    ((c.x = 2 * p + 2 ∧ 0 ≤ c.z ∧ c.z ≤ 3 * q - 3) ∨
      (c.x ≤ 2 * p + 1 ∧ 0 ≤ c.z ∧ c.z ≤ 3 * q - 3 ∧ c.z % 3 = 0) ∨
      (c.x = 2 ∧ 0 ≤ c.z ∧ c.z ≤ 3 * q - 2 ∧ c.z % 3 = 1 ∧ mark M i (c.z / 3)))

/-- The single pose that belongs to a mark. -/
def door (i j x : Int) : Pos := ⟨x, 2 * i, 3 * j + 1⟩

variable {M}

theorem mark_range {i j : Int} (h : mark M i j) : 0 ≤ i ∧ i < p ∧ 0 ≤ j ∧ j < q := by
  obtain ⟨a, b, rfl, rfl, _⟩ := h
  omega

theorem pocket {i j : Int} (h : mark M i j) : Pockets p q (mark M) (2 * i) (3 * j + 1) := by
  have := mark_range h
  refine ⟨by omega, by omega, by omega, by omega, .inr (.inr ⟨by omega, by omega, by omega, ?_⟩)⟩
  rwa [show 2 * i / 2 = i by omega, show (3 * j + 1) / 3 = j by omega]

theorem row_legal {j : Int} (j0 : 0 ≤ j) (jq : j < q) {c : Pos} (h : Row M j c) : legal M c := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨h1, h2, h3, h⟩ := h
  simp only at h1 h2 h3 h
  subst h1
  refine ⟨.inl ⟨rfl, h2, h3⟩, ⟨Int.le_refl _, by show (0 : Int) ≤ 2 * p + 2; omega, by simp only; omega, by simp only; omega,
    .inr (.inl ⟨.inl rfl, by simp only; omega⟩)⟩, ?_⟩
  rcases h with h | ⟨h, e, m⟩
  · exact ⟨h2, by simp only; omega, by simp only; omega, by simp only; omega,
      .inr (.inl ⟨by simp only; omega, by simp only; omega⟩)⟩
  have := pocket m
  rwa [show 2 * (y / 2) = y by omega, ← h] at this

theorem column_legal {i : Int} (i0 : 0 ≤ i) (ip : i < p) {c : Pos} (h : Column M i c) :
    legal M c := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨h1, h2, t, h⟩ := h
  simp only at h1 h2 t h
  refine ⟨.inr ⟨by simp only; omega, h2, i, i0, ip, t⟩, by unfold Fingers; simp only; omega, ?_⟩
  have y0 : 0 ≤ y ∧ y ≤ 4 * p - 2 := by unfold Tooth at t; omega
  have y1 : x = 2 * p + 2 → 2 * p ≤ y := by unfold Tooth at t; omega
  have y2 : x = 2 → y = 2 * i := by unfold Tooth at t; omega
  rcases h with h | h | ⟨e, _, _, z1, m⟩
  · exact ⟨y0.1, y0.2, h.2.1, by simp only; omega, .inl ⟨y1 h.1, h.2.2⟩⟩
  · refine ⟨y0.1, y0.2, h.2.1, by simp only; omega, ?_⟩
    by_cases k : 2 * p ≤ y
    · exact .inl ⟨k, h.2.2.1⟩
    exact .inr (.inl ⟨by simp only; omega, h.2.2.2⟩)
  have := pocket m
  rwa [← y2 e, show 3 * (z / 3) + 1 = z by omega] at this

theorem door_legal {i j : Int} (h : mark M i j) : legal M (door i j 1) := by
  have := mark_range h
  exact ⟨.inr ⟨Int.le_refl _, by show (1 : Int) ≤ 2 * p + 2; omega, i, by omega, by omega,
      .inl ⟨by show (1 : Int) < _; omega, rfl⟩⟩,
    ⟨by show (0 : Int) ≤ 1; omega, by show (1 : Int) ≤ 2 * p + 2; omega,
      by show 0 ≤ 3 * j + 1; omega, by show 3 * j + 1 ≤ 3 * (q : Int) - 2; omega,
      .inr (.inr (.inl ⟨rfl, by show (3 * j + 1) % 3 = 1; omega⟩))⟩, pocket h⟩

theorem row_tree {j : Int} (hp : 0 < p) : Tree Near (Row M j) := by
  refine slope 1 (.inl rfl) (-3 * j) ⟨0, 0, 3 * j⟩ ⟨rfl, Int.le_refl _, by simp only; omega, .inl rfl⟩ ?_ ?_ ?_
  · rintro c ⟨h1, h2, _, h | h⟩ <;> omega
  · rintro x y z ⟨h1, h2, h3, h⟩ ne
    simp only at h1 h2 h3 h
    subst h1
    rcases h with rfl | ⟨rfl, _⟩
    · have : y ≠ 0 := by rintro rfl; exact ne rfl
      exact .inr (.inl ⟨rfl, by simp only; omega, by simp only; omega, .inl rfl⟩)
    exact .inr (.inr ⟨rfl, h2, h3, .inl (by simp only; omega)⟩)
  rintro x y z ⟨h1, _, _, h⟩
  refine ⟨fun k => ?_, fun k => ?_, fun k l => ?_⟩
  · have := k.1; simp only at this h1; omega
  · have := k.1; simp only at this h1; omega
  obtain ⟨_, _, _, k⟩ := k
  obtain ⟨_, _, _, l⟩ := l
  simp only at h k l
  omega

theorem column_tree {i : Int} (i0 : 0 ≤ i) (ip : i < p) (hq : 0 < q) : Tree Near (Column M i) := by
  refine slope (-1) (.inr rfl) (4 * p + 2 + 2 * i) ⟨2 * p + 2, 2 * i + 2 * p, 0⟩
    ⟨by simp only; omega, by simp only; omega, .inr (.inr ⟨by simp only; omega, rfl⟩),
      .inl ⟨rfl, Int.le_refl _, by simp only; omega⟩⟩ ?_ ?_ ?_
  · rintro c ⟨h1, _, t, h⟩
    unfold Tooth at t
    omega
  · rintro x y z ⟨h1, h2, t, h⟩ ne
    simp only at h1 h2 t h
    rcases h with h | h | h
    · have y1 : y = 2 * i + 2 * p := by unfold Tooth at t; omega
      have : z ≠ 0 := by rintro rfl; exact ne (by rw [h.1, y1])
      exact .inr (.inr ⟨h1, h2, t, .inl ⟨h.1, by simp only; omega, by simp only; omega⟩⟩)
    · by_cases turn : x = 2 * p + 1 - 2 * i ∧ y < 2 * i + 2 * p
      · refine .inr (.inl ⟨h1, h2, ?_, .inr (.inl h)⟩)
        unfold Tooth at t ⊢; simp only; omega
      refine .inl ⟨by simp only; omega, by simp only; omega, ?_, ?_⟩
      · unfold Tooth at t ⊢; simp only; omega
      simp only; omega
    exact .inr (.inr ⟨h1, h2, t, .inr (.inl ⟨by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩)⟩)
  rintro x y z ⟨h1, h2, t, h⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨k1, k2, s, k⟩ ⟨l1, l2, u, l⟩ <;>
    simp only at h1 h2 t h k1 k2 s k l1 l2 u l <;> unfold Tooth at t s u <;> omega

/-! ### Steps between the places -/

theorem row_step {j k : Int} {c d : Pos} (h : Row M j c) (l : Row M k d) (n : Near c d) : j = k := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, l⟩ := l
  have h := h.imp_right (·.1)
  have l := l.imp_right (·.1)
  unfold Near at n
  omega

theorem teeth_apart {i k x y x' y' : Int} (h : Tooth p i x y) (l : Tooth p k x' y')
    (n : (x = x' ∧ y = y') ∨ (x = x' ∧ (y' = y + 1 ∨ y = y' + 1)) ∨
      (y = y' ∧ (x' = x + 1 ∨ x = x' + 1))) : i = k := by
  unfold Tooth at h l
  omega

theorem column_step {i k : Int} {c d : Pos} (h : Column M i c) (l : Column M k d) (n : Near c d) :
    i = k := by
  refine teeth_apart h.2.2.1 l.2.2.1 ?_
  unfold Near at n
  omega

theorem row_column {i j : Int} {c d : Pos} (h : Row M j c) (l : Column M i d) (n : Near c d) : False := by
  have := h.1
  have := l.1
  unfold Near at n
  omega

theorem row_door {i j k : Int} {c : Pos} (h : Row M k c) (n : Near c (door i j 1)) :
    k = j ∧ c = door i j 0 := by
  obtain ⟨h1, _, _, h⟩ := h
  have h := h.imp_right (·.1)
  unfold Near door at n
  simp only at n
  exact ⟨by omega, Pos.eq h1 (by show c.y = 2 * i; omega) (by show c.z = 3 * j + 1; omega)⟩

theorem column_door {i j k : Int} {c : Pos} (i0 : 0 ≤ i) (ip : i < p) (k0 : 0 ≤ k) (kp : k < p)
    (h : Column M k c) (n : Near c (door i j 1)) : k = i ∧ c = door i j 2 := by
  obtain ⟨h1, _, t, _⟩ := h
  unfold Near door at n
  simp only at n
  unfold Tooth at t
  exact ⟨by omega, Pos.eq (by show c.x = 2; omega) (by show c.y = 2 * i; omega)
    (by show c.z = 3 * j + 1; omega)⟩

theorem door_door {i j k l : Int} (n : Near (door i j 1) (door k l 1)) : False := by
  unfold Near door at n
  simp only at n
  omega

/-- Every legal pose is in a row, in a column or at a door. -/
theorem places {c : Pos} (h : legal M c) : (∃ j : Int, 0 ≤ j ∧ j < q ∧ Row M j c) ∨
    (∃ i : Int, 0 ≤ i ∧ i < p ∧ Column M i c) ∨ ∃ i j : Int, mark M i j ∧ c = door i j 1 := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨t, f, k⟩ := h
  unfold Fingers at f
  obtain ⟨k1, k2, k3, k4, k⟩ := k
  simp only at t f k1 k2 k3 k4 k
  have k' : (2 * p ≤ y ∧ z ≤ 3 * q - 3) ∨ (y < 2 * p ∧ z % 3 = 0) ∨
      (y < 2 * p ∧ y % 2 = 0 ∧ z % 3 = 1) := k.imp_right (·.imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
  rcases t with ⟨rfl, y0, y1⟩ | ⟨x1, x2, i, i0, i1, t⟩
  · refine .inl ⟨z / 3, by omega, by omega, rfl, y0, y1, ?_⟩
    rcases k with k | k | k
    · omega
    · exact .inl (by simp only; omega)
    exact .inr ⟨by simp only; omega, k.2.1, k.2.2.2⟩
  by_cases one : x = 1
  · subst one
    have y2 : y = 2 * i := by unfold Tooth at t; omega
    have m : mark M (y / 2) (z / 3) := by
      rcases k with k | k | k
      · omega
      · omega
      exact k.2.2.2
    exact .inr (.inr ⟨_, _, m, Pos.eq rfl (by show y = 2 * (y / 2); omega)
      (by show z = 3 * (z / 3) + 1; omega)⟩)
  refine .inr (.inl ⟨i, i0, i1, by simp only; omega, x2, t, ?_⟩)
  simp only
  unfold Tooth at t
  by_cases last : x = 2 * p + 2
  · exact .inl ⟨last, k3, by omega⟩
  by_cases e : z % 3 = 0
  · exact .inr (.inl ⟨by omega, k3, by omega, e⟩)
  refine .inr (.inr ⟨by omega, k3, k4, by omega, ?_⟩)
  rcases k with k | k | k
  · omega
  · omega
  have := k.2.2.2
  rwa [show y / 2 = i by omega] at this

/-! ### The reading -/

/-- One vertex for every column and every row, one edge for every mark. -/
def table (M : Fin p → Fin q → Prop) : Graph where
  V := Fin p ⊕ Fin q
  E := { e : Fin p × Fin q // M e.1 e.2 }
  tail e := .inr e.val.2
  head e := .inl e.val.1

def cells (M : Fin p → Fin q → Prop) : Place (table M) → Pos → Prop
  | .station (.inl i) => Column M i.val
  | .station (.inr j) => Row M j.val
  | .corridor e => fun c => c = door e.val.1.val e.val.2.val 1

theorem marked (e : (table M).E) : mark M e.val.1.val e.val.2.val := ⟨_, _, rfl, rfl, e.property⟩

theorem same_edge {e f : (table M).E} (h : door e.val.1.val e.val.2.val 1 = door f.val.1.val f.val.2.val 1) :
    e = f := by
  have a : 2 * (e.val.1.val : Int) = 2 * f.val.1.val := congrArg Pos.y h
  have b : 3 * (e.val.2.val : Int) + 1 = 3 * f.val.2.val + 1 := congrArg Pos.z h
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def reading (M : Fin p → Fin q → Prop) : Reading Near (legal M) (table M) where
  cells := cells M
  inner e _ := door e.val.1.val e.val.2.val 1
  outer e b := door e.val.1.val e.val.2.val (if b then 2 else 0)
  legal := by
    intro a c h
    match a, h with
    | .station (.inl i), h => exact column_legal (by omega) (by omega) h
    | .station (.inr j), h => exact row_legal (by omega) (by omega) h
    | .corridor e, h => exact (show c = _ from h) ▸ door_legal (marked e)
  cover := by
    intro c h
    rcases places h with ⟨j, j0, j1, h⟩ | ⟨i, i0, i1, h⟩ | ⟨_, _, ⟨a, b, rfl, rfl, m⟩, h⟩
    · refine ⟨.station (.inr ⟨j.toNat, (Int.toNat_lt j0).mpr j1⟩), ?_⟩
      show Row M (j.toNat : Int) c
      rwa [Int.toNat_of_nonneg j0]
    · refine ⟨.station (.inl ⟨i.toNat, (Int.toNat_lt i0).mpr i1⟩), ?_⟩
      show Column M (i.toNat : Int) c
      rwa [Int.toNat_of_nonneg i0]
    exact ⟨.corridor ⟨(a, b), m⟩, h⟩
  apart := by
    intro a b c h k
    match a, b, h, k with
    | .station (.inl i), .station (.inl i'), h, k =>
      have : (i.val : Int) = i'.val := teeth_apart h.2.2.1 k.2.2.1 (.inl ⟨rfl, rfl⟩)
      rw [Fin.ext (by omega : i.val = i'.val)]
    | .station (.inl i), .station (.inr j), h, k =>
      have := h.1; have := k.1; omega
    | .station (.inr j), .station (.inl i), h, k =>
      have := h.1; have := k.1; omega
    | .station (.inr j), .station (.inr j'), h, k =>
      have h := h.2.2.2.imp_right (·.1)
      have k := k.2.2.2.imp_right (·.1)
      rw [Fin.ext (by omega : j.val = j'.val)]
    | .station (.inl i), .corridor e, h, k =>
      have a := h.1; have b : c.x = 1 := congrArg Pos.x k; omega
    | .station (.inr j), .corridor e, h, k =>
      have a := h.1; have b : c.x = 1 := congrArg Pos.x k; omega
    | .corridor e, .station (.inl i), k, h =>
      have a := h.1; have b : c.x = 1 := congrArg Pos.x k; omega
    | .corridor e, .station (.inr j), k, h =>
      have a := h.1; have b : c.x = 1 := congrArg Pos.x k; omega
    | .corridor e, .corridor f, h, k => rw [same_edge (Eq.trans (Eq.symm h) k)]
  inner_mem e _ := rfl
  outer_mem := by
    intro e b
    have m := marked e
    have r := mark_range m
    cases b with
    | true =>
      refine ⟨Int.le_refl _, by show (2 : Int) ≤ 2 * p + 2; omega,
        .inl ⟨by show (2 : Int) < 2 * p + 1 - 2 * _; omega, rfl⟩, .inr (.inr ⟨rfl, ?_, ?_, ?_, ?_⟩)⟩
      · show 0 ≤ 3 * (e.val.2.val : Int) + 1; omega
      · show 3 * (e.val.2.val : Int) + 1 ≤ 3 * q - 2; omega
      · show (3 * (e.val.2.val : Int) + 1) % 3 = 1; omega
      show mark M e.val.1.val ((3 * (e.val.2.val : Int) + 1) / 3)
      rwa [show (3 * (e.val.2.val : Int) + 1) / 3 = e.val.2.val by omega]
    | false =>
      refine ⟨rfl, by show 0 ≤ 2 * (e.val.1.val : Int); omega,
        by show 2 * (e.val.1.val : Int) ≤ 2 * p - 2; omega, .inr ⟨rfl, ?_, ?_⟩⟩
      · show 2 * (e.val.1.val : Int) % 2 = 0; omega
      show mark M (2 * (e.val.1.val : Int) / 2) e.val.2.val
      rwa [show 2 * (e.val.1.val : Int) / 2 = e.val.1.val by omega]
  mouth := by
    intro e b
    cases b
    · exact near_x (.inr rfl)
    exact near_x (.inl rfl)
  sound := by
    intro a b c d h k n
    match a, b, h, k with
    | .station (.inl i), .station (.inl i'), h, k =>
      have := column_step h k n
      exact .inl (by rw [Fin.ext (by omega : i.val = i'.val)])
    | .station (.inl i), .station (.inr j), h, k => exact (row_column k h n.symm).elim
    | .station (.inr j), .station (.inl i), h, k => exact (row_column h k n).elim
    | .station (.inr j), .station (.inr j'), h, k =>
      have := row_step h k n
      exact .inl (by rw [Fin.ext (by omega : j.val = j'.val)])
    | .station (.inl i), .corridor e, h, k =>
      have r := mark_range (marked e)
      rw [show d = _ from k] at n ⊢
      exact .inr (.inr ⟨e, true, (column_door r.1 r.2.1 (by omega) (by omega) h n).2, rfl⟩)
    | .station (.inr j), .corridor e, h, k =>
      rw [show d = _ from k] at n ⊢
      exact .inr (.inr ⟨e, false, (row_door h n).2, rfl⟩)
    | .corridor e, .station (.inl i), k, h =>
      have r := mark_range (marked e)
      rw [show c = _ from k] at n ⊢
      exact .inr (.inl ⟨e, true, rfl, (column_door r.1 r.2.1 (by omega) (by omega) h n.symm).2⟩)
    | .corridor e, .station (.inr j), k, h =>
      rw [show c = _ from k] at n ⊢
      exact .inr (.inl ⟨e, false, rfl, (row_door h n.symm).2⟩)
    | .corridor e, .corridor f, h, k =>
      rw [show c = _ from h, show d = _ from k] at n
      exact (door_door n).elim
  ends := by
    intro e h
    have : (2 : Int) = 0 := congrArg Pos.x h.2
    omega

/-- Every row, every column and every door is a tree of poses, and no four legal poses form a
    square. -/
theorem sharp (hp : 0 < p) (hq : 0 < q) (M : Fin p → Fin q → Prop) : (reading M).Sharp := by
  have tree : ∀ a, Tree Near ((reading M).cells a) := by
    intro a
    match a with
    | .station (.inl i) => exact column_tree (by omega) (by omega) hq
    | .station (.inr j) => exact row_tree hp
    | .corridor e => exact single _
  refine ⟨tree, ?_⟩
  -- a neighbour of a door differs from it in `x` only
  have thin : ∀ {c d}, legal M c → legal M d → c.x = 1 → Near c d → d = ⟨0, c.y, c.z⟩ ∨ d = ⟨2, c.y, c.z⟩ := by
    intro c d hc hd one n
    have at_door : ∀ {c}, legal M c → c.x = 1 → c.y % 2 = 0 ∧ c.z % 3 = 1 := by
      intro c hc one
      rcases places hc with ⟨j, _, _, h⟩ | ⟨i, _, _, h⟩ | ⟨i, j, _, rfl⟩
      · have := h.1; omega
      · have := h.1; omega
      exact ⟨by show 2 * i % 2 = 0; omega, by show (3 * j + 1) % 3 = 1; omega⟩
    have a := at_door hc one
    have b := at_door hd
    unfold Near at n
    by_cases l : d.x = 0
    · exact .inl (Pos.eq l (by show d.y = c.y; omega) (by show d.z = c.z; omega))
    exact .inr (Pos.eq (by show d.x = 2; omega) (by show d.y = c.y; omega) (by show d.z = c.z; omega))
  intro c d e f hc hd he hf cd de cf fe
  refine Classical.byContradiction fun no => ?_
  have s1 : c ≠ e := fun h => no (.inl h)
  have s2 : d ≠ f := fun h => no (.inr h)
  -- a corner of a square is no door
  have corner : ∀ {c d e f : Pos}, legal M c → legal M d → legal M e → legal M f → Near c d →
      Near d e → Near c f → Near f e → c ≠ e → d ≠ f → d.x ≠ 1 := by
    intro c d e f hc hd he _ cd de cf fe s1 s2 one
    have a := thin hd hc one cd.symm
    have b := thin hd he one de
    have x : f.x = 1 ∧ f.y = d.y ∧ f.z = d.z := by
      rcases a with rfl | rfl <;> rcases b with rfl | rfl
      · exact (s1 rfl).elim
      · unfold Near at cf fe; simp only at cf fe; omega
      · unfold Near at cf fe; simp only at cf fe; omega
      · exact (s1 rfl).elim
    exact s2 (Pos.eq (by omega) x.2.1.symm x.2.2.symm)
  have xd := corner hc hd he hf cd de cf fe s1 s2
  have xf := corner hc hf he hd cf fe cd de s1 (Ne.symm s2)
  have xc := corner hd hc hf he cd.symm cf de fe.symm s2 s1
  have xe := corner hd he hf hc de fe.symm cd.symm cf s2 (Ne.symm s1)
  have stay : ∀ {c d}, c.x ≠ 1 → d.x ≠ 1 → legal M d → Near c d →
      ∀ {a}, (reading M).cells a c → (reading M).cells a d := by
    intro c d xc xd hd n a h
    obtain ⟨b, k⟩ := (reading M).cover hd
    rcases (reading M).sound h k n with e | ⟨e, _, h1, _⟩ | ⟨e, _, _, h2⟩
    · exact e ▸ k
    · exact (xc (congrArg Pos.x h1)).elim
    exact (xd (congrArg Pos.x h2)).elim
  obtain ⟨a, k⟩ := (reading M).cover hc
  have kd := stay xc xd hd cd k
  have kf := stay xc xf hf cf k
  have ke := stay xd xe he de kd
  exact ((tree a).no_square (fun _ n => n.ne rfl) k kd ke kf cd cf fe de.symm).elim s1 s2

end Table

/-! ## From tables to graphs -/

section Graphs
variable {G : Graph} {N : Nat} (name : G.V → Fin N)

/-- Vertex `v` is column `v` and row `v`, joined by the mark `(v, v)`. The edges give the other
    marks. -/
def drawn (a b : Fin N) : Prop := a = b ∨ ∃ e, name (G.head e) = a ∧ name (G.tail e) = b

/-- The table shrinks to the graph. -/
def strands (inj : ∀ v w, name v = name w → v = w) (onto : ∀ a, ∃ v, name v = a)
    (loopless : ∀ e, G.tail e ≠ G.head e)
    (once : ∀ e f, G.tail e = G.tail f → G.head e = G.head f → e = f) :
    Strands (table (drawn name)) G where
  len := 1
  point v s := if s = 0 then .inr (name v) else .inl (name v)
  arc v _ _ := ⟨(name v, name v), .inl rfl⟩
  link e := ⟨(name (G.head e), name (G.tail e)), .inr ⟨e, rfl, rfl⟩⟩
  arc_tail := by
    intro v s h
    obtain rfl : s = 0 := by omega
    rfl
  arc_head := by intro v s h; exact (if_neg (Nat.succ_ne_zero s)).symm
  link_tail e := ⟨0, by decide, rfl⟩
  link_head e := ⟨1, by decide, rfl⟩
  points := by
    intro a
    match a with
    | .inl a => obtain ⟨v, rfl⟩ := onto a; exact ⟨v, 1, by decide, rfl⟩
    | .inr a => obtain ⟨v, rfl⟩ := onto a; exact ⟨v, 0, by decide, rfl⟩
  arcs := by
    rintro ⟨⟨a, b⟩, h | ⟨e, h, k⟩⟩
    · obtain ⟨v, rfl⟩ := onto a
      exact .inl ⟨v, 0, by decide, Subtype.ext (Prod.ext rfl h.symm)⟩
    exact .inr ⟨e, Subtype.ext (Prod.ext h.symm k.symm)⟩
  point_inj := by
    intro v w s t hs ht h
    dsimp only at h
    by_cases a : s = 0 <;> by_cases b : t = 0
    · rw [if_pos a, if_pos b] at h
      exact ⟨inj _ _ (Sum.inr.inj h), by omega⟩
    · rw [if_pos a, if_neg b] at h; cases h
    · rw [if_neg a, if_pos b] at h; cases h
    rw [if_neg a, if_neg b] at h
    exact ⟨inj _ _ (Sum.inl.inj h), by omega⟩
  link_inj := by
    intro e f h
    have h := congrArg Subtype.val h
    exact once e f (inj _ _ (congrArg Prod.snd h)) (inj _ _ (congrArg Prod.fst h))
  link_arc := by
    intro e v s hs h
    have h := congrArg Subtype.val h
    exact loopless e ((inj _ _ (congrArg Prod.snd h)).trans (inj _ _ (congrArg Prod.fst h)).symm)

end Graphs

/-- A graph with a new vertex in the middle of every edge. -/
def halved (G : Graph) : Graph where
  V := G.V ⊕ G.E
  E := G.E × Bool
  tail e := if e.2 then .inr e.1 else .inl (G.tail e.1)
  head e := if e.2 then .inl (G.head e.1) else .inr e.1

/-- The middle of an edge and the half before it are counted to the vertex where the edge starts. -/
def joinTo (G : Graph) : Place (halved G) → Place G
  | .station (.inl v) => .station v
  | .station (.inr e) => .station (G.tail e)
  | .corridor (e, false) => .station (G.tail e)
  | .corridor (e, true) => .corridor e

section Join
variable {X : Type} {adj : X → X → Prop} {P : X → Prop} {G : Graph}

def join (R : Reading adj P (halved G)) : Reading adj P G where
  cells a c := ∃ b, joinTo G b = a ∧ R.cells b c
  inner e b := R.inner (e, true) b
  outer e b := R.outer (e, true) b
  legal := fun ⟨_, _, h⟩ => R.legal h
  cover := fun h => let ⟨b, k⟩ := R.cover h; ⟨_, b, rfl, k⟩
  apart := fun ⟨_, i, h⟩ ⟨_, j, k⟩ => i.symm.trans ((congrArg _ (R.apart h k)).trans j)
  inner_mem e b := ⟨.corridor (e, true), rfl, R.inner_mem (e, true) b⟩
  outer_mem := by
    intro e b
    cases b with
    | false => exact ⟨.station (.inr e), rfl, R.outer_mem (e, true) false⟩
    | true => exact ⟨.station (.inl (G.head e)), rfl, R.outer_mem (e, true) true⟩
  mouth e b := R.mouth (e, true) b
  sound := by
    rintro a a' c d ⟨b, rfl, h⟩ ⟨b', rfl, k⟩ n
    have first : ∀ e b, joinTo G (.corridor (e, false)) = joinTo G (.station ((halved G).tip (e, false) b)) := by
      intro e b; cases b <;> rfl
    rcases R.sound h k n with e | ⟨⟨e, t⟩, b, rfl, rfl⟩ | ⟨⟨e, t⟩, b, rfl, rfl⟩
    · exact .inl (congrArg _ e)
    · cases t with
      | true => exact .inr (.inl ⟨e, b, rfl, rfl⟩)
      | false =>
        rw [R.apart h (R.inner_mem (e, false) b), R.apart k (R.outer_mem (e, false) b)]
        exact .inl (first e b)
    · cases t with
      | true => exact .inr (.inr ⟨e, b, rfl, rfl⟩)
      | false =>
        rw [R.apart h (R.outer_mem (e, false) b), R.apart k (R.inner_mem (e, false) b)]
        exact .inl (first e b).symm
  ends e := R.ends (e, true)

theorem join_sharp (sym : ∀ {a b}, adj a b → adj b a) {R : Reading adj P (halved G)} (sh : R.Sharp) :
    (join R).Sharp := by
  refine ⟨?_, sh.flat⟩
  -- a step between two places belongs to an end of an edge
  have step : ∀ {e b' c d b}, R.cells (.corridor (e, b')) c → R.cells (.station b) d → adj c d →
      ∃ t, c = R.inner (e, b') t ∧ d = R.outer (e, b') t ∧ b = (halved G).tip (e, b') t := by
    intro e b' c d b h k n
    rcases R.sound h k n with e | ⟨f, t, rfl, rfl⟩ | ⟨f, t, rfl, rfl⟩
    · cases e
    · have := Place.corridor.inj (R.apart h (R.inner_mem f t))
      subst this
      exact ⟨t, rfl, rfl, Place.station.inj (R.apart k (R.outer_mem _ t))⟩
    cases R.apart h (R.outer_mem f t)
  intro a
  cases a with
  | corridor e =>
    refine (sh.tree (.corridor (e, true))).congr (fun c => ?_) fun _ _ _ _ => Iff.rfl
    constructor
    · exact fun h => ⟨.corridor (e, true), rfl, h⟩
    rintro ⟨b, i, h⟩
    match b, i, h with
    | .station (.inl v), i, _ => cases i
    | .station (.inr f), i, _ => cases i
    | .corridor (f, false), i, _ => cases i
    | .corridor (f, true), i, h => cases i; exact h
  | station v =>
    let B : { e : G.E // G.tail e = v } → X → Prop := fun e c =>
      R.cells (.corridor (e.val, false)) c ∨ R.cells (.station (.inr e.val)) c
    have tree : ∀ e, Tree adj (B e) := by
      intro e
      refine Tree.glue sym (sh.tree _) (sh.tree _) (R.inner_mem (e.val, false) true)
        (R.outer_mem (e.val, false) true) (R.mouth (e.val, false) true)
        (fun h k => by cases R.apart h k) fun h k n => ?_
      obtain ⟨t, h1, h2, h3⟩ := step h k n
      cases t with
      | true => exact ⟨h1, h2⟩
      | false => cases h3
    have key := Tree.star (A := R.cells (.station (.inl v))) (B := B) sym (sh.tree _) tree
      (fun e => R.outer (e.val, false) false) (fun e => R.inner (e.val, false) false)
      (fun e => by
        have := R.outer_mem (e.val, false) false
        rwa [show (halved G).tip (e.val, false) false = .inl v from congrArg Sum.inl e.property] at this)
      (fun e => .inl (R.inner_mem (e.val, false) false)) (fun e => sym (R.mouth (e.val, false) false))
      (fun {e c} h k => by rcases k with k | k <;> cases R.apart h k)
      (fun {e f c} h k => by
        apply Subtype.ext
        rcases h with h | h <;> rcases k with k | k <;> have i := R.apart h k
        · exact congrArg Prod.fst (Place.corridor.inj i)
        · cases i
        · cases i
        exact Sum.inr.inj (Place.station.inj i))
      (fun {e c d} h k n => by
        rcases k with k | k
        · obtain ⟨t, h1, h2, h3⟩ := step k h (sym n)
          cases t with
          | false => exact ⟨h2, h1⟩
          | true => cases h3
        rcases R.sound h k n with e | ⟨f, t, rfl, rfl⟩ | ⟨f, t, rfl, rfl⟩
        · cases e
        · cases R.apart h (R.inner_mem f t)
        cases R.apart k (R.inner_mem f t))
      (fun {e f c d} h k n => by
        apply Subtype.ext
        rcases h with h | h <;> rcases k with k | k
        · rcases R.sound h k n with i | ⟨f, t, rfl, rfl⟩ | ⟨f, t, rfl, rfl⟩
          · exact congrArg Prod.fst (Place.corridor.inj i)
          · cases R.apart k (R.outer_mem f t)
          cases R.apart h (R.outer_mem f t)
        · obtain ⟨t, _, _, i⟩ := step h k n
          cases t with
          | false => cases i
          | true => exact (Sum.inr.inj i).symm
        · obtain ⟨t, _, _, i⟩ := step k h (sym n)
          cases t with
          | false => cases i
          | true => exact Sum.inr.inj i
        rcases R.sound h k n with i | ⟨f, t, rfl, rfl⟩ | ⟨f, t, rfl, rfl⟩
        · exact Sum.inr.inj (Place.station.inj i)
        · cases R.apart h (R.inner_mem f t)
        cases R.apart k (R.inner_mem f t))
    refine key.congr (fun c => ?_) fun _ _ _ _ => Iff.rfl
    constructor
    · rintro (h | ⟨⟨e, rfl⟩, h | h⟩)
      · exact ⟨.station (.inl v), rfl, h⟩
      · exact ⟨.corridor (e, false), rfl, h⟩
      exact ⟨.station (.inr e), rfl, h⟩
    rintro ⟨b, i, h⟩
    match b, i, h with
    | .station (.inl w), i, h => cases i; exact .inl h
    | .station (.inr f), i, h => exact .inr ⟨⟨f, Place.station.inj i⟩, .inr h⟩
    | .corridor (f, false), i, h => exact .inr ⟨⟨f, Place.station.inj i⟩, .inl h⟩
    | .corridor (f, true), i, _ => cases i

end Join

/-! ## The theorems -/

/-- **Tables.** Take a table with `p` columns and `q` rows and any set of marked entries. The
    machine with the three faces below has one station for every row and column and one corridor for
    every mark, and nothing else. All three faces are in one piece. Only the third one depends on the
    marks. -/
theorem table_cube (p q : Nat) (hp : 0 < p) (hq : 0 < q) (M : Fin p → Fin q → Prop) :
    OnePiece (2 * p + 3) (4 * p - 1) (Teeth p) ∧ OnePiece (2 * p + 3) (3 * q - 1) (Fingers p q) ∧
    OnePiece (4 * p - 1) (3 * q - 1) (Pockets p q (mark M)) ∧
    ∃ R : Reading Near (Legal (Teeth p) (Fingers p q) (Pockets p q (mark M))) (table M), R.Sharp :=
  ⟨teeth_whole, fingers_whole (by omega) (by omega), pockets_whole (by omega) _, reading M, sharp hp hq M⟩

/-- **Every graph without loops, in which no two edges have the same start and the same end, from
    three flat faces in one piece.** With `n` vertices the three bars have `2n + 3`, `4n - 1` and
    `3n - 1` positions. The first two faces depend on `n` only. Every simple graph is of this
    kind, and two parallel edges are allowed when they are drawn in opposite directions. -/
theorem whole_faces (n m : Nat) (hn : 0 < n) (tail head : Fin m → Fin n)
    (loopless : ∀ e, tail e ≠ head e) (once : ∀ e f, tail e = tail f → head e = head f → e = f) :
    OnePiece (2 * n + 3) (4 * n - 1) (Teeth n) ∧ OnePiece (2 * n + 3) (3 * n - 1) (Fingers n n) ∧
    ∃ Ryz : Int → Int → Prop, OnePiece (4 * n - 1) (3 * n - 1) Ryz ∧
      ∃ R : Reading Near (Legal (Teeth n) (Fingers n n) Ryz) (finite n m tail head), R.Sharp := by
  let S := strands (G := finite n m tail head) (N := n) id (fun _ _ h => h) (fun a => ⟨a, rfl⟩) loopless once
  obtain ⟨h1, h2, h3, R, sh⟩ := table_cube n n hn hn (drawn (G := finite n m tail head) id)
  exact ⟨h1, h2, _, h3, S.merge R, S.merge_sharp Near.symm sh⟩

/-- **Every finite graph**, also with loops and parallel edges. With `n` vertices and `m` edges the
    table gets `n + m` columns and rows, one for each vertex and one for the middle of each edge. -/
theorem every_graph (n m : Nat) (hn : 0 < n) (tail head : Fin m → Fin n) :
    let N : Nat := n + m
    OnePiece (2 * N + 3) (4 * N - 1) (Teeth N) ∧ OnePiece (2 * N + 3) (3 * N - 1) (Fingers N N) ∧
    ∃ Ryz : Int → Int → Prop, OnePiece (4 * N - 1) (3 * N - 1) Ryz ∧
      ∃ R : Reading Near (Legal (Teeth N) (Fingers N N) Ryz) (finite n m tail head), R.Sharp := by
  intro N
  let G := finite n m tail head
  let name : (halved G).V → Fin N := fun v => match v with
    | .inl v => Fin.castAdd m v
    | .inr e => Fin.natAdd n e
  have inj : ∀ v w, name v = name w → v = w := by
    intro v w h
    have h := congrArg Fin.val h
    match v, w, h with
    | .inl v, .inl w, h => exact congrArg Sum.inl (Fin.ext h)
    | .inl v, .inr e, h => have h : v.val = n + e.val := h; have := v.isLt; omega
    | .inr e, .inl v, h => have h : n + e.val = v.val := h; have := v.isLt; omega
    | .inr e, .inr f, h => have h : n + e.val = n + f.val := h; exact congrArg Sum.inr (Fin.ext (by omega))
  have onto : ∀ a, ∃ v, name v = a := by
    intro a
    by_cases h : a.val < n
    · exact ⟨.inl ⟨a.val, h⟩, Fin.ext rfl⟩
    exact ⟨.inr ⟨a.val - n, by have := a.isLt; omega⟩, Fin.ext (by show n + (a.val - n) = a.val; omega)⟩
  have loopless : ∀ e, (halved G).tail e ≠ (halved G).head e := by
    rintro ⟨e, b⟩ h
    cases b <;> cases h
  have once : ∀ e f, (halved G).tail e = (halved G).tail f → (halved G).head e = (halved G).head f → e = f := by
    rintro ⟨e, b⟩ ⟨f, c⟩ h k
    cases b <;> cases c
    · cases k; rfl
    · cases h
    · cases h
    · cases h; rfl
  let S := strands name inj onto loopless once
  obtain ⟨h1, h2, h3, R, sh⟩ := table_cube N N (by omega) (by omega) (drawn name)
  exact ⟨h1, h2, _, h3, join (S.merge R), join_sharp Near.symm (S.merge_sharp Near.symm sh)⟩

/-- **Every simple graph, in elementary words.** Let `adj` say which of `n` vertices are joined. There
    are three faces in one piece and a nonempty set of legal poses for each vertex. The sets are
    disjoint. A player gets from the set of `u` to the set of `v` without entering a third set exactly
    when `u = v` or `u` and `v` are joined. -/
theorem simple_plain (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Prop) (sym : ∀ u v, adj u v → adj v u) :
    ∃ (Ryz : Int → Int → Prop) (station : Fin n → Pos → Prop),
      (OnePiece (2 * n + 3) (4 * n - 1) (Teeth n) ∧ OnePiece (2 * n + 3) (3 * n - 1) (Fingers n n) ∧
        OnePiece (4 * n - 1) (3 * n - 1) Ryz) ∧
      (∀ v, ∃ c, station v c) ∧
      (∀ v c, station v c → Legal (Teeth n) (Fingers n n) Ryz c) ∧
      (∀ v w c, station v c → station w c → v = w) ∧
      ∀ u v c d, station u c → station v d →
        (Path Near (fun x => Legal (Teeth n) (Fingers n n) Ryz x ∧
            ∀ w, station w x → w = u ∨ w = v) c d ↔ u = v ∨ adj u v) := by
  let G : Graph := ⟨Fin n, { e : Fin n × Fin n // adj e.1 e.2 ∧ e.1 < e.2 }, fun e => e.val.1, fun e => e.val.2⟩
  let S := strands (G := G) (N := n) id (fun _ _ h => h) (fun a => ⟨a, rfl⟩)
    (fun e h => Fin.ne_of_lt e.property.2 h) fun _ _ h k => Subtype.ext (Prod.ext h k)
  obtain ⟨h1, h2, h3, R', sh'⟩ := table_cube n n hn hn (drawn (G := G) id)
  let R := S.merge R'
  have ex : R.Exact := (S.merge_sharp Near.symm sh').exact Near.symm
  refine ⟨_, fun v => R.cells (.station v), ⟨h1, h2, h3⟩, fun v => (ex.simple _).some,
    fun _ _ h => R.legal h, fun _ _ _ h k => Place.station.inj (R.apart h k), fun u v c d h k => ?_⟩
  refine (R.neighbours ex Near.symm h k).trans ⟨?_, ?_⟩
  · rintro (h | ⟨⟨e, a, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact .inl h
    · exact .inr a
    exact .inr (sym _ _ a)
  rintro (h | h)
  · exact .inl h
  rcases Nat.lt_trichotomy u.val v.val with l | l | l
  · exact .inr ⟨⟨(u, v), h, l⟩, .inl ⟨rfl, rfl⟩⟩
  · exact .inl (Fin.ext l)
  exact .inr ⟨⟨(v, u), sym _ _ h, l⟩, .inr ⟨rfl, rfl⟩⟩

/-! ## Examples: the hypotheses can hold -/

/-- A triangle, in a box of `9` by `11` by `8` positions. -/
example : OnePiece 9 11 (Teeth 3) ∧ OnePiece 9 8 (Fingers 3 3) ∧
    ∃ Ryz : Int → Int → Prop, OnePiece 11 8 Ryz ∧
      ∃ R : Reading Near (Legal (Teeth 3) (Fingers 3 3) Ryz)
        (finite 3 3 (fun e => e) fun e => if e = 2 then 0 else e + 1), R.Sharp :=
  whole_faces 3 3 (by decide) _ _ (by decide) (by decide)

/-- A marked pair of one column and one row opens the pocket, an unmarked pair leaves it closed. -/
example : Legal (Teeth 1) (Fingers 1 1) (Pockets 1 1 fun _ _ => True) ⟨1, 0, 1⟩ ∧
    ¬ Legal (Teeth 1) (Fingers 1 1) (Pockets 1 1 fun _ _ => False) ⟨1, 0, 1⟩ := by
  constructor
  · refine ⟨.inr ⟨by decide, by decide, 0, by decide, by decide, .inl (by decide)⟩, ?_, ?_⟩
    · exact ⟨by decide, by decide, by decide, by decide, .inr (.inr (.inl (by decide)))⟩
    exact ⟨by decide, by decide, by decide, by decide, .inr (.inr ⟨by decide, by decide, by decide, trivial⟩)⟩
  rintro ⟨_, _, h⟩
  unfold Pockets at h
  simp at h

end PocketCube

#print axioms PocketCube.table_cube
#print axioms PocketCube.whole_faces
#print axioms PocketCube.every_graph
#print axioms PocketCube.simple_plain
