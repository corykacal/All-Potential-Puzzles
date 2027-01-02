import GridMotion
import UniversalBox

/-!
# The one box moved smoothly and printed with gaps

WORK IN PROGRESS. Everything in this file is proved. The final statement about the printed box is
not in the file yet.

UniversalBox.lean proves that one box becomes every puzzle on `n` pieces with two places each when
only its key is swapped. It counts in whole cells, and its parts move one cell at a time. A real box
is moved smoothly, and its parts are printed a little smaller than their cells, so that they can
slide. GridMotion.lean shows for solids in general that smooth motion and small gaps reach nothing
new. This file joins the two results.

What is proved:
* `legal_grid`: for any finite or infinite set of solids, an arrangement is legal in the sense of
  GridMotion.lean exactly when no two pieces share a cell in the sense of UniversalBox.lean.
* `walk_iff_play`: for the box with its walls held still, the walks of GridMotion.lean and the plays
  of UniversalBox.lean join the same arrangements. The held walls are the three layers of the box.
* `real_steps`: take a motion with play between any two real arrangements, not only whole ones.
  If one gap for every moving part and one more add up to less than one cell, then whole steps join
  the rounded ends.
* `trim_piece`: cut every cube into `m` small cubes per side and take a skin of `t` small cubes off
  a connected piece. What is left is still one piece when `2 * t < m`.
* `trims_snug`: trimmed pieces do not meet exactly when the planned pieces reach into each other by
  at most their two skins. So the trimmed pieces have a simple exact rule at every real place.
* `straighten`: any real arrangement of the trimmed pieces can be pushed straight to the rounded
  arrangement of whole places.
* `print_glide`: any parts that stay inside their planned pieces and fill the middle of every cube
  move between whole places exactly as the planned pieces do in whole steps. Walls may be held.
* `near_iff_whole`: for trimmed pieces the same is true between arrangements that lie within `e` of
  whole places, when `2 * e` and one gap are less than a cube.
* `trims_reach`: trimmed pieces never get to a place from which they cannot be pushed straight to
  whole places that the planned pieces reach.
* `steps_print`, `spread_print`: the printed parts go together in the same order as the planned ones.

Unfinished. Still open: the one statement for the printed parts of the box. Next step: the list of
its pieces, and the joined statement `printed_box`.
-/

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

/-! ## Places as numbers along three axes -/

/-- The three directions of space. -/
inductive Axis where
  | x
  | y
  | z

/-- The cells of a piece in the form that GridMotion.lean uses. -/
def solid {P : Type} (piece : P → Cells) (p : P) (c : Axis → Int) : Prop :=
  piece p (c .x) (c .y) (c .z)

/-- The places of the pieces as numbers, one for each axis. -/
def grid {P : Type} (a : P → Place) (p : P) : Axis → Int
  | .x => (a p).x
  | .y => (a p).y
  | .z => (a p).z

/-- The way back from numbers to places. -/
def back {P : Type} (g : P → Axis → Int) (p : P) : Place := ⟨g p .x, g p .y, g p .z⟩

theorem grid_back {P : Type} (g : P → Axis → Int) : grid (back g) = g := by
  funext p i
  cases i <;> rfl

theorem back_grid {P : Type} (a : P → Place) : back (grid a) = a := rfl

/-- Both files mean the same by a legal arrangement. -/
theorem legal_grid {P : Type} {piece : P → Cells} {a : P → Place} :
    GridMotion.Legal (solids (solid piece)) (grid a) ↔ UniversalBox.Clear piece a := by
  rw [GridMotion.legal_whole]
  constructor
  · intro h p q ne x y z hp hq
    refine h p q
      (fun | .x => x - (a p).x | .y => y - (a p).y | .z => z - (a p).z)
      (fun | .x => x - (a q).x | .y => y - (a q).y | .z => z - (a q).z) ne hp hq fun c => ?_
    cases c <;> simp only [grid] <;> omega
  · intro h p q c d ne hp hq same
    have sx := same .x
    have sy := same .y
    have sz := same .z
    simp only [grid] at sx sy sz
    refine h p q ne (c .x + (a p).x) (c .y + (a p).y) (c .z + (a p).z) ?_ ?_
    · rwa [Int.add_sub_cancel, Int.add_sub_cancel, Int.add_sub_cancel]
    · rw [show c .x + (a p).x - (a q).x = d .x by omega,
        show c .y + (a p).y - (a q).y = d .y by omega,
        show c .z + (a p).z - (a q).z = d .z by omega]
      exact hq

/-! ## Whole steps as pushes -/

/-- Some pieces of `M` move by one cell in one common direction. All other pieces stay. -/
def Push {P : Type} (M : P → Prop) (a b : P → Place) : Prop :=
  ∃ dx dy dz : Int, dx.natAbs + dy.natAbs + dz.natAbs = 1 ∧
    ∀ p, b p = a p ∨ (M p ∧ b p = ⟨(a p).x + dx, (a p).y + dy, (a p).z + dz⟩)

open Classical in
/-- A whole step of GridMotion.lean is a push. -/
theorem step_push {P : Type} {M : P → Prop} {a : P → Place} {h : P → Axis → Int}
    (s : Step M (grid a) h) : Push M a (back h) := by
  obtain ⟨S, i, e, unit, _, only, go, rest⟩ := s
  let d : Axis → Int := fun j => if j = i then e else 0
  have same : d i = e := if_pos rfl
  have other : ∀ j, j ≠ i → d j = 0 := fun j ne => if_neg ne
  refine ⟨d .x, d .y, d .z, ?_, fun p => ?_⟩
  · cases i with
    | x => rw [same, other .y nofun, other .z nofun]; omega
    | y => rw [same, other .x nofun, other .z nofun]; omega
    | z => rw [same, other .x nofun, other .y nofun]; omega
  · by_cases s : S p
    · have move : ∀ j, h p j = grid a p j + d j := by
        intro j
        by_cases ne : j = i
        · rw [ne, same, go p s]
        · rw [other j ne, rest p j fun _ => ne, Int.add_zero]
      refine .inr ⟨only p s, ?_⟩
      show (⟨h p .x, h p .y, h p .z⟩ : Place) = _
      rw [move, move, move]
      rfl
    · have stay : ∀ j, h p j = grid a p j := fun j => rest p j fun t => (s t).elim
      refine .inl ?_
      show (⟨h p .x, h p .y, h p .z⟩ : Place) = _
      rw [stay, stay, stay]
      rfl

/-- A push is a whole step of GridMotion.lean, if anything moves. -/
theorem push_step {P : Type} {M : P → Prop} {a b : P → Place} (s : Push M a b) :
    b = a ∨ Step M (grid a) (grid b) := by
  obtain ⟨dx, dy, dz, unit, move⟩ := s
  by_cases same : ∀ p, b p = a p
  · exact .inl (funext same)
  obtain ⟨p₀, moved⟩ := Classical.not_forall.1 same
  let d : Axis → Int := fun | .x => dx | .y => dy | .z => dz
  have line : ∃ i, (d i = 1 ∨ d i = -1) ∧ ∀ j, j ≠ i → d j = 0 := by
    by_cases hx : dx = 0
    · by_cases hy : dy = 0
      · refine ⟨.z, show dz = 1 ∨ dz = -1 by omega, fun j ne => ?_⟩
        cases j with
        | x => exact hx
        | y => exact hy
        | z => exact (ne rfl).elim
      · refine ⟨.y, show dy = 1 ∨ dy = -1 by omega, fun j ne => ?_⟩
        cases j with
        | x => exact hx
        | y => exact (ne rfl).elim
        | z => exact show dz = 0 by omega
    · refine ⟨.x, show dx = 1 ∨ dx = -1 by omega, fun j ne => ?_⟩
      cases j with
      | x => exact (ne rfl).elim
      | y => exact show dy = 0 by omega
      | z => exact show dz = 0 by omega
  obtain ⟨i, one, zero⟩ := line
  have go : ∀ p, b p ≠ a p → M p ∧ ∀ j, grid b p j = grid a p j + d j := by
    intro p no
    obtain ⟨m, e⟩ := (move p).resolve_left no
    refine ⟨m, fun j => ?_⟩
    cases j <;> simp only [grid, e, d]
  refine .inr ⟨fun p => b p ≠ a p, i, d i, one, ⟨p₀, moved⟩, fun p s => (go p s).1,
    fun p s => (go p s).2 i, fun p j h => ?_⟩
  by_cases s : b p = a p
  · cases j <;> simp only [grid, s]
  · rw [(go p s).2 j, zero j (h s), Int.add_zero]

/-! ## The closed box -/

section Box

variable {n N : Nat} {room : Cells} {shape : Part n → Cells} {a b c : Part n → Place}

/-- The pieces that the player can push. The three layers of the walls are held. -/
def Loose : Piece n → Prop
  | .part _ => True
  | _ => False

theorem seat (l : Legal room shape a) {p : Part n} {x y z : Int}
    (h : shape p (x - (a p).x) (y - (a p).y) (z - (a p).z)) : room x y z := by
  have := l.1 p _ _ _ h
  rwa [Int.sub_add_cancel, Int.sub_add_cancel, Int.sub_add_cancel] at this

/-- A held piece is a part of the walls. -/
theorem held_walls {p : Piece n} (held : ¬ Loose p) {x y z : Int}
    (h : kit N room shape p (x - (closed a p).x) (y - (closed a p).y) (z - (closed a p).z)) :
    Walls N room x y z := by
  cases p with
  | part p => exact (held trivial).elim
  | base | ring | lid =>
    have := h.1
    simpa only [closed, Int.sub_zero] using this

/-- In a closed box with a legal position inside, no two pieces share a cell. -/
theorem clear_closed (l : Legal room shape a) :
    UniversalBox.Clear (kit N room shape) (closed a) := by
  intro p q ne x y z hp hq
  by_cases lp : Loose p
  · by_cases lq : Loose q
    · cases p with
      | part p => cases q with
        | part q => exact l.2 p q (fun e => ne (congrArg Piece.part e)) x y z hp hq
        | _ => exact lq
      | _ => exact lp
    · cases p with
      | part p => exact (held_walls lq hq).2 (seat l hp)
      | _ => exact lp
  · by_cases lq : Loose q
    · cases q with
      | part q => exact (held_walls lp hp).2 (seat l hq)
      | _ => exact lq
    · cases p <;> cases q <;> first
        | exact ne rfl
        | exact lp trivial
        | exact lq trivial
        | (have := hp.2
           have := hq.2
           simp only [closed] at *
           omega)

/-- If the parts are inside the block and touch no layer, then they are inside the room. -/
theorem legal_of_clear (h : UniversalBox.Clear (kit N room shape) (closed a))
    (near : ∀ p x y z, shape p x y z → (x + (a p).x).natAbs ≤ N ∧ (y + (a p).y).natAbs ≤ N ∧
      (z + (a p).z).natAbs ≤ N) : Legal room shape a := by
  refine ⟨fun p x y z hp => Classical.byContradiction fun out => ?_,
    fun p q ne => h (.part p) (.part q) fun e => ne (Piece.part.inj e)⟩
  have b := near p x y z hp
  have here : kit N room shape (.part p) (x + (a p).x - (closed a (.part p)).x)
      (y + (a p).y - (closed a (.part p)).y) (z + (a p).z - (closed a (.part p)).z) := by
    simpa only [closed, kit, Int.add_sub_cancel] using hp
  have wall : ∀ q : Piece n, (kit N room shape q (x + (a p).x) (y + (a p).y) (z + (a p).z)) →
      (∀ r, q ≠ .part r) → False := by
    intro q hq no
    refine h (.part p) q (fun e => no p e.symm) _ _ _ here ?_
    cases q with
    | part r => exact (no r rfl).elim
    | _ => simpa only [closed, Int.sub_zero] using hq
  by_cases low : z + (a p).z ≤ -1
  · exact wall .base ⟨⟨b, out⟩, by omega, low⟩ fun _ => nofun
  · by_cases mid : z + (a p).z ≤ 2
    · exact wall .ring ⟨⟨b, out⟩, by omega, mid⟩ fun _ => nofun
    · exact wall .lid ⟨⟨b, out⟩, by omega, by omega⟩ fun _ => nofun

/-! ## Whole steps are plays -/

theorem closed_inj {b : Part n → Place} (h : closed a = closed b) : a = b :=
  funext fun p => congrFun h (.part p)

/-- A push of the loose pieces is a slide of the parts. -/
theorem push_slide {c : Piece n → Place} (s : Push Loose (closed a) c) :
    ∃ b, c = closed b ∧ Slide a b := by
  obtain ⟨dx, dy, dz, unit, move⟩ := s
  refine ⟨fun p => c (.part p), funext fun q => ?_, dx, dy, dz, unit, fun p => ?_⟩
  · cases q with
    | part p => rfl
    | _ => exact (move _).elim id fun h => h.1.elim
  · exact (move (.part p)).elim .inl fun h => .inr h.2

theorem slide_push {b : Part n → Place} (s : Slide a b) : Push Loose (closed a) (closed b) := by
  obtain ⟨dx, dy, dz, unit, move⟩ := s
  refine ⟨dx, dy, dz, unit, fun q => ?_⟩
  cases q with
  | part p => exact (move p).elim .inl fun h => .inr ⟨trivial, h⟩
  | _ => exact .inl rfl

theorem abs_next {u v d : Int} (h : (u + v).natAbs < N) (one : d.natAbs ≤ 1) :
    (u + (v + d)).natAbs ≤ N := by
  omega

/-- Every walk of the loose pieces in the closed box is a play. -/
theorem walk_play
    (inner : ∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N)
    (l : Legal room shape a) {k : Nat} {h : Piece n → Axis → Int}
    (w : Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k h) :
    ∃ c, h = grid (closed c) ∧ ∃ j, Play room shape a j c := by
  induction w with
  | stay _ => exact ⟨a, rfl, 0, .stay l⟩
  | @step _ h h' _ s ok ih =>
    obtain ⟨c, rfl, j, play⟩ := ih
    obtain ⟨d, e, slide⟩ := push_slide (step_push s)
    have e : h' = grid (closed d) := (grid_back h').symm.trans (congrArg grid e)
    subst e
    have lc : Legal room shape c := by cases play <;> assumption
    have ld : Legal room shape d := by
      refine legal_of_clear (legal_grid.1 ok) fun p x y z hp => ?_
      have b := inner _ _ _ (lc.1 p x y z hp)
      obtain ⟨dx, dy, dz, unit, move⟩ := slide
      rcases move p with e | e <;> rw [e]
      · exact ⟨Nat.le_of_lt b.1, Nat.le_of_lt b.2.1, Nat.le_of_lt b.2.2⟩
      · exact ⟨abs_next b.1 (by omega), abs_next b.2.1 (by omega), abs_next b.2.2 (by omega)⟩
    refine ⟨d, rfl, ?_⟩
    by_cases see : ∃ i, d (.plate i) ≠ c (.plate i)
    · exact ⟨j + 1, .visible play slide ld see⟩
    · exact ⟨j, .hidden play slide ld fun i =>
        Classical.byContradiction fun no => see ⟨i, no⟩⟩

/-- The whole walks of the loose pieces in the closed box are exactly the plays. -/
theorem walk_iff_play
    (inner : ∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N)
    (l : Legal room shape a) {b : Part n → Place} :
    (∃ k, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k
      (grid (closed b))) ↔ ∃ k, Play room shape a k b := by
  constructor
  · rintro ⟨k, w⟩
    obtain ⟨c, e, j, play⟩ := walk_play inner l w
    rw [closed_inj (congrArg back e)]
    exact ⟨j, play⟩
  · rintro ⟨k, play⟩
    have next : ∀ {c d : Part n → Place}, (∃ k, Walk (solids (solid (kit N room shape)))
        (Step Loose) (grid (closed a)) k (grid (closed c))) → Slide c d → Legal room shape d →
        ∃ k, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k
          (grid (closed d)) := by
      rintro c d ⟨k, w⟩ slide ok
      rcases push_step (slide_push slide) with e | s
      · rw [e]
        exact ⟨k, w⟩
      · exact ⟨k + 1, .step w s (legal_grid.2 (clear_closed ok))⟩
    induction play with
    | stay _ => exact ⟨0, .stay (legal_grid.2 (clear_closed l))⟩
    | hidden _ slide ok _ ih => exact next ih slide ok
    | visible _ slide ok _ ih => exact next ih slide ok

end Box

/-! ## Real places -/

section Real

open GridMotion (Line Legal Joint Motion Rules Near Bond mark snap loose connect
  snap_joint snap_near snap_cells glide_motion clear_exists legal_solids legal_loose whole_mark)
open GridMotion.Line (le shift whole whole_mono)

theorem near_self {T : Type} [Line T] (t : T) : Near t t := by
  have h := Line.shift_le t (show (0 : Int) ≤ 1 by omega)
  rw [Line.shift_zero] at h
  exact ⟨h, h⟩

variable {P A T : Type}

/-- Take any motion with play, from any place to any place. One shift for every axis and rounding
down gives a walk of whole steps without play. The shifts at the start and at the end are free, as
long as no part is too close to a cell border. -/
theorem real_steps [Line T] {axes : List A} (all : ∀ x, x ∈ axes) {movers : List P}
    {M : P → Prop} (cover : ∀ p, M p → p ∈ movers) {N r : Int} (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < N) {R : Rules P A} {a b : P → A → T}
    {g : P → A → Int} (seat : ∀ p, ¬ M p → a p = cells N g p) {n : Nat}
    (motion : Motion (loose N r R) M a n b) {s : A → Int} (c : GridMotion.Clear N r s a) :
    (∀ p, ¬ M p → b p = cells N g p) ∧
      ∀ s', GridMotion.Clear N r s' b → ∃ k, Walk R (Step M) (snap N s a) k (snap N s' b) := by
  have pos : 0 < N := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega
  induction motion with
  | stay ok =>
    refine ⟨seat, fun s' c' => ?_⟩
    have j : Joint (loose N r R) a a := fun D hD =>
      let ⟨b, hb, u⟩ := ok D hD
      ⟨b, hb, u, u⟩
    obtain ⟨k, _, w⟩ := connect (M := M) all (snap_joint pos c c' j)
      (fun p x => ⟨snap_near nonneg c c' (near_self _), snap_near nonneg c' c (near_self _)⟩)
      fun p np => (snap_cells nonneg c' (seat p np)).trans (snap_cells nonneg c (seat p np)).symm
    exact ⟨k, w⟩
  | @small _ b b' _ j near still ih =>
    obtain ⟨seatb, ih⟩ := ih
    have seat' : ∀ p, ¬ M p → b' p = cells N g p := fun p np => (still p np).trans (seatb p np)
    refine ⟨seat', fun s' c' => ?_⟩
    obtain ⟨s₁, c₁⟩ := clear_exists cover nonneg small seatb
    obtain ⟨i, w₁⟩ := ih s₁ c₁
    obtain ⟨k, _, w₂⟩ := connect (M := M) all (snap_joint pos c₁ c' j)
      (fun p x => ⟨snap_near nonneg c₁ c' (near p x), snap_near nonneg c' c₁ ⟨(near p x).2, (near p x).1⟩⟩)
      fun p np => (snap_cells nonneg c' (seat' p np)).trans (snap_cells nonneg c₁ (seatb p np)).symm
    exact ⟨i + k, w₁.trans w₂⟩

end Real

/-! ## Cutting every cube into smaller cubes

Cut every cube of a planned piece into `m` small cubes per side. The small cube at `c` lies in the
large cube at `c / m`. -/

theorem cube_spec {m : Int} (pos : 0 < m) (c : Int) : m * (c / m) ≤ c ∧ c < m * (c / m) + m := by
  have := Int.emod_nonneg c (by omega : m ≠ 0)
  have := Int.emod_lt_of_pos c pos
  have := Int.ediv_add_emod c m
  omega

theorem cube_eq {m c q : Int} (h : m * q ≤ c ∧ c < m * q + m) : c / m = q :=
  ((Int.ediv_emod_unique (by omega : 0 < m)).2
    ⟨(by omega : c - m * q + m * q = c), by omega, by omega⟩).1

theorem cube_up {m c q : Int} (h : m * q + m ≤ c ∧ c < m * q + m + m) : c / m = q + 1 :=
  cube_eq (by rw [Int.mul_add, Int.mul_one]; exact h)

theorem cube_down {m c q : Int} (h : m * q - m ≤ c ∧ c < m * q) : c / m = q - 1 :=
  cube_eq (by rw [Int.mul_sub, Int.mul_one]; omega)

/-- A piece without its skin. A small cube stays when every small cube within `t` steps along every
axis belongs to the planned piece. So the print keeps the distance `t` from everything outside. -/
def trim (m t : Int) (C : Cells) : Cells := fun x y z =>
  ∀ i j k, (-t ≤ i ∧ i ≤ t) → (-t ≤ j ∧ j ≤ t) → (-t ≤ k ∧ k ≤ t) →
    C ((x + i) / m) ((y + j) / m) ((z + k) / m)

theorem trim_inside {m t : Int} (low : 0 ≤ t) {C : Cells} {x y z : Int} (h : trim m t C x y z) :
    C (x / m) (y / m) (z / m) := by
  have := h 0 0 0 (by omega) (by omega) (by omega)
  rwa [Int.add_zero, Int.add_zero, Int.add_zero] at this

theorem trim_filled {m t : Int} {C : Cells} {a b c : Int} (h : C a b c) {x y z : Int}
    (hx : m * a + t ≤ x ∧ x < m * a + m - t) (hy : m * b + t ≤ y ∧ y < m * b + m - t)
    (hz : m * c + t ≤ z ∧ z < m * c + m - t) : trim m t C x y z := fun i j k hi hj hk => by
  rw [cube_eq (q := a) (by omega), cube_eq (q := b) (by omega), cube_eq (q := c) (by omega)]
  exact h

/-! ## A trimmed piece is still one piece -/

/-- Walk inside one cube towards its home point `m * q + t`. Whatever lies within the skin of the
new point lies in the same large cube as something within the skin of the old point. -/
theorem same_cube {m t x u i : Int} (low : 0 ≤ t) (thick : 2 * t < m) (hi : -t ≤ i ∧ i ≤ t)
    (mid : (x ≤ u ∧ u ≤ m * (x / m) + t) ∨ (m * (x / m) + t ≤ u ∧ u ≤ x)) :
    ∃ j, (-t ≤ j ∧ j ≤ t) ∧ (x + j) / m = (u + i) / m := by
  have s := cube_spec (by omega : 0 < m) x
  by_cases below : u + i < m * (x / m)
  · exact ⟨i, hi, (cube_down (q := x / m) (by omega)).trans (cube_down (by omega)).symm⟩
  · by_cases above : m * (x / m) + m ≤ u + i
    · exact ⟨i, hi, (cube_up (q := x / m) (by omega)).trans (cube_up (by omega)).symm⟩
    · refine ⟨0, by omega, ?_⟩
      rw [Int.add_zero]
      exact (cube_eq (by omega)).symm

/-- On the straight line between the home points of two neighbouring cubes nothing but these two
cubes lies within the skin. -/
theorem two_cubes {m t p q u i : Int} (thick : 2 * t < m) (hi : -t ≤ i ∧ i ≤ t)
    (next : q = p + 1 ∨ q = p - 1)
    (mid : (m * p + t ≤ u ∧ u ≤ m * q + t) ∨ (m * q + t ≤ u ∧ u ≤ m * p + t)) :
    (u + i) / m = p ∨ (u + i) / m = q := by
  rcases next with rfl | rfl
  · rw [Int.mul_add, Int.mul_one] at mid
    by_cases c : u + i < m * p + m
    · exact .inl (cube_eq (by omega))
    · exact .inr (cube_up (by omega))
  · rw [Int.mul_sub, Int.mul_one] at mid
    by_cases c : u + i < m * p
    · exact .inr (cube_down (by omega))
    · exact .inl (cube_eq (by omega))

/-- **A connected piece stays connected when its skin is taken off.** The skin may be almost half a
cube thick. This is needed, because pieces may be only one cube thick. -/
theorem trim_piece {m t : Int} (low : 0 ≤ t) (thick : 2 * t < m) {C : Cells} (h : OnePiece C) :
    OnePiece (trim m t C) := by
  have inner : ∀ x y z, trim m t C x y z → Path (trim m t C) ⟨x, y, z⟩
      ⟨m * (x / m) + t, m * (y / m) + t, m * (z / m) + t⟩ := by
    intro x y z hc
    have near : ∀ c, (c ≤ m * (c / m) + t ∧ m * (c / m) + t ≤ m * (c / m) + t) ∨
        (m * (c / m) + t ≤ m * (c / m) + t ∧ m * (c / m) + t ≤ c) := fun c => by omega
    refine (Path.alongX fun u hu i j k hi hj hk => ?_).trans
      ((Path.alongY fun u hu i j k hi hj hk => ?_).trans
        (Path.alongZ fun u hu i j k hi hj hk => ?_))
    · obtain ⟨i', hi', ei⟩ := same_cube low thick hi hu
      rw [← ei]
      exact hc _ _ _ hi' hj hk
    · obtain ⟨i', hi', ei⟩ := same_cube low thick hi (near x)
      obtain ⟨j', hj', ej⟩ := same_cube low thick hj hu
      rw [← ei, ← ej]
      exact hc _ _ _ hi' hj' hk
    · obtain ⟨i', hi', ei⟩ := same_cube low thick hi (near x)
      obtain ⟨j', hj', ej⟩ := same_cube low thick hj (near y)
      obtain ⟨k', hk', ek⟩ := same_cube low thick hk hu
      rw [← ei, ← ej, ← ek]
      exact hc _ _ _ hi' hj' hk'
  have still : ∀ c i, (-t ≤ i ∧ i ≤ t) → (m * c + t + i) / m = c := fun c i hi =>
    cube_eq (by omega)
  have bridge : ∀ {a b : Place}, C a.x a.y a.z → C b.x b.y b.z → Face a b →
      Path (trim m t C) ⟨m * a.x + t, m * a.y + t, m * a.z + t⟩
        ⟨m * b.x + t, m * b.y + t, m * b.z + t⟩ := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ha hb f
    simp only [Face] at f ha hb ⊢
    by_cases hx : x' = x
    · by_cases hy : y' = y
      · subst hx hy
        refine Path.alongZ fun u hu i j k hi hj hk => ?_
        rw [still _ _ hi, still _ _ hj]
        rcases two_cubes thick hk (by omega) hu with e | e <;> rw [e] <;> assumption
      · have hz : z' = z := by omega
        subst hx hz
        refine Path.alongY fun u hu i j k hi hj hk => ?_
        rw [still _ _ hi, still _ _ hk]
        rcases two_cubes thick hj (by omega) hu with e | e <;> rw [e] <;> assumption
    · have hy : y' = y := by omega
      have hz : z' = z := by omega
      subst hy hz
      refine Path.alongX fun u hu i j k hi hj hk => ?_
      rw [still _ _ hj, still _ _ hk]
      rcases two_cubes thick hi (by omega) hu with e | e <;> rw [e] <;> assumption
  have join : ∀ {a b : Place}, Path C a b →
      Path (trim m t C) ⟨m * a.x + t, m * a.y + t, m * a.z + t⟩
        ⟨m * b.x + t, m * b.y + t, m * b.z + t⟩ := by
    intro a b path
    induction path with
    | start ha => exact .start (trim_filled (x := m * a.x + t) (y := m * a.y + t) (z := m * a.z + t) ha
        (by omega) (by omega) (by omega))
    | step p f hc ih => exact ih.trans (bridge p.finish hc f)
  obtain ⟨⟨a, b, c, some⟩, all⟩ := h
  refine ⟨⟨_, _, _, trim_filled some (x := m * a + t) (y := m * b + t) (z := m * c + t)
    (by omega) (by omega) (by omega)⟩, fun p q hp hq => ?_⟩
  exact (inner _ _ _ hp).trans ((join (all ⟨_, _, _⟩ ⟨_, _, _⟩ (trim_inside low hp)
    (trim_inside low hq))).trans (inner _ _ _ hq).symm)

/-! ## Printed pieces

From here to the end of this part the kit is arbitrary. It has any number of pieces of any shape.
Some are held and the others are loose. -/

section Prints

open GridMotion (Line Legal Ride Continuous mark snap loose Bond lower lt)
open GridMotion.Line (le le_trans zero shift shift_zero shift_shift shift_mono shift_le whole
  whole_mono whole_shift)

variable {P T : Type} {m r : Int} {skin : P → Int} {piece print : P → Cells} {M : P → Prop}

/-- Every cube of the planned pieces is cut into `m` small cubes per side. The print of a piece stays
inside the enlarged piece. In every large cube it fills everything except for a skin. The skin may
be different for every piece. It is thinner than half a cube, and the skins of two pieces together
are at most `r` small cubes thick. So rounded corners and edges are allowed. -/
def Printed (m r : Int) (piece print : P → Cells) : Prop :=
  ∃ skin : P → Int,
    (∀ p x y z, print p x y z → piece p (x / m) (y / m) (z / m)) ∧
    (∀ p a b c, piece p a b c → ∀ x y z, (m * a + skin p ≤ x ∧ x < m * a + m - skin p) →
      (m * b + skin p ≤ y ∧ y < m * b + m - skin p) →
      (m * c + skin p ≤ z ∧ z < m * c + m - skin p) → print p x y z) ∧
    (∀ p, 2 * skin p < m) ∧ ∀ p q, p ≠ q → skin p + skin q ≤ r

/-- All pieces without their skins. -/
def trims (m : Int) (skin : P → Int) (piece : P → Cells) : P → Cells := fun p =>
  trim m (skin p) (piece p)

/-- Skins that are never negative and thinner than half a cube. Two of them fill at most the gap. -/
def Skins (m r : Int) (skin : P → Int) : Prop :=
  (∀ p, 0 ≤ skin p ∧ 2 * skin p < m) ∧ ∀ p q, p ≠ q → skin p + skin q ≤ r

/-- Trimmed pieces are an example of printed pieces. -/
theorem trims_printed (s : Skins m r skin) : Printed m r piece (trims m skin piece) :=
  ⟨skin, fun p _ _ _ h => trim_inside (s.1 p).1 h,
    fun _ _ _ _ h _ _ _ hx hy hz => trim_filled h hx hy hz, fun p => (s.1 p).2, s.2⟩

/-- Two pieces reach into each other along an axis by at most their two skins. -/
def Snug [Line T] (m : Int) (skin : P → Int) (piece : P → Cells) (a : P → Axis → T) : Prop :=
  ∀ p q c d, p ≠ q → solid piece p c → solid piece q d →
    ∃ v, le (shift (a p v) (m * (c v + 1))) (shift (a q v) (m * d v + (skin p + skin q))) ∨
      le (shift (a q v) (m * (d v + 1))) (shift (a p v) (m * c v + (skin p + skin q)))

theorem Snug.loose [Line T] (gap : ∀ p q, p ≠ q → skin p + skin q ≤ r) {a : P → Axis → T}
    (h : Snug m skin piece a) : Legal (loose m r (solids (solid piece))) a :=
  GridMotion.legal_loose.2 fun p q c d ne hc hd =>
    have g := gap p q ne
    let ⟨v, o⟩ := h p q c d ne hc hd
    ⟨v, o.imp (fun l => le_trans l (shift_le _ (by omega)))
      fun l => le_trans l (shift_le _ (by omega))⟩

/-- If prints do not meet, then the planned pieces reach into each other by at most the skins. -/
theorem filled_snug [Continuum T] (filled : ∀ p a b c, piece p a b c → ∀ x y z,
      (m * a + skin p ≤ x ∧ x < m * a + m - skin p) →
      (m * b + skin p ≤ y ∧ y < m * b + m - skin p) →
      (m * c + skin p ≤ z ∧ z < m * c + m - skin p) → print p x y z)
    (thick : ∀ p, 2 * skin p < m) {a : P → Axis → T} (ok : Legal (solids (solid print)) a) :
    Snug m skin piece a := by
  intro p q c d ne hc hd
  refine Classical.byContradiction fun none => ?_
  have pick := fun v => GridMotion.overlap (s := a p v) (t := a q v) (D := m * c v) (E := m * d v)
    (thick p) (thick q) (Int.le_refl (skin p + skin q))
    (fun h => none ⟨v, Or.inl (by rwa [Int.mul_add, Int.mul_one])⟩)
    (fun h => none ⟨v, Or.inr (by rwa [Int.mul_add, Int.mul_one])⟩)
  obtain ⟨i, hi⟩ := Classical.axiomOfChoice pick
  obtain ⟨j, hj⟩ := Classical.axiomOfChoice hi
  obtain ⟨v, h | h⟩ := GridMotion.legal_solids.1 ok p q i j ne
    (filled p _ _ _ hc _ _ _ (hj .x).1 (hj .y).1 (hj .z).1)
    (filled q _ _ _ hd _ _ _ (hj .x).2.1 (hj .y).2.1 (hj .z).2.1)
  · exact (hj v).2.2.1 h
  · exact (hj v).2.2.2 h

/-- Two small cubes at the distance zero can be replaced by large cubes that reach far enough into
each other. Only large cubes within the skins of the small cubes are used. -/
theorem large_cubes {c d e f : Int} (he : 0 ≤ e) (hf : 0 ≤ f) (room : 2 * (e + f) < m) :
    ∃ i j, (-e ≤ i ∧ i ≤ e) ∧ (-f ≤ j ∧ j ≤ f) ∧
      c + 1 + m * ((d + j) / m) + (e + f) ≤ d + m * ((c + i) / m) + m ∧
      d + 1 + m * ((c + i) / m) + (e + f) ≤ c + m * ((d + j) / m) + m := by
  have pos : 0 < m := by omega
  have hc := cube_spec pos c
  have hd := cube_spec pos d
  have up : ∀ q : Int, m * (q + 1) = m * q + m := fun q => by rw [Int.mul_add, Int.mul_one]
  have down : ∀ q : Int, m * (q - 1) = m * q - m := fun q => by rw [Int.mul_sub, Int.mul_one]
  by_cases far : (c - m * (c / m)) - (d - m * (d / m)) ≥ m - (e + f)
  · by_cases high : m * (c / m) + m ≤ c + e
    · refine ⟨e, 0, by omega, by omega, ?_⟩
      rw [cube_up (q := c / m) ⟨high, by omega⟩, Int.add_zero, up]
      omega
    · refine ⟨0, -f, by omega, by omega, ?_⟩
      rw [cube_down (c := d + -f) (q := d / m) (by omega), Int.add_zero, down]
      omega
  · by_cases far' : (d - m * (d / m)) - (c - m * (c / m)) ≥ m - (e + f)
    · by_cases high : m * (d / m) + m ≤ d + f
      · refine ⟨0, f, by omega, by omega, ?_⟩
        rw [cube_up (q := d / m) ⟨high, by omega⟩, Int.add_zero, up]
        omega
      · refine ⟨-e, 0, by omega, by omega, ?_⟩
        rw [cube_down (c := c + -e) (q := c / m) (by omega), Int.add_zero, down]
        omega
    · refine ⟨0, 0, by omega, by omega, ?_⟩
      rw [Int.add_zero, Int.add_zero]
      omega

/-- **Trimmed pieces do not meet exactly when the planned pieces reach into each other by at most
their skins.** -/
theorem trims_snug [Continuum T] (s : Skins m r skin) (room : 2 * r < m) {a : P → Axis → T} :
    Legal (solids (solid (trims m skin piece))) a ↔ Snug m skin piece a := by
  constructor
  · exact filled_snug (fun _ _ _ _ h _ _ _ hx hy hz => trim_filled h hx hy hz) fun p => (s.1 p).2
  · intro h
    refine GridMotion.legal_solids.2 fun p q c d ne hc hd => ?_
    have low := (s.1 p).1
    have low' := (s.1 q).1
    have gap := s.2 p q ne
    have pick := fun v => large_cubes (m := m) (c := c v) (d := d v) low low' (by omega)
    obtain ⟨i, hi⟩ := Classical.axiomOfChoice pick
    obtain ⟨j, hj⟩ := Classical.axiomOfChoice hi
    obtain ⟨v, l | l⟩ := h p q (fun v => (c v + i v) / m) (fun v => (d v + j v) / m) ne
      (hc _ _ _ (hj .x).1 (hj .y).1 (hj .z).1) (hd _ _ _ (hj .x).2.1 (hj .y).2.1 (hj .z).2.1)
    · refine ⟨v, Or.inl ?_⟩
      rw [GridMotion.shift_le_shift, Int.mul_add, Int.mul_one] at l
      rw [GridMotion.shift_le_shift]
      have := (hj v).2.2.1
      exact le_trans (shift_le _ (by omega)) l
    · refine ⟨v, Or.inr ?_⟩
      rw [GridMotion.shift_le_shift, Int.mul_add, Int.mul_one] at l
      rw [GridMotion.shift_le_shift]
      have := (hj v).2.2.2
      exact le_trans (shift_le _ (by omega)) l

end Prints

/-! ### Straightening

A position of the trimmed pieces between whole places can be pushed straight to whole places. Every
coordinate moves towards its rounded place, and at any time nothing is farther away than the time
that is left. -/

section Straight

open GridMotion (Line Legal Ride Continuous mark snap loose lower lt Around)
open GridMotion.Line (le le_trans zero shift shift_zero shift_shift shift_mono shift_le whole
  whole_mono whole_shift)

variable {P T : Type} {m r : Int} {skin : P → Int} {piece print : P → Cells} {M : P → Prop}

open Classical in
/-- The upper of two places. -/
noncomputable def upper [Line T] (s t : T) : T := if le s t then t else s

theorem lower_left [Continuum T] (s t : T) : le (lower s t) s := by
  unfold lower
  by_cases c : le s t
  · rw [if_pos c]
    exact GridMotion.le_self _
  · rw [if_neg c]
    exact GridMotion.le_of_lt c

theorem lower_right [Continuum T] (s t : T) : le (lower s t) t := by
  unfold lower
  by_cases c : le s t
  · rwa [if_pos c]
  · rw [if_neg c]
    exact GridMotion.le_self _

theorem le_lower [Continuum T] {u s t : T} (h : le u s) (i : le u t) : le u (lower s t) := by
  unfold lower
  by_cases c : le s t
  · rwa [if_pos c]
  · rwa [if_neg c]

theorem upper_left [Continuum T] (s t : T) : le s (upper s t) := by
  unfold upper
  by_cases c : le s t
  · rwa [if_pos c]
  · rw [if_neg c]
    exact GridMotion.le_self _

theorem upper_right [Continuum T] (s t : T) : le t (upper s t) := by
  unfold upper
  by_cases c : le s t
  · rw [if_pos c]
    exact GridMotion.le_self _
  · rw [if_neg c]
    exact GridMotion.le_of_lt c

theorem upper_cases [Line T] (s t : T) : upper s t = s ∨ upper s t = t := by
  unfold upper
  by_cases c : le s t
  · exact .inr (if_pos c)
  · exact .inl (if_neg c)

theorem lower_cases [Line T] (s t : T) : lower s t = s ∨ lower s t = t := by
  unfold lower
  by_cases c : le s t
  · exact .inl (if_pos c)
  · exact .inr (if_neg c)

/-- The lower of two continuous motions is continuous. -/
theorem continuous_lower [Continuum T] {f g : T → T} (cf : Continuous f) (cg : Continuous g) :
    Continuous fun t => lower (f t) (g t) := by
  refine fun t u => ⟨fun h => ?_, fun h => ?_⟩
  · have a := (cf t u).1 (GridMotion.lt_of_lt_le h (lower_left _ _))
    have b := (cg t u).1 (GridMotion.lt_of_lt_le h (lower_right _ _))
    refine (a.and b).mono fun w h => ?_
    rcases lower_cases (f w) (g w) with e | e <;> dsimp only <;> rw [e]
    · exact h.1
    · exact h.2
  · rcases lower_cases (f t) (g t) with e | e <;> dsimp only at h <;> rw [e] at h
    · exact ((cf t u).2 h).mono fun w h => GridMotion.lt_of_le_lt (lower_left _ _) h
    · exact ((cg t u).2 h).mono fun w h => GridMotion.lt_of_le_lt (lower_right _ _) h

/-- The upper of two continuous motions is continuous. -/
theorem continuous_upper [Continuum T] {f g : T → T} (cf : Continuous f) (cg : Continuous g) :
    Continuous fun t => upper (f t) (g t) := by
  refine fun t u => ⟨fun h => ?_, fun h => ?_⟩
  · rcases upper_cases (f t) (g t) with e | e <;> dsimp only at h <;> rw [e] at h
    · exact ((cf t u).1 h).mono fun w h => GridMotion.lt_of_lt_le h (upper_left _ _)
    · exact ((cg t u).1 h).mono fun w h => GridMotion.lt_of_lt_le h (upper_right _ _)
  · have a := (cf t u).2 (GridMotion.lt_of_le_lt (upper_left _ _) h)
    have b := (cg t u).2 (GridMotion.lt_of_le_lt (upper_right _ _) h)
    refine (a.and b).mono fun w h => ?_
    rcases upper_cases (f w) (g w) with e | e <;> dsimp only <;> rw [e]
    · exact h.1
    · exact h.2

/-- The place nearest to `t` at a distance of at most `w` from the whole place `G`. -/
noncomputable def pull [Continuum T] (w t : T) (G : Int) : T :=
  upper (shift (Continuum.neg w) G) (lower (shift w G) t)

/-- A bond that holds at the start and at the end holds all the way. -/
theorem pull_bond [Continuum T] (w : T) {s t : T} {G H k : Int} (h : le (shift s k) t)
    (i : G + k ≤ H) : le (shift (pull w s G) k) (pull w t H) := by
  have move : ∀ u : T, le (shift (shift u G) k) (shift u H) := fun u => by
    rw [shift_shift]
    exact shift_le u i
  show le (shift (upper (shift (Continuum.neg w) G) (lower (shift w G) s)) k) _
  rcases upper_cases (shift (Continuum.neg w) G) (lower (shift w G) s) with e | e <;> rw [e]
  · exact le_trans (move _) (upper_left _ _)
  · exact le_trans (le_lower (le_trans (shift_mono k (lower_left _ _)) (move _))
      (le_trans (shift_mono k (lower_right _ _)) h)) (upper_right _ _)

theorem pull_start [Continuum T] (t : T) (G : Int) : pull zero t G = mark G := by
  unfold pull
  rw [Continuum.neg_zero]
  refine Continuum.antisymm ?_ (upper_left _ _)
  rcases upper_cases (shift zero G : T) (lower (shift zero G) t) with e | e <;> rw [e]
  · exact GridMotion.le_self _
  · exact lower_left _ _

theorem pull_end [Continuum T] {w t : T} {G : Int} (h : le t (shift w G))
    (i : le (shift (Continuum.neg w) G) t) : pull w t G = t := by
  unfold pull
  refine Continuum.antisymm ?_ (le_trans (le_lower h (GridMotion.le_self _)) (upper_right _ _))
  rcases upper_cases (shift (Continuum.neg w) G) (lower (shift w G) t) with e | e <;> rw [e]
  · exact i
  · exact lower_right _ _

theorem pull_home [Continuum T] {w : T} (h : le zero w) (G : Int) :
    pull w (mark G) G = mark G := by
  refine pull_end (shift_mono G h) (shift_mono G ?_)
  have := Continuum.neg_le h
  rwa [Continuum.neg_zero] at this

/-- **Every position of the trimmed pieces can be pushed straight to whole places.** The shift `σ`
says how the places are rounded. It must keep clear of the gap, and for a few loose pieces such a
shift always exists. -/
theorem straighten [Continuum T] (nonneg : 0 ≤ r) (room : 2 * r < m) (s : Skins m r skin)
    {a : P → Axis → T} {g : P → Axis → Int} (seat : ∀ p, ¬ M p → a p = cells m g p)
    (ok : Legal (solids (solid (trims m skin piece))) a) {σ : Axis → Int}
    (c : GridMotion.Clear m r σ a) :
    Ride (solids (solid (trims m skin piece))) M (cells m (snap m σ a)) m.toNat a := by
  have pos : 0 < m := by omega
  have snug := (trims_snug s room).1 ok
  have cont : Continuous fun t : T => upper zero t :=
    continuous_upper (GridMotion.continuous_const _) GridMotion.continuous_id
  refine ⟨fun t p v => pull (upper zero t) (a p v) (m * snap m σ a p v), fun p v => ?_, fun t => ?_,
    fun p np t => ?_, fun t h => ?_, fun t h => ?_⟩
  · exact continuous_upper ((GridMotion.continuous_shift _).comp (GridMotion.continuous_neg.comp cont))
      (continuous_lower ((GridMotion.continuous_shift _).comp cont) (GridMotion.continuous_const _))
  · refine (trims_snug s room).2 fun p q x y ne hx hy => ?_
    have gap := s.2 p q ne
    have low := (s.1 p).1
    have low' := (s.1 q).1
    have keep : ∀ (i j : P) (v : Axis) (k l : Int), l = m * k - (skin p + skin q) →
        le (shift (a i v) l) (a j v) →
        le (shift (pull (upper zero t) (a i v) (m * snap m σ a i v)) l)
          (pull (upper zero t) (a j v) (m * snap m σ a j v)) := by
      intro i j v k l e h
      refine pull_bond _ h ?_
      have whole : snap m σ a i v + k ≤ snap m σ a j v :=
        GridMotion.snap_holds (k := k) pos c
          (le_trans (shift_le _ (show m * k - r ≤ l by omega)) h)
      have := Int.mul_le_mul_of_nonneg_left whole (by omega : 0 ≤ m)
      rw [Int.mul_add] at this
      omega
    obtain ⟨v, h | h⟩ := snug p q x y ne hx hy
    · refine ⟨v, Or.inl ?_⟩
      rw [GridMotion.shift_le_shift] at h ⊢
      exact keep p q v (x v + 1 - y v) _ (by rw [Int.mul_sub]; omega) h
    · refine ⟨v, Or.inr ?_⟩
      rw [GridMotion.shift_le_shift] at h ⊢
      exact keep q p v (y v + 1 - x v) _ (by rw [Int.mul_sub]; omega) h
  · funext v
    have e : a p v = mark (m * snap m σ a p v) := by
      rw [GridMotion.snap_cells nonneg c (seat p np), seat p np]
      rfl
    show pull (upper zero t) (a p v) (m * snap m σ a p v) = mark (m * snap m σ a p v)
    rw [e]
    exact pull_home (upper_left _ _) _
  · funext p v
    have e : upper zero t = zero := by
      refine Continuum.antisymm ?_ (upper_left _ _)
      rcases upper_cases zero t with e | e <;> rw [e]
      · exact GridMotion.le_self _
      · exact h
    show pull (upper zero t) (a p v) (m * snap m σ a p v) = mark (m * snap m σ a p v)
    rw [e]
    exact pull_start _ _
  · funext p v
    have h : le (mark m) (upper zero t) := by
      refine le_trans ?_ (upper_right _ _)
      rwa [Int.toNat_of_nonneg (by omega)] at h
    have bound := cube_spec pos (whole (a p v) + σ v)
    have near := c v
    change m * snap m σ a p v ≤ _ ∧ _ < m * snap m σ a p v + m at bound
    have top : le (a p v) (mark (whole (a p v) + 1)) := GridMotion.le_of_lt fun l => by
      have := whole_mono l
      rw [GridMotion.whole_mark] at this
      omega
    refine pull_end ?_ ?_
    · refine le_trans top (le_trans ?_ (shift_mono _ h))
      rw [GridMotion.shift_mark]
      exact GridMotion.mark_le (by omega)
    · refine le_trans (shift_mono _ (Continuum.neg_le h)) (le_trans ?_ (Continuum.floor_le _))
      rw [GridMotion.neg_mark, GridMotion.shift_mark]
      exact GridMotion.mark_le (by omega)

end Straight

/-! ### Real motion of printed pieces is whole motion of planned pieces

`movers` lists the loose pieces. The condition is always the same. One gap for every loose piece and
one more must add up to less than one large cube. -/

section Meaning

open GridMotion (Line Legal Ride Motion Continuous mark snap loose marks Coarse)
open GridMotion.Line (le le_trans zero shift shift_zero shift_shift shift_mono shift_le whole
  whole_mono whole_shift)

variable {P T : Type} {m r : Int} {skin : P → Int} {piece print : P → Cells} {M : P → Prop}

theorem axes_all : ∀ v, v ∈ [Axis.x, .y, .z] := by
  intro v
  cases v <;> simp

/-- Prints never come closer than the play that the gap allows. -/
theorem Printed.loose [Continuum T] (pr : Printed m r piece print) {a : P → Axis → T}
    (ok : Legal (solids (solid print)) a) :
    Legal (GridMotion.loose m r (solids (solid piece))) a := by
  obtain ⟨skin, _, filled, thick, gap⟩ := pr
  exact (filled_snug filled thick ok).loose gap

/-- Prints have room wherever the planned pieces have room. -/
theorem Printed.room [Continuum T] (pr : Printed m r piece print) (pos : 0 < m)
    {a : P → Axis → T} (ok : Legal (GridMotion.loose m 0 (solids (solid piece))) a) :
    Legal (solids (solid print)) a := by
  obtain ⟨_, inside, _⟩ := pr
  have cube := cube_spec pos
  have up : ∀ q : Int, m * (q + 1) = m * q + m := fun q => by rw [Int.mul_add, Int.mul_one]
  refine GridMotion.legal_solids.2 fun p q c d ne hc hd => ?_
  obtain ⟨v, h | h⟩ := GridMotion.legal_loose.1 ok p q (fun v => c v / m) (fun v => d v / m) ne
    (inside _ _ _ _ hc) (inside _ _ _ _ hd)
  · have := cube (c v)
    have := cube (d v)
    have := up (c v / m)
    exact ⟨v, .inl (le_trans (shift_le _ (by omega)) (le_trans h (shift_le _ (by omega))))⟩
  · have := cube (c v)
    have := cube (d v)
    have := up (d v / m)
    exact ⟨v, .inr (le_trans (shift_le _ (by omega)) (le_trans h (shift_le _ (by omega))))⟩

/-- **Printed pieces join two whole arrangements exactly when whole steps do.** -/
theorem print_glide [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces) {movers : List P}
    (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < m)
    (pr : Printed m r piece print) {g h : P → Axis → Int} :
    Glide (solids (solid print)) M (cells m g : P → Axis → T) (cells m h) ↔
      ∃ k, Walk (solids (solid piece)) (Step M) g k h := by
  obtain ⟨skin, inside, filled, thick, gap⟩ := pr
  exact GridMotion.printed_iff_whole (trim := skin) allp axes_all cover nonneg small
    (fun p c h => inside p _ _ _ h) (fun p d h c hc => filled p _ _ _ h _ _ _ (hc .x) (hc .y) (hc .z))
    thick gap

/-- **Any real motion of printed pieces gives whole steps between the rounded ends.** The ends may
be anywhere. Only the held pieces sit in whole places. -/
theorem print_rounds [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces) {movers : List P}
    (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < m)
    (pr : Printed m r piece print) {a b : P → Axis → T} {g : P → Axis → Int}
    (seat : ∀ p, ¬ M p → a p = cells m g p) (glide : Glide (solids (solid print)) M a b)
    {σ τ : Axis → Int} (c : GridMotion.Clear m r σ a) (d : GridMotion.Clear m r τ b) :
    ∃ k, Walk (solids (solid piece)) (Step M) (snap m σ a) k (snap m τ b) := by
  obtain ⟨path, cont, ok, still, ends⟩ := glide
  obtain ⟨n, motion⟩ := GridMotion.glide_motion allp axes_all
    (⟨path, cont, fun t => pr.loose (ok t), still, ends⟩ : Glide (loose m r _) M a b)
  exact (real_steps axes_all cover nonneg small seat motion c).2 τ d

/-- Whole steps are a real motion of the prints that waits at both ends. -/
theorem walk_print [Continuum T] (pos : 0 < m) (pr : Printed m r piece print)
    {g h : P → Axis → Int} {k : Nat} (walk : Walk (solids (solid piece)) (Step M) g k h) :
    ∃ n, Ride (solids (solid print)) M (cells m g : P → Axis → T) n (cells m h) := by
  obtain ⟨j, e⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1)
  obtain rfl : m = j + 1 := by omega
  obtain ⟨path, cont, ok, still, start, stop⟩ := GridMotion.walk_ride (T := Coarse j T) walk
  refine ⟨(j + 1) * k, path, cont, fun t => pr.room pos fun D hD => ?_, still, start, fun t ht => ?_⟩
  · obtain ⟨E, hE, rfl⟩ := hD
    obtain ⟨⟨i, i', v, l⟩, hb, h⟩ := ok t E hE
    have same : ((j : Int) + 1) * l - 0 ≤ (j + 1) * l := by omega
    exact ⟨⟨i, i', v, (j + 1) * l - 0⟩, ⟨l, rfl, hb⟩, le_trans (shift_le _ same) h⟩
  · have late : le (mark (((j : Int) + 1) * (k : Int))) t := by
      rwa [show ((j : Int) + 1) * (k : Int) = (((j + 1) * k : Nat) : Int) by
        rw [Int.ofNat_mul]; rfl]
    exact stop t late

/-- **The exact meaning of a real motion of trimmed pieces.** Take two real arrangements. They need
not lie near whole places. A real motion joins them exactly when whole steps of the planned pieces
join their rounded arrangements. -/
theorem trims_iff_whole [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces)
    {movers : List P} (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < m) (room : 2 * r < m) (s : Skins m r skin)
    {a b : P → Axis → T} {g h : P → Axis → Int} (seat : ∀ p, ¬ M p → a p = cells m g p)
    (seat' : ∀ p, ¬ M p → b p = cells m h p)
    (ok : Legal (solids (solid (trims m skin piece))) a)
    (ok' : Legal (solids (solid (trims m skin piece))) b)
    {σ τ : Axis → Int} (c : GridMotion.Clear m r σ a) (d : GridMotion.Clear m r τ b) :
    Glide (solids (solid (trims m skin piece))) M a b ↔
      ∃ k, Walk (solids (solid piece)) (Step M) (snap m σ a) k (snap m τ b) := by
  constructor
  · exact fun glide => print_rounds allp cover nonneg small (trims_printed s) seat glide c d
  · rintro ⟨k, walk⟩
    obtain ⟨n, ride⟩ := walk_print (T := T) (by omega) (trims_printed s) walk
    exact (((straighten nonneg room s seat ok c).symm.trans ride).trans
      (straighten nonneg room s seat' ok' d)).glide

/-- From every place that a real motion reaches, the trimmed pieces can go on to whole places. The
whole steps lead there from the rounded start. -/
theorem trims_reach [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces)
    {movers : List P} (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < m) (room : 2 * r < m) (s : Skins m r skin)
    {a b : P → Axis → T} {g : P → Axis → Int} (seat : ∀ p, ¬ M p → a p = cells m g p)
    (glide : Glide (solids (solid (trims m skin piece))) M a b)
    {σ : Axis → Int} (c : GridMotion.Clear m r σ a) :
    ∃ h : P → Axis → Int, (∃ k, Walk (solids (solid piece)) (Step M) (snap m σ a) k h) ∧
      Glide (solids (solid (trims m skin piece))) M b (cells m h) := by
  have seat' : ∀ p, ¬ M p → b p = cells m g p := by
    obtain ⟨path, _, _, still, _, e, _, he⟩ := glide
    exact fun p np => by rw [← he, still p np, seat p np]
  have ok' : Legal (solids (solid (trims m skin piece))) b := by
    obtain ⟨path, _, ok, _, _, e, _, he⟩ := glide
    exact he ▸ ok e
  obtain ⟨τ, d⟩ := GridMotion.clear_exists cover nonneg small seat'
  exact ⟨snap m τ b, print_rounds allp cover nonneg small (trims_printed s) seat glide c d,
    (straighten nonneg room s seat' ok' d).symm.glide⟩

/-! ### Near whole places -/

/-- A real arrangement near whole places. Held pieces sit exactly in their places. Every coordinate
of a loose piece is off by at most `e` small cubes. -/
def Close [Line T] (m e : Int) (M : P → Prop) (g : P → Axis → Int) (u : P → Axis → T) : Prop :=
  (∀ p, ¬ M p → u p = cells m g p) ∧
    ∀ p v, le (mark (m * g p v - e)) (u p v) ∧ le (u p v) (mark (m * g p v + e))

theorem close_whole [Continuum T] {e : Int} (low : 0 ≤ e) (g : P → Axis → Int) :
    Close m e M g (cells m g : P → Axis → T) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨GridMotion.mark_le (by omega), GridMotion.mark_le (by omega)⟩⟩

/-- An arrangement near whole places rounds to these places, when its distance and the gap leave
room in a large cube. -/
theorem Close.round [Line T] {e : Int} (low : 0 ≤ e) (nonneg : 0 ≤ r) (room : 2 * e + r < m)
    {g : P → Axis → Int} {u : P → Axis → T} (c : Close m e M g u) :
    GridMotion.Clear m r (fun _ => e) u ∧ snap m (fun _ => e) u = g := by
  have near : ∀ p v, m * g p v - e ≤ whole (u p v) ∧ whole (u p v) ≤ m * g p v + e := by
    intro p v
    have h := whole_mono (c.2 p v).1
    have h' := whole_mono (c.2 p v).2
    rw [GridMotion.whole_mark] at h h'
    exact ⟨h, h'⟩
  refine ⟨fun v => ⟨low, by show e + r < m; omega, fun p q h => ?_⟩, ?_⟩
  · have := near p v
    change m * q ≤ whole (u p v) + e + r at h
    show m * q ≤ whole (u p v) + e
    have up : m * (g p v + 1) = m * g p v + m := by rw [Int.mul_add, Int.mul_one]
    have : q < g p v + 1 := Int.lt_of_mul_lt_mul_left (by omega) (by omega : 0 ≤ m)
    have := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ g p v) (by omega : 0 ≤ m)
    omega
  · funext p v
    have := near p v
    show (whole (u p v) + e) / m = g p v
    exact cube_eq (by omega)

/-- **The meaning stays the same near whole places.** Trimmed pieces that start within `e` small
cubes of one whole arrangement and end within `e` of another one can do so exactly when whole steps
join the two. -/
theorem near_iff_whole [Continuum T] {pieces : List P} (allp : ∀ p, p ∈ pieces)
    {movers : List P} (cover : ∀ p, M p → p ∈ movers) (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < m) (room : 2 * r < m) (s : Skins m r skin)
    {e : Int} (low : 0 ≤ e) (off : 2 * e + r < m) {g h : P → Axis → Int} {u w : P → Axis → T}
    (cu : Close m e M g u) (cw : Close m e M h w)
    (ok : Legal (solids (solid (trims m skin piece))) u)
    (ok' : Legal (solids (solid (trims m skin piece))) w) :
    Glide (solids (solid (trims m skin piece))) M u w ↔
      ∃ k, Walk (solids (solid piece)) (Step M) g k h := by
  obtain ⟨c, e₁⟩ := cu.round low nonneg off
  obtain ⟨d, e₂⟩ := cw.round low nonneg off
  have := trims_iff_whole allp cover nonneg small room s cu.1 cw.1 ok ok' c d
  rwa [e₁, e₂] at this

end Meaning

/-! ### Putting the prints together

An order of assembly for the planned pieces also serves for the prints. Every step of one large cube
becomes `m` steps of one small cube. -/

section Assembly

open GridMotion (Line Legal Ride marks)

variable {P T : Type} {m : Int} {piece print : P → Cells}

/-- Places measured in small cubes. -/
def scale (m : Int) (a : P → Place) : P → Place := fun p =>
  ⟨m * (a p).x, m * (a p).y, m * (a p).z⟩

/-- On the way to a neighbouring place every small cube stays in the large cube of the start or in
the large cube of the end. -/
theorem cube_between (pos : 0 < m) {j x X d : Int} (low : 0 ≤ j) (high : j ≤ m)
    (unit : d = 1 ∨ d = -1) :
    (x - (m * X + j * d)) / m = x / m - X ∨ (x - (m * X + j * d)) / m = x / m - (X + d) := by
  have cube := cube_spec pos x
  have e₁ : m * (x / m - X) = m * (x / m) - m * X := Int.mul_sub ..
  rcases unit with rfl | rfl
  · have e₂ : m * (x / m - (X + 1)) = m * (x / m) - m * X - m := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      omega
    by_cases c : m * (x / m) + j ≤ x
    · exact .inl (cube_eq (by omega))
    · exact .inr (cube_eq (by omega))
  · have e₂ : m * (x / m - (X + -1)) = m * (x / m) - m * X + m := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_neg, Int.mul_one]
      omega
    by_cases c : x + j < m * (x / m) + m
    · exact .inl (cube_eq (by omega))
    · exact .inr (cube_eq (by omega))

theorem cube_still (pos : 0 < m) {x X : Int} : (x - m * X) / m = x / m - X := by
  have cube := cube_spec pos x
  have e : m * (x / m - X) = m * (x / m) - m * X := Int.mul_sub ..
  exact cube_eq (by omega)

/-- The same for a whole piece that moves one large cube in some direction. -/
theorem cell_between (pos : 0 < m) {j : Int} (low : 0 ≤ j) (high : j ≤ m) {b c : Place}
    (f : Face b c) {C : Cells} {x y z : Int}
    (h : C ((x - (m * b.x + j * (c.x - b.x))) / m) ((y - (m * b.y + j * (c.y - b.y))) / m)
      ((z - (m * b.z + j * (c.z - b.z))) / m)) :
    C (x / m - b.x) (y / m - b.y) (z / m - b.z) ∨ C (x / m - c.x) (y / m - c.y) (z / m - c.z) := by
  unfold Face at f
  have still : ∀ {u v w : Int}, v = w → (u - (m * v + j * (w - v))) / m = u / m - v := by
    intro u v w e
    rw [e, Int.sub_self, Int.mul_zero, Int.add_zero]
    exact cube_still pos
  have move : ∀ {u v w : Int}, w - v = 1 ∨ w - v = -1 →
      (u - (m * v + j * (w - v))) / m = u / m - v ∨
        (u - (m * v + j * (w - v))) / m = u / m - w := by
    intro u v w e
    have := cube_between (x := u) (X := v) pos low high e
    rwa [show v + (w - v) = w by omega] at this
  by_cases hx : b.x = c.x
  · rw [still hx] at h
    by_cases hy : b.y = c.y
    · rw [still hy] at h
      rcases move (u := z) (show c.z - b.z = 1 ∨ c.z - b.z = -1 by omega) with e | e <;> rw [e] at h
      · exact .inl h
      · exact .inr (by rwa [hx, hy] at h)
    · have hz : b.z = c.z := by omega
      rw [still hz] at h
      rcases move (u := y) (show c.y - b.y = 1 ∨ c.y - b.y = -1 by omega) with e | e <;> rw [e] at h
      · exact .inl h
      · exact .inr (by rwa [hx, hz] at h)
  · have hy : b.y = c.y := by omega
    have hz : b.z = c.z := by omega
    rw [still hy, still hz] at h
    rcases move (u := x) (show c.x - b.x = 1 ∨ c.x - b.x = -1 by omega) with e | e <;> rw [e] at h
    · exact .inl h
    · exact .inr (by rwa [hy, hz] at h)

open Classical in
/-- **The prints go together in the same order.** They take the same way in steps of one small cube,
one print at a time. -/
theorem steps_print (pos : 0 < m)
    (inside : ∀ p x y z, print p x y z → piece p (x / m) (y / m) (z / m)) {a b : P → Place}
    (s : Steps piece a b) : Steps print (scale m a) (scale m b) := by
  have still : ∀ {c : P → Place} {p : P} {x y z : Int},
      print p (x - (scale m c p).x) (y - (scale m c p).y) (z - (scale m c p).z) →
        piece p (x / m - (c p).x) (y / m - (c p).y) (z / m - (c p).z) := by
    intro c p x y z h
    have h := inside _ _ _ _ h
    simp only [scale, cube_still pos] at h
    exact h
  have whole : ∀ {c : P → Place}, UniversalBox.Clear piece c →
      UniversalBox.Clear print (scale m c) := fun ok p q ne x y z h h' =>
    ok p q ne _ _ _ (still h) (still h')
  induction s with
  | start ok => exact .start (whole ok)
  | @slide b c p s f same ok ih =>
    let w : Int → P → Place := fun j q => if q = p then
      ⟨m * (b p).x + j * ((c p).x - (b p).x), m * (b p).y + j * ((c p).y - (b p).y),
        m * (b p).z + j * ((c p).z - (b p).z)⟩ else scale m b q
    have at_p : ∀ j, w j p = ⟨m * (b p).x + j * ((c p).x - (b p).x),
        m * (b p).y + j * ((c p).y - (b p).y), m * (b p).z + j * ((c p).z - (b p).z)⟩ :=
      fun j => if_pos rfl
    have off_p : ∀ j q, q ≠ p → w j q = scale m b q := fun j q ne => if_neg ne
    have ok' := s.finish
    have meet : ∀ j, 0 ≤ j → j ≤ m → ∀ q, q ≠ p → ∀ x y z,
        print p (x - (w j p).x) (y - (w j p).y) (z - (w j p).z) →
        print q (x - (w j q).x) (y - (w j q).y) (z - (w j q).z) → False := by
      intro j low high q ne x y z h h'
      rw [at_p] at h
      rw [off_p j q ne] at h'
      have h' := still h'
      rcases cell_between pos low high f (inside _ _ _ _ h) with h | h
      · exact ok' p q (Ne.symm ne) _ _ _ h h'
      · rw [← same q ne] at h'
        exact ok p q (Ne.symm ne) _ _ _ h h'
    have clear : ∀ j, 0 ≤ j → j ≤ m → UniversalBox.Clear print (w j) := by
      intro j low high q q' ne x y z h h'
      by_cases e : q = p
      · subst e
        exact meet j low high q' (Ne.symm ne) x y z h h'
      · by_cases e' : q' = p
        · subst e'
          exact meet j low high q e x y z h' h
        · rw [off_p j _ e] at h
          rw [off_p j _ e'] at h'
          exact ok' q q' ne _ _ _ (still h) (still h')
    have go : ∀ k : Nat, (k : Int) ≤ m → Steps print (scale m a) (w k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have e : w ((0 : Nat) : Int) = scale m b := by
          funext q
          by_cases h : q = p
          · subst h
            rw [at_p]
            simp [scale]
          · exact off_p _ q h
        rwa [e]
      | succ k ihk =>
        intro high
        refine .slide p (ihk (by omega)) ?_ (fun q ne => by rw [off_p _ q ne, off_p _ q ne])
          (clear _ (by omega) high)
        rw [at_p, at_p]
        unfold Face at f ⊢
        have e : ∀ d : Int, (((k + 1 : Nat) : Int)) * d = k * d + d := fun d => by
          rw [Int.ofNat_add, Int.add_mul]
          show (k : Int) * d + 1 * d = _
          rw [Int.one_mul]
        simp only [e]
        omega
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    have last : w (k : Int) = scale m c := by
      funext q
      by_cases h : q = p
      · subst h
        rw [at_p, ← e]
        simp only [scale, Int.mul_sub]
        congr 1 <;> omega
      · rw [off_p _ q h]
        simp only [scale, same q h]
    rw [← last]
    exact go k (by omega)

/-- Prints of pieces that lie far apart lie far apart. -/
theorem spread_print (pos : 0 < m)
    (inside : ∀ p x y z, print p x y z → piece p (x / m) (y / m) (z / m)) {gap : Nat}
    {far : P → Place} (s : Spread piece gap far) : Spread print gap (scale m far) := by
  intro p q ne x y z u v w hp hq
  have cz := cube_spec pos z
  have cw := cube_spec pos w
  have wide : (gap : Int) ≤ m * gap := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ m) (by omega : (0 : Int) ≤ gap)
    rwa [Int.one_mul] at this
  have grow : ∀ {i j k l : Int}, i + j + gap < k + l → m * i + m * j + m * gap + m ≤ m * k + m * l := by
    intro i j k l h
    have := Int.mul_le_mul_of_nonneg_left (by omega : i + j + gap + 1 ≤ k + l) (by omega : 0 ≤ m)
    simpa only [Int.mul_add, Int.mul_one] using this
  rcases s p q ne _ _ _ _ _ _ (inside _ _ _ _ hp) (inside _ _ _ _ hq) with h | h
  · have := grow h
    exact .inl (by show z + m * (far p).z + gap < w + m * (far q).z; omega)
  · have := grow h
    exact .inr (by show w + m * (far q).z + gap < z + m * (far p).z; omega)

end Assembly

#print axioms legal_grid
#print axioms walk_iff_play
#print axioms real_steps
#print axioms trim_piece
#print axioms trims_snug
#print axioms straighten
#print axioms print_glide
#print axioms near_iff_whole
#print axioms trims_reach
#print axioms steps_print
#print axioms spread_print

end PrintedBox
