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

Still open: the statement for the printed parts of the box.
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

theorem closed_inj {b : Part n → Place}
    (h : grid (closed a) = grid (closed b)) : a = b := by
  have := congrArg back h
  exact funext fun p => congrFun this (.part p)

/-- One whole step of the loose pieces is a slide of the parts. -/
theorem step_slide {h : Piece n → Axis → Int} (s : Step Loose (grid (closed a)) h) :
    ∃ b, h = grid (closed b) ∧ Slide a b := by
  obtain ⟨S, axis, e, unit, _, only, go, rest⟩ := s
  refine ⟨fun p => back h (.part p), ?_, ?_⟩
  · funext q i
    have held : ¬ Loose q → h q i = grid (closed a) q i := fun no =>
      rest q i fun s => (no (only q s)).elim
    cases q with
    | part p => cases i <;> rfl
    | _ =>
      rw [held fun l => l]
      cases i <;> rfl
  · have stay : ∀ p, ¬ S (.part p) → back h (.part p) = a p := by
      intro p no
      simp only [back, rest (.part p) _ fun s => (no s).elim, grid, closed]
    cases axis with
    | x =>
      refine ⟨e, 0, 0, by omega, fun p => ?_⟩
      by_cases s : S (.part p)
      · refine .inr ?_
        simp only [back, go _ s, rest (.part p) .y fun _ => nofun, rest (.part p) .z fun _ => nofun,
          grid, closed, Int.add_zero]
      · exact .inl (stay p s)
    | y =>
      refine ⟨0, e, 0, by omega, fun p => ?_⟩
      by_cases s : S (.part p)
      · refine .inr ?_
        simp only [back, go _ s, rest (.part p) .x fun _ => nofun, rest (.part p) .z fun _ => nofun,
          grid, closed, Int.add_zero]
      · exact .inl (stay p s)
    | z =>
      refine ⟨0, 0, e, by omega, fun p => ?_⟩
      by_cases s : S (.part p)
      · refine .inr ?_
        simp only [back, go _ s, rest (.part p) .x fun _ => nofun, rest (.part p) .y fun _ => nofun,
          grid, closed, Int.add_zero]
      · exact .inl (stay p s)

/-- A slide of the parts is one whole step of the loose pieces, if anything moves. -/
theorem slide_step {b : Part n → Place} (s : Slide a b) :
    b = a ∨ Step Loose (grid (closed a)) (grid (closed b)) := by
  obtain ⟨dx, dy, dz, unit, move⟩ := s
  by_cases same : ∀ p, b p = a p
  · exact .inl (funext same)
  obtain ⟨p₀, moved⟩ := Classical.not_forall.1 same
  let S : Piece n → Prop := fun q => match q with
    | .part p => b p ≠ a p
    | _ => False
  have only : ∀ q, S q → Loose q := by
    intro q s
    cases q with
    | part p => exact trivial
    | _ => exact s.elim
  have go : ∀ p, b p ≠ a p → b p = ⟨(a p).x + dx, (a p).y + dy, (a p).z + dz⟩ := fun p no =>
    (move p).resolve_left no
  have still : ∀ q i, ¬ S q → grid (closed b) q i = grid (closed a) q i := by
    intro q i no
    cases q with
    | part p =>
      have e : b p = a p := Classical.byContradiction no
      cases i <;> simp only [grid, closed, e]
    | _ => cases i <;> rfl
  right
  by_cases hx : dx = 0
  · by_cases hy : dy = 0
    · refine ⟨S, .z, dz, by omega, ⟨.part p₀, moved⟩, only, ?_, ?_⟩
      · intro q s
        cases q with
        | part p => simp only [grid, closed, go p s]
        | _ => exact s.elim
      · intro q i h
        by_cases s : S q
        · cases q with
          | part p =>
            cases i with
            | z => exact (h s rfl).elim
            | _ => simp only [grid, closed, go p s, hx, hy, Int.add_zero]
          | _ => exact s.elim
        · exact still q i s
    · refine ⟨S, .y, dy, by omega, ⟨.part p₀, moved⟩, only, ?_, ?_⟩
      · intro q s
        cases q with
        | part p => simp only [grid, closed, go p s]
        | _ => exact s.elim
      · intro q i h
        have hz : dz = 0 := by omega
        by_cases s : S q
        · cases q with
          | part p =>
            cases i with
            | y => exact (h s rfl).elim
            | _ => simp only [grid, closed, go p s, hx, hz, Int.add_zero]
          | _ => exact s.elim
        · exact still q i s
  · refine ⟨S, .x, dx, by omega, ⟨.part p₀, moved⟩, only, ?_, ?_⟩
    · intro q s
      cases q with
      | part p => simp only [grid, closed, go p s]
      | _ => exact s.elim
    · intro q i h
      have hy : dy = 0 := by omega
      have hz : dz = 0 := by omega
      by_cases s : S q
      · cases q with
        | part p =>
          cases i with
          | x => exact (h s rfl).elim
          | _ => simp only [grid, closed, go p s, hy, hz, Int.add_zero]
        | _ => exact s.elim
      · exact still q i s

/-- The whole walks of the loose pieces in the closed box are exactly the plays. -/
theorem walk_iff_play
    (inner : ∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N)
    (l : Legal room shape a) {b : Part n → Place} :
    (∃ k, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k
      (grid (closed b))) ↔ ∃ k, Play room shape a k b := by
  constructor
  · rintro ⟨k, w⟩
    have all : ∀ k h, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k h →
        ∃ c, h = grid (closed c) ∧ ∃ j, Play room shape a j c := by
      intro k h w
      induction w with
      | stay _ => exact ⟨a, rfl, 0, .stay l⟩
      | step _ s ok ih =>
        obtain ⟨c, rfl, j, play⟩ := ih
        obtain ⟨d, rfl, slide⟩ := step_slide s
        have lc : Legal room shape c := by cases play <;> assumption
        have ld : Legal room shape d := by
          refine legal_of_clear (legal_grid.1 ok) fun p x y z hp => ?_
          have b := inner _ _ _ (lc.1 p x y z hp)
          obtain ⟨dx, dy, dz, unit, move⟩ := slide
          rcases move p with e | e <;> rw [e]
          · omega
          · show (x + ((c p).x + dx)).natAbs ≤ N ∧ (y + ((c p).y + dy)).natAbs ≤ N ∧
              (z + ((c p).z + dz)).natAbs ≤ N
            omega
        refine ⟨d, rfl, ?_⟩
        by_cases see : ∃ i, d (.plate i) ≠ c (.plate i)
        · exact ⟨j + 1, .visible play slide ld see⟩
        · exact ⟨j, .hidden play slide ld fun i =>
            Classical.byContradiction fun no => see ⟨i, no⟩⟩
    obtain ⟨c, e, j, play⟩ := all k _ w
    rw [closed_inj e]
    exact ⟨j, play⟩
  · rintro ⟨k, play⟩
    have next : ∀ {c d : Part n → Place}, (∃ k, Walk (solids (solid (kit N room shape)))
        (Step Loose) (grid (closed a)) k (grid (closed c))) → Slide c d → Legal room shape d →
        ∃ k, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k
          (grid (closed d)) := by
      rintro c d ⟨k, w⟩ slide ok
      rcases slide_step slide with rfl | s
      · exact ⟨k, w⟩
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

#print axioms legal_grid
#print axioms walk_iff_play
#print axioms real_steps
#print axioms trim_piece
#print axioms trims_snug
#print axioms straighten

end PrintedBox
