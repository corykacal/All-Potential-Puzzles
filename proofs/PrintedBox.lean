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

Still open: the statement for the printed parts of the box, with the parts trimmed by a small gap,
and the statement that the trimmed parts stay in one piece.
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

#print axioms legal_grid
#print axioms walk_iff_play
#print axioms real_steps

end PrintedBox
