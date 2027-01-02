-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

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
