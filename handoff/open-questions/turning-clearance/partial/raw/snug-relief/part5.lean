-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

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
