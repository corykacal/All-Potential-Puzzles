-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PbE

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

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

section Box

variable {n N : Nat} {room : Cells} {shape : Part n → Cells} {a b c : Part n → Place}

theorem closed_inj' {b : Part n → Place} (h : closed a = closed b) : a = b :=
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
theorem walk_iff_play'
    (inner : ∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N)
    (l : Legal room shape a) {b : Part n → Place} :
    (∃ k, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k
      (grid (closed b))) ↔ ∃ k, Play room shape a k b := by
  constructor
  · rintro ⟨k, w⟩
    obtain ⟨c, e, j, play⟩ := walk_play inner l w
    rw [closed_inj' (congrArg back e)]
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

#print axioms walk_iff_play'

end PrintedBox
