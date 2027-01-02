-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import GridMotion
import CrossbarTriangle

/-!
The closed triangle of plates moved smoothly and with gaps.

CrossbarTriangle.lean counts in whole cubes. GridMotion.lean turns continuous sliding, and motion
with small gaps, into whole steps. This file joins the two.

* `smooth`: continuous motion of all plates at once, in all directions, joins two legal positions
  exactly when the puzzle has a play between them.
* `with_gaps`: the same when a cube is `N` units wide and trimmed so that `r` units stay free between
  neighbours, as long as `(3m + 1) r < N`. With one plate in each family this is `4 r < N`.
* `printed`: the same for printed parts that are trimmed only on their outside.
* `trio_smooth`: three finished plates with every finger in a pocket, one plate held still and
  `3 r < N`. Continuous motion never takes them from home to any other whole arrangement.

Parts slide and never turn.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace CrossbarTriangle

open GridMotion (Continuum Glide solids marks cells loose)

variable {B : Design}

/-- The laws of the two files are the same. -/
theorem legal_clear {P : Type} {shape : P → Solid} {g : P → Cell} :
    GridMotion.Legal (solids shape) g ↔ Clear shape g := GridMotion.legal_whole

/-- So are the walks. -/
theorem walks {P : Type} {shape : P → Solid} {M : P → Prop} {g h : P → Cell} {k : Nat} :
    GridMotion.Walk (solids shape) (GridMotion.Step M) g k h ↔ Walk shape M g k h := by
  constructor
  · intro w
    induction w with
    | stay c => exact .stay (legal_clear.1 c)
    | step _ s c ih => exact .step ih s (legal_clear.1 c)
  · intro w
    induction w with
    | stay c => exact .stay (legal_clear.2 c)
    | step _ s c ih => exact .step ih s (legal_clear.2 c)

def axes : List Axis := [.x, .y, .z]

theorem all_axes (x : Axis) : x ∈ axes := by cases x <;> simp [axes]

/-- All indices below `m`. -/
def below : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => 0 :: (below m).map Fin.succ

theorem all_below : ∀ {m : Nat} (i : Fin m), i ∈ below m
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self _ _
  | m + 1, ⟨i + 1, h⟩ => List.mem_cons_of_mem _
      (List.mem_map.2 ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, all_below _, rfl⟩)

theorem below_length : ∀ m, (below m).length = m
  | 0 => rfl
  | m + 1 => by simp [below, below_length m]

/-- All plates. -/
def plates (B : Design) : List (Part B) :=
  (below B.m).map (.plate .x) ++ ((below B.m).map (.plate .y) ++ (below B.m).map (.plate .z))

theorem plates_length : (plates B).length = 3 * B.m := by
  simp only [plates, List.length_append, List.length_map, below_length]
  omega

theorem all_plates (p : Part B) (h : Loose p) : p ∈ plates B := by
  cases p with
  | frame => exact (h rfl).elim
  | plate F i =>
    have := all_below i
    cases F <;> simp [plates, this]

theorem all_parts (p : Part B) : p ∈ .frame :: plates B := by
  by_cases h : p = .frame
  · subst h; exact List.mem_cons_self _ _
  · exact List.mem_cons_of_mem _ (all_plates p h)

theorem walk_play {a b : Stops B} (ok : Legal a) :
    (∃ k, GridMotion.Walk (solids B.solid) (GridMotion.Step Loose) (seat a) k (seat b)) ↔
      ∃ k, Play a k b := by
  constructor
  · rintro ⟨k, w⟩
    obtain ⟨b', l, e, p⟩ := (walk_iff ok).1 ⟨k, walks.1 w⟩
    exact ⟨l, seat_inj e ▸ p⟩
  · rintro ⟨k, p⟩
    obtain ⟨l, w⟩ := (walk_iff ok).2 ⟨b, k, rfl, p⟩
    exact ⟨l, walks.2 w⟩

variable {T : Type} [Continuum T]

/-- **Continuous sliding is the puzzle.** -/
theorem smooth {a b : Stops B} (ok : Legal a) :
    Glide (solids B.solid) Loose (marks (seat a) : Part B → Axis → T) (marks (seat b)) ↔
      ∃ k, Play a k b :=
  (GridMotion.glide_iff_whole all_parts all_axes).trans (walk_play ok)

/-- **So is sliding with gaps**, when `3m + 1` gaps are less than a cube. -/
theorem with_gaps {a b : Stops B} (ok : Legal a) {N r : Int} (nonneg : 0 ≤ r)
    (small : (3 * B.m + 1 : Int) * r < N) :
    Glide (loose N r (solids B.solid)) Loose (cells N (seat a) : Part B → Axis → T)
      (cells N (seat b)) ↔ ∃ k, Play a k b := by
  refine (GridMotion.play_iff_whole all_parts all_axes (movers := plates B) all_plates nonneg
    ?_).trans (walk_play ok)
  rw [plates_length]
  simpa using small

/-- **So is sliding of printed parts.** A part `fine` stays inside its full cubes and contains its
trimmed cubes. -/
theorem printed {a b : Stops B} (ok : Legal a) {N r : Int} (nonneg : 0 ≤ r)
    (small : (3 * B.m + 1 : Int) * r < N) {fine : Part B → Solid} {trim : Part B → Int}
    (inside : ∀ p c, fine p c → B.solid p fun x => c x / N)
    (filled : ∀ p d, B.solid p d → ∀ c,
      (∀ x, N * d x + trim p ≤ c x ∧ c x < N * d x + N - trim p) → fine p c)
    (thick : ∀ p, 2 * trim p < N) (gap : ∀ p q, p ≠ q → trim p + trim q ≤ r) :
    Glide (solids fine) Loose (cells N (seat a) : Part B → Axis → T) (cells N (seat b)) ↔
      ∃ k, Play a k b := by
  refine (GridMotion.printed_iff_whole all_parts all_axes (movers := plates B) all_plates nonneg
    ?_ inside filled thick gap).trans (walk_play ok)
  rw [plates_length]
  simpa using small

theorem step_mono {P : Type} {shape : P → Solid} {M M' : P → Prop} (h : ∀ p, M p → M' p)
    {g g' : P → Cell} {k : Nat} (w : Walk shape M g k g') : Walk shape M' g k g' := by
  induction w with
  | stay c => exact .stay c
  | step _ s c ih =>
    obtain ⟨S, x, e, he, some, mov, rest⟩ := s
    exact .step ih ⟨S, x, e, he, some, fun p hp => h p (mov p hp), rest⟩ c

/-- **Finished plates stay locked**, also in continuous motion with gaps. The plate of the family z
is held still, and three gaps are less than a cube. -/
theorem trio_smooth {pick : Axis → Fin B.m} {a : Axis → Int} (ra : ∀ F, 0 ≤ a F ∧ a F < B.n)
    (pocket : Pocket pick a) {N r : Int} (nonneg : 0 ≤ r) (small : 3 * r < N) {g : Axis → Cell}
    (move : Glide (loose N r (solids (B.trio pick))) (fun F => F ≠ .z)
      (cells N (fun F => shift F (a F) 0) : Axis → Axis → T) (cells N g)) :
    g = fun F => shift F (a F) 0 := by
  have cover : ∀ F : Axis, F ≠ .z → F ∈ [Axis.x, Axis.y] := by
    intro F h
    cases F <;> simp at h ⊢
  obtain ⟨k, w'⟩ := (GridMotion.play_iff_whole all_axes all_axes (movers := [.x, .y]) cover nonneg
    (by simpa using small)).1 move
  have w := walks.1 w'
  have still : ∀ y, g .z y = shift .z (a .z) 0 y := by
    clear move small w'
    induction w with
    | stay => exact fun _ => rfl
    | step _ s _ ih =>
      obtain ⟨S, x, e, _, _, mov, _, rest⟩ := s
      intro y
      rw [rest .z y fun s => (mov _ s rfl).elim]
      exact ih y
  obtain ⟨v, hv⟩ := trio_locked ra pocket (step_mono (fun _ _ => trivial) w)
  funext F y
  have := hv .z y
  rw [still] at this
  rw [hv F y]
  omega

end CrossbarTriangle

#print axioms CrossbarTriangle.smooth
#print axioms CrossbarTriangle.with_gaps
#print axioms CrossbarTriangle.printed
#print axioms CrossbarTriangle.trio_smooth
