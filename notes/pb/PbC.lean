-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PbB

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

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

#print axioms straighten

end Straight

end PrintedBox
