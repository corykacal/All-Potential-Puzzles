-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Whole clicks are enough for puzzles around one shaft.

Prepend `GridMotion.lean`.

Take a puzzle whose parts all turn about one axis and slide along it, like rings, drums, nested
sleeves, lock dials or a maze cylinder. A full turn has `N` clicks, and the shaft is divided into
layers. Cut the space around the shaft into rings, so that inside a ring no pattern changes with the
radius. In every ring a part fills some of the cells that are one click wide and one layer high.
Any number of parts can move at once, at different speeds and by any number of turns. This reaches
nothing that whole steps do not reach. In a whole step one group of parts turns by one click or
slides by one layer. So a search by clicks misses nothing.

The same holds when the top and bottom faces of the cells are not level but climb like a thread, as
long as every thread in the puzzle climbs the same number of layers `L` in a full turn. A plain
shaft has `L = 0`. For a thread, the first kind of step is a click along the thread, so the part
climbs `L / N` layers while it turns.

What is proved:
* `clear_iff`: no point is inside two parts exactly when the cells of the unrolled puzzle keep their
  distance. The unrolled puzzle has a turn that is a number on a line instead of a place on a
  circle, and every pattern repeats after `N` clicks.
* `long_lift` and `run_iff_unrolled`: every continuous motion on the shaft is a continuous sliding
  motion of the unrolled puzzle and the other way round. The readings at the start can be chosen.
  The readings at the end also count the full turns. Two readings of one place differ by full turns.
* `run_iff_clicks`: a continuous motion joins two whole arrangements exactly when a walk of whole
  steps joins them. `run_iff_rounded` says the same for ends that are not whole.
* `unrolled_iff_clicks`: the same with the count of full turns. The steps can make as many full turns
  with every part as the motion does.
* `sealed_pockets`: an example in which the answer is no. A pin fits into two closed pockets and
  cannot get from one to the other.
* `search_complete`: a plain search finds exactly the arrangements that the real puzzle reaches. It
  keeps every turn between `0` and `N - 1`, moves a group by one click or one layer, and asks only
  that no cell of the grid is used twice. It does not have to look at the motion between two clicks.
* `printed_iff_clicks`: the same for printed parts that are smaller than their cells. One gap for
  every moving part and one more have to add up to less than one click and less than one layer. Gaps
  between rings do not count.
* `single_clicks` and `run_iff_single`: on a plain shaft, steps of single parts are enough when
  every moving part is a full ring or a bent block and all these blocks together are shorter than a
  full turn.
* `clutch_needs_both`: two parts that fill one track together can only turn together. They are
  exactly one full turn long, so the bound in `single_clicks` cannot be raised.

How it works. Turning about the one axis adds the same angle to every point of a part. On the
unrolled line this is a shift, just like sliding. So the theorems of GridMotion.lean about sliding
solids apply. Its shapes may be infinite, and here they repeat for ever. What has to be added is the
way from the circle to the line. A place on the circle has a reading in every stretch of less than a
full turn at most once, so a moving place can be followed for a short time, and time has no gaps.
A thread is straight when heights are measured from the thread, so it needs no extra work. Only the
repeat changes. After a full turn the same place has a reading that is `L` layers lower.

For single parts, a part that cannot turn alone pushes another part of its group, which pushes the
next. On a line such a chain has a front. Round a shaft it can close up, and then the pushed arcs
make at least one full turn together.

What is taken from the solids without a Lean proof:
* A point of space is given by its angle, its height and its radius. The angle and height are
  measured in clicks and layers, and for a thread the height is measured from the thread. This change
  of readings is continuous in both directions.
* Two parts made of cells overlap in some open region exactly when an open cell of one meets an open
  cell of the other. The radii where some pattern changes do not count as rings. Two sleeves that
  touch there are in different rings and do not overlap.

Rings are only names here. A part never changes its radius, so any set of names will do, and the
pattern can be different in every ring. In `printed_iff_clicks` the names are thinner rings, and `mid`
is a thin ring around one radius.

Not covered: a part that can turn about a second axis, tilting in the gaps, shifting sideways off the
axis, threads with two
different leads, and level faces together with threads. `research/universal/one_shaft.md` shows that
whole clicks can fail for the last two. Nothing is said about the number of steps, travel or loops.

Nearest earlier results. GridMotion.lean covers parts that only slide. Theorem 3.5 of Alpert, Bauer,
Kahle, MacPherson and Spendlove (2023), https://arxiv.org/abs/2010.14480, shrinks the space of equal
squares in a rectangle onto the whole placements and keeps its shape. "A discrete model for surface
configuration spaces" (2025), https://arxiv.org/abs/2504.10406, does this for equal squares on a
torus and on other closed surfaces. Neither treats a shaft, other shapes, groups of hooked parts,
threads or gaps. `research/universal/crossbar_retract.md` has wheels that click next to sliders, with
rules for pairs at fixed stations. There one wheel has one reading and no rule couples two moving
readings by their difference.
-/

namespace CylinderMotion

open GridMotion GridMotion.Line
open GridMotion.Continuum (total dense antisymm floor_le neg neg_neg neg_le)

variable {P A T R Q : Type}

/-! ### Cells that exclude each other -/

/-- The demand that the cell `c` of `p` and the cell `d` of `q` do not overlap. Along some axis one
of them is a whole cell ahead of the other. -/
def facing (p q : P) (c d : A → Int) : Bond P A → Prop := fun b =>
  (b.back = p ∧ b.front = q ∧ b.gap = c b.axis + 1 - d b.axis) ∨
  (b.back = q ∧ b.front = p ∧ b.gap = d b.axis + 1 - c b.axis)

/-- The rules in which only the pairs of cells named by `K` exclude each other. -/
def pairs (K : P → P → (A → Int) → (A → Int) → Prop) : Rules P A := fun D =>
  ∃ p q c d, p ≠ q ∧ K p q c d ∧ D = facing p q c d

/-- Two single cells as a puzzle of their own. -/
def two (p q : P) (c d : A → Int) : P → (A → Int) → Prop := fun r e =>
  (r = p ∧ e = c) ∨ (r = q ∧ e = d)

theorem solids_eq (shape : P → (A → Int) → Prop) :
    solids shape = pairs fun p q c d => shape p c ∧ shape q d := by
  funext D
  refine propext ⟨?_, ?_⟩
  · rintro ⟨p, q, c, d, ne, hc, hd, e⟩
    exact ⟨p, q, c, d, ne, ⟨hc, hd⟩, e⟩
  · rintro ⟨p, q, c, d, ne, ⟨hc, hd⟩, e⟩
    exact ⟨p, q, c, d, ne, hc, hd, e⟩

/-- Legal for the pairs in `K` means legal for each pair by itself. -/
theorem legal_pairs [Line T] {K : P → P → (A → Int) → (A → Int) → Prop} {a : P → A → T} :
    Legal (pairs K) a ↔ ∀ p q c d, p ≠ q → K p q c d → Legal (solids (two p q c d)) a := by
  constructor
  · intro ok p q c d ne k
    rw [legal_solids]
    obtain ⟨b, hb, h⟩ := ok _ ⟨p, q, c, d, ne, k, rfl⟩
    have key : ∃ x, le (shift (a p x) (c x + 1)) (shift (a q x) (d x)) ∨
        le (shift (a q x) (d x + 1)) (shift (a p x) (c x)) := by
      obtain ⟨i, j, x, g⟩ := b
      rcases hb with ⟨e, e', r⟩ | ⟨e, e', r⟩ <;> simp only at e e' r <;> subst e e' r
      · exact ⟨x, Or.inl ((shift_le_shift _ _ _ _).2 h)⟩
      · exact ⟨x, Or.inr ((shift_le_shift _ _ _ _).2 h)⟩
    rintro p' q' c' d' ne' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact absurd rfl ne'
    · exact key
    · exact key.imp fun _ => Or.symm
    · exact absurd rfl ne'
  · rintro ok D ⟨p, q, c, d, ne, k, rfl⟩
    exact ok p q c d ne k _ ⟨p, q, c, d, ne, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, rfl⟩

theorem legal_pair [Line T] {p q : P} {c d : A → Int} (ne : p ≠ q) {a : P → A → T} :
    Legal (solids (two p q c d)) a ↔
      ∃ x, le (shift (a p x) (c x + 1)) (shift (a q x) (d x)) ∨
        le (shift (a q x) (d x + 1)) (shift (a p x) (c x)) := by
  rw [legal_solids]
  constructor
  · exact fun ok => ok p q c d ne (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
  · rintro key p' q' c' d' ne' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact absurd rfl ne'
    · exact key
    · exact key.imp fun _ => Or.symm
    · exact absurd rfl ne'

/-- In a whole arrangement the two cells only have to be different. -/
theorem legal_pair_whole {p q : P} {c d : A → Int} (ne : p ≠ q) {g : P → A → Int} :
    Legal (solids (two p q c d)) g ↔ ¬ ∀ x, g p x + c x = g q x + d x := by
  rw [legal_whole]
  constructor
  · exact fun ok => ok p q c d ne (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
  · rintro key p' q' c' d' ne' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) same
    · exact ne' rfl
    · exact key same
    · exact key fun x => (same x).symm
    · exact ne' rfl

theorem pairs_joint {K : P → P → (A → Int) → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int}
    (step : Step M g h) (ok : Legal (pairs K) g) (ok' : Legal (pairs K) h) :
    Joint (pairs K) g h := by
  rintro D ⟨p, q, c, d, ne, k, rfl⟩
  exact step_joint step (legal_pairs.1 ok p q c d ne k) (legal_pairs.1 ok' p q c d ne k) _
    ⟨p, q, c, d, ne, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, rfl⟩

/-- A walk of whole steps is a continuous motion. -/
theorem walk_glide [Continuum T] {K : P → P → (A → Int) → (A → Int) → Prop} {M : P → Prop}
    {g h : P → A → Int} {n : Nat} (walk : Walk (pairs K) (Step M) g n h) :
    Ride (pairs K) M (marks g : P → A → T) n (marks h) := by
  induction walk with
  | stay ok =>
    exact ⟨fun _ => marks g, fun p x => continuous_const _, fun _ D hD =>
      let ⟨b, hb, u⟩ := ok D hD; ⟨b, hb, u.marks⟩, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | step w s ok ih =>
    refine ih.trans (n := 1) ?_
    have j := pairs_joint s w.legal ok
    obtain ⟨S, x, e, unit, _, mov, go, rest⟩ := s
    obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) unit
    refine ⟨fun t => slide _ S x (θ t), fun p y => ?_, fun t D hD =>
      let ⟨b, hb, u, v⟩ := j D hD; ⟨b, hb, slide_holds go rest u v (mid t)⟩, fun p np t => ?_,
      fun t h => (congrArg (slide _ S x) (low t h)).trans (slide_start _ S x),
      fun t h => (congrArg (slide _ S x) (high t h)).trans (slide_end go rest)⟩
    · unfold slide
      by_cases c : S p ∧ y = x
      · simp only [if_pos c]
        exact (continuous_shift _).comp cont
      · simp only [if_neg c]
        exact continuous_const _
    · funext y
      exact if_neg fun c => np (mov p c.1)

theorem glide_walk [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {K : P → P → (A → Int) → (A → Int) → Prop} {M : P → Prop}
    {g h : P → A → Int} : Glide (pairs K) M (marks g : P → A → T) (marks h) ↔
      ∃ n, Walk (pairs K) (Step M) g n h := by
  refine ⟨fun m => ?_, fun ⟨_, w⟩ => (walk_glide w).glide⟩
  have w := glide_whole_steps allp all m
  rwa [wholes_marks, wholes_marks] at w

/-! ### Places on a shaft -/

/-- The two readings of a part, how far it is turned and how far it has slid along the shaft. -/
inductive Ax
  | turn
  | rise

open Ax

def both : List Ax := [turn, rise]

theorem all_ax : ∀ x, x ∈ both
  | turn => .head _
  | rise => .tail _ (.head _)

/-- Readings that differ by full turns name the same place. -/
def turns (N L : Int) (T : Type) [Line T] : Setoid (T × T) where
  r s t := ∃ k : Int, t = (shift s.1 (N * k), shift s.2 (-(L * k)))
  iseqv := by
    refine ⟨fun s => ⟨0, ?_⟩, ?_, ?_⟩
    · rw [Int.mul_zero, Int.mul_zero, Int.neg_zero, shift_zero, shift_zero]
    · rintro s t ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      rw [shift_shift, shift_shift, Int.mul_neg, Int.mul_neg, Int.add_right_neg, Int.add_right_neg,
        shift_zero, shift_zero]
    · rintro s t u ⟨k, rfl⟩ ⟨m, rfl⟩
      refine ⟨k + m, ?_⟩
      rw [shift_shift, shift_shift, Int.mul_add, Int.mul_add, Int.neg_add]

/-- A place on the shaft. -/
def Place (N L : Int) (T : Type) [Line T] : Type := Quotient (turns N L T)

/-- The place with the readings `x`. -/
def spot [Line T] (N L : Int) (x : T × T) : Place N L T := Quotient.mk (turns N L T) x

theorem spot_eq [Line T] {N L : Int} {x y : T × T} :
    spot N L x = spot N L y ↔ ∃ k : Int, y = (shift x.1 (N * k), shift x.2 (-(L * k))) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Rolling up the plane of readings. -/
def wrap [Line T] (N L : Int) (a : P → Ax → T) : P → Place N L T :=
  fun p => spot N L (a p turn, a p rise)

/-! ### Solids around a shaft -/

/-- The part `p` stands at the place `x` and has the point `y` in the ring `r` inside one of its
cells. -/
def Fills [Line T] {N L : Int} (shape : P → R → Int → Int → Prop) (p : P) (x : Place N L T) (r : R)
    (y : Place N L T) : Prop :=
  ∃ i j, shape p r i j ∧ ∃ u v : T × T, spot N L u = x ∧ spot N L v = y ∧
    (lt (shift u.1 i) v.1 ∧ lt v.1 (shift u.1 (i + 1))) ∧
    (lt (shift u.2 j) v.2 ∧ lt v.2 (shift u.2 (j + 1)))

/-- No point is inside two parts. -/
def Clear [Line T] {N L : Int} (shape : P → R → Int → Int → Prop) (a : P → Place N L T) : Prop :=
  ∀ p q, p ≠ q → ∀ r y, Fills shape p (a p) r y → ¬ Fills shape q (a q) r y

/-- The unrolled puzzle. Every pattern repeats after `N` cells, and a thread has then risen by `L`
layers. -/
def unroll (N L : Int) (shape : P → R → Int → Int → Prop) : Rules P Ax :=
  pairs fun p q c d => ∃ r k, shape p r (c turn) (c rise) ∧
    shape q r (d turn - N * k) (d rise + L * k)

theorem lt_shift [Line T] {s t : T} {m n : Int} :
    lt (shift s m) (shift t n) ↔ lt (shift s (m - n)) t := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have := shift_mono (-n) h
    rwa [shift_shift, shift_shift, Int.add_right_neg, shift_zero, ← Int.sub_eq_add_neg] at this
  · have := shift_mono n h
    rwa [shift_shift, Int.sub_add_cancel] at this

/-- Two stretches that overlap have a point in common. -/
theorem common [Continuum T] {s t s' t' : T} (a : lt s t) (b : lt s t') (c : lt s' t)
    (d : lt s' t') : ∃ v, (lt s v ∧ lt v t) ∧ (lt s' v ∧ lt v t') := by
  obtain ⟨m, i, i', hm⟩ : ∃ m, le s m ∧ le s' m ∧ (lt m t ∧ lt m t') :=
    (total s s').elim (fun h => ⟨s', h, le_self _, c, d⟩) fun h => ⟨s, le_self _, h, a, b⟩
  obtain ⟨n, j, j', hn⟩ : ∃ n, le n t ∧ le n t' ∧ lt m n :=
    (total t t').elim (fun h => ⟨t, le_self _, h, hm.1⟩) fun h => ⟨t', h, le_self _, hm.2⟩
  obtain ⟨v, hv, hv'⟩ := dense hn
  exact ⟨v, ⟨lt_of_le_lt i hv, lt_of_lt_le hv' j⟩, lt_of_le_lt i' hv, lt_of_lt_le hv' j'⟩

/-- **Unrolling is exact.** Solids on the shaft are clear of each other exactly when the unrolled
cells keep their distance. -/
theorem clear_iff [Continuum T] {N L : Int} {shape : P → R → Int → Int → Prop} {a : P → Ax → T} :
    Clear shape (wrap N L a) ↔ Legal (unroll N L shape) a := by
  constructor
  · intro clear
    refine legal_pairs.2 fun p q c d ne ⟨r, k, hc, hd⟩ => (legal_pair ne).2 ?_
    refine Classical.byContradiction fun no => ?_
    have pick : ∀ x, ∃ v, (lt (shift (a p x) (c x)) v ∧ lt v (shift (a p x) (c x + 1))) ∧
        (lt (shift (a q x) (d x)) v ∧ lt v (shift (a q x) (d x + 1))) := fun x =>
      have up : ∀ (s : T) (n : Int), lt (shift s n) (shift s (n + 1)) := fun s n => by
        rw [← shift_shift]
        exact shift_up _
      common (up _ _) (fun h => no ⟨x, .inr h⟩) (fun h => no ⟨x, .inl h⟩) (up _ _)
    obtain ⟨v, hv⟩ := pick turn
    obtain ⟨w, hw⟩ := pick rise
    refine clear p q ne r (spot N L (v, w)) ⟨_, _, hc, _, _, rfl, rfl, hv.1, hw.1⟩
      ⟨_, _, hd, (shift (a q turn) (N * k), shift (a q rise) (-(L * k))), _,
        (spot_eq.2 ⟨k, rfl⟩ : spot N L (a q turn, a q rise) = _).symm, rfl, ?_, ?_⟩ <;>
      simp only [shift_shift]
    · rw [show N * k + (d turn - N * k) = d turn by omega,
        show N * k + (d turn - N * k + 1) = d turn + 1 by omega]
      exact hv.2
    · rw [show -(L * k) + (d rise + L * k) = d rise by omega,
        show -(L * k) + (d rise + L * k + 1) = d rise + 1 by omega]
      exact hw.2
  · rintro legal p q ne r y ⟨i, j, hc, u, v, hu, hv, ho, hi⟩ ⟨i', j', hd, u', v', hu', hv', ho', hi'⟩
    obtain ⟨m, rfl⟩ := spot_eq.1 hu.symm
    obtain ⟨m', rfl⟩ := spot_eq.1 hu'.symm
    obtain ⟨l, rfl⟩ := spot_eq.1 (hv.trans hv'.symm)
    have ok := legal_pairs.1 legal p q (fun | turn => i | rise => j)
      (fun | turn => i' + N * (m' - l - m) | rise => j' - L * (m' - l - m)) ne
      ⟨r, m' - l - m, hc, by
        show shape q r (i' + N * (m' - l - m) - N * (m' - l - m))
          (j' - L * (m' - l - m) + L * (m' - l - m))
        rwa [Int.add_sub_cancel, Int.sub_add_cancel]⟩
    have e : N * (m' - l - m) = N * m' - N * l - N * m := by rw [Int.mul_sub, Int.mul_sub]
    have e' : L * (m' - l - m) = L * m' - L * l - L * m := by rw [Int.mul_sub, Int.mul_sub]
    simp only [shift_shift] at ho hi ho' hi'
    have move : ∀ {s v : T} {x n : Int}, (lt (shift s x) (shift v n) → lt (shift s (x - n)) v) ∧
        (lt (shift v n) (shift s x) → lt v (shift s (x - n))) := by
      intro s v x n
      refine ⟨lt_shift.1, fun h c => h ?_⟩
      have := shift_mono n c
      rwa [shift_shift, Int.sub_add_cancel] at this
    have apart : ∀ {s t v : T} {x y : Int}, lt (shift s x) v → lt v (shift t y) →
        ¬ le (shift t y) (shift s x) := fun h h' c => lt_of_lt_le h (le_of_lt h') c
    obtain ⟨x, h⟩ := (legal_pair ne).1 ok
    cases x with
    | turn =>
      rcases h with h | h
      · have h : le (shift (a p turn) (i + 1)) (shift (a q turn) (i' + N * (m' - l - m))) := h
        refine apart (move.1 ho'.1) ho.2 ?_
        have := shift_mono (N * m) h
        rw [shift_shift, shift_shift] at this
        rwa [show N * m + (i + 1) = i + 1 + N * m by omega,
          show N * m' + i' - N * l = i' + N * (m' - l - m) + N * m by omega]
      · have h : le (shift (a q turn) (i' + N * (m' - l - m) + 1)) (shift (a p turn) i) := h
        refine apart ho.1 (move.2 ho'.2) ?_
        have := shift_mono (N * m) h
        rw [shift_shift, shift_shift] at this
        rwa [show N * m + i = i + N * m by omega,
          show N * m' + (i' + 1) - N * l = i' + N * (m' - l - m) + 1 + N * m by omega]
    | rise =>
      rcases h with h | h
      · have h : le (shift (a p rise) (j + 1)) (shift (a q rise) (j' - L * (m' - l - m))) := h
        refine apart (move.1 hi'.1) hi.2 ?_
        have := shift_mono (-(L * m)) h
        rw [shift_shift, shift_shift] at this
        rwa [show -(L * m) + (j + 1) = j + 1 + -(L * m) by omega,
          show -(L * m') + j' - -(L * l) = j' - L * (m' - l - m) + -(L * m) by omega]
      · have h : le (shift (a q rise) (j' - L * (m' - l - m) + 1)) (shift (a p rise) j) := h
        refine apart hi.1 (move.2 hi'.2) ?_
        have := shift_mono (-(L * m)) h
        rw [shift_shift, shift_shift] at this
        rwa [show -(L * m) + j = j + -(L * m) by omega,
          show -(L * m') + (j' + 1) - -(L * l) = j' - L * (m' - l - m) + 1 + -(L * m) by omega]

/-! ### Continuous motion on the shaft and its unrolled copy -/

/-- A place that changes continuously. Take any readings of the place at the time `t` and any margin
around both. At all times close to `t` the place has readings within the margin. -/
def Unbroken [Line T] {N L : Int} (f : T → Place N L T) : Prop :=
  ∀ t x, spot N L x = f t → ∀ l r l' r', lt l x.1 → lt x.1 r → lt l' x.2 → lt x.2 r' →
    Around t fun w => ∃ y, spot N L y = f w ∧ (lt l y.1 ∧ lt y.1 r) ∧ (lt l' y.2 ∧ lt y.2 r')

theorem lt_mono [Line T] {s t : T} (n : Int) (h : lt s t) : lt (shift s n) (shift t n) :=
  lt_shift.2 (by rwa [Int.sub_self, shift_zero])

theorem Unbroken.roll [Continuum T] {N L : Int} {f g : T → T} (cf : Continuous f)
    (cg : Continuous g) : Unbroken fun t => spot N L (f t, g t) := by
  intro t x hx l r l' r' hl hr hl' hr'
  obtain ⟨k, rfl⟩ := spot_eq.1 hx.symm
  have cf' := (continuous_shift (N * k)).comp cf
  have cg' := (continuous_shift (-(L * k))).comp cg
  refine ((((cf' t l).1 hl).and ((cf' t r).2 hr)).and
    (((cg' t l').1 hl').and ((cg' t r').2 hr'))).mono fun w c => ?_
  exact ⟨_, (spot_eq.2 ⟨k, rfl⟩ : spot N L (f w, g w) = _).symm, c.1, c.2⟩

/-- Less than a full turn holds every place at most once. -/
theorem one_reading [Continuum T] {N L : Int} (pos : 0 < N) {z : T} {x y : T × T}
    (e : spot N L x = spot N L y) (hx : lt z x.1 ∧ lt x.1 (shift z 1))
    (hy : lt z y.1 ∧ lt y.1 (shift z 1)) : y = x := by
  obtain ⟨k, rfl⟩ := spot_eq.1 e
  have k0 : k = 0 := by
    rcases Int.lt_trichotomy k 0 with c | c | c
    · refine absurd ?_ hy.1
      have a : N * k ≤ -1 := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : k ≤ -1) (Int.le_of_lt pos)
        omega
      have b := shift_mono (-1) (le_of_lt hx.2)
      rw [shift_shift, Int.add_right_neg, shift_zero] at b
      exact le_trans (shift_le _ a) b
    · exact c
    · refine absurd ?_ hy.2
      have a : 1 ≤ N * k := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) (Int.le_of_lt pos)
        omega
      exact le_trans (shift_mono 1 (le_of_lt hx.1)) (shift_le _ a)
  subst k0
  rw [Int.mul_zero, Int.mul_zero, Int.neg_zero, shift_zero, shift_zero]

open Classical in
/-- Time held inside the stretch from `l` to `r`. -/
noncomputable def hold [Line T] (l r t : T) : T := if le t l then l else if le t r then t else r

theorem hold_in [Continuum T] {l r : T} (lr : le l r) (t : T) :
    le l (hold l r t) ∧ le (hold l r t) r := by
  unfold hold
  by_cases a : le t l
  · rw [if_pos a]
    exact ⟨le_self _, lr⟩
  · rw [if_neg a]
    by_cases b : le t r
    · rw [if_pos b]
      exact ⟨le_of_lt a, b⟩
    · rw [if_neg b]
      exact ⟨lr, le_self _⟩

theorem hold_same [Continuum T] {l r t : T} (a : le l t) (b : le t r) : hold l r t = t := by
  unfold hold
  by_cases c : le t l
  · rw [if_pos c]
    exact antisymm a c
  · rw [if_neg c, if_pos b]

theorem continuous_hold [Continuum T] {l r : T} (lr : le l r) : Continuous (hold l r) := by
  refine paste (continuous_const _) (paste continuous_id (continuous_const _) rfl) ?_
  exact (if_pos lr).symm

open Classical in
/-- For a short time the readings of a moving place can be followed without a jump. -/
theorem short_lift [Continuum T] {N L : Int} (pos : 0 < N) {f : T → Place N L T} (uf : Unbroken f)
    (t : T) : ∃ l r, lt l t ∧ lt t r ∧ ∃ g h : T → T, Continuous g ∧ Continuous h ∧
      ∀ w, le l w → le w r → spot N L (g w, h w) = f w := by
  obtain ⟨x, hx⟩ : ∃ x, spot N L x = f t := Quotient.exists_rep (f t)
  obtain ⟨z, low, high⟩ := dense (shift_down x.1)
  have high : lt z x.1 := high
  have top : lt x.1 (shift z 1) := by
    have := lt_mono 1 low
    rwa [shift_shift, Int.add_left_neg, shift_zero] at this
  obtain ⟨l₀, r₀, hl₀, hr₀, near⟩ := uf t x hx _ _ _ _ high top (shift_down x.2) (shift_up x.2)
  obtain ⟨l, hl, hl'⟩ := dense hl₀
  obtain ⟨r, hr, hr'⟩ := dense hr₀
  have lr : le l r := le_trans (le_of_lt hl') (le_of_lt hr)
  have hold_lt : ∀ w, lt l₀ (hold l r w) ∧ lt (hold l r w) r₀ := fun w =>
    ⟨lt_of_lt_le hl (hold_in lr w).1, lt_of_le_lt (hold_in lr w).2 hr'⟩
  let m : T → T × T := fun w =>
    if c : ∃ y, spot N L y = f w ∧ lt z y.1 ∧ lt y.1 (shift z 1) then choose c else x
  have good : ∀ w, lt l₀ w → lt w r₀ →
      spot N L (m w) = f w ∧ lt z (m w).1 ∧ lt (m w).1 (shift z 1) := fun w a b => by
    have c : ∃ y, spot N L y = f w ∧ lt z y.1 ∧ lt y.1 (shift z 1) :=
      let ⟨y, i, j, _⟩ := near w a b
      ⟨y, i, j⟩
    show spot N L (dite _ _ _) = _ ∧ lt z (dite _ _ _ : T × T).1 ∧ lt (dite _ _ _ : T × T).1 _
    rw [dif_pos c]
    exact choose_spec c
  -- close to a time `w` the chosen readings stay within every margin
  have close : ∀ w, lt l₀ w → lt w r₀ → ∀ a b a' b', lt a (m w).1 → lt (m w).1 b →
      lt a' (m w).2 → lt (m w).2 b' →
      Around w fun v => (lt a (m v).1 ∧ lt (m v).1 b) ∧ (lt a' (m v).2 ∧ lt (m v).2 b') := by
    intro w hw hw' a b a' b' ha hb ha' hb'
    have gw := good w hw hw'
    obtain ⟨c, c1, c2, c3⟩ : ∃ c, le z c ∧ le a c ∧ lt c (m w).1 :=
      (total z a).elim (fun h => ⟨a, h, le_self _, ha⟩) fun h => ⟨z, le_self _, h, gw.2.1⟩
    obtain ⟨d, d1, d2, d3⟩ : ∃ d, le d (shift z 1) ∧ le d b ∧ lt (m w).1 d :=
      (total (shift z 1) b).elim (fun h => ⟨_, le_self _, h, gw.2.2⟩) fun h => ⟨b, h, le_self _, hb⟩
    refine ((uf w (m w) gw.1 c d a' b' c3 d3 ha' hb').and
      (((continuous_id w _).1 hw).and ((continuous_id w _).2 hw'))).mono fun v ⟨⟨y, i, j, k⟩, o, o'⟩ => ?_
    have gv := good v o o'
    have e : y = m v := one_reading pos (gv.1.trans i.symm) gv.2
      ⟨lt_of_le_lt c1 j.1, lt_of_lt_le j.2 d1⟩
    rw [← e]
    exact ⟨⟨lt_of_le_lt c2 j.1, lt_of_lt_le j.2 d2⟩, k⟩
  have ch := continuous_hold lr
  refine ⟨l, r, hl', hr, fun w => (m (hold l r w)).1, fun w => (m (hold l r w)).2, ?_, ?_,
    fun w a b => ?_⟩
  · intro w u
    have c := close _ (hold_lt w).1 (hold_lt w).2
    exact ⟨fun h => ((c _ _ _ _ h (shift_up _) (shift_down _) (shift_up _)).mono
        fun _ i => i.1.1).pull ch,
      fun h => ((c _ _ _ _ (shift_down _) h (shift_down _) (shift_up _)).mono
        fun _ i => i.1.2).pull ch⟩
  · intro w u
    have c := close _ (hold_lt w).1 (hold_lt w).2
    exact ⟨fun h => ((c _ _ _ _ (shift_down _) (shift_up _) h (shift_up _)).mono
        fun _ i => i.2.1).pull ch,
      fun h => ((c _ _ _ _ (shift_down _) (shift_up _) (shift_down _) h).mono
        fun _ i => i.2.2).pull ch⟩
  · dsimp only
    rw [hold_same a b]
    exact (good w (lt_of_lt_le hl a) (lt_of_le_lt b hr')).1

open Classical in
/-- **Every continuous motion on the shaft can be unrolled.** The readings at the start can be
chosen, and from then on they follow without a jump. -/
theorem long_lift [Continuum T] {N L : Int} (pos : 0 < N) {f : T → Place N L T} (uf : Unbroken f)
    {s : T} (e : T) {x : T × T} (hx : spot N L x = f s) :
    ∃ g h : T → T, Continuous g ∧ Continuous h ∧ (g s, h s) = x ∧
      ∀ w, le s w → le w e → spot N L (g w, h w) = f w := by
  let C : T → Prop := fun t => ∃ g h : T → T, Continuous g ∧ Continuous h ∧ (g s, h s) = x ∧
      ∀ w, le s w → le w t → spot N L (g w, h w) = f w
  have first : C s := ⟨_, _, continuous_const x.1, continuous_const x.2, rfl, fun w a b => by
    rw [antisymm b a]
    exact hx⟩
  refine never_changes (C := C) (fun t => ?_) (s := s) first
  obtain ⟨l, r, hl, hr, m, n, cm, cn, local_⟩ := short_lift pos uf t
  have extend : ∀ a b, le l a → le b r → C a → C b := by
    intro a b la br ca
    by_cases ba : le b a
    · obtain ⟨g, h, cg, ch, start, ok⟩ := ca
      exact ⟨g, h, cg, ch, start, fun w i j => ok w i (le_trans j ba)⟩
    by_cases sb : le s b
    · obtain ⟨c, sc, lc, cb, g, h, cg, ch, start, ok⟩ : ∃ c, le s c ∧ le l c ∧ le c b ∧ C c := by
        by_cases sa : le s a
        · exact ⟨a, sa, la, le_of_lt ba, ca⟩
        · exact ⟨s, le_self _, le_trans la (le_of_lt sa), sb, first⟩
      obtain ⟨k, e⟩ := spot_eq.1 ((local_ c lc (le_trans cb br)).trans (ok c sc (le_self _)).symm)
      have e1 : g c = shift (m c) (N * k) := congrArg Prod.fst e
      have e2 : h c = shift (n c) (-(L * k)) := congrArg Prod.snd e
      refine ⟨_, _, paste cg ((continuous_shift (N * k)).comp cm) e1,
        paste ch ((continuous_shift (-(L * k))).comp cn) e2, ?_, fun w i j => ?_⟩
      · rw [if_pos sc, if_pos sc]
        exact start
      · by_cases wc : le w c
        · rw [if_pos wc, if_pos wc]
          exact ok w i wc
        · rw [if_neg wc, if_neg wc, ← local_ w (le_trans lc (le_of_lt wc)) (le_trans j br)]
          exact (spot_eq.2 ⟨k, rfl⟩ : spot N L (m w, n w) = _).symm
    · exact ⟨_, _, continuous_const x.1, continuous_const x.2, rfl,
        fun w i j => absurd (le_trans i j) sb⟩
  exact ⟨l, r, hl, hr, fun w i j => ⟨extend w t (le_of_lt i) (le_of_lt hr),
    extend t w (le_of_lt hl) (le_of_lt j)⟩⟩

/-- A real motion of the puzzle. Every part has a place on the shaft at every time, the places
change continuously, and no two parts ever overlap. Any number of parts of `M` may move at once and
at any speeds. The others stay where they are. -/
def Run [Line T] {N L : Int} (shape : P → R → Int → Int → Prop) (M : P → Prop)
    (a b : P → Place N L T) : Prop :=
  ∃ path : T → P → Place N L T, (∀ p, Unbroken fun t => path t p) ∧ (∀ t, Clear shape (path t)) ∧
    (∀ p, ¬ M p → ∀ t, path t p = a p) ∧ ∃ s e, le s e ∧ path s = a ∧ path e = b

/-- **A motion on the shaft is a motion of the unrolled puzzle.** The readings at the start can be
chosen freely. The readings at the end then also tell how many full turns every part has made. -/
theorem run_iff_unrolled [Continuum T] {N L : Int} (pos : 0 < N) {shape : P → R → Int → Int → Prop}
    {M : P → Prop} {a : P → Ax → T} {b : P → Place N L T} :
    Run shape M (wrap N L a) b ↔ ∃ d, wrap N L d = b ∧ Glide (unroll N L shape) M a d := by
  constructor
  · rintro ⟨path, cont, clear, still, s, e, se, start, rfl⟩
    have each : ∀ p, ∃ g h : T → T, (Continuous g ∧ Continuous h ∧ (g s, h s) = (a p turn, a p rise) ∧
        ∀ w, le s w → le w e → spot N L (g w, h w) = path w p) ∧
        (¬ M p → ∀ t, g t = a p turn ∧ h t = a p rise) := by
      intro p
      by_cases m : M p
      · obtain ⟨g, h, i⟩ := long_lift pos (cont p) e (x := (a p turn, a p rise))
          (congrFun start p).symm
        exact ⟨g, h, i, fun c => absurd m c⟩
      · exact ⟨_, _, ⟨continuous_const (a p turn), continuous_const (a p rise), rfl,
          fun w _ _ => (still p m w).symm⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice each
    obtain ⟨h, lift⟩ := Classical.axiomOfChoice hg
    let path' : T → P → Ax → T := fun t p x =>
      match x with
      | turn => g p (hold s e t)
      | rise => h p (hold s e t)
    have same : ∀ t, wrap N L (path' t) = path (hold s e t) := fun t => funext fun p =>
      (lift p).1.2.2.2 _ (hold_in se t).1 (hold_in se t).2
    refine ⟨path' e, ?_, path', fun p x => ?_, fun t => ?_, fun p np t => ?_, s, e, ?_, rfl⟩
    · rw [same, hold_same se (le_self _)]
    · cases x
      · exact (lift p).1.1.comp (continuous_hold se)
      · exact (lift p).1.2.1.comp (continuous_hold se)
    · rw [← clear_iff, same]
      exact clear _
    · funext x
      cases x
      · exact ((lift p).2 np _).1
      · exact ((lift p).2 np _).2
    · funext p x
      have i := (lift p).1.2.2.1
      have hs : hold s e s = s := hold_same (le_self _) se
      cases x
      · exact (congrArg (g p) hs).trans (congrArg Prod.fst i)
      · exact (congrArg (h p) hs).trans (congrArg Prod.snd i)
  · rintro ⟨d, rfl, path, cont, ok, still, s, e, rfl, rfl⟩
    have back : ∀ (θ : T → T), Continuous θ → ∀ s' e', le s' e' → θ s' = s → θ e' = e →
        Run shape M (wrap N L (path s)) (wrap N L (path e)) := by
      rintro θ cθ s' e' le' rfl rfl
      exact ⟨fun t => wrap N L (path (θ t)), fun p => Unbroken.roll ((cont p turn).comp cθ)
        ((cont p rise).comp cθ), fun t => clear_iff.2 (ok _), fun p np t => by
          show spot N L (path (θ t) p turn, path (θ t) p rise) = _
          rw [still p np]
          rfl, s', e', le', rfl, rfl⟩
    rcases total s e with c | c
    · exact back (fun t => t) continuous_id s e c rfl rfl
    · exact back (fun t => neg t) continuous_neg (neg s) (neg e) (neg_le c) (neg_neg _) (neg_neg _)

/-! ### The main theorem -/

/-- Two whole arrangements show the same picture. They differ only by full turns of some parts. -/
def Same (N L : Int) (g h : P → Ax → Int) : Prop :=
  ∀ p, ∃ k : Int, h p turn = g p turn + N * k ∧ h p rise = g p rise - L * k

theorem mark_inj [Line T] {m n : Int} (h : (mark m : T) = mark n) : m = n := by
  have := congrArg whole h
  rwa [whole_mark, whole_mark] at this

theorem wrap_eq [Line T] {N L : Int} {a b : P → Ax → T} : wrap N L a = wrap N L b ↔
    ∀ p, ∃ k : Int, b p turn = shift (a p turn) (N * k) ∧ b p rise = shift (a p rise) (-(L * k)) := by
  constructor
  · intro h p
    obtain ⟨k, e⟩ := spot_eq.1 (congrFun h p)
    exact ⟨k, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · intro h
    funext p
    obtain ⟨k, e, e'⟩ := h p
    exact spot_eq.2 ⟨k, by rw [e, e']⟩

theorem wrap_whole [Line T] {N L : Int} {a b : P → Ax → T} (h : wrap N L a = wrap N L b) :
    Same N L (wholes a) (wholes b) := fun p => by
  obtain ⟨k, e, e'⟩ := wrap_eq.1 h p
  refine ⟨k, ?_, ?_⟩
  · show whole (b p turn) = whole (a p turn) + _
    rw [e, whole_shift]
  · show whole (b p rise) = whole (a p rise) - _
    rw [e', whole_shift]
    omega

theorem same_wrap [Line T] {N L : Int} {g h : P → Ax → Int} (s : Same N L g h) :
    wrap N L (marks g : P → Ax → T) = wrap N L (marks h) := wrap_eq.2 fun p => by
  obtain ⟨k, e, e'⟩ := s p
  refine ⟨k, ?_, ?_⟩
  · show (mark (h p turn) : T) = shift (mark (g p turn)) _
    rw [shift_mark, e]
  · show (mark (h p rise) : T) = shift (mark (g p rise)) _
    rw [shift_mark, e', Int.sub_eq_add_neg]

/-- A place with one whole reading has only whole readings. -/
theorem whole_reading [Line T] {N L : Int} {d : P → Ax → T} {h : P → Ax → Int}
    (e : wrap N L (marks h) = wrap N L d) : ∃ h', Same N L h h' ∧ d = marks h' := by
  refine ⟨wholes d, ?_, ?_⟩
  · have := wrap_whole e
    rwa [wholes_marks] at this
  · funext p x
    obtain ⟨k, i, j⟩ := wrap_eq.1 e p
    have i : d p turn = shift (mark (h p turn)) _ := i
    have j : d p rise = shift (mark (h p rise)) _ := j
    cases x with
    | turn =>
      show d p turn = mark (whole (d p turn))
      rw [i, shift_mark, whole_mark]
    | rise =>
      show d p rise = mark (whole (d p rise))
      rw [j, shift_mark, whole_mark]

/-- **Whole clicks are enough on a shaft, and nothing is lost.** A continuous motion joins two whole
arrangements exactly when a walk of whole steps joins them. In a whole step one group of parts turns
by one cell along the thread or slides by one layer. The walk ends at the same picture, and `h'` also
tells how many full turns every part has made. -/
theorem run_iff_clicks [Continuum T] {parts : List P} (allp : ∀ p, p ∈ parts) {N L : Int}
    (pos : 0 < N) {shape : P → R → Int → Int → Prop} {M : P → Prop} {g h : P → Ax → Int} :
    Run shape M (wrap N L (marks g) : P → Place N L T) (wrap N L (marks h)) ↔
      ∃ h', Same N L h h' ∧ ∃ n, Walk (unroll N L shape) (Step M) g n h' := by
  rw [run_iff_unrolled pos]
  constructor
  · rintro ⟨d, e, glide⟩
    obtain ⟨h', s, rfl⟩ := whole_reading e.symm
    exact ⟨h', s, (glide_walk allp all_ax).1 glide⟩
  · rintro ⟨h', s, w⟩
    exact ⟨marks h', (same_wrap s).symm, (glide_walk allp all_ax).2 w⟩

/-- **The same between arrangements that are not whole.** Every reading is rounded down first. The
parts that never move have to sit at whole places. -/
theorem run_iff_rounded [Continuum T] {parts : List P} (allp : ∀ p, p ∈ parts) {N L : Int}
    (pos : 0 < N) {shape : P → R → Int → Int → Prop} {M : P → Prop} {a b : P → Ax → T}
    (ok : Clear shape (wrap N L a)) (ok' : Clear shape (wrap N L b))
    (seat : ∀ p, ¬ M p → a p = marks (wholes a) p) (seat' : ∀ p, ¬ M p → b p = marks (wholes b) p) :
    Run shape M (wrap N L a) (wrap N L b) ↔
      ∃ h', Same N L (wholes b) h' ∧ ∃ n, Walk (unroll N L shape) (Step M) (wholes a) n h' := by
  rw [run_iff_unrolled pos]
  constructor
  · rintro ⟨d, e, glide⟩
    exact ⟨wholes d, wrap_whole e.symm, glide_whole_steps allp all_ax glide⟩
  · rintro ⟨h', s, n, w⟩
    obtain ⟨k, hk⟩ := Classical.axiomOfChoice s
    let d : P → Ax → T := fun p x =>
      match x with
      | turn => shift (b p turn) (N * k p)
      | rise => shift (b p rise) (-(L * k p))
    have e : wrap N L b = wrap N L d := wrap_eq.2 fun p => ⟨k p, rfl, rfl⟩
    have r : wholes d = h' := by
      funext p x
      cases x
      · show whole (shift (b p turn) (N * k p)) = _
        rw [whole_shift, (hk p).1]
        rfl
      · show whole (shift (b p rise) (-(L * k p))) = _
        rw [whole_shift, (hk p).2, Int.sub_eq_add_neg]
        rfl
    have okd : Legal (unroll N L shape) d := clear_iff.1 (e ▸ ok')
    have seatd : ∀ p, ¬ M p → d p = marks (wholes d) p := fun p np => by
      have i : ∀ x, b p x = mark (whole (b p x)) := congrFun (seat' p np)
      funext x
      cases x
      · show shift (b p turn) (N * k p) = mark (whole (shift (b p turn) (N * k p)))
        rw [i turn, shift_mark, whole_mark]
      · show shift (b p rise) (-(L * k p)) = mark (whole (shift (b p rise) (-(L * k p))))
        rw [i rise, shift_mark, whole_mark]
    exact ⟨d, e.symm, ((settle (clear_iff.1 ok) seat).trans ((walk_glide w).trans
      (by rw [← r]; exact (settle okd seatd).symm))).glide⟩

/-! ### A search for solvers -/

/-- The standard name of a whole place. The turn is counted from `0` to `N - 1`. -/
def home (N L : Int) (x : Int × Int) : Int × Int := (x.1 % N, x.2 + L * (x.1 / N))

theorem home_eq {N L : Int} (pos : 0 < N) {x y : Int × Int} :
    home N L x = home N L y ↔ ∃ k : Int, y.1 = x.1 + N * k ∧ y.2 = x.2 - L * k := by
  constructor
  · intro h
    have i : x.1 % N = y.1 % N := congrArg Prod.fst h
    have j : x.2 + L * (x.1 / N) = y.2 + L * (y.1 / N) := congrArg Prod.snd h
    refine ⟨y.1 / N - x.1 / N, ?_, ?_⟩
    · have := Int.emod_add_ediv x.1 N
      have := Int.emod_add_ediv y.1 N
      rw [Int.mul_sub]
      omega
    · rw [Int.mul_sub]
      omega
  · rintro ⟨k, i, j⟩
    unfold home
    rw [i, j, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega), Int.mul_add]
    congr 1
    omega

/-- One click of a place along `x`, by one cell or one layer, forward for `e = 1` and back for
`e = -1`. -/
def push (x : Ax) (e : Int) (y : Int × Int) : Int × Int :=
  match x with
  | turn => (y.1 + e, y.2)
  | rise => (y.1, y.2 + e)

/-- No cell of the grid around the shaft is used by two parts. -/
def Free (N L : Int) (shape : P → R → Int → Int → Prop) (g : P → Int × Int) : Prop :=
  ∀ p q, p ≠ q → ∀ r i j i' j', shape p r i j → shape q r i' j' →
    home N L ((g p).1 + i, (g p).2 + j) ≠ home N L ((g q).1 + i', (g q).2 + j')

/-- One click of a group `S` of parts that may move. The others stay. -/
def Click (N L : Int) (M : P → Prop) (g h : P → Int × Int) : Prop :=
  ∃ (S : P → Prop) (x : Ax) (e : Int), (e = 1 ∨ e = -1) ∧ (∀ p, S p → M p) ∧
    (∀ p, S p → h p = home N L (push x e (g p))) ∧ ∀ p, ¬ S p → h p = g p

/-- Everything that a search by clicks finds. It starts at `g` and keeps every free arrangement that
one click makes from an arrangement it has. -/
inductive Search (N L : Int) (shape : P → R → Int → Int → Prop) (M : P → Prop) (g : P → Int × Int) :
    (P → Int × Int) → Prop
  | start : Free N L shape g → Search N L shape M g g
  | click {h k} : Search N L shape M g h → Click N L M h k → Free N L shape k →
      Search N L shape M g k

/-- The standard names of the places of a whole arrangement. -/
def names (N L : Int) (g : P → Ax → Int) : P → Int × Int := fun p => home N L (g p turn, g p rise)

theorem names_eq {N L : Int} (pos : 0 < N) {g h : P → Ax → Int} :
    names N L g = names N L h ↔ Same N L g h :=
  ⟨fun e p => (home_eq pos).1 (congrFun e p), fun s => funext fun p => (home_eq pos).2 (s p)⟩

theorem home_add {N L : Int} (pos : 0 < N) (x : Int × Int) (i j : Int) :
    home N L ((home N L x).1 + i, (home N L x).2 + j) = home N L (x.1 + i, x.2 + j) := by
  refine (home_eq pos).2 ⟨x.1 / N, ?_, ?_⟩
  · show x.1 + i = x.1 % N + i + N * (x.1 / N)
    have := Int.emod_add_ediv x.1 N
    omega
  · show x.2 + j = x.2 + L * (x.1 / N) + j - L * (x.1 / N)
    omega

theorem free_iff {N L : Int} (pos : 0 < N) {shape : P → R → Int → Int → Prop} {g : P → Ax → Int} :
    Free N L shape (names N L g) ↔ Legal (unroll N L shape) g := by
  have key : Free N L shape (names N L g) ↔ ∀ p q, p ≠ q → ∀ r i j i' j', shape p r i j →
      shape q r i' j' →
      home N L (g p turn + i, g p rise + j) ≠ home N L (g q turn + i', g q rise + j') := by
    unfold Free names
    simp only [home_add pos]
  rw [key]
  constructor
  · intro free
    refine legal_pairs.2 fun p q c d ne ⟨r, k, hc, hd⟩ => (legal_pair_whole ne).2 fun same => ?_
    have i := same turn
    have j := same rise
    refine free p q ne r _ _ _ _ hc hd ((home_eq pos).2 ⟨-k, ?_, ?_⟩) <;>
      simp only [Int.mul_neg] <;> omega
  · intro legal p q ne r i j i' j' hc hd e
    obtain ⟨k, u, v⟩ := (home_eq pos).1 e
    replace u : g q turn + i' = g p turn + i + N * k := u
    replace v : g q rise + j' = g p rise + j - L * k := v
    have ok := legal_pairs.1 legal p q (fun | turn => i | rise => j)
      (fun | turn => i' + N * -k | rise => j' - L * -k) ne
      ⟨r, -k, hc, by
        show shape q r (i' + N * -k - N * -k) (j' - L * -k + L * -k)
        rwa [Int.add_sub_cancel, Int.sub_add_cancel]⟩
    refine (legal_pair_whole ne).1 ok fun x => ?_
    cases x
    · show g p turn + i = g q turn + (i' + N * -k)
      rw [Int.mul_neg]
      omega
    · show g p rise + j = g q rise + (j' - L * -k)
      rw [Int.mul_neg]
      omega

open Classical in
/-- **A search by whole clicks misses nothing and finds nothing false.** It reaches exactly the
pictures that the real puzzle reaches by continuous turning and sliding. -/
theorem search_complete [Continuum T] {parts : List P} (allp : ∀ p, p ∈ parts) {N L : Int}
    (pos : 0 < N) {shape : P → R → Int → Int → Prop} {M : P → Prop} {g h : P → Ax → Int} :
    Run shape M (wrap N L (marks g) : P → Place N L T) (wrap N L (marks h)) ↔
      Search N L shape M (names N L g) (names N L h) := by
  rw [run_iff_clicks allp pos]
  constructor
  · rintro ⟨h', s, n, w⟩
    rw [(names_eq pos).2 s]
    clear s
    induction w with
    | stay ok => exact .start ((free_iff pos).2 ok)
    | @step _ h k _ s ok ih =>
      refine .click ih ?_ ((free_iff pos).2 ok)
      obtain ⟨S, x, e, unit, _, mov, go, rest⟩ := s
      refine ⟨S, x, e, unit, mov, fun p sp => ?_, fun p sp => ?_⟩
      · cases x with
        | turn =>
          show home N L (k p turn, k p rise) = home N L ((names N L h p).1 + e, (names N L h p).2)
          have := home_add (L := L) pos (h p turn, h p rise) e 0
          rw [Int.add_zero, Int.add_zero] at this
          rw [go p sp, rest p rise fun _ => nofun]
          exact this.symm
        | rise =>
          show home N L (k p turn, k p rise) = home N L ((names N L h p).1, (names N L h p).2 + e)
          have := home_add (L := L) pos (h p turn, h p rise) 0 e
          rw [Int.add_zero, Int.add_zero] at this
          rw [go p sp, rest p turn fun _ => nofun]
          exact this.symm
      · show home N L (k p turn, k p rise) = home N L (h p turn, h p rise)
        rw [rest p turn fun c => absurd c sp, rest p rise fun c => absurd c sp]
  · suffices ∀ k, Search N L shape M (names N L g) k →
        ∃ h', names N L h' = k ∧ ∃ n, Walk (unroll N L shape) (Step M) g n h' from fun s => by
      obtain ⟨h', e, w⟩ := this _ s
      exact ⟨h', (names_eq pos).1 e.symm, w⟩
    intro k s
    induction s with
    | start ok => exact ⟨g, rfl, 0, .stay ((free_iff pos).1 ok)⟩
    | @click h k _ c ok ih =>
      obtain ⟨f, rfl, n, w⟩ := ih
      obtain ⟨S, x, e, unit, mov, go, rest⟩ := c
      by_cases some : ∃ p, S p
      · let f' : P → Ax → Int := fun p y => if S p ∧ y = x then f p y + e else f p y
        have hf : names N L f' = k := by
          funext p
          by_cases sp : S p
          · rw [go p sp]
            cases x with
            | turn =>
              have a : f' p turn = f p turn + e := if_pos ⟨sp, rfl⟩
              have b : f' p rise = f p rise := if_neg fun c => nomatch c.2
              show home N L (f' p turn, f' p rise) = home N L ((names N L f p).1 + e, (names N L f p).2)
              have := home_add (L := L) pos (f p turn, f p rise) e 0
              rw [Int.add_zero, Int.add_zero] at this
              rw [a, b]
              exact this.symm
            | rise =>
              have a : f' p turn = f p turn := if_neg fun c => nomatch c.2
              have b : f' p rise = f p rise + e := if_pos ⟨sp, rfl⟩
              show home N L (f' p turn, f' p rise) = home N L ((names N L f p).1, (names N L f p).2 + e)
              have := home_add (L := L) pos (f p turn, f p rise) 0 e
              rw [Int.add_zero, Int.add_zero] at this
              rw [a, b]
              exact this.symm
          · rw [rest p sp]
            show home N L (f' p turn, f' p rise) = home N L (f p turn, f p rise)
            rw [show f' p turn = f p turn from if_neg fun c => sp c.1,
              show f' p rise = f p rise from if_neg fun c => sp c.1]
        refine ⟨f', hf, n + 1, .step w ⟨S, x, e, unit, some, mov, fun p sp => if_pos ⟨sp, rfl⟩,
          fun p y c => if_neg fun d => c d.1 d.2⟩ ((free_iff pos).1 (hf ▸ ok))⟩
      · have same : k = names N L f := funext fun p => rest p fun sp => some ⟨p, sp⟩
        exact ⟨f, same.symm, n, w⟩

/-! ### Gaps between printed parts -/

/-- With play, one cell may reach up to `r` units over the near side of the other. -/
theorem legal_loose_pairs [Line T] {K : P → P → (A → Int) → (A → Int) → Prop} {H r : Int}
    {a : P → A → T} : Legal (loose H r (pairs K)) a ↔ ∀ p q c d, p ≠ q → K p q c d →
      ∃ x, le (shift (a p x) (H * (c x + 1))) (shift (a q x) (H * d x + r)) ∨
        le (shift (a q x) (H * (d x + 1))) (shift (a p x) (H * c x + r)) := by
  have same : ∀ (s t : T) (m n : Int), le (shift s (H * (m + 1))) (shift t (H * n + r)) ↔
      le (shift s (H * (m + 1 - n) - r)) t := fun s t m n => by
    rw [shift_le_shift, Int.mul_sub, Int.sub_sub]
  constructor
  · intro ok p q c d ne k
    obtain ⟨⟨i, j, x, l⟩, ⟨m, e, ⟨e', e'', u⟩ | ⟨e', e'', u⟩⟩, h⟩ := ok _ ⟨_, ⟨p, q, c, d, ne, k, rfl⟩, rfl⟩
    · simp only at e e' e'' u
      subst e' e'' u e
      exact ⟨x, Or.inl ((same _ _ _ _).2 h)⟩
    · simp only at e e' e'' u
      subst e' e'' u e
      exact ⟨x, Or.inr ((same _ _ _ _).2 h)⟩
  · rintro ok D ⟨E, ⟨p, q, c, d, ne, k, rfl⟩, rfl⟩
    obtain ⟨x, h | h⟩ := ok p q c d ne k
    · exact ⟨⟨p, q, x, _⟩, ⟨_, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, (same _ _ _ _).1 h⟩
    · exact ⟨⟨q, p, x, _⟩, ⟨_, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩, (same _ _ _ _).1 h⟩

/-- Every walk of whole steps is a continuous motion with play. -/
theorem walk_loose [Continuum T] {K : P → P → (A → Int) → (A → Int) → Prop} {M : P → Prop}
    {g h : P → A → Int} {H r : Int} (nonneg : 0 ≤ r) (pos : 0 < H) {n : Nat}
    (walk : Walk (pairs K) (Step M) g n h) :
    Glide (loose H r (pairs K)) M (cells H g : P → A → T) (cells H h) := by
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ H - 1)
  obtain rfl : H = m + 1 := by omega
  obtain ⟨path, cont, ok, rest⟩ := (walk_glide (T := Coarse m T) walk).glide
  refine ⟨path, cont, fun t D hD => ?_, rest⟩
  obtain ⟨E, hE, rfl⟩ := hD
  obtain ⟨⟨i, j, x, l⟩, hb, h⟩ := ok t E hE
  have less : ((m : Int) + 1) * l - r ≤ (m + 1) * l := by omega
  exact ⟨⟨i, j, x, (m + 1) * l - r⟩, ⟨l, rfl, hb⟩, le_trans (shift_le _ less) h⟩

/-- **Printed parts with gaps reach the same pictures.** Every click is cut into `H` fine clicks and
every layer into `H` fine layers. The printed part `fine` stays inside the full cells of `shape`. In
the middle of every ring, at the radius `mid`, it contains each of its cells trimmed on all sides by
its own `trim`. Between rings it may be thinner in any way. The trims of two parts add up to at most
`r`. If one `r` for every moving part and one more add up to less than a cell, then continuous motion
of the printed parts joins exactly the pictures that whole steps of full cells join. -/
theorem printed_iff_clicks [Continuum T] {parts : List P} (allp : ∀ p, p ∈ parts) {movers : List P}
    {M : P → Prop} (cover : ∀ p, M p → p ∈ movers) {N L H r : Int} (pos : 0 < N) (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < H) {shape : P → R → Int → Int → Prop}
    {fine : P → Q → Int → Int → Prop} {ring : Q → R} {mid : R → Q} {trim : P → Int}
    (inside : ∀ p s i j, fine p s i j → shape p (ring s) (i / H) (j / H))
    (filled : ∀ p s i j, shape p s i j → ∀ i' j', (H * i + trim p ≤ i' ∧ i' < H * i + H - trim p) →
      (H * j + trim p ≤ j' ∧ j' < H * j + H - trim p) → fine p (mid s) i' j')
    (thick : ∀ p, 2 * trim p < H) (gap : ∀ p q, p ≠ q → trim p + trim q ≤ r)
    {g h : P → Ax → Int} :
    Run fine M (wrap (N * H) (L * H) (cells H g) : P → Place (N * H) (L * H) T)
        (wrap (N * H) (L * H) (cells H h)) ↔
      ∃ h', Same N L h h' ∧ ∃ n, Walk (unroll N L shape) (Step M) g n h' := by
  have hpos : 0 < H := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega
  have room : ∀ c : Int, c + 1 ≤ H * (c / H + 1) ∧ H * (c / H) + 0 ≤ c := fun c => by
    have l := Int.lt_ediv_add_one_mul_self c hpos
    have u := Int.mul_ediv_self_le (x := c) (k := H) (by omega)
    rw [Int.mul_comm] at l
    omega
  have low : ∀ a : P → Ax → T, Legal (loose H 0 (unroll N L shape)) a →
      Legal (unroll (N * H) (L * H) fine) a := by
    intro a ok
    refine legal_pairs.2 fun p q c d ne ⟨s, k, hc, hd⟩ => (legal_pair ne).2 ?_
    have hd := inside _ _ _ _ hd
    rw [show d turn - N * H * k = d turn + H * -(N * k) by
        rw [Int.mul_neg, Int.mul_comm N H, Int.mul_assoc]; omega,
      show d rise + L * H * k = d rise + H * (L * k) by rw [Int.mul_comm L H, Int.mul_assoc],
      Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_ediv_left _ _ (by omega)] at hd
    obtain ⟨x, h | h⟩ := legal_loose_pairs.1 ok p q (fun x => c x / H) (fun x => d x / H) ne
      ⟨ring s, k, inside _ _ _ _ hc, hd⟩
    · exact ⟨x, Or.inl (le_trans (shift_le _ (room _).1) (le_trans h (shift_le _ (room _).2)))⟩
    · exact ⟨x, Or.inr (le_trans (shift_le _ (room _).1) (le_trans h (shift_le _ (room _).2)))⟩
  have high : ∀ a : P → Ax → T, Legal (unroll (N * H) (L * H) fine) a →
      Legal (loose H r (unroll N L shape)) a := by
    intro a ok
    refine legal_loose_pairs.2 fun p q c d ne ⟨s, k, hc, hd⟩ => Classical.byContradiction fun none => ?_
    have pick := fun x => overlap (s := a p x) (t := a q x) (D := H * c x) (E := H * d x)
      (thick p) (thick q) (gap p q ne)
      (fun h => none ⟨x, Or.inl (by rwa [Int.mul_add, Int.mul_one])⟩)
      (fun h => none ⟨x, Or.inr (by rwa [Int.mul_add, Int.mul_one])⟩)
    obtain ⟨i, hi⟩ := Classical.axiomOfChoice pick
    obtain ⟨j, hj⟩ := Classical.axiomOfChoice hi
    have e : N * H * k = H * (N * k) := by rw [Int.mul_comm N H, Int.mul_assoc]
    have e' : L * H * k = H * (L * k) := by rw [Int.mul_comm L H, Int.mul_assoc]
    have jt := (hj turn).2.1
    have jr := (hj rise).2.1
    obtain ⟨x, h | h⟩ := (legal_pair ne).1 (legal_pairs.1 ok p q i j ne ⟨mid s, k,
      filled p s _ _ hc _ _ (hj turn).1 (hj rise).1,
      filled q s _ _ hd _ _ (by rw [e, Int.mul_sub]; omega) (by rw [e', Int.mul_add]; omega)⟩)
    · exact (hj x).2.2.1 h
    · exact (hj x).2.2.2 h
  have small' : ∀ h', Glide (unroll (N * H) (L * H) fine) M (cells H g : P → Ax → T) (cells H h') ↔
      ∃ n, Walk (unroll N L shape) (Step M) g n h' := by
    intro h'
    constructor
    · rintro ⟨path, cont, ok, rest⟩
      obtain ⟨s, c, k, w⟩ := glide_play allp all_ax cover nonneg small
        ⟨path, cont, fun t => high _ (ok t), rest⟩
      rw [show snap H s (cells H h' : P → Ax → T) = h' from
        funext fun p => snap_cells nonneg c rfl] at w
      exact ⟨k, w⟩
    · rintro ⟨k, w⟩
      obtain ⟨path, cont, ok, rest⟩ := walk_loose (T := T) (Int.le_refl 0) hpos w
      exact ⟨path, cont, fun t => low _ (ok t), rest⟩
  rw [run_iff_unrolled (Int.mul_pos pos hpos)]
  constructor
  · rintro ⟨d, e, glide⟩
    have s := wrap_eq.1 e.symm
    obtain ⟨k, hk⟩ := Classical.axiomOfChoice s
    let h' : P → Ax → Int := fun p x =>
      match x with
      | turn => h p turn + N * k p
      | rise => h p rise - L * k p
    have hd : d = cells H h' := by
      funext p x
      cases x
      · show d p turn = mark (H * (h p turn + N * k p))
        rw [(hk p).1]
        show shift (mark (H * h p turn)) _ = _
        rw [shift_mark, Int.mul_add, Int.mul_comm N H, Int.mul_assoc]
      · show d p rise = mark (H * (h p rise - L * k p))
        rw [(hk p).2]
        show shift (mark (H * h p rise)) _ = _
        rw [shift_mark, Int.mul_sub, Int.mul_comm L H, Int.mul_assoc, Int.sub_eq_add_neg]
    rw [hd] at glide
    exact ⟨h', fun p => ⟨k p, rfl, rfl⟩, (small' h').1 glide⟩
  · rintro ⟨h', s, w⟩
    refine ⟨cells H h', (wrap_eq.2 fun p => ?_ : wrap _ _ (cells H h) = _).symm, (small' h').2 w⟩
    obtain ⟨k, i, j⟩ := s p
    refine ⟨k, ?_, ?_⟩
    · show (mark (H * h' p turn) : T) = shift (mark (H * h p turn)) _
      rw [shift_mark, i, Int.mul_add, Int.mul_comm N H, Int.mul_assoc]
    · show (mark (H * h' p rise) : T) = shift (mark (H * h p rise)) _
      rw [shift_mark, j, Int.mul_sub, Int.mul_comm L H, Int.mul_assoc, Int.sub_eq_add_neg]

/-! ### When single parts are enough -/

/-- On a plain shaft two parts use one cell when a cell of each has the same radius, the same height
and the same turn up to full turns. -/
def Hit (N : Int) (shape : P → R → Int → Int → Prop) (g : P → Ax → Int) (p q : P) : Prop :=
  ∃ r i j i' j' m, shape p r i j ∧ shape q r i' j' ∧ g p turn + i = g q turn + i' + N * m ∧
    g p rise + j = g q rise + j'

theorem legal_hit {N : Int} {shape : P → R → Int → Int → Prop} {g : P → Ax → Int} :
    Legal (unroll N 0 shape) g ↔ ∀ p q, p ≠ q → ¬ Hit N shape g p q := by
  constructor
  · rintro legal p q ne ⟨r, i, j, i', j', m, hc, hd, e, e'⟩
    refine (legal_pair_whole ne).1 (legal_pairs.1 legal p q (fun | turn => i | rise => j)
      (fun | turn => i' + N * m | rise => j') ne ⟨r, m, hc, ?_⟩) fun x => ?_
    · show shape q r (i' + N * m - N * m) (j' + 0 * m)
      rwa [Int.add_sub_cancel, Int.zero_mul, Int.add_zero]
    · cases x
      · show g p turn + i = g q turn + (i' + N * m)
        omega
      · exact e'
  · intro free
    refine legal_pairs.2 fun p q c d ne ⟨r, k, hc, hd⟩ => (legal_pair_whole ne).2 fun same => ?_
    refine free p q ne ⟨r, _, _, _, _, k, hc, hd, ?_, ?_⟩
    · have := same turn
      omega
    · have := same rise
      rw [Int.zero_mul]
      omega

theorem Hit.symm {N : Int} {shape : P → R → Int → Int → Prop} {g : P → Ax → Int} {p q : P} :
    Hit N shape g p q → Hit N shape g q p := fun ⟨r, i, j, i', j', m, hc, hd, e, e'⟩ =>
  ⟨r, i', j', i, j, -m, hd, hc, by rw [Int.mul_neg]; omega, e'.symm⟩

open Classical in
/-- If some part of every group can go first, a group step becomes single steps. -/
theorem one_then_rest {R : Rules P A} {M : P → Prop} {h : P → A → Int} {x : A} {e : Int}
    (unit : e = 1 ∨ e = -1)
    (front : ∀ (S : P → Prop) (g : P → A → Int), (∃ p, S p) → (∀ p, S p → M p) → Legal R g →
      (∀ p, S p → h p x = g p x + e) → (∀ p y, (S p → y ≠ x) → h p y = g p y) →
      ∃ p, S p ∧ ∀ k : P → A → Int, k p x = g p x + e → (∀ q y, (q = p → y ≠ x) → k q y = g q y) →
        Legal R k) (n : Nat) :
    ∀ (l : List P) (S : P → Prop) (g : P → A → Int), l.length = n → (∀ p, S p → p ∈ l) →
      (∀ p, S p → M p) → Legal R g → (∀ p, S p → h p x = g p x + e) →
      (∀ p y, (S p → y ≠ x) → h p y = g p y) → ∃ k, k ≤ n ∧ Walk R (Solo M) g k h := by
  induction n with
  | zero =>
    intro l S g len cover _ ok _ rest
    have same : h = g := funext fun p => funext fun y => rest p y fun s => by
      have := cover p s
      rw [List.eq_nil_of_length_eq_zero len] at this
      exact nomatch this
    exact ⟨0, Nat.le_refl _, by rw [same]; exact .stay ok⟩
  | succ n ih =>
    intro l S g len cover mov ok go rest
    by_cases some : ∃ p, S p
    · obtain ⟨p, sp, free⟩ := front S g some mov ok go rest
      let k : P → A → Int := fun q y => if q = p ∧ y = x then g q y + e else g q y
      have one : k p x = g p x + e := if_pos ⟨rfl, rfl⟩
      have others : ∀ q y, (q = p → y ≠ x) → k q y = g q y := fun q y c =>
        if_neg fun d => c d.1 d.2
      have okk := free k one others
      obtain ⟨j, sj, w⟩ := ih (l.erase p) (fun q => S q ∧ q ≠ p) k
        (by rw [List.length_erase_of_mem (cover p sp), len]; rfl)
        (fun q s => (List.mem_erase_of_ne s.2).2 (cover q s.1)) (fun q s => mov q s.1) okk
        (fun q s => by rw [others q x fun c => absurd c s.2]; exact go q s.1)
        (fun q y c => by
          by_cases qp : q = p
          · subst qp
            by_cases yx : y = x
            · subst yx
              rw [go q sp, one]
            · rw [rest q y fun _ => yx, others q y fun _ => yx]
          · rw [rest q y fun s => c ⟨s, qp⟩, others q y fun s => absurd s qp])
      exact ⟨1 + j, by omega,
        (Walk.step (.stay ok) ⟨p, x, e, unit, mov p sp, one, others⟩ okk).trans w⟩
    · have same : h = g := funext fun p => funext fun y => rest p y fun s => absurd ⟨p, s⟩ some
      exact ⟨0, Nat.zero_le _, by rw [same]; exact .stay ok⟩

/-- The sum of `f` over a list. -/
def sum (f : P → Int) : List P → Int
  | [] => 0
  | p :: l => f p + sum f l

theorem sum_erase [DecidableEq P] (f : P → Int) {p : P} : ∀ {l : List P}, p ∈ l →
    sum f l = f p + sum f (l.erase p)
  | q :: l, h => by
    by_cases e : q = p
    · subst e
      rw [List.erase_cons_head]
      rfl
    · rw [List.erase_cons_tail (by simpa using e)]
      have := sum_erase f ((List.mem_cons.1 h).resolve_left fun c => e c.symm)
      show f q + sum f l = f p + (f q + sum f (l.erase p))
      omega

open Classical in
/-- Different members of a list weigh at most as much as the list. -/
theorem sum_le (f : P → Int) (nonneg : ∀ p, 0 ≤ f p) : ∀ (l m : List P), l.Nodup →
    (∀ p, p ∈ l → p ∈ m) → sum f l ≤ sum f m := by
  have pos : ∀ m : List P, 0 ≤ sum f m := fun m => by
    induction m with
    | nil => exact Int.le_refl _
    | cons p m ih =>
      have := nonneg p
      show 0 ≤ f p + sum f m
      omega
  intro l
  induction l with
  | nil => exact fun m _ _ => pos m
  | cons p l ih =>
    intro m nd sub
    have nd := List.nodup_cons.1 nd
    rw [sum_erase f (sub p (List.mem_cons_self _ _))]
    have := ih (m.erase p) nd.2 fun q hq =>
      (List.mem_erase_of_ne fun c : q = p => nd.1 (by rw [← c]; exact hq)).2 (sub q (List.mem_cons_of_mem _ hq))
    show f p + sum f l ≤ _
    omega

/-- Arcs that push each other round the shaft in a closed chain add up to a full turn at least. So
if they are shorter, the chain has an end. -/
theorem chain_ends {N : Int} {movers : List P} {S : P → Prop} (some : ∃ p, S p)
    (cover : ∀ p, S p → p ∈ movers) {w : P → Int} (wide : ∀ p, 0 ≤ w p) (thick : ∀ p, S p → 0 < w p)
    (short : sum w movers < N) (F : P → Int) :
    ∃ p, S p ∧ ∀ q, S q → ∀ m, F q ≠ F p + w q + N * m := by
  refine Classical.byContradiction fun no => ?_
  have next : ∀ p, S p → ∃ q, S q ∧ ∃ m, F q = F p + w q + N * m := fun p sp =>
    Classical.byContradiction fun c => no ⟨p, sp, fun q sq m e => c ⟨q, sq, m, e⟩⟩
  have build : ∀ n, ∃ p l, (p :: l).length = n + 1 ∧ (p :: l).Nodup ∧ (∀ x, x ∈ p :: l → S x) ∧
      ∀ x, x ∈ p :: l → ∃ m c, 0 ≤ c ∧ c + w x ≤ sum w (p :: l) ∧ F p = F x + c + N * m := by
    intro n
    induction n with
    | zero =>
      obtain ⟨p, sp⟩ := some
      have only : ∀ x, x ∈ [p] → x = p := fun x h => List.mem_singleton.1 h
      refine ⟨p, [], rfl, List.nodup_cons.2 ⟨nofun, List.nodup_nil⟩, fun x h => only x h ▸ sp,
        fun x h => ⟨0, 0, Int.le_refl _, ?_, ?_⟩⟩
      · rw [only x h]
        show 0 + w p ≤ w p + 0
        omega
      · rw [only x h, Int.mul_zero]
        omega
    | succ n ih =>
      obtain ⟨p, l, len, nd, inS, inv⟩ := ih
      obtain ⟨q, sq, m₀, e₀⟩ := next p (inS p (List.mem_cons_self _ _))
      have total := sum_le w wide (p :: l) movers nd fun x h => cover x (inS x h)
      have fresh : q ∉ p :: l := fun h => by
        obtain ⟨m, c, c0, cw, e⟩ := inv q h
        have t := thick q sq
        have z : N * -(m + m₀) = c + w q := by
          rw [Int.mul_neg, Int.mul_add]
          omega
        have pos : 0 < N := by omega
        have a : 0 < -(m + m₀) := Int.not_le.1 fun c => by
          have := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt pos)
          omega
        have b := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -(m + m₀)) (Int.le_of_lt pos)
        omega
      refine ⟨q, p :: l, congrArg (· + 1) len, List.nodup_cons.2 ⟨fresh, nd⟩, fun x h => ?_,
        fun x h => ?_⟩
      · exact (List.mem_cons.1 h).elim (fun e => e ▸ sq) (inS x)
      · rcases List.mem_cons.1 h with rfl | h
        · refine ⟨0, 0, Int.le_refl _, ?_, ?_⟩
          · have := sum_le w wide [] (p :: l) List.nodup_nil nofun
            have : 0 ≤ sum w (p :: l) := this
            show 0 + w x ≤ w x + sum w (p :: l)
            omega
          · rw [Int.mul_zero]
            omega
        · obtain ⟨m, c, c0, cw, e⟩ := inv x h
          have t := wide q
          refine ⟨m + m₀, c + w q, by omega, ?_, ?_⟩
          · show c + w q + w x ≤ w q + sum w (p :: l)
            omega
          · rw [Int.mul_add]
            omega
  obtain ⟨p, l, len, nd, inS, _⟩ := build movers.length
  have count : ∀ l : List P, sum (fun _ => 1) l = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons _ l ih =>
      show 1 + sum (fun _ => 1) l = ((l.length + 1 : Nat) : Int)
      rw [ih]
      omega
  have := sum_le (fun _ => 1) (fun _ => by show (0 : Int) ≤ 1; decide) (p :: l) movers nd fun x h => cover x (inS x h)
  rw [count, count, len] at this
  omega

/-- Every part in `M` is a block bent round the shaft. It fills the clicks from `lo` to `hi` and the
layers from `low` to `high` in some set of rings. If it has `N` clicks or more, it is a full ring. -/
def Bent (shape : P → R → Int → Int → Prop) (M : P → Prop) (rings : P → R → Prop)
    (lo hi low high : P → Int) : Prop :=
  ∀ p, M p → lo p ≤ hi p ∧ ∀ r i j, shape p r i j ↔
    rings p r ∧ (lo p ≤ i ∧ i ≤ hi p) ∧ (low p ≤ j ∧ j ≤ high p)

/-- The length of an arc in cells. A full ring counts as zero, because it turns in its own place. -/
def arc (N : Int) (lo hi : P → Int) (p : P) : Int :=
  if N ≤ hi p + 1 - lo p then 0 else if lo p ≤ hi p then hi p + 1 - lo p else 0

/-- **Single parts are enough when the arcs are short.** Every moving part is a full ring or an arc.
If all the arcs together are shorter than one full turn, then every walk of group steps can be
replaced by steps of single parts. -/
theorem single_clicks {N : Int} (pos : 0 < N) {movers : List P} {shape : P → R → Int → Int → Prop}
    {M : P → Prop} (cover : ∀ p, M p → p ∈ movers) {rings : P → R → Prop}
    {lo hi low high : P → Int} (bent : Bent shape M rings lo hi low high)
    (short : sum (arc N lo hi) movers < N) {g h : P → Ax → Int} {n : Nat}
    (walk : Walk (unroll N 0 shape) (Step M) g n h) :
    ∃ k, k ≤ movers.length * n ∧ Walk (unroll N 0 shape) (Solo M) g k h := by
  induction walk with
  | stay ok => exact ⟨0, Nat.zero_le _, .stay ok⟩
  | @step n g₀ h w s ok' ih =>
    obtain ⟨i, si, wi⟩ := ih
    obtain ⟨S, x, e, unit, _, mov, go, rest⟩ := s
    obtain ⟨k, sk, wk⟩ := one_then_rest (M := M) (h := h) (x := x) unit (fun S g some mov ok go rest => by
      have ok := legal_hit.1 ok
      have ok' := legal_hit.1 ok'
      -- a part that cannot go alone runs into another part of the group
      have blocked : ∀ p, S p → (∀ q, S q → q ≠ p → ∀ k : P → Ax → Int, k p x = g p x + e →
          (∀ q y, (q = p → y ≠ x) → k q y = g q y) → ¬ Hit N shape k p q) →
          ∀ k : P → Ax → Int, k p x = g p x + e → (∀ q y, (q = p → y ≠ x) → k q y = g q y) →
          Legal (unroll N 0 shape) k := by
        intro p sp free k one others
        have clear : ∀ q, q ≠ p → ¬ Hit N shape k p q := by
          intro q qp
          by_cases sq : S q
          · exact free q sq qp k one others
          · have hp : ∀ y, h p y = k p y := fun y => by
              by_cases yx : y = x
              · subst yx
                rw [go p sp, one]
              · rw [rest p y fun _ => yx, others p y fun _ => yx]
            have hq : ∀ y, h q y = k q y := fun y => by
              rw [rest q y fun c => absurd c sq, others q y fun c => absurd c qp]
            have := ok' p q (Ne.symm qp)
            unfold Hit at this ⊢
            rwa [hp, hp, hq, hq] at this
        refine legal_hit.2 fun a b ab => ?_
        by_cases ap : a = p
        · subst ap
          exact clear b (Ne.symm ab)
        · by_cases bp : b = p
          · subst bp
            exact fun c => clear a ab c.symm
          · have := ok a b ab
            unfold Hit at this ⊢
            have ka : ∀ y, k a y = g a y := fun y => others a y fun c => absurd c ap
            have kb : ∀ y, k b y = g b y := fun y => others b y fun c => absurd c bp
            rwa [ka, ka, kb, kb]
      cases x with
      | turn =>
        by_cases full : ∃ p, S p ∧ N ≤ hi p + 1 - lo p
        · obtain ⟨p, sp, f⟩ := full
          refine ⟨p, sp, blocked p sp fun q _ qp k one others hit => ?_⟩
          obtain ⟨r, i, j, i', j', m, hc, hd, e1, e2⟩ := hit
          have hc := ((bent p (mov p sp)).2 _ _ _).1 hc
          rw [one, others q turn fun c => absurd c qp] at e1
          rw [others p rise fun _ => nofun, others q rise fun _ => nofun] at e2
          obtain ⟨i₁, t, a, b⟩ : ∃ i₁ t, (lo p ≤ i₁ ∧ i₁ ≤ hi p) ∧ i₁ = i + e + N * t := by
            by_cases u : hi p < i + e
            · exact ⟨_, -1, by rw [Int.mul_neg]; omega, rfl⟩
            · by_cases v : i + e < lo p
              · exact ⟨_, 1, by omega, rfl⟩
              · exact ⟨_, 0, by omega, rfl⟩
          refine ok p q (Ne.symm qp) ⟨r, i₁, j, i', j', m + t,
            ((bent p (mov p sp)).2 _ _ _).2 ⟨hc.1, a, hc.2.2⟩, hd, ?_, e2⟩
          rw [Int.mul_add]
          omega
        · have arcs : ∀ p, S p → arc N lo hi p = hi p + 1 - lo p := fun p sp => by
            unfold arc
            rw [if_neg fun c => full ⟨p, sp, c⟩, if_pos (bent p (mov p sp)).1]
          have wide : ∀ p, 0 ≤ arc N lo hi p := fun p => by
            unfold arc
            split
            · exact Int.le_refl _
            · split <;> omega
          obtain ⟨p, sp, last⟩ := chain_ends some (fun p sp => cover p (mov p sp)) wide
            (fun p sp => by
              have := (bent p (mov p sp)).1
              rw [arcs p sp]
              omega) short
            (fun p => if e = 1 then g p turn + hi p else -(g p turn + lo p))
          refine ⟨p, sp, blocked p sp fun q sq qp k one others hit => ?_⟩
          obtain ⟨r, i, j, i', j', m, hc, hd, e1, e2⟩ := hit
          have hc := ((bent p (mov p sp)).2 _ _ _).1 hc
          have hd := ((bent q (mov q sq)).2 _ _ _).1 hd
          rw [one, others q turn fun c => absurd c qp] at e1
          rw [others p rise fun _ => nofun, others q rise fun _ => nofun] at e2
          have inp : ∀ i₁, lo p ≤ i₁ → i₁ ≤ hi p → i₁ ≠ i + e := fun i₁ a b c =>
            ok p q (Ne.symm qp) ⟨r, i₁, j, i', j', m, ((bent p (mov p sp)).2 _ _ _).2
              ⟨hc.1, ⟨a, b⟩, hc.2.2⟩, ((bent q (mov q sq)).2 _ _ _).2 hd, by omega, e2⟩
          have inq : ∀ i₁, lo q ≤ i₁ → i₁ ≤ hi q → i₁ ≠ i' - e := fun i₁ a b c =>
            ok p q (Ne.symm qp) ⟨r, i, j, i₁, j', m, ((bent p (mov p sp)).2 _ _ _).2 hc,
              ((bent q (mov q sq)).2 _ _ _).2 ⟨hd.1, ⟨a, b⟩, hd.2.2⟩, by omega, e2⟩
          have ip := inp (i + e)
          have iq := inq (i' - e)
          rcases unit with rfl | rfl
          · refine last q sq (-m) ?_
            rw [if_pos rfl, if_pos rfl, arcs q sq, Int.mul_neg]
            omega
          · refine last q sq m ?_
            rw [if_neg (by decide), if_neg (by decide), arcs q sq]
            omega
      | rise =>
        obtain ⟨p, sp, top⟩ := in_front
          (fun p => if e = 1 then g p rise + high p else -(g p rise + low p)) S movers
          (some.elim fun p sp => ⟨p, cover p (mov p sp), sp⟩)
        refine ⟨p, sp, blocked p sp fun q sq qp k one others hit => ?_⟩
        obtain ⟨r, i, j, i', j', m, hc, hd, e1, e2⟩ := hit
        have hc := ((bent p (mov p sp)).2 _ _ _).1 hc
        have hd := ((bent q (mov q sq)).2 _ _ _).1 hd
        rw [one, others q rise fun c => absurd c qp] at e2
        rw [others p turn fun _ => nofun, others q turn fun _ => nofun] at e1
        have inp : ¬ (low p ≤ j + e ∧ j + e ≤ high p) := fun c =>
          ok p q (Ne.symm qp) ⟨r, i, j + e, i', j', m, ((bent p (mov p sp)).2 _ _ _).2
            ⟨hc.1, hc.2.1, c⟩, ((bent q (mov q sq)).2 _ _ _).2 hd, e1, by omega⟩
        have t := top q (cover q (mov q sq)) sq
        rcases unit with rfl | rfl
        · rw [if_pos rfl, if_pos rfl] at t
          omega
        · rw [if_neg (by decide), if_neg (by decide)] at t
          omega)
      movers.length movers S g₀ rfl (fun p sp => cover p (mov p sp)) mov w.legal go rest
    exact ⟨i + k, by rw [Nat.mul_succ]; omega, wi.trans wk⟩

/-! ### Parts that need each other -/

/-- **Continuous motion and single clicks.** For full rings and short arcs on a plain shaft the real
puzzle reaches exactly what clicks of single parts reach. -/
theorem run_iff_single [Continuum T] {parts : List P} (allp : ∀ p, p ∈ parts) {N : Int}
    (pos : 0 < N) {movers : List P} {shape : P → R → Int → Int → Prop} {M : P → Prop}
    (cover : ∀ p, M p → p ∈ movers) {rings : P → R → Prop} {lo hi low high : P → Int}
    (bent : Bent shape M rings lo hi low high) (short : sum (arc N lo hi) movers < N)
    {g h : P → Ax → Int} :
    Run shape M (wrap N 0 (marks g) : P → Place N 0 T) (wrap N 0 (marks h)) ↔
      ∃ h', Same N 0 h h' ∧ ∃ n, Walk (unroll N 0 shape) (Solo M) g n h' := by
  rw [run_iff_clicks allp pos]
  exact exists_congr fun h' => and_congr_right fun _ =>
    ⟨fun ⟨_, w⟩ => let ⟨k, _, u⟩ := single_clicks pos cover bent short w; ⟨k, u⟩,
      fun ⟨n, w⟩ => ⟨n, w.mono fun _ _ => Solo.step⟩⟩

/-- A housing with one closed track, and two parts with tabs in the track. -/
inductive Clutch
  | housing
  | tab
  | slot

open Clutch

/-- The housing leaves one layer open all the way round. The first part has a tab of one click in
it. The second part fills the rest of the layer. -/
def clutch (N : Int) : Clutch → Unit → Int → Int → Prop
  | housing, _, _, j => j ≠ 0
  | tab, _, i, j => i = 0 ∧ j = 0
  | slot, _, i, j => (1 ≤ i ∧ i < N) ∧ j = 0

/-- Everything stands where it was made. -/
def made : Clutch → Ax → Int := fun _ _ => 0

theorem clutch_turned {N e : Int} {h : Clutch → Ax → Int} (rises : ∀ p, h p rise = 0)
    (a : h tab turn = e) (b : h slot turn = e) : Legal (unroll N 0 (clutch N)) h := by
  refine legal_hit.2 fun p q ne ⟨_, i, j, i', j', m, hc, hd, u, v⟩ => ?_
  rw [rises, rises] at v
  have cross : ∀ i' : Int, 1 ≤ i' → i' < N → (0 : Int) = i' + N * m → False := by
    intro i' lo hi z
    have pos : 0 < N := by omega
    have a : m < 0 := Int.not_le.1 fun c => by
      have := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt pos)
      omega
    have := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ -1) (Int.le_of_lt pos)
    omega
  have cross' : ∀ i : Int, 1 ≤ i → i < N → i = 0 + N * m → False := by
    intro i lo hi z
    have pos : 0 < N := by omega
    have a : 0 < m := Int.not_le.1 fun c => by
      have := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt pos)
      omega
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m) (Int.le_of_lt pos)
    omega
  cases p <;> cases q
  · exact ne rfl
  · have hc : j ≠ 0 := hc
    have hd : i' = 0 ∧ j' = 0 := hd
    omega
  · have hc : j ≠ 0 := hc
    have hd : (1 ≤ i' ∧ i' < N) ∧ j' = 0 := hd
    omega
  · have hc : i = 0 ∧ j = 0 := hc
    have hd : j' ≠ 0 := hd
    omega
  · exact ne rfl
  · have hc : i = 0 ∧ j = 0 := hc
    have hd : (1 ≤ i' ∧ i' < N) ∧ j' = 0 := hd
    rw [a, b, hc.1] at u
    exact cross i' hd.1.1 hd.1.2 (by omega)
  · have hc : (1 ≤ i ∧ i < N) ∧ j = 0 := hc
    have hd : j' ≠ 0 := hd
    omega
  · have hc : (1 ≤ i ∧ i < N) ∧ j = 0 := hc
    have hd : i' = 0 ∧ j' = 0 := hd
    rw [a, b, hd.1] at u
    exact cross' i hc.1.1 hc.1.2 (by omega)
  · exact ne rfl

/-- **Two parts that only turn together.** They fill one track, so together they are exactly one full
turn long. No single part can make a click, but both together can. For `N = 2` both are single
cells. -/
theorem clutch_needs_both {N : Int} (two : 2 ≤ N) :
    (∀ k h, Walk (unroll N 0 (clutch N)) (Solo (· ≠ housing)) made k h → h = made) ∧
      ∃ h, ¬ Same N 0 made h ∧
        Walk (unroll N 0 (clutch N)) (Step (· ≠ housing)) made 1 h := by
  constructor
  · intro k h w
    induction w with
    | stay _ => rfl
    | @step _ g h _ s ok ih =>
      subst ih
      obtain ⟨p, x, e, unit, mov, go, rest⟩ := s
      have ok := legal_hit.1 ok
      have go : h p x = 0 + e := go
      have rest : ∀ q y, (q = p → y ≠ x) → h q y = 0 := rest
      exfalso
      cases x with
      | rise =>
        -- the part runs into the housing
        have z := rest housing rise fun c => absurd c.symm mov
        have t := rest housing turn fun _ => nofun
        have t' := rest p turn fun _ => nofun
        cases p with
        | housing => exact mov rfl
        | tab =>
          exact ok tab housing nofun ⟨(), 0, 0, 0, e, 0, ⟨rfl, rfl⟩, (by omega : e ≠ 0),
            by rw [t, t', Int.mul_zero]; omega, by rw [go, z]; omega⟩
        | slot =>
          exact ok slot housing nofun ⟨(), 1, 0, 1, e, 0, ⟨⟨by omega, by omega⟩, rfl⟩,
            (by omega : e ≠ 0), by rw [t, t', Int.mul_zero]; omega, by rw [go, z]; omega⟩
      | turn =>
        -- the part runs into the other one
        have r := fun q => rest q rise fun _ => nofun
        cases p with
        | housing => exact mov rfl
        | tab =>
          have t := rest slot turn nofun
          rcases unit with rfl | rfl
          · exact ok tab slot nofun ⟨(), 0, 0, 1, 0, 0, ⟨rfl, rfl⟩, ⟨⟨by omega, by omega⟩, rfl⟩,
              by rw [go, t, Int.mul_zero], by rw [r, r]⟩
          · exact ok tab slot nofun ⟨(), 0, 0, N - 1, 0, -1, ⟨rfl, rfl⟩,
              ⟨⟨by omega, by omega⟩, rfl⟩, by rw [go, t, Int.mul_neg, Int.mul_one]; omega,
              by rw [r, r]⟩
        | slot =>
          have t := rest tab turn nofun
          rcases unit with rfl | rfl
          · exact ok slot tab nofun ⟨(), N - 1, 0, 0, 0, 1, ⟨⟨by omega, by omega⟩, rfl⟩,
              ⟨rfl, rfl⟩, by rw [go, t, Int.mul_one]; omega, by rw [r, r]⟩
          · exact ok slot tab nofun ⟨(), 1, 0, 0, 0, 0, ⟨⟨by omega, by omega⟩, rfl⟩,
              ⟨rfl, rfl⟩, by rw [go, t, Int.mul_zero]; omega, by rw [r, r]⟩
  · let h : Clutch → Ax → Int := fun p x =>
      match p, x with
      | housing, _ => 0
      | _, turn => 1
      | _, rise => 0
    have rises : ∀ p, h p rise = 0 := fun p => by cases p <;> rfl
    refine ⟨h, fun s => ?_, .step (.stay (clutch_turned (e := 0) (fun _ => rfl) rfl rfl))
      ⟨(· ≠ housing), turn, 1, Or.inl rfl, ⟨tab, nofun⟩, fun _ c => c, fun p c => ?_, fun p y c => ?_⟩
      (clutch_turned rises rfl rfl)⟩
    · obtain ⟨k, e, _⟩ := s tab
      have e : (1 : Int) = 0 + N * k := e
      have pos : 0 < N := by omega
      have a : 0 < k := Int.not_le.1 fun c => by
        have := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt pos)
        omega
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) (Int.le_of_lt pos)
      omega
    · cases p
      · exact absurd rfl c
      · rfl
      · rfl
    · cases p
      · cases y <;> rfl
      · cases y
        · exact absurd rfl (c nofun)
        · rfl
      · cases y
        · exact absurd rfl (c nofun)
        · rfl

/-- The main theorem for real numbers. So nothing above is about an empty case. -/
theorem real_search_complete {parts : List P} (allp : ∀ p, p ∈ parts) {N L : Int} (pos : 0 < N)
    {shape : P → R → Int → Int → Prop} {M : P → Prop} {g h : P → Ax → Int} :
    Run shape M (wrap N L (marks g) : P → Place N L Real) (wrap N L (marks h)) ↔
      Search N L shape M (names N L g) (names N L h) :=
  search_complete allp pos


/-! ### The count of full turns, and a check that the theorem can say no -/

/-- **Whole steps also keep the count of full turns.** A continuous motion of the unrolled puzzle and
a walk of whole steps join the same readings. By `run_iff_unrolled` the readings at the end of a real
motion tell how many full turns every part has made. So some walk makes exactly as many. -/
theorem unrolled_iff_clicks [Continuum T] {parts : List P} (allp : ∀ p, p ∈ parts) {N L : Int}
    {shape : P → R → Int → Int → Prop} {M : P → Prop} {g h : P → Ax → Int} :
    Glide (unroll N L shape) M (marks g : P → Ax → T) (marks h) ↔
      ∃ n, Walk (unroll N L shape) (Step M) g n h :=
  glide_walk allp all_ax

/-- A pin and a housing with two closed pockets of one cell, on opposite sides of the shaft. -/
inductive Pocket
  | body
  | pin

open Pocket

/-- A full turn has four clicks. The housing leaves the clicks 0 and 2 of the layer 0 empty. -/
def pockets : Pocket → Unit → Int → Int → Prop
  | body, _, i, j => ¬ (j = 0 ∧ i % 2 = 0)
  | pin, _, i, j => i = 0 ∧ j = 0

/-- The pin is turned by `n` clicks. -/
def pinned (n : Int) : Pocket → Ax → Int
  | pin, turn => n
  | _, _ => 0

theorem pinned_legal {n : Int} (even : n % 2 = 0) : Legal (unroll 4 0 pockets) (pinned n) := by
  refine legal_hit.2 fun p q ne ⟨_, i, j, i', j', m, hc, hd, u, v⟩ => ?_
  cases p <;> cases q
  · exact ne rfl
  · have hc : ¬ (j = 0 ∧ i % 2 = 0) := hc
    have hd : i' = 0 ∧ j' = 0 := hd
    have u : 0 + i = n + i' + 4 * m := u
    have v : 0 + j = 0 + j' := v
    omega
  · have hc : i = 0 ∧ j = 0 := hc
    have hd : ¬ (j' = 0 ∧ i' % 2 = 0) := hd
    have u : n + i = 0 + i' + 4 * m := u
    have v : 0 + j = 0 + j' := v
    omega
  · exact ne rfl

/-- **The theorem can say no.** The pin fits into both pockets, and no continuous motion takes it from
one to the other. -/
theorem sealed_pockets [Continuum T] :
    Clear pockets (wrap 4 0 (marks (pinned 0)) : Pocket → Place 4 0 T) ∧
    Clear pockets (wrap 4 0 (marks (pinned 2)) : Pocket → Place 4 0 T) ∧
    ¬ Run pockets (· = pin) (wrap 4 0 (marks (pinned 0)) : Pocket → Place 4 0 T)
        (wrap 4 0 (marks (pinned 2))) := by
  have legal : ∀ {g : Pocket → Ax → Int}, Legal (unroll 4 0 pockets) g →
      Legal (unroll 4 0 pockets) (marks g : Pocket → Ax → T) := fun ok D hD =>
    let ⟨b, hb, u⟩ := ok D hD; ⟨b, hb, u.marks⟩
  refine ⟨clear_iff.2 (legal (pinned_legal rfl)), clear_iff.2 (legal (pinned_legal rfl)), fun run => ?_⟩
  obtain ⟨h', s, n, w⟩ := (run_iff_clicks (parts := [body, pin])
    (fun p => by cases p <;> simp) (by decide)).1 run
  have stuck : h' = pinned 0 := by
    clear s
    induction w with
    | stay _ => rfl
    | @step _ g h _ s ok ih =>
      subst ih
      obtain ⟨S, x, e, unit, ⟨p, sp⟩, mov, go, rest⟩ := s
      obtain rfl : p = pin := mov p sp
      have ok := legal_hit.1 ok
      have b : ∀ y, h body y = 0 := fun y => rest body y fun c => nomatch mov body c
      exfalso
      cases x with
      | turn =>
        have a : h pin turn = 0 + e := go pin sp
        have r : h pin rise = 0 := rest pin rise fun _ => nofun
        exact ok pin body nofun ⟨(), 0, 0, e, 0, 0, ⟨rfl, rfl⟩,
          (by omega : ¬ ((0 : Int) = 0 ∧ e % 2 = 0)), by rw [a, b]; omega, by rw [r, b]⟩
      | rise =>
        have a : h pin rise = 0 + e := go pin sp
        have r : h pin turn = 0 := rest pin turn fun _ => nofun
        exact ok pin body nofun ⟨(), 0, 0, 0, e, 0, ⟨rfl, rfl⟩,
          (by omega : ¬ (e = 0 ∧ (0 : Int) % 2 = 0)), by rw [r, b]; omega, by rw [a, b]; omega⟩
  subst stuck
  obtain ⟨k, e, _⟩ := s pin
  have e : (0 : Int) = 2 + 4 * k := e
  omega

end CylinderMotion

#print axioms CylinderMotion.clear_iff
#print axioms CylinderMotion.run_iff_unrolled
#print axioms CylinderMotion.run_iff_clicks
#print axioms CylinderMotion.run_iff_rounded
#print axioms CylinderMotion.search_complete
#print axioms CylinderMotion.printed_iff_clicks
#print axioms CylinderMotion.single_clicks
#print axioms CylinderMotion.run_iff_single
#print axioms CylinderMotion.clutch_needs_both
#print axioms CylinderMotion.real_search_complete
#print axioms CylinderMotion.unrolled_iff_clicks
#print axioms CylinderMotion.sealed_pockets
