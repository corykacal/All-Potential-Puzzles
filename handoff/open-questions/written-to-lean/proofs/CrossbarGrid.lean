-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import GridMotion
import LongPlays
/-!
Sliding freely gives nothing that whole steps do not give.

Take bars on straight tracks. The places on a track are 0, 1, ..., top, one pitch apart. Rules say
which two places of two different bars may not occur together. In a real puzzle each forbidden pair
of places is a stud, and the two bars collide when both are closer than `r` to their two places. The
bars can stop anywhere between the places, and all of them can move at once. This file proves that
for a radius `r` of more than one half and at most one pitch such motion joins two legal grid poses
exactly when legal steps of one bar by one place join them. Theorems about steps through whole places
therefore also hold for real sliding.

`PairGates.Machine`, `Legal`, `Steps` and `Realizes` are those of PairGates.lean, and `Moves` and
`Distance` are those of LongPlays.lean. The line, `Continuous` and the real numbers `Real` are those
of GridMotion.lean. The theorems hold for every line without gaps, and the real numbers are one.

What is proved for the machines of PairGates.lean:

* `slide_iff_steps`: for `1/2 < r <= 1` a continuous motion joins two legal grid poses exactly when
  legal steps join them.
* `fits_at`, `seat_exists`, `slide_home`, `home_unique`: a grid pose is allowed exactly when it is
  legal. In every allowed pose each bar is closer than `r` to one of its places. For every choice of
  such places the grid pose is legal, and all bars can go there at once on straight ways. Any two
  grid poses that can be reached are joined by steps.
* `slide_iff_rounded`: the first theorem for any two allowed poses. Round both of them to such places.
* `slide_iff_rule`: if a machine realizes a rule by steps, then it also realizes it with sliding.
* `radius_exact`: the range `1/2 < r <= 1` is exact. For every other radius the theorem fails for a
  machine with two bars. At `r <= 1/2` a bar can stop between two studs and meet neither
  (`fence_open`, `fence_shut`). At `r > 1` a stud also closes the row next to it (`wall_shut`,
  `wall_steps`). `in_range_frac` reads the range off a fraction.

More general collisions:

* `bumps_iff_steps`: every stud can have its own width on every side, and a forbidden pattern can name
  any number of bars. It is enough that each bump contains its own place and no other place, and that
  two bumps of one bar at neighboring places overlap. There are finitely many patterns here.
* `Fit.settle`, `Fit.settle_one`: then every free pose can go straight to a legal grid pose, and that
  pose is unique up to steps.
* `shapes_iff_steps`: collision sets of any shape. Choose one pivot inside every cell of every track.
  Each set contains the box from the pivot before its place to the pivot after it, and it stays less
  than one place away from its place. Nothing else is asked, and the sets need not be convex.
* `wheels_iff_clicks`: the first theorem with some bars replaced by wheels. After the last place of a
  wheel comes its place 0.

Counting, with a pitch of `D` units and a radius of `R` units, `D < 2 R` and `R <= D`:

* `jumps_bound`: look at a motion only now and then, so that no bar moves by `2 R - D` units or more
  between two looks. Then it gives a play of `m` moves between its ends. There is at most one move for
  every bar and every look, and `(2 R - D) m` is at most the travel of all bars together.
* `moves_jumps`: a play of `m` moves is a motion with a travel of `m` pitches.
* `least_travel`: for a radius of a full pitch the least travel is the least number of moves.
* `jump_sharp`: the limit `2 R - D` is sharp. A jump of this length can pass a closed corner.

How the proof works. Call a place near if the bar is closer than `r` to it. A radius of more than one
half means that every bar always has one or two near places. A pose is allowed exactly when every
choice of near places is a legal grid pose. All these choices are joined by steps, since one bar after
the other can change its choice. During a short time near places do not get lost. So the grid poses
around a moving pose always lie in one piece of the step graph, and time has no gaps. In the proof the
near places are given by pivots, one in every cell, and a bar is rounded at the pivots.

What is not covered. The parts are ideal. They do not tilt and have no play, and each bar moves
freely on its own track. Nothing is said about one action that moves several parts to their stops,
such as a flip of the whole puzzle. Travel can be shorter than in whole steps when the radius is less
than a pitch. The file is about which poses can be reached. Loops of motions and the shape of the
space of poses are in CrossbarRetract.lean, for one common radius.

See research/universal/crossbar_retract.md.
-/
namespace CrossbarGrid
open GridMotion GridMotion.Line
open GridMotion.Continuum (total dense antisymm floor_le neg neg_neg neg_le neg_zero neg_shift)

variable {I K T S : Type}

/-! ### Small facts about the line -/

theorem lt_trans [Continuum T] {r s t : T} (h : lt r s) (i : lt s t) : lt r t :=
  lt_of_lt_le h (le_of_lt i)

theorem lt_mark [Line T] {m n : Int} (h : m < n) : lt (mark m : T) (mark n) := fun c => by
  have := whole_mono c
  rw [whole_mark, whole_mark] at this
  omega

theorem le_mark [Line T] {m n : Int} : le (mark m : T) (mark n) ↔ m ≤ n :=
  ⟨fun h => Int.not_lt.1 fun c => lt_mark c h, mark_le⟩

theorem mark_lt [Line T] {m n : Int} : lt (mark m : T) (mark n) ↔ m < n :=
  ⟨fun h => Int.not_le.1 fun c => h (mark_le c), lt_mark⟩

theorem below_next [Line T] (t : T) : lt t (mark (whole t + 1)) := fun c => by
  have := whole_mono c
  rw [whole_mark] at this
  omega

/-! ### Tracks, places and walks -/

/-- A point of a track. A track `some m` runs from place 0 to place `m`. A track `none` has no
ends. -/
def On [Line T] (track : Option Nat) (x : T) : Prop :=
  ∀ m, track = some m → le zero x ∧ le x (mark m)

/-- A place of a track. -/
def Seat (track : Option Nat) (a : Int) : Prop := ∀ m, track = some m → 0 ≤ a ∧ a ≤ m

/-- Sliders with forbidden patterns. A pattern names some of the sliders and one place for each of
them. -/
structure Board (K I : Type) where
  track : I → Option Nat
  part : K → I → Prop
  place : K → I → Int

/-- A legal grid pose. Every slider is at a place of its track and no pattern is complete. -/
def Board.Good (B : Board K I) (g : I → Int) : Prop :=
  (∀ i, Seat (B.track i) (g i)) ∧ ∀ k, ¬ ∀ i, B.part k i → g i = B.place k i

/-- A pose between places. `F k` is the set of poses in which the pattern `k` collides. -/
def Board.Free [Line T] (B : Board K I) (F : K → (I → T) → Prop) (x : I → T) : Prop :=
  (∀ i, On (B.track i) (x i)) ∧ ∀ k, ¬ F k x

/-- Slider `i` moves by one place and the others rest. -/
def Turn (i : I) (g h : I → Int) : Prop := (h i = g i + 1 ∨ g i = h i + 1) ∧ ∀ j, j ≠ i → h j = g j

/-- A walk of `n` whole steps through the poses in `G`. -/
inductive Steps (G : (I → Int) → Prop) (g : I → Int) : Nat → (I → Int) → Prop
  | stay : G g → Steps G g 0 g
  | step {n h k i} : Steps G g n h → Turn i h k → G k → Steps G g (n + 1) k

/-- A continuous motion from `x` to `y` through the poses in `X`. All sliders may move at once. -/
def Motion [Line T] (X : (I → T) → Prop) (x y : I → T) : Prop :=
  ∃ path : T → I → T, (∀ i, Continuous fun t => path t i) ∧ (∀ t, X (path t)) ∧
    ∃ s e, path s = x ∧ path e = y

/-- A grid pose on the line. -/
def spot [Line T] (g : I → Int) : I → T := fun i => mark (g i)

theorem Turn.symm {i : I} {g h : I → Int} (t : Turn i g h) : Turn i h g :=
  ⟨t.1.symm, fun j ne => (t.2 j ne).symm⟩

theorem Steps.first {G : (I → Int) → Prop} {g h : I → Int} {n : Nat} (w : Steps G g n h) : G g := by
  induction w with
  | stay ok => exact ok
  | step _ _ _ ih => exact ih

theorem Steps.last {G : (I → Int) → Prop} {g h : I → Int} {n : Nat} : Steps G g n h → G h
  | .stay ok => ok
  | .step _ _ ok => ok

theorem Steps.trans {G : (I → Int) → Prop} {g h k : I → Int} {m n : Nat} (u : Steps G g m h)
    (v : Steps G h n k) : Steps G g (m + n) k := by
  induction v with
  | stay _ => exact u
  | step _ t ok ih => exact .step ih t ok

theorem Steps.symm {G : (I → Int) → Prop} {g h : I → Int} {n : Nat} (u : Steps G g n h) :
    Steps G h n g := by
  induction u with
  | stay ok => exact .stay ok
  | step w t ok ih =>
    have := (Steps.step (.stay ok) t.symm w.last).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at this

/-! ### Rounding at pivots -/

/-- One pivot strictly inside every cell of every track. -/
def Pivots [Line T] (c : I → Int → T) : Prop :=
  ∀ i k, lt (mark k) (c i k) ∧ lt (c i k) (mark (k + 1))

/-- `a` is the place to which `t` is rounded. A point that sits on a pivot has two such places. -/
def RoundsTo [Line T] (c : Int → T) (t : T) (a : Int) : Prop := le (c (a - 1)) t ∧ le t (c a)

/-- `g` is a rounding of the pose `x`. -/
def Rounds [Line T] (c : I → Int → T) (x : I → T) (g : I → Int) : Prop :=
  ∀ i, RoundsTo (c i) (x i) (g i)

section
variable [Continuum T] {c : Int → T} (hc : ∀ k, lt (mark k) (c k) ∧ lt (c k) (mark (k + 1)))
include hc

theorem pivot_le {a b : Int} : le (c a) (c b) ↔ a ≤ b := by
  constructor
  · intro h
    refine Int.not_lt.1 fun l => ?_
    exact lt_trans (lt_of_lt_le (hc b).2 (mark_le (by omega : b + 1 ≤ a))) (hc a).1 h
  · intro h
    by_cases e : a = b
    · subst e
      exact le_self _
    · exact le_of_lt (lt_trans (lt_of_lt_le (hc a).2 (mark_le (by omega : a + 1 ≤ b))) (hc b).1)

theorem near_exists (t : T) : ∃ a, RoundsTo c t a := by
  by_cases h : le t (c (whole t))
  · refine ⟨whole t, ?_, h⟩
    have := lt_of_lt_le (hc (whole t - 1)).2 (mark_le (by omega : whole t - 1 + 1 ≤ whole t))
    exact le_trans (le_of_lt this) (floor_le t)
  · refine ⟨whole t + 1, ?_, ?_⟩
    · rw [Int.add_sub_cancel]
      exact le_of_lt h
    · exact le_of_lt (lt_trans (below_next t) (hc _).1)

theorem near_mark {a b : Int} : RoundsTo c (mark a) b ↔ b = a := by
  constructor
  · rintro ⟨h, h'⟩
    have u := mark_lt.1 (lt_of_lt_le (hc (b - 1)).1 h)
    have v := mark_lt.1 (lt_of_le_lt h' (hc b).2)
    omega
  · rintro rfl
    refine ⟨?_, le_of_lt (hc b).1⟩
    have := (hc (b - 1)).2
    rw [Int.sub_add_cancel] at this
    exact le_of_lt this

theorem near_close {t : T} {a b : Int} (h : RoundsTo c t a) (h' : RoundsTo c t b) : a ≤ b + 1 := by
  have := (pivot_le hc).1 (le_trans h.1 h'.2)
  omega

theorem near_range {t : T} {a : Int} (h : RoundsTo c t a) :
    lt (mark (a - 1)) t ∧ lt t (mark (a + 1)) :=
  ⟨lt_of_lt_le (hc (a - 1)).1 h.1, lt_of_le_lt h.2 (hc a).2⟩

theorem near_seat {track : Option Nat} {t : T} {a : Int} (on : On track t) (h : RoundsTo c t a) :
    Seat track a := by
  intro m e
  obtain ⟨u, v⟩ := on m e
  obtain ⟨l, r⟩ := near_range hc h
  rw [← mark_zero] at u
  have := mark_lt.1 (lt_of_le_lt u r)
  have := mark_lt.1 (lt_of_lt_le l v)
  omega

/-- Shortly before and after the time `t` a moving point has no roundings that it does not have at
the time `t`. -/
theorem near_around {f : T → T} (cf : Continuous f) (t : T) :
    Around t fun w => ∀ a, RoundsTo c (f w) a → RoundsTo c (f t) a := by
  have low := floor_le (f t)
  have high := below_next (f t)
  generalize whole (f t) = k at low high
  obtain ⟨b, hb, hb'⟩ : ∃ b, lt (f t) (c b) ∧ le (c (b - 1)) (f t) := by
    by_cases h : lt (f t) (c k)
    · refine ⟨k, h, le_trans (le_of_lt ?_) low⟩
      have := (hc (k - 1)).2
      rwa [Int.sub_add_cancel] at this
    · refine ⟨k + 1, lt_trans high (hc _).1, ?_⟩
      rw [Int.add_sub_cancel]
      exact Classical.byContradiction h
  obtain ⟨a, ha, ha'⟩ : ∃ a, lt (c a) (f t) ∧ le (f t) (c (a + 1)) := by
    by_cases h : lt (c k) (f t)
    · exact ⟨k, h, le_of_lt (lt_trans high (hc _).1)⟩
    · refine ⟨k - 1, lt_of_lt_le ?_ low, ?_⟩
      · have := (hc (k - 1)).2
        rwa [Int.sub_add_cancel] at this
      · rw [Int.sub_add_cancel]
        exact Classical.byContradiction h
  refine (((cf t _).1 ha).and ((cf t _).2 hb)).mono fun w q v h => ⟨?_, ?_⟩
  · have : ¬ b ≤ v - 1 := fun l => lt_of_le_lt h.1 q.2 ((pivot_le hc).2 l)
    exact le_trans ((pivot_le hc).2 (by omega)) hb'
  · have : ¬ v ≤ a := fun l => lt_of_lt_le q.1 h.2 ((pivot_le hc).2 l)
    exact le_trans ha' ((pivot_le hc).2 (by omega))

end

/-! ### Two roundings of one pose -/

open Classical in
/-- The pose in which the sliders in `l` stand as in `h` and the others as in `g`. -/
noncomputable def blend (g h : I → Int) (l : List I) : I → Int := fun i => if i ∈ l then h i else g i

theorem blend_rule {Q : I → Int → Prop} {g h : I → Int} (a : ∀ i, Q i (g i)) (b : ∀ i, Q i (h i))
    (l : List I) (i : I) : Q i (blend g h l i) := by
  unfold blend
  by_cases m : i ∈ l
  · rw [if_pos m]
    exact b i
  · rw [if_neg m]
    exact a i

/-- One for every slider that stands differently and zero for the others. -/
def differ [DecidableEq S] (g h : I → S) (i : I) : Nat := if g i = h i then 0 else 1

/-- Two poses that differ by at most one place for every slider are joined by one step for every
slider that stands differently, if all mixtures of the two are good. -/
theorem blend_count {G : (I → Int) → Prop} {g h : I → Int}
    (near : ∀ i, g i ≤ h i + 1 ∧ h i ≤ g i + 1) :
    ∀ l : List I, (∀ l' : List I, G (blend g h l')) →
      ∃ n, n ≤ PairGates.total (differ g h) l ∧ Steps G g n (blend g h l)
  | [], ok => by
    have e : blend g h [] = g := by
      funext i
      simp [blend]
    refine ⟨0, Nat.le_refl _, ?_⟩
    have := ok []
    rw [e] at this ⊢
    exact .stay this
  | i :: l, ok => by
    obtain ⟨n, le, w⟩ := blend_count near l ok
    have sum : PairGates.total (differ g h) (i :: l) =
      differ g h i + PairGates.total (differ g h) l := rfl
    have other : ∀ j, j ≠ i → blend g h (i :: l) j = blend g h l j := by
      intro j ne
      unfold blend
      by_cases m : j ∈ l
      · rw [if_pos m, if_pos (List.mem_cons_of_mem i m)]
      · rw [if_neg m, if_neg fun c => (List.mem_cons.1 c).elim ne m]
    have here : blend g h (i :: l) i = h i := if_pos (List.mem_cons_self i l)
    by_cases same : blend g h l i = h i
    · have e : blend g h (i :: l) = blend g h l := by
        funext j
        by_cases c : j = i
        · rw [c, here, same]
        · exact other j c
      rw [e]
      exact ⟨n, by omega, w⟩
    · have : blend g h l i = g i := by
        unfold blend at same ⊢
        by_cases m : i ∈ l
        · rw [if_pos m] at same
          exact absurd rfl same
        · exact if_neg m
      rw [this] at same
      have one : differ g h i = 1 := if_neg same
      refine ⟨n + 1, by omega, .step w (i := i) ⟨?_, other⟩ (ok _)⟩
      rw [here, this]
      have := near i
      omega

theorem differ_length [DecidableEq S] (g h : I → S) : ∀ l : List I,
    PairGates.total (differ g h) l ≤ l.length
  | [] => Nat.le_refl 0
  | i :: l => by
    have := differ_length g h l
    have : differ g h i ≤ 1 := by
      unfold differ
      split <;> omega
    show differ g h i + PairGates.total (differ g h) l ≤ l.length + 1
    omega

theorem blend_all {g h : I → Int} {sliders : List I} (all : ∀ i, i ∈ sliders) :
    blend g h sliders = h := by
  funext i
  exact if_pos (all i)

/-- What a rule about rounding has to give: every rounding of a pose in `X` is a grid pose in
`G`. -/
def Safe [Line T] (c : I → Int → T) (X : (I → T) → Prop) (G : (I → Int) → Prop) : Prop :=
  ∀ x g, X x → Rounds c x g → G g

theorem rounds_steps [Continuum T] {c : I → Int → T} (hc : Pivots c) {X : (I → T) → Prop}
    {G : (I → Int) → Prop} (safe : Safe c X G) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {x : I → T} (ok : X x) {g h : I → Int} (hg : Rounds c x g) (hh : Rounds c x h) :
    ∃ n, Steps G g n h := by
  have w := blend_count (G := G) (g := g) (h := h)
    (fun i => ⟨near_close (hc i) (hg i) (hh i), near_close (hc i) (hh i) (hg i)⟩) sliders
    (fun l => safe x _ ok fun i => blend_rule (Q := fun i a => RoundsTo (c i) (x i) a) hg hh l i)
  rw [blend_all all] at w
  exact ⟨_, w.choose_spec.2⟩

theorem rounds_exists [Continuum T] {c : I → Int → T} (hc : Pivots c) (x : I → T) :
    ∃ g, Rounds c x g :=
  ⟨fun i => Classical.choose (near_exists (hc i) (x i)),
    fun i => Classical.choose_spec (near_exists (hc i) (x i))⟩

theorem rounds_spot [Continuum T] {c : I → Int → T} (hc : Pivots c) {g h : I → Int} :
    Rounds c (spot g) h ↔ h = g :=
  ⟨fun r => funext fun i => (near_mark (hc i)).1 (r i), fun e i => (near_mark (hc i)).2 (by rw [e])⟩

/-- **Motion gives steps.** A continuous motion joins only poses whose roundings are joined by whole
steps. -/
theorem motion_steps [Continuum T] {c : I → Int → T} (hc : Pivots c) {X : (I → T) → Prop}
    {G : (I → Int) → Prop} (safe : Safe c X G) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {x y : I → T} (m : Motion X x y) {g h : I → Int} (hg : Rounds c x g) (hh : Rounds c y h) :
    ∃ n, Steps G g n h := by
  obtain ⟨path, cont, ok, s, e, rfl, rfl⟩ := m
  have loc : ∀ t, Around t fun w => ∀ g, Rounds c (path w) g → Rounds c (path t) g := fun t =>
    (Around.all (fun i => near_around (hc i) (cont i) t) sliders).mono
      fun w q g r i => q i (all i) _ (r i)
  have key := never_changes (C := fun t => ∃ v, Rounds c (path t) v ∧ ∃ n, Steps G g n v)
    (fun t => (loc t).mono fun w q => ⟨fun ⟨v, r, j⟩ => ⟨v, q v r, j⟩, fun ⟨v, r, n, j⟩ => by
      obtain ⟨u, ru⟩ := rounds_exists hc (path w)
      obtain ⟨k, i⟩ := rounds_steps hc safe all (ok t) r (q u ru)
      exact ⟨u, ru, n + k, j.trans i⟩⟩) (s := s) (e := e)
    ⟨g, hg, 0, .stay (safe _ _ (ok s) hg)⟩
  obtain ⟨v, r, n, j⟩ := key
  obtain ⟨k, i⟩ := rounds_steps hc safe all (ok e) r hh
  exact ⟨n + k, j.trans i⟩

/-! ### Motions can be joined -/

/-- A motion that rests at `x` up to the time zero and at `y` from the time `n` on. -/
def Run [Line T] (X : (I → T) → Prop) (x : I → T) (n : Nat) (y : I → T) : Prop :=
  ∃ path : T → I → T, (∀ i, Continuous fun t => path t i) ∧ (∀ t, X (path t)) ∧
    (∀ t, le t zero → path t = x) ∧ ∀ t, le (mark n) t → path t = y

theorem Run.motion [Line T] {X : (I → T) → Prop} {x y : I → T} {n : Nat} (u : Run X x n y) :
    Motion X x y :=
  let ⟨path, cont, ok, low, high⟩ := u
  ⟨path, cont, ok, zero, mark n, low _ (le_self _), high _ (le_self _)⟩

theorem Run.stay [Line T] {X : (I → T) → Prop} {x : I → T} (ok : X x) : Run X x 0 x :=
  ⟨fun _ => x, fun _ => continuous_const _, fun _ => ok, fun _ _ => rfl, fun _ _ => rfl⟩

open Classical in
theorem Run.trans [Continuum T] {X : (I → T) → Prop} {x y z : I → T} {m n : Nat}
    (u : Run X x m y) (v : Run X y n z) : Run X x (m + n) z := by
  obtain ⟨f, cf, okf, lf, rf⟩ := u
  obtain ⟨g, cg, okg, lg, rg⟩ := v
  have back : shift (mark m : T) (-m) = zero := by
    rw [shift_mark, Int.add_right_neg, mark_zero]
  have past : ∀ t : T, le (mark (m + n : Nat)) t → le (mark n) (shift t (-m)) := fun t h => by
    have := shift_mono (-m) h
    rwa [shift_mark, (by omega : ((m + n : Nat) : Int) + -(m : Int) = n)] at this
  let path : T → I → T := fun t i => if le t (mark m) then f t i else g (shift t (-m)) i
  have early : ∀ t, le t (mark m) → path t = f t := fun t h => funext fun i => if_pos h
  have late : ∀ t, ¬ le t (mark m) → path t = g (shift t (-m)) := fun t h =>
    funext fun i => if_neg h
  refine ⟨path, fun i => paste (cf i) ((cg i).comp (continuous_shift _)) ?_, fun t => ?_,
    fun t h => ?_, fun t h => ?_⟩
  · show f (mark m) i = g (shift (mark m) (-m)) i
    rw [back, rf _ (le_self _), lg _ (le_self _)]
  · by_cases i : le t (mark m)
    · rw [early t i]
      exact okf t
    · rw [late t i]
      exact okg _
  · rw [early t (le_trans h (by rw [← mark_zero]; exact mark_le (by omega)))]
    exact lf t h
  · by_cases i : le t (mark m)
    · rw [early t i, rf t (le_trans (mark_le (by omega)) h), ← lg zero (le_self _)]
      refine rg _ (le_trans (past t h) ?_)
      rw [← back]
      exact shift_mono _ i
    · rw [late t i]
      exact rg _ (past t h)

theorem Run.symm [Continuum T] {X : (I → T) → Prop} {x y : I → T} {n : Nat} (u : Run X x n y) :
    Run X y n x := by
  obtain ⟨f, cf, ok, low, high⟩ := u
  refine ⟨fun t => f (shift (neg t) n), fun i =>
    (cf i).comp ((continuous_shift _).comp continuous_neg), fun t => ok _,
    fun t h => high _ ?_, fun t h => low _ ?_⟩
  · have := shift_mono n (neg_le h)
    rwa [neg_zero] at this
  · have := shift_mono n (neg_le h)
    rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this

/-- What a rule has to give for the way back: on a whole step between good poses nothing
collides. -/
def Open [Line T] (X : (I → T) → Prop) (G : (I → Int) → Prop) : Prop :=
  ∀ i g h (x : I → T), G g → G h → Turn i g h → (∀ j, j ≠ i → x j = mark (g j)) →
    ((le (mark (g i)) (x i) ∧ le (x i) (mark (h i))) ∨
      (le (mark (h i)) (x i) ∧ le (x i) (mark (g i)))) → X x

open Classical in
/-- **Steps give motion.** A walk of whole steps is a continuous motion that takes one unit of time
for each step. -/
theorem steps_run [Continuum T] {X : (I → T) → Prop} {G : (I → Int) → Prop} (free : Open X G)
    (rest : ∀ g, G g → X (spot g)) {g h : I → Int} {n : Nat} (w : Steps G g n h) :
    Run X (spot g) n (spot h) := by
  induction w with
  | stay ok => exact .stay (rest _ ok)
  | @step n h k i w t ok ih =>
    refine ih.trans (n := 1) ?_
    obtain ⟨e, unit, move⟩ : ∃ e : Int, (e = 1 ∨ e = -1) ∧ k i = h i + e :=
      t.1.elim (fun c => ⟨1, .inl rfl, c⟩) fun c => ⟨-1, .inr rfl, by omega⟩
    obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) unit
    let path : T → I → T := fun s j => if j = i then shift (θ s) (h i) else mark (h j)
    have here : ∀ s, path s i = shift (θ s) (h i) := fun _ => if_pos rfl
    have other : ∀ s j, j ≠ i → path s j = mark (h j) := fun _ _ c => if_neg c
    refine ⟨path, fun j => ?_, fun s => ?_, fun s c => ?_, fun s c => ?_⟩
    · by_cases c : j = i
      · simp only [path, if_pos c]
        exact (continuous_shift _).comp cont
      · simp only [path, if_neg c]
        exact continuous_const _
    · refine free i h k (path s) w.last ok t (other s) ?_
      rw [here, move, Int.add_comm (h i) e, ← shift_mark, ← Int.zero_add (h i), ← shift_mark,
        mark_zero, Int.zero_add]
      exact (mid s).imp (fun c => ⟨shift_mono _ c.1, shift_mono _ c.2⟩)
        fun c => ⟨shift_mono _ c.1, shift_mono _ c.2⟩
    · funext j
      by_cases d : j = i
      · rw [d, here, low s c]
        show shift zero (h i) = mark (h i)
        rfl
      · exact other s j d
    · funext j
      by_cases d : j = i
      · rw [d, here, high s c, shift_mark]
        show mark _ = mark (k i)
        rw [move, Int.add_comm]
      · rw [other s j d]
        show mark _ = mark (k j)
        rw [t.2 j d]

/-! ### Collision sets of any shape -/

/-- A walk of whole steps is a motion, if a pattern collides only with poses that are less than one
place away from all its places. -/
theorem shapes_run [Continuum T] (B : Board K I) {F : K → (I → T) → Prop}
    (outer : ∀ k x, F k x → ∀ i, B.part k i →
      lt (mark (B.place k i - 1)) (x i) ∧ lt (x i) (mark (B.place k i + 1)))
    {g h : I → Int} {n : Nat} (w : Steps B.Good g n h) : Run (B.Free F) (spot g) n (spot h) := by
  have free : Open (B.Free F) B.Good := by
    intro i g h x ok ok' t other mid
    refine ⟨fun j m e => ?_, fun k hit => ?_⟩
    · by_cases c : j = i
      · subst c
        have a := ok.1 j m e
        have b := ok'.1 j m e
        rw [← mark_zero]
        exact mid.elim (fun q => ⟨le_trans (mark_le a.1) q.1, le_trans q.2 (mark_le b.2)⟩)
          fun q => ⟨le_trans (mark_le b.1) q.1, le_trans q.2 (mark_le a.2)⟩
      · rw [other j c, ← mark_zero]
        exact ⟨mark_le (ok.1 j m e).1, mark_le (ok.1 j m e).2⟩
    · have near := outer k x hit
      have rest : ∀ j, j ≠ i → B.part k j → g j = B.place k j := fun j c p => by
        have := near j p
        rw [other j c] at this
        have := mark_lt.1 this.1
        have := mark_lt.1 (near j p |>.2 |> fun q => by rwa [other j c] at q)
        omega
      by_cases p : B.part k i
      · have q := near i p
        have one := t.1
        have : g i = B.place k i ∨ h i = B.place k i := by
          rcases mid with m | m
          · have := mark_lt.1 (lt_of_lt_le q.1 m.2)
            have := mark_lt.1 (lt_of_le_lt m.1 q.2)
            have := le_mark.1 (le_trans m.1 m.2)
            omega
          · have := mark_lt.1 (lt_of_lt_le q.1 m.2)
            have := mark_lt.1 (lt_of_le_lt m.1 q.2)
            have := le_mark.1 (le_trans m.1 m.2)
            omega
        rcases this with e | e
        · exact ok.2 k fun j pj => by
            by_cases c : j = i
            · rw [c]; exact e
            · exact rest j c pj
        · exact ok'.2 k fun j pj => by
            by_cases c : j = i
            · rw [c]; exact e
            · rw [t.2 j c]
              exact rest j c pj
      · exact ok.2 k fun j pj => rest j (fun c => p (c ▸ pj)) pj
  have still : ∀ g, B.Good g → B.Free F (spot g) := fun g ok => by
    refine ⟨fun i m e => ?_, fun k hit => ok.2 k fun i p => ?_⟩
    · rw [← mark_zero]
      exact ⟨mark_le (ok.1 i m e).1, mark_le (ok.1 i m e).2⟩
    · have q := outer k _ hit i p
      have := mark_lt.1 q.1
      have := mark_lt.1 q.2
      omega
  exact steps_run free still w

/-- **Steps are enough for collision sets of any shape.** -/
theorem shapes_iff_steps [Continuum T] {sliders : List I} (all : ∀ i, i ∈ sliders)
    (B : Board K I) {F : K → (I → T) → Prop} {c : I → Int → T} (pivots : Pivots c)
    (inner : ∀ k x, (∀ i, On (B.track i) (x i)) →
      (∀ i, B.part k i → le (c i (B.place k i - 1)) (x i) ∧ le (x i) (c i (B.place k i))) → F k x)
    (outer : ∀ k x, F k x → ∀ i, B.part k i →
      lt (mark (B.place k i - 1)) (x i) ∧ lt (x i) (mark (B.place k i + 1)))
    {g h : I → Int} :
    Motion (B.Free F) (spot g) (spot h) ↔ ∃ n, Steps B.Good g n h := by
  have safe : Safe c (B.Free F) B.Good := fun x g ok r =>
    ⟨fun i => near_seat (pivots i) (ok.1 i) (r i), fun k hit => ok.2 k (inner k x ok.1 fun i p => by
      rw [← hit i p]
      exact r i)⟩
  exact ⟨fun m => motion_steps pivots safe all m ((rounds_spot pivots).2 rfl)
    ((rounds_spot pivots).2 rfl), fun ⟨_, w⟩ => (shapes_run B outer w).motion⟩

/-! ### Bumps of unequal width -/

/-- The bumps of a pattern collide when every slider of the pattern is strictly between the ends
`lo` and `hi` of its bump. -/
def Hit [Line T] (B : Board K I) (lo hi : K → I → T) (k : K) (x : I → T) : Prop :=
  ∀ i, B.part k i → lt (lo k i) (x i) ∧ lt (x i) (hi k i)

/-- The bumps and a pivot in every cell. A bump reaches past the pivot on both sides and stops at
the neighboring places at the latest. -/
structure Fit [Line T] (B : Board K I) (lo hi : K → I → T) (c : I → Int → T) : Prop where
  pivots : Pivots c
  low : ∀ k i, B.part k i → lt (lo k i) (c i (B.place k i - 1))
  high : ∀ k i, B.part k i → lt (c i (B.place k i)) (hi k i)
  below : ∀ k i, B.part k i → le (mark (B.place k i - 1)) (lo k i)
  above : ∀ k i, B.part k i → le (hi k i) (mark (B.place k i + 1))

section
variable [Continuum T] {B : Board K I} {lo hi : K → I → T} {c : I → Int → T}

theorem Fit.iff_steps (fit : Fit B lo hi c) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {g h : I → Int} :
    Motion (B.Free (Hit B lo hi)) (spot g) (spot h) ↔ ∃ n, Steps B.Good g n h :=
  shapes_iff_steps all B fit.pivots
    (fun k _ _ near i p => ⟨lt_of_lt_le (fit.low k i p) (near i p).1,
      lt_of_le_lt (near i p).2 (fit.high k i p)⟩)
    (fun k _ hit i p => ⟨lt_of_le_lt (fit.below k i p) (hit i p).1,
      lt_of_lt_le (hit i p).2 (fit.above k i p)⟩)

theorem Fit.safe (fit : Fit B lo hi c) : Safe c (B.Free (Hit B lo hi)) B.Good := fun x _ ok r =>
  ⟨fun i => near_seat (fit.pivots i) (ok.1 i) (r i), fun k hit => ok.2 k fun i p => by
    have q := r i
    rw [hit i p] at q
    exact ⟨lt_of_lt_le (fit.low k i p) q.1, lt_of_le_lt q.2 (fit.high k i p)⟩⟩

/-- `y` lies between `x` and the grid pose `g` for every slider. -/
def Toward (x : I → T) (g : I → Int) (y : I → T) : Prop :=
  ∀ i, (le (x i) (y i) ∧ le (y i) (mark (g i))) ∨ (le (mark (g i)) (y i) ∧ le (y i) (x i))

/-- A pose stays free while every slider goes straight to the place to which it is rounded. -/
theorem Fit.toward (fit : Fit B lo hi c) {x y : I → T} {g : I → Int}
    (ok : B.Free (Hit B lo hi) x) (r : Rounds c x g)
    (mid : Toward x g y) : B.Free (Hit B lo hi) y := by
  refine ⟨fun i m e => ?_, fun k hit => ok.2 k fun i p => ?_⟩
  · have a := ok.1 i m e
    have b := near_seat (fit.pivots i) (ok.1 i) (r i) m e
    have b1 : le (zero : T) (mark (g i)) := by
      rw [← mark_zero]
      exact mark_le b.1
    exact (mid i).elim (fun q => ⟨le_trans a.1 q.1, le_trans q.2 (mark_le b.2)⟩)
      fun q => ⟨le_trans b1 q.1, le_trans q.2 a.2⟩
  · have h := hit i p
    have q := r i
    constructor
    · intro l
      -- `x i` is not above the bump's low end, so the slider is rounded to a smaller place
      have s : g i ≤ B.place k i - 1 := by
        have := mt (pivot_le (fit.pivots i)).2
          (lt_of_le_lt (le_trans q.1 l) (fit.low k i p))
        omega
      rcases mid i with m | m
      · exact h.1 (le_trans (le_trans m.2 (mark_le s)) (fit.below k i p))
      · exact h.1 (le_trans m.2 l)
    · intro l
      have s : B.place k i + 1 ≤ g i := by
        have := mt (pivot_le (fit.pivots i)).2
          (lt_of_lt_le (fit.high k i p) (le_trans l q.2))
        omega
      rcases mid i with m | m
      · exact h.2 (le_trans l m.1)
      · exact h.2 (le_trans (le_trans (fit.above k i p) (mark_le s)) m.1)

open Classical in
/-- The higher of two points. -/
noncomputable def upper (s t : T) : T := if le s t then t else s

theorem upper_le (s t : T) : le s (upper s t) ∧ le t (upper s t) := by
  unfold upper
  by_cases c : le s t
  · rw [if_pos c]
    exact ⟨c, le_self _⟩
  · rw [if_neg c]
    exact ⟨le_self _, le_of_lt c⟩

theorem lower_le (s t : T) : le (lower s t) s ∧ le (lower s t) t := by
  unfold lower
  by_cases c : le s t
  · rw [if_pos c]
    exact ⟨le_self _, c⟩
  · rw [if_neg c]
    exact ⟨le_of_lt c, le_self _⟩

theorem upper_pick {Q : T → Prop} {s t : T} (a : Q s) (b : Q t) : Q (upper s t) := by
  unfold upper
  by_cases c : le s t
  · rwa [if_pos c]
  · rwa [if_neg c]

theorem lower_pick {Q : T → Prop} {s t : T} (a : Q s) (b : Q t) : Q (lower s t) := by
  unfold lower
  by_cases c : le s t
  · rwa [if_pos c]
  · rwa [if_neg c]

open Classical in
/-- All sliders go straight to a grid pose that is less than one place away. -/
theorem straight_run {X : (I → T) → Prop} {x : I → T} {g : I → Int}
    (near : ∀ i, lt (mark (g i - 1)) (x i) ∧ lt (x i) (mark (g i + 1)))
    (ok : ∀ y, Toward x g y → X y) : Run X x 1 (spot g) := by
  obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) (e := 1) (Or.inl rfl)
  have mid : ∀ t, le zero (θ t) ∧ le (θ t) (mark 1) := fun t => (mid t).elim id fun c =>
    absurd (le_trans c.1 c.2) (by rw [← mark_zero]; exact lt_mark (by omega))
  let up (i : I) (t : T) : T := upper (shift (θ t) (g i - 1)) (x i)
  let down (i : I) (t : T) : T := lower (shift (neg (θ t)) (g i + 1)) (x i)
  have s0 : ∀ n : Int, shift (zero : T) n = mark n := fun _ => rfl
  have s1 : ∀ n : Int, shift (mark 1 : T) (n - 1) = mark n := fun n => by
    rw [shift_mark]; congr 1; omega
  have s2 : ∀ n : Int, shift (mark (-1) : T) (n + 1) = mark n := fun n => by
    rw [shift_mark]; congr 1; omega
  have c1 : ∀ a : T, Continuous fun w => upper w a := fun a =>
    paste (continuous_const _) continuous_id rfl
  have c2 : ∀ a : T, Continuous fun w => lower w a := fun a =>
    paste continuous_id (continuous_const _) rfl
  refine ⟨fun t i => if le (x i) (mark (g i)) then up i t else down i t, fun i => ?_, fun t => ?_,
    fun t h => ?_, fun t h => ?_⟩
  · by_cases a : le (x i) (mark (g i))
    · simp only [if_pos a]
      exact (c1 _).comp ((continuous_shift _).comp cont)
    · simp only [if_neg a]
      exact (c2 _).comp ((continuous_shift _).comp (continuous_neg.comp cont))
  · refine ok _ fun i => ?_
    dsimp only
    by_cases a : le (x i) (mark (g i))
    · rw [if_pos a]
      refine Or.inl ⟨(upper_le _ _).2, upper_pick (Q := fun z => le z (mark (g i))) ?_ a⟩
      rw [← s1 (g i)]
      exact shift_mono _ (mid t).2
    · rw [if_neg a]
      refine Or.inr ⟨lower_pick (Q := fun z => le (mark (g i)) z) ?_ (le_of_lt a), (lower_le _ _).2⟩
      rw [← s2 (g i), ← neg_mark]
      exact shift_mono _ (neg_le (mid t).2)
  · funext i
    dsimp only
    by_cases a : le (x i) (mark (g i))
    · rw [if_pos a]
      show upper _ _ = _
      rw [low t h, s0]
      exact if_pos (le_of_lt (near i).1)
    · rw [if_neg a]
      show lower _ _ = _
      rw [low t h, neg_zero, s0]
      exact if_neg (near i).2
  · funext i
    dsimp only
    by_cases a : le (x i) (mark (g i))
    · rw [if_pos a]
      show upper _ _ = mark _
      rw [high t h, s1]
      by_cases b : le (mark (g i)) (x i)
      · rw [antisymm a b]
        exact ite_self _
      · exact if_neg b
    · rw [if_neg a]
      show lower _ _ = mark _
      rw [high t h, neg_mark, s2]
      exact if_pos (le_of_lt a)

/-- A walk of whole steps is a motion. -/
theorem Fit.steps_run (fit : Fit B lo hi c) {g h : I → Int} {n : Nat} (w : Steps B.Good g n h) :
    Run (B.Free (Hit B lo hi)) (spot g) n (spot h) :=
  shapes_run B (fun k _ hit i p => ⟨lt_of_le_lt (fit.below k i p) (hit i p).1,
      lt_of_lt_le (hit i p).2 (fit.above k i p)⟩) w

/-- **Every free pose can go straight to a good grid pose.** -/
theorem Fit.settle (fit : Fit B lo hi c) {x : I → T} {g : I → Int}
    (ok : B.Free (Hit B lo hi) x) (r : Rounds c x g) :
    Run (B.Free (Hit B lo hi)) x 1 (spot g) :=
  straight_run (fun i => near_range (fit.pivots i) (r i)) fun _ mid => fit.toward ok r mid

/-- **All grid poses that a free pose can reach are joined by steps.** -/
theorem Fit.settle_one (fit : Fit B lo hi c) {sliders : List I} (all : ∀ i, i ∈ sliders)
    {x : I → T} {g h : I → Int} (a : Motion (B.Free (Hit B lo hi)) x (spot g))
    (b : Motion (B.Free (Hit B lo hi)) x (spot h)) : ∃ n, Steps B.Good g n h := by
  obtain ⟨v, r⟩ := rounds_exists fit.pivots x
  obtain ⟨m, u⟩ := motion_steps fit.pivots fit.safe all a r ((rounds_spot fit.pivots).2 rfl)
  obtain ⟨n, w⟩ := motion_steps fit.pivots fit.safe all b r ((rounds_spot fit.pivots).2 rfl)
  exact ⟨m + n, u.symm.trans w⟩

/-- A grid pose is free exactly when it is good. -/
theorem Fit.spot_free (fit : Fit B lo hi c) {g : I → Int} :
    B.Free (Hit B lo hi) (spot g) ↔ B.Good g := by
  refine ⟨fun ok => fit.safe _ _ ok ((rounds_spot fit.pivots).2 rfl), fun ok => ?_⟩
  refine ⟨fun i m e => ?_, fun k hit => ok.2 k fun i p => ?_⟩
  · rw [← mark_zero]
    exact ⟨mark_le (ok.1 i m e).1, mark_le (ok.1 i m e).2⟩
  · have q := hit i p
    have := mark_lt.1 (lt_of_le_lt (fit.below k i p) q.1)
    have := mark_lt.1 (lt_of_lt_le q.2 (fit.above k i p))
    omega

end

/-! ### Opposing bumps overlap -/

section
variable [Continuum T]

/-- A finite list of points and another one to the right of it leave room for a point in
between. -/
theorem room {l r : T} (h : lt l r) : ∀ A B : List T, (∀ a, a ∈ A → lt a r) → (∀ b, b ∈ B → lt l b) →
    (∀ a b, a ∈ A → b ∈ B → lt a b) →
    ∃ c, lt l c ∧ lt c r ∧ (∀ a, a ∈ A → lt a c) ∧ ∀ b, b ∈ B → lt c b := by
  have top : ∀ (l : T) (A : List T), ∃ m, le l m ∧ (∀ a, a ∈ A → le a m) ∧ (m = l ∨ m ∈ A) := by
    intro l A
    induction A with
    | nil => exact ⟨l, le_self _, fun _ m => (nomatch m), .inl rfl⟩
    | cons a A ih =>
      obtain ⟨m, h, i, e⟩ := ih
      rcases total a m with c | c
      · exact ⟨m, h, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ c) (i b),
          e.imp id (List.mem_cons_of_mem a)⟩
      · exact ⟨a, le_trans h c, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ le_self _)
          fun q => le_trans (i b q) c, .inr (List.mem_cons_self a A)⟩
  have bottom : ∀ (r : T) (A : List T), ∃ m, le m r ∧ (∀ a, a ∈ A → le m a) ∧ (m = r ∨ m ∈ A) := by
    intro r A
    induction A with
    | nil => exact ⟨r, le_self _, fun _ m => (nomatch m), .inl rfl⟩
    | cons a A ih =>
      obtain ⟨m, h, i, e⟩ := ih
      rcases total m a with c | c
      · exact ⟨m, h, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ c) (i b),
          e.imp id (List.mem_cons_of_mem a)⟩
      · exact ⟨a, le_trans c h, fun b q => (List.mem_cons.1 q).elim (fun e => e ▸ le_self _)
          fun q => le_trans c (i b q), .inr (List.mem_cons_self a A)⟩
  intro A B hA hB hAB
  obtain ⟨m, lm, am, em⟩ := top l A
  obtain ⟨n, nr, nb, en⟩ := bottom r B
  have mn : lt m n := by
    rcases em with rfl | hm <;> rcases en with rfl | hn
    · exact h
    · exact hB n hn
    · exact hA m hm
    · exact hAB m n hm hn
  obtain ⟨c, mc, cn⟩ := dense mn
  exact ⟨c, lt_of_le_lt lm mc, lt_of_lt_le cn nr, fun a q => lt_of_le_lt (am a q) mc,
    fun b q => lt_of_lt_le cn (nb b q)⟩

/-- Bumps that may all have different widths. Each bump contains its own place and no other place,
and two bumps of one slider at neighboring places overlap. -/
structure Bumps (B : Board K I) (lo hi : K → I → T) : Prop where
  low : ∀ k i, B.part k i → lt (lo k i) (mark (B.place k i))
  high : ∀ k i, B.part k i → lt (mark (B.place k i)) (hi k i)
  below : ∀ k i, B.part k i → le (mark (B.place k i - 1)) (lo k i)
  above : ∀ k i, B.part k i → le (hi k i) (mark (B.place k i + 1))
  overlap : ∀ k k' i, B.part k i → B.part k' i → B.place k' i = B.place k i + 1 → lt (lo k' i) (hi k i)

open Classical in
/-- With finitely many patterns overlap is enough for a common pivot in every cell. -/
theorem Bumps.fit {B : Board K I} {lo hi : K → I → T} (b : Bumps B lo hi) {patterns : List K}
    (all : ∀ k, k ∈ patterns) : ∃ c, Fit B lo hi c := by
  have one : ∀ i n, ∃ c, lt (mark n) c ∧ lt c (mark (n + 1)) ∧
      (∀ k, B.part k i → B.place k i = n + 1 → lt (lo k i) c) ∧
      ∀ k, B.part k i → B.place k i = n → lt c (hi k i) := by
    intro i n
    obtain ⟨c, h1, h2, h3, h4⟩ := room (T := T) (l := mark n) (r := mark (n + 1)) (lt_mark (by omega))
      ((patterns.filter fun k => decide (B.part k i ∧ B.place k i = n + 1)).map (lo · i))
      ((patterns.filter fun k => decide (B.part k i ∧ B.place k i = n)).map (hi · i))
      (by
        intro a q
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 q
        obtain ⟨p, e⟩ := of_decide_eq_true (List.mem_filter.1 hk).2
        rw [← e]
        exact b.low k i p)
      (by
        intro a q
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 q
        obtain ⟨p, e⟩ := of_decide_eq_true (List.mem_filter.1 hk).2
        rw [← e]
        exact b.high k i p)
      (by
        intro u v q q'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 q
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 q'
        obtain ⟨p, e⟩ := of_decide_eq_true (List.mem_filter.1 hk).2
        obtain ⟨p', e'⟩ := of_decide_eq_true (List.mem_filter.1 hk').2
        exact b.overlap k' k i p' p (by omega))
    refine ⟨c, h1, h2, fun k p e => h3 _ (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨all k, ?_⟩, rfl⟩),
      fun k p e => h4 _ (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨all k, ?_⟩, rfl⟩)⟩
    · exact decide_eq_true ⟨p, e⟩
    · exact decide_eq_true ⟨p, e⟩
  refine ⟨fun i n => Classical.choose (one i n), fun i n => ?_, fun k i p => ?_, fun k i p => ?_,
    b.below, b.above⟩
  · have := Classical.choose_spec (one i n)
    exact ⟨this.1, this.2.1⟩
  · exact (Classical.choose_spec (one i (B.place k i - 1))).2.2.1 k p (by omega)
  · exact (Classical.choose_spec (one i (B.place k i))).2.2.2 k p rfl

/-- **Steps are enough for bumps of unequal width, if opposing bumps overlap.** -/
theorem bumps_iff_steps {B : Board K I} {lo hi : K → I → T} (b : Bumps B lo hi) {patterns : List K}
    (allk : ∀ k, k ∈ patterns) {sliders : List I} (all : ∀ i, i ∈ sliders) {g h : I → Int} :
    Motion (B.Free (Hit B lo hi)) (spot g) (spot h) ↔ ∃ n, Steps B.Good g n h :=
  let ⟨_, fit⟩ := b.fit allk
  fit.iff_steps all

/-! ### One common radius -/

/-- The distance from `x` to the place `a` is less than `r`. -/
def Close (r x : T) (a : Int) : Prop := lt (shift (neg r) a) x ∧ lt x (shift r a)

/-- The radius is more than one half and at most one. Here `1/2 < r` is written as `1 - r < r`. -/
def InRange (r : T) : Prop := lt (shift (neg r) 1) r ∧ le r (mark 1)

theorem shift_lt {s t : T} (n : Int) (h : lt s t) : lt (shift s n) (shift t n) := fun c => h (by
  have := shift_mono (-n) c
  rwa [shift_shift, shift_shift, Int.add_right_neg, shift_zero, shift_zero] at this)

theorem neg_mark_le {r : T} (h : le r (mark 1)) : le (mark (-1)) (neg r) := by
  rw [← neg_mark]
  exact neg_le h

/-- Bumps of radius `r` around the places. Any number `c` with `1 - r < c < r` gives a pivot in
every cell. -/
theorem InRange.fit {r c : T} (ok : InRange r) (h : lt (shift (neg r) 1) c) (h' : lt c r)
    (B : Board K I) : Fit B (fun k i => shift (neg r) (B.place k i))
      (fun k i => shift r (B.place k i)) (fun _ k => shift c k) := by
  have z : le (zero : T) (shift (neg r) 1) := by
    have := shift_mono 1 (neg_mark_le ok.2)
    rwa [shift_mark, Int.add_left_neg, mark_zero] at this
  refine ⟨fun _ k => ⟨?_, ?_⟩, fun k i _ => ?_, fun k i _ => ?_,
    fun k i _ => ?_, fun k i _ => ?_⟩
  · exact shift_lt k (lt_of_le_lt z h)
  · have := shift_lt k (lt_of_lt_le h' ok.2)
    rwa [shift_mark, Int.add_comm] at this
  · show lt (shift (neg r) (B.place k i)) (shift c (B.place k i - 1))
    have := shift_lt (B.place k i - 1) h
    rwa [shift_shift, (by omega : 1 + (B.place k i - 1) = B.place k i)] at this
  · exact shift_lt _ h'
  · show le (mark (B.place k i - 1)) (shift (neg r) (B.place k i))
    have := shift_mono (B.place k i) (neg_mark_le ok.2)
    rwa [shift_mark, Int.add_comm, ← Int.sub_eq_add_neg] at this
  · show le (shift r (B.place k i)) (mark (B.place k i + 1))
    have := shift_mono (B.place k i) ok.2
    rwa [shift_mark, Int.add_comm] at this

end

/-! ### The machines of `PairGates.lean` -/

open PairGates (Machine)

/-- The bars of the machine `M` between their places. Every bar is somewhere on its track from 0 to
its last place. For every pair of places that the rules forbid, not both bars are closer than `r` to
these places. -/
structure Fits [Continuum T] (M : Machine I) (r : T) (x : I → T) : Prop where
  track : ∀ i, le zero (x i) ∧ le (x i) (mark (M.top i))
  apart : ∀ i j, i ≠ j → ∀ a b : Nat, ¬ M.ok i j a b → ¬ (Close r (x i) a ∧ Close r (x j) b)

/-- The bars stand at the places `p`. -/
def stand [Line T] (p : I → Nat) : I → T := fun i => mark (p i)

/-- A forbidden pair of places of two different bars. -/
structure Clash (M : Machine I) where
  i : I
  j : I
  a : Nat
  b : Nat
  ne : i ≠ j
  bad : ¬ M.ok i j a b

open Classical in
/-- The rules of a machine as patterns. -/
noncomputable def board (M : Machine I) : Board (Clash M) I where
  track i := some (M.top i)
  part k m := m = k.i ∨ m = k.j
  place k m := if m = k.i then k.a else k.b

section
variable [Continuum T] {M : Machine I} {r : T} {p q : I → Nat}

theorem fits_free {x : I → T} : Fits M r x ↔
    (board M).Free (Hit (board M) (fun k i => shift (neg r) ((board M).place k i))
      (fun k i => shift r ((board M).place k i))) x := by
  have first : ∀ k : Clash M, (board M).place k k.i = k.a := fun k => if_pos rfl
  have second : ∀ k : Clash M, (board M).place k k.j = k.b := fun k => if_neg fun e => k.ne e.symm
  constructor
  · intro ok
    refine ⟨fun i m e => ?_, fun k hit => ok.apart k.i k.j k.ne k.a k.b k.bad ⟨?_, ?_⟩⟩
    · cases e
      exact ok.track i
    · have : Close r (x k.i) ((board M).place k k.i) := hit k.i (.inl rfl)
      rwa [first] at this
    · have : Close r (x k.j) ((board M).place k k.j) := hit k.j (.inr rfl)
      rwa [second] at this
  · intro ok
    refine ⟨fun i => ok.1 i _ rfl, fun i j ne a b bad hit => ok.2 ⟨i, j, a, b, ne, bad⟩ fun m e => ?_⟩
    rcases e with e | e
    · have e : m = i := e
      subst e
      show Close r (x m) ((board M).place ⟨m, j, a, b, ne, bad⟩ m)
      rw [first ⟨m, j, a, b, ne, bad⟩]
      exact hit.1
    · have e : m = j := e
      subst e
      show Close r (x m) ((board M).place ⟨i, m, a, b, ne, bad⟩ m)
      rw [second ⟨i, m, a, b, ne, bad⟩]
      exact hit.2

theorem legal_good : (board M).Good (fun i => (p i : Int)) ↔ M.Legal p := by
  have first : ∀ k : Clash M, (board M).place k k.i = k.a := fun k => if_pos rfl
  have second : ∀ k : Clash M, (board M).place k k.j = k.b := fun k => if_neg fun e => k.ne e.symm
  constructor
  · intro ok
    refine ⟨fun i => Int.ofNat_le.1 (ok.1 i _ rfl).2, fun i j ne => ?_⟩
    refine Classical.byContradiction fun bad => ok.2 ⟨i, j, p i, p j, ne, bad⟩ fun m e => ?_
    rcases e with e | e
    · have e : m = i := e
      subst e
      exact (first ⟨m, j, p m, p j, ne, bad⟩).symm
    · have e : m = j := e
      subst e
      exact (second ⟨i, m, p i, p m, ne, bad⟩).symm
  · intro ok
    refine ⟨fun i m e => ?_, fun k hit => k.bad ?_⟩
    · cases e
      exact ⟨Int.ofNat_nonneg _, Int.ofNat_le.2 (ok.low i)⟩
    · have a := hit k.i (.inl rfl)
      have b := hit k.j (.inr rfl)
      rw [first] at a
      rw [second] at b
      have := ok.fit k.i k.j k.ne
      rwa [Int.ofNat.inj a, Int.ofNat.inj b] at this

/-- Plays of `n` moves on the machine are walks of `n` steps through good grid poses. -/
theorem steps_moves (lp : M.Legal p) {n : Nat} : Steps (board M).Good (fun i => (p i : Int)) n
    (fun i => (q i : Int)) ↔ LongPlays.Moves M p n q := by
  constructor
  · intro w
    have key : ∀ {n h}, Steps (board M).Good (fun i => (p i : Int)) n h →
        ∀ q : I → Nat, h = (fun i => (q i : Int)) → LongPlays.Moves M p n q := by
      intro n h w
      induction w with
      | stay _ =>
        intro q e
        have : p = q := funext fun i => Int.ofNat.inj (congrFun e i)
        exact this ▸ .stop p
      | @step n h k i w t ok ih =>
        intro q e
        subst e
        have nat : h = fun i => ((h i).toNat : Int) := funext fun i =>
          (Int.toNat_of_nonneg (w.last.1 i _ rfl).1).symm
        have lh := w.last
        rw [nat] at lh
        refine (ih _ nat).join (.slide (legal_good.1 lh) (legal_good.1 ok) (i := i) ⟨?_, ?_⟩ (.stop q))
        · have := t.1
          have := congrFun nat i
          simp only at *
          omega
        · intro j ne
          have a := t.2 j ne
          have b := congrFun nat j
          simp only at a b
          omega
    exact key w q rfl
  · intro w
    induction w with
    | stop => exact .stay (legal_good.2 lp)
    | @slide p q r i m _ lq s _ ih =>
      have := (Steps.step (.stay (legal_good.2 lp)) (i := i) ⟨?_, fun j ne => ?_⟩
        (legal_good.2 lq)).trans (ih lq)
      · rwa [Nat.zero_add, Nat.add_comm] at this
      · have := s.one
        simp only
        omega
      · simp only
        rw [s.rest j ne]

/-- Legal steps of the machine are steps through good grid poses. -/
theorem steps_machine (lp : M.Legal p) : (∃ n, Steps (board M).Good (fun i => (p i : Int)) n
    (fun i => (q i : Int))) ↔ PairGates.Steps M p q :=
  (exists_congr fun _ => steps_moves lp).trans LongPlays.steps_moves.symm

/-- **Sliding freely and moving one bar by one place join the same grid poses.** The bars can move
all at once, at any speeds and along all real positions. -/
theorem slide_iff_steps (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars) (lp : M.Legal p) :
    Motion (Fits M r) (stand p) (stand q) ↔ PairGates.Steps M p q := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  have fit := ok.fit h h' (board M)
  have e : Fits M r = _ := funext fun x => propext (fits_free (M := M) (r := r) (x := x))
  rw [e, ← steps_machine lp]
  exact fit.iff_steps all

end

open PairGates (Machine)

/-! ### Poses between the places -/

/-- Every bar is closer than `r` to its place in `p`. -/
def Seated [Continuum T] (r : T) (x : I → T) (p : I → Nat) : Prop := ∀ i, Close r (x i) (p i)

section
variable [Continuum T] {M : Machine I} {r : T} {p q : I → Nat} {x y : I → T}

/-- Closeness to the place `a`, seen from a point `y` on the way from `x` to the place `p`. -/
theorem close_back (one : le r (mark 1)) {s t : T} {p a : Int} (near : Close r s p)
    (mid : (le s t ∧ le t (mark p)) ∨ (le (mark p) t ∧ le t s)) (c : Close r t a) : Close r s a := by
  have up : ∀ n : Int, le (shift r n) (mark (n + 1)) := fun n => by
    have := shift_mono n one
    rwa [shift_mark, Int.add_comm] at this
  have down : ∀ n : Int, le (mark (n - 1)) (shift (neg r) n) := fun n => by
    have := shift_mono n (neg_mark_le one)
    rwa [shift_mark, Int.add_comm, ← Int.sub_eq_add_neg] at this
  rcases mid with m | m
  · -- the bar moves up to `p`
    have a1 : a ≤ p := by
      have := mark_lt.1 (lt_of_le_lt (down a) (lt_of_lt_le c.1 m.2))
      omega
    exact ⟨lt_of_le_lt (shift_le _ a1) near.1, lt_of_le_lt m.1 c.2⟩
  · have a1 : p ≤ a := by
      have := mark_lt.1 (lt_of_lt_le (lt_of_le_lt m.1 c.2) (up a))
      omega
    exact ⟨lt_of_lt_le c.1 m.2, lt_of_lt_le near.2 (shift_le _ a1)⟩

theorem close_near (one : le r (mark 1)) {s : T} {a : Int} (c : Close r s a) :
    lt (mark (a - 1)) s ∧ lt s (mark (a + 1)) := by
  constructor
  · refine lt_of_le_lt ?_ c.1
    have := shift_mono a (neg_mark_le one)
    rwa [shift_mark, Int.add_comm, ← Int.sub_eq_add_neg] at this
  · refine lt_of_lt_le c.2 ?_
    have := shift_mono a one
    rwa [shift_mark, Int.add_comm] at this

/-- **If every bar of an allowed pose is closer than `r` to a place, then these places are a legal
grid pose, and all bars can go there at once on straight ways.** -/
theorem slide_home (one : le r (mark 1)) (ok : Fits M r x) (near : Seated r x p) :
    M.Legal p ∧ Run (Fits M r) x 1 (stand p) := by
  have lp : M.Legal p := by
    refine ⟨fun i => ?_, fun i j ne => Classical.byContradiction fun bad =>
      ok.apart i j ne _ _ bad ⟨near i, near j⟩⟩
    have := mark_lt.1 (lt_of_lt_le (close_near one (near i)).1 (ok.track i).2)
    omega
  refine ⟨lp, straight_run (g := fun i => (p i : Int)) (fun i => close_near one (near i))
    fun y mid => ⟨fun i => ?_, fun i j ne a b bad c => ok.apart i j ne a b bad
      ⟨close_back one (near i) (mid i) c.1, close_back one (near j) (mid j) c.2⟩⟩⟩
  have t := ok.track i
  have l : le (zero : T) (mark (p i)) := by
    rw [← mark_zero]
    exact mark_le (by omega)
  have u : le (mark (p i) : T) (mark (M.top i)) := mark_le (Int.ofNat_le.2 (lp.low i))
  exact (mid i).elim (fun m => ⟨le_trans t.1 m.1, le_trans m.2 u⟩)
    fun m => ⟨le_trans l m.1, le_trans m.2 t.2⟩

/-- A place to which a bar is rounded is closer than `r`. -/
theorem near_seat_close {c : T} (h : lt (shift (neg r) 1) c) (h' : lt c r) {s : T} {a : Int}
    (near : RoundsTo (fun k => shift c k) s a) : Close r s a := by
  refine ⟨lt_of_lt_le ?_ near.1, lt_of_le_lt near.2 (shift_lt a h')⟩
  have := shift_lt (a - 1) h
  rwa [shift_shift, (by omega : 1 + (a - 1) = a)] at this

theorem close_nat (one : le r (mark 1)) {track : Nat} {s : T} {a : Int}
    (on : le zero s ∧ le s (mark track)) (c : Close r s a) : 0 ≤ a ∧ a ≤ track := by
  have n := close_near one c
  rw [← mark_zero] at on
  have := mark_lt.1 (lt_of_le_lt on.1 n.2)
  have := mark_lt.1 (lt_of_lt_le n.1 on.2)
  omega

/-- **If the radius is more than one half, then every bar of an allowed pose is closer than `r` to
one of its places.** -/
theorem seat_exists (ok : InRange r) (fit : Fits M r x) : ∃ p, Seated r x p := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  obtain ⟨g, near⟩ := rounds_exists (ok.fit h h' (board M)).pivots x
  refine ⟨fun i => (g i).toNat, fun i => ?_⟩
  have near := near_seat_close h h' (near i)
  rw [Int.toNat_of_nonneg (close_nat ok.2 (fit.track i) near).1]
  exact near

/-- Any two choices of near places are joined by steps. -/
theorem seated_steps (one : le r (mark 1)) {bars : List I} (all : ∀ i, i ∈ bars)
    (fit : Fits M r x) (near : Seated r x p) (near' : Seated r x q) : PairGates.Steps M p q := by
  have good : ∀ g : I → Int, (∀ i, Close r (x i) (g i)) → (board M).Good g := by
    intro g c
    have e : g = fun i => ((g i).toNat : Int) := funext fun i =>
      (Int.toNat_of_nonneg (close_nat one (fit.track i) (c i)).1).symm
    rw [e]
    refine legal_good.2 (slide_home one fit fun i => ?_).1
    rw [← congrFun e i]
    exact c i
  have gap : ∀ {s : T} {a b : Int}, Close r s a → Close r s b → a ≤ b + 1 := fun c d => by
    have := mark_lt.1 (lt_trans (close_near one c).1 (close_near one d).2)
    omega
  obtain ⟨n, _, w⟩ := blend_count (G := (board M).Good) (g := fun i => (p i : Int))
    (h := fun i => (q i : Int)) (fun i => ⟨gap (near i) (near' i), gap (near' i) (near i)⟩) bars
    fun l => good _ fun i => blend_rule (Q := fun i a => Close r (x i) a) near near' l i
  rw [blend_all all] at w
  exact (steps_machine (slide_home one fit near).1).1 ⟨n, w⟩

theorem machine_steps_trans {a b c : I → Nat} (u : PairGates.Steps M a b)
    (v : PairGates.Steps M b c) : PairGates.Steps M a c := by
  induction u with
  | stop => exact v
  | slide la lb s _ ih => exact .slide la lb s (ih v)

/-- Steps are a continuous motion. -/
theorem steps_slide (ok : InRange r) (lp : M.Legal p) (w : PairGates.Steps M p q) :
    ∃ n, Run (Fits M r) (stand p) n (stand q) := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  have fit := ok.fit h h' (board M)
  have e : Fits M r = _ := funext fun x => propext (fits_free (M := M) (r := r) (x := x))
  obtain ⟨n, w⟩ := (steps_machine lp).2 w
  rw [e]
  exact ⟨n, fit.steps_run w⟩

/-- **The same for poses between the places.** Let `x` and `y` be allowed poses. Round every bar of
`x` to a place closer than `r`, and do the same for `y`. A continuous motion joins `x` and `y`
exactly when whole steps join the two rounded poses. -/
theorem slide_iff_rounded (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars)
    (fx : Fits M r x) (fy : Fits M r y) (near : Seated r x p) (near' : Seated r y q) :
    Motion (Fits M r) x y ↔ PairGates.Steps M p q := by
  constructor
  · intro m
    obtain ⟨c, h, h'⟩ := dense ok.1
    have fit := ok.fit h h' (board M)
    have e : Fits M r = _ := funext fun x => propext (fits_free (M := M) (r := r) (x := x))
    obtain ⟨g, rg⟩ := rounds_exists fit.pivots x
    obtain ⟨k, rk⟩ := rounds_exists fit.pivots y
    have nat : ∀ {z : I → T} {g : I → Int}, Fits M r z →
        Rounds (fun _ k => shift c k) z g → g = fun i => ((g i).toNat : Int) := fun fz rz =>
      funext fun i => (Int.toNat_of_nonneg
        (close_nat ok.2 (fz.track i) (near_seat_close h h' (rz i))).1).symm
    have sg : Seated r x fun i => (g i).toNat := fun i => by
      rw [← congrFun (nat fx rg) i]
      exact near_seat_close h h' (rg i)
    have sk : Seated r y fun i => (k i).toNat := fun i => by
      rw [← congrFun (nat fy rk) i]
      exact near_seat_close h h' (rk i)
    rw [e] at m
    obtain ⟨n, w⟩ := motion_steps fit.pivots fit.safe all m rg rk
    rw [nat fx rg, nat fy rk] at w
    have mid := (steps_machine (slide_home ok.2 fx sg).1).1 ⟨n, w⟩
    exact machine_steps_trans (seated_steps ok.2 all fx near sg)
      (machine_steps_trans mid (seated_steps ok.2 all fy sk near'))
  · intro w
    obtain ⟨lp, a⟩ := slide_home ok.2 fx near
    obtain ⟨_, b⟩ := slide_home ok.2 fy near'
    obtain ⟨n, m⟩ := steps_slide ok lp w
    exact ((a.trans m).trans b.symm).motion

/-- **The grid pose is unique up to steps.** Any two grid poses to which a pose can slide are joined
by whole steps. -/
theorem home_unique (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars)
    (a : Motion (Fits M r) x (stand p)) (b : Motion (Fits M r) x (stand q)) : PairGates.Steps M p q := by
  have self : ∀ p : I → Nat, Seated r (stand p) p := fun p i => by
    obtain ⟨c, h, h'⟩ := dense ok.1
    have fit := ok.fit h h' (board M)
    exact near_seat_close h h' ((rounds_spot fit.pivots (g := fun i => (p i : Int))).2 rfl i)
  have ends : ∀ {y}, Motion (Fits M r) x y → Fits M r x ∧ Fits M r y := fun m => by
    obtain ⟨path, _, fits, s, e, rfl, rfl⟩ := m
    exact ⟨fits s, fits e⟩
  obtain ⟨s, near⟩ := seat_exists ok (ends a).1
  have u := (slide_iff_rounded ok all (ends a).1 (ends a).2 near (self p)).1 a
  have v := (slide_iff_rounded ok all (ends b).1 (ends b).2 near (self q)).1 b
  obtain ⟨m, u⟩ := LongPlays.steps_moves.1 u
  exact machine_steps_trans (LongPlays.steps_moves.2 ⟨m, u.back⟩) v

/-- A legal grid pose is an allowed pose, and the other way round. -/
theorem fits_at (ok : InRange r) : Fits M r (stand p) ↔ M.Legal p := by
  obtain ⟨c, h, h'⟩ := dense ok.1
  rw [fits_free, ← legal_good]
  exact (ok.fit h h' (board M)).spot_free

/-- **A machine that realizes a rule by whole steps also realizes it with free sliding.** One pose
can slide to another exactly when the rule on paper has a walk between their readings. -/
theorem slide_iff_rule {V : Type} {d : PairGates.View V I} {A : (V → Bool) → Prop}
    (real : PairGates.Realizes M d A) (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars)
    (lp : M.Legal p) (lq : M.Legal q) :
    Motion (Fits M r) (stand p) (stand q) ↔
      ∃ w, PairGates.Walk (PairGates.bits A) (d.read p) w (d.read q) := by
  rw [slide_iff_steps ok all lp, PairGates.steps_play d]
  exact real.reach lp lq

end

open PairGates (Machine)

/-! ### Outside the range -/

/-- The pose of two bars. Bar `false` is at `a` and bar `true` is at `b`. -/
def duo {S : Type} (a b : S) : Bool → S := fun i => cond i b a

/-- Two bars with the places 0, 1 and 0, 1, 2. The second bar may never be at its middle place. -/
def fence : Machine Bool where
  top := duo 1 2
  ok i _ a b := cond i (a ≠ 1) (b ≠ 1)

/-- Two bars with the places 0 to `2 m` and 0, 1. The first bar cannot be at its middle place while
the second is at 0. -/
def wall (m : Nat) : Machine Bool where
  top := duo (2 * m) 1
  ok i _ a b := cond i (¬ (a = 0 ∧ b = m)) (¬ (a = m ∧ b = 0))

theorem fence_legal {p : Bool → Nat} : fence.Legal p ↔ p false ≤ 1 ∧ p true ≤ 2 ∧ p true ≠ 1 := by
  constructor
  · intro ok
    exact ⟨ok.low false, ok.low true, ok.fit true false (by decide)⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun i => by cases i <;> assumption, fun i j ne => ?_⟩
    cases i <;> cases j
    · exact absurd rfl ne
    · exact c
    · exact c
    · exact absurd rfl ne

/-- Whole steps do not pass the fence. -/
theorem fence_shut : ¬ PairGates.Steps fence (duo 0 0) (duo 0 2) := by
  have key : ∀ {p q}, PairGates.Steps fence p q → p true = 0 → q true = 0 := by
    intro p q w
    induction w with
    | stop => exact id
    | @slide p q _ i _ lq s _ ih =>
      intro z
      refine ih ?_
      have := (fence_legal.1 lq).2.2
      by_cases e : true = i
      · have := s.one
        rw [← e] at this
        omega
      · rw [s.rest true e, z]
  intro w
  exact absurd (key w rfl) (by decide)

section
variable [Continuum T] {r : T}

theorem fits_duo {M : Machine Bool} {x : Bool → T} (a : le zero (x false)) (b : le zero (x true))
    (a' : le (x false) (mark (M.top false))) (b' : le (x true) (mark (M.top true)))
    (h : ∀ a b : Nat, ¬ M.ok false true a b ∨ ¬ M.ok true false b a →
      ¬ (Close r (x false) a ∧ Close r (x true) b)) : Fits M r x := by
  refine ⟨fun i => by cases i <;> exact ⟨by assumption, by assumption⟩, fun i j ne u v bad c => ?_⟩
  cases i <;> cases j
  · exact ne rfl
  · exact h u v (.inl bad) c
  · exact h v u (.inr bad) ⟨c.2, c.1⟩
  · exact ne rfl

/-- Two bars that follow one hand. -/
theorem duo_run {X : (Bool → T) → Prop} {f g : T → T} (cf : Continuous f) (cg : Continuous g)
    (ok : ∀ s, le zero s → le s (mark 1) → X (duo (f s) (g s))) :
    Run X (duo (f zero) (g zero)) 1 (duo (f (mark 1)) (g (mark 1))) := by
  obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) (e := 1) (Or.inl rfl)
  have mid : ∀ t, le zero (θ t) ∧ le (θ t) (mark 1) := fun t => (mid t).elim id fun c =>
    absurd (le_trans c.1 c.2) (by rw [← mark_zero]; exact lt_mark (by omega))
  refine ⟨fun t => duo (f (θ t)) (g (θ t)), fun i => ?_, fun t => ok _ (mid t).1 (mid t).2,
    fun t h => by dsimp only; rw [low t h], fun t h => by dsimp only; rw [high t h]⟩
  cases i
  · exact cf.comp cont
  · exact cg.comp cont

/-- **With a radius of at most one half sliding passes the fence.** The first bar stops between its
places, where it meets no stud. -/
theorem fence_open (small : le r (shift (neg r) 1)) :
    Motion (Fits fence r) (stand (duo 0 0)) (stand (duo 0 2)) := by
  have zo : ∀ {m n : Int}, m ≤ n → le (mark m : T) (mark n) := fun h => mark_le h
  have neg_up : le r zero → le zero (neg r) := fun h => by
    have := neg_le h
    rwa [neg_zero] at this
  have neg_down : le zero r → le (neg r) zero := fun h => by
    have := neg_le h
    rwa [neg_zero] at this
  -- the place between the places
  obtain ⟨c, c0, c1, clear⟩ : ∃ c : T, le zero c ∧ le c (mark 1) ∧ ∀ a : Nat, ¬ Close r c a := by
    by_cases h : le r zero
    · refine ⟨zero, le_self _, by rw [← mark_zero]; exact zo (by omega), fun a k => k.1 ?_⟩
      refine le_trans ?_ (shift_mono a (neg_up h))
      show le zero (mark (a : Int) : T)
      rw [← mark_zero]
      exact zo (by omega)
    · have h' : le zero r := le_of_lt h
      refine ⟨r, h', le_trans small (shift_mono 1 (neg_down h')), fun a k => ?_⟩
      by_cases z : a = 0
      · subst z
        exact k.2 (by rw [show ((0 : Nat) : Int) = 0 from rfl, shift_zero]; exact le_self r)
      · exact k.1 (le_trans small (shift_le _ (by omega)))
  have low : ¬ Close r (mark 0) 1 := fun k => k.1 (by
    by_cases h : le r zero
    · refine le_trans ?_ (shift_mono 1 (neg_up h))
      exact zo (by omega)
    · rw [mark_zero]
      exact le_trans (le_of_lt h) small)
  have high : ¬ Close r (mark 2) 1 := fun k => by
    have big : lt (mark 1) r := fun q => k.2 (by
      have := shift_mono 1 q
      rwa [shift_mark] at this)
    have q : le (neg r) (mark (-1)) := by
      rw [← neg_mark]
      exact neg_le (le_of_lt big)
    have := le_trans small (shift_mono 1 q)
    rw [shift_mark] at this
    exact big (le_trans this (zo (by omega)))
  have fits : ∀ a b : T, le zero a → le a (mark 1) → le zero b → le b (mark 2) →
      ((∀ n : Nat, ¬ Close r a n) ∨ ¬ Close r b 1) → Fits fence r (duo a b) := by
    intro a b a0 a1 b0 b2 or
    refine fits_duo a0 b0 a1 b2 fun u v bad k => ?_
    have e : v = 1 := Classical.byContradiction fun ne =>
      bad.elim (fun n => n ne) fun n => n ne
    subst e
    exact or.elim (fun n => n u k.1) fun n => n k.2
  have up : ∀ b : T, le zero b → le b (mark 2) → ¬ Close r b 1 →
      Run (Fits fence r) (duo zero b) 1 (duo c b) := by
    intro b b0 b2 far
    have := duo_run (X := Fits fence r) (f := fun s => lower s c) (g := fun _ => b)
      (paste continuous_id (continuous_const _) rfl) (continuous_const _)
      fun s s0 s1 => fits _ _ (lower_pick (Q := fun z => le zero z) s0 c0)
        (le_trans (lower_le _ _).1 s1) b0 b2 (.inr far)
    have e0 : lower zero c = (zero : T) := if_pos c0
    have e1 : lower (mark 1) c = c := by
      unfold lower
      by_cases k : le (mark 1) c
      · rw [if_pos k]
        exact antisymm k c1
      · exact if_neg k
    dsimp only at this
    rwa [e0, e1] at this
  have over : Run (Fits fence r) (duo c (mark 0)) 1 (duo c (mark 1)) := by
    have := duo_run (X := Fits fence r) (f := fun _ => c) (g := fun s => s)
      (continuous_const _) continuous_id
      fun s s0 s1 => fits _ _ c0 c1 s0 (le_trans s1 (zo (by omega))) (.inl clear)
    rwa [← mark_zero] at this
  have over' : Run (Fits fence r) (duo c (mark 1)) 1 (duo c (mark 2)) := by
    have := duo_run (X := Fits fence r) (f := fun _ => c) (g := fun s => shift s 1)
      (continuous_const _) (continuous_shift _)
      fun s s0 s1 => fits _ _ c0 c1 (le_trans (by
        show le zero (mark 1)
        rw [← mark_zero]
        exact zo (by omega)) (shift_mono 1 s0)) (by
        have := shift_mono 1 s1
        rwa [shift_mark] at this) (.inl clear)
    dsimp only at this
    rwa [shift_mark] at this
  have z0 : le (zero : T) (mark 0) := by rw [← mark_zero]; exact le_self _
  have z2 : le (zero : T) (mark 2) := by rw [← mark_zero]; exact zo (by omega)
  have all := (((up _ z0 (zo (by omega)) low).trans over).trans over').trans
    (up _ z2 (le_self _) high).symm
  have e : ∀ b : Nat, (stand (duo 0 b) : Bool → T) = duo zero (mark b) := fun b => by
    funext i
    cases i
    · exact mark_zero
    · rfl
  rw [e, e]
  exact all.motion

theorem wall_legal {m : Nat} {p : Bool → Nat} : (wall m).Legal p ↔
    p false ≤ 2 * m ∧ p true ≤ 1 ∧ ¬ (p false = m ∧ p true = 0) := by
  constructor
  · intro ok
    exact ⟨ok.low false, ok.low true, ok.fit false true (by decide)⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun i => by cases i <;> assumption, fun i j ne => ?_⟩
    cases i <;> cases j
    · exact absurd rfl ne
    · exact c
    · exact fun d => c ⟨d.2, d.1⟩
    · exact absurd rfl ne

/-- Whole steps lead around the stud of the wall. -/
theorem wall_steps {m : Nat} (pos : 0 < m) :
    PairGates.Steps (wall m) (duo 0 0) (duo (2 * m) 0) := by
  have climb : ∀ n, n ≤ 2 * m → PairGates.Steps (wall m) (duo 0 1) (duo n 1) := by
    intro n
    induction n with
    | zero => exact fun _ => .stop _
    | succ n ih =>
      intro le
      refine machine_steps_trans (ih (by omega)) (.slide (i := false) (wall_legal.2 ?_)
        (wall_legal.2 ?_) ⟨.inl rfl, fun j ne => ?_⟩ (.stop _))
      · exact ⟨Nat.le_of_succ_le le, Nat.le_refl 1, fun c => absurd c.2 (by decide : ¬ 1 = 0)⟩
      · exact ⟨le, Nat.le_refl 1, fun c => absurd c.2 (by decide : ¬ 1 = 0)⟩
      · cases j
        · exact absurd rfl ne
        · rfl
  have flip : ∀ n, n ≤ 2 * m → n ≠ m → PairGates.Steps (wall m) (duo n 0) (duo n 1) ∧
      PairGates.Steps (wall m) (duo n 1) (duo n 0) := by
    intro n le ne
    have l0 : (wall m).Legal (duo n 0) := wall_legal.2 ⟨le, Nat.zero_le 1, fun c => ne c.1⟩
    have l1 : (wall m).Legal (duo n 1) :=
      wall_legal.2 ⟨le, Nat.le_refl 1, fun c => absurd c.2 (by decide : ¬ 1 = 0)⟩
    have s : PairGates.Slide true (duo n 0) (duo n 1) := ⟨.inl rfl, fun j ne => by
      cases j
      · rfl
      · exact absurd rfl ne⟩
    exact ⟨.slide l0 l1 s (.stop _), .slide l1 l0 s.back (.stop _)⟩
  exact machine_steps_trans (flip 0 (by omega) (by omega)).1
    (machine_steps_trans (climb _ (Nat.le_refl _)) (flip (2 * m) (Nat.le_refl _) (by omega)).2)

/-- **With a radius of more than one the stud cannot be passed.** -/
theorem wall_shut (big : lt (mark 1) r) {m : Nat} (far : lt r (mark m)) :
    ¬ Motion (Fits (wall m) r) (stand (duo 0 0)) (stand (duo (2 * m) 0)) := by
  rintro ⟨path, cont, ok, s, e, hs, he⟩
  have neg0 : lt (neg r) zero := fun q => by
    have := neg_le q
    rw [neg_neg, neg_zero, ← mark_zero] at this
    exact lt_mark (by omega) (le_trans (le_of_lt big) this)
  have dry : ∀ t, ¬ Close r (path t false) m := fun t k => by
    refine (ok t).apart false true (by decide) m 0 (fun n => n ⟨rfl, rfl⟩) ⟨k, ?_, ?_⟩
    · rw [show ((0 : Nat) : Int) = 0 from rfl, shift_zero]
      exact lt_of_lt_le neg0 ((ok t).track true).1
    · rw [show ((0 : Nat) : Int) = 0 from rfl, shift_zero]
      exact lt_of_le_lt ((ok t).track true).2 big
  have wide : lt (shift (neg r) m) (shift r m) := shift_lt _ (lt_trans neg0 (fun q => by
    rw [← mark_zero] at q
    exact lt_mark (by omega) (le_trans (le_of_lt big) q)))
  have loc : ∀ t, Around t fun w => le (path w false) (shift (neg r) m) ↔
      le (path t false) (shift (neg r) m) := by
    intro t
    by_cases h : le (path t false) (shift (neg r) m)
    · exact ((cont false t _).2 (lt_of_le_lt h wide)).mono fun w c =>
        ⟨fun _ => h, fun _ => Classical.byContradiction fun n => dry w ⟨n, c⟩⟩
    · exact ((cont false t _).1 h).mono fun w c => ⟨fun n => absurd n c, fun n => absurd n h⟩
  have start : le (path s false) (shift (neg r) m) := by
    rw [hs]
    show le (mark 0) _
    have := shift_mono m (neg_le (le_of_lt far))
    rwa [neg_mark, shift_mark, Int.add_left_neg] at this
  have goal := never_changes loc (e := e) start
  rw [he] at goal
  have q : lt (shift (neg r) m) (shift zero m) := shift_lt _ neg0
  exact lt_of_lt_le q (mark_le (by show (m : Int) ≤ ((2 * m : Nat) : Int); omega)) goal

/-- **The range of the radius is exact.** Sliding and whole steps join the same grid poses in every
machine exactly when the radius is more than one half and at most one. Two bars are enough to see
this. -/
theorem radius_exact : InRange r ↔ ∀ (M : Machine Bool) (p q : Bool → Nat), M.Legal p → M.Legal q →
    (Motion (Fits M r) (stand p) (stand q) ↔ PairGates.Steps M p q) := by
  constructor
  · exact fun ok M p q lp _ => slide_iff_steps ok (bars := [false, true])
      (fun i => by cases i <;> decide) lp
  · intro all
    constructor
    · intro small
      exact fence_shut ((all fence _ _ (fence_legal.2 (by decide)) (fence_legal.2 (by decide))).1
        (fence_open small))
    · refine Classical.byContradiction fun big => ?_
      have w := whole_mono (le_of_lt big)
      rw [whole_mark] at w
      have far : lt r (mark ((whole r + 1).toNat : Nat)) := by
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ whole r + 1)]
        exact below_next r
      have pos : 0 < (whole r + 1).toNat := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ whole r + 1)
        omega
      refine wall_shut big far ((all (wall _) _ _ (wall_legal.2 ?_) (wall_legal.2 ?_)).2
        (wall_steps pos))
      · exact ⟨Nat.zero_le _, Nat.zero_le _, fun c => by have : 0 = _ := c.1; omega⟩
      · exact ⟨Nat.le_refl _, Nat.zero_le _, fun c => by have : 2 * _ = _ := c.1; omega⟩

end

/-! ### Fractions as a radius -/

theorem frac_le_frac {a b : Int} {e : Nat} : le (Real.frac a e) (Real.frac b e) ↔ a ≤ b := by
  constructor
  · intro h
    refine Int.not_lt.1 fun c => ?_
    have := h b e (Int.mul_lt_mul_of_pos_right c (by omega : (0 : Int) < e + 1))
    exact Int.lt_irrefl _ this
  · intro h n d (c : n * ((e : Int) + 1) < a * (d + 1))
    show n * ((e : Int) + 1) < b * (d + 1)
    exact Int.lt_of_lt_of_le c (Int.mul_le_mul_of_nonneg_right h (by omega))

theorem frac_one (e : Nat) : (mark 1 : Real) = Real.frac (e + 1) e := Real.ext (by
  funext n d
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have h : (n - 1 * (d + 1)) * ((0 : Nat) + 1) < 0 * (d + 1) := h
    show n * ((e : Int) + 1) < (e + 1) * (d + 1)
    rw [Int.mul_comm (e + 1 : Int)]
    exact Int.mul_lt_mul_of_pos_right (by omega) (by omega)
  · have h : n * ((e : Int) + 1) < (e + 1) * (d + 1) := h
    show (n - 1 * (d + 1)) * ((0 : Nat) + 1) < 0 * (d + 1)
    rw [Int.mul_comm (e + 1 : Int)] at h
    have := Int.lt_of_mul_lt_mul_right h (by omega)
    omega)

theorem one_sub_frac (k : Int) (e : Nat) :
    (shift (neg (Real.frac k e)) 1 : Real) = Real.frac (e + 1 - k) e := Real.ext (by
  funext n d
  have key : (n - 1 * (d + 1)) * ((e : Int) + 1) < -k * (d + 1) ↔
      n * ((e : Int) + 1) < (e + 1 - k) * (d + 1) := by
    rw [Int.one_mul, Int.sub_mul, Int.sub_mul, Int.neg_mul, Int.mul_comm (d + 1 : Int)]
    omega
  refine propext (Iff.trans ⟨?_, fun h => ?_⟩ key)
  · rintro ⟨m, c, i, j⟩
    have j : ¬ m * ((e : Int) + 1) < k * (c + 1) := j
    refine Int.not_le.1 fun q => j ?_
    have := frac_lt q i
    rw [Int.neg_mul, Int.neg_mul] at this
    omega
  · exact ⟨k, e, h, Int.lt_irrefl _⟩)

/-- For a fraction of a pitch the range is read off the numerator and the denominator. -/
theorem in_range_frac (k : Int) (e : Nat) :
    InRange (Real.frac k e) ↔ (e : Int) + 1 < 2 * k ∧ k ≤ e + 1 := by
  unfold InRange lt
  rw [one_sub_frac, frac_one e, frac_le_frac, frac_le_frac]
  omega

/-- A radius of three quarters of a pitch is in the range. -/
theorem three_quarters : InRange (Real.frac 3 3) := (in_range_frac 3 3).2 (by decide)

open PairGates (Machine)

/-! ### Counting steps -/

/-- The same poses measured in whole units. One pitch has `D` units and the radius has `R` units. -/
structure Grained (M : Machine I) (D R : Nat) (x : I → Int) : Prop where
  track : ∀ i, 0 ≤ x i ∧ x i ≤ D * M.top i
  apart : ∀ i j, i ≠ j → ∀ a b : Nat, ¬ M.ok i j a b →
    ¬ ((x i - D * a).natAbs < R ∧ (x j - D * b).natAbs < R)

/-- A motion seen in `k` jumps with the total travel `t`. In one jump every bar moves by less than
`2 R - D` units, and all of them may move at once. Only the poses after the jumps are looked at. The
travel is added up over all bars. -/
inductive Jumps (M : Machine I) (D R : Nat) (bars : List I) (x : I → Int) :
    Nat → Nat → (I → Int) → Prop
  | rest : Grained M D R x → Jumps M D R bars x 0 0 x
  | jump {k t y z} : Jumps M D R bars x k t y → Grained M D R z →
      (∀ i, (y i - z i).natAbs + D < 2 * R) →
      Jumps M D R bars x (k + 1) (t + PairGates.total (fun i => (y i - z i).natAbs) bars) z

/-- The bars stand at the places `p`. -/
def units (D : Nat) (p : I → Nat) : I → Int := fun i => D * p i

theorem total_rule {c : Nat} {f g h e : I → Nat} (rule : ∀ i, c * f i + g i ≤ h i + e i) :
    ∀ l : List I, c * PairGates.total f l + PairGates.total g l ≤
      PairGates.total h l + PairGates.total e l
  | [] => Nat.le_refl 0
  | i :: l => by
    have := total_rule rule l
    have := rule i
    show c * (f i + PairGates.total f l) + (g i + PairGates.total g l) ≤
      h i + PairGates.total h l + (e i + PairGates.total e l)
    rw [Nat.mul_add]
    omega

theorem scale_le {D : Nat} {a b : Int} (pos : 0 < D) (h : (D : Int) * a < D * b + D) : a ≤ b := by
  have : (D : Int) * a < D * (b + 1) := by rwa [Int.mul_add, Int.mul_one]
  have := Int.lt_of_mul_lt_mul_left this (by omega)
  omega

section
variable {M : Machine I} {D R : Nat} {bars : List I} {p q : I → Nat} {x y : I → Int} {k t : Nat}

theorem Jumps.last (w : Jumps M D R bars x k t y) : Grained M D R y := by
  cases w <;> assumption

theorem grained_good (one : R ≤ D) (ok : Grained M D R x) {g : I → Int}
    (near : ∀ i, (x i - D * g i).natAbs < R) : (board M).Good g := by
  have low : ∀ i, 0 ≤ g i := fun i => by
    have a := near i
    have b := (ok.track i).1
    have : (D : Int) * -1 < D * g i := by omega
    have := Int.lt_of_mul_lt_mul_left this (by omega)
    omega
  have e : g = fun i => ((g i).toNat : Int) := funext fun i => (Int.toNat_of_nonneg (low i)).symm
  rw [e]
  refine legal_good.2 ⟨fun i => ?_, fun i j ne => Classical.byContradiction fun bad =>
    ok.apart i j ne _ _ bad ?_⟩
  · have a := near i
    have b := (ok.track i).2
    have : g i ≤ M.top i := scale_le (D := D) (by omega) (by omega)
    have := Int.toNat_of_nonneg (low i)
    omega
  · rw [← congrFun e i, ← congrFun e j]
    exact ⟨near i, near j⟩

/-- One bar passes to the next place. -/
theorem arith_up {D R a : Nat} {v y z : Int} (wide : D < 2 * R) (one : R ≤ D)
    (n : (y - v).natAbs < R) (s : (y - z).natAbs + D < 2 * R) (c : v + R ≤ z) :
    (z - (v + D)).natAbs < R ∧ (y - (v + D)).natAbs < R ∧ (a + 1 ≤ a + 1 ∧ a ≤ a + 1 + 1) ∧
      (2 * R - D) * 1 + ((z - (v + D)).natAbs - (D - R)) ≤
        ((y - v).natAbs - (D - R)) + (y - z).natAbs := by
  omega

/-- One bar passes to the place before. -/
theorem arith_down {D R a : Nat} {v y z : Int} (wide : D < 2 * R) (one : R ≤ D)
    (n : (y - v).natAbs < R) (s : (y - z).natAbs + D < 2 * R) (c : z + R ≤ v) :
    (z - (v - D)).natAbs < R ∧ (y - (v - D)).natAbs < R ∧ (a - 1 ≤ a + 1 ∧ a ≤ a - 1 + 1) ∧
      (2 * R - D) * 1 + ((z - (v - D)).natAbs - (D - R)) ≤
        ((y - v).natAbs - (D - R)) + (y - z).natAbs := by
  omega

/-- One bar keeps its place. -/
theorem arith_stay {D R a : Nat} {v y z : Int} (one : R ≤ D)
    (n : (y - v).natAbs < R) (c : ¬ v + R ≤ z) (c' : ¬ z + R ≤ v) :
    (z - v).natAbs < R ∧ (y - v).natAbs < R ∧ (a ≤ a + 1 ∧ a ≤ a + 1) ∧
      (2 * R - D) * 0 + ((z - v).natAbs - (D - R)) ≤
        ((y - v).natAbs - (D - R)) + (y - z).natAbs := by
  omega

/-- **Jumps give steps, and the travel pays for them.** -/
theorem jumps_moves (wide : D < 2 * R) (one : R ≤ D) (all : ∀ i, i ∈ bars)
    (w : Jumps M D R bars (units D p) k t y) : ∃ (a : I → Nat) (m : Nat),
      (∀ i, (y i - D * a i).natAbs < R) ∧ LongPlays.Moves M p m a ∧ m ≤ bars.length * k ∧
      (2 * R - D) * m + PairGates.total (fun i => (y i - D * a i).natAbs - (D - R)) bars ≤ t := by
  induction w with
  | rest _ =>
    refine ⟨p, 0, fun i => ?_, .stop p, Nat.zero_le _, ?_⟩
    · show ((D : Int) * p i - D * p i).natAbs < R
      omega
    · have : ∀ l : List I, PairGates.total (fun i => (units D p i - D * p i).natAbs - (D - R)) l = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ih =>
          show ((D : Int) * p i - D * p i).natAbs - (D - R) + _ = 0
          rw [ih]
          omega
      rw [this]
      omega
  | @jump k t y z w ok short ih =>
    obtain ⟨a, m, near, moves, few, pay⟩ := ih
    let b : I → Nat := fun i =>
      if (D : Int) * a i + R ≤ z i then a i + 1 else if z i + R ≤ D * a i then a i - 1 else a i
    have each : ∀ i, (z i - D * b i).natAbs < R ∧ (y i - D * b i).natAbs < R ∧
        (b i ≤ a i + 1 ∧ a i ≤ b i + 1) ∧
        (2 * R - D) * differ a b i + ((z i - D * b i).natAbs - (D - R)) ≤
          ((y i - D * a i).natAbs - (D - R)) + (y i - z i).natAbs := by
      intro i
      have n := near i
      have s := short i
      have z0 := (ok.track i).1
      by_cases c : (D : Int) * a i + R ≤ z i
      · have e : b i = a i + 1 := if_pos c
        have u : ((D : Int) * ((a i + 1 : Nat) : Int)) = D * a i + D := by
          rw [Int.ofNat_add, Int.mul_add]
          omega
        have d : differ a b i = 1 := if_neg (by omega)
        rw [d, e, u]
        generalize (D : Int) * a i = v at *
        exact arith_up wide one n s c
      · by_cases c' : z i + R ≤ D * a i
        · have e : b i = a i - 1 := (if_neg c).trans (if_pos c')
          have a0 : a i ≠ 0 := fun h => by
            rw [h] at c'
            omega
          have u : ((D : Int) * ((a i - 1 : Nat) : Int)) = D * a i - D := by
            rw [Int.ofNat_sub (by omega), Int.mul_sub]
            omega
          have d : differ a b i = 1 := if_neg (by omega)
          rw [d, e, u]
          generalize (D : Int) * a i = v at *
          exact arith_down wide one n s c'
        · have e : b i = a i := (if_neg c).trans (if_neg c')
          have d : differ a b i = 0 := if_pos e.symm
          rw [d, e]
          generalize (D : Int) * a i = v at *
          exact arith_stay one n c c'
    have la : (board M).Good fun i => (a i : Int) := grained_good one w.last near
    obtain ⟨n, le, s⟩ := blend_count (G := (board M).Good) (g := fun i => (a i : Int))
      (h := fun i => (b i : Int))
      (fun i => by have := (each i).2.2.1; simp only; omega) bars
      fun l => grained_good one w.last fun i => blend_rule
        (Q := fun i c => (y i - D * c).natAbs < R) near (fun i => (each i).2.1) l i
    rw [blend_all all] at s
    have cast : differ (fun i => (a i : Int)) (fun i => (b i : Int)) = differ a b := by
      funext i
      unfold differ
      by_cases h : a i = b i
      · rw [if_pos h]
        exact if_pos (congrArg _ h)
      · rw [if_neg h]
        exact if_neg fun e => h (Int.ofNat.inj e)
    rw [cast] at le
    refine ⟨b, m + n, fun i => (each i).1, moves.join ((steps_moves (legal_good.1 la)).1 s), ?_, ?_⟩
    · have := differ_length a b bars
      rw [Nat.mul_succ]
      omega
    · have sum := total_rule (c := 2 * R - D) (f := differ a b)
        (g := fun i => (z i - D * b i).natAbs - (D - R))
        (h := fun i => (y i - D * a i).natAbs - (D - R)) (e := fun i => (y i - z i).natAbs)
        (fun i => (each i).2.2.2) bars
      have := Nat.mul_le_mul_left (2 * R - D) le
      rw [Nat.mul_add]
      omega

/-- **How many steps a motion is worth.** A motion seen in `k` jumps with the total travel `t`
between two grid poses becomes a play of `m` moves. There is at most one move for every bar and
jump, and the travel is at least `2 R - D` units for each move. -/
theorem jumps_bound (wide : D < 2 * R) (one : R ≤ D) (all : ∀ i, i ∈ bars)
    (w : Jumps M D R bars (units D p) k t (units D q)) :
    ∃ m, LongPlays.Moves M p m q ∧ m ≤ bars.length * k ∧ (2 * R - D) * m ≤ t := by
  obtain ⟨a, m, near, moves, few, pay⟩ := jumps_moves wide one all w
  have e : a = q := funext fun i => by
    have n : ((D : Int) * q i - D * a i).natAbs < R := near i
    have : (a i : Int) ≤ q i := scale_le (D := D) (by omega) (by omega)
    have : (q i : Int) ≤ a i := scale_le (D := D) (by omega) (by omega)
    omega
  exact ⟨m, e ▸ moves, few, by omega⟩

theorem Jumps.trans {k' t' : Nat} {z : I → Int} (u : Jumps M D R bars x k t y)
    (v : Jumps M D R bars y k' t' z) : Jumps M D R bars x (k + k') (t + t') z := by
  induction v with
  | rest _ => exact u
  | jump _ ok short ih =>
    have := Jumps.jump ih ok short
    rwa [Nat.add_assoc k, Nat.add_assoc t] at this

theorem scale_eq {a b : Nat} (one : R ≤ D) (h : ((D : Int) * a - D * b).natAbs < R) : a = b := by
  have : (a : Int) ≤ b := scale_le (D := D) (by omega) (by omega)
  have : (b : Int) ≤ a := scale_le (D := D) (by omega) (by omega)
  omega

/-- Nothing collides while one bar is on its way to a neighboring legal place. -/
theorem slide_grained (one : R ≤ D) (lp : M.Legal p) (lq : M.Legal q) {i : I}
    (s : PairGates.Slide i p q) (rest : ∀ j, j ≠ i → x j = D * p j)
    (mid : ((D : Int) * p i ≤ x i ∧ x i ≤ D * q i) ∨ ((D : Int) * q i ≤ x i ∧ x i ≤ D * p i)) :
    Grained M D R x := by
  have scale : ∀ {a b : Nat}, a ≤ b → 0 ≤ (D : Int) * a ∧ (D : Int) * a ≤ D * b := fun h =>
    ⟨Int.mul_nonneg (by omega) (by omega), Int.mul_le_mul_of_nonneg_left (by omega) (by omega)⟩
  refine ⟨fun j => ?_, fun j k ne a b bad near => ?_⟩
  · by_cases e : j = i
    · subst e
      have := scale (lp.low j)
      have := scale (lq.low j)
      omega
    · rw [rest j e]
      exact scale (lp.low j)
  · -- both bars stand as in `p`, or both stand as in `q`
    have still : ∀ (j : I) (a : Nat), j ≠ i → (x j - D * a).natAbs < R → p j = a ∧ q j = a := fun j a e h => by
      rw [rest j e] at h
      have := scale_eq one h
      exact ⟨this, (s.rest j e).trans this⟩
    have move : ∀ a : Nat, (x i - D * a).natAbs < R → p i = a ∨ q i = a := fun a h => by
      have one' := s.one
      have next : ∀ c : Nat, (D : Int) * ((c + 1 : Nat) : Int) = D * c + D := fun c => by
        rw [Int.ofNat_add, Int.mul_add]
        omega
      rcases one' with e | e
      · rw [e, next] at mid
        have u : (p i : Int) ≤ a := scale_le (D := D) (by omega) (by omega)
        have v : (a : Int) ≤ (p i + 1 : Nat) := scale_le (D := D) (by omega) (by rw [next]; omega)
        omega
      · rw [e, next] at mid
        have u : (q i : Int) ≤ a := scale_le (D := D) (by omega) (by omega)
        have v : (a : Int) ≤ (q i + 1 : Nat) := scale_le (D := D) (by omega) (by rw [next]; omega)
        omega
    have use : (p j = a ∧ p k = b) ∨ (q j = a ∧ q k = b) := by
      by_cases ej : j = i
      · have hk := still k b (fun e => ne (ej.trans e.symm)) near.2
        have hj := move a (ej ▸ near.1)
        rw [← ej] at hj
        exact hj.imp (fun h => ⟨h, hk.1⟩) fun h => ⟨h, hk.2⟩
      · have hj := still j a ej near.1
        by_cases ek : k = i
        · have hk := move b (ek ▸ near.2)
          rw [← ek] at hk
          exact hk.imp (fun h => ⟨hj.1, h⟩) fun h => ⟨hj.2, h⟩
        · exact .inl ⟨hj.1, (still k b ek near.2).1⟩
    rcases use with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bad (lp.fit j k ne)
    · exact bad (lq.fit j k ne)

theorem total_one {f : I → Nat} {i : I} (fi : f i = 1) (others : ∀ j, j ≠ i → f j = 0) :
    ∀ l : List I, l.Nodup → (i ∈ l → PairGates.total f l = 1) ∧ (i ∉ l → PairGates.total f l = 0)
  | [], _ => ⟨fun m => (nomatch m), fun _ => rfl⟩
  | j :: l, nd => by
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨a, b⟩ := total_one fi others l nd
    show (_ → f j + PairGates.total f l = 1) ∧ (_ → f j + PairGates.total f l = 0)
    by_cases e : j = i
    · subst e
      exact ⟨fun _ => by rw [fi, b n], fun c => absurd (List.mem_cons_self j l) c⟩
    · refine ⟨fun m => ?_, fun m => ?_⟩
      · rw [others j e, a ((List.mem_cons.1 m).resolve_left fun c => e c.symm)]
      · rw [others j e, b fun c => m (List.mem_cons_of_mem j c)]

theorem legal_grained (one : R ≤ D) (lp : M.Legal p) : Grained M D R (units D p) := by
  refine ⟨fun i => ⟨Int.mul_nonneg (by omega) (by omega),
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 (lp.low i)) (by omega)⟩,
    fun i j ne a b bad near => bad ?_⟩
  rw [← scale_eq one near.1, ← scale_eq one near.2]
  exact lp.fit i j ne

open Classical in
/-- **A play of `m` moves is a motion with the travel of `m` pitches.** -/
theorem moves_jumps (wide : D + 1 < 2 * R) (one : R ≤ D) (nodup : bars.Nodup) (all : ∀ i, i ∈ bars)
    {m : Nat} (lp : M.Legal p) (w : LongPlays.Moves M p m q) :
    Jumps M D R bars (units D p) (D * m) (D * m) (units D q) := by
  induction w with
  | stop p => exact .rest (legal_grained one lp)
  | @slide p q r i m _ lq s _ ih =>
    obtain ⟨e, unit, go⟩ : ∃ e : Int, (e = 1 ∨ e = -1) ∧ (D : Int) * q i = D * p i + e * D := by
      rcases s.one with c | c
      · refine ⟨1, .inl rfl, ?_⟩
        rw [c, Int.ofNat_add, Int.mul_add]
        omega
      · refine ⟨-1, .inr rfl, ?_⟩
        rw [c, Int.ofNat_add, Int.mul_add]
        omega
    let pose : Nat → I → Int := fun n j => if j = i then D * p i + e * n else D * p j
    have here : ∀ n, pose n i = D * p i + e * n := fun n => if_pos rfl
    have other : ∀ n j, j ≠ i → pose n j = D * p j := fun n j c => if_neg c
    have first : pose 0 = units D p := by
      funext j
      by_cases c : j = i
      · rw [c, here]
        show _ = (D : Int) * p i
        omega
      · exact other 0 j c
    have last : pose D = units D q := by
      funext j
      by_cases c : j = i
      · rw [c, here]
        exact go.symm
      · rw [other D j c]
        show _ = (D : Int) * q j
        rw [s.rest j c]
    have ok : ∀ n, n ≤ D → Grained M D R (pose n) := fun n le => by
      refine slide_grained one lp lq s (other n) ?_
      rw [here, go]
      rcases unit with rfl | rfl <;> omega
    have part : ∀ n, n ≤ D → Jumps M D R bars (units D p) n n (pose n) := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [first]
        exact .rest (legal_grained one lp)
      | succ n ih =>
        intro le
        have gap : (pose n i - pose (n + 1) i).natAbs = 1 := by
          rw [here, here]
          rcases unit with rfl | rfl <;> omega
        have none : ∀ j, j ≠ i → (pose n j - pose (n + 1) j).natAbs = 0 := fun j c => by
          rw [other n j c, other (n + 1) j c]
          omega
        have := Jumps.jump (ih (by omega)) (ok (n + 1) le) fun j => by
          by_cases c : j = i
          · rw [c, gap]
            omega
          · rw [none j c]
            omega
        rwa [(total_one (f := fun j => (pose n j - pose (n + 1) j).natAbs) gap none bars nodup).1
          (all i)] at this
    have step := part D (Nat.le_refl D)
    rw [last] at step
    have := step.trans (ih lq)
    rwa [Nat.mul_succ, Nat.add_comm (D * m)]

/-- **Least travel.** When the radius is a full pitch, the least travel between two grid poses is as
many pitches as the shortest play has moves. Here the travel of all bars is added up. -/
theorem least_travel (two : 2 ≤ D) (nodup : bars.Nodup) (all : ∀ i, i ∈ bars) (lp : M.Legal p)
    {d : Nat} (dist : LongPlays.Distance M p q d) :
    PairGates.Least (fun t => ∃ k, Jumps M D D bars (units D p) k t (units D q)) (D * d) := by
  refine ⟨⟨_, moves_jumps (by omega) (Nat.le_refl D) nodup all lp dist.1⟩, fun t ⟨k, w⟩ => ?_⟩
  obtain ⟨m, moves, _, pay⟩ := jumps_bound (by omega) (Nat.le_refl D) all w
  rw [(by omega : 2 * D - D = D)] at pay
  exact Nat.le_trans (Nat.mul_le_mul_left D (dist.2 m moves)) pay

end

/-- Two bars with the places 0 and 1 that always have to stand at equal places. -/
def corner : Machine Bool where
  top _ := 1
  ok _ _ a b := a = b

/-- **The limit `2 R - D` for a jump is sharp.** With a pitch of 4 units and a radius of 3 units the
limit is 2. A jump of exactly 2 units from 1 to 3 takes both bars through a corner that no whole step
can pass. -/
theorem jump_sharp : Grained corner 4 3 (duo 1 1) ∧ Grained corner 4 3 (duo 3 3) ∧
    ¬ PairGates.Steps corner (duo 0 0) (duo 1 1) := by
  refine ⟨⟨fun i => ?_, fun i j _ a b (bad : ¬ a = b) near => ?_⟩,
    ⟨fun i => ?_, fun i j _ a b (bad : ¬ a = b) near => ?_⟩, fun w => ?_⟩
  · cases i <;> exact ⟨by decide, by decide⟩
  · have e : ∀ i, (duo 1 1 : Bool → Int) i = 1 := fun i => by cases i <;> rfl
    rw [e, e] at near
    omega
  · cases i <;> exact ⟨by decide, by decide⟩
  · have e : ∀ i, (duo 3 3 : Bool → Int) i = 3 := fun i => by cases i <;> rfl
    rw [e, e] at near
    omega
  · generalize hp : (duo 0 0 : Bool → Nat) = p at w
    generalize hr : (duo 1 1 : Bool → Nat) = r at w
    cases w with
    | stop => exact absurd (congrFun (hp.trans hr.symm) true) (by decide)
    | @slide _ q _ i lp lq s _ =>
      have a : q false = q true := lq.fit false true (by decide)
      have b := s.one
      have p0 : p false = 0 := (congrFun hp false).symm
      have p1 : p true = 0 := (congrFun hp true).symm
      cases i
      · have c := s.rest true (by decide)
        omega
      · have c := s.rest false (by decide)
        omega

open PairGates (Machine)

/-! ### Wheels -/

/-- Some bars of a machine can be wheels. After the last place of a wheel comes its place 0 again.
A wheel is measured with its full turns, so `a` and `a + top + 1` are the same place. `Reads` says
that the whole number `a` stands for the place `b` of bar `i`. -/
def Reads (M : Machine I) (wheel : I → Prop) (i : I) (a : Int) (b : Nat) : Prop :=
  a = b ∨ (wheel i ∧ ∃ n : Int, a = b + (M.top i + 1) * n)

/-- Sliders and wheels between their places. A slider stays on its track and a wheel can turn
without end. For every pair of places that the rules forbid, not both parts are closer than `r` to
these places. -/
structure Turning [Continuum T] (M : Machine I) (wheel : I → Prop) (r : T) (x : I → T) : Prop where
  track : ∀ i, ¬ wheel i → le zero (x i) ∧ le (x i) (mark (M.top i))
  apart : ∀ i j, i ≠ j → ∀ a b : Nat, a ≤ M.top i → b ≤ M.top j → ¬ M.ok i j a b →
    ∀ a' b', Reads M wheel i a' a → Reads M wheel j b' b → ¬ (Close r (x i) a' ∧ Close r (x j) b')

/-- Part `i` moves to a neighboring place. A wheel can also pass between its last place and 0. -/
def Click (M : Machine I) (wheel : I → Prop) (i : I) (p q : I → Nat) : Prop :=
  (q i = p i + 1 ∨ p i = q i + 1 ∨ (wheel i ∧ p i = M.top i ∧ q i = 0) ∨
    (wheel i ∧ p i = 0 ∧ q i = M.top i)) ∧ ∀ j, j ≠ i → q j = p j

/-- Any number of clicks through legal poses. -/
inductive Clicks (M : Machine I) (wheel : I → Prop) (p : I → Nat) : (I → Nat) → Prop
  | stay : Clicks M wheel p p
  | click {q s i} : Clicks M wheel p q → Click M wheel i q s → M.Legal s → Clicks M wheel p s

/-- A forbidden pair of places together with the turns of the two parts. -/
structure Notch (M : Machine I) (wheel : I → Prop) extends Clash M where
  a' : Int
  b' : Int
  la : a ≤ M.top i
  lb : b ≤ M.top j
  ra : Reads M wheel i a' a
  rb : Reads M wheel j b' b

open Classical in
noncomputable def wheelBoard (M : Machine I) (wheel : I → Prop) : Board (Notch M wheel) I where
  track i := if wheel i then none else some (M.top i)
  part k m := m = k.i ∨ m = k.j
  place k m := if m = k.i then k.a' else k.b'

/-- The place for which a whole number stands. -/
def res (M : Machine I) (g : I → Int) : I → Nat := fun i => (g i % (M.top i + 1 : Int)).toNat

section
variable {M : Machine I} {wheel : I → Prop} {p q : I → Nat} {g h : I → Int}

theorem res_cast (g : I → Int) (i : I) : (res M g i : Int) = g i % (M.top i + 1 : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem res_low (g : I → Int) (i : I) : res M g i ≤ M.top i := by
  have := res_cast (M := M) g i
  have := Int.emod_lt_of_pos (g i) (by omega : (0 : Int) < M.top i + 1)
  omega

theorem res_eq {i : I} {b : Nat} (le : b ≤ M.top i) (r : Reads M wheel i (g i) b) :
    res M g i = b := by
  have c := res_cast (M := M) g i
  have e : (b : Int) % (M.top i + 1 : Int) = b := Int.emod_eq_of_lt (by omega) (by omega)
  rcases r with r | ⟨_, n, r⟩
  · rw [r, e] at c
    omega
  · rw [r, Int.add_mul_emod_self_left, e] at c
    omega

theorem res_reads {i : I} (on : ¬ wheel i → 0 ≤ g i ∧ g i ≤ M.top i) :
    Reads M wheel i (g i) (res M g i) := by
  have c := res_cast (M := M) g i
  by_cases w : wheel i
  · refine .inr ⟨w, g i / (M.top i + 1), ?_⟩
    have := Int.emod_add_ediv (g i) (M.top i + 1)
    rw [c]
    exact this.symm
  · have := on w
    rw [Int.emod_eq_of_lt this.1 (by omega)] at c
    exact .inl c.symm

theorem wheel_good : (wheelBoard M wheel).Good g ↔
    (∀ i, ¬ wheel i → 0 ≤ g i ∧ g i ≤ M.top i) ∧ M.Legal (res M g) := by
  have first : ∀ k : Notch M wheel, (wheelBoard M wheel).place k k.i = k.a' := fun k => if_pos rfl
  have second : ∀ k : Notch M wheel, (wheelBoard M wheel).place k k.j = k.b' :=
    fun k => if_neg fun e => k.ne e.symm
  constructor
  · intro ok
    have on : ∀ i, ¬ wheel i → 0 ≤ g i ∧ g i ≤ M.top i := fun i w => ok.1 i _ (if_neg w)
    refine ⟨on, fun i => res_low g i, fun i j ne => Classical.byContradiction fun bad => ?_⟩
    refine ok.2 ⟨⟨i, j, res M g i, res M g j, ne, bad⟩, g i, g j, res_low g i, res_low g j,
      res_reads (on i), res_reads (on j)⟩ fun m e => ?_
    rcases e with e | e
    · have e : m = i := e
      subst e
      exact (first ⟨⟨m, j, _, _, ne, bad⟩, g m, g j, _, _, _, _⟩).symm
    · have e : m = j := e
      subst e
      exact (second ⟨⟨i, m, _, _, ne, bad⟩, g i, g m, _, _, _, _⟩).symm
  · rintro ⟨on, ok⟩
    refine ⟨fun i m e => ?_, fun k hit => k.bad ?_⟩
    · by_cases w : wheel i
      · have : (wheelBoard M wheel).track i = none := if_pos w
        rw [this] at e
        cases e
      · have : (wheelBoard M wheel).track i = some (M.top i) := if_neg w
        rw [this] at e
        cases e
        exact on i w
    · have a := hit k.i (.inl rfl)
      have b := hit k.j (.inr rfl)
      rw [first] at a
      rw [second] at b
      have := ok.fit k.i k.j k.ne
      rwa [res_eq k.la (by rw [a]; exact k.ra), res_eq k.lb (by rw [b]; exact k.rb)] at this

theorem next_mod {m a : Int} (pos : 0 < m) :
    (a + 1) % m = if a % m + 1 = m then 0 else a % m + 1 := by
  have e := Int.emod_add_ediv a m
  have l := Int.emod_nonneg a (by omega : m ≠ 0)
  have u := Int.emod_lt_of_pos a pos
  generalize a % m = s at *
  generalize a / m = k at *
  rw [← e, (by omega : s + m * k + 1 = (s + 1) + m * k), Int.add_mul_emod_self_left]
  split
  · rename_i h
    rw [h, Int.emod_self]
  · exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The next whole number stands for the next place. -/
theorem res_next {i : I} (e : h i = g i + 1) :
    (res M g i < M.top i ∧ res M h i = res M g i + 1) ∨ (res M g i = M.top i ∧ res M h i = 0) := by
  have a := res_cast (M := M) g i
  have b := res_cast (M := M) h i
  have c := next_mod (m := M.top i + 1) (a := g i) (by omega)
  have l := res_low (M := M) g i
  rw [e, c, ← a] at b
  by_cases k : (res M g i : Int) + 1 = M.top i + 1
  · rw [if_pos k] at b
    omega
  · rw [if_neg k] at b
    omega

theorem turn_click {i : I} (a : (wheelBoard M wheel).Good g) (b : (wheelBoard M wheel).Good h)
    (t : Turn i g h) : Click M wheel i (res M g) (res M h) := by
  have slider : ∀ {g : I → Int}, (wheelBoard M wheel).Good g → ¬ wheel i → (res M g i : Int) = g i :=
    fun ok w => by
      have on := (wheel_good.1 ok).1 i w
      rw [res_cast, Int.emod_eq_of_lt on.1 (by omega)]
  refine ⟨?_, fun j ne => by unfold res; rw [t.2 j ne]⟩
  by_cases w : wheel i
  · rcases t.1 with e | e
    · rcases res_next (M := M) e with c | c
      · exact .inl c.2
      · exact .inr (.inr (.inl ⟨w, c⟩))
    · rcases res_next (M := M) (g := h) (h := g) e with c | c
      · exact .inr (.inl c.2)
      · exact .inr (.inr (.inr ⟨w, c.2, c.1⟩))
  · have := slider a w
    have := slider b w
    have := t.1
    omega

/-- A walk between the whole numbers is a row of clicks. -/
theorem steps_clicks {n : Nat} (w : Steps (wheelBoard M wheel).Good g n h) :
    Clicks M wheel (res M g) (res M h) := by
  induction w with
  | stay _ => exact .stay
  | step w t ok ih => exact .click ih (turn_click w.last ok t) (wheel_good.1 ok).2

open Classical in
/-- A row of clicks is a walk between whole numbers that stand for the places. -/
theorem clicks_steps (ok : (wheelBoard M wheel).Good g) (w : Clicks M wheel (res M g) q) :
    ∃ n h, res M h = q ∧ Steps (wheelBoard M wheel).Good g n h := by
  induction w with
  | stay => exact ⟨0, g, rfl, .stay ok⟩
  | @click q s i _ c ls ih =>
    obtain ⟨n, h, rfl, w⟩ := ih
    have on := (wheel_good.1 w.last).1
    have try' : ∀ e : Int, (e = 1 ∨ e = -1) → res M (fun j => if j = i then h j + e else h j) i = s i →
        (¬ wheel i → 0 ≤ h i + e ∧ h i + e ≤ M.top i) →
        ∃ n k, res M k = s ∧ Steps (wheelBoard M wheel).Good g n k := by
      intro e unit hit range
      have here : (fun j => if j = i then h j + e else h j) i = h i + e := if_pos rfl
      have other : ∀ j, j ≠ i → (fun j => if j = i then h j + e else h j) j = h j :=
        fun j ne => if_neg ne
      generalize (fun j => if j = i then h j + e else h j) = k at *
      have all : res M k = s := by
        funext j
        by_cases d : j = i
        · rw [d, hit]
        · rw [c.2 j d]
          unfold res
          rw [other j d]
      refine ⟨n + 1, k, all, .step w (i := i) ⟨by omega, other⟩ (wheel_good.2 ⟨fun j nw => ?_, ?_⟩)⟩
      · by_cases d : j = i
        · subst d
          rw [here]
          exact range nw
        · rw [other j d]
          exact on j nw
      · rw [all]
        exact ls
    have slider : ¬ wheel i → (res M h i : Int) = h i := fun nw => by
      have := on i nw
      rw [res_cast, Int.emod_eq_of_lt this.1 (by omega)]
    have up := res_next (M := M) (i := i) (g := h) (h := fun j => if j = i then h j + 1 else h j)
      (if_pos rfl)
    have down := res_next (M := M) (i := i) (h := h) (g := fun j => if j = i then h j + -1 else h j)
      (by simp only [if_pos]; omega)
    have ls' := ls.low i
    rcases c.1 with c | c | ⟨nw, c, c'⟩ | ⟨nw, c, c'⟩
    · exact try' 1 (.inl rfl) (by omega) fun nw => by have := slider nw; have := on i nw; omega
    · exact try' (-1) (.inr rfl) (by omega) fun nw => by have := slider nw; have := on i nw; omega
    · exact try' 1 (.inl rfl) (by omega) fun h => absurd nw h
    · exact try' (-1) (.inr rfl) (by omega) fun h => absurd nw h

theorem turning_free [Continuum T] {r : T} {x : I → T} : Turning M wheel r x ↔
    (wheelBoard M wheel).Free (Hit (wheelBoard M wheel)
      (fun k i => shift (neg r) ((wheelBoard M wheel).place k i))
      (fun k i => shift r ((wheelBoard M wheel).place k i))) x := by
  have first : ∀ k : Notch M wheel, (wheelBoard M wheel).place k k.i = k.a' := fun k => if_pos rfl
  have second : ∀ k : Notch M wheel, (wheelBoard M wheel).place k k.j = k.b' :=
    fun k => if_neg fun e => k.ne e.symm
  constructor
  · intro ok
    refine ⟨fun i m e => ?_, fun k hit => ok.apart k.i k.j k.ne k.a k.b k.la k.lb k.bad k.a' k.b'
      k.ra k.rb ⟨?_, ?_⟩⟩
    · by_cases w : wheel i
      · have : (wheelBoard M wheel).track i = none := if_pos w
        rw [this] at e
        cases e
      · have : (wheelBoard M wheel).track i = some (M.top i) := if_neg w
        rw [this] at e
        cases e
        exact ok.track i w
    · have : Close r (x k.i) ((wheelBoard M wheel).place k k.i) := hit k.i (.inl rfl)
      rwa [first] at this
    · have : Close r (x k.j) ((wheelBoard M wheel).place k k.j) := hit k.j (.inr rfl)
      rwa [second] at this
  · intro ok
    refine ⟨fun i w => ok.1 i _ (if_neg w), fun i j ne a b la lb bad a' b' ra rb hit =>
      ok.2 ⟨⟨i, j, a, b, ne, bad⟩, a', b', la, lb, ra, rb⟩ fun m e => ?_⟩
    rcases e with e | e
    · have e : m = i := e
      subst e
      show Close r (x m) ((wheelBoard M wheel).place ⟨⟨m, j, a, b, ne, bad⟩, a', b', la, lb, ra, rb⟩ m)
      rw [first ⟨⟨m, j, a, b, ne, bad⟩, a', b', la, lb, ra, rb⟩]
      exact hit.1
    · have e : m = j := e
      subst e
      show Close r (x m) ((wheelBoard M wheel).place ⟨⟨i, m, a, b, ne, bad⟩, a', b', la, lb, ra, rb⟩ m)
      rw [second ⟨⟨i, m, a, b, ne, bad⟩, a', b', la, lb, ra, rb⟩]
      exact hit.2

/-- **The same with wheels.** Sliders and wheels can be turned and slid continuously from the places
`p` to the places `q` exactly when single clicks lead from `p` to `q`. The motion may end with any
number of full turns of the wheels. -/
theorem wheels_iff_clicks [Continuum T] {r : T} (ok : InRange r) {bars : List I}
    (all : ∀ i, i ∈ bars) (lp : M.Legal p) (lq : M.Legal q) :
    (∃ h : I → Int, (∀ i, Reads M wheel i (h i) (q i)) ∧
      Motion (Turning M wheel r) (stand p) (spot h)) ↔ Clicks M wheel p q := by
  obtain ⟨c, l, u⟩ := dense ok.1
  have fit := ok.fit l u (wheelBoard M wheel)
  have e : Turning M wheel r = _ :=
    funext fun x => propext (turning_free (M := M) (wheel := wheel) (r := r) (x := x))
  have rp : res M (fun i => (p i : Int)) = p := funext fun i => res_eq (wheel := wheel) (lp.low i) (.inl rfl)
  have gp : (wheelBoard M wheel).Good fun i => (p i : Int) :=
    wheel_good.2 ⟨fun i _ => ⟨by omega, Int.ofNat_le.2 (lp.low i)⟩, by rw [rp]; exact lp⟩
  rw [e]
  constructor
  · rintro ⟨h, reads, m⟩
    obtain ⟨n, w⟩ := (fit.iff_steps all (g := fun i => (p i : Int)) (h := h)).1 m
    have := steps_clicks w
    rwa [rp, show res M h = q from funext fun i => res_eq (lq.low i) (reads i)] at this
  · intro w
    rw [← rp] at w
    obtain ⟨n, h, rh, s⟩ := clicks_steps gp w
    have on := (wheel_good.1 s.last).1
    refine ⟨h, fun i => ?_, (fit.iff_steps all).2 ⟨n, s⟩⟩
    rw [← rh]
    exact res_reads (on i)

end

end CrossbarGrid
