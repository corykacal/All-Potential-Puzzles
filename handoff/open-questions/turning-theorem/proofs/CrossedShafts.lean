-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Parts that only turn play every puzzle.

Prepend `GridMotion.lean` and `UniversalPuzzle.lean`.

Take any finite puzzle. A move may change many parts at once, like a turn of the Rubik's Cube. If
each move can be reversed, the puzzle is a box in which every part is a straight shaft with a few
flat fans on it. Every shaft turns in its own fixed bearing. Nothing slides and nothing is loose. If
some move cannot be reversed, no box of turning parts is this puzzle, whatever the shapes are.

The box. The puzzle is first written as switches with short rules (`machine_iff_undoable` of
UniversalPuzzle.lean). A rule is a list of one to three wishes. A wish names a switch and the values
that it allows, and at least one wish has to be met. There is a lower layer of parallel shafts, one
for every switch, and across it an upper layer, one shaft for every rule. At a crossing each of the
two shafts carries a fan. A fan is a plate at right angles to its shaft. It stands on the crossing
line when it points at the other shaft. Two fans that stand on the line overlap. The places of a
switch lie around the circle of its shaft, and its fan stands on the line while the shaft shows a
value that the wish does not allow. A rule shaft has three places, one for every wish, and its fan
stands on the line while it shows a wish about this switch. Near a place the shaft still shows it,
and in the border between two places it shows both.

What is proved:

* `motion_iff_walk`. Take two poses in which nothing overlaps, and settings that they show. There is
  a continuous motion from one to the other in which the picture changes exactly `k` times if and
  only if the rules have a play with exactly `k` changes. All shafts may turn at once, at any speeds,
  and may stop anywhere. So no pose is a dead end, and shortest solutions keep their length. Switches
  can have any number of places around the circle.
* `Watch` says how changes are counted. An observer keeps a record of the switches. The record has to
  be right at every time. In a border he may write either value. He changes one switch at a time.
  So the number `k` belongs to the record and not to the motion alone. While a shaft rests in a
  border, he may write back and forth. No record has fewer changes than a shortest solution.
  `observer_exists` says that every continuous motion has such an observer with finitely many
  changes, and `watch_walk` that every record is a play.
* `Shapes.fits_iff`. In space the only parts that can meet are the two fans of one crossing. Here the
  shafts and fans are solids with thickness, as sets of points with coordinates `x`, `y`, `z`. The
  shafts are taken as endless, which only makes it harder to keep them apart.
* `solids_iff_walk` is `motion_iff_walk` for these solids. A pose is legal when no two parts share a
  point.
* `shaking_iff_walk`. The bearings may shake while the shafts turn. What fits may change with time in
  any way, between a smallest and a largest contact. Between poses at rest the result is the same.
* `free_above` and `lifts`. In every pose that fits the rule shafts can be lifted straight up, by any
  amount. So the box is filled from above. This uses a fifth property of the fans, which is a
  hypothesis there.
* `undoable_of_turning`. A mechanism whose parts only turn plays only puzzles whose moves can be
  reversed. This holds for all shapes and all contacts.
* `shafts_play`, `shafts_iff_undoable` and `real_shafts`. The theorem for all finite puzzles, and the
  same for the real numbers with the widths in degrees that the program lab/crossed_shafts.py prints.

How the proof works. A rule shaft always shows some wish. If the switch of this wish showed a value
that is not allowed, two fans would stand on the same line. So every record satisfies every rule.
In the other direction a legal move keeps one wish of every rule met before and after, because a rule
names a switch only once. Every rule shaft first turns to this wish. It can go there straight,
because three arcs on a circle touch each other in all pairs, so it never has to pass the third
wish. A slider with three places in a row cannot do this. Then the switch shaft turns. From any pose
each shaft can turn straight to a place that it shows, and this brings no fan closer to a line.

What is written only. Angles are numbers, and a whole turn is a shift by `turn` units. The outline of
a turned fan is a set of points that depends on the angle. The fields `low_stands`, `low_clear`,
`low_ease` and `low_whole` of `Shapes`, and the same for `high`, list what the proof uses. That a
sector of a disc has them is plane trigonometry and is shown in
research/universal/crossed_shafts.md, Lemma 1 and Lemma 2. With plates of thickness `2 * thick` the
wider width has to exceed the narrower one by the angle whose tangent is `thick / (height - reach)`.
Lean also does not ask that the outlines at two angles are one rigid outline, turned. So `Shapes`
allows parts that change their form, and the theorems hold for them too. That rigid fans, real
sectors, are among them is the written step. `needles` is an instance, but not a rigid one. It only
shows that the list does not contradict itself, so that "every box with this plan" says something.

Not covered. Friction, force and bending. Hidden turns are not counted. Play in the bearings is
covered as far as its effect on a crossing stays between the two widths. The note gives a bound in
millimeters. The bearings and walls are not modeled. When all three wishes of a rule are met, its
shaft can turn round and round, so the box has idle loops that the puzzle does not have.

What was known. Vergis, Steiglitz and Dickinson, The complexity of analog computation (1986,
https://www.cs.princeton.edu/~ken/MCS86.pdf), Section 7, describe a machine of shafts, gears and
smooth cams for rules with three choices. Under an assumption about how such machines move, one shaft
moves exactly when the rules can be satisfied. They do not ask which settings can be reached from
which. Hopcroft, Joseph and Whitesides, Movement problems for 2-dimensional linkages (1984,
https://epubs.siam.org/doi/abs/10.1137/0213038), show that it is PSPACE-hard to tell whether a flat
linkage of hinged bars can bring a joint to a given point. There the hinges move with the bars. Merkle, Freitas, Hogg, Moore, Moses and Ryley,
Mechanical computing systems using only links and rotary joints (2018,
https://arxiv.org/abs/1801.03534), build logic from hinged links, without a theorem about all
puzzles. In this library Cam Bank (research/puzzles/cam_bank.md) has turning shafts for the rules and
sliders for the switches, and crossbar_retract.md proves a stronger statement about the shape of the
space of poses for parts with contacts in pairs, on lines and on circles. PlatesOnRods.lean is the
theorem for parts that only slide.
-/

namespace CrossedShafts

open GridMotion GridMotion.Line
open GridMotion.Continuum (total dense antisymm floor_le neg neg_neg neg_le neg_zero neg_shift)
open UniversalPuzzle (Listed Puzzle Rule Holds Meets Short OneMove)

variable {T J X P I R V : Type}

/-! ### Motion and the observer -/

/-- What the observer may have written down by the time `t`. He starts at the time `s` with the
record `x`. The record has to be right all the time. At any time he may change it by one `near`
step, if the new record is right at this time too. The number counts how often the picture `read`
of the record changes. -/
inductive Watch [Line T] (shows : (J → T) → X → Prop) (near : X → X → Prop) (read : X → P)
    (path : T → J → T) (s : T) (x : X) : Nat → T → X → Prop
  | start : shows (path s) x → Watch shows near read path s x 0 s x
  | wait {k t u y} : Watch shows near read path s x k t y → le t u →
      (∀ v, le t v → le v u → shows (path v) y) → Watch shows near read path s x k u y
  | still {k t y z} : Watch shows near read path s x k t y → near y z → shows (path t) z →
      read z = read y → Watch shows near read path s x k t z
  | turn {k t y z} : Watch shows near read path s x k t y → near y z → shows (path t) z →
      read z ≠ read y → Watch shows near read path s x (k + 1) t z

/-- Two poses are the same when every shaft differs by whole turns. A whole turn has `N` units. -/
def Same [Line T] (N : Int) (a b : J → T) : Prop := ∀ j, ∃ m : Int, b j = shift (a j) (N * m)

/-- A continuous motion from `a` to `b`. Every shaft has an angle at every time. All of them may
turn at once. At every time the pose fits. What fits may depend on the time, because the bearings
may shake. An observer who starts with the record `x` ends with the record `y`, and his picture has
changed `k` times. The shafts may rest before the start and after the end. -/
def Motion [Line T] (N : Int) (fits : T → (J → T) → Prop) (shows : (J → T) → X → Prop)
    (near : X → X → Prop) (read : X → P) (a : J → T) (x : X) (k : Nat) (b : J → T) (y : X) : Prop :=
  ∃ (path : T → J → T) (s e : T), (∀ j, Continuous fun t => path t j) ∧ (∀ t, fits t (path t)) ∧
    Same N (path s) a ∧ Same N (path e) b ∧ Watch shows near read path s x k e y

section watch

variable [Continuum T] {shows : (J → T) → X → Prop} {near : X → X → Prop} {read : X → P}
  {path path' : T → J → T} {s t u : T} {x y z : X} {k m : Nat}

theorem Watch.ends (w : Watch shows near read path s x k t y) : shows (path t) y := by
  cases w with
  | start h => exact h
  | wait _ l h => exact h _ l (le_self _)
  | still _ _ h _ => exact h
  | turn _ _ h _ => exact h

theorem Watch.starts (w : Watch shows near read path s x k t y) : shows (path s) x := by
  induction w with
  | start h => exact h
  | wait _ _ _ ih => exact ih
  | still _ _ _ _ ih => exact ih
  | turn _ _ _ _ ih => exact ih

theorem Watch.before (w : Watch shows near read path s x k t y) : le s t := by
  induction w with
  | start _ => exact le_self _
  | wait _ l _ ih => exact le_trans ih l
  | still _ _ _ _ ih => exact ih
  | turn _ _ _ _ ih => exact ih

theorem Watch.trans (w : Watch shows near read path s x k t y)
    (w' : Watch shows near read path t y m u z) : Watch shows near read path s x (k + m) u z := by
  induction w' with
  | start _ => exact w
  | wait _ l h ih => exact .wait ih l h
  | still _ n h e ih => exact .still ih n h e
  | turn _ n h e ih => exact .turn ih n h e

/-- The record only depends on the motion between the two times. -/
theorem Watch.congr (w : Watch shows near read path s x k t y)
    (same : ∀ v, le s v → le v t → path v = path' v) : Watch shows near read path' s x k t y := by
  induction w with
  | start h => exact .start (same _ (le_self _) (le_self _) ▸ h)
  | wait w l h ih =>
    exact .wait (ih fun v a b => same v a (le_trans b l)) l fun v a b =>
      same v (le_trans w.before a) b ▸ h v a b
  | still w n h e ih => exact .still (ih same) n (same _ w.before (le_self _) ▸ h) e
  | turn w n h e ih => exact .turn (ih same) n (same _ w.before (le_self _) ▸ h) e

theorem shift_back (t : T) (n : Int) : shift (shift t n) (-n) = t := by
  rw [shift_shift, Int.add_right_neg, shift_zero]

theorem shift_forth (t : T) (n : Int) : shift (shift t (-n)) n = t := by
  rw [shift_shift, Int.add_left_neg, shift_zero]

/-- The same motion at a later time. -/
theorem Watch.later (n : Int) (w : Watch shows near read path s x k t y) :
    Watch shows near read (fun v => path (shift v (-n))) (shift s n) x k (shift t n) y := by
  induction w with
  | start h => exact .start (by rwa [shift_back])
  | wait _ l h ih =>
    refine .wait ih (shift_mono n l) fun v a b => h _ ?_ ?_
    · have := shift_mono (-n) a
      rwa [shift_back] at this
    · have := shift_mono (-n) b
      rwa [shift_back] at this
  | still _ a h e ih => exact .still ih a (by rwa [shift_back]) e
  | turn _ a h e ih => exact .turn ih a (by rwa [shift_back]) e

/-- A motion that runs backwards has the same record backwards. -/
theorem Watch.back (sym : ∀ x y, near x y → near y x) (w : Watch shows near read path s x k t y) :
    Watch shows near read (fun v => path (neg v)) (neg t) y k (neg s) x := by
  induction w with
  | start h => exact .start (by rwa [neg_neg])
  | @wait k t u y _ l h ih =>
    have first : Watch shows near read (fun v => path (neg v)) (neg u) y 0 (neg t) y := by
      refine .wait (.start ?_) (neg_le l) fun v a b => h _ ?_ ?_
      · dsimp only
        rw [neg_neg]
        exact h _ l (le_self _)
      · have := neg_le b
        rwa [neg_neg] at this
      · have := neg_le a
        rwa [neg_neg] at this
    have := first.trans ih
    rwa [Nat.zero_add] at this
  | @still k t y z w n h e ih =>
    have old := w.ends
    have first : Watch shows near read (fun v => path (neg v)) (neg t) z 0 (neg t) y :=
      .still (.start (by rwa [neg_neg])) (sym _ _ n) (by rwa [neg_neg]) e.symm
    have := first.trans ih
    rwa [Nat.zero_add] at this
  | @turn k t y z w n h e ih =>
    have old := w.ends
    have first : Watch shows near read (fun v => path (neg v)) (neg t) z (0 + 1) (neg t) y :=
      .turn (.start (by rwa [neg_neg])) (sym _ _ n) (by rwa [neg_neg])
        fun c => e c.symm
    have := first.trans ih
    rwa [Nat.zero_add, Nat.add_comm] at this

/-- Cut the record off at an earlier time. -/
theorem Watch.cut (w : Watch shows near read path s x k t y) :
    ∀ v, le s v → le v t → ∃ k' y', Watch shows near read path s x k' v y' := by
  induction w with
  | start h =>
    intro v a b
    rw [antisymm b a]
    exact ⟨0, _, .start h⟩
  | @wait k t u y w _ h ih =>
    intro v a b
    rcases total v t with c | c
    · exact ih v a c
    · exact ⟨_, _, .wait w c fun q i j => h q i (le_trans j b)⟩
  | still _ _ _ _ ih => exact ih
  | turn _ _ _ _ ih => exact ih

/-- **Every motion of turning parts runs backwards**, with the same record backwards. -/
theorem Motion.back {N : Int} {fits : (J → T) → Prop} {a b : J → T}
    (sym : ∀ x y, near x y → near y x) (m : Motion N (fun _ => fits) shows near read a x k b y) :
    Motion N (fun _ => fits) shows near read b y k a x := by
  obtain ⟨path, s, e, cont, ok, sa, eb, w⟩ := m
  refine ⟨fun t => path (neg t), neg e, neg s, fun j => (cont j).comp continuous_neg, fun t => ok _,
    ?_, ?_, w.back sym⟩
  · dsimp only
    rwa [neg_neg]
  · dsimp only
    rwa [neg_neg]

end watch

/-- A mechanism of turning parts plays the puzzle `Z`. Its parts can have any shape and any
contacts. It can show every position. From one pose to another there is a motion with exactly `k`
changes of the picture exactly when the puzzle has a solution with exactly `k` moves. -/
structure Plays [Line T] (N : Int) (fits : (J → T) → Prop) (shows : (J → T) → X → Prop)
    (near : X → X → Prop) (read : X → P) (Z : Puzzle P) : Prop where
  all : ∀ p, ∃ a x, fits a ∧ shows a x ∧ read x = p
  same : ∀ k a x b y, fits a → shows a x → fits b → shows b y →
    (Motion N (fun _ => fits) shows near read a x k b y ↔ Z.Route (read x) k (read y))

/-- **Parts that only turn can only play puzzles whose moves can be reversed.** This holds for all
shapes, all contacts and all readings. -/
theorem undoable_of_turning [Continuum T] {N : Int} {fits : (J → T) → Prop}
    {shows : (J → T) → X → Prop} {near : X → X → Prop} (sym : ∀ x y, near x y → near y x)
    {read : X → P} {Z : Puzzle P} (h : Plays N fits shows near read Z) : Z.Undoable := by
  intro p q pq
  obtain ⟨a, x, fa, sa, ra⟩ := h.all p
  obtain ⟨b, y, fb, sb, rb⟩ := h.all q
  have go : Z.Route (read x) 1 (read y) := by
    rw [ra, rb]
    exact .move .stay pq
  have back := (h.same 1 b y a x fb sb fa sa).1 (((h.same 1 a x b y fa sa fb sb).2 go).back sym)
  rw [ra, rb] at back
  cases back with
  | move r step =>
    cases r with
    | stay => exact step

/-! ### Motions that rest at both ends -/

section run

variable [Continuum T] {fits : (J → T) → Prop} {shows : (J → T) → X → Prop} {near : X → X → Prop}
  {read : X → P} {a b c : J → T} {x y z : X} {k m : Nat}

/-- A motion that rests at `a` up to the time zero and at `b` from some whole time on. -/
def Run (fits : (J → T) → Prop) (shows : (J → T) → X → Prop) (near : X → X → Prop) (read : X → P)
    (a : J → T) (x : X) (k : Nat) (b : J → T) (y : X) : Prop :=
  ∃ (n : Nat) (path : T → J → T), (∀ j, Continuous fun t => path t j) ∧ (∀ t, fits (path t)) ∧
    (∀ t, le t zero → path t = a) ∧ (∀ t, le (mark n) t → path t = b) ∧
    Watch shows near read path zero x k (mark n) y

theorem same_self (N : Int) (a : J → T) : Same N a a := fun j =>
  ⟨0, by rw [Int.mul_zero, shift_zero]⟩

theorem Run.motion {N : Int} {b' : J → T} (r : Run fits shows near read a x k b y)
    (e : Same N b b') : Motion N (fun _ => fits) shows near read a x k b' y := by
  obtain ⟨n, path, cont, ok, low, high, w⟩ := r
  refine ⟨path, zero, mark n, cont, ok, ?_, ?_, w⟩
  · rw [low _ (le_self _)]
    exact same_self N a
  · rwa [high _ (le_self _)]

theorem Run.rest (ok : fits a) (h : shows a x) : Run fits shows near read a x 0 a x :=
  ⟨0, fun _ => a, fun j => continuous_const _, fun _ => ok, fun _ _ => rfl, fun _ _ => rfl, by
    have : (mark ((0 : Nat) : Int) : T) = zero := mark_zero
    rw [this]
    exact .start h⟩

theorem Run.still (r : Run fits shows near read a x k b y) (n : near y z) (h : shows b z)
    (e : read z = read y) : Run fits shows near read a x k b z := by
  obtain ⟨n', path, cont, ok, low, high, w⟩ := r
  exact ⟨n', path, cont, ok, low, high, .still w n (by rwa [high _ (le_self _)]) e⟩

theorem Run.turn (r : Run fits shows near read a x k b y) (n : near y z) (h : shows b z)
    (e : read z ≠ read y) : Run fits shows near read a x (k + 1) b z := by
  obtain ⟨n', path, cont, ok, low, high, w⟩ := r
  exact ⟨n', path, cont, ok, low, high, .turn w n (by rwa [high _ (le_self _)]) e⟩

open Classical in
theorem Run.trans (r : Run fits shows near read a x k b y) (r' : Run fits shows near read b y m c z) :
    Run fits shows near read a x (k + m) c z := by
  obtain ⟨i, f, cf, okf, lf, rf, wf⟩ := r
  obtain ⟨n, g, cg, okg, lg, rg, wg⟩ := r'
  have fb : f (mark i) = b := rf _ (le_self _)
  have gb : g zero = b := lg _ (le_self _)
  have back : shift (mark i : T) (-i) = zero := by
    rw [shift_mark, Int.add_right_neg, mark_zero]
  let path : T → J → T := fun t j => if le t (mark i) then f t j else g (shift t (-i)) j
  have early : ∀ t, le t (mark i) → path t = f t := fun t h => funext fun j => if_pos h
  have late : ∀ t, le (mark i) t → path t = g (shift t (-i)) := fun t h => by
    by_cases c : le t (mark i)
    · rw [early t c, antisymm c h, back, fb, gb]
    · exact funext fun j => if_neg c
  have sum : (mark ((i + n : Nat) : Int) : T) = shift (mark n) i := by
    rw [shift_mark]
    congr 1
    omega
  refine ⟨i + n, path, fun j => paste (cf j) ((cg j).comp (continuous_shift _)) ?_, fun t => ?_,
    fun t h => ?_, fun t h => ?_, ?_⟩
  · show f (mark i) j = g (shift (mark i) (-i)) j
    rw [back, fb, gb]
  · rcases total t (mark i) with c | c
    · rw [early t c]
      exact okf t
    · rw [late t c]
      exact okg _
  · rw [early t (le_trans h (by rw [← mark_zero]; exact mark_le (by omega)))]
    exact lf t h
  · have past : le (mark i) t := le_trans (mark_le (by omega)) h
    rw [late t past]
    refine rg _ ?_
    rw [sum] at h
    have := shift_mono (-i) h
    rwa [shift_back] at this
  · have one := wf.congr (path' := path) fun v _ h => (early v h).symm
    have two := wg.later i
    have e : shift (zero : T) i = mark i := rfl
    rw [e, ← sum] at two
    exact one.trans (two.congr fun v h _ => (late v h).symm)

theorem Run.symm (sym : ∀ x y, near x y → near y x) (r : Run fits shows near read a x k b y) :
    Run fits shows near read b y k a x := by
  obtain ⟨n, f, cf, ok, low, high, w⟩ := r
  have e : ∀ t : T, neg (shift t (-n)) = shift (neg t) n := fun t => by rw [neg_shift, Int.neg_neg]
  refine ⟨n, fun t => f (neg (shift t (-n))), fun j => (cf j).comp
    (continuous_neg.comp (continuous_shift _)), fun t => ok _, fun t h => high _ ?_,
    fun t h => low _ ?_, ?_⟩
  · rw [e]
    have := shift_mono n (neg_le h)
    rwa [neg_zero] at this
  · rw [e]
    have := shift_mono n (neg_le h)
    rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this
  · have := (w.back sym).later n
    rw [neg_mark, shift_mark, Int.add_left_neg, mark_zero, neg_zero] at this
    exact this

end run

/-! ### Angles -/

section angles

variable [Continuum T] {s t u p q : T} {w w' n n' m : Int}

/-- The angle `t` is at most `w` units away from the mark `n`. -/
def Within [Line T] (w n : Int) (t : T) : Prop := le (mark (n - w)) t ∧ le t (mark (n + w))

/-- `u` lies between `p` and `q`. -/
def Amid [Line T] (u p q : T) : Prop := (le p u ∧ le u q) ∨ (le q u ∧ le u p)

theorem mark_iff : le (mark m : T) (mark n) ↔ m ≤ n :=
  ⟨fun h => by
    have := whole_mono h
    rwa [whole_mark, whole_mark] at this, mark_le⟩

theorem below_next (t : T) : lt t (mark (whole t + 1)) := fun c => by
  have := whole_mono c
  rw [whole_mark] at this
  omega

theorem within_mark : Within w n (mark m : T) ↔ n - w ≤ m ∧ m ≤ n + w := by
  unfold Within
  rw [mark_iff, mark_iff]

theorem Within.mono (h : Within w n t) (l : w ≤ w') : Within w' n t :=
  ⟨le_trans (mark_le (by omega)) h.1, le_trans h.2 (mark_le (by omega))⟩

/-- Two stretches that share an angle overlap. -/
theorem Within.both (h : Within w n t) (h' : Within w' n' t) : n - w ≤ n' + w' ∧ n' - w' ≤ n + w :=
  ⟨mark_iff.1 (le_trans h.1 h'.2), mark_iff.1 (le_trans h'.1 h.2)⟩

theorem Within.shift (h : Within w n t) (m : Int) : Within w (n + m) (shift t m) := by
  have a := shift_mono m h.1
  have b := shift_mono m h.2
  rw [shift_mark] at a b
  constructor
  · rwa [show n + m - w = n - w + m by omega]
  · rwa [show n + m + w = n + w + m by omega]

theorem Amid.within (h : Amid u p q) (a : Within w n p) (b : Within w n q) : Within w n u := by
  rcases h with ⟨i, j⟩ | ⟨i, j⟩
  · exact ⟨le_trans a.1 i, le_trans j b.2⟩
  · exact ⟨le_trans b.1 i, le_trans j a.2⟩

theorem Amid.left : Amid p p q := (total p q).elim (fun h => .inl ⟨le_self _, h⟩) fun h =>
  .inr ⟨h, le_self _⟩

theorem Amid.right : Amid q p q := (total p q).elim (fun h => .inl ⟨h, le_self _⟩) fun h =>
  .inr ⟨le_self _, h⟩

theorem Amid.eq (h : Amid u p p) : u = p := by
  rcases h with ⟨i, j⟩ | ⟨i, j⟩
  · exact antisymm j i
  · exact antisymm j i

/-- Between `p` and a point `t` between `p` and `q` is also between `p` and `q`. -/
theorem Amid.shrink (h : Amid u p t) (k : Amid t p q) : Amid u p q := by
  rcases h with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases k with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨i, le_trans j b⟩
  · exact .inr ⟨le_trans (le_trans a b) i, le_trans j b⟩
  · exact .inl ⟨le_trans a i, le_trans j (le_trans a b)⟩
  · exact .inr ⟨le_trans a i, j⟩

theorem Amid.swap (h : Amid u p q) : Amid u q p := Or.symm h

/-- Every stretch of length `s` holds a multiple of `s`. -/
theorem multiple {s : Int} (pos : 0 < s) (c : Int) : ∃ v : Int, c ≤ v * s ∧ v * s < c + s := by
  refine ⟨(c + s - 1) / s, ?_, ?_⟩
  · have := Int.lt_ediv_add_one_mul_self (c + s - 1) pos
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · have := Int.ediv_mul_le (c + s - 1) (by omega : s ≠ 0)
    omega

/-- Every angle is shown by some place, if the stretches around the places cover the circle. -/
theorem near_place {s : Int} (pos : 0 < s) (wide : s ≤ 2 * w) (t : T) :
    ∃ v : Int, Within w (v * s) t := by
  obtain ⟨v, a, b⟩ := multiple pos (whole t + 1 - w)
  exact ⟨v, le_trans (mark_le (by omega)) (floor_le t),
    le_trans (le_of_lt (below_next t)) (mark_le (by omega))⟩

/-- If they overlap, some place is still shown when the angle changes a little. -/
theorem firm_place {s : Int} (pos : 0 < s) (wide : s < 2 * w) (t : T) :
    ∃ v : Int, lt (mark (v * s - w)) t ∧ lt t (mark (v * s + w)) := by
  obtain ⟨v, a, b⟩ := multiple pos (whole t + 1 - w)
  refine ⟨v, lt_of_lt_le (fun c => ?_) (floor_le t), lt_of_lt_le (below_next t) (mark_le (by omega))⟩
  have c : le (mark (whole t)) (mark (v * s - w) : T) := c
  have := mark_iff.1 c
  omega

theorem apart {s v v' d : Int} (pos : 0 < s) (h : v * s < v' * s + d * s) : v < v' + d := by
  rw [← Int.add_mul] at h
  exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt pos)

/-- Between two neighboring places a shaft is close to these two places only. -/
theorem station_two {s v g g' : Int} (pos : 0 < s) (small : w < s) (close : g' ≤ g + 1)
    (close' : g ≤ g' + 1) (h : Amid u (mark (g * s)) (mark (g' * s))) (k : Within w (v * s) u) :
    v = g ∨ v = g' := by
  rcases h with ⟨i, j⟩ | ⟨i, j⟩
  · have a := mark_iff.1 (le_trans i k.2)
    have b := mark_iff.1 (le_trans k.1 j)
    have a := apart (d := 1) pos (show g * s < v * s + 1 * s by omega)
    have b := apart (d := 1) pos (show v * s < g' * s + 1 * s by omega)
    omega
  · have a := mark_iff.1 (le_trans i k.2)
    have b := mark_iff.1 (le_trans k.1 j)
    have a := apart (d := 1) pos (show g' * s < v * s + 1 * s by omega)
    have b := apart (d := 1) pos (show v * s < g * s + 1 * s by omega)
    omega

open Classical in
/-- A shaft can turn from any angle straight to any mark. -/
theorem sweep (s : T) (p : Int) : ∃ (n : Nat) (θ : T → T), Continuous θ ∧
    (∀ t, Amid (θ t) s (mark p)) ∧ (∀ t, le t zero → θ t = s) ∧
    ∀ t, le (mark n) t → θ t = mark p := by
  have down : ∀ (s : T) (p : Int), le (mark p) s → ∃ (n : Nat) (θ : T → T), Continuous θ ∧
      (∀ t, le (mark p) (θ t) ∧ le (θ t) s) ∧ (∀ t, le t zero → θ t = s) ∧
      ∀ t, le (mark n) t → θ t = mark p := by
    intro s p h
    have hp := whole_mono h
    rw [whole_mark] at hp
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ whole s + 1 - p)
    have o : le (zero : T) (mark n) := by
      rw [← mark_zero]
      exact mark_le (by omega)
    let clamp : T → T := fun t => if le t zero then zero else if le t (mark n) then t else mark n
    have cc : Continuous clamp :=
      paste (continuous_const _) (paste continuous_id (continuous_const _) rfl) (if_pos o).symm
    have most : ∀ t, le (clamp t) (mark n) := fun t => by
      by_cases a : le t zero
      · rw [show clamp t = zero from if_pos a]
        exact o
      · by_cases b : le t (mark n)
        · rw [show clamp t = t from (if_neg a).trans (if_pos b)]
          exact b
        · rw [show clamp t = mark n from (if_neg a).trans (if_neg b)]
          exact le_self _
    have low : ∀ u : T, le (lower u s) s := fun u => by
      unfold lower
      by_cases c : le u s
      · rw [if_pos c]
        exact c
      · rw [if_neg c]
        exact le_self _
    refine ⟨n, fun t => lower (shift (neg (clamp t)) (whole s + 1)) s, ?_, fun t => ⟨?_, low _⟩,
      fun t a => ?_, fun t a => ?_⟩
    · have c : Continuous fun w => lower w s := paste continuous_id (continuous_const _) rfl
      exact c.comp ((continuous_shift _).comp (continuous_neg.comp cc))
    · have b := shift_mono (whole s + 1) (neg_le (most t))
      rw [neg_mark, shift_mark, show -(n : Int) + (whole s + 1) = p by omega] at b
      show le (mark p) (lower _ s)
      unfold lower
      by_cases c : le (shift (neg (clamp t)) (whole s + 1)) s
      · rw [if_pos c]
        exact b
      · rw [if_neg c]
        exact h
    · show lower (shift (neg (clamp t)) (whole s + 1)) s = s
      rw [show clamp t = zero from if_pos a, neg_zero]
      exact if_neg (below_next s)
    · have b : ¬ le t zero := fun c => by
        have c : le (mark n) (mark 0 : T) := by
          rw [mark_zero]
          exact le_trans a c
        have := mark_iff.1 c
        omega
      have e : clamp t = mark n := by
        by_cases c : le t (mark n)
        · rw [show clamp t = t from (if_neg b).trans (if_pos c)]
          exact antisymm c a
        · exact (if_neg b).trans (if_neg c)
      show lower (shift (neg (clamp t)) (whole s + 1)) s = mark p
      rw [e, neg_mark, shift_mark, show -(n : Int) + (whole s + 1) = p by omega]
      exact if_pos h
  rcases total (mark p) s with h | h
  · obtain ⟨n, θ, a, b, c, d⟩ := down s p h
    exact ⟨n, θ, a, fun t => .inr (b t), c, d⟩
  · have h' := neg_le h
    rw [neg_mark] at h'
    obtain ⟨n, θ, a, b, c, d⟩ := down (neg s) (-p) h'
    refine ⟨n, fun t => neg (θ t), continuous_neg.comp a, fun t => .inl ⟨?_, ?_⟩, fun t i => ?_,
      fun t i => ?_⟩
    · have := neg_le (b t).2
      rwa [neg_neg] at this
    · have := neg_le (b t).1
      rwa [neg_mark, Int.neg_neg] at this
    · dsimp only
      rw [c t i, neg_neg]
    · dsimp only
      rw [d t i, neg_mark, Int.neg_neg]

end angles

/-! ### Turning one shaft after another -/

section carry

variable {fits : (J → T) → Prop} {shows : (J → T) → X → Prop} {near : X → X → Prop}
  {read : X → P} {x : X}

open Classical in
/-- The pose `c` with the shaft `j` turned to `u`. -/
noncomputable def put (c : J → T) (j : J) (u : T) : J → T := fun i => if i = j then u else c i

theorem put_same (c : J → T) (j : J) (u : T) : put c j u j = u := if_pos rfl

theorem put_other (c : J → T) {i j : J} (u : T) (h : i ≠ j) : put c j u i = c i := if_neg h

theorem put_self (c : J → T) (j : J) : put c j (c j) = c := funext fun i => by
  by_cases h : i = j
  · subst h
    exact put_same _ _ _
  · exact put_other _ _ h

variable [Continuum T]

/-- One shaft turns and the others rest. -/
theorem one_turn {c : J → T} {j : J} {p : Int}
    (ok : ∀ u, Amid u (c j) (mark p) → fits (put c j u) ∧ shows (put c j u) x) :
    Run fits shows near read c x 0 (put c j (mark p)) x := by
  obtain ⟨n, θ, cont, mid, low, high⟩ := sweep (c j) p
  have o : le (zero : T) (mark n) := by
    rw [← mark_zero]
    exact mark_le (by omega)
  refine ⟨n, fun t => put c j (θ t), fun i => ?_, fun t => (ok _ (mid t)).1, fun t h => ?_,
    fun t h => ?_, .wait (.start (ok _ (mid _)).2) o fun v _ _ => (ok _ (mid v)).2⟩
  · by_cases h : i = j
    · subst h
      simp only [put_same]
      exact cont
    · simp only [put_other _ _ h]
      exact continuous_const _
  · dsimp only
    rw [low t h, put_self]
  · dsimp only
    rw [high t h]

theorem Run.finish {a b : J → T} {y : X} {k : Nat} (r : Run fits shows near read a x k b y) :
    fits b ∧ shows b y := by
  obtain ⟨n, path, _, ok, _, high, w⟩ := r
  have := w.ends
  rw [high _ (le_self _)] at this
  exact ⟨high _ (le_self _) ▸ ok _, this⟩

open Classical in
/-- All shafts turn to their marks, one after the other. -/
theorem carry {js : List J} (all : ∀ j, j ∈ js) {c : J → T} {p : J → Int} (fc : fits c)
    (sc : shows c x)
    (step : ∀ d j u, fits d → shows d x → (∀ i, d i = c i ∨ d i = mark (p i)) → d j = c j →
      Amid u (c j) (mark (p j)) → fits (put d j u) ∧ shows (put d j u) x) :
    Run fits shows near read c x 0 (fun j => mark (p j)) x := by
  let mix : List J → J → T := fun l j => if j ∈ l then mark (p j) else c j
  have go : ∀ l, Run fits shows near read c x 0 (mix l) x := by
    intro l
    induction l with
    | nil =>
      have e : mix [] = c := funext fun j => if_neg (List.not_mem_nil _)
      rw [e]
      exact .rest fc sc
    | cons j l ih =>
      by_cases h : j ∈ l
      · have e : mix (j :: l) = mix l := funext fun i => by
          by_cases hi : i ∈ l
          · exact (if_pos (List.mem_cons_of_mem _ hi)).trans (if_pos hi).symm
          · refine (if_neg fun c => ?_).trans (if_neg hi).symm
            rcases List.mem_cons.1 c with rfl | c
            · exact hi h
            · exact hi c
        rw [e]
        exact ih
      · have e : mix (j :: l) = put (mix l) j (mark (p j)) := funext fun i => by
          by_cases hi : i = j
          · subst hi
            rw [put_same]
            exact if_pos (List.mem_cons_self _ _)
          · rw [put_other _ _ hi]
            by_cases hl : i ∈ l
            · exact (if_pos (List.mem_cons_of_mem _ hl)).trans (if_pos hl).symm
            · exact (if_neg fun c => (List.mem_cons.1 c).elim hi hl).trans (if_neg hl).symm
        have at_j : mix l j = c j := if_neg h
        rw [e]
        refine ih.trans (one_turn fun u hu => ?_)
        rw [at_j] at hu
        exact step _ j u ih.finish.1 ih.finish.2 (fun i => by
          by_cases hi : i ∈ l
          · exact .inr (if_pos hi)
          · exact .inl (if_neg hi)) at_j hu
  have e : mix js = fun j => mark (p j) := funext fun j => if_pos (all j)
  rw [← e]
  exact go js

end carry

/-! ### The box: one shaft for every switch and one for every rule -/

/-- The plan of a box. `I` are the switches and `R` the rules. Angles are counted in units, and a
whole turn has `turn` units. Switch shaft `i` has `places i` places around the circle, `space i`
units apart. The setting of a switch is a value in `V`, and `name i v` is the value at place `v`.
Places are counted on after a whole turn, and then the values come back. A rule is a list of wishes.
A wish names a switch and the values that it allows. A rule shaft has three places, `third` units
apart, one for every wish. -/
structure Box (I R V : Type) where
  turn : Int
  places : I → Int
  space : I → Int
  third : Int
  space_pos : ∀ i, 0 < space i
  third_pos : 0 < third
  round : ∀ i, places i * space i = turn
  thirds : 3 * third = turn
  name : I → Int → V
  name_same : ∀ i v w, name i v = name i w ↔ ∃ m : Int, w = v + places i * m
  rule : R → List (I × (V → Prop))
  filled : ∀ r, rule r ≠ []
  short : ∀ r, (rule r).length ≤ 3
  single : ∀ r l l', l ∈ rule r → l' ∈ rule r → l.1 = l'.1 → l = l'

/-- The wish at place `κ` of a rule shaft. A rule with one or two wishes repeats them. -/
def wish (c : List (I × (V → Prop))) (κ : Int) : Option (I × (V → Prop)) :=
  c.get? ((κ % 3).toNat % c.length)

/-- A setting is legal when every rule has a wish that is met. -/
def Box.Legal (B : Box I R V) (x : I → V) : Prop := ∀ r, ∃ l, l ∈ B.rule r ∧ l.2 (x l.1)

/-- One move. One switch goes to a neighboring place with another value. -/
def Box.Near (B : Box I R V) (x y : I → V) : Prop :=
  ∃ i v, x i = B.name i v ∧ (y i = B.name i (v + 1) ∨ y i = B.name i (v - 1)) ∧ y i ≠ x i ∧
    ∀ j, j ≠ i → y j = x j

/-- A play of the puzzle from the setting `x`. The number counts the changes of the picture. -/
inductive Box.Walk (B : Box I R V) (read : (I → V) → P) (x : I → V) : Nat → (I → V) → Prop
  | stay : B.Legal x → B.Walk read x 0 x
  | still {k y z} : B.Walk read x k y → B.Near y z → B.Legal z → read z = read y →
      B.Walk read x k z
  | turn {k y z} : B.Walk read x k y → B.Near y z → B.Legal z → read z ≠ read y →
      B.Walk read x (k + 1) z

/-- How far a shaft may be from a place that it shows. `rule_in` and `switch_in` are the widths
that the fans are sure to cover. `rule_out` and `switch_out` are wider. Farther away than this, a
fan is sure to be clear, in spite of its thickness and of all errors. -/
structure Widths (B : Box I R V) where
  rule_in : Int
  rule_out : Int
  switch_in : I → Int
  switch_out : I → Int
  rule_cover : B.third ≤ 2 * rule_in
  rule_grow : rule_in ≤ rule_out
  rule_clear : rule_out < B.third
  switch_cover : ∀ i, B.space i < 2 * switch_in i
  switch_grow : ∀ i, switch_in i ≤ switch_out i
  switch_clear : ∀ i, switch_out i < B.space i

/-- Rule shaft `r`, turned to `φ`, is at most `w` units away from a wish about switch `i`. With the
width of the fan as `w` this says that its fan at the crossing with shaft `i` stands on the
crossing line. -/
def Box.Asks [Line T] (B : Box I R V) (w : Int) (i : I) (r : R) (φ : T) : Prop :=
  ∃ κ l, wish (B.rule r) κ = some l ∧ l.1 = i ∧ Within w (κ * B.third) φ

/-- Switch shaft `i`, turned to `θ`, is at most `w` units away from a place that the wish of rule
`r` about it does not allow. With the width of the fan as `w` this says that its fan at the
crossing with shaft `r` stands on the crossing line. -/
def Box.Spoils [Line T] (B : Box I R V) (w : Int) (i : I) (r : R) (θ : T) : Prop :=
  ∃ v l, l ∈ B.rule r ∧ l.1 = i ∧ ¬ l.2 (B.name i v) ∧ Within w (v * B.space i) θ

/-- The setting `x` is shown by a pose. Every switch shaft is close to a place with this value. In
the border between two places a shaft shows both. -/
def Shows [Line T] (B : Box I R V) (W : Widths B) (a : I ⊕ R → T) (x : I → V) : Prop :=
  ∀ i, ∃ v, Within (W.switch_in i) (v * B.space i) (a (.inl i)) ∧ B.name i v = x i

/-- What we ask of the contact of the two parts at every crossing. `meet i r θ φ` says that they
overlap when shaft `i` is turned to `θ` and shaft `r` to `φ`. If both fans stand on the crossing
line, they overlap. If they overlap, both stand on the line up to the wider width. When a shaft
turns straight to a place that it shows, its fans get no closer to the line, and no contact begins.
Whole turns change nothing. -/
structure Contacts (B : Box I R V) (W : Widths B) (T : Type) [Line T] where
  meet : I → R → T → T → Prop
  inner : ∀ {i r θ φ}, B.Spoils (W.switch_in i) i r θ → B.Asks W.rule_in i r φ → meet i r θ φ
  outer : ∀ {i r θ φ}, meet i r θ φ → B.Spoils (W.switch_out i) i r θ ∧ B.Asks W.rule_out i r φ
  ease_switch : ∀ {i r θ θ' φ v}, Within (W.switch_in i) (v * B.space i) θ →
    Amid θ' θ (mark (v * B.space i)) → meet i r θ' φ → meet i r θ φ
  ease_rule : ∀ {i r θ φ φ' κ}, Within W.rule_in (κ * B.third) φ →
    Amid φ' φ (mark (κ * B.third)) → meet i r θ φ' → meet i r θ φ
  whole : ∀ {i r θ φ} (m n : Int), meet i r (shift θ (B.turn * m)) (shift φ (B.turn * n)) →
    meet i r θ φ

/-- A pose fits when nothing overlaps at any crossing. -/
def Contacts.Fits [Line T] {B : Box I R V} {W : Widths B} (C : Contacts B W T)
    (a : I ⊕ R → T) : Prop := ∀ i r, ¬ C.meet i r (a (.inl i)) (a (.inr r))

/-- All shafts stand exactly at a place. -/
def rest [Line T] (B : Box I R V) (g : I → Int) (κ : R → Int) (j : I ⊕ R) : T :=
  mark (match j with | .inl i => g i * B.space i | .inr r => κ r * B.third)

/-- Every rule shaft stands at a wish that is met. -/
def Good (B : Box I R V) (g : I → Int) (κ : R → Int) : Prop :=
  ∀ r, ∃ l, wish (B.rule r) (κ r) = some l ∧ l.2 (B.name l.1 (g l.1))

/-- The observer changes one switch at a time. -/
def Single (x y : I → V) : Prop := ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

theorem single_symm (x y : I → V) (h : Single x y) : Single y x :=
  let ⟨i, a, b⟩ := h
  ⟨i, fun e => a e.symm, fun j hj => (b j hj).symm⟩

/-! ### Wishes -/

theorem wish_mem {c : List (I × (V → Prop))} {κ : Int} {l : I × (V → Prop)}
    (h : wish c κ = some l) : l ∈ c := List.get?_mem h

theorem wish_some {c : List (I × (V → Prop))} (ne : c ≠ []) (κ : Int) : ∃ l, wish c κ = some l :=
  ⟨_, List.get?_eq_get (Nat.mod_lt _ (List.length_pos.2 ne))⟩

theorem wish_all {c : List (I × (V → Prop))} (small : c.length ≤ 3) {l : I × (V → Prop)}
    (h : l ∈ c) : ∃ κ, wish c κ = some l := by
  obtain ⟨n, hn⟩ := List.mem_iff_get?.1 h
  obtain ⟨lt, _⟩ := List.get?_eq_some.1 hn
  have below : n < 3 := Nat.lt_of_lt_of_le lt small
  refine ⟨(n : Int), ?_⟩
  unfold wish
  rwa [show ((n : Int) % 3).toNat % c.length = n by
    rw [show (n : Int) % 3 = n by omega, Int.toNat_ofNat]
    exact Nat.mod_eq_of_lt lt]

theorem wish_same {c : List (I × (V → Prop))} {κ κ' : Int} (h : κ % 3 = κ' % 3) :
    wish c κ = wish c κ' := by
  unfold wish
  rw [h]

section box

variable [Continuum T] {B : Box I R V} {W : Widths B} {C : Contacts B W T} {read : (I → V) → P}

/-! ### Every setting that a pose shows is legal -/

/-- **Every setting shown by a pose that fits is legal.** This only uses that two fans on the
crossing line overlap. -/
theorem shown_legal {a : I ⊕ R → T}
    (core : ∀ i r, ¬ (B.Spoils (W.switch_in i) i r (a (.inl i)) ∧ B.Asks W.rule_in i r (a (.inr r))))
    {x : I → V} (h : Shows B W a x) : B.Legal x := by
  intro r
  obtain ⟨κ, hκ⟩ := near_place B.third_pos W.rule_cover (a (.inr r))
  obtain ⟨l, hl⟩ := wish_some (B.filled r) κ
  refine ⟨l, wish_mem hl, Classical.byContradiction fun no => ?_⟩
  obtain ⟨v, hv, e⟩ := h l.1
  exact core l.1 r ⟨⟨v, l, wish_mem hl, rfl, by rwa [e], hv⟩, ⟨κ, l, hl, rfl, hκ⟩⟩

/-- Two values shown at the same time are neighbors. -/
theorem shown_near {a : I ⊕ R → T} {x y : I → V} (h : Shows B W a x) (h' : Shows B W a y)
    (one : Single x y) : B.Near x y := by
  obtain ⟨i, ne, same⟩ := one
  obtain ⟨v, hv, ev⟩ := h i
  obtain ⟨w, hw, ew⟩ := h' i
  have ⟨p, q⟩ := hv.both hw
  have g := W.switch_grow i
  have s := W.switch_clear i
  have p := apart (d := 2) (B.space_pos i) (show v * B.space i < w * B.space i + 2 * B.space i by omega)
  have q := apart (d := 2) (B.space_pos i) (show w * B.space i < v * B.space i + 2 * B.space i by omega)
  have d : w ≠ v := fun e => ne (by rw [← ew, ← ev, e])
  refine ⟨i, v, ev.symm, ?_, ne, same⟩
  rw [← ew]
  rcases (by omega : w = v + 1 ∨ w = v - 1) with e | e
  · exact .inl (by rw [e])
  · exact .inr (by rw [e])

/-- **The record of every observer is a play.** All shafts may turn at once, at any speeds, and
what fits may change with time. It is enough that two fans on the crossing line always overlap. -/
theorem watch_walk {path : T → I ⊕ R → T} {s e : T} {x y : I → V} {k : Nat}
    (core : ∀ t i r, ¬ (B.Spoils (W.switch_in i) i r (path t (.inl i)) ∧
      B.Asks W.rule_in i r (path t (.inr r))))
    (w : Watch (Shows B W) Single read path s x k e y) : B.Walk read x k y := by
  induction w with
  | start h => exact .stay (shown_legal (core _) h)
  | wait _ _ _ ih => exact ih
  | still w n h e ih => exact .still ih (shown_near w.ends h n) (shown_legal (core _) h) e
  | turn w n h e ih => exact .turn ih (shown_near w.ends h n) (shown_legal (core _) h) e

/-! ### Every play is a motion -/

/-- A pose fits when every wish near a rule shaft allows every value near its switch shaft. -/
theorem fits_of {a : I ⊕ R → T}
    (ok : ∀ r κ l v, wish (B.rule r) κ = some l → Within W.rule_out (κ * B.third) (a (.inr r)) →
      Within (W.switch_out l.1) (v * B.space l.1) (a (.inl l.1)) → l.2 (B.name l.1 v)) :
    C.Fits a := by
  intro i r m
  obtain ⟨⟨v, l', hl', e', no, hv⟩, ⟨κ, l, hl, rfl, hκ⟩⟩ := C.outer m
  obtain rfl := B.single r l' l hl' (wish_mem hl) e'
  exact no (ok r κ l' v hl hκ hv)

/-- Every shaft is between two places that are equal or neighbors, and every wish at these places
allows all these values. Then the pose fits. -/
theorem amid_fits {g g' : I → Int} {κ κ' : R → Int} {a : I ⊕ R → T}
    (cg : ∀ i, g' i ≤ g i + 1 ∧ g i ≤ g' i + 1) (cκ : ∀ r, κ' r ≤ κ r + 1 ∧ κ r ≤ κ' r + 1)
    (one : Good B g κ) (two : Good B g' κ) (three : Good B g κ') (four : Good B g' κ')
    (mid : ∀ j, Amid (a j) (rest B g κ j) (rest B g' κ' j)) : C.Fits a := by
  refine fits_of fun r μ l v hl hμ hv => ?_
  have hμ := station_two B.third_pos W.rule_clear (cκ r).1 (cκ r).2 (mid (.inr r)) hμ
  have hv := station_two (B.space_pos l.1) (W.switch_clear l.1) (cg l.1).1 (cg l.1).2
    (mid (.inl l.1)) hv
  have pick : ∀ {h : I → Int} {ν : R → Int}, Good B h ν → μ = ν r → l.2 (B.name l.1 (h l.1)) := by
    intro h ν good e
    obtain ⟨l', hl', ok⟩ := good r
    rw [← e, hl] at hl'
    cases hl'
    exact ok
  rcases hμ with e | e <;> rcases hv with rfl | rfl
  · exact pick one e
  · exact pick two e
  · exact pick three e
  · exact pick four e

theorem switch_pos (W : Widths B) (i : I) : 0 < W.switch_in i := by
  have := W.switch_cover i
  have := B.space_pos i
  omega

theorem shows_rest {g : I → Int} {κ : R → Int} {x : I → V} (e : ∀ i, B.name i (g i) = x i) :
    Shows B W (rest B g κ : I ⊕ R → T) x := fun i =>
  ⟨g i, within_mark.2 (by have := switch_pos W i; dsimp only; omega), e i⟩

theorem rest_fits {g : I → Int} {κ : R → Int} (good : Good B g κ) :
    C.Fits (rest B g κ : I ⊕ R → T) :=
  amid_fits (fun _ => by omega) (fun _ => by omega) good good good good fun _ => .left

/-- Every pose that fits can be turned to the places that it shows, without a change of the
record. -/
theorem settle_to {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) {a : I ⊕ R → T} (fa : C.Fits a)
    {g : I → Int} {κ : R → Int} {x : I → V}
    (hg : ∀ i, Within (W.switch_in i) (g i * B.space i) (a (.inl i))) (eg : ∀ i, B.name i (g i) = x i)
    (hκ : ∀ r, Within W.rule_in (κ r * B.third) (a (.inr r))) :
    Run C.Fits (Shows B W) Single read a x 0 (rest B g κ) x := by
  refine carry (js := js) all fa (fun i => ⟨g i, hg i, eg i⟩) fun d j u fd sd _ at_j hu => ?_
  cases j with
  | inl i =>
    have side : ∀ r, put d (.inl i) u (.inr r) = d (.inr r) := fun r => put_other _ _ (by simp)
    constructor
    · intro i' r m
      rw [side] at m
      by_cases e : i' = i
      · subst e
        rw [put_same] at m
        have := C.ease_switch (hg i') hu m
        rw [← at_j] at this
        exact fd i' r this
      · rw [put_other _ _ (by simpa using e)] at m
        exact fd i' r m
    · intro i'
      by_cases e : i' = i
      · subst e
        rw [put_same]
        have := switch_pos W i'
        exact ⟨g i', hu.within (hg i') (within_mark.2 (by dsimp only; omega)), eg i'⟩
      · rw [put_other _ _ (by simpa using e)]
        exact sd i'
  | inr r =>
    have side : ∀ i, put d (.inr r) u (.inl i) = d (.inl i) := fun i => put_other _ _ (by simp)
    constructor
    · intro i r' m
      rw [side] at m
      by_cases e : r' = r
      · subst e
        rw [put_same] at m
        have := C.ease_rule (hκ r') hu m
        rw [← at_j] at this
        exact fd i r' this
      · rw [put_other _ _ (by simpa using e)] at m
        exact fd i r' m
    · intro i
      rw [side]
      exact sd i

theorem settle {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) {a : I ⊕ R → T} (fa : C.Fits a)
    {x : I → V} (sa : Shows B W a x) : ∃ g κ,
      (∀ i, Within (W.switch_in i) (g i * B.space i) (a (.inl i))) ∧ (∀ i, B.name i (g i) = x i) ∧
      (∀ r, Within W.rule_in (κ r * B.third) (a (.inr r))) ∧ Good B g κ ∧
      Run C.Fits (Shows B W) Single read a x 0 (rest B g κ) x := by
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice sa
  obtain ⟨κ, hκ⟩ := Classical.axiomOfChoice fun r =>
    near_place B.third_pos W.rule_cover (a (.inr r))
  refine ⟨g, κ, fun i => (hg i).1, fun i => (hg i).2, hκ, fun r => ?_,
    settle_to all fa (fun i => (hg i).1) (fun i => (hg i).2) hκ⟩
  obtain ⟨l, hl⟩ := wish_some (B.filled r) (κ r)
  exact ⟨l, hl, Classical.byContradiction fun no => fa l.1 r
    (C.inner ⟨g l.1, l, wish_mem hl, rfl, no, (hg l.1).1⟩ ⟨κ r, l, hl, rfl, hκ r⟩)⟩

/-- **Rule shafts can turn from any met wishes straight to any other met wishes**, because three
arcs of a circle touch each other in all pairs. -/
theorem rule_turns {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) {g : I → Int} {κ κt : R → Int}
    {x : I → V} (eg : ∀ i, B.name i (g i) = x i) (good : Good B g κ) (goal : Good B g κt) :
    ∃ κ', (∀ r, ∃ m : Int, κ' r = κt r + 3 * m) ∧ Good B g κ' ∧
      Run C.Fits (Shows B W) Single read (rest B g κ : I ⊕ R → T) x 0 (rest B g κ') x := by
  let κ' : R → Int := fun r => κ r + ((κt r - κ r + 1) % 3 - 1)
  have back : ∀ r, ∃ m : Int, κ' r = κt r + 3 * m := fun r =>
    ⟨-((κt r - κ r + 1) / 3), by show κ r + ((κt r - κ r + 1) % 3 - 1) = _; omega⟩
  have good' : Good B g κ' := fun r => by
    obtain ⟨m, e⟩ := back r
    rw [show wish (B.rule r) (κ' r) = wish (B.rule r) (κt r) from wish_same (by omega)]
    exact goal r
  refine ⟨κ', back, good', carry (js := js) all (rest_fits good) (shows_rest eg)
    fun d j u _ _ mix _ hu => ?_⟩
  have mid : ∀ i, Amid (put d j u i) (rest B g κ i : T) (rest B g κ' i) := fun i => by
    by_cases e : i = j
    · subst e
      rw [put_same]
      exact hu
    · rw [put_other _ _ e]
      rcases mix i with h | h <;> rw [h]
      · exact .left
      · exact .right
  refine ⟨amid_fits (fun _ => by omega) (fun r => ?_) good good good' good' mid, fun i => ?_⟩
  · show κ r + _ ≤ _ ∧ _ ≤ κ r + _ + 1
    omega
  · have : put d j u (.inl i) = mark (g i * B.space i) := (mid (.inl i)).eq
    rw [this]
    exact shows_rest (κ := κ) eg i

open Classical in
/-- **One switch shaft turns to the next place**, while every rule shaft stands at a wish that is
met before and after. -/
theorem switch_turn {g : I → Int} {κ : R → Int} {x y : I → V} {i : I} {e : Int}
    (unit : e = 1 ∨ e = -1) (eg : ∀ j, B.name j (g j) = x j)
    (eg' : ∀ j, B.name j (if j = i then g i + e else g j) = y j) (one : Single x y)
    (good : Good B g κ) (good' : Good B (fun j => if j = i then g i + e else g j) κ) :
    ∃ k, (read y = read x → k = 0) ∧ (read y ≠ read x → k = 1) ∧
      Run C.Fits (Shows B W) Single read (rest B g κ : I ⊕ R → T) x k
        (rest B (fun j => if j = i then g i + e else g j) κ) y := by
  generalize hg' : (fun j => if j = i then g i + e else g j) = g' at good' ⊢
  have gi : g' i = g i + e := by rw [← hg']; exact if_pos rfl
  have gj : ∀ j, j ≠ i → g' j = g j := fun j h => by rw [← hg']; exact if_neg h
  replace eg' : ∀ j, B.name j (g' j) = y j := fun j => by rw [← eg' j, ← hg']
  have w0 := switch_pos W i
  have w1 := W.switch_cover i
  have w2 := W.switch_grow i
  have w3 := W.switch_clear i
  let m := g i * B.space i + e * W.switch_in i
  have step : g' i * B.space i = g i * B.space i + e * B.space i := by rw [gi, Int.add_mul]
  have between : Amid (mark m : T) (mark (g i * B.space i)) (mark (g' i * B.space i)) := by
    rw [step]
    rcases unit with rfl | rfl
    · exact .inl ⟨mark_le (by omega), mark_le (by omega)⟩
    · exact .inr ⟨mark_le (by omega), mark_le (by omega)⟩
  have near_old : Within (W.switch_in i) (g i * B.space i) (mark m : T) := within_mark.2 (by
    rcases unit with rfl | rfl <;> omega)
  have near_new : Within (W.switch_in i) (g' i * B.space i) (mark m : T) := within_mark.2 (by
    rw [step]
    rcases unit with rfl | rfl <;> omega)
  have fits : ∀ u : T, Amid u (mark (g i * B.space i)) (mark (g' i * B.space i)) →
      C.Fits (put (rest B g κ) (.inl i) u) := by
    intro u hu
    refine amid_fits (g := g) (g' := g') (fun j => ?_) (fun _ => by omega) good good' good good'
      fun j => ?_
    · by_cases h : j = i
      · subst h
        omega
      · rw [gj j h]
        omega
    · by_cases h : j = .inl i
      · subst h
        rw [put_same]
        exact hu
      · rw [put_other _ _ h]
        cases j with
        | inl j =>
          show Amid (mark (g j * _)) (mark (g j * _)) (mark (g' j * _))
          exact .left
        | inr r => exact .left
  have shows_old : ∀ u : T, Amid u (mark (g i * B.space i)) (mark m) →
      Shows B W (put (rest B g κ) (.inl i) u) x := by
    intro u hu j
    by_cases h : j = i
    · subst h
      rw [put_same]
      exact ⟨g j, hu.within (within_mark.2 ⟨by omega, by omega⟩) near_old, eg j⟩
    · rw [put_other _ _ (by simpa using h)]
      exact shows_rest eg j
  have shows_new : ∀ u : T, Amid u (mark m) (mark (g' i * B.space i)) →
      Shows B W (put (rest B g κ) (.inl i) u) y := by
    intro u hu j
    by_cases h : j = i
    · subst h
      rw [put_same]
      exact ⟨g' j, hu.within near_new (within_mark.2 (by omega)), eg' j⟩
    · rw [put_other _ _ (by simpa using h)]
      have := shows_rest (T := T) (W := W) (κ := κ) eg' j
      have e : (rest B g' κ (.inl j) : T) = rest B g κ (.inl j) := by
        show mark (g' j * _) = mark (g j * _)
        rw [gj j h]
      rwa [e] at this
  have first : Run C.Fits (Shows B W) Single read (rest B g κ : I ⊕ R → T) x 0
      (put (rest B g κ) (.inl i) (mark m)) x :=
    one_turn fun u hu => ⟨fits u (hu.shrink between), shows_old u hu⟩
  have last : Run C.Fits (Shows B W) Single read (put (rest B g κ : I ⊕ R → T) (.inl i) (mark m)) y 0
      (rest B g' κ) y := by
    have twice : ∀ u : T, put (put (rest B g κ) (.inl i) (mark m)) (.inl i) u =
        put (rest B g κ) (.inl i) u := fun u => funext fun j => by
      by_cases h : j = .inl i
      · subst h
        rw [put_same, put_same]
      · rw [put_other _ _ h, put_other _ _ h, put_other _ _ h]
    have final : put (rest B g κ) (.inl i) (mark (g' i * B.space i)) = (rest B g' κ : I ⊕ R → T) :=
      funext fun j => by
        by_cases h : j = .inl i
        · subst h
          rw [put_same]
          rfl
        · rw [put_other _ _ h]
          cases j with
          | inl j =>
            show mark (g j * _) = mark (g' j * _)
            rw [gj j (by simpa using h)]
          | inr r => rfl
    have := one_turn (fits := C.Fits) (shows := Shows B W) (near := Single) (read := read) (x := y)
      (c := put (rest B g κ : I ⊕ R → T) (.inl i) (mark m)) (j := .inl i) (p := g' i * B.space i)
      fun u hu => by
        rw [put_same] at hu
        rw [twice]
        exact ⟨fits u (hu.swap.shrink between.swap).swap, shows_new u hu⟩
    rwa [twice, final] at this
  by_cases h : read y = read x
  · refine ⟨0, fun _ => rfl, fun c => absurd h c, ?_⟩
    exact (first.still one (shows_new _ .left) h).trans last
  · refine ⟨1, fun c => absurd c h, fun _ => rfl, ?_⟩
    exact (first.turn one (shows_new _ .left) h).trans last

/-- **One wish of every rule is met before and after a move.** -/
theorem shared_wish {x y : I → V} (lx : B.Legal x) (ly : B.Legal y) (one : Single x y) (r : R) :
    ∃ κ l, wish (B.rule r) κ = some l ∧ l.2 (x l.1) ∧ l.2 (y l.1) := by
  obtain ⟨i, _, same⟩ := one
  suffices ∃ l, l ∈ B.rule r ∧ l.2 (x l.1) ∧ l.2 (y l.1) by
    obtain ⟨l, hl, a, b⟩ := this
    obtain ⟨κ, hκ⟩ := wish_all (B.short r) hl
    exact ⟨κ, l, hκ, a, b⟩
  obtain ⟨l, hl, ok⟩ := lx r
  obtain ⟨l', hl', ok'⟩ := ly r
  by_cases a : l.1 = i
  · by_cases b : l'.1 = i
    · obtain rfl := B.single r l l' hl hl' (a.trans b.symm)
      exact ⟨l, hl, ok, ok'⟩
    · exact ⟨l', hl', by rwa [← same _ b], ok'⟩
  · exact ⟨l, hl, ok, by rwa [same _ a]⟩

open Classical in
/-- **Every play is a motion** from rest to rest with the same number of changes. -/
theorem walk_run {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) {g : I → Int} {κ : R → Int} {x y : I → V}
    {k : Nat} (eg : ∀ i, B.name i (g i) = x i) (good : Good B g κ) (w : B.Walk read x k y) :
    ∃ g' κ', (∀ i, B.name i (g' i) = y i) ∧ Good B g' κ' ∧
      Run C.Fits (Shows B W) Single read (rest B g κ : I ⊕ R → T) x k (rest B g' κ') y := by
  have step : ∀ {g : I → Int} {κ : R → Int} {y z : I → V}, (∀ i, B.name i (g i) = y i) →
      Good B g κ → B.Near y z → B.Legal z → ∃ k, (read z = read y → k = 0) ∧
        (read z ≠ read y → k = 1) ∧ ∃ g' κ', (∀ i, B.name i (g' i) = z i) ∧ Good B g' κ' ∧
        Run C.Fits (Shows B W) Single read (rest B g κ : I ⊕ R → T) y k (rest B g' κ') z := by
    intro g κ y z eg good near lz
    obtain ⟨i, v, ev, next, ne, same⟩ := near
    have one : Single y z := ⟨i, ne, same⟩
    have ly : B.Legal y := fun r => by
      obtain ⟨l, hl, ok⟩ := good r
      exact ⟨l, wish_mem hl, by rwa [eg] at ok⟩
    obtain ⟨κt, ht⟩ := Classical.axiomOfChoice fun r => shared_wish ly lz one r
    have goal : Good B g κt := fun r => by
      obtain ⟨l, hl, a, _⟩ := ht r
      exact ⟨l, hl, by rwa [eg]⟩
    obtain ⟨κ', back, good', run⟩ := rule_turns (W := W) (C := C) (read := read) all eg good goal
    obtain ⟨e, unit, ez⟩ : ∃ e : Int, (e = 1 ∨ e = -1) ∧ z i = B.name i (v + e) := by
      rcases next with h | h
      · exact ⟨1, .inl rfl, h⟩
      · exact ⟨-1, .inr rfl, h⟩
    obtain ⟨m, em⟩ := (B.name_same i v (g i)).1 (ev.symm.trans (eg i).symm)
    have eg' : ∀ j, B.name j (if j = i then g i + e else g j) = z j := fun j => by
      by_cases h : j = i
      · subst h
        rw [if_pos rfl, ez]
        exact ((B.name_same j _ _).2 ⟨m, by rw [em]; omega⟩).symm
      · rw [if_neg h, eg, same j h]
    have good'' : Good B (fun j => if j = i then g i + e else g j) κ' := fun r => by
      obtain ⟨l, hl, _, b⟩ := ht r
      obtain ⟨n, en⟩ := back r
      exact ⟨l, by rw [wish_same (show κ' r % 3 = κt r % 3 by omega), hl], by
        dsimp only
        rwa [eg']⟩
    obtain ⟨k, a, b, run'⟩ := switch_turn (W := W) (C := C) (read := read) unit eg eg' one good' good''
    exact ⟨k, a, b, _, κ', eg', good'', by
      have := run.trans run'
      rwa [Nat.zero_add] at this⟩
  induction w with
  | stay _ => exact ⟨g, κ, eg, good, .rest (rest_fits good) (shows_rest eg)⟩
  | still _ near legal e ih =>
    obtain ⟨g', κ', eg', good', run⟩ := ih
    obtain ⟨k', zero, _, g'', κ'', eg'', good'', run'⟩ := step eg' good' near legal
    obtain rfl := zero e
    exact ⟨g'', κ'', eg'', good'', run.trans run'⟩
  | turn _ near legal e ih =>
    obtain ⟨g', κ', eg', good', run⟩ := ih
    obtain ⟨k', _, one, g'', κ'', eg'', good'', run'⟩ := step eg' good' near legal
    obtain rfl := one e
    exact ⟨g'', κ'', eg'', good'', run.trans run'⟩

/-- **The box plays exactly the rules.** Take any two poses that fit and settings `x` and `y` that
they show. There is a continuous motion of all shafts with exactly `k` changes of the picture
exactly when the puzzle has a play with exactly `k` changes. -/
theorem motion_iff_walk {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) (C : Contacts B W T)
    {a b : I ⊕ R → T} {x y : I → V} {k : Nat} (fa : C.Fits a) (sa : Shows B W a x) (fb : C.Fits b)
    (sb : Shows B W b y) :
    Motion B.turn (fun _ => C.Fits) (Shows B W) Single read a x k b y ↔ B.Walk read x k y := by
  constructor
  · rintro ⟨path, s, e, _, ok, _, _, w⟩
    exact watch_walk (fun t i r h => ok t i r (C.inner h.1 h.2)) w
  · intro w
    obtain ⟨g, κ, _, eg, _, good, start⟩ := settle (read := read) all fa sa
    obtain ⟨g', κ', eg', good', play⟩ := walk_run (W := W) (C := C) all eg good w
    obtain ⟨gb, κb, hg, egb, hκ, goodb, _⟩ := settle (read := read) all fb sb
    have goal : Good B g' κb := fun r => by
      obtain ⟨l, hl, ok⟩ := goodb r
      exact ⟨l, hl, by rwa [eg', ← egb]⟩
    obtain ⟨κ'', back, _, last⟩ := rule_turns (W := W) (C := C) (read := read) all eg' good' goal
    obtain ⟨m, hm⟩ := Classical.axiomOfChoice fun i =>
      (B.name_same i (gb i) (g' i)).1 ((egb i).trans (eg' i).symm)
    obtain ⟨n, hn⟩ := Classical.axiomOfChoice back
    let turns : I ⊕ R → Int := fun j => match j with | .inl i => m i | .inr r => n r
    let b' : I ⊕ R → T := fun j => shift (b j) (B.turn * turns j)
    have fb' : C.Fits b' := fun i r h => fb i r (C.whole _ _ h)
    have final : Run C.Fits (Shows B W) Single read b' y 0 (rest B g' κ'') y := by
      refine settle_to all fb' (fun i => ?_) eg' fun r => ?_
      · have := (hg i).shift (B.turn * m i)
        rwa [show gb i * B.space i + B.turn * m i = g' i * B.space i by
          rw [hm i, Int.add_mul, ← B.round i, Int.mul_right_comm]] at this
      · have := (hκ r).shift (B.turn * n r)
        rwa [show κb r * B.third + B.turn * n r = κ'' r * B.third by
          rw [hn r, Int.add_mul, ← B.thirds, Int.mul_right_comm]] at this
    have := (start.trans (play.trans last)).trans (final.symm single_symm)
    rw [Nat.zero_add, Nat.add_zero] at this
    refine this.motion fun j => ⟨-turns j, ?_⟩
    show b j = shift (shift (b j) (B.turn * turns j)) (B.turn * -turns j)
    rw [Int.mul_neg, shift_back]

end box

/-! ### Every motion has an observer -/

section observer

variable [Continuum T] {B : Box I R V} {W : Widths B} {read : (I → V) → P}
  {path : T → I ⊕ R → T} {s t : T} {x y z : I → V} {k : Nat}

open Classical in
/-- On a border the observer can rewrite the record, one switch at a time. -/
theorem rewrite_record {is : List I} (all : ∀ i, i ∈ is)
    (w : Watch (Shows B W) Single read path s x k t y) (h : Shows B W (path t) z) :
    ∃ k', Watch (Shows B W) Single read path s x k' t z := by
  let mix : List I → I → V := fun l i => if i ∈ l then z i else y i
  have shown : ∀ l, Shows B W (path t) (mix l) := fun l i => by
    by_cases c : i ∈ l
    · rw [show mix l i = z i from if_pos c]
      exact h i
    · rw [show mix l i = y i from if_neg c]
      exact w.ends i
  have go : ∀ l, ∃ k', Watch (Shows B W) Single read path s x k' t (mix l) := by
    intro l
    induction l with
    | nil => exact ⟨k, by rwa [show mix [] = y from funext fun i => if_neg (List.not_mem_nil _)]⟩
    | cons i l ih =>
      obtain ⟨k', w'⟩ := ih
      by_cases c : mix (i :: l) i = mix l i
      · refine ⟨k', ?_⟩
        rwa [show mix (i :: l) = mix l from funext fun j => by
          by_cases e : j = i
          · rw [e]
            exact c
          · simp only [mix, List.mem_cons, e, false_or]]
      · have one : Single (mix l) (mix (i :: l)) := ⟨i, c, fun j e => by
          simp only [mix, List.mem_cons, e, false_or]⟩
        by_cases e : read (mix (i :: l)) = read (mix l)
        · exact ⟨k', .still w' one (shown _) e⟩
        · exact ⟨k' + 1, .turn w' one (shown _) e⟩
  obtain ⟨k', w'⟩ := go is
  exact ⟨k', by rwa [show mix is = z from funext fun i => if_pos (all i)] at w'⟩

/-- **Every continuous motion has an observer** who changes the record finitely often. -/
theorem observer_exists {is : List I} (all : ∀ i, i ∈ is) (cont : ∀ j, Continuous fun t => path t j)
    {e : T} (se : le s e) (sx : Shows B W (path s) x) :
    ∃ k y, Watch (Shows B W) Single read path s x k e y := by
  refine never_changes (C := fun t => le s t → ∃ k y, Watch (Shows B W) Single read path s x k t y)
    (s := s) (e := e) (fun t => ?_) (fun _ => ⟨0, x, .start sx⟩) se
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun i =>
    firm_place (B.space_pos i) (W.switch_cover i) (path t (.inl i))
  have near := Around.all (fun i => ((cont (.inl i) t _).1 (hv i).1).and ((cont (.inl i) t _).2 (hv i).2)) is
  obtain ⟨l, r, hl, hr, q⟩ := near
  have shown : ∀ w, lt l w → lt w r → Shows B W (path w) fun i => B.name i (v i) := fun w a b i =>
    ⟨v i, ⟨le_of_lt (q w a b i (all i)).1, le_of_lt (q w a b i (all i)).2⟩, rfl⟩
  have move : ∀ p w, lt l p → lt w r →
      (le s p → ∃ k y, Watch (Shows B W) Single read path s x k p y) →
      le s w → ∃ k y, Watch (Shows B W) Single read path s x k w y := by
    intro p w lp wr h sw
    have go : ∀ {c k y}, lt l c → le c w → Watch (Shows B W) Single read path s x k c y →
        ∃ k y, Watch (Shows B W) Single read path s x k w y := fun lc cw m => by
      obtain ⟨k', m'⟩ := rewrite_record all m (shown _ lc (lt_of_le_lt cw wr))
      exact ⟨k', _, .wait m' cw fun u a b => shown u (lt_of_lt_le lc a) (lt_of_le_lt b wr)⟩
    rcases total p w with c | c
    · rcases total s p with d | d
      · obtain ⟨k, y, m⟩ := h d
        exact go lp c m
      · exact go (lt_of_lt_le lp d) sw (.start sx)
    · obtain ⟨k, y, m⟩ := h (le_trans sw c)
      exact m.cut w sw c
  exact ⟨l, r, hl, hr, fun w a b => ⟨move w t a hr, move t w hl b⟩⟩

end observer

/-! ### Fans that are exact products of arcs, and bearings that shake -/

section arcs

variable [Continuum T] {B : Box I R V} {W : Widths B}

/-- A shaft turns straight to the place `v` that it shows. If on the way it is close to the place
`v'`, then it was close to `v'` from the start. -/
theorem ease {s v v' w w' : Int} {θ θ' : T} (pos : 0 < s) (le' : w ≤ w') (small : w' < s)
    (h : Within w (v * s) θ) (mid : Amid θ' θ (mark (v * s))) (h' : Within w' (v' * s) θ') :
    Within w' (v' * s) θ := by
  rcases mid with ⟨i, j⟩ | ⟨i, j⟩
  · have a := mark_iff.1 (le_trans h'.1 j)
    have a := apart (d := 1) pos (show v' * s < v * s + 1 * s by omega)
    have a := Int.mul_le_mul_of_nonneg_right (show v' ≤ v by omega) (Int.le_of_lt pos)
    exact ⟨le_trans (mark_le (by omega)) h.1, le_trans i h'.2⟩
  · have a := mark_iff.1 (le_trans i h'.2)
    have a := apart (d := 1) pos (show v * s < v' * s + 1 * s by omega)
    have a := Int.mul_le_mul_of_nonneg_right (show v ≤ v' by omega) (Int.le_of_lt pos)
    exact ⟨le_trans h'.1 j, le_trans h.2 (mark_le (by omega))⟩

theorem spoils_whole {w m : Int} {i : I} {r : R} {θ : T}
    (h : B.Spoils w i r (shift θ (B.turn * m))) : B.Spoils w i r θ := by
  obtain ⟨v, l, hl, e, no, hv⟩ := h
  refine ⟨v + B.places i * -m, l, hl, e, ?_, ?_⟩
  · rwa [← (B.name_same i v _).2 ⟨-m, rfl⟩]
  · have := hv.shift (-(B.turn * m))
    rw [shift_back] at this
    rwa [Int.add_mul, show B.places i * -m * B.space i = -(B.turn * m) by
      rw [← B.round i, Int.mul_right_comm, Int.mul_neg]]

theorem asks_whole {w m : Int} {i : I} {r : R} {φ : T}
    (h : B.Asks w i r (shift φ (B.turn * m))) : B.Asks w i r φ := by
  obtain ⟨κ, l, hl, e, hκ⟩ := h
  refine ⟨κ + 3 * -m, l, ?_, e, ?_⟩
  · rw [← hl]
    exact wish_same (by omega)
  · have := hκ.shift (-(B.turn * m))
    rw [shift_back] at this
    rwa [Int.add_mul, show 3 * -m * B.third = -(B.turn * m) by
      rw [← B.thirds, Int.mul_right_comm, Int.mul_neg]]

/-- The widest contact that is allowed: both shafts are close to a place where their fan stands on
the line. -/
def wide (B : Box I R V) (W : Widths B) (T : Type) [Continuum T] : Contacts B W T where
  meet := fun i r θ φ => B.Spoils (W.switch_out i) i r θ ∧ B.Asks W.rule_out i r φ
  inner := fun {i _ _ _} ⟨v, l, a, b, c, d⟩ ⟨κ, l', a', b', c'⟩ =>
    ⟨⟨v, l, a, b, c, d.mono (W.switch_grow i)⟩, ⟨κ, l', a', b', c'.mono W.rule_grow⟩⟩
  outer := id
  ease_switch := fun {i _ _ _ _ _} h mid ⟨⟨v, l, a, b, c, d⟩, k⟩ =>
    ⟨⟨v, l, a, b, c, ease (B.space_pos i) (W.switch_grow i) (W.switch_clear i) h mid d⟩, k⟩
  ease_rule := fun h mid ⟨k, ⟨κ, l, a, b, c⟩⟩ =>
    ⟨k, ⟨κ, l, a, b, ease B.third_pos W.rule_grow W.rule_clear h mid c⟩⟩
  whole := fun _ _ h => ⟨spoils_whole h.1, asks_whole h.2⟩

/-- **The same with bearings that shake.** What fits may change with time in any way, as long as
two fans on the line always overlap, and nothing overlaps while at every crossing one shaft is out
of the wide range. Then between poses at rest the motions still are exactly the plays. -/
theorem shaking_iff_walk {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) {read : (I → V) → P}
    {fits : T → (I ⊕ R → T) → Prop} (sure : ∀ t a, (wide B W T).Fits a → fits t a)
    (core : ∀ t a, fits t a → ∀ i r,
      ¬ (B.Spoils (W.switch_in i) i r (a (.inl i)) ∧ B.Asks W.rule_in i r (a (.inr r))))
    {g g' : I → Int} {κ κ' : R → Int} {x y : I → V} {k : Nat} (good : Good B g κ)
    (good' : Good B g' κ') (eg : ∀ i, B.name i (g i) = x i) (eg' : ∀ i, B.name i (g' i) = y i) :
    Motion B.turn fits (Shows B W) Single read (rest B g κ) x k (rest B g' κ') y ↔
      B.Walk read x k y := by
  constructor
  · rintro ⟨path, s, e, _, ok, _, _, w⟩
    exact watch_walk (fun t => core t _ (ok t)) w
  · intro w
    obtain ⟨path, s, e, cont, ok, a, b, w⟩ := (motion_iff_walk all (wide B W T) (rest_fits good)
      (shows_rest eg) (rest_fits good') (shows_rest eg')).2 w
    exact ⟨path, s, e, cont, fun t => sure t _ (ok t), a, b, w⟩

end arcs

/-! ### The solid parts

Points of space have coordinates `x`, `y`, `z`. The switch shafts lie along `x` at the height zero
and the rule shafts along `y` at the height `height`. Seen from a shaft, a point has a coordinate
`u` to the side and a coordinate `v` toward the other layer. -/

/-- All points with `u` and `v` between `-w` and `w`. -/
def Inside [Line T] (w : Int) (u v : T) : Prop := Within w 0 u ∧ Within w 0 v

/-- Solid fans and shafts for a plan. `low i r θ` is the outline of the fan of switch shaft `i` at
the crossing with rule shaft `r` after a turn by `θ`, and `high i r φ` is the outline of the fan of
the rule shaft. Each fan is a plate that reaches `thick` units to both sides of its middle plane.
The shafts lie `pitch` units apart, in the order given by `row` and `col`.

`low_stands` says that a fan that stands on the crossing line covers it there. `low_clear` says
that no other fan comes into the strip above the shaft up to the other fan, unless it is close to
standing on the line. `low_ease` says that a fan does not reach higher in this strip when its shaft
turns straight to a place that it shows. Sectors of a disc have these three properties. This is
Lemma 1 and Lemma 2 in crossed_shafts.md.

Nothing here says that `low i r θ` is one fixed outline turned by `θ`. So this is a wider class than
rigid parts. What is proved for all `Shapes` holds for rigid fans with the listed properties. -/
structure Shapes (B : Box I R V) (W : Widths B) (T : Type) [Line T] where
  height : Int
  reach : Int
  axle : Int
  thick : Int
  pitch : Int
  row : I → Int
  col : R → Int
  low : I → R → T → T → T → Prop
  high : I → R → T → T → T → Prop
  bar : T → T → Prop
  row_apart : ∀ i j, row i = row j → i = j
  col_apart : ∀ r s, col r = col s → r = s
  thick_pos : 0 ≤ thick
  thick_small : thick ≤ reach
  axle_pos : 0 ≤ axle
  axle_clear : reach + axle < height
  overlap : height ≤ 2 * reach
  room : 2 * reach < pitch
  bar_small : ∀ {u v}, bar u v → Inside axle u v
  low_small : ∀ {i r θ u v}, low i r θ u v → Inside reach u v
  high_small : ∀ {i r φ u v}, high i r φ u v → Inside reach u v
  low_stands : ∀ {i r θ v}, B.Spoils (W.switch_in i) i r θ → le (mark (height - reach)) v →
    le v (mark reach) → low i r θ (mark 0) v
  high_stands : ∀ {i r φ v}, B.Asks W.rule_in i r φ → le (mark (height - reach)) v →
    le v (mark reach) → high i r φ (mark 0) v
  low_clear : ∀ {i r θ u v}, low i r θ u v → Within thick 0 u → le (mark (height - reach)) v →
    B.Spoils (W.switch_out i) i r θ
  high_clear : ∀ {i r φ u v}, high i r φ u v → Within thick 0 u → le (mark (height - reach)) v →
    B.Asks W.rule_out i r φ
  low_ease : ∀ {i r θ θ' u v n}, Within (W.switch_in i) (n * B.space i) θ →
    Amid θ' θ (mark (n * B.space i)) → low i r θ' u v → Within thick 0 u →
    le (mark (height - reach)) v → ∃ u', Within thick 0 u' ∧ low i r θ u' v
  high_ease : ∀ {i r φ φ' u v κ}, Within W.rule_in (κ * B.third) φ →
    Amid φ' φ (mark (κ * B.third)) → high i r φ' u v → Within thick 0 u →
    le (mark (height - reach)) v → ∃ u', Within thick 0 u' ∧ high i r φ u' v
  low_whole : ∀ {i r θ u v} (m : Int), low i r (shift θ (B.turn * m)) u v → low i r θ u v
  high_whole : ∀ {i r φ u v} (m : Int), high i r (shift φ (B.turn * m)) u v → high i r φ u v

section solids

variable [Continuum T] {B : Box I R V} {W : Widths B}

/-- The points of the whole part `j`, turned to the angle `t`: a straight shaft with all its
fans. -/
def Shapes.part (Q : Shapes B W T) (j : I ⊕ R) (t : T) (x y z : T) : Prop :=
  match j with
  | .inl i => Q.bar (shift y (-(Q.row i * Q.pitch))) z ∨
      ∃ r, Within Q.thick (Q.col r * Q.pitch) x ∧ Q.low i r t (shift y (-(Q.row i * Q.pitch))) z
  | .inr r => Q.bar (shift x (-(Q.col r * Q.pitch))) (shift (neg z) Q.height) ∨
      ∃ i, Within Q.thick (Q.row i * Q.pitch) y ∧
        Q.high i r t (shift x (-(Q.col r * Q.pitch))) (shift (neg z) Q.height)

/-- A pose fits when no two parts share a point of space. -/
def Shapes.Fits (Q : Shapes B W T) (a : I ⊕ R → T) : Prop :=
  ∀ j j', j ≠ j' → ∀ x y z, ¬ (Q.part j (a j) x y z ∧ Q.part j' (a j') x y z)

theorem within_centre {w n : Int} {t : T} : Within w 0 (shift t (-n)) ↔ Within w n t := by
  constructor
  · intro h
    have := h.shift n
    rwa [shift_forth, Int.zero_add] at this
  · intro h
    have := h.shift (-n)
    rwa [Int.add_right_neg] at this

theorem from_above {z : T} {h n : Int} : le (shift (neg z) h) (mark n) ↔ le (mark (h - n)) z := by
  constructor
  · intro a
    have := neg_le (shift_mono (-h) a)
    rwa [shift_back, neg_neg, shift_mark, neg_mark, show -(n + -h) = h - n by omega] at this
  · intro a
    have := shift_mono h (neg_le a)
    rwa [neg_mark, shift_mark, show -(h - n) + h = n by omega] at this

/-- Two shafts that come within `2 * reach` are the same shaft. -/
theorem same_line {n m p w w' : Int} {t : T} (small : w + w' < p) (pos : 0 < p)
    (h : Within w (n * p) t) (h' : Within w' (m * p) t) : n = m := by
  have a := h.both h'
  have b := apart (d := 1) pos (show n * p < m * p + 1 * p by omega)
  have c := apart (d := 1) pos (show m * p < n * p + 1 * p by omega)
  omega

/-- The overlap of the two fans at one crossing. -/
def Shapes.meet (Q : Shapes B W T) (i : I) (r : R) (θ φ : T) : Prop :=
  ∃ z, (∃ u, Within Q.thick 0 u ∧ Q.low i r θ u z) ∧
    ∃ u, Within Q.thick 0 u ∧ Q.high i r φ u (shift (neg z) Q.height)

theorem Shapes.axle_small (Q : Shapes B W T) : Q.axle < Q.reach := by
  have := Q.axle_clear
  have := Q.overlap
  omega

/-- **Only the two fans of one crossing can meet.** A pose fits exactly when at no crossing the two
fans overlap. -/
theorem Shapes.fits_iff (Q : Shapes B W T) (a : I ⊕ R → T) :
    Q.Fits a ↔ ∀ i r, ¬ Q.meet i r (a (.inl i)) (a (.inr r)) := by
  have hr := Q.room
  have ha := Q.axle_pos
  have hs := Q.axle_small
  have hc := Q.axle_clear
  have ho := Q.overlap
  have ht := Q.thick_small
  have wide_low : ∀ {i t x y z}, Q.part (.inl i) t x y z → Within Q.reach (Q.row i * Q.pitch) y ∧
      le z (mark Q.reach) := by
    intro i t x y z h
    rcases h with h | ⟨_, _, h⟩
    · have h := Q.bar_small h
      exact ⟨within_centre.1 (h.1.mono (by omega)), le_trans h.2.2 (mark_le (by omega))⟩
    · have h := Q.low_small h
      exact ⟨within_centre.1 h.1, le_trans h.2.2 (mark_le (by omega))⟩
  have wide_high : ∀ {r t x y z}, Q.part (.inr r) t x y z →
      Within Q.reach (Q.col r * Q.pitch) x ∧ le (mark (Q.height - Q.reach)) z := by
    intro r t x y z h
    rcases h with h | ⟨_, _, h⟩
    · have h := Q.bar_small h
      exact ⟨within_centre.1 (h.1.mono (by omega)),
        le_trans (mark_le (by omega)) (from_above.1 h.2.2)⟩
    · have h := Q.high_small h
      exact ⟨within_centre.1 h.1, le_trans (mark_le (by omega)) (from_above.1 h.2.2)⟩
  have cross : ∀ {i r x y z}, Q.part (.inl i) (a (.inl i)) x y z →
      Q.part (.inr r) (a (.inr r)) x y z → Q.meet i r (a (.inl i)) (a (.inr r)) := by
    intro i r x y z h h'
    have up := (wide_low h).2
    have down := (wide_high h').2
    have hx := (wide_high h').1
    have hy := (wide_low h).1
    rcases h with h | ⟨r', nx, h⟩
    · have := mark_iff.1 (le_trans down (Q.bar_small h).2.2)
      omega
    · rcases h' with h' | ⟨i', ny, h'⟩
      · have := mark_iff.1 (le_trans (from_above.1 (Q.bar_small h').2.2) up)
        omega
      · obtain rfl := Q.col_apart _ _ (same_line (by omega) (by omega) nx hx)
        obtain rfl := Q.row_apart _ _ (same_line (by omega) (by omega) ny hy)
        exact ⟨z, ⟨_, within_centre.2 ny, h⟩, ⟨_, within_centre.2 nx, h'⟩⟩
  constructor
  · rintro fit i r ⟨z, ⟨u, hu, h⟩, ⟨u', hu', h'⟩⟩
    refine fit (.inl i) (.inr r) (by simp) (shift u' (Q.col r * Q.pitch)) (shift u (Q.row i * Q.pitch))
      z ⟨.inr ⟨r, ?_, by rwa [shift_back]⟩, .inr ⟨i, ?_, by rwa [shift_back]⟩⟩
    · have := hu'.shift (Q.col r * Q.pitch)
      rwa [Int.zero_add] at this
    · have := hu.shift (Q.row i * Q.pitch)
      rwa [Int.zero_add] at this
  · intro ok j j' ne x y z ⟨h, h'⟩
    cases j with
    | inl i =>
      cases j' with
      | inl i' =>
        exact ne (congrArg _ (Q.row_apart _ _
          (same_line (by omega) (by omega) (wide_low h).1 (wide_low h').1)))
      | inr r => exact ok i r (cross h h')
    | inr r =>
      cases j' with
      | inl i => exact ok i r (cross h' h)
      | inr r' =>
        exact ne (congrArg _ (Q.col_apart _ _
          (same_line (by omega) (by omega) (wide_high h).1 (wide_high h').1)))

/-- The fans of solid parts have the contacts that the theorem asks for. -/
def Shapes.contacts (Q : Shapes B W T) : Contacts B W T where
  meet := Q.meet
  inner := fun {i r θ φ} h h' => by
    have := Q.overlap
    have := Q.thick_pos
    refine ⟨mark Q.reach, ⟨mark 0, within_mark.2 (by omega), Q.low_stands h (mark_le (by omega))
      (le_self _)⟩, ⟨mark 0, within_mark.2 (by omega), ?_⟩⟩
    rw [neg_mark, shift_mark]
    exact Q.high_stands h' (mark_le (by omega)) (mark_le (by omega))
  outer := fun {i r θ φ} ⟨z, ⟨u, hu, h⟩, ⟨u', hu', h'⟩⟩ => by
    have a := from_above.1 (Q.high_small h').2.2
    have b := (Q.low_small h).2.2
    refine ⟨Q.low_clear h hu (le_trans (mark_le (by omega)) a), Q.high_clear h' hu' ?_⟩
    have := shift_mono Q.height (neg_le b)
    rw [neg_mark, shift_mark] at this
    exact le_trans (mark_le (by omega)) this
  ease_switch := fun h mid ⟨z, ⟨u, hu, k⟩, l⟩ =>
    ⟨z, Q.low_ease h mid k hu (le_trans (mark_le (by omega))
      (let ⟨_, _, h'⟩ := l; from_above.1 (Q.high_small h').2.2)), l⟩
  ease_rule := fun h mid ⟨z, ⟨u, hu, k⟩, ⟨u', hu', k'⟩⟩ =>
    ⟨z, ⟨u, hu, k⟩, Q.high_ease h mid k' hu' (by
      have := shift_mono Q.height (neg_le (Q.low_small k).2.2)
      rw [neg_mark, shift_mark] at this
      exact le_trans (mark_le (by omega)) this)⟩
  whole := fun m n ⟨z, ⟨u, hu, k⟩, ⟨u', hu', k'⟩⟩ =>
    ⟨z, ⟨u, hu, Q.low_whole m k⟩, ⟨u', hu', Q.high_whole n k'⟩⟩

/-- **The solid box plays exactly the rules.** -/
theorem solids_iff_walk {js : List (I ⊕ R)} (all : ∀ j, j ∈ js) (Q : Shapes B W T)
    {read : (I → V) → P} {a b : I ⊕ R → T} {x y : I → V} {k : Nat} (fa : Q.Fits a)
    (sa : Shows B W a x) (fb : Q.Fits b) (sb : Shows B W b y) :
    Motion B.turn (fun _ => Q.Fits) (Shows B W) Single read a x k b y ↔ B.Walk read x k y := by
  have e : Q.Fits = Q.contacts.Fits := funext fun a => propext (Q.fits_iff a)
  rw [e] at fa fb ⊢
  exact motion_iff_walk all Q.contacts fa sa fb sb

/-- **Nothing of a rule shaft is straight below a point of a switch shaft**, in every pose that fits.
So a rule shaft can be lifted straight up by any amount, without turning, and meets no switch shaft
on the way. The hypothesis says that a fan over the strip of a crossing is there all the way down to
it. Sectors have this property, because they hold with every point the whole stretch from the axis.
Two rule shafts never meet, whatever their heights are, because they keep to different strips of
`x`. -/
theorem free_above {Q : Shapes B W T} {a : I ⊕ R → T} (fa : Q.Fits a) {i : I} {r : R}
    (down : ∀ {φ u v}, Q.high i r φ u v → Within Q.thick 0 u → ∀ v', le v' v →
      le (mark (Q.height - Q.reach)) v' → ∃ u', Within Q.thick 0 u' ∧ Q.high i r φ u' v')
    {x y z z' : T} (below : le z' z) (h : Q.part (.inl i) (a (.inl i)) x y z) :
    ¬ Q.part (.inr r) (a (.inr r)) x y z' := by
  intro h'
  have hr := Q.room
  have ha := Q.axle_pos
  have hs := Q.axle_small
  have hc := Q.axle_clear
  have ho := Q.overlap
  have ht := Q.thick_small
  have lower : ∀ {m : Int}, le (mark m) z' → le (mark m) z := fun k => le_trans k below
  rcases h with h | ⟨r', nx, h⟩
  · have low := (Q.bar_small h).2.2
    rcases h' with h' | ⟨_, _, h'⟩
    · have := mark_iff.1 (le_trans (lower (from_above.1 (Q.bar_small h').2.2)) low)
      omega
    · have := mark_iff.1 (le_trans (lower (from_above.1 (Q.high_small h').2.2)) low)
      omega
  · have low := (Q.low_small h).2.2
    rcases h' with h' | ⟨i', ny, h'⟩
    · have := mark_iff.1 (le_trans (lower (from_above.1 (Q.bar_small h').2.2)) low)
      omega
    · have hx := within_centre.1 (Q.high_small h').1
      have hy := within_centre.1 (Q.low_small h).1
      obtain rfl := Q.col_apart _ _ (same_line (by omega) (by omega) nx hx)
      obtain rfl := Q.row_apart _ _ (same_line (by omega) (by omega) ny hy)
      refine (Q.fits_iff a).1 fa i' r' ⟨z, ⟨_, within_centre.2 ny, h⟩, ?_⟩
      refine down h' (within_centre.2 nx) _ (shift_mono _ (neg_le below)) ?_
      · have := shift_mono Q.height (neg_le low)
        rw [neg_mark, shift_mark] at this
        exact le_trans (mark_le (by omega)) this

/-- The same for a lift by `n` units. -/
theorem lifts {Q : Shapes B W T} {a : I ⊕ R → T} (fa : Q.Fits a) {i : I} {r : R} {n : Nat}
    (down : ∀ {φ u v}, Q.high i r φ u v → Within Q.thick 0 u → ∀ v', le v' v →
      le (mark (Q.height - Q.reach)) v' → ∃ u', Within Q.thick 0 u' ∧ Q.high i r φ u' v')
    (x y z : T) (h : Q.part (.inl i) (a (.inl i)) x y z) :
    ¬ Q.part (.inr r) (a (.inr r)) x y (shift z (-n)) :=
  free_above fa down (by
    have := shift_le z (show -(n : Int) ≤ 0 by omega)
    rwa [shift_zero] at this) h

end solids

/-- The list `Shapes` does not contradict itself. In place of a fan there is a needle on the crossing
line, which is there while the fan should stand on the line and is gone otherwise. No rigid part
does this, so it is only a test of the definition and not a box that can be made. Real fans are
sectors of a disc. -/
def needles [Continuum T] (B : Box I R V) (W : Widths B) (row : I → Int) (col : R → Int)
    (ri : ∀ i j, row i = row j → i = j) (ci : ∀ r s, col r = col s → r = s) : Shapes B W T where
  height := 20
  reach := 12
  axle := 3
  thick := 1
  pitch := 28
  row := row
  col := col
  low := fun i r θ u v => u = mark 0 ∧ le (mark 8) v ∧ le v (mark 12) ∧ B.Spoils (W.switch_in i) i r θ
  high := fun i r φ u v => u = mark 0 ∧ le (mark 8) v ∧ le v (mark 12) ∧ B.Asks W.rule_in i r φ
  bar := Inside 3
  row_apart := ri
  col_apart := ci
  thick_pos := by omega
  thick_small := by omega
  axle_pos := by omega
  axle_clear := by omega
  overlap := by omega
  room := by omega
  bar_small := id
  low_small := fun ⟨a, b, c, _⟩ => ⟨a ▸ within_mark.2 (by omega), le_trans (mark_le (by omega)) b,
    le_trans c (mark_le (by omega))⟩
  high_small := fun ⟨a, b, c, _⟩ => ⟨a ▸ within_mark.2 (by omega), le_trans (mark_le (by omega)) b,
    le_trans c (mark_le (by omega))⟩
  low_stands := fun h a b => ⟨rfl, a, b, h⟩
  high_stands := fun h a b => ⟨rfl, a, b, h⟩
  low_clear := fun {i _ _ _ _} ⟨_, _, _, ⟨v, l, a, b, c, d⟩⟩ _ _ =>
    ⟨v, l, a, b, c, d.mono (W.switch_grow i)⟩
  high_clear := fun ⟨_, _, _, ⟨κ, l, a, b, c⟩⟩ _ _ => ⟨κ, l, a, b, c.mono W.rule_grow⟩
  low_ease := fun {i _ _ _ _ _ _} h mid ⟨_, p, q, ⟨v, l, a, b, c, d⟩⟩ _ _ =>
    ⟨mark 0, within_mark.2 (by omega), rfl, p, q, v, l, a, b, c, ease (B.space_pos i) (Int.le_refl _)
      (Int.lt_of_le_of_lt (W.switch_grow i) (W.switch_clear i)) h mid d⟩
  high_ease := fun h mid ⟨_, p, q, ⟨κ, l, a, b, c⟩⟩ _ _ =>
    ⟨mark 0, within_mark.2 (by omega), rfl, p, q, κ, l, a, b, ease B.third_pos (Int.le_refl _)
      (Int.lt_of_le_of_lt W.rule_grow W.rule_clear) h mid c⟩
  low_whole := fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, spoils_whole d⟩
  high_whole := fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, asks_whole d⟩

/-! ### Every finite puzzle whose moves can be reversed -/

/-- The widths of the fans for switches with two places, in units of which a whole turn has
`turn`. -/
structure Angles where
  turn : Int
  third : Int
  half : Int
  rule_in : Int
  rule_out : Int
  switch_in : Int
  switch_out : Int
  third_pos : 0 < third
  thirds : 3 * third = turn
  halves : 2 * half = turn
  rule_cover : third ≤ 2 * rule_in
  rule_grow : rule_in ≤ rule_out
  rule_clear : rule_out < third
  switch_cover : half < 2 * switch_in
  switch_grow : switch_in ≤ switch_out
  switch_clear : switch_out < half

/-- The sizes that crossed_shafts.py prints, in degrees. With fans 2 mm thick, 12 mm long and
layers 20 mm apart a fan has to be 7.2 degrees away from the line, and 8 are left here. -/
def degrees : Angles where
  turn := 360
  third := 120
  half := 180
  rule_in := 85
  rule_out := 93
  switch_in := 130
  switch_out := 138
  third_pos := by omega
  thirds := by omega
  halves := by omega
  rule_cover := by omega
  rule_grow := by omega
  rule_clear := by omega
  switch_cover := by omega
  switch_grow := by omega
  switch_clear := by omega

variable {K : Type}

/-- A rule that names a switch in both positions always holds. It gets no shaft. -/
def Sharp (c : Rule K) : Prop := ∀ i, (i, true) ∈ c → (i, false) ∈ c → False

open Classical in
/-- The rules that get a shaft. -/
noncomputable def sharp (F : List (Rule K)) : List (Rule K) := F.filter fun c => decide (Sharp c)

/-- Every rule has one, two or three wishes. -/
def Clean (F : List (Rule K)) : Prop := ∀ c, c ∈ F → c ≠ [] ∧ c.length ≤ 3

theorem sharp_mem {F : List (Rule K)} {c : Rule K} : c ∈ sharp F ↔ c ∈ F ∧ Sharp c := by
  unfold sharp
  rw [List.mem_filter, decide_eq_true_iff]

theorem sharp_meets {F : List (Rule K)} {x : K → Bool} : Meets (sharp F) x ↔ Meets F x := by
  constructor
  · intro h c hc
    by_cases s : Sharp c
    · exact h c (sharp_mem.2 ⟨hc, s⟩)
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 s
      obtain ⟨t, hi⟩ := Classical.not_forall.1 hi
      obtain ⟨f, _⟩ := Classical.not_forall.1 hi
      cases e : x i with
      | false => exact ⟨_, f, e⟩
      | true => exact ⟨_, t, e⟩
  · intro h c hc
    exact h c (sharp_mem.1 hc).1

/-- The plan of the box for a list of rules. There is one shaft for every switch and one for every
rule that does not always hold. -/
noncomputable def box (A : Angles) (F : List (Rule K)) (clean : Clean F) :
    Box K (Fin (sharp F).length) Bool where
  turn := A.turn
  places := fun _ => 2
  space := fun _ => A.half
  third := A.third
  space_pos := fun _ => by
    have := A.third_pos
    have := A.thirds
    have := A.halves
    show 0 < A.half
    omega
  third_pos := A.third_pos
  round := fun _ => A.halves
  thirds := A.thirds
  name := fun _ v => decide (v % 2 = 1)
  name_same := fun _ v w => by
    rw [decide_eq_decide]
    constructor
    · intro h
      exact ⟨(w - v) / 2, by show w = v + 2 * ((w - v) / 2); omega⟩
    · rintro ⟨m, e⟩
      have e : w = v + 2 * m := e
      omega
  rule := fun r => ((sharp F).get r).map fun l => (l.1, fun b => b = l.2)
  filled := fun r e => (clean _ (sharp_mem.1 (List.get_mem _ _ _)).1).1 (List.map_eq_nil.1 e)
  short := fun r => by
    rw [List.length_map]
    exact (clean _ (sharp_mem.1 (List.get_mem _ _ _)).1).2
  single := fun r l l' h h' e => by
    have s := (sharp_mem.1 (List.get_mem (sharp F) r.1 r.2)).2
    obtain ⟨⟨i, b⟩, hm, rfl⟩ := List.mem_map.1 h
    obtain ⟨⟨j, c⟩, hm', rfl⟩ := List.mem_map.1 h'
    simp only at e
    subst e
    cases b <;> cases c
    · rfl
    · exact (s i hm' hm).elim
    · exact (s i hm hm').elim
    · rfl

/-- The widths of its fans. -/
def widths (A : Angles) (F : List (Rule K)) (clean : Clean F) : Widths (box A F clean) where
  rule_in := A.rule_in
  rule_out := A.rule_out
  switch_in := fun _ => A.switch_in
  switch_out := fun _ => A.switch_out
  rule_cover := A.rule_cover
  rule_grow := A.rule_grow
  rule_clear := A.rule_clear
  switch_cover := fun _ => A.switch_cover
  switch_grow := fun _ => A.switch_grow
  switch_clear := fun _ => A.switch_clear

section puzzles

variable {A : Angles} {F : List (Rule K)} {clean : Clean F} {read : (K → Bool) → P}

theorem box_legal {x : K → Bool} : (box A F clean).Legal x ↔ Meets F x := by
  rw [← sharp_meets]
  constructor
  · intro h c hc
    obtain ⟨r, rfl⟩ := List.get_of_mem hc
    obtain ⟨_, hl, e⟩ := h r
    obtain ⟨l, hm, rfl⟩ := List.mem_map.1 hl
    exact ⟨l, hm, e⟩
  · intro h r
    obtain ⟨l, hm, e⟩ := h _ (List.get_mem _ r.1 r.2)
    exact ⟨_, List.mem_map.2 ⟨l, hm, rfl⟩, e⟩

theorem box_near {x y : K → Bool} : (box A F clean).Near x y ↔ OneMove x y := by
  constructor
  · rintro ⟨i, _, _, _, ne, same⟩
    exact ⟨i, ne, same⟩
  · rintro ⟨i, ne, same⟩
    refine ⟨i, if x i then 1 else 0, ?_, .inl ?_, ne, same⟩
    · cases x i <;> rfl
    · cases h : x i <;> cases h' : y i <;> first | rfl | exact absurd (h'.trans h.symm) ne

/-- The plays of the box are the plays of the machine of UniversalPuzzle.lean. -/
theorem box_walk {x y : K → Bool} {k : Nat} :
    (box A F clean).Walk read x k y ↔ ∃ m, UniversalPuzzle.Play (Meets F) read x k m y := by
  constructor
  · intro w
    induction w with
    | stay h => exact ⟨0, .stay (box_legal.1 h)⟩
    | still _ n h e ih =>
      obtain ⟨m, p⟩ := ih
      exact ⟨m + 1, .still p (box_near.1 n) (box_legal.1 h) e⟩
    | turn _ n h e ih =>
      obtain ⟨m, p⟩ := ih
      exact ⟨m + 1, .turn p (box_near.1 n) (box_legal.1 h) e⟩
  · rintro ⟨m, p⟩
    induction p with
    | stay h => exact .stay (box_legal.2 h)
    | still _ n h e ih => exact .still ih (box_near.2 n) (box_legal.2 h) e
    | turn _ n h e ih => exact .turn ih (box_near.2 n) (box_legal.2 h) e

/-- All shafts of the box. -/
def shafts [Listed K] (n : Nat) : List (K ⊕ Fin n) :=
  (Listed.all : List K).map .inl ++ (UniversalPuzzle.fins n).map .inr

theorem shafts_all [Listed K] (n : Nat) (j : K ⊕ Fin n) : j ∈ shafts n := by
  unfold shafts
  rw [List.mem_append, List.mem_map, List.mem_map]
  cases j with
  | inl i => exact .inl ⟨i, Listed.complete i, rfl⟩
  | inr r => exact .inr ⟨r, UniversalPuzzle.fins_complete n r, rfl⟩

/-- **A list of rules is a box of turning shafts.** Every solid box with the given plan plays
exactly the rules, from every pose that fits to every other. -/
theorem shafts_play [Listed K] [Continuum T] (Q : Shapes (box A F clean) (widths A F clean) T)
    {a b : K ⊕ Fin (sharp F).length → T} {x y : K → Bool} {k : Nat} (fa : Q.Fits a)
    (sa : Shows _ (widths A F clean) a x) (fb : Q.Fits b) (sb : Shows _ (widths A F clean) b y) :
    Motion A.turn (fun _ => Q.Fits) (Shows _ (widths A F clean)) Single read a x k b y ↔
      ∃ m, UniversalPuzzle.Play (Meets F) read x k m y :=
  (solids_iff_walk (shafts_all _) Q fa sa fb sb).trans box_walk

/-- Every legal setting is shown by a pose that fits. -/
theorem shafts_show [Continuum T] (Q : Shapes (box A F clean) (widths A F clean) T)
    {x : K → Bool} (ok : Meets F x) : ∃ a, Q.Fits a ∧ Shows _ (widths A F clean) a x := by
  let B := box A F clean
  have legal : B.Legal x := box_legal.2 ok
  have name : ∀ i, B.name i ((fun i => if x i then 1 else 0) i) = x i := fun i => by
    show decide ((if x i then (1 : Int) else 0) % 2 = 1) = x i
    cases x i <;> rfl
  have each : ∀ r, ∃ μ : Int, ∃ l, wish (B.rule r) μ = some l ∧
      l.2 (B.name l.1 ((fun i => if x i then 1 else 0) l.1)) := fun r => by
    obtain ⟨l, hl, e⟩ := legal r
    obtain ⟨μ, hμ⟩ := wish_all (B.short r) hl
    exact ⟨μ, l, hμ, by rwa [name]⟩
  obtain ⟨κ, hκ⟩ := Classical.axiomOfChoice each
  have good : Good B (fun i => if x i then 1 else 0) κ := hκ
  exact ⟨rest B _ κ, (Q.fits_iff _).2 (rest_fits (C := Q.contacts) good), shows_rest name⟩

theorem numbered [Listed K] : ∃ f : K → Int, ∀ i j, f i = f j → i = j := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun i : K => List.mem_iff_get?.1 (Listed.complete i)
  refine ⟨fun i => (f i : Int), fun i j e => ?_⟩
  have e : f i = f j := Int.ofNat_inj.1 e
  have := hf i
  rw [e, hf j] at this
  exact (Option.some.inj this).symm

end puzzles

/-- **Parts that only turn play exactly the finite puzzles whose moves can be reversed.** Every
part is a straight shaft with flat fans in its own fixed bearing. Take any finite puzzle. A move
may change many parts at once, like a turn of the Rubik's Cube. Each of its moves can be reversed
if and only if there are switches, a list of rules with one to three wishes and a picture for every
setting, so that every solid box with the plan of these rules is the puzzle. The box shows every
position. Between any two of its poses there is a continuous motion with exactly `k` changes of the
picture exactly when the puzzle has a solution with exactly `k` moves. -/
theorem shafts_iff_undoable (T : Type) [Continuum T] (A : Angles) (P : Type) [Listed P] (start : P)
    (Z : Puzzle P) : Z.Undoable ↔ ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (clean : Clean F)
      (read : (K → Bool) → P), ∀ Q : Shapes (box A F clean) (widths A F clean) T,
        Plays A.turn Q.Fits (Shows _ (widths A F clean)) Single read Z := by
  constructor
  · intro undo
    obtain ⟨K, listed, F, read, d, short, plays⟩ := (UniversalPuzzle.machine_iff_undoable P start Z).1 undo
    have clean : Clean F := fun c hc => ⟨fun e => by
      obtain ⟨s, ok, _⟩ := plays.shows start
      obtain ⟨l, hl, _⟩ := ok c hc
      rw [e] at hl
      exact List.not_mem_nil _ hl, short c hc⟩
    refine ⟨K, listed, F, clean, read, fun Q => ⟨fun p => ?_, fun k a x b y fa sa fb sb => ?_⟩⟩
    · obtain ⟨x, ok, e⟩ := plays.shows p
      obtain ⟨a, fa, sa⟩ := shafts_show Q ok
      exact ⟨a, x, fa, sa, e⟩
    · rw [shafts_play Q fa sa fb sb]
      have legal : ∀ {c : K ⊕ Fin (sharp F).length → T} {z : K → Bool}, Q.Fits c →
          Shows _ (widths A F clean) c z → Meets F z := fun {c z} fc sc => by
        refine box_legal.1 (shown_legal (B := box A F clean) (fun i r h => ?_) sc)
        exact (Q.fits_iff c).1 fc i r (Q.contacts.inner h.1 h.2)
      exact plays.same k x y (legal fa sa) (legal fb sb)
  · rintro ⟨K, _, F, clean, read, plays⟩
    obtain ⟨row, hr⟩ := numbered (K := K)
    exact undoable_of_turning single_symm (plays (needles _ _ row (fun r => (r.1 : Int)) hr
      fun r s e => Fin.ext (Int.ofNat_inj.1 e)))

/-- The same for real angles and real time, with the widths in degrees that crossed_shafts.py
prints. -/
theorem real_shafts (P : Type) [Listed P] (start : P) (Z : Puzzle P) : Z.Undoable ↔
    ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (clean : Clean F) (read : (K → Bool) → P),
      ∀ Q : Shapes (box degrees F clean) (widths degrees F clean) GridMotion.Real,
        Plays 360 Q.Fits (Shows _ (widths degrees F clean)) Single read Z :=
  shafts_iff_undoable GridMotion.Real degrees P start Z

end CrossedShafts

#print axioms CrossedShafts.undoable_of_turning
#print axioms CrossedShafts.observer_exists
#print axioms CrossedShafts.motion_iff_walk
#print axioms CrossedShafts.shaking_iff_walk
#print axioms CrossedShafts.Shapes.fits_iff
#print axioms CrossedShafts.solids_iff_walk
#print axioms CrossedShafts.free_above
#print axioms CrossedShafts.lifts
#print axioms CrossedShafts.shafts_play
#print axioms CrossedShafts.shafts_iff_undoable
#print axioms CrossedShafts.real_shafts
