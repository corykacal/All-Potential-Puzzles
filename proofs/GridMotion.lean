/-!
Whole steps are enough.

Take a puzzle whose parts are solids made of unit cubes. The parts can slide but never turn. The
fixed box is one more part. Continuous motion, with many parts moving at once and at different
speeds, reaches nothing that whole steps cannot reach. In a whole step one group of parts slides
by one cell along one axis. So a theorem about what whole steps can reach also holds for continuous
sliding. It still holds for printed parts, which are a little smaller than their cells, if the gaps
are small. One gap for every moving part and one more must add up to less than one cell.

The nearest earlier result is Theorem 3.5 of Alpert, Bauer, Kahle, MacPherson and Spendlove (2023),
"Homology of configuration spaces of hard squares in a rectangle", https://arxiv.org/abs/2010.14480.
For equal squares in a rectangle it shrinks the space of all placements onto the whole placements
and the slides between them. So it keeps the loops and the shape of the whole space, while this
file only says what can be reached. For equal squares in the plane, the proof of Lemma 13 of
Abrahamsen, Buchin, Buchin, Kleist, Löffler, Schlipf, Schulz and Stade (2025), "Reconfiguration of
unit squares and disks: PSPACE-hardness in simple settings", https://arxiv.org/abs/2412.21017, also
turns continuous motion into whole steps. This file adds parts of any shape made of cubes and of
different sizes, any finite number of axes, hooked parts that have to move in groups, play between
the parts, and the converse for all of them.

What is proved:
* `whole_steps`: a motion in `n` small steps becomes a walk of whole steps between the rounded
  ends. It takes at most two whole steps for every axis and small step. In a small step each part
  moves by at most one cell along every axis, and any two cells of different parts keep one side on
  which they are apart. The number of parts can be infinite, and the rules can be other than those
  of solids, as long as they ask parts to stay whole numbers of cells ahead of each other.
* `glide_whole_steps`: the same for every continuous motion of finitely many parts, without a
  count.
* `step_slides` and `walk_ride`, the converse: a whole step of solids is a continuous slide, and
  every arrangement on the way is legal.
* `glide_iff_whole`: continuous motion and whole steps join exactly the same whole arrangements.
  `glide_iff_rounded` says the same for ends that are not whole. They are rounded down first.
* `single_steps` and `glide_iff_single`: if every part that moves is a rectangular block, steps of
  single blocks are enough. A group step becomes at most one step for every block. The fixed parts
  can have any shape.
* `hook_together` and `hook_needs_groups`: two hooked parts in the plane for which groups are
  needed. Neither can move alone, and both together can.
* `play_steps`, `glide_play` and `play_iff_whole`: the same with play. A cell is `N` units wide, and
  every cell is trimmed so that there is a gap of `r` units between neighbours. If one gap for every
  moving part and one more add up to less than `N`, then motion with play joins exactly the whole
  arrangements that whole steps join without play. With cells of 10 mm and gaps of 0.4 mm this
  covers up to 23 moving parts.
* `printed_iff_whole`: the same for printed parts, which are trimmed only on their outside. A part
  made of fine cubes stays inside its full cells and contains its trimmed cells. Nothing else is
  asked of its shape, and every part can have its own trim. `play_between` says the same for every
  rule between full cells and trimmed cells.

Parts that do not move in the motion, like the box, do not move in the steps. Shapes can be
infinite, like the outside of a box. In `whole_steps` the parts can slide along the real numbers,
along the whole numbers, or along a grid as fine as you like. Continuous motion needs a line without
gaps. The real numbers are such a line, and they are built here from fractions.

How the proof works. Two cells that do not overlap are at least one cell apart along some axis.
Rounding every place down keeps this, because it keeps the order and commutes with whole shifts.
When the rounded arrangement changes, every part first drops to the lower of its two places and
then rises, one axis at a time. What keeps two cells apart lives on a single axis, and each axis is
taken whole from one of the two ends. So nothing collides in between.

Why a continuous motion splits into small steps. Two cells that overlap along an axis at some time
still overlap along it a little before and after. For two parts and one axis, one short stretch of
time serves all their cells at once. So near every time, any two cells of different parts keep a
side on which they are apart. Time has no gaps, so finitely many such short stretches lead from the
start to the end.

Blocks go one at a time because the block that is furthest ahead has nothing of its own group in
its way. The proof of Lemma 13 named above puts its squares in the same order.

With play a part can sit a little short of its whole place, and rounding down can go wrong. So all
places along an axis are first shifted by the same amount. A shift is spoiled by a part if the play
could carry the part from there into the next cell. Take the shifts by no gap, one gap, two gaps and
so on, one more than there are moving parts. Every part spoils at most one of them, so one is good
for all parts. A printed part has at least the room of its full cells and at most the room of its
trimmed cells. Both reach the same whole arrangements, so the printed part does too.

This file covers sliding only. Parts with play can also tilt a little, and that is not covered. The
fixed parts sit at whole places. The file says which arrangements can be reached. It does not cover
turning, the number of steps for a continuous motion, travel distance, or the loops and the shape of
the space of arrangements.
-/

namespace GridMotion

variable {P A T : Type}

/-! ### The line along which parts slide -/

/-- A line has an order, a zero and shifts by whole cells, and every point has a whole part. On
the real line the whole part is the floor. -/
class Line (T : Type) where
  le : T → T → Prop
  le_trans : ∀ {r s t}, le r s → le s t → le r t
  zero : T
  shift : T → Int → T
  shift_zero : ∀ t, shift t 0 = t
  shift_shift : ∀ t m n, shift (shift t m) n = shift t (m + n)
  shift_mono : ∀ {s t} n, le s t → le (shift s n) (shift t n)
  shift_le : ∀ t {m n}, m ≤ n → le (shift t m) (shift t n)
  whole : T → Int
  whole_zero : whole zero = 0
  whole_mono : ∀ {s t}, le s t → whole s ≤ whole t
  whole_shift : ∀ t n, whole (shift t n) = whole t + n

open Line

/-- The whole numbers are a line. -/
instance : Line Int where
  le := (· ≤ ·)
  le_trans := Int.le_trans
  zero := 0
  shift := (· + ·)
  shift_zero := Int.add_zero
  shift_shift := Int.add_assoc
  shift_mono := fun n h => Int.add_le_add_right h n
  shift_le := fun t _ _ h => Int.add_le_add_left h t
  whole := id
  whole_zero := rfl
  whole_mono := id
  whole_shift := fun _ _ => rfl

/-- The same line with cells of `N + 1` units. For the whole numbers this is a fine grid. -/
def Coarse (_ : Nat) (T : Type) : Type := T

instance [Line T] (N : Nat) : Line (Coarse N T) where
  le := le (T := T)
  le_trans := le_trans (T := T)
  zero := zero (T := T)
  shift := fun t n => shift (T := T) t ((N + 1 : Int) * n)
  shift_zero := fun t => by
    show shift (T := T) t ((N + 1 : Int) * 0) = t
    rw [Int.mul_zero, shift_zero]
  shift_shift := fun t m n => by
    show shift (T := T) (shift t ((N + 1 : Int) * m)) ((N + 1 : Int) * n) =
      shift (T := T) t ((N + 1 : Int) * (m + n))
    rw [shift_shift, Int.mul_add]
  shift_mono := fun _ h => shift_mono (T := T) _ h
  shift_le := fun t _ _ h => shift_le (T := T) t (Int.mul_le_mul_of_nonneg_left h (by omega))
  whole := fun t => whole (T := T) t / (N + 1 : Int)
  whole_zero := by
    show whole (T := T) zero / (N + 1 : Int) = 0
    rw [whole_zero, Int.zero_ediv]
  whole_mono := fun {s t} h => by
    show whole (T := T) s / (N + 1 : Int) ≤ whole (T := T) t / (N + 1 : Int)
    exact Int.ediv_le_ediv (by omega) (whole_mono h)
  whole_shift := fun t n => by
    show whole (T := T) (shift t ((N + 1 : Int) * n)) / (N + 1 : Int) =
      whole (T := T) t / (N + 1 : Int) + n
    rw [whole_shift, Int.add_mul_ediv_left _ _ (by omega)]

/-- The point of the line at the whole number `n`. -/
def mark [Line T] (n : Int) : T := shift zero n

/-- At most one cell apart. -/
def Near [Line T] (s t : T) : Prop := le s (shift t 1) ∧ le t (shift s 1)

/-! ### Puzzles -/

/-- A bond says that along one axis one part stays at least `gap` cells ahead of another. The gap
can be negative. -/
structure Bond (P A : Type) where
  back : P
  front : P
  axis : A
  gap : Int

/-- The bond holds in the arrangement `a`. An arrangement gives every part its place along every
axis. -/
def Bond.Holds [Line T] (b : Bond P A) (a : P → A → T) : Prop :=
  le (shift (a b.back b.axis) b.gap) (a b.front b.axis)

/-- The rules of a puzzle are a collection of demands. A demand lists bonds, and at least one of
them has to hold. -/
abbrev Rules (P A : Type) := (Bond P A → Prop) → Prop

/-- Every demand is met. -/
def Legal [Line T] (R : Rules P A) (a : P → A → T) : Prop :=
  ∀ D, R D → ∃ b, D b ∧ b.Holds a

/-- Every demand is met by a bond that holds in both arrangements. -/
def Joint [Line T] (R : Rules P A) (a a' : P → A → T) : Prop :=
  ∀ D, R D → ∃ b, D b ∧ b.Holds a ∧ b.Holds a'

/-- The rules for solids made of unit cubes. A shape says which cells belong to a part, and it may
be infinite, like the outside of a box. Any two cells of different parts need an axis along which
one of them is a whole cell ahead of the other. Faces may touch. -/
def solids (shape : P → (A → Int) → Prop) : Rules P A := fun D =>
  ∃ p q c d, p ≠ q ∧ shape p c ∧ shape q d ∧ D = fun b =>
    (b.back = p ∧ b.front = q ∧ b.gap = c b.axis + 1 - d b.axis) ∨
    (b.back = q ∧ b.front = p ∧ b.gap = d b.axis + 1 - c b.axis)

/-! ### Two kinds of motion -/

/-- A motion in `n` small steps. All parts in `M` may move at once. In a small step no part moves
by more than one cell, and every demand is met by one bond that holds before and after. Parts
outside `M`, like the box, stay where they are. -/
inductive Motion [Line T] (R : Rules P A) (M : P → Prop) (a : P → A → T) :
    Nat → (P → A → T) → Prop
  | stay : Legal R a → Motion R M a 0 a
  | small {n b c} : Motion R M a n b → Joint R b c → (∀ p x, Near (b p x) (c p x)) →
      (∀ p, ¬ M p → c p = b p) → Motion R M a (n + 1) c

/-- A whole step. A group of parts in `M` slides by one cell along one axis. -/
def Step (M : P → Prop) (g h : P → A → Int) : Prop :=
  ∃ (S : P → Prop) (x : A) (e : Int), (e = 1 ∨ e = -1) ∧ (∃ p, S p) ∧ (∀ p, S p → M p) ∧
    (∀ p, S p → h p x = g p x + e) ∧ ∀ p y, (S p → y ≠ x) → h p y = g p y

/-- A walk of `n` steps of the kind `E`. It stops only at legal arrangements. -/
inductive Walk (R : Rules P A) (E : (P → A → Int) → (P → A → Int) → Prop) (g : P → A → Int) :
    Nat → (P → A → Int) → Prop
  | stay : Legal R g → Walk R E g 0 g
  | step {n h k} : Walk R E g n h → E h k → Legal R k → Walk R E g (n + 1) k

/-- Every place rounded down to its whole part. -/
def wholes [Line T] (a : P → A → T) : P → A → Int := fun p x => whole (a p x)

/-- A whole arrangement placed on the line. -/
def marks [Line T] (g : P → A → Int) : P → A → T := fun p x => mark (g p x)

/-! ### Rounding keeps every bond -/

theorem whole_mark [Line T] (n : Int) : whole (mark n : T) = n := by
  unfold mark
  rw [whole_shift, whole_zero, Int.zero_add]

theorem wholes_marks [Line T] (g : P → A → Int) : wholes (marks g : P → A → T) = g := by
  funext p x
  exact whole_mark _

/-- Rounding is monotone and commutes with whole shifts, so it keeps bonds with whole gaps. -/
theorem Bond.Holds.whole [Line T] {b : Bond P A} {a : P → A → T} (h : b.Holds a) :
    b.Holds (wholes a) := by
  have r := whole_mono h
  rw [whole_shift] at r
  exact r

theorem Legal.whole [Line T] {R : Rules P A} {a : P → A → T} (ok : Legal R a) :
    Legal R (wholes a) := fun D hD =>
  let ⟨b, hb, h⟩ := ok D hD
  ⟨b, hb, h.whole⟩

theorem Joint.whole [Line T] {R : Rules P A} {a b : P → A → T} (j : Joint R a b) :
    Joint R (wholes a) (wholes b) := fun D hD =>
  let ⟨b, hb, h, h'⟩ := j D hD
  ⟨b, hb, h.whole, h'.whole⟩

theorem Near.whole [Line T] {s t : T} (h : Near s t) :
    whole s ≤ whole t + 1 ∧ whole t ≤ whole s + 1 := by
  have u := whole_mono h.1
  have v := whole_mono h.2
  rw [whole_shift] at u v
  exact ⟨u, v⟩

/-! ### One axis at a time -/

theorem Walk.trans {R : Rules P A} {E : (P → A → Int) → (P → A → Int) → Prop} {g h k : P → A → Int}
    {m n : Nat} (u : Walk R E g m h) (v : Walk R E h n k) : Walk R E g (m + n) k := by
  induction v with
  | stay _ => exact u
  | step _ e ok ih => exact .step ih e ok

open Classical in
/-- The arrangement in which the axes in `l` are taken from `h` and the others from `g`. -/
noncomputable def mix (g h : P → A → Int) (l : List A) : P → A → Int :=
  fun p x => if x ∈ l then h p x else g p x

/-- A bond lives on one axis, and that axis comes from one end. So every mixture is legal. -/
theorem mix_legal {R : Rules P A} {g h : P → A → Int} (j : Joint R g h) (l : List A) :
    Legal R (mix g h l) := by
  intro D hD
  obtain ⟨b, hb, hg, hh⟩ := j D hD
  refine ⟨b, hb, ?_⟩
  show mix g h l b.back b.axis + b.gap ≤ mix g h l b.front b.axis
  unfold mix
  by_cases m : b.axis ∈ l
  · simpa only [if_pos m] using hh
  · simpa only [if_neg m] using hg

/-- If all changes are zero or all are `e`, one whole step for every axis is enough. -/
theorem phase {R : Rules P A} {M : P → Prop} {g h : P → A → Int} {e : Int}
    (unit : e = 1 ∨ e = -1) (j : Joint R g h) (near : ∀ p x, h p x = g p x ∨ h p x = g p x + e)
    (still : ∀ p, ¬ M p → h p = g p) :
    ∀ l : List A, ∃ k, k ≤ l.length ∧ Walk R (Step M) g k (mix g h l)
  | [] => by
    have e : mix g h [] = g := by
      funext p x
      simp [mix]
    refine ⟨0, Nat.le_refl _, ?_⟩
    have ok := mix_legal j []
    rw [e] at ok ⊢
    exact .stay ok
  | x :: l => by
    obtain ⟨k, small, w⟩ := phase unit j near still l
    have other : ∀ p y, y ≠ x → mix g h (x :: l) p y = mix g h l p y := by
      intro p y yx
      unfold mix
      by_cases m : y ∈ l
      · rw [if_pos m, if_pos (List.mem_cons_of_mem x m)]
      · rw [if_neg m, if_neg fun c => (List.mem_cons.1 c).elim yx m]
    by_cases some : ∃ p, mix g h (x :: l) p x ≠ mix g h l p x
    · refine ⟨k + 1, Nat.succ_le_succ small, .step w ?_ (mix_legal j _)⟩
      have fresh : ∀ p, mix g h (x :: l) p x ≠ mix g h l p x →
          mix g h (x :: l) p x = h p x ∧ mix g h l p x = g p x := by
        intro p ne
        unfold mix at ne ⊢
        rw [if_pos (List.mem_cons_self x l)] at ne ⊢
        by_cases m : x ∈ l
        · exact absurd (if_pos m).symm ne
        · exact ⟨rfl, if_neg m⟩
      refine ⟨fun p => mix g h (x :: l) p x ≠ mix g h l p x, x, e, unit, some, ?_, ?_, ?_⟩
      · intro p ne
        by_cases m : M p
        · exact m
        · obtain ⟨u, v⟩ := fresh p ne
          exact absurd (by rw [u, v, still p m]) ne
      · intro p ne
        obtain ⟨u, v⟩ := fresh p ne
        rw [u, v] at ne ⊢
        exact (near p x).resolve_left ne
      · intro p y c
        by_cases yx : y = x
        · subst yx
          exact Classical.byContradiction fun ne => c ne rfl
        · exact other p y yx
    · have same : mix g h (x :: l) = mix g h l := by
        funext p y
        by_cases yx : y = x
        · subst yx
          exact Classical.byContradiction fun ne => some ⟨p, ne⟩
        · exact other p y yx
      rw [same]
      exact ⟨k, Nat.le_succ_of_le small, w⟩

theorem mix_all {g h : P → A → Int} {axes : List A} (all : ∀ x, x ∈ axes) : mix g h axes = h := by
  funext p x
  exact if_pos (all x)

/-- Whole arrangements at most one cell apart that share a bond for every demand. First every part
drops to the lower of its two places, then it rises. -/
theorem connect {R : Rules P A} {M : P → Prop} {axes : List A} (all : ∀ x, x ∈ axes)
    {g h : P → A → Int} (j : Joint R g h)
    (near : ∀ p x, g p x ≤ h p x + 1 ∧ h p x ≤ g p x + 1) (still : ∀ p, ¬ M p → h p = g p) :
    ∃ k, k ≤ 2 * axes.length ∧ Walk R (Step M) g k h := by
  let m : P → A → Int := fun p x => min (g p x) (h p x)
  have keep : ∀ b : Bond P A, b.Holds g → b.Holds h → b.Holds m := by
    intro b u v
    have u : g b.back b.axis + b.gap ≤ g b.front b.axis := u
    have v : h b.back b.axis + b.gap ≤ h b.front b.axis := v
    show min (g b.back b.axis) (h b.back b.axis) + b.gap ≤ min (g b.front b.axis) (h b.front b.axis)
    omega
  have gm : Joint R g m := fun D hD =>
    let ⟨b, hb, u, v⟩ := j D hD
    ⟨b, hb, u, keep b u v⟩
  have mh : Joint R m h := fun D hD =>
    let ⟨b, hb, u, v⟩ := j D hD
    ⟨b, hb, keep b u v, v⟩
  have sm : ∀ p, ¬ M p → m p = g p := by
    intro p np
    funext x
    show min (g p x) (h p x) = g p x
    rw [still p np]
    omega
  obtain ⟨i, si, wi⟩ := phase (M := M) (e := -1) (Or.inr rfl) gm
    (fun p x => by
      show min (g p x) (h p x) = g p x ∨ min (g p x) (h p x) = g p x + -1
      have := near p x
      omega) sm axes
  obtain ⟨k, sk, wk⟩ := phase (M := M) (e := 1) (Or.inl rfl) mh
    (fun p x => by
      show h p x = min (g p x) (h p x) ∨ h p x = min (g p x) (h p x) + 1
      have := near p x
      omega) (fun p np => by rw [sm p np, still p np]) axes
  rw [mix_all all] at wi wk
  exact ⟨i + k, by omega, wi.trans wk⟩

/-! ### The main theorem -/

/-- **Whole steps are enough.** A motion in `n` small steps, with many parts moving at once, can be
replaced by a walk of whole steps between the rounded ends. At most two whole steps for every axis
are needed for each small step. Parts that never move in the motion never move in the walk. -/
theorem whole_steps [Line T] {axes : List A} (all : ∀ x, x ∈ axes) {R : Rules P A}
    {M : P → Prop} {a b : P → A → T} {n : Nat} (motion : Motion R M a n b) :
    ∃ k, k ≤ 2 * axes.length * n ∧ Walk R (Step M) (wholes a) k (wholes b) := by
  induction motion with
  | stay ok => exact ⟨0, Nat.zero_le _, .stay ok.whole⟩
  | small _ j near still ih =>
    obtain ⟨i, si, wi⟩ := ih
    obtain ⟨k, sk, wk⟩ := connect (M := M) all j.whole (fun p x => (near p x).whole)
      (fun p np => by funext x; show whole _ = whole _; rw [still p np])
    exact ⟨i + k, by rw [Nat.mul_succ]; omega, wi.trans wk⟩

/-- The same statement between two whole arrangements. -/
theorem whole_steps_between [Line T] {axes : List A} (all : ∀ x, x ∈ axes) {R : Rules P A}
    {M : P → Prop} {g h : P → A → Int} {n : Nat}
    (motion : Motion R M (marks g : P → A → T) n (marks h)) :
    ∃ k, k ≤ 2 * axes.length * n ∧ Walk R (Step M) g k h := by
  have w := whole_steps all motion
  rwa [wholes_marks, wholes_marks] at w

/-! ### What the rules for solids say -/

theorem shift_le_shift [Line T] (s t : T) (m n : Int) :
    le (shift s m) (shift t n) ↔ le (shift s (m - n)) t := by
  constructor
  · intro h
    have r := shift_mono (-n) h
    rwa [shift_shift, shift_shift, Int.add_right_neg, shift_zero, ← Int.sub_eq_add_neg] at r
  · intro h
    have r := shift_mono n h
    rwa [shift_shift, Int.sub_add_cancel] at r

/-- Legal means that for any two cells of different parts there is an axis along which the far side
of one cell is not beyond the near side of the other. Their insides are then disjoint. -/
theorem legal_solids [Line T] {shape : P → (A → Int) → Prop} {a : P → A → T} :
    Legal (solids shape) a ↔ ∀ p q c d, p ≠ q → shape p c → shape q d →
      ∃ x, le (shift (a p x) (c x + 1)) (shift (a q x) (d x)) ∨
        le (shift (a q x) (d x + 1)) (shift (a p x) (c x)) := by
  constructor
  · intro ok p q c d ne hc hd
    obtain ⟨⟨i, j, x, k⟩, ⟨e, e', r⟩ | ⟨e, e', r⟩, h⟩ := ok _ ⟨p, q, c, d, ne, hc, hd, rfl⟩
    · simp only at e e' r
      subst e e' r
      exact ⟨x, Or.inl ((shift_le_shift _ _ _ _).2 h)⟩
    · simp only at e e' r
      subst e e' r
      exact ⟨x, Or.inr ((shift_le_shift _ _ _ _).2 h)⟩
  · rintro ok D ⟨p, q, c, d, ne, hc, hd, rfl⟩
    obtain ⟨x, h | h⟩ := ok p q c d ne hc hd
    · exact ⟨⟨p, q, x, _⟩, Or.inl ⟨rfl, rfl, rfl⟩, (shift_le_shift _ _ _ _).1 h⟩
    · exact ⟨⟨q, p, x, _⟩, Or.inr ⟨rfl, rfl, rfl⟩, (shift_le_shift _ _ _ _).1 h⟩

/-- In a whole arrangement legal means that no two parts use the same cell of space. -/
theorem legal_whole {shape : P → (A → Int) → Prop} {g : P → A → Int} :
    Legal (solids shape) g ↔ ∀ p q c d, p ≠ q → shape p c → shape q d →
      ¬ ∀ x, g p x + c x = g q x + d x := by
  rw [legal_solids]
  constructor
  · intro ok p q c d ne hc hd same
    obtain ⟨x, h⟩ := ok p q c d ne hc hd
    have h : g p x + (c x + 1) ≤ g q x + d x ∨ g q x + (d x + 1) ≤ g p x + c x := h
    have := same x
    omega
  · intro ok p q c d ne hc hd
    refine Classical.byContradiction fun no => ok p q c d ne hc hd fun x => ?_
    have h : ¬ (g p x + (c x + 1) ≤ g q x + d x ∨ g q x + (d x + 1) ≤ g p x + c x) :=
      fun h => no ⟨x, h⟩
    omega

/-! ### Whole steps are continuous slides -/

/-- In a whole step of solids every two cells of different parts keep a side on which they are
apart. To change sides along one axis they would have to move by two cells. -/
theorem step_joint {shape : P → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int}
    (step : Step M g h) (ok : Legal (solids shape) g) (ok' : Legal (solids shape) h) :
    Joint (solids shape) g h := by
  obtain ⟨S, x, e, unit, _, _, go, rest⟩ := step
  rintro D ⟨p, q, c, d, ne, hc, hd, rfl⟩
  have moved : ∀ r, h r x = g r x ∨ h r x = g r x + e := fun r => by
    by_cases s : S r
    · exact Or.inr (go r s)
    · exact Or.inl (rest r x fun s' => absurd s' s)
  have same : ∀ r y, y ≠ x → h r y = g r y := fun r y yx => rest r y fun _ => yx
  have mk : ∀ y, (g p y + (c y + 1 - d y) ≤ g q y ∧ h p y + (c y + 1 - d y) ≤ h q y) ∨
      (g q y + (d y + 1 - c y) ≤ g p y ∧ h q y + (d y + 1 - c y) ≤ h p y) →
      ∃ b : Bond P A, ((b.back = p ∧ b.front = q ∧ b.gap = c b.axis + 1 - d b.axis) ∨
        (b.back = q ∧ b.front = p ∧ b.gap = d b.axis + 1 - c b.axis)) ∧ b.Holds g ∧ b.Holds h :=
    fun y t => t.elim (fun t => ⟨⟨p, q, y, _⟩, Or.inl ⟨rfl, rfl, rfl⟩, t⟩)
      (fun t => ⟨⟨q, p, y, _⟩, Or.inr ⟨rfl, rfl, rfl⟩, t⟩)
  obtain ⟨y, u⟩ := legal_solids.1 ok p q c d ne hc hd
  obtain ⟨z, v⟩ := legal_solids.1 ok' p q c d ne hc hd
  have u : g p y + (c y + 1) ≤ g q y + d y ∨ g q y + (d y + 1) ≤ g p y + c y := u
  have v : h p z + (c z + 1) ≤ h q z + d z ∨ h q z + (d z + 1) ≤ h p z + c z := v
  by_cases yx : y = x
  · by_cases zx : z = x
    · subst yx zx
      have := moved p
      have := moved q
      exact mk z (by omega)
    · have := same p z zx
      have := same q z zx
      exact mk z (by omega)
  · have := same p y yx
    have := same q y yx
    exact mk y (by omega)

open Classical in
/-- The group `S` is under way along the axis `x` and has moved by `t` so far. -/
noncomputable def slide [Line T] (g : P → A → Int) (S : P → Prop) (x : A) (t : T) : P → A → T :=
  fun p y => if S p ∧ y = x then shift t (g p y) else mark (g p y)

/-- `t` lies between zero and the whole number `e`. -/
def Between [Line T] (e : Int) (t : T) : Prop :=
  (le zero t ∧ le t (mark e)) ∨ (le (mark e) t ∧ le t zero)

theorem shift_mark [Line T] (m n : Int) : shift (mark m : T) n = mark (m + n) :=
  shift_shift _ _ _

/-- A bond that holds before and after a slide holds all the way. -/
theorem slide_holds [Line T] {g h : P → A → Int} {S : P → Prop} {x : A} {e : Int}
    (go : ∀ p, S p → h p x = g p x + e) (rest : ∀ p y, (S p → y ≠ x) → h p y = g p y)
    {b : Bond P A} (u : b.Holds g) (v : b.Holds h) {t : T} (on : Between e t) :
    b.Holds (slide g S x t) := by
  obtain ⟨p, q, y, k⟩ := b
  have u : g p y + k ≤ g q y := u
  have v : h p y + k ≤ h q y := v
  show le (shift (slide g S x t p y) k) (slide g S x t q y)
  have low : ∀ m n : Int, m ≤ n → m ≤ e + n → le (mark m) (shift t n) := by
    intro m n i j
    rcases on with ⟨o, _⟩ | ⟨o, _⟩
    · exact le_trans (shift_le _ i) (shift_mono n o)
    · have r := shift_mono n o
      rw [shift_mark] at r
      exact le_trans (shift_le _ j) r
  have high : ∀ m n : Int, m ≤ n → e + m ≤ n → le (shift t m) (mark n) := by
    intro m n i j
    rcases on with ⟨_, o⟩ | ⟨_, o⟩
    · have r := shift_mono m o
      rw [shift_mark] at r
      exact le_trans r (shift_le _ j)
    · exact le_trans (shift_mono m o) (shift_le _ i)
  unfold slide
  by_cases yx : y = x
  · subst yx
    by_cases sp : S p <;> by_cases sq : S q
    · rw [if_pos ⟨sp, rfl⟩, if_pos ⟨sq, rfl⟩, shift_shift]
      exact shift_le _ u
    · rw [if_pos ⟨sp, rfl⟩, if_neg fun c => sq c.1, shift_shift]
      rw [go p sp, rest q y fun s => absurd s sq] at v
      exact high _ _ u (by omega)
    · rw [if_neg fun c => sp c.1, if_pos ⟨sq, rfl⟩, shift_mark]
      rw [go q sq, rest p y fun s => absurd s sp] at v
      exact low _ _ u (by omega)
    · rw [if_neg fun c => sp c.1, if_neg fun c => sq c.1, shift_mark]
      exact shift_le _ u
  · rw [if_neg fun c => yx c.2, if_neg fun c => yx c.2, shift_mark]
    exact shift_le _ u

theorem slide_start [Line T] (g : P → A → Int) (S : P → Prop) (x : A) :
    slide g S x (zero : T) = marks g := by
  funext p y
  exact ite_self _

theorem slide_end [Line T] {g h : P → A → Int} {S : P → Prop} {x : A} {e : Int}
    (go : ∀ p, S p → h p x = g p x + e) (rest : ∀ p y, (S p → y ≠ x) → h p y = g p y) :
    slide g S x (mark e : T) = marks h := by
  funext p y
  unfold slide marks
  by_cases c : S p ∧ y = x
  · obtain ⟨s, rfl⟩ := c
    rw [if_pos ⟨s, rfl⟩, shift_mark, go p s, Int.add_comm]
  · rw [if_neg c, rest p y fun s yx => c ⟨s, yx⟩]

/-- **The converse.** A whole step of solids between legal arrangements is a continuous slide. The
group moves from zero to `e`, and every arrangement on the way is legal. -/
theorem step_slides [Line T] {shape : P → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int}
    (step : Step M g h) (ok : Legal (solids shape) g) (ok' : Legal (solids shape) h) :
    ∃ (S : P → Prop) (x : A) (e : Int), (e = 1 ∨ e = -1) ∧ (∀ p, S p → M p) ∧
      slide g S x (zero : T) = marks g ∧ slide g S x (mark e : T) = marks h ∧
      ∀ t : T, Between e t → Legal (solids shape) (slide g S x t) := by
  have j := step_joint step ok ok'
  obtain ⟨S, x, e, unit, _, mov, go, rest⟩ := step
  refine ⟨S, x, e, unit, mov, slide_start g S x, slide_end go rest, fun t on D hD => ?_⟩
  obtain ⟨b, hb, u, v⟩ := j D hD
  exact ⟨b, hb, slide_holds go rest u v on⟩

theorem Walk.legal {R : Rules P A} {E : (P → A → Int) → (P → A → Int) → Prop} {g h : P → A → Int}
    {n : Nat} : Walk R E g n h → Legal R h
  | .stay ok => ok
  | .step _ _ ok => ok

theorem Bond.Holds.marks [Line T] {b : Bond P A} {g : P → A → Int} (h : b.Holds g) :
    b.Holds (marks g : P → A → T) := by
  show le (shift (mark _) _) (mark _)
  rw [shift_mark]
  exact shift_le _ h

/-- A walk of whole steps of solids is also a motion in small steps. -/
theorem walk_motion [Line T] {shape : P → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int}
    {k : Nat} (walk : Walk (solids shape) (Step M) g k h) :
    Motion (solids shape) M (marks g : P → A → T) k (marks h) := by
  induction walk with
  | stay ok => exact .stay fun D hD => let ⟨b, hb, u⟩ := ok D hD; ⟨b, hb, u.marks⟩
  | step w s ok ih =>
    have j := step_joint s w.legal ok
    obtain ⟨S, x, e, unit, _, mov, go, rest⟩ := s
    refine .small ih (fun D hD => let ⟨b, hb, u, v⟩ := j D hD; ⟨b, hb, u.marks, v.marks⟩) ?_ ?_
    · intro p y
      show le (mark _) (shift (mark _) 1) ∧ le (mark _) (shift (mark _) 1)
      rw [shift_mark, shift_mark]
      by_cases c : S p ∧ y = x
      · obtain ⟨sp, rfl⟩ := c
        have := go p sp
        exact ⟨shift_le _ (by omega), shift_le _ (by omega)⟩
      · have := rest p y fun sp yx => c ⟨sp, yx⟩
        exact ⟨shift_le _ (by omega), shift_le _ (by omega)⟩
    · intro p np
      funext y
      exact congrArg mark (rest p y fun sp => absurd (mov p sp) np)

/-- For solids, small steps and whole steps join the same whole arrangements. -/
theorem small_iff_whole [Line T] {axes : List A} (all : ∀ x, x ∈ axes)
    {shape : P → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int} :
    (∃ n, Motion (solids shape) M (marks g : P → A → T) n (marks h)) ↔
      ∃ k, Walk (solids shape) (Step M) g k h :=
  ⟨fun ⟨_, m⟩ => let ⟨k, _, w⟩ := whole_steps_between all m; ⟨k, w⟩, fun ⟨k, w⟩ => ⟨k, walk_motion w⟩⟩

/-! ### Continuous motion -/

/-- `s` comes before `t`. -/
def lt [Line T] (s t : T) : Prop := ¬ le t s

/-- A line like the real numbers. It has no gaps, and it can be turned around. -/
class Continuum (T : Type) extends Line T where
  antisymm : ∀ {s t}, le s t → le t s → s = t
  total : ∀ s t, le s t ∨ le t s
  dense : ∀ {s t}, ¬ le t s → ∃ r, ¬ le r s ∧ ¬ le t r
  sup : ∀ S : T → Prop, (∃ t, S t) → (∃ u, ∀ t, S t → le t u) →
    ∃ m, (∀ t, S t → le t m) ∧ ∀ u, (∀ t, S t → le t u) → le m u
  floor_le : ∀ t, le (shift zero (whole t)) t
  neg : T → T
  neg_neg : ∀ t, neg (neg t) = t
  neg_le : ∀ {s t}, le s t → le (neg t) (neg s)
  neg_zero : neg zero = zero
  neg_shift : ∀ t n, neg (shift t n) = shift (neg t) (-n)

open Continuum (total dense antisymm floor_le neg neg_neg neg_le neg_zero neg_shift)

/-- Larger cells on a line without gaps. -/
instance [Continuum T] (N : Nat) : Continuum (Coarse N T) where
  antisymm := antisymm (T := T)
  total := total (T := T)
  dense := dense (T := T)
  sup := Continuum.sup (T := T)
  floor_le := fun t => by
    show le (T := T) (shift zero ((N + 1 : Int) * (whole (T := T) t / (N + 1 : Int)))) t
    exact le_trans (shift_le _ (Int.mul_ediv_self_le (by omega))) (floor_le _)
  neg := neg (T := T)
  neg_neg := neg_neg (T := T)
  neg_le := neg_le (T := T)
  neg_zero := neg_zero (T := T)
  neg_shift := fun t n => by
    show neg (T := T) (shift t ((N + 1 : Int) * n)) =
      shift (T := T) (neg (T := T) t) ((N + 1 : Int) * -n)
    rw [neg_shift, Int.mul_neg]

theorem le_self [Line T] (t : T) : le t t := by
  have h := shift_le t (Int.le_refl 0)
  rwa [shift_zero] at h

theorem lt_of_lt_le [Line T] {r s t : T} (h : lt r s) (i : le s t) : lt r t :=
  fun c => h (le_trans i c)

theorem lt_of_le_lt [Line T] {r s t : T} (h : le r s) (i : lt s t) : lt r t :=
  fun c => i (le_trans c h)

theorem le_of_lt [Continuum T] {s t : T} (h : lt s t) : le s t := (total s t).resolve_right h

theorem shift_up [Line T] (t : T) : lt t (shift t 1) := fun c => by
  have := whole_mono c
  rw [whole_shift] at this
  omega

theorem shift_down [Line T] (t : T) : lt (shift t (-1)) t := fun c => by
  have := whole_mono c
  rw [whole_shift] at this
  omega

/-- `Q` holds at all points close to `t`. -/
def Around [Line T] (t : T) (Q : T → Prop) : Prop :=
  ∃ l r, lt l t ∧ lt t r ∧ ∀ w, lt l w → lt w r → Q w

theorem Around.mono [Line T] {t : T} {Q Q' : T → Prop} (h : Around t Q) (i : ∀ w, Q w → Q' w) :
    Around t Q' :=
  let ⟨l, r, hl, hr, q⟩ := h
  ⟨l, r, hl, hr, fun w a b => i w (q w a b)⟩

theorem Around.and [Continuum T] {t : T} {Q Q' : T → Prop} (h : Around t Q) (h' : Around t Q') :
    Around t fun w => Q w ∧ Q' w := by
  obtain ⟨l, r, hl, hr, q⟩ := h
  obtain ⟨l', r', hl', hr', q'⟩ := h'
  obtain ⟨m, hm, i, i'⟩ : ∃ m, lt m t ∧ le l m ∧ le l' m :=
    (total l l').elim (fun c => ⟨l', hl', c, le_self _⟩) fun c => ⟨l, hl, le_self _, c⟩
  obtain ⟨n, hn, j, j'⟩ : ∃ n, lt t n ∧ le n r ∧ le n r' :=
    (total r r').elim (fun c => ⟨r, hr, le_self _, c⟩) fun c => ⟨r', hr', c, le_self _⟩
  exact ⟨m, n, hm, hn, fun w a b => ⟨q w (lt_of_le_lt i a) (lt_of_lt_le b j),
    q' w (lt_of_le_lt i' a) (lt_of_lt_le b j')⟩⟩

theorem Around.all [Continuum T] {t : T} {I : Type} {Q : I → T → Prop}
    (h : ∀ i, Around t (Q i)) : ∀ l : List I, Around t fun w => ∀ i, i ∈ l → Q i w
  | [] => ⟨_, _, shift_down t, shift_up t, fun _ _ _ _ c => nomatch c⟩
  | i :: l => ((h i).and (Around.all h l)).mono fun _ c j m =>
      (List.mem_cons.1 m).elim (fun e => e ▸ c.1) (c.2 j)

/-- A place that changes continuously with time. If it is beyond `u` or short of `u` at some time,
then it is so at all times close by. -/
def Continuous [Line T] (f : T → T) : Prop :=
  ∀ t u, (lt u (f t) → Around t fun w => lt u (f w)) ∧
    (lt (f t) u → Around t fun w => lt (f w) u)

/-- A continuous motion from `a` to `b`. It gives every part a place along every axis at every
time. All parts in `M` may move at once and at any speeds. Every arrangement on the way is legal.
The parts may rest before the start and after the end, so the motion is given for all times. -/
def Glide [Line T] (R : Rules P A) (M : P → Prop) (a b : P → A → T) : Prop :=
  ∃ path : T → P → A → T, (∀ p x, Continuous fun t => path t p x) ∧ (∀ t, Legal R (path t)) ∧
    (∀ p, ¬ M p → ∀ t, path t p = a p) ∧ ∃ s e, path s = a ∧ path e = b

/-- Close to the time `t` two moving points satisfy no whole bond that fails at the time `t`. One
short stretch of time serves all whole gaps at once. -/
theorem around_bond [Continuum T] {f g : T → T} (cf : Continuous f) (cg : Continuous g) (t : T) :
    Around t fun w => ∀ k, le (shift (f w) k) (g w) → le (shift (f t) k) (g t) := by
  obtain ⟨k, far, near⟩ : ∃ k, lt (g t) (shift (f t) k) ∧ le (shift (f t) (k - 1)) (g t) := by
    have up : lt (g t) (shift (f t) (whole (g t) - whole (f t) + 1)) := fun c => by
      have := whole_mono c
      rw [whole_shift] at this
      omega
    have low : le (shift (f t) (whole (g t) - whole (f t) - 1)) (g t) :=
      (total _ _).resolve_right fun c => by
        have := whole_mono c
        rw [whole_shift] at this
        omega
    by_cases c : le (shift (f t) (whole (g t) - whole (f t))) (g t)
    · exact ⟨_, up, by rwa [Int.add_sub_cancel]⟩
    · exact ⟨_, c, low⟩
  obtain ⟨u, gu, uf⟩ := dense far
  have uf : lt (shift u (-k)) (f t) := fun c => uf (by
    have r := shift_mono k c
    rwa [shift_shift, Int.add_left_neg, shift_zero] at r)
  refine (((cg t u).2 gu).and ((cf t _).1 uf)).mono fun w c j h => ?_
  refine le_trans (shift_le _ ?_) near
  refine Classical.byContradiction fun big => c.2 ?_
  have r := shift_mono (-k) (le_trans (le_trans (shift_le (f w) (by omega : k ≤ j)) h) (le_of_lt c.1))
  rwa [shift_shift, Int.add_right_neg, shift_zero] at r

theorem around_near [Continuum T] {f : T → T} (cf : Continuous f) (t : T) :
    Around t fun w => Near (f t) (f w) :=
  (((cf t _).1 (shift_down _)).and ((cf t _).2 (shift_up _))).mono fun w c =>
    ⟨by
      have r := shift_mono 1 (le_of_lt c.1)
      rwa [shift_shift, Int.add_left_neg, shift_zero] at r, le_of_lt c.2⟩

/-- Time has no gaps. Something that cannot change within a short time never changes. -/
theorem never_changes [Continuum T] {C : T → Prop} (loc : ∀ t, Around t fun w => C w ↔ C t)
    {s e : T} (start : C s) : C e := by
  have climb : ∀ {C : T → Prop}, (∀ t, Around t fun w => C w ↔ C t) →
      ∀ {s e : T}, le s e → C s → C e := by
    intro C loc s e se start
    let S : T → Prop := fun t => le s t ∧ le t e ∧ ∀ u, le s u → le u t → C u
    have first : S s := ⟨le_self s, se, fun u a b => by
      obtain ⟨l, r, hl, hr, q⟩ := loc s
      exact (q u (lt_of_lt_le hl a) (lt_of_le_lt b hr)).2 start⟩
    obtain ⟨m, above, least⟩ := Continuum.sup S ⟨s, first⟩ ⟨e, fun t h => h.2.1⟩
    obtain ⟨l, r, hl, hr, q⟩ := loc m
    obtain ⟨v, hv, lv⟩ : ∃ v, S v ∧ lt l v := Classical.byContradiction fun no =>
      hl (least l fun t ht => Classical.byContradiction fun c => no ⟨t, ht, c⟩)
    have cm : C m := (q v lv (lt_of_le_lt (above v hv) hr)).1 (hv.2.2 v hv.1 (le_self v))
    have me : le m e := least e fun t h => h.2.1
    by_cases em : le e m
    · exact (q e (lt_of_lt_le hl me) (lt_of_le_lt em hr)).2 cm
    · obtain ⟨n, mn, nr, ne⟩ : ∃ n, lt m n ∧ le n r ∧ le n e :=
        (total r e).elim (fun c => ⟨r, hr, le_self _, c⟩) fun c => ⟨e, em, c, le_self _⟩
      obtain ⟨k, mk, kn⟩ := dense mn
      refine absurd (above k ⟨le_trans (above s first) (le_of_lt mk),
        le_trans (le_of_lt kn) ne, fun u a b => ?_⟩) mk
      by_cases uv : le u v
      · exact hv.2.2 u a uv
      · exact (q u (lt_of_lt_le lv (le_of_lt uv)) (lt_of_lt_le (lt_of_le_lt b kn) nr)).2 cm
  rcases total s e with c | c
  · exact climb loc c start
  · exact Classical.byContradiction fun no =>
      climb (C := fun t => ¬ C t) (fun t => (loc t).mono fun _ i => not_congr i) c no start

/-- **Every continuous motion of finitely many parts splits into small steps.** -/
theorem glide_motion [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {R : Rules P A} {M : P → Prop} {a b : P → A → T} (glide : Glide R M a b) :
    ∃ n, Motion R M a n b := by
  obtain ⟨path, cont, ok, still, s, e, rfl, rfl⟩ := glide
  have loc : ∀ t, Around t fun w => Joint R (path t) (path w) ∧
      ∀ p x, Near (path t p x) (path w p x) := by
    intro t
    have bonds := Around.all (fun p => Around.all (fun q => Around.all (fun x =>
      around_bond (cont p x) (cont q x) t) axes) parts) parts
    have nears := Around.all (fun p => Around.all (fun x => around_near (cont p x) t) axes) parts
    refine (bonds.and nears).mono fun w c => ⟨fun D hD => ?_, fun p x => c.2 p (allp p) x (all x)⟩
    obtain ⟨b, hb, h⟩ := ok w D hD
    exact ⟨b, hb, c.1 b.back (allp _) b.front (allp _) b.axis (all _) b.gap h, h⟩
  refine never_changes (C := fun t => ∃ n, Motion R M (path s) n (path t))
    (fun t => (loc t).mono fun w c => ⟨fun ⟨n, m⟩ => ?_, fun ⟨n, m⟩ => ?_⟩) ⟨0, .stay (ok s)⟩
  · exact ⟨n + 1, .small m (fun D hD => let ⟨b, hb, u, v⟩ := c.1 D hD; ⟨b, hb, v, u⟩)
      (fun p x => (c.2 p x).symm) fun p np => (still p np _).trans (still p np _).symm⟩
  · exact ⟨n + 1, .small m c.1 c.2 fun p np => (still p np _).trans (still p np _).symm⟩

/-- **Whole steps are enough for continuous motion.** -/
theorem glide_whole_steps [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {R : Rules P A} {M : P → Prop} {a b : P → A → T} (glide : Glide R M a b) :
    ∃ k, Walk R (Step M) (wholes a) k (wholes b) :=
  let ⟨_, m⟩ := glide_motion allp all glide
  let ⟨k, _, w⟩ := whole_steps all m
  ⟨k, w⟩

/-! ### Every walk of whole steps is a continuous motion -/

theorem Around.pull [Continuum T] {f : T → T} (cf : Continuous f) {t : T} {Q : T → Prop}
    (h : Around (f t) Q) : Around t fun w => Q (f w) :=
  let ⟨_, _, hl, hr, q⟩ := h
  (((cf t _).1 hl).and ((cf t _).2 hr)).mono fun _ c => q _ c.1 c.2

theorem Continuous.comp [Continuum T] {f g : T → T} (cf : Continuous f) (cg : Continuous g) :
    Continuous fun t => f (g t) := fun t u =>
  ⟨fun h => ((cf (g t) u).1 h).pull cg, fun h => ((cf (g t) u).2 h).pull cg⟩

theorem continuous_const [Line T] (c : T) : Continuous fun _ : T => c := fun t _ =>
  ⟨fun h => ⟨_, _, shift_down t, shift_up t, fun _ _ _ => h⟩,
    fun h => ⟨_, _, shift_down t, shift_up t, fun _ _ _ => h⟩⟩

theorem continuous_id [Line T] : Continuous fun t : T => t := fun t _ =>
  ⟨fun h => ⟨_, _, h, shift_up t, fun _ a _ => a⟩, fun h => ⟨_, _, shift_down t, h, fun _ _ b => b⟩⟩

theorem continuous_shift [Line T] (n : Int) : Continuous fun t : T => shift t n := by
  have right : ∀ {s t : T} {n : Int}, le s (shift t n) ↔ le (shift s (-n)) t := by
    intro s t n
    have h := shift_le_shift s t 0 n
    rwa [shift_zero, Int.zero_sub] at h
  have left : ∀ {s t : T}, le (shift s n) t ↔ le s (shift t (-n)) := by
    intro s t
    rw [right, Int.neg_neg]
  exact fun t u => ⟨fun h => ((continuous_id t _).1 fun c => h (left.2 c)).mono
      fun _ c d => c (left.1 d),
    fun h => ((continuous_id t _).2 fun c => h (right.2 c)).mono fun _ c d => c (right.1 d)⟩

theorem continuous_neg [Continuum T] : Continuous fun t : T => neg t := by
  have left : ∀ {s t : T}, le (neg s) t → le (neg t) s := fun {s t} h => by
    have := neg_le h
    rwa [neg_neg] at this
  have right : ∀ {s t : T}, le s (neg t) → le t (neg s) := fun {s t} h => by
    have := neg_le h
    rwa [neg_neg] at this
  exact fun t u => ⟨fun h => ((continuous_id t _).2 fun c => h (left c)).mono
      fun _ c d => c (left d),
    fun h => ((continuous_id t _).1 fun c => h (right c)).mono fun _ c d => c (right d)⟩

open Classical in
/-- Two continuous motions that agree at the time `c` can be joined there. -/
theorem paste [Continuum T] {f g : T → T} {c : T} (cf : Continuous f) (cg : Continuous g)
    (meet : f c = g c) : Continuous fun t => if le t c then f t else g t := by
  have key : ∀ (Q : T → Prop) t, (Q (f t) → Around t fun w => Q (f w)) →
      (Q (g t) → Around t fun w => Q (g w)) →
      Q (if le t c then f t else g t) → Around t fun w => Q (if le w c then f w else g w) := by
    intro Q t hf hg h
    by_cases a : le t c
    · rw [if_pos a] at h
      by_cases b : le c t
      · have i : Q (g t) := by rwa [antisymm a b, ← meet, ← antisymm a b]
        refine ((hf h).and (hg i)).mono fun w j => ?_
        by_cases d : le w c
        · rw [if_pos d]
          exact j.1
        · rw [if_neg d]
          exact j.2
      · refine ((hf h).and ((continuous_id t c).2 b)).mono fun w j => ?_
        rw [if_pos (le_of_lt j.2)]
        exact j.1
    · rw [if_neg a] at h
      refine ((hg h).and ((continuous_id t c).1 a)).mono fun w j => ?_
      rw [if_neg j.2]
      exact j.1
  exact fun t u => ⟨key (lt u ·) t (cf t u).1 (cg t u).1, key (lt · u) t (cf t u).2 (cg t u).2⟩

theorem neg_mark [Continuum T] (n : Int) : neg (mark n : T) = mark (-n) := by
  unfold mark
  rw [neg_shift, neg_zero]

theorem mark_le [Line T] {m n : Int} (h : m ≤ n) : le (mark m : T) (mark n) := shift_le _ h

theorem mark_zero [Line T] : (mark 0 : T) = zero := shift_zero _

open Classical in
/-- A hand that rests at zero, moves to `e` in one unit of time and rests there. -/
theorem hand [Continuum T] {e : Int} (unit : e = 1 ∨ e = -1) :
    ∃ θ : T → T, Continuous θ ∧ (∀ t, Between e (θ t)) ∧ (∀ t, le t zero → θ t = zero) ∧
      ∀ t, le (mark 1) t → θ t = mark e := by
  have o : le (zero : T) (mark 1) := by
    rw [← mark_zero]
    exact mark_le (by omega)
  have up : ∃ θ : T → T, Continuous θ ∧ (∀ t, le zero (θ t) ∧ le (θ t) (mark 1)) ∧
      (∀ t, le t zero → θ t = zero) ∧ ∀ t, le (mark 1) t → θ t = mark 1 := by
    refine ⟨fun t => if le t zero then zero else if le t (mark 1) then t else mark 1,
      paste (continuous_const _) (paste continuous_id (continuous_const _) rfl) (if_pos o).symm,
      fun t => ?_, fun t h => if_pos h, fun t h => ?_⟩ <;> dsimp only
    · by_cases a : le t zero
      · rw [if_pos a]
        exact ⟨le_self _, o⟩
      · rw [if_neg a]
        by_cases b : le t (mark 1)
        · rw [if_pos b]
          exact ⟨le_of_lt a, b⟩
        · rw [if_neg b]
          exact ⟨o, le_self _⟩
    · rw [if_neg fun c => shift_up zero (le_trans h c)]
      by_cases b : le t (mark 1)
      · rw [if_pos b]
        exact antisymm b h
      · rw [if_neg b]
  obtain ⟨θ, cont, mid, low, high⟩ := up
  rcases unit with rfl | rfl
  · exact ⟨θ, cont, fun t => Or.inl (mid t), low, high⟩
  · refine ⟨fun t => neg (θ t), continuous_neg.comp cont, fun t => Or.inr ⟨?_, ?_⟩,
      fun t h => (congrArg neg (low t h)).trans neg_zero,
      fun t h => (congrArg neg (high t h)).trans (neg_mark 1)⟩
    · rw [← neg_mark]
      exact neg_le (mid t).2
    · have := neg_le (mid t).1
      rwa [neg_zero] at this

/-- A continuous motion that rests at `a` up to the time zero and at `b` from the time `n` on. -/
def Ride [Line T] (R : Rules P A) (M : P → Prop) (a : P → A → T) (n : Nat) (b : P → A → T) : Prop :=
  ∃ path : T → P → A → T, (∀ p x, Continuous fun t => path t p x) ∧ (∀ t, Legal R (path t)) ∧
    (∀ p, ¬ M p → ∀ t, path t p = a p) ∧ (∀ t, le t zero → path t = a) ∧
    ∀ t, le (mark n) t → path t = b

theorem Ride.glide [Line T] {R : Rules P A} {M : P → Prop} {a b : P → A → T} {n : Nat}
    (u : Ride R M a n b) : Glide R M a b :=
  let ⟨path, cont, ok, still, low, high⟩ := u
  ⟨path, cont, ok, still, zero, mark n, low _ (le_self _), high _ (le_self _)⟩

open Classical in
theorem Ride.trans [Continuum T] {R : Rules P A} {M : P → Prop} {a b c : P → A → T} {m n : Nat}
    (u : Ride R M a m b) (v : Ride R M b n c) : Ride R M a (m + n) c := by
  obtain ⟨f, cf, okf, sf, lf, rf⟩ := u
  obtain ⟨g, cg, okg, sg, lg, rg⟩ := v
  have fb : f (mark m) = b := rf _ (le_self _)
  have gb : g zero = b := lg _ (le_self _)
  have back : shift (mark m : T) (-m) = zero := by
    rw [shift_mark, Int.add_right_neg, mark_zero]
  have past : ∀ t : T, le (mark (m + n : Nat)) t → le (mark n) (shift t (-m)) := fun t h => by
    have := shift_mono (-m) h
    rwa [shift_mark, (by omega : ((m + n : Nat) : Int) + -(m : Int) = n)] at this
  let path : T → P → A → T := fun t p x => if le t (mark m) then f t p x else g (shift t (-m)) p x
  have early : ∀ t, le t (mark m) → path t = f t := fun t h => by
    funext p x
    exact if_pos h
  have late : ∀ t, ¬ le t (mark m) → path t = g (shift t (-m)) := fun t h => by
    funext p x
    exact if_neg h
  refine ⟨path, fun p x => paste (cf p x) ((cg p x).comp (continuous_shift _)) ?_, fun t => ?_,
    fun p np t => ?_, fun t h => ?_, fun t h => ?_⟩
  · show f (mark m) p x = g (shift (mark m) (-m)) p x
    rw [back, fb, gb]
  · by_cases i : le t (mark m)
    · rw [early t i]
      exact okf t
    · rw [late t i]
      exact okg _
  · by_cases i : le t (mark m)
    · rw [early t i]
      exact sf p np t
    · rw [late t i, sg p np, ← fb]
      exact sf p np _
  · rw [early t (le_trans h (by rw [← mark_zero]; exact mark_le (by omega)))]
    exact lf t h
  · by_cases i : le t (mark m)
    · rw [early t i, rf t (le_trans (mark_le (by omega)) h), ← gb]
      refine rg _ (le_trans (past t h) ?_)
      rw [← back]
      exact shift_mono _ i
    · rw [late t i]
      exact rg _ (past t h)

theorem Ride.symm [Continuum T] {R : Rules P A} {M : P → Prop} {a b : P → A → T} {n : Nat}
    (u : Ride R M a n b) : Ride R M b n a := by
  obtain ⟨f, cf, ok, still, low, high⟩ := u
  refine ⟨fun t => f (shift (neg t) n), fun p x =>
    (cf p x).comp ((continuous_shift _).comp continuous_neg), fun t => ok _,
    fun p np t => ?_, fun t h => high _ ?_, fun t h => low _ ?_⟩
  · rw [← high (mark n) (le_self _)]
    exact (still p np _).trans (still p np _).symm
  · have := shift_mono n (neg_le h)
    rwa [neg_zero] at this
  · have := shift_mono n (neg_le h)
    rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this

/-- A walk of whole steps of solids is a continuous motion that takes one unit of time for every
step. -/
theorem walk_ride [Continuum T] {shape : P → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int}
    {n : Nat} (walk : Walk (solids shape) (Step M) g n h) :
    Ride (solids shape) M (marks g : P → A → T) n (marks h) := by
  induction walk with
  | stay ok =>
    exact ⟨fun _ => marks g, fun p x => continuous_const _, fun _ D hD =>
      let ⟨b, hb, u⟩ := ok D hD; ⟨b, hb, u.marks⟩, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | step w s ok ih =>
    refine ih.trans (n := 1) ?_
    obtain ⟨S, x, e, unit, mov, start, finish, legal⟩ := step_slides (T := T) s w.legal ok
    obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) unit
    refine ⟨fun t => slide _ S x (θ t), fun p y => ?_, fun t => legal _ (mid t), fun p np t => ?_,
      fun t h => (congrArg (slide _ S x) (low t h)).trans start,
      fun t h => (congrArg (slide _ S x) (high t h)).trans finish⟩
    · unfold slide
      by_cases c : S p ∧ y = x
      · simp only [if_pos c]
        exact (continuous_shift _).comp cont
      · simp only [if_neg c]
        exact continuous_const _
    · funext y
      exact if_neg fun c => np (mov p c.1)

/-- **Continuous motion and whole steps join the same whole arrangements of solids.** -/
theorem glide_iff_whole [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {shape : P → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int} :
    Glide (solids shape) M (marks g : P → A → T) (marks h) ↔
      ∃ k, Walk (solids shape) (Step M) g k h := by
  refine ⟨fun m => ?_, fun ⟨_, w⟩ => (walk_ride w).glide⟩
  have w := glide_whole_steps allp all m
  rwa [wholes_marks, wholes_marks] at w

open Classical in
/-- The lower of two places. -/
noncomputable def lower [Line T] (s t : T) : T := if le s t then s else t

/-- Every part sinks towards its rounded place, but never below `s` cells above it. This keeps
every bond, because a bond has a whole gap. -/
theorem lower_bond [Continuum T] (s : T) {r t : T} {k : Int} (h : le (shift r k) t) :
    le (shift (lower (shift s (whole r)) r) k) (lower (shift s (whole t)) t) := by
  have i : le (shift (shift s (whole r)) k) (shift s (whole t)) := by
    rw [shift_shift]
    refine shift_le s ?_
    have := whole_mono h
    rwa [whole_shift] at this
  have both : ∀ u v : T, le (lower u v) u ∧ le (lower u v) v := fun u v => by
    unfold lower
    by_cases c : le u v
    · rw [if_pos c]
      exact ⟨le_self _, c⟩
    · rw [if_neg c]
      exact ⟨le_of_lt c, le_self _⟩
  have l := both (shift s (whole r)) r
  by_cases c : le (shift s (whole t)) t
  · rw [show lower (shift s (whole t)) t = _ from if_pos c]
    exact le_trans (shift_mono k l.1) i
  · rw [show lower (shift s (whole t)) t = _ from if_neg c]
    exact le_trans (shift_mono k l.2) h

/-- Every legal arrangement can slide to its rounded arrangement. This holds for all rules. -/
theorem settle [Continuum T] {R : Rules P A} {M : P → Prop} {a : P → A → T} (ok : Legal R a)
    (seat : ∀ p, ¬ M p → a p = marks (wholes a) p) : Ride R M a 1 (marks (wholes a)) := by
  obtain ⟨θ, cont, mid, low, high⟩ := hand (T := T) (e := -1) (Or.inr rfl)
  refine ⟨fun t p x => lower (shift (shift (θ t) 1) (whole (a p x))) (a p x), fun p x => ?_,
    fun t D hD => let ⟨b, hb, h⟩ := ok D hD; ⟨b, hb, lower_bond _ h⟩, fun p np t => ?_,
    fun t h => ?_, fun t h => ?_⟩
  · have c : Continuous fun w => lower w (a p x) := paste continuous_id (continuous_const _) rfl
    exact c.comp ((continuous_shift _).comp ((continuous_shift _).comp cont))
  · funext x
    have e : a p x = mark (whole (a p x)) := congrFun (seat p np) x
    show lower (shift (shift (θ t) 1) (whole (a p x))) (a p x) = a p x
    unfold lower
    by_cases c : le (shift (shift (θ t) 1) (whole (a p x))) (a p x)
    · rw [if_pos c]
      refine antisymm c ?_
      have l : le (mark (-1)) (θ t) := by
        rcases mid t with ⟨m, _⟩ | ⟨m, _⟩
        · refine le_trans ?_ m
          rw [← mark_zero]
          exact mark_le (by omega)
        · exact m
      have := shift_mono (whole (a p x)) (shift_mono 1 l)
      rwa [shift_mark, Int.add_left_neg, shift_mark, Int.zero_add, ← e] at this
    · rw [if_neg c]
  · funext p x
    dsimp only
    rw [low t h]
    refine if_neg fun c => ?_
    have := whole_mono c
    rw [whole_shift, whole_shift, whole_zero] at this
    omega
  · funext p x
    dsimp only
    rw [high t h, shift_mark, Int.add_left_neg, shift_mark, Int.zero_add]
    exact if_pos (floor_le _)

/-- **A continuous motion joins two arrangements of solids exactly when whole steps join their
rounded arrangements.** The parts that never move, like the box, have to sit at whole places. -/
theorem glide_iff_rounded [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {shape : P → (A → Int) → Prop} {M : P → Prop} {a b : P → A → T}
    (ok : Legal (solids shape) a) (ok' : Legal (solids shape) b)
    (seat : ∀ p, ¬ M p → a p = marks (wholes a) p) (seat' : ∀ p, ¬ M p → b p = marks (wholes b) p) :
    Glide (solids shape) M a b ↔ ∃ k, Walk (solids shape) (Step M) (wholes a) k (wholes b) :=
  ⟨glide_whole_steps allp all, fun ⟨_, w⟩ =>
    ((settle ok seat).trans ((walk_ride w).trans (settle ok' seat').symm)).glide⟩

/-! ### The real numbers -/

/-- A real number, given by all the fractions below it. The pair `n`, `d` stands for the fraction
`n / (d + 1)`. -/
@[ext] structure Real where
  below : Int → Nat → Prop
  down : ∀ {m n : Int} {c d : Nat}, m * (d + 1) ≤ n * (c + 1) → below n d → below m c
  up : ∀ {n : Int} {d : Nat}, below n d → ∃ (m : Int) (c : Nat), n * (c + 1) < m * (d + 1) ∧
    below m c
  some : ∃ n d, below n d
  bound : ∃ n d, ¬ below n d

theorem frac_le {m n k : Int} {c d e : Nat} (h : m * (d + 1) ≤ n * (c + 1))
    (i : n * (e + 1) ≤ k * (d + 1)) : m * (e + 1) ≤ k * (c + 1) := by
  refine Int.le_of_mul_le_mul_right (a := (d + 1 : Int)) ?_ (by omega)
  rw [Int.mul_right_comm m, Int.mul_right_comm k]
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_right h (by omega)) ?_
  rw [Int.mul_right_comm n]
  exact Int.mul_le_mul_of_nonneg_right i (by omega)

theorem frac_lt {m n k : Int} {c d e : Nat} (h : m * (d + 1) ≤ n * (c + 1))
    (i : n * (e + 1) < k * (d + 1)) : m * (e + 1) < k * (c + 1) :=
  Int.not_le.1 fun j => Int.not_le.2 i (frac_le j h)

namespace Real

/-- The fraction `k / (e + 1)` as a real number. -/
def frac (k : Int) (e : Nat) : Real where
  below n d := n * (e + 1) < k * (d + 1)
  down := frac_lt
  up {n d} h := by
    have w : ((d + e + 1 : Nat) : Int) + 1 = (d + 1 : Int) + (e + 1 : Int) := by omega
    refine ⟨n + k, d + e + 1, ?_, ?_⟩
    · rw [w, Int.mul_add, Int.add_mul]
      exact Int.add_lt_add_left h _
    · show (n + k) * (e + 1 : Int) < k * (((d + e + 1 : Nat) : Int) + 1)
      rw [w, Int.mul_add k, Int.add_mul n]
      exact Int.add_lt_add_right h _
  some := ⟨k - 1, e, Int.mul_lt_mul_of_pos_right (by omega) (by omega)⟩
  bound := ⟨k, e, Int.lt_irrefl _⟩

def shift (r : Real) (k : Int) : Real where
  below n d := r.below (n - k * (d + 1)) d
  down {m n c d} h i := r.down (by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_right_comm k]
    omega) i
  up {n d} h := by
    obtain ⟨m, c, i, j⟩ := r.up h
    refine ⟨m + k * (c + 1), c, ?_, ?_⟩
    · rw [Int.sub_mul, Int.mul_right_comm k] at i
      rw [Int.add_mul]
      omega
    · show r.below (m + k * (c + 1) - k * (c + 1)) c
      rwa [Int.add_sub_cancel]
  some := by
    obtain ⟨n, d, h⟩ := r.some
    refine ⟨n + k * (d + 1), d, ?_⟩
    show r.below (n + k * (d + 1) - k * (d + 1)) d
    rwa [Int.add_sub_cancel]
  bound := by
    obtain ⟨n, d, h⟩ := r.bound
    refine ⟨n + k * (d + 1), d, ?_⟩
    show ¬ r.below (n + k * (d + 1) - k * (d + 1)) d
    rwa [Int.add_sub_cancel]

def neg (r : Real) : Real where
  below n d := ∃ (m : Int) (c : Nat), n * (c + 1) < -m * (d + 1) ∧ ¬ r.below m c
  down h i := by
    obtain ⟨m, c, i, j⟩ := i
    exact ⟨m, c, frac_lt h i, j⟩
  up h := by
    obtain ⟨m, c, i, j⟩ := h
    obtain ⟨a, b, u, v⟩ := (frac (-m) c).up i
    exact ⟨a, b, u, m, c, v, j⟩
  some := by
    obtain ⟨m, c, j⟩ := r.bound
    obtain ⟨n, d, i⟩ := (frac (-m) c).some
    exact ⟨n, d, m, c, i, j⟩
  bound := by
    obtain ⟨n, d, h⟩ := r.some
    refine ⟨-n, d, fun ⟨m, c, i, j⟩ => j (r.down ?_ h)⟩
    rw [Int.neg_mul, Int.neg_mul] at i
    omega

def union (S : Real → Prop) (h : ∃ r, S r)
    (b : ∃ u : Real, ∀ r, S r → ∀ n d, r.below n d → u.below n d) : Real where
  below n d := ∃ r, S r ∧ r.below n d
  down h := fun ⟨r, hr, i⟩ => ⟨r, hr, r.down h i⟩
  up := fun ⟨r, hr, i⟩ => let ⟨m, c, u, v⟩ := r.up i; ⟨m, c, u, r, hr, v⟩
  some := let ⟨r, hr⟩ := h; let ⟨n, d, i⟩ := r.some; ⟨n, d, r, hr, i⟩
  bound := let ⟨u, hu⟩ := b; let ⟨n, d, i⟩ := u.bound; ⟨n, d, fun ⟨r, hr, j⟩ => i (hu r hr n d j)⟩

/-- The whole number `n` is not above `r`. -/
def Under (n : Int) (r : Real) : Prop := ∀ (a : Int) (d : Nat), a < n * (d + 1) → r.below a d

theorem greatest {Q : Int → Prop} (some : ∃ n, Q n) (bound : ∃ b, ∀ n, Q n → n ≤ b) :
    ∃ n, Q n ∧ ∀ m, Q m → m ≤ n := by
  obtain ⟨n, hn⟩ := some
  obtain ⟨b, hb⟩ := bound
  have climb : ∀ (k : Nat) (n : Int), Q n → b ≤ n + k → ∃ n, Q n ∧ ∀ m, Q m → m ≤ n := by
    intro k
    induction k with
    | zero => exact fun n hn h => ⟨n, hn, fun m hm => by have := hb m hm; omega⟩
    | succ k ih =>
      intro n hn h
      by_cases c : ∃ m, Q m ∧ n < m
      · obtain ⟨m, hm, nm⟩ := c
        exact ih m hm (by omega)
      · exact ⟨n, hn, fun m hm => Int.not_lt.1 fun i => c ⟨m, hm, i⟩⟩
  exact climb (b - n).toNat n hn (by have := Int.self_le_toNat (b - n); omega)

theorem has_floor (r : Real) : ∃ n, Under n r ∧ ∀ m, Under m r → m ≤ n := by
  refine greatest ?_ ?_
  · obtain ⟨n, d, h⟩ := r.some
    refine ⟨n / (d + 1), fun a b i => r.down ?_ h⟩
    have j : n / (d + 1 : Int) * (d + 1) ≤ n := Int.ediv_mul_le n (by omega)
    have k := frac_le (m := a) (c := b) (n := n / (d + 1 : Int)) (d := 0) (k := n) (e := d)
      (by omega) (by omega)
    exact k
  · obtain ⟨n, d, h⟩ := r.bound
    exact ⟨n / (d + 1), fun m hm => (Int.le_ediv_iff_mul_le (by omega)).2
      (Int.not_lt.1 fun i => h (hm n d i))⟩

/-- The greatest whole number not above `r`. -/
noncomputable def floor (r : Real) : Int := Classical.choose r.has_floor

theorem under_floor (r : Real) : Under r.floor r := (Classical.choose_spec r.has_floor).1

theorem le_floor {r : Real} {n : Int} (h : Under n r) : n ≤ r.floor :=
  (Classical.choose_spec r.has_floor).2 n h

theorem under_shift {n k : Int} {r : Real} : Under n (r.shift k) ↔ Under (n - k) r := by
  constructor
  · intro h a d i
    have j : r.below (a + k * (d + 1) - k * (d + 1)) d :=
      h (a + k * (d + 1)) d (by rw [Int.sub_mul] at i; omega)
    rwa [Int.add_sub_cancel] at j
  · intro h a d i
    exact h _ d (by rw [Int.sub_mul]; omega)

end Real

/-- The real numbers are a line without gaps. So nothing above is about an empty case. -/
noncomputable instance : Continuum Real where
  le r s := ∀ n d, r.below n d → s.below n d
  le_trans h i n d j := i n d (h n d j)
  zero := .frac 0 0
  shift := Real.shift
  shift_zero r := Real.ext (by
    funext n d
    show r.below (n - 0 * (d + 1)) d = r.below n d
    rw [Int.zero_mul, Int.sub_zero])
  shift_shift r m n := Real.ext (by
    funext a d
    show r.below (a - n * (d + 1) - m * (d + 1)) d = r.below (a - (m + n) * (d + 1)) d
    congr 1
    rw [Int.add_mul]
    omega)
  shift_mono _ h _ d i := h _ d i
  shift_le r m n h a d i := r.down (Int.mul_le_mul_of_nonneg_right (Int.sub_le_sub_left
    (Int.mul_le_mul_of_nonneg_right h (by omega)) a) (by omega)) i
  whole := Real.floor
  whole_zero := by
    refine Int.le_antisymm (Int.not_lt.1 fun i => ?_) (Real.le_floor fun a d i => ?_)
    · have j : (0 : Int) * ((0 : Nat) + 1) < 0 * ((0 : Nat) + 1) :=
        Real.under_floor (.frac 0 0) 0 0 (by omega)
      omega
    · show a * ((0 : Nat) + 1) < 0 * (d + 1)
      omega
  whole_mono h := Real.le_floor fun a d i => h a d (Real.under_floor _ a d i)
  whole_shift r k := by
    have i := Real.le_floor (Real.under_shift.1 (Real.under_floor (r.shift k)))
    have j := Real.le_floor (Real.under_shift.2
      (by rw [Int.add_sub_cancel]; exact Real.under_floor r : Real.Under (r.floor + k - k) r))
    omega
  antisymm h i := Real.ext (funext fun n => funext fun d => propext ⟨h n d, i n d⟩)
  total r s := by
    refine Classical.byContradiction fun no => no (Or.inl fun n d h => ?_)
    refine Classical.byContradiction fun out => no (Or.inr fun m c i => ?_)
    exact r.down (Int.not_lt.1 fun j => out (s.down (Int.le_of_lt j) i)) h
  dense {r s} h := by
    obtain ⟨n, d, i, j⟩ : ∃ n d, s.below n d ∧ ¬ r.below n d := Classical.byContradiction fun no =>
      h fun n d i => Classical.byContradiction fun j => no ⟨n, d, i, j⟩
    obtain ⟨m, c, u, v⟩ := s.up i
    exact ⟨.frac m c, fun k => j (k n d u), fun k => Int.lt_irrefl _ (k m c v)⟩
  sup S h b := ⟨.union S h b, fun r hr n d i => ⟨r, hr, i⟩,
    fun u hu n d i => i.elim fun r hr => hu r hr.1 n d hr.2⟩
  floor_le r n d i := Real.under_floor r n d (by
    have i : (n - r.floor * (d + 1)) * ((0 : Nat) + 1) < 0 * (d + 1) := i
    omega)
  neg := Real.neg
  neg_neg r := Real.ext (by
    funext n d
    refine propext ⟨fun ⟨m, c, i, j⟩ => ?_, fun h => ?_⟩
    · refine Classical.byContradiction fun out => j ⟨n, d, ?_, out⟩
      rw [Int.neg_mul] at i ⊢
      omega
    · obtain ⟨m, c, i, j⟩ := r.up h
      refine ⟨-m, c, by rwa [Int.neg_neg], fun ⟨a, b, u, v⟩ => v (r.down ?_ j)⟩
      rw [Int.neg_mul, Int.neg_mul] at u
      omega)
  neg_le h n d := fun ⟨m, c, i, j⟩ => ⟨m, c, i, fun k => j (h m c k)⟩
  neg_zero := Real.ext (by
    funext n d
    refine propext ⟨fun ⟨m, c, i, j⟩ => ?_, fun h => ⟨0, 0, ?_, Int.lt_irrefl _⟩⟩
    · have j : ¬ m * ((0 : Nat) + 1) < 0 * (c + 1) := j
      show n * ((0 : Nat) + 1) < 0 * (d + 1)
      have u := Int.mul_nonneg (by omega : 0 ≤ m) (by omega : (0 : Int) ≤ d + 1)
      rw [Int.neg_mul] at i
      refine Int.not_le.1 fun k => ?_
      have v := Int.mul_nonneg (by omega : 0 ≤ n) (by omega : (0 : Int) ≤ c + 1)
      omega
    · have h : n * ((0 : Nat) + 1) < 0 * (d + 1) := h
      omega)
  neg_shift r k := Real.ext (by
    funext n d
    refine propext ⟨fun ⟨m, c, i, j⟩ => ⟨m - k * (c + 1), c, ?_, j⟩,
      fun ⟨m, c, i, j⟩ => ⟨m + k * (c + 1), c, ?_, fun h => j ?_⟩⟩
    · rw [Int.neg_mul] at i ⊢
      rw [Int.neg_mul, Int.sub_mul, Int.sub_mul, Int.neg_mul, Int.mul_right_comm k]
      omega
    · rw [Int.neg_mul] at i ⊢
      rw [Int.neg_mul, Int.sub_mul, Int.neg_mul, Int.mul_right_comm k] at i
      rw [Int.add_mul]
      omega
    · have h : r.below (m + k * (c + 1) - k * (c + 1)) c := h
      rwa [Int.add_sub_cancel] at h)

/-! ### Blocks move one at a time -/

/-- A whole step of a single part. -/
def Solo (M : P → Prop) (g h : P → A → Int) : Prop :=
  ∃ (p : P) (x : A) (e : Int), (e = 1 ∨ e = -1) ∧ M p ∧ h p x = g p x + e ∧
    ∀ q y, (q = p → y ≠ x) → h q y = g q y

theorem Solo.step {M : P → Prop} {g h : P → A → Int} : Solo M g h → Step M g h :=
  fun ⟨p, x, e, unit, m, go, rest⟩ =>
    ⟨(· = p), x, e, unit, ⟨p, rfl⟩, fun _ c => c ▸ m, fun _ c => c ▸ go, rest⟩

theorem Walk.mono {R : Rules P A} {E E' : (P → A → Int) → (P → A → Int) → Prop}
    (sub : ∀ g h, E g h → E' g h) {g h : P → A → Int} {n : Nat} (w : Walk R E g n h) :
    Walk R E' g n h := by
  induction w with
  | stay ok => exact .stay ok
  | step _ s ok ih => exact .step ih (sub _ _ s) ok

/-- Every part in `M` is a rectangular block. The cells of `p` fill the box from `lo p` to
`hi p`. -/
def Blocks (shape : P → (A → Int) → Prop) (M : P → Prop) (lo hi : P → A → Int) : Prop :=
  ∀ p, M p → ∀ c, shape p c ↔ ∀ x, lo p x ≤ c x ∧ c x ≤ hi p x

/-- In a finite group some part has the largest value of `r`. -/
theorem in_front (r : P → Int) (S : P → Prop) :
    ∀ l : List P, (∃ p, p ∈ l ∧ S p) → ∃ p, S p ∧ ∀ q, q ∈ l → S q → r q ≤ r p
  | [], ⟨_, h, _⟩ => nomatch h
  | a :: l, h => by
    by_cases t : ∃ p, p ∈ l ∧ S p
    · obtain ⟨p, sp, top⟩ := in_front r S l t
      by_cases c : S a ∧ r p < r a
      · refine ⟨a, c.1, fun q m sq => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact Int.le_refl _
        · have := top q m sq
          omega
      · refine ⟨p, sp, fun q m sq => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact Int.not_lt.1 fun d => c ⟨sq, d⟩
        · exact top q m sq
    · obtain ⟨p, m, sp⟩ := h
      have only : ∀ q, q ∈ a :: l → S q → q = a := fun q m sq =>
        (List.mem_cons.1 m).resolve_right fun m => t ⟨q, m, sq⟩
      refine ⟨p, sp, fun q m' sq => ?_⟩
      rw [only q m' sq, only p m sp]
      exact Int.le_refl _

open Classical in
/-- When a group of blocks can step, the block that is furthest ahead can step alone. Only a block
of the group could be in its way, and that block would be further ahead. -/
theorem first_goes {shape : P → (A → Int) → Prop} {g h k : P → A → Int} {S : P → Prop} {x : A}
    {e : Int} (ok : Legal (solids shape) g) (ok' : Legal (solids shape) h)
    (go : ∀ p, S p → h p x = g p x + e) (rest : ∀ p y, (S p → y ≠ x) → h p y = g p y)
    {lo hi : P → A → Int} (blocks : Blocks shape S lo hi) {r : P → Int}
    (face : (e = 1 ∧ ∀ q, r q = g q x + hi q x) ∨ (e = -1 ∧ ∀ q, r q = -(g q x + lo q x)))
    {p : P} (sp : S p) (top : ∀ q, S q → r q ≤ r p) (one : k p x = g p x + e)
    (others : ∀ q y, (q = p → y ≠ x) → k q y = g q y) : Legal (solids shape) k := by
  have clear : ∀ q c d, p ≠ q → shape p c → shape q d → ¬ ∀ y, k p y + c y = k q y + d y := by
    intro q c d ne hc hd same
    have kq : ∀ y, k q y = g q y := fun y => others q y fun s => absurd s.symm ne
    have kp : ∀ y, y ≠ x → k p y = g p y := fun y yx => others p y fun _ => yx
    have s := same x
    rw [one, kq] at s
    by_cases sq : S q
    · have bc := (blocks p sp c).1 hc
      have inside : lo p x ≤ c x + e ∧ c x + e ≤ hi p x := by
        have := bc x
        have := (blocks q sq d).1 hd x
        have t := top q sq
        rcases face with ⟨rfl, f⟩ | ⟨rfl, f⟩ <;> rw [f, f] at t <;> omega
      obtain ⟨c', cx, cy⟩ : ∃ c' : A → Int, c' x = c x + e ∧ ∀ y, y ≠ x → c' y = c y :=
        ⟨fun y => if y = x then c x + e else c y, if_pos rfl, fun _ yx => if_neg yx⟩
      refine legal_whole.1 ok p q c' d ne ((blocks p sp _).2 fun y => ?_) hd fun y => ?_ <;>
        by_cases yx : y = x
      · rw [yx, cx]
        exact inside
      · rw [cy y yx]
        exact bc y
      · rw [yx, cx]
        omega
      · rw [cy y yx, ← kp y yx, ← kq y]
        exact same y
    · refine legal_whole.1 ok' p q c d ne hc hd fun y => ?_
      rw [rest q y fun s => absurd s sq, ← kq y, ← same y]
      by_cases yx : y = x
      · subst yx
        rw [go p sp, one]
      · rw [rest p y fun _ => yx, kp y yx]
  rw [legal_whole]
  intro q r c d ne hc hd same
  by_cases qp : q = p
  · subst qp
    exact clear r c d ne hc hd same
  · by_cases rp : r = p
    · subst rp
      exact clear q d c (Ne.symm ne) hd hc fun y => (same y).symm
    · refine legal_whole.1 ok q r c d ne hc hd fun y => ?_
      rw [← others q y fun s => absurd s qp, ← others r y fun s => absurd s rp]
      exact same y

open Classical in
/-- The blocks of a group make one step after another, and the one furthest ahead goes first. -/
theorem one_by_one {shape : P → (A → Int) → Prop} {M : P → Prop} {lo hi : P → A → Int}
    (blocks : Blocks shape M lo hi) {h : P → A → Int} (ok' : Legal (solids shape) h) {x : A}
    {e : Int} (unit : e = 1 ∨ e = -1) (n : Nat) :
    ∀ (l : List P) (S : P → Prop) (g : P → A → Int), l.length = n → (∀ p, S p → p ∈ l) →
      (∀ p, S p → M p) → Legal (solids shape) g → (∀ p, S p → h p x = g p x + e) →
      (∀ p y, (S p → y ≠ x) → h p y = g p y) →
      ∃ k, k ≤ n ∧ Walk (solids shape) (Solo M) g k h := by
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
    · obtain ⟨r, face⟩ : ∃ r : P → Int, (e = 1 ∧ ∀ q, r q = g q x + hi q x) ∨
          (e = -1 ∧ ∀ q, r q = -(g q x + lo q x)) :=
        unit.elim (fun u => ⟨_, .inl ⟨u, fun _ => rfl⟩⟩) fun u => ⟨_, .inr ⟨u, fun _ => rfl⟩⟩
      obtain ⟨p, sp, top⟩ := in_front r S l (some.elim fun p s => ⟨p, cover p s, s⟩)
      let k : P → A → Int := fun q y => if q = p ∧ y = x then g q y + e else g q y
      have one : k p x = g p x + e := if_pos ⟨rfl, rfl⟩
      have others : ∀ q y, (q = p → y ≠ x) → k q y = g q y := fun q y c =>
        if_neg fun d => c d.1 d.2
      have okk := first_goes ok ok' go rest (fun q sq => blocks q (mov q sq)) face sp
        (fun q sq => top q (cover q sq) sq) one others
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

/-- **Blocks need no groups.** When every part that may move is a rectangular block, every walk of
group steps can be replaced by a walk of single steps. Each group step becomes at most one step for
every block. Parts that never move, like the box, can have any shape. -/
theorem single_steps {movers : List P} {shape : P → (A → Int) → Prop} {M : P → Prop}
    (cover : ∀ p, M p → p ∈ movers) {lo hi : P → A → Int} (blocks : Blocks shape M lo hi)
    {g h : P → A → Int} {n : Nat} (walk : Walk (solids shape) (Step M) g n h) :
    ∃ k, k ≤ movers.length * n ∧ Walk (solids shape) (Solo M) g k h := by
  induction walk with
  | stay ok => exact ⟨0, Nat.zero_le _, .stay ok⟩
  | step w s ok ih =>
    obtain ⟨i, si, wi⟩ := ih
    obtain ⟨S, x, e, unit, _, mov, go, rest⟩ := s
    obtain ⟨k, sk, wk⟩ := one_by_one blocks ok unit movers.length movers S _ rfl
      (fun p s => cover p (mov p s)) mov w.legal go rest
    exact ⟨i + k, by rw [Nat.mul_succ]; omega, wi.trans wk⟩

/-- **For blocks, continuous motion reaches exactly what whole steps of single blocks reach.** -/
theorem glide_iff_single [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {shape : P → (A → Int) → Prop} {M : P → Prop} {lo hi : P → A → Int}
    (blocks : Blocks shape M lo hi) {g h : P → A → Int} :
    Glide (solids shape) M (marks g : P → A → T) (marks h) ↔
      ∃ k, Walk (solids shape) (Solo M) g k h :=
  (glide_iff_whole allp all).trans
    ⟨fun ⟨_, w⟩ => let ⟨k, _, u⟩ := single_steps (fun p _ => allp p) blocks w; ⟨k, u⟩,
      fun ⟨k, w⟩ => ⟨k, w.mono fun _ _ => Solo.step⟩⟩

/-! ### Other parts need groups -/

inductive Hook
  | ring
  | peg

inductive Plane
  | across
  | up

open Hook Plane

/-- Two hooked parts in the plane. The ring is a square of three by three cells without its centre
and without one corner. The peg is the single cell in the centre. -/
def hook : Hook → (Plane → Int) → Prop
  | ring, c => (0 ≤ c across ∧ c across ≤ 2) ∧ (0 ≤ c up ∧ c up ≤ 2) ∧
      ¬ (c across = 1 ∧ c up = 1) ∧ ¬ (c across = 2 ∧ c up = 2)
  | peg, c => c across = 1 ∧ c up = 1

/-- Both parts are where they were made. -/
def hooked : Hook → Plane → Int := fun _ _ => 0

theorem hook_same {h : Hook → Plane → Int} (same : h ring = h peg) : Legal (solids hook) h := by
  rw [legal_whole]
  intro p q c d ne hc hd eq
  have i := eq across
  have j := eq up
  cases p <;> cases q
  · exact ne rfl
  · rw [same] at i j
    have hd : d across = 1 ∧ d up = 1 := hd
    exact hc.2.2.1 (by omega)
  · rw [same] at i j
    have hc : c across = 1 ∧ c up = 1 := hc
    exact hd.2.2.1 (by omega)
  · exact ne rfl

/-- The peg cannot be one cell off centre. -/
theorem hook_tight {h : Hook → Plane → Int} (ok : Legal (solids hook) h)
    (near : (h ring across = h peg across ∧ h ring up ≤ h peg up + 1 ∧ h peg up ≤ h ring up + 1) ∨
      (h ring up = h peg up ∧ h ring across ≤ h peg across + 1 ∧
        h peg across ≤ h ring across + 1)) : h ring = h peg := by
  refine Classical.byContradiction fun ne => ?_
  have off : ¬ (h ring across = h peg across ∧ h ring up = h peg up) := fun c =>
    ne (funext fun | across => c.1 | up => c.2)
  refine legal_whole.1 ok ring peg (fun x => 1 + h peg x - h ring x) (fun _ => 1) nofun ?_
    ⟨rfl, rfl⟩ fun x => by show h ring x + (1 + h peg x - h ring x) = h peg x + 1; omega
  show (0 ≤ 1 + h peg across - h ring across ∧ 1 + h peg across - h ring across ≤ 2) ∧
    (0 ≤ 1 + h peg up - h ring up ∧ 1 + h peg up - h ring up ≤ 2) ∧
    ¬ (1 + h peg across - h ring across = 1 ∧ 1 + h peg up - h ring up = 1) ∧
    ¬ (1 + h peg across - h ring across = 2 ∧ 1 + h peg up - h ring up = 2)
  omega

/-- The two hooked parts always move together. -/
theorem hook_together {k : Nat} {h : Hook → Plane → Int}
    (walk : Walk (solids hook) (Step fun _ => True) hooked k h) : h ring = h peg := by
  induction walk with
  | stay _ => rfl
  | @step _ g h _ s ok ih =>
    obtain ⟨S, x, e, unit, _, _, go, rest⟩ := s
    refine hook_tight ok ?_
    have i := congrFun ih across
    have j := congrFun ih up
    have moved : ∀ p, h p x = g p x ∨ h p x = g p x + e := fun p => by
      by_cases c : S p
      · exact Or.inr (go p c)
      · exact Or.inl (rest p x fun s' => absurd s' c)
    have a := moved ring
    have b := moved peg
    cases x with
    | across =>
      have := rest ring up fun _ => nofun
      have := rest peg up fun _ => nofun
      omega
    | up =>
      have := rest ring across fun _ => nofun
      have := rest peg across fun _ => nofun
      omega

/-- **Groups are needed.** Single parts cannot make even one step here, but both parts together
can. -/
theorem hook_needs_groups :
    (∀ k h, Walk (solids hook) (Solo fun _ => True) hooked k h → h = hooked) ∧
      ∃ h, h ≠ hooked ∧ Walk (solids hook) (Step fun _ => True) hooked 1 h := by
  constructor
  · intro k h w
    induction w with
    | stay _ => rfl
    | @step _ g h _ s ok ih =>
      subst ih
      obtain ⟨p, x, e, unit, _, go, rest⟩ := s
      have go : h p x = 0 + e := go
      have rest : ∀ q y, (q = p → y ≠ x) → h q y = 0 := rest
      have same : h ring = h peg := by
        refine hook_tight ok ?_
        cases p <;> cases x
        · have := rest ring up fun _ => nofun
          have := rest peg up nofun
          have := rest peg across nofun
          omega
        · have := rest ring across fun _ => nofun
          have := rest peg up nofun
          have := rest peg across nofun
          omega
        · have := rest peg up fun _ => nofun
          have := rest ring up nofun
          have := rest ring across nofun
          omega
        · have := rest peg across fun _ => nofun
          have := rest ring up nofun
          have := rest ring across nofun
          omega
      have both := congrFun same x
      cases p
      · have := rest peg x nofun
        omega
      · have := rest ring x nofun
        omega
  · refine ⟨fun _ x => match x with | across => 1 | up => 0, fun c => ?_,
      .step (.stay (hook_same rfl)) ⟨fun _ => True, across, 1, Or.inl rfl, ⟨ring, trivial⟩,
        fun _ _ => trivial, fun _ _ => rfl, fun _ y c => ?_⟩ (hook_same rfl)⟩
    · exact absurd (congrFun (congrFun c ring) across) (by decide)
    · cases y
      · exact absurd rfl (c trivial)
      · rfl

/-! ### Play between the parts -/

/-- The rules of the same puzzle with play. A cell is `N` units wide. Where a part has to stay `k`
cells ahead of another, it may now fall short by `r` units. For solids this means that the parts
are made a little smaller, so that there is a gap of `r` units between neighbours. -/
def loose (N r : Int) (R : Rules P A) : Rules P A := fun D =>
  ∃ E, R E ∧ D = fun b => ∃ k, b.gap = N * k - r ∧ E ⟨b.back, b.front, b.axis, k⟩

/-- A whole arrangement placed on the line when a cell is `N` units wide. -/
def cells [Line T] (N : Int) (g : P → A → Int) : P → A → T := fun p x => mark (N * g p x)

/-- Every place shifted by `s` units and then rounded down to a whole cell. -/
def snap [Line T] (N : Int) (s : A → Int) (a : P → A → T) : P → A → Int :=
  fun p x => (whole (a p x) + s x) / N

/-- After the shift `s` no part is so close to the next cell that the play could carry it there. -/
def Clear [Line T] (N r : Int) (s : A → Int) (a : P → A → T) : Prop :=
  ∀ x, 0 ≤ s x ∧ s x + r < N ∧
    ∀ p q, N * q ≤ whole (a p x) + s x + r → N * q ≤ whole (a p x) + s x

/-- A bond that holds with play holds without play in the rounded arrangement. -/
theorem snap_holds [Line T] {N r : Int} (pos : 0 < N) {s : A → Int} {a : P → A → T}
    (c : Clear N r s a) {i j : P} {x : A} {k : Int}
    (h : (⟨i, j, x, N * k - r⟩ : Bond P A).Holds a) :
    (⟨i, j, x, k⟩ : Bond P A).Holds (snap N s a) := by
  have h : whole (a i x) + (N * k - r) ≤ whole (a j x) := h.whole
  show (whole (a i x) + s x) / N + k ≤ (whole (a j x) + s x) / N
  have d := Int.mul_ediv_self_le (x := whole (a i x) + s x) (k := N) (by omega)
  rw [Int.le_ediv_iff_mul_le pos, Int.mul_comm]
  refine (c x).2.2 j _ ?_
  rw [Int.mul_add]
  omega

theorem snap_joint [Line T] {N r : Int} (pos : 0 < N) {R : Rules P A} {s s' : A → Int}
    {a a' : P → A → T} (c : Clear N r s a) (c' : Clear N r s' a') (j : Joint (loose N r R) a a') :
    Joint R (snap N s a) (snap N s' a') := by
  intro E hE
  obtain ⟨⟨i, j, x, l⟩, ⟨k, e, hb⟩, u, v⟩ := j _ ⟨E, hE, rfl⟩
  simp only at e hb
  subst e
  exact ⟨_, hb, snap_holds pos c u, snap_holds pos c' v⟩

theorem snap_cells [Line T] {N r : Int} (nonneg : 0 ≤ r) {s : A → Int} {a : P → A → T}
    (c : Clear N r s a) {g : P → A → Int} {p : P} (seat : a p = cells N g p) :
    snap N s a p = g p := by
  funext x
  obtain ⟨low, high, _⟩ := c x
  show (whole (a p x) + s x) / N = g p x
  rw [seat]
  show (whole (mark (N * g p x) : T) + s x) / N = g p x
  rw [whole_mark, Int.add_comm, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_zero_of_lt low (by omega), Int.zero_add]

theorem snap_near [Line T] {N r : Int} (nonneg : 0 ≤ r) {s s' : A → Int} {a a' : P → A → T}
    (c : Clear N r s a) (c' : Clear N r s' a') {p : P} {x : A} (near : Near (a p x) (a' p x)) :
    snap N s a p x ≤ snap N s' a' p x + 1 := by
  have n := near.whole.1
  have h := c x
  have h' := c' x
  show (whole (a p x) + s x) / N ≤ (whole (a' p x) + s' x) / N + 1
  rw [← Int.add_mul_ediv_right _ 1 (by omega : N ≠ 0)]
  exact Int.ediv_le_ediv (by omega) (by omega)

/-- A list that contains all numbers below `n` has at least `n` entries. -/
theorem many : ∀ (n : Nat) (l : List Nat), (∀ i, i < n → i ∈ l) → n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, l, h => by
    have m := h n (by omega)
    have r := many n (l.erase n) fun i k => (List.mem_erase_of_ne (by omega)).2 (h i (by omega))
    rw [List.length_erase_of_mem m] at r
    have := List.length_pos_of_mem m
    omega

open Classical in
/-- If every part spoils at most one number, then some number up to the number of parts is good. -/
theorem spare (l : List P) (Bad : P → Nat → Prop) (one : ∀ p i j, Bad p i → Bad p j → i = j) :
    ∃ i, i ≤ l.length ∧ ∀ p, p ∈ l → ¬ Bad p i := by
  refine Classical.byContradiction fun no => ?_
  have r := many (l.length + 1) (l.map fun p => if h : ∃ i, Bad p i then choose h else 0) ?_
  · rw [List.length_map] at r
    omega
  · intro i hi
    obtain ⟨p, hp, bad⟩ : ∃ p, p ∈ l ∧ Bad p i := Classical.byContradiction fun c =>
      no ⟨i, by omega, fun p hp bad => c ⟨p, hp, bad⟩⟩
    refine List.mem_map.2 ⟨p, hp, ?_⟩
    have h : ∃ i, Bad p i := ⟨i, bad⟩
    rw [dif_pos h]
    exact one p _ _ (choose_spec h) bad

/-- Two shifts that are both spoiled by one part would be a whole cell apart. -/
theorem spoil {N r F : Int} {k i j : Nat} (nonneg : 0 ≤ r) (small : (k + 1 : Int) * r < N)
    (ij : i < j) (jk : j ≤ k) {q q' : Int} (h : F + i * r < N * q) (h' : N * q ≤ F + i * r + r)
    (u : F + j * r < N * q') (u' : N * q' ≤ F + j * r + r) : False := by
  have a : ((i : Int) + 1) * r ≤ j * r := Int.mul_le_mul_of_nonneg_right (by omega) nonneg
  have b : (j : Int) * r ≤ k * r := Int.mul_le_mul_of_nonneg_right (by omega) nonneg
  have c : 0 ≤ (i : Int) * r := Int.mul_nonneg (by omega) nonneg
  rw [Int.add_mul, Int.one_mul] at a small
  have l : q < q' := Int.lt_of_mul_lt_mul_left (by omega : N * q < N * q') (by omega)
  have m : N * (q + 1) ≤ N * q' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add] at m
  omega

/-- If the play of all moving parts together is less than a cell, a good shift exists. -/
theorem clear_exists [Line T] {movers : List P} {M : P → Prop} (cover : ∀ p, M p → p ∈ movers)
    {N r : Int} (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < N) {a : P → A → T}
    {g : P → A → Int} (seat : ∀ p, ¬ M p → a p = cells N g p) : ∃ s, Clear N r s a := by
  have each : ∀ x, ∃ s, 0 ≤ s ∧ s + r < N ∧
      ∀ p q, N * q ≤ whole (a p x) + s + r → N * q ≤ whole (a p x) + s := by
    intro x
    obtain ⟨i, hi, free⟩ := spare movers (fun p i => i ≤ movers.length ∧
      ∃ q, whole (a p x) + i * r < N * q ∧ N * q ≤ whole (a p x) + i * r + r) (by
        rintro p i j ⟨hi, q, h, h'⟩ ⟨hj, q', u, u'⟩
        rcases Nat.lt_trichotomy i j with c | c | c
        · exact (spoil nonneg small c hj h h' u u').elim
        · exact c
        · exact (spoil nonneg small c hi u u' h h').elim)
    have low : 0 ≤ (i : Int) * r := Int.mul_nonneg (by omega) nonneg
    have high : (i : Int) * r ≤ movers.length * r :=
      Int.mul_le_mul_of_nonneg_right (by omega) nonneg
    rw [Int.add_mul, Int.one_mul] at small
    refine ⟨i * r, low, by omega, fun p q h => ?_⟩
    by_cases m : M p
    · exact Classical.byContradiction fun c => free p (cover p m) ⟨hi, q, by omega, h⟩
    · have e : whole (a p x) = N * g p x := by
        rw [seat p m]
        exact whole_mark _
      rw [e] at h ⊢
      have b : N * q < N * (g p x + 1) := by
        rw [Int.mul_add]
        omega
      have b := Int.lt_of_mul_lt_mul_left b (by omega)
      have b : N * q ≤ N * g p x := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  exact ⟨fun x => Classical.choose (each x), fun x => Classical.choose_spec (each x)⟩

/-- **A little play opens nothing new.** -/
theorem play_steps [Line T] {axes : List A} (all : ∀ x, x ∈ axes) {movers : List P}
    {M : P → Prop} (cover : ∀ p, M p → p ∈ movers) {N r : Int} (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < N) {R : Rules P A} {g : P → A → Int}
    {b : P → A → T} {n : Nat} (motion : Motion (loose N r R) M (cells N g) n b) :
    ∃ s, Clear N r s b ∧ ∃ k, k ≤ 2 * axes.length * n ∧ Walk R (Step M) g k (snap N s b) := by
  have pos : 0 < N := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega
  suffices (∀ p, ¬ M p → b p = cells N g p) ∧ ∃ s, Clear N r s b ∧
      ∃ k, k ≤ 2 * axes.length * n ∧ Walk R (Step M) g k (snap N s b) from this.2
  induction motion with
  | stay ok =>
    obtain ⟨s, c⟩ := clear_exists cover nonneg small (a := (cells N g : P → A → T)) fun _ _ => rfl
    refine ⟨fun _ _ => rfl, s, c, 0, Nat.zero_le _, ?_⟩
    have l : Legal R (snap N s (cells N g : P → A → T)) := fun D hD =>
      let ⟨b, hb, u, _⟩ := snap_joint pos c c
        (fun D hD => let ⟨b, hb, u⟩ := ok D hD; ⟨b, hb, u, u⟩) D hD
      ⟨b, hb, u⟩
    have e : snap N s (cells N g : P → A → T) = g := funext fun p => snap_cells nonneg c rfl
    rw [e] at l ⊢
    exact .stay l
  | @small n b b' _ j near still ih =>
    obtain ⟨seat, s, c, i, si, wi⟩ := ih
    have seat' : ∀ p, ¬ M p → b' p = cells N g p := fun p np => (still p np).trans (seat p np)
    obtain ⟨s', c'⟩ := clear_exists cover nonneg small seat'
    obtain ⟨k, sk, wk⟩ := connect (M := M) all (snap_joint pos c c' j)
      (fun p x => ⟨snap_near nonneg c c' (near p x), snap_near nonneg c' c (near p x).symm⟩)
      fun p np => (snap_cells nonneg c' (seat' p np)).trans (snap_cells nonneg c (seat p np)).symm
    exact ⟨seat', s', c', i + k, by rw [Nat.mul_succ]; omega, wi.trans wk⟩

/-- **A little play opens nothing new in continuous motion.** Start from a whole arrangement and
let all parts move with play, at once and at any speeds. Wherever they are, one shift for every axis
and rounding down gives an arrangement that whole steps reach without play. -/
theorem glide_play [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {movers : List P} {M : P → Prop} (cover : ∀ p, M p → p ∈ movers)
    {N r : Int} (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < N) {R : Rules P A}
    {g : P → A → Int} {b : P → A → T} (glide : Glide (loose N r R) M (cells N g) b) :
    ∃ s, Clear N r s b ∧ ∃ k, Walk R (Step M) g k (snap N s b) :=
  let ⟨_, m⟩ := glide_motion allp all glide
  let ⟨s, c, k, _, w⟩ := play_steps all cover nonneg small m
  ⟨s, c, k, w⟩

/-- Every walk of whole steps of solids is a continuous motion with play. -/
theorem walk_play [Continuum T] {shape : P → (A → Int) → Prop} {M : P → Prop} {g h : P → A → Int}
    {N r : Int} (nonneg : 0 ≤ r) (pos : 0 < N) {k : Nat} (walk : Walk (solids shape) (Step M) g k h) :
    Glide (loose N r (solids shape)) M (cells N g : P → A → T) (cells N h) := by
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ N - 1)
  obtain rfl : N = m + 1 := by omega
  obtain ⟨path, cont, ok, rest⟩ := (walk_ride (T := Coarse m T) walk).glide
  refine ⟨path, cont, fun t D hD => ?_, rest⟩
  obtain ⟨E, hE, rfl⟩ := hD
  obtain ⟨⟨i, j, x, l⟩, hb, h⟩ := ok t E hE
  have less : ((m : Int) + 1) * l - r ≤ (m + 1) * l := by omega
  exact ⟨⟨i, j, x, (m + 1) * l - r⟩, ⟨l, rfl, hb⟩, le_trans (shift_le _ less) h⟩

/-- **With little play the whole arrangements that can be reached stay the same.** -/
theorem play_iff_whole [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {movers : List P} {M : P → Prop} (cover : ∀ p, M p → p ∈ movers)
    {N r : Int} (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < N)
    {shape : P → (A → Int) → Prop} {g h : P → A → Int} :
    Glide (loose N r (solids shape)) M (cells N g : P → A → T) (cells N h) ↔
      ∃ k, Walk (solids shape) (Step M) g k h := by
  constructor
  · intro glide
    obtain ⟨s, c, k, w⟩ := glide_play allp all cover nonneg small glide
    rw [show snap N s (cells N h : P → A → T) = h from funext fun p => snap_cells nonneg c rfl] at w
    exact ⟨k, w⟩
  · rintro ⟨k, w⟩
    refine walk_play nonneg ?_ w
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega

/-- With play, one cell may reach up to `r` units over the near side of the other. -/
theorem legal_loose [Line T] {N r : Int} {shape : P → (A → Int) → Prop} {a : P → A → T} :
    Legal (loose N r (solids shape)) a ↔ ∀ p q c d, p ≠ q → shape p c → shape q d →
      ∃ x, le (shift (a p x) (N * (c x + 1))) (shift (a q x) (N * d x + r)) ∨
        le (shift (a q x) (N * (d x + 1))) (shift (a p x) (N * c x + r)) := by
  have same : ∀ (s t : T) (m n : Int), le (shift s (N * (m + 1))) (shift t (N * n + r)) ↔
      le (shift s (N * (m + 1 - n) - r)) t := fun s t m n => by
    rw [shift_le_shift, Int.mul_sub, Int.sub_sub]
  constructor
  · intro ok p q c d ne hc hd
    obtain ⟨⟨i, j, x, l⟩, ⟨k, e, ⟨e', e'', u⟩ | ⟨e', e'', u⟩⟩, h⟩ :=
      ok _ ⟨_, ⟨p, q, c, d, ne, hc, hd, rfl⟩, rfl⟩
    · simp only at e e' e'' u
      subst e' e'' u e
      exact ⟨x, Or.inl ((same _ _ _ _).2 h)⟩
    · simp only at e e' e'' u
      subst e' e'' u e
      exact ⟨x, Or.inr ((same _ _ _ _).2 h)⟩
  · rintro ok D ⟨E, ⟨p, q, c, d, ne, hc, hd, rfl⟩, rfl⟩
    obtain ⟨x, h | h⟩ := ok p q c d ne hc hd
    · exact ⟨⟨p, q, x, _⟩, ⟨_, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, (same _ _ _ _).1 h⟩
    · exact ⟨⟨q, p, x, _⟩, ⟨_, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩, (same _ _ _ _).1 h⟩

/-- **The same for every rule between the two.** What is legal for parts that fill their cells must
be legal, and what is legal must be legal when every cell is trimmed on its own. -/
theorem play_between [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {movers : List P} {M : P → Prop} (cover : ∀ p, M p → p ∈ movers)
    {N r : Int} (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < N)
    {shape : P → (A → Int) → Prop} {S : Rules P A}
    (low : ∀ a : P → A → T, Legal (loose N 0 (solids shape)) a → Legal S a)
    (high : ∀ a : P → A → T, Legal S a → Legal (loose N r (solids shape)) a)
    {g h : P → A → Int} :
    Glide S M (cells N g : P → A → T) (cells N h) ↔
      ∃ k, Walk (solids shape) (Step M) g k h := by
  constructor
  · rintro ⟨path, cont, ok, rest⟩
    exact (play_iff_whole allp all cover nonneg small).1
      ⟨path, cont, fun t => high _ (ok t), rest⟩
  · rintro ⟨k, w⟩
    have pos : 0 < N := by
      have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
      omega
    obtain ⟨path, cont, ok, rest⟩ := walk_play (T := T) (Int.le_refl 0) pos w
    exact ⟨path, cont, fun t => low _ (ok t), rest⟩

/-- Two trimmed cells that overlap along an axis contain fine cubes that overlap along it. -/
theorem overlap [Continuum T] {s t : T} {D E N e f r : Int} (he : 2 * e < N) (hf : 2 * f < N)
    (sum : e + f ≤ r) (h : ¬ le (shift s (D + N)) (shift t (E + r)))
    (h' : ¬ le (shift t (E + N)) (shift s (D + r))) :
    ∃ i j, (D + e ≤ i ∧ i < D + N - e) ∧ (E + f ≤ j ∧ j < E + N - f) ∧
      ¬ le (shift s (i + 1)) (shift t j) ∧ ¬ le (shift t (j + 1)) (shift s i) := by
  have turn : ∀ n m : Int, le (shift t m) (shift s n) ↔ le t (shift s (n - m)) := fun n m => by
    rw [shift_le_shift, ← shift_zero t, shift_le_shift, shift_shift,
      show 0 + (m - n) = 0 - (n - m) by omega]
  rw [shift_le_shift] at h
  rw [turn] at h'
  obtain ⟨m, low, up⟩ : ∃ m, le (shift s m) t ∧ ¬ le (shift s (m + 1)) t := by
    have up : ¬ le (shift s (whole t - whole s + 1)) t := fun c => by
      have := whole_mono c
      rw [whole_shift] at this
      omega
    have low : le (shift s (whole t - whole s - 1)) t :=
      (total _ _).resolve_right fun c => by
        have := whole_mono c
        rw [whole_shift] at this
        omega
    by_cases c : le (shift s (whole t - whole s)) t
    · exact ⟨_, c, up⟩
    · exact ⟨_, low, by rwa [Int.sub_add_cancel]⟩
  have below : m < D + N - (E + r) := Int.not_le.1 fun c => h (le_trans (shift_le _ c) low)
  have above : D + r - (E + N) ≤ m := Int.not_lt.1 fun c =>
    h' (le_trans ((total _ _).resolve_left up) (shift_le _ c))
  obtain ⟨n, a, b, c, d⟩ : ∃ n, ¬ le (shift s (n + 1)) t ∧ ¬ le t (shift s (n - 1)) ∧
      D + r - (E + N) < n ∧ n < D + N - (E + r) := by
    by_cases c : D + r - (E + N) = m
    · refine ⟨m + 1, fun k => up (le_trans (shift_le _ (by omega)) k), ?_, by omega, by omega⟩
      rwa [Int.add_sub_cancel, ← c]
    · refine ⟨m, up, fun k => ?_, by omega, below⟩
      have := whole_mono (le_trans low k)
      rw [whole_shift, whole_shift] at this
      omega
  obtain ⟨j, k⟩ : ∃ j, (D + e ≤ j + n ∧ j + n < D + N - e) ∧ (E + f ≤ j ∧ j < E + N - f) := by
    by_cases c : E + f ≤ D + e - n
    · exact ⟨D + e - n, by omega, by omega⟩
    · exact ⟨E + f, by omega, by omega⟩
  refine ⟨j + n, j, k.1, k.2, ?_, ?_⟩
  · rwa [shift_le_shift, show j + n + 1 - j = n + 1 by omega]
  · rwa [turn, show j + n - (j + 1) = n - 1 by omega]

/-- **The same for printed parts.** Every part is made of fine cubes, `N` of them along a cell. It
stays inside its full cells, and it contains each of its cells trimmed on all sides by its own
`trim`. The trims of two parts add up to at most `r` fine cubes. -/
theorem printed_iff_whole [Continuum T] {parts : List P} {axes : List A} (allp : ∀ p, p ∈ parts)
    (all : ∀ x, x ∈ axes) {movers : List P} {M : P → Prop} (cover : ∀ p, M p → p ∈ movers)
    {N r : Int} (nonneg : 0 ≤ r) (small : (movers.length + 1 : Int) * r < N)
    {shape fine : P → (A → Int) → Prop} {trim : P → Int}
    (inside : ∀ p c, fine p c → shape p fun x => c x / N)
    (filled : ∀ p d, shape p d → ∀ c,
      (∀ x, N * d x + trim p ≤ c x ∧ c x < N * d x + N - trim p) → fine p c)
    (thick : ∀ p, 2 * trim p < N) (gap : ∀ p q, p ≠ q → trim p + trim q ≤ r)
    {g h : P → A → Int} :
    Glide (solids fine) M (cells N g : P → A → T) (cells N h) ↔
      ∃ k, Walk (solids shape) (Step M) g k h := by
  have pos : 0 < N := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega
  have room : ∀ c : Int, c + 1 ≤ N * (c / N + 1) ∧ N * (c / N) + 0 ≤ c := fun c => by
    have l := Int.lt_ediv_add_one_mul_self c pos
    have u := Int.mul_ediv_self_le (x := c) (k := N) (by omega)
    rw [Int.mul_comm] at l
    omega
  refine play_between allp all cover nonneg small (fun a ok => ?_) fun a ok => ?_
  · refine legal_solids.2 fun p q c d ne hc hd => ?_
    obtain ⟨x, h | h⟩ := legal_loose.1 ok p q _ _ ne (inside p c hc) (inside q d hd)
    · exact ⟨x, Or.inl (le_trans (shift_le _ (room _).1) (le_trans h (shift_le _ (room _).2)))⟩
    · exact ⟨x, Or.inr (le_trans (shift_le _ (room _).1) (le_trans h (shift_le _ (room _).2)))⟩
  · refine legal_loose.2 fun p q c d ne hc hd => Classical.byContradiction fun none => ?_
    have pick := fun x => overlap (s := a p x) (t := a q x) (D := N * c x) (E := N * d x)
      (thick p) (thick q) (gap p q ne)
      (fun h => none ⟨x, Or.inl (by rwa [Int.mul_add, Int.mul_one])⟩)
      (fun h => none ⟨x, Or.inr (by rwa [Int.mul_add, Int.mul_one])⟩)
    obtain ⟨i, hi⟩ := Classical.axiomOfChoice pick
    obtain ⟨j, hj⟩ := Classical.axiomOfChoice hi
    obtain ⟨x, h | h⟩ := legal_solids.1 ok p q i j ne (filled p c hc i fun x => (hj x).1)
      (filled q d hd j fun x => (hj x).2.1)
    · exact (hj x).2.2.1 h
    · exact (hj x).2.2.2 h

end GridMotion

#print axioms GridMotion.whole_steps
#print axioms GridMotion.step_slides
#print axioms GridMotion.small_iff_whole
#print axioms GridMotion.glide_whole_steps
#print axioms GridMotion.glide_iff_whole
#print axioms GridMotion.glide_iff_rounded
#print axioms GridMotion.single_steps
#print axioms GridMotion.glide_iff_single
#print axioms GridMotion.hook_together
#print axioms GridMotion.hook_needs_groups
#print axioms GridMotion.play_steps
#print axioms GridMotion.glide_play
#print axioms GridMotion.play_iff_whole
#print axioms GridMotion.play_between
#print axioms GridMotion.printed_iff_whole
