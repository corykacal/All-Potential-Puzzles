/-!
WORK IN PROGRESS. Proved: `whole_steps`, the main theorem, for motions in small steps. Still
unproved: the converse for solids, the fixed box, the example with two hooked parts, and the step
from continuous motion to small steps.

Whole steps are enough.

Take a puzzle whose parts are solids made of unit cubes. The parts can slide but never turn. The
fixed box is one more part. Continuous motion, with many parts moving at once and at different
speeds, reaches nothing that whole steps cannot reach. In a whole step one group of parts slides
by one cell along one axis.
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

/-- A fine grid whose cells are cut into `N + 1` equal pieces. -/
def Fine (_ : Nat) : Type := Int

instance (N : Nat) : Line (Fine N) where
  le := fun s t : Int => s ≤ t
  le_trans := Int.le_trans
  zero := (0 : Int)
  shift := fun (t n : Int) => (t + n * (N + 1 : Int) : Int)
  shift_zero := fun (t : Int) => by
    show t + 0 * (N + 1 : Int) = t
    omega
  shift_shift := fun (t m n : Int) => by
    show t + m * (N + 1 : Int) + n * (N + 1 : Int) = t + (m + n) * (N + 1 : Int)
    rw [Int.add_mul, Int.add_assoc]
  shift_mono := fun _ h => Int.add_le_add_right h _
  shift_le := fun (t : Int) _ _ h =>
    Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right h (by omega)) t
  whole := fun t : Int => t / (N + 1 : Int)
  whole_zero := Int.zero_ediv _
  whole_mono := fun h => Int.ediv_le_ediv (by omega) h
  whole_shift := fun t n => Int.add_mul_ediv_right t n (by omega)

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

end GridMotion

#print axioms GridMotion.whole_steps
