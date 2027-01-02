/-!
WORK IN PROGRESS. Proved: `whole_steps`, the main theorem, for motions in small steps, its
converse for solids `step_slides`, both together in `small_iff_whole`, and the example
`hook_needs_groups`. Still unproved: the step from continuous motion to small steps.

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

/-! ### Groups are needed -/

/-- A whole step of a single part. -/
def Solo (M : P → Prop) (g h : P → A → Int) : Prop :=
  ∃ (p : P) (x : A) (e : Int), (e = 1 ∨ e = -1) ∧ M p ∧ h p x = g p x + e ∧
    ∀ q y, (q = p → y ≠ x) → h q y = g q y

theorem Solo.step {M : P → Prop} {g h : P → A → Int} : Solo M g h → Step M g h :=
  fun ⟨p, x, e, unit, m, go, rest⟩ =>
    ⟨(· = p), x, e, unit, ⟨p, rfl⟩, fun _ c => c ▸ m, fun _ c => c ▸ go, rest⟩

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

end GridMotion

#print axioms GridMotion.whole_steps
#print axioms GridMotion.step_slides
#print axioms GridMotion.small_iff_whole
#print axioms GridMotion.hook_together
#print axioms GridMotion.hook_needs_groups
