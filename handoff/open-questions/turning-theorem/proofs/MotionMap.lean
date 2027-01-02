-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `GridMotion.lean`, `UniversalPuzzle.lean` and `PlatesOnRods.lean`, in this order.

Every rigid mechanism is a finite puzzle, and sliding blocks play the same puzzle.

Take a mechanism with finitely many parts that slide, turn, tumble or jam halfway, such as a key that
goes in and then turns, or a Helicopter Cube. The player sees a reading, which is one of several
pictures for every arrangement of the parts. Stopping partway is just one more arrangement. This
file proves that only finitely many stops matter, and that a closed box of blocks that only slide
does the same. In both mechanisms all parts may move at once, at any speeds, and stop anywhere.

What is assumed about the mechanism. Let `X` be the collection of its legal arrangements. Some sets
of arrangements are called open. They tell what it means to be close, and no law is asked of them.
A `FiniteMap` puts every arrangement into one of finitely many cells, such that
* all arrangements of a cell show the same picture (`alike`),
* any two arrangements of a cell are joined by a continuous motion inside the cell (`join`),
* if an arrangement `x` is a limit of arrangements of a cell, then a continuous motion leads from
  `x` straight into this cell (`enter`).

Why this is true for solids. This step is not in Lean. Let the parts be finitely many rigid solids
whose shapes are given by polynomial equations and inequalities, and the reading too. The pose of a
part is a shift and a rotation matrix. So the legal arrangements with a given picture form a
semialgebraic set. Such a set has finitely many connected pieces, and two points of a piece are
joined by a path inside it. This gives the cells with `alike` and `join`. The curve selection lemma
gives `enter`. Both are in Basu, Pollack and Roy, Algorithms in Real Algebraic Geometry. For
mechanisms the cells are due to J. Schwartz and M. Sharir, On the piano movers' problem II (1983,
https://www.math.tau.ac.il/~michas/ss2.pdf). See research/universal/mixed_motion.md.

How changes are counted. Look at a motion at finitely many times and count how often the picture
differs from the one before. A motion changes exactly `k` times when `k` is the largest number that
can be seen in this way (`Changes`). Nothing else is asked of the motion, so this covers pictures
that last for a single moment, borders that belong to either side, and wild motions. A wild motion
with infinitely many changes has no such number.

What is proved:

* `moves_iff_walk`. A continuous motion with exactly `k` changes leads from `x` to `y` if and only
  if a walk through touching cells leads from the cell of `x` to the cell of `y` and changes the
  picture in exactly `k` steps. Two cells touch when one of them has a point that is a limit of the
  other.
* `tame`. If any continuous motion leads from `x` to `y`, even one that changes infinitely often,
  then one with finitely many changes does.
* `moves_iff_route`. A room is a collection of all arrangements that can be joined without a change.
  Rooms are defined without cells. They are the positions of a puzzle, and two rooms are joined by a
  move when a motion with exactly one change joins them. Then motions with exactly `k` changes are
  the same as solutions with exactly `k` moves. All moves can be reversed (`puzzle_undoable`), and
  there are at most as many rooms as cells (`rooms_le_cells`).
* `sliding_twin`, the main theorem. For every mechanism with a finite map there is a closed box of
  loose solid blocks made of unit cubes, as in `PlatesOnRods.lean`. Each arrangement of the box
  stands for an arrangement of the mechanism and shows its picture. Between any two arrangements of
  the box a continuous sliding motion with exactly `k` changes exists if and only if the mechanism
  has a continuous motion with exactly `k` changes between the two arrangements that they stand for.
  Every room of the mechanism is met. The blocks can be anywhere, not only at whole cubes, and the
  box is read after rounding all places down.
* `sliding_box`. The same for plays that slide one block by one cube at a time.
* `edgeMap`. A small example of a finite map. It shows that the three assumptions can be met.

How the proof works. To get a walk from a motion, count the changes up to the time `t`. This count
never jumps by two. Close to `t` the motion visits only cells that have the arrangement at `t` as a
limit. So the walk can be carried on past every time, and time has no gaps (`creep`). For the
converse, motions are put one after the other, and their changes add up (`Counter.glue`).

For the box there is one trap. Two plates may pass from one cube to the next at the same moment.
Then the reading could jump over a position, and the number of changes would be wrong. The machine
of `UniversalPuzzle.lean` has a pointer, and no other switch can change the reading
(`pointer_machine`). While plates move, take the plates from the later arrangement and the rods from
the earlier one. This is still legal. Every rod then asks about one plate, so every mixture of the
two plate settings is legal (`mixtures`). On the way from one to the other the pointer moves at most
once. So the reading stays or makes one move (`pointed_mix`, `near_read`).

Related work. Schwartz and Sharir ask which arrangements can be joined. They have no reading, no
count and no second mechanism. B. Faltings, Qualitative kinematics in mechanisms (1987,
https://ijcai.org/proceedings/1987/86), and E. Sacks, Model-based kinematic simulation (1992), cut
the arrangements of machines into regions and describe motions by the regions they pass. R. Merkle
and others, Mechanical computing systems using only links and rotary joints
(https://arxiv.org/abs/1801.03534), design logic without sliding parts. No earlier theorem was found
which says that one kind of joint can replace all others with the same counts.

What is not covered. That solids with polynomial shapes have a finite map is published and is used
here as a hypothesis. Boxes whose parts only turn are treated in `CrossedShafts.lean`, and
`TurningTwin.lean` joins that file with this one. The file says nothing about the number of cells,
travel, loops, forces, or how a hand reaches the parts. It keeps which pictures follow each other
and how many changes are needed, and not the full shape of the space of arrangements.
-/

namespace MotionMap

open GridMotion (Line Continuum Around lt mark le_self lt_of_lt_le lt_of_le_lt le_of_lt shift_up
  shift_down mark_le mark_zero continuous_id continuous_shift continuous_neg)
open GridMotion.Line (le le_trans zero shift shift_zero shift_shift shift_mono shift_le)
open GridMotion.Continuum (antisymm total dense neg neg_neg neg_le neg_zero)
open PlatesOnRods (Listed Puzzle Box Place)

variable {T X C P : Type} [Continuum T]

/-! ### Counting the changes of a reading -/

/-- Somebody looks at `m + 1` times, one after the other, and sees another reading each time. -/
def Seen (g : T → P) (m : Nat) : Prop :=
  ∃ τ : Nat → T, ∀ i, i < m → le (τ i) (τ (i + 1)) ∧ g (τ i) ≠ g (τ (i + 1))

/-- The reading `g` changes exactly `k` times. This is the largest number of changes that can be
seen by looking finitely often. Nothing else is asked of `g`. -/
def Changes (g : T → P) (k : Nat) : Prop := Seen g k ∧ ¬ Seen g (k + 1)

/-- `N t` tells how many changes have happened up to the time `t`. -/
structure Counter (g : T → P) (k : Nat) (N : T → Nat) : Prop where
  up : ∀ {s t}, le s t → N s ≤ N t
  top : ∀ t, N t ≤ k
  full : ∀ j, j ≤ k → ∃ t, N t = j
  same : ∀ {s t}, N s = N t → g s = g t
  next : ∀ {s t}, N t = N s + 1 → g s ≠ g t

theorem Counter.seen {g : T → P} {k : Nat} {N : T → Nat} (c : Counter g k N) : Seen g k := by
  have : ∀ j, ∃ t, j ≤ k → N t = j := fun j => by
    by_cases h : j ≤ k
    · exact (c.full j h).imp fun _ e _ => e
    · exact ⟨zero, fun i => absurd i h⟩
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice this
  refine ⟨τ, fun i h => ?_⟩
  have a := hτ i (by omega)
  have b := hτ (i + 1) (by omega)
  refine ⟨(total _ _).resolve_right fun d => ?_, c.next (by omega)⟩
  have := c.up d
  omega

theorem Counter.bound {g : T → P} {k m : Nat} {N : T → Nat} (c : Counter g k N) (s : Seen g m) :
    m ≤ k := by
  obtain ⟨τ, h⟩ := s
  have climb : ∀ i, i ≤ m → i ≤ N (τ i) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro l
      have a := ih (by omega)
      have b := h i (by omega)
      have u := c.up b.1
      have n : N (τ i) ≠ N (τ (i + 1)) := fun e => b.2 (c.same e)
      omega
  exact Nat.le_trans (climb m (Nat.le_refl m)) (c.top _)

theorem Counter.changes {g : T → P} {k : Nat} {N : T → Nat} (c : Counter g k N) : Changes g k :=
  ⟨c.seen, fun s => by have := c.bound s; omega⟩

/-- A row of looks that ends at the time `t` or earlier. -/
def Upto (g : T → P) (t : T) (m : Nat) : Prop :=
  ∃ τ : Nat → T, le (τ m) t ∧ ∀ i, i < m → le (τ i) (τ (i + 1)) ∧ g (τ i) ≠ g (τ (i + 1))

open Classical in
theorem Upto.more {g : T → P} {m : Nat} {s t : T} {τ : Nat → T} (st : le s t) (a : le (τ m) s)
    (h : ∀ i, i < m → le (τ i) (τ (i + 1)) ∧ g (τ i) ≠ g (τ (i + 1))) (ne : g (τ m) ≠ g s) :
    Upto g t (m + 1) := by
  refine ⟨fun i => if i ≤ m then τ i else s, ?_, fun i hi => ?_⟩
  · simp only [if_neg (Nat.not_succ_le_self m)]
    exact st
  · by_cases e : i = m
    · subst e
      simp only [if_neg (Nat.not_succ_le_self i), Nat.le_refl, if_true]
      exact ⟨a, ne⟩
    · simp only [if_pos (show i ≤ m by omega), if_pos (show i + 1 ≤ m by omega)]
      exact h i (by omega)

open Classical in
/-- If a reading changes `k` times, then the changes can be counted as they happen. -/
theorem Changes.counter {g : T → P} {k : Nat} (c : Changes g k) : ∃ N, Counter g k N := by
  have bound : ∀ t m, Upto g t m → m ≤ k := by
    intro t m ⟨τ, _, h⟩
    refine Classical.byContradiction fun big => c.2 ⟨τ, fun i hi => h i (by omega)⟩
  have best : ∀ t, ∃ m, Upto g t m ∧ ∀ n, Upto g t n → n ≤ m := by
    intro t
    have : ∀ d, ∃ m, Upto g t m ∧ ((∀ n, Upto g t n → n ≤ m) ∨ d ≤ m) := by
      intro d
      induction d with
      | zero => exact ⟨0, ⟨fun _ => t, le_self t, fun i h => by omega⟩, .inr (Nat.zero_le _)⟩
      | succ d ih =>
        obtain ⟨m, a, b⟩ := ih
        by_cases e : ∃ n, Upto g t n ∧ m < n
        · obtain ⟨n, hn, l⟩ := e
          rcases b with b | b
          · have := b n hn
            omega
          · exact ⟨n, hn, .inr (by omega)⟩
        · exact ⟨m, a, .inl fun n hn => Nat.le_of_not_lt fun l => e ⟨n, hn, l⟩⟩
    obtain ⟨m, a, b⟩ := this (k + 1)
    rcases b with b | b
    · exact ⟨m, a, b⟩
    · have := bound t m a
      omega
  obtain ⟨N, hN⟩ := Classical.axiomOfChoice best
  have upto : ∀ {s t : T} {m}, le s t → Upto g s m → Upto g t m := fun st ⟨τ, a, h⟩ =>
    ⟨τ, le_trans a st, h⟩
  have up : ∀ {s t}, le s t → N s ≤ N t := fun {s t} st => (hN t).2 _ (upto st (hN s).1)
  -- the reading at the end of a longest row is the reading now
  have last : ∀ {t : T} {τ : Nat → T}, le (τ (N t)) t →
      (∀ i, i < N t → le (τ i) (τ (i + 1)) ∧ g (τ i) ≠ g (τ (i + 1))) → g (τ (N t)) = g t := by
    intro t τ a h
    refine Classical.byContradiction fun ne => ?_
    have := (hN t).2 _ (Upto.more (le_self t) a h ne)
    omega
  have same' : ∀ {s t}, le s t → N s = N t → g s = g t := by
    intro s t st e
    obtain ⟨τ, a, h⟩ := (hN s).1
    have b := le_trans a st
    have i := h
    rw [e] at b i
    exact (last a h).symm.trans ((by rw [e] : g (τ (N s)) = g (τ (N t))).trans (last b i))
  have same : ∀ {s t}, N s = N t → g s = g t := fun {s t} e =>
    (total s t).elim (fun h => same' h e) fun h => (same' h e.symm).symm
  -- every look in a longest row comes right after the change that it counts
  have exact' : ∀ {t : T} {τ : Nat → T}, le (τ (N t)) t →
      (∀ i, i < N t → le (τ i) (τ (i + 1)) ∧ g (τ i) ≠ g (τ (i + 1))) →
      ∀ i, i ≤ N t → N (τ i) = i := by
    intro t τ a h
    have gain : ∀ i, i < N t → N (τ i) + 1 ≤ N (τ (i + 1)) := by
      intro i hi
      have u := up (h i hi).1
      have n : N (τ i) ≠ N (τ (i + 1)) := fun e => (h i hi).2 (same e)
      omega
    have low : ∀ i, i ≤ N t → i ≤ N (τ i) := by
      intro i
      induction i with
      | zero => exact fun _ => Nat.zero_le _
      | succ i ih =>
        intro l
        have := ih (by omega)
        have := gain i (by omega)
        omega
    have high : ∀ d i, i + d = N t → N (τ i) ≤ i := by
      intro d
      induction d with
      | zero =>
        intro i e
        have := up a
        have e : i = N t := by omega
        subst e
        exact this
      | succ d ih =>
        intro i e
        have := ih (i + 1) (by omega)
        have := gain i (by omega)
        omega
    intro i l
    have := low i l
    have := high (N t - i) i (by omega)
    omega
  have full : ∀ j, j ≤ k → ∃ t, N t = j := by
    intro j hj
    obtain ⟨τ, h⟩ := c.1
    have e : N (τ k) = k := by
      have := bound _ _ (hN (τ k)).1
      have := (hN (τ k)).2 k ⟨τ, le_self _, h⟩
      omega
    obtain ⟨σ, a, i⟩ := (hN (τ k)).1
    exact ⟨σ j, exact' a i j (by omega)⟩
  refine ⟨N, up, fun t => bound t _ (hN t).1, full, same, fun {s t} e eq => ?_⟩
  obtain ⟨τ, a, h⟩ := (hN t).1
  have x := exact' a h (N s) (by omega)
  have y := exact' a h (N t) (Nat.le_refl _)
  have z := (h (N s) (by omega)).2
  rw [← e] at z
  exact z ((same x).trans (eq.trans (same y).symm))

theorem changes_iff {g : T → P} {k : Nat} : Changes g k ↔ ∃ N, Counter g k N :=
  ⟨Changes.counter, fun ⟨_, c⟩ => c.changes⟩

theorem Counter.symm_time {g : T → P} {k : Nat} {N : T → Nat} (c : Counter g k N) (n : Int) :
    Counter (fun t => g (shift (neg t) n)) k fun t => k - N (shift (neg t) n) where
  up := fun {s t} h => by
    have := c.up (shift_mono n (neg_le h))
    omega
  top := fun t => Nat.sub_le _ _
  full := fun j hj => by
    obtain ⟨t, e⟩ := c.full (k - j) (Nat.sub_le _ _)
    refine ⟨neg (shift t (-n)), ?_⟩
    show k - N _ = j
    rw [neg_neg, shift_shift, Int.add_left_neg, shift_zero]
    omega
  same := fun {s t} e => c.same (by
    have := c.top (shift (neg s) n)
    have := c.top (shift (neg t) n)
    omega)
  next := fun {s t} e => (c.next (by
    have := c.top (shift (neg s) n)
    have := c.top (shift (neg t) n)
    omega)).symm


/-! ### Mechanisms -/

/-- A mechanism. `X` is the collection of its legal arrangements: where all parts are and how they
are turned. `Open` lists sets of arrangements that say what it means to be close. Every collection
of sets is allowed here. The player sees `shows x`. -/
structure Mechanism (X P : Type) where
  Open : (X → Prop) → Prop
  shows : X → P

/-- A continuous motion. It is given for all times, and every arrangement on the way is legal. All
parts may move at once. -/
def Mechanism.Flow (M : Mechanism X P) (f : T → X) : Prop :=
  ∀ U, M.Open U → ∀ t, U (f t) → Around t fun w => U (f w)

/-- A continuous motion that rests at `x` up to the time zero and at `y` from the time `n` on. -/
structure Mechanism.Trip (M : Mechanism X P) (x y : X) (n : Nat) (f : T → X) : Prop where
  flow : M.Flow f
  early : ∀ t, le t zero → f t = x
  late : ∀ t, le (mark n) t → f t = y

variable (T) in
/-- A continuous motion leads from `x` to `y`, and on the way the reading changes exactly `k`
times. -/
def Mechanism.Moves (M : Mechanism X P) (x : X) (k : Nat) (y : X) : Prop :=
  ∃ (n : Nat) (f : T → X), M.Trip x y n f ∧ Changes (fun t => M.shows (f t)) k

/-- Arrangements with the property `D` come as close to `x` as you like. -/
def Mechanism.Close (M : Mechanism X P) (x : X) (D : X → Prop) : Prop :=
  ∀ U, M.Open U → U x → ∃ y, D y ∧ U y

variable (T) in
/-- A finite map of a mechanism. Every arrangement lies in one cell, and the names of the cells form
a finite type `C`. -/
structure FiniteMap (M : Mechanism X P) (C : Type) where
  cell : X → C
  /-- All arrangements of a cell show the same. -/
  alike : ∀ x y, cell x = cell y → M.shows x = M.shows y
  /-- Any two arrangements of a cell are joined by a motion inside the cell. -/
  join : ∀ x y, cell x = cell y →
    ∃ (n : Nat) (f : T → X), M.Trip x y n f ∧ ∀ t, cell (f t) = cell x
  /-- If `x` is a limit of arrangements of the cell `d`, then a motion leads from `x` straight
  into `d`. -/
  enter : ∀ x d, M.Close x (fun y => cell y = d) →
    ∃ (y : X) (n : Nat) (f : T → X), M.Trip x y n f ∧ ∀ t, ¬ le t zero → cell (f t) = d

variable {M : Mechanism X P} {x y z : X} {j k m n : Nat} {f g : T → X}

/-! ### Playing backwards and one motion after the other -/

theorem flow_const (x : X) : M.Flow fun _ : T => x := fun _ _ t h =>
  ⟨_, _, shift_down t, shift_up t, fun _ _ _ => h⟩

theorem trip_const (x : X) (n : Nat) : M.Trip x x n fun _ : T => x :=
  ⟨flow_const x, fun _ _ => rfl, fun _ _ => rfl⟩

theorem flow_pull {h : T → T} (cf : M.Flow f) (ch : GridMotion.Continuous h) :
    M.Flow fun t => f (h t) := fun U oU t u => (cf U oU (h t) u).pull ch

theorem Mechanism.Trip.symm (h : M.Trip x y n f) : M.Trip y x n fun t => f (shift (neg t) n) where
  flow := flow_pull h.flow ((continuous_shift _).comp continuous_neg)
  early := fun t e => h.late _ (by
    have := shift_mono n (neg_le e)
    rwa [neg_zero] at this)
  late := fun t e => h.early _ (by
    have := shift_mono n (neg_le e)
    rwa [GridMotion.neg_mark, GridMotion.shift_mark, Int.add_left_neg, mark_zero] at this)

theorem Mechanism.Moves.symm (h : M.Moves T x k y) : M.Moves T y k x := by
  obtain ⟨n, f, trip, c⟩ := h
  obtain ⟨N, c⟩ := c.counter
  exact ⟨n, _, trip.symm, (c.symm_time n).changes⟩

open Classical in
/-- First `f`, then `g`. -/
noncomputable def glue (m : Nat) (f g : T → X) : T → X :=
  fun t => if le t (mark m) then f t else g (shift t (-m))

theorem mark_back (m : Nat) : shift (mark m : T) (-m) = zero := by
  rw [GridMotion.shift_mark, Int.add_right_neg, mark_zero]

theorem zero_mark (m : Nat) : le (zero : T) (mark m) := by
  rw [← mark_zero]
  exact mark_le (by omega)

theorem later {t : T} (m : Nat) (h : ¬ le t (mark m)) : ¬ le (shift t (-m)) zero := fun c => h (by
  have := shift_mono m c
  rwa [shift_shift, Int.add_left_neg, shift_zero] at this)

theorem later_back {t : T} (m : Nat) (h : ¬ le t zero) : ¬ le (shift t m) (mark m) := fun c => h (by
  have := shift_mono (-m) c
  rwa [shift_shift, Int.add_right_neg, shift_zero, mark_back] at this)

theorem glue_early {t : T} (h : le t (mark m)) : glue m f g t = f t := if_pos h

theorem glue_late {t : T} (h : ¬ le t (mark m)) : glue m f g t = g (shift t (-m)) := if_neg h

theorem Mechanism.Trip.glue (u : M.Trip x y m f) (v : M.Trip y z n g) :
    M.Trip x z (m + n) (glue m f g) where
  flow := by
    intro U oU t h
    by_cases a : le t (mark m)
    · rw [glue_early a] at h
      by_cases b : le (mark m) t
      · have i : U (g (shift t (-m))) := by
          have e := antisymm a b
          rw [e, mark_back, v.early _ (le_self _), ← u.late _ (le_self _), ← e]
          exact h
        refine ((u.flow U oU t h).and ((v.flow U oU _ i).pull (continuous_shift _))).mono
          fun w q => ?_
        by_cases c : le w (mark m)
        · rw [glue_early c]
          exact q.1
        · rw [glue_late c]
          exact q.2
      · refine ((u.flow U oU t h).and ((continuous_id t _).2 b)).mono fun w q => ?_
        rw [glue_early (le_of_lt q.2)]
        exact q.1
    · rw [glue_late a] at h
      refine (((v.flow U oU _ h).pull (continuous_shift _)).and
        ((continuous_id t _).1 a)).mono fun w q => ?_
      rw [glue_late q.2]
      exact q.1
  early := fun t h => by
    rw [glue_early (le_trans h (zero_mark m))]
    exact u.early t h
  late := fun t h => by
    have past : le (mark n) (shift t (-m)) := by
      have := shift_mono (-m) h
      rwa [GridMotion.shift_mark,
        (by omega : ((m + n : Nat) : Int) + -(m : Int) = n)] at this
    by_cases a : le t (mark m)
    · rw [glue_early a]
      have b : le (mark m) t := le_trans (mark_le (by omega)) h
      have e := antisymm a b
      rw [e, mark_back] at past
      rw [u.late t b, ← v.early _ (le_self _), v.late _ past]
    · rw [glue_late a]
      exact v.late _ past

theorem Counter.end {r : T → P} {N : T → Nat} (c : Counter r k N) {t : T}
    (rest : ∀ s, le t s → r s = r t) : N t = k := by
  refine Classical.byContradiction fun ne => ?_
  have := c.top t
  obtain ⟨s, e⟩ := c.full (N t + 1) (by omega)
  exact c.next e (rest s ((total t s).resolve_right fun d => by
    have := c.up d
    omega)).symm

theorem Counter.begin {r : T → P} {N : T → Nat} (c : Counter r k N) {t : T}
    (rest : ∀ s, le s t → r s = r t) : N t = 0 := by
  refine Classical.byContradiction fun ne => ?_
  have := c.top t
  obtain ⟨s, e⟩ := c.full (N t - 1) (by omega)
  exact c.next (by omega : N t = N s + 1) (rest s ((total s t).resolve_right fun d => by
    have := c.up d
    omega))

open Classical in
/-- The changes of two motions add up. -/
theorem Counter.glue {N N' : T → Nat} (u : M.Trip x y m f) (v : M.Trip y z n g)
    (a : Counter (fun t => M.shows (f t)) j N) (b : Counter (fun t => M.shows (g t)) k N') :
    Counter (fun t => M.shows (glue m f g t)) (j + k)
      fun t => if le t (mark m) then N t else j + N' (shift t (-m)) := by
  have fin : N (mark m) = j := a.end fun s h => by
    show M.shows (f s) = M.shows (f (mark m))
    rw [u.late s h, u.late _ (le_self _)]
  have ini : N' zero = 0 := b.begin fun s h => by
    show M.shows (g s) = M.shows (g zero)
    rw [v.early s h, v.early _ (le_self _)]
  have joint : M.shows (f (mark m)) = M.shows (g zero) := by
    rw [u.late _ (le_self _), v.early _ (le_self _)]
  have after : ∀ {t : T}, ¬ le t (mark m) → le (mark m) t := fun h => (total _ _).resolve_left h
  refine ⟨fun {s t} h => ?_, fun t => ?_, fun i hi => ?_, fun {s t} e => ?_, fun {s t} e => ?_⟩
  · dsimp only
    by_cases p : le t (mark m)
    · rw [if_pos p, if_pos (le_trans h p)]
      exact a.up h
    · rw [if_neg p]
      by_cases q : le s (mark m)
      · rw [if_pos q]
        have := a.top s
        omega
      · rw [if_neg q]
        have := b.up (shift_mono (-m) h)
        omega
  · dsimp only
    by_cases p : le t (mark m)
    · rw [if_pos p]
      have := a.top t
      omega
    · rw [if_neg p]
      have := b.top (shift t (-m))
      omega
  · dsimp only
    by_cases p : i ≤ j
    · obtain ⟨t, e⟩ := a.full i p
      by_cases q : le t (mark m)
      · exact ⟨t, by rw [if_pos q, e]⟩
      · refine ⟨mark m, ?_⟩
        rw [if_pos (le_self _)]
        have := a.up (after q)
        omega
    · obtain ⟨t, e⟩ := b.full (i - j) (by omega)
      have pos : ¬ le t zero := fun h => by
        have := b.up h
        omega
      refine ⟨shift t m, ?_⟩
      rw [if_neg (later_back m pos), shift_shift, Int.add_right_neg, shift_zero]
      omega
  · dsimp only at e ⊢
    have cross : ∀ {s t}, le s (mark m) → ¬ le t (mark m) → N s = j + N' (shift t (-m)) →
        M.shows (f s) = M.shows (g (shift t (-m))) := fun {s t} _ _ e => by
      have := a.top s
      exact (a.same (by omega : N s = N (mark m))).trans
        (joint.trans (b.same (by omega : N' zero = N' (shift t (-m)))))
    by_cases p : le s (mark m) <;> by_cases q : le t (mark m)
    · rw [if_pos p, if_pos q] at e
      rw [glue_early p, glue_early q]
      exact a.same e
    · rw [if_pos p, if_neg q] at e
      rw [glue_early p, glue_late q]
      exact cross p q e
    · rw [if_neg p, if_pos q] at e
      rw [glue_late p, glue_early q]
      exact (cross q p e.symm).symm
    · rw [if_neg p, if_neg q] at e
      rw [glue_late p, glue_late q]
      exact b.same (by omega)
  · dsimp only at e ⊢
    by_cases p : le s (mark m) <;> by_cases q : le t (mark m)
    · rw [if_pos p, if_pos q] at e
      rw [glue_early p, glue_early q]
      exact a.next e
    · rw [if_pos p, if_neg q] at e
      rw [glue_early p, glue_late q]
      have := a.top s
      by_cases c : N s = j
      · intro i
        refine b.next (by omega : N' (shift t (-m)) = N' zero + 1) ?_
        exact joint.symm.trans ((a.same (by omega : N (mark m) = N s)).trans i)
      · intro i
        refine a.next (by omega : N (mark m) = N s + 1) ?_
        exact i.trans ((b.same (by omega : N' (shift t (-m)) = N' zero)).trans joint.symm)
    · rw [if_neg p, if_pos q] at e
      have := a.top t
      omega
    · rw [if_neg p, if_neg q] at e
      rw [glue_late p, glue_late q]
      exact b.next (by omega)

theorem Mechanism.Moves.trans (u : M.Moves T x j y) (v : M.Moves T y k z) :
    M.Moves T x (j + k) z := by
  obtain ⟨m, f, uf, a⟩ := u
  obtain ⟨n, g, vg, b⟩ := v
  obtain ⟨N, a⟩ := a.counter
  obtain ⟨N', b⟩ := b.counter
  exact ⟨_, _, uf.glue vg, (Counter.glue uf vg a b).changes⟩

/-- A reading that never changes. -/
theorem changes_zero {g : T → P} (h : ∀ s t, g s = g t) : Changes g 0 :=
  (⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ hj => ⟨zero, by omega⟩, fun _ => h _ _,
    fun e => by omega⟩ : Counter g 0 fun _ => 0).changes

open Classical in
/-- A reading that changes right after the time zero. -/
theorem changes_one {g : T → P} {p q : P} (pq : p ≠ q) (low : ∀ t, le t zero → g t = p)
    (high : ∀ t, ¬ le t zero → g t = q) : Changes g 1 := by
  refine (⟨fun {s t} h => ?_, fun t => ?_, fun j hj => ?_, fun {s t} e => ?_, fun {s t} e => ?_⟩ :
    Counter g 1 fun t => if le t zero then 0 else 1).changes
  · dsimp only
    by_cases a : le t zero
    · rw [if_pos a, if_pos (le_trans h a)]
      exact Nat.le_refl _
    · rw [if_neg a]
      by_cases b : le s zero <;> simp [b]
  · dsimp only
    by_cases a : le t zero <;> simp [a]
  · by_cases a : j = 0
    · exact ⟨zero, by simp [a, le_self]⟩
    · exact ⟨shift zero 1, by
        rw [if_neg (shift_up zero)]
        omega⟩
  · by_cases a : le s zero <;> by_cases b : le t zero
    · rw [low s a, low t b]
    · simp [a, b] at e
    · simp [a, b] at e
    · rw [high s a, high t b]
  · by_cases a : le s zero <;> by_cases b : le t zero
    · simp [a, b] at e
    · rw [low s a, high t b]
      exact pq
    · simp [a, b] at e
    · simp [a, b] at e

theorem moves_stay (x : X) : M.Moves T x 0 x := ⟨0, _, trip_const x 0, changes_zero fun _ _ => rfl⟩

/-! ### Walks of cells -/

/-- One of the two cells has a point that is a limit of points of the other cell. -/
def Touch (M : Mechanism X P) (cell : X → C) (c d : C) : Prop :=
  (∃ x, cell x = c ∧ M.Close x fun y => cell y = d) ∨ ∃ x, cell x = d ∧ M.Close x fun y => cell y = c

/-- A walk that passes from a cell to a touching cell in every step. The number counts the steps in
which the reading changes. -/
inductive CellWalk (M : Mechanism X P) (cell : X → C) (x : X) : Nat → X → Prop
  | stay {y} : cell y = cell x → CellWalk M cell x 0 y
  | still {k y z} : CellWalk M cell x k y → Touch M cell (cell y) (cell z) →
      M.shows z = M.shows y → CellWalk M cell x k z
  | turn {k y z} : CellWalk M cell x k y → Touch M cell (cell y) (cell z) →
      M.shows z ≠ M.shows y → CellWalk M cell x (k + 1) z

/-- Something that is true at the start and is carried over to all times close by is always true. -/
theorem creep {G : T → Prop} (start : ∀ t, le t zero → G t)
    (step : ∀ t, Around t fun w => (le w t → G w → G t) ∧ (le t w → G t → G w)) : ∀ t, G t := by
  intro e
  refine Classical.byContradiction fun bad => ?_
  let S : T → Prop := fun t => ∀ s, le s t → G s
  obtain ⟨m, above, least⟩ := Continuum.sup S ⟨zero, start⟩ ⟨e, fun t h =>
    (total t e).resolve_right fun c => bad (h e c)⟩
  obtain ⟨l, r, hl, hr, q⟩ := step m
  have before : ∀ s, lt s m → G s := by
    intro s h
    refine Classical.byContradiction fun no => h (least s fun t ht => ?_)
    exact (total t s).resolve_right fun c => no (ht s c)
  have now : G m := by
    obtain ⟨w, lw, wm⟩ := dense hl
    exact (q w lw (lt_of_lt_le wm (le_of_lt hr))).1 (le_of_lt wm) (before w wm)
  obtain ⟨v, mv, vr⟩ := dense hr
  refine mv (above v fun s h => ?_)
  by_cases c : le m s
  · exact (q s (lt_of_lt_le hl c) (lt_of_le_lt h vr)).2 c now
  · exact before s c

/-- Close to the time `t` a motion visits only cells that come as close as you like to the
arrangement at the time `t`. -/
theorem near_cells [Listed C] {cell : X → C} {f : T → X} (flow : M.Flow f) (t : T) :
    Around t fun w => M.Close (f t) fun y => cell y = cell (f w) := by
  have each : ∀ c : C, Around t fun w => cell (f w) = c → M.Close (f t) fun y => cell y = c := by
    intro c
    by_cases h : M.Close (f t) fun y => cell y = c
    · exact ⟨_, _, shift_down t, shift_up t, fun _ _ _ _ => h⟩
    · have : ∃ U, M.Open U ∧ U (f t) ∧ ∀ y, cell y = c → ¬ U y := by
        refine Classical.byContradiction fun no => h fun U oU u => ?_
        refine Classical.byContradiction fun none => no ⟨U, oU, u, fun y hy v => none ⟨y, hy, v⟩⟩
      obtain ⟨U, oU, u, out⟩ := this
      exact (flow U oU t u).mono fun w v e => absurd v (out _ e)
  exact (Around.all each Listed.all).mono fun w h => h _ (Listed.complete _) rfl

/-- Close to any time the count grows by at most one. -/
theorem Counter.slow {r : T → P} {N : T → Nat} (c : Counter r k N) (t : T) :
    Around t fun w => (le w t → N t ≤ N w + 1) ∧ (le t w → N w ≤ N t + 1) := by
  have left : ∃ l, lt l t ∧ ∀ w, lt l w → N t ≤ N w + 1 := by
    by_cases z : N t = 0
    · exact ⟨_, shift_down t, fun w _ => by omega⟩
    · have := c.top t
      obtain ⟨s, e⟩ := c.full (N t - 1) (by omega)
      refine ⟨s, fun d => ?_, fun w hw => ?_⟩
      · have := c.up d
        omega
      · have := c.up (le_of_lt hw)
        omega
  have right : ∃ r, lt t r ∧ ∀ w, lt w r → N w ≤ N t + 1 := by
    by_cases z : N t = k
    · exact ⟨_, shift_up t, fun w _ => by
        have := c.top w
        omega⟩
    · have := c.top t
      obtain ⟨s, e⟩ := c.full (N t + 1) (by omega)
      refine ⟨s, fun d => ?_, fun w hw => ?_⟩
      · have := c.up d
        omega
      · have := c.up (le_of_lt hw)
        omega
  obtain ⟨l, hl, a⟩ := left
  obtain ⟨r, hr, b⟩ := right
  exact ⟨l, r, hl, hr, fun w p q => ⟨fun _ => a w p, fun _ => b w q⟩⟩

/-- **Every continuous motion gives a walk of cells with the same number of changes.** -/
theorem walk_of_moves [Listed C] (F : FiniteMap T M C) (h : M.Moves T x k y) :
    CellWalk M F.cell x k y := by
  obtain ⟨n, f, trip, c⟩ := h
  obtain ⟨N, c⟩ := c.counter
  have all : ∀ t, CellWalk M F.cell x (N t) (f t) := by
    refine creep (fun t h => ?_) fun t => ?_
    · have z : N t = 0 := c.begin fun s hs => by
        show M.shows (f s) = M.shows (f t)
        rw [trip.early s (le_trans hs h), trip.early t h]
      rw [z]
      exact .stay (by rw [trip.early t h])
    · refine ((c.slow t).and (near_cells (cell := F.cell) trip.flow t)).mono fun w q =>
        ⟨fun h g => ?_, fun h g => ?_⟩
      · have u := c.up h
        have v := q.1.1 h
        by_cases e : N t = N w
        · rw [e]
          exact .still g (.inr ⟨f t, rfl, q.2⟩) (c.same e)
        · have e : N t = N w + 1 := by omega
          rw [e]
          exact .turn g (.inr ⟨f t, rfl, q.2⟩) (c.next e).symm
      · have u := c.up h
        have v := q.1.2 h
        by_cases e : N w = N t
        · rw [e]
          exact .still g (.inl ⟨f t, rfl, q.2⟩) (c.same e)
        · have e : N w = N t + 1 := by omega
          rw [e]
          exact .turn g (.inl ⟨f t, rfl, q.2⟩) (c.next e).symm
  have last := all (mark n)
  rwa [trip.late _ (le_self _), c.end fun s hs => by
    show M.shows (f s) = M.shows (f (mark n))
    rw [trip.late s hs, trip.late _ (le_self _)]] at last

/-- Two arrangements of one cell are joined by a motion that changes no reading. -/
theorem moves_cell (F : FiniteMap T M C) (h : F.cell x = F.cell y) : M.Moves T x 0 y := by
  obtain ⟨n, f, trip, inside⟩ := F.join x y h
  exact ⟨n, f, trip, changes_zero fun s t => F.alike _ _ ((inside s).trans (inside t).symm)⟩

/-- A step into a touching cell is a motion. The reading changes once or not at all. -/
theorem moves_enter (F : FiniteMap T M C) (h : M.Close x fun z => F.cell z = F.cell y) :
    (M.shows y = M.shows x → M.Moves T x 0 y) ∧ (M.shows y ≠ M.shows x → M.Moves T x 1 y) := by
  obtain ⟨z, n, f, trip, inside⟩ := F.enter x _ h
  have low : ∀ t, le t zero → M.shows (f t) = M.shows x := fun t ht => by rw [trip.early t ht]
  have high : ∀ t, ¬ le t zero → M.shows (f t) = M.shows y := fun t ht => F.alike _ _ (inside t ht)
  have end' : F.cell z = F.cell y := by
    have := inside (mark (n + 1 : Nat)) fun c => by
      have := GridMotion.Line.whole_mono c
      rw [GridMotion.whole_mark, GridMotion.Line.whole_zero] at this
      omega
    rwa [trip.late _ (mark_le (by omega))] at this
  constructor
  · intro e
    refine Mechanism.Moves.trans (k := 0) ⟨n, f, trip, changes_zero fun s t => ?_⟩
      (moves_cell F end')
    have all : ∀ t, M.shows (f t) = M.shows x := fun t =>
      (Classical.em (le t zero)).elim (low t) fun h => (high t h).trans e
    exact (all s).trans (all t).symm
  · intro e
    exact Mechanism.Moves.trans (k := 0) ⟨n, f, trip, changes_one (Ne.symm e) low high⟩
      (moves_cell F end')

theorem moves_touch (F : FiniteMap T M C) (h : Touch M F.cell (F.cell x) (F.cell y)) :
    (M.shows y = M.shows x → M.Moves T x 0 y) ∧ (M.shows y ≠ M.shows x → M.Moves T x 1 y) := by
  rcases h with ⟨z, e, close⟩ | ⟨z, e, close⟩
  · have r := F.alike _ _ e
    have := moves_enter F close
    rw [r] at this
    have go := moves_cell F e.symm
    exact ⟨fun h => go.trans (this.1 h), fun h => go.trans (this.2 h)⟩
  · have r := F.alike _ _ e
    have := moves_enter F close
    rw [r] at this
    have go := moves_cell F e
    exact ⟨fun h => (this.1 h.symm).symm.trans go, fun h => (this.2 (Ne.symm h)).symm.trans go⟩

/-- **Every walk of cells is played by a continuous motion with the same number of changes.** -/
theorem moves_of_walk (F : FiniteMap T M C) (h : CellWalk M F.cell x k y) : M.Moves T x k y := by
  induction h with
  | stay e => exact moves_cell F e.symm
  | still _ t e ih => exact ih.trans ((moves_touch F t).1 e)
  | turn _ t e ih => exact ih.trans ((moves_touch F t).2 e)

/-- **Motions and walks of cells.** -/
theorem moves_iff_walk [Listed C] (F : FiniteMap T M C) :
    M.Moves T x k y ↔ CellWalk M F.cell x k y := ⟨walk_of_moves F, moves_of_walk F⟩

/-- **Wild motions gain nothing.** A continuous motion may change the reading infinitely often. Then
another motion with the same ends changes it only finitely often. -/
theorem tame [Listed C] (F : FiniteMap T M C) {f : T → X} (trip : M.Trip x y n f) :
    ∃ k, M.Moves T x k y := by
  have all : ∀ t, ∃ k, CellWalk M F.cell x k (f t) := by
    refine creep (fun t h => ⟨0, .stay (by rw [trip.early t h])⟩) fun t => ?_
    have go : ∀ {a b}, Touch M F.cell (F.cell a) (F.cell b) → (∃ k, CellWalk M F.cell x k a) →
        ∃ k, CellWalk M F.cell x k b := fun {a b} h ⟨k, w⟩ =>
      (Classical.em (M.shows b = M.shows a)).elim (fun e => ⟨k, .still w h e⟩)
        fun e => ⟨k + 1, .turn w h e⟩
    exact (near_cells (cell := F.cell) trip.flow t).mono fun w q =>
      ⟨fun _ => go (.inr ⟨f t, rfl, q⟩), fun _ => go (.inl ⟨f t, rfl, q⟩)⟩
  obtain ⟨k, w⟩ := all (mark n)
  rw [trip.late _ (le_self _)] at w
  exact ⟨k, moves_of_walk F w⟩

/-! ### The puzzle of a mechanism

A room is a collection of all arrangements that are joined by motions which change no reading. The
rooms are the positions of a puzzle. Two rooms are joined by a move when some motion leads from one
to the other with exactly one change. No cells are used in these definitions. -/

theorem shows_same (h : M.Moves T x 0 y) : M.shows x = M.shows y := by
  obtain ⟨n, f, trip, c⟩ := h
  obtain ⟨N, c⟩ := c.counter
  have : M.shows (f zero) = M.shows (f (mark n)) := c.same (by
    have := c.top zero
    have := c.top (mark n)
    omega)
  rwa [trip.early _ (le_self _), trip.late _ (le_self _)] at this

theorem shows_differ (h : M.Moves T x 1 y) : M.shows x ≠ M.shows y := by
  obtain ⟨n, f, trip, c⟩ := h
  obtain ⟨N, c⟩ := c.counter
  have a : N zero = 0 := c.begin fun s hs => by
    show M.shows (f s) = M.shows (f zero)
    rw [trip.early s hs, trip.early _ (le_self _)]
  have b : N (mark n) = 1 := c.end fun s hs => by
    show M.shows (f s) = M.shows (f (mark n))
    rw [trip.late s hs, trip.late _ (le_self _)]
  have : M.shows (f zero) ≠ M.shows (f (mark n)) := c.next (by omega)
  rwa [trip.early _ (le_self _), trip.late _ (le_self _)] at this

variable (T) in
/-- Two arrangements are in one room when a motion that changes no reading joins them. -/
def Mechanism.rooms (M : Mechanism X P) : Setoid X where
  r x y := M.Moves T x 0 y
  iseqv := ⟨moves_stay, .symm, .trans⟩

variable (T) in
/-- The rooms of a mechanism. -/
def Mechanism.Room (M : Mechanism X P) : Type := Quotient (M.rooms T)

variable (T) in
/-- The room of an arrangement. -/
def Mechanism.room (M : Mechanism X P) (x : X) : M.Room T := Quotient.mk (M.rooms T) x

theorem room_eq : M.room T x = M.room T y ↔ M.Moves T x 0 y := 
  ⟨Quotient.exact, fun h => Quotient.sound (s := M.rooms T) h⟩

variable (T) in
/-- The puzzle of a mechanism. Its positions are the rooms. -/
def Mechanism.puzzle (M : Mechanism X P) : Puzzle (M.Room T) where
  move p q := ∃ x y, M.room T x = p ∧ M.room T y = q ∧ M.Moves T x 1 y
  changes := fun _ ⟨_, _, e, e', h⟩ => shows_differ h (shows_same (room_eq.1 (e.trans e'.symm)))

theorem puzzle_undoable : (M.puzzle T).Undoable := fun _ _ ⟨x, y, e, e', h⟩ => ⟨y, x, e', e, h.symm⟩

/-- A walk of cells can be cut after its last change. -/
theorem CellWalk.route (F : FiniteMap T M C) (h : CellWalk M F.cell x k y) :
    (M.puzzle T).Route (M.room T x) k (M.room T y) := by
  induction h with
  | stay e =>
    rw [room_eq.2 (moves_cell F e)]
    exact .stay
  | still _ t e ih => rwa [← room_eq.2 ((moves_touch F t).1 e)]
  | turn _ t e ih => exact .move ih ⟨_, _, rfl, rfl, (moves_touch F t).2 e⟩

/-- **A mechanism with a finite map is a puzzle.** A continuous motion with exactly `k` changes of
the reading leads from `x` to `y` exactly when the puzzle has a solution with exactly `k` moves from
the room of `x` to the room of `y`. -/
theorem moves_iff_route [Listed C] (F : FiniteMap T M C) :
    M.Moves T x k y ↔ (M.puzzle T).Route (M.room T x) k (M.room T y) := by
  refine ⟨fun h => (walk_of_moves F h).route F, fun h => ?_⟩
  have : ∀ {p k q}, (M.puzzle T).Route p k q → ∀ x y, M.room T x = p → M.room T y = q →
      M.Moves T x k y := by
    intro p k q h
    induction h with
    | stay => exact fun x y e e' => room_eq.1 (e.trans e'.symm)
    | move _ step ih =>
      intro x y e e'
      obtain ⟨a, b, ea, eb, h⟩ := step
      exact ((ih x a e ea).trans h).trans (k := 0) (room_eq.1 (eb.trans e'.symm))
  exact this h x y rfl rfl

open Classical in
/-- **There are only finitely many rooms,** at most as many as cells. -/
noncomputable def listRooms [Listed C] (F : FiniteMap T M C) : Listed (M.Room T) where
  all := (Listed.all : List C).filterMap fun c =>
    if h : ∃ x, F.cell x = c then some (M.room T (Classical.choose h)) else none
  complete := by
    intro p
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    refine List.mem_filterMap.2 ⟨F.cell x, Listed.complete _, ?_⟩
    have h : ∃ y, F.cell y = F.cell x := ⟨x, rfl⟩
    rw [dif_pos h]
    exact congrArg some (room_eq.2 (moves_cell F (Classical.choose_spec h)))

theorem rooms_le_cells [Listed C] (F : FiniteMap T M C) :
    (listRooms F).all.length ≤ (Listed.all : List C).length := List.length_filterMap_le _ _

/-! ### The box of sliding blocks -/

section bridge

variable {Q I : Type}

/-- The same puzzle in the words of `UniversalPuzzle.lean`. -/
def other (Z : Puzzle Q) : UniversalPuzzle.Puzzle Q := ⟨Z.move, Z.changes⟩

theorem other_route {Z : Puzzle Q} {p q : Q} {k : Nat} : (other Z).Route p k q ↔ Z.Route p k q := by
  constructor <;> intro h <;> induction h with
  | stay => exact .stay
  | move _ s ih => exact .move ih s

theorem other_turns {L : (I → Bool) → Prop} {read : (I → Bool) → Q} {s t : I → Bool} {k m : Nat} :
    UniversalPuzzle.Play L read s k m t ↔ PlatesOnRods.Turns L read s k m t := by
  constructor <;> intro h <;> induction h with
  | stay a => exact .stay a
  | still _ a b c ih => exact .still ih a b c
  | turn _ a b c ih => exact .turn ih a b c

/-- `UniversalPuzzle.lean` supplies the machine that `PlatesOnRods.lean` asks for. -/
theorem has_machine [all : Listed Q] (start : Q) {Z : Puzzle Q} (undo : Z.Undoable) :
    ∃ (K : Type) (_ : Listed K) (F : List (PlatesOnRods.Rule K)) (read : (K → Bool) → Q),
      (∀ c, c ∈ F → c.length ≤ 3) ∧ PlatesOnRods.Machine (PlatesOnRods.Meets F) read Z := by
  letI : UniversalPuzzle.Listed Q := ⟨all.all, all.complete⟩
  obtain ⟨K, list, F, read, d, short, plays⟩ :=
    (UniversalPuzzle.machine_iff_undoable Q start (other Z)).1 undo
  refine ⟨K, ⟨list.all, list.complete⟩, F, read, short, plays.shows, fun k s t ls lt => ?_⟩
  have h := (plays.same k s t ls lt).trans other_route
  exact ⟨fun ⟨m, p⟩ => h.1 ⟨m, other_turns.2 p⟩, fun r =>
    let ⟨m, p⟩ := h.2 r
    ⟨m, other_turns.1 p⟩⟩

end bridge

section box

variable {V : Type} {B : Box V}

/-- A finer reading that changes only when the coarser one does. -/
theorem turns_coarse {Q R : Type} {read : (V → Bool) → Q} {coarse : Q → R}
    (fine : ∀ b c p, B.Fits b → B.Fits c → PlatesOnRods.Slide p b c →
      read (B.look c) ≠ read (B.look b) → coarse (read (B.look c)) ≠ coarse (read (B.look b)))
    {a b : B.Part → Place} {k : Nat} :
    B.Turns (fun s => coarse (read s)) a k b ↔ B.Turns read a k b := by
  constructor <;> intro h <;> induction h with
  | stay ok => exact .stay ok
  | still h s ok e ih => first
    | exact .still ih s ok (Classical.byContradiction fun ne => fine _ _ _ h.finish ok s ne e)
    | exact .still ih s ok (congrArg coarse e)
  | turn h s ok e ih => first
    | exact .turn ih s ok fun i => e (congrArg coarse i)
    | exact .turn ih s ok (fine _ _ _ h.finish ok s e)

/-- **Whatever a mechanism with a finite map can do as a puzzle, sliding blocks can do.** There is a
closed box of loose solid blocks made of unit cubes that only slide. Every arrangement of the box
stands for an arrangement of the mechanism, through what the plates of the box show. Every
arrangement of the mechanism is met, up to motions that change no reading. The box shows what the
mechanism shows. Between two full arrangements the box has a play with exactly `k` changes exactly
when the mechanism has a continuous motion with exactly `k` changes between the two arrangements
that they stand for. -/
theorem sliding_box [Listed C] (F : FiniteMap T M C) (start : X) :
    ∃ (K : Type) (B : Box K) (_ : Listed B.Part) (lo hi : Place) (view : (K → Bool) → X),
      B.Made lo hi ∧ (∀ x, ∃ a, B.Fits a ∧ M.Moves T (view (B.look a)) 0 x) ∧
      ∀ k a b, B.Fits a → B.Fits b →
        (B.Turns (fun s => M.shows (view s)) a k b ↔
          M.Moves T (view (B.look a)) k (view (B.look b))) := by
  letI := listRooms F
  obtain ⟨K, B, parts, lo, hi, read, made, plays⟩ :=
    (PlatesOnRods.box_iff_undoable fun undo => has_machine (M.room T start) undo).1
      (puzzle_undoable (M := M) (T := T))
  obtain ⟨rep, hrep⟩ := Classical.axiomOfChoice fun p : M.Room T => Quotient.exists_rep p
  have back : ∀ p, M.room T (rep p) = p := hrep
  refine ⟨K, B, parts, lo, hi, fun s => rep (read s), made, fun x => ?_, fun k a b fa fb => ?_⟩
  · obtain ⟨a, fa, e⟩ := plays.shows (M.room T x)
    exact ⟨a, fa, room_eq.1 (by rw [back, e])⟩
  · rw [moves_iff_route F, back, back, ← plays.same k a b fa fb]
    refine turns_coarse (coarse := fun p => M.shows (rep p)) fun b c p fb fc s ne => ?_
    have one := (plays.same 1 b c fb fc).1 (.turn (.stay fb) s fc ne)
    have := (moves_iff_route F (x := rep (read (B.look b))) (y := rep (read (B.look c)))).2
      (by rwa [back, back])
    exact (shows_differ this).symm

end box

/-! ### The box of sliding blocks moves continuously

So far the blocks moved one at a time and by whole cubes. Now all of them may slide at once and at
any speeds. To read an arrangement, round all places down to whole cubes and look at the plates. Two
plates may pass from one cube to the next at the same moment. Then the reading could jump over a
position. This cannot happen in the machine used here, because one plate, the pointer, is the only
one that can change the reading. -/

section continuous

variable {V Q : Type}

/-- An arrangement of the solids of a box. The parts can be anywhere, not only at whole cubes. They
do not overlap each other or the walls, and the walls do not move. -/
structure Placement (T : Type) [Continuum T] (B : Box V) where
  at' : Option B.Part → PlatesOnRods.Axis → T
  legal : GridMotion.Legal (GridMotion.solids B.solid) at'
  walls : ∀ x, at' none x = zero

/-- What the plates show when all places are rounded down. -/
def plates (B : Box V) (g : Option B.Part → PlatesOnRods.Axis → Int) : V → Bool :=
  fun v => decide (g (some (B.shown v)) .second = 1)

/-- What an arrangement of a box shows. -/
def Placement.look {B : Box V} (g : Placement T B) : V → Bool := plates B (GridMotion.wholes g.at')

variable (T) in
/-- A box of blocks that slide continuously, with a reading of its plates. Two arrangements are
close when every part is close along every axis. -/
def slider (B : Box V) (pic : (V → Bool) → P) : Mechanism (Placement T B) P where
  Open U := ∃ p x u, (∀ g, U g ↔ lt u (g.at' p x)) ∨ ∀ g, U g ↔ lt (g.at' p x) u
  shows g := pic g.look

theorem slider_flow {B : Box V} {pic : (V → Bool) → P} {f : T → Placement T B} :
    (slider T B pic).Flow f ↔ ∀ p x, GridMotion.Continuous fun t => (f t).at' p x := by
  constructor
  · intro h p x t u
    exact ⟨h (fun g => lt u (g.at' p x)) ⟨p, x, u, .inl fun _ => Iff.rfl⟩ t,
      h (fun g => lt (g.at' p x) u) ⟨p, x, u, .inr fun _ => Iff.rfl⟩ t⟩
  · rintro h U ⟨p, x, u, e | e⟩ t ht
    · exact ((h p x t u).1 ((e _).1 ht)).mono fun w hw => (e _).2 hw
    · exact ((h p x t u).2 ((e _).1 ht)).mono fun w hw => (e _).2 hw

/-- A whole arrangement in which the walls do not move, written with whole places. -/
theorem ungrid {B : Box V} {g : Option B.Part → PlatesOnRods.Axis → Int}
    (ok : GridMotion.Legal (GridMotion.solids B.solid) g) (walls : ∀ x, g none x = 0) :
    ∃ a : B.Part → Place, PlatesOnRods.grid a = g ∧ B.Fits a := by
  have e : PlatesOnRods.grid (fun p => (g (some p) .first, g (some p) .second, g (some p) .third)) =
      g := by
    funext p x
    cases p with
    | none => exact (walls x).symm
    | some p => cases x <;> rfl
  refine ⟨_, e, PlatesOnRods.clear_iff.1 ?_⟩
  rw [e]
  exact GridMotion.legal_whole.1 ok

theorem Placement.round {B : Box V} (g : Placement T B) :
    ∃ a : B.Part → Place, PlatesOnRods.grid a = GridMotion.wholes g.at' ∧ B.Fits a :=
  ungrid g.legal.whole fun x => by
    show GridMotion.Line.whole (g.at' none x) = 0
    rw [g.walls, GridMotion.Line.whole_zero]

/-- A whole arrangement as an arrangement on the line. -/
def seat {B : Box V} (a : B.Part → Place) (fits : B.Fits a) : Placement T B where
  at' := GridMotion.marks (PlatesOnRods.grid a)
  legal := fun D hD =>
    let ⟨b, hb, h⟩ := (GridMotion.legal_whole.2 (PlatesOnRods.clear_iff.2 fits) :
      GridMotion.Legal (GridMotion.solids B.solid) (PlatesOnRods.grid a)) D hD
    ⟨b, hb, h.marks⟩
  walls := fun _ => mark_zero

theorem look_grid {B : Box V} {g : Placement T B} {a : B.Part → Place}
    (e : PlatesOnRods.grid a = GridMotion.wholes g.at') : g.look = B.look a := by
  unfold Placement.look
  rw [← e]
  rfl

theorem look_seat {B : Box V} {a : B.Part → Place} (fits : B.Fits a) :
    (seat a fits : Placement T B).look = B.look a :=
  look_grid (GridMotion.wholes_marks _).symm

/-! #### One plate changes the reading -/

/-- One switch is the only one that can change the reading. -/
def Pointed (L : (V → Bool) → Prop) (read : (V → Bool) → Q) (κ : V) : Prop :=
  ∀ s t, L s → L t → PlatesOnRods.OneMove s t → t κ = s κ → read t = read s

open Classical in
/-- If all mixtures of two settings are legal, then the settings read the same or are joined by one
move. -/
theorem pointed_mix [Listed V] {L : (V → Bool) → Prop} {read : (V → Bool) → Q} {κ : V}
    {Z : Puzzle Q} (point : Pointed L read κ) (machine : PlatesOnRods.Machine L read Z)
    {s t : V → Bool} (all : ∀ m : V → Bool, (∀ i, m i = s i ∨ m i = t i) → L m) :
    read t = read s ∨ Z.move (read s) (read t) := by
  let mid : List V → V → Bool := fun l i => if i ∈ l ∧ i ≠ κ then t i else s i
  have mixed : ∀ l, L (mid l) := fun l => all _ fun i => by
    by_cases h : i ∈ l ∧ i ≠ κ
    · exact .inr (if_pos h)
    · exact .inl (if_neg h)
  have same : ∀ l, read (mid l) = read s := by
    intro l
    induction l with
    | nil => exact congrArg read (funext fun i => if_neg fun h => List.not_mem_nil _ h.1)
    | cons a l ih =>
      have other : ∀ i, i ≠ a → mid (a :: l) i = mid l i := fun i ne => by
        show (if i ∈ a :: l ∧ i ≠ κ then t i else s i) = if i ∈ l ∧ i ≠ κ then t i else s i
        simp only [List.mem_cons, ne, false_or]
      by_cases e : mid (a :: l) a = mid l a
      · rw [← ih]
        exact congrArg read (funext fun i =>
          (Classical.em (i = a)).elim (fun h => h ▸ e) (other i))
      · rw [← ih]
        refine point _ _ (mixed l) (mixed _) ⟨a, e, other⟩ ?_
        have stay : ∀ l, mid l κ = s κ := fun l => if_neg fun h => h.2 rfl
        rw [stay, stay]
  have near : ∀ i, i ≠ κ → t i = mid Listed.all i := fun i ne =>
    (if_pos ⟨Listed.complete i, ne⟩ : mid Listed.all i = t i).symm
  have lt' : L t := all t fun i => .inr rfl
  by_cases e : t κ = mid Listed.all κ
  · left
    rw [← same Listed.all]
    exact congrArg read (funext fun i => (Classical.em (i = κ)).elim (fun h => h ▸ e) (near i))
  · by_cases r : read t = read (mid Listed.all)
    · exact .inl (r.trans (same _))
    · right
      have go := (machine.same 1 _ _ (mixed Listed.all) lt').1
        ⟨1, .turn (.stay (mixed _)) ⟨κ, e, near⟩ lt' r⟩
      rw [same] at go
      cases go with
      | move h step =>
        cases h with
        | stay => exact step

section steps

variable [Listed V] {F : List (PlatesOnRods.Rule V)} {read : (V → Bool) → Q} {κ : V} {Z : Puzzle Q}
  {pal : Q → P}

/-- The box of a list of rules, with one plate for every switch and one rod for every rule. -/
noncomputable abbrev ruled (F : List (PlatesOnRods.Rule V)) : Box V :=
  PlatesOnRods.box (F.map PlatesOnRods.lift)

omit [Listed V] in
theorem short_lift (small : ∀ c, c ∈ F → c.length ≤ 3) :
    ∀ c, c ∈ F.map (PlatesOnRods.lift (I := V)) → c.length ≤ 3 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  rw [PlatesOnRods.lift, List.length_map]
  exact small d hd

/-- Take the plates from one arrangement and the rods from another. If all three arrangements fit,
then every mixture of the two plate settings is legal, because a rod that stands still asks about
one plate. -/
theorem mixtures (small : ∀ c, c ∈ F → c.length ≤ 3) {a b c : (ruled F).Part → Place}
    (fa : (ruled F).Fits a) (fb : (ruled F).Fits b) (fc : (ruled F).Fits c)
    (mixed : PlatesOnRods.grid c =
      GridMotion.mix (PlatesOnRods.grid a) (PlatesOnRods.grid b) [.second])
    {m : V → Bool} (hm : ∀ i, m i = (ruled F).look a i ∨ m i = (ruled F).look b i) :
    PlatesOnRods.Meets F m := by
  have known := PlatesOnRods.fits_iff (code := PlatesOnRods.number)
    (N := PlatesOnRods.size (V ⊕ Empty)) PlatesOnRods.number_inj PlatesOnRods.number_lt
    (short_lift small)
  obtain ⟨s, w, rfl, hs⟩ := (known a).1 fa
  obtain ⟨t, u, rfl, _⟩ := (known b).1 fb
  obtain ⟨r, v, rfl, hr⟩ := (known c).1 fc
  have up : ∀ p, PlatesOnRods.grid (PlatesOnRods.place r v) p .second =
      PlatesOnRods.grid (PlatesOnRods.place t u) p .second := fun p => by
    rw [mixed]
    exact if_pos (List.mem_singleton.2 rfl)
  have side : ∀ p x, x ≠ .second → PlatesOnRods.grid (PlatesOnRods.place r v) p x =
      PlatesOnRods.grid (PlatesOnRods.place s w) p x := fun p x ne => by
    rw [mixed]
    exact if_neg fun h => ne (List.mem_singleton.1 h)
  have rt : r = t := funext fun i => PlatesOnRods.bit_inj (up (some (.inl i)))
  have vw : v = w := funext fun j => Prod.ext
    (PlatesOnRods.bit_inj (side (some (.inr j)) .first (by simp)))
    (PlatesOnRods.bit_inj (side (some (.inr j)) .third (by simp)))
  subst rt
  subst vw
  have look : ∀ (s : V ⊕ Empty → Bool) (w : Fin (F.map (PlatesOnRods.lift (I := V))).length →
      Bool × Bool) i, (ruled F).look (PlatesOnRods.place s w) i = s (.inl i) := by
    intro s _ i
    show decide (PlatesOnRods.bit (s (.inl i)) = 1) = s (.inl i)
    cases s (.inl i) <;> rfl
  rw [← PlatesOnRods.lift_written (h := fun e => e.elim)]
  refine PlatesOnRods.seated_meets (w := v) fun j => ⟨(hs j).1, fun sharp => ?_⟩
  obtain ⟨l, hl, e⟩ := (hs j).2 sharp
  obtain ⟨l', hl', e'⟩ := (hr j).2 sharp
  rw [hl] at hl'
  cases hl'
  refine ⟨l, hl, ?_⟩
  obtain ⟨i, b⟩ := l
  cases i with
  | inr z => exact z.elim
  | inl i =>
    have := hm i
    rw [look, look] at this
    show m i = b
    rcases this with h | h
    · exact h.trans e
    · exact h.trans e'

/-- Close to any time the reading stays or makes one move of the puzzle. -/
theorem near_read (small : ∀ c, c ∈ F → c.length ≤ 3)
    (point : Pointed (PlatesOnRods.Meets F) read κ)
    (machine : PlatesOnRods.Machine (PlatesOnRods.Meets F) read Z)
    {f : T → Placement T (ruled F)} (cont : ∀ p x, GridMotion.Continuous fun t => (f t).at' p x)
    (t : T) :
    Around t fun w => read (f w).look = read (f t).look ∨
      Z.move (read (f t).look) (read (f w).look) := by
  let parts : List (Option (ruled F).Part) := none :: (Listed.all : List (ruled F).Part).map some
  have allp : ∀ p, p ∈ parts := fun p => by
    cases p with
    | none => exact List.mem_cons_self _ _
    | some p => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, Listed.complete p, rfl⟩)
  let axes : List PlatesOnRods.Axis := [.first, .second, .third]
  have all : ∀ x, x ∈ axes := fun x => by cases x <;> simp [axes]
  have bonds := Around.all (fun p => Around.all (fun q => Around.all (fun x =>
    GridMotion.around_bond (cont p x) (cont q x) t) axes) parts) parts
  refine bonds.mono fun w near => ?_
  have joint : GridMotion.Joint (GridMotion.solids (ruled F).solid) (f t).at' (f w).at' := by
    intro D hD
    obtain ⟨b, hb, h⟩ := (f w).legal D hD
    exact ⟨b, hb, near b.back (allp _) b.front (allp _) b.axis (all _) b.gap h, h⟩
  obtain ⟨a, ea, fa⟩ := (f t).round
  obtain ⟨b, eb, fb⟩ := (f w).round
  obtain ⟨c, ec, fc⟩ := ungrid (GridMotion.mix_legal joint.whole [.second]) fun x => by
    rw [← ea, ← eb]
    unfold GridMotion.mix
    split <;> rfl
  rw [look_grid ea, look_grid eb]
  refine pointed_mix point machine fun m hm => mixtures small fa fb fc ?_ hm
  rw [ec, ea, eb]

/-- **Every continuous motion of the box is a walk of the puzzle with the same number of
changes.** -/
theorem route_of_slides (small : ∀ c, c ∈ F → c.length ≤ 3)
    (point : Pointed (PlatesOnRods.Meets F) read κ)
    (machine : PlatesOnRods.Machine (PlatesOnRods.Meets F) read Z)
    (colors : ∀ p q, Z.move p q → pal p ≠ pal q) {g h : Placement T (ruled F)}
    (go : (slider T (ruled F) fun s => pal (read s)).Moves T g k h) :
    Z.Route (read g.look) k (read h.look) := by
  obtain ⟨n, f, trip, c⟩ := go
  obtain ⟨N, c⟩ := c.counter
  have cont := slider_flow.1 trip.flow
  have all : ∀ t, Z.Route (read g.look) (N t) (read (f t).look) := by
    refine creep (fun t h => ?_) fun t => ?_
    · have z : N t = 0 := c.begin fun s hs => by
        show pal (read (f s).look) = pal (read (f t).look)
        rw [trip.early s (le_trans hs h), trip.early t h]
      rw [z, trip.early t h]
      exact .stay
    · -- between two close times the count and the reading change together
      have both : ∀ {s w}, N s ≤ N w → N w ≤ N s + 1 →
          (read (f w).look = read (f s).look ∨ Z.move (read (f s).look) (read (f w).look)) →
          Z.Route (read g.look) (N s) (read (f s).look) →
          Z.Route (read g.look) (N w) (read (f w).look) := by
        intro s w up down near r
        by_cases e : N w = N s
        · rcases near with i | i
          · rw [e, i]
            exact r
          · exact absurd (c.same e.symm) (colors _ _ i)
        · have e : N w = N s + 1 := by omega
          rcases near with i | i
          · exact absurd (congrArg pal i.symm) (c.next e)
          · rw [e]
            exact .move r i
      have undo : ∀ {p q}, (q = p ∨ Z.move p q) → (p = q ∨ Z.move q p) := by
        have back := (PlatesOnRods.machine_box F small machine).1
        exact fun {p q} h => h.imp Eq.symm (PlatesOnRods.undoable_of_box back p q)
      exact ((c.slow t).and (near_read small point machine cont t)).mono fun w q =>
        ⟨fun h r => both (c.up h) (q.1.1 h) (undo q.2) r, fun h r => both (c.up h) (q.1.2 h) q.2 r⟩
  have last := all (mark n)
  rwa [trip.late _ (le_self _), c.end fun s hs => by
    show pal (read (f s).look) = pal (read (f (mark n)).look)
    rw [trip.late s hs, trip.late _ (le_self _)]] at last

end steps

/-! #### Every walk is a motion of the box -/

section slides

variable {B : Box V} {pic : (V → Bool) → P}

open Classical in
/-- A hand that rests at one up to the time zero, goes down to zero and rests there. It leaves one
at once. -/
theorem hand_down : ∃ θ : T → T, GridMotion.Continuous θ ∧ (∀ t, le zero (θ t) ∧ le (θ t) (mark 1)) ∧
    (∀ t, le t zero → θ t = mark 1) ∧ (∀ t, le (mark 1) t → θ t = zero) ∧
    ∀ t, ¬ le t zero → GridMotion.Line.whole (θ t) = 0 := by
  have o : le (zero : T) (mark 1) := by
    rw [← mark_zero]
    exact mark_le (by omega)
  let up : T → T := fun t => if le t zero then zero else if le t (mark 1) then t else mark 1
  have cont : GridMotion.Continuous up := GridMotion.paste (GridMotion.continuous_const _)
    (GridMotion.paste continuous_id (GridMotion.continuous_const _) rfl) (if_pos o).symm
  have low : ∀ t, le t zero → up t = zero := fun t h => if_pos h
  have mid : ∀ t, le zero (up t) ∧ le (up t) (mark 1) := by
    intro t
    show le zero (if le t zero then zero else if le t (mark 1) then t else mark 1) ∧
      le (if le t zero then zero else if le t (mark 1) then t else mark 1) (mark 1)
    by_cases a : le t zero
    · rw [if_pos a]
      exact ⟨le_self _, o⟩
    · rw [if_neg a]
      by_cases b : le t (mark 1)
      · rw [if_pos b]
        exact ⟨le_of_lt a, b⟩
      · rw [if_neg b]
        exact ⟨o, le_self _⟩
  have high : ∀ t, le (mark 1) t → up t = mark 1 := by
    intro t h
    show (if le t zero then zero else if le t (mark 1) then t else mark 1) = mark 1
    rw [if_neg fun c => shift_up zero (le_trans h c)]
    by_cases b : le t (mark 1)
    · rw [if_pos b]
      exact antisymm b h
    · rw [if_neg b]
  have pos : ∀ t, ¬ le t zero → ¬ le (up t) zero := by
    intro t h
    show ¬ le (if le t zero then zero else if le t (mark 1) then t else mark 1) zero
    rw [if_neg h]
    by_cases b : le t (mark 1)
    · rw [if_pos b]
      exact h
    · rw [if_neg b]
      exact shift_up zero
  have flip : ∀ {s t : T}, le s t → le (shift (neg t) 1) (shift (neg s) 1) := fun h =>
    shift_mono 1 (neg_le h)
  have zero' : shift (neg (zero : T)) 1 = mark 1 := by rw [neg_zero]; rfl
  have one' : shift (neg (mark 1 : T)) 1 = zero := by
    rw [GridMotion.neg_mark, GridMotion.shift_mark]
    exact mark_zero
  refine ⟨fun t => shift (neg (up t)) 1,
    (continuous_shift 1).comp (continuous_neg.comp cont), fun t => ⟨?_, ?_⟩, fun t h => ?_,
    fun t h => ?_, fun t h => ?_⟩
  · have := flip (mid t).2
    rwa [one'] at this
  · have := flip (mid t).1
    rwa [zero'] at this
  · show shift (neg (up t)) 1 = mark 1
    rw [low t h, zero']
  · show shift (neg (up t)) 1 = zero
    rw [high t h, one']
  · have a := GridMotion.Line.whole_mono (flip (mid t).2)
    rw [one', GridMotion.Line.whole_zero] at a
    refine Int.le_antisymm (Int.lt_add_one_iff.1 (Int.not_le.1 fun c => pos t h ?_)) a
    have b : le (mark 1) (shift (neg (up t)) 1) := le_trans (mark_le c) (Continuum.floor_le _)
    have := neg_le (shift_mono (-1) b)
    rwa [shift_shift, Int.add_right_neg, shift_zero, neg_neg, GridMotion.shift_mark,
      Int.add_right_neg, mark_zero, neg_zero] at this

/-- An arrangement can sink to its rounded places. Nothing that is shown changes on the way. -/
theorem sink (g : Placement T B) {a : B.Part → Place} (fits : B.Fits a)
    (e : PlatesOnRods.grid a = GridMotion.wholes g.at') :
    (slider T B pic).Moves T g 0 (seat a fits) := by
  obtain ⟨θ, cont, mid, low, high, _⟩ := hand_down (T := T)
  let way : T → Option B.Part → PlatesOnRods.Axis → T := fun t p x =>
    GridMotion.lower (shift (θ t) (GridMotion.Line.whole (g.at' p x))) (g.at' p x)
  have floor : ∀ u : T, le (mark (GridMotion.Line.whole u)) u := Continuum.floor_le
  have above : ∀ t p x, le (mark (GridMotion.Line.whole (g.at' p x))) (way t p x) := fun t p x => by
    show le _ (GridMotion.lower _ _)
    unfold GridMotion.lower
    split
    · exact shift_mono _ (mid t).1
    · exact floor _
  have below : ∀ t p x, le (way t p x) (g.at' p x) := fun t p x => by
    show le (GridMotion.lower _ _) _
    unfold GridMotion.lower
    split
    · assumption
    · exact le_self _
  have round : ∀ t, GridMotion.wholes (way t) = GridMotion.wholes g.at' := fun t => by
    funext p x
    have a := GridMotion.Line.whole_mono (above t p x)
    have b := GridMotion.Line.whole_mono (below t p x)
    rw [GridMotion.whole_mark] at a
    exact Int.le_antisymm b a
  let path : T → Placement T B := fun t =>
    ⟨way t, fun D hD => let ⟨b, hb, h⟩ := g.legal D hD; ⟨b, hb, GridMotion.lower_bond _ h⟩,
      fun x => antisymm (by have := below t none x; rwa [g.walls] at this) (by
        have := above t none x
        rwa [g.walls, GridMotion.Line.whole_zero, mark_zero] at this)⟩
  have ext : ∀ {g h : Placement T B}, g.at' = h.at' → g = h := fun {g h} e => by
    cases g
    cases h
    cases e
    rfl
  refine ⟨1, path, ⟨slider_flow.2 fun p x => ?_, fun t h => ext ?_, fun t h => ext ?_⟩,
    changes_zero fun s t => ?_⟩
  · have c : GridMotion.Continuous fun w => GridMotion.lower w (g.at' p x) :=
      GridMotion.paste continuous_id (GridMotion.continuous_const _) rfl
    exact c.comp ((continuous_shift _).comp cont)
  · funext p x
    show GridMotion.lower (shift (θ t) _) _ = _
    rw [low t h]
    refine if_neg fun c => ?_
    have := GridMotion.Line.whole_mono c
    rw [GridMotion.Line.whole_shift, GridMotion.whole_mark] at this
    omega
  · funext p x
    show GridMotion.lower (shift (θ t) _) _ = mark (PlatesOnRods.grid a p x)
    rw [high t h, e]
    exact if_pos (floor _)
  · show pic (plates B (GridMotion.wholes (way s))) = pic (plates B (GridMotion.wholes (way t)))
    rw [round, round]

/-- A part that is one cube further along one axis slides back by this cube. The reading changes
once or not at all. -/
theorem slide_down {a b : B.Part → Place} (fa : B.Fits a) (fb : B.Fits b)
    {S : Option B.Part → Prop} {x : PlatesOnRods.Axis} (moves : ¬ S none)
    (go : ∀ p, S p → PlatesOnRods.grid b p x = PlatesOnRods.grid a p x + 1)
    (rest : ∀ p y, (S p → y ≠ x) → PlatesOnRods.grid b p y = PlatesOnRods.grid a p y) :
    (pic (B.look a) = pic (B.look b) → (slider T B pic).Moves T (seat b fb) 0 (seat a fa)) ∧
      (pic (B.look a) ≠ pic (B.look b) → (slider T B pic).Moves T (seat b fb) 1 (seat a fa)) := by
  obtain ⟨θ, cont, mid, low, high, down⟩ := hand_down (T := T)
  have legal : ∀ {a}, B.Fits a →
      GridMotion.Legal (GridMotion.solids B.solid) (PlatesOnRods.grid a) := fun f =>
    GridMotion.legal_whole.2 (PlatesOnRods.clear_iff.2 f)
  have some' : (∃ p, S p) → GridMotion.Step S (PlatesOnRods.grid a) (PlatesOnRods.grid b) :=
    fun h => ⟨S, x, 1, .inl rfl, h, fun _ s => s, go, rest⟩
  have joint : GridMotion.Joint (GridMotion.solids B.solid) (PlatesOnRods.grid a)
      (PlatesOnRods.grid b) := by
    by_cases h : ∃ p, S p
    · exact GridMotion.step_joint (some' h) (legal fa) (legal fb)
    · have e : PlatesOnRods.grid b = PlatesOnRods.grid a := funext fun p => funext fun y =>
        rest p y fun s => absurd ⟨p, s⟩ h
      rw [e]
      exact fun D hD => let ⟨b, hb, u⟩ := legal fa D hD; ⟨b, hb, u, u⟩
  let path : T → Placement T B := fun t => ⟨GridMotion.slide (PlatesOnRods.grid a) S x (θ t),
    fun D hD => let ⟨b, hb, u, v⟩ := joint D hD
      ⟨b, hb, GridMotion.slide_holds go rest u v (.inl (mid t))⟩,
    fun y => (if_neg fun c => moves c.1).trans mark_zero⟩
  have ext : ∀ {g h : Placement T B}, g.at' = h.at' → g = h := fun {g h} e => by
    cases g
    cases h
    cases e
    rfl
  have early : ∀ t, le t zero → path t = seat b fb := fun t h => ext (by
    show GridMotion.slide _ S x (θ t) = _
    rw [low t h]
    exact GridMotion.slide_end go rest)
  have trip : (slider T B pic).Trip (seat b fb) (seat a fa) 1 path := by
    refine ⟨slider_flow.2 fun p y => ?_, early, fun t h => ext ?_⟩
    · show GridMotion.Continuous fun t => GridMotion.slide (PlatesOnRods.grid a) S x (θ t) p y
      unfold GridMotion.slide
      by_cases c : S p ∧ y = x
      · simp only [if_pos c]
        exact (continuous_shift _).comp cont
      · simp only [if_neg c]
        exact GridMotion.continuous_const _
    · show GridMotion.slide _ S x (θ t) = _
      rw [high t h]
      exact GridMotion.slide_start _ S x
  have one : ∀ t, le t zero → (slider T B pic).shows (path t) = pic (B.look b) := fun t h => by
    rw [early t h]
    exact congrArg pic (look_seat fb)
  have two : ∀ t, ¬ le t zero → (slider T B pic).shows (path t) = pic (B.look a) := fun t h => by
    refine congrArg pic (look_grid (g := path t) (funext fun p => funext fun y => ?_))
    show _ = GridMotion.Line.whole (GridMotion.slide (PlatesOnRods.grid a) S x (θ t) p y)
    unfold GridMotion.slide
    split
    · rw [GridMotion.Line.whole_shift, down t h, Int.zero_add]
    · rw [GridMotion.whole_mark]
  constructor
  · intro e
    refine ⟨1, path, trip, changes_zero fun s t => ?_⟩
    have all : ∀ t, (slider T B pic).shows (path t) = pic (B.look a) := fun t =>
      (Classical.em (le t zero)).elim (fun h => (one t h).trans e.symm) (two t)
    exact (all s).trans (all t).symm
  · intro e
    exact ⟨1, path, trip, changes_one (Ne.symm e) one two⟩

/-- A slide of one part by one cube is a continuous motion with the same number of changes. -/
theorem slide_moves {p : B.Part} {a b : B.Part → Place} (fa : B.Fits a) (fb : B.Fits b)
    (s : PlatesOnRods.Slide p a b) :
    (pic (B.look b) = pic (B.look a) → (slider T B pic).Moves T (seat a fa) 0 (seat b fb)) ∧
      (pic (B.look b) ≠ pic (B.look a) → (slider T B pic).Moves T (seat a fa) 1 (seat b fb)) := by
  obtain ⟨S, x, e, unit, _, moves, go, rest⟩ :=
    PlatesOnRods.push_step (PlatesOnRods.slide_push s) ⟨p, rfl⟩
  have out : ¬ S none := fun h => moves none h rfl
  rcases unit with rfl | rfl
  · have := slide_down (T := T) (pic := pic) fa fb out go rest
    exact ⟨fun h => (this.1 h.symm).symm, fun h => (this.2 (Ne.symm h)).symm⟩
  · exact slide_down fb fa out (fun p s => by have := go p s; omega) fun p y h => (rest p y h).symm

/-- A play of whole steps is a continuous motion with the same number of changes. -/
theorem turns_moves {a b : B.Part → Place} {k : Nat} (h : B.Turns pic a k b) :
    ∀ fa fb, (slider T B pic).Moves T (seat a fa) k (seat b fb) := by
  induction h with
  | stay _ => exact fun _ _ => moves_stay _
  | still q s _ e ih => exact fun fa fb => (ih fa q.finish).trans ((slide_moves q.finish fb s).1 e)
  | turn q s _ e ih => exact fun fa fb => (ih fa q.finish).trans ((slide_moves q.finish fb s).2 e)

end slides

end continuous

/-! ### A machine with one pointer

The machine of `UniversalPuzzle.lean` has a pointer. We repeat the last steps of its proof, because
its theorem does not mention the pointer. -/

section pointer

variable {Q : Type}

open UniversalPuzzle hiding Listed Puzzle OneMove in
/-- `machine_iff_undoable` with one more fact: one switch is the only one that can change the
reading. -/
theorem pointer_machine [all : Listed Q] (start : Q) {Z : Puzzle Q} (undo : Z.Undoable) :
    ∃ (K : Type) (_ : Listed K) (F : List (PlatesOnRods.Rule K)) (read : (K → Bool) → Q) (κ : K),
      (∀ c, c ∈ F → c.length ≤ 3) ∧ PlatesOnRods.Machine (PlatesOnRods.Meets F) read Z ∧
        Pointed (PlatesOnRods.Meets F) read κ := by
  letI : UniversalPuzzle.Listed Q := ⟨all.all, all.complete⟩
  have first : (Gates.none : Gates (Input Q Empty) 0).Has fun z => z (.inl (false, start)) :=
    has_input _ _
  obtain ⟨D1, k1, n1⟩ := grow _ first first
  obtain ⟨D2, _, n2⟩ := grow D1 (k1 _ first) n1
  obtain ⟨D3, k3, n3⟩ := grow D2 n2 n2
  have yes : D3.Has fun _ => true := by
    have e : (fun _ : Input Q Empty → Bool => true) = fun z : Input Q Empty → Bool =>
        !(z (.inl (false, start)) && !(z (.inl (false, start)) && z (.inl (false, start)))) := by
      funext z
      cases z (.inl (false, start)) <;> rfl
    rw [e]
    exact k3 _ n2
  have no : D3.Has fun _ => false := by
    have e : (fun _ : Input Q Empty → Bool => false) = fun z : Input Q Empty → Bool =>
        !(!(z (.inl (false, start)) && !(z (.inl (false, start)) && z (.inl (false, start)))) &&
          !(z (.inl (false, start)) && !(z (.inl (false, start)) && z (.inl (false, start))))) := by
      funext z
      cases z (.inl (false, start)) <;> rfl
    rw [e]
    exact n3
  letI : DecidableEq Q := Classical.typeDecidableEq Q
  letI : ∀ p q, Decidable (Z.move p q) := fun _ _ => Classical.propDecidable _
  have entries : ∀ p q : Q, D3.Has fun _ => decide (p = q ∨ Z.move p q) := by
    intro p q
    cases decide (p = q ∨ Z.move p q)
    · exact no
    · exact yes
  obtain ⟨g, D, _, _, out, ho⟩ := table start all.all all.all D3 entries
  have right : Right D out (fun e : Empty => e.elim) (fun x => lead start x all.all)
      (other Z) := by
    intro x y _
    unfold Says
    rw [ho]
    exact @decide_eq_true_iff (lead start x all.all = lead start y all.all ∨
      Z.move (lead start x all.all) (lead start y all.all)) _
  -- The rules name no constants, so the empty type can be dropped.
  let drop : Empty ⊕ Piece Q g → Piece Q g := fun i =>
    match i with
    | .inl e => e.elim
    | .inr i => i
  let F : List (UniversalPuzzle.Rule (Piece Q g)) :=
    (rules D out).map fun c => c.map fun l => (drop l.1, l.2)
  have same : UniversalPuzzle.Meets F = Fits D out fun e => e.elim := by
    funext s
    apply propext
    rw [← rules_iff]
    have reads : ∀ i, s (drop i) = UniversalPuzzle.join (fun e : Empty => e.elim) s i := fun i => by
      cases i with
      | inl e => exact e.elim
      | inr i => rfl
    constructor
    · intro all c hc
      obtain ⟨l, hl, e⟩ := all _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      obtain ⟨m, hm, e'⟩ := List.mem_map.1 hl
      refine ⟨m, hm, ?_⟩
      rw [← e'] at e
      exact (reads m.1).symm.trans e
    · intro all c hc
      obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
      obtain ⟨m, hm, e'⟩ := all d hd
      refine ⟨(drop m.1, m.2), ?_, (reads m.1).trans e'⟩
      rw [← e]
      exact List.mem_map.2 ⟨m, hm, rfl⟩
  have plays := machine_plays (C := D) (out := out) (σ := fun e : Empty => e.elim)
    (Z := other Z) undo (fun p => lead_onto start all.all p (all.complete p)) right
  rw [← same] at plays
  letI list : UniversalPuzzle.Listed (Piece Q g) := inferInstance
  refine ⟨Piece Q g, ⟨list.all, list.complete⟩, F, _, .pointer false, fun c hc => ?_,
    ⟨plays.shows, fun k s t ls lt => ?_⟩, fun s t ls lt one keep => ?_⟩
  · obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    rw [← e, List.length_map]
    exact rules_short D out d hd
  · have h := (plays.same k s t ls lt).trans other_route
    exact ⟨fun ⟨m, p⟩ => h.1 ⟨m, other_turns.2 p⟩, fun r =>
      let ⟨m, p⟩ := h.2 r
      ⟨m, other_turns.1 p⟩⟩
  · have fs : Fits D out (fun e => e.elim) s := same ▸ ls
    have ft : Fits D out (fun e => e.elim) t := same ▸ lt
    exact congrArg (fun x => lead start x all.all) (shown_stays fs ft one keep)

end pointer

/-! ### The main theorem -/

/-- **Sliding blocks can do whatever a rigid mechanism can do.** Take any mechanism with a finite
map. Its parts may slide, turn, tumble and jam, all at once. Then there is a closed box of loose
solid blocks made of unit cubes that only slide. Every arrangement of the box stands for an
arrangement of the mechanism, and the box shows what the mechanism shows there. Every arrangement of
the mechanism is met, up to motions that change nothing. Take any two arrangements of the box. A
continuous motion with exactly `k` changes of the reading joins them exactly when a continuous
motion of the mechanism with exactly `k` changes joins the two arrangements that they stand for. In
both mechanisms all parts may move at once and at any speeds. -/
theorem sliding_twin [Listed C] (F : FiniteMap T M C) (start : X) :
    ∃ (K : Type) (B : Box K) (_ : Listed B.Part) (lo hi : Place) (view : (K → Bool) → X),
      B.Made lo hi ∧ (∀ x, ∃ g : Placement T B, M.Moves T (view g.look) 0 x) ∧
      ∀ k (g h : Placement T B),
        (slider T B fun s => M.shows (view s)).Moves T g k h ↔
          M.Moves T (view g.look) k (view h.look) := by
  letI := listRooms F
  obtain ⟨K, list, G, read, κ, small, machine, point⟩ :=
    pointer_machine (M.room T start) (puzzle_undoable (M := M) (T := T))
  obtain ⟨plays, made, _⟩ := PlatesOnRods.machine_box G small machine
  obtain ⟨rep, hrep⟩ := Classical.axiomOfChoice fun p : M.Room T => Quotient.exists_rep p
  have back : ∀ p, M.room T (rep p) = p := hrep
  have colors : ∀ p q, (M.puzzle T).move p q → M.shows (rep p) ≠ M.shows (rep q) := by
    intro p q h
    have : (M.puzzle T).Route (M.room T (rep p)) 1 (M.room T (rep q)) := by
      rw [back, back]
      exact .move .stay h
    exact shows_differ ((moves_iff_route F).2 this)
  refine ⟨K, ruled G, inferInstance, _, _, fun s => rep (read s), made, fun x => ?_,
    fun k g h => ⟨fun go => ?_, fun go => ?_⟩⟩
  · obtain ⟨a, fa, e⟩ := plays.shows (M.room T x)
    refine ⟨seat a fa, room_eq.1 ?_⟩
    rw [back, look_seat, e]
  · rw [moves_iff_route F, back, back]
    exact route_of_slides (pal := fun p => M.shows (rep p)) small point machine colors go
  · rw [moves_iff_route F, back, back] at go
    obtain ⟨a, ea, fa⟩ := g.round
    obtain ⟨b, eb, fb⟩ := h.round
    rw [look_grid ea, look_grid eb] at go
    have play := (plays.same k a b fa fb).2 go
    have play := (turns_coarse (coarse := fun p => M.shows (rep p)) fun b c p fb fc s ne => by
      have one := (plays.same 1 b c fb fc).1 (.turn (.stay fb) s fc ne)
      cases one with
      | move h step =>
        cases h with
        | stay => exact (colors _ _ step).symm).2 play
    have all := ((sink g fa ea).trans (turns_moves play fa fb)).trans (sink h fb eb).symm
    rwa [Nat.zero_add, Nat.add_zero] at all

/-! ### The hypothesis can be met

A point on a line, with one picture on each side of an edge. The edge belongs to the right side. -/

section example'

/-- A point on the line that shows whether it is at the edge or to the right of it. -/
noncomputable def edge (T : Type) [Continuum T] : Mechanism T Prop where
  Open U := ∃ u, (∀ x, U x ↔ lt u x) ∨ ∀ x, U x ↔ lt x u
  shows x := le zero x

theorem edge_flow {f : T → T} : (edge T).Flow f ↔ GridMotion.Continuous f := by
  constructor
  · intro h t u
    exact ⟨h (fun x => lt u x) ⟨u, .inl fun _ => Iff.rfl⟩ t,
      h (fun x => lt x u) ⟨u, .inr fun _ => Iff.rfl⟩ t⟩
  · rintro h U ⟨u, e | e⟩ t ht
    · exact ((h t u).1 ((e _).1 ht)).mono fun w hw => (e _).2 hw
    · exact ((h t u).2 ((e _).1 ht)).mono fun w hw => (e _).2 hw

open Classical in
/-- From `x` to a place `y` further right without leaving the stretch between them. -/
theorem edge_right {x y : T} (xy : le x y) :
    ∃ (n : Nat) (f : T → T), (edge T).Trip x y n f ∧ ∀ t, le x (f t) ∧ le (f t) y := by
  let m : Nat := (GridMotion.Line.whole x).natAbs
  let n : Nat := m + (GridMotion.Line.whole y).natAbs + 1
  let f : T → T := fun t => if le (shift t (-m)) x then x else
    if le (shift t (-m)) y then shift t (-m) else y
  have start : le (shift (zero : T) (-m)) x :=
    le_trans (mark_le (by omega)) (Continuum.floor_le x)
  have stop : lt y (shift (mark n : T) (-m)) := fun c => by
    have := GridMotion.Line.whole_mono c
    rw [GridMotion.Line.whole_shift, GridMotion.whole_mark] at this
    omega
  refine ⟨n, f, ⟨edge_flow.2 ?_, fun t h => if_pos (le_trans (shift_mono _ h) start), fun t h => ?_⟩,
    fun t => ?_⟩
  · have clamp : GridMotion.Continuous fun t : T => if le t x then x else if le t y then t else y :=
      GridMotion.paste (GridMotion.continuous_const _)
        (GridMotion.paste continuous_id (GridMotion.continuous_const _) rfl) (if_pos xy).symm
    exact clamp.comp (continuous_shift _)
  · have far : lt y (shift t (-m)) := lt_of_lt_le stop (shift_mono _ h)
    show (if le (shift t (-m)) x then x else if le (shift t (-m)) y then shift t (-m) else y) = y
    rw [if_neg fun c => far (le_trans c xy), if_neg far]
  · show le x (if le (shift t (-m)) x then x else if le (shift t (-m)) y then shift t (-m) else y) ∧
      le (if le (shift t (-m)) x then x else if le (shift t (-m)) y then shift t (-m) else y) y
    split
    · exact ⟨le_self _, xy⟩
    · split
      · rename_i a b
        exact ⟨le_of_lt a, b⟩
      · exact ⟨xy, le_self _⟩

/-- The two sides of the edge are a finite map. -/
noncomputable def edgeMap (T : Type) [Continuum T] : FiniteMap T (edge T) Prop where
  cell x := le zero x
  alike _ _ h := h
  join x y h := by
    have side : ∀ {x y : T}, (le zero x ↔ le zero y) → le x y → ∀ {u}, le x u → le u y →
        (le zero u ↔ le zero x) := fun e _ _ a b => ⟨fun c => e.2 (le_trans c b), fun c => le_trans c a⟩
    rcases total x y with c | c
    · obtain ⟨n, f, trip, i⟩ := edge_right c
      exact ⟨n, f, trip, fun t => propext (side (iff_of_eq h) c (i t).1 (i t).2)⟩
    · obtain ⟨n, f, trip, i⟩ := edge_right c
      exact ⟨n, _, trip.symm, fun t => propext
        ((side (iff_of_eq h.symm) c (i _).1 (i _).2).trans (iff_of_eq h.symm))⟩
  enter x d close := by
    by_cases e : (le zero x) = d
    · exact ⟨x, 0, _, trip_const x 0, fun _ _ => e⟩
    · by_cases pos : le zero x
      · -- `x` is the edge itself, and the left side is entered
        have nd : ¬ d := fun h => e (propext ⟨fun _ => h, fun _ => pos⟩)
        have left : ∀ y : T, (le zero y) = d → lt y zero := fun y h c => nd (h ▸ c)
        have x0 : x = zero := antisymm (Classical.byContradiction fun c => by
          obtain ⟨y, hy, u⟩ := close (fun y => lt zero y) ⟨zero, .inl fun _ => Iff.rfl⟩ c
          exact left y hy (le_of_lt u)) pos
        obtain ⟨θ, cont, _, low, high, down⟩ := hand_down (T := T)
        refine ⟨mark (-1), 1, fun t => shift (θ t) (-1), ⟨edge_flow.2
          ((continuous_shift _).comp cont), fun t h => ?_, fun t h => ?_⟩, fun t h => ?_⟩
        · show shift (θ t) (-1) = x
          rw [low t h, GridMotion.shift_mark, x0]
          exact mark_zero
        · show shift (θ t) (-1) = mark (-1)
          rw [high t h]
          rfl
        · refine propext ⟨fun c => ?_, fun c => absurd c nd⟩
          have := GridMotion.Line.whole_mono c
          rw [GridMotion.Line.whole_zero, GridMotion.Line.whole_shift, down t h] at this
          omega
      · -- the right side stays away from every point on the left
        obtain ⟨y, hy, u⟩ := close (fun y => lt y zero) ⟨zero, .inr fun _ => Iff.rfl⟩ pos
        exact absurd (propext ⟨fun c => absurd c pos, fun h => absurd ((iff_of_eq hy).2 h) u⟩) e

instance : Listed Prop := ⟨[True, False], fun a => by
  by_cases h : a <;> simp [h]⟩

/-- Crossing the edge is one change, with the real numbers as the line. -/
example : (edge GridMotion.Real).Moves GridMotion.Real (mark 1) 1 (mark (-1)) := by
  have touch : Touch (edge GridMotion.Real) (edgeMap GridMotion.Real).cell
      (le zero (mark 1 : GridMotion.Real)) (le zero (mark (-1) : GridMotion.Real)) := by
    have one : le (zero : GridMotion.Real) (mark 1) := zero_mark 1
    have two : ¬ le (zero : GridMotion.Real) (mark (-1)) := shift_down _
    refine .inl ⟨zero, propext ⟨fun _ => one, fun _ => le_self _⟩, ?_⟩
    rintro U ⟨u, e | e⟩ h
    · obtain ⟨v, a, b⟩ := dense ((e _).1 h)
      exact ⟨v, propext ⟨fun c => absurd c b, fun c => absurd c two⟩, (e _).2 a⟩
    · exact ⟨mark (-1), rfl, (e _).2 (lt_of_le_lt (le_of_lt (shift_down _)) ((e _).1 h))⟩
  refine (moves_touch (edgeMap GridMotion.Real) touch).2 fun h => ?_
  exact absurd ((iff_of_eq h).2 (zero_mark 1)) (shift_down _)

end example'

end MotionMap

#print axioms MotionMap.moves_iff_walk
#print axioms MotionMap.tame
#print axioms MotionMap.moves_iff_route
#print axioms MotionMap.sliding_box
#print axioms MotionMap.sliding_twin
#print axioms MotionMap.edgeMap
