-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FirstMoves

/-!
Every plan for taking a puzzle apart can be forced.

A plan is a tree: it says how the set of all parts is cut into two groups, how each group is cut again,
and so on down to single parts.

* `every_plan`: for every plan and every length `L` there are connected solids of unit cubes, without a
  frame, that come completely apart, and as long as the two sides of a cut are less than `L` cubes
  apart nothing but this cut can be made.
* `halving_cuts`: so all solutions can be made to cut each clump into halves. Then large groups have to
  move together at the start.
* `four_locked`: four solids of which no group can move, while any three of them come apart.

Not covered: turning, clearance, and whether the long thin arms can be printed.
-/

namespace ForcedPlans

open GridMotion FirstMoves

/-! ### Posts, rods and sleeves -/

/-- The number of a pair of parts. -/
def lv (n p r : Nat) : Nat := if p < r then n * p + r else n * r + p

/-- The colour of a pair, read with the smaller number first. -/
def col (c : Nat → Nat → Bool) (p r : Nat) : Bool := if p < r then c p r else c r p

/-- The arm of part `p` for its partner `r`, for pairs that slide along `x`. The smaller number has an
arm with a sleeve of length `L`. The greater number has an arm that turns at its end and comes back
as a rod inside the sleeve. -/
def arm (n L : Nat) (p r : Nat) (x y z : Int) : Prop :=
  (p < r ∧ ((y = -4 * p ∧ z = 6 * lv n p r + 1 ∧ 4 * p ≤ x ∧ x ≤ 4 * n + L - 1) ∨
    (4 * n ≤ x ∧ x ≤ 4 * n + L - 1 ∧ -4 * p - 1 ≤ y ∧ y ≤ -4 * p + 1 ∧
      6 * lv n p r + 2 ≤ z ∧ z ≤ 6 * lv n p r + 4 ∧ ¬ (y = -4 * p ∧ z = 6 * lv n p r + 3)))) ∨
  (r < p ∧ z = 6 * lv n p r + 3 ∧ ((y = -4 * p ∧ 4 * p ≤ x ∧ x ≤ 4 * n + L) ∨
    (x = 4 * n + L ∧ -4 * p ≤ y ∧ y ≤ -4 * r) ∨ (y = -4 * r ∧ 4 * n ≤ x ∧ x ≤ 4 * n + L)))

/-- Part `p` of `n`. A post and an arm for every partner. For pairs that slide along `y` the arm is
the mirror image that exchanges `x` and `-y`. -/
def part (n L : Nat) (c : Nat → Nat → Bool) (p : Nat) (x y z : Int) : Prop :=
  (x = 4 * p ∧ y = -4 * p ∧ 0 ≤ z ∧ z ≤ 6 * (n * n : Nat) + 5) ∨
  (∃ r, r < n ∧ col c p r = true ∧ arm n L p r x y z) ∨
  (∃ r, r < n ∧ col c p r = false ∧ arm n L p r (-y) (-x) z)

/-- Exchanging the colours gives the mirror image. -/
theorem part_mirror (n L : Nat) (c : Nat → Nat → Bool) (p : Nat) (x y z : Int) :
    part n L c p x y z ↔ part n L (fun p r => !c p r) p (-y) (-x) z := by
  have flip : ∀ r b, col (fun p r => !c p r) p r = !b ↔ col c p r = b := by
    intro r b
    unfold col
    split
    · dsimp only
      generalize c p r = u
      cases u <;> cases b <;> decide
    · dsimp only
      generalize c r p = u
      cases u <;> cases b <;> decide
  unfold part
  simp only [Int.neg_neg]
  constructor
  · rintro (h | ⟨r, hr, e, h⟩ | ⟨r, hr, e, h⟩)
    · exact .inl (by omega)
    · exact .inr (.inr ⟨r, hr, (flip r true).2 e, h⟩)
    · exact .inr (.inl ⟨r, hr, (flip r false).2 e, h⟩)
  · rintro (h | ⟨r, hr, e, h⟩ | ⟨r, hr, e, h⟩)
    · exact .inl (by omega)
    · exact .inr (.inr ⟨r, hr, (flip r false).1 e, h⟩)
    · exact .inr (.inl ⟨r, hr, (flip r true).1 e, h⟩)

theorem lv_inj {n p q p' q' : Nat} (h : p < q) (h' : p' < q') (hq : q < n) (hq' : q' < n)
    (e : n * p + q = n * p' + q') : p = p' ∧ q = q' := by
  have key : ∀ {a b : Nat}, a < b → n * a + n ≤ n * b := fun {a b} h => by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rwa [Nat.mul_succ] at this
  rcases Nat.lt_trichotomy p p' with h | h | h
  · have := key h
    omega
  · subst h
    exact ⟨rfl, by omega⟩
  · have := key h
    omega

theorem lv_le {n p r : Nat} (hp : p < n) (hr : r < n) : lv n p r < n * n := by
  have key : ∀ {a : Nat}, a < n → n * a + n ≤ n * n := fun {a} h => by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rwa [Nat.mul_succ] at this
  have := key hp
  have := key hr
  unfold lv
  split <;> omega

/-- Different pairs have different levels. -/
theorem lv_differ {n p q r s : Nat} (pq : p < q) (pr : p ≠ r) (qs : q ≠ s) (hp : p < n) (hq : q < n)
    (hr : r < n) (hs : s < n) (other : ¬ (r = q ∧ s = p)) : lv n p r ≠ lv n q s := by
  intro e
  unfold lv at e
  split at e <;> split at e
  · have := lv_inj (by assumption) (by assumption) hr hs e
    omega
  · have := lv_inj (by assumption) (by omega) hr hq e
    omega
  · have := lv_inj (by omega) (by assumption) hp hs e
    omega
  · have := lv_inj (by omega) (by omega) hp hq e
    omega

theorem arm_level {n L p r : Nat} {x y z : Int} (h : arm n L p r x y z) :
    p ≠ r ∧ 6 * (lv n p r : Int) + 1 ≤ z ∧ z ≤ 6 * lv n p r + 4 := by
  unfold arm at h
  omega

/-- A pair that slides along `x` is never in its own way: the greater number can be moved forward by
any distance. -/
theorem clear_x {n L : Nat} {c : Nat → Nat → Bool} {p q : Nat} (pq : p < q) (hq : q < n)
    (e : c p q = true) {t : Int} (ht : 0 ≤ t) {x y z : Int} (h : part n L c p x y z)
    (k : part n L c q (x - t) y z) : False := by
  have hp : p < n := by omega
  have nope : ∀ {r s : Nat} {x y x' y' : Int}, r < n → s < n → ¬ (r = q ∧ s = p) →
      arm n L p r x y z → arm n L q s x' y' z → False := by
    intro r s x y x' y' hr hs other a b
    have a := arm_level a
    have b := arm_level b
    have := lv_differ pq a.1 b.1 hp hq hr hs other
    omega
  have same : lv n q p = lv n p q := by
    unfold lv
    rw [if_neg (by omega), if_pos pq]
  rcases h with h | ⟨r, hr, er, h⟩ | ⟨r, hr, er, h⟩ <;>
    rcases k with k | ⟨s, hs, es, k⟩ | ⟨s, hs, es, k⟩
  · omega
  · unfold arm at k
    omega
  · unfold arm at k
    omega
  · unfold arm at h
    omega
  · by_cases o : r = q ∧ s = p
    · obtain ⟨rfl, rfl⟩ := o
      unfold arm at h k
      rw [same] at k
      omega
    · exact nope hr hs o h k
  · by_cases o : r = q ∧ s = p
    · obtain ⟨rfl, rfl⟩ := o
      unfold col at es
      rw [if_neg (by omega), e] at es
      exact nomatch es
    · exact nope hr hs o h k
  · unfold arm at h
    omega
  · by_cases o : r = q ∧ s = p
    · obtain ⟨rfl, rfl⟩ := o
      unfold col at er
      rw [if_pos pq, e] at er
      exact nomatch er
    · exact nope hr hs o h k
  · by_cases o : r = q ∧ s = p
    · obtain ⟨rfl, rfl⟩ := o
      unfold col at er
      rw [if_pos pq, e] at er
      exact nomatch er
    · exact nope hr hs o h k

/-- Up to the distance `L` the rod stays in the sleeve. So any step that leaves the line, and any
step back from the start, makes the two parts collide. -/
theorem hold_x {n L : Nat} {c : Nat → Nat → Bool} {p q : Nat} (pq : p < q) (hq : q < n)
    (e : c p q = true) {t dx dy dz : Int} (ht : 0 ≤ t) (ht' : t < L)
    (off : (dx = t ∧ ((dz = 0 ∧ (dy = 1 ∨ dy = -1)) ∨ (dy = 0 ∧ (dz = 1 ∨ dz = -1)))) ∨
      (dx = -1 ∧ dy = 0 ∧ dz = 0)) :
    ∃ x y z, part n L c p x y z ∧ part n L c q (x - dx) (y - dy) (z - dz) := by
  have same : lv n q p = lv n p q := by
    unfold lv
    rw [if_neg (by omega), if_pos pq]
  have hp : p < n := by omega
  have e1 : col c p q = true := by
    unfold col
    rw [if_pos pq, e]
  have e2 : col c q p = true := by
    unfold col
    rw [if_neg (by omega), e]
  rcases off with ⟨rfl, h⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨4 * n + L - 1, -4 * p + dy, 6 * lv n p q + 3 + dz, .inr (.inl ⟨q, hq, e1, .inl ?_⟩),
      .inr (.inl ⟨p, hp, e2, .inr ?_⟩)⟩
    · omega
    · rw [same]
      omega
  · refine ⟨4 * n + L - 1, -4 * p - 1, 6 * lv n p q + 3, .inr (.inl ⟨q, hq, e1, .inl ?_⟩),
      .inr (.inl ⟨p, hp, e2, .inr ?_⟩)⟩
    · omega
    · rw [same]
      omega

/-- Every arm is joined to its post. -/
theorem arm_way {n L : Nat} {c : Nat → Nat → Bool} {p r : Nat} (hp : p < n) (hr : r < n)
    (e : col c p r = true) {x y z : Int} (h : arm n L p r x y z) :
    Way (solid (part n L c p)) (cell x y z) (cell (4 * p) (-4 * p) 0) := by
  have top := lv_le hp hr
  have inside : ∀ {x y z}, arm n L p r x y z → part n L c p x y z := fun a =>
    .inr (.inl ⟨r, hr, e, a⟩)
  have post : ∀ z : Int, 0 ≤ z → z ≤ 6 * lv n p r + 5 →
      Way (solid (part n L c p)) (cell (4 * p) (-4 * p) z) (cell (4 * p) (-4 * p) 0) :=
    fun z h1 h2 => run_z _ _ fun t m => .inl ⟨rfl, rfl, by unfold Mid at m; omega⟩
  rcases h with ⟨pr, h⟩ | ⟨rp, rfl, h⟩
  · have base : ∀ x : Int, 4 * p ≤ x → x ≤ 4 * n + L - 1 → Way (solid (part n L c p))
        (cell x (-4 * p) (6 * lv n p r + 1)) (cell (4 * p) (-4 * p) 0) := fun x h1 h2 =>
      (run_x _ _ fun t m => inside (.inl ⟨pr, .inl ⟨rfl, rfl, by unfold Mid at m; omega⟩⟩)).join
        (post _ (by omega) (by omega))
    have side : ∀ x y z : Int, 4 * n ≤ x → x ≤ 4 * n + L - 1 → (y = -4 * p - 1 ∨ y = -4 * p + 1) →
        6 * lv n p r + 2 ≤ z → z ≤ 6 * lv n p r + 4 →
        Way (solid (part n L c p)) (cell x y z) (cell (4 * p) (-4 * p) 0) := by
      intro x y z h1 h2 h3 h4 h5
      refine (run_z _ (6 * lv n p r + 2) fun t m => inside (.inl ⟨pr, .inr ?_⟩)).join
        ((run_y _ (-4 * p) fun t m => inside (.inl ⟨pr, .inr ?_⟩)).join
        ((run_z _ (6 * lv n p r + 1) fun t m => inside (.inl ⟨pr, ?_⟩)).join
          (base x (by omega) h2))) <;> unfold Mid at m <;> omega
    rcases h with ⟨rfl, rfl, h⟩ | h
    · exact base x h.1 h.2
    · by_cases mid : y = -4 * p
      · by_cases low : z = 6 * lv n p r + 2
        · subst mid low
          refine (run_z _ (6 * lv n p r + 1) fun t m => inside (.inl ⟨pr, ?_⟩)).join
            (base x (by omega) (by omega))
          unfold Mid at m
          omega
        · refine (run_y _ (-4 * p + 1) fun t m => inside (.inl ⟨pr, .inr ?_⟩)).join
            (side x _ z (by omega) (by omega) (.inr rfl) (by omega) (by omega))
          unfold Mid at m
          omega
      · exact side x y z (by omega) (by omega) (by omega) (by omega) (by omega)
  · have out : ∀ x : Int, 4 * p ≤ x → x ≤ 4 * n + L → Way (solid (part n L c p))
        (cell x (-4 * p) (6 * lv n p r + 3)) (cell (4 * p) (-4 * p) 0) := fun x h1 h2 =>
      (run_x _ _ fun t m => inside (.inr ⟨rp, rfl, .inl ⟨rfl, by unfold Mid at m; omega⟩⟩)).join
        (post _ (by omega) (by omega))
    have turn : ∀ y : Int, -4 * p ≤ y → y ≤ -4 * r → Way (solid (part n L c p))
        (cell (4 * n + L) y (6 * lv n p r + 3)) (cell (4 * p) (-4 * p) 0) := fun y h1 h2 =>
      (run_y _ (-4 * p) fun t m =>
        inside (.inr ⟨rp, rfl, .inr (.inl ⟨rfl, by unfold Mid at m; omega⟩)⟩)).join
        (out _ (by omega) (by omega))
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact out x h.1 h.2
    · exact turn y h.1 h.2
    · exact (run_x _ (4 * n + L) fun t m =>
        inside (.inr ⟨rp, rfl, .inr (.inr ⟨rfl, by unfold Mid at m; omega⟩)⟩)).join
        (turn _ (by omega) (by omega))

/-- The mirror image of a cell. -/
def flip (c : Axis → Int) : Axis → Int := cell (-(c .y)) (-(c .x)) (c .z)

theorem way_flip {S S' : (Axis → Int) → Prop} (h : ∀ c, S c → S' (flip c)) {c d : Axis → Int}
    (w : Way S c d) : Way S' (flip c) (flip d) := by
  induction w with
  | stay s => exact .stay (h _ s)
  | step _ b s ih =>
    refine .step ih ?_ (h _ s)
    obtain ⟨a, u, v⟩ := b
    cases a
    · refine ⟨.y, by simp only [flip, cell]; omega, fun b hb => ?_⟩
      cases b
      · simp only [flip, cell]
        rw [v .y nofun]
      · exact absurd rfl hb
      · exact v .z nofun
    · refine ⟨.x, by simp only [flip, cell]; omega, fun b hb => ?_⟩
      cases b
      · exact absurd rfl hb
      · simp only [flip, cell]
        rw [v .x nofun]
      · exact v .z nofun
    · refine ⟨.z, u, fun b hb => ?_⟩
      cases b
      · simp only [flip, cell]
        rw [v .y nofun]
      · simp only [flip, cell]
        rw [v .x nofun]
      · exact absurd rfl hb

theorem part_piece {n L : Nat} {c : Nat → Nat → Bool} {p : Nat} (hp : p < n) :
    OnePiece (solid (part n L c p)) := by
  refine solid_piece (x := 4 * p) (y := -4 * p) (z := 0) (.inl (by omega)) ?_
  rintro x y z (⟨rfl, rfl, h⟩ | ⟨r, hr, e, h⟩ | ⟨r, hr, e, h⟩)
  · exact run_z _ _ fun t m => .inl ⟨rfl, rfl, by unfold Mid at m; omega⟩
  · exact arm_way hp hr e h
  · have e' : col (fun p r => !c p r) p r = true := by
      unfold col at e ⊢
      split <;> simp_all
    have w := way_flip (S' := solid (part n L c p)) (fun c' h => by
      have := (part_mirror n L c p (-(c' .y)) (-(c' .x)) (c' .z)).2 (by
        rw [Int.neg_neg, Int.neg_neg]
        exact h)
      exact this) (arm_way hp hr e' h)
    have a : flip (cell (-y) (-x) z) = cell x y z := by
      simp only [flip, cell, Int.neg_neg]
    have b : flip (cell (4 * p) (-4 * p) 0) = cell (4 * p) (-4 * p) 0 := by
      have e1 : -(-4 * (p : Int)) = 4 * p := by omega
      have e2 : -(4 * (p : Int)) = -4 * p := by omega
      simp only [flip, cell]
      rw [e1, e2]
    rwa [a, b] at w

theorem part_box {n L : Nat} {c : Nat → Nat → Bool} {p : Nat} (hp : p < n) {x y z : Int}
    (h : part n L c p x y z) : (-(4 * n + L : Int) ≤ x ∧ x ≤ 4 * n + L) ∧
      (-(4 * n + L : Int) ≤ y ∧ y ≤ 4 * n + L) ∧ 0 ≤ z ∧ z ≤ 6 * (n * n : Nat) + 5 := by
  rcases h with h | ⟨r, hr, _, h⟩ | ⟨r, hr, _, h⟩
  · omega
  · have := lv_le hp hr
    unfold arm at h
    omega
  · have := lv_le hp hr
    unfold arm at h
    omega

/-! ### What a pair can do -/

/-- The parts `p` and `q` do not overlap when `q` is moved by `d` against `p`. -/
def Free (n L : Nat) (c : Nat → Nat → Bool) (p q : Nat) (d : Axis → Int) : Prop :=
  ∀ x y z, part n L c p x y z → part n L c q (x - d .x) (y - d .y) (z - d .z) → False

theorem free_flip {n L : Nat} {c : Nat → Nat → Bool} {p q : Nat} {d : Axis → Int}
    (h : Free n L c p q d) : Free n L (fun p r => !c p r) p q (flip d) := by
  intro x y z a b
  have cc : (fun p r => !(fun p r => !c p r) p r) = c := by
    funext p r
    simp
  have a := (part_mirror n L _ p x y z).1 a
  have b := (part_mirror n L _ q _ _ _).1 b
  rw [cc] at a b
  refine h _ _ _ a ?_
  have e1 : -(y - flip d .y) = -y - d .x := by
    simp only [flip, cell]
    omega
  have e2 : -(x - flip d .x) = -x - d .y := by
    simp only [flip, cell]
    omega
  rw [e1, e2] at b
  exact b

/-- `t` cells ahead. For the colour `true` this is forward along `x`, for `false` back along `y`. -/
def ahead (a : Bool) (t : Int) : Axis → Int := if a then cell t 0 0 else cell 0 (-t) 0

theorem ahead_zero (a : Bool) : ahead a 0 = fun _ => 0 := by
  funext b
  cases a <;> cases b <;> rfl

theorem flip_ahead (a : Bool) (t : Int) : flip (ahead a t) = ahead (!a) t := by
  cases a <;> simp [flip, ahead, cell]

theorem flip_flip (d : Axis → Int) : flip (flip d) = d := by
  funext b
  cases b <;> simp [flip, cell]

/-- The greater number can be pulled ahead along the axis of the pair by any distance. -/
theorem clear {n L : Nat} {c : Nat → Nat → Bool} {p q : Nat} (pq : p < q) (hq : q < n) {a : Bool}
    (e : c p q = a) {t : Int} (ht : 0 ≤ t) : Free n L c p q (ahead a t) := by
  have one : ∀ c : Nat → Nat → Bool, c p q = true → Free n L c p q (ahead true t) := by
    intro c e x y z h k
    have k : part n L c q (x - t) (y - 0) (z - 0) := k
    rw [Int.sub_zero, Int.sub_zero] at k
    exact clear_x pq hq e ht h k
  cases a
  · have h := free_flip (one (fun p r => !c p r) (by simp [e]))
    have cc : (fun p r => !(fun p r => !c p r) p r) = c := by
      funext p r
      simp
    rwa [cc, flip_ahead] at h
  · exact one c e

/-- Two displacements that differ by at most one step along one axis. -/
def OneOff (d d' : Axis → Int) : Prop :=
  ∃ a s, (s = 0 ∨ s = 1 ∨ s = -1) ∧ d' a = d a + s ∧ ∀ b, b ≠ a → d' b = d b

/-- Before the pair is `L` cells apart a step keeps it on its line. -/
theorem hold {n L : Nat} {c : Nat → Nat → Bool} {p q : Nat} (pq : p < q) (hq : q < n) {a : Bool}
    (e : c p q = a) {t : Int} (ht : 0 ≤ t) (ht' : t < L) {d : Axis → Int}
    (off : OneOff (ahead a t) d) (free : Free n L c p q d) : ∃ t', 0 ≤ t' ∧ d = ahead a t' := by
  have one : ∀ (c : Nat → Nat → Bool) (d : Axis → Int), c p q = true → OneOff (ahead true t) d →
      Free n L c p q d → ∃ t', 0 ≤ t' ∧ d = ahead true t' := by
    intro c d e off free
    obtain ⟨b, s, unit, i, j⟩ := off
    have no : ¬ ((d .x = t ∧ ((d .z = 0 ∧ (d .y = 1 ∨ d .y = -1)) ∨
        (d .y = 0 ∧ (d .z = 1 ∨ d .z = -1)))) ∨ (d .x = -1 ∧ d .y = 0 ∧ d .z = 0)) := fun o => by
      obtain ⟨x, y, z, h, k⟩ := hold_x pq hq e ht ht' o
      exact free x y z h k
    have vx : ahead true t .x = t := rfl
    have vy : ahead true t .y = 0 := rfl
    have vz : ahead true t .z = 0 := rfl
    have all : 0 ≤ d .x ∧ d .y = 0 ∧ d .z = 0 := by
      cases b
      · have := j .y nofun
        have := j .z nofun
        omega
      · have := j .x nofun
        have := j .z nofun
        omega
      · have := j .x nofun
        have := j .y nofun
        omega
    refine ⟨d .x, all.1, funext fun b => ?_⟩
    cases b
    · rfl
    · exact all.2.1
    · exact all.2.2
  cases a
  · obtain ⟨b, s, unit, i, j⟩ := off
    have off' : OneOff (ahead true t) (flip d) := by
      have v := flip_ahead false t
      have vx : ahead true t .x = -(ahead false t .y) := (congrFun v .x).symm
      have vy : ahead true t .y = -(ahead false t .x) := (congrFun v .y).symm
      have vz : ahead true t .z = ahead false t .z := (congrFun v .z).symm
      have wx : flip d .x = -(d .y) := rfl
      have wy : flip d .y = -(d .x) := rfl
      have wz : flip d .z = d .z := rfl
      cases b
      · refine ⟨.y, -s, by omega, by omega, fun b hb => ?_⟩
        have := j .y nofun
        have := j .z nofun
        cases b
        · omega
        · exact absurd rfl hb
        · omega
      · refine ⟨.x, -s, by omega, by omega, fun b hb => ?_⟩
        have := j .x nofun
        have := j .z nofun
        cases b
        · exact absurd rfl hb
        · omega
        · omega
      · refine ⟨.z, s, by omega, by omega, fun b hb => ?_⟩
        have := j .x nofun
        have := j .y nofun
        cases b
        · omega
        · omega
        · exact absurd rfl hb
    obtain ⟨t', h, e'⟩ := one (fun p r => !c p r) (flip d) (by simp [e]) off' (free_flip free)
    refine ⟨t', h, ?_⟩
    have := congrArg flip e'
    rwa [flip_flip, flip_ahead] at this
  · exact one c d e off free

/-! ### Parts that are left -/

/-- Only the parts in `M` are left. The others have been taken away. -/
def only (M : P → Prop) (shape : P → (A → Int) → Prop) : P → (A → Int) → Prop :=
  fun p c => M p ∧ shape p c

/-- The solids. -/
def rods (n L : Nat) (c : Nat → Nat → Bool) (p : Fin n) : (Axis → Int) → Prop :=
  solid (part n L c p.val)

/-- An arrangement of the parts that are left is legal exactly when every pair is free. -/
theorem legal_pairs {n L : Nat} {c : Nat → Nat → Bool} {M : Fin n → Prop}
    {h : Fin n → Axis → Int} : Legal (solids (only M (rods n L c))) h ↔
      ∀ p q : Fin n, p.val < q.val → M p → M q → Free n L c p q fun b => h q b - h p b := by
  rw [legal_whole]
  constructor
  · intro ok p q pq mp mq x y z a b
    refine ok p q (cell x y z) (cell (x - (h q .x - h p .x)) (y - (h q .y - h p .y))
      (z - (h q .z - h p .z))) (fun e => by rw [e] at pq; omega) ⟨mp, a⟩ ⟨mq, b⟩ fun b => ?_
    cases b <;> simp only [cell] <;> omega
  · intro free p q u v ne hu hv same
    have key : ∀ (p q : Fin n) (u v : Axis → Int), p.val < q.val → only M (rods n L c) p u →
        only M (rods n L c) q v → (∀ b, h p b + u b = h q b + v b) → False := by
      intro p q u v pq hu hv same
      have sx := same .x
      have sy := same .y
      have sz := same .z
      refine free p q pq hu.1 hv.1 (u .x) (u .y) (u .z) hu.2 ?_
      have e1 : u .x - (h q .x - h p .x) = v .x := by omega
      have e2 : u .y - (h q .y - h p .y) = v .y := by omega
      have e3 : u .z - (h q .z - h p .z) = v .z := by omega
      show part n L c q _ _ _
      rw [e1, e2, e3]
      exact hv.2
    by_cases pq : p.val < q.val
    · exact key p q u v pq hu hv same
    · exact key q p v u (by have := fun e => ne (Fin.ext e); omega) hv hu fun b => (same b).symm

theorem step_pair {M : P → Prop} {g h : P → Axis → Int} (s : Step M g h) (p q : P) :
    OneOff (fun b => g q b - g p b) (fun b => h q b - h p b) := by
  obtain ⟨S, a, e, unit, _, _, go, rest⟩ := s
  have other : ∀ b, b ≠ a → h q b - h p b = g q b - g p b := fun b hb => by
    rw [rest p b fun _ => hb, rest q b fun _ => hb]
  have stay : ∀ p, ¬ S p → h p a = g p a := fun p np => rest p a fun s => absurd s np
  by_cases sp : S p <;> by_cases sq : S q
  · exact ⟨a, 0, .inl rfl, by have := go p sp; have := go q sq; dsimp only; omega, other⟩
  · exact ⟨a, -e, by omega, by have := go p sp; have := stay q sq; dsimp only; omega, other⟩
  · exact ⟨a, e, by omega, by have := stay p sp; have := go q sq; dsimp only; omega, other⟩
  · exact ⟨a, 0, .inl rfl, by have := stay p sp; have := stay q sq; dsimp only; omega, other⟩

/-! ### Taking everything apart -/

/-- The displacement `d` is at least `W` cells long, along `x` or along `y`. -/
def Far (W : Nat) (d : Axis → Int) : Prop := ∃ b, b ≠ .z ∧ ((W : Int) ≤ d b ∨ d b ≤ -W)

/-- Parts that are far apart do not overlap. -/
theorem far_free {n L W : Nat} {c : Nat → Nat → Bool} {p q : Nat} (hp : p < n) (hq : q < n)
    (big : 2 * (4 * n + L) < W) {d : Axis → Int} (far : Far W d) : Free n L c p q d := by
  intro x y z h k
  have h := part_box hp h
  have k := part_box hq k
  obtain ⟨b, hb, e⟩ := far
  cases b
  · omega
  · omega
  · exact hb rfl

/-- A group that can be moved ahead by any distance up to `t` gets there in `t` steps. -/
theorem pull {R : Rules P Axis} {M S : P → Prop} [DecidablePred S] (some : ∃ p, S p)
    (inside : ∀ p, S p → M p) (a : Bool) (g : P → Axis → Int) (t : Nat)
    (fine : ∀ s : Nat, s ≤ t → Legal R fun p b => g p b + if S p then ahead a s b else 0) :
    Walk R (Step M) g t fun p b => g p b + if S p then ahead a t b else 0 := by
  induction t with
  | zero =>
    have e : (fun p b => g p b + if S p then ahead a ((0 : Nat) : Int) b else 0) = g := by
      funext p b
      have z : ahead a ((0 : Nat) : Int) b = 0 := congrFun (ahead_zero a) b
      rw [z]
      split <;> omega
    have := fine 0 (Nat.le_refl _)
    rw [e] at this ⊢
    exact .stay this
  | succ t ih =>
    refine .step (ih fun s h => fine s (by omega)) ?_ (fine _ (Nat.le_refl _))
    have grow : ∀ b, ahead a ((t + 1 : Nat) : Int) b = ahead a t b +
        if b = (if a then Axis.x else Axis.y) then (if a then 1 else -1) else 0 := by
      intro b
      cases a <;> cases b <;> simp [ahead, cell] <;> omega
    refine ⟨S, if a then .x else .y, if a then 1 else -1, by cases a <;> simp, some, inside,
      fun p h => ?_, fun p b h => ?_⟩
    · dsimp only
      rw [if_pos h, if_pos h, grow, if_pos rfl]
      omega
    · dsimp only
      by_cases c : S p
      · rw [if_pos c, if_pos c, grow, if_neg (h c), Int.add_zero]
      · rw [if_neg c, if_neg c]

/-- A tree with numbered parts as leaves and an axis for every cut. -/
inductive Tree
  | leaf (p : Nat)
  | cut (a : Bool) (left right : Tree)

def Tree.Has : Tree → Nat → Prop
  | .leaf p, q => q = p
  | .cut _ l r, q => l.Has q ∨ r.Has q

/-- At every cut the numbers on the left are smaller, and all pairs across have the colour of the
cut. -/
def Tree.Good (c : Nat → Nat → Bool) : Tree → Prop
  | .leaf _ => True
  | .cut a l r => l.Good c ∧ r.Good c ∧ ∀ p q, l.Has p → r.Has q → p < q ∧ c p q = a

instance : ∀ (t : Tree) (q : Nat), Decidable (t.Has q)
  | .leaf p, q => inferInstanceAs (Decidable (q = p))
  | .cut _ l r, q =>
    have := instDecidableHas l q
    have := instDecidableHas r q
    inferInstanceAs (Decidable (l.Has q ∨ r.Has q))

theorem Tree.some : ∀ t : Tree, ∃ q, t.Has q
  | .leaf p => ⟨p, rfl⟩
  | .cut _ l _ => let ⟨q, h⟩ := l.some; ⟨q, .inl h⟩

/-- A clump that is one body, with all others far away, can be taken apart along a good tree until
all its parts are far from each other. Meanwhile no part moves more than `R` cells. -/
theorem spread {n L W : Nat} {c : Nat → Nat → Bool} {M : Fin n → Prop}
    (big : 2 * (4 * n + L) < W) : ∀ t : Tree, t.Good c → (∀ q, t.Has q → ∃ h : q < n, M ⟨q, h⟩) →
      ∃ R : Nat, ∀ g, Legal (solids (only M (rods n L c))) g →
        (∀ p q : Fin n, t.Has p → t.Has q → g p = g q) →
        (∀ p q : Fin n, t.Has p → ¬ t.Has q → M q → Far (W + R) fun b => g q b - g p b) →
        ∃ k h, Walk (solids (only M (rods n L c))) (Step M) g k h ∧
          (∀ q : Fin n, ¬ t.Has q → h q = g q) ∧
          (∀ p : Fin n, t.Has p → ∀ b, -(R : Int) ≤ h p b - g p b ∧ h p b - g p b ≤ R) ∧
          ∀ p q : Fin n, t.Has p → t.Has q → p ≠ q → Far W fun b => h q b - h p b := by
  intro t
  induction t with
  | leaf p =>
    intro _ _
    refine ⟨0, fun g ok _ _ => ⟨0, g, .stay ok, fun _ _ => rfl, fun _ _ b => by omega, ?_⟩⟩
    intro i j hi hj ne
    exact absurd (Fin.ext (Eq.trans hi (Eq.symm hj))) ne
  | cut a l r ihl ihr =>
    intro good left
    obtain ⟨gl, gr, across⟩ := good
    obtain ⟨Rl, hl⟩ := ihl gl fun q h => left q (.inl h)
    obtain ⟨Rr, hr⟩ := ihr gr fun q h => left q (.inr h)
    have disjoint : ∀ q, l.Has q → ¬ r.Has q := fun q h h' =>
      absurd (across q q h h').1 (Nat.lt_irrefl _)
    refine ⟨W + Rl + Rr + Rl + Rr, fun g ok same far => ?_⟩
    have bound : ∀ (s : Int) b, 0 ≤ s → -s ≤ ahead a s b ∧ ahead a s b ≤ s := by
      intro s b h
      cases a <;> cases b <;> simp [ahead, cell] <;> omega
    have tall : ∀ s : Int, ∃ b, b ≠ Axis.z ∧ (ahead a s b = s ∨ ahead a s b = -s) := by
      intro s
      cases a
      · exact ⟨.y, nofun, .inr rfl⟩
      · exact ⟨.x, nofun, .inl rfl⟩
    -- the right side slides away
    have fine : ∀ s : Nat, s ≤ W + Rl + Rr → Legal (solids (only M (rods n L c)))
        fun p b => g p b + if r.Has p.val then ahead a s b else 0 := by
      intro s hs
      refine legal_pairs.2 fun p q pq mp mq => ?_
      have still := legal_pairs.1 ok p q pq mp mq
      have away : ∀ i j : Fin n, (Tree.cut a l r).Has i → ¬ (Tree.cut a l r).Has j → M j →
          Far W fun b => g j b - (g i b + if r.Has i.val then ahead a s b else 0) := by
        intro i j hi hj mj
        obtain ⟨b, hb, e⟩ := far i j hi hj mj
        refine ⟨b, hb, ?_⟩
        have := bound s b (by omega)
        dsimp only at e ⊢
        split <;> omega
      by_cases hp : (Tree.cut a l r).Has p <;> by_cases hq : (Tree.cut a l r).Has q
      · by_cases rp : r.Has p.val <;> by_cases rq : r.Has q.val
        · simp only [if_pos rp, if_pos rq]
          have e : (fun b => g q b + ahead a s b - (g p b + ahead a s b)) =
              fun b => g q b - g p b := by
            funext b
            omega
          rw [e]
          exact still
        · exact absurd (across q p (hq.resolve_right rq) rp).1 (by omega)
        · simp only [if_neg rp, if_pos rq]
          have e : (fun b => g q b + ahead a s b - (g p b + 0)) = ahead a s := by
            funext b
            rw [same p q hp hq]
            omega
          rw [e]
          exact clear pq q.isLt (across p q (hp.resolve_right rp) rq).2 (by omega)
        · simp only [if_neg rp, if_neg rq, Int.add_zero]
          exact still
      · refine far_free p.isLt q.isLt big ?_
        have := away p q hp hq mq
        simpa only [if_neg (show ¬ r.Has q.val from fun h => hq (.inr h)), Int.add_zero] using this
      · refine far_free p.isLt q.isLt big ?_
        obtain ⟨b, hb, e⟩ := away q p hq hp mp
        refine ⟨b, hb, ?_⟩
        dsimp only at e ⊢
        rw [if_neg (show ¬ r.Has p.val from fun h => hp (.inr h))]
        omega
      · simp only [if_neg (show ¬ r.Has p.val from fun h => hp (.inr h)),
          if_neg (show ¬ r.Has q.val from fun h => hq (.inr h)), Int.add_zero]
        exact still
    have w1 := pull (M := M) (S := fun p : Fin n => r.Has p.val)
      (let ⟨q, h⟩ := r.some; ⟨⟨q, (left q (.inr h)).1⟩, h⟩)
      (fun p h => (left p (.inr h)).2) a g _ fine
    generalize hT : W + Rl + Rr = T at *
    generalize e1 : (fun (p : Fin n) b => g p b + if r.Has p.val then ahead a T b else 0) = g1 at *
    have g1r : ∀ p : Fin n, r.Has p → ∀ b, g1 p b = g p b + ahead a T b := by
      intro p h b
      rw [← e1]
      simp only [if_pos h]
    have g1o : ∀ p : Fin n, ¬ r.Has p → g1 p = g p := by
      intro p h
      rw [← e1]
      funext b
      simp only [if_neg h, Int.add_zero]
    -- the left side comes apart
    obtain ⟨k2, h2, w2, out2, near2, far2⟩ := hl g1 w1.legal
      (fun p q hp hq => by
        rw [g1o p (disjoint _ hp), g1o q (disjoint _ hq)]
        exact same p q (.inl hp) (.inl hq))
      (fun p q hp hq mq => by
        by_cases rq : r.Has q.val
        · obtain ⟨b, hb, e⟩ := tall T
          refine ⟨b, hb, ?_⟩
          have s := congrFun (same p q (.inl hp) (.inr rq)) b
          dsimp only
          rw [g1r q rq, g1o p (disjoint _ hp)]
          omega
        · obtain ⟨b, hb, e⟩ := far p q (.inl hp) (fun h => h.elim hq rq) mq
          refine ⟨b, hb, ?_⟩
          dsimp only at e ⊢
          rw [g1o q rq, g1o p (disjoint _ hp)]
          omega)
    -- the right side comes apart
    have h2r : ∀ p : Fin n, r.Has p → ∀ b, h2 p b = g p b + ahead a T b := by
      intro p h b
      rw [out2 p fun h' => disjoint _ h' h]
      exact g1r p h b
    have h2l : ∀ p : Fin n, l.Has p → ∀ b, -(Rl : Int) ≤ h2 p b - g p b ∧ h2 p b - g p b ≤ Rl := by
      intro p h b
      have := near2 p h b
      rwa [g1o p (disjoint _ h)] at this
    have h2o : ∀ p : Fin n, ¬ (Tree.cut a l r).Has p → h2 p = g p := by
      intro p h
      rw [out2 p fun h' => h (.inl h'), g1o p fun h' => h (.inr h')]
    obtain ⟨k3, h3, w3, out3, near3, far3⟩ := hr h2 w2.legal
      (fun p q hp hq => by
        funext b
        rw [h2r p hp, h2r q hq, same p q (.inr hp) (.inr hq)])
      (fun p q hp hq mq => by
        by_cases lq : l.Has q.val
        · obtain ⟨b, hb, e⟩ := tall T
          refine ⟨b, hb, ?_⟩
          have s := congrFun (same p q (.inr hp) (.inl lq)) b
          have := h2l q lq b
          dsimp only
          rw [h2r p hp]
          omega
        · have hq' : ¬ (Tree.cut a l r).Has q := fun h => h.elim lq hq
          obtain ⟨b, hb, e⟩ := far p q (.inr hp) hq' mq
          refine ⟨b, hb, ?_⟩
          have := bound T b (by omega)
          dsimp only at e ⊢
          rw [h2r p hp, h2o q hq']
          omega)
    refine ⟨T + k2 + k3, h3, (w1.trans w2).trans w3, fun q hq => ?_, fun p hp b => ?_,
      fun p q hp hq ne => ?_⟩
    · rw [out3 q fun h => hq (.inr h), h2o q hq]
    · by_cases rp : r.Has p.val
      · have := near3 p rp b
        have := h2r p rp b
        have := bound T b (by omega)
        omega
      · have := h2l p (hp.resolve_right rp) b
        rw [out3 p rp]
        omega
    · by_cases rp : r.Has p.val <;> by_cases rq : r.Has q.val
      · exact far3 p q rp rq ne
      · obtain ⟨b, hb, e⟩ := tall T
        refine ⟨b, hb, ?_⟩
        have lq := hq.resolve_right rq
        have := near3 p rp b
        have := h2r p rp b
        have := h2l q lq b
        have := congrFun (same p q hp hq) b
        dsimp only
        rw [out3 q rq]
        omega
      · obtain ⟨b, hb, e⟩ := tall T
        refine ⟨b, hb, ?_⟩
        have lp := hp.resolve_right rp
        have := near3 q rq b
        have := h2r q rq b
        have := h2l p lp b
        have := congrFun (same p q hp hq) b
        dsimp only
        rw [out3 p rp]
        omega
      · rw [out3 p rp, out3 q rq]
        exact far2 p q (hp.resolve_right rp) (hq.resolve_right rq) ne

theorem home_legal (n L : Nat) (c : Nat → Nat → Bool) (M : Fin n → Prop) :
    Legal (solids (only M (rods n L c))) home := by
  refine legal_pairs.2 fun p q pq _ _ => ?_
  have := clear (L := L) pq q.isLt (c := c) rfl (Int.le_refl 0)
  rw [ahead_zero] at this
  exact this

/-- The parts of a good tree come completely apart when only they are left. -/
theorem tree_apart {n L : Nat} {c : Nat → Nat → Bool} {M : Fin n → Prop} (t : Tree) (good : t.Good c)
    (parts : ∀ q : Nat, t.Has q ↔ ∃ h : q < n, M ⟨q, h⟩) (D : Nat) :
    ∃ k g, Walk (solids (only M (rods n L c))) (Step M) home k g ∧
      ∀ p q, M p → M q → p ≠ q → Far D fun b => g q b - g p b := by
  obtain ⟨R, h⟩ := spread (W := 2 * (4 * n + L) + 1 + D) (L := L) (M := M) (by omega) t good
    fun q h => (parts q).1 h
  obtain ⟨k, g, w, _, _, far⟩ := h home (home_legal n L c M) (fun _ _ _ _ => rfl)
    fun p q _ no mq => absurd ((parts q).2 ⟨q.isLt, mq⟩) no
  refine ⟨k, g, w, fun p q mp mq ne => ?_⟩
  obtain ⟨b, hb, e⟩ := far p q ((parts p).2 ⟨p.isLt, mp⟩) ((parts q).2 ⟨q.isLt, mq⟩) ne
  exact ⟨b, hb, by omega⟩

/-! ### Four parts that are locked, and any three of them are not -/

/-- The pairs 01, 03 and 23 slide along `x`, the pairs 02, 12 and 13 along `y`. -/
def zigzag (p q : Nat) : Bool := (p == 0 && q == 1) || (p == 0 && q == 3) || (p == 2 && q == 3)

/-- **Locked until any one part is gone.** There are four connected solids, without a frame, in which
no group of parts can move against the rest. Take away any one of the four parts. Then the other
three come apart completely. -/
theorem four_locked : ∃ shape : Fin 4 → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
    Legal (solids shape) home ∧
    (∀ S, (∃ p, S p) → (∃ p, ¬ S p) → ¬ Movable shape home S) ∧
    ∀ (r : Fin 4) (D : Nat), ∃ k g,
      Walk (solids (only (fun p => p ≠ r) shape)) (Step fun p => p ≠ r) home k g ∧
        ∀ p q, p ≠ r → q ≠ r → p ≠ q → Far D fun b => g q b - g p b := by
  have e : only (fun _ => True) (rods 4 1 zigzag) = rods 4 1 zigzag := by
    funext p c
    simp [only]
  have ok := home_legal 4 1 zigzag fun _ => True
  rw [e] at ok
  refine ⟨rods 4 1 zigzag, fun p => part_piece p.isLt, ok, ?_, ?_⟩
  · rintro S ⟨p, sp⟩ ⟨q, nq⟩ ⟨a, s, unit, h⟩
    have st := moved_step (M := fun _ => True) (g := home) (a := a) unit ⟨p, sp⟩ fun _ _ => trivial
    unfold CanStep at h
    rw [← e] at h
    generalize hm : moved home S a s = m at *
    have line : ∀ i j : Fin 4, i.val < j.val → ∃ t, 0 ≤ t ∧
        (fun b => m j b - m i b) = ahead (zigzag i j) t := by
      intro i j ij
      have off := step_pair st i j
      have z : (fun b => home j b - home i b) = ahead (zigzag i j) 0 := by
        rw [ahead_zero]
        rfl
      rw [z] at off
      exact hold ij j.isLt rfl (Int.le_refl 0) (by omega) off
        (legal_pairs.1 h i j ij trivial trivial)
    have xs : ∀ i j : Fin 4, i.val < j.val → zigzag i j = true →
        m j .y = m i .y ∧ m j .z = m i .z := by
      intro i j ij c
      obtain ⟨t, _, e⟩ := line i j ij
      rw [c] at e
      have e1 : _ = (0 : Int) := congrFun e .y
      have e2 : _ = (0 : Int) := congrFun e .z
      omega
    have ys : ∀ i j : Fin 4, i.val < j.val → zigzag i j = false → m j .x = m i .x := by
      intro i j ij c
      obtain ⟨t, _, e⟩ := line i j ij
      rw [c] at e
      have e1 : _ = (0 : Int) := congrFun e .x
      omega
    have x01 := xs 0 1 (by decide) (by decide)
    have x03 := xs 0 3 (by decide) (by decide)
    have x23 := xs 2 3 (by decide) (by decide)
    have y02 := ys 0 2 (by decide) (by decide)
    have y12 := ys 1 2 (by decide) (by decide)
    have y13 := ys 1 3 (by decide) (by decide)
    have all : ∀ i : Fin 4, ∀ b, m i b = m 0 b := by
      intro i b
      match i with
      | 0 => rfl
      | 1 => cases b <;> omega
      | 2 => cases b <;> omega
      | 3 => cases b <;> omega
    have hp := all p a
    have hq := all q a
    have up : m p a = 0 + s := by
      rw [← hm]
      exact if_pos ⟨sp, rfl⟩
    have stay : m q a = 0 := by
      rw [← hm]
      exact if_neg fun c => nq c.1
    omega
  · intro r D
    have use : ∀ (t : Tree), t.Good zigzag → (∀ q : Nat, t.Has q ↔ ∃ h : q < 4, (⟨q, h⟩ : Fin 4) ≠ r) →
        ∃ k g, Walk (solids (only (fun p => p ≠ r) (rods 4 1 zigzag))) (Step fun p => p ≠ r) home k g ∧
          ∀ p q, p ≠ r → q ≠ r → p ≠ q → Far D fun b => g q b - g p b :=
      fun t good parts => tree_apart t good parts D
    have pairs : ∀ {t : Tree} {r : Fin 4}, (∀ q : Fin 4, t.Has q ↔ q ≠ r) → (∀ q, t.Has q → q < 4) →
        ∀ q : Nat, t.Has q ↔ ∃ h : q < 4, (⟨q, h⟩ : Fin 4) ≠ r := fun h small q =>
      ⟨fun hq => ⟨small q hq, (h ⟨q, small q hq⟩).1 hq⟩, fun ⟨l, hq⟩ => (h ⟨q, l⟩).2 hq⟩
    match r with
    | 0 =>
      refine use (.cut false (.leaf 1) (.cut true (.leaf 2) (.leaf 3))) ?_ (pairs (by decide) ?_)
      · simp [Tree.Good, Tree.Has, zigzag] <;> (try (intro p q h1 h2; omega))
      · simp only [Tree.Has]; omega
    | 1 =>
      refine use (.cut true (.cut false (.leaf 0) (.leaf 2)) (.leaf 3)) ?_ (pairs (by decide) ?_)
      · simp [Tree.Good, Tree.Has, zigzag] <;> (try (intro p q h1 h2; omega))
      · simp only [Tree.Has]; omega
    | 2 =>
      refine use (.cut true (.leaf 0) (.cut false (.leaf 1) (.leaf 3))) ?_ (pairs (by decide) ?_)
      · simp [Tree.Good, Tree.Has, zigzag] <;> (try (intro p q h1 h2; omega))
      · simp only [Tree.Has]; omega
    | 3 =>
      refine use (.cut false (.cut true (.leaf 0) (.leaf 1)) (.leaf 2)) ?_ (pairs (by decide) ?_)
      · simp [Tree.Good, Tree.Has, zigzag] <;> (try (intro p q h1 h2; omega))
      · simp only [Tree.Has]; omega

/-! ### Plans -/

/-- A plan for taking an assembly apart. Either there is one part, or the assembly is cut into two
sides and each side has its own plan. -/
inductive Plan
  | part
  | cut (left right : Plan)

/-- The number of parts. -/
def Plan.size : Plan → Nat
  | .part => 1
  | .cut l r => l.size + r.size

/-- The colour of a pair says along which axis the cut goes that separates the two parts. The axis
changes from each cut to the next ones. The parts are numbered from left to right, starting at `o`. -/
def Plan.colour : Plan → Bool → Nat → Nat → Nat → Bool
  | .part, _, _, _, _ => true
  | .cut l r, a, o, p, q =>
    if q < o + l.size then l.colour (!a) o p q
    else if o + l.size ≤ p then r.colour (!a) (o + l.size) p q
    else a

/-- `T.Cut a o a' lo mid hi` says that somewhere in the plan the parts from `lo` to `hi - 1` are cut
into those below `mid` and the others, along `x` if `a'` is true and along `y` otherwise. -/
inductive Plan.Cut : Plan → Bool → Nat → Bool → Nat → Nat → Nat → Prop
  | top (l r : Plan) (a : Bool) (o : Nat) :
    Plan.Cut (.cut l r) a o a o (o + l.size) (o + l.size + r.size)
  | left {l r : Plan} {a : Bool} {o : Nat} {a' : Bool} {lo mid hi : Nat} :
    Plan.Cut l (!a) o a' lo mid hi → Plan.Cut (.cut l r) a o a' lo mid hi
  | right {l r : Plan} {a : Bool} {o : Nat} {a' : Bool} {lo mid hi : Nat} :
    Plan.Cut r (!a) (o + l.size) a' lo mid hi → Plan.Cut (.cut l r) a o a' lo mid hi

theorem Plan.size_pos : ∀ T : Plan, 0 < T.size
  | .part => Nat.one_pos
  | .cut l _ => Nat.add_pos_left l.size_pos _

/-- All pairs across `mid` have the colour `a`. -/
def Across (c : Nat → Nat → Bool) (a : Bool) (lo mid hi : Nat) : Prop :=
  ∀ p q, lo ≤ p → p < mid → mid ≤ q → q < hi → c p q = a

/-- One part, or two sides with all pairs between them of the colour `a`. -/
def Side (c : Nat → Nat → Bool) (a : Bool) (lo hi : Nat) : Prop :=
  hi = lo + 1 ∨ ∃ m, lo < m ∧ m < hi ∧ Across c a lo m hi

theorem Plan.side (T : Plan) (a : Bool) (o : Nat) : Side (T.colour a o) a o (o + T.size) := by
  cases T with
  | part => exact .inl rfl
  | cut l r =>
    have := l.size_pos
    have := r.size_pos
    refine .inr ⟨o + l.size, by omega, by show _ < o + (l.size + r.size); omega, ?_⟩
    intro p q _ h2 h3 _
    show (if _ then _ else if _ then _ else a) = a
    rw [if_neg (by omega), if_neg (by omega)]

theorem Across.mono {c c' : Nat → Nat → Bool} {a : Bool} {lo mid hi : Nat}
    (h : Across c a lo mid hi) (same : ∀ p q, lo ≤ p → p < q → q < hi → c' p q = c p q) :
    Across c' a lo mid hi := fun p q h1 h2 h3 h4 => by
  rw [same p q h1 (by omega) h4]
  exact h p q h1 h2 h3 h4

theorem Side.mono {c c' : Nat → Nat → Bool} {a : Bool} {lo hi : Nat} (h : Side c a lo hi)
    (same : ∀ p q, lo ≤ p → p < q → q < hi → c' p q = c p q) : Side c' a lo hi :=
  h.imp id fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, h3.mono same⟩

theorem Plan.Cut.facts {T : Plan} {a : Bool} {o : Nat} {a' : Bool} {lo mid hi : Nat}
    (h : T.Cut a o a' lo mid hi) : o ≤ lo ∧ lo < mid ∧ mid < hi ∧ hi ≤ o + T.size ∧
      Across (T.colour a o) a' lo mid hi ∧ Side (T.colour a o) (!a') lo mid ∧
      Side (T.colour a o) (!a') mid hi := by
  have inl : ∀ (l r : Plan) (a : Bool) (o p q : Nat), q < o + l.size →
      (Plan.cut l r).colour a o p q = l.colour (!a) o p q := fun l r a o p q h => if_pos h
  have inr : ∀ (l r : Plan) (a : Bool) (o p q : Nat), p < q → o + l.size ≤ p →
      (Plan.cut l r).colour a o p q = r.colour (!a) (o + l.size) p q := fun l r a o p q h1 h2 => by
    show (if _ then _ else if _ then _ else _) = _
    rw [if_neg (by omega), if_pos h2]
  induction h with
  | top l r a o =>
    have := l.size_pos
    have := r.size_pos
    refine ⟨Nat.le_refl _, by omega, by omega, by show _ ≤ o + (l.size + r.size); omega,
      fun p q _ h2 h3 _ => ?_, (l.side (!a) o).mono fun p q _ _ h => inl l r a o p q h,
      (r.side (!a) (o + l.size)).mono fun p q h1 h2 _ => inr l r a o p q h2 h1⟩
    show (if _ then _ else if _ then _ else a) = a
    rw [if_neg (by omega), if_neg (by omega)]
  | @left l r a o a' lo mid hi _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    refine ⟨h1, h2, h3, by show _ ≤ o + (l.size + r.size); omega, h5.mono ?_, h6.mono ?_, h7.mono ?_⟩
    all_goals exact fun p q _ _ h => inl l r a o p q (by omega)
  | @right l r a o a' lo mid hi _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    refine ⟨by omega, h2, h3, by show _ ≤ o + (l.size + r.size); omega, h5.mono ?_, h6.mono ?_,
      h7.mono ?_⟩
    all_goals exact fun p q _ h _ => inr l r a o p q h (by omega)

/-- The plan as a tree with numbered parts. -/
def Plan.tree : Plan → Bool → Nat → Tree
  | .part, _, o => .leaf o
  | .cut l r, a, o => .cut a (l.tree (!a) o) (r.tree (!a) (o + l.size))

theorem Plan.tree_has : ∀ (T : Plan) (a : Bool) (o q : Nat),
    (T.tree a o).Has q ↔ o ≤ q ∧ q < o + T.size
  | .part, _, o, q => by
    show q = o ↔ o ≤ q ∧ q < o + 1
    omega
  | .cut l r, a, o, q => by
    show (l.tree (!a) o).Has q ∨ (r.tree (!a) (o + l.size)).Has q ↔
      o ≤ q ∧ q < o + (l.size + r.size)
    rw [l.tree_has, r.tree_has]
    omega

theorem Plan.tree_good (c : Nat → Nat → Bool) : ∀ (T : Plan) (a : Bool) (o : Nat),
    (∀ p q, o ≤ p → p < q → q < o + T.size → c p q = T.colour a o p q) → (T.tree a o).Good c
  | .part, _, _, _ => trivial
  | .cut l r, a, o, same => by
    have size : (Plan.cut l r).size = l.size + r.size := rfl
    rw [size] at same
    refine ⟨l.tree_good c _ _ fun p q h1 h2 h3 => ?_, r.tree_good c _ _ fun p q h1 h2 h3 => ?_,
      fun p q hp hq => ?_⟩
    · rw [same p q h1 h2 (by omega)]
      exact if_pos h3
    · rw [same p q (by omega) h2 (by omega)]
      show (if _ then _ else if _ then _ else _) = _
      rw [if_neg (by omega), if_pos h1]
    · rw [Plan.tree_has] at hp hq
      refine ⟨by omega, ?_⟩
      rw [same p q hp.1 (by omega) (by omega)]
      show (if _ then _ else if _ then _ else a) = a
      rw [if_neg (by omega), if_neg (by omega)]

/-! ### Every plan can be forced -/

/-- A play of the parts in `M` from home. It may go on from an arrangement only while `go` holds. -/
inductive Play (R : Rules P A) (M : P → Prop) (go : (P → A → Int) → Prop) : (P → A → Int) → Prop
  | start : Play R M go home
  | step {g h} : Play R M go g → go g → Step M g h → Legal R h → Play R M go h

/-- The parts from `lo` to `hi - 1`. -/
def From (n lo hi : Nat) : Fin n → Prop := fun p => lo ≤ p.val ∧ p.val < hi

/-- The two sides of a cut are less than `L` cells apart along every axis. -/
def Close (n L lo mid hi : Nat) (g : Fin n → Axis → Int) : Prop :=
  ∀ p q : Fin n, lo ≤ p.val → p.val < mid → mid ≤ q.val → q.val < hi →
    ∀ b, -(L : Int) < g q b - g p b ∧ g q b - g p b < L

/-- The upper side of a cut has moved ahead by `t` cells as one body, and the lower side is one body
too. The place of the lower side is `c`. -/
def Slid (n : Nat) (a : Bool) (lo mid hi : Nat) (t : Int) (c : Axis → Int)
    (g : Fin n → Axis → Int) : Prop :=
  ∀ p : Fin n, lo ≤ p.val → p.val < hi → g p = fun b => c b + if mid ≤ p.val then ahead a t b else 0

/-- Ahead along both axes at once is only possible for zero. -/
theorem ahead_both {a : Bool} {s t : Int} {d : Axis → Int} (h : d = ahead a s)
    (h' : ∀ b, d b = ahead (!a) t b) : ∀ b, d b = 0 := by
  subst h
  have hx := h' .x
  have hy := h' .y
  intro b
  cases a <;> cases b <;> simp [ahead, cell] at hx hy ⊢ <;> omega

/-- The parts on one side stay one body. -/
theorem side_still {n L : Nat} {c : Nat → Nat → Bool} {M : Fin n → Prop} {g h : Fin n → Axis → Int}
    (s : Step M g h) (ok : Legal (solids (only M (rods n L c))) h) (pos : 0 < L) {a : Bool}
    {lo hi : Nat} (bound : hi ≤ n) (left : ∀ p : Fin n, lo ≤ p.val → p.val < hi → M p)
    (side : Side c (!a) lo hi)
    (rest : ∀ p q : Fin n, lo ≤ p.val → p.val < hi → lo ≤ q.val → q.val < hi → g p = g q)
    (line : ∀ p q : Fin n, lo ≤ p.val → p.val < hi → lo ≤ q.val → q.val < hi →
      ∃ t, ∀ b, h q b - h p b = ahead a t b) :
    ∀ p q : Fin n, lo ≤ p.val → p.val < hi → lo ≤ q.val → q.val < hi → h p = h q := by
  rcases side with e | ⟨m, h1, h2, across⟩
  · intro p q _ _ _ _
    have : p = q := Fin.ext (by omega)
    rw [this]
  · have cross : ∀ p q : Fin n, lo ≤ p.val → p.val < m → m ≤ q.val → q.val < hi → h p = h q := by
      intro p q p1 p2 q1 q2
      have free := legal_pairs.1 ok p q (by omega) (left p p1 (by omega)) (left q (by omega) q2)
      have off := step_pair s p q
      have zero : (fun b => g q b - g p b) = ahead (!a) 0 := by
        rw [ahead_zero, rest p q p1 (by omega) (by omega) q2]
        funext b
        omega
      rw [zero] at off
      obtain ⟨t, _, e⟩ := hold (by omega) q.isLt (across p q p1 p2 q1 q2) (Int.le_refl 0)
        (by omega) off free
      obtain ⟨t', e'⟩ := line p q p1 (by omega) (by omega) q2
      have both := ahead_both e (t := t') fun b => by
        rw [Bool.not_not]
        exact e' b
      funext b
      have := both b
      omega
    intro p q p1 p2 q1 q2
    have mn : m < n := by omega
    have ln : lo < n := by omega
    by_cases hp : p.val < m <;> by_cases hq : q.val < m
    · exact (cross p ⟨m, mn⟩ p1 hp (Nat.le_refl _) h2).trans
        (cross q ⟨m, mn⟩ q1 hq (Nat.le_refl _) h2).symm
    · exact cross p q p1 hp (by omega) q2
    · exact (cross q p q1 hq (by omega) p2).symm
    · exact (cross ⟨lo, ln⟩ p (Nat.le_refl _) h1 (by omega) p2).symm.trans
        (cross ⟨lo, ln⟩ q (Nat.le_refl _) h1 (by omega) q2)

/-- **Every plan can be forced.** Take any plan for `n` parts and any length `L`. There are `n`
connected solids, without a frame, for which this plan is the only one. They come completely apart. At
every cut of the plan let only the parts of this cut be left. Then the two sides can be slid apart by any distance. And as long
as they are less than `L` cells apart, nothing else can happen: every step moves one whole side
against the other whole side, along the axis of the cut. -/
theorem every_plan (T : Plan) (L : Nat) :
    ∃ shape : Fin T.size → (Axis → Int) → Prop, (∀ p, OnePiece (shape p)) ∧
      (∀ p c, shape p c → (-(4 * T.size + L : Int) ≤ c .x ∧ c .x ≤ 4 * T.size + L) ∧
        (-(4 * T.size + L : Int) ≤ c .y ∧ c .y ≤ 4 * T.size + L) ∧
        0 ≤ c .z ∧ c .z ≤ 6 * (T.size * T.size : Nat) + 5) ∧
      Legal (solids shape) home ∧
      (∀ D : Nat, ∃ k g, Walk (solids shape) (Step fun _ => True) home k g ∧
        ∀ p q, p ≠ q → Far D fun b => g q b - g p b) ∧
      ∀ a lo mid hi, T.Cut true 0 a lo mid hi →
        (∀ t : Nat, ∃ g, Slid T.size a lo mid hi t (fun _ => 0) g ∧
          Walk (solids (only (From T.size lo hi) shape)) (Step (From T.size lo hi)) home t g) ∧
        ∀ h, Play (solids (only (From T.size lo hi) shape)) (From T.size lo hi)
          (Close T.size L lo mid hi) h → ∃ t c, 0 ≤ t ∧ Slid T.size a lo mid hi t c h := by
  have whole : only (fun _ => True) (rods T.size L (T.colour true 0)) =
      rods T.size L (T.colour true 0) := by
    funext p c
    simp [only]
  refine ⟨rods T.size L (T.colour true 0), fun p => part_piece p.isLt,
    fun p c h => part_box p.isLt h, ?_, ?_, ?_⟩
  · have ok := home_legal T.size L (T.colour true 0) fun _ => True
    rwa [whole] at ok
  · intro D
    obtain ⟨k, g, w, far⟩ := tree_apart (n := T.size) (L := L) (c := T.colour true 0)
      (M := fun _ => True) (T.tree true 0) (T.tree_good _ true 0 fun _ _ _ _ _ => rfl)
      (fun q => by
        rw [Plan.tree_has]
        exact ⟨fun h => ⟨by omega, trivial⟩, fun ⟨h, _⟩ => by omega⟩) D
    rw [whole] at w
    exact ⟨k, g, w, fun p q ne => far p q trivial trivial ne⟩
  · intro a lo mid hi cut
    obtain ⟨_, h1, h2, h3, across, low, high⟩ := cut.facts
    rw [Nat.zero_add] at h3
    constructor
    · let pos : Int → Fin T.size → Axis → Int := fun t p b =>
        if mid ≤ p.val ∧ p.val < hi then ahead a t b else 0
      have up : ∀ t p, mid ≤ p.val ∧ p.val < hi → pos t p = ahead a t := fun t p h =>
        funext fun b => if_pos h
      have down : ∀ t p, ¬ (mid ≤ p.val ∧ p.val < hi) → pos t p = fun _ => 0 := fun t p h =>
        funext fun b => if_neg h
      have fine : ∀ t : Int, 0 ≤ t →
          Legal (solids (only (From T.size lo hi) (rods T.size L (T.colour true 0)))) (pos t) := by
        intro t ht
        refine legal_pairs.2 fun p q pq mp mq => ?_
        have h0 := clear (L := L) pq q.isLt (c := T.colour true 0) rfl (Int.le_refl 0)
        rw [ahead_zero] at h0
        by_cases hp : mid ≤ p.val
        · have e : (fun b => pos t q b - pos t p b) = fun _ => 0 := by
            funext b
            rw [up t p ⟨hp, mp.2⟩, up t q ⟨by omega, mq.2⟩, Int.sub_self]
          rw [e]
          exact h0
        · by_cases hq : mid ≤ q.val
          · have e : (fun b => pos t q b - pos t p b) = ahead a t := by
              funext b
              rw [down t p fun h => hp h.1, up t q ⟨hq, mq.2⟩, Int.sub_zero]
            rw [e]
            exact clear pq q.isLt (across p q mp.1 (by omega) hq mq.2) ht
          · have e : (fun b => pos t q b - pos t p b) = fun _ => 0 := by
              funext b
              rw [down t p fun h => hp h.1, down t q fun h => hq h.1, Int.sub_self]
            rw [e]
            exact h0
      have start : pos 0 = home := by
        funext p b
        show ite _ _ _ = (0 : Int)
        rw [ahead_zero]
        split <;> rfl
      intro t
      refine ⟨pos t, fun p _ p2 => ?_, ?_⟩
      · funext b
        show ite _ _ _ = 0 + ite _ _ _
        rw [Int.zero_add]
        by_cases c : mid ≤ p.val
        · rw [if_pos c, if_pos ⟨c, p2⟩]
        · rw [if_neg c, if_neg fun h => c h.1]
      · induction t with
        | zero =>
          have := fine 0 (Int.le_refl 0)
          show Walk _ _ home 0 (pos 0)
          rw [start] at this ⊢
          exact .stay this
        | succ t ih =>
          refine .step ih ?_ (fine _ (by omega))
          have grow : ∀ b, ahead a ((t + 1 : Nat) : Int) b = ahead a t b +
              if b = (if a then Axis.x else Axis.y) then (if a then 1 else -1) else 0 := by
            intro b
            cases a <;> cases b <;> simp [ahead, cell] <;> omega
          refine ⟨fun p => mid ≤ p.val ∧ p.val < hi, if a then .x else .y, if a then 1 else -1,
            by cases a <;> simp, ⟨⟨mid, by omega⟩, Nat.le_refl _, h2⟩, fun p h => ⟨by omega, h.2⟩,
            fun p h => ?_, fun p b h => ?_⟩
          · show ite _ _ _ = ite _ _ _ + _
            rw [if_pos h, if_pos h, grow, if_pos rfl]
          · show ite _ _ _ = ite _ _ _
            by_cases c : mid ≤ p.val ∧ p.val < hi
            · rw [if_pos c, if_pos c, grow, if_neg (h c), Int.add_zero]
            · rw [if_neg c, if_neg c]
    · intro h play
      induction play with
      | start =>
        refine ⟨0, fun _ => 0, Int.le_refl 0, fun p _ _ => ?_⟩
        funext b
        rw [ahead_zero]
        show (0 : Int) = 0 + ite _ _ _
        split <;> rfl
      | @step g h _ close s ok ih =>
        obtain ⟨t, c, ht, slid⟩ := ih
        have ln : lo < T.size := by omega
        have mn : mid < T.size := by omega
        have gap : ∀ p q : Fin T.size, lo ≤ p.val → p.val < mid → mid ≤ q.val → q.val < hi →
            (fun b => g q b - g p b) = ahead a t := by
          intro p q p1 p2 q1 q2
          funext b
          rw [slid p p1 (by omega), slid q (by omega) q2]
          simp only [if_pos q1, if_neg (show ¬ mid ≤ p.val by omega)]
          omega
        have near : t < L := by
          have i := close ⟨lo, ln⟩ ⟨mid, mn⟩ (Nat.le_refl _) h1 (Nat.le_refl _) h2
          have j := gap ⟨lo, ln⟩ ⟨mid, mn⟩ (Nat.le_refl _) h1 (Nat.le_refl _) h2
          cases a
          · have := (i .y).1
            have j : _ = -t := congrFun j .y
            omega
          · have := (i .x).2
            have j : _ = t := congrFun j .x
            omega
        have between : ∀ p q : Fin T.size, lo ≤ p.val → p.val < mid → mid ≤ q.val → q.val < hi →
            ∃ t', 0 ≤ t' ∧ (fun b => h q b - h p b) = ahead a t' := by
          intro p q p1 p2 q1 q2
          have off := step_pair s p q
          rw [gap p q p1 p2 q1 q2] at off
          exact hold (by omega) q.isLt (across p q p1 p2 q1 q2) ht near off
            (legal_pairs.1 ok p q (by omega) ⟨p1, by omega⟩ ⟨by omega, q2⟩)
        have diff : ∀ {u v w : Axis → Int} {t1 t2 : Int}, (fun b => w b - u b) = ahead a t1 →
            (fun b => w b - v b) = ahead a t2 → ∀ b, v b - u b = ahead a (t1 - t2) b := by
          intro u v w t1 t2 e1 e2 b
          have e1 := congrFun e1 b
          have e2 := congrFun e2 b
          cases a <;> cases b <;> simp [ahead, cell] at e1 e2 ⊢ <;> omega
        have diff' : ∀ {u v w : Axis → Int} {t1 t2 : Int}, (fun b => u b - w b) = ahead a t1 →
            (fun b => v b - w b) = ahead a t2 → ∀ b, v b - u b = ahead a (t2 - t1) b := by
          intro u v w t1 t2 e1 e2 b
          have e1 := congrFun e1 b
          have e2 := congrFun e2 b
          cases a <;> cases b <;> simp [ahead, cell] at e1 e2 ⊢ <;> omega
        have lower := side_still s ok (by omega) (by omega)
          (fun p h h' => ⟨h, by omega⟩) low (fun p q p1 p2 q1 q2 => by
            rw [slid p p1 (by omega), slid q q1 (by omega)]
            simp only [if_neg (show ¬ mid ≤ p.val by omega), if_neg (show ¬ mid ≤ q.val by omega)])
          fun p q p1 p2 q1 q2 => by
            obtain ⟨t1, _, e1⟩ := between p ⟨mid, mn⟩ p1 p2 (Nat.le_refl _) h2
            obtain ⟨t2, _, e2⟩ := between q ⟨mid, mn⟩ q1 q2 (Nat.le_refl _) h2
            exact ⟨_, diff e1 e2⟩
        have upper := side_still s ok (by omega) (by omega)
          (fun p h h' => ⟨by omega, h'⟩) high (fun p q p1 p2 q1 q2 => by
            rw [slid p (by omega) p2, slid q (by omega) q2]
            simp only [if_pos p1, if_pos q1])
          fun p q p1 p2 q1 q2 => by
            obtain ⟨t1, _, e1⟩ := between ⟨lo, ln⟩ p (Nat.le_refl _) h1 p1 p2
            obtain ⟨t2, _, e2⟩ := between ⟨lo, ln⟩ q (Nat.le_refl _) h1 q1 q2
            exact ⟨_, diff' e1 e2⟩
        obtain ⟨t', ht', e⟩ := between ⟨lo, ln⟩ ⟨mid, mn⟩ (Nat.le_refl _) h1 (Nat.le_refl _) h2
        refine ⟨t', h ⟨lo, ln⟩, ht', fun p p1 p2 => ?_⟩
        funext b
        have e := congrFun e b
        by_cases hp : mid ≤ p.val
        · rw [if_pos hp, upper p ⟨mid, mn⟩ hp p2 (Nat.le_refl _) h2]
          omega
        · rw [if_neg hp, lower p ⟨lo, ln⟩ p1 (by omega) (Nat.le_refl _) h1]
          omega

/-- The plan that halves every clump, for `2 ^ k` parts. -/
def halving : Nat → Plan
  | 0 => .part
  | k + 1 => .cut (halving k) (halving k)

theorem halving_size : ∀ k, (halving k).size = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show (halving k).size + (halving k).size = _
    rw [halving_size k, Nat.pow_succ]
    omega

/-- Every cut of this plan has equally many parts on both sides. -/
theorem halving_cuts : ∀ {k : Nat} {a : Bool} {o : Nat} {a' : Bool} {lo mid hi : Nat},
    (halving k).Cut a o a' lo mid hi → mid - lo = hi - mid := by
  intro k
  induction k with
  | zero => exact fun h => nomatch h
  | succ k ih =>
    intro a o a' lo mid hi h
    cases h with
    | top => omega
    | left h => exact ih h
    | right h => exact ih h

end ForcedPlans
