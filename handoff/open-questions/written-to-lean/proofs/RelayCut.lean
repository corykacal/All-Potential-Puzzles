-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import BranchedTracks
/-!
**A long bar can be cut into short bars that take turns.**

A machine is a family of straight bars with rules between pairs, as in PairGates.lean. Cut the
track of one bar `x` into pieces and replace `x` by one new bar for each piece. A new bar has the
places of its piece with the old rules, a waiting place in front of them unless it is the first,
and a done place behind them unless it is the last. At these extra places it touches no old bar.
`Cut.Turns` lists the rules between two new bars.

* `relay_subdivides`: for every machine, every bar and every cut, the legal poses and the filled
  cubes of every dimension of the new machine are those of the old machine in which `x` can also
  stop halfway on each step across a cut. Halfway it has the rules of both ends.
* `box_halved`: these half steps only divide the cubes of the old machine. A cube is filled
  exactly when the old cube in which it lies is filled.
* `stops_count`: a cut into `k` pieces adds `k - 1` stops, one on each step across a cut.
* `relay_same`: the new machine stands in for the old one in the sense of `Tracks.Same`. Both show
  the same legal poses. Silent steps join all poses that show the same. Every play shows a play,
  and every play can be played between any two poses over its ends. Two plays are of the same kind
  exactly when the plays that they show are.
* `on_duty`: the place shown is the place of the first new bar that is not done.
* `neighbors_enough`: if every piece between the first and the last has two places or more, then
  new bars that are not neighbors need no rule.
* `three_places`: every machine with finitely many bars has a stand-in in which no bar has more
  than three places. A bar with the top place `t` becomes `t - 1` bars, or one bar if `t ≤ 2`.
* `graphs_three_places`: the same for parts that move on finite graphs, with conditions on single
  parts and on pairs of parts. It takes two bars for every vertex and every edge, and two bars for
  every vertex if the graph has no triangle.

`Same` leaves out the steps that change nothing in the old machine. So it does not count the second
half of a step across a cut. `relay_subdivides` counts it. `Box` describes filled cubes by their
corners. The topological space made of these cubes is not defined here, and the step from the
cubes to this space stays on paper. Silent moves are free, and nothing is said about solid bars.
The other theorems of the note are not treated. See research/bars/relay_bars.md.
-/

namespace RelayCut

open PairGates (Slide put put_same put_other)
open Tracks (Table Tight Same Over Cross Ladder Simple Walk Deform Listing total)

section Definitions

variable {I : Type}

/-! ### The machine after a cut -/

/-- A track with the places 0 to `n` is cut into pieces, numbered from 0. Piece `j` begins at the
place `first j` and ends just before `first (j+1)`. No piece is empty. -/
structure Cut (n : Nat) where
  pieces : Nat
  first : Nat → Nat
  zero : first 0 = 0
  last : first pieces = n + 1
  up : ∀ j, j < pieces → first j < first (j + 1)

namespace Cut

variable {n : Nat} (c : Cut n)

/-- Every new bar has a waiting place in front, except the first one. -/
def front (j : Nat) : Nat := if j = 0 then 0 else 1

/-- The top place of the new bar `j`. It has a done place at the end unless it is the last one. -/
def top (j : Nat) : Nat :=
  front j + (c.first (j + 1) - c.first j - 1) + if j + 1 = c.pieces then 0 else 1

/-- The new bar `j` at `a` is at its waiting place. -/
def Waits (j a : Nat) : Prop := j ≠ 0 ∧ a = 0

/-- The new bar `j` at `a` is at its done place. -/
def Done (j a : Nat) : Prop :=
  j + 1 ≠ c.pieces ∧ a = front j + (c.first (j + 1) - c.first j)

/-- The new bar `j` at `a` is at its own place `v`, numbered as on the old bar. -/
def At (j a v : Nat) : Prop := c.first j ≤ v ∧ v < c.first (j + 1) ∧ a = front j + (v - c.first j)

/-- The rules between two new bars `j < l`. If they are not neighbors then `j` is done or `l`
waits. If they are neighbors then `j` is done and `l` does not wait, or `j` is not done and `l`
waits, or `j` is at its last own place and `l` at its first. -/
def Turns (j l a b : Nat) : Prop :=
  (j + 1 < l → c.Done j a ∨ Waits l b) ∧
  (l = j + 1 → (c.Done j a ∧ ¬ Waits l b) ∨ (¬ c.Done j a ∧ Waits l b) ∨
    (c.At j a (c.first l - 1) ∧ c.At l b (c.first l)))

end Cut

/-- Bar `x` leaves and the new bars come, one for each piece of its track. At an own place a new
bar has the old rules. At the waiting place and at the done place it touches no old bar. -/
def relay (M : PairGates.Machine I) (x : I) (c : Cut (M.top x)) :
    PairGates.Machine ({ i // i ≠ x } ⊕ Fin c.pieces) where
  top
    | .inl i => M.top i.1
    | .inr j => c.top j.1
  ok
    | .inl i, .inl i' => M.ok i.1 i'.1
    | .inr j, .inl i => fun a b => ∀ v, c.At j.1 a v → M.ok x i.1 v b
    | .inl i, .inr j => fun b a => ∀ v, c.At j.1 a v → M.ok i.1 x b v
    | .inr j, .inr l => fun a b => j.1 < l.1 → c.Turns j.1 l.1 a b

/-! ### Poses, steps and squares of a machine of bars -/

/-- The legal poses of a machine of bars. A step moves one bar by one place. A square consists of
steps of two different bars in the two orders. -/
def table (M : PairGates.Machine I) : Tracks.Table (I → Nat) where
  ok := M.Legal
  step p q := ∃ i, Slide i p q
  square p q r s := ∃ i j, i ≠ j ∧ Slide i p q ∧ Slide j q r ∧ Slide j p s ∧ Slide i s r
  sym := fun ⟨i, h⟩ => ⟨i, h.back⟩
  irr := fun ⟨_, h⟩ => by have := h.one; omega
  sides := fun ⟨i, j, _, a, b, c, d⟩ => ⟨⟨i, a⟩, ⟨j, b⟩, ⟨j, c⟩, ⟨i, d⟩⟩

/-! ### The old machine with half steps -/

/-- Walk along a track from place 0 and stop halfway on every step that ends at a place `v` with
`cut v`. `mark cut t` is the position after `t` stops: `(v, false)` is the place `v` and
`(v, true)` is halfway between `v` and `v+1`. -/
def mark (cut : Nat → Bool) : Nat → Nat × Bool
  | 0 => (0, false)
  | t + 1 => match mark cut t with
    | (v, true) => (v + 1, false)
    | (v, false) => if cut (v + 1) then (v, true) else (v + 1, false)

/-- The last place at or before the stop `t`. -/
def low (cut : Nat → Bool) (t : Nat) : Nat := (mark cut t).1

/-- The first place at or after the stop `t`. -/
def high (cut : Nat → Bool) (t : Nat) : Nat := (mark cut t).1 + if (mark cut t).2 then 1 else 0

/-- The number of the stop at the place `v`. -/
def stand (cut : Nat → Bool) : Nat → Nat
  | 0 => 0
  | v + 1 => stand cut v + if cut (v + 1) then 2 else 1

/-- The machine `M` in which the bar `x` can also stand halfway on the steps in `cut`. Halfway it
has the rules of both ends. -/
def halved [DecidableEq I] (M : PairGates.Machine I) (x : I) (cut : Nat → Bool) :
    PairGates.Machine I where
  top i := if i = x then stand cut (M.top x) else M.top i
  ok i j a b := ∀ v w, (if i = x then v = low cut a ∨ v = high cut a else v = a) →
    (if j = x then w = low cut b ∨ w = high cut b else w = b) → M.ok i j v w

/-- The steps across the cuts, each named by the place where it ends. -/
def Cut.ends {n : Nat} (c : Cut n) (v : Nat) : Bool :=
  (List.range c.pieces).any fun j => decide (j ≠ 0 ∧ c.first j = v)

/-- A filled cube of a machine. Some bars move from `p` to `q` by one place each, and every pose
in which each bar is at one of its two ends is legal. -/
structure Box (M : PairGates.Machine I) (p q : I → Nat) : Prop where
  step : ∀ i, q i = p i ∨ q i = p i + 1
  corners : ∀ r : I → Nat, (∀ i, r i = p i ∨ r i = q i) → M.Legal r

/-- `f 0 + f 1 + ... + f (n-1)`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

section Maps

variable {x : I} {n : Nat} (c : Cut n)

/-- The stop of the old bar: the number of steps that the new bars have made together. -/
def stop (p : { i // i ≠ x } ⊕ Fin c.pieces → Nat) : Nat :=
  sum (fun j => if h : j < c.pieces then p (.inr ⟨j, h⟩) else 0) c.pieces

/-- The pose of the machine with half steps that belongs to a pose of the new machine. -/
def merge [DecidableEq I] (p : { i // i ≠ x } ⊕ Fin c.pieces → Nat) : I → Nat :=
  fun i => if h : i = x then stop c p else p (.inl ⟨i, h⟩)

/-- The pose of the old machine that a pose of the new machine shows. While two new bars change
over, the old bar counts as not yet moved. -/
def shows [DecidableEq I] (p : { i // i ≠ x } ⊕ Fin c.pieces → Nat) : I → Nat :=
  fun i => if h : i = x then low c.ends (stop c p) else p (.inl ⟨i, h⟩)

/-- The place of the new bar `j` when the old bar is at the stop `t`. -/
def spot (t j : Nat) : Nat :=
  if high c.ends t < c.first j then 0 else
    Cut.front j + (min (low c.ends t) (c.first (j + 1)) - c.first j)

/-- The pose of the new machine that belongs to a pose of the machine with half steps. -/
def spread (y : I → Nat) : { i // i ≠ x } ⊕ Fin c.pieces → Nat
  | .inl i => y i.1
  | .inr j => spot c (y x) j.1

end Maps

end Definitions

/-! ### Stops on a track with half steps -/

section Stops

variable {cut : Nat → Bool}

/-- From one stop to the next: over a whole step, into the middle of a step, or out of it. -/
theorem next (t : Nat) :
    (low cut (t+1) = low cut t + 1 ∧ high cut t = low cut t ∧ high cut (t+1) = low cut t + 1 ∧
      cut (low cut t + 1) = false) ∨
    (low cut (t+1) = low cut t ∧ high cut t = low cut t ∧ high cut (t+1) = low cut t + 1 ∧
      cut (low cut t + 1) = true) ∨
    (low cut (t+1) = low cut t + 1 ∧ high cut t = low cut t + 1 ∧
      high cut (t+1) = low cut t + 1) := by
  unfold low high
  rw [mark]
  cases h : mark cut t with
  | mk v b =>
    cases b
    · by_cases k : cut (v+1) = true
      · simp [k]
      · simp [Bool.eq_false_iff.2 k]
    · simp

theorem low_high (t : Nat) : high cut t = low cut t ∨ high cut t = low cut t + 1 := by
  have := next (cut := cut) t
  omega

theorem low_zero : low cut 0 = 0 ∧ high cut 0 = 0 := ⟨rfl, rfl⟩

theorem low_mono {s t : Nat} (h : s ≤ t) : low cut s ≤ low cut t ∧ high cut s ≤ high cut t := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @step m _ ih => have := next (cut := cut) m; simp only [Nat.succ_eq_add_one]; omega

theorem both_lt {s t : Nat} (h : s < t) : low cut s + high cut s < low cut t + high cut t := by
  have := next (cut := cut) s
  have := low_mono (cut := cut) (show s + 1 ≤ t from h)
  omega

theorem stop_eq {s t : Nat} (a : low cut s = low cut t) (b : high cut s = high cut t) : s = t := by
  rcases Nat.lt_trichotomy s t with h | h | h
  · have := both_lt (cut := cut) h; omega
  · exact h
  · have := both_lt (cut := cut) h; omega

theorem mark_stand (v : Nat) : mark cut (stand cut v) = (v, false) ∧
    (cut (v+1) = true → mark cut (stand cut v + 1) = (v, true)) := by
  have half : ∀ v, mark cut (stand cut v) = (v, false) → cut (v+1) = true →
      mark cut (stand cut v + 1) = (v, true) := by
    intro v h k
    rw [mark, h]
    simp [k]
  have all : ∀ v, mark cut (stand cut v) = (v, false) := by
    intro v
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [stand]
      by_cases k : cut (v+1) = true
      · rw [if_pos k]
        show mark cut (stand cut v + 1 + 1) = _
        rw [mark, half v ih k]
      · rw [if_neg k]
        show mark cut (stand cut v + 1) = _
        rw [mark, ih]
        simp [Bool.eq_false_iff.2 k]
  exact ⟨all v, half v (all v)⟩

theorem low_stand (v : Nat) : low cut (stand cut v) = v ∧ high cut (stand cut v) = v := by
  unfold low high
  rw [(mark_stand v).1]
  exact ⟨rfl, rfl⟩

theorem low_half {v : Nat} (h : cut (v+1) = true) :
    low cut (stand cut v + 1) = v ∧ high cut (stand cut v + 1) = v + 1 := by
  unfold low high
  rw [(mark_stand v).2 h]
  exact ⟨rfl, rfl⟩

/-- The middle of a step is a stop only on the steps in `cut`. -/
theorem half_cut {t : Nat} (h : high cut t = low cut t + 1) : cut (low cut t + 1) = true := by
  cases t with
  | zero => have := low_zero (cut := cut); omega
  | succ t =>
    rcases next (cut := cut) t with k | k | k
    · omega
    · rw [k.1]; exact k.2.2.2
    · omega

theorem low_cases {t v : Nat} (h : low cut t = v) :
    (t = stand cut v ∧ high cut t = v) ∨
      (t = stand cut v + 1 ∧ high cut t = v + 1 ∧ cut (v+1) = true) := by
  subst h
  rcases low_high (cut := cut) t with h | h
  · refine .inl ⟨stop_eq (cut := cut) ?_ ?_, h⟩
    · rw [(low_stand _).1]
    · rw [(low_stand _).2, h]
  · have k := half_cut h
    refine .inr ⟨stop_eq (cut := cut) ?_ ?_, h, k⟩
    · rw [(low_half k).1]
    · rw [(low_half k).2, h]

theorem stand_le {t L : Nat} : t ≤ stand cut L ↔ high cut t ≤ L := by
  constructor
  · intro h
    have := low_mono (cut := cut) h
    rw [(low_stand L).2] at this
    exact this.2
  · intro h
    apply Classical.byContradiction
    intro k
    have a := low_mono (cut := cut) (show stand cut L + 1 ≤ t by omega)
    have b := next (cut := cut) (stand cut L)
    have c := low_stand (cut := cut) L
    omega

/-- A step between two places is made from one stop only. -/
theorem crossing_stop (v : Nat) : ∃ t, low cut t = v ∧ low cut (t+1) = v + 1 ∧
    (high cut t = v ∨ high cut t = v + 1) ∧ high cut (t+1) = v + 1 := by
  by_cases k : cut (v+1) = true
  · refine ⟨stand cut v + 1, ?_⟩
    have a := low_half k
    have b := next (cut := cut) (stand cut v + 1)
    omega
  · refine ⟨stand cut v, ?_⟩
    have a := low_stand (cut := cut) v
    have b := next (cut := cut) (stand cut v)
    rw [a.1] at b
    simp only [Bool.eq_false_iff.2 k] at b
    simp at b
    omega

theorem crossing_unique {s t : Nat} (h : low cut (s+1) = low cut s + 1)
    (k : low cut (t+1) = low cut t + 1) (e : low cut s = low cut t) : s = t := by
  rcases Nat.lt_trichotomy s t with l | l | l
  · have := low_mono (cut := cut) (show s + 1 ≤ t from l); omega
  · exact l
  · have := low_mono (cut := cut) (show t + 1 ≤ s from l); omega

end Stops

/-! ### The places of the new bars -/

section Cuts

variable {n : Nat} {c : Cut n}

theorem Cut.mono (c : Cut n) {i j : Nat} (h : i < j) (k : j ≤ c.pieces) : c.first i < c.first j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := c.up j (by omega)
    by_cases e : i = j
    · rw [e]; exact this
    · have := ih (by omega) (by omega); omega

theorem Cut.mono_le (c : Cut n) {i j : Nat} (h : i ≤ j) (k : j ≤ c.pieces) :
    c.first i ≤ c.first j := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Nat.le_of_lt (c.mono h k)
  · rw [h]; exact Nat.le_refl _

theorem Cut.pos (c : Cut n) : 0 < c.pieces := by
  have a := c.zero
  have b := c.last
  apply Classical.byContradiction
  intro h
  rw [show c.pieces = 0 by omega] at b
  omega

theorem Cut.ends_iff {v : Nat} : c.ends v = true ↔ ∃ j, j < c.pieces ∧ j ≠ 0 ∧ c.first j = v := by
  unfold Cut.ends
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, h, k⟩
    have k := of_decide_eq_true k
    exact ⟨j, List.mem_range.1 h, k.1, k.2⟩
  · rintro ⟨j, h, k, e⟩
    exact ⟨j, List.mem_range.2 h, decide_eq_true ⟨k, e⟩⟩

/-- Every place belongs to a piece. -/
theorem Cut.piece (c : Cut n) {v : Nat} (h : v ≤ n) :
    ∃ j, j < c.pieces ∧ c.first j ≤ v ∧ v < c.first (j+1) := by
  have : ∀ k, k ≤ c.pieces → v < c.first k → ∃ j, j < k ∧ c.first j ≤ v ∧ v < c.first (j+1) := by
    intro k
    induction k with
    | zero => intro _ h; rw [c.zero] at h; omega
    | succ k ih =>
      intro hk h
      by_cases l : v < c.first k
      · obtain ⟨j, a, b⟩ := ih (by omega) l
        exact ⟨j, by omega, b⟩
      · exact ⟨k, by omega, by omega, h⟩
  exact this c.pieces (Nat.le_refl _) (by rw [c.last]; omega)

theorem front_cases (j : Nat) : (j = 0 ∧ Cut.front j = 0) ∨ (j ≠ 0 ∧ Cut.front j = 1) := by
  unfold Cut.front
  split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by assumption, rfl⟩

theorem top_cases (c : Cut n) {j : Nat} (h : j < c.pieces) :
    (j + 1 = c.pieces ∧ c.top j + 1 = Cut.front j + (c.first (j+1) - c.first j)) ∨
    (j + 1 ≠ c.pieces ∧ c.top j = Cut.front j + (c.first (j+1) - c.first j)) := by
  have := c.up j h
  unfold Cut.top
  split
  · exact .inl ⟨by assumption, by omega⟩
  · exact .inr ⟨by assumption, by omega⟩

/-- What a new bar does while the old one is at the stop `t`. -/
theorem spot_cases (c : Cut n) (t j : Nat) :
    (high c.ends t < c.first j ∧ spot c t j = 0) ∨
    (c.first j ≤ high c.ends t ∧
      spot c t j = Cut.front j + (min (low c.ends t) (c.first (j+1)) - c.first j)) := by
  unfold spot
  split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by omega, rfl⟩

/-- **One at a time.** From one stop to the next exactly one new bar moves, by one place. -/
theorem spot_next (c : Cut n) {t : Nat} (h : t + 1 ≤ stand c.ends n) : ∃ j, j < c.pieces ∧
    spot c (t+1) j = spot c t j + 1 ∧ ∀ l, l < c.pieces → l ≠ j → spot c (t+1) l = spot c t l := by
  have top := stand_le.1 h
  rcases next (cut := c.ends) t with k | k | k
  · -- a step inside a piece
    obtain ⟨j, hj, a, b⟩ := c.piece (v := low c.ends t) (by omega)
    have inside : low c.ends t + 1 ≠ c.first (j+1) ∨ j + 1 = c.pieces := by
      by_cases e : j + 1 = c.pieces
      · exact .inr e
      · refine .inl fun e' => ?_
        have : c.ends (low c.ends t + 1) = true := Cut.ends_iff.2 ⟨j+1, by omega, by omega, e'.symm⟩
        rw [k.2.2.2] at this
        cases this
    refine ⟨j, hj, ?_, ?_⟩
    · have s := spot_cases c t j
      have s' := spot_cases c (t+1) j
      omega
    · intro l hl ne
      have s := spot_cases c t l
      have s' := spot_cases c (t+1) l
      have u := c.up l hl
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · have := c.mono_le (show l + 1 ≤ j from lt) (by omega)
        omega
      · have := c.mono_le (show j + 1 ≤ l from lt) (by omega)
        rcases inside with e | e
        · omega
        · omega
  · -- the next bar comes in
    obtain ⟨j, hj, j0, e⟩ := Cut.ends_iff.1 k.2.2.2
    have f := front_cases j
    have u := c.up j hj
    refine ⟨j, hj, ?_, ?_⟩
    · have s := spot_cases c t j
      have s' := spot_cases c (t+1) j
      omega
    · intro l hl ne
      have s := spot_cases c t l
      have s' := spot_cases c (t+1) l
      have u := c.up l hl
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · have := c.mono (i := l) (j := j) lt (by omega)
        omega
      · have := c.mono (i := j) (j := l) lt (by omega)
        omega
  · -- the bar before it goes to done
    obtain ⟨j, hj, j0, e⟩ := Cut.ends_iff.1 (half_cut (by rw [k.2.1]))
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have u := c.up j (by omega)
    refine ⟨j, by omega, ?_, ?_⟩
    · have s := spot_cases c t j
      have s' := spot_cases c (t+1) j
      omega
    · intro l hl ne
      have s := spot_cases c t l
      have s' := spot_cases c (t+1) l
      have u' := c.up l hl
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · have := c.mono_le (show l + 1 ≤ j from lt) (by omega)
        omega
      · have := c.mono_le (show j + 1 ≤ l from lt) (by omega)
        omega

theorem sum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ j, j < n → f j = g j) : sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih fun j l => h j (by omega), h n (by omega)]

theorem sum_one {f g : Nat → Nat} {n j : Nat} (hj : j < n) (one : g j = f j + 1)
    (rest : ∀ l, l < n → l ≠ j → g l = f l) : sum g n = sum f n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum, sum]
    by_cases e : j = n
    · subst e
      rw [sum_congr (f := g) (g := f) fun l h => rest l (by omega) (by omega), one]
      omega
    · rw [ih (by omega) fun l h => rest l (by omega), rest n (by omega) (Ne.symm e)]
      omega

/-- The stop is the number of steps made by all new bars together. -/
theorem sum_spot (c : Cut n) {t : Nat} (h : t ≤ stand c.ends n) :
    sum (spot c t) c.pieces = t := by
  induction t with
  | zero =>
    have : ∀ k, k ≤ c.pieces → sum (spot c 0) k = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [sum, ih (by omega)]
        have s := spot_cases c 0 k
        have z := low_zero (cut := c.ends)
        have f := front_cases k
        by_cases e : k = 0
        · omega
        · have := c.mono (i := 0) (j := k) (by omega) (by omega)
          omega
    exact this _ (Nat.le_refl _)
  | succ t ih =>
    obtain ⟨j, hj, one, rest⟩ := spot_next c h
    rw [sum_one hj one rest, ih (by omega)]

end Cuts

section Shape

variable {n : Nat} {c : Cut n}

theorem done_iff (c : Cut n) {t j : Nat} (hj : j < c.pieces) :
    c.Done j (spot c t j) ↔ j + 1 ≠ c.pieces ∧ c.first (j+1) ≤ low c.ends t := by
  have s := spot_cases c t j
  have u := c.up j hj
  have f := front_cases j
  have l := low_high (cut := c.ends) t
  have z := c.zero
  unfold Cut.Done
  refine and_congr Iff.rfl ?_
  by_cases j0 : j = 0
  · subst j0; omega
  · omega

theorem waits_iff (c : Cut n) {t j : Nat} (hj : j ≠ 0) :
    Cut.Waits j (spot c t j) ↔ high c.ends t < c.first j := by
  have s := spot_cases c t j
  have f := front_cases j
  unfold Cut.Waits
  omega

/-- The bar on duty stands at the place of the old bar, and nobody else touches the old bars. -/
theorem at_iff (c : Cut n) {t j v : Nat} (hj : j < c.pieces) :
    c.At j (spot c t j) v ↔ c.first j ≤ v ∧ v < c.first (j+1) ∧
      (v = low c.ends t ∨ v = high c.ends t) := by
  have s := spot_cases c t j
  have u := c.up j hj
  have f := front_cases j
  have l := low_high (cut := c.ends) t
  have z := c.zero
  unfold Cut.At
  have j0 : j = 0 → c.first j = 0 := fun e => by rw [e]; exact z
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases s with ⟨a, b⟩ | ⟨a, b⟩
    · rcases f with f | f
      · have := j0 f.1; omega
      · omega
    · by_cases k : c.first (j+1) ≤ low c.ends t
      · rw [Nat.min_eq_right k] at b; omega
      · rw [Nat.min_eq_left (by omega)] at b
        by_cases k' : low c.ends t < c.first j
        · have : v = c.first j := by omega
          omega
        · have : v = low c.ends t := by omega
          exact .inl this
  · rintro ⟨h1, h2, h3⟩
    have edge : high c.ends t = low c.ends t + 1 → v = high c.ends t → v = c.first j := by
      intro a b
      obtain ⟨i, hi, _, e⟩ := Cut.ends_iff.1 (half_cut a)
      rcases Nat.lt_trichotomy i j with k | k | k
      · have := c.mono k (by omega); omega
      · rw [← k]; omega
      · have := c.mono_le (show j + 1 ≤ i from k) (by omega); omega
    refine ⟨h1, h2, ?_⟩
    rcases s with ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · rw [Nat.min_eq_left (by omega)] at b
      rcases h3 with h3 | h3
      · omega
      · rcases l with l | l
        · omega
        · have := edge l h3; omega

theorem turns_spot (c : Cut n) (t : Nat) {j l : Nat} (h : j < l) (hl : l < c.pieces) :
    c.Turns j l (spot c t j) (spot c t l) := by
  have lh := low_high (cut := c.ends) t
  have u := c.up j (by omega)
  have u' := c.up l hl
  unfold Cut.Turns
  rw [done_iff c (by omega), waits_iff c (by omega), at_iff c (by omega), at_iff c hl]
  constructor
  · intro k
    have := c.mono k (by omega)
    omega
  · rintro rfl
    omega

/-- The rules of turn leave only the stops of the old bar. -/
theorem spots_of_turns (c : Cut n) {p : Nat → Nat} (low : ∀ j, j < c.pieces → p j ≤ c.top j)
    (turns : ∀ j l, j < l → l < c.pieces → c.Turns j l (p j) (p l)) :
    ∃ t, t ≤ stand c.ends n ∧ ∀ j, j < c.pieces → p j = spot c t j := by
  have pos := c.pos
  -- the first new bar that is not done
  have duty : ∃ j, j < c.pieces ∧ ¬ c.Done j (p j) ∧ ∀ i, i < j → c.Done i (p i) := by
    have : ∀ k, k ≤ c.pieces → (∀ i, i < k → c.Done i (p i)) ∨
        ∃ j, j < k ∧ ¬ c.Done j (p j) ∧ ∀ i, i < j → c.Done i (p i) := by
      intro k
      induction k with
      | zero => intro _; exact .inl fun i h => absurd h (Nat.not_lt_zero _)
      | succ k ih =>
        intro hk
        rcases ih (by omega) with h | ⟨j, a, b⟩
        · by_cases d : c.Done k (p k)
          · refine .inl fun i hi => ?_
            by_cases e : i = k
            · rw [e]; exact d
            · exact h i (by omega)
          · exact .inr ⟨k, by omega, d, h⟩
        · exact .inr ⟨j, by omega, b⟩
    rcases this c.pieces (Nat.le_refl _) with h | h
    · exact absurd (by omega) (h (c.pieces - 1) (by omega)).1
    · exact h
  obtain ⟨j, hj, notDone, before⟩ := duty
  have u := c.up j hj
  have f := front_cases j
  have tp := top_cases c hj
  have lw := low j hj
  have last := c.last
  have here : j ≠ 0 → p j ≠ 0 := by
    intro j0 z
    have d := before (j-1) (by omega)
    have u := c.up (j-1) (by omega)
    have r := (turns (j-1) j (by omega) hj).2 (by omega)
    rcases r with r | r | r
    · exact r.2 ⟨j0, z⟩
    · exact r.1 d
    · have := d.2; have := r.1.2; omega
  -- its own place
  obtain ⟨v, hv1, hv2, hv⟩ : ∃ v, c.first j ≤ v ∧ v < c.first (j+1) ∧
      p j = Cut.front j + (v - c.first j) := by
    refine ⟨c.first j + (p j - Cut.front j), by omega, ?_, ?_⟩
    · by_cases e : j + 1 = c.pieces
      · omega
      · have : p j ≠ Cut.front j + (c.first (j+1) - c.first j) := fun z => notDone ⟨e, z⟩
        omega
    · omega
  have vn : v ≤ n := by
    have := c.mono_le (show j + 1 ≤ c.pieces from hj) (Nat.le_refl _)
    omega
  have far : ∀ l, j + 1 < l → l < c.pieces → p l = 0 := by
    intro l h hl
    exact (((turns j l (by omega) hl).1 h).resolve_left notDone).2
  have early : ∀ t i, c.first j ≤ RelayCut.low c.ends t → i < j → p i = spot c t i := by
    intro t i ht hi
    have d := before i hi
    have := c.mono_le (show i + 1 ≤ j from hi) (by omega)
    have u := c.up i (by omega)
    have s := spot_cases c t i
    have l := low_high (cut := c.ends) t
    have := d.2
    omega
  -- either the next bar waits or the two change over
  by_cases over : j + 1 < c.pieces ∧ p (j+1) ≠ 0
  · obtain ⟨h1, h2⟩ := over
    have r := (turns j (j+1) (by omega) h1).2 rfl
    rcases r with r | r | r
    · exact absurd r.1 notDone
    · exact absurd r.2.2 h2
    · obtain ⟨a, b⟩ := r
      have u' := c.up (j+1) h1
      have e : v + 1 = c.first (j+1) := by have := a.2.2; omega
      have k : c.ends (v+1) = true := Cut.ends_iff.2 ⟨j+1, h1, by omega, e.symm⟩
      have hl := low_half k
      have vn' : v + 1 ≤ n := by
        have := c.mono (show j + 1 < c.pieces from h1) (Nat.le_refl _)
        omega
      refine ⟨stand c.ends v + 1, stand_le.2 (by rw [hl.2]; exact vn'), fun i hi => ?_⟩
      have s := spot_cases c (stand c.ends v + 1) i
      have g := front_cases (j+1)
      rw [hl.1, hl.2] at s
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact early _ i (by rw [hl.1]; exact hv1) h
      · subst h; omega
      · by_cases h' : i = j + 1
        · subst h'
          have := b.2.2
          omega
        · have := c.mono (show j + 1 < i by omega) (by omega)
          rw [far i (by omega) hi]
          omega
  · have hl := low_stand (cut := c.ends) v
    refine ⟨stand c.ends v, stand_le.2 (by rw [hl.2]; exact vn), fun i hi => ?_⟩
    have s := spot_cases c (stand c.ends v) i
    rw [hl.1, hl.2] at s
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact early _ i (by rw [hl.1]; exact hv1) h
    · subst h; omega
    · have := c.mono_le (show j + 1 ≤ i by omega) (by omega)
      have : p i = 0 := by
        by_cases h' : i = j + 1
        · subst h'
          exact Classical.byContradiction fun z => over ⟨hi, z⟩
        · exact far i (by omega) hi
      omega

end Shape

/-! ### The new machine is the old one with half steps -/

section Exact

variable {I : Type} [DecidableEq I] {M : PairGates.Machine I} {x : I}

theorem put_id {p : I → Nat} {a : Nat} (h : p x = a) : put x a p = p := by
  rw [← h]; exact PairGates.put_self x p

/-- Halfway on a step the bar `x` has the rules of both ends. -/
theorem halved_legal {cut : Nat → Bool} {y : I → Nat} : (halved M x cut).Legal y ↔
    M.Legal (put x (low cut (y x)) y) ∧ M.Legal (put x (high cut (y x)) y) := by
  constructor
  · intro h
    have both : ∀ a, a = low cut (y x) ∨ a = high cut (y x) → M.Legal (put x a y) := by
      intro a ha
      constructor
      · intro i
        have l := h.low i
        by_cases e : i = x
        · subst e
          have l : y i ≤ stand cut (M.top i) := by
            have : (halved M i cut).top i = stand cut (M.top i) := if_pos rfl
            rwa [this] at l
          have := stand_le.1 l
          have := low_high (cut := cut) (y i)
          rw [put_same]; omega
        · rw [put_other e]
          have : (halved M x cut).top i = M.top i := if_neg e
          rwa [this] at l
      · intro i j ne
        refine h.fit i j ne _ _ ?_ ?_
        · split
          · next e => rw [e, put_same]; exact ha
          · next e => rw [put_other e]
        · split
          · next e => rw [e, put_same]; exact ha
          · next e => rw [put_other e]
    exact ⟨both _ (.inl rfl), both _ (.inr rfl)⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro i
      show y i ≤ if i = x then _ else _
      split
      · next e =>
        subst e
        have := h2.low i
        rw [put_same] at this
        exact stand_le.2 this
      · next e =>
        have := h1.low i
        rwa [put_other e] at this
    · intro i j ne v w hv hw
      have all : ∀ a, M.Legal (put x a y) → (i = x → v = a) → (j = x → w = a) → M.ok i j v w := by
        intro a h ha hb
        have := h.fit i j ne
        have ei : put x a y i = v := by
          by_cases e : i = x
          · rw [e, put_same, ha e]
          · rw [if_neg e] at hv; rw [put_other e, hv]
        have ej : put x a y j = w := by
          by_cases e : j = x
          · rw [e, put_same, hb e]
          · rw [if_neg e] at hw; rw [put_other e, hw]
        rwa [ei, ej] at this
      by_cases e : i = x
      · have e' : j ≠ x := fun z => ne (e.trans z.symm)
        rw [if_pos e] at hv
        rcases hv with hv | hv
        · exact all _ h1 (fun _ => by rw [hv, e]) fun z => absurd z e'
        · exact all _ h2 (fun _ => by rw [hv, e]) fun z => absurd z e'
      · by_cases e' : j = x
        · rw [if_pos e'] at hw
          rcases hw with hw | hw
          · exact all _ h1 (fun z => absurd z e) fun _ => by rw [hw, e']
          · exact all _ h2 (fun z => absurd z e) fun _ => by rw [hw, e']
        · exact all _ h1 (fun z => absurd z e) fun z => absurd z e'

variable {c : Cut (M.top x)}

/-- The new machine is legal at the image of a stop exactly when both ends of the stop are legal. -/
theorem spread_legal {y : I → Nat} (top : y x ≤ stand c.ends (M.top x)) :
    (relay M x c).Legal (spread c y) ↔ (halved M x c.ends).Legal y := by
  rw [halved_legal]
  have hn := stand_le.1 top
  have lh := low_high (cut := c.ends) (y x)
  constructor
  · intro h
    have one : ∀ a, a = low c.ends (y x) ∨ a = high c.ends (y x) → M.Legal (put x a y) := by
      intro a ha
      obtain ⟨j, hj, h1, h2⟩ := c.piece (v := a) (by omega)
      have at' : c.At j (spread (x := x) c y (.inr ⟨j, hj⟩)) a := (at_iff c hj).2 ⟨h1, h2, ha⟩
      constructor
      · intro i
        by_cases e : i = x
        · rw [e, put_same]; omega
        · rw [put_other e]; exact h.low (.inl ⟨i, e⟩)
      · intro i k ne
        by_cases e : i = x
        · subst e
          have e' : k ≠ i := Ne.symm ne
          rw [put_same, put_other e']
          exact h.fit (.inr ⟨j, hj⟩) (.inl ⟨k, e'⟩) (by simp) a at'
        · by_cases e' : k = x
          · subst e'
            rw [put_same, put_other e]
            exact h.fit (.inl ⟨i, e⟩) (.inr ⟨j, hj⟩) (by simp) a at'
          · rw [put_other e, put_other e']
            exact h.fit (.inl ⟨i, e⟩) (.inl ⟨k, e'⟩) fun z =>
              ne (congrArg Subtype.val (Sum.inl.inj z))
    exact ⟨one _ (.inl rfl), one _ (.inr rfl)⟩
  · rintro ⟨h1, h2⟩
    have old : ∀ v, v = low c.ends (y x) ∨ v = high c.ends (y x) → M.Legal (put x v y) := by
      rintro v (rfl | rfl)
      · exact h1
      · exact h2
    constructor
    · rintro (i | j)
      · have := h1.low i.1
        rwa [put_other i.2] at this
      · show spot c (y x) j.1 ≤ c.top j.1
        have tp := top_cases c j.2
        have s := spot_cases c (y x) j.1
        have u := c.up j.1 j.2
        have last := c.last
        rcases tp with ⟨e, tp⟩ | ⟨_, tp⟩
        · rw [e, last] at tp s
          rw [e, last] at u
          omega
        · omega
    · rintro (i | j) (k | l) ne
      · have := h1.fit i.1 k.1 fun e => ne (congrArg Sum.inl (Subtype.ext e))
        rwa [put_other i.2, put_other k.2] at this
      · intro v hv
        have := (old v ((at_iff c l.2).1 hv).2.2).fit i.1 x i.2
        rwa [put_same, put_other i.2] at this
      · intro v hv
        have := (old v ((at_iff c j.2).1 hv).2.2).fit x k.1 (Ne.symm k.2)
        rwa [put_same, put_other k.2] at this
      · exact fun h => turns_spot c _ h l.2

omit [DecidableEq I] in
theorem stop_spread {y : I → Nat} (top : y x ≤ stand c.ends (M.top x)) :
    stop (x := x) c (spread c y) = y x := by
  unfold stop
  rw [sum_congr (g := spot c (y x)) fun j h => by rw [dif_pos h]; rfl]
  exact sum_spot c top

/-- There and back. -/
theorem merge_spread {y : I → Nat} (top : y x ≤ stand c.ends (M.top x)) :
    merge (x := x) c (spread c y) = y := by
  funext i
  unfold merge
  by_cases e : i = x
  · subst e; rw [dif_pos rfl]; exact stop_spread top
  · rw [dif_neg e]; rfl

/-- Back and there. -/
theorem spread_merge {p : { i // i ≠ x } ⊕ Fin c.pieces → Nat} (h : (relay M x c).Legal p) :
    merge c p x ≤ stand c.ends (M.top x) ∧ spread c (merge c p) = p := by
  obtain ⟨t, ht, k⟩ := spots_of_turns c (p := fun j => if h : j < c.pieces then p (.inr ⟨j, h⟩) else 0)
    (fun j hj => by
      show (if h : j < c.pieces then p (.inr ⟨j, h⟩) else 0) ≤ _
      rw [dif_pos hj]; exact h.low (.inr ⟨j, hj⟩))
    (fun j l lt hl => by
      have hj : j < c.pieces := by omega
      show c.Turns j l (if h : j < c.pieces then p (.inr ⟨j, h⟩) else 0)
        (if h : l < c.pieces then p (.inr ⟨l, h⟩) else 0)
      rw [dif_pos hj, dif_pos hl]
      exact h.fit (.inr ⟨j, hj⟩) (.inr ⟨l, hl⟩)
        (fun e => by have := congrArg Fin.val (Sum.inr.inj e); simp at this; omega) lt)
  have e : merge c p x = t := by
    unfold merge stop
    rw [dif_pos rfl, sum_congr (g := spot c t) k]
    exact sum_spot c ht
  refine ⟨e ▸ ht, funext fun i => ?_⟩
  cases i with
  | inl i => show merge c p i.1 = _; unfold merge; rw [dif_neg i.2]
  | inr j =>
    show spot c (merge c p x) j.1 = _
    rw [e, ← k j.1 j.2]
    show (if h : j.1 < c.pieces then p (.inr ⟨j.1, h⟩) else 0) = _
    rw [dif_pos j.2]

theorem merge_legal {p : { i // i ≠ x } ⊕ Fin c.pieces → Nat} (h : (relay M x c).Legal p) :
    (halved M x c.ends).Legal (merge c p) := by
  obtain ⟨a, b⟩ := spread_merge h
  rw [← spread_legal a, b]
  exact h

theorem halved_top {y : I → Nat} {cut : Nat → Bool} (h : (halved M x cut).Legal y) :
    y x ≤ stand cut (M.top x) := by
  have := h.low x
  rwa [show (halved M x cut).top x = stand cut (M.top x) from if_pos rfl] at this

end Exact

section Exact

variable {I : Type} [DecidableEq I] {M : PairGates.Machine I} {x : I} {c : Cut (M.top x)}

/-- The old bar that a bar of the new machine belongs to. -/
def owner : { i // i ≠ x } ⊕ Fin c.pieces → I
  | .inl i => i.1
  | .inr _ => x

theorem merge_x (p : { i // i ≠ x } ⊕ Fin c.pieces → Nat) : merge c p x = stop c p := dif_pos rfl

theorem merge_other (p : { i // i ≠ x } ⊕ Fin c.pieces → Nat) {i : I} (h : i ≠ x) :
    merge c p i = p (.inl ⟨i, h⟩) := dif_neg h

theorem merge_inj {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat} (hp : (relay M x c).Legal p)
    (hq : (relay M x c).Legal q) (h : merge c p = merge c q) : p = q := by
  rw [← (spread_merge hp).2, h, (spread_merge hq).2]

omit [DecidableEq I] in
theorem stop_one {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat} {j : Fin c.pieces}
    (one : q (.inr j) = p (.inr j) + 1) (rest : ∀ l, l ≠ j → q (.inr l) = p (.inr l)) :
    stop c q = stop c p + 1 := by
  refine sum_one j.2 ?_ ?_
  · rw [dif_pos j.2, dif_pos j.2]; exact one
  · intro l hl ne
    rw [dif_pos hl, dif_pos hl]
    exact rest ⟨l, hl⟩ fun e => ne (congrArg Fin.val e)

omit [DecidableEq I] in
theorem stop_same {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat}
    (rest : ∀ l, q (.inr l) = p (.inr l)) : stop c q = stop c p :=
  sum_congr fun l hl => by rw [dif_pos hl, dif_pos hl]; exact rest _

theorem slide_merge {k} {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat} (h : Slide k p q) :
    Slide (owner k) (merge c p) (merge c q) := by
  rcases k with k | k
  · refine ⟨?_, fun i ne => ?_⟩
    · show merge c q k.1 = merge c p k.1 + 1 ∨ merge c p k.1 = merge c q k.1 + 1
      rw [merge_other _ k.2, merge_other _ k.2]; exact h.one
    · by_cases e : i = x
      · subst e
        rw [merge_x, merge_x]
        exact stop_same fun l => h.rest _ (by simp)
      · rw [merge_other _ e, merge_other _ e]
        exact h.rest _ fun z => ne (congrArg Subtype.val (Sum.inl.inj z))
  · refine ⟨?_, fun i ne => ?_⟩
    · show merge c q x = merge c p x + 1 ∨ merge c p x = merge c q x + 1
      rw [merge_x, merge_x]
      rcases h.one with e | e
      · exact .inl (stop_one e fun l ne => h.rest _ fun z => ne (Sum.inr.inj z))
      · exact .inr (stop_one e fun l ne => (h.rest _ fun z => ne (Sum.inr.inj z)).symm)
    · have e : i ≠ x := ne
      rw [merge_other _ e, merge_other _ e]
      exact h.rest _ (by simp)

theorem slide_up {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat} (hp : (relay M x c).Legal p)
    (hq : (relay M x c).Legal q) (one : merge c q x = merge c p x + 1)
    (rest : ∀ i, i ≠ x → merge c q i = merge c p i) : ∃ j, Slide (.inr j) p q ∧
      q (.inr j) = p (.inr j) + 1 := by
  obtain ⟨tq, eq⟩ := spread_merge hq
  obtain ⟨_, ep⟩ := spread_merge hp
  rw [one] at tq
  obtain ⟨j, hj, a, b⟩ := spot_next c tq
  have vp : ∀ l : Fin c.pieces, p (.inr l) = spot c (merge c p x) l.1 := fun l => by
    conv => lhs; rw [← ep]
    rfl
  have vq : ∀ l : Fin c.pieces, q (.inr l) = spot c (merge c p x + 1) l.1 := fun l => by
    conv => lhs; rw [← eq]
    show spot c (merge c q x) l.1 = _
    rw [one]
  have up : q (.inr ⟨j, hj⟩) = p (.inr ⟨j, hj⟩) + 1 := by rw [vp, vq]; exact a
  refine ⟨⟨j, hj⟩, ⟨.inl up, ?_⟩, up⟩
  rintro (i | l) ne
  · have := rest i.1 i.2
    rwa [merge_other _ i.2, merge_other _ i.2] at this
  · rw [vp, vq]
    exact b l.1 l.2 fun e => ne (congrArg Sum.inr (Fin.ext e))

theorem slide_split {i : I} {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat}
    (hp : (relay M x c).Legal p) (hq : (relay M x c).Legal q)
    (h : Slide i (merge c p) (merge c q)) : ∃ k, owner k = i ∧ Slide k p q := by
  by_cases e : i = x
  · subst e
    rcases h.one with o | o
    · obtain ⟨j, s, _⟩ := slide_up hp hq o h.rest
      exact ⟨.inr j, rfl, s⟩
    · obtain ⟨j, s, _⟩ := slide_up hq hp o fun k ne => (h.rest k ne).symm
      exact ⟨.inr j, rfl, s.back⟩
  · refine ⟨.inl ⟨i, e⟩, rfl, ?_, ?_⟩
    · have := h.one
      rwa [merge_other _ e, merge_other _ e] at this
    · rintro (k | l) ne
      · have := h.rest k.1 fun z => ne (congrArg Sum.inl (Subtype.ext z))
        rwa [merge_other _ k.2, merge_other _ k.2] at this
      · have t := h.rest x (Ne.symm e)
        rw [← (spread_merge hp).2, ← (spread_merge hq).2]
        show spot c (merge c q x) l.1 = spot c (merge c p x) l.1
        rw [t]

theorem square_merge {p q r s : { i // i ≠ x } ⊕ Fin c.pieces → Nat}
    (hp : (relay M x c).Legal p) (hq : (relay M x c).Legal q) (hr : (relay M x c).Legal r)
    (hs : (relay M x c).Legal s) : (table (relay M x c)).square p q r s ↔
    (table (halved M x c.ends)).square (merge c p) (merge c q) (merge c r) (merge c s) := by
  have moved : ∀ {J : Type} {k : J} {a b : J → Nat}, Slide k a b → a k ≠ b k := fun h e => by
    have := h.one; omega
  constructor
  · rintro ⟨i, j, ne, h1, h2, h3, h4⟩
    refine ⟨owner i, owner j, fun e => ?_, slide_merge h1, slide_merge h2, slide_merge h3,
      slide_merge h4⟩
    -- two new bars never move independently
    have ex : owner i = x := by
      rcases i with i | i
      · rcases j with j | j
        · exact absurd (congrArg Sum.inl (Subtype.ext e)) ne
        · exact e
      · rfl
    have m1 := slide_merge h1
    have m2 := slide_merge h2
    have m3 := slide_merge h3
    have m4 := slide_merge h4
    rw [← e] at m2 m3
    rw [ex] at m1 m2 m3 m4
    have qs : q ≠ s := fun z => by
      have a := moved h1
      rw [z, h3.rest i ne] at a
      exact a rfl
    have rp : r ≠ p := fun z => by
      have a := moved h1
      rw [← h2.rest i ne, z] at a
      exact a rfl
    have qs' : merge c q x ≠ merge c s x := fun z => qs <| merge_inj hq hs <| funext fun k => by
      by_cases e : k = x
      · rw [e, z]
      · rw [m1.rest k e, m3.rest k e]
    have rp' : merge c r x ≠ merge c p x := fun z => rp <| merge_inj hr hp <| funext fun k => by
      by_cases e : k = x
      · rw [e, z]
      · rw [m2.rest k e, m1.rest k e]
    have := m1.one
    have := m2.one
    have := m3.one
    have := m4.one
    omega
  · rintro ⟨i, j, ne, h1, h2, h3, h4⟩
    obtain ⟨k1, e1, s1⟩ := slide_split hp hq h1
    obtain ⟨k2, e2, s2⟩ := slide_split hq hr h2
    obtain ⟨k3, e3, s3⟩ := slide_split hp hs h3
    obtain ⟨k4, e4, s4⟩ := slide_split hs hr h4
    have n12 : k1 ≠ k2 := fun z => ne (by rw [← e1, ← e2, z])
    have n13 : k1 ≠ k3 := fun z => ne (by rw [← e1, ← e3, z])
    have n42 : k4 ≠ k2 := fun z => ne (by rw [← e4, ← e2, z])
    have e14 : k1 = k4 := Classical.byContradiction fun z => by
      have a := moved s1
      rw [← s2.rest k1 n12, s4.rest k1 z, s3.rest k1 n13] at a
      exact a rfl
    have e23 : k2 = k3 := Classical.byContradiction fun z => by
      have a := moved s2
      rw [s4.rest k2 (Ne.symm n42), s1.rest k2 (Ne.symm n12), s3.rest k2 z] at a
      exact a rfl
    subst e14; subst e23
    exact ⟨k1, k2, n12, s1, s2, s3, s4⟩

/-- A renaming of the legal poses that keeps steps and squares is tight. -/
theorem tight_of_iso {X Y : Type} {A : Table X} {B : Table Y} {f : X → Y} {g : Y → X}
    (gf : ∀ x, A.ok x → g (f x) = x) (fg : ∀ y, B.ok y → f (g y) = y)
    (okf : ∀ x, A.ok x → B.ok (f x)) (okg : ∀ y, B.ok y → A.ok (g y))
    (step : ∀ x y, A.ok x → A.ok y → (A.step x y ↔ B.step (f x) (f y)))
    (square : ∀ x y z u, A.ok x → A.ok y → A.ok z → A.ok u →
      (A.square x y z u ↔ B.square (f x) (f y) (f z) (f u))) : Tight A B f := by
  have over : ∀ {y}, B.ok y → Over A f y (g y) := fun o => ⟨okg _ o, fg _ o⟩
  have only : ∀ {y x}, Over A f y x → x = g y := fun h => by rw [← h.2, gf _ h.1]
  refine ⟨okf _, fun hx hy m => .inr ((step _ _ hx hy).1 m),
    fun h1 h2 h3 h4 q => .inr (.inr ((square _ _ _ _ h1 h2 h3 h4).1 q)),
    fun y o => .point (over o) fun x h => only h, ?_, ?_, ?_⟩
  · intro y y' o o' m
    exact ⟨_, _, over o, over o', (step _ _ (okg _ o) (okg _ o')).2 (by rw [fg _ o, fg _ o']; exact m)⟩
  · intro y y' x x' z z' _ h k
    rw [only h.start, only k.start, only h.stop, only k.stop]
    refine .refl ?_
    rw [← only h.start, ← only h.stop]
    exact h
  · intro x y z u o1 o2 o3 o4 q
    exact ⟨_, _, _, _, over o1, over o2, over o3, over o4,
      (square _ _ _ _ (okg _ o1) (okg _ o2) (okg _ o3) (okg _ o4)).2
        (by rw [fg _ o1, fg _ o2, fg _ o3, fg _ o4]; exact q)⟩

theorem relay_tight : Tight (table (relay M x c)) (table (halved M x c.ends)) (merge c) :=
  tight_of_iso (g := spread c) (fun _ h => (spread_merge h).2) (fun _ h => merge_spread (halved_top h))
    (fun _ h => merge_legal h) (fun _ h => (spread_legal (halved_top h)).2 h)
    (fun _ _ hp hq => ⟨fun ⟨_, h⟩ => ⟨_, slide_merge h⟩,
      fun ⟨_, h⟩ => let ⟨k, _, s⟩ := slide_split hp hq h; ⟨k, s⟩⟩)
    (fun _ _ _ _ => square_merge)

/-! ### Half steps are silent -/

/-- The pose at which the bar `x` has not yet begun the step that it is on. -/
def settle (x : I) (cut : Nat → Bool) (y : I → Nat) : I → Nat := put x (low cut (y x)) y

omit [DecidableEq I] in
theorem slide_same {J : Type} {i j : J} {p q : J → Nat} (h : Slide i p q) (k : Slide j p q) :
    i = j := Classical.byContradiction fun ne => by
  have := h.one
  rw [k.rest i ne] at this
  omega

theorem put_put {i : I} {a b : Nat} (p : I → Nat) : put i a (put i b p) = put i a p := by
  funext j
  by_cases e : j = i
  · rw [e, put_same, put_same]
  · rw [put_other e, put_other e, put_other e]

theorem slide_put {i : I} {p q : I → Nat} (ne : i ≠ x) (a : Nat) (h : Slide i p q) :
    Slide i (put x a p) (put x a q) := by
  refine ⟨?_, fun j k => ?_⟩
  · rw [put_other ne, put_other ne]; exact h.one
  · by_cases e : j = x
    · rw [e, put_same, put_same]
    · rw [put_other e, put_other e]; exact h.rest j k

theorem slide_put_eq {p q : I → Nat} (h : Slide x p q) (a : Nat) : put x a q = put x a p := by
  funext j
  by_cases e : j = x
  · rw [e, put_same, put_same]
  · rw [put_other e, put_other e]; exact h.rest j e

variable {cut : Nat → Bool}

theorem settle_x (p : I → Nat) : settle x cut p x = low cut (p x) := put_same _ _ _

theorem settle_other (p : I → Nat) {i : I} (h : i ≠ x) : settle x cut p i = p i := put_other h _ _

theorem stop_over {y : I → Nat} (hy : M.Legal y) {t : Nat} (a : low cut t = y x)
    (b : M.Legal (put x (high cut t) y)) :
    Over (table (halved M x cut)) (settle x cut) y (put x t y) := by
  refine ⟨halved_legal.2 ?_, ?_⟩
  · rw [put_same, put_put, put_put, a, put_id rfl]
    exact ⟨hy, b⟩
  · show put x (low cut (put x t y x)) (put x t y) = y
    rw [put_same, put_put, a, put_id rfl]

theorem over_eq {y p : I → Nat} (h : Over (table (halved M x cut)) (settle x cut) y p) :
    p = put x (p x) y ∧ low cut (p x) = y x := by
  obtain ⟨_, rfl⟩ := h
  refine ⟨?_, (settle_x p).symm⟩
  show p = put x (p x) (put x _ p)
  rw [put_put, put_id rfl]

theorem settle_step {p q : I → Nat} {i : I} (h : Slide i p q) :
    (i ≠ x ∧ Slide i (settle x cut p) (settle x cut q)) ∨
    (i = x ∧ (settle x cut q = settle x cut p ∨
      ((low cut (q x) = low cut (p x) + 1 ∨ low cut (p x) = low cut (q x) + 1) ∧
        Slide x (settle x cut p) (settle x cut q)))) := by
  by_cases e : i = x
  · subst e
    refine .inr ⟨rfl, ?_⟩
    have rest : ∀ j, j ≠ i → settle i cut q j = settle i cut p j := fun j ne => by
      rw [settle_other _ ne, settle_other _ ne, h.rest j ne]
    by_cases k : low cut (q i) = low cut (p i)
    · refine .inl (funext fun j => ?_)
      by_cases e : j = i
      · rw [e, settle_x, settle_x, k]
      · exact rest j e
    · have o : low cut (q i) = low cut (p i) + 1 ∨ low cut (p i) = low cut (q i) + 1 := by
        rcases h.one with o | o
        · have := next (cut := cut) (p i); rw [← o] at this; omega
        · have := next (cut := cut) (q i); rw [← o] at this; omega
      exact .inr ⟨o, by rw [settle_x, settle_x]; exact o, rest⟩
  · refine .inl ⟨e, ?_⟩
    have t := h.rest x (Ne.symm e)
    unfold settle
    rw [t]
    exact slide_put e _ h

/-- The stops before and after a step between two neighboring places. -/
theorem crossing_pair {a b : Nat} (h : b = a + 1 ∨ a = b + 1) : ∃ s t, (t = s + 1 ∨ s = t + 1) ∧
    low cut s = a ∧ low cut t = b ∧ (high cut s = a ∨ high cut s = b) ∧
    (high cut t = a ∨ high cut t = b) := by
  rcases h with rfl | rfl
  · obtain ⟨t, h1, h2, h3, h4⟩ := crossing_stop (cut := cut) a
    exact ⟨t, t+1, .inl rfl, h1, h2, h3, .inr h4⟩
  · obtain ⟨t, h1, h2, h3, h4⟩ := crossing_stop (cut := cut) b
    exact ⟨t+1, t, .inr rfl, h2, h1, .inl h4, h3.symm⟩

theorem cross_x {y y' p p' : I → Nat} (up : y' x = y x + 1) (s : Slide x y y')
    (h : Cross (table (halved M x cut)) (settle x cut) y y' p p') :
    p' x = p x + 1 ∧ low cut (p x) = y x ∧ low cut (p x + 1) = y x + 1 := by
  obtain ⟨i, m⟩ := h.step
  have a := (over_eq h.start).2
  have b := (over_eq h.stop).2
  have e : i = x := Classical.byContradiction fun ne => by
    have := m.rest x (Ne.symm ne)
    rw [this] at b
    omega
  subst e
  have o : p' i = p i + 1 := by
    rcases m.one with o | o
    · exact o
    · have := low_mono (cut := cut) (show p' i ≤ p i by omega)
      omega
  exact ⟨o, a, by rw [← o, b, up]⟩

theorem ladder_x {y y' p p' q q' : I → Nat} (up : y' x = y x + 1) (s : Slide x y y')
    (h : Cross (table (halved M x cut)) (settle x cut) y y' p p')
    (k : Cross (table (halved M x cut)) (settle x cut) y y' q q') :
    Ladder (table (halved M x cut)) (settle x cut) y y' p p' q q' := by
  obtain ⟨a1, a2, a3⟩ := cross_x up s h
  obtain ⟨b1, b2, b3⟩ := cross_x up s k
  have e : p x = q x := crossing_unique (cut := cut) (by rw [a2, a3]) (by rw [b2, b3])
    (by rw [a2, b2])
  have e1 : p = q := by rw [(over_eq h.start).1, (over_eq k.start).1, e]
  have e2 : p' = q' := by rw [(over_eq h.stop).1, (over_eq k.stop).1, a1, b1, e]
  subst e1; subst e2
  exact .refl h

theorem halved_tight : Tight (table (halved M x cut)) (table M) (settle x cut) where
  fit h := (halved_legal.1 h).1
  move := by
    rintro p q _ _ ⟨i, h⟩
    rcases settle_step (x := x) (cut := cut) h with ⟨_, k⟩ | ⟨_, k | k⟩
    · exact .inr ⟨i, k⟩
    · exact .inl k
    · exact .inr ⟨x, k.2⟩
  down := by
    rintro p q r s _ _ _ _ ⟨i, j, ne, h1, h2, h3, h4⟩
    by_cases e : i = x
    · subst e
      have ne' := Ne.symm ne
      have t : low cut (r i) = low cut (q i) := by rw [h2.rest i ne]
      have t' : low cut (s i) = low cut (p i) := by rw [h3.rest i ne]
      have k2 := (settle_step (x := i) (cut := cut) h2).resolve_right fun z => ne' z.1
      have k3 := (settle_step (x := i) (cut := cut) h3).resolve_right fun z => ne' z.1
      have k1 := ((settle_step (x := i) (cut := cut) h1).resolve_left fun z => z.1 rfl).2
      have k4 := ((settle_step (x := i) (cut := cut) h4).resolve_left fun z => z.1 rfl).2
      rcases k1 with k1 | k1
      · left
        refine ⟨k1, ?_⟩
        rcases k4 with k4 | k4
        · exact k4.symm
        · have := congrFun k1 i
          rw [settle_x, settle_x] at this
          have := k4.1
          omega
      · rcases k4 with k4 | k4
        · have := congrFun k4 i
          rw [settle_x, settle_x] at this
          have := k1.1
          omega
        · exact .inr (.inr ⟨i, j, ne, k1.2, k2.2, k3.2, k4.2⟩)
    · have k1 := (settle_step (x := x) (cut := cut) h1).resolve_right fun z => e z.1
      have k4 := (settle_step (x := x) (cut := cut) h4).resolve_right fun z => e z.1
      have t : low cut (q x) = low cut (p x) := by rw [h1.rest x (Ne.symm e)]
      have t' : low cut (r x) = low cut (s x) := by rw [h4.rest x (Ne.symm e)]
      rcases settle_step (x := x) (cut := cut) h2 with k2 | ⟨e2, k2⟩
      · rcases settle_step (x := x) (cut := cut) h3 with k3 | ⟨e3, _⟩
        · exact .inr (.inr ⟨i, j, ne, k1.2, k2.2, k3.2, k4.2⟩)
        · exact absurd e3 k2.1
      · subst e2
        have k3 := ((settle_step (x := j) (cut := cut) h3).resolve_left fun z => z.1 rfl).2
        rcases k2 with k2 | k2
        · right; left
          refine ⟨k2, ?_⟩
          rcases k3 with k3 | k3
          · exact k3
          · have := congrFun k2 j
            rw [settle_x, settle_x] at this
            have := k3.1
            omega
        · rcases k3 with k3 | k3
          · have := congrFun k3 j
            rw [settle_x, settle_x] at this
            have := k2.1
            omega
          · exact .inr (.inr ⟨i, j, ne, k1.2, k2.2, k3.2, k4.2⟩)
  fiber := by
    intro y hy
    have base := stop_over (cut := cut) hy (low_stand (y x)).1
      (by rw [(low_stand (y x)).2, put_id rfl]; exact hy)
    refine Simple.push (T := fun p => p = put x (stand cut (y x)) y)
      (.point (t := put x (stand cut (y x)) y) rfl fun _ h => h) (fun p h => h ▸ base)
      (fun _ => put x (stand cut (y x)) y) (fun _ _ => rfl) ?_ ?_
    · intro p hp
      obtain ⟨a, b⟩ := over_eq hp
      rcases low_cases b with k | k
      · left
        show put x (stand cut (y x)) y = p
        rw [← k.1]; exact a.symm
      · right
        refine ⟨x, ?_, fun j ne => ?_⟩
        · show put x _ y x = p x + 1 ∨ p x = put x _ y x + 1
          rw [put_same]; exact .inr k.1
        · show put x _ y j = p j
          rw [a, put_other ne, put_other ne]
    · intro p q hp hq m
      left
      refine ⟨rfl, ?_⟩
      obtain ⟨a, b⟩ := over_eq hp
      obtain ⟨a', b'⟩ := over_eq hq
      rcases low_cases b with k | k
      · left
        show put x (stand cut (y x)) y = p
        rw [← k.1]; exact a.symm
      · rcases low_cases b' with k' | k'
        · right
          show put x (stand cut (y x)) y = q
          rw [← k'.1]; exact a'.symm
        · have : p = q := by rw [a, a', k.1, k'.1]
          rw [this] at m
          exact absurd m (table _).irr
  edge := by
    rintro y y' hy hy' ⟨i, m⟩
    by_cases e : i = x
    · subst e
      obtain ⟨s, t, near, h1, h2, h3, h4⟩ := crossing_pair (cut := cut) m.one
      have e' : ∀ a, put i a y' = put i a y := slide_put_eq m
      have ends : ∀ a, a = y i ∨ a = y' i → M.Legal (put i a y) := by
        rintro a (rfl | rfl)
        · rw [put_id rfl]; exact hy
        · rw [← e', put_id rfl]; exact hy'
      refine ⟨put i s y, put i t y', stop_over hy h1 (ends _ h3),
        stop_over hy' h2 (by rw [e']; exact ends _ h4), i, ?_⟩
      rw [e']
      exact PairGates.put_slide near y
    · have t : y' x = y x := m.rest x (Ne.symm e)
      refine ⟨put x (stand cut (y x)) y, put x (stand cut (y x)) y',
        stop_over hy (low_stand _).1 (by rw [(low_stand _).2, put_id rfl]; exact hy),
        stop_over hy' (by rw [(low_stand _).1, t])
          (by rw [(low_stand _).2, put_id t]; exact hy'), i, slide_put e _ m⟩
  ladder := by
    rintro y y' p p' q q' ⟨i, m⟩ h k
    by_cases e : i = x
    · subst e
      rcases m.one with up | up
      · exact ladder_x up m h k
      · exact (ladder_x up m.back h.flip k.flip).flip h.flip k.flip
    · have t : y' x = y x := m.rest x (Ne.symm e)
      have hy : M.Legal y := by rw [← h.start.2]; exact (halved_legal.1 h.start.1).1
      have hy' : M.Legal y' := by rw [← h.stop.2]; exact (halved_legal.1 h.stop.1).1
      have b0 : Cross (table (halved M x cut)) (settle x cut) y y'
          (put x (stand cut (y x)) y) (put x (stand cut (y x)) y') :=
        ⟨stop_over hy (low_stand _).1 (by rw [(low_stand _).2, put_id rfl]; exact hy),
        stop_over hy' (by rw [(low_stand _).1, t])
          (by rw [(low_stand _).2, put_id t]; exact hy'), i, slide_put e _ m⟩
      have all : ∀ {p p'}, Cross (table (halved M x cut)) (settle x cut) y y' p p' →
          Ladder (table (halved M x cut)) (settle x cut) y y' p p'
            (put x (stand cut (y x)) y) (put x (stand cut (y x)) y') := by
        intro p p' h
        obtain ⟨a, b⟩ := over_eq h.start
        obtain ⟨a', b'⟩ := over_eq h.stop
        have same : p' x = p x := by
          obtain ⟨j, n⟩ := h.step
          refine n.rest x fun z => ?_
          subst z
          have := m.one
          have l := n.rest i e
          rw [a', a, put_other e, put_other e] at l
          omega
        rw [same] at a'
        rcases low_cases b with k | k
        · rw [k.1] at a a'
          rw [← a, ← a']
          exact .refl h
        · have s1 : Slide x p (put x (stand cut (y x)) y) := by
            conv => arg 2; rw [a]
            exact PairGates.put_slide (.inr k.1) y
          have s2 : Slide x p' (put x (stand cut (y x)) y') := by
            conv => arg 2; rw [a']
            exact PairGates.put_slide (.inr k.1) y'
          have s3 : Slide i p p' := by
            conv => arg 2; rw [a]
            conv => arg 3; rw [a']
            exact slide_put e _ m
          refine ⟨[_], [_], .move h.start ⟨x, s1⟩ (.stop b0.start),
            .move h.stop ⟨x, s2⟩ (.stop b0.stop), ?_⟩
          exact .square [] ⟨x, i, Ne.symm e, s1, slide_put e _ m, s3, s2⟩
            ⟨b0.start.1, .inl b0.start.2⟩ ⟨b0.stop.1, .inr b0.stop.2⟩ ⟨h.stop.1, .inr h.stop.2⟩
      exact (all h).trans ((all k).symm k)
  up := by
    rintro p q r s hp hq hr hs ⟨i, j, ne, h1, h2, h3, h4⟩
    have rest : ∀ {y : I → Nat} {a : Nat}, M.Legal y → y x = a →
        Over (table (halved M x cut)) (settle x cut) y (put x (stand cut a) y) := by
      rintro y a hy rfl
      exact stop_over hy (low_stand _).1 (by rw [(low_stand _).2, put_id rfl]; exact hy)
    -- a step of `x` with its two stops
    have pair : ∀ {y y' : I → Nat} {a b u v : Nat}, Slide x y y' → M.Legal y → M.Legal y' →
        y x = a → y' x = b → low cut u = a → low cut v = b → (high cut u = a ∨ high cut u = b) →
        (high cut v = a ∨ high cut v = b) → (v = u + 1 ∨ u = v + 1) →
        Over (table (halved M x cut)) (settle x cut) y (put x u y) ∧
        Over (table (halved M x cut)) (settle x cut) y' (put x v y') ∧
        Slide x (put x u y) (put x v y') := by
      rintro y y' _ _ u v m hy hy' rfl rfl h1 h2 h3 h4 near
      have e' : ∀ a, put x a y' = put x a y := slide_put_eq m
      have ends : ∀ a, a = y x ∨ a = y' x → M.Legal (put x a y) := by
        rintro a (rfl | rfl)
        · rw [put_id rfl]; exact hy
        · rw [← e', put_id rfl]; exact hy'
      refine ⟨stop_over hy h1 (ends _ h3), stop_over hy' h2 (by rw [e']; exact ends _ h4), ?_⟩
      rw [e']
      exact PairGates.put_slide near y
    by_cases e : i = x
    · subst e
      have ne' := Ne.symm ne
      obtain ⟨u, v, near, a1, a2, a3, a4⟩ := crossing_pair (cut := cut) h1.one
      have o1 := pair h1 hp hq rfl rfl a1 a2 a3 a4 near
      have o2 := pair h4 hs hr (h3.rest i ne) (h2.rest i ne) a1 a2 a3 a4 near
      exact ⟨_, _, _, _, o1.1, o1.2.1, o2.2.1, o2.1, i, j, ne, o1.2.2, slide_put ne' _ h2,
        slide_put ne' _ h3, o2.2.2⟩
    · have t : q x = p x := h1.rest x (Ne.symm e)
      have t' : r x = s x := h4.rest x (Ne.symm e)
      by_cases e2 : j = x
      · subst e2
        obtain ⟨u, v, near, a1, a2, a3, a4⟩ := crossing_pair (cut := cut) h3.one
        have o1 := pair h3 hp hs rfl rfl a1 a2 a3 a4 near
        have o2 := pair h2 hq hr t t' a1 a2 a3 a4 near
        exact ⟨_, _, _, _, o1.1, o2.1, o2.2.1, o1.2.1, i, j, ne, slide_put e _ h1, o2.2.2,
          o1.2.2, slide_put e _ h4⟩
      · have t3 : s x = p x := h3.rest x (Ne.symm e2)
        exact ⟨_, _, _, _, rest hp rfl, rest hq t, rest hr (t'.trans t3), rest hs t3, i, j, ne,
          slide_put e _ h1, slide_put e2 _ h2, slide_put e2 _ h3, slide_put e _ h4⟩

/-- The pose that the new machine shows. -/
theorem shows_eq (p : { i // i ≠ x } ⊕ Fin c.pieces → Nat) :
    shows c p = settle x c.ends (merge c p) := by
  funext i
  unfold shows
  by_cases e : i = x
  · subst e; rw [dif_pos rfl, settle_x, merge_x]
  · rw [dif_neg e, settle_other _ e, merge_other _ e]

/-- **Bars that take turns.** Cut the track of any bar of any machine in any way. The machine with
the new bars stands in for the old one. -/
theorem relay_same (M : PairGates.Machine I) (x : I) (c : Cut (M.top x)) : Same (table (relay M x c)) (table M) (shows c) := by
  have := (relay_tight (c := c)).same.comp (halved_tight (M := M) (x := x) (cut := c.ends)).same
  rwa [← funext (shows_eq (c := c))] at this

end Exact

/-! ### Filled cubes -/

section Cubes

variable {I : Type} [DecidableEq I] {M : PairGates.Machine I} {x : I} {c : Cut (M.top x)}

omit [DecidableEq I] in
theorem Box.ends_legal {N : PairGates.Machine I} {p q : I → Nat} (h : Box N p q) :
    N.Legal p ∧ N.Legal q := ⟨h.corners p fun _ => .inl rfl, h.corners q fun _ => .inr rfl⟩

/-- In a filled cube at most one of the new bars moves. -/
theorem one_new_bar {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat} (h : Box (relay M x c) p q)
    {j l : Fin c.pieces} (hj : q (.inr j) ≠ p (.inr j)) (hl : q (.inr l) ≠ p (.inr l)) :
    j = l := Classical.byContradiction fun ne => by
  let r : Fin c.pieces → { i // i ≠ x } ⊕ Fin c.pieces → Nat := fun j i =>
    if i = .inr j then q i else p i
  have legal : ∀ j, (relay M x c).Legal (r j) := fun j => h.corners _ fun i => by
    show (if i = .inr j then q i else p i) = _ ∨ (if i = .inr j then q i else p i) = _
    split
    · exact .inr rfl
    · exact .inl rfl
  have up : ∀ j, q (.inr j) ≠ p (.inr j) → stop c (r j) = stop c p + 1 := fun j hj => by
    refine stop_one (j := j) ?_ fun l ne => if_neg fun e => ne (Sum.inr.inj e)
    rw [show r j (.inr j) = q (.inr j) from if_pos rfl]
    exact (h.step _).resolve_left hj
  have e : r j = r l := merge_inj (legal j) (legal l) <| funext fun i => by
    by_cases e : i = x
    · subst e; rw [merge_x, merge_x, up j hj, up l hl]
    · rw [merge_other _ e, merge_other _ e]
      show (if _ then _ else _) = if _ then _ else _
      rw [if_neg (by simp), if_neg (by simp)]
  have a := congrFun e (.inr j)
  rw [show r j (.inr j) = q (.inr j) from if_pos rfl,
    show r l (.inr j) = p (.inr j) from if_neg fun e => ne (Sum.inr.inj e)] at a
  exact hj a

/-- The filled cubes of the new machine, of every dimension, are those of the old machine with
half steps. -/
theorem box_merge {p q : { i // i ≠ x } ⊕ Fin c.pieces → Nat} : Box (relay M x c) p q ↔
    (relay M x c).Legal p ∧ (relay M x c).Legal q ∧
      Box (halved M x c.ends) (merge c p) (merge c q) := by
  constructor
  · intro h
    obtain ⟨hp, hq⟩ := h.ends_legal
    have sx : merge c q x = merge c p x ∨ merge c q x = merge c p x + 1 := by
      rw [merge_x, merge_x]
      by_cases m : ∃ j, q (.inr j) ≠ p (.inr j)
      · obtain ⟨j, hj⟩ := m
        refine .inr (stop_one ((h.step _).resolve_left hj) fun l ne => ?_)
        exact Classical.byContradiction fun hl => ne (one_new_bar h hl hj)
      · exact .inl (stop_same fun l => Classical.byContradiction fun hl => m ⟨l, hl⟩)
    refine ⟨hp, hq, fun i => ?_, fun r hr => ?_⟩
    · by_cases e : i = x
      · rw [e]; exact sx
      · rw [merge_other _ e, merge_other _ e]; exact h.step _
    · obtain ⟨tp, ep⟩ := spread_merge hp
      obtain ⟨tq, eq⟩ := spread_merge hq
      have top : r x ≤ stand c.ends (M.top x) := by
        rcases hr x with e | e <;> rw [e]
        · exact tp
        · exact tq
      refine (spread_legal top).1 (h.corners _ ?_)
      rintro (i | j)
      · have := hr i.1
        rwa [merge_other _ i.2, merge_other _ i.2] at this
      · show spot c (r x) j.1 = _ ∨ spot c (r x) j.1 = _
        rcases hr x with e | e <;> rw [e]
        · exact .inl (congrFun ep (.inr j))
        · exact .inr (congrFun eq (.inr j))
  · rintro ⟨hp, hq, h⟩
    obtain ⟨tp, ep⟩ := spread_merge hp
    obtain ⟨tq, eq⟩ := spread_merge hq
    have vp : ∀ l : Fin c.pieces, p (.inr l) = spot c (merge c p x) l.1 := fun l =>
      (congrFun ep (.inr l)).symm
    have vq : ∀ l : Fin c.pieces, q (.inr l) = spot c (merge c q x) l.1 := fun l =>
      (congrFun eq (.inr l)).symm
    -- the new bars move together as one bar
    have track : (∀ j : Fin c.pieces, q (.inr j) = p (.inr j) ∨ q (.inr j) = p (.inr j) + 1) ∧
        ∀ r : { i // i ≠ x } ⊕ Fin c.pieces → Nat, (∀ i, r i = p i ∨ r i = q i) →
          (∀ j : Fin c.pieces, r (.inr j) = spot c (merge c p x) j.1) ∨
          ∀ j : Fin c.pieces, r (.inr j) = spot c (merge c q x) j.1 := by
      rcases h.step x with e | e
      · rw [e] at vq
        refine ⟨fun j => .inl (by rw [vp, vq]), fun r hr => .inl fun j => ?_⟩
        rcases hr (.inr j) with k | k <;> rw [k]
        · exact vp j
        · exact vq j
      · rw [e] at tq
        obtain ⟨j, hj, a, b⟩ := spot_next c tq
        rw [← e] at a b
        refine ⟨fun l => ?_, fun r hr => ?_⟩
        · rw [vp, vq]
          by_cases k : l.1 = j
          · rw [k]; exact .inr a
          · exact .inl (b l.1 l.2 k)
        · rcases hr (.inr ⟨j, hj⟩) with k | k
          · refine .inl fun l => ?_
            by_cases z : l.1 = j
            · obtain rfl : l = ⟨j, hj⟩ := Fin.ext z
              rw [k]; exact vp _
            · rcases hr (.inr l) with k | k <;> rw [k]
              · exact vp l
              · rw [vq]; exact b l.1 l.2 z
          · refine .inr fun l => ?_
            by_cases z : l.1 = j
            · obtain rfl : l = ⟨j, hj⟩ := Fin.ext z
              rw [k]; exact vq _
            · rcases hr (.inr l) with k | k <;> rw [k]
              · rw [vp]; exact (b l.1 l.2 z).symm
              · exact vq l
    constructor
    · rintro (i | j)
      · have := h.step i.1
        rwa [merge_other _ i.2, merge_other _ i.2] at this
      · exact track.1 j
    · intro r hr
      have all : ∀ t, t = merge c p x ∨ t = merge c q x →
          (∀ j : Fin c.pieces, r (.inr j) = spot c t j.1) → (relay M x c).Legal r := by
        intro t ht k
        let y : I → Nat := fun i => if h : i = x then t else r (.inl ⟨i, h⟩)
        have yx : y x = t := dif_pos rfl
        have yo : ∀ i (e : i ≠ x), y i = r (.inl ⟨i, e⟩) := fun i e => dif_neg e
        have e : r = spread c y := funext fun i => by
          rcases i with i | j
          · exact (yo i.1 i.2).symm
          · rw [k j]; show _ = spot c (y x) j.1; rw [yx]
        have hy : (halved M x c.ends).Legal y := h.corners y fun i => by
          by_cases e : i = x
          · subst e; rw [yx]; exact ht
          · rw [yo i e, merge_other _ e, merge_other _ e]; exact hr _
        rw [e]
        exact (spread_legal (halved_top hy)).2 hy
      rcases track.2 r hr with k | k
      · exact all _ (.inl rfl) k
      · exact all _ (.inr rfl) k

/-- **The new machine is the old one with half steps.** `merge` and `spread` translate the legal
poses into each other, and they keep the filled cubes of every dimension. Cubes of dimension one
are the steps. -/
theorem relay_subdivides (M : PairGates.Machine I) (x : I) (c : Cut (M.top x)) :
    (∀ p, (relay M x c).Legal p →
      (halved M x c.ends).Legal (merge c p) ∧ spread c (merge c p) = p) ∧
    (∀ y, (halved M x c.ends).Legal y →
      (relay M x c).Legal (spread c y) ∧ merge (x := x) c (spread c y) = y) ∧
    ∀ p q, (relay M x c).Legal p → (relay M x c).Legal q →
      (Box (relay M x c) p q ↔ Box (halved M x c.ends) (merge c p) (merge c q)) :=
  ⟨fun _ h => ⟨merge_legal h, (spread_merge h).2⟩,
    fun _ h => ⟨(spread_legal (halved_top h)).2 h, merge_spread (halved_top h)⟩,
    fun _ _ hp hq => ⟨fun h => (box_merge.1 h).2.2, fun h => box_merge.2 ⟨hp, hq, h⟩⟩⟩

/-- A cube of the machine with half steps is filled exactly when the cube of the old machine in
which it lies is filled. So the half steps only divide the cubes of the old machine. -/
theorem box_halved {cut : Nat → Bool} {p q : I → Nat} : Box (halved M x cut) p q ↔
    (∀ i, q i = p i ∨ q i = p i + 1) ∧
      Box M (put x (low cut (p x)) p) (put x (high cut (q x)) q) := by
  constructor
  · intro h
    refine ⟨h.step, fun i => ?_, fun r hr => ?_⟩
    · by_cases e : i = x
      · subst e
        rw [put_same, put_same]
        rcases h.step i with e | e <;> rw [e]
        · exact low_high _
        · have := next (cut := cut) (p i); omega
      · rw [put_other e, put_other e]; exact h.step i
    · have hx := hr x
      have rest : ∀ i, i ≠ x → r i = p i ∨ r i = q i := fun i e => by
        have := hr i
        rwa [put_other e, put_other e] at this
      have corner : ∀ t, t = p x ∨ t = q x → (halved M x cut).Legal (put x t r) := fun t ht =>
        h.corners _ fun i => by
          by_cases e : i = x
          · subst e; rw [put_same]; exact ht
          · rw [put_other e]; exact rest i e
      rw [put_same, put_same] at hx
      rcases hx with hx | hx
      · have := (halved_legal.1 (corner _ (.inl rfl))).1
        rwa [put_same, put_put, put_id hx] at this
      · have := (halved_legal.1 (corner _ (.inr rfl))).2
        rwa [put_same, put_put, put_id hx] at this
  · rintro ⟨step, h⟩
    refine ⟨step, fun r hr => ?_⟩
    have all : ∀ a, a = low cut (p x) ∨ a = high cut (q x) → M.Legal (put x a r) := fun a ha =>
      h.corners _ fun i => by
        by_cases e : i = x
        · subst e; rw [put_same, put_same, put_same]; exact ha
        · rw [put_other e, put_other e, put_other e]; exact hr i
    have near : (low cut (r x) = low cut (p x) ∨ low cut (r x) = high cut (q x)) ∧
        (high cut (r x) = low cut (p x) ∨ high cut (r x) = high cut (q x)) := by
      have n := next (cut := cut) (p x)
      rcases step x with e | e
      · have : r x = p x := by rcases hr x with k | k <;> omega
        rw [this, e]; exact ⟨.inl rfl, .inr rfl⟩
      · rw [e]
        rcases hr x with k | k
        · rw [k]; omega
        · rw [k, e]; omega
    exact halved_legal.2 ⟨all _ near.1, all _ near.2⟩

end Cubes

/-! ### What the new bars show -/

section Duty

variable {I : Type} [DecidableEq I] {M : PairGates.Machine I} {x : I} {c : Cut (M.top x)}

/-- In every legal pose some new bar is on duty. All bars before it are done and it stands at the
place that is shown. -/
theorem on_duty {p : { i // i ≠ x } ⊕ Fin c.pieces → Nat} (h : (relay M x c).Legal p) :
    ∃ j : Fin c.pieces, (∀ i, i < j → c.Done i.1 (p (.inr i))) ∧
      c.At j.1 (p (.inr j)) (shows c p x) := by
  obtain ⟨top, e⟩ := spread_merge h
  have vp : ∀ l : Fin c.pieces, p (.inr l) = spot c (merge c p x) l.1 := fun l =>
    (congrFun e (.inr l)).symm
  have hn := stand_le.1 top
  have lh := low_high (cut := c.ends) (merge c p x)
  obtain ⟨j, hj, h1, h2⟩ := c.piece (v := low c.ends (merge c p x)) (by omega)
  refine ⟨⟨j, hj⟩, fun i hi => ?_, ?_⟩
  · have hi : i.1 < j := hi
    rw [vp, done_iff c i.2]
    exact ⟨by omega, Nat.le_trans (c.mono_le (show i.1 + 1 ≤ j from hi) (by omega)) h1⟩
  · rw [vp, at_iff c hj, shows_eq, settle_x]
    exact ⟨h1, h2, .inl rfl⟩

/-- All other bars are shown as they are. -/
theorem shows_other (p : { i // i ≠ x } ⊕ Fin c.pieces → Nat) {i : I} (h : i ≠ x) :
    shows c p i = p (.inl ⟨i, h⟩) := dif_neg h

/-- With `k` pieces the old track gets `k - 1` half steps. Each crossing of a cut takes two. -/
theorem stops_count {n : Nat} (c : Cut n) : stand c.ends n + 1 = n + c.pieces := by
  have pos := c.pos
  have l := low_stand (cut := c.ends) n
  have part : ∀ m, m + 1 < c.pieces →
      sum (spot c (stand c.ends n)) (m + 1) = m + c.first (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro h
      have s := spot_cases c (stand c.ends n) 0
      have f := front_cases 0
      have z := c.zero
      have e := c.mono h (Nat.le_refl _)
      have last := c.last
      rw [l.1, l.2, Nat.min_eq_right (by omega)] at s
      rw [sum, sum]
      omega
    | succ m ih =>
      intro h
      have s := spot_cases c (stand c.ends n) (m + 1)
      have f := front_cases (m + 1)
      have u := c.up (m + 1) (by omega)
      have e := c.mono h (Nat.le_refl _)
      have last := c.last
      rw [l.1, l.2, Nat.min_eq_right (by omega)] at s
      rw [sum, ih (by omega)]
      omega
  have whole := sum_spot c (Nat.le_refl (stand c.ends n))
  have last := c.last
  obtain ⟨k, hk⟩ : ∃ k, c.pieces = k + 1 := ⟨c.pieces - 1, by omega⟩
  have s := spot_cases c (stand c.ends n) k
  have f := front_cases k
  have u := c.up k (by omega)
  rw [hk] at last
  rw [last] at u
  rw [l.1, l.2, last, Nat.min_eq_left (by omega)] at s
  rw [hk, sum] at whole
  rw [hk]
  rcases Nat.eq_zero_or_pos k with z | z
  · subst z
    have := c.zero
    rw [sum] at whole
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [part m (by omega)] at whole
    omega

end Duty

/-! ### Only neighbors have to touch -/

section Near

variable {I : Type} {M : PairGates.Machine I} {x : I} {c : Cut (M.top x)}

/-- The new machine in which new bars that are not neighbors have no rule. -/
def beside (M : PairGates.Machine I) (x : I) (c : Cut (M.top x)) :
    PairGates.Machine ({ i // i ≠ x } ⊕ Fin c.pieces) where
  top := (relay M x c).top
  ok
    | .inr j, .inr l => fun a b => l.1 = j.1 + 1 → c.Turns j.1 l.1 a b
    | i, k => (relay M x c).ok i k

/-- If every piece between the first and the last has at least two places, then the rules between
neighbors are enough. -/
theorem neighbors_enough
    (two : ∀ j, j ≠ 0 → j + 1 < c.pieces → c.first j + 2 ≤ c.first (j + 1))
    {p : { i // i ≠ x } ⊕ Fin c.pieces → Nat} :
    (beside M x c).Legal p ↔ (relay M x c).Legal p := by
  constructor
  · intro h
    refine ⟨h.low, ?_⟩
    rintro (i | j) (k | l) ne
    · exact h.fit _ _ ne
    · exact h.fit _ _ ne
    · exact h.fit _ _ ne
    · intro _
      have side : ∀ (j l : Fin c.pieces), l.1 = j.1 + 1 →
          c.Turns j.1 l.1 (p (.inr j)) (p (.inr l)) := fun j l e =>
        h.fit (.inr j) (.inr l) (fun z => by
          have := congrArg Fin.val (Sum.inr.inj z); omega) e
      by_cases near : l.1 = j.1 + 1
      · exact side j l near
      · refine ⟨fun _ => ?_, fun z => absurd z near⟩
        by_cases d : c.Done j.1 (p (.inr j))
        · exact .inl d
        right
        -- everybody after the next bar waits
        have all : ∀ m (hm : m < c.pieces), j.1 + 1 < m → p (.inr ⟨m, hm⟩) = 0 := by
          intro m
          induction m with
          | zero => intro _ h; omega
          | succ m ih =>
            intro hm gt
            have hm' : m < c.pieces := by omega
            have u := c.up m hm'
            have f := front_cases m
            have s := (side ⟨m, hm'⟩ ⟨m+1, hm⟩ rfl).2 rfl
            have small : p (.inr ⟨m, hm'⟩) = 0 ∨
                (p (.inr ⟨m, hm'⟩) = Cut.front m ∧ c.first m + 2 ≤ c.first (m+1)) := by
              by_cases e : m = j.1 + 1
              · subst e
                have s := (side j ⟨j.1+1, hm'⟩ rfl).2 rfl
                rcases s with s | s | s
                · exact absurd s.1 d
                · exact .inl s.2.2
                · refine .inr ⟨?_, two _ (by omega) hm⟩
                  have := s.2.2.2
                  simpa using this
              · exact .inl (ih hm' (by omega))
            rcases s with s | s | s
            · have := s.1.2
              simp only at this
              omega
            · exact s.2.2
            · have := s.1.2.2
              simp only at this
              omega
        exact ⟨by omega, all l.1 l.2 (by omega)⟩
  · intro h
    refine ⟨h.low, ?_⟩
    rintro (i | j) (k | l) ne
    · exact h.fit _ _ ne
    · exact h.fit _ _ ne
    · exact h.fit _ _ ne
    · intro e
      exact h.fit _ _ ne (by omega)

end Near

/-! ### Three places per bar -/

section Three

variable {I : Type}

/-- The cut of a track with the places 0 to `n`, `n ≥ 3`, in which the first and the last piece
have two places and all others have one. -/
def thin {n : Nat} (h : 3 ≤ n) : Cut n where
  pieces := n - 1
  first j := if j = 0 then 0 else if j < n - 1 then j + 1 else n + 1
  zero := rfl
  last := by
    show (if n - 1 = 0 then 0 else if n - 1 < n - 1 then n - 1 + 1 else n + 1) = n + 1
    rw [if_neg (by omega), if_neg (by omega)]
  up j hj := by
    show (if j = 0 then 0 else if j < n - 1 then j + 1 else n + 1) <
      if j + 1 = 0 then 0 else if j + 1 < n - 1 then j + 1 + 1 else n + 1
    rw [if_neg (show ¬ j + 1 = 0 by omega)]
    split <;> split <;> (try split) <;> omega

theorem thin_top {n : Nat} (h : 3 ≤ n) {j : Nat} (hj : j < n - 1) : (thin h).top j ≤ 2 := by
  show Cut.front j + ((if j + 1 = 0 then 0 else if j + 1 < n - 1 then j + 1 + 1 else n + 1) -
    (if j = 0 then 0 else if j < n - 1 then j + 1 else n + 1) - 1) +
    (if j + 1 = n - 1 then 0 else 1) ≤ 2
  have f := front_cases j
  rw [if_neg (show ¬ j + 1 = 0 by omega), if_pos hj]
  split <;> split <;> split <;> omega

theorem fins (k : Nat) : ∃ a : Listing (Fin k), a.all.length = k := by
  induction k with
  | zero => exact ⟨⟨[], List.nodup_nil, fun i => i.elim0⟩, rfl⟩
  | succ k ih =>
    obtain ⟨a, h⟩ := ih
    refine ⟨⟨0 :: a.all.map Fin.succ, ?_, fun i => ?_⟩, ?_⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, Tracks.nodup_map (fun _ _ => Fin.succ_inj.1) a.nodup⟩
      obtain ⟨j, _, e⟩ := List.mem_map.1 h
      exact Fin.succ_ne_zero j e
    · by_cases e : i = 0
      · rw [e]; exact List.mem_cons_self _ _
      · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨i.pred e, a.complete _, Fin.succ_pred i e⟩)
    · rw [List.length_cons, List.length_map, h]

theorem total_ones {f : I → Nat} (h : ∀ i, f i = 1) (a : List I) : total f a = a.length := by
  rw [show f = fun _ => 1 from funext h, Tracks.total_const, Nat.one_mul]

open Classical in
theorem three_steps : ∀ (k : Nat) {I : Type} (M : PairGates.Machine I) (all : Listing I),
    total (fun i => M.top i - 2) all.all ≤ k →
    ∃ (B : Type) (N : PairGates.Machine B) (bars : Listing B) (r : (B → Nat) → I → Nat),
      Same (table N) (table M) r ∧ (∀ b, N.top b ≤ 2) ∧
      bars.all.length = total (fun i => max 1 (M.top i - 1)) all.all := by
  intro k
  induction k with
  | zero =>
    intro I M all h
    have low : ∀ i, M.top i ≤ 2 := fun i => by
      have := Tracks.total_le (f := fun i => M.top i - 2) (all.complete i)
      simp only at this; omega
    exact ⟨I, M, all, fun p => p, .refl _, low,
      (total_ones (fun i => by have := low i; omega) _).symm⟩
  | succ k ih =>
    intro I M all h
    by_cases long : ∃ x, 3 ≤ M.top x
    · obtain ⟨x, hx⟩ := long
      obtain ⟨news, count⟩ := fins (thin hx).pieces
      have low : ∀ j : Fin (thin hx).pieces, (relay M x (thin hx)).top (.inr j) ≤ 2 :=
        fun j => thin_top hx j.2
      have t1 := all.drop_total x (fun i => M.top i - 2)
      have t2 := all.drop_total x (fun i => max 1 (M.top i - 1))
      obtain ⟨B, N, bars, r, S, short, len⟩ := ih (relay M x (thin hx)) ((all.drop x).sum news) (by
        rw [Listing.sum_total, show (fun j => (relay M x (thin hx)).top (.inr j) - 2) = fun _ => 0
          from funext fun j => by have := low j; omega, Tracks.total_const]
        show total (fun j : { j // j ≠ x } => M.top j.1 - 2) _ + _ ≤ k
        omega)
      refine ⟨B, N, bars, _, S.comp (relay_same _ _ _), short, len.trans ?_⟩
      rw [Listing.sum_total, total_ones (f := fun j => max 1 ((relay M x (thin hx)).top (.inr j) - 1))
        fun j => by
          have := low j
          show max 1 ((relay M x (thin hx)).top (.inr j) - 1) = 1
          omega, count]
      show total (fun j : { j // j ≠ x } => max 1 (M.top j.1 - 1)) _ + (M.top x - 1) = _
      omega
    · exact ih M all (by
        rw [show (fun i => M.top i - 2) = fun _ => 0 from funext fun i => by
          have : ¬ 3 ≤ M.top i := fun z => long ⟨i, z⟩
          omega, Tracks.total_const]
        omega)

/-- **Three places per bar suffice.** Every machine with finitely many straight bars and rules
between pairs has a stand-in of the same sort in which no bar has more than the places 0, 1, 2.
A bar with the places 0 to `t` becomes `t - 1` bars, and one bar if `t ≤ 2`. -/
theorem three_places (M : PairGates.Machine I) (all : Listing I) :
    ∃ (B : Type) (N : PairGates.Machine B) (bars : Listing B) (r : (B → Nat) → I → Nat),
      Same (table N) (table M) r ∧ (∀ b, N.top b ≤ 2) ∧
      bars.all.length = total (fun i => max 1 (M.top i - 1)) all.all :=
  three_steps _ M all (Nat.le_refl _)

end Three

/-! ### Parts on graphs -/

section Graphs

variable {I B : Type}

/-- A machine of straight parts with at most four places as a machine of bars. What one part alone
has to satisfy is written into its rules with every other bar. -/
def paired (K : Tracks.Machine B) (place : ∀ b, K.At b → Nat) : PairGates.Machine B where
  top _ := 3
  ok i j a b := ∃ u v, place i u = a ∧ place j v = b ∧
    K.fits i j u v ∧ K.fits i i u u ∧ K.fits j j v v

open Classical in
/-- The part at the place `a`. -/
noncomputable def unplace (K : Tracks.Machine B) (place : ∀ b, K.At b → Nat) (p0 : ∀ b, K.At b)
    (p : B → Nat) : ∀ b, K.At b :=
  fun b => if h : ∃ u, place b u = p b then Classical.choose h else p0 b

open Classical in
theorem paired_tight (K : Tracks.Machine B) {place : ∀ b, K.At b → Nat} (p0 : ∀ b, K.At b)
    (inj : ∀ b {u v}, place b u = place b v → u = v)
    (line : ∀ b u v, K.near b u v ↔ (place b v = place b u + 1 ∨ place b u = place b v + 1))
    (short : ∀ b u, K.fits b b u u → place b u ≤ 3) (other : ∀ b : B, ∃ b', b ≠ b') :
    Tight (table (paired K place)) K.table (unplace K place p0) := by
  have fg : ∀ u, unplace K place p0 (fun b => place b (u b)) = u := fun u => funext fun b => by
    have h : ∃ v, place b v = place b (u b) := ⟨u b, rfl⟩
    show (if h : ∃ v, place b v = place b (u b) then Classical.choose h else p0 b) = u b
    rw [dif_pos h]
    exact inj b (Classical.choose_spec h)
  have gf : ∀ p, (paired K place).Legal p → (fun b => place b (unplace K place p0 p b)) = p :=
    fun p h => funext fun b => by
      obtain ⟨b', ne⟩ := other b
      obtain ⟨u, _, hu, _⟩ := h.fit b b' ne
      have h : ∃ v, place b v = p b := ⟨u, hu⟩
      show place b (if h : ∃ v, place b v = p b then Classical.choose h else p0 b) = p b
      rw [dif_pos h]
      exact Classical.choose_spec h
  have ok : ∀ u, (paired K place).Legal (fun b => place b (u b)) ↔ K.table.ok u := by
    intro u
    constructor
    · intro h i j
      by_cases e : i = j
      · subst e
        obtain ⟨b', ne⟩ := other i
        obtain ⟨v, _, hv, _, _, k, _⟩ := h.fit i b' ne
        rw [inj i hv] at k
        exact k
      · obtain ⟨v, w, hv, hw, k, _⟩ := h.fit i j e
        rw [inj i hv, inj j hw] at k
        exact k
    · intro h
      exact ⟨fun b => short b _ (h b b), fun i j _ => ⟨_, _, rfl, rfl, h i j, h i i, h j j⟩⟩
  have turn : ∀ i u v, Slide i (fun b => place b (u b)) (fun b => place b (v b)) ↔ K.Turn i u v :=
    fun i u v => ⟨fun h => ⟨(line i _ _).2 h.one, fun j ne => inj j (h.rest j ne)⟩,
      fun h => ⟨(line i _ _).1 h.1, fun j ne => congrArg (place j) (h.2 j ne)⟩⟩
  have turn' : ∀ i p q, (paired K place).Legal p → (paired K place).Legal q →
      (Slide i p q ↔ K.Turn i (unplace K place p0 p) (unplace K place p0 q)) := by
    intro i p q hp hq
    have := turn i (unplace K place p0 p) (unplace K place p0 q)
    rwa [gf p hp, gf q hq] at this
  refine tight_of_iso (g := fun u b => place b (u b)) gf (fun u _ => fg u) (fun p h => ?_)
    (fun u h => (ok u).2 h) (fun p q hp hq => exists_congr fun i => turn' i p q hp hq) ?_
  · rw [← ok, gf p h]; exact h
  · intro p q r s hp hq hr hs
    exact exists_congr fun i => exists_congr fun j => and_congr Iff.rfl <|
      and_congr (turn' i p q hp hq) <| and_congr (turn' j q r hq hr) <|
        and_congr (turn' j p s hp hs) (turn' i s r hs hr)

/-- A table with at most one legal pose is played by any number of bars with one place each, as
long as there are two bars. -/
theorem one_pose {X : Type} {A : Table X} (x0 : X) (one : ∀ x, A.ok x → x = x0) {J : Type}
    (two : ∃ i j : J, i ≠ j) :
    ∃ N : PairGates.Machine J, Same (table N) A (fun _ => x0) ∧ ∀ b, N.top b ≤ 2 := by
  obtain ⟨i, j, ne⟩ := two
  let N : PairGates.Machine J := ⟨fun _ => 0, fun _ _ _ _ => A.ok x0⟩
  have zero : ∀ p, (table N).ok p → p = fun _ => 0 := fun p h =>
    funext fun b => Nat.le_zero.1 (h.low b)
  have still : ∀ p q, (table N).ok p → (table N).ok q → p = q := fun p q h k => by
    rw [zero p h, zero q k]
  refine ⟨N, Tight.same ?_, fun _ => Nat.zero_le _⟩
  refine tight_of_iso (g := fun _ _ => 0) (fun p h => (zero p h).symm) (fun x h => (one x h).symm)
    (fun p h => h.fit i j ne)
    (fun x h => ⟨fun _ => Nat.le_refl _, fun _ _ _ => (one x h) ▸ h⟩) ?_ ?_
  · intro p q hp hq
    refine ⟨fun m => ?_, fun m => absurd m A.irr⟩
    rw [still p q hp hq] at m
    exact absurd m (table N).irr
  · intro p q r s hp hq _ _
    refine ⟨fun m => ?_, fun m => absurd (A.sides m).1 A.irr⟩
    have m := ((table N).sides m).1
    rw [still p q hp hq] at m
    exact absurd m (table N).irr

/-- A list with two entries or more has two different ones, whichever is asked for. -/
theorem another (bars : Listing B) (h : 2 ≤ bars.all.length) (b : B) : ∃ b', b ≠ b' := by
  apply Classical.byContradiction
  intro none
  have all : ∀ b', b' = b := fun b' => Classical.byContradiction fun z => none ⟨b', Ne.symm z⟩
  have nd := bars.nodup
  cases e : bars.all with
  | nil => rw [e] at h; exact absurd h (by simp)
  | cons i l =>
    cases l with
    | nil => rw [e] at h; exact absurd h (by simp)
    | cons j l =>
      rw [e] at nd
      exact (List.nodup_cons.1 nd).1 (by rw [all i, all j]; exact List.mem_cons_self _ _)

/-- **Three places for parts on graphs.** Take a machine with finitely many parts, where part `i`
moves on the finite graph `G i` with the vertices `vs i` and the edges `es i`, and any conditions
on single parts and on pairs of parts. It has a stand-in made of straight bars with at most the
places 0, 1, 2 and with rules between pairs of bars only. It needs two bars for every vertex and
every edge, and two bars for every vertex if the graph has no triangle. -/
theorem graphs_three_places (M : Tracks.Machine I) (parts : Listing I)
    (G : ∀ i, Tracks.Graph (M.At i)) (hG : ∀ i a b, M.near i a b ↔ (G i).near a b)
    (vs : ∀ i, Listing (M.At i)) (es : ∀ i, Listing (G i).E)
    (some : ∀ i, 0 < (vs i).all.length) (size : I → Nat)
    (cost : ∀ i, size i = (vs i).all.length + (es i).all.length ∨
      ((G i).NoTriangle ∧ size i = (vs i).all.length)) :
    ∃ (B : Type) (N : PairGates.Machine B) (bars : Listing B) (r : (B → Nat) → ∀ i, M.At i),
      Same (table N) M.table r ∧ (∀ b, N.top b ≤ 2) ∧
      bars.all.length = 2 * total size parts.all := by
  obtain ⟨B, K, bars, r, S, straight, count⟩ :=
    Tracks.straight_bars M parts G hG vs es some size cost
  -- a pose of the old machine
  have vert : ∀ i, ∃ _ : M.At i, True := fun i => by
    have := some i
    cases e : (vs i).all with
    | nil => rw [e] at this; exact absurd this (by simp)
    | cons v _ => exact ⟨v, trivial⟩
  let x0 : ∀ i, M.At i := fun i => Classical.choose (vert i)
  have double : ((bars.sum bars).all).length = 2 * total size parts.all := by
    show (bars.all.map _ ++ bars.all.map _).length = _
    rw [List.length_append, List.length_map, List.length_map, count]; omega
  have few : ∀ _ : B, (∀ x, M.table.ok x → x = x0) → ∃ (B : Type) (N : PairGates.Machine B)
      (bars : Listing B) (r : (B → Nat) → ∀ i, M.At i), Same (table N) M.table r ∧
      (∀ b, N.top b ≤ 2) ∧ bars.all.length = 2 * total size parts.all := by
    intro b0 one
    obtain ⟨N, S, low⟩ := one_pose x0 one (J := B ⊕ B) ⟨.inl b0, .inr b0, by simp⟩
    exact ⟨_, N, bars.sum bars, _, S, low, double⟩
  by_cases single : total size parts.all = 1
  · -- one part with one position
    have b0 : ∃ _ : B, True := by
      cases e : bars.all with
      | nil => rw [e] at count; simp at count; omega
      | cons b _ => exact ⟨b, trivial⟩
    obtain ⟨b0, _⟩ := b0
    refine few b0 fun x _ => funext fun i => ?_
    have a := Tracks.total_le (f := size) (parts.complete i)
    have len : (vs i).all.length = 1 := by
      have := cost i
      have := some i
      omega
    obtain ⟨v, hv⟩ : ∃ v, (vs i).all = [v] := by
      cases e : (vs i).all with
      | nil => rw [e] at len; simp at len
      | cons v l =>
        cases l with
        | nil => exact ⟨v, rfl⟩
        | cons _ _ => rw [e] at len; simp at len
    have a := (vs i).complete (x i)
    have b := (vs i).complete (x0 i)
    rw [hv] at a b
    rw [List.mem_singleton.1 a, List.mem_singleton.1 b]
  have other : ∀ b : B, ∃ b', b ≠ b' := fun b => another bars (by
    have : 0 < bars.all.length := List.length_pos.2 (List.ne_nil_of_mem (bars.complete b))
    omega) b
  by_cases poses : ∃ _ : ∀ b, K.At b, True
  · obtain ⟨p0, _⟩ := poses
    obtain ⟨place, h⟩ := Classical.axiomOfChoice straight
    have near := fun b => (h b).2.1
    have T := paired_tight K p0 (fun b => (h b).1) near
      (fun b => (h b).2.2) other
    obtain ⟨B', N, bars', r', S', low, count'⟩ := three_places (paired K place) bars
    refine ⟨B', N, bars', _, (S'.comp T.same).comp S, low, count'.trans ?_⟩
    show total (fun _ => max 1 (3 - 1)) bars.all = _
    rw [Tracks.total_const, count]
    rfl
  · have b0 : ∃ _ : B, True := Classical.byContradiction fun z =>
      poses ⟨fun b => absurd ⟨b, trivial⟩ z, trivial⟩
    obtain ⟨b0, _⟩ := b0
    refine few b0 fun x hx => ?_
    obtain ⟨p, _⟩ := S.fill x hx
    exact absurd ⟨p, trivial⟩ poses

end Graphs

end RelayCut
