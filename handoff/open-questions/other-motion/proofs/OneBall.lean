-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One ball in a tilted tray plays every finite puzzle.

Prepend `Motion.lean`.

A flat tray is made of square cells. Some cells are wall and the others are open. One ball lies in
it. The player tilts the tray to the left, to the right, down or up, and the ball rolls until a
wall stops it. Nothing else moves. The tray is painted with stripes, and the stripe in which the
ball rests is the position of the puzzle.

What is proved:

* `one_ball`. For every puzzle with finitely many positions, also with one-way moves, there is such
  a tray that is the puzzle. It shows every position. From every place where the ball can come to
  rest, the plays in which the stripe changes exactly k times lead exactly to the positions that
  the puzzle reaches with k moves. All four tilts are allowed at all times, and useless or silly
  tilts are covered too. There is no latch and no hidden part.
* `few_tilts`. With N positions each move takes at most 4 N + 6 tilts, from every resting place of
  its first position. Nothing that is seen changes before the last of them.
* `size_of_tray`. The tray has 10 N - 1 by 8 N - 1 cells, and walls around them.
* `door_iff` and `only_doors`. All puzzles with N positions use the same tray. Only one cell for
  each ordered pair of positions, its door, differs. The door is open exactly when the puzzle has
  this move.
* `tray_small`. The tray does nothing that a finite mechanism can't do.
* `hand_reverses`. Let the tray lie flat and push the ball by hand from cell to cell, so that it can
  stop anywhere. Then no tray and no painting gives a puzzle with a one-way move. So the one-way
  moves come from the rolling.

How the tray works. Each position p has a lane, three cells high, that runs from left to right.
Each position q has a shaft, a straight corridor from the top of the tray to the bottom. Both ends
of the shaft belong to q. Where the lane of p crosses the shaft of q, the ball just rolls across.
But behind an open door the ball stops inside the shaft, because there is a wall on the other side.
It still rests in the stripe of p. From there both up and down lead to an end of the shaft, and so
to q. Only left leads back into the lane. This is the one-way move. From both ends of the shaft
corridors lead back to the start of the lane of q. In the lane the ball can go around forever and
passes all its doors. Between two doors it has to stop at a fork, where up leads to the door and
down leads on. So it never has to take a door, and it misses none.

What was known. Fekete, Friemel, Kramer, Reinhardt, Rieck and Scheffer, Tilt Automata (2026,
https://arxiv.org/abs/2603.02796), section 4, build flat trays of quadratic size in which one ball
follows a finite automaton with two letters, with four tilts for each letter. They also treat all
other rows of tilts that lead from one marked cell to another. An automaton has exactly two arrows
from each state, and only the marked cells count there. Here each position may have any number of
moves or none, every resting place counts, and the count is the number of visible changes. A
targeted search found no earlier source for this form. That is not a proof that none exists.

What is not covered. The ball is a point that fills one cell. It rolls until it is stopped, and the
next tilt comes only after it rests. Bouncing, friction, diagonal tilts, holes and a ball that is
stopped half way by a quick hand are not modelled. The last one matters. Each lane crosses every
shaft, so a player who changes the tilt while the ball passes a crossing can enter a shaft without
a door. A place counts as a resting place if the ball can roll there from another open cell. The
bound on the tilts is not claimed to be the best one for every tray.
-/

namespace OneBall
open Motion

/-! ### A ball on a tilted tray -/

/-- The four tilts. -/
inductive Tilt | left | right | down | up

def Tilt.dx : Tilt → Int
  | left => -1 | right => 1 | down => 0 | up => 0

def Tilt.dy : Tilt → Int
  | left => 0 | right => 0 | down => -1 | up => 1

/-- The ball rolls from the cell `(x, y)` through `n` open cells until the next cell is blocked.
It rests at `(x', y')`. For `n = 0` a wall holds it where it is. -/
def Rolls (Free : Int → Int → Prop) (t : Tilt) (x y x' y' : Int) : Prop :=
  ∃ n : Nat, x' = x + n * t.dx ∧ y' = y + n * t.dy ∧
    (∀ m : Nat, m < n → Free (x + (m + 1) * t.dx) (y + (m + 1) * t.dy)) ∧
    ¬ Free (x' + t.dx) (y' + t.dy)

/-- A resting place. The ball has rolled there from another open cell. -/
def Rests (Free : Int → Int → Prop) (x y : Int) : Prop :=
  ∃ t a b, Free a b ∧ (a, b) ≠ (x, y) ∧ Rolls Free t a b x y

/-- The resting places of a tray. -/
structure Place (Free : Int → Int → Prop) where
  x : Int
  y : Int
  rests : Rests Free x y

/-- **The tilted tray as a mechanism.** One step is one tilt. All four tilts are always allowed,
also those that leave the ball where it is. -/
def tilted {P : Type} (Free : Int → Int → Prop) (look : Place Free → P) : Mech P :=
  ⟨Place Free, fun a b => ∃ t, Rolls Free t a.x a.y b.x b.y, look⟩

/-- The same kind of tray lies flat and the ball is pushed by hand, one cell at a time. It may stop
at every open cell. -/
def byHand {P : Type} (Free : Int → Int → Prop) (look : {c : Int × Int // Free c.1 c.2} → P) :
    Mech P :=
  ⟨{c : Int × Int // Free c.1 c.2},
    fun a b => ∃ t : Tilt, (b.1.1 = a.1.1 + t.dx ∧ b.1.2 = a.1.2 + t.dy) , look⟩

/-- A tilt has one result. -/
theorem Rolls.unique {Free t x y a b a' b'} (h : Rolls Free t x y a b)
    (h' : Rolls Free t x y a' b') : a = a' ∧ b = b' := by
  obtain ⟨n, e, f, o, w⟩ := h
  obtain ⟨n', e', f', o', w'⟩ := h'
  have : n = n' := by
    rcases Nat.lt_trichotomy n n' with l | l | l
    · refine absurd (o' n l) ?_
      rw [e, f] at w
      cases t <;> simp only [Tilt.dx, Tilt.dy] at w ⊢ <;> intro h <;> apply w <;>
        refine cast (congr (congrArg Free ?_) ?_) h <;> omega
    · exact l
    · refine absurd (o n' l) ?_
      rw [e', f'] at w'
      cases t <;> simp only [Tilt.dx, Tilt.dy] at w' ⊢ <;> intro h <;> apply w' <;>
        refine cast (congr (congrArg Free ?_) ?_) h <;> omega
  subst this
  exact ⟨e.trans e'.symm, f.trans f'.symm⟩

/-! ### The tray of a puzzle -/

section tray

variable {N : Nat} (Z : Puzzle (Fin N))

/-- The corridors from left to right. `Row l r y` is the corridor at height `y` from `l` to `r`. -/
inductive Row : Int → Int → Int → Prop
  | top (q : Int) : 0 ≤ q → q < N → Row (-2 - 2 * q) (6 * q + 2) (6 * N - 2 - 2 * q)
  | foot (q : Int) : 0 ≤ q → q < N → Row (6 * q + 2) (8 * N - 2 - 2 * q) (-2 - 2 * q)
  | first (q : Int) : 0 ≤ q → q < N → Row (-2 - 2 * q) 0 (4 * q + 1)
  | next (q i : Int) : 0 ≤ q → q < N → 0 ≤ i → i + 1 < N →
      Row (6 * i + 4) (6 * i + 6) (4 * q + 1)
  | last (q : Int) : 0 ≤ q → q < N → Row (6 * N - 2) (8 * N - 2 - 2 * q) (4 * q + 1)
  | low (q i : Int) : 0 ≤ q → q < N → 0 ≤ i → i < N → Row (6 * i) (6 * i + 4) (4 * q)
  | door (p q : Fin N) : Z.move p q →
      Row (6 * (q.val : Int)) (6 * (q.val : Int) + 2) (4 * (p.val : Int) + 2)

/-- The corridors up and down. `Col x b t` is the corridor at `x` from height `b` to `t`. -/
inductive Col (N : Nat) : Int → Int → Int → Prop
  | shaft (q : Int) : 0 ≤ q → q < N → Col N (6 * q + 2) (-2 - 2 * q) (6 * N - 2 - 2 * q)
  | left (q : Int) : 0 ≤ q → q < N → Col N (-2 - 2 * q) (4 * q + 1) (6 * N - 2 - 2 * q)
  | right (q : Int) : 0 ≤ q → q < N → Col N (8 * N - 2 - 2 * q) (-2 - 2 * q) (4 * q + 1)
  | fork (q i : Int) : 0 ≤ q → q < N → 0 ≤ i → i < N → Col N (6 * i) (4 * q) (4 * q + 2)
  | rise (q i : Int) : 0 ≤ q → q < N → 0 ≤ i → i < N → Col N (6 * i + 4) (4 * q) (4 * q + 1)

/-- The open cells of the tray. All other cells are wall. -/
def Free (x y : Int) : Prop :=
  (∃ l r, Row Z l r y ∧ l ≤ x ∧ x ≤ r) ∨ ∃ b t, Col N x b t ∧ b ≤ y ∧ y ≤ t

/-- The places where the ball can rest while the tray shows `p`. -/
inductive Stop : Int → Int → Int → Prop
  | top (p : Int) : 0 ≤ p → p < N → Stop p (6 * p + 2) (6 * N - 2 - 2 * p)
  | corner (p : Int) : 0 ≤ p → p < N → Stop p (-2 - 2 * p) (6 * N - 2 - 2 * p)
  | start (p : Int) : 0 ≤ p → p < N → Stop p (-2 - 2 * p) (4 * p + 1)
  | foot (p : Int) : 0 ≤ p → p < N → Stop p (6 * p + 2) (-2 - 2 * p)
  | turn (p : Int) : 0 ≤ p → p < N → Stop p (8 * N - 2 - 2 * p) (-2 - 2 * p)
  | finish (p : Int) : 0 ≤ p → p < N → Stop p (8 * N - 2 - 2 * p) (4 * p + 1)
  | fork (p i : Int) : 0 ≤ p → p < N → 0 ≤ i → i < N → Stop p (6 * i) (4 * p + 1)
  | over (p i : Int) : 0 ≤ p → p < N → 0 ≤ i → i < N → Stop p (6 * i) (4 * p + 2)
  | under (p i : Int) : 0 ≤ p → p < N → 0 ≤ i → i < N → Stop p (6 * i) (4 * p)
  | lift (p i : Int) : 0 ≤ p → p < N → 0 ≤ i → i < N → Stop p (6 * i + 4) (4 * p)
  | ledge (p i : Int) : 0 ≤ p → p < N → 0 ≤ i → i < N → Stop p (6 * i + 4) (4 * p + 1)
  | door (p q : Fin N) : Z.move p q →
      Stop p.val (6 * (q.val : Int) + 2) (4 * (p.val : Int) + 2)

/-- The painted stripes of the tray. The position can be read from the height alone. -/
def stripe (N : Nat) (y : Int) : Int :=
  if y < 0 then (-2 - y) / 2 else if y < 4 * N then y / 4 else (6 * N - 2 - y) / 2

variable {Z}

theorem Stop.stripe {p x y : Int} (h : Stop Z p x y) : 0 ≤ p ∧ p < N ∧ stripe N y = p := by
  unfold OneBall.stripe
  cases h with
  | door p q _ => have := p.isLt; have := q.isLt; split <;> (try split) <;> omega
  | _ => split <;> (try split) <;> omega

/-! No two corridors touch side by side or end to end. They only cross. -/

theorem row_row {l r y l' r' y' : Int} (h : Row Z l r y) (k : Row Z l' r' y') (e : y' = y)
    (a : l' ≤ r + 1) (b : l ≤ r' + 1) : l' = l ∧ r' = r := by
  cases h <;> cases k <;> omega

theorem col_col {x b t x' b' t' : Int} (h : Col N x b t) (k : Col N x' b' t') (e : x' = x)
    (a : b' ≤ t + 1) (c : b ≤ t' + 1) : b' = b ∧ t' = t := by
  cases h <;> cases k <;> omega

theorem row_col {l r y x b t : Int} (h : Row Z l r y) (k : Col N x b t) :
    (b ≤ y → y ≤ t → x ≠ l - 1 ∧ x ≠ r + 1) ∧ (l ≤ x → x ≤ r → y ≠ b - 1 ∧ y ≠ t + 1) := by
  cases h with
  | door p q _ => have := p.isLt; have := q.isLt; cases k <;> omega
  | _ => cases k <;> omega

theorem col_beside {x b t x' b' t' y : Int} (h : Col N x b t) (k : Col N x' b' t')
    (e : x' = x + 1) (a : b ≤ y ∧ y ≤ t) (c : b' ≤ y ∧ y ≤ t') : False := by
  cases h <;> cases k <;> omega

/-- Two corridors run side by side for one cell only, and there a third one joins them. -/
theorem row_beside {l r y l' r' y' x : Int} (h : Row Z l r y) (k : Row Z l' r' y')
    (e : y' = y + 1) (a : l ≤ x ∧ x ≤ r) (c : l' ≤ x ∧ x ≤ r') :
    ∃ b t, Col N x b t ∧ b ≤ y ∧ y + 1 ≤ t := by
  have key : (∃ q i : Int, 0 ≤ q ∧ q < N ∧ 0 ≤ i ∧ i < N ∧ x = 6 * i ∧ 4 * q ≤ y ∧ y ≤ 4 * q + 1) ∨
      ∃ q i : Int, 0 ≤ q ∧ q < N ∧ 0 ≤ i ∧ i < N ∧ x = 6 * i + 4 ∧ y = 4 * q := by
    cases h with
    | low q i _ _ _ _ =>
      by_cases f : x = 6 * i
      · exact .inl ⟨q, i, by omega, by omega, by omega, by omega, f, by omega, by omega⟩
      · refine .inr ⟨q, i, by omega, by omega, by omega, by omega, ?_, rfl⟩
        cases k <;> omega
    | _ =>
      cases k with
      | door p q _ =>
        have := p.isLt
        have := q.isLt
        exact .inl ⟨p.val, q.val, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega⟩
      | _ => omega
  rcases key with ⟨q, i, h1, h2, h3, h4, e, _, _⟩ | ⟨q, i, h1, h2, h3, h4, e, _⟩
  · subst e; exact ⟨_, _, .fork q i h1 h2 h3 h4, by omega, by omega⟩
  · subst e; exact ⟨_, _, .rise q i h1 h2 h3 h4, by omega, by omega⟩

theorem Row.ends {l r y : Int} (h : Row Z l r y) : l < r ∧ ¬ Free Z (l - 1) y ∧
    ¬ Free Z (r + 1) y := by
  have lt : l < r := by cases h <;> omega
  refine ⟨lt, ?_, ?_⟩
  · rintro (⟨l', r', k, a, b⟩ | ⟨b, t, k, c, d⟩)
    · have := row_row h k rfl (by omega) (by omega); omega
    · exact ((row_col h k).1 c d).1 rfl
  · rintro (⟨l', r', k, a, b⟩ | ⟨b, t, k, c, d⟩)
    · have := row_row h k rfl (by omega) (by omega); omega
    · exact ((row_col h k).1 c d).2 rfl

theorem Col.ends {x b t : Int} (h : Col N x b t) : b < t ∧ ¬ Free Z x (b - 1) ∧
    ¬ Free Z x (t + 1) := by
  have lt : b < t := by cases h <;> omega
  refine ⟨lt, ?_, ?_⟩
  · rintro (⟨l, r, k, c, d⟩ | ⟨b', t', k, c, d⟩)
    · exact ((row_col k h).2 c d).1 rfl
    · have := col_col h k rfl (by omega) (by omega); omega
  · rintro (⟨l, r, k, c, d⟩ | ⟨b', t', k, c, d⟩)
    · exact ((row_col k h).2 c d).2 rfl
    · have := col_col h k rfl (by omega) (by omega); omega

/-- Two open cells side by side lie in one corridor. -/
theorem side {x y : Int} (h : Free Z x y) (k : Free Z (x + 1) y) :
    ∃ l r, Row Z l r y ∧ l ≤ x ∧ x + 1 ≤ r := by
  rcases h with ⟨l, r, h, a, b⟩ | ⟨b, t, h, a⟩
  · refine ⟨l, r, h, a, Int.not_lt.1 fun lt => h.ends.2.2 ?_⟩
    have : r = x := by omega
    exact this ▸ k
  · rcases k with ⟨l, r, k, c, d⟩ | ⟨b', t', k, c⟩
    · refine ⟨l, r, k, Int.not_lt.1 fun lt => k.ends.2.1 ?_, d⟩
      have : l - 1 = x := by omega
      exact this ▸ .inr ⟨b, t, h, a⟩
    · exact (col_beside h k rfl a c).elim

/-- Two open cells above each other lie in one corridor. -/
theorem above {x y : Int} (h : Free Z x y) (k : Free Z x (y + 1)) :
    ∃ b t, Col N x b t ∧ b ≤ y ∧ y + 1 ≤ t := by
  rcases h with ⟨l, r, h, a⟩ | ⟨b, t, h, a, c⟩
  · rcases k with ⟨l', r', k, c⟩ | ⟨b, t, k, c, d⟩
    · exact row_beside h k rfl a c
    · refine ⟨b, t, k, Int.not_lt.1 fun lt => (k.ends (Z := Z)).2.1 ?_, d⟩
      have : b - 1 = y := by omega
      exact this ▸ .inl ⟨l, r, h, a⟩
  · refine ⟨b, t, h, a, Int.not_lt.1 fun lt => (h.ends (Z := Z)).2.2 ?_⟩
    have : t = y := by omega
    exact this ▸ k

theorem Row.stops {l r y : Int} (h : Row Z l r y) :
    (∃ p, Stop Z p l y) ∧ ∃ p, Stop Z p r y := by
  cases h with
  | top q a b => exact ⟨⟨q, .corner q a b⟩, q, .top q a b⟩
  | foot q a b => exact ⟨⟨q, .foot q a b⟩, q, .turn q a b⟩
  | first q a b => exact ⟨⟨q, .start q a b⟩, q, .fork q 0 a b (by omega) (by omega)⟩
  | next q i a b c d =>
    refine ⟨⟨q, .ledge q i a b c (by omega)⟩, q, ?_⟩
    have e : 6 * i + 6 = 6 * (i + 1) := by omega
    exact e ▸ .fork q (i + 1) a b (by omega) d
  | last q a b =>
    refine ⟨⟨q, ?_⟩, q, .finish q a b⟩
    have e : 6 * (N : Int) - 2 = 6 * (N - 1) + 4 := by omega
    exact e ▸ .ledge q (N - 1) a b (by omega) (by omega)
  | low q i a b c d => exact ⟨⟨q, .under q i a b c d⟩, q, .lift q i a b c d⟩
  | door p q m =>
    have := p.isLt
    have := q.isLt
    exact ⟨⟨p.val, .over _ _ (by omega) (by omega) (by omega) (by omega)⟩, p.val, .door p q m⟩

theorem Col.stops {x b t : Int} (h : Col N x b t) :
    (∃ p, Stop Z p x b) ∧ ∃ p, Stop Z p x t := by
  cases h with
  | shaft q a b => exact ⟨⟨q, .foot q a b⟩, q, .top q a b⟩
  | left q a b => exact ⟨⟨q, .start q a b⟩, q, .corner q a b⟩
  | right q a b => exact ⟨⟨q, .turn q a b⟩, q, .finish q a b⟩
  | fork q i a b c d => exact ⟨⟨q, .under q i a b c d⟩, q, .over q i a b c d⟩
  | rise q i a b c d => exact ⟨⟨q, .lift q i a b c d⟩, q, .ledge q i a b c d⟩

/-! ### Where a tilt leads -/

theorem Row.right {l r y x : Int} (h : Row Z l r y) (a : l ≤ x) (b : x ≤ r) :
    Rolls (Free Z) .right x y r y := by
  have n := Int.toNat_of_nonneg (a := r - x) (by omega)
  refine ⟨(r - x).toNat, ?_, ?_, fun m lt => .inl ⟨l, r, ?_⟩, ?_⟩ <;> simp only [Tilt.dx, Tilt.dy]
  · omega
  · omega
  · have e : y + ((m : Int) + 1) * 0 = y := by omega
    exact ⟨e.symm ▸ h, by omega, by omega⟩
  · have e : y + 0 = y := by omega
    exact e.symm ▸ h.ends.2.2

theorem Row.left {l r y x : Int} (h : Row Z l r y) (a : l ≤ x) (b : x ≤ r) :
    Rolls (Free Z) .left x y l y := by
  have n := Int.toNat_of_nonneg (a := x - l) (by omega)
  refine ⟨(x - l).toNat, ?_, ?_, fun m lt => .inl ⟨l, r, ?_⟩, ?_⟩ <;> simp only [Tilt.dx, Tilt.dy]
  · omega
  · omega
  · have e : y + ((m : Int) + 1) * 0 = y := by omega
    exact ⟨e.symm ▸ h, by omega, by omega⟩
  · have e : y + 0 = y := by omega
    exact e.symm ▸ h.ends.2.1

theorem Col.up {x b t y : Int} (h : Col N x b t) (a : b ≤ y) (c : y ≤ t) :
    Rolls (Free Z) .up x y x t := by
  have n := Int.toNat_of_nonneg (a := t - y) (by omega)
  refine ⟨(t - y).toNat, ?_, ?_, fun m lt => .inr ⟨b, t, ?_⟩, ?_⟩ <;> simp only [Tilt.dx, Tilt.dy]
  · omega
  · omega
  · have e : x + ((m : Int) + 1) * 0 = x := by omega
    exact ⟨e.symm ▸ h, by omega, by omega⟩
  · have e : x + 0 = x := by omega
    exact e.symm ▸ h.ends.2.2

theorem Col.down {x b t y : Int} (h : Col N x b t) (a : b ≤ y) (c : y ≤ t) :
    Rolls (Free Z) .down x y x b := by
  have n := Int.toNat_of_nonneg (a := y - b) (by omega)
  refine ⟨(y - b).toNat, ?_, ?_, fun m lt => .inr ⟨b, t, ?_⟩, ?_⟩ <;> simp only [Tilt.dx, Tilt.dy]
  · omega
  · omega
  · have e : x + ((m : Int) + 1) * 0 = x := by omega
    exact ⟨e.symm ▸ h, by omega, by omega⟩
  · have e : x + 0 = x := by omega
    exact e.symm ▸ h.ends.2.1

/-- A tilt from an open cell leaves the ball there or takes it to an end of a corridor through this
cell. -/
theorem roll_cases {t : Tilt} {x y x' y' : Int} (o : Free Z x y) (h : Rolls (Free Z) t x y x' y') :
    (x' = x ∧ y' = y) ∨
    (∃ l r, Row Z l r y ∧ y' = y ∧ (x' = l ∨ x' = r)) ∨
    ∃ b u, Col N x b u ∧ b ≤ y ∧ y ≤ u ∧ x' = x ∧ (y' = b ∨ y' = u) := by
  have h' := h
  obtain ⟨n, e, f, all, -⟩ := h
  cases n with
  | zero => left; constructor <;> omega
  | succ n =>
    right
    have o' := all 0 (by omega)
    cases t <;> simp only [Tilt.dx, Tilt.dy] at o'
    · left
      have e1 : x + ((0 : Nat) + 1) * -1 = x - 1 := by omega
      have e2 : y + ((0 : Nat) + 1) * 0 = y := by omega
      rw [e1, e2] at o'
      obtain ⟨l, r, k, a, b⟩ := side o' (by rwa [Int.sub_add_cancel])
      have := h'.unique (k.left (by omega) (by omega))
      exact ⟨l, r, k, this.2, .inl this.1⟩
    · left
      have e1 : x + ((0 : Nat) + 1) * 1 = x + 1 := by omega
      have e2 : y + ((0 : Nat) + 1) * 0 = y := by omega
      rw [e1, e2] at o'
      obtain ⟨l, r, k, a, b⟩ := side o o'
      have := h'.unique (k.right (by omega) (by omega))
      exact ⟨l, r, k, this.2, .inr this.1⟩
    · right
      have e1 : y + ((0 : Nat) + 1) * -1 = y - 1 := by omega
      have e2 : x + ((0 : Nat) + 1) * 0 = x := by omega
      rw [e1, e2] at o'
      obtain ⟨b, u, k, a, c⟩ := above o' (by rwa [Int.sub_add_cancel])
      have := h'.unique (k.down (by omega) (by omega))
      exact ⟨b, u, k, by omega, by omega, this.1, .inl this.2⟩
    · right
      have e1 : y + ((0 : Nat) + 1) * 1 = y + 1 := by omega
      have e2 : x + ((0 : Nat) + 1) * 0 = x := by omega
      rw [e1, e2] at o'
      obtain ⟨b, u, k, a, c⟩ := above o o'
      have := h'.unique (k.up (by omega) (by omega))
      exact ⟨b, u, k, by omega, by omega, this.1, .inr this.2⟩

theorem rests_stop {x y : Int} (h : Rests (Free Z) x y) : ∃ p, Stop Z p x y := by
  obtain ⟨t, a, b, o, ne, h⟩ := h
  rcases roll_cases o h with ⟨e, f⟩ | ⟨l, r, k, e, f⟩ | ⟨c, u, k, _, _, e, f⟩
  · exact absurd (by rw [e, f]) ne
  · subst e
    rcases f with f | f <;> subst f
    · exact k.stops.1
    · exact k.stops.2
  · subst e
    rcases f with f | f <;> subst f
    · exact k.stops.1
    · exact k.stops.2

theorem Stop.free {p x y : Int} (h : Stop Z p x y) : Free Z x y := by
  cases h with
  | top _ a b => exact .inr ⟨_, _, .shaft _ a b, by omega, by omega⟩
  | corner _ a b => exact .inr ⟨_, _, .left _ a b, by omega, by omega⟩
  | start _ a b => exact .inr ⟨_, _, .left _ a b, by omega, by omega⟩
  | foot _ a b => exact .inr ⟨_, _, .shaft _ a b, by omega, by omega⟩
  | turn _ a b => exact .inr ⟨_, _, .right _ a b, by omega, by omega⟩
  | finish _ a b => exact .inr ⟨_, _, .right _ a b, by omega, by omega⟩
  | fork _ i a b c d => exact .inr ⟨_, _, .fork _ i a b c d, by omega, by omega⟩
  | over _ i a b c d => exact .inr ⟨_, _, .fork _ i a b c d, by omega, by omega⟩
  | under _ i a b c d => exact .inr ⟨_, _, .fork _ i a b c d, by omega, by omega⟩
  | lift _ i a b c d => exact .inr ⟨_, _, .rise _ i a b c d, by omega, by omega⟩
  | ledge _ i a b c d => exact .inr ⟨_, _, .rise _ i a b c d, by omega, by omega⟩
  | door p q m => exact .inl ⟨_, _, .door p q m, by omega, by omega⟩

/-- A tilt from a resting place keeps the stripe or follows a move of the puzzle. -/
theorem sound {t : Tilt} {p x y x' y' p' : Int} (s : Stop Z p x y)
    (h : Rolls (Free Z) t x y x' y') (s' : Stop Z p' x' y') :
    p' = p ∨ ∃ a b : Fin N, Z.move a b ∧ p = a.val ∧ p' = b.val := by
  have i := s.stripe
  have i' := s'.stripe
  rcases roll_cases s.free h with ⟨_, f⟩ | ⟨l, r, k, f, _⟩ | ⟨c, u, k, ge, le, e, f⟩
  · left; rw [f] at i'; omega
  · left; rw [f] at i'; omega
  · subst e
    clear h i
    generalize ex : x' = X at s
    have i' := i'.2.2
    unfold OneBall.stripe at i'
    have := s'.stripe
    cases s with
    | door a b m =>
      right
      refine ⟨a, b, m, rfl, ?_⟩
      have := a.isLt
      have := b.isLt
      cases k <;> split at i' <;> (try split at i') <;> omega
    | _ =>
      left
      cases k <;> split at i' <;> (try split at i') <;> omega

/-! ### The round through all resting places of one stripe -/

/-- `Tour Z p k x y a b`. The ball gets from `(x, y)` to `(a, b)` with `k` tilts, and every resting
place on the way belongs to `p`. -/
inductive Tour (Z : Puzzle (Fin N)) (p x y : Int) : Nat → Int → Int → Prop
  | stay : Tour Z p x y 0 x y
  | tilt {k a b c d t} : Tour Z p x y k a b → Rolls (Free Z) t a b c d → Stop Z p c d →
      Tour Z p x y (k + 1) c d

theorem Tour.one {p x y a b : Int} {t : Tilt} (h : Rolls (Free Z) t x y a b) (s : Stop Z p a b) :
    Tour Z p x y 1 a b := .tilt .stay h s

theorem Tour.trans {p x y a b c d : Int} {k m : Nat} (h : Tour Z p x y k a b)
    (g : Tour Z p a b m c d) : Tour Z p x y (k + m) c d := by
  induction g with
  | stay => exact h
  | tilt _ r s ih => exact .tilt ih r s

section round

variable {p i : Int} (a : 0 ≤ p) (b : p < N)
include a b

theorem corner_start : Tour Z p (-2 - 2 * p) (6 * N - 2 - 2 * p) 1 (-2 - 2 * p) (4 * p + 1) :=
  .one ((Col.left p a b).down (by omega) (by omega)) (.start p a b)

theorem top_start : Tour Z p (6 * p + 2) (6 * N - 2 - 2 * p) 2 (-2 - 2 * p) (4 * p + 1) :=
  .trans (.one ((Row.top p a b).left (by omega) (by omega)) (.corner p a b)) (corner_start a b)

theorem foot_start : Tour Z p (6 * p + 2) (-2 - 2 * p) 3 (-2 - 2 * p) (4 * p + 1) :=
  .trans (.one ((Col.shaft p a b).up (by omega) (by omega)) (.top p a b)) (top_start a b)

theorem turn_start : Tour Z p (8 * N - 2 - 2 * p) (-2 - 2 * p) 4 (-2 - 2 * p) (4 * p + 1) :=
  .trans (.one ((Row.foot p a b).left (by omega) (by omega)) (.foot p a b)) (foot_start a b)

theorem finish_start : Tour Z p (8 * N - 2 - 2 * p) (4 * p + 1) 5 (-2 - 2 * p) (4 * p + 1) :=
  .trans (.one ((Col.right p a b).down (by omega) (by omega)) (.turn p a b)) (turn_start a b)

theorem start_fork : Tour Z p (-2 - 2 * p) (4 * p + 1) 1 (6 * 0) (4 * p + 1) :=
  .one ((Row.first p a b).right (by omega) (by omega)) (.fork p 0 a b (by omega) (by omega))

theorem ledge_finish : Tour Z p (6 * (N - 1) + 4) (4 * p + 1) 1 (8 * N - 2 - 2 * p) (4 * p + 1) :=
  .one ((Row.last p a b).right (by omega) (by omega)) (.finish p a b)

theorem ledge_fork (c : 0 ≤ i) (d : i + 1 < N) :
    Tour Z p (6 * i + 4) (4 * p + 1) 1 (6 * (i + 1)) (4 * p + 1) := by
  have e : 6 * i + 6 = 6 * (i + 1) := by omega
  exact .one (e ▸ (Row.next p i a b c d).right (by omega) (by omega))
    (.fork p (i + 1) a b (by omega) d)

variable (c : 0 ≤ i) (d : i < N)
include c d

theorem lift_ledge : Tour Z p (6 * i + 4) (4 * p) 1 (6 * i + 4) (4 * p + 1) :=
  .one ((Col.rise p i a b c d).up (by omega) (by omega)) (.ledge p i a b c d)

theorem under_ledge : Tour Z p (6 * i) (4 * p) 2 (6 * i + 4) (4 * p + 1) :=
  .trans (.one ((Row.low p i a b c d).right (by omega) (by omega)) (.lift p i a b c d))
    (lift_ledge a b c d)

theorem fork_ledge {y : Int} (l : 4 * p ≤ y) (u : y ≤ 4 * p + 2) :
    Tour Z p (6 * i) y 3 (6 * i + 4) (4 * p + 1) :=
  .trans (.one ((Col.fork p i a b c d).down l u) (.under p i a b c d)) (under_ledge a b c d)

theorem fork_over {y : Int} (l : 4 * p ≤ y) (u : y ≤ 4 * p + 2) :
    Tour Z p (6 * i) y 1 (6 * i) (4 * p + 2) :=
  .one ((Col.fork p i a b c d).up l u) (.over p i a b c d)

theorem lift_over : Tour Z p (6 * i + 4) (4 * p) 2 (6 * i) (4 * p + 2) :=
  .trans (.one ((Row.low p i a b c d).left (by omega) (by omega)) (.under p i a b c d))
    (fork_over a b c d (by omega) (by omega))

theorem ledge_over : Tour Z p (6 * i + 4) (4 * p + 1) 3 (6 * i) (4 * p + 2) :=
  .trans (.one ((Col.rise p i a b c d).down (by omega) (by omega)) (.lift p i a b c d))
    (lift_over a b c d)

end round

/-- From the fork for `i` the ball gets to every later fork, four tilts each. -/
theorem fork_fork {p i : Int} (a : 0 ≤ p) (b : p < N) (c : 0 ≤ i) (n : Nat) (d : i + n < N) :
    Tour Z p (6 * i) (4 * p + 1) (4 * n) (6 * (i + n)) (4 * p + 1) := by
  induction n with
  | zero =>
    have e : i + ((0 : Nat) : Int) = i := by omega
    rw [e]
    exact .stay
  | succ n ih =>
    have e : i + ((n + 1 : Nat) : Int) = i + n + 1 := by omega
    rw [e]
    exact ((ih (by omega)).trans (fork_ledge a b (by omega) (by omega) (by omega) (by omega))).trans
      (ledge_fork a b (by omega) (by omega))

/-- From every ledge the ball gets back to the start of the lane. -/
theorem ledge_start {p : Int} (a : 0 ≤ p) (b : p < N) {i : Int} (c : 0 ≤ i) (d : i < N) :
    ∃ k : Nat, (k : Int) ≤ 4 * (N - i) + 2 ∧
      Tour Z p (6 * i + 4) (4 * p + 1) k (-2 - 2 * p) (4 * p + 1) := by
  by_cases last : i + 1 < N
  · have n := Int.toNat_of_nonneg (a := N - 1 - (i + 1)) (by omega)
    have f := fork_fork (Z := Z) a b (i := i + 1) (by omega) (N - 1 - (i + 1)).toNat (by omega)
    have e : i + 1 + ((N - 1 - (i + 1)).toNat : Int) = N - 1 := by omega
    rw [e] at f
    refine ⟨_, ?_, (((ledge_fork a b c last).trans f).trans (fork_ledge a b (by omega) (by omega)
      (by omega) (by omega))).trans ((ledge_finish a b).trans (finish_start a b))⟩
    omega
  · have e : i = N - 1 := by omega
    subst e
    exact ⟨_, by omega, (ledge_finish a b).trans (finish_start a b)⟩

/-- From the start of the lane to the place over the fork for `j`. -/
theorem start_over {p j : Int} (a : 0 ≤ p) (b : p < N) (c : 0 ≤ j) (d : j < N) :
    ∃ k : Nat, (k : Int) = 4 * j + 2 ∧
      Tour Z p (-2 - 2 * p) (4 * p + 1) k (6 * j) (4 * p + 2) := by
  have n := Int.toNat_of_nonneg c
  have f := fork_fork (Z := Z) a b (i := 0) (by omega) j.toNat (by omega)
  have e : 0 + (j.toNat : Int) = j := by omega
  rw [e] at f
  exact ⟨_, by omega, ((start_fork a b).trans f).trans (fork_over a b c d (by omega) (by omega))⟩

/-- A place that belongs to the fork for `i` is at most four tilts before the ledge of `i`, and at
most three tilts from the place over this fork. -/
theorem round {p i j x y : Int} {k m : Nat} (a : 0 ≤ p) (b : p < N) (c : 0 ≤ i) (d : i < N)
    (c' : 0 ≤ j) (d' : j < N) (h : Tour Z p x y k (6 * i + 4) (4 * p + 1)) (hk : k ≤ 4)
    (g : Tour Z p x y m (6 * i) (4 * p + 2)) (hm : m ≤ 3) :
    ∃ k : Nat, k ≤ 4 * N + 4 ∧ Tour Z p x y k (6 * j) (4 * p + 2) := by
  rcases Int.lt_trichotomy i j with l | l | l
  · have n := Int.toNat_of_nonneg (a := j - (i + 1)) (by omega)
    have f := fork_fork (Z := Z) a b (i := i + 1) (by omega) (j - (i + 1)).toNat (by omega)
    have e : i + 1 + ((j - (i + 1)).toNat : Int) = j := by omega
    rw [e] at f
    exact ⟨_, by omega, ((h.trans (ledge_fork a b c (by omega))).trans f).trans
      (fork_over a b c' d' (by omega) (by omega))⟩
  · subst l
    exact ⟨m, by omega, g⟩
  · obtain ⟨k1, h1, t1⟩ := ledge_start (Z := Z) a b c d
    obtain ⟨k2, h2, t2⟩ := start_over (Z := Z) a b c' d'
    exact ⟨_, by omega, (h.trans t1).trans t2⟩

/-- From every resting place of `p` the ball gets to the place over every fork of `p`. -/
theorem Stop.to_over {p x y j : Int} (s : Stop Z p x y) (c' : 0 ≤ j) (d' : j < N) :
    ∃ k : Nat, k ≤ 4 * N + 4 ∧ Tour Z p x y k (6 * j) (4 * p + 2) := by
  have outer : ∀ {k}, k ≤ 5 → 0 ≤ p → p < N → Tour Z p x y k (-2 - 2 * p) (4 * p + 1) →
      ∃ k : Nat, k ≤ 4 * N + 4 ∧ Tour Z p x y k (6 * j) (4 * p + 2) := by
    intro k hk a b h
    obtain ⟨k2, h2, t2⟩ := start_over (Z := Z) a b c' d'
    exact ⟨_, by omega, h.trans t2⟩
  cases s with
  | top _ a b => exact outer (by omega) a b (top_start a b)
  | corner _ a b => exact outer (by omega) a b (corner_start a b)
  | start _ a b => exact outer (Nat.zero_le _) a b .stay
  | foot _ a b => exact outer (by omega) a b (foot_start a b)
  | turn _ a b => exact outer (by omega) a b (turn_start a b)
  | finish _ a b => exact outer (by omega) a b (finish_start a b)
  | fork _ i a b c d =>
    exact round a b c d c' d' (fork_ledge a b c d (by omega) (by omega)) (by omega)
      (fork_over a b c d (by omega) (by omega)) (by omega)
  | over _ i a b c d =>
    exact round a b c d c' d' (fork_ledge a b c d (by omega) (by omega)) (by omega)
      .stay (by omega)
  | under _ i a b c d =>
    exact round a b c d c' d' (under_ledge a b c d) (by omega)
      (fork_over a b c d (by omega) (by omega)) (by omega)
  | lift _ i a b c d =>
    exact round a b c d c' d' (lift_ledge a b c d) (by omega) (lift_over a b c d) (by omega)
  | ledge _ i a b c d =>
    exact round a b c d c' d' .stay (by omega) (ledge_over a b c d) (by omega)
  | door p q m =>
    have a : 0 ≤ (p.val : Int) := by omega
    have b : (p.val : Int) < N := by have := p.isLt; omega
    have c : 0 ≤ (q.val : Int) := by omega
    have d : (q.val : Int) < N := by have := q.isLt; omega
    have h : Tour Z p.val (6 * (q.val : Int) + 2) (4 * (p.val : Int) + 2) 1
        (6 * (q.val : Int)) (4 * (p.val : Int) + 2) :=
      .one ((Row.door p q m).left (by omega) (by omega)) (.over _ _ a b c d)
    exact round a b c d c' d' (h.trans (fork_ledge a b c d (by omega) (by omega))) (by omega)
      h (by omega)

/-! ### The theorem -/

variable (Z)

/-- **The tray of a puzzle.** One ball, walls and four tilts. The player sees the stripe in which
the ball rests. -/
def ballTray : Mech (Fin N) :=
  tilted (Free Z) fun s => ⟨(stripe N s.y).toNat, by
    obtain ⟨p, h⟩ := rests_stop s.rests
    have := h.stripe
    have := Int.toNat_of_nonneg (a := stripe N s.y) (by omega)
    omega⟩

variable {Z}

theorem look_stop {s : Place (Free Z)} {p : Int} (h : Stop Z p s.x s.y) :
    (((ballTray Z).look s).val : Int) = p := by
  have := h.stripe
  show ((stripe N s.y).toNat : Int) = p
  exact (Int.toNat_of_nonneg (by omega)).trans this.2.2

theorem stop_look (s : Place (Free Z)) : Stop Z ((ballTray Z).look s).val s.x s.y := by
  obtain ⟨p, h⟩ := rests_stop s.rests
  rw [look_stop h]
  exact h

/-- Tilts that change nothing that is seen. -/
inductive Waits {P : Type} (M : Mech P) (a : M.State) : Nat → M.State → Prop
  | stay : Waits M a 0 a
  | tilt {k b c} : Waits M a k b → M.step b c → M.look c = M.look b → Waits M a (k + 1) c

theorem Waits.play {P : Type} {M : Mech P} {a b : M.State} {k : Nat} (h : Waits M a k b) :
    M.Play a 0 b := by
  induction h with
  | stay => exact .stay
  | tilt _ h e ih => exact .still ih h e

/-- A roll from a resting place ends in a resting place. -/
theorem go (s : Place (Free Z)) {t : Tilt} {x y : Int} (h : Rolls (Free Z) t s.x s.y x y) :
    ∃ u : Place (Free Z), u.x = x ∧ u.y = y ∧ (ballTray Z).step s u := by
  by_cases e : (s.x, s.y) = (x, y)
  · obtain ⟨e, f⟩ := Prod.mk.inj e
    refine ⟨s, e, f, t, ?_⟩
    rw [← e, ← f] at h
    exact h
  · obtain ⟨_, o⟩ := rests_stop s.rests
    exact ⟨⟨x, y, t, s.x, s.y, o.free, e, h⟩, rfl, rfl, t, h⟩

theorem Tour.waits (s : Place (Free Z)) {k : Nat} {a b : Int}
    (h : Tour Z ((ballTray Z).look s).val s.x s.y k a b) :
    ∃ u : Place (Free Z), u.x = a ∧ u.y = b ∧ Waits (ballTray Z) s k u := by
  induction h with
  | stay => exact ⟨s, rfl, rfl, .stay⟩
  | tilt _ r q ih =>
    obtain ⟨u, e, f, w⟩ := ih
    subst e f
    obtain ⟨v, e, f, st⟩ := go u r
    subst e f
    have hu := w.play.same rfl
    refine ⟨v, rfl, rfl, .tilt w st ?_⟩
    rw [hu]
    exact Fin.ext (by have := look_stop q; omega)

/-- **Every move of the puzzle takes at most `4 N + 6` tilts.** This holds from every resting place
of its first position, and nothing that is seen changes before the last tilt. -/
theorem few_tilts {p q : Fin N} (m : Z.move p q) (s : (ballTray Z).State)
    (e : (ballTray Z).look s = p) :
    ∃ k t u, k + 1 ≤ 4 * N + 6 ∧ Waits (ballTray Z) s k t ∧ (ballTray Z).step t u ∧
      (ballTray Z).look t = p ∧ (ballTray Z).look u = q := by
  have hq := q.isLt
  obtain ⟨k, hk, h⟩ := (stop_look s).to_over (j := q.val) (by omega) (by omega)
  rw [e] at h
  have h : Tour Z p.val s.x s.y (k + 1) (6 * (q.val : Int) + 2) (4 * (p.val : Int) + 2) :=
    h.trans (.one ((Row.door p q m).right (by omega) (by omega)) (.door p q m))
  rw [← e] at h
  obtain ⟨t, tx, ty, w⟩ := h.waits
  rw [e] at ty
  have r : Rolls (Free Z) .up t.x t.y (6 * (q.val : Int) + 2) (6 * N - 2 - 2 * q.val) := by
    rw [tx, ty]
    exact (Col.shaft (q.val : Int) (by omega) (by omega)).up (by omega) (by omega)
  obtain ⟨u, ux, uy, st⟩ := go t r
  refine ⟨_, t, u, by omega, w, st, Fin.ext ?_, Fin.ext ?_⟩
  · have := look_stop (s := t) (p := p.val) (by rw [tx, ty]; exact .door p q m)
    omega
  · have := look_stop (s := u) (p := q.val) (by
      rw [ux, uy]; exact .top _ (by omega) (by omega))
    omega

theorem step_sound {s u : (ballTray Z).State} (h : (ballTray Z).step s u) :
    (ballTray Z).look u = (ballTray Z).look s ∨
      Z.move ((ballTray Z).look s) ((ballTray Z).look u) := by
  obtain ⟨t, h⟩ := h
  rcases sound (stop_look s) h (stop_look u) with e | ⟨a, b, m, e, f⟩
  · exact .inl (Fin.ext (by omega))
  · right
    have e : (ballTray Z).look s = a := Fin.ext (by omega)
    have f : (ballTray Z).look u = b := Fin.ext (by omega)
    rw [e, f]
    exact m

/-- **One ball in a tilted tray plays every finite puzzle.** Moves may be one-way. The tray shows
every position. From every place where the ball can rest, the plays in which the stripe changes `k`
times lead exactly to the positions that the puzzle reaches with `k` moves. -/
theorem one_ball (Z : Puzzle (Fin N)) : (ballTray Z).Is Z := by
  refine ⟨fun p => ?_, fun s k q => ⟨?_, ?_⟩⟩
  · have hp := p.isLt
    have a : 0 ≤ (p.val : Int) := by omega
    have b : (p.val : Int) < N := by omega
    refine ⟨⟨_, _, .down, _, _, (Stop.corner (Z := Z) _ a b).free, ?_,
      (Col.left _ a b).down (by omega) (by omega)⟩, Fin.ext ?_⟩
    · intro e
      have := (Prod.mk.inj e).2
      omega
    · have := look_stop (Z := Z) (s := ⟨_, _, .down, _, _, (Stop.corner (Z := Z) _ a b).free, by
        intro e
        have := (Prod.mk.inj e).2
        omega, (Col.left _ a b).down (by omega) (by omega)⟩) (.start _ a b)
      omega
  · rintro ⟨t, p, e⟩
    subst e
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | turn _ h e ih => exact .move ih ((step_sound h).resolve_left e)
  · intro r
    induction r with
    | stay => exact ⟨s, .stay, rfl⟩
    | move _ m ih =>
      obtain ⟨t, p, e⟩ := ih
      obtain ⟨_, t', u, _, w, st, e', f⟩ := few_tilts m t e
      refine ⟨u, .turn (p.trans w.play) st ?_, f⟩
      rw [e', f]
      intro x
      rw [x] at m
      exact Z.changes _ m

/-- The tray adds nothing to what finite mechanisms can do. -/
theorem tray_small (Z : Puzzle (Fin N)) : (ballTray Z).Small := by
  refine ⟨Z.mech,
    ⟨⟨(List.range N).filterMap fun i => if h : i < N then some ⟨i, h⟩ else none, fun p => ?_⟩⟩,
    Mech.is_iff.1 (one_ball Z)⟩
  exact List.mem_filterMap.2 ⟨p.val, List.mem_range.2 p.isLt, dif_pos p.isLt⟩

/-- The whole tray, walls around it not counted, is `10 N - 1` cells wide and `8 N - 1` high. -/
theorem size_of_tray {x y : Int} (h : Free Z x y) :
    -2 * N ≤ x ∧ x ≤ 8 * N - 2 ∧ -2 * N ≤ y ∧ y ≤ 6 * N - 2 := by
  rcases h with ⟨l, r, h, a, b⟩ | ⟨b, t, h, a, c⟩
  · cases h with
    | door p q _ => have := p.isLt; have := q.isLt; omega
    | _ => omega
  · cases h <;> omega

/-- **The door of a pair.** It is open exactly when the puzzle has this move. -/
theorem door_iff (p q : Fin N) :
    Free Z (6 * (q.val : Int) + 1) (4 * (p.val : Int) + 2) ↔ Z.move p q := by
  constructor
  · generalize ex : 6 * (q.val : Int) + 1 = x
    generalize ey : 4 * (p.val : Int) + 2 = y
    have hp := p.isLt
    rintro (⟨l, r, h, a, b⟩ | ⟨b, t, h, a, c⟩)
    · cases h with
      | door p' q' m =>
        have e : p' = p := Fin.ext (by omega)
        have f : q' = q := Fin.ext (by omega)
        rw [← e, ← f]
        exact m
      | _ => omega
    · cases h <;> omega
  · intro m
    exact .inl ⟨_, _, .door p q m, by omega, by omega⟩

/-- **One tray for all puzzles with `N` positions.** Two puzzles have the same tray except for the
doors. -/
theorem only_doors (Z Z' : Puzzle (Fin N)) {x y : Int} (h : Free Z x y) :
    Free Z' x y ∨ ∃ p q : Fin N, x = 6 * (q.val : Int) + 1 ∧ y = 4 * (p.val : Int) + 2 := by
  rcases h with ⟨l, r, h, a, b⟩ | h
  · cases h with
    | top q c d => exact .inl (.inl ⟨_, _, .top q c d, a, b⟩)
    | foot q c d => exact .inl (.inl ⟨_, _, .foot q c d, a, b⟩)
    | first q c d => exact .inl (.inl ⟨_, _, .first q c d, a, b⟩)
    | next q i c d e f => exact .inl (.inl ⟨_, _, .next q i c d e f, a, b⟩)
    | last q c d => exact .inl (.inl ⟨_, _, .last q c d, a, b⟩)
    | low q i c d e f => exact .inl (.inl ⟨_, _, .low q i c d e f, a, b⟩)
    | door p q m =>
      have hp := p.isLt
      by_cases e : x = 6 * (q.val : Int) + 1
      · exact .inr ⟨p, q, e, rfl⟩
      · left
        by_cases f : x = 6 * (q.val : Int)
        · subst f
          exact .inr ⟨_, _, .fork p.val q.val (by omega) (by omega) (by omega)
            (by have := q.isLt; omega), by omega, by omega⟩
        · have f : x = 6 * (q.val : Int) + 2 := by omega
          subst f
          exact .inr ⟨_, _, .shaft q.val (by omega) (by have := q.isLt; omega), by omega, by omega⟩
  · exact .inl (.inr h)

end tray

/-! ### Without the tilt -/

theorem byHand_fair {P : Type} (Free : Int → Int → Prop) (look) :
    (byHand (P := P) Free look).Fair := by
  rintro a b ⟨t, e, f⟩
  cases t <;> simp only [Tilt.dx, Tilt.dy] at e f
  · exact ⟨.right, by simp only [Tilt.dx]; omega, by simp only [Tilt.dy]; omega⟩
  · exact ⟨.left, by simp only [Tilt.dx]; omega, by simp only [Tilt.dy]; omega⟩
  · exact ⟨.up, by simp only [Tilt.dx]; omega, by simp only [Tilt.dy]; omega⟩
  · exact ⟨.down, by simp only [Tilt.dx]; omega, by simp only [Tilt.dy]; omega⟩

/-- A mechanism in which every step can be taken back is a puzzle in which every move can be. -/
theorem fair_puzzle {P : Type} {M : Mech P} {Z : Puzzle P} (fair : M.Fair) (h : M.Is Z) {p q : P}
    (m : Z.move p q) : Z.move q p := by
  obtain ⟨s, e⟩ := h.shows p
  subst e
  obtain ⟨t, play, e⟩ := (h.same s 1 q).2 (.move .stay m)
  subst e
  have back := (h.same t 1 _).1 ⟨s, play.back fair, rfl⟩
  cases back with
  | move r m' =>
    cases r with
    | stay => exact m'

/-- **The one-way moves come from the tilt.** Push the ball by hand, one cell at a time, through
any tray of square cells with any painting. If this is a puzzle, every move of it can be
reversed. -/
theorem hand_reverses {P : Type} {Z : Puzzle P} (Free : Int → Int → Prop) (look)
    (h : (byHand Free look).Is Z) {p q : P} (m : Z.move p q) : Z.move q p :=
  fair_puzzle (byHand_fair Free look) h m

end OneBall

#print axioms OneBall.one_ball
#print axioms OneBall.few_tilts
#print axioms OneBall.size_of_tray
#print axioms OneBall.door_iff
#print axioms OneBall.only_doors
#print axioms OneBall.hand_reverses
#print axioms OneBall.tray_small
