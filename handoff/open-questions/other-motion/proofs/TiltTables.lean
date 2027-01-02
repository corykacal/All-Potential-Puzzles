-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Exactly which tables of tilts one ball in a flat maze can have.

Check with `lean proofs/TiltTables.lean`. Lean 4.12.0, no other library.

A ball lies in a flat maze on a square grid. Walls stand between neighboring cells. A tilt to the
left, right, up or down lets the ball roll until the next wall. Take a finite set of places that no
tilt leaves. The four tilts are then four maps of this set to itself, the tilt table. Which four
maps are a tilt table? `tilt_table` gives the exact answer.

* Left after right is left, right after left is right, and the same for up and down. So the places
  split into rows, each with a left end and a right end, and into columns in the same way.
* No circle of columns: in each row the left end is left of all others and the right end is right
  of all others. Columns are vertical, so this says which column is left of which one, for all rows
  at once. These demands must not run in a circle. The same holds for rows and "below".
* Two different places are not in the same row and in the same column.

The maze that shows that this is enough is explicit. Place `s` gets the number of its column and
the number of its row. Walls stand only at the two ends of each row and of each column. The ball
rolls straight through crossings. At most `n` by `n` cells are needed for `n` places.

`levels_add_nothing` says that many flat mazes on top of each other have no further tables.
`two_balls` says that two balls in two separate mazes under the same tilts are again one ball in one
maze, and `two_ghosts` says it for two balls in one maze that do not hinder each other.
`twisted_band` is a table with four places that satisfies everything but the circle condition.

What was known: the laws "left after right is left" are noted in section 2 of
Tilt Automata, https://arxiv.org/abs/2603.02796. That paper builds mazes which simulate automata
with several tilts for each letter. It has no list of the possible tables.

NOT covered: how the ball starts, speed, friction, a ball that is stopped on its way, balls that
block each other, slanted or round walls, and tunnels. A place may be one that nothing rolls into.
-/

namespace TiltTables

/-! ### The maze -/

inductive Dir | left | right | up | down
  deriving DecidableEq

/-- A cell of the grid: first the distance to the right, then the height. -/
abbrev Cell := Int × Int

/-- `side x y` is a wall between the cells `(x, y)` and `(x + 1, y)`, and `top x y` is a wall
between `(x, y)` and `(x, y + 1)`. -/
structure Maze where
  side : Int → Int → Prop
  top : Int → Int → Prop

/-- The neighboring cell. -/
def next : Dir → Cell → Cell
  | .left, (x, y) => (x - 1, y)
  | .right, (x, y) => (x + 1, y)
  | .up, (x, y) => (x, y + 1)
  | .down, (x, y) => (x, y - 1)

/-- There is a wall on this side of the cell. -/
def Maze.Wall (M : Maze) : Dir → Cell → Prop
  | .left, (x, y) => M.side (x - 1) y
  | .right, (x, y) => M.side x y
  | .up, (x, y) => M.top x y
  | .down, (x, y) => M.top x (y - 1)

/-- The ball rolls cell by cell until it meets a wall. -/
inductive Maze.Roll (M : Maze) (d : Dir) : Cell → Cell → Prop
  | stop {p} : M.Wall d p → M.Roll d p p
  | on {p q} : ¬ M.Wall d p → M.Roll d (next d p) q → M.Roll d p q

/-- Four maps of a set to itself. -/
abbrev Table (S : Type) := Dir → S → S

/-- **The table is the tilt table of some places of the maze.** Different states are different
places, and every tilt from every place ends where the table says. -/
def Maze.Plays {S : Type} (M : Maze) (T : Table S) (place : S → Cell) : Prop :=
  (∀ s t, place s = place t → s = t) ∧ ∀ d s, M.Roll d (place s) (place (T d s))

/-! ### The conditions -/

/-- Paths of one or more steps. -/
inductive Chain {α : Type} (r : α → α → Prop) : α → α → Prop
  | one {a b} : r a b → Chain r a b
  | more {a b c} : Chain r a b → r b c → Chain r a c

def NoCircle {α : Type} (r : α → α → Prop) : Prop := ∀ a, ¬ Chain r a a

/-- The column `a` must be left of the column `b`. A column is named by its upper end. -/
inductive LeftOf {S : Type} (T : Table S) : S → S → Prop
  | left {s} : T .left s ≠ s → LeftOf T (T .up (T .left s)) (T .up s)
  | right {s} : T .right s ≠ s → LeftOf T (T .up s) (T .up (T .right s))

/-- The row `a` must be below the row `b`. A row is named by its left end. -/
inductive Below {S : Type} (T : Table S) : S → S → Prop
  | down {s} : T .down s ≠ s → Below T (T .left (T .down s)) (T .left s)
  | up {s} : T .up s ≠ s → Below T (T .left s) (T .left (T .up s))

structure Laws {S : Type} (T : Table S) : Prop where
  lr : ∀ s, T .left (T .right s) = T .left s
  rl : ∀ s, T .right (T .left s) = T .right s
  ud : ∀ s, T .up (T .down s) = T .up s
  du : ∀ s, T .down (T .up s) = T .down s

structure Good {S : Type} (T : Table S) : Prop where
  laws : Laws T
  columns : NoCircle (LeftOf T)
  rows : NoCircle (Below T)
  apart : ∀ s t, T .left s = T .left t → T .up s = T .up t → s = t

section laws
variable {S : Type} {T : Table S} (h : Laws T)
include h

theorem Laws.ll (s : S) : T .left (T .left s) = T .left s := by
  rw [← h.lr (T .left s), h.rl, h.lr]
theorem Laws.rr (s : S) : T .right (T .right s) = T .right s := by
  rw [← h.rl (T .right s), h.lr, h.rl]
theorem Laws.uu (s : S) : T .up (T .up s) = T .up s := by
  rw [← h.ud (T .up s), h.du, h.ud]
theorem Laws.dd (s : S) : T .down (T .down s) = T .down s := by
  rw [← h.du (T .down s), h.ud, h.du]

end laws

/-- Numbers that grow to the right and upward exclude circles. -/
theorem Good.of_heights {S : Type} {T : Table S} (h : Laws T)
    (X Y : S → Int)
    (xu : ∀ s, X (T .up s) = X s) (yl : ∀ s, Y (T .left s) = Y s)
    (xl : ∀ s, T .left s ≠ s → X (T .left s) < X s)
    (xr : ∀ s, T .right s ≠ s → X s < X (T .right s))
    (yd : ∀ s, T .down s ≠ s → Y (T .down s) < Y s)
    (yu : ∀ s, T .up s ≠ s → Y s < Y (T .up s))
    (apart : ∀ s t, T .left s = T .left t → T .up s = T .up t → s = t) : Good T := by
  refine ⟨h, ?_, ?_, apart⟩
  · have one : ∀ {a b}, LeftOf T a b → X a < X b := by
      intro a b r
      cases r with
      | left ne => rw [xu, xu]; exact xl _ ne
      | right ne => rw [xu, xu]; exact xr _ ne
    have all : ∀ {a b}, Chain (LeftOf T) a b → X a < X b := by
      intro a b c
      induction c with
      | one r => exact one r
      | more _ r ih => exact Int.lt_trans ih (one r)
    exact fun a c => Int.lt_irrefl _ (all c)
  · have one : ∀ {a b}, Below T a b → Y a < Y b := by
      intro a b r
      cases r with
      | down ne => rw [yl, yl]; exact yd _ ne
      | up ne => rw [yl, yl]; exact yu _ ne
    have all : ∀ {a b}, Chain (Below T) a b → Y a < Y b := by
      intro a b c
      induction c with
      | one r => exact one r
      | more _ r ih => exact Int.lt_trans ih (one r)
    exact fun a c => Int.lt_irrefl _ (all c)

/-! ### Every maze satisfies the conditions -/

section rolls
variable {M : Maze} {d : Dir} {p q r : Cell}

/-- A tilt has only one result. -/
theorem Maze.Roll.same (a : M.Roll d p q) (b : M.Roll d p r) : q = r := by
  induction a with
  | stop w =>
    cases b with
    | stop => rfl
    | on n _ => exact absurd w n
  | on n _ ih =>
    cases b with
    | stop w => exact absurd w n
    | on _ b => exact ih b

def opp : Dir → Dir
  | .left => .right
  | .right => .left
  | .up => .down
  | .down => .up

theorem wall_opp : M.Wall (opp d) (next d p) ↔ M.Wall d p := by
  obtain ⟨x, y⟩ := p
  cases d <;> simp only [opp, next, Maze.Wall, Int.add_sub_cancel]

theorem next_opp : next (opp d) (next d p) = p := by
  obtain ⟨x, y⟩ := p
  cases d <;> simp only [opp, next, Int.add_sub_cancel, Int.sub_add_cancel]

/-- Tilting one way first does not change where the opposite tilt ends. -/
theorem Maze.Roll.turn (a : M.Roll d p q) (b : M.Roll (opp d) q r) : M.Roll (opp d) p r := by
  induction a with
  | stop => exact b
  | on n _ ih =>
    cases ih b with
    | stop w => exact absurd (wall_opp.1 w) n
    | on _ c => rwa [next_opp] at c

theorem Maze.Roll.left (a : M.Roll .left p q) : q.2 = p.2 ∧ (q = p ∨ q.1 < p.1) := by
  induction a with
  | stop => exact ⟨rfl, .inl rfl⟩
  | on _ _ ih =>
    obtain ⟨e, h⟩ := ih
    refine ⟨e, .inr ?_⟩
    rcases h with h | h
    · rw [h]; simp only [next]; omega
    · simp only [next] at h; omega
theorem Maze.Roll.right (a : M.Roll .right p q) : q.2 = p.2 ∧ (q = p ∨ p.1 < q.1) := by
  induction a with
  | stop => exact ⟨rfl, .inl rfl⟩
  | on _ _ ih =>
    obtain ⟨e, h⟩ := ih
    refine ⟨e, .inr ?_⟩
    rcases h with h | h
    · rw [h]; simp only [next]; omega
    · simp only [next] at h; omega
theorem Maze.Roll.up (a : M.Roll .up p q) : q.1 = p.1 ∧ (q = p ∨ p.2 < q.2) := by
  induction a with
  | stop => exact ⟨rfl, .inl rfl⟩
  | on _ _ ih =>
    obtain ⟨e, h⟩ := ih
    refine ⟨e, .inr ?_⟩
    rcases h with h | h
    · rw [h]; simp only [next]; omega
    · simp only [next] at h; omega
theorem Maze.Roll.down (a : M.Roll .down p q) : q.1 = p.1 ∧ (q = p ∨ q.2 < p.2) := by
  induction a with
  | stop => exact ⟨rfl, .inl rfl⟩
  | on _ _ ih =>
    obtain ⟨e, h⟩ := ih
    refine ⟨e, .inr ?_⟩
    rcases h with h | h
    · rw [h]; simp only [next]; omega
    · simp only [next] at h; omega

end rolls

/-- Many flat mazes on top of each other. A place has a level and a cell. Every tilt keeps the
level. -/
def PlaysOnLevels {S : Type} (M : Nat → Maze) (T : Table S) (place : S → Nat × Cell) : Prop :=
  (∀ s t, place s = place t → s = t) ∧ ∀ d s, (place (T d s)).1 = (place s).1 ∧
    (M (place s).1).Roll d (place s).2 (place (T d s)).2

/-- The conditions hold in every maze, also with many levels. -/
theorem good_of_levels {S : Type} {M : Nat → Maze} {T : Table S} {place : S → Nat × Cell}
    (h : PlaysOnLevels M T place) : Good T := by
  obtain ⟨inj, roll⟩ := h
  have turn : ∀ d s, T (opp d) (T d s) = T (opp d) s := by
    intro d s
    have b := roll (opp d) (T d s)
    rw [(roll d s).1] at b
    apply inj
    exact Prod.ext (b.1.trans (roll (opp d) s).1.symm)
      (((roll d s).2.turn b.2).same (roll (opp d) s).2)
  have moved : ∀ d s, T d s ≠ s → (place (T d s)).2 ≠ (place s).2 :=
    fun d s ne e => ne (inj _ _ (Prod.ext (roll d s).1 e))
  refine Good.of_heights ⟨turn .right, turn .left, turn .down, turn .up⟩
    (fun s => (place s).2.1) (fun s => (place s).2.2)
    (fun s => (roll .up s).2.up.1) (fun s => (roll .left s).2.left.1)
    (fun s ne => (roll .left s).2.left.2.resolve_left (moved _ _ ne))
    (fun s ne => (roll .right s).2.right.2.resolve_left (moved _ _ ne))
    (fun s ne => (roll .down s).2.down.2.resolve_left (moved _ _ ne))
    (fun s ne => (roll .up s).2.up.2.resolve_left (moved _ _ ne)) ?_
  intro s t l u
  apply inj
  have a := roll .left s
  have b := roll .left t
  have c := roll .up s
  have e := roll .up t
  rw [l] at a
  rw [u] at c
  exact Prod.ext (a.1.symm.trans b.1) (Prod.ext (c.2.up.1.symm.trans e.2.up.1)
    (a.2.left.1.symm.trans b.2.left.1))

theorem good_of_maze {S : Type} {M : Maze} {T : Table S} {place : S → Cell}
    (h : M.Plays T place) : Good T :=
  good_of_levels (M := fun _ => M) (place := fun s => (0, place s))
    ⟨fun s t e => h.1 s t (congrArg Prod.snd e), fun d s => ⟨rfl, h.2 d s⟩⟩

/-! ### Numbers for the columns and for the rows -/

theorem Chain.trans {α : Type} {r : α → α → Prop} {a b c : α} (p : Chain r a b)
    (q : Chain r b c) : Chain r a c := by
  induction q with
  | one h => exact .more p h
  | more _ h ih => exact .more ih h

/-- Without circles some member has nothing after it. -/
theorem exists_last {α : Type} {r : α → α → Prop} (no : NoCircle r) :
    ∀ l : List α, l ≠ [] → ∃ m, m ∈ l ∧ ∀ b, b ∈ l → ¬ Chain r m b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton.2 rfl, fun b m => by
      rw [List.mem_singleton.1 m]; exact no a⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, last⟩ := exists_last no (b :: l) (List.cons_ne_nil _ _)
    by_cases h : Chain r m a
    · refine ⟨a, List.mem_cons_self _ _, fun c hc k => ?_⟩
      rcases List.mem_cons.1 hc with e | hc
      · rw [e] at k; exact no a k
      · exact last c hc (h.trans k)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun c hc k => ?_⟩
      rcases List.mem_cons.1 hc with e | hc
      · rw [e] at k; exact h k
      · exact last c hc k

/-- **Demands without a circle can be met by different numbers.** -/
theorem exists_numbers {α : Type} {r : α → α → Prop} (no : NoCircle r) :
    ∀ (n : Nat) (l : List α), l.length = n → ∃ f : α → Nat,
      (∀ a, a ∈ l → f a < n) ∧ (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) ∧
      ∀ a b, a ∈ l → b ∈ l → r a b → f a < f b
  | 0, l, len => by
    have e : l = [] := List.eq_nil_of_length_eq_zero len
    subst e
    exact ⟨fun _ => 0, fun _ m => absurd m (List.not_mem_nil _),
      fun _ _ m => absurd m (List.not_mem_nil _), fun _ _ m => absurd m (List.not_mem_nil _)⟩
  | n + 1, l, len => by
    obtain ⟨m, hm, last⟩ := exists_last no l (by intro e; rw [e] at len; cases len)
    obtain ⟨s, t, e⟩ := List.append_of_mem hm
    have len' : (s ++ t).length = n := by
      rw [e] at len
      simp only [List.length_append, List.length_cons] at len ⊢
      omega
    obtain ⟨f, lt, inj, mono⟩ := exists_numbers no n (s ++ t) len'
    have rest : ∀ a, a ∈ l → a ≠ m → a ∈ s ++ t := by
      intro a ha ne
      rw [e] at ha
      rcases List.mem_append.1 ha with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((List.mem_cons.1 h).resolve_left ne)
    have := Classical.propDecidable
    refine ⟨fun a => if a = m then n else f a, ?_, ?_, ?_⟩
    · intro a ha
      by_cases h : a = m
      · simp only [h, if_true]; exact Nat.lt_succ_self n
      · simp only [h, if_false]; exact Nat.lt_succ_of_lt (lt a (rest a ha h))
    · intro a b ha hb
      by_cases h : a = m <;> by_cases k : b = m <;> simp only [h, k, if_true, if_false]
      · intro _; trivial
      · intro q; exact absurd (lt b (rest b hb k)) (q ▸ Nat.lt_irrefl n)
      · intro q; exact absurd (lt a (rest a ha h)) (q ▸ Nat.lt_irrefl _)
      · exact inj a b (rest a ha h) (rest b hb k)
    · intro a b ha hb q
      by_cases h : a = m
      · rw [h] at q; exact absurd (.one q) (last b hb)
      · by_cases k : b = m
        · simp only [h, k, if_true, if_false]; exact lt a (rest a ha h)
        · simp only [h, k, if_false]; exact mono a b (rest a ha h) (rest b hb k) q
  termination_by n => n

/-! ### The maze for a good table -/

/-- Walls only at the ends. `X` is the number of the column and `Y` the number of the row. -/
def endWalls {S : Type} (T : Table S) (X Y : S → Nat) : Maze where
  side x y := ∃ s, y = Y s ∧ ((T .left s = s ∧ x = (X s : Int) - 1) ∨ (T .right s = s ∧ x = X s))
  top x y := ∃ s, x = X s ∧ ((T .down s = s ∧ y = (Y s : Int) - 1) ∨ (T .up s = s ∧ y = Y s))

section run
variable {M : Maze} {x y : Int}

theorem run_right : ∀ (k : Nat) (x : Int), (∀ i : Nat, i < k → ¬ M.side (x + i) y) →
    M.side (x + k) y → M.Roll .right (x, y) (x + k, y)
  | 0, x, _, w => by
    simp only [Int.ofNat_zero, Int.add_zero] at w ⊢
    exact .stop w
  | k + 1, x, free, w => by
    refine .on (by simpa [Maze.Wall] using free 0 (Nat.succ_pos _)) ?_
    have e : x + ((k + 1 : Nat) : Int) = x + 1 + k := by omega
    rw [e] at w ⊢
    refine run_right k (x + 1) (fun i lt => ?_) w
    have := free (i + 1) (by omega)
    rwa [show x + ((i + 1 : Nat) : Int) = x + 1 + i by omega] at this

theorem run_left : ∀ (k : Nat) (x : Int), (∀ i : Nat, i < k → ¬ M.side (x - i - 1) y) →
    M.side (x - k - 1) y → M.Roll .left (x, y) (x - k, y)
  | 0, x, _, w => by
    simp only [Int.ofNat_zero, Int.sub_zero] at w ⊢
    exact .stop w
  | k + 1, x, free, w => by
    refine .on (by simpa [Maze.Wall] using free 0 (Nat.succ_pos _)) ?_
    have e : x - ((k + 1 : Nat) : Int) = x - 1 - k := by omega
    rw [e] at w ⊢
    refine run_left k (x - 1) (fun i lt => ?_) w
    have := free (i + 1) (by omega)
    rwa [show x - ((i + 1 : Nat) : Int) = x - 1 - i by omega] at this

theorem run_up : ∀ (k : Nat) (y : Int), (∀ i : Nat, i < k → ¬ M.top x (y + i)) →
    M.top x (y + k) → M.Roll .up (x, y) (x, y + k)
  | 0, y, _, w => by
    simp only [Int.ofNat_zero, Int.add_zero] at w ⊢
    exact .stop w
  | k + 1, y, free, w => by
    refine .on (by simpa [Maze.Wall] using free 0 (Nat.succ_pos _)) ?_
    have e : y + ((k + 1 : Nat) : Int) = y + 1 + k := by omega
    rw [e] at w ⊢
    refine run_up k (y + 1) (fun i lt => ?_) w
    have := free (i + 1) (by omega)
    rwa [show y + ((i + 1 : Nat) : Int) = y + 1 + i by omega] at this

theorem run_down : ∀ (k : Nat) (y : Int), (∀ i : Nat, i < k → ¬ M.top x (y - i - 1)) →
    M.top x (y - k - 1) → M.Roll .down (x, y) (x, y - k)
  | 0, y, _, w => by
    simp only [Int.ofNat_zero, Int.sub_zero] at w ⊢
    exact .stop w
  | k + 1, y, free, w => by
    refine .on (by simpa [Maze.Wall] using free 0 (Nat.succ_pos _)) ?_
    have e : y - ((k + 1 : Nat) : Int) = y - 1 - k := by omega
    rw [e] at w ⊢
    refine run_down k (y - 1) (fun i lt => ?_) w
    have := free (i + 1) (by omega)
    rwa [show y - ((i + 1 : Nat) : Int) = y - 1 - i by omega] at this

end run

/-- **Every good table is a maze.** Any numbers for columns and rows that respect the demands
give the maze. -/
theorem endWalls_plays {S : Type} {T : Table S} (h : Good T) (X Y : S → Nat)
    (xu : ∀ s t, X s = X t ↔ T .up s = T .up t) (yl : ∀ s t, Y s = Y t ↔ T .left s = T .left t)
    (xl : ∀ s, X (T .left s) ≤ X s) (xr : ∀ s, X s ≤ X (T .right s))
    (yd : ∀ s, Y (T .down s) ≤ Y s) (yu : ∀ s, Y s ≤ Y (T .up s)) :
    (endWalls T X Y).Plays T fun s => (X s, Y s) := by
  have L := h.laws
  have rows : ∀ {s t}, Y s = Y t → T .left s = T .left t ∧ T .right s = T .right t := by
    intro s t e
    have e := (yl s t).1 e
    exact ⟨e, by rw [← L.rl s, e, L.rl]⟩
  have cols : ∀ {s t}, X s = X t → T .up s = T .up t ∧ T .down s = T .down t := by
    intro s t e
    have e := (xu s t).1 e
    exact ⟨e, by rw [← L.du s, e, L.du]⟩
  refine ⟨fun s t e => ?_, fun d s => ?_⟩
  · have a : (X s : Int) = X t := congrArg Prod.fst e
    have b : (Y s : Int) = Y t := congrArg Prod.snd e
    exact h.apart s t (rows (by omega)).1 (cols (by omega)).1
  have l := xl s
  have r := xr s
  have b := yd s
  have u := yu s
  cases d with
  | left =>
    have y : Y (T .left s) = Y s := (yl _ _).2 (L.ll s)
    have k := run_left (M := endWalls T X Y) (y := Y s) (X s - X (T .left s)) (X s)
      (by
        intro i lt ⟨t, a, w⟩
        obtain ⟨e, f⟩ := rows (s := s) (t := t) (by omega)
        rcases w with ⟨z, w⟩ | ⟨z, w⟩
        · rw [← e] at z; rw [← z] at w; omega
        · rw [← f] at z; rw [← z] at w; omega)
      ⟨T .left s, by omega, .inl ⟨L.ll s, by omega⟩⟩
    rw [show (X s : Int) - ((X s - X (T .left s) : Nat) : Int) = X (T .left s) by omega] at k
    simpa only [y] using k
  | right =>
    have y : Y (T .right s) = Y s := (yl _ _).2 (L.lr s)
    have k := run_right (M := endWalls T X Y) (y := Y s) (X (T .right s) - X s) (X s)
      (by
        intro i lt ⟨t, a, w⟩
        obtain ⟨e, f⟩ := rows (s := s) (t := t) (by omega)
        rcases w with ⟨z, w⟩ | ⟨z, w⟩
        · rw [← e] at z; rw [← z] at w; omega
        · rw [← f] at z; rw [← z] at w; omega)
      ⟨T .right s, by omega, .inr ⟨L.rr s, by omega⟩⟩
    rw [show (X s : Int) + ((X (T .right s) - X s : Nat) : Int) = X (T .right s) by omega] at k
    simpa only [y] using k
  | up =>
    have x : X (T .up s) = X s := (xu _ _).2 (L.uu s)
    have k := run_up (M := endWalls T X Y) (x := X s) (Y (T .up s) - Y s) (Y s)
      (by
        intro i lt ⟨t, a, w⟩
        obtain ⟨e, f⟩ := cols (s := s) (t := t) (by omega)
        rcases w with ⟨z, w⟩ | ⟨z, w⟩
        · rw [← f] at z; rw [← z] at w; omega
        · rw [← e] at z; rw [← z] at w; omega)
      ⟨T .up s, by omega, .inr ⟨L.uu s, by omega⟩⟩
    rw [show (Y s : Int) + ((Y (T .up s) - Y s : Nat) : Int) = Y (T .up s) by omega] at k
    simpa only [x] using k
  | down =>
    have x : X (T .down s) = X s := (xu _ _).2 (L.ud s)
    have k := run_down (M := endWalls T X Y) (x := X s) (Y s - Y (T .down s)) (Y s)
      (by
        intro i lt ⟨t, a, w⟩
        obtain ⟨e, f⟩ := cols (s := s) (t := t) (by omega)
        rcases w with ⟨z, w⟩ | ⟨z, w⟩
        · rw [← f] at z; rw [← z] at w; omega
        · rw [← e] at z; rw [← z] at w; omega)
      ⟨T .down s, by omega, .inl ⟨L.dd s, by omega⟩⟩
    rw [show (Y s : Int) - ((Y s - Y (T .down s) : Nat) : Int) = Y (T .down s) by omega] at k
    simpa only [x] using k

/-- A good table with `n` states is played in a box of `n` by `n` cells. -/
theorem maze_of_good {S : Type} {T : Table S} (l : List S) (all : ∀ s, s ∈ l) (h : Good T) :
    ∃ (M : Maze) (place : S → Cell), M.Plays T place ∧ ∀ s, 0 ≤ (place s).1 ∧
      (place s).1 < l.length ∧ 0 ≤ (place s).2 ∧ (place s).2 < l.length := by
  obtain ⟨f, fl, fi, fm⟩ := exists_numbers h.columns _ l rfl
  obtain ⟨g, gl, gi, gm⟩ := exists_numbers h.rows _ l rfl
  refine ⟨_, _, endWalls_plays h (fun s => f (T .up s)) (fun s => g (T .left s))
    (fun s t => ⟨fi _ _ (all _) (all _), congrArg f⟩)
    (fun s t => ⟨gi _ _ (all _) (all _), congrArg g⟩) ?_ ?_ ?_ ?_, ?_⟩
  · intro s
    by_cases e : T .left s = s
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (fm _ _ (all _) (all _) (.left e))
  · intro s
    by_cases e : T .right s = s
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (fm _ _ (all _) (all _) (.right e))
  · intro s
    by_cases e : T .down s = s
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (gm _ _ (all _) (all _) (.down e))
  · intro s
    by_cases e : T .up s = s
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (gm _ _ (all _) (all _) (.up e))
  · intro s
    have a := fl (T .up s) (all _)
    have b := gl (T .left s) (all _)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- **Exactly the good tables are tilt tables of a flat maze.** -/
theorem tilt_table {S : Type} (l : List S) (all : ∀ s, s ∈ l) (T : Table S) :
    (∃ (M : Maze) (place : S → Cell), M.Plays T place) ↔ Good T :=
  ⟨fun ⟨_, _, h⟩ => good_of_maze h, fun h =>
    let ⟨M, p, a, _⟩ := maze_of_good l all h
    ⟨M, p, a⟩⟩

/-- **Levels add nothing.** What many flat mazes on top of each other play is played by one. -/
theorem levels_add_nothing {S : Type} (l : List S) (all : ∀ s, s ∈ l) (T : Table S) :
    (∃ (M : Nat → Maze) (place : S → Nat × Cell), PlaysOnLevels M T place) ↔
      ∃ (M : Maze) (place : S → Cell), M.Plays T place :=
  ⟨fun ⟨_, _, h⟩ => (tilt_table l all T).2 (good_of_levels h), fun ⟨M, p, h⟩ =>
    ⟨fun _ => M, fun s => (0, p s), fun s t e => h.1 s t (congrArg Prod.snd e),
      fun d s => ⟨rfl, h.2 d s⟩⟩⟩

/-- If every place is the end of some tilt, the last condition follows from the others. -/
theorem apart_of_ends {S : Type} {T : Table S} (h : Laws T) (c : NoCircle (LeftOf T))
    (r : NoCircle (Below T)) (ends : ∀ s, ∃ d t, T d t = s) (s t : S)
    (e : T .left s = T .left t) (u : T .up s = T .up t) : s = t := by
  by_cases ne : s = t
  · exact ne
  obtain ⟨d, a, k⟩ := ends s
  have e' : T .right s = T .right t := by rw [← h.rl s, e, h.rl]
  have u' : T .down s = T .down t := by rw [← h.du s, u, h.du]
  cases d with
  | left =>
    have k : T .left t = s := by rw [← e, ← k]; exact h.ll a
    have q := LeftOf.left (T := T) (s := t) (by rw [k]; exact ne)
    rw [k, u] at q; exact absurd (.one q) (c _)
  | right =>
    have k : T .right t = s := by rw [← e', ← k]; exact h.rr a
    have q := LeftOf.right (T := T) (s := t) (by rw [k]; exact ne)
    rw [k, u] at q; exact absurd (.one q) (c _)
  | up =>
    have k : T .up t = s := by rw [← u, ← k]; exact h.uu a
    have q := Below.up (T := T) (s := t) (by rw [k]; exact ne)
    rw [k, e] at q; exact absurd (.one q) (r _)
  | down =>
    have k : T .down t = s := by rw [← u', ← k]; exact h.dd a
    have q := Below.down (T := T) (s := t) (by rw [k]; exact ne)
    rw [k, e] at q; exact absurd (.one q) (r _)

/-! ### Two balls -/

/-- Both balls obey each tilt. -/
def both {S S' : Type} (T : Table S) (T' : Table S') : Table (S × S') :=
  fun d s => (T d s.1, T' d s.2)

/-- **Two balls in two mazes are one ball in one maze.** The same tilt moves both balls. The pair of
their places is the place of one ball in a third maze. -/
theorem two_balls {S S' : Type} (l : List S) (all : ∀ s, s ∈ l) (l' : List S')
    (all' : ∀ s, s ∈ l') {T : Table S} {T' : Table S'} {M M' : Maze} {p : S → Cell}
    {p' : S' → Cell} (h : M.Plays T p) (h' : M'.Plays T' p') :
    ∃ (N : Maze) (q : S × S' → Cell), N.Plays (both T T') q := by
  let pairs := l.bind fun s => l'.map fun t => (s, t)
  have inPairs : ∀ s, s ∈ pairs := fun s =>
    List.mem_bind.2 ⟨s.1, all _, List.mem_map.2 ⟨s.2, all' _, rfl⟩⟩
  refine (tilt_table pairs inPairs _).2 ?_
  have g := good_of_maze h
  have g' := good_of_maze h'
  have low : ∀ {S : Type} {M : Maze} {T : Table S} {p : S → Cell}, M.Plays T p → ∀ s,
      ((p (T .left s)).1 ≤ (p s).1 ∧ (T .left s ≠ s → (p (T .left s)).1 < (p s).1)) ∧
      ((p s).1 ≤ (p (T .right s)).1 ∧ (T .right s ≠ s → (p s).1 < (p (T .right s)).1)) ∧
      ((p (T .down s)).2 ≤ (p s).2 ∧ (T .down s ≠ s → (p (T .down s)).2 < (p s).2)) ∧
      ((p s).2 ≤ (p (T .up s)).2 ∧ (T .up s ≠ s → (p s).2 < (p (T .up s)).2)) := by
    intro S M T p h s
    have split : ∀ {d} {P : Prop}, (p (T d s) = p s ∨ P) → (T d s ≠ s → P) :=
      fun k ne => k.resolve_left fun e => ne (h.1 _ _ e)
    refine ⟨⟨?_, split (h.2 .left s).left.2⟩, ⟨?_, split (h.2 .right s).right.2⟩,
      ⟨?_, split (h.2 .down s).down.2⟩, ⟨?_, split (h.2 .up s).up.2⟩⟩
    · rcases (h.2 .left s).left.2 with e | e
      · rw [e]; exact Int.le_refl _
      · exact Int.le_of_lt e
    · rcases (h.2 .right s).right.2 with e | e
      · rw [e]; exact Int.le_refl _
      · exact Int.le_of_lt e
    · rcases (h.2 .down s).down.2 with e | e
      · rw [e]; exact Int.le_refl _
      · exact Int.le_of_lt e
    · rcases (h.2 .up s).up.2 with e | e
      · rw [e]; exact Int.le_refl _
      · exact Int.le_of_lt e
  have differ : ∀ d (s : S × S'), both T T' d s ≠ s → T d s.1 ≠ s.1 ∨ T' d s.2 ≠ s.2 := by
    intro d s ne
    by_cases e : T d s.1 = s.1
    · exact .inr fun e' => ne (Prod.ext e e')
    · exact .inl e
  refine Good.of_heights
    ⟨fun s => Prod.ext (g.laws.lr _) (g'.laws.lr _), fun s => Prod.ext (g.laws.rl _) (g'.laws.rl _),
      fun s => Prod.ext (g.laws.ud _) (g'.laws.ud _),
      fun s => Prod.ext (g.laws.du _) (g'.laws.du _)⟩
    (fun s => (p s.1).1 + (p' s.2).1) (fun s => (p s.1).2 + (p' s.2).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    have a := (h.2 .up s.1).up.1
    have b := (h'.2 .up s.2).up.1
    dsimp only [both]; omega
  · intro s
    have a := (h.2 .left s.1).left.1
    have b := (h'.2 .left s.2).left.1
    dsimp only [both]; omega
  · intro s ne
    have a := (low h s.1).1
    have b := (low h' s.2).1
    dsimp only [both]
    rcases differ _ _ ne with k | k
    · have := a.2 k; omega
    · have := b.2 k; omega
  · intro s ne
    have a := (low h s.1).2.1
    have b := (low h' s.2).2.1
    dsimp only [both]
    rcases differ _ _ ne with k | k
    · have := a.2 k; omega
    · have := b.2 k; omega
  · intro s ne
    have a := (low h s.1).2.2.1
    have b := (low h' s.2).2.2.1
    dsimp only [both]
    rcases differ _ _ ne with k | k
    · have := a.2 k; omega
    · have := b.2 k; omega
  · intro s ne
    have a := (low h s.1).2.2.2
    have b := (low h' s.2).2.2.2
    dsimp only [both]
    rcases differ _ _ ne with k | k
    · have := a.2 k; omega
    · have := b.2 k; omega
  · intro s t e u
    exact Prod.ext (g.apart _ _ (congrArg Prod.fst e) (congrArg Prod.fst u))
      (g'.apart _ _ (congrArg Prod.snd e) (congrArg Prod.snd u))

/-- Two balls in the same maze that pass through each other are also one ball in one maze. -/
theorem two_ghosts {S : Type} (l : List S) (all : ∀ s, s ∈ l) {T : Table S} {M : Maze}
    {p : S → Cell} (h : M.Plays T p) :
    ∃ (N : Maze) (q : S × S → Cell), N.Plays (both T T) q :=
  two_balls l all l all h h

/-! ### The smallest circle -/

/-- Four places. The rows are 0, 1 and 2, 3, each from left to right. The columns are 0, 3 and
1, 2, each from top to bottom. -/
def twist : Table (Fin 4)
  | .left => fun s => if s.val < 2 then 0 else 2
  | .right => fun s => if s.val < 2 then 1 else 3
  | .up => fun s => if s.val = 0 ∨ s.val = 3 then 0 else 1
  | .down => fun s => if s.val = 0 ∨ s.val = 3 then 3 else 2

/-- **A band with one twist.** This table satisfies all conditions except that the two columns are
each left of the other one. So no flat maze has it. -/
theorem twisted_band : Laws twist ∧ NoCircle (Below twist) ∧
    (∀ s t, twist .left s = twist .left t → twist .up s = twist .up t → s = t) ∧
    Chain (LeftOf twist) 0 0 ∧ ¬ ∃ (M : Maze) (place : Fin 4 → Cell), M.Plays twist place := by
  have circle : Chain (LeftOf twist) 0 0 :=
    .more (.one (b := 1) (LeftOf.left (T := twist) (s := 1) (by decide)))
      (LeftOf.left (T := twist) (s := 3) (by decide))
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, by decide, circle,
    fun ⟨_, _, h⟩ => (good_of_maze h).columns _ circle⟩
  have one : ∀ {a b}, Below twist a b → a = 2 ∧ b = 0 := by
    intro a b r
    cases r with
    | @down s ne => revert ne; revert s; decide
    | @up s ne => revert ne; revert s; decide
  have all : ∀ {a b}, Chain (Below twist) a b → a = 2 ∧ b = 0 := by
    intro a b c
    induction c with
    | one r => exact one r
    | more _ r ih => exact ⟨ih.1, (one r).2⟩
  intro a c
  have := (all c).1.symm.trans (all c).2
  exact absurd this (by decide)

end TiltTables

#print axioms TiltTables.tilt_table
#print axioms TiltTables.maze_of_good
#print axioms TiltTables.levels_add_nothing
#print axioms TiltTables.apart_of_ends
#print axioms TiltTables.two_balls
#print axioms TiltTables.twisted_band
