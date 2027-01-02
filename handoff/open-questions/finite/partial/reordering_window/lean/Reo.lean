-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import NightAll
/-!
# Rearranging the tiles of a shortest Night Line solution

Prepend NightLine.lean, NightGap.lean and NightReach.lean. Every click costs one. A script uses one
signed tile for each click. `List.Perm u v` says that `u` and `v` use the same tiles.

* `Tall p` is a rule with at most three centers on any number of rows.
* `wide` shows that on `n = p + 8 + e` rows two of its shortest scripts use the same tiles, and that
  no chain of shortest scripts with these tiles joins them unless some step changes at least
  `3 * 2 ^ (n - 2) - 19 * 2 ^ (e + 1) - 2 ^ (p + 4) + 6` consecutive clicks.
* `nearly_all` bounds what stays outside the window. For a fixed `p` it does not grow with `e`.
-/

namespace NightReorder
open NightLine NightLine.Pos NightGap NightReach

variable {F : List Nat → Prop} {D a P : Nat → Int} {G : Board → Prop}

/-! ### Counting clicks -/

/-- How often a word clicks row `i`. -/
def clicks (i : Nat) (w : List Click) : Nat := w.countP fun c => c.1 == i

@[simp] theorem clicks_append (i : Nat) (u v : List Click) :
    clicks i (u ++ v) = clicks i u + clicks i v := by simp [clicks]

@[simp] theorem clicks_cons (i : Nat) (c : Click) (w : List Click) :
    clicks i (c :: w) = clicks i w + if c.1 = i then 1 else 0 := by
  simp [clicks, List.countP_cons]

@[simp] theorem clicks_nil (i : Nat) : clicks i [] = 0 := rfl

@[simp] theorem clicks_back (i : Nat) (w : List Click) : clicks i (back w) = clicks i w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [back_cons, clicks_append, ih]; simp [turn]

theorem clicks_below {i m : Nat} {w : List Click} (b : Below m w) (lt : m < i) :
    clicks i w = 0 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have := b c (by simp)
    rw [clicks_cons, ih fun x k => b x (by simp [k]), if_neg (by omega)]

theorem clicks_perm (i : Nat) {u v : List Click} (h : u.Perm v) : clicks i u = clicks i v :=
  h.countP_eq _

/-! ### Start and finish fix the balance of each row -/

def place : Pos → Int
  | L => 0
  | C => 1
  | R => 2

/-- Where the counter of row `i` stands. -/
def stand (i : Nat) : Board → Int
  | [] => 0
  | x :: s => if i = s.length + 1 then place x else stand i s

theorem dir_place {x y : Pos} {b : Bool} (h : dir x y = some b) :
    place y = place x + if b then 1 else -1 := by
  cases x <;> cases y <;> simp [dir] at h <;> subst h <;> rfl

theorem stand_step {s t : Board} {c : Click} (m : Step s t c) (i : Nat) :
    stand i t = stand i s + if c.1 = i then (if c.2 then 1 else -1) else 0 := by
  induction m with
  | here t d =>
    by_cases e : i = t.length + 1
    · simp [stand, e, dir_place d]
    · simp [stand, e, Ne.symm e]
  | @up x s t c m ih =>
    have len := m.length_eq
    have low := m.low
    by_cases e : i = s.length + 1
    · rw [stand, stand, if_pos (by omega), if_pos e, if_neg (by omega)]
      omega
    · rw [stand, stand, if_neg (by omega), if_neg e, ih]

theorem balance {s t : Board} {w : List Click} (h : Run G s w t) (i : Nat) :
    (w.count (i, true) : Int) - w.count (i, false) = stand i t - stand i s := by
  induction h with
  | nil _ => simp
  | @cons s t u c w _ m _ ih =>
    have e := stand_step m i
    obtain ⟨j, b⟩ := c
    rw [List.count_cons, List.count_cons]
    by_cases q : j = i
    · subst q
      cases b <;> simp at e ⊢ <;> omega
    · have n1 : ((j, b) == (i, true)) = false := by simp [q]
      have n2 : ((j, b) == (i, false)) = false := by simp [q]
      rw [n1, n2]
      simp [q] at e ⊢
      omega

theorem count_back (i : Nat) (b : Bool) (w : List Click) :
    (back w).count (i, b) = w.count (i, !b) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨j, d⟩ := c
    rw [back_cons, List.count_append, ih, List.count_cons, List.count_singleton]
    congr 1
    by_cases q : j = i
    · subst q; cases b <;> cases d <;> simp [turn]
    · simp [turn, q]

/-- Two words with the same start and finish may trade places with each other. -/
theorem trade {s t : Board} {v w m : List Click} (V : Run G s v t) (W : Run G s w t) :
    (v ++ (m ++ back w)).Perm (w ++ (m ++ back v)) := by
  rw [List.perm_iff_count]
  rintro ⟨i, b⟩
  have h1 := balance V i
  have h2 := balance W i
  simp only [List.count_append, count_back]
  cases b
  · simp only [Bool.not_false]; omega
  · simp only [Bool.not_true]; omega

/-! ### The rule -/

/-- The groups `{2, r-1}`, `{r-2, r}`, `{1, r, t}`, `{2, r-1, t}` with `r = p + 5` and `t = p + 7`.
Every higher row may share the center with row `t` only. -/
def Tall (p : Nat) (s : List Nat) : Prop := Far p s ∨ ∃ m, p + 9 ≤ m ∧ s.Sublist [m, p + 7]

theorem tall_rule (p : Nat) : Rule (Tall p) where
  single i := .inl ((far_rule p).single i)
  sub := by
    rintro s t h (f | ⟨m, l, f⟩)
    · exact .inl ((far_rule p).sub h f)
    · exact .inr ⟨m, l, h.trans f⟩

theorem tall_three {p : Nat} {s : List Nat} (f : Tall p s) : s.length ≤ 3 := by
  rcases f with f | ⟨m, _, f⟩
  · exact far_three f
  · exact Nat.le_trans f.length_le (by simp)

/-- The possible companions of a centered row below row 1. -/
theorem tall_cases {p j : Nat} {s : List Nat} (f : Tall p ((j + 2) :: s)) :
    Far p ((j + 2) :: s) ∨ (p + 7 ≤ j ∧ s = [p + 7]) := by
  rcases f with f | ⟨m, l, f⟩
  · exact .inl f
  · rcases head_cases f with ⟨e, f⟩ | f
    · rcases sub_one f with e' | e'
      · exact .inl (by rw [e']; exact (far_rule p).single _)
      · exact .inr ⟨by omega, e'⟩
    · rcases head_cases f with ⟨_, f⟩ | f
      · exact .inl (by rw [List.sublist_nil.1 f]; exact (far_rule p).single _)
      · simp at f

theorem tall_crit (p : Nat) : Crit (Tall p) p where
  alone i j i1 ij jp f := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    rcases tall_cases f with e | e
    · exact (far_crit p).alone i _ i1 ij jp e
    · omega
  pair := .inl (far_crit p).pair
  first := .inl (far_crit p).first
  second := .inl (far_crit p).second
  top t t1 t2 f := by
    rcases tall_cases (j := p + 5) f with e | e
    · exact (far_crit p).top t t1 t2 e
    · omega
  next t t1 t2 f := by
    rcases tall_cases (j := p + 5) f with e | e
    · exact (far_crit p).next t t1 t2 e
    · omega

/-- Row `t` in the center, `e` rows of counters to the left above it. -/
def held (p e : Nat) : Conf := skips e (.park (.home (p + 5)))

/-- The set that is parked while row `p + 8 + e` crosses. -/
def rest (p : Nat) : Nat → Conf
  | 0 => .home (p + 6)
  | e + 1 => held p e

@[simp] theorem held_rows (p e : Nat) : (held p e).rows = p + 7 + e := by
  simp [held, skips_rows, Conf.rows, Conf.home_rows]
@[simp] theorem held_set (p e : Nat) : (held p e).set = [p + 7] := by
  simp [held, skips_set, Conf.set, Conf.home_rows, Conf.home_set]
@[simp] theorem held_val (p e : Nat) : (held p e).val a = a (p + 7) := by
  simp [held, skips_val, Conf.val, Conf.home_rows, Conf.home_val]
@[simp] theorem rest_rows (p e : Nat) : (rest p e).rows = p + 6 + e := by
  cases e with
  | zero => simp [rest, Conf.home_rows]
  | succ e => simp only [rest, held_rows]; omega

theorem rest_ok (p e : Nat) : Tall p ((p + 6 + e + 2) :: (rest p e).set) := by
  cases e with
  | zero => simp only [rest, Conf.home_set]; exact (tall_rule p).single _
  | succ e =>
    simp only [rest, held_set]
    exact .inr ⟨p + 6 + (e + 1) + 2, by omega, List.Sublist.refl _⟩

section
variable {p : Nat} (law : Law (Tall p) unit D a P)
include law

theorem row_value : 1 ≤ a (p + 7) := worth_pos (tall_rule p) law (p + 6)

/-- While a row above `t` crosses, the best parked set is the one in `rest`. -/
theorem above (e : Nat) {T : Conf} (r : T.rows = p + 6 + e)
    (f : Tall p ((p + 6 + e + 2) :: T.set)) (v : T.val a = P (p + 6 + e + 2)) : T = rest p e := by
  have pos := row_value law
  have w := Conf.val_of_set a T
  have le := law.le (rest p e) (by rw [rest_rows]; exact rest_ok p e)
  rw [rest_rows] at le
  rcases tall_cases f with g | ⟨g, s⟩
  · have s : T.set = [] := by
      rcases far_cases g with s | s | s | s | s
      · exact s
      all_goals omega
    rw [s] at w
    simp at w
    cases e with
    | zero => exact conf_ext (by rw [r, rest_rows]) (by rw [s]; simp [rest, Conf.home_set])
    | succ e =>
      simp only [rest, held_val] at le
      omega
  · cases e with
    | zero => omega
    | succ e => exact conf_ext (by rw [r, rest_rows]) (by rw [s]; simp [rest])

theorem above_peak (e : Nat) : P (p + 6 + e + 2) = (rest p e).val a := by
  obtain ⟨T, r, f, v⟩ := law.eq (p + 6 + e)
  rw [← v, above law e r f v]

/-! ### How often row `r` is clicked -/

/-- Rows up to `r = p + 5`. A release clicks the last row once and a crossing twice. -/
theorem clicks_skip {x B : Conf} {u : List Click} (rx : x.rows = p + 4)
    (U : Up (Tall p) D a (.skip x) B u) : clicks (p + 5) u = 2 := by
  obtain ⟨T, w, v, rT, _, _, W, V, rfl⟩ := U.skip_cases (tall_rule p) law rx
  have b1 := W.below
  have b2 := V.1.within
  simp [rT] at b2
  rw [clicks_append, clicks_below b1 (by omega), clicks_cons, clicks_cons,
    clicks_below b2 (by omega)]
  simp

theorem clicks_park {x B : Conf} {u : List Click} (rx : x.rows = p + 3)
    (U : Up (Tall p) D a (.park x) B u) : clicks (p + 5) u = 1 := by
  obtain ⟨T, w, v, rT, _, _, _, W, V, rfl⟩ := U.park_cases (tall_rule p) law
  have b1 := W.within
  have b2 := V.1.within
  simp [rT, rx] at b1 b2
  rw [clicks_append, clicks_below b1 (by omega), clicks_cons, clicks_below b2 (by omega)]
  simp [rx]

/-- One row more, from home. -/
theorem clicks_free {x : Conf} {u : List Click}
    (U : Up (Tall p) D a (.home (p + 6)) (.skip x) u) : clicks (p + 5) u = 4 := by
  have rx : x.rows = p + 4 := by
    have := U.rows; simp [Conf.home_rows, Conf.rows] at this; omega
  obtain ⟨T, w, v, _, _, _, W, V, rfl⟩ :=
    Up.skip_cases (tall_rule p) law (Conf.home_rows (p + 5)) U
  have c1 := clicks_skip law (Conf.home_rows (p + 4)) W
  have c2 := clicks_skip law rx V.undo
  rw [clicks_back] at c2
  simp [c1, c2]

theorem clicks_held {x : Conf} {u : List Click}
    (U : Up (Tall p) D a (.home (p + 6)) (.park x) u) : clicks (p + 5) u = 3 := by
  have rx : x.rows = p + 3 := by
    have := U.rows; simp [Conf.home_rows, Conf.rows] at this; omega
  obtain ⟨T, w, v, _, _, _, W, V, rfl⟩ :=
    Up.skip_cases (tall_rule p) law (Conf.home_rows (p + 5)) U
  have c1 := clicks_skip law (Conf.home_rows (p + 4)) W
  have c2 := clicks_park law rx V.undo
  rw [clicks_back] at c2
  simp [c1, c2]

/-- Row `t` is released and the rows above it come home. -/
theorem release {u : List Click}
    (U : Up (Tall p) D a (.park (.home (p + 5))) (.home (p + 6)) u) : clicks (p + 5) u = 4 := by
  obtain ⟨T, w, v, rT, _, _, sh, _, V, rfl⟩ := U.park_cases (tall_rule p) law
  rw [Conf.home_rows] at rT
  have both : clicks (p + 5) w = 0 ∧ ∃ x, T = .skip x := by
    generalize e : Conf.home (p + 5) = x at sh
    cases sh with
    | stay => subst e; exact ⟨rfl, _, rfl⟩
    | add d =>
      have r := congrArg Conf.rows e
      rw [Conf.home_rows, skips_rows] at r
      simp [Conf.rows] at r
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      refine ⟨?_, _, rfl⟩
      rw [clicks_cons, if_neg (by simp)]
      rfl
    | deep d W _ =>
      have s := congrArg Conf.set e
      rw [Conf.home_set, skips_set] at s
      simp [Conf.set] at s
  obtain ⟨c, x, rfl⟩ := both
  have c2 := clicks_free law V.undo
  rw [clicks_back] at c2
  simp [c, c2, Conf.home_rows]

/-- All transfers that start with row `t` in the center click row `r` equally often. -/
theorem clicks_back_home : ∀ e, ∃ g, ∀ w, Up (Tall p) D a (held p e) (rest p e) w →
    clicks (p + 5) w = g
  | 0 => ⟨4, fun _ W => release law W⟩
  | e + 1 => by
    obtain ⟨g, K⟩ := clicks_back_home e
    refine ⟨g + g, fun u U => ?_⟩
    have U : Up (Tall p) D a (.skip (held p e)) (held p e) u := U
    obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ :=
      U.skip_cases (tall_rule p) law (j := p + 6 + e) (by rw [held_rows]; omega)
    obtain rfl := above law e rT fT vT
    have c1 := K _ W
    have c2 := K _ V.undo
    rw [clicks_back] at c2
    simp [c1, c2]
    omega

/-! ### Scripts sorted by their first choice -/

/-- The word crosses row `t` for the first time while `T` is parked. -/
def Opens (p : Nat) (D a : Nat → Int) (T : Conf) (w : List Click) : Prop :=
  ∃ y z, Up (Tall p) D a (.home (p + 6)) T y ∧ w = y ++ (p + 7, true) :: (p + 7, true) :: z

omit law in
theorem Opens.more {T : Conf} {w : List Click} (h : Opens p D a T w) (z : List Click) :
    Opens p D a T (w ++ z) := by
  obtain ⟨y, z', Y, rfl⟩ := h
  exact ⟨y, z' ++ z, Y, by simp⟩

theorem sorted : ∀ e, ∃ c, ∀ w, Up (Tall p) D a (.home (p + 7 + e)) (rest p e) w →
    (Opens p D a (outer p) w ∧ clicks (p + 5) w = c) ∨
      (Opens p D a (inner p) w ∧ clicks (p + 5) w = c + 2)
  | 0 => by
    refine ⟨6, fun u U => ?_⟩
    obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ :=
      Up.skip_cases (tall_rule p) law (Conf.home_rows (p + 6)) U
    have V := V.undo
    rcases (crit_last (tall_rule p) law (tall_crit p)).2 T rT fT vT with rfl | rfl
    · have c1 := clicks_held law W
      have c2 := clicks_held law V
      rw [clicks_back] at c2
      exact .inl ⟨⟨w, v, W, rfl⟩, by simp [c1, c2]⟩
    · have c1 := clicks_free law W
      have c2 := clicks_free law V
      rw [clicks_back] at c2
      exact .inr ⟨⟨w, v, W, rfl⟩, by simp [c1, c2]⟩
  | e + 1 => by
    obtain ⟨c, K⟩ := sorted e
    obtain ⟨g, H⟩ := clicks_back_home law e
    refine ⟨c + g, fun u U => ?_⟩
    obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ :=
      Up.skip_cases (tall_rule p) law (j := p + 6 + e) (x := .home (p + 7 + e))
        (by rw [Conf.home_rows]; omega) U
    obtain rfl := above law e rT fT vT
    have c2 := H _ V.undo
    rw [clicks_back] at c2
    rcases K _ W with ⟨O, c1⟩ | ⟨O, c1⟩
    · exact .inl ⟨O.more _, by simp [c1, c2]; omega⟩
    · exact .inr ⟨O.more _, by simp [c1, c2]; omega⟩

/-- Both choices occur. -/
theorem opens_exists {T : Conf} (rT : T.rows = p + 5) (fT : Tall p ((p + 7) :: T.set))
    (vT : T.val a = P (p + 7)) :
    ∀ e, ∃ w, Up (Tall p) D a (.home (p + 7 + e)) (rest p e) w ∧ Opens p D a T w := by
  have h := tall_rule p
  have f0 : ∀ m, Tall p (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  intro e
  induction e with
  | zero =>
    obtain ⟨y, Y⟩ := up_exists h law (A := .home (p + 6)) (B := T)
      (by rw [Conf.home_rows, rT]) (f0 _) (h.tail fT)
    exact ⟨_, Up.cross law (x := .home (p + 6)) rT fT vT Y Y.undo, y, _, Y, rfl⟩
  | succ e ih =>
    obtain ⟨w, W, O⟩ := ih
    have f1 : Tall p (held p e).set := by rw [held_set]; exact h.single _
    obtain ⟨v, V⟩ := down_exists h law (A := held p e) (B := rest p e)
      (by rw [held_rows, rest_rows]; omega) f1 (h.tail (rest_ok p e))
    exact ⟨_, Up.cross law (x := .home (p + 7 + e)) (rest_rows p e) (rest_ok p e)
      (above_peak law e).symm W V, O.more _⟩

/-! ### The lower bound -/

/-- Scripts on `p + 8 + e` rows that park `T` at the first crossing of row `t` and `T'` at the
last. -/
def Mixed (p : Nat) (D a : Nat → Int) (e : Nat) (T T' : Conf) (w : List Click) : Prop :=
  ∃ x y, Opens p D a T x ∧ Opens p D a T' y ∧
    w = x ++ ((p + 8 + e, true) :: [(p + 8 + e, true)] ++ back y)

theorem mixed_cases (e : Nat) : ∃ c, ∀ w,
    Up (Tall p) D a (.home (p + 8 + e)) (.home (p + 7 + e)) w →
    (Mixed p D a e (outer p) (outer p) w ∧ clicks (p + 5) w = c) ∨
    (Mixed p D a e (outer p) (inner p) w ∧ clicks (p + 5) w = c + 2) ∨
    (Mixed p D a e (inner p) (outer p) w ∧ clicks (p + 5) w = c + 2) ∨
    (Mixed p D a e (inner p) (inner p) w ∧ clicks (p + 5) w = c + 4) := by
  obtain ⟨c, K⟩ := sorted law e
  refine ⟨c + c, fun u U => ?_⟩
  have e1 : p + 8 + e = p + 7 + e + 1 := by omega
  rw [e1] at U
  obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ :=
    Up.skip_cases (tall_rule p) law (j := p + 6 + e) (x := .home (p + 7 + e))
      (by rw [Conf.home_rows]; omega) U
  obtain rfl := above law e rT fT vT
  have form : w ++ (p + 6 + e + 2, true) :: (p + 6 + e + 2, true) :: v =
      w ++ ((p + 8 + e, true) :: [(p + 8 + e, true)] ++ back (back v)) := by
    rw [show p + 6 + e + 2 = p + 8 + e by omega]; simp
  have ne : ¬ p + 8 + e = p + 5 := by omega
  rw [form]
  rcases K _ W with ⟨O, c1⟩ | ⟨O, c1⟩ <;> rcases K _ V.undo with ⟨O', c2⟩ | ⟨O', c2⟩
  · exact .inl ⟨⟨_, _, O, O', rfl⟩, by simp [ne] at c2 ⊢; omega⟩
  · exact .inr (.inl ⟨⟨_, _, O, O', rfl⟩, by simp [ne] at c2 ⊢; omega⟩)
  · exact .inr (.inr (.inl ⟨⟨_, _, O, O', rfl⟩, by simp [ne] at c2 ⊢; omega⟩))
  · exact .inr (.inr (.inr ⟨⟨_, _, O, O', rfl⟩, by simp [ne] at c2 ⊢; omega⟩))

/-- A step that exchanges the two choices covers everything but two short ends. -/
theorem exchange {e k : Nat} {u v : List Click} (U : Mixed p D a e (outer p) (inner p) u)
    (V : Mixed p D a e (inner p) (outer p) v) (n : Near k u v) :
    (u.length : Int) + 2 ^ (p + 4) ≤ k + D (p + 7) := by
  have h := tall_rule p
  have K := tall_crit p
  obtain ⟨_, _, ⟨y1, z1, Y1, rfl⟩, ⟨y2, z2, Y2, rfl⟩, eu⟩ := U
  obtain ⟨_, _, ⟨y3, z3, Y3, rfl⟩, ⟨y4, z4, Y4, rfl⟩, ev⟩ := V
  obtain ⟨s, x, x', q, e1, e2, _, l⟩ := n
  have h1 := crit_side h law K (s := s) (x := x ++ q) (x' := x' ++ q) Y1 Y3
    (by rw [eu] at e1; simpa using e1) (by rw [ev] at e2; simpa using e2)
  have h2 := crit_side h law K (s := back q) (x := back x' ++ back s) (x' := back x ++ back s)
    Y4 Y2
    (by have := congrArg back (ev.symm.trans e2); simpa [back_append, back_cons] using this)
    (by have := congrArg back (eu.symm.trans e1); simpa [back_append, back_cons] using this)
  have l1 := Y1.2
  have l4 := Y4.2
  have t := congrArg List.length e1
  have top := (crit_last h law K).1
  have pr : D (p + 7) = 2 * (1 + D (p + 6) - P (p + 7)) := price law (p + 6)
  have q3 := pow_three p
  have q4 := pow_four p
  rw [Conf.home_rows, Conf.home_val, outer_val law] at l1 l4
  simp at t h2
  omega

/-! ### Numbers -/

theorem low_numbers : D (p + 6) = 24 * 2 ^ (p + 2) - 22 ∧ D (p + 7) = 40 * 2 ^ (p + 2) - 34 := by
  have h := tall_rule p
  have K := tall_crit p
  have n := flat_numbers h law (crit_short h law K (p + 3) (by omega))
  have t4 : P (p + 4) = 3 := by
    have le := law.le (two p) (by
      simp only [two_rows, two_set]
      exact .inl (.inr (.inr (.inl (List.sublist_cons_self _ _)))))
    rw [two_val, n.2.2.1, two_rows] at le
    have le : 3 ≤ P (p + 4) := le
    obtain ⟨T, rT, fT, vT⟩ := law.eq (p + 2)
    have vT : T.val a = P (p + 4) := vT
    have w := Conf.val_of_set a T
    rcases tall_cases fT with f | f
    · rcases far_cases f with s | s | s | s | s
      · rw [s] at w; simp at w; omega
      · omega
      · omega
      · omega
      · rw [s.2] at w; simp at w; omega
    · omega
  have t5 := crit_five h law K
  have t6 : P (p + 6) = 0 := by
    obtain ⟨T, rT, fT, vT⟩ := law.eq (p + 4)
    have vT : T.val a = P (p + 6) := vT
    have w := Conf.val_of_set a T
    rcases tall_cases fT with f | f
    · rcases far_cases f with s | s | s | s | s
      · rw [s] at w; simp at w; omega
      all_goals omega
    · omega
  have t7 := (crit_last h law K).1
  have q4 : D (p + 4) = 2 * (1 + D (p + 3) - P (p + 4)) := price law (p + 3)
  have q5 : D (p + 5) = 2 * (1 + D (p + 4) - P (p + 5)) := price law (p + 4)
  have q6 : D (p + 6) = 2 * (1 + D (p + 5) - P (p + 6)) := price law (p + 5)
  have q7 : D (p + 7) = 2 * (1 + D (p + 6) - P (p + 7)) := price law (p + 6)
  have g5 : a (p + 5) = D (p + 5) - D (p + 4) - 1 := worth law (p + 4)
  have e2 := pow_two p
  have e3 := pow_three p
  have e4 := pow_four p
  omega

theorem high_numbers : ∀ e, D (p + 8 + e) =
    2 ^ (e + 1) * (D (p + 6) + 3) - 4 + 2 * D (p + 7) - 2 * D (p + 6)
  | 0 => by
    have t : P (p + 8) = (rest p 0).val a := above_peak law 0
    have q : D (p + 8) = 2 * (1 + D (p + 7) - P (p + 8)) := price law (p + 7)
    have t : P (p + 8) = 0 := by rw [t]; simp [rest, Conf.home_val]
    simp only [Nat.zero_add, Nat.add_zero, Int.pow_succ, Int.pow_zero]
    omega
  | e + 1 => by
    have ih := high_numbers e
    have t : P (p + 9 + e) = (rest p (e + 1)).val a := by
      have := above_peak law (e + 1)
      rwa [show p + 6 + (e + 1) + 2 = p + 9 + e by omega] at this
    have t : P (p + 9 + e) = a (p + 7) := by rw [t]; simp [rest]
    have q : D (p + 9 + e) = 2 * (1 + D (p + 8 + e) - P (p + 9 + e)) := by
      have := price law (p + 8 + e)
      rwa [show p + 8 + e + 1 = p + 9 + e by omega] at this
    have g : a (p + 7) = D (p + 7) - D (p + 6) - 1 := worth law (p + 6)
    rw [show p + 8 + (e + 1) = p + 9 + e by omega, q, ih, t, g, Int.pow_succ (2 : Int) (e + 1)]
    rw [Int.mul_right_comm]
    generalize (2 : Int) ^ (e + 1) * (D (p + 6) + 3) = z
    omega

end

/-- **The widest known rearrangement.** On `p + 8 + e` rows two shortest scripts of the rule
`Tall p` use the same tiles. If shortest scripts with these tiles lead from one to the other and
neighbors differ inside at most `k` consecutive clicks, then `k` is at least
`3 * 2 ^ (p + 6 + e) - 19 * 2 ^ (e + 1) - 2 ^ (p + 4) + 6`, and at most `9 * 2 ^ (p + 4) - 34`
clicks of the script lie outside the window. -/
theorem wide (p e : Nat) : ∃ u v : List Click,
    Shortest (Tall p) (p + 8 + e) u ∧ Shortest (Tall p) (p + 8 + e) v ∧ u.Perm v ∧ ∀ k : Nat,
      Link k (fun w => Shortest (Tall p) (p + 8 + e) w ∧ w.Perm u) u v →
        3 * 2 ^ (p + 6 + e) + 6 ≤ k + 19 * 2 ^ (e + 1) + 2 ^ (p + 4) ∧
        u.length + 34 ≤ k + 9 * 2 ^ (p + 4) := by
  have h := tall_rule p
  have K := tall_crit p
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  have top := (crit_last h law K).1
  have gap := crit_gap h law K
  have a2 := (flat_numbers h law (crit_short h law K (p + 3) (by omega))).2.2.1
  obtain ⟨x, X, OX⟩ := opens_exists law (outer_rows p) (by rw [outer_set]; exact K.first)
    (by rw [outer_val law]; exact top.symm) e
  obtain ⟨y, Y, OY⟩ := opens_exists law (inner_rows p) (by rw [inner_set]; exact K.second)
    (by rw [inner_val]; omega) e
  have n1 : p + 8 + e = p + 7 + e + 1 := by omega
  have iff : ∀ w, Shortest (Tall p) (p + 8 + e) w ↔
      Up (Tall p) D a (.home (p + 8 + e)) (.home (p + 7 + e)) w := by
    intro w; rw [n1]; exact shortest_iff h law (p + 7 + e) w
  have join : ∀ {x y : List Click}, Up (Tall p) D a (.home (p + 7 + e)) (rest p e) x →
      Up (Tall p) D a (.home (p + 7 + e)) (rest p e) y →
      Shortest (Tall p) (p + 8 + e)
        (x ++ ((p + 8 + e, true) :: [(p + 8 + e, true)] ++ back y)) := by
    intro x y X Y
    have := Up.cross law (x := .home (p + 7 + e)) (rest_rows p e) (rest_ok p e)
      (above_peak law e).symm X Y.undo
    rw [iff]
    rw [show p + 6 + e + 2 = p + 8 + e by omega] at this
    rw [n1] at this ⊢
    simpa using this
  have U := join X Y
  have V := join Y X
  have MU : Mixed p D a e (outer p) (inner p) _ := ⟨x, y, OX, OY, rfl⟩
  have MV : Mixed p D a e (inner p) (outer p) _ := ⟨y, x, OY, OX, rfl⟩
  have same := trade (m := (p + 8 + e, true) :: [(p + 8 + e, true)]) X.1 Y.1
  refine ⟨_, _, U, V, same, fun k L => ?_⟩
  obtain ⟨c, C⟩ := mixed_cases law e
  generalize eu : x ++ ((p + 8 + e, true) :: [(p + 8 + e, true)] ++ back y) = u at *
  generalize ev : y ++ ((p + 8 + e, true) :: [(p + 8 + e, true)] ++ back x) = v at *
  -- the tiles tell how often the second set is chosen
  have some : ∀ w, Mixed p D a e (outer p) (inner p) w ∨ Mixed p D a e (inner p) (outer p) w ∨ True
      := fun _ => .inr (.inr trivial)
  have cu : clicks (p + 5) u = c + 2 := by
    obtain ⟨c', K'⟩ := sorted law e
    sorry
  have key : (u.length : Int) + 2 ^ (p + 4) ≤ k + D (p + 7) := by
    clear V ev same
    have step : ∀ {u' v' : List Click},
        Link k (fun w => Shortest (Tall p) (p + 8 + e) w ∧ w.Perm u) u' v' →
        Mixed p D a e (outer p) (inner p) u' → Mixed p D a e (inner p) (outer p) v' →
        (u.length : Int) + 2 ^ (p + 4) ≤ k + D (p + 7) := by
      intro u' v' L
      induction L with
      | @refl u' s =>
        intro M N
        have := exchange law M N (k := k) ⟨u', [], [], [], by simp, by simp, rfl, Nat.zero_le _⟩
        rw [← s.2.length_eq]; exact this
      | @step u' w v' s n L ih =>
        intro M N
        have sw := L.first
        have cw := clicks_perm (p + 5) sw.2
        rcases C w ((iff w).1 sw.1) with ⟨_, d⟩ | ⟨Q, _⟩ | ⟨Q, _⟩ | ⟨_, d⟩
        · omega
        · exact ih Q N
        · have := exchange law M Q n
          rw [← s.2.length_eq]; exact this
        · omega
    exact step L MU MV
  have lu := ((iff u).1 U).2
  rw [Conf.home_rows, Conf.home_val, Conf.home_val] at lu
  have n6 := low_numbers law
  have n8 := high_numbers law e
  rw [n8, n6.1, n6.2] at lu
  rw [n6.2] at key
  have c1 := cast_pow (p + 6 + e)
  have c2 := cast_pow (e + 1)
  have c3 := cast_pow (p + 4)
  have s1 : (2 : Int) ^ (p + 6 + e) = 8 * (2 ^ (e + 1) * 2 ^ (p + 2)) := by
    rw [← Int.pow_add]
    sorry
  have s2 : (2 : Int) ^ (p + 4) = 4 * 2 ^ (p + 2) := by have := pow_two p; have := pow_four p; omega
  have s3 : (2 : Int) ^ (e + 1) * (24 * 2 ^ (p + 2) - 22 + 3) =
      24 * (2 ^ (e + 1) * 2 ^ (p + 2)) - 19 * 2 ^ (e + 1) := by
    sorry
  constructor
  · apply Int.ofNat_le.1
    push_cast
    omega
  · omega

end NightReorder
