-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Where a turning disc can usefully stop

Prepend `FourSelectors.lean`. It supplies ordered fields and the tactics `ring` and `lin`.

A flat twisty puzzle is a set of overlapping discs. The pieces are what the circles cut. A disc can
turn by any angle when no piece crosses its circle, and it can stop anywhere. This file finds the
stops at which another disc can start to turn, and gives a small puzzle that needs such a stop.

What is proved:

* `three_points`. Two different circles meet in at most two points.
* `many` and `covered`. If a circle passes through the inside of a disc, arbitrarily many of its
  points lie there. So if finitely many circles cover that arc, one of them is the circle itself.
* `free_iff`. A disc can turn exactly when every disc clears it, that is, when inside no other disc
  a piece crosses its circle.
* `stop_list`. After a first turn of disc `i` it clears disc `j` exactly when the turn takes the
  center of some disc `k` of the layout to the center of `j` and both have the same radius. So the
  useful stops are the angles at the center of `i` between centers of equal distance and equal
  radius.
* `later_stop` and `finitely_many_stops`. In every later position the same holds for the circles that
  are cut all along inside disc `i` at that time. There are finitely many useful stops.
* `clean_forever` and `inside_clean`. Call a layout clean if every useful stop from the start clears
  everything. Then such stops never change the picture of cuts, so every disc stays free. If all discs
  of a layout belong to a clean one and all earlier turns ended at stops of the clean one, then again
  only such stops are of use.
* `row_stops`, `row_rigid`, `four_legal`, `four_cycle` and `irregular`. Four discs of radius 6 stand at
  (-6, 8), (0, 0), (10, 0) and (16, 8). All their useful stops from the start are listed. Turns that
  clear every disc do nothing at all. With the stop of cosine -3/5 there are four legal turns after
  which every disc is free and every plate is back, while the three lenses have moved around a
  cycle. Repeating this turn never gives whole turns, so its angle is no fraction of a whole turn.

The numbers are any ordered field, for example the real numbers. Discs, circles, cuts and turns are
the real ones in the plane: a turn is a cosine and a sine, the cuts are sets of points, a turn carries
along every point strictly inside the disc, and a disc is free only if every point of its circle is
on a cut. Nothing is rounded and no list of positions is assumed.

What is not covered. Layouts are finite lists here. The description of clean layouts by regular
polygons, the results on two and three discs, the test for layouts without triple overlaps and the
count of 24 positions for the bent row are written or computed in
research/universal/flat_disc_stops.md. That a piece is crossed exactly when a point of the circle is
not on a cut is the meaning given to the words here.

Nearest earlier results. Hearn, Kretschmer, Rokicki, Streeter and Vergo, "Two-disk compound symmetry
groups", https://arxiv.org/abs/2302.12950, treat two discs with listed turns and no stops in between.
TurningStops.lean proves the same kind of list for caps on a ball whose axes meet in one point.
StopLists.lean proves for all such puzzles that every play is a walk between stops. No earlier list of
useful stops for discs in the plane was found.
-/

namespace FlatDiscStops
open FourSelectors

set_option linter.unusedSectionVars false

/-! ## Small additions to the arithmetic -/

theorem mul_inv {R : Type} [Num R] (a : R) (h : a ≠ 0) : a * Num.inv a = 1 := by
  rw [one_eq]; exact Num.mul_inv' a h

theorem mul_nonneg {R : Type} [Num R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Num.mul_nonneg' a b ha hb

theorem mul_pos {R : Type} [Num R] {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have e := mul_lt_left ha hb
  rwa [mul_zero] at e

theorem inv_pos {R : Type} [Num R] {a : R} (h : 0 < a) : 0 < Num.inv a := by
  have e := mul_inv a fun k => ne_of_lt h k.symm
  intro k
  have f := mulLE (le_of_lt h) k
  lin [zero_lt_one (R := R)]

/-! ## Points, circles and turns -/

section Plane

variable {R : Type} [Num R]

theorem mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases Classical.em (a = 0) with e | e
  · exact Or.inl e
  · refine Or.inr ?_
    have f := mul_inv a e
    have g := mulEQ h (Num.inv a)
    have k := mulEQ f b
    lin only [g, k]

theorem square_nonneg (a : R) : 0 ≤ a * a := by
  rcases Num.le_total' 0 a with h | h
  · exact mul_nonneg h h
  · have e := mulLE h h
    lin only [e]

theorem square_zero {a : R} (h : a * a = 0) : a = 0 := (mul_eq_zero h).elim id id

theorem squares_zero {a b : R} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have p := square_nonneg a
  have q := square_nonneg b
  exact ⟨square_zero (by lin), square_zero (by lin)⟩

theorem square_pos {a : R} (h : a ≠ 0) : 0 < a * a := by
  have p := square_nonneg a
  intro k
  exact h (square_zero (Num.le_antisymm' _ _ k p))

theorem same_root {a b : R} (ha : 0 < a) (hb : 0 < b) (h : a * a = b * b) : a = b := by
  have e : (a - b) * (a + b) = 0 := by lin only [h]
  rcases mul_eq_zero e with e | e
  · lin only [e]
  · exact absurd e (by lin)

/-- A point of the plane. -/
structure Pt (R : Type) where
  x : R
  y : R

omit [Num R] in
theorem Pt.ext' {p q : Pt R} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; cases hx; cases hy; rfl

/-- The squared distance. -/
def gap (p q : Pt R) : R := (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y)

/-- A circle with its disc. The radius is positive. -/
structure Disc (R : Type) [Num R] where
  c : Pt R
  r : R
  pos : 0 < r

theorem Disc.ext' {a b : Disc R} (hc : a.c = b.c) (hr : a.r = b.r) : a = b := by
  cases a; cases b; cases hc; cases hr; rfl

/-- `p` lies on the circle. -/
def Disc.On (a : Disc R) (p : Pt R) : Prop := gap p a.c = a.r * a.r

/-- `p` lies strictly inside the disc. -/
def Disc.In (a : Disc R) (p : Pt R) : Prop := gap p a.c < a.r * a.r

/-- A turn, given by the cosine `u` and the sine `v` of its angle. -/
structure Turn (R : Type) [Num R] where
  u : R
  v : R
  unit : u * u + v * v = 1

theorem Turn.ext' {s t : Turn R} (hu : s.u = t.u) (hv : s.v = t.v) : s = t := by
  cases s; cases t; cases hu; cases hv; rfl

/-- The turn that changes nothing. -/
def Turn.rest : Turn R := ⟨1, 0, by ring⟩

/-- The same turn backwards. -/
def Turn.back (t : Turn R) : Turn R := ⟨t.u, -t.v, by lin only [t.unit]⟩

/-- Turning the plane about the point `o`. -/
def Turn.about (t : Turn R) (o p : Pt R) : Pt R :=
  ⟨o.x + (t.u * (p.x - o.x) - t.v * (p.y - o.y)), o.y + (t.v * (p.x - o.x) + t.u * (p.y - o.y))⟩

theorem about_back (t : Turn R) (o p : Pt R) : t.about o (t.back.about o p) = p := by
  have e := t.unit
  apply Pt.ext' <;> simp only [Turn.about, Turn.back]
  · lin only [mulEQ e (p.x - o.x)]
  · lin only [mulEQ e (p.y - o.y)]

theorem back_about (t : Turn R) (o p : Pt R) : t.back.about o (t.about o p) = p := by
  have e := t.unit
  apply Pt.ext' <;> simp only [Turn.about, Turn.back]
  · lin only [mulEQ e (p.x - o.x)]
  · lin only [mulEQ e (p.y - o.y)]

theorem about_rest (o p : Pt R) : (Turn.rest : Turn R).about o p = p := by
  apply Pt.ext' <;> simp only [Turn.about, Turn.rest] <;> ring

theorem gap_about (t : Turn R) (o p q : Pt R) : gap (t.about o p) (t.about o q) = gap p q := by
  have e := t.unit
  simp only [gap, Turn.about]
  lin only [mulEQ e ((p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y))]

theorem about_center (t : Turn R) (o : Pt R) : t.about o o = o := by
  apply Pt.ext' <;> simp only [Turn.about] <;> ring

theorem gap_center (t : Turn R) (o p : Pt R) : gap (t.about o p) o = gap p o := by
  have e := gap_about t o p o
  rwa [about_center] at e

/-- A disc keeps its inside under its own turns. -/
theorem In_about (a : Disc R) (t : Turn R) (p : Pt R) : a.In (t.about a.c p) ↔ a.In p := by
  simp only [Disc.In, gap_center]

/-- The disc carried along by a turn about `o`. -/
def Disc.carry (a : Disc R) (t : Turn R) (o : Pt R) : Disc R := ⟨t.about o a.c, a.r, a.pos⟩

theorem On_carry (a : Disc R) (t : Turn R) (o p : Pt R) : (a.carry t o).On p ↔ a.On (t.back.about o p) := by
  have e := gap_about t o (t.back.about o p) a.c
  rw [about_back] at e
  simp only [Disc.On, Disc.carry]
  rw [e]

theorem gap_zero {p q : Pt R} (h : gap p q = 0) : p = q := by
  have e := squares_zero h
  exact Pt.ext' (by lin only [e.1]) (by lin only [e.2])

/-! ## Two circles -/

/-- **Two different circles meet in at most two points.** So three common points, and even more so
an arc, determine a circle. -/
theorem three_points {a b : Disc R} {p q s : Pt R} (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s)
    (ap : a.On p) (aq : a.On q) (as : a.On s) (bp : b.On p) (bq : b.On q) (bs : b.On s) : a = b := by
  simp only [Disc.On, gap] at ap aq as bp bq bs
  -- the differences of the three points are orthogonal to the line of centers
  have h1 : (b.c.x - a.c.x) * (p.x - q.x) + (b.c.y - a.c.y) * (p.y - q.y) = 0 := by
    have e : 2 * ((b.c.x - a.c.x) * (p.x - q.x) + (b.c.y - a.c.y) * (p.y - q.y)) = 0 := by
      lin only [ap, aq, bp, bq]
    lin only [e]
  have h2 : (b.c.x - a.c.x) * (p.x - s.x) + (b.c.y - a.c.y) * (p.y - s.y) = 0 := by
    have e : 2 * ((b.c.x - a.c.x) * (p.x - s.x) + (b.c.y - a.c.y) * (p.y - s.y)) = 0 := by
      lin only [ap, as, bp, bs]
    lin only [e]
  have same : a.c = b.c := by
    apply Classical.byContradiction
    intro ne
    have D : gap b.c a.c ≠ 0 := fun z => ne (gap_zero z).symm
    -- so the three points lie on one line
    have cross : (p.x - q.x) * (p.y - s.y) - (p.y - q.y) * (p.x - s.x) = 0 := by
      have z : gap b.c a.c * ((p.x - q.x) * (p.y - s.y) - (p.y - q.y) * (p.x - s.x)) = 0 := by
        simp only [gap]
        have e1 := mulEQ h1 ((b.c.x - a.c.x) * (p.y - s.y) - (b.c.y - a.c.y) * (p.x - s.x))
        have e2 := mulEQ h2 ((b.c.y - a.c.y) * (p.x - q.x) - (b.c.x - a.c.x) * (p.y - q.y))
        lin only [e1, e2]
      exact (mul_eq_zero z).resolve_left D
    have n1 : gap p q = 2 * ((p.x - q.x) * (p.x - a.c.x) + (p.y - q.y) * (p.y - a.c.y)) := by
      simp only [gap]; lin only [ap, aq]
    have n2 : gap p s = 2 * ((p.x - s.x) * (p.x - a.c.x) + (p.y - s.y) * (p.y - a.c.y)) := by
      simp only [gap]; lin only [ap, as]
    have side : gap p q ≠ 0 := fun z => pq (gap_zero z)
    have lag : gap p q * gap p s = ((p.x - q.x) * (p.x - s.x) + (p.y - q.y) * (p.y - s.y)) *
        ((p.x - q.x) * (p.x - s.x) + (p.y - q.y) * (p.y - s.y)) := by
      have e := mulEQ cross ((p.x - q.x) * (p.y - s.y) - (p.y - q.y) * (p.x - s.x))
      simp only [gap]; lin only [e]
    have lin' : gap p q * gap p s = ((p.x - q.x) * (p.x - s.x) + (p.y - q.y) * (p.y - s.y)) * gap p q := by
      have e1 := mulEQ n2 (gap p q)
      have e2 := mulEQ n1 ((p.x - q.x) * (p.x - s.x) + (p.y - q.y) * (p.y - s.y))
      have e3 := mulEQ cross ((p.y - a.c.y) * (p.x - q.x) - (p.x - a.c.x) * (p.y - q.y))
      simp only [gap] at e1 e2 ⊢
      lin only [e1, e2, e3]
    have key : ((p.x - q.x) * (p.x - s.x) + (p.y - q.y) * (p.y - s.y)) *
        (((p.x - q.x) * (p.x - s.x) + (p.y - q.y) * (p.y - s.y)) - gap p q) = 0 := by
      lin only [lag, lin']
    rcases mul_eq_zero key with z | z
    · rw [z, zero_mul] at lin'
      exact ps (gap_zero ((mul_eq_zero lin').resolve_left side))
    · have m : (p.x - q.x) * (p.x - s.x) + (p.y - q.y) * (p.y - s.y) = gap p q := by lin only [z]
      have f : gap p s = gap p q := by
        have e : gap p q * (gap p s - gap p q) = 0 := by rw [m] at lin'; lin only [lin']
        have e := (mul_eq_zero e).resolve_left side
        lin only [e]
      refine qs (gap_zero ?_)
      simp only [gap] at m f ⊢
      lin only [m, f]
  refine Disc.ext' same (same_root a.pos b.pos ?_)
  rw [same] at ap
  lin only [ap, bp]

/-! ## An arc has as many points as you like

Let `p` be a point of circle `a` strictly inside disc `b`. For every large `S` the point of the
circle that comes from `p` by the turn with cosine `(S S - 1) / (S S + 1)` is still inside. -/

/-- The point of circle `a` reached from `p` by the turn with parameter `S`. -/
def slide (a : Disc R) (p : Pt R) (S : R) : Pt R :=
  ⟨p.x + Num.inv (S * S + 1) * (-2 * (p.x - a.c.x) - 2 * S * (p.y - a.c.y)),
   p.y + Num.inv (S * S + 1) * (2 * S * (p.x - a.c.x) - 2 * (p.y - a.c.y))⟩

theorem slide_pos (S : R) : (0 : R) < S * S + 1 := by
  have e := square_nonneg S
  lin [zero_lt_one (R := R)]

theorem slide_inv (S : R) : (S * S + 1) * Num.inv (S * S + 1) = 1 :=
  mul_inv _ fun e => ne_of_lt (slide_pos S) e.symm

theorem slide_on {a : Disc R} {p : Pt R} (h : a.On p) (S : R) : a.On (slide a p S) := by
  have e := slide_inv S
  simp only [Disc.On, gap, slide] at h ⊢
  generalize Num.inv (S * S + 1) = J at e
  have w := mulEQ e (J * 4 * ((p.x - a.c.x) * (p.x - a.c.x) + (p.y - a.c.y) * (p.y - a.c.y)))
  lin only [h, w]

theorem slide_in {a b : Disc R} {p : Pt R} (S : R)
    (hS : S * (4 * ((p.y - b.c.y) * (p.x - a.c.x) - (p.x - b.c.x) * (p.y - a.c.y))) +
        (4 * gap p a.c - 4 * ((p.x - b.c.x) * (p.x - a.c.x) + (p.y - b.c.y) * (p.y - a.c.y))) <
      (b.r * b.r - gap p b.c) * (S * S + 1)) : b.In (slide a p S) := by
  have e := slide_inv S
  have q := inv_pos (slide_pos S)
  simp only [Disc.In, gap, slide] at hS ⊢
  generalize Num.inv (S * S + 1) = J at e q
  have k := mulLT hS q
  have w1 := mulEQ e (b.r * b.r - ((p.x - b.c.x) * (p.x - b.c.x) + (p.y - b.c.y) * (p.y - b.c.y)))
  have w2 := mulEQ e (J * 4 * ((p.x - a.c.x) * (p.x - a.c.x) + (p.y - a.c.y) * (p.y - a.c.y)))
  lin only [k, w1, w2]

theorem slide_inj {a : Disc R} {p : Pt R} (h : a.On p) {S T : R} (hS : 0 < S) (hT : 0 < T)
    (e : slide a p S = slide a p T) : S = T := by
  have i := slide_inv S
  have j := slide_inv T
  have ex := congrArg Pt.x e
  have ey := congrArg Pt.y e
  simp only [Disc.On, gap, slide] at h ex ey
  generalize Num.inv (S * S + 1) = J at i ex ey
  generalize Num.inv (T * T + 1) = K at j ex ey
  have n : a.r * a.r ≠ 0 := fun z => ne_of_lt (mul_pos a.pos a.pos) z.symm
  have z : a.r * a.r * (J - K) = 0 := by
    have e1 := mulEQ ex (p.x - a.c.x)
    have e2 := mulEQ ey (p.y - a.c.y)
    have e3 := mulEQ h J
    have e4 := mulEQ h K
    have t : 2 * (a.r * a.r * (J - K)) = 0 := by lin only [e1, e2, e3, e4]
    lin only [t]
  have jk : J = K := by
    have t := (mul_eq_zero z).resolve_left n
    lin only [t]
  subst jk
  apply same_root hS hT
  have t1 := mulEQ i (T * T + 1)
  have t2 := mulEQ j (S * S + 1)
  lin only [t1, t2]

theorem nat_lt {m n : Nat} (h : m < n) : (nat m : R) < nat n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have e : (nat (m + k + 1) : R) = nat m + nat (k + 1) := by rw [Nat.add_assoc, nat_add]
  have p := nat_pos (R := R) k
  rw [e]
  lin only [p]

/-- **If one point of a circle lies strictly inside a disc, then arbitrarily many points do.** -/
theorem many {a b : Disc R} {p : Pt R} (on : a.On p) (ins : b.In p) (N : Nat) :
    ∃ l : List (Pt R), l.length = N ∧ l.Nodup ∧ ∀ q ∈ l, a.On q ∧ b.In q := by
  have g : 0 < b.r * b.r - gap p b.c := pos_sub ins
  have gi := mul_inv _ (fun e => ne_of_lt g e.symm)
  have gp := inv_pos g
  -- the two coefficients, and a bound for the parameter
  let A : R := 4 * ((p.y - b.c.y) * (p.x - a.c.x) - (p.x - b.c.x) * (p.y - a.c.y))
  let B : R := 4 * gap p a.c - 4 * ((p.x - b.c.x) * (p.x - a.c.x) + (p.y - b.c.y) * (p.y - a.c.y))
  let L : R := (A * A + B * B + 2) * Num.inv (b.r * b.r - gap p b.c) + 1
  have Lb : ∀ k : Nat, 1 ≤ L + nat k := by
    intro k
    have s1 := square_nonneg A
    have s2 := square_nonneg B
    have s3 := mul_nonneg (show 0 ≤ A * A + B * B + 2 by lin [nat_nonneg (R := R) 2]) (le_of_lt gp)
    have s4 := nat_nonneg (R := R) k
    show 1 ≤ (A * A + B * B + 2) * Num.inv (b.r * b.r - gap p b.c) + 1 + nat k
    lin only [s3, s4]
  have Lp : ∀ k : Nat, 0 < L + nat k := fun k => lt_of_lt_of_le zero_lt_one (Lb k)
  have good : ∀ k : Nat, b.In (slide a p (L + nat k)) := by
    intro k
    apply slide_in
    show (L + nat k) * A + B < _
    have one := Lb k
    have pos := Lp k
    have big : A * A + B * B + 2 < (b.r * b.r - gap p b.c) * (L + nat k) := by
      have s4 := mul_nonneg (le_of_lt g) (nat_nonneg (R := R) k)
      have s5 := mulEQ gi (A * A + B * B + 2)
      show A * A + B * B + 2 < (b.r * b.r - gap p b.c) *
        ((A * A + B * B + 2) * Num.inv (b.r * b.r - gap p b.c) + 1 + nat k)
      generalize Num.inv (b.r * b.r - gap p b.c) = J at s5
      lin only [s4, s5, g]
    generalize L + nat k = S at one pos big
    generalize b.r * b.r - gap p b.c = G at g big
    generalize A = A at big
    generalize B = B at big
    have t1 := mulLT big pos
    have a1 := square_nonneg (A - 1)
    have a2 := square_nonneg (A + 1)
    have b1 := square_nonneg (B - 1)
    have b2 := square_nonneg (B + 1)
    have a3 : A ≤ A * A + 1 := by
      have := square_nonneg A
      lin
    have b3 : B ≤ B * B + 1 := by
      have := square_nonneg B
      lin
    have m1 := mulLE a3 (le_of_lt pos)
    have m2 := mulLE (show 0 ≤ B * B + 1 by
      have := square_nonneg B
      lin) one
    lin only [t1, m1, m2, b3, g]
  refine ⟨(List.range N).map fun k => slide a p (L + nat k), by simp, ?_, ?_⟩
  · refine List.Pairwise.map _ ?_ (List.nodup_range N)
    intro m n ne e
    apply ne
    have e := slide_inj on (Lp m) (Lp n) e
    rcases Nat.lt_trichotomy m n with h | h | h
    · have t := nat_lt (R := R) h
      exact absurd e (ne_of_lt (by lin only [t]))
    · exact h
    · have t := nat_lt (R := R) h
      exact absurd e.symm (ne_of_lt (by lin only [t]))
  · intro q hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hq
    exact ⟨slide_on on _, good k⟩

/-! ## Cuts, free discs and plays

A move turns one disc. A history is a list of moves with the latest one first. -/

/-- The point `p` lies on a cut after the history. At the start the cuts are all circles. A turn
carries along everything strictly inside the disc. -/
def Cut (L : List (Disc R)) : List (Disc R × Turn R) → Pt R → Prop
  | [], p => ∃ k ∈ L, k.On p
  | (d, t) :: m, p => (d.In p ∧ Cut L m (t.back.about d.c p)) ∨ (¬ d.In p ∧ Cut L m p)

/-- No piece crosses the circle of `j`, so disc `j` can turn. -/
def Free (L : List (Disc R)) (m : List (Disc R × Turn R)) (j : Disc R) : Prop := ∀ p, j.On p → Cut L m p

/-- Strictly inside disc `i` no piece crosses the circle of `j`. -/
def Clears (L : List (Disc R)) (m : List (Disc R × Turn R)) (i j : Disc R) : Prop :=
  ∀ p, j.On p → i.In p → Cut L m p

/-- Every disc was free when it turned. -/
def Legal (L : List (Disc R)) : List (Disc R × Turn R) → Prop
  | [] => True
  | (d, _) :: m => d ∈ L ∧ Free L m d ∧ Legal L m

/-- **A disc is free exactly when every disc clears it.** -/
theorem free_iff {L : List (Disc R)} {m : List (Disc R × Turn R)} (h : Legal L m) {j : Disc R} (hj : j ∈ L) :
    Free L m j ↔ ∀ i ∈ L, Clears L m i j := by
  constructor
  · intro f i _ p hp _
    exact f p hp
  · intro c p hp
    rcases Classical.em (∃ i ∈ L, i.In p) with ⟨i, hi, hin⟩ | out
    · exact c i hi p hp hin
    · clear c
      induction m with
      | nil => exact ⟨j, hj, hp⟩
      | cons a m ih =>
        obtain ⟨d, t⟩ := a
        exact Or.inr ⟨fun k => out ⟨d, h.1, k⟩, ih h.2.2⟩

theorem split_length {X : Type} (f : X → Bool) : ∀ l : List X,
    l.length = (l.filter f).length + (l.filter fun x => !f x).length
  | [] => rfl
  | x :: l => by
    have e := split_length f l
    cases h : f x <;> simp [List.filter, h] <;> omega

/-- If a list has more than twice as many different entries as there are boxes, some box holds
three of them. -/
theorem three_in_one {X B : Type} (P : B → X → Prop) : ∀ (L : List B) (l : List X), l.Nodup → 2 * L.length < l.length →
    (∀ x ∈ l, ∃ b ∈ L, P b x) →
    ∃ b ∈ L, ∃ x ∈ l, ∃ y ∈ l, ∃ z ∈ l, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ P b x ∧ P b y ∧ P b z
  | [], [], _, h, _ => absurd h (by simp)
  | [], x :: l, _, _, c => by
    obtain ⟨b, hb, _⟩ := c x (List.mem_cons_self _ _)
    exact nomatch hb
  | b :: L, l, nd, h, c => by
    have : ∀ x, Decidable (P b x) := fun _ => Classical.propDecidable _
    have split := split_length (fun x => decide (P b x)) l
    have sub1 : ∀ x ∈ l.filter (fun x => decide (P b x)), x ∈ l ∧ P b x := by
      intro x hx
      have := List.mem_filter.1 hx
      exact ⟨this.1, of_decide_eq_true this.2⟩
    have nd1 : (l.filter fun x => decide (P b x)).Nodup := nd.filter _
    rcases e : l.filter (fun x => decide (P b x)) with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
    case cons.cons.cons =>
      rw [e] at sub1 nd1
      have hx := sub1 x (by simp)
      have hy := sub1 y (by simp)
      have hz := sub1 z (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd1
      exact ⟨b, List.mem_cons_self _ _, x, hx.1, y, hy.1, z, hz.1, nd1.1.1, nd1.1.2.1, nd1.2.1.1, hx.2, hy.2, hz.2⟩
    all_goals
      rw [e] at split
      obtain ⟨k, hk, x, hx, y, hy, z, hz, r⟩ := three_in_one P L (l.filter (fun x => !decide (P b x)))
        (nd.filter _) (by simp only [List.length_nil, List.length_cons] at split h; omega) (by
          intro x hx
          have hx := List.mem_filter.1 hx
          obtain ⟨k, hk, pk⟩ := c x hx.1
          rcases List.mem_cons.1 hk with rfl | hk
          · have := hx.2
            simp [pk] at this
          · exact ⟨k, hk, pk⟩)
      exact ⟨k, List.mem_cons_of_mem _ hk, x, (List.mem_filter.1 hx).1, y, (List.mem_filter.1 hy).1,
        z, (List.mem_filter.1 hz).1, r⟩

/-- **An arc fixes its circle.** If finitely many circles cover the part of circle `j` strictly
inside disc `i`, and there is such a part, then one of them is circle `j`. -/
theorem covered {i j : Disc R} {p : Pt R} (on : j.On p) (ins : i.In p) (L : List (Disc R))
    (h : ∀ q, j.On q → i.In q → ∃ k ∈ L, k.On q) : j ∈ L := by
  obtain ⟨l, len, nd, hl⟩ := many on ins (2 * L.length + 1)
  obtain ⟨k, hk, x, hx, y, hy, z, hz, xy, xz, yz, kx, ky, kz⟩ :=
    three_in_one (fun (k : Disc R) q => k.On q) L l nd (by omega) fun q hq => h q (hl q hq).1 (hl q hq).2
  rw [← three_points xy xz yz kx ky kz (hl x hx).1 (hl y hy).1 (hl z hz).1]
  exact hk

/-- **The list of stops from the start.** Let circle `j` pass through the inside of disc `i`. After
disc `i` turns by `t`, it clears `j` exactly when the turn carries a disc `k` of the layout onto disc
`j`: the radii are equal and the turn takes the center of `k` to the center of `j`. -/
theorem stop_list (L : List (Disc R)) {i j : Disc R} {p : Pt R} (on : j.On p) (ins : i.In p) (t : Turn R) :
    Clears L [(i, t)] i j ↔ ∃ k ∈ L, k.r = j.r ∧ t.about i.c k.c = j.c := by
  constructor
  · intro h
    have c := covered on ins (L.map fun k => k.carry t i.c) (by
      intro q hq hin
      rcases h q hq hin with ⟨_, k, hk, o⟩ | ⟨n, _⟩
      · exact ⟨_, List.mem_map_of_mem _ hk, (On_carry k t i.c q).2 o⟩
      · exact absurd hin n)
    obtain ⟨k, hk, e⟩ := List.mem_map.1 c
    have e : k.carry t i.c = j := e
    exact ⟨k, hk, show (k.carry t i.c).r = j.r by rw [e], show (k.carry t i.c).c = j.c by rw [e]⟩
  · rintro ⟨k, hk, e1, e2⟩ q hq hin
    refine Or.inl ⟨hin, k, hk, (On_carry k t i.c q).1 ?_⟩
    have e : k.carry t i.c = j := Disc.ext' e2 e1
    rw [e]; exact hq

/-- **The same in every later position.** After any history, disc `i` turns by `t` and then clears
`j` exactly when some circle with the radius of `j` is carried onto circle `j` and is cut, at the time
before the turn, all along its part strictly inside disc `i`. -/
theorem later_stop (L : List (Disc R)) (m : List (Disc R × Turn R)) (i j : Disc R) (t : Turn R) :
    Clears L ((i, t) :: m) i j ↔ ∃ k : Disc R, k.r = j.r ∧ t.about i.c k.c = j.c ∧ Clears L m i k := by
  constructor
  · intro h
    refine ⟨j.carry t.back i.c, rfl, about_back t i.c j.c, ?_⟩
    intro q hq hin
    have o := (On_carry j t.back i.c q).1 hq
    have b : t.back.back = t := Turn.ext' rfl (neg_neg t.v)
    rw [b] at o
    rcases h _ o ((In_about i t q).2 hin) with ⟨_, c⟩ | ⟨n, _⟩
    · rwa [back_about] at c
    · exact absurd ((In_about i t q).2 hin) n
  · rintro ⟨k, e1, e2, c⟩ q hq hin
    have e : k.carry t i.c = j := Disc.ext' e2 e1
    rw [← e] at hq
    exact Or.inl ⟨hin, c _ ((On_carry k t i.c q).1 hq) ((In_about i t.back q).2 hin)⟩

/-- After any history all cuts lie on finitely many circles. -/
theorem finitely_many_circles (L : List (Disc R)) : ∀ m : List (Disc R × Turn R),
    ∃ C : List (Disc R), ∀ p, Cut L m p → ∃ k ∈ C, k.On p
  | [] => ⟨L, fun _ h => h⟩
  | (d, t) :: m => by
    obtain ⟨C, hC⟩ := finitely_many_circles L m
    refine ⟨C.map (fun k => k.carry t d.c) ++ C, ?_⟩
    rintro p (⟨_, c⟩ | ⟨_, c⟩)
    · obtain ⟨k, hk, o⟩ := hC _ c
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem _ hk), (On_carry k t d.c p).2 o⟩
    · obtain ⟨k, hk, o⟩ := hC _ c
      exact ⟨k, List.mem_append_right _ hk, o⟩

/-- A turn is fixed by where it takes one point other than its center. -/
theorem turn_fixed {o a b : Pt R} {s t : Turn R} (ne : b ≠ o) (hs : s.about o a = b) (ht : t.about o a = b) : s = t := by
  have g : gap a o ≠ 0 := fun z => ne (by rw [← hs, gap_zero z, about_center])
  have ex := congrArg Pt.x (hs.trans ht.symm)
  have ey := congrArg Pt.y (hs.trans ht.symm)
  simp only [Turn.about] at ex ey
  simp only [gap] at g
  have e1 := mulEQ ex (a.x - o.x)
  have e2 := mulEQ ey (a.y - o.y)
  have e3 := mulEQ ex (a.y - o.y)
  have e4 := mulEQ ey (a.x - o.x)
  have z1 : ((a.x - o.x) * (a.x - o.x) + (a.y - o.y) * (a.y - o.y)) * (s.u - t.u) = 0 := by lin only [e1, e2]
  have z2 : ((a.x - o.x) * (a.x - o.x) + (a.y - o.y) * (a.y - o.y)) * (s.v - t.v) = 0 := by lin only [e3, e4]
  have y1 := (mul_eq_zero z1).resolve_left g
  have y2 := (mul_eq_zero z2).resolve_left g
  exact Turn.ext' (by lin only [y1]) (by lin only [y2])

open Classical in
/-- **In every position a disc has finitely many useful stops.** Let circle `j` pass through the
inside of disc `i` and have another center. After any history there is a finite list that contains
every turn of `i` after which it clears `j`. -/
theorem finitely_many_stops (L : List (Disc R)) (m : List (Disc R × Turn R)) {i j : Disc R} {p : Pt R}
    (on : j.On p) (ins : i.In p) (ne : j.c ≠ i.c) :
    ∃ S : List (Turn R), ∀ t, Clears L ((i, t) :: m) i j → t ∈ S := by
  obtain ⟨C, hC⟩ := finitely_many_circles L m
  -- one turn for every circle that some turn carries onto `j`
  refine ⟨C.map fun k => if h : ∃ t : Turn R, t.about i.c k.c = j.c then Classical.choose h else Turn.rest, ?_⟩
  intro t h
  have c := covered on ins (C.map fun k => k.carry t i.c) (by
    intro q hq hin
    rcases h q hq hin with ⟨_, c⟩ | ⟨n, _⟩
    · obtain ⟨k, hk, o⟩ := hC _ c
      exact ⟨_, List.mem_map_of_mem _ hk, (On_carry k t i.c q).2 o⟩
    · exact absurd hin n)
  obtain ⟨k, hk, e⟩ := List.mem_map.1 c
  have e : k.carry t i.c = j := e
  have e : t.about i.c k.c = j.c := show (k.carry t i.c).c = j.c by rw [e]
  have ex : ∃ t : Turn R, t.about i.c k.c = j.c := ⟨t, e⟩
  refine List.mem_map.2 ⟨k, hk, ?_⟩
  rw [dif_pos ex]
  exact turn_fixed ne (Classical.choose_spec ex) e

/-! ## Layouts in which a stop never blocks anything -/

/-- Circle `j` passes through the inside of disc `i`. -/
def Meets (i j : Disc R) : Prop := ∃ p, j.On p ∧ i.In p

/-- From the start the turn `t` is a useful stop of disc `i`: it carries a disc of the layout onto
one whose circle passes through the inside of `i`. -/
def Stop (L : List (Disc R)) (i : Disc R) (t : Turn R) : Prop :=
  ∃ j ∈ L, Meets i j ∧ ∃ k ∈ L, k.r = j.r ∧ t.about i.c k.c = j.c

/-- Every useful stop from the start clears everything. -/
def Clean (L : List (Disc R)) : Prop := ∀ i ∈ L, ∀ t, Stop L i t → ∀ j ∈ L, Meets i j → Clears L [(i, t)] i j

/-- In a clean layout a useful stop does not change the picture of cuts. -/
theorem clean_same {L : List (Disc R)} (h : Clean L) {i : Disc R} (hi : i ∈ L) {t : Turn R} (s : Stop L i t) (p : Pt R) :
    Cut L [(i, t)] p ↔ Cut L [] p := by
  rcases Classical.em (i.In p) with hp | hp
  · constructor
    · rintro (⟨_, k, hk, o⟩ | ⟨n, _⟩)
      · have back : Stop L i t.back := by
          obtain ⟨j, hj, ⟨q, qj, qi⟩, k0, hk0, e1, e2⟩ := s
          have e : k0.carry t i.c = j := Disc.ext' e2 e1
          refine ⟨k0, hk0, ⟨t.back.about i.c q, ?_, (In_about i t.back q).2 qi⟩, j, hj, e1.symm, ?_⟩
          · rw [← e] at qj
            exact (On_carry k0 t i.c q).1 qj
          · rw [← e2, back_about]
        have m : Meets i k := ⟨_, o, (In_about i t.back p).2 hp⟩
        obtain ⟨k', hk', e1, e2⟩ := (stop_list L o ((In_about i t.back p).2 hp) t.back).1 (h i hi t.back back k hk m)
        refine ⟨k', hk', ?_⟩
        have e : k.carry t i.c = k' := Disc.ext' (by show t.about i.c k.c = k'.c; rw [← e2, about_back]) e1.symm
        rw [← e]
        exact (On_carry k t i.c p).2 o
      · exact absurd hp n
    · rintro ⟨j, hj, o⟩
      exact h i hi t s j hj ⟨p, o, hp⟩ p o hp
  · exact ⟨fun c => c.elim (fun n => absurd n.1 hp) (·.2), fun c => Or.inr ⟨hp, c⟩⟩

/-- **Clean layouts stay as they are.** If every turn so far ended at a useful stop, the picture of
cuts is the same as at the start. So every disc is free. -/
theorem clean_forever {L : List (Disc R)} (h : Clean L) : ∀ m : List (Disc R × Turn R),
    (∀ a ∈ m, a.1 ∈ L ∧ Stop L a.1 a.2) → ∀ p, Cut L m p ↔ Cut L [] p
  | [], _, _ => Iff.rfl
  | (d, t) :: m, hm, p => by
    have ih := clean_forever h m fun a ha => hm a (List.mem_cons_of_mem _ ha)
    have s := hm (d, t) (List.mem_cons_self _ _)
    rw [← clean_same h s.1 s.2 p]
    show (_ ∧ _) ∨ (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [ih, ih]

theorem more_cuts {L M : List (Disc R)} (h : ∀ k ∈ L, k ∈ M) : ∀ (m : List (Disc R × Turn R)) (p : Pt R),
    Cut L m p → Cut M m p
  | [], _, ⟨k, hk, o⟩ => ⟨k, h k hk, o⟩
  | (_, _) :: m, _, c => c.elim (fun c => Or.inl ⟨c.1, more_cuts h m _ c.2⟩) fun c => Or.inr ⟨c.1, more_cuts h m _ c.2⟩

/-- **Stops of a layout that lies inside a clean one.** Let all discs of `L` belong to a clean layout
`M`. If every turn so far ended at a useful stop of `M`, then the next turn can clear a disc of `L`
only at a useful stop of `M`, and with the cuts of `M` every disc stays free. -/
theorem inside_clean {L M : List (Disc R)} (h : Clean M) (sub : ∀ k ∈ L, k ∈ M) {m : List (Disc R × Turn R)}
    (hm : ∀ a ∈ m, a.1 ∈ M ∧ Stop M a.1 a.2) :
    (∀ j ∈ M, Free M m j) ∧ ∀ i ∈ L, ∀ j ∈ L, Meets i j → ∀ t, Clears L ((i, t) :: m) i j → Stop M i t := by
  have same := clean_forever h m hm
  refine ⟨fun j hj p hp => (same p).2 ⟨j, hj, hp⟩, ?_⟩
  rintro i _ j hj ⟨p, on, ins⟩ t c
  refine ⟨j, sub j hj, ⟨p, on, ins⟩, (stop_list M on ins t).1 ?_⟩
  intro q hq hin
  rcases more_cuts sub _ q (c q hq hin) with ⟨_, k⟩ | ⟨n, _⟩
  · exact Or.inl ⟨hin, (same _).1 k⟩
  · exact absurd hin n

/-! ## The bent row of four discs

Four discs of radius 6 stand at (-6, 8), (0, 0), (10, 0) and (16, 8). Each overlaps the next.
Three lenses lie between them. The turn `T` has cosine -3/5 and sine -4/5. -/

/-- One fifth. -/
def fifth : R := Num.inv 5

theorem five : (5 : R) * fifth = 1 := mul_inv _ fun e => ne_of_lt (nat_pos 4) e.symm
theorem five' : (5 : R) * fifth * fifth = fifth := by have e := mulEQ (five (R := R)) fifth; lin only [e]

def D0 : Disc R := ⟨⟨-6, 8⟩, 6, nat_pos 5⟩
def D1 : Disc R := ⟨⟨0, 0⟩, 6, nat_pos 5⟩
def D2 : Disc R := ⟨⟨10, 0⟩, 6, nat_pos 5⟩
def D3 : Disc R := ⟨⟨16, 8⟩, 6, nat_pos 5⟩

/-- The layout. -/
def row : List (Disc R) := [D0, D1, D2, D3]

/-- The irregular stop, about 126.87 degrees clockwise. -/
def T : Turn R := ⟨-(3 * fifth), -(4 * fifth), by lin only [five (R := R), five' (R := R)]⟩

theorem T_ne : (T : Turn R) ≠ Turn.rest := by
  intro e
  have h := congrArg Turn.v e
  simp only [T, Turn.rest] at h
  lin only [h, five (R := R)]

theorem T_ne_back : (T : Turn R) ≠ T.back := by
  intro e
  have h := congrArg Turn.v e
  simp only [T, Turn.back] at h
  lin only [h, five (R := R)]

theorem back_back (t : Turn R) : t.back.back = t := Turn.ext' rfl (neg_neg t.v)

theorem T01 : (T : Turn R).about D1.c D0.c = D2.c := by
  apply Pt.ext' <;> simp only [Turn.about, T, D0, D1, D2] <;> lin only [five (R := R)]
theorem T12 : (T.back : Turn R).about D2.c D3.c = D1.c := by
  apply Pt.ext' <;> simp only [Turn.about, Turn.back, T, D3, D1, D2] <;> lin only [five (R := R)]

theorem one_stop {i j : Disc R} {t : Turn R} (ne : j.c ≠ i.c) (h : t.about i.c j.c = j.c) : t = Turn.rest :=
  turn_fixed ne h (about_rest _ _)

theorem far {t : Turn R} {o a b : Pt R} (h : t.about o a = b) : gap a o = gap b o := by
  rw [← h, gap_center]

/-- **All stops of the four discs from the start.** -/
theorem row_stops (t : Turn R) :
    (Clears row [(D0, t)] D0 D1 ↔ t = Turn.rest) ∧
    (Clears row [(D1, t)] D1 D0 ↔ t = Turn.rest ∨ t = T.back) ∧
    (Clears row [(D1, t)] D1 D2 ↔ t = Turn.rest ∨ t = T) ∧
    (Clears row [(D2, t)] D2 D1 ↔ t = Turn.rest ∨ t = T.back) ∧
    (Clears row [(D2, t)] D2 D3 ↔ t = Turn.rest ∨ t = T) ∧
    (Clears row [(D3, t)] D3 D2 ↔ t = Turn.rest) := by
  have f := five (R := R)
  have f' := five' (R := R)
  have m0 : (D0 : Disc R) ∈ row := by simp [row]
  have m1 : (D1 : Disc R) ∈ row := by simp [row]
  have m2 : (D2 : Disc R) ∈ row := by simp [row]
  have m3 : (D3 : Disc R) ∈ row := by simp [row]
  have n01 : (D0 : Disc R).c ≠ D1.c := fun e => by
    have := congrArg Pt.y e; simp only [D0, D1] at this; lin only [this]
  have n12 : (D1 : Disc R).c ≠ D2.c := fun e => by
    have := congrArg Pt.x e; simp only [D1, D2] at this; lin only [this]
  have n23 : (D2 : Disc R).c ≠ D3.c := fun e => by
    have := congrArg Pt.y e; simp only [D2, D3] at this; lin only [this]
  have b10 : (T.back : Turn R).about D1.c D2.c = D0.c := by rw [← T01, back_about]
  have b23 : (T : Turn R).about D2.c D1.c = D3.c := by
    have e := back_about (T.back : Turn R) D2.c D3.c
    rwa [T12, back_back] at e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stop_list row (p := ⟨-(18 * fifth), 24 * fifth⟩)
      (by simp only [Disc.On, gap, D1]; lin only [f, f']) (by simp only [Disc.In, gap, D0]; lin only [f, f'])]
    constructor
    · rintro ⟨k, hk, _, e⟩
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [about_center] at e; exact absurd e n01
      · exact one_stop n01.symm e
      · have := far e; simp only [gap, D0, D1, D2] at this; exact absurd this (by lin only)
      · have := far e; simp only [gap, D0, D1, D3] at this; exact absurd this (by lin only)
    · rintro rfl; exact ⟨D1, m1, rfl, about_rest _ _⟩
  · rw [stop_list row (p := ⟨-(12 * fifth), 16 * fifth⟩)
      (by simp only [Disc.On, gap, D0]; lin only [f, f']) (by simp only [Disc.In, gap, D1]; lin only [f, f'])]
    constructor
    · rintro ⟨k, hk, _, e⟩
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact Or.inl (one_stop n01 e)
      · rw [about_center] at e; exact absurd e n01.symm
      · exact Or.inr (turn_fixed n01 e b10)
      · have := far e; simp only [gap, D0, D1, D3] at this; exact absurd this (by lin only)
    · rintro (rfl | rfl)
      · exact ⟨D0, m0, rfl, about_rest _ _⟩
      · exact ⟨D2, m2, rfl, b10⟩
  · rw [stop_list row (p := ⟨4, 0⟩)
      (by simp only [Disc.On, gap, D2]; ring) (by simp only [Disc.In, gap, D1]; lin only)]
    constructor
    · rintro ⟨k, hk, _, e⟩
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact Or.inr (turn_fixed n12.symm e T01)
      · rw [about_center] at e; exact absurd e n12
      · exact Or.inl (one_stop n12.symm e)
      · have := far e; simp only [gap, D2, D1, D3] at this; exact absurd this (by lin only)
    · rintro (rfl | rfl)
      · exact ⟨D2, m2, rfl, about_rest _ _⟩
      · exact ⟨D0, m0, rfl, T01⟩
  · rw [stop_list row (p := ⟨6, 0⟩)
      (by simp only [Disc.On, gap, D1]; ring) (by simp only [Disc.In, gap, D2]; lin only)]
    constructor
    · rintro ⟨k, hk, _, e⟩
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · have := far e; simp only [gap, D2, D1, D0] at this; exact absurd this (by lin only)
      · exact Or.inl (one_stop n12 e)
      · rw [about_center] at e; exact absurd e n12.symm
      · exact Or.inr (turn_fixed n12 e T12)
    · rintro (rfl | rfl)
      · exact ⟨D1, m1, rfl, about_rest _ _⟩
      · exact ⟨D3, m3, rfl, T12⟩
  · rw [stop_list row (p := ⟨62 * fifth, 16 * fifth⟩)
      (by simp only [Disc.On, gap, D3]; lin only [f, f']) (by simp only [Disc.In, gap, D2]; lin only [f, f'])]
    constructor
    · rintro ⟨k, hk, _, e⟩
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · have := far e; simp only [gap, D2, D3, D0] at this; exact absurd this (by lin only)
      · exact Or.inr (turn_fixed n23.symm e b23)
      · rw [about_center] at e; exact absurd e n23
      · exact Or.inl (one_stop n23.symm e)
    · rintro (rfl | rfl)
      · exact ⟨D3, m3, rfl, about_rest _ _⟩
      · exact ⟨D1, m1, rfl, b23⟩
  · rw [stop_list row (p := ⟨68 * fifth, 24 * fifth⟩)
      (by simp only [Disc.On, gap, D2]; lin only [f, f']) (by simp only [Disc.In, gap, D3]; lin only [f, f'])]
    constructor
    · rintro ⟨k, hk, _, e⟩
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · have := far e; simp only [gap, D3, D2, D0] at this; exact absurd this (by lin only)
      · have := far e; simp only [gap, D3, D2, D1] at this; exact absurd this (by lin only)
      · exact one_stop n23 e
      · rw [about_center] at e; exact absurd e n23.symm
    · rintro rfl; exact ⟨D2, m2, rfl, about_rest _ _⟩

/-- **Without stopping partway nothing ever moves.** A turn that clears every disc is no turn at all. -/
theorem row_rigid {i : Disc R} (hi : i ∈ row) {t : Turn R} (h : ∀ j ∈ row, Clears row [(i, t)] i j) :
    t = Turn.rest := by
  have s := row_stops t
  have m0 : (D0 : Disc R) ∈ row := by simp [row]
  have m1 : (D1 : Disc R) ∈ row := by simp [row]
  have m2 : (D2 : Disc R) ∈ row := by simp [row]
  have m3 : (D3 : Disc R) ∈ row := by simp [row]
  simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact s.1.1 (h D1 m1)
  · rcases s.2.1.1 (h D0 m0) with e | e
    · exact e
    · rcases s.2.2.1.1 (h D2 m2) with g | g
      · exact g
      · exact absurd (g.symm.trans e) T_ne_back
  · rcases s.2.2.2.1.1 (h D1 m1) with e | e
    · exact e
    · rcases s.2.2.2.2.1.1 (h D3 m3) with g | g
      · exact g
      · exact absurd (g.symm.trans e) T_ne_back
  · exact s.2.2.2.2.2.1 (h D2 m2)

/-! ## What the irregular stop achieves -/

theorem cut_in {L : List (Disc R)} {m : List (Disc R × Turn R)} {d : Disc R} {t : Turn R} {p : Pt R} (h : d.In p) :
    Cut L ((d, t) :: m) p ↔ Cut L m (t.back.about d.c p) :=
  ⟨fun c => c.elim (·.2) fun n => absurd h n.1, fun c => Or.inl ⟨h, c⟩⟩

theorem cut_out {L : List (Disc R)} {m : List (Disc R × Turn R)} {d : Disc R} {t : Turn R} {p : Pt R} (h : ¬ d.In p) :
    Cut L ((d, t) :: m) p ↔ Cut L m p :=
  ⟨fun c => c.elim (fun n => absurd n.1 h) (·.2), fun c => Or.inr ⟨h, c⟩⟩

theorem on_out {a : Disc R} {p : Pt R} (h : a.On p) : ¬ a.In p := fun k => ne_of_lt k h

/-- No point is on or inside one disc and strictly inside another if the centers are farther
apart than both radii together. -/
theorem apart {a b : Disc R} {p : Pt R} (ha : a.On p ∨ a.In p) (hb : b.In p)
    (h : 2 * (a.r * a.r) + 2 * (b.r * b.r) ≤ gap a.c b.c) : False := by
  have ha : gap p a.c ≤ a.r * a.r := ha.elim le_of_eq le_of_lt
  simp only [Disc.In] at hb
  simp only [gap] at *
  have s1 := square_nonneg ((p.x - a.c.x) + (p.x - b.c.x))
  have s2 := square_nonneg ((p.y - a.c.y) + (p.y - b.c.y))
  lin only [ha, hb, h, s1, s2]

theorem far02 {p : Pt R} (h : (D0 : Disc R).On p ∨ (D0 : Disc R).In p) : ¬ (D2 : Disc R).In p :=
  fun k => apart h k (by simp only [gap, D0, D2]; lin only)
theorem far20 {p : Pt R} (h : (D2 : Disc R).On p ∨ (D2 : Disc R).In p) : ¬ (D0 : Disc R).In p :=
  fun k => apart h k (by simp only [gap, D0, D2]; lin only)
theorem far13 {p : Pt R} (h : (D1 : Disc R).On p ∨ (D1 : Disc R).In p) : ¬ (D3 : Disc R).In p :=
  fun k => apart h k (by simp only [gap, D1, D3]; lin only)
theorem far31 {p : Pt R} (h : (D3 : Disc R).On p ∨ (D3 : Disc R).In p) : ¬ (D1 : Disc R).In p :=
  fun k => apart h k (by simp only [gap, D1, D3]; lin only)

/-- `T` about disc 1 takes disc 0 to disc 2. -/
theorem gap1 (p : Pt R) : gap ((T : Turn R).about D1.c p) D2.c = gap p D0.c := by rw [← T01, gap_about]
theorem gap1' (p : Pt R) : gap ((T.back : Turn R).about D1.c p) D0.c = gap p D2.c := by
  have e := gap1 ((T.back : Turn R).about D1.c p)
  rw [about_back] at e; exact e.symm
/-- `T` backwards about disc 2 takes disc 3 to disc 1. -/
theorem gap2 (p : Pt R) : gap ((T.back : Turn R).about D2.c p) D1.c = gap p D3.c := by rw [← T12, gap_about]
theorem gap2' (p : Pt R) : gap ((T : Turn R).about D2.c p) D3.c = gap p D1.c := by
  have e := gap2 ((T : Turn R).about D2.c p)
  rw [back_about] at e; exact e.symm

theorem in02 (p : Pt R) : (D2 : Disc R).In ((T : Turn R).about D1.c p) ↔ (D0 : Disc R).In p := by
  show gap _ _ < 6 * 6 ↔ gap _ _ < 6 * 6; rw [gap1]
theorem in20 (p : Pt R) : (D0 : Disc R).In ((T.back : Turn R).about D1.c p) ↔ (D2 : Disc R).In p := by
  show gap _ _ < 6 * 6 ↔ gap _ _ < 6 * 6; rw [gap1']
theorem in31 (p : Pt R) : (D1 : Disc R).In ((T.back : Turn R).about D2.c p) ↔ (D3 : Disc R).In p := by
  show gap _ _ < 6 * 6 ↔ gap _ _ < 6 * 6; rw [gap2]
theorem in13 (p : Pt R) : (D3 : Disc R).In ((T : Turn R).about D2.c p) ↔ (D1 : Disc R).In p := by
  show gap _ _ < 6 * 6 ↔ gap _ _ < 6 * 6; rw [gap2']
theorem on02 (p : Pt R) : (D2 : Disc R).On ((T : Turn R).about D1.c p) ↔ (D0 : Disc R).On p := by
  show gap _ _ = 6 * 6 ↔ gap _ _ = 6 * 6; rw [gap1]
theorem on20 (p : Pt R) : (D0 : Disc R).On ((T.back : Turn R).about D1.c p) ↔ (D2 : Disc R).On p := by
  show gap _ _ = 6 * 6 ↔ gap _ _ = 6 * 6; rw [gap1']
theorem on31 (p : Pt R) : (D1 : Disc R).On ((T.back : Turn R).about D2.c p) ↔ (D3 : Disc R).On p := by
  show gap _ _ = 6 * 6 ↔ gap _ _ = 6 * 6; rw [gap2]
theorem on13 (p : Pt R) : (D3 : Disc R).On ((T : Turn R).about D2.c p) ↔ (D1 : Disc R).On p := by
  show gap _ _ = 6 * 6 ↔ gap _ _ = 6 * 6; rw [gap2']

/-- The four turns, the latest first: disc 1 by `T`, disc 2 by `T` backwards, disc 1 back, disc 2 back. -/
def four : List (Disc R × Turn R) := [(D2, T), (D1, T.back), (D2, T.back), (D1, T)]

theorem start_cut {j : Disc R} (hj : j ∈ row) {p : Pt R} (h : j.On p) : Cut row [] p := ⟨j, hj, h⟩

theorem mem0 : (D0 : Disc R) ∈ row := by simp [row]
theorem mem1 : (D1 : Disc R) ∈ row := by simp [row]
theorem mem2 : (D2 : Disc R) ∈ row := by simp [row]
theorem mem3 : (D3 : Disc R) ∈ row := by simp [row]

/-- After the third turn disc 2 is free. -/
theorem free_third : Free (row : List (Disc R)) [(D1, T.back), (D2, T.back), (D1, T)] D2 := by
  intro p hp
  rcases Classical.em ((D1 : Disc R).In p) with h | h
  · rw [cut_in h, back_back, cut_out (fun k => far20 (Or.inl hp) ((in02 p).1 k)), cut_in ((In_about D1 T p).2 h), back_about]
    exact start_cut mem2 hp
  · rw [cut_out h, cut_out (on_out hp), cut_out h]
    exact start_cut mem2 hp

/-- **The four turns are legal and every disc is free again at the end.** -/
theorem four_legal : Legal (row : List (Disc R)) four ∧ ∀ j ∈ (row : List (Disc R)), Free row four j := by
  refine ⟨⟨mem2, free_third, mem1, ?_, mem2, ?_, mem1, fun p hp => start_cut mem1 hp, trivial⟩, ?_⟩
  · -- disc 1 before the third turn
    intro p hp
    rcases Classical.em ((D2 : Disc R).In p) with h | h
    · rw [cut_in h, back_back, cut_out (far31 (Or.inl ((on13 p).2 hp)))]
      exact start_cut mem3 ((on13 p).2 hp)
    · rw [cut_out h, cut_out (on_out hp)]
      exact start_cut mem1 hp
  · -- disc 2 before the second turn
    intro p hp
    rcases Classical.em ((D1 : Disc R).In p) with h | h
    · rw [cut_in h]
      exact start_cut mem0 ((on20 p).2 hp)
    · rw [cut_out h]
      exact start_cut mem2 hp
  · intro j hj p hp
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · unfold four
      rw [cut_out (far02 (Or.inl hp))]
      rcases Classical.em ((D1 : Disc R).In p) with h | h
      · rw [cut_in h, back_back, cut_out (on_out ((on02 p).2 hp)), cut_in ((In_about D1 T p).2 h), back_about]
        exact start_cut mem0 hp
      · rw [cut_out h, cut_out (far02 (Or.inl hp)), cut_out h]
        exact start_cut mem0 hp
    · unfold four
      rcases Classical.em ((D2 : Disc R).In p) with h | h
      · rw [cut_in h, cut_out (fun k => far13 (Or.inl hp) ((in31 p).1 k)), cut_in ((In_about D2 T.back p).2 h), back_about,
          cut_out (on_out hp)]
        exact start_cut mem1 hp
      · rw [cut_out h, cut_out (on_out hp), cut_out h, cut_out (on_out hp)]
        exact start_cut mem1 hp
    · unfold four
      rw [cut_out (on_out hp)]
      exact free_third p hp
    · unfold four
      rcases Classical.em ((D2 : Disc R).In p) with h | h
      · rw [cut_in h, cut_out (on_out ((on31 p).2 hp)), cut_in ((In_about D2 T.back p).2 h), back_about,
          cut_out (far31 (Or.inl hp))]
        exact start_cut mem3 hp
      · rw [cut_out h, cut_out (far31 (Or.inl hp)), cut_out h, cut_out (far31 (Or.inl hp))]
        exact start_cut mem3 hp

open Classical in
/-- Where a point of a piece is after the history. -/
noncomputable def place : List (Disc R × Turn R) → Pt R → Pt R
  | [], p => p
  | (d, t) :: m, p => if d.In (place m p) then t.about d.c (place m p) else place m p

theorem place_in {m : List (Disc R × Turn R)} {d : Disc R} {t : Turn R} {p q : Pt R} (e : place m p = q) (h : d.In q) :
    place ((d, t) :: m) p = t.about d.c q := by
  subst e; exact if_pos h

theorem place_out {m : List (Disc R × Turn R)} {d : Disc R} {t : Turn R} {p q : Pt R} (e : place m p = q) (h : ¬ d.In q) :
    place ((d, t) :: m) p = q := by
  subst e; exact if_neg h

/-- **The four turns bring every plate back and move the three lenses around a cycle.** The lens of
discs 0 and 1 goes to the place of discs 1 and 2, that one goes to discs 2 and 3, and the lens of
discs 2 and 3 goes to discs 0 and 1. Every other point is back where it was. -/
theorem four_cycle (p : Pt R) :
    ((D0 : Disc R).In p → (D1 : Disc R).In p →
      place four p = (T : Turn R).about D1.c p ∧ (D1 : Disc R).In (place four p) ∧ (D2 : Disc R).In (place four p)) ∧
    ((D1 : Disc R).In p → (D2 : Disc R).In p →
      place four p = (T : Turn R).about D2.c p ∧ (D2 : Disc R).In (place four p) ∧ (D3 : Disc R).In (place four p)) ∧
    ((D2 : Disc R).In p → (D3 : Disc R).In p →
      place four p = (T.back : Turn R).about D1.c ((T.back : Turn R).about D2.c p) ∧
        (D0 : Disc R).In (place four p) ∧ (D1 : Disc R).In (place four p)) ∧
    (¬ ((D0 : Disc R).In p ∧ (D1 : Disc R).In p) → ¬ ((D1 : Disc R).In p ∧ (D2 : Disc R).In p) →
      ¬ ((D2 : Disc R).In p ∧ (D3 : Disc R).In p) → place four p = p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0 h1
    have i1 := (In_about (D1 : Disc R) T p).2 h1
    have i2 := (in02 p).2 h0
    have s1 : place [(D1, T)] p = (T : Turn R).about D1.c p := place_in rfl h1
    have s2 : place [(D2, T.back), (D1, T)] p = _ := place_in s1 i2
    have s3 : place [(D1, T.back), (D2, T.back), (D1, T)] p = _ :=
      place_out s2 fun k => far13 (Or.inr i1) ((in31 _).1 k)
    have s4 : place four p = _ := place_in s3 ((In_about (D2 : Disc R) T.back _).2 i2)
    rw [about_back] at s4
    exact ⟨s4, by rw [s4]; exact i1, by rw [s4]; exact i2⟩
  · intro h1 h2
    have i1 := (In_about (D1 : Disc R) T p).2 h1
    have s1 : place [(D1, T)] p = (T : Turn R).about D1.c p := place_in rfl h1
    have s2 : place [(D2, T.back), (D1, T)] p = _ := place_out s1 fun k => far20 (Or.inr h2) ((in02 p).1 k)
    have s3 : place [(D1, T.back), (D2, T.back), (D1, T)] p = _ := place_in s2 i1
    rw [back_about] at s3
    have s4 : place four p = _ := place_in s3 h2
    exact ⟨s4, by rw [s4]; exact (In_about (D2 : Disc R) T p).2 h2, by rw [s4]; exact (in13 p).2 h1⟩
  · intro h2 h3
    have s1 : place [(D1, T)] p = p := place_out rfl (far31 (Or.inr h3))
    have s2 : place [(D2, T.back), (D1, T)] p = _ := place_in s1 h2
    have i1 := (in31 p).2 h3
    have i2 := (In_about (D2 : Disc R) T.back p).2 h2
    have s3 : place [(D1, T.back), (D2, T.back), (D1, T)] p = _ := place_in s2 i1
    have i0 := (in20 _).2 i2
    have s4 : place four p = _ := place_out s3 (far02 (Or.inr i0))
    exact ⟨s4, by rw [s4]; exact i0, by rw [s4]; exact (In_about (D1 : Disc R) T.back _).2 i1⟩
  · intro n01 n12 n23
    rcases Classical.em ((D1 : Disc R).In p) with h1 | h1
    · have i1 := (In_about (D1 : Disc R) T p).2 h1
      have s1 : place [(D1, T)] p = (T : Turn R).about D1.c p := place_in rfl h1
      have s2 : place [(D2, T.back), (D1, T)] p = _ := place_out s1 fun k => n01 ⟨(in02 p).1 k, h1⟩
      have s3 : place [(D1, T.back), (D2, T.back), (D1, T)] p = _ := place_in s2 i1
      rw [back_about] at s3
      exact place_out s3 fun k => n12 ⟨h1, k⟩
    · have s1 : place [(D1, T)] p = p := place_out rfl h1
      rcases Classical.em ((D2 : Disc R).In p) with h2 | h2
      · have s2 : place [(D2, T.back), (D1, T)] p = _ := place_in s1 h2
        have s3 : place [(D1, T.back), (D2, T.back), (D1, T)] p = _ :=
          place_out s2 fun k => n23 ⟨h2, (in31 p).1 k⟩
        have s4 : place four p = _ := place_in s3 ((In_about (D2 : Disc R) T.back p).2 h2)
        rwa [about_back] at s4
      · have s2 : place [(D2, T.back), (D1, T)] p = _ := place_out s1 h2
        have s3 : place [(D1, T.back), (D2, T.back), (D1, T)] p = _ := place_out s2 h1
        exact place_out s3 h2

/-! ## The angle is irregular -/

/-- One turn after another. -/
def Turn.mul (s t : Turn R) : Turn R :=
  ⟨s.u * t.u - s.v * t.v, s.v * t.u + s.u * t.v, by
    have e := mulEQ s.unit (t.u * t.u + t.v * t.v)
    lin only [e, t.unit]⟩

/-- The turn `t` done `n` times. -/
def Turn.times (t : Turn R) : Nat → Turn R
  | 0 => Turn.rest
  | n+1 => (t.times n).mul t

theorem nat_inj {m n : Nat} (h : (nat m : R) = nat n) : m = n := by
  rcases Nat.lt_trichotomy m n with k | k | k
  · exact absurd h (ne_of_lt (nat_lt k))
  · exact k
  · exact absurd h.symm (ne_of_lt (nat_lt k))

theorem T_times (n : Nat) : ∃ a b c d : Nat,
    (nat (5 ^ (n+1)) : R) * ((T : Turn R).times (n+1)).u + nat b = nat a ∧
    (nat (5 ^ (n+1)) : R) * ((T : Turn R).times (n+1)).v + nat d = nat c ∧
    ((a % 5 = (b + 2) % 5 ∧ c % 5 = (d + 1) % 5) ∨ (a % 5 = (b + 3) % 5 ∧ c % 5 = (d + 4) % 5)) := by
  have f := five (R := R)
  induction n with
  | zero =>
    refine ⟨0, 3, 0, 4, ?_, ?_, by omega⟩
    · show (5 : R) * (1 * -(3 * fifth) - 0 * -(4 * fifth)) + 3 = 0
      lin only [f]
    · show (5 : R) * (0 * -(3 * fifth) + 1 * -(4 * fifth)) + 4 = 0
      lin only [f]
  | succ n ih =>
    obtain ⟨a, b, c, d, e1, e2, h⟩ := ih
    refine ⟨3 * b + 4 * c, 3 * a + 4 * d, 4 * b + 3 * d, 4 * a + 3 * c, ?_, ?_, by omega⟩
    · rw [Nat.pow_succ]
      simp only [nat_add, nat_mul]
      show nat (5 ^ (n+1)) * (5 : R) * ((T.times (n+1)).u * -(3 * fifth) - (T.times (n+1)).v * -(4 * fifth)) +
        ((3 : R) * nat a + 4 * nat d) = 3 * nat b + 4 * nat c
      generalize (nat (5 ^ (n+1)) : R) = q at e1 e2 ⊢
      have g1 := mulEQ f (q * (T.times (n+1)).u)
      have g2 := mulEQ f (q * (T.times (n+1)).v)
      lin only [e1, e2, g1, g2]
    · rw [Nat.pow_succ]
      simp only [nat_add, nat_mul]
      show nat (5 ^ (n+1)) * (5 : R) * ((T.times (n+1)).v * -(3 * fifth) + (T.times (n+1)).u * -(4 * fifth)) +
        ((4 : R) * nat a + 3 * nat c) = 4 * nat b + 3 * nat d
      generalize (nat (5 ^ (n+1)) : R) = q at e1 e2 ⊢
      have g1 := mulEQ f (q * (T.times (n+1)).u)
      have g2 := mulEQ f (q * (T.times (n+1)).v)
      lin only [e1, e2, g1, g2]

/-- **The stop is an irregular angle.** Repeating the turn `T` never gives whole turns. So the angle
is no fraction of a whole turn. -/
theorem irregular (n : Nat) (h : 0 < n) : (T : Turn R).times n ≠ Turn.rest := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro e
  obtain ⟨a, b, c, d, e1, _, r⟩ := T_times (R := R) n
  rw [e] at e1
  have e1 : (nat (5 ^ (n+1)) : R) * 1 + nat b = nat a := e1
  rw [mul_one, ← nat_add] at e1
  have e1 := nat_inj e1
  rw [Nat.pow_succ] at e1
  omega
end Plane

end FlatDiscStops

#print axioms FlatDiscStops.three_points
#print axioms FlatDiscStops.free_iff
#print axioms FlatDiscStops.stop_list
#print axioms FlatDiscStops.later_stop
#print axioms FlatDiscStops.finitely_many_stops
#print axioms FlatDiscStops.clean_forever
#print axioms FlatDiscStops.inside_clean
#print axioms FlatDiscStops.row_stops
#print axioms FlatDiscStops.row_rigid
#print axioms FlatDiscStops.four_legal
#print axioms FlatDiscStops.four_cycle
#print axioms FlatDiscStops.irregular
