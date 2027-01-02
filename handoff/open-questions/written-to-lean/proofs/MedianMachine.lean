-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CurvatureRule
import BranchedTracks
/-!
# Rules without loops have a machine of pairs that hides no loop

A rule on finitely many switches with two positions says which settings are allowed. This file takes
a rule with two properties. No three switches ever show exactly seven of their eight settings while
all others are held fixed. Every closed walk through allowed settings can be shrunk to nothing, by
cancelling a change and its undo and by swapping two changes across an allowed square. For such a rule
it builds a machine in which every switch has at most one hidden part and all conditions concern two
parts. The machine shows exactly the rule and adds no loop of its own.

The hidden part of switch `i` moves between regions and walls. Cut all edges at which switch `i`
changes. A region is a piece of what is left. A wall is a connected set of settings at which switch
`i` can be changed. When the hidden part is at a region, the switch has the value of the region. When
it is at a wall, the switch is free. Two hidden parts can only be at places with a common point.

## Main theorems

* `median_machine`: the machine plays the rule, two plays deform into each other exactly when the walks
  that they show do, and every closed play can be shrunk to nothing.
* `median_exact`: the switches show exactly the allowed settings, poses with the same setting are
  joined by moves that keep it, and every allowed change is made by one step.
* `median_contacts`: a pose is legal exactly when every switch fits its own hidden part and the hidden
  parts meet in pairs.
* `median_count`: with `w i` walls of switch `i` and `k` pieces the `2n` parts have
  `2n + sum (2 * w i + k)` positions.
* `median_cubes`: the legal poses are the pairs of a cube of allowed settings and a corner of it.
* `fewer_parts`: in a connected rule only the switches with at least two walls need a hidden part, and
  it has `2w + 1` positions.
* `median_straight`: a machine of straight bars with at most four positions each does the same. It has
  one bar for every position counted in `median_count`.
* `median_bars`, `one_combination`: in a connected rule one bar with two positions for each wall gives
  the complex itself. Two walls that do not cross exclude exactly one pair of sides, and two walls that
  cross exclude none. The switches are not parts of this machine.
* `two_positions`: if every part of a machine has two positions, the rule is closed under majority and
  every switch has at most one wall in each piece.
* `spider_example`: a rule on four switches with seven settings that satisfies all hypotheses. One
  hidden part with seven positions is enough for it. No machine whose parts all have two positions
  shows it.

## Steps of the proof

* `short_unique`: two words of changes without detours that lead to the same setting differ only in
  the order of the changes. The missing corner is used here, to fill a cube.
* `gate`, `Block.convex`, `common`: a connected set that contains the fourth corner of an allowed
  square with the other three is convex, and such sets that meet in pairs have a common setting.
* `good_of_pairs`: so hidden parts that meet in pairs show one cube.
* `two_sides`: no walk leads around a wall.

## Words used here

`Corner R` is the seven-of-eight corner of CurvatureRule.lean. `rule R` is the rule as a table of legal
settings, single changes and squares. `LoopFree A` says that every closed walk in the table `A` can be
shrunk to nothing. This is the combinatorial form of the statement that every piece of the complex is
simply connected. `Table`, `Walk`, `Deform` and `Same` are those of StandIn.lean. `Machine`, a set of
parts on graphs with conditions on single parts and on pairs of parts, is the one of
BranchedTracks.lean.

## Not covered

The theorems are about loops and not about holes of higher dimension. So the statement that reading
the switches is a homotopy equivalence of cube complexes stays on paper. In `median_straight` a switch
is read from several bars. Nothing is said about solid parts. Rules whose complex has a loop are not
treated.

See research/universal/curvature_rule.md.
-/

namespace MedianMachine

open CurvatureRule Tracks

variable {ι : Type} [DecidableEq ι]

/-! ### Words -/

/-- Every setting on the way is allowed. The word is read from its end, so its first letter is the
last change. -/
def Path (R : (ι → Bool) → Prop) (o : ι → Bool) : List ι → Prop
  | [] => R o
  | i :: l => R (flip (flips o l) i) ∧ Path R o l

/-- Two words make the same changes in another order, and the order is changed across allowed
squares only. -/
inductive Alike (R : (ι → Bool) → Prop) (o : ι → Bool) : List ι → List ι → Prop
  | nil : Alike R o [] []
  | cons (i) {a b} : Alike R o a b → Alike R o (i :: a) (i :: b)
  | swap {i j a b c} : i ≠ j → Alike R o a (j :: c) → Alike R o b (i :: c) → Path R o c →
      R (flip (flips o c) i) → R (flip (flips o c) j) → Alike R o (i :: a) (j :: b)

section Words

variable {R : (ι → Bool) → Prop} {o : ι → Bool} {a b c : List ι} {i j k : ι}

theorem flips_cons (v : ι → Bool) (i : ι) (l : List ι) : flips v (i :: l) = flip (flips v l) i := rfl

theorem flip_inj {v : ι → Bool} (h : flip v i = flip v j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have := congrFun h i
  simp [CurvatureRule.flip, ne] at this

theorem Path.cons {l : List ι} (h : R (flip (flips o l) i)) (p : Path R o l) : Path R o (i :: l) :=
  ⟨h, p⟩

theorem Path.start : ∀ {l : List ι}, Path R o l → R o
  | [], h => h
  | _ :: _, h => h.2.start

theorem Path.stop : ∀ {l : List ι}, Path R o l → R (flips o l)
  | [], h => h
  | _ :: _, h => h.1

/-- The eighth corner of a cube. -/
theorem eighth (hR : ¬ Corner R) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {e : ι → Bool}
    (h0 : R e) (hi : R (flip e i)) (hj : R (flip e j)) (hij : R (flip (flip e i) j))
    (hik : R (flip (flip e i) k)) (hjk : R (flip (flip e j) k))
    (h : R (flip (flip (flip e i) j) k)) : R (flip e k) := by
  apply Classical.byContradiction
  intro no
  have e1 : flip (flip (flip e i) j) i = flip e j := by rw [flip_comm e i j, flip_flip]
  have e2 : flip (flip (flip e i) j) j = flip e i := by rw [flip_flip]
  refine hR ⟨flip (flip e i) j, i, j, k, ij, ik, jk, hij, ?_, ?_, h, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hj
  · rw [e2]; exact hi
  · rw [e1, flip_flip]; exact h0
  · rw [e1]; exact hjk
  · rw [e2]; exact hik
  · rw [e1, flip_flip]; exact no

theorem Alike.refl : ∀ a : List ι, Alike R o a a
  | [] => .nil
  | i :: a => .cons i (Alike.refl a)

theorem Alike.symm (h : Alike R o a b) : Alike R o b a := by
  induction h with
  | nil => exact .nil
  | cons i _ ih => exact .cons i ih
  | swap n h k p x y _ _ => exact .swap n.symm k h p y x

theorem Alike.length (h : Alike R o a b) : a.length = b.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ _ _ _ ih1 ih2 => simp at ih1 ih2 ⊢; omega

theorem Alike.ends (h : Alike R o a b) : flips o a = flips o b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [flips_cons, ih]
  | swap _ _ _ _ _ _ ih1 ih2 => rw [flips_cons, flips_cons, ih1, ih2, flips_cons, flips_cons, flip_comm]

theorem Alike.path (h : Alike R o a b) : Path R o a → Path R o b := by
  have : Path R o a ↔ Path R o b := by
    induction h with
    | nil => exact Iff.rfl
    | cons _ h ih => simp only [Path, ih, h.ends]
    | swap _ h1 h2 p x y ih1 ih2 =>
      have pa := ih1.2 ⟨y, p⟩
      have pb := ih2.2 ⟨x, p⟩
      simp only [Path, pa, pb, and_true, h1.ends, h2.ends, flips_cons]
      rw [flip_comm]
  exact this.1

/-- Without a Borromean corner, changing the order is transitive. This is the only place where the
corner matters for words. -/
theorem trans_aux (hR : ¬ Corner R) : ∀ (n : Nat) {a b c : List ι}, a.length ≤ n → Path R o a →
    Alike R o a b → Alike R o b c → Alike R o a c := by
  intro n
  induction n with
  | zero =>
    intro a b c l _ h k
    cases h with
    | nil => exact k
    | cons => simp at l
    | swap => simp at l
  | succ n ih =>
    intro a b c l p h kk
    cases h with
    | nil => exact kk
    | @cons i a m h =>
      have l' : a.length ≤ n := by simpa using l
      cases kk with
      | cons _ k => exact .cons i (ih l' p.2 h k)
      | swap ne k1 k2 q x y => exact .swap ne (ih l' p.2 h k1) k2 q x y
    | @swap i k a m c h1 h2 h3 q x y =>
      have l1 : a.length ≤ n := by simpa using l
      have e1 := h2.length
      have e2 := h3.length
      have pm := h3.symm.path (q.cons x)
      have pkm : Path R o (k :: m) := (Alike.swap h1 h2 h3 q x y).path p
      cases kk with
      | @cons _ _ b k' =>
        exact .swap h1 h2 (ih (by rw [← k'.length]; simp at e1 e2; omega) (k'.path pm) k'.symm h3) q x y
      | @swap _ j _ b d ne k1 k2 q' x' y' =>
        have e3 := k1.length
        have e4 := k2.length
        simp at e1 e2 e3 e4
        have cd := ih (by simp; omega) (q.cons x) h3.symm k1
        have pb := k2.symm.path (q'.cons x')
        cases cd with
        | cons _ cd =>
          have ad := ih l1 p.2 h2 (.cons k cd)
          exact .cons i (ih l1 p.2 ad k2.symm)
        | @swap _ _ _ _ e ij c1 c2 pe xe ye =>
          have ec := c1.ends
          have ed := c2.ends
          have pk : R (flip (flips o e) k) := by
            refine eighth hR ij h1 ne.symm (pe.stop) xe ye ?_ ?_ ?_ ?_
            · have := pm.stop
              rw [h3.ends, flips_cons, ec, flips_cons, flip_comm] at this
              exact this
            · rw [ed, flips_cons] at x'
              exact x'
            · rw [ec, flips_cons] at y
              exact y
            · have := pkm.1
              rw [h3.ends, flips_cons, ec, flips_cons, flip_comm (flips o e)] at this
              exact this
          have ja : Alike R o a (j :: k :: e) := by
            refine ih l1 p.2 h2 ?_
            exact .swap ne (c1) (.refl _) pe pk ye
          have ib : Alike R o b (i :: k :: e) := by
            refine ih (by omega) pb k2 ?_
            exact .swap h1.symm c2 (.refl _) pe pk xe
          refine .swap ij ja ib ⟨pk, pe⟩ ?_ ?_
          · have := (ib.path pb).1
            exact this
          · have := (ja.path p.2).1
            exact this

theorem Alike.trans (hR : ¬ Corner R) (p : Path R o a) (h : Alike R o a b) (k : Alike R o b c) :
    Alike R o a c := trans_aux hR a.length (Nat.le_refl _) p h k

end Words

/-- The changes can be ordered so that `i` comes last. -/
def Last (R : (ι → Bool) → Prop) (o : ι → Bool) (i : ι) (a : List ι) : Prop :=
  ∃ c, Alike R o a (i :: c)

/-- In no order of the changes a change is undone at once. -/
def Short (R : (ι → Bool) → Prop) (o : ι → Bool) : List ι → Prop
  | [] => True
  | i :: a => Short R o a ∧ ¬ Last R o i a

open Classical in
/-- Make the changes one after the other and cancel whenever the new change can be made to undo an
old one. -/
noncomputable def norm (R : (ι → Bool) → Prop) (o : ι → Bool) : List ι → List ι
  | [] => []
  | i :: a => if h : Last R o i (norm R o a) then choose h else i :: norm R o a

section Norm

variable {R : (ι → Bool) → Prop} {o : ι → Bool} {a b c : List ι} {i j k : ι}

theorem Last.congr (hR : ¬ Corner R) (p : Path R o a) (h : Alike R o a b) :
    Last R o i a ↔ Last R o i b :=
  ⟨fun ⟨c, k⟩ => ⟨c, h.symm.trans hR (h.path p) k⟩, fun ⟨c, k⟩ => ⟨c, h.trans hR p k⟩⟩

theorem last_same (i : ι) (c : List ι) : Last R o i (i :: c) := ⟨c, .refl _⟩

theorem last_over (ne : i ≠ j) (pc : Path R o c) (pj : R (flip (flips o c) j))
    (pij : R (flip (flip (flips o c) i) j)) : Last R o i (j :: c) ↔ Last R o i c := by
  constructor
  · intro ⟨d, k⟩
    cases k with
    | cons => exact absurd rfl ne
    | @swap _ _ _ _ e _ k1 _ _ _ _ => exact ⟨e, k1⟩
  · intro ⟨d, k⟩
    have pd := k.path pc
    have ec := k.ends
    refine ⟨j :: d, .swap ne.symm k (.refl _) pd.2 ?_ pd.1⟩
    rw [ec, flips_cons, flip_flip] at pij
    exact pij

theorem Alike.short_iff (hR : ¬ Corner R) (h : Alike R o a b) :
    Path R o a → (Short R o a ↔ Short R o b) := by
  induction h with
  | nil => exact fun _ => Iff.rfl
  | cons i h ih => exact fun p => by simp only [Short, ih p.2, Last.congr hR p.2 h]
  | @swap i j a b c ne h1 h2 pc x y ih1 ih2 =>
    intro p
    have pa := p.2
    have pb := h2.symm.path (pc.cons x)
    have top : R (flip (flip (flips o c) j) i) := by
      have := p.1
      rw [h1.ends] at this
      exact this
    have top' : R (flip (flip (flips o c) i) j) := by rw [flip_comm]; exact top
    simp only [Short, ih1 pa, ih2 pb, Last.congr hR pa h1, Last.congr hR pb h2,
      last_over ne pc y top', last_over ne.symm pc x top]
    constructor
    · exact fun ⟨⟨s, t⟩, u⟩ => ⟨⟨s, u⟩, t⟩
    · exact fun ⟨⟨s, t⟩, u⟩ => ⟨⟨s, u⟩, t⟩

theorem Short.congr (hR : ¬ Corner R) (p : Path R o a) (h : Alike R o a b) (s : Short R o a) :
    Short R o b := (h.short_iff hR p).1 s

/-- The two ways to continue a shortened word. -/
theorem norm_cases (R : (ι → Bool) → Prop) (o : ι → Bool) (i : ι) (a : List ι) :
    Alike R o (norm R o a) (i :: norm R o (i :: a)) ∨
      (¬ Last R o i (norm R o a) ∧ norm R o (i :: a) = i :: norm R o a) := by
  by_cases h : Last R o i (norm R o a)
  · left
    have e : norm R o (i :: a) = Classical.choose h := by rw [norm, dif_pos h]
    rw [e]
    exact Classical.choose_spec h
  · exact .inr ⟨h, by rw [norm, dif_neg h]⟩

theorem norm_ends : ∀ a : List ι, flips o (norm R o a) = flips o a
  | [] => rfl
  | i :: a => by
    have ih := norm_ends a
    rcases norm_cases R o i a with h | ⟨_, h⟩
    · have := h.ends
      rw [ih, flips_cons] at this
      rw [flips_cons, this, flip_flip]
    · rw [h, flips_cons, flips_cons, ih]

theorem norm_path : ∀ {a : List ι}, Path R o a → Path R o (norm R o a)
  | [], h => h
  | i :: a, h => by
    have ih := norm_path h.2
    rcases norm_cases R o i a with k | ⟨_, k⟩
    · exact (k.path ih).2
    · rw [k]
      exact ih.cons (by rw [norm_ends]; exact h.1)

theorem norm_length (R : (ι → Bool) → Prop) (o : ι → Bool) : ∀ a : List ι,
    (norm R o a).length ≤ a.length
  | [] => Nat.le_refl _
  | i :: a => by
    have ih := norm_length R o a
    rcases norm_cases R o i a with k | ⟨_, k⟩
    · have := k.length
      simp at this ⊢
      omega
    · rw [k]; simpa using ih

theorem norm_short (hR : ¬ Corner R) : ∀ {a : List ι}, Path R o a → Short R o (norm R o a)
  | [], _ => trivial
  | i :: a, h => by
    have ih := norm_short hR h.2
    rcases norm_cases R o i a with k | ⟨no, k⟩
    · exact ((ih.congr hR (norm_path h.2) k)).1
    · rw [k]; exact ⟨ih, no⟩

/-- Equal after shortening. -/
def Meets (R : (ι → Bool) → Prop) (o : ι → Bool) (a b : List ι) : Prop :=
  Alike R o (norm R o a) (norm R o b)

theorem Alike.tail (h : Alike R o (i :: a) (i :: b)) : Alike R o a b := by
  cases h with
  | cons _ h => exact h
  | swap ne => exact absurd rfl ne

/-- Shortening respects one more change. -/
theorem Meets.cons (hR : ¬ Corner R) (pa : Path R o a) (h : Meets R o a b) (i : ι) :
    Meets R o (i :: a) (i :: b) := by
  have pa := norm_path pa
  rcases norm_cases R o i a with k | ⟨no, k⟩
  · rcases norm_cases R o i b with l | ⟨no, _⟩
    · exact ((k.symm.trans hR (k.path pa) h).trans hR (k.path pa) l).tail
    · exact absurd ((Last.congr hR pa h).1 ⟨_, k⟩) no
  · rcases norm_cases R o i b with l | ⟨_, l⟩
    · exact absurd ((Last.congr hR pa h).2 ⟨_, l⟩) no
    · rw [Meets, k, l]
      exact .cons i h

/-- A change and its undo cancel. -/
theorem meets_back (hR : ¬ Corner R) (p : Path R o (i :: a)) :
    Meets R o (i :: i :: a) a := by
  have pa := norm_path p.2
  have sa := norm_short hR p.2
  rcases norm_cases R o i a with k | ⟨_, k⟩
  · have s := sa.congr hR pa k
    rcases norm_cases R o i (i :: a) with l | ⟨_, l⟩
    · exact absurd ⟨_, l⟩ s.2
    · rw [Meets, l]; exact k.symm
  · rcases norm_cases R o i (i :: a) with l | ⟨no', _⟩
    · rw [k] at l
      exact l.tail.symm
    · rw [k] at no'
      exact absurd (last_same i _) no'

/-- Two changes across an allowed square commute. -/
theorem meets_square (hR : ¬ Corner R) (ne : i ≠ j) (p : Path R o a) (hi : R (flip (flips o a) i))
    (hj : R (flip (flips o a) j)) (hij : R (flip (flip (flips o a) i) j)) :
    Meets R o (i :: j :: a) (j :: i :: a) := by
  have hji : R (flip (flip (flips o a) j) i) := by rw [flip_comm]; exact hij
  have ps := norm_path p
  have es : flips o (norm R o a) = flips o a := norm_ends a
  -- one of the two changes cancels and the other one does not
  have mixed : ∀ {i j : ι}, i ≠ j → R (flip (flips o a) i) → R (flip (flips o a) j) →
      R (flip (flip (flips o a) i) j) →
      Alike R o (norm R o a) (i :: norm R o (i :: a)) → ¬ Last R o j (norm R o a) →
      norm R o (j :: a) = j :: norm R o a → Meets R o (i :: j :: a) (j :: i :: a) := by
    intro i j ne hi hj hij k no l
    have pc := (k.path ps).2
    have ec : flips o (norm R o (i :: a)) = flip (flips o a) i := norm_ends (i :: a)
    have noc : ¬ Last R o j (norm R o (i :: a)) := by
      intro t
      refine no ((Last.congr hR ps k).2 ((last_over ne.symm pc (by rw [← es, k.ends, flips_cons, flip_flip] at hi; exact (k.path ps).1) ?_).2 t))
      rw [ec, flip_comm, flip_flip]; exact hj
    have sq : Alike R o (j :: norm R o a) (i :: j :: norm R o (i :: a)) := by
      refine .swap ne.symm k (.refl _) pc ?_ (k.path ps).1
      rw [ec]; exact hij
    rcases norm_cases R o i (j :: a) with m | ⟨m, _⟩
    · rcases norm_cases R o j (i :: a) with n | ⟨_, n⟩
      · exact absurd ⟨_, n⟩ noc
      · rw [Meets, n]
        rw [l] at m
        exact (m.symm.trans hR (m.path (ps.cons (by rw [es]; exact hj))) sq).tail
    · rw [l] at m
      exact absurd ⟨_, sq⟩ m
  rcases norm_cases R o i a with k | ⟨no, k⟩
  · rcases norm_cases R o j a with l | ⟨no', l⟩
    · have kl := k.symm.trans hR (k.path ps) l
      cases kl with
      | cons => exact absurd rfl ne
      | @swap _ _ _ _ e _ k1 k2 _ _ _ =>
        have pi := (k.path ps).2
        have pj := (l.path ps).2
        rcases norm_cases R o j (i :: a) with m | ⟨m, _⟩
        · rcases norm_cases R o i (j :: a) with n | ⟨n, _⟩
          · exact ((n.symm.trans hR (n.path pj) k2).tail).trans hR (n.path pj).2
              ((m.symm.trans hR (m.path pi) k1).tail.symm)
          · exact absurd ⟨_, k2⟩ n
        · exact absurd ⟨_, k1⟩ m
    · exact mixed ne hi hj hij k no' l
  · rcases norm_cases R o j a with l | ⟨no', l⟩
    · have := mixed ne.symm hj hi hji l no k
      exact Alike.symm this
    · have pi : Path R o (i :: norm R o a) := ps.cons (by rw [es]; exact hi)
      have pj : Path R o (j :: norm R o a) := ps.cons (by rw [es]; exact hj)
      rcases norm_cases R o j (i :: a) with m | ⟨_, m⟩
      · rw [k] at m
        exact absurd ((last_over ne.symm ps pi.1 (by rw [es]; exact hji)).1 ⟨_, m⟩) no'
      · rcases norm_cases R o i (j :: a) with n | ⟨_, n⟩
        · rw [l] at n
          exact absurd ((last_over ne ps pj.1 (by rw [es]; exact hij)).1 ⟨_, n⟩) no
        · rw [Meets, m, n, k, l]
          exact .swap ne (.refl _) (.refl _) ps pi.1 pj.1

/-- A short word is not changed by shortening. -/
theorem norm_id (hR : ¬ Corner R) : ∀ {a : List ι}, Path R o a → Short R o a →
    Alike R o (norm R o a) a
  | [], _, _ => .refl _
  | i :: a, p, s => by
    have ih := norm_id hR p.2 s.1
    rcases norm_cases R o i a with k | ⟨_, k⟩
    · exact absurd ((Last.congr hR (norm_path p.2) ih).1 ⟨_, k⟩) s.2
    · rw [k]; exact .cons i ih

end Norm

/-- The rule `R` as a puzzle. A move changes one switch. A square consists of the changes of two
different switches in the two orders. -/
def rule (R : (ι → Bool) → Prop) : Table (ι → Bool) where
  ok := R
  step v w := ∃ i, w = flip v i
  square x y z u := ∃ i j, i ≠ j ∧ y = flip x i ∧ z = flip y j ∧ u = flip x j ∧ z = flip u i
  sym := fun ⟨i, h⟩ => ⟨i, by rw [h, flip_flip]⟩
  irr := fun {x} ⟨i, h⟩ => by
    have := congrFun h i
    simp [CurvatureRule.flip] at this
  sides := fun ⟨i, j, _, a, b, c, d⟩ => ⟨⟨i, a⟩, ⟨j, b⟩, ⟨j, c⟩, ⟨i, d⟩⟩

/-- Every closed walk can be shrunk to nothing. So every piece is simply connected. -/
def LoopFree {X : Type} (A : Table X) : Prop := ∀ x a, Walk A x a x → Deform A x a []

section Loops

variable {R : (ι → Bool) → Prop} {o : ι → Bool} {a b c : List ι} {i j k : ι}

theorem same_of_closed {X : Type} {A : Table X} (free : LoopFree A) {x y : X} {a b : List X}
    (h : Walk A x a y) (k : Walk A x b y) : Deform A x a b := by
  obtain ⟨b', r, _, t⟩ := k.reverse
  have h1 : Deform A x (a ++ (b' ++ b)) a := by
    simpa only [List.append_nil] using Deform.left h t
  have h2 : Deform A x (a ++ (b' ++ b)) b := by
    simpa only [List.append_assoc, List.nil_append] using (free _ _ (h.append r)).right b
  exact h1.symm.trans h2

/-- `Reads o u s w`: after the changes `u` the walk `s` makes further changes, and all of them
together are `w`. -/
inductive Reads (o : ι → Bool) : List ι → List (ι → Bool) → List ι → Prop
  | nil (u) : Reads o u [] u
  | cons {u i s w} : Reads o (i :: u) s w → Reads o u (flip (flips o u) i :: s) w

theorem Reads.exists {x y : ι → Bool} {s : List (ι → Bool)} (w : Walk (rule R) x s y) :
    ∀ u : List ι, flips o u = x → ∃ v, Reads o u s v := by
  induction w with
  | stop _ => exact fun u _ => ⟨u, .nil u⟩
  | move _ m _ ih =>
    obtain ⟨i, rfl⟩ := m
    intro u e
    obtain ⟨v, h⟩ := ih (i :: u) (by rw [flips_cons, e])
    subst e
    exact ⟨v, .cons h⟩

theorem Reads.nil_inv {u v : List ι} (h : Reads o u [] v) : v = u := by
  cases h; rfl

theorem Reads.cons_inv {u v : List ι} {y : ι → Bool} {s : List (ι → Bool)}
    (h : Reads o u (y :: s) v) : ∃ i, y = flip (flips o u) i ∧ Reads o (i :: u) s v := by
  cases h with
  | cons h => exact ⟨_, rfl, h⟩

theorem Reads.path {x y : ι → Bool} {s : List (ι → Bool)} (w : Walk (rule R) x s y) :
    ∀ {u v : List ι}, Path R o u → Reads o u s v → Path R o v := by
  induction w with
  | stop _ =>
    intro u v p h
    rw [h.nil_inv]; exact p
  | move _ _ w ih =>
    intro u v p h
    obtain ⟨i, e, h⟩ := h.cons_inv
    exact ih (p.cons (by rw [← e]; exact w.first)) h

theorem Meets.ends (h : Meets R o a b) : flips o a = flips o b := by
  rw [← norm_ends (R := R) a, ← norm_ends (R := R) b]
  exact Alike.ends h

theorem Meets.symm (h : Meets R o a b) : Meets R o b a := Alike.symm h

theorem Meets.trans (hR : ¬ Corner R) (p : Path R o a) (h : Meets R o a b) (k : Meets R o b c) :
    Meets R o a c := Alike.trans hR (norm_path p) h k

theorem Meets.reads (hR : ¬ Corner R) {x y : ι → Bool} {s : List (ι → Bool)}
    (w : Walk (rule R) x s y) : ∀ {u u' v v' : List ι}, flips o u = x → Path R o u →
      Meets R o u u' → Reads o u s v → Reads o u' s v' → Meets R o v v' := by
  induction w with
  | stop _ =>
    intro u u' v v' _ _ m h k
    rw [h.nil_inv, k.nil_inv]
    exact m
  | move _ _ w ih =>
    intro u u' v v' _ p m h k
    obtain ⟨i, e1, h⟩ := h.cons_inv
    obtain ⟨j, e2, k⟩ := k.cons_inv
    rw [← m.ends] at e2
    have ij := flip_inj (e1.symm.trans e2)
    subst ij
    exact ih (u := i :: u) e1.symm (p.cons (by rw [← e1]; exact w.first)) (Meets.cons hR p m i) h k

/-- Walks that deform into each other read as words that shorten alike. -/
theorem Meets.deform (hR : ¬ Corner R) {x : ι → Bool} {s t : List (ι → Bool)}
    (d : Deform (rule R) x s t) : ∀ {y u u' v v'}, Walk (rule R) x s y → flips o u = x →
      Path R o u → Path R o u' → Meets R o u u' → Reads o u s v → Reads o u' t v' →
      Meets R o v v' := by
  induction d with
  | refl _ _ => exact fun w e p _ m h k => m.reads hR w e p h k
  | symm d ih =>
    intro y u u' v v' w e p p' m h k
    exact (ih ((d.walk y).2 w) (by rw [← m.ends, e]) p' p m.symm k h).symm
  | trans d1 _ ih1 ih2 =>
    intro y u u' v v' w e p p' m h k
    have w' := (d1.walk y).1 w
    obtain ⟨v1, h1⟩ := Reads.exists w' u e
    exact (ih1 w e p p (Alike.refl _) h h1).trans hR (h.path w p) (ih2 w' e p p' m h1 k)
  | cons oy _ _ ih =>
    intro y u u' v v' w _ p p' m h k
    obtain ⟨i, e1, h⟩ := h.cons_inv
    obtain ⟨j, e2, k⟩ := k.cons_inv
    have e3 := e2
    rw [← m.ends] at e3
    have ij := flip_inj (e1.symm.trans e3)
    subst ij
    cases w with
    | move _ _ w =>
      exact ih (u := i :: u) w e1.symm (p.cons (by rw [← e1]; exact oy)) (p'.cons (by rw [← e2]; exact oy))
        (Meets.cons hR p m i) h k
  | back a oy _ =>
    intro y u u' v v' w e p _ m h k
    obtain ⟨i, e1, h⟩ := h.cons_inv
    obtain ⟨j, e2, h⟩ := h.cons_inv
    rw [flips_cons, ← e1] at e2
    have ij : j = i := by
      apply flip_inj
      rw [← e2, e1, flip_flip, e]
    subst ij
    have pu : Path R o (j :: u) := p.cons (by rw [← e1]; exact oy)
    cases w with
    | move _ _ w =>
      cases w with
      | move _ _ w =>
        have ox : R (flip (flips o (j :: u)) j) := by rw [flips_cons, flip_flip]; exact p.stop
        exact Meets.reads (u := j :: j :: u) hR w (by rw [flips_cons, flips_cons, flip_flip, e])
          (pu.cons ox)
          ((meets_back hR pu).trans hR (pu.cons ox) m) h k
  | square _ q oy oz ou =>
    intro y' u u' v v' w e p _ m h k
    obtain ⟨i, e1, h⟩ := h.cons_inv
    obtain ⟨j, e2, h⟩ := h.cons_inv
    obtain ⟨j', e3, k⟩ := k.cons_inv
    obtain ⟨i', e4, k⟩ := k.cons_inv
    obtain ⟨i0, j0, ne, q1, q2, q3, q4⟩ := q
    rw [← m.ends, e] at e3
    rw [flips_cons, ← m.ends] at e4
    rw [e] at e1
    rw [flips_cons] at e2
    have h1 := flip_inj (q1.symm.trans e1)
    have h2 := flip_inj (q3.symm.trans e3)
    subst h1 h2
    have h3 : j0 = j := by rw [e, ← q1] at e2; exact flip_inj (q2.symm.trans e2)
    have h4 : i0 = i' := by rw [e, ← q3] at e4; exact flip_inj (q4.symm.trans e4)
    subst h3 h4
    have ry : R (flip (flips o u) i0) := by rw [e, ← q1]; exact oy
    have rz : R (flip (flip (flips o u) i0) j0) := by rw [← e2]; exact oz
    have ru : R (flip (flips o u) j0) := by rw [e, ← q3]; exact ou
    cases w with
    | move _ _ w =>
      cases w with
      | move _ _ w =>
        have sq := (meets_square hR ne p ry ru rz).symm
        have pz : Path R o (j0 :: i0 :: u) := (p.cons ry).cons rz
        have := Meets.cons hR (p.cons ru) (Meets.cons hR p m j0) i0
        exact Meets.reads (u := j0 :: i0 :: u) hR w e2.symm pz (sq.trans hR pz this) h k

/-- The positions of a word, in the order of the walk. -/
def trail (o : ι → Bool) : List ι → List (ι → Bool)
  | [] => []
  | i :: a => trail o a ++ [flip (flips o a) i]

theorem trail_walk : ∀ {a : List ι}, Path R o a → Walk (rule R) o (trail o a) (flips o a)
  | [], h => .stop h
  | i :: _, h => (trail_walk h.2).append (.move h.2.stop ⟨i, rfl⟩ (.stop h.1))

theorem trail_reads (o : ι → Bool) : ∀ (l : List ι) {s v}, Reads o l s v →
    Reads o [] (trail o l ++ s) v
  | [], _, _, h => h
  | i :: l, _, _, h => by
    have := trail_reads o l (.cons (i := i) h)
    simpa only [trail, List.append_assoc, List.singleton_append] using this

/-- **One shortest way up to order.** In a rule without corner whose pieces are simply connected,
two words that lead to the same setting shorten alike. -/
theorem meets_of_ends (hR : ¬ Corner R) (free : LoopFree (rule R)) (pa : Path R o a)
    (pb : Path R o b) (e : flips o a = flips o b) : Meets R o a b := by
  have wa := trail_walk pa
  have wb := trail_walk pb
  rw [← e] at wb
  have ha := trail_reads o a (.nil a)
  have hb := trail_reads o b (.nil b)
  rw [List.append_nil] at ha hb
  exact Meets.deform (u := []) (u' := []) hR (same_of_closed free wa wb) wa rfl pa.start pa.start (Alike.refl _) ha hb

/-- Two words without detours to the same setting differ only in the order. -/
theorem short_unique (hR : ¬ Corner R) (free : LoopFree (rule R)) (pa : Path R o a)
    (pb : Path R o b) (sa : Short R o a) (sb : Short R o b) (e : flips o a = flips o b) :
    Alike R o a b := by
  have h := norm_id hR pa sa
  have k := norm_id hR pb sb
  exact (h.symm.trans hR pa (meets_of_ends hR free pa pb e)).trans hR pa k

/-- Words without detours are shortest. -/
theorem short_least (hR : ¬ Corner R) (free : LoopFree (rule R)) (pa : Path R o a)
    (pb : Path R o b) (sa : Short R o a) (e : flips o a = flips o b) : a.length ≤ b.length := by
  rw [← (norm_id hR pa sa).length, Alike.length (meets_of_ends hR free pa pb e)]
  exact norm_length R o b

end Loops

/-- A connected set of allowed settings that contains the fourth corner of an allowed square as
soon as it contains three of them. -/
structure Block (R P : (ι → Bool) → Prop) : Prop where
  sub : ∀ {v}, P v → R v
  joined : ∀ {v w}, P v → P w → ∃ l, Path P v l ∧ flips v l = w
  corner : ∀ {v i j}, i ≠ j → P v → P (flip v i) → P (flip v j) → R (flip (flip v i) j) →
    P (flip (flip v i) j)

section Blocks

variable {R P Q : (ι → Bool) → Prop} {o x y : ι → Bool} {a b c u : List ι} {i j k : ι}

theorem flips_append (v : ι → Bool) : ∀ a b : List ι, flips v (a ++ b) = flips (flips v b) a
  | [], _ => rfl
  | i :: a, b => by rw [List.cons_append, flips_cons, flips_cons, flips_append v a b]

theorem Path.mono (f : ∀ v, P v → Q v) : ∀ {l : List ι}, Path P o l → Path Q o l
  | [], h => f _ h
  | _ :: _, h => ⟨f _ h.1, h.2.mono f⟩

theorem Path.append (h : Path P o b) : ∀ {a : List ι}, Path P (flips o b) a → Path P o (a ++ b)
  | [], _ => h
  | i :: a, k => (h.append k.2).cons (i := i) (by
    show P (flip (flips o (a ++ b)) i)
    rw [flips_append]; exact k.1)

theorem Path.front : ∀ {a : List ι}, Path P o (a ++ b) → Path P o b
  | [], h => h
  | _ :: _, h => Path.front h.2

/-- Either the last change `j` belongs to the part of the word inside `P`, or it can already be
made before. -/
theorem pull (hR : ¬ Corner R) (B : Block R P) : ∀ {w c : List ι}, Path P (flips o u) w →
    Path R o (w ++ u) → Alike R o (w ++ u) (j :: c) → P (flip (flips o (w ++ u)) j) →
    (∃ w', Path P (flips o u) w' ∧ Alike R o (w' ++ u) c) ∨
      ∃ u', Alike R o u (j :: u') ∧ P (flip (flips o u) j) := by
  intro w
  induction w with
  | nil => exact fun _ _ h p => .inr ⟨_, h, p⟩
  | cons k w ih =>
    intro c q r h p
    have pz : P (flips o (w ++ u)) := by rw [flips_append]; exact q.2.stop
    have pk : P (flip (flips o (w ++ u)) k) := by rw [flips_append]; exact q.1
    cases h with
    | cons _ h => exact .inl ⟨w, q.2, h⟩
    | @swap _ _ _ _ d ne h1 h2 pd _ _ =>
      have h1 : Alike R o (w ++ u) (j :: d) := h1
      have ed : flips o d = flip (flips o (w ++ u)) j := by rw [h1.ends, flips_cons, flip_flip]
      have pj : P (flip (flips o (w ++ u)) j) := by
        have := B.corner (v := flip (flips o (w ++ u)) k) ne pk (by rw [flip_flip]; exact pz) p
          (by rw [flip_flip, ← ed]; exact pd.stop)
        rwa [flip_flip] at this
      rcases ih q.2 r.2 h1 pj with ⟨w', q', h'⟩ | h'
      · have e' : flips (flips o u) w' = flip (flips o (w ++ u)) j := by
          rw [← flips_append, h'.ends, ed]
        have pe : P (flip (flip (flips o (w ++ u)) j) k) := by rw [flip_comm]; exact p
        have q'' : Path P (flips o u) (k :: w') := q'.cons (by rw [e']; exact pe)
        refine .inl ⟨k :: w', q'', ?_⟩
        have rk : Path R o (k :: w' ++ u) := by
          refine Path.append (Path.front r) (q''.mono fun _ => B.sub)
        exact Alike.trans hR rk (.cons k h') h2.symm
      · exact .inr h'

/-- Some element has the least value. -/
theorem exists_least {α : Type} {p : α → Prop} (f : α → Nat) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
  obtain ⟨a, pa⟩ := h
  have : ∀ (n : Nat) (a : α), f a ≤ n → p a → ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
    intro n
    induction n with
    | zero => exact fun a l pa => ⟨a, pa, fun b _ => by omega⟩
    | succ n ih =>
      intro a l pa
      by_cases h : ∃ b, p b ∧ f b < f a
      · obtain ⟨b, pb, lt⟩ := h
        exact ih b (by omega) pb
      · exact ⟨a, pa, fun b pb => Classical.byContradiction fun no => h ⟨b, pb, by omega⟩⟩
  exact this (f a) a (Nat.le_refl _) pa

/-- **Gates.** A block `P` has a gate for every setting `x` of the same piece. From `x` to every
setting of `P` there is a shortest way that passes the gate and stays in `P` from there on. -/
theorem gate (hR : ¬ Corner R) (B : Block R P) (near : ∃ l, Path R x l ∧ P (flips x l)) :
    ∃ u, Path R x u ∧ Short R x u ∧ P (flips x u) ∧
      (∀ l, Path R x l → P (flips x l) → u.length ≤ l.length) ∧
      ∀ y, P y → ∃ w, Path P (flips x u) w ∧ flips x (w ++ u) = y ∧ Short R x (w ++ u) := by
  obtain ⟨m, ⟨pm, qm⟩, least⟩ := exists_least List.length near
  have pu := norm_path pm
  have su := norm_short hR pm
  have qu : P (flips x (norm R x m)) := by rw [norm_ends]; exact qm
  have lu := norm_length R x m
  refine ⟨norm R x m, pu, su, qu, fun l h k => Nat.le_trans lu (least l ⟨h, k⟩), ?_⟩
  generalize norm R x m = u at *
  have along : ∀ l, Path P (flips x u) l → ∃ w, Path P (flips x u) w ∧
      flips x (w ++ u) = flips (flips x u) l ∧ Short R x (w ++ u) := by
    intro l
    induction l with
    | nil => exact fun q => ⟨[], q, rfl, su⟩
    | cons j l ih =>
      intro q
      obtain ⟨w, qw, e, s⟩ := ih q.2
      have pw : Path R x (w ++ u) := pu.append (qw.mono fun _ => B.sub)
      have pj : P (flip (flips x (w ++ u)) j) := by rw [e]; exact q.1
      by_cases h : Last R x j (w ++ u)
      · obtain ⟨c, h⟩ := h
        rcases pull hR B qw pw h pj with ⟨w', qw', h'⟩ | ⟨u', h', p'⟩
        · refine ⟨w', qw', ?_, ?_⟩
          · rw [h'.ends, flips_cons, ← e, h.ends, flips_cons, flip_flip]
          · exact Short.congr hR (h.path pw).2 h'.symm (s.congr hR pw h).1
        · have e' : flips x u' = flip (flips x u) j := by rw [h'.ends, flips_cons, flip_flip]
          have := least u' ⟨(h'.path pu).2, by rw [e']; exact p'⟩
          have := h'.length
          simp at this
          omega
      · refine ⟨j :: w, qw.cons ?_, ?_, s, h⟩
        · rw [← flips_append]; exact pj
        · rw [List.cons_append, flips_cons, flips_cons, e]
  intro y hy
  obtain ⟨l, h, e⟩ := B.joined qu hy
  obtain ⟨w, q, e', s⟩ := along l h
  exact ⟨w, q, e'.trans e, s⟩

theorem Block.alike (B : Block R P) (h : Alike R o a b) : Path P o a ↔ Path P o b := by
  induction h with
  | nil => exact Iff.rfl
  | cons i h ih => simp only [Path, ih, h.ends]
  | @swap i j a b c ne h1 h2 _ x y ih1 ih2 =>
    simp only [Path] at ih1 ih2 ⊢
    rw [h1.ends, h2.ends, ih1, ih2, flips_cons, flips_cons, flip_comm (flips o c) j i]
    constructor
    · intro ⟨t, pj, pc⟩
      refine ⟨t, ?_, pc⟩
      have := B.corner (v := flip (flips o c) j) ne.symm pj (by rw [flip_flip]; exact pc.stop)
        (by rw [flip_comm]; exact t) (by rw [flip_flip]; exact x)
      rwa [flip_flip] at this
    · intro ⟨t, pi, pc⟩
      refine ⟨t, ?_, pc⟩
      have := B.corner (v := flip (flips o c) i) ne pi (by rw [flip_flip]; exact pc.stop)
        t (by rw [flip_flip]; exact y)
      rwa [flip_flip] at this

/-- **Blocks are convex.** A shortest way between two settings of a block stays in the block. -/
theorem Block.convex (hR : ¬ Corner R) (free : LoopFree (rule R)) (B : Block R P) (hx : P x)
    (pa : Path R x a) (sa : Short R x a) (hy : P (flips x a)) : Path P x a := by
  obtain ⟨u, pu, _, qu, least, all⟩ := gate hR B ⟨[], B.sub hx, hx⟩
  have := least [] (B.sub hx) hx
  have e : u = [] := by cases u <;> simp at this; rfl
  subst e
  obtain ⟨w, qw, e, s⟩ := all _ hy
  rw [List.append_nil] at e s
  have pw : Path R x w := Path.mono (fun _ => B.sub) qw
  exact (B.alike (short_unique hR free pw pa s sa e)).1 qw

/-- Two settings that lie in two blocks are joined by a way that lies in both. -/
theorem Block.both (hR : ¬ Corner R) (free : LoopFree (rule R)) (B : Block R P) (C : Block R Q)
    (hx : P x) (hx' : Q x) (hy : P y) (hy' : Q y) :
    ∃ a, Path P x a ∧ Path Q x a ∧ flips x a = y := by
  obtain ⟨l, h, rfl⟩ := B.joined hx hy
  have pl : Path R x l := h.mono fun _ => B.sub
  have e : flips x (norm R x l) = flips x l := norm_ends l
  exact ⟨norm R x l, B.convex hR free hx (norm_path pl) (norm_short hR pl) (by rw [e]; exact hy),
    C.convex hR free hx' (norm_path pl) (norm_short hR pl) (by rw [e]; exact hy'), e⟩

/-- **Blocks that meet in pairs have a common setting.** -/
theorem common (hR : ¬ Corner R) (free : LoopFree (rule R)) {K : Type} (Q : K → (ι → Bool) → Prop)
    (B : ∀ k, Block R (Q k)) (meet : ∀ k l, ∃ v, Q k v ∧ Q l v) (some : ∃ v, R v) :
    ∀ l : List K, ∃ v, R v ∧ ∀ k, k ∈ l → Q k v
  | [] => by
    obtain ⟨v, h⟩ := some
    exact ⟨v, h, fun k m => absurd m (List.not_mem_nil k)⟩
  | [k] => by
    obtain ⟨v, h, _⟩ := meet k k
    exact ⟨v, (B k).sub h, fun k' m => by rw [List.mem_singleton.1 m]; exact h⟩
  | k :: k0 :: l => by
    obtain ⟨x, _, hx⟩ := common hR free Q B meet some (k0 :: l)
    have near : ∃ m, Path R x m ∧ Q k (flips x m) := by
      obtain ⟨y, h0, h⟩ := meet k0 k
      obtain ⟨m, p, e⟩ := (B k0).joined (hx k0 (List.mem_cons_self _ _)) h0
      exact ⟨m, p.mono fun _ => (B k0).sub, by rw [e]; exact h⟩
    obtain ⟨u, pu, _, qu, _, all⟩ := gate hR (B k) near
    refine ⟨flips x u, (B k).sub qu, fun k' m => ?_⟩
    rcases List.mem_cons.1 m with e | m
    · rw [e]; exact qu
    · obtain ⟨y, h', h⟩ := meet k' k
      obtain ⟨w, qw, e, s⟩ := all y h
      have pw : Path R x (w ++ u) := pu.append (qw.mono fun _ => (B k).sub)
      exact ((B k').convex hR free (hx k' m) pw s (by rw [e]; exact h')).front.stop

end Blocks

/-- The setting `v` is allowed. If `free` is true, switch `i` can also be changed there. -/
def Inside (R : (ι → Bool) → Prop) (i : ι) (free : Bool) (v : ι → Bool) : Prop :=
  R v ∧ (free = true → R (flip v i))

/-- From `v` one reaches `w` by single changes. If `free` is false, all settings on the way are
allowed and switch `i` is never changed. If `free` is true, switch `i` can be changed at every
setting on the way. -/
def Reach (R : (ι → Bool) → Prop) (i : ι) (free : Bool) (v w : ι → Bool) : Prop :=
  ∃ l, Path (Inside R i free) v l ∧ (free = false → i ∉ l) ∧ flips v l = w

/-- A place of the hidden part `i`. With `free = false` it is a region, which is a piece of the
complex that is left after cutting all edges of switch `i`. With `free = true` it is a wall, which
is a connected set of settings at which switch `i` can be changed. Both are given by the set of
their settings. -/
structure Place (R : (ι → Bool) → Prop) (i : ι) where
  free : Bool
  set : (ι → Bool) → Prop
  made : ∃ v, Inside R i free v ∧ set = Reach R i free v

section Places

variable {R : (ι → Bool) → Prop} {i j k : ι} {f : Bool} {u v w : ι → Bool}

theorem flip_same (v : ι → Bool) (i : ι) : flip v i i = !v i := by simp [CurvatureRule.flip]

theorem flip_other (v : ι → Bool) (h : j ≠ i) : flip v i j = v j := by simp [CurvatureRule.flip, h]

/-- The last corner of a cube. -/
theorem full (hR : ¬ Corner R) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h0 : R v) (hi : R (flip v i))
    (hj : R (flip v j)) (hk : R (flip v k)) (hij : R (flip (flip v i) j))
    (hik : R (flip (flip v i) k)) (hjk : R (flip (flip v j) k)) :
    R (flip (flip (flip v i) j) k) :=
  Classical.byContradiction fun no => hR ⟨v, i, j, k, ij, ik, jk, h0, hi, hj, hk, hij, hik, hjk, no⟩

theorem Reach.refl (h : Inside R i f v) : Reach R i f v v :=
  ⟨[], h, fun _ => List.not_mem_nil i, rfl⟩

theorem Reach.last : Reach R i f v w → Inside R i f w := fun ⟨_, h, _, e⟩ => e ▸ h.stop

theorem Reach.first : Reach R i f v w → Inside R i f v := fun ⟨_, h, _, _⟩ => h.start

theorem Reach.trans (h : Reach R i f u v) (k : Reach R i f v w) : Reach R i f u w := by
  obtain ⟨a, p, n, rfl⟩ := h
  obtain ⟨b, q, m, rfl⟩ := k
  refine ⟨b ++ a, p.append q, fun e h => ?_, flips_append u b a⟩
  rcases List.mem_append.1 h with h | h
  · exact m e h
  · exact n e h

theorem Reach.one (h : Inside R i f v) (k : Inside R i f (flip v j)) (ne : f = false → j ≠ i) :
    Reach R i f v (flip v j) :=
  ⟨[j], ⟨k, h⟩, fun e m => ne e (List.mem_singleton.1 m).symm, rfl⟩

theorem Reach.symm (h : Reach R i f v w) : Reach R i f w v := by
  obtain ⟨l, p, n, rfl⟩ := h
  induction l with
  | nil => exact .refl p
  | cons j l ih =>
    have back : Reach R i f (flip (flips v l) j) (flip (flip (flips v l) j) j) :=
      .one p.1 (by rw [flip_flip]; exact p.2.stop) fun e h => n e (by simp [h])
    rw [flip_flip] at back
    exact back.trans (ih p.2 fun e m => n e (List.mem_cons_of_mem _ m))

/-- Inside a region switch `i` keeps its value. -/
theorem Reach.value (h : Reach R i false v w) : w i = v i := by
  obtain ⟨l, p, n, rfl⟩ := h
  replace n := n rfl
  clear p
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [flips_cons, flip_other _ fun e => n (by simp [e])]
    exact ih fun m => n (List.mem_cons_of_mem _ m)

theorem reach_block (hR : ¬ Corner R) (i : ι) (f : Bool) (v : ι → Bool) :
    Block R (Reach R i f v) where
  sub h := h.last.1
  joined := by
    intro a b ha hb
    obtain ⟨l, p, n, rfl⟩ := ha.symm.trans hb
    refine ⟨l, ?_, rfl⟩
    clear hb
    induction l with
    | nil => exact ha
    | cons j l ih =>
      have q := ih p.2 fun e m => n e (List.mem_cons_of_mem _ m)
      exact ⟨q.stop.trans (.one p.2.stop p.1 fun e h => n e (by simp [h])), q⟩
  corner := by
    intro a j k ne h hj hk r
    have hjk : f = false → k ≠ i := by
      intro e h'
      subst e h'
      have := (h.symm.trans hk).value
      rw [flip_same] at this
      cases h : a k <;> rw [h] at this <;> exact absurd this (by decide)
    refine hj.trans (.one hj.last ⟨r, fun e => ?_⟩ hjk)
    by_cases ji : j = i
    · subst ji
      rw [flip_comm a, flip_flip]; exact hk.last.1
    · by_cases ki : k = i
      · subst ki
        rw [flip_flip]; exact hj.last.1
      · exact full hR ne ji ki h.last.1 hj.last.1 hk.last.1 (h.last.2 e) r (hj.last.2 e) (hk.last.2 e)

theorem Place.block (hR : ¬ Corner R) (p : Place R i) : Block R p.set := by
  obtain ⟨f, s, v, _, rfl⟩ := p
  exact reach_block hR i f v

theorem Place.inside (p : Place R i) (h : p.set v) : Inside R i p.free v := by
  obtain ⟨f, s, u, _, rfl⟩ := p
  exact Reach.last h

/-- A place is determined by its kind and one of its settings. -/
theorem Place.same {p q : Place R i} (e : p.free = q.free) (hp : p.set v) (hq : q.set v) : p = q := by
  obtain ⟨f, s, a, ha, rfl⟩ := p
  obtain ⟨f', s', b, hb, rfl⟩ := q
  have e : f = f' := e
  subst e
  have ab : Reach R i f a b := Reach.trans hp (Reach.symm hq)
  have : Reach R i f a = Reach R i f b :=
    funext fun w => propext ⟨fun h => ab.symm.trans h, fun h => ab.trans h⟩
  simp only [Place.mk.injEq, true_and]
  exact this

theorem Place.move (p : Place R i) (h : p.set v) (k : Inside R i p.free (flip v j))
    (ne : p.free = false → j ≠ i) : p.set (flip v j) := by
  obtain ⟨f, s, u, _, rfl⟩ := p
  exact Reach.trans h (.one (Reach.last h) k ne)

theorem Place.value (p : Place R i) (e : p.free = false) (h : p.set v) (k : p.set w) : w i = v i := by
  obtain ⟨f, s, u, _, rfl⟩ := p
  have e : f = false := e
  subst e
  exact (Reach.symm h |>.trans k).value

/-- The place of a given kind at a given setting. -/
def Place.of (i : ι) (f : Bool) (v : ι → Bool) (h : Inside R i f v) : Place R i :=
  ⟨f, Reach R i f v, v, h, rfl⟩

theorem Place.of_set (h : Inside R i f v) : (Place.of i f v h).set v := Reach.refl h

end Places

/-! ### The machine -/

/-- The value `b` of switch `i` and the place `p` have a common setting. -/
def Shows {R : (ι → Bool) → Prop} {j : ι} (i : ι) (b : Bool) (p : Place R j) : Prop :=
  ∃ w, p.set w ∧ w i = b

/-- Two places have a common point in the complex. They have a common setting, and if both are walls
then both switches can be changed together at this setting. -/
def Meet {R : (ι → Bool) → Prop} {i j : ι} (p : Place R i) (q : Place R j) : Prop :=
  ∃ w, p.set w ∧ q.set w ∧ (p.free = true → q.free = true → R (flip (flip w i) j))

/-- A region and a wall beside it. -/
def Beside {R : (ι → Bool) → Prop} {i : ι} (p q : Place R i) : Prop :=
  p.free ≠ q.free ∧ ∃ w, p.set w ∧ q.set w

/-- **The machine.** The part `inl i` is switch `i` with two positions. The switches in `H` have one
hidden part each. The part `inr i` moves between the regions and the walls of switch `i`. All
conditions concern two parts. Two parts can only be where the complex has a common point for both. -/
def machine (R : (ι → Bool) → Prop) (H : ι → Bool) : Machine (ι ⊕ {i // H i = true}) where
  At
    | .inl _ => Bool
    | .inr i => Place R i.1
  near
    | .inl _ => fun a b => b ≠ a
    | .inr _ => Beside
  fits
    | .inl i, .inl j => fun b c => ∃ v, R v ∧ v i = b ∧ v j = c
    | .inl i, .inr _ => fun b p => Shows i b p
    | .inr _, .inl i => fun p b => Shows i b p
    | .inr _, .inr _ => Meet
  sym
    | .inl _ => fun h => h.symm
    | .inr _ => fun ⟨h, w, a, b⟩ => ⟨h.symm, w, b, a⟩
  irr
    | .inl _ => fun h => h rfl
    | .inr _ => fun h => h.1 rfl

/-- A pose of the machine. -/
abbrev Pose (R : (ι → Bool) → Prop) (H : ι → Bool) : Type := ∀ k, (machine R H).At k

/-- What the switches show. -/
def look {R : (ι → Bool) → Prop} {H : ι → Bool} (p : Pose R H) : ι → Bool := fun i => p (.inl i)

/-- The places of the hidden parts. -/
def hid {R : (ι → Bool) → Prop} {H : ι → Bool} (p : Pose R H) : ∀ i : {i // H i = true}, Place R i.1 :=
  fun i => p (.inr i)

/-- The pose with given switches and hidden parts. -/
def pose {R : (ι → Bool) → Prop} {H : ι → Bool} (v : ι → Bool)
    (h : ∀ i : {i // H i = true}, Place R i.1) : Pose R H
  | .inl i => v i
  | .inr i => h i

/-- All places of a family contain the setting `v`, and the walls among them cross there. -/
structure Good {R : (ι → Bool) → Prop} {K : Type} {s : K → ι} (h : ∀ k, Place R (s k)) (v : ι → Bool) :
    Prop where
  ok : R v
  mem : ∀ k, (h k).set v
  pair : ∀ k k', s k ≠ s k' → (h k).free = true → (h k').free = true → R (flip (flip v (s k)) (s k'))

/-- Switch `i` can be changed at `v` while all places of a family stay as they are. -/
structure Ready {R : (ι → Bool) → Prop} {K : Type} {s : K → ι} (h : ∀ k, Place R (s k)) (v : ι → Bool)
    (i : ι) : Prop where
  ok : R (flip v i)
  own : ∀ k, s k = i → (h k).free = true
  cross : ∀ k, s k ≠ i → (h k).free = true → R (flip (flip v i) (s k))

/-- Any two settings with the same value of switch `i` lie in the same region of `i`. So the switch
itself tells its region. -/
def Plain (R : (ι → Bool) → Prop) (i : ι) : Prop :=
  ∀ v w, R v → R w → w i = v i → Reach R i false v w

/-- The hypotheses of the theorem. There is no seven-of-eight corner, every piece is simply connected,
some setting is allowed, `l` lists all switches, and every switch without a hidden part tells its own
region. -/
structure Tame (R : (ι → Bool) → Prop) (H : ι → Bool) (l : List ι) : Prop where
  corner : ¬ Corner R
  free : LoopFree (rule R)
  some : ∃ v, R v
  all : ∀ i, i ∈ l
  plain : ∀ i, H i = false → Plain R i

theorem nope {C : Prop} (e : false = true) : C := absurd e (by decide)

section Poses

variable {R : (ι → Bool) → Prop} {H : ι → Bool} {K : Type} {s : K → ι} {h : ∀ k, Place R (s k)}
  {v w : ι → Bool} {i j : ι} {k : K}

/-- The change of a switch that is ready keeps everything in order. -/
theorem Good.turn (hR : ¬ Corner R) (g : Good h v) (t : Ready h v i) : Good h (flip v i) := by
  refine ⟨t.ok, fun k => ?_, fun k k' ne f f' => ?_⟩
  · refine (h k).move (g.mem k) ⟨t.ok, fun e => ?_⟩ fun e h' => ?_
    · by_cases ij : s k = i
      · rw [ij, flip_flip]; exact g.ok
      · exact t.cross k ij e
    · rw [t.own k h'.symm] at e; exact nope e.symm
  · by_cases ij : s k = i
    · rw [ij, flip_flip]
      exact ((h k').inside (g.mem k')).2 f'
    · by_cases ik : s k' = i
      · rw [ik, flip_comm v, flip_flip]
        exact ((h k).inside (g.mem k)).2 f
      · exact full hR (Ne.symm ij) (Ne.symm ik) ne g.ok t.ok (((h k).inside (g.mem k)).2 f)
          (((h k').inside (g.mem k')).2 f') (t.cross k ij f) (t.cross k' ik f') (g.pair k k' ne f f')

/-- A switch can only move from one good setting to another when it is ready. -/
theorem Good.ready (g : Good h v) (g' : Good h (flip v i)) : Ready h v i := by
  refine ⟨g'.ok, fun k e => ?_, fun k _ f => ((h k).inside (g'.mem k)).2 f⟩
  cases f : (h k).free with
  | true => rfl
  | false =>
    have := (h k).value f (g.mem k) (g'.mem k)
    rw [e, flip_same] at this
    cases e : v i <;> rw [e] at this <;> exact absurd this (by decide)

/-- Walls that cross somewhere cross at every common setting. -/
theorem cross_all (hR : ¬ Corner R) (free : LoopFree (rule R)) {p : Place R i} {q : Place R j}
    (ij : i ≠ j) (fp : p.free = true) (fq : q.free = true) (hv : p.set v) (hv' : q.set v)
    (hw : p.set w) (hw' : q.set w) (c : R (flip (flip v i) j)) : R (flip (flip w i) j) := by
  obtain ⟨a, pa, qa, rfl⟩ := (p.block hR).both hR free (q.block hR) hv hv' hw hw'
  clear hw hw'
  induction a with
  | nil => exact c
  | cons k a ih =>
    have ih := ih pa.2 qa.2
    have z1 := p.inside pa.2.stop
    have z2 := q.inside qa.2.stop
    have y1 := p.inside pa.1
    have y2 := q.inside qa.1
    rw [flips_cons]
    generalize flips v a = z at *
    by_cases ki : k = i
    · subst ki
      rw [flip_flip]; exact z2.2 fq
    · by_cases kj : k = j
      · subst kj
        rw [flip_comm _ k i, flip_flip]; exact z1.2 fp
      · exact cross_fills hR ij (Ne.symm ki) (Ne.symm kj) z1.1 (z1.2 fp) (z2.2 fq) ih y1.1 (y1.2 fp)
          (y2.2 fq)

/-- **Places that meet in pairs have a common point.** This is the step from conditions on pairs to
the whole rule. -/
theorem good_of_pairs (hR : ¬ Corner R) (free : LoopFree (rule R)) (some : ∃ v, R v)
    (l : List K) (all : ∀ k, k ∈ l) (m : ∀ k k', Meet (h k) (h k')) : ∃ v, Good h v := by
  obtain ⟨v, rv, hv⟩ := common hR free (fun k => (h k).set) (fun k => (h k).block hR)
    (fun i j => let ⟨w, a, b, _⟩ := m i j; ⟨w, a, b⟩) some l
  refine ⟨v, rv, fun k => hv k (all k), fun k k' ne f f' => ?_⟩
  obtain ⟨w, a, b, c⟩ := m k k'
  exact cross_all hR free ne f f' a b (hv k (all k)) (hv k' (all k')) (c f f')

/-- Changing only switches with a hidden part at a wall keeps everything in order. Here every
switch has one place. -/
theorem good_turns (hR : ¬ Corner R) {h : ∀ i : ι, Place R i} : ∀ (l : List ι) {w : ι → Bool},
    Good (s := id) h w → (∀ i, v i ≠ w i → (h i).free = true ∧ i ∈ l) → Good (s := id) h v
  | [], w, g, d => by
    have e : v = w := funext fun i => Classical.byContradiction fun ne =>
      absurd (d i ne).2 (List.not_mem_nil i)
    rw [e]; exact g
  | i :: l, w, g, d => by
    by_cases ne : v i ≠ w i
    · have f := (d i ne).1
      have t : Ready (s := id) h w i := by
        refine ⟨((h i).inside (g.mem i)).2 f, fun k e => ?_, fun k ne' f' => g.pair i k (Ne.symm ne') f f'⟩
        have e : k = i := e
        rw [e]; exact f
      refine good_turns hR l (g.turn hR t) fun j nj => ?_
      by_cases ji : j = i
      · subst ji
        rw [flip_same] at nj
        revert nj ne
        cases v j <;> cases w j <;> simp
      · rw [flip_other _ ji] at nj
        exact ⟨(d j nj).1, (List.mem_cons.1 (d j nj).2).resolve_left ji⟩
    · refine good_turns hR l g fun j nj => ⟨(d j nj).1, (List.mem_cons.1 (d j nj).2).resolve_left ?_⟩
      intro e
      subst e
      exact ne nj

/-- **The legal poses.** A pose is legal exactly when the switches show an allowed setting, every
hidden part is at the region or at a wall of this setting, and the walls cross there. -/
theorem legal {l : List ι} (T : Tame R H l) {p : Pose R H} :
    (machine R H).table.ok p ↔ Good (hid p) (look p) := by
  constructor
  · intro o
    -- a switch without a hidden part gets the region that it shows
    have val : ∀ i : ι, ∃ v, R v ∧ v i = look p i := fun i =>
      let ⟨v, r, e, _⟩ := o (.inl i) (.inl i)
      ⟨v, r, e⟩
    let c : ι → ι → Bool := fun i => Classical.choose (val i)
    have hc : ∀ i, R (c i) ∧ c i i = look p i := fun i => Classical.choose_spec (val i)
    let h : ∀ i : ι, Place R i := fun i =>
      if e : H i = true then hid p ⟨i, e⟩ else .of i false (c i) ⟨(hc i).1, fun e => nope e⟩
    have h1 : ∀ i (e : H i = true), h i = hid p ⟨i, e⟩ := fun i e => dif_pos e
    have h2 : ∀ i, H i = false → (h i).free = false ∧ ∀ w, R w → w i = look p i → (h i).set w := by
      intro i e
      have : h i = .of i false (c i) ⟨(hc i).1, fun e => nope e⟩ :=
        dif_neg (by rw [e]; exact fun e => nope e)
      rw [this]
      exact ⟨rfl, fun w r e' => T.plain i e _ _ (hc i).1 r (e'.trans (hc i).2.symm)⟩
    have sub : ∀ i w, (h i).set w → R w := fun i w a => ((h i).inside a).1
    have sw : ∀ i, ∃ w, (h i).set w ∧ w i = look p i := by
      intro i
      cases e : H i with
      | true => rw [h1 i e]; exact o (.inl i) (.inr ⟨i, e⟩)
      | false => exact ⟨c i, (h2 i e).2 _ (hc i).1 (hc i).2, (hc i).2⟩
    have m : ∀ i j, Meet (h i) (h j) := by
      intro i j
      cases e : H i with
      | true =>
        cases e' : H j with
        | true => rw [h1 i e, h1 j e']; exact o (.inr ⟨i, e⟩) (.inr ⟨j, e'⟩)
        | false =>
          obtain ⟨w, a, b⟩ : Shows j (look p j) (hid p ⟨i, e⟩) := o (.inl j) (.inr ⟨i, e⟩)
          rw [← h1 i e] at a
          exact ⟨w, a, (h2 j e').2 w (sub _ _ a) b, fun _ f => by rw [(h2 j e').1] at f; exact nope f⟩
      | false =>
        have no : ∀ {C : Prop}, (h i).free = true → C := fun f => by
          rw [(h2 i e).1] at f; exact nope f
        cases e' : H j with
        | true =>
          obtain ⟨w, a, b⟩ : Shows i (look p i) (hid p ⟨j, e'⟩) := o (.inl i) (.inr ⟨j, e'⟩)
          rw [← h1 j e'] at a
          exact ⟨w, (h2 i e).2 w (sub _ _ a) b, a, fun f _ => no f⟩
        | false =>
          obtain ⟨w, r, a, b⟩ := o (.inl i) (.inl j)
          exact ⟨w, (h2 i e).2 w r a, (h2 j e').2 w r b, fun f _ => no f⟩
    obtain ⟨w, g⟩ := good_of_pairs (s := id) (h := h) T.corner T.free T.some l T.all m
    have g' : Good (s := id) h (look p) := by
      refine good_turns T.corner l g fun i ne => ⟨?_, T.all i⟩
      cases f : (h i).free with
      | true => rfl
      | false =>
        obtain ⟨w', a, b⟩ := sw i
        exact absurd (b.symm.trans ((h i).value f (g.mem i) a)) ne
    refine ⟨g'.ok, fun k => ?_, fun k k' ne f f' => ?_⟩
    · have := g'.mem k.1
      rwa [h1 k.1 k.2] at this
    · exact g'.pair k.1 k'.1 ne (by rw [h1 k.1 k.2]; exact f) (by rw [h1 k'.1 k'.2]; exact f')
  · intro g k l
    cases k with
    | inl i =>
      cases l with
      | inl j => exact ⟨look p, g.ok, rfl, rfl⟩
      | inr j => exact ⟨look p, g.mem j, rfl⟩
    | inr i =>
      cases l with
      | inl j => exact ⟨look p, g.mem i, rfl⟩
      | inr j =>
        refine ⟨look p, g.mem i, g.mem j, fun fi fj => ?_⟩
        by_cases ij : i.1 = j.1
        · rw [ij, flip_flip]; exact g.ok
        · exact g.pair i j ij fi fj

end Poses

/-! ### Moves of single parts -/

open Classical in
/-- Move the hidden part `i` to the region of the shown setting. -/
noncomputable def shut {R : (ι → Bool) → Prop} {H : ι → Bool} (i : {i // H i = true})
    (p : Pose R H) : Pose R H :=
  if r : R (look p) then
    pose (look p) fun j => if j = i then .of j.1 false (look p) ⟨r, fun e => nope e⟩ else hid p j
  else p

/-- Change switch `i` and nothing else. -/
def turnOver {R : (ι → Bool) → Prop} {H : ι → Bool} (i : ι) (p : Pose R H) : Pose R H :=
  pose (flip (look p) i) (hid p)

section Moves

variable {R : (ι → Bool) → Prop} {H : ι → Bool} {l : List ι} {v w : ι → Bool} {p q : Pose R H}

theorem pose_ext (h : look p = look q) (k : ∀ i, hid p i = hid q i) : p = q := by
  funext x
  cases x with
  | inl i => exact congrFun h i
  | inr i => exact k i

theorem flip_ne (v : ι → Bool) (i : ι) : flip v i ≠ v := fun e => by
  have := congrFun e i
  rw [flip_same] at this
  cases h : v i <;> rw [h] at this <;> exact absurd this (by decide)

theorem turn_switch {i : ι} :
    (machine R H).Turn (.inl i) p q ↔ look q = flip (look p) i ∧ hid q = hid p := by
  constructor
  · intro ⟨a, b⟩
    refine ⟨funext fun j => ?_, funext fun j => b (.inr j) (by simp)⟩
    by_cases h : j = i
    · subst h
      rw [flip_same]
      have a : look q j ≠ look p j := a
      revert a
      cases look q j <;> cases look p j <;> simp
    · rw [flip_other _ h]
      exact b (.inl j) fun e => h (Sum.inl.inj e)
  · intro ⟨a, b⟩
    refine ⟨?_, fun k ne => ?_⟩
    · show look q i ≠ look p i
      rw [a, flip_same]
      cases look p i <;> simp
    · cases k with
      | inl j =>
        have := congrFun a j
        rw [flip_other _ fun e => ne (congrArg _ e)] at this
        exact this
      | inr j => exact congrFun b j

theorem turn_hidden {i : {i // H i = true}} : (machine R H).Turn (.inr i) p q ↔
    Beside (hid p i) (hid q i) ∧ look q = look p ∧ ∀ j, j ≠ i → hid q j = hid p j := by
  constructor
  · intro ⟨a, b⟩
    exact ⟨a, funext fun j => b (.inl j) (by simp), fun j ne => b (.inr j) fun e => ne (Sum.inr.inj e)⟩
  · intro ⟨a, b, c⟩
    refine ⟨a, fun k ne => ?_⟩
    cases k with
    | inl j => exact congrFun b j
    | inr j => exact c j fun e => ne (congrArg _ e)

theorem turnOver_turn (i : ι) (p : Pose R H) : (machine R H).Turn (.inl i) p (turnOver i p) :=
  turn_switch.2 ⟨rfl, rfl⟩

theorem turnOver_eq {i : ι} (m : (machine R H).Turn (.inl i) p q) : q = turnOver i p :=
  let ⟨a, b⟩ := turn_switch.1 m
  pose_ext a fun j => congrFun b j

variable {i j : {i // H i = true}}

theorem Good.room (g : Good (hid p) (look p)) (i : ι) : Inside R i false (look p) :=
  ⟨g.ok, fun e => nope e⟩

theorem shut_look (i : {i // H i = true}) (p : Pose R H) : look (shut i p) = look p := by
  by_cases r : R (look p)
  · rw [shut, dif_pos r]; rfl
  · rw [shut, dif_neg r]

theorem shut_same (g : Good (hid p) (look p)) :
    hid (shut i p) i = .of i.1 false (look p) (g.room i.1) := by
  rw [shut, dif_pos g.ok]
  exact if_pos rfl

theorem shut_other (ne : j ≠ i) (p : Pose R H) : hid (shut i p) j = hid p j := by
  by_cases r : R (look p)
  · rw [shut, dif_pos r]
    exact if_neg ne
  · rw [shut, dif_neg r]

theorem shut_fix (g : Good (hid p) (look p)) (f : (hid p i).free = false) : shut i p = p := by
  refine pose_ext (shut_look i p) fun j => ?_
  by_cases h : j = i
  · subst h
    rw [shut_same g]
    exact Place.same f.symm (Place.of_set (g.room _)) (g.mem j)
  · exact shut_other h p

theorem shut_turn (g : Good (hid p) (look p)) (f : (hid p i).free = true) :
    (machine R H).Turn (.inr i) p (shut i p) := by
  refine turn_hidden.2 ⟨?_, shut_look i p, fun j ne => shut_other ne p⟩
  rw [shut_same g]
  refine ⟨?_, look p, g.mem i, Place.of_set (g.room _)⟩
  rw [f]
  exact fun e : true = false => nope e.symm

theorem shut_free (g : Good (hid p) (look p)) : (hid (shut i p) i).free = false := by
  rw [shut_same g]; rfl

theorem shut_key (g : Good (hid p) (look p)) (f : (hid (shut i p) j).free = true) :
    hid (shut i p) j = hid p j := by
  by_cases h : j = i
  · subst h; rw [shut_free g] at f; exact nope f
  · exact shut_other h p

theorem shut_good (g : Good (hid p) (look p)) : Good (hid (shut i p)) (look (shut i p)) := by
  rw [shut_look]
  refine ⟨g.ok, fun j => ?_, fun j k jk fj fk => ?_⟩
  · by_cases h : j = i
    · subst h; rw [shut_same g]; exact Place.of_set (g.room _)
    · rw [shut_other h]; exact g.mem j
  · rw [shut_key g fj] at fj
    rw [shut_key g fk] at fk
    exact g.pair j k jk fj fk

/-! ### The poses over one setting -/

/-- The pose over `v` in which exactly the hidden parts of the switches in `F` are at walls. -/
def frame (H F : ι → Bool) (v : ι → Bool) (h : ∀ j, Inside R j (F j) v) : Pose R H :=
  pose v fun j => .of j.1 (F j.1) v (h j.1)

theorem frame_good {F : ι → Bool} (r : R v) (h : ∀ j, Inside R j (F j) v)
    (c : ∀ i j, i ≠ j → F i = true → F j = true → R (flip (flip v i) j)) :
    Good (hid (frame H F v h)) (look (frame H F v h)) :=
  ⟨r, fun j => Place.of_set (h j.1), fun i j => c i.1 j.1⟩

/-- The legal poses over `v` in which the hidden parts of the switches in `F` are at walls, no other
ones than those in `A` are at walls, and all others of a list `l` are at regions. -/
structure Fan (F : ι → Bool) (A : ι → Prop) (v : ι → Bool) (l : List {i // H i = true})
    (p : Pose R H) : Prop where
  good : Good (hid p) (look p)
  over : look p = v
  walls : ∀ j, F j.1 = true → (hid p j).free = true
  only : ∀ j, (hid p j).free = true → A j.1
  rest : ∀ j, j ∈ l → (hid p j).free = F j.1

/-- Each of these sets is connected and has no loops. The hidden parts can be moved to their regions
one after the other. -/
theorem fan_simple {F : ι → Bool} {A : ι → Prop} (r : R v) (h : ∀ j, Inside R j (F j) v)
    (c : ∀ i j, i ≠ j → F i = true → F j = true → R (flip (flip v i) j)) (fa : ∀ i, F i = true → A i) :
    ∀ (rest l : List {i // H i = true}), (∀ i, i ∈ rest ∨ i ∈ l) →
      Simple (machine R H).table (Fan F A v l)
  | [], l, all => by
    have all : ∀ i, i ∈ l := fun i => (all i).resolve_left (List.not_mem_nil i)
    refine .point (t := frame H F v h) ⟨frame_good r h c, rfl, fun _ f => f, fun j f => fa j.1 f,
      fun _ _ => rfl⟩ ?_
    intro p ⟨g, e, _, _, a⟩
    subst e
    exact pose_ext rfl fun i => Place.same (a i (all i)) (g.mem i) (Place.of_set (h i.1))
  | i :: rest, l, all => by
    have ih := fan_simple r h c fa rest (i :: l) fun j => by
      rcases all j with m | m
      · rcases List.mem_cons.1 m with e | m
        · exact .inr (by rw [e]; exact List.mem_cons_self _ _)
        · exact .inl m
      · exact .inr (List.mem_cons_of_mem _ m)
    cases fi : F i.1 with
    | true =>
      refine ih.congr fun p => ⟨fun ⟨a, b, d, o, e⟩ => ⟨a, b, d, o, fun j m => e j (List.mem_cons_of_mem _ m)⟩,
        fun ⟨a, b, d, o, e⟩ => ⟨a, b, d, o, fun j m => ?_⟩⟩
      rcases List.mem_cons.1 m with e' | m
      · rw [e', fi]; exact d i fi
      · exact e j m
    | false =>
      refine ih.push (fun p ⟨a, b, d, o, e⟩ => ⟨a, b, d, o, fun j m => e j (List.mem_cons_of_mem _ m)⟩)
        (shut i) (fun p ⟨g, b, d, o, e⟩ => ?_) (fun p ⟨g, _, _, _, _⟩ => ?_)
        fun p q ⟨g, b, _, _, _⟩ ⟨g', b', _, _, _⟩ m => ?_
      · have ne : ∀ j, F j.1 = true → j ≠ i := fun j f e => by
          rw [e, fi] at f; exact nope f
        refine ⟨shut_good g, (shut_look i p).trans b, fun j f => ?_, fun j f => ?_, fun j m => ?_⟩
        · rw [shut_other (ne j f)]; exact d j f
        · rw [shut_key g f] at f; exact o j f
        · by_cases ji : j = i
          · rw [ji, shut_free g, fi]
          · rw [shut_other ji]
            exact e j ((List.mem_cons.1 m).resolve_left ji)
      · cases f : (hid p i).free with
        | true => exact .inr ⟨_, shut_turn g f⟩
        | false => exact .inl (shut_fix g f)
      · obtain ⟨k, m⟩ := m
        cases k with
        | inl j =>
          have := (turn_switch.1 m).1
          rw [b, b'] at this
          exact absurd this.symm (flip_ne v j)
        | inr j =>
          have t := turn_hidden.1 m
          have both : hid (shut i q) i = hid (shut i p) i := by
            refine Place.same (v := look p) (by rw [shut_free g, shut_free g']) ?_ ?_
            · rw [shut_same g', ← t.2.1]; exact Place.of_set _
            · rw [shut_same g]; exact Place.of_set _
          by_cases ji : j = i
          · subst ji
            left
            constructor
            · refine pose_ext (by rw [shut_look, shut_look, t.2.1]) fun k => ?_
              by_cases kj : k = j
              · rw [kj]; exact both.symm
              · rw [shut_other kj, shut_other kj, t.2.2 k kj]
            · cases f : (hid p j).free with
              | false => exact .inl (shut_fix g f)
              | true =>
                refine .inr (shut_fix g' ?_)
                have := t.1.1
                rw [f] at this
                cases f' : (hid q j).free with
                | false => rfl
                | true => exact absurd f'.symm this
          · have same : hid q i = hid p i := t.2.2 i fun e => ji e.symm
            right
            cases f : (hid p i).free with
            | false => exact .inl ⟨shut_fix g f, shut_fix g' (by rw [same]; exact f)⟩
            | true =>
              refine .inr ⟨.inr j, .inr i, fun e => ji (Sum.inr.inj e), m,
                shut_turn g' (by rw [same]; exact f), shut_turn g f, turn_hidden.2 ⟨?_, ?_, ?_⟩⟩
              · rw [shut_other ji, shut_other ji]; exact t.1
              · rw [shut_look, shut_look]; exact t.2.1
              · intro k kj
                by_cases ki : k = i
                · rw [ki]; exact both
                · rw [shut_other ki, shut_other ki, t.2.2 k kj]

end Moves

/-! ### The machine plays the rule -/

section Main

variable {R : (ι → Bool) → Prop} {H : ι → Bool} {l : List ι} {v w : ι → Bool} {i j : ι}
  {p q : Pose R H}

/-- Only switch `i`. -/
def only (i : ι) : ι → Bool := fun j => j == i

theorem only_eq (e : only i j = true) : j = i := by simpa [only] using e

theorem only_self (i : ι) : only i i = true := by simp [only]

theorem either {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact .inr h
  · exact .inl rfl

omit [DecidableEq ι] in
/-- Finitely many switches have finitely many hidden parts. -/
theorem hidden_list (H : ι → Bool) (all : ∀ i, i ∈ l) : ∃ L : List {i // H i = true}, ∀ i, i ∈ L :=
  ⟨l.filterMap fun i => if h : H i = true then some ⟨i, h⟩ else none, fun i =>
    List.mem_filterMap.2 ⟨i.1, all i.1, dif_pos i.2⟩⟩

/-- The list of local conditions for a stand-in holds. -/
theorem tight (T : Tame R H l) : Tight (machine R H).table (rule R) look where
  fit o := ((legal T).1 o).ok
  move _ _ m := by
    obtain ⟨k, m⟩ := m
    cases k with
    | inl i => exact .inr ⟨i, (turn_switch.1 m).1⟩
    | inr i => exact .inl (turn_hidden.1 m).2.1
  down _ _ _ _ s := by
    obtain ⟨a, b, ne, m1, m2, m3, m4⟩ := s
    cases a with
    | inr i => exact .inl ⟨(turn_hidden.1 m1).2.1, (turn_hidden.1 m4).2.1.symm⟩
    | inl i =>
      cases b with
      | inr j => exact .inr (.inl ⟨(turn_hidden.1 m2).2.1, (turn_hidden.1 m3).2.1⟩)
      | inl j =>
        exact .inr (.inr ⟨i, j, fun e => ne (congrArg _ e), (turn_switch.1 m1).1, (turn_switch.1 m2).1,
          (turn_switch.1 m3).1, (turn_switch.1 m4).1⟩)
  fiber v r := by
    obtain ⟨L, all⟩ := hidden_list H T.all
    have := fan_simple (H := H) (F := fun _ => false) (A := fun _ => True) r
      (fun _ => ⟨r, fun e => nope e⟩) (fun _ _ _ e => nope e) (fun _ _ => trivial) L []
      fun i => .inl (all i)
    exact this.congr fun p => ⟨fun h => ⟨(legal T).2 h.good, h.over⟩, fun h =>
      ⟨(legal T).1 h.1, h.2, fun _ e => nope e, fun _ _ => trivial,
        fun j m => absurd m (List.not_mem_nil j)⟩⟩
  edge := by
    rintro v _ r r' ⟨i, rfl⟩
    have r' : R (flip v i) := r'
    have hF : ∀ j, Inside R j (only i j) v := fun j => ⟨r, fun e => by rw [only_eq e]; exact r'⟩
    have g := frame_good (H := H) r hF fun a b ne e e' => absurd ((only_eq e).trans (only_eq e').symm) ne
    have t : Ready (hid (frame H (only i) v hF)) v i := by
      refine ⟨r', fun k e => ?_, fun k ne f => absurd (only_eq f) ne⟩
      show only i k.1 = true
      rw [e]; exact only_self i
    exact ⟨_, turnOver i (frame H (only i) v hF), ⟨(legal T).2 g, rfl⟩,
      ⟨(legal T).2 (g.turn T.corner t), rfl⟩, ⟨_, turnOver_turn i _⟩⟩
  ladder := by
    rintro v _ x x' z z' ⟨i, rfl⟩ c d
    have cut : ∀ {x x'}, Cross (machine R H).table look v (flip v i) x x' →
        x' = turnOver i x ∧ Ready (hid x) v i := by
      intro x x' c
      obtain ⟨k, m⟩ := c.step
      have ex := c.start.2
      have ex' := c.stop.2
      cases k with
      | inr j =>
        rw [(turn_hidden.1 m).2.1, ex] at ex'
        exact absurd ex'.symm (flip_ne v i)
      | inl j =>
        have t := turn_switch.1 m
        have tl := t.1
        rw [ex', ex] at tl
        have ij := flip_inj tl
        subst ij
        have g := (legal T).1 c.start.1
        have g' := (legal T).1 c.stop.1
        rw [ex] at g
        rw [t.2, ex'] at g'
        exact ⟨turnOver_eq m, g.ready g'⟩
    obtain ⟨rfl, tx⟩ := cut c
    obtain ⟨rfl, tz⟩ := cut d
    have r : R v := c.start.2 ▸ ((legal T).1 c.start.1).ok
    have r' := tx.ok
    have hF : ∀ j, Inside R j (only i j) v := fun j => ⟨r, fun e => by rw [only_eq e]; exact r'⟩
    obtain ⟨L, all⟩ := hidden_list H T.all
    have S := fan_simple (H := H) (A := fun j => j = i ∨ R (flip (flip v i) j)) r hF
      (fun a b ne e e' => absurd ((only_eq e).trans (only_eq e').symm) ne) (fun j e => .inl (only_eq e))
      L [] fun i => .inl (all i)
    have inF : ∀ {x : Pose R H}, (machine R H).table.ok x → look x = v → Ready (hid x) v i →
        Fan (only i) (fun j => j = i ∨ R (flip (flip v i) j)) v [] x := fun o e t =>
      ⟨(legal T).1 o, e, fun j m => t.own j (only_eq m),
        fun j f => (Classical.em (j.1 = i)).imp id fun ne => t.cross j ne f,
        fun j m => absurd m (List.not_mem_nil j)⟩
    obtain ⟨a, w⟩ := S.joined (inF c.start.1 c.start.2 tx) (inF d.start.1 d.start.2 tz)
    refine ladder_of_walk (turnOver i) (fun x h => ?_) (fun x z h h' m => ?_) w
    · have t : Ready (hid x) (look x) i := by
        rw [h.over]
        exact ⟨r', fun k e => h.walls k (by rw [e]; exact only_self i),
          fun k ne f => (h.only k f).resolve_left ne⟩
      exact ⟨⟨(legal T).2 h.good, h.over⟩, ⟨(legal T).2 (h.good.turn T.corner t), by
        show flip (look x) i = _; rw [h.over]⟩, ⟨_, turnOver_turn i x⟩⟩
    · obtain ⟨k, m⟩ := m
      cases k with
      | inl j =>
        have := (turn_switch.1 m).1
        rw [h.over, h'.over] at this
        exact absurd this.symm (flip_ne v j)
      | inr j =>
        have t := turn_hidden.1 m
        refine ⟨.inl i, .inr j, by simp, turnOver_turn i x, turn_hidden.2 ⟨t.1, ?_, t.2.2⟩, m,
          turnOver_turn i z⟩
        show flip (look z) i = flip (look x) i
        rw [t.2.1]
  up := by
    rintro v y z u r ry rz ru ⟨i, j, ne, rfl, rfl, rfl, _⟩
    have r : R v := r
    have ry : R (flip v i) := ry
    have ru : R (flip v j) := ru
    have rz : R (flip (flip v i) j) := rz
    have rz' : R (flip (flip v j) i) := by rw [flip_comm]; exact rz
    let F : ι → Bool := fun k => only i k || only j k
    have hF : ∀ k, Inside R k (F k) v := fun k => ⟨r, fun e => by
      rcases either e with e | e
      · rw [only_eq e]; exact ry
      · rw [only_eq e]; exact ru⟩
    have g := frame_good (H := H) (F := F) r hF fun a b ne' e e' => by
      rcases either e with e | e <;> rcases either e' with e' | e' <;> rw [only_eq e, only_eq e']
      · exact absurd ((only_eq e).trans (only_eq e').symm) ne'
      · exact rz
      · exact rz'
      · exact absurd ((only_eq e).trans (only_eq e').symm) ne'
    have fi : ∀ k : {i // H i = true}, k.1 = i → (hid (frame H F v hF) k).free = true := by
      intro k e
      show (only i k.1 || only j k.1) = true
      simp [only, e]
    have fj : ∀ k : {i // H i = true}, k.1 = j → (hid (frame H F v hF) k).free = true := by
      intro k e
      show (only i k.1 || only j k.1) = true
      simp [only, e]
    have ti : Ready (hid (frame H F v hF)) v i := by
      refine ⟨ry, fi, fun k ne' f => ?_⟩
      rcases either f with e | e
      · exact absurd (only_eq e) ne'
      · rw [only_eq e]; exact rz
    have tj : Ready (hid (frame H F v hF)) v j := by
      refine ⟨ru, fj, fun k ne' f => ?_⟩
      rcases either f with e | e
      · rw [only_eq e]; exact rz'
      · exact absurd (only_eq e) ne'
    have tij : Ready (hid (frame H F v hF)) (flip v i) j := by
      refine ⟨rz, fj, fun k ne' f => ?_⟩
      rcases either f with e | e
      · rw [only_eq e, flip_comm _ j i, flip_flip]; exact ru
      · exact absurd (only_eq e) ne'
    generalize hx : frame H F v hF = x at g ti tj tij
    have lx : look x = v := by rw [← hx]; rfl
    have gi := g.turn T.corner (lx ▸ ti)
    have gj := g.turn T.corner (lx ▸ tj)
    have gij := gi.turn T.corner (i := j) (by rw [lx]; exact tij)
    refine ⟨x, turnOver i x, turnOver j (turnOver i x), turnOver j x, ⟨(legal T).2 g, lx⟩,
      ⟨(legal T).2 gi, ?_⟩, ⟨(legal T).2 gij, ?_⟩, ⟨(legal T).2 gj, ?_⟩, .inl i, .inl j, ?_,
      turnOver_turn i _, turnOver_turn j _, turnOver_turn j _, ?_⟩
    · show flip (look x) i = _; rw [lx]
    · show flip (flip (look x) i) j = _; rw [lx]
    · show flip (look x) j = _; rw [lx]
    · exact fun e => ne (Sum.inl.inj e)
    · exact turn_switch.2 ⟨flip_comm _ i j, rfl⟩

end Main

/-! ### Walls, regions and pieces -/

/-- The walls of switch `i`. -/
def Wall (R : (ι → Bool) → Prop) (i : ι) : Type := {p : Place R i // p.free = true}

/-- Two allowed settings are joined by a walk. -/
def Joined (R : (ι → Bool) → Prop) (v w : ι → Bool) : Prop := ∃ a, Walk (rule R) v a w

/-- The pieces of the complex, each given by the set of its settings. -/
def Piece (R : (ι → Bool) → Prop) : Type :=
  {s : (ι → Bool) → Prop // ∃ v, R v ∧ s = Joined R v}

section Count

variable {R : (ι → Bool) → Prop} {i j k : ι} {v w x y : ι → Bool} {f : Bool} {a b c u l : List ι}

theorem joined_iff : Joined R v w ↔ ∃ l, Path R v l ∧ flips v l = w := by
  constructor
  · intro ⟨a, h⟩
    induction h with
    | stop ok => exact ⟨[], ok, rfl⟩
    | @move x y z a ok m _ ih =>
      obtain ⟨i, rfl⟩ := m
      obtain ⟨l, p, e⟩ := ih
      refine ⟨l ++ [i], Path.append (b := [i]) ⟨p.start, ok⟩ p, ?_⟩
      rw [flips_append]; exact e
  · intro ⟨l, p, e⟩
    exact ⟨_, e ▸ trail_walk p⟩

theorem Joined.refl (h : R v) : Joined R v v := ⟨[], .stop h⟩

theorem Joined.symm (h : Joined R v w) : Joined R w v :=
  let ⟨_, h⟩ := h
  let ⟨b, k, _⟩ := h.reverse
  ⟨b, k⟩

theorem Joined.trans (h : Joined R u' v) (k : Joined R v w) : Joined R u' w :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  ⟨_, h.append k⟩

theorem Joined.last (h : Joined R v w) : R w := let ⟨_, h⟩ := h; h.last

/-- Places lie in one piece. -/
theorem Place.joined (p : Place R i) (h : p.set v) (k : p.set w) : Joined R v w := by
  obtain ⟨f, s, x, _, rfl⟩ := p
  obtain ⟨l, p, _, e⟩ := Reach.trans (Reach.symm h) k
  exact joined_iff.2 ⟨l, p.mono fun _ h => h.1, e⟩

theorem Place.reach (p : Place R i) (h : p.set v) (k : Reach R i p.free v w) : p.set w := by
  obtain ⟨f, s, x, _, rfl⟩ := p
  exact Reach.trans h k

/-- A walk along a wall stays in one region, up to the change of switch `i` itself. -/
theorem wall_side (h : Reach R i true v w) :
    (w i = v i ∧ Reach R i false v w) ∨ (w i ≠ v i ∧ Reach R i false v (flip w i)) := by
  obtain ⟨l, p, n, rfl⟩ := h
  clear n
  induction l with
  | nil => exact .inl ⟨rfl, .refl ⟨p.1, fun e => nope e⟩⟩
  | cons j l ih =>
    have ih := ih p.2
    have q := p.1
    rw [flips_cons]
    generalize flips v l = z at *
    by_cases ji : j = i
    · subst ji
      rw [flip_same, flip_flip]
      rcases ih with ⟨e, h⟩ | ⟨e, h⟩
      · exact .inr ⟨by rw [e]; cases v j <;> simp, h⟩
      · refine .inl ⟨?_, h⟩
        revert e
        cases z j <;> cases v j <;> simp
    · rw [flip_other _ (Ne.symm ji)]
      rcases ih with ⟨e, h⟩ | ⟨e, h⟩
      · exact .inl ⟨e, h.trans (.one h.last ⟨q.1, fun e => nope e⟩ fun _ => ji)⟩
      · refine .inr ⟨e, ?_⟩
        rw [flip_comm]
        refine h.trans (.one h.last ⟨?_, fun e => nope e⟩ fun _ => ji)
        rw [flip_comm]; exact q.2 rfl

/-- If switch `i` can be changed last although a region of `i` was entered before, it can be changed
all along the way in the region. -/
theorem through (P : Place R i) (fp : P.free = false) {o : ι → Bool} : ∀ {w c : List ι},
    Path P.set (flips o u) w → Alike R o (w ++ u) (i :: c) → Path R o (i :: c) →
    Reach R i true (flips o u) (flips o (w ++ u)) := by
  intro w
  induction w with
  | nil =>
    intro c p h q
    refine .refl ⟨((P.inside p).1), fun _ => ?_⟩
    have := h.ends
    simp only [List.nil_append] at this
    rw [this, flips_cons, flip_flip]
    exact q.2.stop
  | cons k w ih =>
    intro c p h q
    have ki : k ≠ i := by
      intro e
      subst e
      have := P.value fp p.2.stop p.1
      rw [flip_same] at this
      cases e : flips (flips o u) w k <;> rw [e] at this <;> exact absurd this (by decide)
    have top : R (flip (flips o (k :: (w ++ u))) i) := by
      rw [show flips o (k :: (w ++ u)) = flips o (i :: c) from h.ends, flips_cons, flip_flip]
      exact q.2.stop
    have here : R (flips o (k :: (w ++ u))) := by
      rw [show flips o (k :: (w ++ u)) = flips o (i :: c) from h.ends]; exact q.1
    cases h with
    | cons => exact absurd rfl ki
    | @swap _ _ _ _ d _ h1 h2 pd x y =>
      have := ih p.2 h1 (pd.cons y)
      exact this.trans (.one this.last ⟨here, fun _ => top⟩ fun e => nope e.symm)

/-- A setting in the piece, always the same one. -/
noncomputable def Piece.root (C : Piece R) : ι → Bool := Classical.choose C.2

theorem Piece.root_ok (C : Piece R) : R C.root := (Classical.choose_spec C.2).1

theorem Piece.same {C D : Piece R} (h : Joined R C.root D.root) : C = D := by
  apply Subtype.ext
  rw [(Classical.choose_spec C.2).2, (Classical.choose_spec D.2).2]
  exact funext fun w => propext ⟨fun k => h.symm.trans k, fun k => h.trans k⟩

theorem Piece.exists (h : R v) : ∃ C : Piece R, Joined R C.root v := by
  let C : Piece R := ⟨Joined R v, v, h, rfl⟩
  refine ⟨C, ?_⟩
  have e : Joined R v = Joined R C.root := (Classical.choose_spec C.2).2
  rw [← e]
  exact .refl h

/-- Seen from the root of its piece, the region `Q` lies behind the wall `W`. -/
def Behind (W : Wall R i) (Q : Place R i) : Prop :=
  Q.free = false ∧ ∃ (C : Piece R) (u : List ι), Path R C.root u ∧ Short R C.root u ∧
    W.1.set (flips C.root u) ∧
    (∀ l, Path R C.root l → W.1.set (flips C.root l) → u.length ≤ l.length) ∧
    Q.set (flip (flips C.root u) i)

theorem Wall.inside (W : Wall R i) (h : W.1.set v) : Inside R i true v := by
  have := W.1.inside h
  rwa [W.2] at this

theorem Wall.turn (W : Wall R i) (h : W.1.set v) : W.1.set (flip v i) := by
  refine W.1.move h ⟨(W.inside h).2 rfl, fun _ => ?_⟩ fun e => ?_
  · rw [flip_flip]; exact (W.inside h).1
  · rw [W.2] at e; exact nope e.symm

theorem behind_exists (hR : ¬ Corner R) (W : Wall R i) : ∃ Q : Place R i, Behind W Q := by
  obtain ⟨v, hv⟩ : ∃ v, W.1.set v := by
    obtain ⟨⟨f, s, v, h, rfl⟩, _⟩ := W
    exact ⟨v, Reach.refl h⟩
  obtain ⟨C, hC⟩ := Piece.exists (W.inside hv).1
  obtain ⟨l, p, e⟩ := joined_iff.1 hC
  obtain ⟨u, pu, su, hu, least, _⟩ := gate hR (W.1.block hR) ⟨l, p, by rw [e]; exact hv⟩
  have h : Inside R i false (flip (flips C.root u) i) := ⟨(W.inside hu).2 rfl, fun e => nope e⟩
  exact ⟨.of i false _ h, rfl, C, u, pu, su, hu, least, Place.of_set h⟩

theorem behind_short {W : Wall R i} {C : Piece R} (pu : Path R C.root u)
    (su : Short R C.root u) (hu : W.1.set (flips C.root u))
    (least : ∀ l, Path R C.root l → W.1.set (flips C.root l) → u.length ≤ l.length) :
    Path R C.root (i :: u) ∧ Short R C.root (i :: u) := by
  refine ⟨pu.cons ((W.inside hu).2 rfl), su, fun ⟨c, h⟩ => ?_⟩
  have e : flips C.root c = flip (flips C.root u) i := by rw [h.ends, flips_cons, flip_flip]
  have := least c (h.path pu).2 (by rw [e]; exact W.turn hu)
  have := h.length
  simp at this
  omega

/-- A region behind a wall does not contain a root. -/
theorem behind_root (hR : ¬ Corner R) (free : LoopFree (rule R)) {W : Wall R i} {Q : Place R i}
    (h : Behind W Q) (D : Piece R) : ¬ Q.set D.root := by
  obtain ⟨fq, C, u, pu, su, hu, least, hq⟩ := h
  intro hD
  have p := (behind_short pu su hu least)
  have : D = C := Piece.same ((Q.joined hD hq).trans (joined_iff.2 ⟨_, p.1, rfl⟩).symm)
  subst this
  have all := (Q.block hR).convex hR free hD p.1 p.2 hq
  have := Q.value fq all.2.stop hq
  rw [flip_same] at this
  cases e : flips D.root u i <;> rw [e] at this <;> exact absurd this (by decide)

/-- A region lies behind one wall only. -/
theorem behind_inj (hR : ¬ Corner R) (free : LoopFree (rule R)) {W W' : Wall R i} {Q : Place R i}
    (h : Behind W Q) (h' : Behind W' Q) : W = W' := by
  obtain ⟨fq, C, u, pu, su, hu, least, hq⟩ := h
  obtain ⟨_, C', u', pu', su', hu', least', hq'⟩ := h'
  have p := behind_short pu su hu least
  have p' := behind_short pu' su' hu' least'
  have : C = C' := Piece.same (((joined_iff.2 ⟨_, p.1, rfl⟩).trans (Q.joined hq hq')).trans
    (joined_iff.2 ⟨_, p'.1, rfl⟩).symm)
  subst this
  obtain ⟨g, pg, _, _, _, all⟩ := gate hR (Q.block hR) ⟨_, p.1, hq⟩
  have key : ∀ {W : Wall R i} {u}, Path R C.root (i :: u) → Short R C.root (i :: u) →
      W.1.set (flips C.root u) → Q.set (flip (flips C.root u) i) → W.1.set (flips C.root g) := by
    intro W u p s hu hq
    obtain ⟨w, qw, e, sw⟩ := all _ hq
    have pw : Path R C.root (w ++ g) := pg.append (qw.mono fun _ h => (Q.inside h).1)
    have t := through Q fq qw (short_unique hR free pw p sw s e) p
    have hw := W.turn hu
    rw [← e] at hw
    exact W.1.reach hw (by rw [W.2]; exact t.symm)
  exact Subtype.ext (Place.same (W.2.trans W'.2.symm) (key p.1 p.2 hu hq) (key p'.1 p'.2 hu' hq'))

/-- Behind a wall lies one region only. -/
theorem behind_fun (hR : ¬ Corner R) (free : LoopFree (rule R)) {W : Wall R i} {Q Q' : Place R i}
    (h : Behind W Q) (h' : Behind W Q') : Q = Q' := by
  obtain ⟨fq, C, u, pu, su, hu, least, hq⟩ := h
  obtain ⟨fq', C', u', pu', su', hu', least', hq'⟩ := h'
  have : C = C' := Piece.same (((joined_iff.2 ⟨_, pu, rfl⟩).trans (W.1.joined hu hu')).trans
    (joined_iff.2 ⟨_, pu', rfl⟩).symm)
  subst this
  obtain ⟨t, pt, _, ht, _, all⟩ := gate hR (W.1.block hR) ⟨_, pu, hu⟩
  have key : ∀ {u}, Path R C.root u → Short R C.root u → W.1.set (flips C.root u) →
      (∀ l, Path R C.root l → W.1.set (flips C.root l) → u.length ≤ l.length) →
      flips C.root u = flips C.root t := by
    intro u pu su hu least
    obtain ⟨w, qw, e, sw⟩ := all _ hu
    have pw : Path R C.root (w ++ t) := pt.append (qw.mono fun _ h => (W.1.inside h).1)
    have h1 := (short_unique hR free pw pu sw su e).length
    have h2 := least t pt ht
    cases w with
    | nil => exact e.symm
    | cons _ _ => simp at h1; omega
  rw [key pu su hu least] at hq
  rw [key pu' su' hu' least'] at hq'
  exact Place.same (fq.trans fq'.symm) hq hq'

/-- Every region contains a root or lies behind a wall. -/
theorem behind_all (hR : ¬ Corner R) {Q : Place R i} (fq : Q.free = false) :
    (∃ C : Piece R, Q.set C.root) ∨ ∃ W : Wall R i, Behind W Q := by
  obtain ⟨v, hv⟩ : ∃ v, Q.set v := by
    obtain ⟨f, s, v, h, rfl⟩ := Q
    exact ⟨v, Reach.refl h⟩
  obtain ⟨C, hC⟩ := Piece.exists (Q.inside hv).1
  by_cases root : Q.set C.root
  · exact .inl ⟨C, root⟩
  right
  obtain ⟨l, p, e⟩ := joined_iff.1 hC
  obtain ⟨u, pu, _, qu, least, _⟩ := gate hR (Q.block hR) ⟨l, p, by rw [e]; exact hv⟩
  cases u with
  | nil => exact absurd qu root
  | cons j u =>
    have rz := pu.2.stop
    have ji : j = i := by
      apply Classical.byContradiction
      intro ne
      have : Q.set (flip (flips C.root (j :: u)) j) := by
        refine Q.move qu ?_ fun _ => ne
        rw [fq, flips_cons, flip_flip]
        exact ⟨rz, fun e => nope e⟩
      rw [flips_cons, flip_flip] at this
      have := least u pu.2 this
      simp at this
      omega
    subst ji
    have ins : Inside R j true (flips C.root (j :: u)) :=
      ⟨pu.1, fun _ => by rw [flips_cons, flip_flip]; exact rz⟩
    let W : Wall R j := ⟨.of j true _ ins, rfl⟩
    have hz : W.1.set (flips C.root u) := by
      have := W.turn (Place.of_set ins)
      rwa [flips_cons, flip_flip] at this
    obtain ⟨t, pt, st, ht, leastt, _⟩ := gate hR (W.1.block hR) ⟨u, pu.2, hz⟩
    refine ⟨W, fq, C, t, pt, st, ht, leastt, ?_⟩
    have r : Reach R j true (flips C.root (j :: u)) (flips C.root t) := ht
    rcases wall_side r with ⟨_, r⟩ | ⟨_, r⟩
    · have := least t pt (Q.reach qu (by rw [fq]; exact r))
      have := leastt u pu.2 hz
      simp at *
      omega
    · exact Q.reach qu (by rw [fq]; exact r)

/-- **The places of one switch.** There are as many regions as walls and pieces together, so the places
are as many as twice the walls plus the pieces. -/
theorem places_count (hR : ¬ Corner R) (free : LoopFree (rule R)) (i : ι) (W : Listing (Wall R i))
    (C : Listing (Piece R)) :
    ∃ P : Listing (Place R i), P.all.length = 2 * W.all.length + C.all.length := by
  let far : Wall R i → Place R i := fun W => Classical.choose (behind_exists hR W)
  have far_spec : ∀ W, Behind W (far W) := fun W => Classical.choose_spec (behind_exists hR W)
  let base : Piece R → Place R i := fun C => .of i false C.root ⟨C.root_ok, fun e => nope e⟩
  have base_set : ∀ C, (base C).set C.root := fun C => Place.of_set _
  refine ⟨⟨W.all.map (fun W => W.1) ++ (W.all.map far ++ C.all.map base), ?_, ?_⟩, ?_⟩
  · refine nodup_append (nodup_map (fun _ _ => Subtype.ext) W.nodup) (nodup_append
      (nodup_map (fun a b e => ?_) W.nodup) (nodup_map (fun a b e => ?_) C.nodup) ?_) ?_
    · exact behind_inj hR free (far_spec a) (e ▸ far_spec b)
    · exact Piece.same ((base a).joined (base_set a) (e ▸ base_set b))
    · intro x h k
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 h
      obtain ⟨c, _, e⟩ := List.mem_map.1 k
      exact behind_root hR free (far_spec w) c (e ▸ base_set c)
    · intro x h k
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 h
      have fw := w.2
      rcases List.mem_append.1 k with k | k
      · obtain ⟨w', _, e⟩ := List.mem_map.1 k
        rw [← e, (far_spec w').1] at fw
        exact nope fw
      · obtain ⟨c, _, e⟩ := List.mem_map.1 k
        rw [← e] at fw
        exact nope fw
  · intro p
    cases f : p.free with
    | true => exact List.mem_append.2 (.inl (List.mem_map.2 ⟨⟨p, f⟩, W.complete _, rfl⟩))
    | false =>
      refine List.mem_append.2 (.inr (List.mem_append.2 ?_))
      rcases behind_all hR f with ⟨c, h⟩ | ⟨w, h⟩
      · exact .inr (List.mem_map.2 ⟨c, C.complete c, Place.same f.symm (base_set c) h⟩)
      · refine .inl (List.mem_map.2 ⟨w, W.complete w, ?_⟩)
        exact behind_fun hR free (far_spec w) h
  · simp only [List.length_append, List.length_map]
    omega

end Count

/-! ### Finite lists -/

section Finite

variable {R : (ι → Bool) → Prop} {i j k : ι} {v w x y : ι → Bool}

open Classical in
/-- A list that holds everything can be made to hold everything once. -/
theorem listing_of_list {α : Type} (l : List α) (all : ∀ a, a ∈ l) : Nonempty (Listing α) := by
  have : ∀ l : List α, ∃ m : List α, m.Nodup ∧ ∀ a, a ∈ l → a ∈ m := by
    intro l
    induction l with
    | nil => exact ⟨[], List.nodup_nil, fun _ h => h⟩
    | cons b l ih =>
      obtain ⟨m, n, h⟩ := ih
      by_cases e : b ∈ m
      · refine ⟨m, n, fun a k => ?_⟩
        rcases List.mem_cons.1 k with k | k
        · rw [k]; exact e
        · exact h a k
      · refine ⟨b :: m, List.nodup_cons.2 ⟨e, n⟩, fun a k => ?_⟩
        rcases List.mem_cons.1 k with k | k
        · rw [k]; exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (h a k)
  obtain ⟨m, n, h⟩ := this l
  exact ⟨⟨m, n, fun a => h a (all a)⟩⟩

open Classical in
/-- A part of a finite set is finite, and so is every image of it. -/
theorem listing_image {α β : Type} (l : List α) (all : ∀ a, a ∈ l) {p : α → Prop} (f : ∀ a, p a → β)
    (onto : ∀ b, ∃ a h, f a h = b) : Nonempty (Listing β) :=
  listing_of_list (l.filterMap fun a => if h : p a then some (f a h) else none) fun b =>
    let ⟨a, h, e⟩ := onto b
    List.mem_filterMap.2 ⟨a, all a, by rw [dif_pos h, e]⟩

/-- There are finitely many settings. -/
theorem settings_list (l : List ι) (all : ∀ i, i ∈ l) : ∃ L : List (ι → Bool), ∀ v, v ∈ L := by
  have : ∀ l : List ι, ∃ L : List (ι → Bool), ∀ v, (∀ i, v i = true → i ∈ l) → v ∈ L := by
    intro l
    induction l with
    | nil =>
      refine ⟨[fun _ => false], fun v h => List.mem_singleton.2 (funext fun i => ?_)⟩
      cases e : v i with
      | false => rfl
      | true => exact absurd (h i e) (List.not_mem_nil i)
    | cons i l ih =>
      obtain ⟨L, h⟩ := ih
      refine ⟨L ++ L.map fun v => flip v i, fun v k => List.mem_append.2 ?_⟩
      cases e : v i with
      | false =>
        refine .inl (h v fun j f => (List.mem_cons.1 (k j f)).resolve_left fun e' => ?_)
        rw [e', e] at f; exact nope f
      | true =>
        refine .inr (List.mem_map.2 ⟨flip v i, h _ fun j f => ?_, flip_flip v i⟩)
        by_cases ji : j = i
        · rw [ji, flip_same, e] at f; exact nope f
        · rw [flip_other _ ji] at f
          exact (List.mem_cons.1 (k j f)).resolve_left ji
  obtain ⟨L, h⟩ := this l
  exact ⟨L, fun v => h v fun i _ => all i⟩

theorem wall_listing (R : (ι → Bool) → Prop) (i : ι) (l : List ι) (all : ∀ i, i ∈ l) :
    Nonempty (Listing (Wall R i)) := by
  obtain ⟨L, h⟩ := settings_list l all
  refine listing_image L h (p := Inside R i true) (fun v h => ⟨.of i true v h, rfl⟩) fun W => ?_
  obtain ⟨⟨f, s, v, h, rfl⟩, e⟩ := W
  have e : f = true := e
  subst e
  exact ⟨v, h, rfl⟩

theorem piece_listing (R : (ι → Bool) → Prop) (l : List ι) (all : ∀ i, i ∈ l) :
    Nonempty (Listing (Piece R)) := by
  obtain ⟨L, h⟩ := settings_list l all
  refine listing_image L h (p := R) (fun v h => ⟨Joined R v, v, h, rfl⟩) fun C => ?_
  obtain ⟨s, v, h, rfl⟩ := C
  exact ⟨v, h, rfl⟩

/-! ### Switches with one wall -/

theorem Wall.reach (W : Wall R i) (h : W.1.set v) (k : W.1.set w) : Reach R i true v w := by
  obtain ⟨⟨f, s, x, _, rfl⟩, e⟩ := W
  have e : f = true := e
  subst e
  exact (Reach.symm h).trans k

/-- In a connected rule a switch with at most one wall tells its own region. -/
theorem plain_of_walls (joined : ∀ v w, R v → R w → Joined R v w) (one : ∀ W W' : Wall R i, W = W') :
    Plain R i := by
  have ins : ∀ {v}, R v → Inside R i false v := fun h => ⟨h, fun e => nope e⟩
  have key : ∀ (l : List ι) {v : ι → Bool}, Path R v l →
      (flips v l i = v i → Reach R i false v (flips v l)) ∧
      (flips v l i ≠ v i → ∃ x, Reach R i false v x ∧ ∃ W : Wall R i, W.1.set x) := by
    intro l v
    induction l with
    | nil => exact fun p => ⟨fun _ => .refl (ins p), fun h => absurd rfl h⟩
    | cons j l ih =>
      intro p
      obtain ⟨h1, h2⟩ := ih p.2
      have rz := p.2.stop
      have rw' := p.1
      rw [flips_cons]
      generalize flips v l = z at *
      by_cases ji : j = i
      · subst ji
        have iz : Inside R j true z := ⟨rz, fun _ => rw'⟩
        let W : Wall R j := ⟨.of j true z iz, rfl⟩
        have wz : W.1.set z := Place.of_set iz
        constructor
        · intro e
          have ne : z j ≠ v j := by
            rw [flip_same] at e
            revert e; cases z j <;> cases v j <;> simp
          obtain ⟨x, hx, W', wx⟩ := h2 ne
          rw [one W' W] at wx
          rcases wall_side (W.reach wx (W.turn wz)) with ⟨_, r⟩ | ⟨ne', _⟩
          · exact hx.trans r
          · exact absurd (e.trans hx.value.symm) ne'
        · intro e
          have e : z j = v j := by
            rw [flip_same] at e
            revert e; cases z j <;> cases v j <;> simp
          exact ⟨z, h1 e, W, wz⟩
      · rw [flip_other _ (Ne.symm ji)]
        exact ⟨fun e => (h1 e).trans (.one (ins rz) (ins rw') fun _ => ji), h2⟩
  intro v w hv hw e
  obtain ⟨l, p, rfl⟩ := joined_iff.1 (joined v w hv hw)
  exact (key l p).1 e

/-! ### Every wall has two sides -/

open Classical in
/-- Does the change from `x` to `y` cross the wall `W`? -/
noncomputable def crosses (W : Wall R i) (x y : ι → Bool) : Bool := decide (W.1.set x ∧ y = flip x i)

theorem crosses_iff {W : Wall R i} {x y : ι → Bool} : crosses W x y = true ↔ W.1.set x ∧ y = flip x i := by
  simp [crosses]

theorem crosses_congr {W : Wall R i} {x y x' y' : ι → Bool}
    (h : (W.1.set x ∧ y = flip x i) ↔ (W.1.set x' ∧ y' = flip x' i)) : crosses W x y = crosses W x' y' := by
  have := crosses_iff.trans (h.trans crosses_iff.symm)
  cases e : crosses W x y <;> cases e' : crosses W x' y' <;> simp_all

/-- Does a walk cross the wall `W` an odd number of times? -/
noncomputable def odd (W : Wall R i) : (ι → Bool) → List (ι → Bool) → Bool
  | _, [] => false
  | x, y :: a => xor (crosses W x y) (odd W y a)

theorem odd_append (W : Wall R i) {x y : ι → Bool} {a : List (ι → Bool)} (h : Walk (rule R) x a y)
    (b : List (ι → Bool)) : odd W x (a ++ b) = xor (odd W x a) (odd W y b) := by
  induction h with
  | stop _ => simp [odd]
  | @move x y z a _ _ _ ih =>
    show xor (crosses W x y) (odd W y (a ++ b)) = _
    rw [ih, ← Bool.xor_assoc]; rfl

/-- Opposite sides of a square cross the same wall. -/
theorem wall_across (W : Wall R i) (hx : R x) (hu : R (flip x j)) (hy : R (flip x k))
    (hz : R (flip (flip x k) j)) (jk : j ≠ k) :
    crosses W x (flip x k) = crosses W (flip x j) (flip (flip x j) k) := by
  refine crosses_congr ?_
  constructor
  · intro ⟨h, e⟩
    have e := flip_inj e
    subst e
    refine ⟨W.1.move h ⟨hu, fun _ => ?_⟩ fun _ => jk, rfl⟩
    rw [flip_comm]; exact hz
  · intro ⟨h, e⟩
    have e := flip_inj e
    subst e
    refine ⟨?_, rfl⟩
    have := W.1.move (j := j) h (by
      rw [flip_flip]; exact ⟨hx, fun _ => hy⟩) fun _ => jk
    rwa [flip_flip] at this

/-- Deforming a walk does not change whether it crosses a wall an odd number of times. -/
theorem odd_deform (W : Wall R i) {x : ι → Bool} {a b : List (ι → Bool)}
    (d : Deform (rule R) x a b) : R x → odd W x a = odd W x b := by
  induction d with
  | refl _ _ => exact fun _ => rfl
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons oy _ _ ih => exact fun _ => by simp only [odd, ih oy]
  | @back x y a oy m =>
    intro _
    obtain ⟨j, rfl⟩ := m
    have : crosses W x (flip x j) = crosses W (flip x j) x := by
      refine crosses_congr ?_
      constructor
      · intro ⟨h, e⟩
        rw [e, flip_flip]
        exact ⟨W.turn h, rfl⟩
      · intro ⟨h, e⟩
        have e' : flip (flip x j) j = flip (flip x j) i := by rw [flip_flip]; exact e
        have ij := flip_inj e'
        subst ij
        have := W.turn h
        rw [flip_flip] at this
        exact ⟨this, rfl⟩
    simp only [odd, this]
    cases crosses W (flip x j) x <;> simp
  | @square x y z u a q oy oz ou =>
    intro hx
    obtain ⟨j, k, jk, rfl, rfl, rfl, e⟩ := q
    have oz' : R (flip (flip x k) j) := by rw [flip_comm]; exact oz
    have h1 := wall_across W (j := k) (k := j) hx ou oy oz jk.symm
    have h2 := wall_across W (j := j) (k := k) hx oy ou oz' jk
    rw [flip_comm x k j] at h1
    simp only [odd, h1, h2]
    cases crosses W (flip x k) (flip (flip x j) k) <;>
      cases crosses W (flip x j) (flip (flip x j) k) <;> simp

/-- **Every wall has two sides.** When all closed walks can be shrunk, the two sides of a wall can be
told apart. A single change leads to the other side exactly when it crosses the wall. So no walk
leads around a wall. -/
theorem two_sides (free : LoopFree (rule R)) (W : Wall R i) : ∃ side : (ι → Bool) → Bool,
    ∀ x j, R x → R (flip x j) → (side (flip x j) ≠ side x ↔ j = i ∧ W.1.set x) := by
  have way : ∀ x, ∃ s : Bool, R x → ∃ (C : Piece R) (a : _), Walk (rule R) C.root a x ∧
      s = odd W C.root a := by
    intro x
    by_cases h : R x
    · obtain ⟨C, a, w⟩ := Piece.exists h
      exact ⟨_, fun _ => ⟨C, a, w, rfl⟩⟩
    · exact ⟨false, fun k => absurd k h⟩
  obtain ⟨side, spec⟩ := Classical.axiomOfChoice way
  refine ⟨side, fun x j hx hy => ?_⟩
  obtain ⟨C, a, w, e⟩ := spec x hx
  obtain ⟨D, b, w', e'⟩ := spec _ hy
  have w1 : Walk (rule R) C.root (a ++ [flip x j]) (flip x j) := w.append (.move hx ⟨j, rfl⟩ (.stop hy))
  have : C = D := Piece.same (Joined.trans ⟨_, w1⟩ (Joined.symm ⟨_, w'⟩))
  subst this
  have h := odd_deform W (same_of_closed free w' w1) C.root_ok
  rw [odd_append W w, ← e, ← e'] at h
  have one : odd W x [flip x j] = crosses W x (flip x j) := by simp [odd]
  rw [h, one]
  have : crosses W x (flip x j) = true ↔ j = i ∧ W.1.set x :=
    crosses_iff.trans ⟨fun ⟨a, b⟩ => ⟨flip_inj b, a⟩, fun ⟨a, b⟩ => ⟨b, by rw [a]⟩⟩
  rw [← this]
  cases side x <;> cases crosses W x (flip x j) <;> simp

end Finite

section Final

variable {R : (ι → Bool) → Prop} {H : ι → Bool} {i j k : ι} {v w x y : ι → Bool}

/-! ### What follows for the plays -/

/-- **Exactness in the three conditions of the note.**

1. The switches show exactly the allowed settings.
2. Any two legal poses that show the same setting are joined by moves of hidden parts that keep it.
3. Every allowed change of one switch is made by one step from some legal pose. -/
theorem exact_of_tame {l : List ι} (T : Tame R H l) :
    (∀ v, R v ↔ ∃ p : Pose R H, (machine R H).table.ok p ∧ look p = v) ∧
    (∀ p q : Pose R H, (machine R H).table.ok p → (machine R H).table.ok q → look p = look q →
      ∃ a, Walk ((machine R H).table.on fun x => (machine R H).table.ok x ∧ look x = look p) p a q) ∧
    ∀ v i, R v → R (flip v i) → ∃ p q : Pose R H, (machine R H).table.ok p ∧
      (machine R H).table.ok q ∧ (machine R H).Turn (.inl i) p q ∧ look p = v ∧ look q = flip v i := by
  have t := tight T
  refine ⟨fun v => ⟨fun h => t.same.fill v h, fun ⟨p, o, e⟩ => e ▸ t.fit o⟩, fun p q hp hq e => ?_, ?_⟩
  · exact (t.fiber (look p) (t.fit hp)).joined ⟨hp, rfl⟩ ⟨hq, e.symm⟩
  · intro v i h h'
    obtain ⟨p, q, c⟩ := t.edge h h' ⟨i, rfl⟩
    obtain ⟨k, m⟩ := c.step
    refine ⟨p, q, c.start.1, c.stop.1, ?_, c.start.2, c.stop.2⟩
    have e := c.start.2
    have e' := c.stop.2
    cases k with
    | inr j => rw [(turn_hidden.1 m).2.1, e] at e'; exact absurd e'.symm (flip_ne v i)
    | inl j =>
      have := (turn_switch.1 m).1
      rw [e, e'] at this
      rw [flip_inj this]; exact m

/-- **No closed play is stuck.** Every closed play of the machine can be shrunk to nothing. -/
theorem loop_free_of_tame {l : List ι} (T : Tame R H l) : LoopFree (machine R H).table := by
  intro p a w
  have s := (tight T).same
  exact (s.loops w (.stop w.first)).2 (T.free _ _ (s.play w))

/-! ### Straight bars -/

/-- The track of a part. The two positions of a switch are joined, and every region is joined to the
walls beside it. -/
def track (R : (ι → Bool) → Prop) (H : ι → Bool) : ∀ k, Graph ((machine R H).At k)
  | .inl _ => {
      E := Unit
      tail := fun _ => false
      head := fun _ => true
      proper := fun _ e => nope e
      single := fun _ _ _ => rfl }
  | .inr i => {
      E := {e : Place R i.1 × Place R i.1 // e.1.free = false ∧ e.2.free = true ∧ ∃ w, e.1.set w ∧ e.2.set w}
      tail := fun e => e.1.1
      head := fun e => e.1.2
      proper := fun e h => by
        have h : e.1.1 = e.1.2 := h
        have h1 := e.2.1
        rw [h, e.2.2.1] at h1
        exact nope h1.symm
      single := fun e f h => by
        rcases h with ⟨h, h'⟩ | ⟨h, _⟩
        · exact Subtype.ext (Prod.ext h h')
        · have h : e.1.1 = f.1.2 := h
          have h1 := e.2.1
          rw [h, f.2.2.1] at h1
          exact nope h1.symm }

theorem track_near (k) (a b : (machine R H).At k) : (machine R H).near k a b ↔ (track R H k).near a b := by
  cases k with
  | inl i =>
    constructor
    · intro (h : b ≠ a)
      refine ⟨(), ?_⟩
      cases (a : Bool) <;> cases (b : Bool)
      · exact absurd rfl h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd rfl h
    · rintro ⟨_, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · show b ≠ a
        rw [← h, ← h']; exact fun e => nope e.symm
      · show b ≠ a
        rw [← h, ← h']; exact fun e => nope e
  | inr i =>
    constructor
    · intro ⟨n, w, ha, hb⟩
      cases fa : a.free with
      | false =>
        cases fb : b.free with
        | false => exact absurd (fa.trans fb.symm) n
        | true => exact ⟨⟨(a, b), fa, fb, w, ha, hb⟩, .inl ⟨rfl, rfl⟩⟩
      | true =>
        cases fb : b.free with
        | true => exact absurd (fa.trans fb.symm) n
        | false => exact ⟨⟨(b, a), fb, fa, w, hb, ha⟩, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨⟨c, d⟩, fc, fd, w, hc, hd⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨fun e => nope (fc.symm.trans (e.trans fd)), w, hc, hd⟩
      · exact ⟨fun e => nope (fc.symm.trans (e.symm.trans fd)), w, hd, hc⟩

theorem track_no_triangle (k) : (track R H k).NoTriangle := by
  intro a b c ab bc ac
  have ab := (track_near k a b).2 ab
  have bc := (track_near k b c).2 bc
  have ac := (track_near k a c).2 ac
  cases k with
  | inl i =>
    have ab : (b : Bool) ≠ a := ab
    have bc : (c : Bool) ≠ b := bc
    have ac : (c : Bool) ≠ a := ac
    revert ab bc ac
    generalize (a : Bool) = a, (b : Bool) = b, (c : Bool) = c
    cases a <;> cases b <;> cases c <;> simp
  | inr i =>
    have ab := ab.1
    have bc := bc.1
    have ac := ac.1
    revert ab bc ac
    cases a.free <;> cases b.free <;> cases c.free <;> simp

theorem track_edges (l : List ι) (all : ∀ i, i ∈ l) (k) : Nonempty (Listing (track R H k).E) := by
  cases k with
  | inl i => exact ⟨⟨[()], by simp, fun _ => List.mem_singleton.2 rfl⟩⟩
  | inr i =>
    obtain ⟨L, h⟩ := settings_list l all
    refine listing_image L h (p := Inside R i.1 true)
      (fun v h => ⟨(.of i.1 false v ⟨h.1, fun e => nope e⟩, .of i.1 true v h), rfl, rfl, v,
        Place.of_set (f := false) ⟨h.1, fun e => nope e⟩, Place.of_set h⟩) ?_
    intro ⟨⟨a, b⟩, fa, fb, w, ha, hb⟩
    have hw := b.inside hb
    rw [fb] at hw
    exact ⟨w, hw, Subtype.ext (Prod.ext
      (Place.same fa.symm (Place.of_set (f := false) ⟨hw.1, fun e => nope e⟩) ha)
      (Place.same fb.symm (Place.of_set hw) hb))⟩

/-- **The number of positions.** When switch `i` has `w i` walls and the complex has `k` pieces, a
switch has two positions and its hidden part has `2 * w i + k`. -/
theorem positions_of_tame (all : Listing ι) (T : Tame R H all.all) (hidden : Listing {i // H i = true})
    (W : ∀ i, Listing (Wall R i)) (C : Listing (Piece R)) :
    ∃ P : ∀ k, Listing ((machine R H).At k),
      (∀ i, (P (.inl i)).all.length = 2) ∧
      (∀ i, (P (.inr i)).all.length = 2 * (W i.1).all.length + C.all.length) ∧
      total (fun k => (P k).all.length) (all.sum hidden).all = 2 * all.all.length +
        total (fun i => 2 * (W i.1).all.length + C.all.length) hidden.all := by
  have places : ∀ i : {i // H i = true}, ∃ P : Listing (Place R i.1),
      P.all.length = 2 * (W i.1).all.length + C.all.length := fun i =>
    places_count T.corner T.free i.1 (W i.1) C
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice places
  let vs : ∀ k, Listing ((machine R H).At k) := fun k => match k with
    | .inl _ => ⟨[false, true], by simp, fun b => by cases (b : Bool) <;> simp⟩
    | .inr i => P i
  refine ⟨vs, fun _ => rfl, hP, ?_⟩
  rw [Listing.sum_total]
  have e1 : total (fun i => (vs (.inl i)).all.length) all.all = 2 * all.all.length := total_const 2 _
  have e2 : (fun i => (vs (.inr i)).all.length) =
      fun i : {i // H i = true} => 2 * (W i.1).all.length + C.all.length := funext hP
  rw [e1, e2]

/-- **Straight bars are enough.** One straight bar with at most four positions for every position in
`positions_of_tame`, again with conditions on single bars and pairs of bars only. -/
theorem straight_of_tame (all : Listing ι) (T : Tame R H all.all) (hidden : Listing {i // H i = true})
    (W : ∀ i, Listing (Wall R i)) (C : Listing (Piece R)) :
    ∃ (B : Type) (K : Machine B) (bars : Listing B) (r : (∀ b, K.At b) → ι → Bool),
      Same K.table (rule R) r ∧ (∀ b, K.Straight b) ∧
      bars.all.length = 2 * all.all.length +
        total (fun i => 2 * (W i.1).all.length + C.all.length) hidden.all := by
  obtain ⟨vs, _, _, count⟩ := positions_of_tame all T hidden W C
  let es : ∀ k, Listing (track R H k).E := fun k => Classical.choice (track_edges all.all all.complete k)
  have pos : ∀ k, 0 < (vs k).all.length := by
    intro k
    cases k with
    | inl i => exact List.length_pos_of_mem ((vs (.inl i)).complete false)
    | inr i =>
      obtain ⟨v, r⟩ := T.some
      exact List.length_pos_of_mem ((vs (.inr i)).complete (Place.of i.1 false v ⟨r, fun e => nope e⟩))
  obtain ⟨B, K, bars, r, same, straight, count'⟩ := straight_bars_play (machine R H) (tight T).same
    (all.sum hidden) (track R H) track_near vs es pos (fun k => (vs k).all.length)
    fun k => .inr ⟨track_no_triangle k, rfl⟩
  exact ⟨B, K, bars, r, same, straight, count'.trans count⟩

/-! ### The legal poses are the cubes with a corner -/

omit [DecidableEq ι] in
theorem pair_sublist : ∀ {S : List ι}, i ∈ S → j ∈ S → i ≠ j → [i, j].Sublist S ∨ [j, i].Sublist S
  | [], h, _, _ => absurd h (List.not_mem_nil _)
  | a :: S, hi, hj, ne => by
    rcases List.mem_cons.1 hi with e | hi <;> rcases List.mem_cons.1 hj with e' | hj
    · exact absurd (e.trans e'.symm) ne
    · rw [e]; exact .inl (List.Sublist.cons₂ _ (List.singleton_sublist.2 hj))
    · rw [e']; exact .inr (List.Sublist.cons₂ _ (List.singleton_sublist.2 hi))
    · exact (pair_sublist hi hj ne).imp (fun h => h.cons _) fun h => h.cons _

/-- The switches of `S` span a cube at `v` exactly when each of them can be changed there and each two
of them can be changed together. -/
theorem cube_iff (hR : ¬ Corner R) {S : List ι} (n : S.Nodup) (r : R v) : Cube R v S ↔ Pairs R v S := by
  constructor
  · intro h
    refine ⟨fun i m => h [i] (List.singleton_sublist.2 m), fun i j hi hj ne => ?_⟩
    rcases pair_sublist hi hj ne with s | s
    · have := h _ s
      rw [flip_comm]; exact this
    · exact h _ s
  · exact (flag_iff_no_corner R).2 hR v r S n

/-- **Legal poses and cubes.** In the machine with one hidden part for every switch the legal poses
are the pairs of a cube and one of its corners. The corner is the shown setting, and the cube goes in
the directions of the hidden parts that are at walls. -/
theorem poses_are_cubes {l : List ι} (T : Tame R (fun _ => true) l) (v : ι → Bool) {S : List ι}
    (n : S.Nodup) : (R v ∧ Cube R v S) ↔ ∃ p : Pose R fun _ => true,
      (machine R _).table.ok p ∧ look p = v ∧ (∀ i, (hid p ⟨i, rfl⟩).free = true ↔ i ∈ S) ∧
      ∀ q : Pose R fun _ => true, (machine R _).table.ok q → look q = v →
        (∀ i, (hid q ⟨i, rfl⟩).free = true ↔ i ∈ S) → q = p := by
  constructor
  · intro ⟨r, c⟩
    obtain ⟨c1, c2⟩ := (cube_iff T.corner n r).1 c
    have hF : ∀ j, Inside R j (decide (j ∈ S)) v := fun j => ⟨r, fun e => c1 j (of_decide_eq_true e)⟩
    have g := frame_good (H := fun _ => true) r hF fun i j ne e e' =>
      c2 i j (of_decide_eq_true e) (of_decide_eq_true e') ne
    refine ⟨_, (legal T).2 g, rfl, fun i => decide_eq_true_iff (i ∈ S), fun q o e h => ?_⟩
    subst e
    refine pose_ext rfl fun i => Place.same ?_ (((legal T).1 o).mem i) (Place.of_set (hF i.1))
    show (hid q i).free = decide (i.1 ∈ S)
    rw [Bool.eq_iff_iff, h i.1, decide_eq_true_iff]
  · intro ⟨p, o, e, h, _⟩
    have g := (legal T).1 o
    rw [e] at g
    refine ⟨g.ok, (cube_iff T.corner n g.ok).2 ⟨fun i m => ?_, fun i j hi hj ne => ?_⟩⟩
    · exact ((hid p ⟨i, rfl⟩).inside (g.mem ⟨i, rfl⟩)).2 ((h i).2 m)
    · exact g.pair ⟨i, rfl⟩ ⟨j, rfl⟩ ne ((h i).2 hi) ((h j).2 hj)

end Final

/-! ### One bar for each wall -/

/-- All walls of all switches. -/
def Walls (R : (ι → Bool) → Prop) : Type := (i : ι) × Wall R i

/-- `side k v` tells on which side of the wall `k` the setting `v` lies. A single change leads to the
other side exactly when it crosses the wall. -/
def Tells (R : (ι → Bool) → Prop) (side : Walls R → (ι → Bool) → Bool) : Prop :=
  ∀ k x j, R x → R (flip x j) → (side k (flip x j) ≠ side k x ↔ j = k.1 ∧ k.2.1.set x)

/-- The machine with one bar for each wall. The bar has one position for each side. Two bars only
exclude a pair of sides on which no allowed setting lies. -/
def wallBars (R : (ι → Bool) → Prop) (side : Walls R → (ι → Bool) → Bool) : Machine (Walls R) where
  At _ := Bool
  near _ a b := b ≠ a
  fits k l b c := ∃ v, R v ∧ side k v = b ∧ side l v = c
  sym _ := fun h => h.symm
  irr _ := fun h => h rfl

section Bars

variable {R : (ι → Bool) → Prop} {side : Walls R → (ι → Bool) → Bool} {i j : ι} {v w x y : ι → Bool}
  {k l : Walls R} {b c : Bool}

theorem tells_exists (free : LoopFree (rule R)) : ∃ side, Tells R side := by
  obtain ⟨side, h⟩ := Classical.axiomOfChoice fun k : Walls R => two_sides free k.2
  exact ⟨side, h⟩

/-- One side of a wall. -/
def Half (R : (ι → Bool) → Prop) (side : Walls R → (ι → Bool) → Bool) (k : Walls R) (b : Bool)
    (v : ι → Bool) : Prop := R v ∧ side k v = b

theorem Tells.stay (t : Tells R side) (hx : R x) (hy : R (flip x j)) (n : ¬ (j = k.1 ∧ k.2.1.set x)) :
    side k (flip x j) = side k x :=
  Classical.byContradiction fun ne => n ((t k x j hx hy).1 ne)

theorem Tells.change (t : Tells R side) (hx : k.2.1.set x) : side k (flip x k.1) ≠ side k x :=
  (t k x k.1 (k.2.inside hx).1 ((k.2.inside hx).2 rfl)).2 ⟨rfl, hx⟩

/-- A walk in one region of the switch does not cross the wall. -/
theorem half_region (t : Tells R side) (k : Walls R) : ∀ {l : List ι}, Path R x l → k.1 ∉ l →
    Path (Half R side k (side k x)) x l
  | [], h, _ => ⟨h, rfl⟩
  | j :: l, h, n => by
    have ih := half_region t k h.2 fun m => n (List.mem_cons_of_mem _ m)
    refine ⟨⟨h.1, ?_⟩, ih⟩
    rw [t.stay h.2.stop h.1 fun e => n (by rw [e.1]; exact List.mem_cons_self _ _)]
    exact ih.stop.2

/-- A shortest walk to the wall does not cross it. -/
theorem half_gate (t : Tells R side) (k : Walls R) : ∀ {l : List ι}, Path R x l →
    (∀ m, Path R x m → k.2.1.set (flips x m) → l.length ≤ m.length) →
    Path (Half R side k (side k x)) x l
  | [], h, _ => ⟨h, rfl⟩
  | j :: l, h, n => by
    have ih := half_gate t k h.2 fun m p q => Nat.le_of_succ_le (n m p q)
    refine ⟨⟨h.1, ?_⟩, ih⟩
    rw [t.stay h.2.stop h.1 fun e => Nat.not_succ_le_self _ (n l h.2 e.2)]
    exact ih.stop.2

theorem Wall.some (W : Wall R i) : ∃ v, W.1.set v := by
  obtain ⟨⟨f, s, v, h, rfl⟩, _⟩ := W
  exact ⟨v, Reach.refl h⟩

/-- **The sides of walls are convex.** -/
theorem half_block (hR : ¬ Corner R) (joined : ∀ v w, R v → R w → Joined R v w) (t : Tells R side)
    (k : Walls R) (b : Bool) : Block R (Half R side k b) where
  sub h := h.1
  corner := by
    intro v j l jl hv hj hl r
    refine ⟨r, ?_⟩
    rw [t.stay hj.1 r ?_]
    · exact hj.2
    · intro ⟨e, m⟩
      refine (t k v l hv.1 hl.1).2 ⟨e, ?_⟩ (hl.2.trans hv.2.symm)
      have := k.2.1.move (j := j) m (by
        rw [flip_flip]; exact ⟨hv.1, fun _ => by rw [← e]; exact hl.1⟩) fun _ => by rw [← e]; exact jl
      rwa [flip_flip] at this
  joined := by
    intro x y hx hy
    -- walk from both settings to the wall, and then along the wall
    have go : ∀ {x}, Half R side k b x → ∃ g, k.2.1.set g ∧ side k g = b ∧
        Joined (Half R side k b) x g := by
      intro x hx
      obtain ⟨z, hz⟩ := k.2.some
      obtain ⟨l, p, e⟩ := joined_iff.1 (joined x z hx.1 (k.2.inside hz).1)
      obtain ⟨u, pu, _, hu, least, _⟩ := gate hR (k.2.1.block hR) ⟨l, p, by rw [e]; exact hz⟩
      have q := half_gate t k pu least
      rw [hx.2] at q
      exact ⟨_, hu, q.stop.2, joined_iff.2 ⟨u, q, rfl⟩⟩
    obtain ⟨g, wg, sg, jg⟩ := go hx
    obtain ⟨g', wg', sg', jg'⟩ := go hy
    have mid : Joined (Half R side k b) g g' := by
      rcases wall_side (k.2.reach wg wg') with ⟨_, l, p, n, e⟩ | ⟨_, l, p, n, e⟩
      · have q := half_region t k (p.mono fun _ h => h.1) (n rfl)
        rw [sg] at q
        exact joined_iff.2 ⟨l, q, e⟩
      · have q := (half_region t k (p.mono fun _ h => h.1) (n rfl)).stop.2
        rw [e] at q
        exact absurd (q.trans (sg.trans sg'.symm)) (t.change wg')
    exact joined_iff.1 ((jg.trans mid).trans jg'.symm)

/-- The last change of a shortest walk crosses a wall that separates the two ends. -/
theorem last_wall (hR : ¬ Corner R) (free : LoopFree (rule R))
    (joined : ∀ v w, R v → R w → Joined R v w) (t : Tells R side) (hv : R v) (hw : R w) (ne : v ≠ w) :
    ∃ k : Walls R, k.2.1.set w ∧ side k v ≠ side k w := by
  obtain ⟨l, p, e⟩ := joined_iff.1 (joined v w hv hw)
  have pn := norm_path p
  have sn := norm_short hR p
  have en : flips v (norm R v l) = w := (norm_ends l).trans e
  cases u : norm R v l with
  | nil => rw [u] at en; exact absurd en ne
  | cons j u' =>
    rw [u] at pn sn en
    have rz := pn.2.stop
    have ez : flip w j = flips v u' := by rw [← en, flips_cons, flip_flip]
    have iw : Inside R j true w := ⟨hw, fun _ => by rw [ez]; exact rz⟩
    let k : Walls R := ⟨j, .of j true w iw, rfl⟩
    have kw : k.2.1.set w := Place.of_set iw
    refine ⟨k, kw, fun same => ?_⟩
    have q := (half_block hR joined t k (side k w)).convex hR free ⟨hv, same⟩ pn sn
      (by rw [en]; exact ⟨hw, rfl⟩)
    have := q.2.stop.2
    rw [← ez] at this
    exact t.change kw this

/-- A setting is determined by the sides on which it lies. -/
theorem sides_inj (hR : ¬ Corner R) (free : LoopFree (rule R))
    (joined : ∀ v w, R v → R w → Joined R v w) (t : Tells R side) (hv : R v) (hw : R w)
    (same : ∀ k, side k v = side k w) : v = w :=
  Classical.byContradiction fun ne =>
    let ⟨k, _, h⟩ := last_wall hR free joined t hv hw ne
    h (same k)

/-- Two settings that are separated by one wall only differ in its switch. -/
theorem one_wall (hR : ¬ Corner R) (free : LoopFree (rule R))
    (joined : ∀ v w, R v → R w → Joined R v w) (t : Tells R side) (hv : R v) (hw : R w)
    (ne : side k w ≠ side k v) (same : ∀ l, l ≠ k → side l w = side l v) :
    w = flip v k.1 ∧ k.2.1.set v := by
  obtain ⟨l, lw, d⟩ := last_wall hR free joined t hv hw fun e => ne (by rw [e])
  have lk : l = k := Classical.byContradiction fun n => d (same l n).symm
  subst lk
  have lz := l.2.turn lw
  have rz := (l.2.inside lw).2 rfl
  have e : v = flip w l.1 := by
    refine sides_inj hR free joined t hv rz fun m => ?_
    by_cases ml : m = l
    · subst ml
      have := t.change lw
      revert this ne
      cases side m w <;> cases side m v <;> cases side m (flip w m.1) <;> simp
    · rw [← same m ml]
      refine (t.stay hw rz fun ⟨e, h⟩ => ml ?_).symm
      obtain ⟨m, M⟩ := m
      obtain ⟨n, N⟩ := l
      have e : n = m := e
      subst e
      exact congrArg _ (Subtype.ext (Place.same (M.2.trans N.2.symm) h lw))
  rw [e, flip_flip]
  exact ⟨rfl, lz⟩

/-- A change crosses the wall at which it is made and no other one. -/
theorem bar_turn (t : Tells R side) (hx : k.2.1.set x) :
    (wallBars R side).Turn k (fun l => side l x) fun l => side l (flip x k.1) := by
  refine ⟨t.change hx, fun l ne => t.stay (k.2.inside hx).1 ((k.2.inside hx).2 rfl) fun ⟨e, h⟩ => ne ?_⟩
  obtain ⟨m, M⟩ := k
  obtain ⟨n, N⟩ := l
  have e : m = n := e
  subst e
  exact congrArg _ (Subtype.ext (Place.same (N.2.trans M.2.symm) h hx))

/-- **One bar with two positions for each wall gives the complex itself.** Let the rule be connected.
There is a reading `r` of the legal poses such that different legal poses show different settings,
and the machine plays the rule. So the legal poses, their moves and their squares are those of the
rule. -/
theorem wall_bars (hR : ¬ Corner R) (free : LoopFree (rule R)) (some : ∃ v, R v)
    (joined : ∀ v w, R v → R w → Joined R v w) (t : Tells R side) (bars : List (Walls R))
    (all : ∀ k, k ∈ bars) :
    ∃ r : (∀ k, (wallBars R side).At k) → ι → Bool, Same (wallBars R side).table (rule R) r ∧
      (∀ p, (wallBars R side).table.ok p → ∀ k, side k (r p) = p k) ∧
      ∀ p q, (wallBars R side).table.ok p → (wallBars R side).table.ok q → r p = r q → p = q := by
  have find : ∀ p : ∀ k, (wallBars R side).At k, ∃ v, (wallBars R side).table.ok p →
      R v ∧ ∀ k, side k v = p k := by
    intro p
    by_cases o : (wallBars R side).table.ok p
    · obtain ⟨v, r, h⟩ := common hR free (fun k => Half R side k (p k))
        (fun k => half_block hR joined t k (p k))
        (fun k l => let ⟨v, r, a, b⟩ := o k l; ⟨v, ⟨r, a⟩, r, b⟩) some bars
      exact ⟨v, fun _ => ⟨r, fun k => (h k (all k)).2⟩⟩
    · exact ⟨fun _ => false, fun k => absurd k o⟩
  obtain ⟨r, spec⟩ := Classical.axiomOfChoice find
  have ok_of : ∀ v, R v → (wallBars R side).table.ok fun k => side k v :=
    fun v hv k l => ⟨v, hv, rfl, rfl⟩
  have read_of : ∀ v, R v → r (fun k => side k v) = v := fun v hv =>
    sides_inj hR free joined t (spec _ (ok_of v hv)).1 hv (spec _ (ok_of v hv)).2
  have inj : ∀ p q, (wallBars R side).table.ok p → (wallBars R side).table.ok q → r p = r q → p = q :=
    fun p q hp hq e => funext fun k => by rw [← (spec p hp).2 k, ← (spec q hq).2 k, e]
  have turned : ∀ {k p q}, (wallBars R side).table.ok p → (wallBars R side).table.ok q →
      (wallBars R side).Turn k p q → r q = flip (r p) k.1 ∧ k.2.1.set (r p) := by
    intro k p q hp hq ⟨a, b⟩
    refine one_wall hR free joined t (spec p hp).1 (spec q hq).1 ?_ fun l ne => ?_
    · rw [(spec p hp).2, (spec q hq).2]; exact a
    · rw [(spec p hp).2, (spec q hq).2]; exact b l ne
  have wall_at : ∀ {v i}, R v → R (flip v i) → ∃ k : Walls R, k.1 = i ∧ k.2.1.set v := fun {v i} h h' =>
    ⟨⟨i, .of i true v ⟨h, fun _ => h'⟩, rfl⟩, rfl, Place.of_set (f := true) ⟨h, fun _ => h'⟩⟩
  refine ⟨r, Tight.same ?_, fun p o => (spec p o).2, inj⟩
  exact {
    fit := fun o => (spec _ o).1
    move := fun hx hy ⟨k, m⟩ => .inr ⟨k.1, (turned hx hy m).1⟩
    down := by
      intro x y z u hx hy hz hu ⟨k, l, ne, m1, m2, m3, m4⟩
      obtain ⟨e1, w1⟩ := turned hx hy m1
      obtain ⟨e2, w2⟩ := turned hy hz m2
      obtain ⟨e3, _⟩ := turned hx hu m3
      obtain ⟨e4, _⟩ := turned hu hz m4
      refine .inr (.inr ⟨k.1, l.1, fun e => ne ?_, e1, e2, e3, e4⟩)
      have w1' := k.2.turn w1
      rw [← e1] at w1'
      obtain ⟨m, M⟩ := k
      obtain ⟨n, N⟩ := l
      have e : m = n := e
      subst e
      exact congrArg _ (Subtype.ext (Place.same (M.2.trans N.2.symm) w1' w2))
    fiber := fun v hv => .point (t := fun k => side k v) ⟨ok_of v hv, read_of v hv⟩
      fun q h => inj _ _ h.1 (ok_of v hv) (h.2.trans (read_of v hv).symm)
    edge := by
      rintro v _ hv hw ⟨i, rfl⟩
      obtain ⟨k, rfl, h⟩ := wall_at hv hw
      exact ⟨_, _, ⟨ok_of v hv, read_of v hv⟩, ⟨ok_of _ hw, read_of _ hw⟩, k, bar_turn t h⟩
    ladder := by
      intro v w x x' z z' _ c d
      obtain rfl := inj _ _ d.start.1 c.start.1 (d.start.2.trans c.start.2.symm)
      obtain rfl := inj _ _ d.stop.1 c.stop.1 (d.stop.2.trans c.stop.2.symm)
      exact .refl c
    up := by
      rintro v _ _ _ hv hy hz hu ⟨i, j, ne, rfl, rfl, rfl, e⟩
      have hv : R v := hv
      have hy : R (flip v i) := hy
      have hu : R (flip v j) := hu
      have hz : R (flip (flip v i) j) := hz
      have hz' : R (flip (flip v j) i) := by rw [flip_comm]; exact hz
      obtain ⟨k, rfl, h⟩ := wall_at hv hy
      obtain ⟨l, rfl, h'⟩ := wall_at hv hu
      have h2 : l.2.1.set (flip v k.1) := l.2.1.move h' ⟨hy, fun _ => hz⟩ fun _ => ne
      have h4 : k.2.1.set (flip v l.1) := k.2.1.move h ⟨hu, fun _ => hz'⟩ fun _ => ne.symm
      have last := bar_turn t h4
      rw [← e] at last
      exact ⟨_, _, _, _, ⟨ok_of _ hv, read_of _ hv⟩, ⟨ok_of _ hy, read_of _ hy⟩,
        ⟨ok_of _ hz, read_of _ hz⟩, ⟨ok_of _ hu, read_of _ hu⟩, k, l, fun e => ne (by rw [e]),
        bar_turn t h, bar_turn t h2, bar_turn t h', last⟩ }

/-- Two walls cross when some allowed square has sides across both. -/
def Crossing (k l : Walls R) : Prop :=
  k.1 ≠ l.1 ∧ ∃ v, k.2.1.set v ∧ l.2.1.set v ∧ R (flip (flip v k.1) l.1)

/-- Walking in a connected set from one side of a wall to the other leads across the wall. -/
theorem meets_wall (t : Tells R side) {P : (ι → Bool) → Prop} (sub : ∀ v, P v → R v) :
    ∀ {l : List ι}, Path P x l → side k (flips x l) ≠ side k x →
      ∃ z, P z ∧ P (flip z k.1) ∧ k.2.1.set z
  | [], _, h => absurd rfl h
  | j :: l, p, h => by
    by_cases e : side k (flips x l) = side k x
    · rw [flips_cons, ← e] at h
      obtain ⟨rfl, m⟩ := (t k _ j (sub _ p.2.stop) (sub _ p.1)).1 h
      exact ⟨_, p.2.stop, p.1, m⟩
    · exact meets_wall t sub p.2 e

/-- **One forbidden combination.** Two different walls that do not cross exclude exactly one of the
four combinations of sides. Two walls that cross exclude none. -/
theorem one_combination (hR : ¬ Corner R) (joined : ∀ v w, R v → R w → Joined R v w)
    (t : Tells R side) (ne : k ≠ l) :
    (Crossing k l → ∀ b c, (wallBars R side).fits k l b c) ∧
    (¬ Crossing k l → ∃ b c, ¬ (wallBars R side).fits k l b c ∧
      ∀ b' c', ¬ (b' = b ∧ c' = c) → (wallBars R side).fits k l b' c') := by
  have pick : ∀ {a b c : Bool}, a ≠ b → c = a ∨ c = b := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp
  have cross_no : ∀ {k l : Walls R} {x}, k ≠ l → k.2.1.set x → ¬ (k.1 = l.1 ∧ l.2.1.set x) := by
    intro k l x ne h ⟨e, h'⟩
    obtain ⟨m, M⟩ := k
    obtain ⟨n, N⟩ := l
    have e : m = n := e
    subst e
    exact ne (congrArg _ (Subtype.ext (Place.same (M.2.trans N.2.symm) h h')))
  constructor
  · intro ⟨kl, v, hk, hl, r⟩ b c
    have rv := (k.2.inside hk).1
    have rk := (k.2.inside hk).2 rfl
    have rl := (l.2.inside hl).2 rfl
    have a1 := t.change hk
    have a2 := t.change hl
    have a3 : side l (flip v k.1) = side l v := t.stay rv rk fun e => kl e.1
    have a4 : side k (flip v l.1) = side k v := t.stay rv rl fun e => kl e.1.symm
    have r' : R (flip (flip v l.1) k.1) := by rw [flip_comm]; exact r
    have a5 := t.change (l.2.1.move hl ⟨rk, fun _ => r⟩ fun _ => kl)
    have a6 := t.change (k.2.1.move hk ⟨rl, fun _ => r'⟩ fun _ => kl.symm)
    rw [flip_comm _ l.1 k.1] at a6
    rcases pick (c := b) a1 with e1 | e1 <;> rcases pick (c := c) a2 with e2 | e2
    · refine ⟨_, r, ?_, e2 ▸ ?_⟩
      · rw [a4] at a6
        rw [e1]
        revert a6 a1
        cases side k (flip (flip v k.1) l.1) <;> cases side k v <;> cases side k (flip v k.1) <;> simp
      · rw [a3] at a5
        revert a5 a2
        cases side l (flip (flip v k.1) l.1) <;> cases side l v <;> cases side l (flip v l.1) <;> simp
    · exact ⟨_, rk, e1.symm, a3.trans e2.symm⟩
    · exact ⟨_, rl, a4.trans e1.symm, e2.symm⟩
    · exact ⟨_, rv, e1.symm, e2.symm⟩
  · intro no
    obtain ⟨x, hx⟩ := k.2.some
    obtain ⟨y, hy⟩ := l.2.some
    have x1 := t.change hx
    have y1 := t.change hy
    have x2 : side l (flip x k.1) = side l x :=
      t.stay (k.2.inside hx).1 ((k.2.inside hx).2 rfl) (cross_no ne hx)
    have y2 : side k (flip y l.1) = side k y :=
      t.stay (l.2.inside hy).1 ((l.2.inside hy).2 rfl) (cross_no ne.symm hy)
    have row : ∀ b, (wallBars R side).fits k l b (side l x) := by
      intro b
      rcases pick (c := b) x1 with e | e
      · exact ⟨_, (k.2.inside hx).2 rfl, e.symm, x2⟩
      · exact ⟨_, (k.2.inside hx).1, e.symm, rfl⟩
    have col : ∀ c, (wallBars R side).fits k l (side k y) c := by
      intro c
      rcases pick (c := c) y1 with e | e
      · exact ⟨_, (l.2.inside hy).2 rfl, y2, e.symm⟩
      · exact ⟨_, (l.2.inside hy).1, rfl, e.symm⟩
    refine ⟨!side k y, !side l x, fun ⟨v, rv, e1, e2⟩ => no ?_, fun b c n => ?_⟩
    · -- both sides of `k` occur on each side of `l`
      have both : ∀ c, ∃ z, k.2.1.set z ∧ side l z = c := by
        intro c
        have two : ∃ p q, Half R side l c p ∧ Half R side l c q ∧ side k q ≠ side k p := by
          by_cases e : c = side l x
          · exact ⟨x, flip x k.1, ⟨(k.2.inside hx).1, e.symm⟩, ⟨(k.2.inside hx).2 rfl, x2.trans e.symm⟩, x1⟩
          · have e : side l v = c := by
              rw [e2]; revert e; cases c <;> cases side l x <;> simp
            obtain ⟨w, rw', e3, e4⟩ := col c
            exact ⟨w, v, ⟨rw', e4⟩, ⟨rv, e⟩, by rw [e1, e3]; simp⟩
        obtain ⟨p, q, hp, hq, d⟩ := two
        obtain ⟨a, pa, rfl⟩ := (half_block hR joined t l c).joined hp hq
        obtain ⟨z, hz, _, m⟩ := meets_wall t (fun _ h => h.1) pa d
        exact ⟨z, m, hz.2⟩
      obtain ⟨p, hp, sp⟩ := both true
      obtain ⟨q, hq, sq⟩ := both false
      obtain ⟨a, pa, rfl⟩ := (k.2.1.block hR).joined hp hq
      obtain ⟨z, hz, hz', m⟩ := meets_wall (k := l) t (fun _ h => (k.2.inside h).1) pa
        (by rw [sp, sq]; exact fun e => nope e)
      refine ⟨fun e => cross_no ne hz ⟨e, m⟩, z, hz, m, ?_⟩
      rw [flip_comm]; exact (k.2.inside hz').2 rfl
    · by_cases e : c = side l x
      · rw [e]; exact row b
      · have e' : b = side k y := Classical.byContradiction fun h => n ⟨by
          revert h; cases b <;> cases side k y <;> simp, by
          revert e; cases c <;> cases side l x <;> simp⟩
        rw [e']; exact col c

end Bars

/-- There are as many bars as walls of all switches together. -/
theorem walls_count {R : (ι → Bool) → Prop} (all : Listing ι) (W : ∀ i, Listing (Wall R i)) :
    ∃ L : Listing (Walls R), L.all.length = total (fun i => (W i).all.length) all.all := by
  have : ∀ l : List ι, l.Nodup → ∃ L : List (Walls R), L.Nodup ∧ (∀ k, k ∈ L ↔ k.1 ∈ l) ∧
      L.length = total (fun i => (W i).all.length) l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], List.nodup_nil, fun k => by simp, rfl⟩
    | cons i l ih =>
      intro n
      have n := List.nodup_cons.1 n
      obtain ⟨L, h1, h2, h3⟩ := ih n.2
      refine ⟨(W i).all.map (fun w => ⟨i, w⟩) ++ L, nodup_append (nodup_map (fun a b e => ?_) (W i).nodup)
        h1 ?_, fun k => ?_, ?_⟩
      · cases e; rfl
      · intro x hx hx'
        obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
        exact n.1 ((h2 _).1 hx')
      · rw [List.mem_append, h2, List.mem_cons]
        constructor
        · rintro (h | h)
          · obtain ⟨w, _, rfl⟩ := List.mem_map.1 h
            exact .inl rfl
          · exact .inr h
        · rintro (h | h)
          · obtain ⟨m, w⟩ := k
            have h : m = i := h
            subst h
            exact .inl (List.mem_map.2 ⟨w, (W m).complete w, rfl⟩)
          · exact .inr h
      · rw [List.length_append, List.length_map, h3]; rfl
  obtain ⟨L, h1, h2, h3⟩ := this all.all all.nodup
  exact ⟨⟨L, h1, fun k => (h2 k).2 (all.complete _)⟩, h3⟩

/-! ### Parts with two positions -/

/-- The value that at least two of the three have. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- A machine in which every part has two positions. The conditions concern one part or two parts
and are otherwise arbitrary. -/
def plates {K : Type} (fits : K → K → Bool → Bool → Prop) : Machine K where
  At _ := Bool
  near _ a b := b ≠ a
  fits := fits
  sym _ := fun h => h.symm
  irr _ := fun h => h rfl

section Two

variable {R : (ι → Bool) → Prop} {K : Type} {fits : K → K → Bool → Bool → Prop} {e : ι → K}

/-- **Two positions are not enough for two walls.** Let every part of a machine have two positions, the
hidden ones included, and let the part `e i` be switch `i`. If the legal poses show exactly the
allowed settings, then the rule is closed under majority, and every switch has at most one wall in
each piece. -/
theorem two_positions (shown : ∀ v, R v ↔ ∃ s : K → Bool, (plates fits).table.ok s ∧ (fun i => s (e i)) = v) :
    (∀ x y z, R x → R y → R z → R fun i => maj (x i) (y i) (z i)) ∧
    ∀ i (W W' : Wall R i) v w, W.1.set v → W'.1.set w → Joined R v w → W = W' := by
  have major : ∀ x y z, R x → R y → R z → R fun i => maj (x i) (y i) (z i) := by
    intro x y z hx hy hz
    obtain ⟨a, oa, rfl⟩ := (shown x).1 hx
    obtain ⟨b, ob, rfl⟩ := (shown y).1 hy
    obtain ⟨c, oc, rfl⟩ := (shown z).1 hz
    refine (shown _).2 ⟨fun k => maj (a k) (b k) (c k), fun k l => ?_, rfl⟩
    have h1 : fits k l (a k) (a l) := oa k l
    have h2 : fits k l (b k) (b l) := ob k l
    have h3 : fits k l (c k) (c l) := oc k l
    show fits k l (maj (a k) (b k) (c k)) (maj (a l) (b l) (c l))
    revert h1 h2 h3
    cases a k <;> cases b k <;> cases c k <;> cases a l <;> cases b l <;> cases c l <;>
      intro h1 h2 h3 <;> first | exact h1 | exact h2 | exact h3
  refine ⟨major, fun i W W' v w hv hw j => ?_⟩
  -- two settings next to walls with the same value of the switch
  have key : ∀ {v w}, W.1.set v → W'.1.set w → Joined R v w → w i = v i → W = W' := by
    intro v w hv hw j e
    have iv := W.inside hv
    have iw := W'.inside hw
    obtain ⟨l, p, el⟩ := joined_iff.1 j
    -- the walk, pushed between its two ends
    let m : (ι → Bool) → ι → Bool := fun x k => maj (x k) (v k) (w k)
    have mi : ∀ x, m x i = v i := fun x => by
      show maj (x i) (v i) (w i) = v i
      rw [e]; cases x i <;> cases v i <;> rfl
    have ins : ∀ x, R x → Inside R i true (m x) := by
      intro x hx
      have r := major x v w hx iv.1 iw.1
      refine ⟨r, fun _ => ?_⟩
      have r' := major (m x) (flip v i) (flip w i) r (iv.2 rfl) (iw.2 rfl)
      have : (fun k => maj (m x k) (flip v i k) (flip w i k)) = flip (m x) i := by
        funext k
        by_cases ki : k = i
        · rw [ki, flip_same, flip_same, flip_same, mi, e]
          cases v i <;> rfl
        · rw [flip_other _ ki, flip_other _ ki, flip_other _ ki]
          show maj (maj (x k) (v k) (w k)) (v k) (w k) = maj (x k) (v k) (w k)
          cases x k <;> cases v k <;> cases w k <;> rfl
      rwa [this] at r'
    have m0 : m v = v := funext fun k => by
      show maj (v k) (v k) (w k) = v k
      cases v k <;> cases w k <;> rfl
    have m1 : m w = w := funext fun k => by
      show maj (w k) (v k) (w k) = w k
      cases v k <;> cases w k <;> rfl
    have along : ∀ l : List ι, Path R v l → W.1.set (m (flips v l)) := by
      intro l
      induction l with
      | nil => exact fun _ => by show W.1.set (m v); rw [m0]; exact hv
      | cons k l ih =>
        intro p
        have h := ih p.2
        have q := ins _ p.1
        by_cases same : m (flips v (k :: l)) = m (flips v l)
        · rw [same]; exact h
        · have : m (flips v (k :: l)) = flip (m (flips v l)) k := by
            have off : ∀ a, a ≠ k → m (flips v (k :: l)) a = m (flips v l) a := by
              intro a ne
              show maj (flip (flips v l) k a) _ _ = _
              rw [flip_other _ ne]
            funext a
            by_cases ak : a = k
            · rw [ak, flip_same]
              have : m (flips v (k :: l)) k ≠ m (flips v l) k := fun h => same (funext fun b => by
                by_cases bk : b = k
                · rw [bk]; exact h
                · exact off b bk)
              revert this
              cases m (flips v (k :: l)) k <;> cases m (flips v l) k <;> simp
            · rw [flip_other _ ak, off a ak]
          rw [this]
          rw [flips_cons] at this
          rw [this] at q
          exact W.1.move h (by rw [W.2]; exact q) fun e => by rw [W.2] at e; exact nope e.symm
    have h := along l p
    rw [el, m1] at h
    exact Subtype.ext (Place.same (W.2.trans W'.2.symm) h hw)
  by_cases e : w i = v i
  · exact key hv hw j e
  · have s : Joined R w (flip w i) := ⟨_, .move (W'.inside hw).1 ⟨i, rfl⟩ (.stop ((W'.inside hw).2 rfl))⟩
    refine key hv (W'.turn hw) (j.trans s) ?_
    rw [flip_same]
    revert e
    cases w i <;> cases v i <;> simp

end Two

/-! ### The theorems -/

section Theorems

variable {R : (ι → Bool) → Prop}

/-- Every switch has a hidden part. -/
def every : ι → Bool := fun _ => true

/-- The list of the hidden parts when every switch has one. -/
def Listing.every (all : Listing ι) : Listing {i : ι // MedianMachine.every i = true} where
  all := all.all.map fun i => ⟨i, rfl⟩
  nodup := nodup_map (fun _ _ h => congrArg Subtype.val h) all.nodup
  complete i := List.mem_map.2 ⟨i.1, all.complete _, rfl⟩

theorem tame_every (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) : Tame R every all.all :=
  ⟨corner, loops, some, all.complete, fun _ h => absurd h (by simp [every])⟩

theorem tame_fewer (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) (joined : ∀ v w, R v → R w → Joined R v w) {H : ι → Bool}
    (one : ∀ i, H i = false → ∀ W W' : Wall R i, W = W') : Tame R H all.all :=
  ⟨corner, loops, some, all.complete, fun i h => plain_of_walls joined (one i h)⟩

/-- **The median machine.** Let a rule on finitely many switches allow at least one setting. Suppose
that no three switches ever show exactly seven of their eight settings, and that every closed walk
through allowed settings can be shrunk to nothing. Then the machine with one hidden part for every
switch, in which conditions concern two parts only, plays the rule.

* It shows the allowed settings and no others. Plays show walks, and every walk can be played between
  any two poses over its ends without an extra visible move.
* Two plays with the same ends deform into each other exactly when the walks that they show do. So no
  loop is hidden.
* Every closed play of the machine can be shrunk to nothing. -/
theorem median_machine (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) :
    Same (machine R every).table (rule R) look ∧ LoopFree (machine R every).table :=
  have T := tame_every all corner loops some
  ⟨(tight T).same, loop_free_of_tame T⟩

/-- **The machine is exact.** These are the three conditions of the note.

1. The switches show exactly the allowed settings.
2. Any two legal poses that show the same setting are joined by moves that keep this setting.
3. Every allowed change of one switch is made by one step from some legal pose. -/
theorem median_exact (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) :
    (∀ v, R v ↔ ∃ p : Pose R every, (machine R every).table.ok p ∧ look p = v) ∧
    (∀ p q : Pose R every, (machine R every).table.ok p → (machine R every).table.ok q →
      look p = look q → ∃ a, Walk ((machine R every).table.on fun x =>
        (machine R every).table.ok x ∧ look x = look p) p a q) ∧
    ∀ v i, R v → R (flip v i) → ∃ p q : Pose R every, (machine R every).table.ok p ∧
      (machine R every).table.ok q ∧ (machine R every).Turn (.inl i) p q ∧ look p = v ∧
      look q = flip v i := exact_of_tame (tame_every all corner loops some)

/-- **Two kinds of contacts are enough.** With a hidden part for every switch, a pose is legal exactly when
every switch has the value of the region at which its hidden part is, if it is at a region, and the
hidden parts meet in pairs. This is the machine as the note describes it. -/
theorem median_contacts (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) (p : Pose R every) : (machine R every).table.ok p ↔
      (∀ i, (hid p i).free = false → ∀ w, (hid p i).set w → w i.1 = look p i.1) ∧
      ∀ i j, Meet (hid p i) (hid p j) := by
  have T := tame_every all corner loops some
  constructor
  · intro o
    have g := (legal T).1 o
    exact ⟨fun i f w h => (hid p i).value f (g.mem i) h, fun i j => o (.inr i) (.inr j)⟩
  · intro ⟨a, b⟩
    let h : ∀ i : ι, Place R i := fun i => hid p ⟨i, rfl⟩
    obtain ⟨w, g⟩ := good_of_pairs (s := id) (h := h) corner loops some all.all all.complete
      fun i j => b ⟨i, rfl⟩ ⟨j, rfl⟩
    have g' : Good (s := id) h (look p) := by
      refine good_turns corner all.all g fun i ne => ⟨?_, all.complete i⟩
      cases f : (h i).free with
      | true => rfl
      | false => exact absurd (a ⟨i, rfl⟩ f w (g.mem i)).symm ne
    exact (legal T).2 ⟨g'.ok, fun k => g'.mem k.1, fun k k' => g'.pair k.1 k'.1⟩

/-- **The size of the machine.** The complex has finitely many pieces and every switch has finitely
many walls. With `k` pieces and `w i` walls of switch `i` the `2n` parts have
`2n + sum (2 * w i + k)` positions together. -/
theorem median_count (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) :
    ∃ (W : ∀ i, Listing (Wall R i)) (C : Listing (Piece R))
      (P : ∀ k, Listing ((machine R every).At k)),
      (∀ i, (P (.inl i)).all.length = 2) ∧
      (∀ i, (P (.inr i)).all.length = 2 * (W i.1).all.length + C.all.length) ∧
      total (fun k => (P k).all.length) (all.sum (Listing.every all)).all =
        2 * all.all.length + total (fun i => 2 * (W i).all.length + C.all.length) all.all := by
  have hW := fun i => wall_listing R i all.all all.complete
  obtain ⟨C⟩ := piece_listing R all.all all.complete
  let W : ∀ i, Listing (Wall R i) := fun i => Classical.choice (hW i)
  obtain ⟨P, h1, h2, h3⟩ := positions_of_tame all (tame_every all corner loops some)
    (Listing.every all) W C
  refine ⟨W, C, P, h1, h2, h3.trans ?_⟩
  show _ + total _ (all.all.map _) = _
  rw [total_map]

/-- **Fewer hidden parts.** In a connected rule only the switches with at least two walls need a hidden
part. Let `H` contain these switches. The hidden part of a switch with `w` walls has `2w + 1`
positions. -/
theorem fewer_parts (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) (joined : ∀ v w, R v → R w → Joined R v w) (H : ι → Bool)
    (one : ∀ i, H i = false → ∀ W W' : Wall R i, W = W') :
    Same (machine R H).table (rule R) look ∧ LoopFree (machine R H).table ∧
    ∀ i : {i // H i = true}, ∃ (W : Listing (Wall R i.1)) (P : Listing ((machine R H).At (.inr i))),
      P.all.length = 2 * W.all.length + 1 := by
  have T := tame_fewer all corner loops some joined one
  refine ⟨(tight T).same, loop_free_of_tame T, fun i => ?_⟩
  obtain ⟨W⟩ := wall_listing R i.1 all.all all.complete
  obtain ⟨v, hv⟩ := some
  let c : Piece R := ⟨Joined R v, v, hv, rfl⟩
  have single : ∀ d, d ∈ [c] := fun d =>
    List.mem_singleton.2 (Piece.same (joined _ _ d.root_ok c.root_ok))
  exact ⟨W, places_count corner loops i.1 W ⟨[c], by simp, single⟩⟩

/-- **Straight bars are enough.** Hidden parts with branches can be avoided. There is also a machine of
straight bars with at most four positions each, with conditions on single bars and on pairs of bars
only, that plays the rule through some reading of its poses. It has `2n + sum (2 * w i + k)` bars. -/
theorem median_straight (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) (W : ∀ i, Listing (Wall R i)) (C : Listing (Piece R)) :
    ∃ (B : Type) (K : Machine B) (bars : Listing B) (r : (∀ b, K.At b) → ι → Bool),
      Same K.table (rule R) r ∧ (∀ b, K.Straight b) ∧ bars.all.length =
        2 * all.all.length + total (fun i => 2 * (W i).all.length + C.all.length) all.all := by
  obtain ⟨B, K, bars, r, h1, h2, h3⟩ := straight_of_tame all (tame_every all corner loops some)
    (Listing.every all) W C
  refine ⟨B, K, bars, r, h1, h2, h3.trans ?_⟩
  show _ + total _ (all.all.map _) = _
  rw [total_map]

/-- **Legal poses are cubes with a corner.** For every setting `v` and every set `S` of switches that
span a cube of allowed settings at `v`, there is exactly one legal pose that shows `v` and has the
hidden parts of `S`, and no others, at walls. There are no other legal poses, since the switches with
a hidden part at a wall always span a cube. -/
theorem median_cubes (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) (v : ι → Bool) {S : List ι} (n : S.Nodup) :
    (R v ∧ Cube R v S) ↔ ∃ p : Pose R every, (machine R every).table.ok p ∧ look p = v ∧
      (∀ i, (hid p ⟨i, rfl⟩).free = true ↔ i ∈ S) ∧
      ∀ q : Pose R every, (machine R every).table.ok q → look q = v →
        (∀ i, (hid q ⟨i, rfl⟩).free = true ↔ i ∈ S) → q = p :=
  poses_are_cubes (tame_every all corner loops some) v n

/-- **One bar for each wall.** In a connected rule the walls alone make a machine. Every wall gets one
bar with one position for each of its two sides, and two bars exclude the pairs of sides on which no
allowed setting lies. This machine plays the rule, and different legal poses show different settings.
The bars are as many as the walls of all switches together. See `one_combination` for the excluded
pairs. -/
theorem median_bars (all : Listing ι) (corner : ¬ Corner R) (loops : LoopFree (rule R))
    (some : ∃ v, R v) (joined : ∀ v w, R v → R w → Joined R v w) (W : ∀ i, Listing (Wall R i)) :
    ∃ (side : Walls R → (ι → Bool) → Bool) (bars : Listing (Walls R))
      (r : (∀ k, (wallBars R side).At k) → ι → Bool), Tells R side ∧
      bars.all.length = total (fun i => (W i).all.length) all.all ∧
      Same (wallBars R side).table (rule R) r ∧
      (∀ p, (wallBars R side).table.ok p → ∀ k, side k (r p) = p k) ∧
      ∀ p q, (wallBars R side).table.ok p → (wallBars R side).table.ok q → r p = r q → p = q := by
  obtain ⟨side, t⟩ := tells_exists loops
  obtain ⟨bars, count⟩ := walls_count all W
  obtain ⟨r, h⟩ := wall_bars corner loops some joined t bars.all bars.complete
  exact ⟨side, bars, r, t, count, h⟩

end Theorems

/-! ### An example with a branch

The rule `0000, 1000, 0100, 0010, 1001, 0101, 0011` on four switches. It satisfies all hypotheses. One
hidden part with seven positions is enough, and parts with two positions are not. -/

/-- The seven allowed settings. -/
def legs (a b c d : Bool) : Bool :=
  match a, b, c, d with
  | false, false, false, false => true
  | true, false, false, _ => true
  | false, true, false, _ => true
  | false, false, true, _ => true
  | _, _, _, _ => false

/-- The rule with these settings. -/
def spider (v : Fin 4 → Bool) : Prop := legs (v 0) (v 1) (v 2) (v 3) = true

instance (v : Fin 4 → Bool) : Decidable (spider v) := inferInstanceAs (Decidable (_ = true))

/-- The setting with four given values. -/
def bits (a b c d : Bool) : Fin 4 → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

theorem bits_eta (v : Fin 4 → Bool) : v = bits (v 0) (v 1) (v 2) (v 3) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

theorem bits_ext {v w : Fin 4 → Bool} (h : v 0 = w 0 ∧ v 1 = w 1 ∧ v 2 = w 2 ∧ v 3 = w 3) : v = w := by
  rw [bits_eta v, bits_eta w, h.1, h.2.1, h.2.2.1, h.2.2.2]

local instance (v w : Fin 4 → Bool) : Decidable (v = w) :=
  decidable_of_iff (v 0 = w 0 ∧ v 1 = w 1 ∧ v 2 = w 2 ∧ v 3 = w 3) ⟨bits_ext, fun h => by simp [h]⟩

local instance (P : Fin 4 → Prop) [∀ i, Decidable (P i)] : Decidable (∃ i, P i) :=
  decidable_of_iff (P 0 ∨ P 1 ∨ P 2 ∨ P 3)
    ⟨fun h => by rcases h with h | h | h | h <;> exact ⟨_, h⟩, fun ⟨i, h⟩ => by
      match i, h with
      | 0, h => exact .inl h
      | 1, h => exact .inr (.inl h)
      | 2, h => exact .inr (.inr (.inl h))
      | 3, h => exact .inr (.inr (.inr h))⟩

theorem spider_corner : ¬ Corner spider := by
  have : ∀ a b c d : Bool, ∀ i j k : Fin 4, ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      spider (bits a b c d) ∧ spider (flip (bits a b c d) i) ∧ spider (flip (bits a b c d) j) ∧
      spider (flip (bits a b c d) k) ∧ spider (flip (flip (bits a b c d) i) j) ∧
      spider (flip (flip (bits a b c d) i) k) ∧ spider (flip (flip (bits a b c d) j) k) ∧
      ¬ spider (flip (flip (flip (bits a b c d) i) j) k)) := by decide
  rintro ⟨v, i, j, k, h⟩
  rw [bits_eta v] at h
  exact this _ _ _ _ i j k h

/-- Turn off switch 3. -/
def low (v : Fin 4 → Bool) : Fin 4 → Bool := bits (v 0) (v 1) (v 2) false

theorem spider_simple : Simple (rule spider) spider := by
  have steps : ∀ (P : (Fin 4 → Bool) → (Fin 4 → Bool) → Prop),
      (∀ a b c d : Bool, ∀ i : Fin 4, P (bits a b c d) (flip (bits a b c d) i)) →
      ∀ x y, (rule spider).step x y → P x y := by
    rintro P h x y ⟨i, rfl⟩
    rw [bits_eta x]
    exact h _ _ _ _ i
  have inner : Simple (rule spider) fun v => spider v ∧ v 3 = false := by
    have center : Simple (rule spider) fun v => v = bits false false false false := .point rfl fun _ h => h
    refine center.push (fun x h => by rw [h]; decide) (fun _ => bits false false false false)
      (fun _ _ => rfl) (fun x h => ?_) fun x y h h' m => ?_
    · have : ∀ a b c : Bool, spider (bits a b c false) → bits false false false false = bits a b c false ∨
          ∃ i, bits false false false false = flip (bits a b c false) i := by decide
      have e := bits_eta x
      rw [h.2] at e
      rw [e] at h ⊢
      exact this _ _ _ h.1
    · refine .inl ⟨rfl, ?_⟩
      have := steps (fun x y => (spider x ∧ x 3 = false) → (spider y ∧ y 3 = false) →
        bits false false false false = x ∨ bits false false false false = y) (by decide) x y m h h'
      exact this
  refine inner.push (fun _ h => h.1) low (fun x h => ?_) (fun x h => ?_) fun x y h h' m => ?_
  · have : ∀ a b c d : Bool, spider (bits a b c d) → spider (low (bits a b c d)) ∧
        low (bits a b c d) 3 = false := by decide
    rw [bits_eta x] at h ⊢
    exact this _ _ _ _ h
  · have : ∀ a b c d : Bool, spider (bits a b c d) → low (bits a b c d) = bits a b c d ∨
        ∃ i, low (bits a b c d) = flip (bits a b c d) i := by decide
    rw [bits_eta x] at h ⊢
    exact this _ _ _ _ h
  · have := steps (fun x y => spider x → spider y → (low x = low y ∧ (low x = x ∨ low y = y)) ∨
      (low x = x ∧ low y = y)) (by decide) x y m h h'
    exact this.imp id .inl

theorem spider_joined (v w : Fin 4 → Bool) (hv : spider v) (hw : spider w) : Joined spider v w :=
  spider_simple.joined hv hw

/-- The first three switches have one wall each. It contains the setting 0000. -/
theorem spider_one (i : Fin 4) (h : (i == 3) = false) (W W' : Wall spider i) : W = W' := by
  have near : ∀ a b c d : Bool, ∀ i : Fin 4, (i == 3) = false → spider (bits a b c d) →
      spider (flip (bits a b c d) i) → bits a b c d = bits false false false false ∨
        flip (bits a b c d) i = bits false false false false := by decide
  have mid : ∀ W : Wall spider i, W.1.set (bits false false false false) := by
    intro W
    obtain ⟨v, hv⟩ := W.some
    have ins := W.inside hv
    have t := W.turn hv
    rw [bits_eta v] at hv ins t
    rcases near _ _ _ _ i h ins.1 (ins.2 rfl) with e | e
    · rw [e] at hv; exact hv
    · rw [e] at t; exact t
  exact Subtype.ext (Place.same (W.2.trans W'.2.symm) (mid W) (mid W'))

/-- The last switch has three walls. -/
theorem spider_three : ∃ W : Listing (Wall spider 3), W.all.length = 3 := by
  let wall : ∀ v, Inside spider 3 true v → Wall spider 3 := fun v h => ⟨.of 3 true v h, rfl⟩
  have h0 : Inside spider 3 true (bits true false false false) := ⟨by decide, fun _ => by decide⟩
  have h1 : Inside spider 3 true (bits false true false false) := ⟨by decide, fun _ => by decide⟩
  have h2 : Inside spider 3 true (bits false false true false) := ⟨by decide, fun _ => by decide⟩
  -- along a wall of switch 3 the first three switches rest
  have rest : ∀ a b c d : Bool, ∀ j : Fin 4, spider (bits a b c d) → spider (flip (bits a b c d) 3) →
      spider (flip (bits a b c d) j) → spider (flip (flip (bits a b c d) j) 3) → j = 3 := by decide
  have same : ∀ {v w}, Reach spider 3 true v w → low v = low w := by
    intro v w ⟨l, p, n, e⟩
    clear n
    subst e
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [ih p.2, flips_cons]
      have q := p.2.stop
      have q' := p.1
      generalize flips v l = z at *
      have q2 := q.2 rfl
      have q3 := q'.2 rfl
      have q1 := q.1
      have q4 := q'.1
      have e : j = 3 := by
        rw [bits_eta z] at q1 q2 q3 q4
        exact rest _ _ _ _ j q1 q2 q4 q3
      rw [e]
      have off : ∀ k : Fin 4, k ≠ 3 → z k = flip z 3 k := fun k ne => (flip_other z ne).symm
      exact bits_ext ⟨off 0 (by decide), off 1 (by decide), off 2 (by decide), rfl⟩
  have differ : ∀ {v w} (h : Inside spider 3 true v) (h' : Inside spider 3 true w), low v ≠ low w →
      wall v h ≠ wall w h' := by
    intro v w h h' ne e
    have m : (wall v h).1.set w := by rw [e]; exact Place.of_set h'
    exact ne (same m)
  refine ⟨⟨[wall _ h0, wall _ h1, wall _ h2], ?_, fun W => ?_⟩, rfl⟩
  · refine List.nodup_cons.2 ⟨fun m => ?_, List.nodup_cons.2 ⟨fun m => ?_, by simp⟩⟩
    · rcases List.mem_cons.1 m with m | m
      · exact differ h0 h1 (by decide) m
      · exact differ h0 h2 (by decide) (List.mem_singleton.1 m)
    · exact differ h1 h2 (by decide) (List.mem_singleton.1 m)
  · have near : ∀ a b c d : Bool, spider (bits a b c d) → spider (flip (bits a b c d) 3) →
        low (bits a b c d) = bits true false false false ∨ low (bits a b c d) = bits false true false false ∨
          low (bits a b c d) = bits false false true false := by decide
    obtain ⟨v, hv⟩ := W.some
    have lowered : W.1.set (low v) := by
      have t := W.turn hv
      by_cases e : v 3 = false
      · have : low v = v := bits_ext ⟨rfl, rfl, rfl, e.symm⟩
        rw [this]; exact hv
      · have off : ∀ k : Fin 4, k ≠ 3 → v k = flip v 3 k := fun k ne => (flip_other v ne).symm
        have : low v = flip v 3 := bits_ext ⟨off 0 (by decide), off 1 (by decide), off 2 (by decide), by
          rw [flip_same]; revert e; cases v 3 <;> simp [low, bits]⟩
        rw [this]; exact t
    have ins := W.inside hv
    have q1 := ins.1
    have q2 := ins.2 rfl
    rw [bits_eta v] at q1 q2 lowered
    have hit : ∀ {w} (h : Inside spider 3 true w), W.1.set w → W = wall w h := fun h m =>
      Subtype.ext (Place.same W.2 m (Place.of_set h))
    rcases near _ _ _ _ q1 q2 with e | e | e <;> rw [e] at lowered
    · rw [hit h0 lowered]; simp
    · rw [hit h1 lowered]; simp
    · rw [hit h2 lowered]; simp

/-- **The example.** The rule has no corner and all its closed walks can be shrunk. The machine with a
single hidden part, for the last switch, plays it, and this part has seven positions. No machine whose
parts all have two positions shows the rule, whatever its hidden parts and its conditions on pairs
are. -/
theorem spider_example : ¬ Corner spider ∧ LoopFree (rule spider) ∧
    Same (machine spider fun i => i == 3).table (rule spider) look ∧
    (∃ P : Listing ((machine spider fun i => i == 3).At (.inr ⟨3, rfl⟩)), P.all.length = 7) ∧
    ∀ (K : Type) (fits : K → K → Bool → Bool → Prop) (e : Fin 4 → K),
      ¬ ∀ v, spider v ↔ ∃ s : K → Bool, (plates fits).table.ok s ∧ (fun i => s (e i)) = v := by
  have loops : LoopFree (rule spider) := fun x a w => spider_simple.flat w (.stop w.first)
  have four : Listing (Fin 4) := ⟨[0, 1, 2, 3], by decide, by decide⟩
  have ok : spider (bits false false false false) := by decide
  refine ⟨spider_corner, loops, ?_, ?_, fun K fits e h => ?_⟩
  · exact (fewer_parts four spider_corner loops ⟨_, ok⟩ spider_joined _ spider_one).1
  · obtain ⟨W, three⟩ := spider_three
    let c : Piece spider := ⟨Joined spider (bits false false false false), _, ok, rfl⟩
    have single : ∀ d, d ∈ [c] := fun d =>
      List.mem_singleton.2 (Piece.same (spider_joined _ _ d.root_ok c.root_ok))
    obtain ⟨P, h⟩ := places_count spider_corner loops 3 W ⟨[c], by simp, single⟩
    exact ⟨P, by rw [h, three]; rfl⟩
  · have := (two_positions h).1 (bits true false false true) (bits false true false true)
      (bits false false true true) (by decide) (by decide) (by decide)
    revert this
    decide

end MedianMachine
