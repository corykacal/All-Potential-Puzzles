-- WORK IN PROGRESS: 0 sorry left
-- Done: `tight`, the machine plays the rule exactly and keeps the loops. Open: counts of places, straight bars, fewer parts, final statements and header.
import CurvatureRule
import BranchedTracks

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
    intro y u u' v v' w e p p' m h k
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
    intro y u u' v v' w e p p' m h k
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
    intro y' u u' v v' w e p p' m h k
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
        have rz' := rz
        rw [flip_comm] at rz'
        have pz : Path R o (j0 :: i0 :: u) := (p.cons ry).cons rz
        have pz' : Path R o (i0 :: j0 :: u) := (p.cons ru).cons rz'
        have := Meets.cons hR (p.cons ru) (Meets.cons hR p m j0) i0
        exact Meets.reads (u := j0 :: i0 :: u) hR w e2.symm pz (sq.trans hR pz this) h k

/-- The positions of a word, in the order of the walk. -/
def trail (o : ι → Bool) : List ι → List (ι → Bool)
  | [] => []
  | i :: a => trail o a ++ [flip (flips o a) i]

theorem trail_walk : ∀ {a : List ι}, Path R o a → Walk (rule R) o (trail o a) (flips o a)
  | [], h => .stop h
  | i :: a, h => (trail_walk h.2).append (.move h.2.stop ⟨i, rfl⟩ (.stop h.1))

theorem trail_reads (o : ι → Bool) : ∀ (a : List ι) {s v}, Reads o a s v →
    Reads o [] (trail o a ++ s) v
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

/-- The value `b` of switch `i` fits the place `p` of the hidden part `j`. The only condition is
on the hidden part of the same switch. When it is at a region, the switch has the value that it has
in this region. -/
def Shows {R : (ι → Bool) → Prop} {j : ι} (i : ι) (b : Bool) (p : Place R j) : Prop :=
  i = j → p.free = false → ∀ w, p.set w → w i = b

/-- Two places have a common point in the complex. They have a common setting, and if both are walls
then both switches can be changed together at this setting. -/
def Meet {R : (ι → Bool) → Prop} {i j : ι} (p : Place R i) (q : Place R j) : Prop :=
  ∃ w, p.set w ∧ q.set w ∧ (p.free = true → q.free = true → R (flip (flip w i) j))

/-- A region and a wall beside it. -/
def Beside {R : (ι → Bool) → Prop} {i : ι} (p q : Place R i) : Prop :=
  p.free ≠ q.free ∧ ∃ w, p.set w ∧ q.set w

/-- The machine. The part `inl i` is switch `i` with two positions. The part `inr i` is hidden and
moves between the regions and the walls of switch `i`. All conditions concern two parts. -/
def machine (R : (ι → Bool) → Prop) : Machine (ι ⊕ ι) where
  At
    | .inl _ => Bool
    | .inr i => Place R i
  near
    | .inl _ => fun a b => b ≠ a
    | .inr _ => Beside
  fits
    | .inl _, .inl _ => fun _ _ => True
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
abbrev Pose (R : (ι → Bool) → Prop) : Type := ∀ k, (machine R).At k

/-- What the switches show. -/
def look {R : (ι → Bool) → Prop} (p : Pose R) : ι → Bool := fun i => p (.inl i)

/-- The places of the hidden parts. -/
def hid {R : (ι → Bool) → Prop} (p : Pose R) : ∀ i, Place R i := fun i => p (.inr i)

/-- The pose with given switches and hidden parts. -/
def pose {R : (ι → Bool) → Prop} (v : ι → Bool) (h : ∀ i, Place R i) : Pose R
  | .inl i => v i
  | .inr i => h i

/-- All places contain the setting `v`, and the walls among them cross there. -/
structure Good {R : (ι → Bool) → Prop} (h : ∀ i, Place R i) (v : ι → Bool) : Prop where
  ok : R v
  mem : ∀ i, (h i).set v
  pair : ∀ i j, i ≠ j → (h i).free = true → (h j).free = true → R (flip (flip v i) j)

section Poses

variable {R : (ι → Bool) → Prop} {h : ∀ i, Place R i} {v w : ι → Bool} {i j k : ι}

/-- A switch whose hidden part is at a wall can be changed, and nothing else has to move. -/
theorem Good.turn (hR : ¬ Corner R) (g : Good h v) (f : (h i).free = true) : Good h (flip v i) := by
  have ri : R (flip v i) := ((h i).inside (g.mem i)).2 f
  refine ⟨ri, fun j => ?_, fun j k jk fj fk => ?_⟩
  · refine (h j).move (g.mem j) ⟨ri, fun e => ?_⟩ fun e h' => ?_
    · by_cases ij : i = j
      · subst ij; rw [flip_flip]; exact g.ok
      · exact g.pair i j ij f e
    · subst h'; rw [e] at f; exact absurd f (by decide)
  · by_cases ij : i = j
    · subst ij
      rw [flip_flip]
      exact ((h k).inside (g.mem k)).2 fk
    · by_cases ik : i = k
      · subst ik
        rw [flip_comm v, flip_flip]
        exact ((h j).inside (g.mem j)).2 fj
      · exact full hR ij ik jk g.ok ri (((h j).inside (g.mem j)).2 fj)
          (((h k).inside (g.mem k)).2 fk) (g.pair i j ij f fj) (g.pair i k ik f fk) (g.pair j k jk fj fk)

/-- Changing only switches whose hidden parts are at walls keeps everything in order. -/
theorem Good.turns (hR : ¬ Corner R) : ∀ (l : List ι) {w : ι → Bool}, Good h w →
    (∀ i, v i ≠ w i → (h i).free = true ∧ i ∈ l) → Good h v
  | [], w, g, d => by
    have e : v = w := funext fun i => Classical.byContradiction fun ne =>
      absurd (d i ne).2 (List.not_mem_nil i)
    rw [e]; exact g
  | i :: l, w, g, d => by
    by_cases ne : v i ≠ w i
    · refine Good.turns hR l (g.turn hR (d i ne).1) fun j nj => ?_
      by_cases ji : j = i
      · subst ji
        rw [flip_same] at nj
        revert nj ne
        cases v j <;> cases w j <;> simp
      · rw [flip_other _ ji] at nj
        exact ⟨(d j nj).1, (List.mem_cons.1 (d j nj).2).resolve_left ji⟩
    · refine Good.turns hR l g fun j nj => ⟨(d j nj).1, (List.mem_cons.1 (d j nj).2).resolve_left ?_⟩
      intro e
      subst e
      exact ne nj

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

/-- **The hidden parts show a cube.** When the places of the hidden parts meet in pairs, they have a
common point in the complex. -/
theorem good_of_pairs (hR : ¬ Corner R) (free : LoopFree (rule R)) (some : ∃ v, R v)
    (l : List ι) (all : ∀ i, i ∈ l) (m : ∀ i j, Meet (h i) (h j)) : ∃ v, Good h v := by
  obtain ⟨v, rv, hv⟩ := common hR free (fun i => (h i).set) (fun i => (h i).block hR)
    (fun i j => let ⟨w, a, b, _⟩ := m i j; ⟨w, a, b⟩) some l
  refine ⟨v, rv, fun i => hv i (all i), fun i j ij fi fj => ?_⟩
  obtain ⟨w, a, b, c⟩ := m i j
  exact cross_all hR free ij fi fj a b (hv i (all i)) (hv j (all j)) (c fi fj)

/-- **The legal poses.** A pose is legal exactly when the switches show an allowed setting, every
hidden part is at the region or at a wall of this setting, and the walls cross there. -/
theorem legal_iff (hR : ¬ Corner R) (free : LoopFree (rule R)) (some : ∃ v, R v)
    (l : List ι) (all : ∀ i, i ∈ l) (p : Pose R) :
    (machine R).table.ok p ↔ Good (hid p) (look p) := by
  constructor
  · intro o
    obtain ⟨w, g⟩ := good_of_pairs (h := hid p) hR free some l all fun i j => o (.inr i) (.inr j)
    refine g.turns hR l fun i ne => ⟨?_, all i⟩
    cases f : (hid p i).free with
    | true => rfl
    | false =>
      have : Shows i (look p i) (hid p i) := o (.inl i) (.inr i)
      exact absurd (this rfl f w (g.mem i)).symm ne
  · intro g k l
    have sh : ∀ i j, Shows i (look p i) (hid p j) := by
      intro i j ij f w hw
      subst ij
      exact (hid p i).value f (g.mem i) hw
    cases k with
    | inl i =>
      cases l with
      | inl j => trivial
      | inr j => exact sh i j
    | inr i =>
      cases l with
      | inl j => exact sh j i
      | inr j =>
        refine ⟨look p, g.mem i, g.mem j, fun fi fj => ?_⟩
        by_cases ij : i = j
        · subst ij
          rw [flip_flip]; exact g.ok
        · exact g.pair i j ij fi fj

end Poses

open Classical in
/-- Move the hidden part `i` to the region of the shown setting. -/
noncomputable def shut {R : (ι → Bool) → Prop} (i : ι) (p : Pose R) : Pose R :=
  if r : R (look p) then
    pose (look p) fun j => if j = i then .of j false (look p) ⟨r, fun e => absurd e (by decide)⟩
      else hid p j
  else p

/-- Change switch `i` and nothing else. -/
def turnOver {R : (ι → Bool) → Prop} (i : ι) (p : Pose R) : Pose R := pose (flip (look p) i) (hid p)

/-- Everything that has to hold for the theorem: no seven-of-eight corner, simply connected pieces,
at least one allowed setting and finitely many switches. -/
structure Tame (R : (ι → Bool) → Prop) (l : List ι) : Prop where
  corner : ¬ Corner R
  free : LoopFree (rule R)
  some : ∃ v, R v
  all : ∀ i, i ∈ l

section Moves

variable {R : (ι → Bool) → Prop} {l : List ι} {v w : ι → Bool} {i j k : ι} {p q : Pose R}

theorem pose_ext (h : look p = look q) (k : ∀ i, hid p i = hid q i) : p = q := by
  funext x
  cases x with
  | inl i => exact congrFun h i
  | inr i => exact k i

@[simp] theorem look_pose (v : ι → Bool) (h : ∀ i, Place R i) : look (pose v h) = v := rfl

@[simp] theorem hid_pose (v : ι → Bool) (h : ∀ i, Place R i) : hid (pose v h) = h := rfl

theorem legal (T : Tame R l) : (machine R).table.ok p ↔ Good (hid p) (look p) :=
  legal_iff T.corner T.free T.some l T.all p

theorem flip_ne (v : ι → Bool) (i : ι) : flip v i ≠ v := fun e => by
  have := congrFun e i
  rw [flip_same] at this
  cases h : v i <;> rw [h] at this <;> exact absurd this (by decide)

theorem turn_switch : (machine R).Turn (.inl i) p q ↔ look q = flip (look p) i ∧ hid q = hid p := by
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

theorem turn_hidden : (machine R).Turn (.inr i) p q ↔
    Beside (hid p i) (hid q i) ∧ look q = look p ∧ ∀ j, j ≠ i → hid q j = hid p j := by
  constructor
  · intro ⟨a, b⟩
    exact ⟨a, funext fun j => b (.inl j) (by simp), fun j ne => b (.inr j) fun e => ne (Sum.inr.inj e)⟩
  · intro ⟨a, b, c⟩
    refine ⟨a, fun k ne => ?_⟩
    cases k with
    | inl j => exact congrFun b j
    | inr j => exact c j fun e => ne (congrArg _ e)

theorem Good.room (g : Good (hid p) (look p)) : Inside R i false (look p) :=
  ⟨g.ok, fun e => absurd e (by decide)⟩

theorem shut_look (i : ι) (p : Pose R) : look (shut i p) = look p := by
  by_cases r : R (look p)
  · rw [shut, dif_pos r]; rfl
  · rw [shut, dif_neg r]

theorem shut_same (g : Good (hid p) (look p)) :
    hid (shut i p) i = .of i false (look p) g.room := by
  rw [shut, dif_pos g.ok, hid_pose, if_pos rfl]

theorem shut_other (ne : j ≠ i) (p : Pose R) : hid (shut i p) j = hid p j := by
  by_cases r : R (look p)
  · rw [shut, dif_pos r, hid_pose, if_neg ne]
  · rw [shut, dif_neg r]

theorem shut_fix (g : Good (hid p) (look p)) (f : (hid p i).free = false) : shut i p = p := by
  refine pose_ext (shut_look i p) fun j => ?_
  by_cases h : j = i
  · subst h
    rw [shut_same g]
    exact Place.same f.symm (Place.of_set g.room) (g.mem j)
  · exact shut_other h p

theorem shut_turn (g : Good (hid p) (look p)) (f : (hid p i).free = true) :
    (machine R).Turn (.inr i) p (shut i p) := by
  refine turn_hidden.2 ⟨?_, shut_look i p, fun j ne => shut_other ne p⟩
  rw [shut_same g]
  refine ⟨?_, look p, g.mem i, Place.of_set g.room⟩
  rw [f]
  exact fun e : true = false => absurd e (by decide)

theorem shut_free (g : Good (hid p) (look p)) : (hid (shut i p) i).free = false := by
  rw [shut_same g]; rfl

theorem shut_good (g : Good (hid p) (look p)) : Good (hid (shut i p)) (look (shut i p)) := by
  have key : ∀ j, (hid (shut i p) j).free = true → hid (shut i p) j = hid p j := by
    intro j f
    by_cases h : j = i
    · subst h; rw [shut_free g] at f; exact absurd f (by decide)
    · exact shut_other h p
  rw [shut_look]
  refine ⟨g.ok, fun j => ?_, fun j k jk fj fk => ?_⟩
  · by_cases h : j = i
    · subst h; rw [shut_same g]; exact Place.of_set g.room
    · rw [shut_other h]; exact g.mem j
  · rw [key j fj] at fj
    rw [key k fk] at fk
    exact g.pair j k jk fj fk

/-- The pose over `v` in which the hidden parts of the switches in `F` are at walls. -/
def frame (F : ι → Bool) (v : ι → Bool) (h : ∀ j, Inside R j (F j) v) : Pose R :=
  pose v fun j => .of j (F j) v (h j)

theorem frame_good {F : ι → Bool} (r : R v) (h : ∀ j, Inside R j (F j) v)
    (c : ∀ i j, i ≠ j → F i = true → F j = true → R (flip (flip v i) j)) :
    Good (hid (frame F v h)) (look (frame F v h)) :=
  ⟨r, fun j => Place.of_set (h j), c⟩

/-- The legal poses over `v` in which the hidden parts of the switches in `F` are at walls, and all
the other ones of a list `l` are at regions. -/
def Fan (F : ι → Bool) (v : ι → Bool) (l : List ι) (p : Pose R) : Prop :=
  Good (hid p) (look p) ∧ look p = v ∧ (∀ j, F j = true → (hid p j).free = true) ∧
    ∀ j, j ∈ l → (hid p j).free = F j

/-- Each of these sets is connected and has no loops. The hidden parts can be moved to their regions
one after the other. -/
theorem fan_simple {F : ι → Bool} (r : R v) (h : ∀ j, Inside R j (F j) v)
    (c : ∀ i j, i ≠ j → F i = true → F j = true → R (flip (flip v i) j)) :
    ∀ (rest l : List ι), (∀ i, i ∈ rest ∨ i ∈ l) → Simple (machine R).table (Fan F v l)
  | [], l, all => by
    have all : ∀ i, i ∈ l := fun i => (all i).resolve_left (List.not_mem_nil i)
    refine .point (t := frame F v h) ⟨frame_good r h c, rfl, fun _ f => f, fun _ _ => rfl⟩ ?_
    intro p ⟨g, e, _, a⟩
    subst e
    exact pose_ext rfl fun i => Place.same (a i (all i)) (g.mem i) (Place.of_set (h i))
  | i :: rest, l, all => by
    have ih := fan_simple r h c rest (i :: l) fun j => by
      rcases all j with m | m
      · rcases List.mem_cons.1 m with e | m
        · exact .inr (by rw [e]; exact List.mem_cons_self _ _)
        · exact .inl m
      · exact .inr (List.mem_cons_of_mem _ m)
    cases fi : F i with
    | true =>
      refine ih.congr fun p => ⟨fun ⟨a, b, d, e⟩ => ⟨a, b, d, fun j m => e j (List.mem_cons_of_mem _ m)⟩,
        fun ⟨a, b, d, e⟩ => ⟨a, b, d, fun j m => ?_⟩⟩
      rcases List.mem_cons.1 m with e' | m
      · rw [e', fi]; exact d i fi
      · exact e j m
    | false =>
      refine ih.push (fun p ⟨a, b, d, e⟩ => ⟨a, b, d, fun j m => e j (List.mem_cons_of_mem _ m)⟩)
        (shut i) (fun p ⟨g, b, d, e⟩ => ?_) (fun p ⟨g, _⟩ => ?_) fun p q ⟨g, b, _⟩ ⟨g', b', _⟩ m => ?_
      · have ne : ∀ j, F j = true → j ≠ i := fun j f e => by
          rw [e, fi] at f; exact absurd f (by decide)
        refine ⟨shut_good g, (shut_look i p).trans b, fun j f => ?_, fun j m => ?_⟩
        · rw [shut_other (ne j f)]; exact d j f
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
          by_cases ji : j = i
          · subst ji
            left
            constructor
            · refine pose_ext (by rw [shut_look, shut_look, t.2.1]) fun k => ?_
              by_cases kj : k = j
              · subst kj
                refine Place.same (v := look p) (by rw [shut_free g, shut_free g']) ?_ ?_
                · rw [shut_same g]; exact Place.of_set _
                · rw [shut_same g', ← t.2.1]; exact Place.of_set _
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
                · subst ki
                  refine Place.same (v := look p) (by rw [shut_free g, shut_free g']) ?_ ?_
                  · rw [shut_same g', ← t.2.1]; exact Place.of_set _
                  · rw [shut_same g]; exact Place.of_set _
                · rw [shut_other ki, shut_other ki, t.2.2 k kj]

end Moves

section Main

variable {R : (ι → Bool) → Prop} {l : List ι} {v w : ι → Bool} {i j k : ι} {p q : Pose R}

theorem turnOver_turn (i : ι) (p : Pose R) : (machine R).Turn (.inl i) p (turnOver i p) :=
  turn_switch.2 ⟨rfl, rfl⟩

theorem turnOver_eq (m : (machine R).Turn (.inl i) p q) : q = turnOver i p :=
  let ⟨a, b⟩ := turn_switch.1 m
  pose_ext a fun j => congrFun b j

theorem turnOver_good (T : Tame R l) (g : Good (hid p) (look p)) (f : (hid p i).free = true) :
    Good (hid (turnOver i p)) (look (turnOver i p)) := g.turn T.corner f

/-- A switch can only move while its hidden part is at a wall. -/
theorem free_of_turn (m : (machine R).Turn (.inl i) p q) (g : Good (hid p) (look p))
    (g' : Good (hid q) (look q)) : (hid p i).free = true := by
  obtain ⟨a, b⟩ := turn_switch.1 m
  cases f : (hid p i).free with
  | true => rfl
  | false =>
    have h := g'.mem i
    rw [b, a] at h
    have := (hid p i).value f (g.mem i) h
    rw [flip_same] at this
    cases e : look p i <;> rw [e] at this <;> exact absurd this (by decide)

/-- Only switch `i`. -/
def only (i : ι) : ι → Bool := fun j => j == i

theorem only_eq (e : only i j = true) : j = i := by simpa [only] using e

theorem only_self (i : ι) : only i i = true := by simp [only]

theorem either {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact .inr h
  · exact .inl rfl

theorem nope {C : Prop} (e : false = true) : C := absurd e (by decide)

/-- **The machine plays the rule.** -/
theorem tight (T : Tame R l) : Tight (machine R).table (rule R) look where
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
    have := fan_simple (F := fun _ => false) r (fun _ => ⟨r, fun e => nope e⟩)
      (fun _ _ _ e => nope e) l [] fun i => .inl (T.all i)
    refine this.congr fun p => ⟨fun h => ⟨(legal T).2 h.1, h.2.1⟩, fun h => ⟨(legal T).1 h.1, h.2, ?_, ?_⟩⟩
    · exact fun _ e => nope e
    · exact fun j m => absurd m (List.not_mem_nil j)
  edge := by
    rintro v _ r r' ⟨i, rfl⟩
    have hF : ∀ j, Inside R j (only i j) v := fun j => ⟨r, fun e => by rw [only_eq e]; exact r'⟩
    have g := frame_good r hF fun a b ne e e' =>
      absurd ((only_eq e).trans (only_eq e').symm) ne
    have f : (hid (frame (only i) v hF) i).free = true := only_self i
    exact ⟨_, turnOver i (frame (only i) v hF), ⟨(legal T).2 g, rfl⟩,
      ⟨(legal T).2 (turnOver_good T g f), rfl⟩, ⟨_, turnOver_turn i _⟩⟩
  ladder := by
    rintro v _ x x' z z' ⟨i, rfl⟩ c d
    have cut : ∀ {x x'}, Cross (machine R).table look v (flip v i) x x' →
        x' = turnOver i x ∧ (hid x i).free = true := by
      intro x x' c
      obtain ⟨k, m⟩ := c.step
      have ex := c.start.2
      have ex' := c.stop.2
      cases k with
      | inr j =>
        rw [(turn_hidden.1 m).2.1, ex] at ex'
        exact absurd ex'.symm (flip_ne v i)
      | inl j =>
        have := (turn_switch.1 m).1
        rw [ex', ex] at this
        have ij := flip_inj this
        subst ij
        exact ⟨turnOver_eq m, free_of_turn m ((legal T).1 c.start.1) ((legal T).1 c.stop.1)⟩
    obtain ⟨rfl, fx⟩ := cut c
    obtain ⟨rfl, fz⟩ := cut d
    have r : R v := c.start.2 ▸ ((legal T).1 c.start.1).ok
    have r' : R (flip v i) := ((legal T).1 c.stop.1).ok |> fun h => by
      have e : look (turnOver i x) = flip v i := c.stop.2
      rwa [e] at h
    have hF : ∀ j, Inside R j (only i j) v := fun j => ⟨r, fun e => by rw [only_eq e]; exact r'⟩
    have S := fan_simple r hF (fun a b ne e e' =>
      absurd ((only_eq e).trans (only_eq e').symm) ne) l [] fun i => .inl (T.all i)
    have inF : ∀ {x}, (machine R).table.ok x → look x = v → (hid x i).free = true →
        Fan (only i) v [] x := fun o e f =>
      ⟨(legal T).1 o, e, fun j m => by rw [only_eq m]; exact f, fun j m => absurd m (List.not_mem_nil j)⟩
    obtain ⟨a, w⟩ := S.joined (inF c.start.1 c.start.2 fx) (inF d.start.1 d.start.2 fz)
    refine ladder_of_walk (K := Fan (only i) v []) (turnOver i) (fun x h => ?_) (fun x z h h' m => ?_) w
    · have f := h.2.2.1 i (only_self i)
      exact ⟨⟨(legal T).2 h.1, h.2.1⟩, ⟨(legal T).2 (turnOver_good T h.1 f), by
        show flip (look x) i = _; rw [h.2.1]⟩, ⟨_, turnOver_turn i x⟩⟩
    · obtain ⟨k, m⟩ := m
      cases k with
      | inl j =>
        have := (turn_switch.1 m).1
        rw [h.2.1, h'.2.1] at this
        exact absurd this.symm (flip_ne v j)
      | inr j =>
        have t := turn_hidden.1 m
        refine ⟨.inl i, .inr j, by simp, turnOver_turn i x, turn_hidden.2 ⟨t.1, ?_, t.2.2⟩, m,
          turnOver_turn i z⟩
        show flip (look z) i = flip (look x) i
        rw [t.2.1]
  up := by
    rintro v y z u r ry rz ru ⟨i, j, ne, rfl, rfl, rfl, _⟩
    have hF : ∀ k, Inside R k (only i k || only j k) v := fun k => ⟨r, fun e => by
      rcases either e with e | e
      · rw [only_eq e]; exact ry
      · rw [only_eq e]; exact ru⟩
    have rz' : R (flip (flip v i) j) := rz
    have g := frame_good (F := fun k => only i k || only j k) r hF fun a b ne' e e' => by
      rcases either e with e | e <;> rcases either e' with e' | e' <;>
        rw [only_eq e, only_eq e']
      · exact absurd ((only_eq e).trans (only_eq e').symm) ne'
      · exact rz'
      · rw [flip_comm]; exact rz'
      · exact absurd ((only_eq e).trans (only_eq e').symm) ne'
    generalize hx : frame (fun k => only i k || only j k) v hF = x at g
    have lx : look x = v := by rw [← hx]; rfl
    have fi : (hid x i).free = true := by
      rw [← hx]; show (only i i || only j i) = true; simp [only]
    have fj : (hid x j).free = true := by
      rw [← hx]; show (only i j || only j j) = true; simp [only]
    have gi := turnOver_good T g fi
    have gj := turnOver_good T g fj
    have gij := turnOver_good (i := j) T gi fj
    refine ⟨x, turnOver i x, turnOver j (turnOver i x), turnOver j x, ⟨(legal T).2 g, lx⟩,
      ⟨(legal T).2 gi, ?_⟩, ⟨(legal T).2 gij, ?_⟩, ⟨(legal T).2 gj, ?_⟩, .inl i, .inl j, ?_,
      turnOver_turn i _, turnOver_turn j _, turnOver_turn j _, ?_⟩
    · show flip (look x) i = _; rw [lx]
    · show flip (flip (look x) i) j = _; rw [lx]
    · show flip (look x) j = _; rw [lx]
    · exact fun e => ne (Sum.inl.inj e)
    · exact turn_switch.2 ⟨flip_comm _ i j, rfl⟩

end Main

end MedianMachine
