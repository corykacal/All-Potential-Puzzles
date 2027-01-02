-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `Unwind.lean`.
-/

namespace IdleLoop

open Unwind

section Words

variable {α : Type} {ind : α → α → Prop} [DecidableRel ind] [DecidableEq α]

/-- A letter that is found in `x ++ y` but not in `x` passes all of `x` and is found in `y`. -/
theorem pull_beyond {a : α} : ∀ {x y v : List α}, pull ind a (x ++ y) = some v →
    pull ind a x = none → (∀ b, b ∈ x → ind a b) ∧ ∃ y', pull ind a y = some y' ∧ v = x ++ y'
  | [], _, v, h, _ => ⟨fun _ k => (List.not_mem_nil _ k).elim, v, h, rfl⟩
  | b :: x, y, v, h, n => by
    by_cases e : b = a
    · subst e; rw [pull_same] at n; cases n
    · by_cases k : ind a b
      · rw [List.cons_append, pull_pass _ e k] at h
        rw [pull_pass _ e k] at n
        cases t : pull ind a (x ++ y) with
        | none => rw [t] at h; cases h
        | some u =>
          rw [t] at h
          have n' : pull ind a x = none := by
            cases s : pull ind a x with
            | none => rfl
            | some _ => rw [s] at n; cases n
          obtain ⟨h1, y', h2, h3⟩ := pull_beyond t n'
          refine ⟨?_, y', h2, ?_⟩
          · intro c hc
            cases hc with
            | head => exact k
            | tail _ hc => exact h1 c hc
          · cases h; rw [h3]; rfl
      · rw [List.cons_append, pull_stop _ e k] at h; cases h

end Words

section Meet

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

omit [DecidableRel com] [DecidableEq G] in
theorem back_append (u v : List (G × Bool)) : back (u ++ v) = back v ++ back u := by
  simp [back]

omit [DecidableRel com] [DecidableEq G] in
theorem back_back (w : List (G × Bool)) : back (back w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [back_cons, back_append, ih]
    show [inv (inv a)] ++ w = a :: w
    rw [inv_inv]; rfl

/-- **The meeting point.** Let two tight plays be made one after the other. Up to exchanges the
first one is `a` and then `c`, the second one is `c` backwards and then `b`, and nothing in `a`
and then `b` cancels. -/
theorem meet (I : Indep com) {v : List (G × Bool)} (hv : Tight com v) :
    ∀ {u : List (G × Bool)}, Tight com u → ∃ a b c : List (G × Bool),
      Swap (free com) u (a ++ c) ∧ Swap (free com) v (back c ++ b) ∧ Tight com (a ++ b)
  | [], _ => ⟨[], v, [], .refl _, .refl _, hv⟩
  | x :: u, hu => by
    have J := free_indep I
    obtain ⟨a, b, c, h1, h2, h3⟩ := meet I hv hu.2
    cases t : pull (free com) (inv x) (a ++ b) with
    | none => exact ⟨x :: a, b, c, .head x h1, h2, t, h3⟩
    | some w =>
      have n : pull (free com) (inv x) a = none :=
        pull_append_none (y := c) (hu.swap I (.head x h1)).1
      obtain ⟨k1, b', k2, k3⟩ := pull_beyond t n
      refine ⟨a, b', x :: c, ?_, ?_, ?_⟩
      · exact (Swap.head x h1).trans (.through a c k1)
      · have := (pull_swap J k2).append_left (back c)
        rw [back_cons, List.append_assoc]
        exact h2.trans this
      · have := (h3.swap I (pull_swap J t)).2
        rwa [k3] at this

end Meet

section Regions

variable {I V E : Type}

/-- The machine `M` in which part `i` may only be at the places `R i`. A play of this machine is a
play of `M` that stays in the region `R`. -/
def within (M : Machine I V E) (R : I → V → Prop) : Machine I V E :=
  { M with own := fun i x => M.own i x ∧ R i x }

variable {M : Machine I V E} {R R1 R2 R3 : I → V → Prop} {p q r : I → V}
variable {u v w : List (Letter I E)}

theorem within_legal : (within M R).Legal p ↔ M.Legal p ∧ ∀ i, R i (p i) :=
  ⟨fun h => ⟨⟨fun i => (h.one i).1, h.two⟩, fun i => (h.one i).2⟩,
    fun h => ⟨fun i => ⟨h.1.one i, h.2 i⟩, h.1.two⟩⟩

theorem within_com : (within M R).com = M.com := rfl

theorem step_within {a : Letter I E} : (within M R).Step p a q ↔ M.Step p a q :=
  ⟨fun h => ⟨h.start, h.stop, h.rest⟩, fun h => ⟨h.start, h.stop, h.rest⟩⟩

theorem play_of_within (h : (within M R).Play p w q) : M.Play p w q := by
  induction h with
  | stop h => exact .stop (within_legal.1 h).1
  | move h k _ ih => exact .move (within_legal.1 h).1 (step_within.1 k) ih

/-- Exchanges keep a play in its region. -/
theorem swap_within (h : Swap (free M.com) u v) (k : (within M R).Play p u q) :
    (within M R).Play p v q := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  exact (Machine.Play.swap (M := within M R) h k).1

/-- Unwinding keeps a play in its region. -/
theorem unwind_within [DecidableEq I] [DecidableEq E] [D : DecidableRel M.com]
    (k : (within M R).Play p u q) : (within M R).Play p (unwind M.com u) q :=
  haveI : DecidableRel (within M R).com := D
  (Machine.Play.unwind k).1

/-- **Three regions.** A region prescribes a set of places for each part. Let a closed play consist
of three pieces, the first inside the first region, the second inside the second and the third
inside the third. If the play can be shrunk to waiting, then some legal pose lies in all three
regions. -/
theorem three_regions (hu : (within M R1).Play p u q) (hv : (within M R2).Play q v r)
    (hw : (within M R3).Play r w p) (h : M.Deform p (u ++ v ++ w) []) :
    ∃ m, M.Legal m ∧ (∀ i, R1 i (m i)) ∧ (∀ i, R2 i (m i)) ∧ ∀ i, R3 i (m i) := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  haveI : DecidableEq E := fun _ _ => Classical.propDecidable _
  haveI : DecidableRel M.com := fun _ _ => Classical.propDecidable _
  have J := com_indep M
  have hu' : (within M R1).Play p (unwind M.com u) q := unwind_within hu
  have hv' : (within M R2).Play q (unwind M.com v) r := unwind_within hv
  have hw' : (within M R3).Play p (unwind M.com (back w)) r := unwind_within hw.back
  obtain ⟨a, b, c, h1, h2, h3⟩ := meet J (unwind_tight J v) (unwind_tight J u)
  have k1 : (within M R1).Play p (a ++ c) q := swap_within h1 hu'
  have k2 : (within M R2).Play q (back c ++ b) r := swap_within h2 hv'
  have s0 : Same M.com (u ++ v ++ w) [] := h.same (within_legal.1 hu.first).1
  have s1 : Same M.com (u ++ v) (back w) := by
    have t1 : Same M.com ((u ++ v ++ w) ++ back w) (u ++ v) := by
      have := (same_back (com := M.com) w).append_left (u ++ v)
      rwa [← List.append_assoc, List.append_nil] at this
    exact t1.symm.trans (s0.append_right (back w))
  have s2 : Same M.com (u ++ v) (a ++ b) := by
    have t1 : Same M.com (u ++ v) (a ++ c ++ v) :=
      ((unwind_same J u).trans h1.same).append_right v
    have t2 : Same M.com (a ++ c ++ v) (a ++ c ++ (back c ++ b)) :=
      ((unwind_same J v).trans h2.same).append_left (a ++ c)
    have t3 : Same M.com (a ++ c ++ (back c ++ b)) (a ++ b) := by
      have := ((same_back (com := M.com) c).append_right b).append_left a
      simpa [List.append_assoc] using this
    exact t1.trans (t2.trans t3)
  have s3 : Swap (free M.com) (unwind M.com (back w)) (a ++ b) := by
    have := unwind_congr J (s1.symm.trans s2)
    rwa [Tight.unwind h3] at this
  have k3 : (within M R3).Play p (a ++ b) r := swap_within s3 hw'
  obtain ⟨m1, a1, c1⟩ := k1.split
  obtain ⟨m2, c2, b2⟩ := k2.split
  obtain ⟨m3, a3, b3⟩ := k3.split
  have e3 : m1 = m3 := (play_of_within a1).unique (play_of_within a3)
  have e2 : m1 = m2 := (play_of_within c1).back.unique (play_of_within c2)
  subst e3
  subst e2
  exact ⟨m1, (within_legal.1 a1.last).1, (within_legal.1 a1.last).2, (within_legal.1 c2.last).2,
    (within_legal.1 a3.last).2⟩

end Regions

/-! ## Switches on a machine -/

section Switches

variable {I V E J : Type}

/-- Switches carried by parts. Switch `j` sits on the part `part j` and shows `on j x` when this
part is at the place `x`. All other parts are hidden. -/
structure Panel (J I V : Type) where
  part : J → I
  on : J → V → Bool

/-- The setting that the switches show. -/
def Panel.read (S : Panel J I V) (p : I → V) : J → Bool := fun j => S.on j (p (S.part j))

/-- `Shows M S p w l q`: the steps `w` are a play of `M` from `p` to `q`, and `l` lists the settings
that appear on the switches one after the other. Steps that change nothing visible leave no entry.
So `l = []` means that the whole play is hidden. -/
inductive Shows (M : Machine I V E) (S : Panel J I V) :
    (I → V) → List (Letter I E) → List (J → Bool) → (I → V) → Prop
  | stop {p} : M.Legal p → Shows M S p [] [] p
  | hidden {p q r a w l} : M.Legal p → M.Step p a q → S.read q = S.read p → Shows M S q w l r →
      Shows M S p (a :: w) l r
  | visible {p q r a w l} : M.Legal p → M.Step p a q → S.read q ≠ S.read p → Shows M S q w l r →
      Shows M S p (a :: w) (S.read q :: l) r

/-- The settings `s` and `t` differ in one switch, the switch `j`. -/
def Flip (j : J) (s t : J → Bool) : Prop := s j ≠ t j ∧ ∀ i, i ≠ j → s i = t i

/-- The machine `M` with the switches `S` realizes the rule `A` exactly. -/
structure Exact (M : Machine I V E) (S : Panel J I V) (A : (J → Bool) → Prop) : Prop where
  /-- Only allowed settings are shown. -/
  sound : ∀ {p}, M.Legal p → A (S.read p)
  /-- Every allowed setting is shown. -/
  shown : ∀ {s}, A s → ∃ p, M.Legal p ∧ S.read p = s
  /-- Two poses that show the same setting are joined by a hidden play. -/
  joined : ∀ {p q}, M.Legal p → M.Legal q → S.read p = S.read q → ∃ w, Shows M S p w [] q
  /-- Every change of one switch between allowed settings can be made from some pose. -/
  flips : ∀ {j s t}, A s → A t → Flip j s t →
    ∃ p a q, M.Legal p ∧ M.Step p a q ∧ M.Legal q ∧ S.read p = s ∧ S.read q = t

/-- While all switches other than `x`, `y` and `z` are as in `c`, exactly one of the eight settings
is forbidden, and this is `c`. -/
structure Corner (A : (J → Bool) → Prop) (c : J → Bool) (x y z : J) : Prop where
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x
  seven : ∀ s, (∀ j, j ≠ x → j ≠ y → j ≠ z → s j = c j) → (A s ↔ s ≠ c)

variable {M : Machine I V E} {S : Panel J I V} {A : (J → Bool) → Prop} {p q r : I → V}
variable {u v w : List (Letter I E)} {l m : List (J → Bool)} {c s t : J → Bool}

theorem Shows.play (h : Shows M S p w l q) : M.Play p w q := by
  induction h with
  | stop h => exact .stop h
  | hidden h k _ _ ih => exact .move h k ih
  | visible h k _ _ ih => exact .move h k ih

theorem Shows.append (h : Shows M S p u l q) (k : Shows M S q v m r) :
    Shows M S p (u ++ v) (l ++ m) r := by
  induction h with
  | stop _ => exact k
  | hidden h s e _ ih => exact .hidden h s e (ih k)
  | visible h s e _ ih => exact .visible h s e (ih k)

/-- The places at which the switches chosen by `D` are as in `c`. -/
def like (S : Panel J I V) (c : J → Bool) (D : J → Prop) : I → V → Prop :=
  fun i x => ∀ j, D j → S.part j = i → S.on j x = c j

theorem like_iff {D : J → Prop} : (∀ i, like S c D i (p i)) ↔ ∀ j, D j → S.read p j = c j :=
  ⟨fun h j d => h _ j d rfl, fun h i j d e => by subst e; exact h j d⟩

/-- A play that shows only settings like `c` at the switches `D` stays in this region. -/
theorem Shows.inside {D : J → Prop} (h : Shows M S p w l q) :
    (∀ s, s ∈ S.read p :: l → ∀ j, D j → s j = c j) → (within M (like S c D)).Play p w q := by
  induction h with
  | stop h =>
    intro k
    exact .stop (within_legal.2 ⟨h, like_iff.2 (k _ (List.mem_cons_self _ _))⟩)
  | hidden h s e _ ih =>
    intro k
    refine .move (within_legal.2 ⟨h, like_iff.2 (k _ (List.mem_cons_self _ _))⟩)
      (step_within.2 s) (ih ?_)
    rw [e]; exact k
  | visible h s _ _ ih =>
    intro k
    exact .move (within_legal.2 ⟨h, like_iff.2 (k _ (List.mem_cons_self _ _))⟩)
      (step_within.2 s) (ih fun t ht => k t (List.mem_cons_of_mem _ ht))

/-- From every pose an exact machine can show the next setting. -/
theorem Exact.go (h : Exact M S A) (hp : M.Legal p) (hs : S.read p = s) (ht : A t) {j : J}
    (f : Flip j s t) : ∃ w q, Shows M S p w [t] q ∧ M.Legal q ∧ S.read q = t := by
  obtain ⟨p', a, q, h1, h2, h3, h4, h5⟩ := h.flips (hs ▸ h.sound hp) ht f
  obtain ⟨w, hw⟩ := h.joined hp h1 (hs.trans h4.symm)
  have ne : S.read q ≠ S.read p' := by
    rw [h4, h5]; intro e; exact f.1 (congrFun e j).symm
  have k := hw.append (.visible h1 h2 ne (.stop h3))
  rw [h5] at k
  exact ⟨_, q, k, h3, h5⟩

theorem Shows.split {n : List (J → Bool)} (h : Shows M S p w n q) : ∀ {l m}, n = l ++ m →
    ∃ u r v, w = u ++ v ∧ Shows M S p u l r ∧ Shows M S r v m q := by
  induction h with
  | @stop p h =>
    intro l m e
    cases l with
    | nil => cases m with
      | nil => exact ⟨[], p, [], rfl, .stop h, .stop h⟩
      | cons _ _ => cases e
    | cons _ _ => cases e
  | @hidden p q r a w n h s e _ ih =>
    intro l m e'
    obtain ⟨u, o, v, e1, h1, h2⟩ := ih e'
    exact ⟨a :: u, o, v, by rw [e1]; rfl, .hidden h s e h1, h2⟩
  | @visible p q r a w n h s e k ih =>
    intro l m e'
    cases l with
    | nil => cases e'; exact ⟨[], p, a :: w, rfl, .stop h, .visible h s e k⟩
    | cons b l =>
      cases e'
      obtain ⟨u, o, v, e1, h1, h2⟩ := ih rfl
      exact ⟨a :: u, o, v, by rw [e1]; rfl, .visible h s e h1, h2⟩

/-- The last setting of a list, or `s` when the list is empty. -/
theorem Shows.end_read (h : Shows M S p w l q) : S.read q = l.getLastD (S.read p) := by
  induction h with
  | stop _ => rfl
  | hidden _ _ e _ ih => rw [ih, e]
  | visible _ _ _ _ ih => rw [ih, List.getLastD_cons]

variable [DecidableEq J]

/-- The setting `c` with the switches in the list `D` turned over. -/
def turn (c : J → Bool) (D : List J) : J → Bool := fun j => if j ∈ D then !c j else c j

theorem turn_same {D : List J} {j : J} (h : ¬ j ∈ D) : turn c D j = c j := if_neg h

theorem turn_other {D : List J} {j : J} (h : j ∈ D) : turn c D j = !c j := if_pos h

/-- Once around `c`: the six settings that differ from `c` in one or two of the switches
`x y z`, in the order in which one change of a switch leads from each to the next. -/
def ring (c : J → Bool) (x y z : J) : List (J → Bool) :=
  [turn c [x, y], turn c [y], turn c [y, z], turn c [z], turn c [z, x], turn c [x]]

/-- **The tour resists.** If a machine never shows `c`, then no closed play that shows the six
settings around `c` can be shrunk to waiting. -/
theorem tour_resists {x y z : J} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (never : ∀ p, M.Legal p → S.read p ≠ c) (hp : S.read p = turn c [x])
    (h : Shows M S p w (ring c x y z) p) : ¬ M.Deform p w [] := by
  intro d
  obtain ⟨u, q, v', e1, h1, h2⟩ := h.split (l := [turn c [x, y], turn c [y]])
    (m := [turn c [y, z], turn c [z], turn c [z, x], turn c [x]]) rfl
  obtain ⟨v, r, w', e2, h2, h3⟩ := h2.split (l := [turn c [y, z], turn c [z]])
    (m := [turn c [z, x], turn c [x]]) rfl
  have hq : S.read q = turn c [y] := by rw [h1.end_read]; rfl
  have hr : S.read r = turn c [z] := by rw [h2.end_read]; rfl
  have k1 := h1.inside (c := c) (D := fun j => j ≠ x ∧ j ≠ y) (by
    intro s hs j hj
    rw [hp] at hs
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact turn_same (by simp [hj.1, hj.2]))
  have k2 := h2.inside (c := c) (D := fun j => j ≠ y ∧ j ≠ z) (by
    intro s hs j hj
    rw [hq] at hs
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact turn_same (by simp [hj.1, hj.2]))
  have k3 := h3.inside (c := c) (D := fun j => j ≠ z ∧ j ≠ x) (by
    intro s hs j hj
    rw [hr] at hs
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact turn_same (by simp [hj.1, hj.2]))
  subst e1
  subst e2
  rw [← List.append_assoc] at d
  obtain ⟨m, hm, r1, r2, r3⟩ := three_regions k1 k2 k3 d
  refine never m hm (funext fun j => ?_)
  by_cases e : j = x
  · subst e; exact like_iff.1 r2 j ⟨xy, zx.symm⟩
  · by_cases f : j = y
    · subst f; exact like_iff.1 r3 j ⟨yz, xy.symm⟩
    · exact like_iff.1 r1 j ⟨e, f⟩

/-- Settings around the corner differ in one switch from the next. -/
theorem flip_turn {D D' : List J} {j : J} (h : (j ∈ D ∧ ¬ j ∈ D') ∨ (¬ j ∈ D ∧ j ∈ D'))
    (k : ∀ i, i ≠ j → (i ∈ D ↔ i ∈ D')) : Flip j (turn c D) (turn c D') := by
  refine ⟨?_, fun i ne => ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [turn_other h1, turn_same h2]; cases c j <;> decide
    · rw [turn_same h1, turn_other h2]; cases c j <;> decide
  · by_cases e : i ∈ D
    · rw [turn_other e, turn_other ((k i ne).1 e)]
    · rw [turn_same e, turn_same fun t => e ((k i ne).2 t)]

theorem Corner.allowed {x y z : J} (k : Corner A c x y z) {D : List J} {j : J}
    (hj : j ∈ D) (h : ∀ i, i ∈ D → i = x ∨ i = y ∨ i = z) : A (turn c D) := by
  refine (k.seven _ fun i h1 h2 h3 => turn_same fun m => ?_).2 fun e => ?_
  · rcases h i m with e | e | e
    · exact h1 e
    · exact h2 e
    · exact h3 e
  · have := congrFun e j
    rw [turn_other hj] at this
    cases t : c j <;> rw [t] at this <;> cases this

omit [DecidableEq J] in
theorem Corner.never {x y z : J} (k : Corner A c x y z) : ¬ A c := fun h =>
  (k.seven c fun _ _ _ _ => rfl).1 h rfl

/-- **The tour exists.** An exact machine for a rule with a corner has a closed play around it. -/
theorem tour_exists {x y z : J} (h : Exact M S A) (k : Corner A c x y z) :
    ∃ p w, S.read p = turn c [x] ∧ Shows M S p w (ring c x y z) p := by
  have xy := k.xy
  have yz := k.yz
  have zx := k.zx
  have a1 : A (turn c [x]) := k.allowed (j := x) (by simp) (by simp)
  have a2 : A (turn c [x, y]) := k.allowed (j := x) (by simp) (by simp)
  have a3 : A (turn c [y]) := k.allowed (j := y) (by simp) (by simp)
  have a4 : A (turn c [y, z]) := k.allowed (j := y) (by simp) (by simp)
  have a5 : A (turn c [z]) := k.allowed (j := z) (by simp) (by simp)
  have a6 : A (turn c [z, x]) := k.allowed (j := z) (by simp) (by simp)
  obtain ⟨p, hp, ep⟩ := h.shown a1
  obtain ⟨w1, p1, s1, l1, e1⟩ := h.go hp ep a2 (j := y)
    (flip_turn (by simp [xy.symm]) (by simp_all))
  obtain ⟨w2, p2, s2, l2, e2⟩ := h.go l1 e1 a3 (j := x)
    (flip_turn (by simp [xy]) (by simp_all))
  obtain ⟨w3, p3, s3, l3, e3⟩ := h.go l2 e2 a4 (j := z)
    (flip_turn (by simp [yz.symm]) (by simp_all))
  obtain ⟨w4, p4, s4, l4, e4⟩ := h.go l3 e3 a5 (j := y)
    (flip_turn (by simp [yz]) (by simp_all))
  obtain ⟨w5, p5, s5, l5, e5⟩ := h.go l4 e4 a6 (j := x)
    (flip_turn (by simp [zx.symm]) (by simp_all))
  obtain ⟨w6, p6, s6, l6, e6⟩ := h.go l5 e5 a1 (j := z)
    (flip_turn (by simp [zx]) (by simp_all))
  obtain ⟨w7, s7⟩ := h.joined l6 hp (e6.trans ep.symm)
  exact ⟨p, _, ep, s1.append (s2.append (s3.append (s4.append (s5.append (s6.append s7)))))⟩

end Switches

end IdleLoop
