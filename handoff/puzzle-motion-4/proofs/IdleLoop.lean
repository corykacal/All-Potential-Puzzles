-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The idle loop. Three switches with seven of their eight settings always leave a loop in the machine.

Prepend `Unwind.lean`.

A machine has parts on any tracks and arbitrary rules on single parts and pairs of parts. Three
switches are read off its parts. It shows seven of their eight settings. Then the machine has a
closed play that cannot be shrunk to waiting, although the settings that it shows can be. More
hidden parts, longer tracks and tracks that branch or close up do not help. The proof uses no
geometry. It compares the steps of three pieces of a play.

* `meet`: two shortest plays made one after the other are, up to exchanges, `a` then `c` and
  `c` backwards then `b`, and nothing in `a` then `b` cancels.
* `three_regions`: a region prescribes places for each part. Let a closed play consist of three
  pieces, each inside its own region. If it can be shrunk to waiting, some legal pose lies in all
  three regions.
* `tour_resists`: if a machine never shows the setting `c`, then no closed play that shows the six
  settings around `c` can be shrunk.
* `idle_loop`: the theorem for every rule on any number of switches that, with all other switches
  held fixed, forbids exactly one of the eight settings of some three switches.
* `idle_loop_lasts`: the same play repeated any number of times cannot be shrunk either, also when
  its start may slide.
* `three_switches`: exactly three switches and any forbidden setting. `seven_shrink` says that every
  closed walk through the seven settings can be shrunk, so the switches themselves have no loop.
* `interlaced`: let a closed play make three steps and then undo them in the same order, and cross
  their places at no other moment. If it can be shrunk, some legal pose allows the three steps in
  every order. `once_needed` shows that the condition on their places cannot be dropped.

See research/bars/idle_loop.md, where the theorem was first proved with cube complexes.
-/

namespace IdleLoop

open Unwind

/-! ## Where two plays meet -/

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

/-! ## Plays inside a region -/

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

/-! ### The settings themselves have no such loop -/

/-- A walk through allowed settings, one switch at a time. The list holds the settings that are
visited after the first one. -/
inductive Walk (A : (J → Bool) → Prop) : (J → Bool) → List (J → Bool) → (J → Bool) → Prop
  | stop {s} : A s → Walk A s [] s
  | move {s t r l j} : A s → Flip j s t → Walk A t l r → Walk A s (t :: l) r

/-- Two walks from `s` are of the same kind. As for plays, a change that is undone at once may be
deleted or put in, and two changes of different switches in a row may be exchanged when all four
settings are allowed. -/
inductive Slide (A : (J → Bool) → Prop) :
    (J → Bool) → List (J → Bool) → List (J → Bool) → Prop
  | refl (s l) : Slide A s l l
  | symm {s l m} : Slide A s l m → Slide A s m l
  | trans {s l m n} : Slide A s l m → Slide A s m n → Slide A s l n
  | cons {s t l m j} : A t → Flip j s t → Slide A t l m → Slide A s (t :: l) (t :: m)
  | back {s t j} (l) : A t → Flip j s t → Slide A s (t :: s :: l) l
  | square {s t u r i j} (l) : i ≠ j → A t → A u → A r → Flip i s t → Flip j t r → Flip j s u →
      Flip i u r → Slide A s (t :: r :: l) (u :: r :: l)

/-- The six settings around a forbidden corner can be shrunk to waiting, over the corner opposite
to it. -/
theorem ring_shrinks {x y z : J} (k : Corner A c x y z) :
    Slide A (turn c [x]) (ring c x y z) [] := by
  have xy := k.xy
  have yz := k.yz
  have zx := k.zx
  have a2 : A (turn c [x, y]) := k.allowed (j := x) (by simp) (by simp)
  have a3 : A (turn c [y]) := k.allowed (j := y) (by simp) (by simp)
  have a4 : A (turn c [y, z]) := k.allowed (j := y) (by simp) (by simp)
  have a5 : A (turn c [z]) := k.allowed (j := z) (by simp) (by simp)
  have a6 : A (turn c [z, x]) := k.allowed (j := z) (by simp) (by simp)
  have a0 : A (turn c [x, y, z]) := k.allowed (j := x) (by simp) (by simp)
  have f12 : Flip y (turn c [x]) (turn c [x, y]) := flip_turn (by simp [xy.symm]) (by simp_all)
  have f23 : Flip x (turn c [x, y]) (turn c [y]) := flip_turn (by simp [xy]) (by simp_all)
  have f34 : Flip z (turn c [y]) (turn c [y, z]) := flip_turn (by simp [yz.symm]) (by simp_all)
  have f45 : Flip y (turn c [y, z]) (turn c [z]) := flip_turn (by simp [yz]) (by simp_all)
  have f56 : Flip x (turn c [z]) (turn c [z, x]) := flip_turn (by simp [zx.symm]) (by simp_all)
  have f16 : Flip z (turn c [x]) (turn c [z, x]) := flip_turn (by simp [zx]) (by simp_all)
  have f20 : Flip z (turn c [x, y]) (turn c [x, y, z]) :=
    flip_turn (by simp [zx, yz.symm]) (by simp_all)
  have f02 : Flip x (turn c [x, y, z]) (turn c [y, z]) :=
    flip_turn (by simp [xy, zx.symm]) (by simp_all)
  have f40 : Flip x (turn c [y, z]) (turn c [x, y, z]) :=
    flip_turn (by simp [xy, zx.symm]) (by simp_all)
  have f06 : Flip y (turn c [x, y, z]) (turn c [z, x]) :=
    flip_turn (by simp [yz, xy.symm]) (by simp_all [or_comm])
  have f60 : Flip y (turn c [z, x]) (turn c [x, y, z]) :=
    flip_turn (by simp [yz, xy.symm]) (by simp_all [or_comm])
  have s1 : Slide A (turn c [x]) (ring c x y z)
      [turn c [x, y], turn c [x, y, z], turn c [y, z], turn c [z], turn c [z, x], turn c [x]] :=
    .cons a2 f12 (.square _ zx.symm a3 a0 a4 f23 f34 f20 f02)
  have s2 : Slide A (turn c [x])
      [turn c [x, y], turn c [x, y, z], turn c [y, z], turn c [z], turn c [z, x], turn c [x]]
      [turn c [x, y], turn c [x, y, z], turn c [y, z], turn c [x, y, z], turn c [z, x],
        turn c [x]] :=
    .cons a2 f12 (.cons a0 f20 (.cons a4 f02 (.square _ xy.symm a5 a0 a6 f45 f56 f40 f06)))
  have s3 : Slide A (turn c [x])
      [turn c [x, y], turn c [x, y, z], turn c [y, z], turn c [x, y, z], turn c [z, x],
        turn c [x]]
      [turn c [x, y], turn c [x, y, z], turn c [z, x], turn c [x]] :=
    .cons a2 f12 (.cons a0 f20 (.back _ a4 f02))
  have s4 : Slide A (turn c [x]) [turn c [x, y], turn c [x, y, z], turn c [z, x], turn c [x]]
      [turn c [z, x], turn c [x, y, z], turn c [z, x], turn c [x]] :=
    .square _ yz a2 a6 a0 f12 f20 f16 f60
  have s5 : Slide A (turn c [x]) [turn c [z, x], turn c [x, y, z], turn c [z, x], turn c [x]]
      [turn c [z, x], turn c [x]] := .cons a6 f16 (.back _ a0 f60)
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (.back _ a6 f16)))))

/-- **The idle loop.** Let any machine whose rules concern one or two parts at a time realize a
rule on switches exactly. With all other switches held fixed, let the rule forbid exactly one of
the eight settings of three switches. Then the machine has a closed play that cannot be shrunk to
waiting, although the settings that it shows can. -/
theorem idle_loop {x y z : J} (h : Exact M S A) (k : Corner A c x y z) :
    ∃ p w, M.Play p w p ∧ Shows M S p w (ring c x y z) p ∧
      Slide A (S.read p) (ring c x y z) [] ∧ ¬ M.Deform p w [] := by
  obtain ⟨p, w, e, s⟩ := tour_exists h k
  refine ⟨p, w, s.play, s, e.symm ▸ ring_shrinks k, ?_⟩
  exact tour_resists k.xy k.yz k.zx (fun q l t => k.never (by rw [← t]; exact h.sound l)) e s

/-- The loop stays when it is repeated, and also when its start may slide along the play. -/
theorem idle_loop_lasts {x y z : J} (h : Exact M S A) (k : Corner A c x y z) :
    ∃ p w, Shows M S p w (ring c x y z) p ∧
      (∀ n, 0 < n → ¬ M.Deform p (again n w) []) ∧ ∀ n q, 0 < n → ¬ M.Around p (again n w) q [] := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  haveI : DecidableEq E := fun _ _ => Classical.propDecidable _
  haveI : DecidableRel M.com := fun _ _ => Classical.propDecidable _
  obtain ⟨p, w, g, s, -, r⟩ := idle_loop h k
  have one : ∀ n, 0 < n → ¬ M.Deform p (again n w) [] := fun n pos d => r (repeat_shrinks g pos d)
  refine ⟨p, w, s, one, fun n q pos d => ?_⟩
  obtain ⟨v, e⟩ := d.slide (g.again n)
  refine one n pos (same_closed (g.again n) ?_)
  have t := e.append_right (back v)
  rw [List.append_assoc, List.append_nil] at t
  have t1 := (same_back (com := M.com) v).append_left (again n w)
  rw [List.append_nil] at t1
  exact t1.symm.trans (t.trans (same_back v))

/-! ### Any walk through the seven settings can be shrunk -/

/-- The setting `s` with the switch `j` put as in `o`. -/
def put (o s : J → Bool) (j : J) : J → Bool := fun i => if i = j then o i else s i

theorem put_flip {o s : J → Bool} {j : J} (h : s j ≠ o j) : Flip j s (put o s j) :=
  ⟨by simp only [put, if_true]; exact h, fun i ne => by simp only [put, if_neg ne]⟩

theorem flip_put {o s t : J → Bool} {j : J} (f : Flip j s t) (h : t j = o j) : t = put o s j := by
  funext i
  by_cases e : i = j
  · subst e; simp only [put, if_true]; exact h
  · simp only [put, if_neg e]; exact (f.2 i e).symm

theorem put_same {o s : J → Bool} {j : J} (h : s j = o j) : put o s j = s := by
  funext i
  by_cases e : i = j
  · subst e; simp only [put, if_true]; exact h.symm
  · simp only [put, if_neg e]

theorem put_put {o s : J → Bool} {i j : J} : put o (put o s i) j = put o (put o s j) i := by
  funext a
  by_cases e : a = i <;> by_cases f : a = j <;> simp [put, e, f]

/-- Put the switches of the list as in `o`, one after the other. -/
def home (o : J → Bool) : List J → (J → Bool) → List (J → Bool)
  | [], _ => []
  | j :: l, s => if s j = o j then home o l s else put o s j :: home o l (put o s j)

/-- A walk home may begin with any switch of the list that still has to change. -/
theorem home_first {o : J → Bool} (up : ∀ s j, A s → A (put o s j)) : ∀ (l : List J) {s : J → Bool}
    {j : J}, A s → j ∈ l → s j ≠ o j → Slide A s (home o l s) (put o s j :: home o l (put o s j))
  | [], _, _, _, m, _ => (List.not_mem_nil _ m).elim
  | i :: l, s, j, hs, m, ne => by
    by_cases e : i = j
    · subst e
      have e1 : home o (i :: l) s = put o s i :: home o l (put o s i) := by
        simp only [home, if_neg ne]
      have e2 : home o (i :: l) (put o s i) = home o l (put o s i) := by
        have : put o s i i = o i := by simp [put]
        simp only [home, if_pos this]
      rw [e1, e2]; exact .refl _ _
    · have m' : j ∈ l := by
        cases m with
        | head => exact (e rfl).elim
        | tail _ m => exact m
      have ne' : i ≠ j := e
      by_cases si : s i = o i
      · have e1 : home o (i :: l) s = home o l s := by simp only [home, if_pos si]
        have e2 : home o (i :: l) (put o s j) = home o l (put o s j) := by
          have : put o s j i = o i := by simp [put, ne', si]
          simp only [home, if_pos this]
        rw [e1, e2]; exact home_first up l hs m' ne
      · have pj : put o s i j ≠ o j := by simp [put, ne'.symm, ne]
        have pi : put o s j i ≠ o i := by simp [put, ne', si]
        have e1 : home o (i :: l) s = put o s i :: home o l (put o s i) := by
          simp only [home, if_neg si]
        have e2 : home o (i :: l) (put o s j) =
            put o (put o s j) i :: home o l (put o (put o s j) i) := by
          simp only [home, if_neg pi]
        have h1 := home_first up l (up s i hs) m' pj
        have f1 := put_flip (o := o) si
        have f2 := put_flip (o := o) pj
        have f3 := put_flip (o := o) ne
        have f4 := put_flip (o := o) pi
        rw [e1, e2, ← put_put]
        rw [← put_put] at f4
        exact (Slide.cons (up s i hs) f1 h1).trans
          (.square _ ne' (up s i hs) (up s j hs) (up _ j (up s i hs)) f1 f2 f3 f4)

omit [DecidableEq J] in
theorem Flip.symm {j : J} {s t : J → Bool} (f : Flip j s t) : Flip j t s :=
  ⟨f.1.symm, fun i ne => (f.2 i ne).symm⟩

theorem walk_home {o : J → Bool} {l : List J} (up : ∀ s j, A s → A (put o s j))
    (all : ∀ j, j ∈ l) {n : List (J → Bool)} (h : Walk A s n t) :
    Slide A s (home o l s) (n ++ home o l t) := by
  induction h with
  | stop _ => exact .refl _ _
  | @move s t r n j hs f k ih =>
    have ht : A t := by cases k <;> assumption
    by_cases e : t j = o j
    · have ne : s j ≠ o j := by rw [← e]; exact f.1
      have h1 := home_first up l hs (all j) ne
      rw [← flip_put f e] at h1
      exact h1.trans (.cons ht f ih)
    · have e' : s j = o j := by
        have := f.1
        cases h1 : s j <;> cases h2 : t j <;> cases h3 : o j <;> simp_all
      have h1 := home_first up l ht (all j) e
      rw [← flip_put f.symm e'] at h1
      have h2 : Slide A s (t :: home o l t) (home o l s) :=
        (Slide.cons ht f h1).trans (.back _ ht f)
      exact h2.symm.trans (.cons ht f ih)

theorem home_walk {o : J → Bool} (up : ∀ s j, A s → A (put o s j)) : ∀ (l : List J) {s : J → Bool},
    A s → ∃ t, Walk A s (home o l s) t
  | [], s, h => ⟨s, .stop h⟩
  | j :: l, s, h => by
    by_cases e : s j = o j
    · have := home_walk up l h
      simpa only [home, if_pos e] using this
    · obtain ⟨t, k⟩ := home_walk up l (up s j h)
      refine ⟨t, ?_⟩
      simp only [home, if_neg e]
      exact .move h (put_flip e) k

omit [DecidableEq J] in
theorem Slide.left {n : List (J → Bool)} (h : Walk A s n t) (k : Slide A t l m) :
    Slide A s (n ++ l) (n ++ m) := by
  induction h with
  | stop _ => exact k
  | move _ f w ih => exact .cons (by cases w <;> assumption) f (ih k)

omit [DecidableEq J] in
theorem Slide.right (n : List (J → Bool)) (h : Slide A s l m) : Slide A s (l ++ n) (m ++ n) := by
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact .symm ih
  | trans _ _ h k => exact .trans h k
  | cons a f _ ih => exact .cons a f ih
  | back _ a f => exact .back _ a f
  | square _ n a b c d e f g => exact .square _ n a b c d e f g

omit [DecidableEq J] in
theorem Walk.undo {n : List (J → Bool)} (h : Walk A s n t) : ∃ n', Slide A s (n ++ n') [] := by
  induction h with
  | stop _ => exact ⟨[], .refl _ _⟩
  | @move s t r l j _ f w ih =>
    obtain ⟨n', k⟩ := ih
    have ht : A t := by cases w <;> assumption
    refine ⟨n' ++ [s], ?_⟩
    have := Slide.cons (s := s) ht f (k.right [s])
    rw [List.append_assoc] at this
    exact this.trans (.back _ ht f)

/-- Let every allowed setting stay allowed when any switch is put as in `o`. Then every closed walk
through allowed settings can be shrunk to waiting. -/
theorem walks_shrink {o : J → Bool} {l : List J} (up : ∀ s j, A s → A (put o s j))
    (all : ∀ j, j ∈ l) {n : List (J → Bool)} (h : Walk A s n s) : Slide A s n [] := by
  have hs : A s := by cases h <;> assumption
  obtain ⟨t, k⟩ := home_walk up l hs
  obtain ⟨b, e⟩ := k.undo
  have h1 := (walk_home up all h).right b
  rw [List.append_assoc] at h1
  have h2 := Slide.left h e
  rw [List.append_nil] at h2
  exact h2.symm.trans (h1.symm.trans e)

/-- **The seven settings have no loop.** -/
theorem seven_shrink (c : Fin 3 → Bool) {s : Fin 3 → Bool} {n : List (Fin 3 → Bool)}
    (h : Walk (· ≠ c) s n s) : Slide (· ≠ c) s n [] := by
  refine walks_shrink (o := fun j => !c j) (l := [0, 1, 2]) (fun s j _ e => ?_) (fun j => ?_) h
  · have := congrFun e j
    simp only [put, if_true] at this
    cases t : c j <;> rw [t] at this <;> cases this
  · match j with
    | ⟨0, _⟩ => exact .head _
    | ⟨1, _⟩ => exact .tail _ (.head _)
    | ⟨2, _⟩ => exact .tail _ (.tail _ (.head _))

omit [DecidableEq J] in
/-- When the switches sit on different parts, each step changes at most one of them, so what a play
shows is a walk through allowed settings. -/
theorem Shows.walk (one : ∀ i j, S.part i = S.part j → i = j)
    (sound : ∀ p, M.Legal p → A (S.read p)) (h : Shows M S p w l q) :
    Walk A (S.read p) l (S.read q) := by
  induction h with
  | stop h => exact .stop (sound _ h)
  | hidden _ _ e _ ih => rw [← e]; exact ih
  | @visible p q r a _ l h s ne _ ih =>
    have : ∃ j, S.read q j ≠ S.read p j := Classical.byContradiction fun t =>
      ne (funext fun j => Classical.byContradiction fun u => t ⟨j, u⟩)
    obtain ⟨j, hj⟩ := this
    have e : S.part j = a.1.1 := Classical.byContradiction fun t =>
      hj (by show S.on j (q (S.part j)) = S.on j (p (S.part j)); rw [s.rest _ t])
    refine .move (j := j) (sound _ h) ⟨hj.symm, fun i ni => ?_⟩ ih
    show S.on i (p (S.part i)) = S.on i (q (S.part i))
    rw [s.rest _ fun t => ni (one i j (t.trans e.symm))]

/-- **Three switches with seven settings.** Let a machine with rules on one or two parts show
exactly the settings of three switches other than `c`, where `c` is any of the eight. Every closed
play shows a walk of settings that can be shrunk to waiting. But some closed play cannot be shrunk
itself. -/
theorem three_switches {S : Panel (Fin 3) I V} {c : Fin 3 → Bool} (h : Exact M S (· ≠ c)) :
    (∀ s n, Walk (· ≠ c) s n s → Slide (· ≠ c) s n []) ∧
    ∃ p w, M.Play p w p ∧ Shows M S p w (ring c 0 1 2) p ∧ ¬ M.Deform p w [] := by
  refine ⟨fun _ _ => seven_shrink c, ?_⟩
  obtain ⟨p, w, g, s, -, r⟩ := idle_loop (x := 0) (y := 1) (z := 2) h
    ⟨by decide, by decide, by decide, fun _ _ => Iff.rfl⟩
  exact ⟨p, w, g, s, r⟩

end Switches

/-! ## Three pairs of steps that interlace -/

section Interlace

variable {G : Type} {com : G → G → Prop}

/-- The word `w` never crosses the place `g`. -/
def Avoids (g : G) (w : List (G × Bool)) : Prop := ∀ a, a ∈ w → a.1 ≠ g

theorem mem_back {e : G × Bool} {w : List (G × Bool)} : e ∈ back w ↔ inv e ∈ w := by
  simp only [back, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨a, h, e⟩; rw [← e, inv_inv]; exact h
  · intro h; exact ⟨_, h, inv_inv e⟩

/-- Plays of one kind are of one kind backwards. -/
theorem same_reversed {u v : List (G × Bool)} (h : Same com u v) : Same com (back u) (back v) := by
  have h1 : Same com (back u ++ (v ++ back v)) (back u) := by
    have := (same_back (com := com) v).append_left (back u)
    rwa [List.append_nil] at this
  have h2 := (h.append_right (back v)).append_left (back u)
  have h3 := (back_same (com := com) u).append_right (back v)
  rw [List.append_assoc] at h3
  exact h1.symm.trans (h2.symm.trans h3)

/-- A closed play may start at another moment. -/
theorem same_rotate {u v : List (G × Bool)} (h : Same com (u ++ v) []) : Same com (v ++ u) [] := by
  have h1 : Same com (v ++ u ++ (v ++ back v)) (v ++ u) := by
    have := (same_back (com := com) v).append_left (v ++ u)
    rwa [List.append_nil] at this
  have h2 := (h.append_right (back v)).append_left v
  have e : v ++ u ++ (v ++ back v) = v ++ ((u ++ v) ++ back v) := by simp only [List.append_assoc]
  rw [e] at h1
  exact h1.symm.trans (h2.trans (same_back v))

variable [DecidableRel com] [DecidableEq G]

theorem mem_unwind (I : Indep com) {e : G × Bool} : ∀ {w : List (G × Bool)},
    e ∈ unwind com w → e ∈ w
  | [], h => h
  | a :: w, h => by
    rw [unwind_cons] at h
    cases t : pull (free com) (inv a) (unwind com w) with
    | none =>
      rw [push_none t] at h
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (mem_unwind I h)
    | some v =>
      rw [push_some t] at h
      exact .tail _ (mem_unwind I
        (((pull_swap (free_indep I) t).mem e).2 (List.mem_cons_of_mem _ h)))

/-- **The turn.** Let `b`, then the step `y`, then `c` be of the kind of a tight play `u`, and let
`b` and `c` never cross the place of `y`. Then `y` occurs in `u`. And `b` can be replaced by
`b1` and then `b2`, where `b1` has only steps of `u` and all steps of `b2` are independent of
`y`. -/
theorem turning (I : Indep com) {b c u : List (G × Bool)} {y : G × Bool} (hu : Tight com u)
    (h : Same com (b ++ y :: c) u) (hb : Avoids y.1 b) (hc : Avoids y.1 c) :
    y ∈ u ∧ ∃ b1 b2, Swap (free com) (unwind com (back b)) (back (b1 ++ b2)) ∧
      (∀ e, e ∈ b1 → e ∈ u) ∧ ∀ e, e ∈ b2 → com y.1 e.1 := by
  have J := free_indep I
  obtain ⟨a, b', c', h1, h2, h3⟩ := meet I hu (unwind_tight I (back b))
  have s1 : Same com (a ++ b') (y :: c) := by
    have t1 : Same com (a ++ c' ++ (back c' ++ b')) (a ++ b') := by
      have := ((same_back (com := com) c').append_right b').append_left a
      simpa only [List.append_assoc, List.nil_append] using this
    have t2 : Same com (a ++ c' ++ (back c' ++ b')) (back b ++ u) :=
      ((h1.symm J).same.append_right _).trans
        (((unwind_same I (back b)).symm.append_right _).trans ((h2.symm J).same.append_left _))
    have t3 : Same com (back b ++ u) (y :: c) := by
      have k1 := h.symm.append_left (back b)
      have k2 := (back_same (com := com) b).append_right (y :: c)
      rw [List.append_assoc] at k2
      exact k1.trans k2
    exact t1.symm.trans (t2.trans t3)
  have n1 : pull (free com) (inv y) (unwind com c) = none := by
    cases t : pull (free com) (inv y) (unwind com c) with
    | none => rfl
    | some v => exact (hc _ (mem_unwind I (pull_mem J t)) rfl).elim
  have s2 : Swap (free com) (y :: unwind com c) (a ++ b') := by
    have := unwind_congr I s1.symm
    rwa [Tight.unwind h3, unwind_cons, push_none n1] at this
  obtain ⟨v, p1, -⟩ := pull_some J s2 (pull_same y _)
  have n2 : pull (free com) y a = none := by
    cases t : pull (free com) y a with
    | none => rfl
    | some v =>
      have m1 := mem_unwind I ((h1.mem y).2 (List.mem_append_left _ (pull_mem J t)))
      exact (hb _ (mem_back.1 m1) rfl).elim
  obtain ⟨k1, b2, k2, -⟩ := pull_beyond p1 n2
  refine ⟨(h2.mem y).2 (List.mem_append_right _ (pull_mem J k2)), back c', back a, ?_, ?_, ?_⟩
  · rw [back_append, back_back, back_back]; exact h1
  · intro e he; exact (h2.mem e).2 (List.mem_append_left _ he)
  · intro e he; exact k1 (inv e) (mem_back.1 he)

/-- **The strip.** Let a closed play be of the kind of waiting. Let it make the step `x`, later
undo it, and never cross the place of `x` otherwise. Then everything in between unwinds to steps
that are independent of `x`. -/
theorem strip (I : Indep com) {x : G × Bool} {u v : List (G × Bool)}
    (h : Same com (x :: (u ++ inv x :: v)) []) (hu : Avoids x.1 u) (hv : Avoids x.1 v) :
    ∀ e, e ∈ unwind com u → com x.1 e.1 := by
  have s : Same com (u ++ inv x :: v) [inv x] := by
    have k1 := Same.cancel (com := com) (inv x) (u ++ inv x :: v)
    rw [inv_inv] at k1
    exact k1.symm.trans (.head (inv x) h)
  obtain ⟨-, b1, b2, k1, k2, k3⟩ := turning I (y := inv x) (u := [inv x]) ⟨rfl, trivial⟩ s hu hv
  have e1 : b1 = [] := by
    cases b1 with
    | nil => rfl
    | cons e b1 =>
      have m := List.mem_singleton.1 (k2 e (List.mem_cons_self _ _))
      have m1 : inv e ∈ back (e :: b1 ++ b2) := by
        rw [mem_back, inv_inv]; exact List.mem_append_left _ (List.mem_cons_self _ _)
      have m2 := mem_back.1 (mem_unwind I ((k1.mem _).2 m1))
      rw [inv_inv] at m2
      exact (hu e m2 (by rw [m]; rfl)).elim
  subst e1
  have s2 : Same com u b2 := by
    have t := same_reversed ((unwind_same I (back u)).trans k1.same)
    rwa [back_back, back_back, List.nil_append] at t
  intro e he
  exact k3 e (mem_unwind I (((unwind_congr I s2).mem e).1 he))

end Interlace

section Beside

variable {I V E : Type} {M : Machine I V E} {p q r m : I → V} {x y z a : Letter I E}
variable {u v w : List (Letter I E)}

/-- The region next to the step `x`. The part of `x` stands at one of the two ends of `x`, and every
other part stands at a place that is allowed with both ends. -/
def beside (M : Machine I V E) (x : Letter I E) : I → V → Prop := fun i s =>
  (i = x.1.1 → s = M.source x ∨ s = M.target x) ∧
  (i ≠ x.1.1 → M.fit x.1.1 i (M.source x) s ∧ M.fit x.1.1 i (M.target x) s)

theorem beside_inv {i : I} {s : V} (h : beside M x i s) : beside M (inv x) i s :=
  ⟨fun e => by rw [source_inv, target_inv]; exact (h.1 e).symm,
    fun e => by rw [source_inv, target_inv]; exact ⟨(h.2 e).2, (h.2 e).1⟩⟩

/-- Before and after the step `x` a play is next to `x`. -/
theorem beside_ends (h : M.Step p x q) (hp : M.Legal p) (hq : M.Legal q) :
    (∀ i, beside M x i (p i)) ∧ ∀ i, beside M x i (q i) := by
  have k : ∀ i, i ≠ x.1.1 → M.fit x.1.1 i (M.source x) (p i) ∧ M.fit x.1.1 i (M.target x) (p i) := by
    intro i e
    constructor
    · have := hp.fit (Ne.symm e); rwa [h.start] at this
    · have := hq.fit (Ne.symm e); rwa [h.stop, h.rest i e] at this
  refine ⟨fun i => ⟨fun e => ?_, k i⟩, fun i => ⟨fun e => ?_, fun e => ?_⟩⟩
  · subst e; exact Or.inl h.start
  · subst e; exact Or.inr h.stop
  · rw [h.rest i e]; exact k i e

/-- The steps that do not leave the region next to `x`. -/
def Along (M : Machine I V E) (x a : Letter I E) : Prop := M.com x.1 a.1 ∨ a = x ∨ a = inv x

theorem beside_step (h : M.Step p a q) (c : Along M x a) (hp : ∀ i, beside M x i (p i)) :
    ∀ i, beside M x i (q i) := by
  intro i
  rcases c with c | c | c
  · obtain ⟨n, -, h2, -, h4⟩ := com_ends.1 c
    by_cases e : i = a.1.1
    · subst e
      refine ⟨fun e => (n e.symm).elim, fun _ => ?_⟩
      rw [h.stop]; exact ⟨h2, h4⟩
    · rw [h.rest i e]; exact hp i
  · subst c
    by_cases e : i = a.1.1
    · subst e; exact ⟨fun _ => Or.inr h.stop, fun e => (e rfl).elim⟩
    · rw [h.rest i e]; exact hp i
  · subst c
    by_cases e : i = x.1.1
    · subst e
      exact ⟨fun _ => Or.inl (by have := h.stop; rwa [target_inv] at this), fun e => (e rfl).elim⟩
    · rw [h.rest i e]; exact hp i

/-- A play that starts next to `x` and makes only steps along `x` stays there. -/
theorem beside_play (h : M.Play p w q) : (∀ a, a ∈ w → Along M x a) → (∀ i, beside M x i (p i)) →
    (within M (beside M x)).Play p w q := by
  induction h with
  | stop h => exact fun _ k => .stop (within_legal.2 ⟨h, k⟩)
  | move h s _ ih =>
    exact fun c k => .move (within_legal.2 ⟨h, k⟩) (step_within.2 s)
      (ih (fun a m => c a (List.mem_cons_of_mem _ m))
        (beside_step s (c _ (List.mem_cons_self _ _)) k))

/-- Next to `x` the step `x` can be made. -/
theorem cross (hm : M.Legal m) (b : ∀ i, beside M x i (m i)) (o : M.own x.1.1 (M.target x))
    (s : m x.1.1 = M.source x) : ∃ n, M.Step m x n ∧ M.Legal n := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  refine ⟨fun i => if i = x.1.1 then M.target x else m i, ⟨s, if_pos rfl, fun j e => if_neg e⟩,
    ⟨fun i => ?_, fun i j ij => ?_⟩⟩
  · by_cases e : i = x.1.1
    · subst e; simp only [if_true]; exact o
    · simp only [if_neg e]; exact hm.one i
  · by_cases e : i = x.1.1
    · subst e
      have f : j ≠ x.1.1 := ij.symm
      simp only [if_true, if_neg f]; exact ((b j).2 f).2.1
    · by_cases f : j = x.1.1
      · subst f
        simp only [if_true, if_neg e]; exact ((b i).2 e).2.2
      · simp only [if_neg e, if_neg f]; exact hm.two i j ij

/-- Next to `x` the part of `x` can be brought to the start of `x`. -/
theorem go_source (hm : M.Legal m) (b : ∀ i, beside M x i (m i)) (o : M.own x.1.1 (M.source x)) :
    ∃ n, M.Legal n ∧ n x.1.1 = M.source x ∧ (∀ i, i ≠ x.1.1 → n i = m i) ∧
      ∀ y, Along M y x → (∀ i, beside M y i (m i)) → ∀ i, beside M y i (n i) := by
  rcases (b x.1.1).1 rfl with e | e
  · exact ⟨m, hm, e, fun _ _ => rfl, fun _ _ k => k⟩
  · obtain ⟨n, h1, h2⟩ := cross (x := inv x) hm (fun i => beside_inv (b i))
      (by rw [target_inv]; exact o) (by rw [source_inv]; exact e)
    refine ⟨n, h2, by have := h1.stop; rwa [target_inv] at this, h1.rest, fun y c k => ?_⟩
    refine beside_step h1 ?_ k
    rcases c with c | c | c
    · exact Or.inl c
    · exact Or.inr (Or.inr (by rw [c]))
    · exact Or.inr (Or.inl (by rw [c, inv_inv]))

/-- **Three walls, one corner.** A legal pose that is next to three pairwise independent steps leads
to a pose at which the three steps can be made one after the other. -/
theorem corner_pose (hm : M.Legal m) (bx : ∀ i, beside M x i (m i)) (bY : ∀ i, beside M y i (m i))
    (bz : ∀ i, beside M z i (m i)) (xy : M.com x.1 y.1) (yz : M.com y.1 z.1) (zx : M.com z.1 x.1)
    (ox : M.own x.1.1 (M.source x) ∧ M.own x.1.1 (M.target x))
    (oy : M.own y.1.1 (M.source y) ∧ M.own y.1.1 (M.target y))
    (oz : M.own z.1.1 (M.source z) ∧ M.own z.1.1 (M.target z)) :
    ∃ n q, M.Play n [x, y, z] q := by
  have J := com_indep M
  have yx := J.symm xy
  have zy := J.symm yz
  have xz := J.symm zx
  obtain ⟨m1, l1, e1, -, k1⟩ := go_source hm bx ox.1
  obtain ⟨m2, l2, e2, r2, k2⟩ := go_source l1 (k1 y (Or.inl yx) bY) oy.1
  obtain ⟨m3, l3, e3, r3, k3⟩ := go_source l2 (k2 z (Or.inl zy) (k1 z (Or.inl zx) bz)) oz.1
  have sx : m3 x.1.1 = M.source x := by rw [r3 _ xz.1, r2 _ xy.1, e1]
  have sy : m3 y.1.1 = M.source y := by rw [r3 _ yz.1, e2]
  have b1 := k3 x (Or.inl xz) (k2 x (Or.inl xy) (k1 x (Or.inr (Or.inl rfl)) bx))
  have b2 := k3 y (Or.inl yz) (k2 y (Or.inr (Or.inl rfl)) (k1 y (Or.inl yx) bY))
  have b3 := k3 z (Or.inr (Or.inl rfl)) (k2 z (Or.inl zy) (k1 z (Or.inl zx) bz))
  obtain ⟨n1, s1, h1⟩ := cross l3 b1 ox.2 sx
  obtain ⟨n2, s2, h2⟩ := cross h1 (beside_step s1 (Or.inl yx) b2) oy.2 (by rw [s1.rest _ yx.1, sy])
  obtain ⟨n3, s3, h3⟩ := cross h2 (beside_step s2 (Or.inl zy) (beside_step s1 (Or.inl zx) b3)) oz.2
    (by rw [s2.rest _ zy.1, s1.rest _ zx.1, e3])
  exact ⟨m3, n3, .move l3 s1 (.move h1 s2 (.move h2 s3 (.stop h3)))⟩

end Beside

section Three

variable {I V E : Type} {M : Machine I V E} {p q r : I → V} {x y z : Letter I E}

theorem Avoids.append {G : Type} {g : G} {u v : List (G × Bool)} (h : Avoids g u)
    (k : Avoids g v) : Avoids g (u ++ v) := fun a m =>
  (List.mem_append.1 m).elim (h a) (k a)

theorem Avoids.cons {G : Type} {g : G} {a : G × Bool} {u : List (G × Bool)} (h : a.1 ≠ g)
    (k : Avoids g u) : Avoids g (a :: u) := fun b m => by
  cases m with
  | head => exact h
  | tail _ m => exact k b m

/-- Letters that are pairwise independent may be put in any order. -/
theorem perm_swap {α : Type} {ind : α → α → Prop} {u v : List α} (h : u.Perm v) :
    (∀ a b, a ∈ u → b ∈ u → a ≠ b → ind a b) → Swap ind u v := by
  haveI : DecidableEq α := fun _ _ => Classical.propDecidable _
  induction h with
  | nil => exact fun _ => .refl _
  | cons x _ ih => exact fun k => .head x (ih fun a b ha hb => k a b (.tail _ ha) (.tail _ hb))
  | swap x y l =>
    intro k
    by_cases e : y = x
    · subst e; exact .refl _
    · exact .swap l (k y x (.head _) (.tail _ (.head _)) e)
  | trans h1 _ h2 h3 =>
    exact fun k => (h2 k).trans (h3 fun a b ha hb => k a b (h1.mem_iff.2 ha) (h1.mem_iff.2 hb))

theorem replay [DecidableEq I] [DecidableEq E] [DecidableRel M.com] {b b' : List (Letter I E)}
    (h : M.Play p b q) (s : Swap (free M.com) (unwind M.com (back b)) (back b')) :
    M.Play p b' q := by
  have := (h.back.unwind.1.swap s).1.back
  rwa [back_back] at this

theorem same_turn [DecidableEq I] [DecidableEq E] [DecidableRel M.com] {b b' : List (Letter I E)}
    (s : Swap (free M.com) (unwind M.com (back b)) (back b')) : Same M.com b b' := by
  have t := same_reversed ((unwind_same (com_indep M) (back b)).trans s.same)
  rwa [back_back, back_back] at t

/-- The case in which the closed play begins with the step `x`. -/
theorem interlaced_from {b c d e f g : List (Letter I E)}
    (h : M.Play p (x :: (b ++ y :: (c ++ z :: (d ++ inv x :: (e ++ inv y :: (f ++ inv z :: g)))))) p)
    (s : Same M.com
      (x :: (b ++ y :: (c ++ z :: (d ++ inv x :: (e ++ inv y :: (f ++ inv z :: g)))))) [])
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1)
    (once : ∀ a, a ∈ b ++ c ++ d ++ e ++ f ++ g → a.1 ≠ x.1 ∧ a.1 ≠ y.1 ∧ a.1 ≠ z.1) :
    M.com x.1 y.1 ∧ M.com y.1 z.1 ∧ M.com z.1 x.1 ∧ ∃ n q, M.Play n [x, y, z] q := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  haveI : DecidableEq E := fun _ _ => Classical.propDecidable _
  haveI : DecidableRel M.com := fun _ _ => Classical.propDecidable _
  have J := com_indep M
  have hb : ∀ a, a ∈ b → a.1 ≠ x.1 ∧ a.1 ≠ y.1 ∧ a.1 ≠ z.1 := fun a m => once a (by simp [m])
  have hc : ∀ a, a ∈ c → a.1 ≠ x.1 ∧ a.1 ≠ y.1 ∧ a.1 ≠ z.1 := fun a m => once a (by simp [m])
  have hd : ∀ a, a ∈ d → a.1 ≠ x.1 ∧ a.1 ≠ y.1 ∧ a.1 ≠ z.1 := fun a m => once a (by simp [m])
  have he : ∀ a, a ∈ e → a.1 ≠ x.1 ∧ a.1 ≠ y.1 ∧ a.1 ≠ z.1 := fun a m => once a (by simp [m])
  have hf : ∀ a, a ∈ f → a.1 ≠ x.1 ∧ a.1 ≠ y.1 ∧ a.1 ≠ z.1 := fun a m => once a (by simp [m])
  have hg : ∀ a, a ∈ g → a.1 ≠ x.1 ∧ a.1 ≠ y.1 ∧ a.1 ≠ z.1 := fun a m => once a (by simp [m])
  have xb : Avoids x.1 b := fun a m => (hb a m).1
  have xc : Avoids x.1 c := fun a m => (hc a m).1
  have xd : Avoids x.1 d := fun a m => (hd a m).1
  have xe : Avoids x.1 e := fun a m => (he a m).1
  have xf : Avoids x.1 f := fun a m => (hf a m).1
  have xg : Avoids x.1 g := fun a m => (hg a m).1
  have yb : Avoids y.1 b := fun a m => (hb a m).2.1
  have yc : Avoids y.1 c := fun a m => (hc a m).2.1
  have yd : Avoids y.1 d := fun a m => (hd a m).2.1
  have ye : Avoids y.1 e := fun a m => (he a m).2.1
  have yf : Avoids y.1 f := fun a m => (hf a m).2.1
  have yg : Avoids y.1 g := fun a m => (hg a m).2.1
  have zb : Avoids z.1 b := fun a m => (hb a m).2.2
  have zc : Avoids z.1 c := fun a m => (hc a m).2.2
  have zd : Avoids z.1 d := fun a m => (hd a m).2.2
  have ze : Avoids z.1 e := fun a m => (he a m).2.2
  have zf : Avoids z.1 f := fun a m => (hf a m).2.2
  have zg : Avoids z.1 g := fun a m => (hg a m).2.2
  have sx : Same M.com (x :: ((b ++ y :: (c ++ z :: d)) ++
      inv x :: (e ++ inv y :: (f ++ inv z :: g)))) [] := by
    simpa only [List.append_assoc, List.cons_append] using s
  have sy : Same M.com (y :: ((c ++ z :: (d ++ inv x :: e)) ++
      inv y :: (f ++ inv z :: (g ++ x :: b)))) [] := by
    have t := same_rotate (u := x :: b)
      (v := y :: (c ++ z :: (d ++ inv x :: (e ++ inv y :: (f ++ inv z :: g))))) s
    simpa only [List.append_assoc, List.cons_append] using t
  have sz : Same M.com (z :: ((d ++ inv x :: (e ++ inv y :: f)) ++
      inv z :: (g ++ x :: (b ++ y :: c)))) [] := by
    have t := same_rotate (u := x :: (b ++ y :: c))
      (v := z :: (d ++ inv x :: (e ++ inv y :: (f ++ inv z :: g))))
      (by simpa only [List.append_assoc, List.cons_append] using s)
    simpa only [List.append_assoc, List.cons_append] using t
  have X := strip J sx (xb.append (.cons xy.symm (xc.append (.cons zx xd))))
    (xe.append (.cons (a := inv y) xy.symm (xf.append (.cons (a := inv z) zx xg))))
  have Y := strip J sy (yc.append (.cons yz.symm (yd.append (.cons (a := inv x) xy ye))))
    (yf.append (.cons (a := inv z) yz.symm (yg.append (.cons xy yb))))
  have Z := strip J sz
    (zd.append (.cons (a := inv x) zx.symm (ze.append (.cons (a := inv y) yz zf))))
    (zg.append (.cons zx.symm (zb.append (.cons yz zc))))
  obtain ⟨yU, b1, b2, b3, b4, b5⟩ := turning J (unwind_tight J _)
    (unwind_same J (b ++ y :: (c ++ z :: d))) yb (yc.append (.cons yz.symm yd))
  obtain ⟨zV, c1, c2, c3, c4, c5⟩ := turning J (unwind_tight J _)
    (unwind_same J (c ++ z :: (d ++ inv x :: e))) zc (zd.append (.cons (a := inv x) zx.symm ze))
  obtain ⟨xW, d1, d2, d3, d4, d5⟩ := turning J (unwind_tight J _)
    (unwind_same J (d ++ inv x :: (e ++ inv y :: f))) xd
    (xe.append (.cons (a := inv y) xy.symm xf))
  have cxy : M.com x.1 y.1 := X y yU
  have cyz : M.com y.1 z.1 := Y z zV
  have czx : M.com z.1 x.1 := Z (inv x) xW
  refine ⟨cxy, cyz, czx, ?_⟩
  cases h with
  | move lp stx k1 =>
  obtain ⟨q2, kb, k2⟩ := k1.split
  cases k2 with
  | move l2 sty k2 =>
  obtain ⟨q3, kc, k3⟩ := k2.split
  cases k3 with
  | move l3 stz k3 =>
  obtain ⟨p4, kd, -⟩ := k3.split
  have U := (kb.append (.move l2 sty (kc.append (.move l3 stz kd)))).unwind.1
  obtain ⟨A, B1, B2⟩ := (replay kb b3).split
  obtain ⟨B, C1, C2⟩ := (replay kc c3).split
  obtain ⟨C, D1, D2⟩ := (replay kd d3).split
  have atx := beside_ends stx lp kb.first
  have aty := beside_ends sty l2 kc.first
  have atz := beside_ends stz l3 kd.first
  have RU := beside_play U (fun a m => Or.inl (X a m)) atx.2
  have RD2 := (beside_play (x := x) D2.back (fun a m => Or.inl (d5 (inv a) (mem_back.1 m)))
    (within_legal.1 RU.last).2).back
  have RB1 := beside_play B1 (fun a m => Or.inl (X a (b4 a m))) atx.2
  have RB2 := (beside_play (x := y) B2.back (fun a m => Or.inl (b5 (inv a) (mem_back.1 m)))
    aty.1).back
  have RC1 := beside_play C1 (fun a m => Or.inl (Y a (c4 a m))) aty.2
  have RC2 := (beside_play (x := z) C2.back (fun a m => Or.inl (c5 (inv a) (mem_back.1 m)))
    atz.1).back
  have RD1 := beside_play D1 (fun a m => Or.inl (Z a (d4 a m))) atz.2
  rw [back_back] at RD2 RB2 RC2
  have PX := (RD2.append RU.back).append RB1
  have PY := RB2.append (.move (within_legal.2 ⟨l2, aty.1⟩) (step_within.2 sty) RC1)
  have PZ := RC2.append (.move (within_legal.2 ⟨l3, atz.1⟩) (step_within.2 stz) RD1)
  have whole := ((play_of_within PX).append (play_of_within PY)).append (play_of_within PZ)
  have sb := same_turn b3
  have sc := same_turn c3
  have sd := same_turn d3
  have t1 : Same M.com (b ++ y :: (c ++ z :: d))
      ((b1 ++ (b2 ++ y :: (c1 ++ (c2 ++ z :: d1)))) ++ d2) := by
    have := (sb.append_right (y :: (c ++ z :: d))).trans ((Same.head y
      ((sc.append_right (z :: d)).trans ((Same.head z sd).append_left (c1 ++ c2)))).append_left
        (b1 ++ b2))
    simpa only [List.append_assoc, List.cons_append] using this
  have t2 := same_reversed ((unwind_same J (b ++ y :: (c ++ z :: d))).symm.trans t1)
  rw [back_append] at t2
  have t3 := t2.append_right (b1 ++ (b2 ++ y :: (c1 ++ (c2 ++ z :: d1))))
  have t4 := (back_same (com := M.com) (b1 ++ (b2 ++ y :: (c1 ++ (c2 ++ z :: d1))))).append_left
    (back d2)
  rw [← List.append_assoc, List.append_nil] at t4
  have t5 := ((t3.trans t4).append_left d2).trans (same_back d2)
  have loop := (deform_iff_same whole (.stop whole.first)).2
    (by simpa only [List.append_assoc, List.cons_append] using t5)
  obtain ⟨m, lm, mx, my, mz⟩ := three_regions PX PY PZ loop
  exact corner_pose lm mx my mz cxy cyz czx
    ⟨by have := lp.one x.1.1; rwa [stx.start] at this,
      by have := kb.first.one x.1.1; rwa [stx.stop] at this⟩
    ⟨by have := l2.one y.1.1; rwa [sty.start] at this,
      by have := kc.first.one y.1.1; rwa [sty.stop] at this⟩
    ⟨by have := l3.one z.1.1; rwa [stz.start] at this,
      by have := kd.first.one z.1.1; rwa [stz.stop] at this⟩

/-- **Three pairs of steps that interlace.** Let a closed play make the steps `x`, `y`, `z` in this
order and then undo them in the same order, and let it cross their three places at no other moment.
If the play can be shrunk to waiting, then some legal pose allows the three steps in every order. -/
theorem interlaced {a b c d e f g : List (Letter I E)}
    (h : M.Play p (a ++ x :: (b ++ y :: (c ++ z :: (d ++
      inv x :: (e ++ inv y :: (f ++ inv z :: g)))))) p)
    (s : M.Deform p (a ++ x :: (b ++ y :: (c ++ z :: (d ++
      inv x :: (e ++ inv y :: (f ++ inv z :: g)))))) [])
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1)
    (once : ∀ l, l ∈ a ++ b ++ c ++ d ++ e ++ f ++ g → l.1 ≠ x.1 ∧ l.1 ≠ y.1 ∧ l.1 ≠ z.1) :
    ∃ n q, ∀ w : List (Letter I E), [x, y, z].Perm w → M.Play n w q := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  obtain ⟨r, h1, h2⟩ := h.split
  have t := same_rotate (s.same h.first)
  have k := h2.append h1
  obtain ⟨xy', yz', zx', n, q, o⟩ := interlaced_from (M := M) (p := r) (x := x) (y := y) (z := z)
    (b := b) (c := c) (d := d) (e := e) (f := f) (g := g ++ a)
    (by simpa only [List.append_assoc, List.cons_append] using k)
    (by simpa only [List.append_assoc, List.cons_append] using t) xy yz zx (fun l m => once l (by
      simp only [List.mem_append] at m ⊢
      rcases m with (((((m | m) | m) | m) | m) | (m | m)) <;> simp [m]))
  refine ⟨n, q, fun w pw => (o.swap (perm_swap pw fun u v hu hv ne => ?_)).1⟩
  have J := com_indep M
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact (ne rfl).elim
    | exact xy'
    | exact yz'
    | exact zx'
    | exact J.symm xy'
    | exact J.symm yz'
    | exact J.symm zx'

end Three

/-! ## The three places must not be crossed in between

Three parts with two places each, of which at most one may be up. Each goes up and down, one after
the other, and then the same again. This can be shrunk. The first way up of each part and its second
way down interlace, but no pose allows two of the ways up one after the other. -/

section Needed

def oneUp : Machine (Fin 3) Bool Unit where
  low _ := false
  high _ := true
  own _ _ := True
  ok _ _ x y := ¬ (x = true ∧ y = true)

def up (i : Fin 3) : Letter (Fin 3) Unit := ((i, ()), true)

/-- The parts of the list go up and down at once, one after the other. -/
def hops : List (Fin 3) → List (Letter (Fin 3) Unit)
  | [] => []
  | i :: l => up i :: inv (up i) :: hops l

theorem hops_shrink : ∀ l : List (Fin 3),
    oneUp.Play (fun _ => false) (hops l) (fun _ => false) ∧
      oneUp.Deform (fun _ => false) (hops l) []
  | [] => ⟨.stop ⟨fun _ => trivial, fun _ _ _ h => by cases h.1⟩, .refl _ _⟩
  | i :: l => by
    have h0 : oneUp.Legal fun _ => false := ⟨fun _ => trivial, fun _ _ _ h => by cases h.1⟩
    have h1 : oneUp.Legal fun j => decide (j = i) := by
      refine ⟨fun _ => trivial, fun a b n h => n ?_⟩
      exact (of_decide_eq_true h.1).trans (of_decide_eq_true h.2).symm
    have s : oneUp.Step (fun _ => false) (up i) fun j => decide (j = i) :=
      ⟨rfl, decide_eq_true rfl, fun j n => decide_eq_false n⟩
    obtain ⟨k, d⟩ := hops_shrink l
    exact ⟨.move h0 s (.move h1 s.inv k), (Machine.Deform.back _ h1 s).trans d⟩

theorem once_needed : ∃ (p : Fin 3 → Bool) (x y z : Letter (Fin 3) Unit)
    (b c d e f g : List (Letter (Fin 3) Unit)),
    oneUp.Play p (x :: (b ++ y :: (c ++ z :: (d ++
      inv x :: (e ++ inv y :: (f ++ inv z :: g)))))) p ∧
    oneUp.Deform p (x :: (b ++ y :: (c ++ z :: (d ++
      inv x :: (e ++ inv y :: (f ++ inv z :: g)))))) [] ∧
    x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ z.1 ≠ x.1 ∧ ¬ ∃ n q w, oneUp.Play n (x :: y :: w) q := by
  have h := hops_shrink [0, 1, 2, 0, 1, 2]
  refine ⟨fun _ => false, up 0, up 1, up 2, [inv (up 0)], [inv (up 1)], [inv (up 2), up 0],
    [up 1], [up 2], [], h.1, h.2, by decide, by decide, by decide, ?_⟩
  rintro ⟨n, q, w, k⟩
  cases k with
  | move _ s k =>
    cases k with
    | move _ t k =>
      refine k.first.two 0 1 (by decide) ⟨?_, t.stop⟩
      rw [t.rest 0 (by decide)]; exact s.stop

end Needed

end IdleLoop
