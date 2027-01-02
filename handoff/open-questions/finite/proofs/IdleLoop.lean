-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import StepGraphs
import Unwind
import UnwindBars
/-!
The loop that changes nothing, checked without geometry.

The machine has any number of parts. Each part has its own track, made of pieces that join two
places, so an interval, a circle or any graph is allowed. Rules concern one or two parts at a time.
This is the machine of Unwind.lean.

* `meet`: the words `u` and `v` of two shortest plays have a common part that cancels when they are
  put together, and nothing else cancels.
* `three_regions`: a region prescribes a set of places for every part. Let a closed play consist of
  three parts in three regions. If it can be shrunk to nothing, then some legal pose lies in all
  three regions.
* `idle_loop`: if a rule allows exactly seven of the eight settings of some three switches, every
  exact machine has a closed play that shows six settings in turn, no such play can be shrunk, and
  the closed walk of the settings can be shrunk.
* `idle_bars`, `idle_or`: the same for the straight bars of PairGates.lean, and for the rule
  "at least one of k is on" with k at least 3.

The note proves `three_regions` from nonpositive curvature and the Helly property. The proof here
uses only the normal form of Unwind.lean. Continuous motion is not treated.
See research/bars/idle_loop.md.
-/

namespace IdleLoop

open Unwind

/-! ## Two shortest words put together -/

section Words

variable {α : Type} {ind : α → α → Prop} [DecidableRel ind] [DecidableEq α]

/-- A letter that is missing in `x` and is found in `x ++ y` passes all of `x`. -/
theorem pull_beyond {a : α} : ∀ {x y v : List α}, pull ind a x = none →
    pull ind a (x ++ y) = some v → (∀ b, b ∈ x → ind a b) ∧ ∃ y', pull ind a y = some y'
  | [], _, v, _, h => ⟨fun _ m => (List.not_mem_nil _ m).elim,v,h⟩
  | b :: x, y, v, n, h => by
    by_cases e : b = a
    · subst e; rw [pull_same] at n; cases n
    · by_cases k : ind a b
      · rw [pull_pass _ e k] at n
        rw [List.cons_append,pull_pass _ e k] at h
        have n' : pull ind a x = none := by
          cases t : pull ind a x with
          | none => rfl
          | some _ => rw [t] at n; cases n
        cases t : pull ind a (x ++ y) with
        | none => rw [t] at h; cases h
        | some v' =>
          obtain ⟨all,found⟩ := pull_beyond n' t
          refine ⟨fun c m => ?_,found⟩
          cases m with
          | head => exact k
          | tail _ m => exact all c m
      · rw [List.cons_append,pull_stop _ e k] at h; cases h

end Words

section Letters

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

/-- If two tight words are not tight together, the first can end with a letter that is the reverse
of a possible first letter of the second. -/
theorem seam (I : Indep com) : ∀ {m y : List (G × Bool)}, Tight com m → Tight com y →
    ¬ Tight com (m ++ y) → ∃ a m' y', Swap (free com) m (m' ++ [a]) ∧
      Swap (free com) y (inv a :: y')
  | [], _, _, hy, n => absurd hy n
  | b :: m, y, hm, hy, n => by
    by_cases t : Tight com (m ++ y)
    · cases k : pull (free com) (inv b) (m ++ y) with
      | none => exact absurd ⟨k,t⟩ n
      | some v =>
        obtain ⟨all,y',hy'⟩ := pull_beyond hm.1 k
        refine ⟨b,m,y',?_,pull_swap (free_indep I) hy'⟩
        have := Swap.through (ind := free com) (a := b) m [] all
        rwa [List.append_nil] at this
    · obtain ⟨a,m',y',h1,h2⟩ := seam I hm.2 hy t
      exact ⟨a,b :: m',y',.head b h1,h2⟩

/-- **Where two shortest plays part.** Two tight words are, up to exchanges, `m x` and the reverse
of `x` followed by `y`, where `m y` is tight. -/
theorem meet (I : Indep com) : ∀ (n : Nat) {u v : List (G × Bool)}, u.length ≤ n →
    Tight com u → Tight com v → ∃ m x y, Swap (free com) u (m ++ x) ∧
      Swap (free com) v (back x ++ y) ∧ Tight com (m ++ y) := by
  intro n
  induction n with
  | zero =>
    intro u v le _ hv
    have : u = [] := List.length_eq_zero.1 (Nat.le_zero.1 le)
    subst this
    exact ⟨[],[],v,.refl _,.refl _,hv⟩
  | succ n ih =>
    intro u v le hu hv
    by_cases t : Tight com (u ++ v)
    · exact ⟨u,[],v,by rw [List.append_nil]; exact .refl _,.refl _,t⟩
    · obtain ⟨a,m',y',h1,h2⟩ := seam I hu hv t
      have len : m'.length ≤ n := by
        have := h1.length
        rw [List.length_append,List.length_singleton] at this
        omega
      obtain ⟨m,x,y,k1,k2,k3⟩ := ih len (Clear.left (hu.swap I h1)) (hv.swap I h2).2
      refine ⟨m,x ++ [a],y,?_,?_,k3⟩
      · rw [← List.append_assoc]; exact h1.trans (k1.append_right [a])
      · have : back (x ++ [a]) = inv a :: back x := by
          simp [back,List.map_append,List.reverse_append]
        rw [this]; exact h2.trans (.head _ k2)

omit [DecidableRel com] [DecidableEq G] in
theorem back_length (w : List (G × Bool)) : (back w).length = w.length := by
  simp [back]

omit [DecidableRel com] [DecidableEq G] in
theorem back_back (w : List (G × Bool)) : back (back w) = w := by
  simp [back,List.map_reverse,Function.comp_def,inv_inv]

omit [DecidableRel com] [DecidableEq G] in
theorem same_back_back {u v : List (G × Bool)} (h : Same com u v) :
    Same com (back u) (back v) := by
  have h1 : Same com (back u ++ (v ++ back v)) (back u) := by
    have := (same_back (com := com) v).append_left (back u)
    rwa [List.append_nil] at this
  have h2 : Same com (back u ++ (v ++ back v)) (back v) := by
    rw [← List.append_assoc]
    exact ((h.symm.append_left (back u)).trans (back_same u)).append_right (back v)
  exact h1.symm.trans h2

theorem back_tight (I : Indep com) {w : List (G × Bool)} (h : Tight com w) :
    unwind com (back w) = back w := by
  apply unwind_eq I
  apply Nat.le_antisymm (unwind_le I _)
  have s := same_back_back (unwind_same I (back w))
  rw [back_back] at s
  have := unwind_least I s
  rwa [h.unwind,back_length,← back_length w] at this

end Letters

/-! ## Three regions -/

section Regions

variable {I V E : Type} {M : Machine I V E} {p q r s : I → V} {u v w : List (Letter I E)}

/-- The machine in which part `i` may use only the places in `R i`. -/
def inside (M : Machine I V E) (R : I → V → Prop) : Machine I V E where
  low := M.low
  high := M.high
  own i x := M.own i x ∧ R i x
  ok := M.ok

theorem inside_legal {R : I → V → Prop} : (inside M R).Legal p ↔ M.Legal p ∧ ∀ i, R i (p i) :=
  ⟨fun h => ⟨⟨fun i => (h.one i).1,h.two⟩,fun i => (h.one i).2⟩,
    fun h => ⟨fun i => ⟨h.1.one i,h.2 i⟩,h.1.two⟩⟩

theorem inside_step {R : I → V → Prop} {a : Letter I E} : (inside M R).Step p a q ↔ M.Step p a q :=
  ⟨fun h => ⟨h.start,h.stop,h.rest⟩,fun h => ⟨h.start,h.stop,h.rest⟩⟩

theorem leave {R : I → V → Prop} (h : (inside M R).Play p w q) : M.Play p w q := by
  induction h with
  | stop h => exact .stop (inside_legal.1 h).1
  | move h s _ ih => exact .move (inside_legal.1 h).1 (inside_step.1 s) ih

theorem split : ∀ {u : List (Letter I E)} {p}, M.Play p (u ++ v) q →
    ∃ z, M.Play p u z ∧ M.Play z v q
  | [], p, h => ⟨p,.stop h.first,h⟩
  | a :: u, p, h => by
    cases h with
    | move hp s h =>
      obtain ⟨z,h1,h2⟩ := split h
      exact ⟨z,.move hp s h1,h2⟩

theorem reverse (h : M.Play p w q) : M.Play q (back w) p := by
  induction h with
  | stop h => exact .stop h
  | move hp s k ih => rw [back_cons]; exact ih.append (.move k.first s.inv (.stop hp))

/-- **Three regions that meet in pairs.** A closed play runs first in the region `R₁`, then in
`R₂` and then in `R₃`. If it can be shrunk to nothing, some legal pose lies in all three. -/
theorem three_regions {R₁ R₂ R₃ : I → V → Prop} (h1 : (inside M R₁).Play p u q)
    (h2 : (inside M R₂).Play q v r) (h3 : (inside M R₃).Play r w p)
    (d : M.Deform p (u ++ (v ++ w)) []) :
    ∃ z, M.Legal z ∧ (∀ i, R₁ i (z i)) ∧ (∀ i, R₂ i (z i)) ∧ ∀ i, R₃ i (z i) := by
  letI : DecidableEq I := Classical.typeDecidableEq I
  letI : DecidableEq E := Classical.typeDecidableEq E
  letI dec : DecidableRel M.com := fun _ _ => Classical.propDecidable _
  letI d1 : DecidableRel (inside M R₁).com := dec
  letI d2 : DecidableRel (inside M R₂).com := dec
  letI d3 : DecidableRel (inside M R₃).com := dec
  have J := com_indep M
  have whole : Same M.com (u ++ (v ++ w)) [] := d.same (leave h1).first
  -- shortest plays inside the regions
  have k1 : (inside M R₁).Play p (unwind M.com u) q := h1.unwind.1
  have k2 : (inside M R₂).Play q (unwind M.com v) r := h2.unwind.1
  have k3 : (inside M R₃).Play r (unwind M.com w) p := h3.unwind.1
  obtain ⟨m,x,y,e1,e2,t⟩ := meet J _ (Nat.le_refl _) (unwind_tight J u) (unwind_tight J v)
  have k1 : (inside M R₁).Play p (m ++ x) q := (Machine.Play.swap (M := inside M R₁) e1 k1).1
  have k2 : (inside M R₂).Play q (back x ++ y) r := (Machine.Play.swap (M := inside M R₂) e2 k2).1
  -- the third play is the reverse of `m y`
  have e3 : Swap (free M.com) (unwind M.com w) (back (m ++ y)) := by
    have su : Same M.com u (m ++ x) := (unwind_same J u).trans e1.same
    have sv : Same M.com v (back x ++ y) := (unwind_same J v).trans e2.same
    have suv : Same M.com (u ++ v) (m ++ y) := by
      refine (su.append_right v).trans ((sv.append_left (m ++ x)).trans ?_)
      have := ((same_back (com := M.com) x).append_right y).append_left m
      simpa only [List.append_assoc,List.nil_append] using this
    have sw : Same M.com w (back (m ++ y)) := by
      have a : Same M.com (back (u ++ v) ++ ((u ++ v) ++ w)) w := by
        rw [← List.append_assoc]; exact (back_same (u ++ v)).append_right w
      have b : Same M.com (back (u ++ v) ++ ((u ++ v) ++ w)) (back (u ++ v)) := by
        have := whole.append_left (back (u ++ v))
        rwa [List.append_nil,← List.append_assoc u v w] at this
      exact (a.symm.trans b).trans (same_back_back suv)
    have := unwind_congr J sw
    rwa [back_tight J t] at this
  have k3 : (inside M R₃).Play r (back y ++ back m) p := by
    have := (Machine.Play.swap (M := inside M R₃) e3 k3).1
    have e : back (m ++ y) = back y ++ back m := by
      simp [back,List.map_append,List.reverse_append]
    rwa [e] at this
  obtain ⟨z,a1,b1⟩ := split k1
  obtain ⟨z2,a2,b2⟩ := split k2
  obtain ⟨z3,a3,_⟩ := split k3
  have z12 : z = z2 := (leave (reverse b1)).unique (leave a2)
  have z23 : z2 = z3 := (leave (reverse b2)).unique (leave a3)
  subst z12; subst z23
  exact ⟨z,(leave a1).last,(inside_legal.1 a1.last).2,(inside_legal.1 a2.last).2,
    (inside_legal.1 a3.last).2⟩

end Regions

/-! ## Switches on the parts -/

section Switches

variable {I V E W : Type} {M : Machine I V E} {p q r : I → V} {w : List (Letter I E)}

/-- The parts that the player watches. Every switch `v` watches its own part and is on at some
places of its track. -/
structure Watch (W I V : Type) where
  bar : W → I
  on : W → V → Bool
  apart : ∀ v w, bar v = bar w → v = w

/-- The setting that a pose shows. -/
def Watch.read (d : Watch W I V) (p : I → V) : W → Bool := fun v => d.on v (p (d.bar v))

/-- The machine with its silent and its visible steps, in the terms of PairGates.lean. -/
def tour (M : Machine I V E) (d : Watch W I V) : PairGates.System (I → V) W where
  legal := M.Legal
  quiet p q := M.Legal p ∧ M.Legal q ∧ (∃ a, M.Step p a q) ∧ d.read p = d.read q
  event p v q := M.Legal p ∧ M.Legal q ∧ (∃ a, M.Step p a q) ∧ PairGates.Flip v (d.read p) (d.read q)

/-- The machine is exact for the set `A` of settings. -/
def Exact (M : Machine I V E) (d : Watch W I V) (A : (W → Bool) → Prop) : Prop :=
  PairGates.Exact (tour M d) (PairGates.bits A) d.read

/-- `Told M d p w l q`: the play `w` leads from `p` to `q`, and `l` lists the switches that change
on the way, in order. -/
inductive Told (M : Machine I V E) (d : Watch W I V) :
    (I → V) → List (Letter I E) → List W → (I → V) → Prop
  | stop {p} : M.Legal p → Told M d p [] [] p
  | silent {p q r a w l} : M.Legal p → M.Step p a q → d.read p = d.read q →
      Told M d q w l r → Told M d p (a :: w) l r
  | change {p q r a w v l} : M.Legal p → M.Step p a q → PairGates.Flip v (d.read p) (d.read q) →
      Told M d q w l r → Told M d p (a :: w) (v :: l) r

variable {d : Watch W I V} {A : (W → Bool) → Prop} {l : List W} {v : W}

theorem Told.play (h : Told M d p w l q) : M.Play p w q := by
  induction h with
  | stop h => exact .stop h
  | silent h s _ _ ih => exact .move h s ih
  | change h s _ _ ih => exact .move h s ih

theorem told_of (h : PairGates.Play (tour M d) p l q) : M.Legal q → ∃ w, Told M d p w l q := by
  induction h with
  | stop _ => exact fun h => ⟨[],.stop h⟩
  | silent k _ ih =>
    intro h
    obtain ⟨w,t⟩ := ih h
    obtain ⟨hp,_,⟨a,s⟩,e⟩ := k
    exact ⟨a :: w,.silent hp s e t⟩
  | change k _ ih =>
    intro h
    obtain ⟨w,t⟩ := ih h
    obtain ⟨hp,_,⟨a,s⟩,e⟩ := k
    exact ⟨a :: w,.change hp s e t⟩

/-- A play can be cut where its list of changes is cut. -/
theorem Told.cut (h : Told M d p w l q) : ∀ {l₁ l₂}, l = l₁ ++ l₂ →
    ∃ w₁ w₂ m, w = w₁ ++ w₂ ∧ Told M d p w₁ l₁ m ∧ Told M d m w₂ l₂ q := by
  induction h with
  | stop h =>
    intro l₁ l₂ e
    obtain ⟨e1,e2⟩ := List.append_eq_nil.1 e.symm
    subst e1; subst e2
    exact ⟨[],[],_,rfl,.stop h,.stop h⟩
  | silent h s e _ ih =>
    intro l₁ l₂ k
    obtain ⟨w₁,w₂,m,e1,h1,h2⟩ := ih k
    exact ⟨_ :: w₁,w₂,m,by rw [e1]; rfl,.silent h s e h1,h2⟩
  | @change p q r a w v l h s e t ih =>
    intro l₁ l₂ k
    cases l₁ with
    | nil =>
      have k : v :: l = l₂ := k
      subst k
      exact ⟨[],a :: w,p,rfl,.stop h,.change h s e t⟩
    | cons b l₁ =>
      rw [List.cons_append] at k
      obtain ⟨k1,k2⟩ := List.cons.inj k
      subst k1
      obtain ⟨w₁,w₂,m,e1,h1,h2⟩ := ih k2
      exact ⟨a :: w₁,w₂,m,by rw [e1]; rfl,.change h s e h1,h2⟩

/-- A switch that is not in the list of changes stands still. -/
theorem Told.still (h : Told M d p w l q) : v ∉ l → d.read q v = d.read p v := by
  induction h with
  | stop _ => exact fun _ => rfl
  | silent _ _ e _ ih => intro n; rw [ih n,e]
  | change _ _ e _ ih =>
    intro n
    rw [ih fun m => n (.tail _ m)]
    exact e.2 v fun k => n (k ▸ .head _)

/-- A switch that is once in the list of changes ends in its other state. -/
theorem Told.once (h : Told M d p w l q) : ∀ {l₁ l₂}, l = l₁ ++ v :: l₂ → v ∉ l₁ → v ∉ l₂ →
    d.read q v ≠ d.read p v := by
  intro l₁ l₂ e n1 n2
  obtain ⟨w₁,w₂,m,-,h1,h2⟩ := h.cut e
  have e1 := h1.still n1
  rw [← e1]
  clear e1 h1 h e
  generalize hl : v :: l₂ = l at h2
  induction h2 with
  | stop _ => cases hl
  | silent _ _ e _ ih => rw [e]; exact ih hl
  | change _ _ e t _ =>
    obtain ⟨k1,k2⟩ := List.cons.inj hl
    subst k1; subst k2
    rw [t.still n2]; exact e.1

/-- All switches in `K` read as in `z`. -/
def Region (d : Watch W I V) (K : W → Prop) (z : W → Bool) : I → V → Prop :=
  fun i x => ∀ v, K v → d.bar v = i → d.on v x = z v

theorem region_iff {K : W → Prop} {z : W → Bool} :
    (∀ i, Region d K z i (p i)) ↔ ∀ v, K v → d.read p v = z v :=
  ⟨fun h v k => h _ v k rfl,fun h i v k e => by subst e; exact h v k⟩

theorem Told.inside {K : W → Prop} {z : W → Bool} (h : Told M d p w l q)
    (rest : ∀ v, K v → v ∉ l) (start : ∀ v, K v → d.read p v = z v) :
    (inside M (Region d K z)).Play p w q := by
  induction h with
  | stop h => exact .stop (inside_legal.2 ⟨h,region_iff.2 start⟩)
  | silent h s e _ ih =>
    exact .move (inside_legal.2 ⟨h,region_iff.2 start⟩) (inside_step.2 s)
      (ih rest fun v k => by rw [← e]; exact start v k)
  | change h s e _ ih =>
    refine .move (inside_legal.2 ⟨h,region_iff.2 start⟩) (inside_step.2 s)
      (ih (fun v k m => rest v k (.tail _ m)) fun v k => ?_)
    rw [e.2 v fun n => rest v k (n ▸ .head _)]; exact start v k

/-- **Seven of eight.** With every other switch as in `z`, the three switches `a`, `b`, `c` may take
every setting except the one in `z`. -/
structure Corner (A : (W → Bool) → Prop) (a b c : W) (z : W → Bool) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  missing : ¬ A z
  others : ∀ s, (∀ v, v ≠ a → v ≠ b → v ≠ c → s v = z v) → s ≠ z → A s

open Classical in
/-- The setting `z` with the switches in `l` changed. -/
noncomputable def turned (z : W → Bool) (l : List W) : W → Bool := fun v => if v ∈ l then !z v else z v

theorem turned_mem {z : W → Bool} (h : v ∈ l) : turned z l v = !z v := if_pos h
theorem turned_not {z : W → Bool} (h : v ∉ l) : turned z l v = z v := if_neg h

/-- One step of a walk on settings. -/
def Near (s t : W → Bool) : Prop := ∃ v, PairGates.Flip v s t

theorem turn_on {z : W → Bool} {l m : List W} (v : W) (out : v ∉ l) (into : v ∈ m)
    (rest : ∀ u, u ≠ v → (u ∈ l ↔ u ∈ m)) : PairGates.Flip v (turned z l) (turned z m) := by
  refine ⟨?_,fun u n => ?_⟩
  · rw [turned_not out,turned_mem into]; cases z v <;> exact Bool.noConfusion
  · by_cases k : u ∈ l
    · rw [turned_mem k,turned_mem ((rest u n).1 k)]
    · rw [turned_not k,turned_not fun j => k ((rest u n).2 j)]

variable {a b c : W} {z : W → Bool}

theorem Corner.allowed (h : Corner A a b c z) {l : List W} (ne : ∃ v, v ∈ l)
    (sub : ∀ v, v ∈ l → v = a ∨ v = b ∨ v = c) : A (turned z l) := by
  apply h.others
  · intro v na nb nc
    exact turned_not fun m => by rcases sub v m with k | k | k <;> contradiction
  · obtain ⟨v,m⟩ := ne
    intro e
    have := congrFun e v
    rw [turned_mem m] at this
    revert this
    cases z v <;> exact Bool.noConfusion

/-- The six settings around the missing one, each a single change from the next. -/
theorem Corner.flips (h : Corner A a b c z) :
    PairGates.Flip b (turned z [a]) (turned z [a,b]) ∧
    PairGates.Flip a (turned z [a,b]) (turned z [b]) ∧
    PairGates.Flip c (turned z [b]) (turned z [b,c]) ∧
    PairGates.Flip b (turned z [b,c]) (turned z [c]) ∧
    PairGates.Flip a (turned z [c]) (turned z [c,a]) ∧
    PairGates.Flip c (turned z [c,a]) (turned z [a]) := by
  have ab := h.ab; have ac := h.ac; have bc := h.bc
  refine ⟨turn_on b ?_ ?_ ?_,(turn_on a ?_ ?_ ?_).back,turn_on c ?_ ?_ ?_,
    (turn_on b ?_ ?_ ?_).back,turn_on a ?_ ?_ ?_,(turn_on c ?_ ?_ ?_).back⟩ <;>
    simp [ab,ac,bc,ab.symm,ac.symm,bc.symm] <;> intro u n <;> simp [n]

/-- The walk around the six settings, as a list of changes. -/
theorem Corner.walk (h : Corner A a b c z) :
    PairGates.Walk (PairGates.bits A) (turned z [a]) [b,a,c,b,a,c] (turned z [a]) := by
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := h.flips
  have al : ∀ {l : List W}, (∃ v, v ∈ l) → (∀ v, v ∈ l → v = a ∨ v = b ∨ v = c) →
      A (turned z l) := h.allowed
  have a1 : A (turned z [a]) := al ⟨a,by simp⟩ (by simp)
  have a2 : A (turned z [a,b]) := al ⟨a,by simp⟩ (by simp)
  have a3 : A (turned z [b]) := al ⟨b,by simp⟩ (by simp)
  have a4 : A (turned z [b,c]) := al ⟨b,by simp⟩ (by simp)
  have a5 : A (turned z [c]) := al ⟨c,by simp⟩ (by simp)
  have a6 : A (turned z [c,a]) := al ⟨c,by simp⟩ (by simp)
  exact .move ⟨a1,a2,f1⟩ (.move ⟨a2,a3,f2⟩ (.move ⟨a3,a4,f3⟩ (.move ⟨a4,a5,f4⟩
    (.move ⟨a5,a6,f5⟩ (.move ⟨a6,a1,f6⟩ (.stay _))))))

/-- **On paper the walk shrinks.** Three squares meet at the setting opposite the missing one. -/
theorem Corner.shrinks (h : Corner A a b c z) :
    StepGraphs.Homotopic Near A (turned z [a]) [turned z [a,b],turned z [b],turned z [b,c],
      turned z [c],turned z [c,a],turned z [a]] [] := by
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := h.flips
  have ab := h.ab; have ac := h.ac; have bc := h.bc
  have al : ∀ {l : List W}, (∃ v, v ∈ l) → (∀ v, v ∈ l → v = a ∨ v = b ∨ v = c) →
      A (turned z l) := h.allowed
  have a2 : A (turned z [a,b]) := al ⟨a,by simp⟩ (by simp)
  have a3 : A (turned z [b]) := al ⟨b,by simp⟩ (by simp)
  have a4 : A (turned z [b,c]) := al ⟨b,by simp⟩ (by simp)
  have a5 : A (turned z [c]) := al ⟨c,by simp⟩ (by simp)
  have a6 : A (turned z [c,a]) := al ⟨c,by simp⟩ (by simp)
  have a7 : A (turned z [a,b,c]) := al ⟨a,by simp⟩ (by simp)
  have g2 : PairGates.Flip c (turned z [a,b]) (turned z [a,b,c]) := by
    refine turn_on c ?_ ?_ ?_ <;> simp [ac.symm,bc.symm]
    intro u n; simp [n]
  have g4 : PairGates.Flip a (turned z [b,c]) (turned z [a,b,c]) := by
    refine turn_on a ?_ ?_ ?_ <;> simp [ab,ac]
    intro u n; simp [n]
  have g6 : PairGates.Flip b (turned z [c,a]) (turned z [a,b,c]) := by
    refine turn_on b ?_ ?_ ?_ <;> simp [ab.symm,bc]
    intro u n
    simp only [n,false_or]
    exact ⟨Or.symm,Or.symm⟩
  have h1 : StepGraphs.Homotopic Near A (turned z [a,b]) [turned z [b],turned z [b,c],
      turned z [c],turned z [c,a],turned z [a]] [turned z [a,b,c],turned z [b,c],
      turned z [c],turned z [c,a],turned z [a]] :=
    .square _ a3 a4 a7 ⟨_,f2⟩ ⟨_,f3⟩ ⟨_,g2⟩ ⟨_,g4.back⟩
  have h2 : StepGraphs.Homotopic Near A (turned z [b,c])
      [turned z [c],turned z [c,a],turned z [a]]
      [turned z [a,b,c],turned z [c,a],turned z [a]] :=
    .square _ a5 a6 a7 ⟨_,f4⟩ ⟨_,f5⟩ ⟨_,g4⟩ ⟨_,g6.back⟩
  have h3 : StepGraphs.Homotopic Near A (turned z [a,b,c]) [turned z [b,c],turned z [a,b,c],
      turned z [c,a],turned z [a]] [turned z [c,a],turned z [a]] := .back _ a4 ⟨_,g4.back⟩
  have h4 : StepGraphs.Homotopic Near A (turned z [a]) [turned z [a,b],turned z [a,b,c],
      turned z [c,a],turned z [a]] [turned z [c,a],turned z [a,b,c],turned z [c,a],turned z [a]] :=
    .square _ a2 a7 a6 ⟨_,f1⟩ ⟨_,g2⟩ ⟨_,f6.back⟩ ⟨_,g6⟩
  have h5 : StepGraphs.Homotopic Near A (turned z [c,a]) [turned z [a,b,c],turned z [c,a],
      turned z [a]] [turned z [a]] := .back _ a7 ⟨_,g6⟩
  have h6 : StepGraphs.Homotopic Near A (turned z [a]) [turned z [c,a],turned z [a]] [] :=
    .back _ a6 ⟨_,f6.back⟩
  exact (StepGraphs.Homotopic.cons a2 ⟨_,f1⟩ (h1.trans (.cons a7 ⟨_,g2⟩
    ((StepGraphs.Homotopic.cons a4 ⟨_,g4.back⟩ h2).trans h3)))).trans
      (h4.trans ((StepGraphs.Homotopic.cons a6 ⟨_,f6.back⟩ h5).trans h6))

/-- A closed play around the six settings cannot be shrunk. Only soundness is used. -/
theorem Corner.stuck (h : Corner A a b c z) (sound : ∀ p, M.Legal p → A (d.read p))
    (start : d.read p = turned z [a]) (t : Told M d p w [b,a,c,b,a,c] p) :
    ¬ M.Deform p w [] := by
  intro shrink
  have ab := h.ab; have ac := h.ac; have bc := h.bc
  obtain ⟨u,w',q,e1,t1,t'⟩ := t.cut (l₁ := [b,a]) (l₂ := [c,b,a,c]) rfl
  obtain ⟨v,w'',r,e2,t2,t3⟩ := t'.cut (l₁ := [c,b]) (l₂ := [a,c]) rfl
  subst e1; subst e2
  let K : W → W → Prop := fun x v => v = x ∨ (v ≠ a ∧ v ≠ b ∧ v ≠ c)
  have bool : ∀ {x y k : Bool}, x ≠ y → y = !k → x = k := by decide
  have h1 := t1.inside (K := K c) (z := z)
    (by rintro v (k | k) m <;> simp at m <;> rcases m with m | m <;> simp_all)
    (by rintro v (k | k) <;> rw [start] <;> apply turned_not <;> simp_all [Ne.symm])
  have far : ∀ v, v ≠ a → v ≠ b → v ≠ c → d.read q v = z v ∧ d.read r v = z v := by
    intro v k1 k2 k3
    have e1 : d.read q v = z v := by
      rw [t1.still (by simp [k1,k2]),start]; exact turned_not (by simp [k1])
    exact ⟨e1,by rw [t2.still (by simp [k2,k3])]; exact e1⟩
  have qa : d.read q a = z a :=
    bool (t1.once (l₁ := [b]) (l₂ := []) rfl (by simp [ab]) (by simp))
      (by rw [start]; exact turned_mem (by simp))
  have qb : d.read q b = !z b := by
    have := t1.once (v := b) (l₁ := []) (l₂ := [a]) rfl (by simp) (by simp [ab.symm])
    rw [start,turned_not (by simp [ab.symm])] at this
    revert this; cases d.read q b <;> cases z b <;> simp
  have rb : d.read r b = z b :=
    bool (t2.once (l₁ := [c]) (l₂ := []) rfl (by simp [bc]) (by simp)) qb
  have h2 := t2.inside (K := K a) (z := z)
    (by rintro v (k | k) m <;> simp at m <;> rcases m with m | m <;> simp_all)
    (by
      rintro v (k | ⟨k1,k2,k3⟩)
      · subst k; exact qa
      · exact (far v k1 k2 k3).1)
  have h3 := t3.inside (K := K b) (z := z)
    (by rintro v (k | k) m <;> simp at m <;> rcases m with m | m <;> simp_all)
    (by
      rintro v (k | ⟨k1,k2,k3⟩)
      · subst k; exact rb
      · exact (far v k1 k2 k3).2)
  obtain ⟨s,ls,s1,s2,s3⟩ := three_regions h1 h2 h3 shrink
  have : d.read s = z := by
    funext v
    by_cases k1 : v = a
    · exact region_iff.1 s2 v (Or.inl k1)
    · by_cases k2 : v = b
      · exact region_iff.1 s3 v (Or.inl k2)
      · by_cases k3 : v = c
        · exact region_iff.1 s1 v (Or.inl k3)
        · exact region_iff.1 s1 v (Or.inr ⟨k1,k2,k3⟩)
  exact h.missing (this ▸ sound s ls)

/-- **The loop that changes nothing.** Let an exact machine, with any number of hidden parts, any
tracks and rules about one or two parts at a time, show a rule that allows exactly seven of the
eight settings of the switches `a`, `b`, `c` while all others are as in `z`.

Then some closed play shows the six settings next to the missing one in turn. No closed play that
does so can be shrunk to nothing by exchanging two steps across a legal square and by deleting or
inserting a step and its reverse. The closed walk of the six settings can be shrunk. -/
theorem idle_loop (ex : Exact M d A) (h : Corner A a b c z) :
    (∃ p w, d.read p = turned z [a] ∧ Told M d p w [b,a,c,b,a,c] p) ∧
    (∀ p w, d.read p = turned z [a] → Told M d p w [b,a,c,b,a,c] p →
      M.Play p w p ∧ ¬ M.Deform p w []) ∧
    StepGraphs.Homotopic Near A (turned z [a]) [turned z [a,b],turned z [b],turned z [b,c],
      turned z [c],turned z [c,a],turned z [a]] [] := by
  refine ⟨?_,fun p w start t => ⟨t.play,h.stuck (fun _ => ex.sound) start t⟩,h.shrinks⟩
  obtain ⟨p,lp,hp⟩ := ex.full (s := turned z [a])
    (h.allowed ⟨a,by simp⟩ (by simp))
  obtain ⟨w,t⟩ := told_of (ex.lift h.walk lp lp hp hp) lp
  exact ⟨p,w,hp,t⟩

end Switches

/-! ## Straight bars -/

section Bars

variable {I W : Type} {N : PairGates.Machine I} {d : PairGates.View W I}
variable {A : (W → Bool) → Prop} {a b c : W} {z : W → Bool}

def watched (d : PairGates.View W I) : Watch W I Nat where
  bar := d.bar
  on := d.on
  apart := d.apart

/-- An exact machine of straight bars is an exact machine with tracks. -/
theorem bars_exact (ex : PairGates.Realizes N d A) : Exact (UnwindBars.track N) (watched d) A := by
  have same : ∀ p, (UnwindBars.track N).Legal p ↔ N.Legal p := fun _ => UnwindBars.legal_iff
  have step : ∀ {i p q}, PairGates.Slide i p q → ∃ a, (UnwindBars.track N).Step p a q := fun s =>
    let ⟨a,_,s⟩ := UnwindBars.slide_step s; ⟨a,s⟩
  have drift : ∀ {p q}, PairGates.Drift (N.play d) p q →
      PairGates.Drift (tour (UnwindBars.track N) (watched d)) p q := by
    intro p q h
    induction h with
    | stop p => exact .stop p
    | step k _ ih =>
      obtain ⟨hp,hq,⟨i,s⟩,e⟩ := k
      exact .step ⟨(same _).2 hp,(same _).2 hq,step s,e⟩ ih
  constructor
  · intro p hp; exact ex.sound ((same p).1 hp)
  · intro p q h; exact h.2.2.2
  · intro p v q h
    exact ⟨ex.sound ((same _).1 h.1),ex.sound ((same _).1 h.2.1),h.2.2.2⟩
  · intro s hs
    obtain ⟨p,hp,e⟩ := ex.full hs
    exact ⟨p,(same p).2 hp,e⟩
  · intro p q hp hq e
    exact drift (ex.joined ((same p).1 hp) ((same q).1 hq) e)
  · intro s v t h
    obtain ⟨p,q,hp,hq,e1,e2,k⟩ := ex.exits h
    exact ⟨p,q,(same p).2 hp,(same q).2 hq,e1,e2,(same p).2 hp,(same q).2 hq,step k.2.2.1,
      PairGates.event_flip k⟩

/-- From the pose `p` through the poses in `α` the switches in `l` change, in this order. -/
inductive Shows (d : PairGates.View W I) : (I → Nat) → List (I → Nat) → List W → Prop
  | stop (p) : Shows d p [] []
  | silent {p q α l} : d.read p = d.read q → Shows d q α l → Shows d p (q :: α) l
  | change {p q α v l} : PairGates.Flip v (d.read p) (d.read q) → Shows d q α l →
      Shows d p (q :: α) (v :: l)

theorem told_bars {p q : I → Nat} {α : List (I → Nat)} {l : List W}
    (h : StepGraphs.Play UnwindBars.near N.Legal p α q) : Shows d p α l →
    ∃ w, UnwindBars.Trail (UnwindBars.track N) p w α ∧
      Told (UnwindBars.track N) (watched d) p w l q := by
  induction h generalizing l with
  | stop h => intro k; cases k; exact ⟨[],.nil,.stop (UnwindBars.legal_iff.2 h)⟩
  | move h s _ ih =>
    intro k
    obtain ⟨i,s⟩ := s
    obtain ⟨a,_,s⟩ := UnwindBars.slide_step (N := N) s
    cases k with
    | silent e k =>
      obtain ⟨w,t,k⟩ := ih k
      exact ⟨a :: w,.cons s t,.silent (UnwindBars.legal_iff.2 h) s e k⟩
    | change e k =>
      obtain ⟨w,t,k⟩ := ih k
      exact ⟨a :: w,.cons s t,.change (UnwindBars.legal_iff.2 h) s e k⟩

theorem bars_told {p q : I → Nat} {w : List (Letter I Nat)} {l : List W}
    (h : Told (UnwindBars.track N) (watched d) p w l q) :
    ∃ α, StepGraphs.Play UnwindBars.near N.Legal p α q ∧ Shows d p α l := by
  induction h with
  | stop h => exact ⟨[],.stop (UnwindBars.legal_iff.1 h),.stop _⟩
  | silent h s e _ ih =>
    obtain ⟨α,k1,k2⟩ := ih
    exact ⟨_ :: α,.move (UnwindBars.legal_iff.1 h) ⟨_,UnwindBars.step_slide s⟩ k1,.silent e k2⟩
  | change h s e _ ih =>
    obtain ⟨α,k1,k2⟩ := ih
    exact ⟨_ :: α,.move (UnwindBars.legal_iff.1 h) ⟨_,UnwindBars.step_slide s⟩ k1,.change e k2⟩

/-- **The idle loop of straight bars.** The same statement for the machines of PairGates.lean. Plays
are lists of poses, and `Homotopic` is the deformation of StepGraphs.lean, on the machine as well as
on paper. -/
theorem idle_bars (ex : PairGates.Realizes N d A) (h : Corner A a b c z) :
    (∃ p α, d.read p = turned z [a] ∧ StepGraphs.Play UnwindBars.near N.Legal p α p ∧
      Shows d p α [b,a,c,b,a,c]) ∧
    (∀ p α, d.read p = turned z [a] → StepGraphs.Play UnwindBars.near N.Legal p α p →
      Shows d p α [b,a,c,b,a,c] → ¬ StepGraphs.Homotopic UnwindBars.near N.Legal p α []) ∧
    StepGraphs.Homotopic Near A (turned z [a]) [turned z [a,b],turned z [b],turned z [b,c],
      turned z [c],turned z [c,a],turned z [a]] [] := by
  letI : DecidableEq I := Classical.typeDecidableEq I
  obtain ⟨⟨p,w,hp,t⟩,no,paper⟩ := idle_loop (bars_exact ex) h
  refine ⟨?_,?_,paper⟩
  · obtain ⟨α,k1,k2⟩ := bars_told t
    exact ⟨p,α,hp,k1,k2⟩
  · intro p α hp k s shrink
    obtain ⟨w,t,told⟩ := told_bars k s
    exact (no p w hp told).2 ((UnwindBars.homotopic_iff t .nil told.play
      (.stop told.play.first)).1 shrink)

/-- "At least one is on" allows seven of the eight settings of any three switches while the others
are off. -/
theorem or_corner (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Corner (PairGates.Some : (W → Bool) → Prop) a b c fun _ => false where
  ab := ab
  ac := ac
  bc := bc
  missing h := let ⟨_,h⟩ := h; Bool.noConfusion h
  others s _ ne := by
    apply Classical.byContradiction
    intro none
    apply ne
    funext v
    cases h : s v with
    | false => rfl
    | true => exact absurd ⟨v,h⟩ none

/-- **Every exact lock for three or more switches has an idle loop.** -/
theorem idle_or (ex : PairGates.Realizes N d PairGates.Some) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : ∃ p α, StepGraphs.Play UnwindBars.near N.Legal p α p ∧
      Shows d p α [b,a,c,b,a,c] ∧ ¬ StepGraphs.Homotopic UnwindBars.near N.Legal p α [] :=
  let ⟨⟨p,α,hp,k,s⟩,no,_⟩ := idle_bars ex (or_corner ab ac bc)
  ⟨p,α,k,s,no p α hp k s⟩

end Bars

end IdleLoop
