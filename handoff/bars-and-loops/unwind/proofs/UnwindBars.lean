/-!
Straight bars, as in `PairGates.lean`, unwound by `Unwind.lean`.

Prepend `PairGates.lean`, `StepGraphs.lean` and `Unwind.lean`.

A family of bars with rules between pairs is a machine with tracks. The piece `n` of every track
joins the places `n` and `n + 1`. Plays and deformations written as lists of poses, as in
`StepGraphs.lean`, are the same as plays and deformations written as lists of steps. So the test of
`Unwind.lean` decides which plays of bars deform into each other.
-/

namespace UnwindBars

open Unwind

variable {I : Type} {N : PairGates.Machine I}

/-- Straight bars as a machine with tracks. -/
def track (N : PairGates.Machine I) : Machine I Nat Nat where
  low n := n
  high n := n + 1
  own i x := x ≤ N.top i
  ok := N.ok

/-- One bar moves by one place. -/
def near (p q : I → Nat) : Prop := ∃ i, PairGates.Slide i p q

theorem legal_iff {p : I → Nat} : (track N).Legal p ↔ N.Legal p :=
  ⟨fun h => ⟨h.one, h.two⟩, fun h => ⟨h.low, h.fit⟩⟩

variable {p q r : I → Nat} {a b : Letter I Nat} {u v w : List (Letter I Nat)}
variable {α β : List (I → Nat)}

theorem step_slide (h : (track N).Step p a q) : PairGates.Slide a.1.1 p q := by
  obtain ⟨⟨i, n⟩, d⟩ := a
  have h1 := h.start
  have h2 := h.stop
  refine ⟨?_, h.rest⟩
  cases d <;> simp only [Machine.source, Machine.target, track] at h1 h2 <;>
    simp at h1 h2 ⊢ <;> omega

theorem slide_step {i : I} (h : PairGates.Slide i p q) :
    ∃ a : Letter I Nat, a.1.1 = i ∧ (track N).Step p a q := by
  rcases h.one with e | e
  · exact ⟨((i, p i), true), rfl, rfl, e, h.rest⟩
  · exact ⟨((i, q i), false), rfl, e, rfl, h.rest⟩

/-- Two steps with the same bar and the same ends are equal. -/
theorem step_one (h : (track N).Step p a q) (k : (track N).Step p b q) : a = b := by
  have hs := step_slide h
  have ks := step_slide k
  have e : a.1.1 = b.1.1 := by
    apply Classical.byContradiction
    intro n
    have := ks.rest _ n
    rcases hs.one with o | o <;> omega
  obtain ⟨⟨i, n⟩, d⟩ := a
  obtain ⟨⟨j, m⟩, c⟩ := b
  cases e
  have h1 := h.start
  have h2 := h.stop
  have k1 := k.start
  have k2 := k.stop
  cases d <;> cases c <;> simp [Machine.source, Machine.target, track] at h1 h2 k1 k2 <;>
    first
    | (have : n = m := by omega
       subst this; rfl)
    | omega

/-- The list of poses after each step of a play. -/
inductive Trail (M : Machine I Nat Nat) :
    (I → Nat) → List (Letter I Nat) → List (I → Nat) → Prop
  | nil {p} : Trail M p [] []
  | cons {p q a w α} : M.Step p a q → Trail M q w α → Trail M p (a :: w) (q :: α)

theorem Trail.poses (h : Trail (track N) p w α) : ∀ {β}, Trail (track N) p w β → α = β := by
  induction h with
  | nil => intro β k; cases k; rfl
  | cons s _ ih =>
    intro β k
    cases k with
    | cons s' k => cases s.unique s'; rw [ih k]

theorem Trail.steps (h : Trail (track N) p u α) : ∀ {v}, Trail (track N) p v α → u = v := by
  induction h with
  | nil => intro v k; cases k; rfl
  | cons s _ ih =>
    intro v k
    cases k with
    | cons s' k => rw [step_one s s', ih k]

theorem trail_some (h : (track N).Play p w q) : ∃ α, Trail (track N) p w α := by
  induction h with
  | stop _ => exact ⟨[], .nil⟩
  | move _ s _ ih => obtain ⟨α, t⟩ := ih; exact ⟨_, .cons s t⟩

/-- Plays as lists of poses and plays as lists of steps are the same. -/
theorem play_iff : StepGraphs.Play near N.Legal p α q ↔
    ∃ w, Trail (track N) p w α ∧ (track N).Play p w q := by
  constructor
  · intro h
    induction h with
    | stop h => exact ⟨[], .nil, .stop (legal_iff.2 h)⟩
    | move h s _ ih =>
      obtain ⟨w, t, k⟩ := ih
      obtain ⟨i, s⟩ := s
      obtain ⟨a, _, s⟩ := slide_step (N := N) s
      exact ⟨a :: w, .cons s t, .move (legal_iff.2 h) s k⟩
  · rintro ⟨w, t, k⟩
    induction k generalizing α with
    | stop h => cases t; exact .stop (legal_iff.1 h)
    | move h s _ ih =>
      cases t with
      | cons s' t =>
        cases s.unique s'
        exact .move (legal_iff.1 h) ⟨_, step_slide s⟩ (ih t)

theorem near_symm (h : near p q) : near q p :=
  let ⟨i, s⟩ := h; ⟨i, s.back⟩

/-- A deformation keeps a list of poses a legal play with the same end. -/
theorem homotopic_play {c : I → Nat} (h : StepGraphs.Homotopic near N.Legal c α β) :
    ∀ d, StepGraphs.Play near N.Legal c α d ↔ StepGraphs.Play near N.Legal c β d := by
  induction h with
  | refl _ _ => exact fun _ => Iff.rfl
  | symm _ ih => exact fun d => (ih d).symm
  | trans _ _ h k => exact fun d => (h d).trans (k d)
  | cons _ s _ ih =>
    intro d
    constructor
    · intro k
      cases k with
      | move hc _ k => exact .move hc s ((ih d).1 k)
    · intro k
      cases k with
      | move hc _ k => exact .move hc s ((ih d).2 k)
  | back α hd s =>
    intro d
    constructor
    · intro k
      cases k with
      | move _ _ k =>
        cases k with
        | move _ _ k => exact k
    · intro k
      exact .move k.first s (.move hd (near_symm s) k)
  | square α hd _ hf s1 s2 s3 s4 =>
    intro d
    constructor
    · intro k
      cases k with
      | move hc _ k =>
        cases k with
        | move _ _ k => exact .move hc s3 (.move hf s4 k)
    · intro k
      cases k with
      | move hc _ k =>
        cases k with
        | move _ _ k => exact .move hc s1 (.move hd s2 k)

/-- Around a legal square of poses the two words of two steps are of the same kind. -/
theorem square_same [DecidableEq I] {c d e f : I → Nat} {a b a' b' : Letter I Nat}
    (hc : (track N).Legal c) (hd : (track N).Legal d) (he : (track N).Legal e)
    (hf : (track N).Legal f)
    (s1 : (track N).Step c a d) (s2 : (track N).Step d b e)
    (s3 : (track N).Step c a' f) (s4 : (track N).Step f b' e) (w : List (Letter I Nat)) :
    Same (track N).com (a :: b :: w) (a' :: b' :: w) := by
  have t1 := step_slide s1
  have t2 := step_slide s2
  have t3 := step_slide s3
  have t4 := step_slide s4
  by_cases ec : e = c
  · subst ec
    rw [step_one s2 s1.inv, step_one s4 s3.inv]
    exact (Same.cancel a w).trans (Same.cancel a' w).symm
  by_cases df : d = f
  · subst df
    rw [step_one s1 s3, step_one s2 s4]; exact .refl _
  -- the two routes use two different bars, each of them once
  have ab : a.1.1 ≠ b.1.1 := by
    intro h
    have rest : ∀ j, j ≠ a.1.1 → e j = c j := fun j n => by
      rw [t2.rest j (h ▸ n), t1.rest j n]
    by_cases h' : a'.1.1 = a.1.1
    · by_cases h'' : b'.1.1 = a.1.1
      · apply df
        funext j
        by_cases n : j = a.1.1
        · subst n
          have o1 := t1.one
          have o2 := t2.one
          have o3 := t3.one
          have o4 := t4.one
          rw [← h] at o2
          rw [h'] at o3
          rw [h''] at o4
          have ne : e a.1.1 ≠ c a.1.1 := fun x => ec (funext fun j => by
            by_cases n : j = a.1.1
            · subst n; exact x
            · exact rest j n)
          omega
        · rw [t1.rest j n, t3.rest j (by rw [h']; exact n)]
      · have x1 := rest _ h''
        have x2 := t3.rest b'.1.1 (by rw [h']; exact h'')
        have o4 := t4.one
        omega
    · have x1 := rest _ h'
      by_cases h'' : b'.1.1 = a'.1.1
      · apply ec
        funext j
        by_cases n : j = a.1.1
        · subst n
          rw [t4.rest _ (by rw [h'']; exact fun x => h' x.symm),
            t3.rest _ (fun x => h' x.symm)]
        · exact rest j n
      · have x2 := t4.rest _ (Ne.symm h'')
        have o3 := t3.one
        omega
  have ea : e a.1.1 = d a.1.1 := t2.rest _ ab
  have eb : d b.1.1 = c b.1.1 := t1.rest _ ab.symm
  have o1 := t1.one
  have o2 := t2.one
  have o3 := t3.one
  have o4 := t4.one
  have known : a'.1.1 = a.1.1 ∨ a'.1.1 = b.1.1 := by
    apply Classical.byContradiction
    intro h
    have n1 : a'.1.1 ≠ a.1.1 := fun x => h (Or.inl x)
    have n2 : a'.1.1 ≠ b.1.1 := fun x => h (Or.inr x)
    have y1 := t1.rest _ n1
    have y2 := t2.rest _ n2
    by_cases h' : b'.1.1 = a'.1.1
    · have z := t4.rest a.1.1 (by rw [h']; exact n1.symm)
      have z' := t3.rest a.1.1 n1.symm
      omega
    · have z := t4.rest _ (Ne.symm h')
      omega
  rcases known with k | k
  · -- the first steps agree, so the routes agree
    exfalso
    have n : b'.1.1 ≠ a.1.1 := fun h => by
      have z := t4.rest b.1.1 (by rw [h]; exact ab.symm)
      have z' := t3.rest b.1.1 (by rw [k]; exact ab.symm)
      omega
    apply df
    funext j
    by_cases m : j = a.1.1
    · subst m
      rw [← ea, t4.rest _ n.symm]
    · rw [t1.rest j m, t3.rest j (by rw [k]; exact m)]
  · have n : b'.1.1 = a.1.1 := by
      apply Classical.byContradiction
      intro h
      have z := t4.rest a.1.1 (Ne.symm h)
      have z' := t3.rest a.1.1 (by rw [k]; exact ab)
      omega
    -- the second route makes the same two steps in the other order
    have c1 : ∃ s, (track N).Legal s ∧ (track N).Step c b s ∧ (track N).Step s a e := by
      refine ⟨f, hf, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · rw [← eb]; exact s2.start
      · rw [← s2.stop]; exact (t4.rest _ (by rw [n]; exact ab.symm)).symm
      · intro j m; exact t3.rest j (by rw [k]; exact m)
      · rw [t3.rest _ (by rw [k]; exact ab)]; exact s1.start
      · rw [ea]; exact s1.stop
      · intro j m; exact t4.rest j (by rw [n]; exact m)
    have com := (corner_iff ab hc hd he s1 s2).1 c1
    obtain ⟨s, _, g1, g2⟩ := c1
    have fs : f = s := by
      funext j
      by_cases m : j = b.1.1
      · subst m
        rw [g1.stop, ← s2.stop]; exact (t4.rest _ (by rw [n]; exact ab.symm)).symm
      · rw [g1.rest j m]; exact t3.rest j (by rw [k]; exact m)
    rw [← fs] at g1 g2
    rw [step_one s3 g1, step_one s4 g2]
    exact .swap w com

/-- **The two notions of deformation agree.** -/
theorem homotopic_iff [DecidableEq I] (hu : Trail (track N) p u α) (hv : Trail (track N) p v β)
    (ku : (track N).Play p u q) (kv : (track N).Play p v r) :
    StepGraphs.Homotopic near N.Legal p α β ↔ (track N).Deform p u v := by
  have down : ∀ {p α β}, StepGraphs.Homotopic near N.Legal p α β →
      ∀ {u v q}, Trail (track N) p u α → Trail (track N) p v β → (track N).Play p u q →
        Same (track N).com u v := by
    intro p α β h
    induction h with
    | refl _ _ => intro u v q hu hv _; rw [hu.steps hv]; exact .refl _
    | symm h ih =>
      intro u v q hu hv k
      have t := (homotopic_play h q).2 (play_iff.2 ⟨u, hu, k⟩)
      obtain ⟨v', hv', k'⟩ := play_iff.1 t
      cases hv.steps hv'
      exact (ih hv hu k').symm
    | trans h _ ih1 ih2 =>
      intro u v q hu hv k
      have t := (homotopic_play h q).1 (play_iff.2 ⟨u, hu, k⟩)
      obtain ⟨m, hm, k'⟩ := play_iff.1 t
      exact (ih1 hu hm k).trans (ih2 hm hv k')
    | cons _ _ _ ih =>
      intro u v q hu hv k
      cases hu with
      | cons s1 hu =>
        cases hv with
        | cons s2 hv =>
          cases step_one s1 s2
          cases k with
          | move _ s3 k =>
            cases s1.unique s3
            exact .head _ (ih hu hv k)
    | back α _ _ =>
      intro u v q hu hv _
      cases hu with
      | cons s1 hu =>
        cases hu with
        | cons s2 hu =>
          rw [step_one s2 s1.inv, hu.steps hv]
          exact .cancel _ _
    | square α hd he hf _ _ _ _ =>
      intro u v q hu hv k
      cases hu with
      | cons s1 hu =>
        cases hu with
        | cons s2 hu =>
          cases hv with
          | cons s3 hv =>
            cases hv with
            | cons s4 hv =>
              rw [hu.steps hv]
              exact square_same k.first (legal_iff.2 hd) (legal_iff.2 he) (legal_iff.2 hf)
                s1 s2 s3 s4 _
  have up : ∀ {p u v}, (track N).Deform p u v → ∀ {α β q}, Trail (track N) p u α →
      Trail (track N) p v β → (track N).Play p u q →
      StepGraphs.Homotopic near N.Legal p α β := by
    intro p u v h
    induction h with
    | refl _ _ => intro α β q hu hv _; rw [hu.poses hv]; exact .refl _ _
    | symm h ih =>
      intro α β q hu hv k
      exact (ih hv hu ((h.play q).2 k)).symm
    | trans h _ ih1 ih2 =>
      intro α β q hu hv k
      have k' := (h.play q).1 k
      obtain ⟨γ, t⟩ := trail_some k'
      exact (ih1 hu t k).trans (ih2 t hv k')
    | cons hq s _ ih =>
      intro α β r hu hv k
      cases hu with
      | cons s1 hu =>
        cases hv with
        | cons s2 hv =>
          cases s.unique s1
          cases s.unique s2
          cases k with
          | move _ s3 k =>
            cases s.unique s3
            exact .cons (legal_iff.1 hq) ⟨_, step_slide s⟩ (ih hu hv k)
    | back w hq s =>
      intro α β r hu hv _
      cases hu with
      | cons s1 hu =>
        cases hu with
        | cons s2 hu =>
          cases s.unique s1
          cases s.inv.unique s2
          rw [hu.poses hv]
          exact .back _ (legal_iff.1 hq) ⟨_, step_slide s⟩
    | square w _ hq hr hs s1 s2 s3 s4 =>
      intro α β t hu hv _
      cases hu with
      | cons t1 hu =>
        cases hu with
        | cons t2 hu =>
          cases hv with
          | cons t3 hv =>
            cases hv with
            | cons t4 hv =>
              cases s1.unique t1
              cases s2.unique t2
              cases s3.unique t3
              cases s4.unique t4
              rw [hu.poses hv]
              exact .square _ (legal_iff.1 hq) (legal_iff.1 hr) (legal_iff.1 hs)
                ⟨_, step_slide s1⟩ ⟨_, step_slide s2⟩ ⟨_, step_slide s3⟩ ⟨_, step_slide s4⟩
  constructor
  · intro h
    letI : DecidableRel (track N).com := fun _ _ => Classical.propDecidable _
    exact (deform_iff_same ku kv).2 (down h hu hv ku)
  · intro h
    exact up h hu hv ku

instance [DecidableEq I] [d : ∀ i j x y, Decidable (N.ok i j x y)] :
    DecidableRel (track N).com :=
  letI : ∀ i j x y, Decidable ((track N).ok i j x y) := d
  inferInstance

/-- **Straight bars.** Two plays of straight bars with rules between pairs, each given by its list
of poses, deform into each other exactly when their lists of steps unwind to the same list up to
exchanges. -/
theorem bars_kind [DecidableEq I] [∀ i j x y, Decidable (N.ok i j x y)]
    (ha : StepGraphs.Play near N.Legal p α q) (hb : StepGraphs.Play near N.Legal p β q) :
    ∃ u v, Trail (track N) p u α ∧ Trail (track N) p v β ∧
      (StepGraphs.Homotopic near N.Legal p α β ↔ sameKind (track N).com u v = true) := by
  obtain ⟨u, hu, ku⟩ := play_iff.1 ha
  obtain ⟨v, hv, kv⟩ := play_iff.1 hb
  exact ⟨u, v, hu, hv, (homotopic_iff hu hv ku kv).trans (decides ku kv).symm⟩

end UnwindBars
