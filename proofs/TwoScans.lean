/-!
Two opposite scans decide exactly the languages with the rectangle
condition, for research/words/opposite.md. Append to ThreePass.lean,
OppositeScans.lean and ProbeInversion.lean, in this order, and check with
Lean 4.12 and --stdin.

OppositeScans.lean turns such a language into a machine whose letters permute
the states. Its group test assumes that the letters move distinct markers.
Here the group is built. Take two copies of every state. A letter moves both
copies alike, and the marker of a state swaps its two copies. No assumption
is left. The alphabet and the language may be infinite.
-/
namespace TwoScans
open ThreePass ThreePass.Group OppositeScans ProbeInversion

variable {A S : Type}

/-- Act on both copies of every state. -/
noncomputable def both (f : S → S) (one : Injects f) (all : Onto f) : Layers S where
  run p := (f p.1,p.2)
  undo p := (Classical.choose (all p.1),p.2)
  restore p := Prod.ext (one _ _ (Classical.choose_spec (all (f p.1)))) rfl
  recover p := Prod.ext (Classical.choose_spec (all p.1)) rfl

open Classical in
noncomputable def swap (s : S) (p : S × Bool) : S × Bool := if p.1 = s then (p.1,!p.2) else p

theorem swap_at (s : S) (b : Bool) : swap s (s,b) = (s,!b) := if_pos rfl
theorem swap_off {s p : S} (ne : p ≠ s) (b : Bool) : swap s (p,b) = (p,b) := if_neg ne

theorem swap_twice (s : S) (p : S × Bool) : swap s (swap s p) = p := by
  obtain ⟨q,b⟩ := p
  by_cases e : q = s
  · subst e
    rw [swap_at,swap_at]
    cases b <;> rfl
  rw [swap_off e,swap_off e]

/-- The marker of a state swaps its two copies. -/
noncomputable def mark (s : S) : Layers S := ⟨swap s,swap s,swap_twice s,swap_twice s⟩

theorem mark_twice (s : S) : mark s * mark s = 1 := Perm.ext (swap_twice s)

theorem mark_inj (p q : S) (h : mark p = mark q) : p = q := by
  by_cases e : p = q
  · exact e
  have : swap p (p,false) = swap q (p,false) := congrArg (fun g => g.run (p,false)) h
  rw [swap_at,swap_off e] at this
  cases this

/-- Letters move markers, whatever the permutation of the states. -/
theorem moves (f : S → S) (one : Injects f) (all : Onto f) (s : S) :
    inv (both f one all) * mark s * both f one all = mark (f s) := by
  apply Perm.ext
  rintro ⟨q,b⟩
  obtain ⟨p,rfl⟩ := all q
  show (both f one all).run (swap s ((both f one all).undo (f p,b))) = swap (f s) (f p,b)
  rw [show (both f one all).undo (f p,b) = (p,b) from (both f one all).restore (p,b)]
  by_cases e : p = s
  · subst e
    rw [swap_at,swap_at]
    rfl
  rw [swap_off e,swap_off (fun h => e (one _ _ h))]
  rfl

/-- Two markers together have order one or two. -/
theorem square (p q : S) : mark p * mark q * (mark p * mark q) = 1 := by
  by_cases e : p = q
  · rw [e,mark_twice]
    exact left 1
  apply Perm.ext
  rintro ⟨r,b⟩
  show swap q (swap p (swap q (swap p (r,b)))) = (r,b)
  by_cases a : r = p
  · subst a
    rw [swap_at,swap_off e,swap_at,swap_off e]
    cases b <;> rfl
  rw [swap_off a]
  by_cases c : r = q
  · subst c
    rw [swap_at,swap_off a,swap_at]
    cases b <;> rfl
  rw [swap_off c,swap_off a,swap_off c]

/-! ## One more state serves as the goal of an empty language -/

theorem spare_injects {f : S → S} (h : Injects f) : Injects (Option.map f) := by
  rintro (_ | p) (_ | q) e
  · rfl
  · cases e
  · cases e
  exact congrArg some (h p q (Option.some.inj e))

theorem spare_onto {f : S → S} (h : Onto f) : Onto (Option.map f) := by
  rintro (_ | q)
  · exact ⟨none,rfl⟩
  obtain ⟨p,rfl⟩ := h q
  exact ⟨some p,rfl⟩

theorem spare_walk (step : A → S → S) (s : S) (w : List A) :
    walk (fun x => Option.map (step x)) (some s) w = some (walk step s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih (step x s)

/-- A rectangular language is the set of words that carry one state to
another under permutations. -/
theorem single_target {L : Language A} (rect : Rectangle L) :
    ∃ (S : Type) (s t : S) (step : A → S → S), (∀ x, Injects (step x) ∧ Onto (step x)) ∧
      ∀ w, L w ↔ walk step s w = t := by
  obtain ⟨S,s,step,test,bij,unique,recog⟩ := (permutation_iff L).mp rect
  have all : ∀ x, Injects (Option.map (step x)) ∧ Onto (Option.map (step x)) :=
    fun x => ⟨spare_injects (bij x).1,spare_onto (bij x).2⟩
  by_cases h : ∃ t, test t
  · obtain ⟨t,good⟩ := h
    refine ⟨Option S,some s,some t,_,all,fun w => ?_⟩
    rw [recog w,spare_walk]
    exact ⟨fun yes => congrArg some (unique _ _ yes good),fun e => Option.some.inj e ▸ good⟩
  refine ⟨Option S,some s,none,_,all,fun w => ?_⟩
  rw [recog w,spare_walk]
  exact ⟨fun yes => (h ⟨_,yes⟩).elim,fun e => by cases e⟩

/-! ## The theorem -/

/-- Every rectangular language has a test with two opposite scans and two
fixed markers. A word outside the language leaves an output of order two. -/
theorem two_markers {L : Language A} (rect : Rectangle L) :
    ∃ (G : Type) (_ : Group G) (a b : Scan A G) (m r : G), Opposed a b ∧
      ∀ w, (L w ↔ a.read w * m * b.read w * r = 1) ∧
        a.read w * m * b.read w * r * (a.read w * m * b.read w * r) = 1 := by
  obtain ⟨S,s,t,step,bij,test⟩ := single_target rect
  let code : A → Layers S := fun x => both (step x) (bij x).1 (bij x).2
  have out : ∀ w, (undo code).read w * mark s * (direct code).read w = mark (walk step s w) :=
    transport code step mark (fun x => moves (step x) (bij x).1 (bij x).2) s
  refine ⟨Layers S,inferInstance,undo code,direct code,mark s,mark t,undo_direct code,fun w => ?_⟩
  rw [out w,test w]
  refine ⟨⟨fun e => by rw [e]; exact mark_twice t,fun e => ?_⟩,square _ _⟩
  exact mark_inj _ _ (cancel_right (e.trans (mark_twice t).symm))

/-- A language has a test with two opposite scans in some group exactly
when two prefixes that share a continuation share all of them. -/
theorem two_scans (L : Language A) :
    Rectangle L ↔ ∃ (G : Type) (_ : Group G) (a b : Scan A G) (l m r d : G),
      Opposed a b ∧ ∀ w, L w ↔ Hit a b l m r d w := by
  constructor
  · intro rect
    obtain ⟨G,i,a,b,m,r,opp,test⟩ := two_markers rect
    refine ⟨G,i,a,b,1,m,r,1,opp,fun w => (test w).1.trans ?_⟩
    unfold Hit
    rw [left]
  rintro ⟨G,_,a,b,l,m,r,d,opp,same⟩
  rw [show L = Hit a b l m r d from funext fun w => propext (same w)]
  exact rectangle opp l m r d

end TwoScans
