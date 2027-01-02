-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import RigA
namespace HiddenRiders
open PairGates

theorem only_zero (c : Fin 1) : c = 0 := Fin.ext (by omega)

/-! ## Bounds when nothing rides on a hidden piece -/

theorem third_of_list {V : Type} (l : List V) (nd : l.Nodup) (len : 3 ≤ l.length) :
    ∀ i j : V, ∃ k, k ≠ i ∧ k ≠ j := by
  intro i j
  apply Classical.byContradiction
  intro n
  have := length_le_of_nodup l [i,j] nd fun x _ => by
    by_cases a : x = i
    · rw [a]; exact List.mem_cons_self _ _
    · by_cases b : x = j
      · rw [b]; exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      · exact (n ⟨x,a,b⟩).elim
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem filter_split {T : Type} (f : T → Bool) : ∀ l : List T,
    (l.filter f).length + (l.filter fun x => !f x).length = l.length
  | [] => rfl
  | x :: l => by
    have := filter_split f l
    cases h : f x with
    | true => simp [List.filter_cons,h]; omega
    | false => simp [List.filter_cons,h]; omega

section
variable {k m : Nat} {R : Rig (Fin k) (Fin m)} {on : Fin k → Nat → Bool}

/-- At most m switches carry a piece, so at least k - m switches carry nothing. -/
theorem plain_list (R : Rig (Fin k) (Fin m)) :
    ∃ l : List (Plain R), l.Nodup ∧ k ≤ l.length + m := by
  letI : DecidablePred (Carries R) := fun _ => Classical.propDecidable _
  let yes := (every k).filter fun v => decide (Carries R v)
  let no := (every k).filter fun v => !decide (Carries R v)
  have sum : yes.length + no.length = k := (filter_split _ _).trans (every_length k)
  have few : yes.length ≤ m := by
    let seat : Fin m → Option (Fin k) := fun h => match R.seat h with
      | some (.inl v) => some v
      | _ => none
    have a := length_le_of_nodup yes ((every m).filterMap seat) (List.Pairwise.filter _ (every_once k))
      fun v hv => by
        have := (List.mem_filter.mp hv).2
        obtain ⟨h,e⟩ := of_decide_eq_true this
        refine List.mem_filterMap.mpr ⟨h,mem_every h,?_⟩
        show (match R.seat h with | some (.inl v) => some v | _ => none) = some v
        rw [e]
    have b := List.length_filterMap_le seat (every m)
    rw [every_length] at b
    omega
  have each : ∀ v, v ∈ no → ¬Carries R v := by
    intro v hv c
    have := (List.mem_filter.mp hv).2
    rw [decide_eq_true c] at this
    cases this
  refine ⟨no.pmap Subtype.mk each,?_,by rw [List.length_pmap]; omega⟩
  exact List.Pairwise.pmap (List.Pairwise.filter _ (every_once k)) _
    fun _ _ _ _ ne e => ne (congrArg Subtype.val e)

/-- **The count for riders on switches.** If nothing rides on a hidden piece and at least three
switches are left after the carrying ones, then twice the number of switches is at most five times
the number of hidden pieces. Hidden pieces on fixed tracks are counted too. -/
theorem flat_bound (flat : Flat R) (two : ∀ v, R.top (.inl v) ≤ 1) (h : Fits R on) :
    (3 ≤ k → 1 ≤ m) ∧ (4 ≤ k → 2*k ≤ 5*m) := by
  obtain ⟨l,nd,len⟩ := plain_list R
  have main : 3 ≤ k → 3 ≤ l.length → 2*l.length ≤ 3*m := by
    intro hk hl
    have third := third_of_list (every k) (every_once k) (by rw [every_length]; exact hk)
    have third' := third_of_list l nd hl
    have other : ∀ i : Plain R ⊕ Fin m, ∃ j, j ≠ i := by
      intro i
      cases i with
      | inl v => obtain ⟨w,a,_⟩ := third' v v; exact ⟨.inl w,fun e => a (Sum.inl.inj e)⟩
      | inr b =>
        have : ∃ v : Plain R, True := by
          cases l with
          | nil => simp at hl
          | cons v _ => exact ⟨v,trivial⟩
        obtain ⟨v,_⟩ := this
        exact ⟨.inl v,fun e => by cases e⟩
    have some : ∃ v, ¬Carries R v := by
      cases l with
      | nil => simp at hl
      | cons v _ => exact ⟨v.1,v.2⟩
    obtain ⟨o,e⟩ := held_exact flat h two third other some
    have := (exact_frame (M := held R o) (on := fun v : Plain R => on v.1) (fun v => two v.1) third' e).count
      third' l nd (every m) mem_every
    rw [every_length] at this
    exact this
  constructor <;> intro hk <;> by_cases hl : 3 ≤ l.length
  · have := main (by omega) hl; omega
  · omega
  · have := main (by omega) hl; omega
  · omega

end

/-! ## Hidden pieces that never meet -/

section
variable {V H : Type} {R : Rig V H} {on : V → Nat → Bool}

/-- The pieces of the rig that keeps only the hidden piece `h`. -/
def pick (h : H) : V ⊕ Fin 1 → V ⊕ H
  | .inl v => .inl v
  | .inr _ => .inr h

open Classical in
/-- The pose `P` with the switches and the piece `h` moved to `p`. -/
noncomputable def spread (h : H) (P : V ⊕ H → Nat) (p : V ⊕ Fin 1 → Nat) : V ⊕ H → Nat
  | .inl v => p (.inl v)
  | .inr b => if b = h then p (.inr 0) else P (.inr b)

theorem spread_pick {h : H} {P : V ⊕ H → Nat} {p : V ⊕ Fin 1 → Nat} (i : V ⊕ Fin 1) :
    spread h P p (pick h i) = p i := by
  cases i with
  | inl v => rfl
  | inr b => cases only_zero b; exact if_pos rfl

def sole (R : Rig V H) (h : H) : Option (V ⊕ Fin 1) :=
  match R.seat h with
  | some (.inl v) => some (.inl v)
  | _ => none

theorem sole_some {h : H} {g : V ⊕ Fin 1} (e : sole R h = some g) :
    ∃ v, g = .inl v ∧ R.seat h = some (.inl v) := by
  unfold sole at e
  cases k : R.seat h with
  | none => rw [k] at e; cases e
  | some x => cases x with
    | inl v => rw [k] at e; exact ⟨v,(Option.some.inj e).symm,rfl⟩
    | inr b => rw [k] at e; cases e

theorem under_pick (flat : Flat R) {h : H} {a : V ⊕ H} {i : V ⊕ Fin 1}
    (u : Under R.seat a (pick h i)) : ∃ b, a = pick h b ∧ Under (fun _ => sole R h) b i := by
  cases i with
  | inl v => exact ⟨.inl v,under_switch u,.self⟩
  | inr b =>
    cases u with
    | self => exact ⟨.inr b,rfl,.self⟩
    | @up _ g e u =>
      cases g with
      | inl v =>
        refine ⟨.inl v,under_switch u,.up (g := .inl v) ?_ .self⟩
        show sole R h = _
        unfold sole; rw [e]
      | inr g => exact (flat h g e).elim

/-- The rig that keeps only the hidden piece `h`. -/
noncomputable def alone (R : Rig V H) (flat : Flat R) (h : H) : Rig V (Fin 1) where
  top i := R.top (pick h i)
  seat _ := sole R h
  deep _ := 0
  under _ g e := by
    obtain ⟨v,k,_⟩ := sole_some e
    cases k
  ok i j p := R.ok (pick h i) (pick h j) (spread h (fun _ => 0) p)
  seen i j p q same g := by
    refine R.seen _ _ _ _ ?_ g
    intro a u
    have : ∃ b, a = pick h b ∧ p b = q b := by
      rcases u with u | u
      · obtain ⟨b,e,u⟩ := under_pick flat u; exact ⟨b,e,same b (Or.inl u)⟩
      · obtain ⟨b,e,u⟩ := under_pick flat u; exact ⟨b,e,same b (Or.inr u)⟩
    obtain ⟨b,e,k⟩ := this
    rw [e,spread_pick,spread_pick,k]

/-- Contacts of the kept pieces do not depend on the other hidden pieces. -/
theorem alone_ok (flat : Flat R) {h : H} {p : V ⊕ H → Nat} {q : V ⊕ Fin 1 → Nat} {i j : V ⊕ Fin 1}
    (e : ∀ b, p (pick h b) = q b) :
    (alone R flat h).ok i j q ↔ R.ok (pick h i) (pick h j) p := by
  have : ∀ a, (Under R.seat a (pick h i) ∨ Under R.seat a (pick h j)) →
      spread h (fun _ => 0) q a = p a := by
    intro a u
    have : ∃ b, a = pick h b := u.elim (fun u => (under_pick flat u).elim fun b k => ⟨b,k.1⟩)
      (fun u => (under_pick flat u).elim fun b k => ⟨b,k.1⟩)
    obtain ⟨b,k⟩ := this
    rw [k,spread_pick,e]
  exact ⟨R.seen _ _ _ _ this,R.seen _ _ _ _ fun a u => (this a u).symm⟩

theorem alone_legal (flat : Flat R) {h : H} {p : V ⊕ H → Nat} (lp : R.Legal p) :
    (alone R flat h).Legal (fun i => p (pick h i)) :=
  ⟨fun i => lp.low _,fun i j => (alone_ok flat fun _ => rfl).mpr (lp.fit _ _)⟩

theorem spread_legal (flat : Flat R) (apart : Apart R) {h : H} {P : V ⊕ H → Nat}
    {p : V ⊕ Fin 1 → Nat} (lP : R.Legal P) (lp : (alone R flat h).Legal p)
    (same : ∀ v, p (.inl v) = P (.inl v)) : R.Legal (spread h P p) := by
  have at_pick : ∀ i j, R.ok (pick h i) (pick h j) (spread h P p) := fun i j =>
    (alone_ok flat fun b => spread_pick b).mp (lp.fit i j)
  have far : ∀ {b}, b ≠ h → spread h P p (.inr b) = P (.inr b) := fun n => if_neg n
  have sees : ∀ {a i : V ⊕ H}, i ≠ .inr h → Under R.seat a i → spread h P p a = P a := by
    intro a i n u
    rcases under_flat flat u with e | ⟨v,_,e⟩
    · rw [e]
      cases i with
      | inl v => exact same v
      | inr b => exact far fun e => n (by rw [e])
    · rw [e]; exact same v
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · by_cases k : i = .inr h
    · rw [k]; exact (spread_pick (P := P) (.inr 0)).symm ▸ lp.low (.inr 0)
    · rw [sees k .self]; exact lP.low i
  · by_cases a : i = .inr h
    · subst a
      cases j with
      | inl v => exact at_pick (.inr 0) (.inl v)
      | inr b =>
        by_cases c : b = h
        · subst c; exact at_pick (.inr 0) (.inr 0)
        · exact apart _ _ _ (Ne.symm c)
    · by_cases b : j = .inr h
      · subst b
        cases i with
        | inl v => exact at_pick (.inl v) (.inr 0)
        | inr c => exact apart _ _ _ fun e => a (by rw [e])
      · exact R.seen _ _ _ _ (fun c u => (u.elim (sees a) (sees b)).symm) (lP.fit i j)

/-- **Hidden pieces that never meet are not enough.** If nothing rides on a hidden piece and no two
hidden pieces ever meet, then at most three switches are served, however many pieces there are. -/
theorem never_meet {k : Nat} {R : Rig (Fin k) H} {on : Fin k → Nat → Bool} (flat : Flat R)
    (apart : Apart R) (two : ∀ v, R.top (.inl v) ≤ 1) (h : Fits R on) : k ≤ 3 := by
  apply Classical.byContradiction
  intro big
  have third := third_of_list (every k) (every_once k) (by rw [every_length]; omega)
  have v0 : Fin k := ⟨0,by omega⟩
  -- one piece alone already excludes the setting in which all switches are off
  have single : ∃ b, ∀ p, (alone R flat b).Legal p → Some ((switches (Fin 1) on).read p) := by
    apply Classical.byContradiction
    intro none
    have each : ∀ b, ∃ p, (alone R flat b).Legal p ∧ ∀ v, on v (p (.inl v)) = false := by
      intro b
      apply Classical.byContradiction
      intro n
      apply none
      refine ⟨b,fun p lp => Classical.byContradiction fun c => n ⟨p,lp,fun v => ?_⟩⟩
      cases e : on v (p (.inl v)) with
      | false => rfl
      | true => exact (c ⟨v,e⟩).elim
    let z : Fin k ⊕ H → Nat := fun
      | .inl v => Classical.choose (h.shown (· = Classical.choose (third v v)) ⟨_,rfl⟩) (.inl v)
      | .inr b => Classical.choose (each b) (.inr 0)
    have zl : ∀ v, on v (z (.inl v)) = false ∧ ∃ r, R.Legal r ∧ z (.inl v) = r (.inl v) := by
      intro v
      have c := Classical.choose_spec (h.shown (· = Classical.choose (third v v)) ⟨_,rfl⟩)
      have d := Classical.choose_spec (third v v)
      exact ⟨c.2.2 v (Ne.symm d.1),_,c.1,rfl⟩
    have agree : ∀ {r}, R.Legal r → ∀ v, on v (r (.inl v)) = false → z (.inl v) = r (.inl v) := by
      intro r lr v e
      obtain ⟨a,r',lr',b⟩ := zl v
      rw [b] at a ⊢
      exact h.pinned two third lr' lr (a.trans e.symm)
    have some_legal : ∃ r, R.Legal r ∧ on v0 (r (.inl v0)) = true := by
      obtain ⟨r,lr,yes,_⟩ := h.shown (· = v0) ⟨v0,rfl⟩
      exact ⟨r,lr,yes v0 rfl⟩
    -- the switches of the lone pose stand where those of z stand
    have lone : ∀ b, ∀ i, z (pick b i) = Classical.choose (each b) i := by
      intro b i
      obtain ⟨lp,off⟩ := Classical.choose_spec (each b)
      cases i with
      | inr c => cases only_zero c; rfl
      | inl v =>
        obtain ⟨a,r,lr,e⟩ := zl v
        obtain ⟨r1,l1,yes,_⟩ := h.shown (· = v) ⟨v,rfl⟩
        have x := lp.low (.inl v)
        have t := two v
        have x : Classical.choose (each b) (.inl v) ≤ R.top (.inl v) := x
        have y := lr.low (.inl v)
        have w := l1.low (.inl v)
        have n1 : r1 (.inl v) ≠ z (.inl v) := fun e => by
          have := yes v rfl; rw [e,a] at this; cases this
        have n2 : r1 (.inl v) ≠ Classical.choose (each b) (.inl v) := fun e => by
          have := yes v rfl; rw [e,off v] at this; cases this
        rw [e] at n1
        show z (.inl v) = _
        rw [e]; omega
    have lz : R.Legal z := by
      refine ⟨fun i => ?_,fun i j => ?_⟩
      · cases i with
        | inl v => obtain ⟨_,r,lr,e⟩ := zl v; rw [e]; exact lr.low _
        | inr b => exact (Classical.choose_spec (each b)).1.low (.inr 0)
      · have near : ∀ b i j, R.ok (pick b i) (pick b j) z := fun b i j =>
          (alone_ok flat (lone b)).mp ((Classical.choose_spec (each b)).1.fit i j)
        cases i with
        | inl v => cases j with
          | inl w =>
            obtain ⟨l,lv,lw⟩ := third v w
            obtain ⟨r,lr,_,no⟩ := h.shown (· = l) ⟨l,rfl⟩
            refine R.seen _ _ _ _ ?_ (lr.fit (.inl v) (.inl w))
            intro a u
            rcases u with u | u <;> rw [under_switch u]
            · exact (agree lr v (no v (Ne.symm lv))).symm
            · exact (agree lr w (no w (Ne.symm lw))).symm
          | inr b => exact near b (.inl v) (.inr 0)
        | inr b => cases j with
          | inl w => exact near b (.inr 0) (.inl w)
          | inr c =>
            by_cases e : b = c
            · subst e; exact near b (.inr 0) (.inr 0)
            · exact apart _ _ _ e
    obtain ⟨v,hv⟩ := h.sound lz
    exact Bool.noConfusion ((zl v).1.symm.trans hv)
  obtain ⟨b,sound⟩ := single
  have fit : Fits (alone R flat b) on := by
    refine fits sound ?_ ?_ ?_
    · intro s hs
      obtain ⟨p,lp,e⟩ := h.full hs
      exact ⟨_,alone_legal flat lp,e⟩
    · intro p q lp lq e
      obtain ⟨P,lP,hP⟩ := h.full (sound p lp)
      have pin : ∀ {q : Fin k ⊕ Fin 1 → Nat}, (alone R flat b).Legal q →
          (switches (Fin 1) on).read q = (switches H on).read P → ∀ v, q (.inl v) = P (.inl v) := by
        intro q lq e v
        have : ∃ r, R.Legal r ∧ on v (r (.inl v)) ≠ on v (P (.inl v)) := by
          cases k : on v (P (.inl v)) with
          | false =>
            obtain ⟨r,lr,yes,_⟩ := h.shown (· = v) ⟨v,rfl⟩
            exact ⟨r,lr,by rw [yes v rfl]; decide⟩
          | true =>
            obtain ⟨l,lv,_⟩ := third v v
            obtain ⟨r,lr,_,no⟩ := h.shown (· = l) ⟨l,rfl⟩
            exact ⟨r,lr,by rw [no v (Ne.symm lv)]; decide⟩
        obtain ⟨r,lr,ne⟩ := this
        have e : on v (q (.inl v)) = on v (P (.inl v)) := congrFun e v
        have x : q (.inl v) ≤ R.top (.inl v) := lq.low (.inl v)
        have y := lP.low (.inl v)
        have w := lr.low (.inl v)
        have t := two v
        have n1 : r (.inl v) ≠ P (.inl v) := fun k => ne (by rw [k])
        have n2 : r (.inl v) ≠ q (.inl v) := fun k => ne (by rw [k,e])
        omega
      have d := h.joined (spread_legal flat apart lP lp (pin lp hP.symm))
        (spread_legal flat apart lP lq (pin lq (e.symm.trans hP.symm))) e
      have go : ∀ {x y}, Drift (R.play (switches H on)) x y →
          Drift ((alone R flat b).play (switches (Fin 1) on)) (fun i => x (pick b i))
            (fun i => y (pick b i)) := by
        intro x y d
        induction d with
        | stop => exact .stop _
        | @step x y w m _ ih =>
          obtain ⟨lx,ly,⟨i,sl⟩,e⟩ := m
          by_cases c : ∃ j, pick b j = i
          · obtain ⟨j,c⟩ := c
            subst c
            refine .step ⟨alone_legal flat lx,alone_legal flat ly,⟨j,sl.one,fun l ne => ?_⟩,e⟩ ih
            refine sl.rest _ fun k => ne ?_
            cases l with
            | inl v => cases j with
              | inl w => exact congrArg Sum.inl (Sum.inl.inj k)
              | inr c => cases k
            | inr c => cases j with
              | inl w => cases k
              | inr c' => cases only_zero c; cases only_zero c'; rfl
          · have : (fun i => y (pick b i)) = fun i => x (pick b i) :=
              funext fun l => sl.rest _ fun k => c ⟨l,k⟩
            rw [this] at ih
            exact ih
      have g := go d
      have hp : (fun i => spread b P p (pick b i)) = p := funext fun i => spread_pick i
      have hq : (fun i => spread b P q (pick b i)) = q := funext fun i => spread_pick i
      rw [hp,hq] at g
      exact g
    · intro s t v hs ht f _
      obtain ⟨p,q,lp,lq,ep,eq,_,_,sl,_⟩ := h.exits (l := v) ⟨hs,ht,f⟩
      refine ⟨_,_,alone_legal flat lp,alone_legal flat lq,ep,eq,sl.one,fun j ne => sl.rest _ fun k => ne ?_⟩
      cases j with
      | inl w => exact congrArg Sum.inl (Sum.inl.inj k)
      | inr c => cases k
  have flat' : Flat (alone R flat b) := by
    intro _ g e
    obtain ⟨v,k,_⟩ := sole_some e
    cases k
  have := (flat_bound flat' two fit).2 (by omega)
  omega

end
end HiddenRiders
