-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace TakeApart
open Motion

variable {n : Nat}

/-! ### Every lawful puzzle by parts that block in pairs -/

/-- The same except for one part. -/
def Differ (i : Fin n) (S S' : Out (Fin n)) : Prop := S' i ≠ S i ∧ ∀ j, j ≠ i → S' j = S j

/-- Parts with a home and some places on the way out. There is one such place for every collection
`A` that can be out when the part leaves. Two parts block each other if one is on its way with `A`
and the other one belongs to `A`. One part moves at a time. -/
def pairKit (Z : Puzzle (Out (Fin n))) (law : Lawful Z) : Kit (Fin n) where
  Part := Fin n
  shown := id
  different _ _ h := h
  Time := Bool
  start := false
  stop := true
  flip := not
  flip_start := rfl
  flip_stop := rfl
  Pose := Option (Out (Fin n))
  Spot := Fin n × Out (Fin n) × Fin n
  wall _ := False
  covers p d x := (p = x.1 ∧ d = some x.2.1) ∨ (p = x.2.2 ∧ x.2.1 p = true ∧ p ≠ x.1)
  ride p f := (∀ t u, f t = f u) ∨ (∀ t, f t ≠ none) ∨
    ∃ A A', Differ p A A' ∧ Z.move A A' ∧ ∃ t, f t = none ∧ f (!t) = some (some A)
  away _ := .inl fun _ _ => rfl
  back p f h := by
    rcases h with h | h | ⟨A, A', d, m, t, h0, h1⟩
    · exact .inl fun t u => h _ _
    · exact .inr (.inl fun t => h _)
    · exact .inr (.inr ⟨A, A', d, m, !t, by simpa using h0, by simpa using h1⟩)
  together G := ∀ p q, G p → G q → p = q
  fewer G G' h t p q a b := t p q (h p a) (h q b)

variable {Z : Puzzle (Out (Fin n))} {law : Lawful Z}

theorem pair_fits {a : Fin n → Option (Option (Out (Fin n)))} :
    (pairKit Z law).Fits a ↔ ∀ j A i, i ≠ j → a j = some (some A) → A i = true → a i = none := by
  constructor
  · intro h j A i ne e t
    cases c : a i with
    | none => rfl
    | some d =>
      exact absurd (show (pairKit Z law).covers i d (j, A, i) from .inr ⟨rfl, t, ne⟩)
        (h.apart j i (some A) d (j, A, i) ne.symm e c (.inl ⟨rfl, rfl⟩))
  · intro h
    refine ⟨fun _ _ _ _ _ => id, ?_⟩
    intro p q d e x ne hp hq cp cq
    rcases cp with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases cq with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · exact ne (a1.trans b1.symm)
    · subst a1; subst a2
      rw [h x.1 x.2.1 q b3 hp b2] at hq; cases hq
    · subst b1; subst b2
      rw [h x.1 x.2.1 p a3 hq a2] at hp; cases hp
    · exact ne (a1.trans b1.symm)

/-- One part changes its pose. -/
def turnTo (a : Fin n → Option (Option (Out (Fin n)))) (i : Fin n)
    (d : Option (Option (Out (Fin n)))) : Fin n → Option (Option (Out (Fin n))) :=
  fun j => if j = i then d else a j

theorem pair_step {a b : (pairKit Z law).mech.State} (i : Fin n)
    (d : Option (Option (Out (Fin n)))) (e : b.1 = turnTo a.1 i d)
    (h : (pairKit Z law).ride i fun t : Bool => if t then d else a.1 i) :
    (pairKit Z law).mech.step a b := by
  refine ⟨fun t : Bool => if t then b.1 else a.1, rfl, rfl, ?_, ?_, ?_⟩
  · intro t; cases t
    · exact a.2
    · exact b.2
  · intro p
    by_cases c : p = i
    · subst c
      have : (fun t : Bool => (if t = true then b.1 else a.1) p) =
          fun t => if t = true then d else a.1 p := by
        funext t; cases t
        · rfl
        · simp [e, turnTo]
      show (pairKit Z law).ride p (fun t : Bool => (if t = true then b.1 else a.1) p)
      rw [this]; exact h
    · refine .inl ?_
      have : b.1 p = a.1 p := by simp [e, turnTo, c]
      intro t u; cases t <;> cases u <;> simp [this]
  · intro p q hp hq
    have : ∀ p, (∃ t u : Bool, (if t = true then b.1 else a.1) p ≠
        (if u = true then b.1 else a.1) p) → p = i := by
      intro p ⟨t, u, h⟩
      refine Classical.byContradiction fun c => h ?_
      have : b.1 p = a.1 p := by simp [e, turnTo, c]
      cases t <;> cases u <;> simp [this]
    exact (this p hp).trans (this q hq).symm

theorem sub_of_differ {i : Fin n} {S S' : Out (Fin n)} (d : Differ i S S') (c : S i = false) :
    plus S' S = S' ∧ S' i = true := by
  have h := d.1
  rw [c] at h
  have h' : S' i = true := by cases e : S' i <;> simp_all
  refine ⟨plus_eq fun j x => ?_, h'⟩
  by_cases e : j = i
  · rw [e]; exact h'
  · rw [d.2 j e]; exact x

/-- **Every lawful puzzle with single moves is played by such parts**, in free play and with any
order of pushes. -/
theorem pair_is (single : Single Z) : (pairKit Z law).mech.Is Z := by
  let M := (pairKit Z law).mech
  let home : Out (Fin n) → M.State := fun S =>
    ⟨fun i => if S i then none else some none, pair_fits.2 (by
      intro j A i _ e _
      cases c : S j <;> simp [c] at e)⟩
  have look_home : ∀ S, M.look (home S) = S := by
    intro S; funext i
    show (if S i = true then none else some none : Option (Option (Out (Fin n)))).isNone = S i
    cases S i <;> rfl
  have toHome : ∀ s : M.State, M.Play s 0 (home (M.look s)) := by
    intro s
    let part : Nat → Fin n → Option (Option (Out (Fin n))) := fun m i =>
      if i.val < m then (if (s.1 i).isNone then none else some none) else s.1 i
    have out : ∀ m i, (part m i).isNone = (s.1 i).isNone := by
      intro m i
      simp only [part]
      split
      · cases s.1 i <;> rfl
      · rfl
    have fit : ∀ m, (pairKit Z law).Fits (part m) := by
      intro m
      refine pair_fits.2 fun j A i ne e t => ?_
      have : s.1 j = some (some A) := by
        simp only [part] at e
        split at e
        · split at e <;> cases e
        · exact e
      have := pair_fits.1 s.2 j A i ne this t
      have o := out m i
      rw [this] at o
      cases c : part m i
      · rfl
      · rw [c] at o; cases o
    have go : ∀ m, m ≤ n → M.Play s 0 ⟨part m, fit m⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        have : (⟨part 0, fit 0⟩ : M.State) = s := Subtype.ext (funext fun i => by simp [part])
        rw [this]; exact .stay
      | succ m ih =>
        intro le
        refine .still (ih (by omega)) (pair_step ⟨m, le⟩ (part (m + 1) ⟨m, le⟩) ?_ ?_) ?_
        · funext j
          simp only [turnTo]
          split
          · rename_i h; rw [h]
          · rename_i h
            have : j.val ≠ m := fun e => h (Fin.ext e)
            have : (j.val < m + 1) ↔ (j.val < m) := by omega
            simp only [part, this]
        · have h1 := out (m + 1) ⟨m, le⟩
          have h0 := out m ⟨m, le⟩
          cases c : s.1 ⟨m, le⟩ with
          | none =>
            refine .inl fun t u => ?_
            rw [c] at h0 h1
            have a0 : part m ⟨m, le⟩ = none := by
              cases c : part m ⟨m, le⟩
              · rfl
              · rw [c] at h0; cases h0
            have a1 : part (m + 1) ⟨m, le⟩ = none := by
              cases c : part (m + 1) ⟨m, le⟩
              · rfl
              · rw [c] at h1; cases h1
            simp [a0, a1]
          | some d =>
            refine .inr (.inl fun t => ?_)
            rw [c] at h0 h1
            cases t
            · intro z
              have z : part m ⟨m, le⟩ = none := z
              rw [z] at h0; cases h0
            · intro z
              have z : part (m + 1) ⟨m, le⟩ = none := z
              rw [z] at h1; cases h1
        · funext i
          exact (out (m + 1) i).trans (out m i).symm
    have last := go n (Nat.le_refl _)
    have : (⟨part n, fit n⟩ : M.State) = home (M.look s) := by
      refine Subtype.ext (funext fun i => ?_)
      show part n i = if (s.1 i).isNone = true then none else some none
      simp [part, i.isLt]
    rwa [this] at last
  -- one part leaves the home position
  have leave : ∀ {S S' i}, Differ i S S' → S i = false → Z.move S S' →
      M.Play (home S) 1 (home S') := by
    intro S S' i d c m
    obtain ⟨_, ti⟩ := sub_of_differ d c
    let mid : M.State := ⟨turnTo (home S).1 i (some (some S)), pair_fits.2 (by
      intro j A k ne e t
      by_cases ji : j = i
      · subst ji
        have e : (if j = j then some (some S) else _) = some (some A) := e
        rw [if_pos rfl] at e
        cases e
        show (if k = j then _ else if S k = true then none else some none) = none
        rw [if_neg ne, if_pos t]
      · simp only [turnTo, if_neg ji] at e
        have e : (if S j = true then none else some none) = some (some A) := e
        cases c : S j <;> simp [c] at e)⟩
    have h0 : (home S).1 i = some none := by
      show (if S i = true then none else some none) = _
      simp [c]
    have s1 : M.step (home S) mid := pair_step i _ rfl (.inr (.inl fun t => by
      cases t
      · intro e
        have e : (home S).1 i = none := e
        rw [h0] at e; cases e
      · simp))
    have s2 : M.step mid (home S') := by
      refine pair_step i none ?_ (.inr (.inr ⟨S, S', d, m, true, rfl, ?_⟩))
      · funext (j : Fin n)
        show (if S' j = true then none else some none) = if j = i then none else
          if j = i then some (some S) else if S j = true then none else some none
        by_cases e : j = i
        · subst e; simp [ti]
        · simp [e, d.2 j e]
      · show turnTo (home S).1 i (some (some S)) i = _
        simp [turnTo]
    have l1 : M.look mid = M.look (home S) := by
      funext j
      show (turnTo (home S).1 i (some (some S)) j).isNone = ((home S).1 j).isNone
      by_cases e : j = i
      · subst e; rw [h0]; simp [turnTo]
      · simp [turnTo, e]
    exact .turn (.still .stay s1 l1) s2 (by
      rw [l1, look_home, look_home]
      intro e; exact d.1 (congrFun e i))
  have move : ∀ {S S'}, Z.move S S' → M.Play (home S) 1 (home S') := by
    intro S S' m
    obtain ⟨i, d⟩ := single _ _ m
    cases c : S i
    · exact leave d c m
    · have c' : S' i = false := by
        have := d.1; rw [c] at this
        cases e : S' i <;> simp_all
      exact (leave ⟨fun e => d.1 e.symm, fun j h => (d.2 j h).symm⟩ c' (law.back _ _ m)).back
        (pairKit Z law).fair
  have step : ∀ {a b : M.State}, M.step a b → M.look b ≠ M.look a →
      Z.move (M.look a) (M.look b) := by
    intro a b ⟨f, h0, h1, fit, ride, tog⟩ ne
    have h0 : f false = a.1 := h0
    have h1 : f true = b.1 := h1
    have : ∃ i, (b.1 i).isNone ≠ (a.1 i).isNone := Classical.byContradiction fun h =>
      ne (funext fun i => Classical.byContradiction fun h' => h ⟨i, h'⟩)
    obtain ⟨i, hi⟩ := this
    have others : ∀ j, j ≠ i → b.1 j = a.1 j := by
      intro j ji
      refine Classical.byContradiction fun c => ji ?_
      exact tog j i ⟨true, false, by rw [h0, h1]; exact c⟩
        ⟨true, false, by rw [h0, h1]; exact fun e => hi (by rw [e])⟩
    -- an arrangement with `i` on its way and the one with `i` out
    have key : ∀ (x y : M.State) (A A' : Out (Fin n)), (∀ j, j ≠ i → y.1 j = x.1 j) →
        x.1 i = some (some A) → y.1 i = none → Differ i A A' → Z.move A A' →
        Z.move (M.look x) (M.look y) := by
      intro x y A A' oth xi yi d m
      have hA : ∀ j, j ≠ i → A j = true → x.1 j = none := fun j ji t =>
        pair_fits.1 x.2 i A j ji xi t
      have lxi : M.look x i = false := by
        show (x.1 i).isNone = false; rw [xi]; rfl
      have lyi : M.look y i = true := by
        show (y.1 i).isNone = true; rw [yi]; rfl
      have oth' : ∀ j, j ≠ i → M.look y j = M.look x j := fun j ji => by
        show (y.1 j).isNone = (x.1 j).isNone; rw [oth j ji]
      -- the part is not in its own collection or else it comes back in
      cases c : A i
      · have ti := (sub_of_differ d c).2
        have e1 : plus A (M.look x) = M.look x := by
          rw [plus_comm]
          refine plus_eq fun j t => ?_
          by_cases ji : j = i
          · rw [ji, c] at t; cases t
          · show (x.1 j).isNone = true; rw [hA j ji t]; rfl
        have e2 : plus A' (M.look x) = M.look y := by
          funext j
          by_cases ji : j = i
          · subst ji; simp [plus, ti, lyi]
          · have := congrFun e1 j
            rw [oth' j ji]
            simpa [plus, d.2 j ji] using this
        have := law.more _ _ (M.look x) m (by
          rw [e1, e2]; intro e; rw [e, lyi] at lxi; cases lxi)
        rwa [e1, e2] at this
      · have c' : A' i = false := by
          have := d.1; rw [c] at this
          cases e : A' i <;> simp_all
        have e1 : plus A' (M.look x) = M.look x := by
          rw [plus_comm]
          refine plus_eq fun j t => ?_
          by_cases ji : j = i
          · rw [ji, c'] at t; cases t
          · rw [d.2 j ji] at t
            show (x.1 j).isNone = true; rw [hA j ji t]; rfl
        have e2 : plus A (M.look x) = M.look y := by
          funext j
          by_cases ji : j = i
          · subst ji; simp [plus, c, lyi]
          · have := congrFun e1 j
            rw [oth' j ji]
            simpa [plus, d.2 j ji] using this
        have := law.more _ _ (M.look x) (law.back _ _ m) (by
          rw [e1, e2]; intro e; rw [e, lyi] at lxi; cases lxi)
        rwa [e1, e2] at this
    rcases ride i with h | h | ⟨A, A', d, m, t, e0, e1⟩
    · have : f true i = f false i := h true false
      rw [h0, h1] at this
      exact absurd (by rw [this]) hi
    · have a1 : f true i ≠ none := h true
      have a0 : f false i ≠ none := h false
      rw [h1] at a1; rw [h0] at a0
      refine absurd ?_ hi
      cases c : b.1 i <;> cases c' : a.1 i <;> simp_all
    · have e0 : f t i = none := e0
      have e1 : f (!t) i = some (some A) := e1
      cases t
      · rw [h0] at e0
        have e1 : f true i = some (some A) := e1
        rw [h1] at e1
        exact law.back _ _ (key b a A A' (fun j ji => (others j ji).symm) e1 e0 d m)
      · rw [h1] at e0
        have e1 : f false i = some (some A) := e1
        rw [h0] at e1
        exact key a b A A' others e1 e0 d m
  refine ⟨fun S => ⟨home S, look_home S⟩, fun s k q => ⟨?_, ?_⟩⟩
  · intro ⟨t, p, e⟩
    subst e
    induction p with
    | stay => exact .stay
    | still _ _ e ih => exact e ▸ ih
    | turn _ h e ih => exact .move ih (step h e)
  · intro r
    refine ⟨home q, ?_, look_home q⟩
    have all : ∀ {S k q}, Z.Route S k q → M.Play (home S) k (home q) := by
      intro S k q r
      induction r with
      | stay => exact .stay
      | move _ m ih => exact ih.trans (move m)
    have := (toHome s).trans (all r)
    rwa [Nat.zero_add] at this

end TakeApart
