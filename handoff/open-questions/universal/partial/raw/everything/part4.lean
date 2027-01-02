-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Exact counts and exact prices -/

theorem exists_least {Q : Nat → Prop} (h : ∃ k, Q k) : ∃ n, Q n ∧ ∀ m, Q m → n ≤ m := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases c : ∃ m, m < k ∧ Q m
    · obtain ⟨m, lt, hm⟩ := c
      exact ih m lt hm
    · exact ⟨k, hk, fun m hm => Classical.byContradiction fun lt => c ⟨m, by omega, hm⟩⟩

section Prices

variable {B : Box V} {R : (V → Bool) → Prop} {a b : B.Part → Place} {l m : List (B.Part → Place)}

/-- **Exact counts.** A play with exactly `k` shown moves joins two full arrangements exactly when
the puzzle has a solution with `k` moves between the positions that they show. -/
theorem Keeps.counts (A : Keeps B R) (ha : B.Fits a) (hb : B.Fits b) (k : Nat) :
    (∃ l, Walk B a l b ∧ (shown B a l).length = k) ↔
      ∃ w, LoopsKept.Walk R (B.look a) w (B.look b) ∧ w.length = k := by
  constructor
  · rintro ⟨l, h, e⟩
    exact ⟨_, A.play h, e⟩
  · rintro ⟨w, h, e⟩
    obtain ⟨l, hl, e'⟩ := A.lift ha hb h
    exact ⟨l, hl, by rw [e', e]⟩

/-- **Exact prices in every class.** Take a play `l` and all plays that it can be changed into. They
have exactly the numbers of shown moves that the solutions have into which the shown solution can be
changed. -/
theorem Keeps.prices (A : Keeps B R) (h : Walk B a l b) (k : Nat) :
    (∃ m, Walk B a m b ∧ Deform B a l m ∧ (shown B a m).length = k) ↔
      ∃ w, LoopsKept.Walk R (B.look a) w (B.look b) ∧
        LoopsKept.Deform R (B.look a) (shown B a l) w ∧ w.length = k := by
  constructor
  · rintro ⟨m, hm, d, e⟩
    exact ⟨_, A.play hm, (A.loops h hm).1 d, e⟩
  · rintro ⟨w, hw, d, e⟩
    obtain ⟨m, hm, e'⟩ := A.lift h.first h.last hw
    exact ⟨m, hm, (A.loops h hm).2 (by rw [e']; exact d), by rw [e', e]⟩

/-- **The cheapest play of a class.** Every play can be changed into one that shows as few moves as
any play of its class. This number is the length of a shortest solution in the class of the shown
solution. -/
theorem Keeps.cheapest (A : Keeps B R) (h : Walk B a l b) :
    ∃ m, Walk B a m b ∧ Deform B a l m ∧
      (∀ m', Walk B a m' b → Deform B a l m' → (shown B a m).length ≤ (shown B a m').length) ∧
      ∀ w, LoopsKept.Walk R (B.look a) w (B.look b) →
        LoopsKept.Deform R (B.look a) (shown B a l) w → (shown B a m).length ≤ w.length := by
  obtain ⟨k, ⟨m, hm, d, e⟩, least⟩ :=
    exists_least (Q := fun k => ∃ m, Walk B a m b ∧ Deform B a l m ∧ (shown B a m).length = k)
      ⟨_, l, h, .refl _ _, rfl⟩
  refine ⟨m, hm, d, fun m' h' d' => ?_, fun w hw dw => ?_⟩
  · rw [e]; exact least _ ⟨m', h', d', rfl⟩
  · rw [e]; exact least _ ((A.prices h _).2 ⟨w, hw, dw, rfl⟩)

/-- **No idle loops.** A closed play that shows no move can be shrunk to waiting. -/
theorem Keeps.idle (A : Keeps B R) (h : Walk B a l a) (still : shown B a l = []) :
    Deform B a l [] := by
  refine (A.loops h (.stay h.first)).2 ?_
  rw [still]
  exact .refl _ _

end Prices

/-! ### The same counts for plays that push several parts at once

`PlatesOnRods.lean` counts the slides of visible plates, also when several parts are pushed at once.
The next lemmas supply its hypothesis. -/

section Counts

variable {F : List (Rule (V ⊕ H))} {R : (V → Bool) → Prop}

theorem route_walk {x y : V → Bool} {k : Nat} :
    PlatesOnRods.Route R x k y ↔ ∃ w, LoopsKept.Walk R x w y ∧ w.length = k := by
  constructor
  · intro h
    induction h with
    | stay h => exact ⟨[], .stop h, rfl⟩
    | @move k y z _ m hz ih =>
      obtain ⟨w, hw, e⟩ := ih
      exact ⟨w ++ [z], hw.append (.move hw.last m (.stop hz)), by
        rw [List.length_append, e]; rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have front : ∀ {x y z : V → Bool} {k}, R x → LoopsKept.OneMove x y →
        PlatesOnRods.Route R y k z → PlatesOnRods.Route R x (k + 1) z := by
      intro x y z k hx m r
      induction r with
      | stay hy => exact .move (.stay hx) m hy
      | move _ m' hz ih => exact .move ih m' hz
    induction hw with
    | stop h => exact .stay h
    | move h m _ ih => exact front h m ih

theorem join_left (x : V → Bool) (h : H → Bool) :
    LoopsKept.look Sum.inl (PlatesOnRods.join x h) = x := rfl

theorem play_walk {x y : V → Bool} {h g : H → Bool} {k : Nat}
    (p : PlatesOnRods.Play (PlatesOnRods.Written F) x h k y g) :
    ∃ a, LoopsKept.Walk (Meets F) (PlatesOnRods.join x h) a (PlatesOnRods.join y g) ∧
      (LoopsKept.seen Sum.inl (PlatesOnRods.join x h) a).length = k := by
  induction p with
  | stay h => exact ⟨[], .stop h, rfl⟩
  | @hidden k y g g' _ m ok ih =>
    obtain ⟨a, ha, e⟩ := ih
    obtain ⟨i, c, r⟩ := m
    refine ⟨a ++ [PlatesOnRods.join y g'], ha.append (.move ha.last ⟨.inr i, c, fun j n => ?_⟩
      (.stop ok)), ?_⟩
    · cases j with
      | inl _ => rfl
      | inr j => exact r j fun e => n (by rw [e])
    · rw [LoopsKept.seen_append ha, LoopsKept.seen_same (by rfl), List.length_append, e]
      rfl
  | @visible k y g z _ m ok ih =>
    obtain ⟨a, ha, e⟩ := ih
    obtain ⟨i, c, r⟩ := m
    refine ⟨a ++ [PlatesOnRods.join z g], ha.append (.move ha.last ⟨.inl i, c, fun j n => ?_⟩
      (.stop ok)), ?_⟩
    · cases j with
      | inl j => exact r j fun e => n (by rw [e])
      | inr _ => rfl
    · rw [LoopsKept.seen_append ha, LoopsKept.seen_new, List.length_append, e]
      · rfl
      · exact fun e => c (congrFun e i)

theorem walk_play {s t : V ⊕ H → Bool} {a} (w : LoopsKept.Walk (Meets F) s a t) :
    PlatesOnRods.Play (PlatesOnRods.Written F) (fun v => s (.inl v)) (fun i => s (.inr i))
      (LoopsKept.seen Sum.inl s a).length (fun v => t (.inl v)) fun i => t (.inr i) := by
  have whole : ∀ {s : V ⊕ H → Bool}, Meets F s →
      PlatesOnRods.Written F (fun v => s (.inl v)) fun i => s (.inr i) := by
    intro s h
    show Meets F (PlatesOnRods.join _ _)
    rw [← PlatesOnRods.join_parts]
    exact h
  induction w with
  | stop h => exact .stay (whole h)
  | @move s u t a hs m w ih =>
    obtain ⟨i, c, r⟩ := m
    have hu := whole w.first
    cases i with
    | inl v =>
      have e : (fun i => u (.inr i)) = fun i => s (.inr i) := funext fun i => r _ (by simp)
      rw [LoopsKept.seen_new fun e => c (congrFun e v), List.length_cons, Nat.add_comm]
      refine (PlatesOnRods.Play.visible (.stay (whole hs)) ⟨v, c, fun j n => r _ ?_⟩ ?_).trans ?_
      · exact fun e => n (Sum.inl.inj e)
      · rw [← e]; exact hu
      · rw [← e]; exact ih
    | inr i =>
      have e : (fun v => u (.inl v)) = fun v => s (.inl v) := funext fun i => r _ (by simp)
      have e' : LoopsKept.look (Sum.inl : V → V ⊕ H) u = LoopsKept.look Sum.inl s := e
      rw [LoopsKept.seen_same e']
      have one : PlatesOnRods.Play (PlatesOnRods.Written F) (fun v => s (.inl v))
          (fun i => s (.inr i)) 0 (fun v => s (.inl v)) fun i => u (.inr i) := by
        refine .hidden (.stay (whole hs)) ⟨i, c, fun j n => r _ fun e => n (Sum.inr.inj e)⟩ ?_
        rw [← e]; exact hu
      rw [e] at ih
      have both := one.trans ih
      rw [Nat.zero_add] at both
      exact both

/-- A machine with the same loops is in particular the same puzzle in the sense of
`PlatesOnRods.lean`. -/
theorem same_puzzle (A : LoopsKept.SameLoops Sum.inl R (Meets F)) :
    PlatesOnRods.SamePuzzle R (PlatesOnRods.Written F) where
  positions x := by
    constructor
    · intro h
      obtain ⟨s, hs, e⟩ := A.fill x h
      refine ⟨fun i => s (.inr i), ?_⟩
      show Meets F (PlatesOnRods.join _ _)
      rw [← e]
      have := PlatesOnRods.join_parts s
      exact this ▸ hs
    · rintro ⟨h, k⟩
      exact A.fit _ k
  solutions k x h y g hx hy := by
    rw [route_walk]
    constructor
    · intro p
      obtain ⟨a, w, e⟩ := play_walk p
      exact ⟨_, A.play w, e⟩
    · rintro ⟨w, hw, e⟩
      obtain ⟨a, ha, e'⟩ := A.lift (s := PlatesOnRods.join x h) (t := PlatesOnRods.join y g) hx hy hw
      have p := walk_play ha
      rw [e', e] at p
      exact p

end Counts
