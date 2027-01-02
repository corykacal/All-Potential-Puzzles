-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace OneKnob
open Motion

variable {P V X : Type}

/-! ### Every finite mechanism is such a machine -/

/-- A list without repetitions that has the same members. -/
theorem once_each : ∀ l : List X, ∃ l' : List X, l'.Nodup ∧ (∀ x, x ∈ l → x ∈ l') ∧
    l'.length ≤ l.length
  | [] => ⟨[], List.Pairwise.nil, fun _ h => h, Nat.le_refl _⟩
  | a :: l => by
    obtain ⟨l', nd, sub, le⟩ := once_each l
    by_cases m : a ∈ l'
    · refine ⟨l', nd, fun x h => ?_, Nat.le_succ_of_le le⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact m
      · exact sub x h
    · refine ⟨a :: l', List.pairwise_cons.2 ⟨fun b h e => m (by rw [e]; exact h), nd⟩,
        fun x h => ?_, Nat.succ_le_succ le⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (sub x h)

/-- All pairs from two lists. -/
def pairs {Y : Type} : List X → List Y → List (X × Y)
  | [], _ => []
  | a :: l, m => m.map (fun b => (a, b)) ++ pairs l m

theorem pairs_mem {Y : Type} {m : List Y} {x : X} {y : Y} (hy : y ∈ m) :
    ∀ {l : List X}, x ∈ l → (x, y) ∈ pairs l m
  | a :: l, h => by
    rw [pairs]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩)
    · exact List.mem_append_right _ (pairs_mem hy h)

theorem pairs_length {Y : Type} (m : List Y) : ∀ l : List X,
    (pairs l m).length = l.length * m.length
  | [] => by simp [pairs]
  | a :: l => by
    simp only [pairs, List.length_append, List.length_map, pairs_length m l, List.length_cons]
    rw [Nat.add_mul]; omega

/-- All numbers below `n`. -/
def below : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (below n).map fun i => ⟨i.val, by omega⟩

theorem below_mem : ∀ {n : Nat} (i : Fin n), i ∈ below n
  | n + 1, i => by
    by_cases c : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext c
      rw [this]; exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨i.val, by omega⟩, below_mem _, rfl⟩)

theorem below_length : ∀ n : Nat, (below n).length = n
  | 0 => rfl
  | n + 1 => by simp [below, below_length n]

section dial

variable (F : Mech P) [fin : Listed F.State]

/-- A state of the mechanism together with a level of the knob. -/
abbrev Dial := F.State × Fin (size F.State + 2)

open Classical in
/-- Turning up goes to the next level. Turning down from the level `k` makes the step to the state
number `k - 1` if there is one, and always goes back to level 0. -/
noncomputable def dialNext (t : Bool) (x : Dial F) : Option (Dial F) :=
  if t then (if h : x.2.val + 1 < size F.State + 2 then some (x.1, ⟨x.2.val + 1, h⟩) else none)
  else if x.2.val = 0 then none
  else if h : ∃ l : x.2.val - 1 < size F.State, F.step x.1 (fin.all[x.2.val - 1]'l) then
    some (fin.all[x.2.val - 1]'h.1, 0) else some (x.1, 0)

theorem dial_cases {t : Bool} {x y : Dial F} (e : dialNext F t x = some y) :
    (t = true ∧ y.1 = x.1 ∧ y.2.val = x.2.val + 1) ∨
      (t = false ∧ x.2.val ≠ 0 ∧ y.2.val = 0 ∧ (y.1 = x.1 ∨ F.step x.1 y.1)) := by
  cases t <;> simp only [dialNext, if_true, if_false, Bool.false_eq_true] at e
  · refine .inr ⟨rfl, ?_⟩
    split at e
    · cases e
    · rename_i nz
      refine ⟨nz, ?_⟩
      split at e
      · rename_i h
        injection e with e; subst e; exact ⟨rfl, .inr h.2⟩
      · injection e with e; subst e; exact ⟨rfl, .inl rfl⟩
  · refine .inl ⟨rfl, ?_⟩
    split at e
    · injection e with e; subst e; exact ⟨rfl, rfl⟩
    · cases e

theorem dial_plan : ∃ N : Plan (Dial F), N.next = dialNext F ∧
    N.places.length ≤ size F.State * (size F.State + 2) := by
  obtain ⟨l, nd, sub, le⟩ := once_each (pairs fin.all (below (size F.State + 2)))
  rw [pairs_length, below_length] at le
  refine ⟨⟨l, nd, fun x => sub _ (pairs_mem (below_mem x.2) (fin.complete x.1)), dialNext F,
    fun x => decide (x.2.val ≠ 0), ?_,
    fun t x => if t then size F.State + 1 - x.2.val else if x.2.val = 0 then 0 else 1, ?_,
    size F.State + 1, ?_⟩, rfl, le⟩
  · intro t x y e
    rcases dial_cases F e with ⟨a, _, b⟩ | ⟨a, _, b, _⟩ <;> subst a <;> simp [b]
  · intro t x y e
    have := y.2.isLt
    rcases dial_cases F e with ⟨a, _, b⟩ | ⟨a, c, b, _⟩ <;> subst a
    · simp only [if_true]; omega
    · simp [b, c]
  · intro t x
    cases t <;> simp only [if_true, if_false, Bool.false_eq_true]
    · split <;> omega
    · omega

variable {F} in
theorem dial_plays {N : Plan (Dial F)} (e : N.next = dialNext F) :
    Alike F (N.mech fun x => F.look x.1) := by
  -- turning up is not seen
  have up : ∀ (n : Nat) (x : Dial F) (k : Fin (size F.State + 2)), x.2.val + n = k.val →
      (N.mech fun x => F.look x.1).Play x 0 (x.1, k) := by
    intro n
    induction n with
    | zero =>
      intro x k h
      have : x = (x.1, k) := Prod.ext rfl (Fin.ext h)
      rw [← this]; exact .stay
    | succ n ih =>
      intro x k h
      have lt : x.2.val + 1 < size F.State + 2 := by omega
      have s : (N.mech fun x => F.look x.1).step x (x.1, ⟨x.2.val + 1, lt⟩) :=
        ⟨true, by rw [e]; simp [dialNext, lt]⟩
      exact (Mech.Play.still (M := N.mech fun x => F.look x.1) .stay s rfl).trans
        (ih (x.1, ⟨x.2.val + 1, lt⟩) k (by show x.2.val + 1 + n = _; omega))
  have down : ∀ p : F.State,
      (N.mech fun x => F.look x.1).step (p, ⟨size F.State + 1, by omega⟩) (p, 0) := by
    intro p
    refine ⟨false, ?_⟩
    rw [e]
    have : ¬ ∃ l : size F.State + 1 - 1 < size F.State,
        F.step p (fin.all[size F.State + 1 - 1]'l) := fun ⟨l, _⟩ => by omega
    simp only [dialNext, if_false, Bool.false_eq_true, dif_neg this]
    simp
  refine ⟨fun p x => p = x.1, Match.of_steps ?_ ?_ ?_, fun p => ⟨(p, 0), rfl⟩,
    fun x => ⟨x.1, rfl⟩⟩
  · intro p x r; rw [r]; rfl
  · intro p x q r s
    subst r
    obtain ⟨i, lt, get⟩ := List.getElem_of_mem (fin.complete q)
    have lt' : i < size F.State := lt
    have a := up (size F.State + 1 - x.2.val) x ⟨size F.State + 1, by omega⟩
      (by have := x.2.isLt; show _ = size F.State + 1; omega)
    have b := Mech.Play.still a (down x.1) rfl
    have c := b.trans (up (i + 1) (x.1, 0) ⟨i + 1, by omega⟩ (by show 0 + (i + 1) = i + 1; omega))
    have d : (N.mech fun x => F.look x.1).step (x.1, ⟨i + 1, by omega⟩) (q, 0) := by
      refine ⟨false, ?_⟩
      rw [e]
      have : ∃ l : i + 1 - 1 < size F.State, F.step x.1 (fin.all[i + 1 - 1]'l) :=
        ⟨by omega, by simpa [get] using s⟩
      simp only [dialNext, if_false, Bool.false_eq_true, dif_pos this]
      simp [get]
    obtain ⟨k, p, w⟩ := Mech.Play.one d
    refine ⟨0 + 0 + k, (q, 0), c.trans p, rfl, ?_, ?_⟩ <;> intro f
    · rcases w with w | w
      · omega
      · exact absurd f w.2
    · rcases w with w | w
      · exact absurd w.2 f
      · omega
  · intro p x y r ⟨t, s⟩
    subst r
    rw [e] at s
    have silent : y.1 = x.1 → ∃ k s', F.Play x.1 k s' ∧ s' = y.1 ∧
        (F.look y.1 = F.look x.1 → k = 0) ∧ (F.look y.1 ≠ F.look x.1 → k = 1) := fun h =>
      ⟨0, x.1, .stay, h.symm, fun _ => rfl, fun c => absurd (by rw [h]) c⟩
    rcases dial_cases F s with ⟨_, h, _⟩ | ⟨_, _, _, h | h⟩
    · exact silent h
    · exact silent h
    · obtain ⟨k, p, w⟩ := Mech.Play.one h
      refine ⟨k, y.1, p, rfl, ?_, ?_⟩ <;> intro f
      · rcases w with w | w
        · exact w.1
        · exact absurd f w.2
      · rcases w with w | w
        · exact absurd w.2 f
        · exact w.1

end dial

open Classical in
/-- **One knob plays every finite mechanism.** Let a mechanism have `N` states and any steps, also
one-way steps. There are at most `3 N (N + 2)` two-place snapping parts, joined in pairs by
springs, such that turning one knob up and down does exactly the same. What is seen is a reading of
the parts. -/
theorem knob_plays_finite [Nonempty P] (F : Mech P) [fin : Listed F.State] :
    ∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      S.parts.length ≤ 3 * (size F.State * (size F.State + 2)) ∧
        Alike F (S.snaps.mech (- top) top start see) := by
  obtain ⟨N, e, le⟩ := dial_plan F
  let see : Pose (Plan.Part (Dial F)) → P := fun s =>
    if h : ∃ x, s = Plan.at_ x then F.look h.choose.1 else Classical.choice inferInstance
  have shown : ∀ x, see (Plan.at_ x) = F.look x.1 := by
    intro x
    have h : ∃ y, Plan.at_ x = Plan.at_ y := ⟨x, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h, ← Plan.at_inj h.choose_spec]
  refine ⟨_, N.springs, N.R, Plan.Start, see, ?_, (dial_plays e).trans (N.machine_plays shown).symm⟩
  show N.list.length ≤ _
  rw [N.list_length]; omega

/-! ### And nothing more -/

open Classical in
theorem all_poses : ∀ l : List V, ∃ L : List (Pose V), ∀ s : Pose V, ∃ t, t ∈ L ∧
    ∀ i, i ∈ l → t i = s i
  | [] => ⟨[fun _ => false], fun _ => ⟨_, List.mem_cons_self _ _, fun _ h => nomatch h⟩⟩
  | a :: l => by
    obtain ⟨L, h⟩ := all_poses l
    refine ⟨L.map (fun t i => if i = a then true else t i) ++
      L.map (fun t i => if i = a then false else t i), fun s => ?_⟩
    obtain ⟨t, m, e⟩ := h s
    refine ⟨fun i => if i = a then s a else t i, ?_, ?_⟩
    · cases c : s a
      · exact List.mem_append_right _ (List.mem_map.2 ⟨t, m, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨t, m, rfl⟩)
    · intro i mi
      by_cases c : i = a
      · simp [c]
      · simp only [c, if_false]
        exact e i ((List.mem_cons.1 mi).resolve_left c)

theorem comes_range {S : Snaps V} {low top h : Int} {start : Pose V → Prop} {s : Pose V}
    (c : S.Comes low top start h s) : low ≤ h ∧ h ≤ top := by
  cases c with
  | begin _ a b _ => exact ⟨a, b⟩
  | notch _ _ a b _ _ => exact ⟨a, b⟩

open Classical in
/-- **Finitely many snapping parts under a knob with two stops are a finite mechanism**, whatever
makes them snap. -/
theorem knob_small (S : Snaps V) {l : List V} (all : ∀ i, i ∈ l) (low top : Int)
    (start : Pose V → Prop) (see : Pose V → P) : (S.mech low top start see).Small := by
  obtain ⟨L, h⟩ := all_poses l
  let H := (below (top - low + 1).toNat).map fun i => low + (i.val : Int)
  let A := (pairs H L).filterMap fun x =>
    if c : S.Comes low top start x.1 x.2 then
      some (⟨x, c⟩ : (S.mech low top start see).State) else none
  refine ⟨S.mech low top start see, ⟨⟨A, fun a => ?_⟩⟩, .refl _⟩
  obtain ⟨⟨g, s⟩, c⟩ := a
  have r := comes_range c
  refine List.mem_filterMap.2 ⟨(g, s), pairs_mem ?_ ?_, ?_⟩
  · obtain ⟨t, m, e⟩ := h s
    have : t = s := funext fun i => e i (all i)
    rw [← this]; exact m
  · refine List.mem_map.2 ⟨⟨(g - low).toNat, ?_⟩, below_mem _, ?_⟩
    · have a := r.1; have b := r.2; simp only at a b ⊢
      have := Int.toNat_of_nonneg (show 0 ≤ g - low by omega)
      have := Int.toNat_of_nonneg (show 0 ≤ top - low + 1 by omega)
      omega
    · have a := r.1; simp only at a ⊢
      have := Int.toNat_of_nonneg (show 0 ≤ g - low by omega)
      omega
  · have c' : S.Comes low top start (g, s).1 (g, s).2 := c
    rw [dif_pos c']

/-- **What one knob can play.** A mechanism is like finitely many snapping parts, joined in pairs by
springs and driven by one knob, exactly when it is like a finite one. -/
theorem one_knob [Nonempty P] (M : Mech P) : M.Small ↔
    ∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      Alike M (S.snaps.mech (- top) top start see) := by
  constructor
  · intro ⟨F, ⟨fin⟩, a⟩
    obtain ⟨V, S, top, start, see, _, b⟩ := knob_plays_finite F
    exact ⟨V, S, top, start, see, a.trans b⟩
  · intro ⟨V, S, top, start, see, a⟩
    exact .of_alike a (knob_small S.snaps S.complete _ _ _ _)

/-- **One knob plays every finite puzzle**, also with one-way moves, with the same number of
moves. -/
theorem every_puzzle [Nonempty P] [fin : Listed P] (Z : Puzzle P) :
    ∃ (V : Type) (S : Springs V) (top : Int) (start : Pose V → Prop) (see : Pose V → P),
      S.parts.length ≤ 3 * (size P * (size P + 2)) ∧
        (S.snaps.mech (- top) top start see).Is Z := by
  obtain ⟨V, S, top, start, see, le, a⟩ := @knob_plays_finite P _ Z.mech fin
  exact ⟨V, S, top, start, see, le, Mech.is_iff.2 a.symm⟩

end OneKnob
#print axioms OneKnob.one_knob
#print axioms OneKnob.every_puzzle
#print axioms OneKnob.knob_plays_finite
