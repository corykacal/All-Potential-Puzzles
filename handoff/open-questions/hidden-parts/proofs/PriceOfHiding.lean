-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace PriceOfHiding
open HiddenPlay

variable {S M O A : Type}

section Open

variable (B : Hidden S M O) (goal : S → Prop)

theorem run_append (u v : List M) (s : S) : B.run (u ++ v) s = B.run v (B.run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons m u ih => exact ih (B.step m s)

/-- The goal can be reached from `s` in the open. -/
def Solvable (s : S) : Prop := ∃ w : List M, goal (B.run w s)

/-- The goal can be reached from `s` with at most `k` pushes. -/
def Within (k : Nat) (s : S) : Prop := ∃ w : List M, w.length ≤ k ∧ goal (B.run w s)

/-- The list `w` passes through the goal when it starts at `s`. -/
def Hits (w : List M) (s : S) : Prop := ∃ i, goal (B.run (w.take i) s)

/-- No push leads from a state that can be solved to one that can't. -/
def NoTrap : Prop := ∀ m s, Solvable B goal s → Solvable B goal (B.step m s)

variable {B goal}

theorem hits_left {w : List M} {s : S} (u : List M) (h : Hits B goal w s) :
    Hits B goal (w ++ u) s := by
  obtain ⟨i, hi⟩ := h
  by_cases c : i ≤ w.length
  · exact ⟨i, by rw [List.take_append_of_le_length c]; exact hi⟩
  · refine ⟨w.length, ?_⟩
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    rw [List.take_of_length_le (by omega)] at hi
    exact hi

theorem hits_right {w u : List M} {s : S} (h : Hits B goal u (B.run w s)) :
    Hits B goal (w ++ u) s := by
  obtain ⟨i, hi⟩ := h
  exact ⟨w.length + i, by rw [List.take_append, run_append]; exact hi⟩

theorem hits_end {w : List M} {s : S} (h : goal (B.run w s)) : Hits B goal w s :=
  ⟨w.length, by rw [List.take_length]; exact h⟩

theorem hits_cons {m : M} {w : List M} {s : S} (h : Hits B goal (m :: w) s) (n : ¬ goal s) :
    Hits B goal w (B.step m s) := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero => exact absurd hi n
  | succ j => exact ⟨j, hi⟩

theorem solvable_run (nt : NoTrap B goal) : ∀ (w : List M) {s : S}, Solvable B goal s →
    Solvable B goal (B.run w s)
  | [], _, h => h
  | m :: w, _, h => solvable_run nt w (nt m _ h)

/-- **Reversible puzzles have no traps.** -/
theorem reversible_noTrap (r : B.Reversible) : NoTrap B goal := by
  obtain ⟨back, hb⟩ := r
  intro m s ⟨w, hw⟩
  unfold Hidden.step
  cases e : B.go m s with
  | none => exact ⟨w, hw⟩
  | some t =>
    refine ⟨back m :: w, ?_⟩
    show goal (B.run w (B.step (back m) t))
    unfold Hidden.step
    rw [hb m s t e]
    exact hw

/-- **One list for all starts.** Without traps, one list of pushes passes through the goal from
every listed state that can be solved. -/
theorem one_list (nt : NoTrap B goal) : ∀ l : List S, ∃ w : List M,
    ∀ s, s ∈ l → Solvable B goal s → Hits B goal w s
  | [] => ⟨[], fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨w, hw⟩ := one_list nt l
    by_cases c : Solvable B goal a ∧ ¬ Hits B goal w a
    · obtain ⟨u, hu⟩ := solvable_run nt w c.1
      refine ⟨w ++ u, fun s hs ok => ?_⟩
      rcases List.mem_cons.1 hs with e | hs
      · subst e; exact hits_right (hits_end hu)
      · exact hits_left u (hw s hs ok)
    · refine ⟨w, fun s hs ok => ?_⟩
      rcases List.mem_cons.1 hs with e | hs
      · subst e; exact Classical.byContradiction fun n => c ⟨ok, n⟩
      · exact hw s hs ok

/-- The plan that follows the list `w` and stops as soon as the goal is seen. `obs` takes from an
answer the part that is seen. -/
def follow (obs : A → O) (vis : O → Bool) : List M → O → Plan M A
  | [], _ => .stop
  | m :: w, o => if vis o = true then .stop else .push m (fun a => follow obs vis w (obs a))

variable {answer : M → S → A} {obs : A → O} {vis : O → Bool}

theorem follow_last (hobs : ∀ m s, obs (answer m s) = B.see (B.step m s))
    (hvis : ∀ s, goal s ↔ vis (B.see s) = true) :
    ∀ (w : List M) (s : S), Hits B goal w s →
      goal ((follow obs vis w (B.see s)).last B answer s)
  | [], s, ⟨i, hi⟩ => by
    show goal s
    have : ([] : List M).take i = [] := List.take_nil
    rw [this] at hi; exact hi
  | m :: w, s, h => by
    by_cases g : vis (B.see s) = true
    · simp only [follow, if_pos g, Plan.last]; exact (hvis s).2 g
    · simp only [follow, if_neg g, Plan.last]
      rw [hobs]
      exact follow_last hobs hvis w _ (hits_cons h (fun e => g ((hvis s).1 e)))

theorem follow_cost : ∀ (w : List M) (o : O) (s : S),
    (follow obs vis w o).cost B answer s ≤ w.length
  | [], _, _ => Nat.zero_le _
  | m :: w, o, s => by
    by_cases g : vis o = true
    · simp only [follow, if_pos g, Plan.cost]; exact Nat.zero_le _
    · simp only [follow, if_neg g, Plan.cost, List.length_cons]
      exact Nat.succ_le_succ (follow_cost w _ _)

/-- Every plan only makes pushes, so it ends where some list of pushes ends. -/
theorem last_run : ∀ (p : Plan M A) (s : S), ∃ w : List M, p.last B answer s = B.run w s
  | .stop, _ => ⟨[], rfl⟩
  | .push m next, s => by
    obtain ⟨w, hw⟩ := last_run (next (answer m s)) (B.step m s)
    exact ⟨m :: w, hw⟩

/-- **Hiding changes nothing about whether a puzzle without traps can be won.** The goal is
visible, and the starts are among the states of the list `starts`. Then the hidden puzzle is won,
with feel or with silent blocks (any `answer` whose seen part is the view after the push), exactly
when every possible start can be solved in the open. -/
theorem hidden_iff_open (nt : NoTrap B goal)
    (hobs : ∀ m s, obs (answer m s) = B.see (B.step m s))
    (hvis : ∀ s, goal s ↔ vis (B.see s) = true) (start : S → Prop) (starts : List S)
    (listed : ∀ s, start s → s ∈ starts) :
    (∃ f : O → Plan M A, Wins B answer start goal f) ↔ ∀ s, start s → Solvable B goal s := by
  constructor
  · intro ⟨f, hf⟩ s hs
    obtain ⟨w, hw⟩ := last_run (answer := answer) (f (B.see s)) s
    exact ⟨w, hw ▸ hf s hs⟩
  · intro all
    obtain ⟨w, hw⟩ := one_list nt starts
    exact ⟨follow obs vis w, fun s hs =>
      follow_last hobs hvis w s (hw s (listed s hs) (all s hs))⟩

/-- The same with feel and with silent blocks, in the words of `HiddenDefs.lean`. -/
theorem feel_iff_open (nt : NoTrap B goal) (hvis : ∀ s, goal s ↔ vis (B.see s) = true)
    (start : S → Prop) (starts : List S) (listed : ∀ s, start s → s ∈ starts) :
    (∃ f, Wins B B.feel start goal f) ↔ ∀ s, start s → Solvable B goal s :=
  hidden_iff_open (obs := Prod.snd) nt (fun _ _ => rfl) hvis start starts listed

theorem hush_iff_open (nt : NoTrap B goal) (hvis : ∀ s, goal s ↔ vis (B.see s) = true)
    (start : S → Prop) (starts : List S) (listed : ∀ s, start s → s ∈ starts) :
    (∃ f, Wins B B.hush start goal f) ↔ ∀ s, start s → Solvable B goal s :=
  hidden_iff_open (obs := id) nt (fun _ _ => rfl) hvis start starts listed

end Open
end PriceOfHiding
namespace PriceOfHiding
open HiddenPlay

variable {S M O A : Type}

/-! ### The greedy list and its sharp length -/

/-- `sumW f k` is `f 1 + f 2 + ... + f k`. -/
def sumW (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumW f k + f (k + 1)

/-- `tail n D k` is `min n D + min (n - 1) D + ... + min (n - k + 1) D`. -/
def tail (n D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tail n D k + min (n - k) D

theorem tail_mono (n D : Nat) {j : Nat} : ∀ {k : Nat}, j ≤ k → tail n D j ≤ tail n D k
  | 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | k + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := tail_mono n D (j := j) (k := k) (by omega)
      show tail n D j ≤ tail n D k + min (n - k) D
      omega
    · rw [h]; exact Nat.le_refl _

theorem tail_full (n D : Nat) : ∀ k, k ≤ n →
    tail n D k + sumW (fun j => min j D) (n - k) = sumW (fun j => min j D) n
  | 0, _ => by simp [tail]
  | k + 1, h => by
    have ih := tail_full n D k (by omega)
    have e : n - k = (n - (k + 1)) + 1 := by omega
    rw [e] at ih
    show tail n D k + min (n - k) D + sumW (fun j => min j D) (n - (k + 1)) = _
    rw [← ih, e]
    simp only [sumW]
    omega

theorem least {P : Nat → Prop} : ∀ n, ∀ m, m ≤ n → P m → ∃ k, P k ∧ ∀ j, j < k → ¬ P j
  | 0, m, h, p => ⟨m, p, fun j hj => absurd hj (by omega)⟩
  | n + 1, m, h, p => by
    by_cases c : ∃ j, j < m ∧ P j
    · obtain ⟨j, hj, pj⟩ := c
      exact least n j (by omega) pj
    · exact ⟨m, p, fun j hj pj => c ⟨j, hj, pj⟩⟩

open Classical in
theorem count_le : ∀ (L U : List S), L.Nodup → (∀ x, x ∈ L → x ∈ U) → L.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L, U, nd, sub => by
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    have au : a ∈ U := sub a (List.mem_cons_self _ _)
    have ih := count_le L (U.erase a) nd fun x hx =>
      (List.mem_erase_of_ne (fun e => na (by rw [← e]; exact hx))).2 (sub x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem au] at ih
    cases U with
    | nil => exact absurd au (List.not_mem_nil _)
    | cons b U => simp only [List.length_cons] at ih ⊢; omega

theorem count_plus (U : List S) (g : Nat → S) : ∀ (k : Nat) (R : List S), R.Nodup →
    (∀ x, x ∈ R → x ∈ U) → (∀ i, i < k → g i ∈ U ∧ g i ∉ R) →
    (∀ i j, i < j → j < k → g i ≠ g j) → R.length + k ≤ U.length
  | 0, R, nd, sub, _, _ => count_le R U nd sub
  | k + 1, R, nd, sub, out, dis => by
    have := count_plus U g k (g k :: R) (List.nodup_cons.2 ⟨(out k (by omega)).2, nd⟩)
      (fun x hx => by
        rcases List.mem_cons.1 hx with e | hx
        · exact e ▸ (out k (by omega)).1
        · exact sub x hx)
      (fun i hi => ⟨(out i (by omega)).1, fun hm => by
        rcases List.mem_cons.1 hm with e | hm
        · exact dis i k hi (by omega) e
        · exact (out i (by omega)).2 hm⟩)
      (fun i j hij hj => dis i j hij (by omega))
    simp only [List.length_cons] at this
    omega

section Greedy

variable {B : Hidden S M O} {goal : S → Prop}

theorem within_zero {s : S} : Within B goal 0 s ↔ goal s :=
  ⟨fun ⟨w, hl, hg⟩ => by
    cases w with
    | nil => exact hg
    | cons _ _ => simp at hl,
   fun h => ⟨[], Nat.le_refl _, h⟩⟩

theorem within_solvable {k : Nat} {s : S} (h : Within B goal k s) : Solvable B goal s :=
  let ⟨w, _, hw⟩ := h; ⟨w, hw⟩

theorem within_take (w : List M) (i : Nat) {k : Nat} {s : S}
    (h : Within B goal k (B.run (w.take i) s)) : Within B goal (i + k) s := by
  obtain ⟨v, hl, hv⟩ := h
  refine ⟨w.take i ++ v, ?_, by rw [run_append]; exact hv⟩
  have := List.length_take_le i w
  rw [List.length_append]
  omega

theorem within_drop {w : List M} {d : Nat} {s : S} (hl : w.length ≤ d) (hg : goal (B.run w s))
    (i : Nat) : Within B goal (d - i) (B.run (w.take i) s) := by
  refine ⟨w.drop i, ?_, ?_⟩
  · rw [List.length_drop]; omega
  · rw [← run_append, List.take_append_drop]; exact hg

open Classical in
/-- **The greedy list.** Bring the remaining state that is closest to the goal home, and repeat.
With `k` states left, the closest one is at most `n - k + 1` pushes away. -/
theorem greedy (nt : NoTrap B goal) (U : List S) (ndU : U.Nodup)
    (hU : ∀ s, Solvable B goal s → ¬ goal s → s ∈ U) (D : Nat)
    (hD : ∀ s, Solvable B goal s → Within B goal D s) :
    ∀ (k : Nat) (R : List S), R.length ≤ k → R.Nodup → (∀ x, x ∈ R → Solvable B goal x ∧ ¬ goal x) →
      ∃ w : List M, w.length ≤ tail U.length D R.length ∧ ∀ x, x ∈ R → Hits B goal w x
  | 0, R, hk, _, _ => by
    cases R with
    | nil => exact ⟨[], Nat.le_refl _, fun _ h => absurd h (List.not_mem_nil _)⟩
    | cons _ _ => simp at hk
  | k + 1, R, hk, nd, good => by
    cases R with
    | nil => exact ⟨[], Nat.le_refl _, fun _ h => absurd h (List.not_mem_nil _)⟩
    | cons a R0 =>
    -- The closest state `r` and its distance `d`.
    have pa := hD a (good a (List.mem_cons_self _ _)).1
    obtain ⟨d, ⟨r, hr, ⟨w0, hl0, hg0⟩⟩, low⟩ := least (P := fun d => ∃ r, r ∈ a :: R0 ∧
      Within B goal d r) D D (Nat.le_refl _) ⟨a, List.mem_cons_self _ _, pa⟩
    have far : ∀ x, x ∈ a :: R0 → ∀ j, j < d → ¬ Within B goal j x :=
      fun x hx j hj hw => low j hj ⟨x, hx, hw⟩
    have d1 : 1 ≤ d := by
      cases d with
      | zero => exact absurd (within_zero.1 ⟨w0, hl0, hg0⟩) (good r hr).2
      | succ d => omega
    have dD : d ≤ D := by
      by_cases c : d ≤ D
      · exact c
      · exact absurd pa (far a (List.mem_cons_self _ _) D (by omega))
    -- The layers between `r` and the goal are filled by other states.
    have inU : ∀ x, x ∈ a :: R0 → x ∈ U := fun x hx => hU x (good x hx).1 (good x hx).2
    have layers := count_plus U (fun i => B.run (w0.take (i + 1)) r) (d - 1) (a :: R0) nd inU
      (fun i hi => by
        have wi := within_drop hl0 hg0 (i + 1)
        refine ⟨hU _ (within_solvable wi) (fun g => ?_), fun hm => ?_⟩
        · exact far r hr (i + 1) (by omega) (by
            have := within_take (B := B) (goal := goal) w0 (i + 1) (within_zero.2 g)
            simpa using this)
        · exact far _ hm (d - (i + 1)) (by omega) wi)
      (fun i j hij hj e => by
        have wj := within_drop hl0 hg0 (j + 1)
        simp only at e
        rw [← e] at wj
        have := within_take w0 (i + 1) wj
        exact far r hr (i + 1 + (d - (j + 1))) (by omega) this)
    -- The states that are left after the first part.
    let R' := U.filter fun u => decide (∃ y, y ∈ a :: R0 ∧ y ≠ r ∧ B.run w0 y = u ∧ ¬ goal u)
    have ndR' : R'.Nodup := List.Pairwise.filter _ ndU
    have memR' : ∀ u, u ∈ R' ↔ u ∈ U ∧ ∃ y, y ∈ a :: R0 ∧ y ≠ r ∧ B.run w0 y = u ∧ ¬ goal u :=
      fun u => by simp only [R', List.mem_filter, decide_eq_true_eq]
    have lenR' : R'.length ≤ (a :: R0).length - 1 := by
      have := count_le R' (((a :: R0).erase r).map (B.run w0)) ndR' fun u hu => by
        obtain ⟨_, y, hy, ne, e, _⟩ := (memR' u).1 hu
        exact List.mem_map.2 ⟨y, (List.mem_erase_of_ne ne).2 hy, e⟩
      rwa [List.length_map, List.length_erase_of_mem hr] at this
    obtain ⟨w1, hl1, hw1⟩ := greedy nt U ndU hU D hD k R' (by simp only [List.length_cons] at hk lenR'; omega)
      ndR' fun u hu => by
        obtain ⟨_, y, hy, _, e, ng⟩ := (memR' u).1 hu
        exact ⟨e ▸ solvable_run nt w0 (good y hy).1, ng⟩
    refine ⟨w0 ++ w1, ?_, fun x hx => ?_⟩
    · have m1 := tail_mono U.length D (j := R'.length) (k := R0.length) (by simpa using lenR')
      simp only [List.length_cons] at layers ⊢
      rw [List.length_append]
      show _ ≤ tail U.length D R0.length + min (U.length - R0.length) D
      have : d ≤ min (U.length - R0.length) D := Nat.le_min.2 ⟨by omega, dD⟩
      omega
    · by_cases xr : x = r
      · exact hits_left w1 (xr ▸ hits_end hg0)
      · by_cases g : goal (B.run w0 x)
        · exact hits_left w1 (hits_end g)
        · exact hits_right (hw1 _ ((memR' _).2 ⟨hU _ (solvable_run nt w0 (good x hx).1) g,
            x, hx, xr, rfl, g⟩))

open Classical in
/-- **Sharp upper bound.** Take a puzzle without traps in which the goal can be reached from every
state that can be solved with at most `D` pushes. Let `U` list the `n` states that can be solved
and are not at the goal. Then one list of at most `min 1 D + min 2 D + ... + min n D` pushes
passes through the goal from every state that can be solved. -/
theorem list_bound (nt : NoTrap B goal) (U : List S) (ndU : U.Nodup)
    (hU : ∀ s, Solvable B goal s → ¬ goal s → s ∈ U) (D : Nat)
    (hD : ∀ s, Solvable B goal s → Within B goal D s) (starts : List S) :
    ∃ w : List M, w.length ≤ sumW (fun j => min j D) U.length ∧
      ∀ s, s ∈ starts → Solvable B goal s → Hits B goal w s := by
  let R := U.filter fun u => decide (u ∈ starts ∧ Solvable B goal u ∧ ¬ goal u)
  have lenR : R.length ≤ U.length :=
    count_le R U (List.Pairwise.filter _ ndU) fun u hu => (List.mem_filter.1 hu).1
  obtain ⟨w, hl, hw⟩ := greedy nt U ndU hU D hD R.length R (Nat.le_refl _)
    (List.Pairwise.filter _ ndU) fun u hu => by
      have := (List.mem_filter.1 hu).2
      simp only [decide_eq_true_eq] at this
      exact this.2
  refine ⟨w, ?_, fun s hs ok => ?_⟩
  · have := tail_full U.length D U.length (Nat.le_refl _)
    rw [Nat.sub_self] at this
    have := tail_mono U.length D lenR
    simp only [sumW] at *
    omega
  · by_cases g : goal s
    · exact ⟨0, g⟩
    · exact hw s (List.mem_filter.2 ⟨hU s ok g, by simp only [decide_eq_true_eq]; exact ⟨hs, ok, g⟩⟩)

end Greedy
end PriceOfHiding
