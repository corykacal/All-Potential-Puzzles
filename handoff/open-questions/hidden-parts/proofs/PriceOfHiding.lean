-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `HiddenDefs.lean`.

Hiding costs only time when a puzzle has no trap.

A trap is a push from a state that can still be solved to one that can't. Reversible puzzles have
none. The goal is visible.

* `one_list`. Without traps one fixed list of pushes passes through the goal from every state that can
  be solved, also when blocked pushes are silent.
* `hidden_iff_open`, `feel_iff_open`, `hush_iff_open`. So the hidden puzzle can surely be won exactly
  when every possible start can be solved in the open.
* `list_bound`. If n unsolved states can be solved with at most D pushes each, one list of at most
  min 1 D + min 2 D + ... + min n D pushes serves all of them.

* `Tree.lower` and `Tree.within`. A lower bound for trees. One token sits at a place of a tree, and
  for each passage one push exchanges the places at its two ends. Every plan that surely wins needs,
  for some start, at least as many pushes as the depths of all places other than the root add up to.

For D = n the bound is that of Rystsov (1997) for automata with a zero state. A path with many leaves at
its end has the depth sum D n - D (D - 1) / 2, so `list_bound` is reached there. This last step is
arithmetic in the note `research/observation/price_of_hiding.md` and is not in this file.
-/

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

namespace PriceOfHiding
open HiddenPlay

variable {A : Type}

/-! ### Trees: the bound is reached -/

theorem sumW_congr {f g : Nat → Nat} : ∀ N, (∀ q, 1 ≤ q → q ≤ N → f q = g q) → sumW f N = sumW g N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [sumW]
    rw [sumW_congr N fun q h1 h2 => h q h1 (by omega), h (N + 1) (by omega) (Nat.le_refl _)]

theorem sumW_one {f g : Nat → Nat} {c : Nat} (c1 : 1 ≤ c) : ∀ N, c ≤ N →
    (∀ q, 1 ≤ q → q ≤ N → q ≠ c → f q = g q) → sumW f N + g c = sumW g N + f c
  | 0, h, _ => absurd h (by omega)
  | N + 1, h, same => by
    simp only [sumW]
    by_cases e : c = N + 1
    · rw [sumW_congr N fun q h1 h2 => same q h1 (by omega) (by omega), e]; omega
    · rw [same (N + 1) (by omega) (Nat.le_refl _) (Ne.symm e)]
      have := sumW_one c1 N (by omega) fun q h1 h2 ne => same q h1 (by omega) ne
      omega

theorem sumW_two {f g : Nat → Nat} {c p N : Nat} (c1 : 1 ≤ c) (cN : c ≤ N) (p1 : 1 ≤ p) (pN : p ≤ N)
    (cp : c ≠ p) (same : ∀ q, 1 ≤ q → q ≤ N → q ≠ c → q ≠ p → f q = g q) :
    sumW f N + g c + g p = sumW g N + f c + f p := by
  let h := fun q => if q = c then g c else f q
  have a := sumW_one (f := f) (g := h) c1 N cN fun q _ _ ne => by simp only [h, if_neg ne]
  have b := sumW_one (f := h) (g := g) p1 N pN fun q h1 h2 ne => by
    by_cases e : q = c
    · simp only [h, if_pos e]; rw [e]
    · simp only [h, if_neg e]; exact same q h1 h2 e ne
  simp only [h, if_pos rfl, if_neg (Ne.symm cp)] at a b
  omega

theorem sumW_zero {f : Nat → Nat} : ∀ N, (∀ q, 1 ≤ q → q ≤ N → f q = 0) → sumW f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    simp only [sumW]
    rw [sumW_zero N fun q h1 h2 => h q h1 (by omega), h (N + 1) (by omega) (Nat.le_refl _)]

theorem sumW_pos {f : Nat → Nat} (N : Nat) (h : sumW f N ≠ 0) : ∃ q, 1 ≤ q ∧ q ≤ N ∧ f q ≠ 0 :=
  Classical.byContradiction fun n => h (sumW_zero N fun q h1 h2 =>
    Classical.byContradiction fun e => n ⟨q, h1, h2, e⟩)

/-- A tree whose places are `0, 1, ..., N`. The root `0` is the goal, `par c` is the place next to
`c` on the way to the root, and `dep c` is the number of steps from `c` to the root. -/
structure Tree where
  N : Nat
  par : Nat → Nat
  dep : Nat → Nat
  dep_root : dep 0 = 0
  dep_par : ∀ c, 1 ≤ c → dep c = dep (par c) + 1
  par_lt : ∀ c, 1 ≤ c → par c < c

/-- Exchange `c` and `p`. -/
def swapAt (c p s : Nat) : Nat := if s = c then p else if s = p then c else s

theorem swapAt_twice {c p : Nat} (s : Nat) : swapAt c p (swapAt c p s) = s := by
  unfold swapAt
  by_cases h1 : s = c
  · subst h1; by_cases h2 : p = s <;> simp [h2]
  · by_cases h2 : s = p
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Push `m` exchanges the token between place `m` and the place next to it towards the root. It
is never blocked. Pushes with no place do nothing. -/
def Tree.move (T : Tree) (m s : Nat) : Nat :=
  if 1 ≤ m ∧ m ≤ T.N then swapAt m (T.par m) s else s

theorem Tree.move_twice (T : Tree) (m s : Nat) : T.move m (T.move m s) = s := by
  unfold Tree.move
  by_cases h : 1 ≤ m ∧ m ≤ T.N
  · simp only [if_pos h]; exact swapAt_twice s
  · simp only [if_neg h]

/-- The tree as a hidden puzzle. One token sits at a place. Only the root can be seen. -/
def Tree.box (T : Tree) : Hidden Nat Nat Bool where
  go m s := some (T.move m s)
  see s := decide (s = 0)

theorem Tree.reversible (T : Tree) : T.box.Reversible :=
  ⟨id, fun m s t h => by
    simp only [Tree.box, Option.some.injEq] at h
    simp only [Tree.box, id, ← h, Tree.move_twice]⟩

theorem Tree.step (T : Tree) (m s : Nat) : T.box.step m s = T.move m s := rfl

theorem Tree.move_range (T : Tree) {m s : Nat} (h : s ≤ T.N) : T.move m s ≤ T.N := by
  unfold Tree.move swapAt
  by_cases c : 1 ≤ m ∧ m ≤ T.N
  · have := T.par_lt m c.1
    simp only [if_pos c]
    split <;> (try split) <;> omega
  · simp only [if_neg c]; exact h

/-- The weight of a set `Q` of places: the sum of their depths. -/
def Tree.weight (T : Tree) (Q : Nat → Bool) : Nat :=
  sumW (fun q => if Q q = true then T.dep q else 0) T.N

/-- The places of the tokens that have not yet reached the root, after push `m`. -/
def Tree.after (T : Tree) (m : Nat) (Q : Nat → Bool) (q : Nat) : Bool :=
  decide (q ≠ 0) && Q (T.move m q)

/-- **One push lowers the weight by at most one.** -/
theorem Tree.weight_after (T : Tree) (m : Nat) (Q : Nat → Bool) (Q0 : Q 0 = false) :
    T.weight Q ≤ T.weight (T.after m Q) + 1 := by
  unfold Tree.weight
  by_cases c : 1 ≤ m ∧ m ≤ T.N
  · have pl := T.par_lt m c.1
    have dp := T.dep_par m c.1
    have mv : ∀ q, T.move m q = swapAt m (T.par m) q := fun q => by simp only [Tree.move, if_pos c]
    have other : ∀ q, 1 ≤ q → q ≤ T.N → q ≠ m → q ≠ T.par m →
        (if Q q = true then T.dep q else 0) = (if T.after m Q q = true then T.dep q else 0) :=
      fun q h1 _ n1 n2 => by
        have : T.after m Q q = Q q := by
          simp only [Tree.after, mv, swapAt, if_neg n1, if_neg n2]
          have : q ≠ 0 := by omega
          simp [this]
        rw [this]
    by_cases p0 : T.par m = 0
    · have := sumW_one (f := fun q => if Q q = true then T.dep q else 0)
        (g := fun q => if T.after m Q q = true then T.dep q else 0) c.1 T.N c.2
        fun q h1 h2 ne => other q h1 h2 ne (by omega)
      have am : T.after m Q m = false := by
        simp [Tree.after, mv, swapAt, p0, Q0]
      dsimp only at this
      rw [am] at this
      rw [p0, T.dep_root] at dp
      have z : (if false = true then T.dep m else 0) = 0 := rfl
      have o : (if Q m = true then T.dep m else 0) ≤ 1 := by split <;> omega
      omega
    · have := sumW_two (f := fun q => if Q q = true then T.dep q else 0)
        (g := fun q => if T.after m Q q = true then T.dep q else 0) c.1 c.2 (by omega) (by omega)
        (by omega) other
      have am : T.after m Q m = Q (T.par m) := by
        have : m ≠ 0 := by omega
        simp [Tree.after, mv, swapAt, this]
      have ap : T.after m Q (T.par m) = Q m := by
        have : T.par m ≠ m := by omega
        simp [Tree.after, mv, swapAt, this, p0]
      dsimp only at this
      rw [am, ap] at this
      split at this <;> split at this <;> omega
  · have : sumW (fun q => if Q q = true then T.dep q else 0) T.N =
        sumW (fun q => if T.after m Q q = true then T.dep q else 0) T.N :=
      sumW_congr T.N fun q h1 _ => by
        have : q ≠ 0 := by omega
        simp [Tree.after, Tree.move, c, this]
    omega


theorem Tree.after_true {T : Tree} {m : Nat} {Q : Nat → Bool} {q : Nat} (h : T.after m Q q = true) :
    q ≠ 0 ∧ Q (T.move m q) = true := by
  simpa [Tree.after] using h

/-- **Every plan pays the weight.** Follow all tokens in `Q` at once. Tokens that are not at the
root all give the same answer, so they follow the same branch of the plan, and each push lowers
their weight by at most one. -/
theorem Tree.plan_weight (T : Tree) {answer : Nat → Nat → A}
    (hans : ∀ m s t, T.box.step m s ≠ 0 → T.box.step m t ≠ 0 → answer m s = answer m t) :
    ∀ (p : Plan Nat A) (Q : Nat → Bool), Q 0 = false → (∀ q, Q q = true → q ≤ T.N) →
      (∀ q, Q q = true → p.last T.box answer q = 0) →
      T.weight Q = 0 ∨ ∃ q, Q q = true ∧ T.weight Q ≤ p.cost T.box answer q
  | .stop, Q, Q0, _, hl => by
    left
    apply sumW_zero
    intro q h1 _
    have : Q q = false := by
      cases e : Q q with
      | false => rfl
      | true => have := hl q e; simp only [Plan.last] at this; omega
    simp [this]
  | .push m next, Q, Q0, range, hl => by
    have key := T.weight_after m Q Q0
    have claim : T.weight (T.after m Q) = 0 ∨ ∃ q, T.after m Q q = true ∧
        T.weight (T.after m Q) + 1 ≤ (Plan.push m next).cost T.box answer (T.move m q) := by
      by_cases h : ∃ q1, T.after m Q q1 = true
      · obtain ⟨q1, h1⟩ := h
        have shared : ∀ q, T.after m Q q = true →
            answer m (T.move m q) = answer m (T.move m q1) := fun q hq =>
          hans m _ _ (by rw [Tree.step, Tree.move_twice]; exact (Tree.after_true hq).1)
            (by rw [Tree.step, Tree.move_twice]; exact (Tree.after_true h1).1)
        have ih := Tree.plan_weight T hans (next (answer m (T.move m q1))) (T.after m Q)
          (by simp [Tree.after])
          (fun q hq => by
            have := T.move_range (m := m) (range _ (Tree.after_true hq).2)
            rwa [Tree.move_twice] at this)
          (fun q hq => by
            have := hl _ (Tree.after_true hq).2
            simp only [Plan.last] at this
            rwa [shared q hq, Tree.step, Tree.move_twice] at this)
        rcases ih with z | ⟨q, hq, hc⟩
        · exact Or.inl z
        · refine Or.inr ⟨q, hq, ?_⟩
          show _ ≤ (next (answer m (T.move m q))).cost T.box answer (T.box.step m (T.move m q)) + 1
          rw [shared q hq, Tree.step, Tree.move_twice]
          omega
      · left
        apply sumW_zero
        intro q _ _
        have : T.after m Q q = false := by
          cases e : T.after m Q q with
          | false => rfl
          | true => exact absurd ⟨q, e⟩ h
        simp [this]
    rcases claim with z | ⟨q, hq, hc⟩
    · by_cases w0 : T.weight Q = 0
      · exact Or.inl w0
      · obtain ⟨q, _, _, hq⟩ := sumW_pos T.N w0
        have : Q q = true := by
          cases e : Q q with
          | false => simp [e] at hq
          | true => rfl
        refine Or.inr ⟨q, this, ?_⟩
        show _ ≤ _ + 1
        omega
    · exact Or.inr ⟨T.move m q, (Tree.after_true hq).2, by omega⟩

/-- **Lower bound on trees.** The token starts at any place other than the root. Every plan that
is sure to bring it to the root needs, for some start, at least the sum of all depths. -/
theorem Tree.lower (T : Tree) {answer : Nat → Nat → A}
    (hans : ∀ m s t, T.box.step m s ≠ 0 → T.box.step m t ≠ 0 → answer m s = answer m t)
    (N1 : 1 ≤ T.N) (f : Bool → Plan Nat A)
    (win : Wins T.box answer (fun s => 1 ≤ s ∧ s ≤ T.N) (fun s => s = 0) f) :
    ∃ s, (1 ≤ s ∧ s ≤ T.N) ∧ sumW T.dep T.N ≤ (f (T.box.see s)).cost T.box answer s := by
  let Q : Nat → Bool := fun q => decide (1 ≤ q ∧ q ≤ T.N)
  have seen : ∀ q, Q q = true → T.box.see q = false := fun q hq => by
    simp only [Q, decide_eq_true_eq] at hq
    have : q ≠ 0 := by omega
    simp [Tree.box, this]
  have wt : T.weight Q = sumW T.dep T.N :=
    sumW_congr T.N fun q h1 h2 => by simp [Q, h1, h2]
  have := T.plan_weight hans (f false) Q (by simp [Q]) (fun q hq => by
      simp only [Q, decide_eq_true_eq] at hq; exact hq.2)
    (fun q hq => by
      have := win q (by simpa [Q] using hq)
      rwa [seen q hq] at this)
  rcases this with z | ⟨q, hq, hc⟩
  · refine ⟨1, ⟨Nat.le_refl _, N1⟩, ?_⟩
    rw [← wt, z]; exact Nat.zero_le _
  · refine ⟨q, by simpa [Q] using hq, ?_⟩
    rw [seen q hq, ← wt]; exact hc

theorem Tree.feel_same (T : Tree) (m s t : Nat) (hs : T.box.step m s ≠ 0)
    (ht : T.box.step m t ≠ 0) : T.box.feel m s = T.box.feel m t := by
  simp only [Hidden.feel]
  have a : T.box.see (T.box.step m s) = false := decide_eq_false hs
  have b : T.box.see (T.box.step m t) = false := decide_eq_false ht
  rw [a, b]; rfl

theorem Tree.hush_same (T : Tree) (m s t : Nat) (hs : T.box.step m s ≠ 0)
    (ht : T.box.step m t ≠ 0) : T.box.hush m s = T.box.hush m t := by
  have a : T.box.see (T.box.step m s) = false := decide_eq_false hs
  have b : T.box.see (T.box.step m t) = false := decide_eq_false ht
  simp only [Hidden.hush]; rw [a, b]

/-- From every place the way to the root takes `dep` pushes. -/
theorem Tree.within (T : Tree) : ∀ n s, s ≤ n → s ≤ T.N →
    Within T.box (fun s => s = 0) (T.dep s) s
  | 0, s, h, _ => by
    have : s = 0 := by omega
    subst this; rw [T.dep_root]; exact ⟨[], Nat.le_refl _, rfl⟩
  | n + 1, s, h, hN => by
    by_cases s0 : s = 0
    · subst s0; rw [T.dep_root]; exact ⟨[], Nat.le_refl _, rfl⟩
    · have pl := T.par_lt s (by omega)
      obtain ⟨w, hl, hw⟩ := Tree.within T n (T.par s) (by omega) (by omega)
      refine ⟨s :: w, ?_, ?_⟩
      · rw [T.dep_par s (by omega)]; simp only [List.length_cons]; omega
      · show T.box.run w (T.box.step s s) = 0
        have : T.box.step s s = T.par s := by
          rw [Tree.step]; simp [Tree.move, swapAt, hN, show 1 ≤ s by omega]
        rw [this]; exact hw

/-- Places beyond `N` never move. -/
theorem Tree.run_out (T : Tree) : ∀ (w : List Nat) (s : Nat), T.N < s → T.box.run w s = s
  | [], _, _ => rfl
  | m :: w, s, h => by
    show T.box.run w (T.box.step m s) = s
    have : T.box.step m s = s := by
      rw [Tree.step]; unfold Tree.move swapAt
      split
      · rename_i c
        have := T.par_lt m c.1
        rw [if_neg (by omega), if_neg (by omega)]
      · rfl
    rw [this]; exact Tree.run_out T w s h

end PriceOfHiding

#print axioms PriceOfHiding.one_list
#print axioms PriceOfHiding.hidden_iff_open
#print axioms PriceOfHiding.feel_iff_open
#print axioms PriceOfHiding.hush_iff_open
#print axioms PriceOfHiding.greedy
#print axioms PriceOfHiding.list_bound
#print axioms PriceOfHiding.Tree.lower
#print axioms PriceOfHiding.Tree.feel_same
#print axioms PriceOfHiding.Tree.hush_same
#print axioms PriceOfHiding.Tree.within
