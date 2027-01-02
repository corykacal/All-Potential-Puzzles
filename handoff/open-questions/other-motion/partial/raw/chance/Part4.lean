-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Part3

namespace NobodyChooses
open Motion

variable {P : Type}

/-! ### The best plan -/

theorem least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n, h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ m, m < n ∧ p m
    · obtain ⟨m, lt, h'⟩ := c
      exact ih m lt h'
    · exact ⟨n, h, fun m h' => Nat.le_of_not_lt fun lt => c ⟨m, lt, h'⟩⟩

section plans

variable {G : Game P} {goal : G.State → Prop}

/-- The goal can be reached with at most `n` actions whatever happens. The collections grow
backward from the goal. -/
inductive Win (G : Game P) (goal : G.State → Prop) : Nat → G.State → Prop
  | done {n s} : goal s → Win G goal n s
  | act {n s A} : G.act s A → (∀ t, A t → Win G goal n t) → Win G goal (n + 1) s

theorem Win.more {n m : Nat} {s : G.State} (h : Win G goal n s) (le : n ≤ m) :
    Win G goal m s := by
  induction h generalizing m with
  | done h => exact .done h
  | act a _ ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ m => exact .act a fun t b => ih t b (Nat.le_of_succ_le_succ le)

/-- The player follows the list `f`. In each state it names one action. Nothing has to be
remembered. Whatever happens the goal is reached with at most `n` actions. -/
inductive Within (G : Game P) (goal : G.State → Prop) (f : G.State → G.State → Prop) :
    Nat → G.State → Prop
  | done {n s} : goal s → Within G goal f n s
  | act {n s} : G.act s (f s) → (∀ t, f s t → Within G goal f n t) → Within G goal f (n + 1) s

/-- The player does anything, and every outcome is picked by the list `g`. -/
inductive Against (G : Game P) (g : G.State → (G.State → Prop) → G.State) :
    G.State → Nat → G.State → Prop
  | stay (s) : Against G g s 0 s
  | step {s A k t} : G.act s A → Against G g (g s A) k t → Against G g s (k + 1) t

/-- One list of actions serves for all states. -/
theorem one_plan (G : Game P) (goal : G.State → Prop) :
    ∃ f, ∀ n s, Win G goal n s → Within G goal f n s := by
  have pick : ∀ s, ∃ A : G.State → Prop, (∃ n, Win G goal n s) → ¬ goal s →
      G.act s A ∧ ∀ n, Win G goal n s → ∃ m, m < n ∧ ∀ t, A t → Win G goal m t := by
    intro s
    by_cases h : ∃ n, Win G goal n s
    · obtain ⟨n, w, low⟩ := least h
      cases w with
      | done d => exact ⟨fun _ => True, fun _ no => absurd d no⟩
      | @act m _ A a all => exact ⟨A, fun _ _ => ⟨a, fun n w => ⟨m, low n w, all⟩⟩⟩
    · exact ⟨fun _ => True, fun h' => absurd h' h⟩
  refine ⟨fun s => (pick s).choose, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s w
    by_cases d : goal s
    · exact .done d
    · obtain ⟨a, all⟩ := (pick s).choose_spec ⟨n, w⟩ d
      obtain ⟨m, lt, all⟩ := all n w
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact .act a fun t b => ih n (Nat.lt_succ_self n) t ((all t b).more (Nat.le_of_lt_succ lt))

/-- Among the outcomes of an action in a finite game one is the worst. -/
theorem worst [Listed G.State] {A : G.State → Prop} (some : ∃ t, A t) :
    ∃ t, A t ∧ ∀ u, A u → ∀ n, Win G goal n t → Win G goal n u := by
  have go : ∀ l : List G.State,
      ∃ t, A t ∧ ∀ u, u ∈ l → A u → ∀ n, Win G goal n t → Win G goal n u := by
    intro l
    induction l with
    | nil =>
      obtain ⟨t, a⟩ := some
      exact ⟨t, a, fun u m => absurd m (List.not_mem_nil u)⟩
    | cons a l ih =>
      obtain ⟨t, b, all⟩ := ih
      by_cases c : A a ∧ ∃ n, Win G goal n t ∧ ¬ Win G goal n a
      · obtain ⟨ha, n, w, no⟩ := c
        have less : ∀ m, Win G goal m a → Win G goal m t := fun m w' =>
          w.more (Nat.le_of_not_lt fun lt => no (w'.more (Nat.le_of_lt lt)))
        refine ⟨a, ha, fun u m hu n w' => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact w'
        · exact all u m hu n (less n w')
      · refine ⟨t, b, fun u m hu n w => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact Classical.byContradiction fun no => c ⟨hu, n, w, no⟩
        · exact all u m hu n w
  obtain ⟨t, a, all⟩ := go Listed.all
  exact ⟨t, a, fun u => all u (Listed.complete u)⟩

/-- A longest wait needs a different state for every number below it. -/
theorem win_short [Listed G.State] {n : Nat} {s : G.State} (w : Win G goal n s)
    (low : ∀ m, Win G goal m s → n ≤ m) : n < size G.State := by
  have down : ∀ n s, Win G goal n s → (∀ m, Win G goal m s → n ≤ m) →
      ∀ i, i ≤ n → ∃ t, Win G goal i t ∧ ∀ m, Win G goal m t → i ≤ m := by
    intro n
    induction n with
    | zero =>
      intro s w low i le
      cases Nat.le_zero.1 le
      exact ⟨s, w, low⟩
    | succ n ih =>
      intro s w low i le
      by_cases e : i = n + 1
      · exact e ▸ ⟨s, w, low⟩
      · cases w with
        | done d => exact absurd (low 0 (.done d)) (Nat.not_succ_le_zero n)
        | @act _ _ A a all =>
          have : ∃ t, A t ∧ ∀ m, Win G goal m t → n ≤ m := by
            refine Classical.byContradiction fun no => ?_
            have quick : ∀ t, A t → ∃ m, Win G goal m t ∧ m < n := fun t b =>
              Classical.byContradiction fun c =>
                no ⟨t, b, fun m w => Nat.le_of_not_lt fun lt => c ⟨m, w, lt⟩⟩
            obtain ⟨t, b⟩ := G.outcome a
            obtain ⟨m, _, lt⟩ := quick t b
            have w' : Win G goal (n - 1 + 1) s := .act a fun t b =>
              let ⟨_, w, lt⟩ := quick t b
              w.more (by omega)
            have := low _ w'
            omega
          obtain ⟨t, b, low'⟩ := this
          exact ih t (all t b) low' i (by omega)
  refine Nat.lt_of_not_le fun big => ?_
  have h : ∀ i, ∃ t, i ≤ n → Win G goal i t ∧ ∀ m, Win G goal m t → i ≤ m := fun i => by
    by_cases le : i ≤ n
    · obtain ⟨t, h⟩ := down n s w low i le
      exact ⟨t, fun _ => h⟩
    · exact ⟨s, fun h => absurd h le⟩
  obtain ⟨i, j, lt, le, e⟩ := two_share (Listed.all : List G.State) (fun i => (h i).choose)
    fun _ _ => Listed.complete _
  have e : (h i).choose = (h j).choose := e
  have jn : j ≤ n := Nat.le_trans le big
  have a := (h i).choose_spec (by omega)
  have b := (h j).choose_spec jn
  have := b.2 i (e ▸ a.1)
  omega

/-- **The best plan.** In a finite game there is one list of actions `f` and one list of outcomes
`g` such that for every state one of two things holds. Either there is a number `n`, smaller than
the number of states, such that `f` reaches the goal with at most `n` actions whatever happens,
while against `g` nobody gets there with fewer. Or against `g` nobody ever gets there. -/
theorem best_plan (G : Game P) [Listed G.State] (goal : G.State → Prop) :
    ∃ f g, (∀ s A, G.act s A → A (g s A)) ∧ ∀ s,
      (∃ n, n < size G.State ∧ Within G goal f n s ∧
        ∀ k t, Against G g s k t → goal t → n ≤ k) ∨
      ∀ k t, Against G g s k t → ¬ goal t := by
  obtain ⟨f, hf⟩ := one_plan G goal
  have pick : ∀ s (A : G.State → Prop), ∃ t, G.act s A →
      A t ∧ ∀ u, A u → ∀ n, Win G goal n t → Win G goal n u := by
    intro s A
    by_cases a : G.act s A
    · obtain ⟨t, h⟩ := worst (goal := goal) (G.outcome a)
      exact ⟨t, fun _ => h⟩
    · exact ⟨s, fun h => absurd h a⟩
  refine ⟨f, fun s A => (pick s A).choose, fun s A a => ((pick s A).choose_spec a).1, ?_⟩
  have slow : ∀ s k t, Against G (fun s A => (pick s A).choose) s k t → goal t →
      Win G goal k s := by
    intro s k t h d
    induction h with
    | stay => exact .done d
    | @step s A k t a _ ih => exact .act a fun u b => ((pick s A).choose_spec a).2 u b _ (ih d)
  intro s
  by_cases h : ∃ n, Win G goal n s
  · obtain ⟨n, w, low⟩ := least h
    exact .inl ⟨n, win_short w low, hf n s w, fun k t a d => low k (slow s k t a d)⟩
  · exact .inr fun k t a d => h ⟨k, slow s k t a d⟩

end plans

/-- If every action changes what is seen, then actions and visible changes are the same. -/
theorem must_iff {G : Game P} {goal : P → Prop} {n : Nat} {s : G.State}
    (moves : ∀ s A t, G.act s A → A t → G.look t ≠ G.look s) :
    G.Must goal n s ↔ Win G (fun t => goal (G.look t)) n s := by
  constructor
  · rintro ⟨X, p, all⟩
    induction p generalizing n with
    | stop s => exact .done (all 0 s ⟨rfl, rfl⟩).2
    | @act s A X a below ih =>
      have one : ∀ t, A t → G.turns s t = 1 := fun t b => if_neg (moves s A t a b)
      obtain ⟨t, b⟩ := G.outcome a
      obtain ⟨j, u, x⟩ := (below t b).some_end
      have := (all _ u ⟨t, j, b, x, rfl⟩).1
      rw [one t b] at this
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine .act a fun t b => ih t b fun j u x => ?_
      have h := all _ u ⟨t, j, b, x, rfl⟩
      rw [one t b] at h
      exact ⟨by omega, h.2⟩
  · intro w
    induction w with
    | @done n s d =>
      refine ⟨_, .stop s, ?_⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨Nat.zero_le _, d⟩
    | @act n s A a _ ih =>
      obtain ⟨Z, p, all, _⟩ := (Game.Plan.single a).then
        (R := fun _ _ Y => ∀ k u, Y k u → k ≤ n ∧ goal (G.look u)) fun k t x => ih t x.1
      refine ⟨Z, p, fun m u z => ?_⟩
      obtain ⟨k, t, j, Y, ⟨b, e⟩, good, y, rfl⟩ := all m u z
      have one : G.turns s t = 1 := if_neg (moves s A t a b)
      have := (good j u y).1
      exact ⟨by omega, (good j u y).2⟩

/-- **May is not must.** With luck one throw shows the wanted side. No plan is sure of it. -/
theorem may_not_must (n : Nat) (i : Fin (n + 2)) :
    (throw (n + 1)).May (fun x => x = some i) 1 none ∧
    ∀ k, ¬ (throw (n + 1)).Must (fun x => x = some i) k none := by
  constructor
  · exact ⟨_, some i, .single ⟨rfl, rfl⟩, ⟨Option.some_ne_none i,
      (if_neg (Option.some_ne_none i)).symm⟩, rfl⟩
  · rintro k ⟨X, p, all⟩
    rcases throw_plan p with x | ⟨_, x⟩
    · exact Option.some_ne_none i (all _ _ x).2.symm
    · obtain ⟨_, a⟩ := x 0
      obtain ⟨_, b⟩ := x 1
      have a : some 0 = some i := (all _ _ a).2
      have b : some 1 = some i := (all _ _ b).2
      exact absurd (congrArg Fin.val (Option.some.inj (a.trans b.symm))) (by simp)

/-! ### When luck only costs time -/

/-- A lucky play with `k` actions. -/
inductive Lucky (G : Game P) : G.State → Nat → G.State → Prop
  | stay (s) : Lucky G s 0 s
  | step {s A t k u} : G.act s A → A t → Lucky G t k u → Lucky G s (k + 1) u

/-- A lucky play of someone who follows the list `f`. -/
inductive Follow (G : Game P) (f : G.State → G.State → Prop) : G.State → Nat → G.State → Prop
  | stay (s) : Follow G f s 0 s
  | step {s t k u} : G.act s (f s) → f s t → Follow G f t k u → Follow G f s (k + 1) u

/-- A list of actions after which the goal is never lost. Whatever happens, the player either is at
the goal or can go on with the list, and the list may still lead to the goal. -/
def Patient (G : Game P) (goal : G.State → Prop) (s : G.State) : Prop :=
  ∃ (f : G.State → G.State → Prop) (W : G.State → Prop), W s ∧ ∀ w, W w →
    (goal w ∨ (G.act w (f w) ∧ ∀ t, f w t → W t)) ∧ ∃ k t, Follow G f w k t ∧ goal t

/-- **Without a loss that stays, luck only costs time.** Suppose that after every outcome the player
may, with luck, get back to where the action began. Then a goal that can be reached with luck can be
reached with patience. -/
theorem only_delay {G : Game P} {goal : G.State → Prop}
    (back : ∀ s A t, G.act s A → A t → ∃ k, Lucky G t k s) {s : G.State}
    (may : ∃ k t, Lucky G s k t ∧ goal t) : Patient G goal s := by
  have join : ∀ {a k b m c}, Lucky G a k b → Lucky G b m c → ∃ n, Lucky G a n c := by
    intro a k b m c h h'
    induction h with
    | stay => exact ⟨_, h'⟩
    | step a x _ ih =>
      obtain ⟨n, h⟩ := ih h'
      exact ⟨_, .step a x h⟩
  let far (w : G.State) (k : Nat) : Prop := ∃ t, Lucky G w k t ∧ goal t
  have pick : ∀ w, ∃ A : G.State → Prop, (∃ k, far w k) → ¬ goal w →
      G.act w A ∧ ∀ k, far w k → ∃ t m, A t ∧ m < k ∧ far t m := by
    intro w
    by_cases h : ∃ k, far w k
    · obtain ⟨k, ⟨t, l, d⟩, low⟩ := least h
      cases l with
      | stay => exact ⟨fun _ => True, fun _ no => absurd d no⟩
      | @step _ A u m _ a x l =>
        exact ⟨A, fun _ _ => ⟨a, fun k h => ⟨u, m, x, low k h, t, l, d⟩⟩⟩
    · exact ⟨fun _ => True, fun h' => absurd h' h⟩
  refine ⟨fun w => (pick w).choose, fun w => ∃ k, far w k, ?_, ?_⟩
  · obtain ⟨k, t, l, d⟩ := may
    exact ⟨k, t, l, d⟩
  · intro w hw
    constructor
    · by_cases d : goal w
      · exact .inl d
      · obtain ⟨a, _⟩ := (pick w).choose_spec hw d
        refine .inr ⟨a, fun t x => ?_⟩
        obtain ⟨_, b⟩ := back w _ t a x
        obtain ⟨_, u, l, d⟩ := hw
        obtain ⟨n, l⟩ := join b l
        exact ⟨n, u, l, d⟩
    · obtain ⟨k, h⟩ := hw
      induction k using Nat.strongRecOn generalizing w with
      | ind k ih =>
        by_cases d : goal w
        · exact ⟨0, w, .stay w, d⟩
        · obtain ⟨a, next⟩ := (pick w).choose_spec ⟨k, h⟩ d
          obtain ⟨t, m, x, lt, h'⟩ := next k h
          obtain ⟨n, u, l, d⟩ := ih m lt t h'
          exact ⟨n + 1, u, .step a x l, d⟩

end NobodyChooses
