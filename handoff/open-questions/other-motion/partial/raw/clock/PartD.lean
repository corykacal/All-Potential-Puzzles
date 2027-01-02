-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace SelfMovers
open Motion

variable {P V : Type}

/-! ### A slow player -/

/-- The state after `n` ticks in which the player does nothing. -/
def Timed.after (T : Timed P) : Nat → T.State → T.State
  | 0, s => s
  | n + 1, s => T.after n (T.tick s)

section slow

variable {T : Timed P} {s t u : T.State} {n m : Nat}

theorem after_add (T : Timed P) : ∀ (n m : Nat) (s : T.State),
    T.after (n + m) s = T.after m (T.after n s)
  | 0, m, s => by rw [Nat.zero_add]; rfl
  | n + 1, m, s => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    exact after_add T n m (T.tick s)

theorem after_succ (T : Timed P) (n : Nat) (s : T.State) :
    T.after (n + 1) s = T.tick (T.after n s) := after_add T n 1 s

/-- A goal can be reached by a player who is as quick as he likes. -/
def Timed.Quick (T : Timed P) (G : T.State → Prop) (s : T.State) : Prop :=
  ∃ n k t, T.Play s n k t ∧ G t

/-- A goal can be reached by a player who needs time to think. Before every act he may need any
number `N` of ticks, and he can't say beforehand how many. After that he may still wait for the
right tick. The goal is reached when it shows up, be it by an act or by itself. -/
inductive Timed.Calm (T : Timed P) (G : T.State → Prop) : T.State → Prop
  | seen {s} (n : Nat) : G (T.after n s) → T.Calm G s
  | act {s} (time : Nat → Nat) (next : Nat → T.State) : (∀ N, N ≤ time N) →
      (∀ N, T.act (T.after (time N) s) (next N)) → (∀ N, T.Calm G (next N)) → T.Calm G s

/-- However long the player waits, the act that leads to `t` will be possible again. -/
def Timed.Again (T : Timed P) (s t : T.State) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ T.act (T.after n s) t

/-- A row of acts that all come again. This is a play in an ordinary box, in which nothing moves by
itself and in which `Again` is the step. -/
inductive Timed.Path (T : Timed P) : T.State → T.State → Prop
  | stop (s) : T.Path s s
  | go {s t u} : T.Again s t → T.Path t u → T.Path s u

theorem Timed.Path.trans (p : T.Path s t) (q : T.Path t u) : T.Path s u := by
  induction p with
  | stop => exact q
  | go a _ ih => exact .go a (ih q)

/-- Waiting first loses nothing of what comes again. -/
theorem again_later (T : Timed P) (m : Nat) (s t : T.State) :
    T.Again (T.after m s) t ↔ T.Again s t := by
  constructor
  · intro h N
    obtain ⟨n, le, a⟩ := h N
    exact ⟨m + n, by omega, by rw [after_add]; exact a⟩
  · intro h N
    obtain ⟨n, le, a⟩ := h (m + N)
    obtain ⟨d, rfl⟩ := Nat.le.dest le
    refine ⟨N + d, by omega, ?_⟩
    rw [← after_add, ← Nat.add_assoc]
    exact a

/-- In a finite mechanism the clock runs around after a while. -/
theorem runs_around (T : Timed P) [Listed T.State] (s : T.State) : ∃ i p, 0 < p ∧
    i + p ≤ size T.State ∧ ∀ n, i ≤ n → ∀ m, T.after (n + m * p) s = T.after n s := by
  obtain ⟨i, j, lt, le, e⟩ := two_share (Listed.all : List T.State) (fun n => T.after n s)
    fun _ _ => Listed.complete _
  obtain ⟨p, rfl⟩ := Nat.le.dest (Nat.le_of_lt lt)
  have once : ∀ n, i ≤ n → T.after (n + p) s = T.after n s := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.le.dest hn
    rw [show i + d + p = (i + p) + d by omega, after_add T (i + p) d, after_add T i d]
    exact congrArg _ e.symm
  refine ⟨i, p, by omega, le, fun n hn m => ?_⟩
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, once _ (by omega), ih]

/-- **Every deadline is short.** In a mechanism with `size` states, what the player can still do
after that many ticks he can do again and again, for ever. -/
theorem late_is_forever (T : Timed P) [Listed T.State] {s t : T.State} {n : Nat}
    (late : size T.State ≤ n) (a : T.act (T.after n s) t) : T.Again s t := by
  obtain ⟨i, p, pos, le, h⟩ := runs_around T s
  intro N
  refine ⟨n + N * p, ?_, ?_⟩
  · have := Nat.mul_le_mul_left N (show 1 ≤ p from pos)
    omega
  · rw [h n (by omega)]
    exact a

/-- **A slow player plays an ordinary box.** In a finite mechanism a player who needs time to think
reaches a goal exactly if a row of acts that all come again leads to a state from which the goal
shows up by itself. -/
theorem calm_iff (T : Timed P) [Listed T.State] (G : T.State → Prop) (s : T.State) :
    T.Calm G s ↔ ∃ u n, T.Path s u ∧ G (T.after n u) := by
  constructor
  · intro h
    induction h with
    | @seen s n g => exact ⟨s, n, .stop s, g⟩
    | @act s time next le a _ ih =>
      obtain ⟨u, n, p, g⟩ := ih (size T.State)
      exact ⟨u, n, .go (late_is_forever T (le _) (a _)) p, g⟩
  · intro ⟨u, n, p, g⟩
    induction p with
    | stop s => exact .seen n g
    | @go s t u a _ ih =>
      exact .act (fun N => (a N).choose) (fun _ => t) (fun N => (a N).choose_spec.1)
        (fun N => (a N).choose_spec.2) fun _ => ih g

/-- A path that starts after some ticks can also be played without these ticks. -/
theorem path_later (p : T.Path t u) : ∀ m s, t = T.after m s →
    ∃ v n, T.Path s v ∧ T.after n v = u := by
  cases p with
  | stop => exact fun m s e => ⟨s, m, .stop s, e.symm⟩
  | @go _ w _ a p =>
    intro m s e
    subst e
    exact ⟨u, 0, .go ((again_later T m s w).1 a) p, rfl⟩

/-- **When a puzzle needs no quickness.** In a finite mechanism a slow player reaches every goal
that a quick one can reach if and only if this holds for single acts. The result of every act that
is possible now can also be had by a player who thinks first. -/
theorem no_hurry_iff (T : Timed P) [Listed T.State] :
    (∀ G s, T.Quick G s → T.Calm G s) ↔ ∀ s t, T.act s t → T.Calm (fun u => u = t) s := by
  constructor
  · intro h s t a
    exact h _ s ⟨0, _, t, .one a, rfl⟩
  · intro h G s ⟨n, k, t, p, g⟩
    have all : ∃ u m, T.Path s u ∧ T.after m u = t := by
      clear g
      induction p with
      | stay => exact ⟨s, 0, .stop s, rfl⟩
      | @act _ _ b c _ a ih =>
        obtain ⟨u, m, p, e⟩ := ih
        obtain ⟨v, i, q, e'⟩ := (calm_iff T _ _).1 (h b c a)
        obtain ⟨w, j, q', e''⟩ := path_later q m u e.symm
        refine ⟨w, j + i, p.trans q', ?_⟩
        rw [after_add, e'']
        exact e'
      | tick _ ih =>
        obtain ⟨u, m, p, e⟩ := ih
        exact ⟨u, m + 1, p, by rw [after_succ, e]⟩
    obtain ⟨u, m, p, e⟩ := all
    exact (calm_iff T G s).2 ⟨u, m, p, by rw [e]; exact g⟩

/-- **A clock that only runs around hurries nobody.** If no two states have the same next tick, as
for a pendulum or a wheel without friction, then every act that is possible now comes again. -/
theorem around_no_hurry (T : Timed P) [Listed T.State]
    (apart : ∀ a b, T.tick a = T.tick b → a = b) : ∀ G s, T.Quick G s → T.Calm G s := by
  have apart' : ∀ n a b, T.after n a = T.after n b → a = b := by
    intro n
    induction n with
    | zero => exact fun _ _ e => e
    | succ n ih => exact fun a b e => apart _ _ (ih _ _ e)
  refine (no_hurry_iff T).2 fun s t a => ?_
  obtain ⟨i, p, pos, _, h⟩ := runs_around T s
  have back : ∀ m, T.after (m * p) s = s := by
    intro m
    apply apart' i
    rw [← after_add, ← h i (Nat.le_refl _) m, Nat.add_comm]
  have again : T.Again s t := fun N => ⟨N * p, by
    have := Nat.mul_le_mul_left N (show 1 ≤ p from pos)
    omega, by rw [back]; exact a⟩
  exact (calm_iff T _ s).2 ⟨t, 0, .go again (.stop t), rfl⟩

end slow

end SelfMovers
