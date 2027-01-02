-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A
open Motion
namespace WirePuzzles
variable {P : Type} {n : Nat}

/-! ### Plain rings have no loop -/

/-- The first place where a row of bits differs from its start. -/
theorem first_change (b : Nat → Bool) (i : Nat) : ∀ d, b (i + d) ≠ b i →
    ∃ k, i ≤ k ∧ k < i + d ∧ (∀ m, i ≤ m → m ≤ k → b m = b i) ∧ b (k + 1) ≠ b i
  | 0, h => absurd rfl h
  | d + 1, h => by
    by_cases same : b (i + d) = b i
    · by_cases all : ∀ m, i ≤ m → m ≤ i + d → b m = b i
      · exact ⟨i + d, by omega, by omega, all, h⟩
      · have ⟨m, hm⟩ := Classical.not_forall.1 all
        have ⟨_, hm⟩ := Classical.not_imp.1 hm
        have ⟨_, hm⟩ := Classical.not_imp.1 hm
        have lt : m ≠ i + d := fun e => hm (e ▸ same)
        obtain ⟨k, p, q, r, s⟩ := first_change b i (m - i) (by rwa [show i + (m - i) = m by omega])
        exact ⟨k, p, by omega, r, s⟩
    · obtain ⟨k, p, q, r, s⟩ := first_change b i d same
      exact ⟨k, p, by omega, r, s⟩
  termination_by d => d
  decreasing_by all_goals omega

theorem plain_last {round : Nat → Nat → Bool} {s t : Bar (n + 1)}
    (h : (rings (n + 1) (plain round)).move s t) (ne : top t ≠ top s) :
    cut s = read n (round n) ∧ cut t = read n (round n) := by
  rcases move_iff.1 h with ⟨e, _⟩ | ⟨e, _, w, mem, h⟩
  · exact absurd e.symm ne
  · have : w = round n := List.mem_singleton.1 mem
    subst this
    exact ⟨h, e ▸ h⟩

theorem plain_rest {ways} {s t : Bar (n + 1)}
    (h : (rings (n + 1) ways).move s t) (e : top t = top s) :
    (rings n ways).move (cut s) (cut t) := by
  rcases move_iff.1 h with ⟨_, h⟩ | ⟨_, b, _⟩
  · exact h
  · rw [e] at b; cases h : top s <;> rw [h] at b <;> exact absurd b (by decide)

/-- **No loop.** With plain rings a walk that never turns straight back does not come home. -/
theorem no_loop (round : Nat → Nat → Bool) : ∀ (n : Nat) (f : Nat → Bar n) (i j : Nat), i < j →
    (∀ k, i ≤ k → k < j → (rings n (plain round)).move (f k) (f (k + 1))) →
    (∀ k, i ≤ k → k + 2 ≤ j → f (k + 2) ≠ f k) → f i ≠ f j
  | 0, f, i, _, lt, go, _, _ => (rings 0 (plain round)).changes (f i) (by
      have := go i (Nat.le_refl _) lt
      rwa [bar_zero (f (i + 1)) (f i)] at this)
  | n + 1, f, i, j, lt, go, on, e => by
    by_cases all : ∀ m, i ≤ m → m ≤ j → top (f m) = top (f i)
    · refine no_loop round n (fun k => cut (f k)) i j lt ?_ ?_ (congrArg cut e)
      · intro k a b
        exact plain_rest (go k a b) ((all _ (by omega) (by omega)).trans
          (all k a (by omega)).symm)
      · intro k a b same
        exact on k a b (same_bar same ((all _ (by omega) b).trans (all k a (by omega)).symm))
    · have ⟨m, hm⟩ := Classical.not_forall.1 all
      have ⟨_, hm⟩ := Classical.not_imp.1 hm
      have ⟨_, hm⟩ := Classical.not_imp.1 hm
      obtain ⟨k, p, q, r, s⟩ := first_change (fun k => top (f k)) i (m - i)
        (by simpa only [show i + (m - i) = m by omega] using hm)
      have s : top (f (k + 1)) ≠ top (f i) := s
      have r : ∀ m, i ≤ m → m ≤ k → top (f m) = top (f i) := r
      have kj : k + 1 < j := by
        rcases Nat.lt_or_ge (k + 1) j with h | h
        · exact h
        · have : k + 1 = j := by omega
          rw [this, ← e] at s; exact absurd rfl s
      obtain ⟨l, p', q', r', s'⟩ := first_change (fun k => top (f k)) (k + 1) (j - (k + 1))
        (by simp only [show k + 1 + (j - (k + 1)) = j by omega]; rw [← e]; exact s.symm)
      have s' : top (f (l + 1)) ≠ top (f (k + 1)) := s'
      have r' : ∀ m, k + 1 ≤ m → m ≤ l → top (f m) = top (f (k + 1)) := r'
      have first := plain_last (go k p (by omega)) (by rw [r k p (Nat.le_refl _)]; exact s)
      have second := plain_last (go l (by omega) (by omega))
        (by rw [r' l p' (Nat.le_refl _)]; exact s')
      rcases Nat.lt_or_ge (k + 1) l with h | h
      · refine no_loop round n (fun k => cut (f k)) (k + 1) l h ?_ ?_
          (first.2.trans second.1.symm)
        · intro x a b
          exact plain_rest (go x (by omega) (by omega)) ((r' _ (by omega) (by omega)).trans
            (r' x a (by omega)).symm)
        · intro x a b same
          exact on x (by omega) (by omega)
            (same_bar same ((r' _ (by omega) b).trans (r' x a (by omega)).symm))
      · have : l = k + 1 := by omega
        subst this
        refine on k p (by omega) (same_bar (second.2.trans first.1.symm) ?_)
        have a := r k p (Nat.le_refl _)
        show top (f (k + 1 + 1)) = _
        rw [a]
        cases x : top (f (k + 1 + 1)) <;> cases y : top (f (k + 1)) <;> cases z : top (f i) <;>
          simp_all

/-! ### One direct way -/

/-- A walk of `k` moves from `p` to `q` that never turns straight back. Only the first `k + 1`
values of `f` matter. -/
structure Direct (Z : Puzzle P) (p q : P) (k : Nat) (f : Nat → P) : Prop where
  first : f 0 = p
  last : f k = q
  go : ∀ i, i < k → Z.move (f i) (f (i + 1))
  on : ∀ i, i + 2 ≤ k → f (i + 2) ≠ f i

theorem Direct.route {Z : Puzzle P} {p q : P} {k : Nat} {f : Nat → P} (h : Direct Z p q k f) :
    Z.Route p k q := by
  have : ∀ i, i ≤ k → Z.Route p i (f i) := by
    intro i
    induction i with
    | zero => intro _; rw [h.first]; exact .stay
    | succ i ih => intro le; exact .move (ih (by omega)) (h.go i le)
  exact h.last ▸ this k (Nat.le_refl k)

/-- `k` is the least number of moves from `p` to `q`. -/
def Fewest (Z : Puzzle P) (p q : P) (k : Nat) : Prop := Z.Route p k q ∧ ∀ m, Z.Route p m q → k ≤ m

theorem Route.walk {Z : Puzzle P} {p q : P} {k : Nat} (r : Z.Route p k q) :
    ∃ f : Nat → P, f 0 = p ∧ f k = q ∧ ∀ i, i < k → Z.move (f i) (f (i + 1)) := by
  induction r with
  | stay => exact ⟨fun _ => p, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | @move k q r _ m ih =>
    obtain ⟨f, a, b, c⟩ := ih
    refine ⟨fun i => if i ≤ k then f i else r, by simp [a], if_neg (by omega), ?_⟩
    intro i lt
    by_cases h : i = k
    · simp only [h, if_pos (Nat.le_refl k), if_neg (show ¬ k + 1 ≤ k by omega), b]; exact m
    · simp only [if_pos (show i ≤ k by omega), if_pos (show i + 1 ≤ k by omega)]
      exact c i (by omega)

theorem walk_route {Z : Puzzle P} {f : Nat → P} {i : Nat} : ∀ {d},
    (∀ k, i ≤ k → k < i + d → Z.move (f k) (f (k + 1))) → Z.Route (f i) d (f (i + d))
  | 0, _ => .stay
  | d + 1, h => .move (walk_route fun k a b => h k a (by omega)) (h (i + d) (by omega) (by omega))

theorem Route.trans {Z : Puzzle P} {p q r : P} {k m : Nat} (a : Z.Route p k q)
    (b : Z.Route q m r) : Z.Route p (k + m) r := by
  induction b with
  | stay => exact a
  | move _ h ih => exact .move ih h

/-- A shortest solution never turns straight back. -/
theorem Fewest.direct {Z : Puzzle P} {p q : P} {k : Nat} (h : Fewest Z p q k) :
    ∃ f, Direct Z p q k f := by
  obtain ⟨f, a, b, c⟩ := Route.walk h.1
  refine ⟨f, a, b, c, fun i le e => ?_⟩
  have one : Z.Route (f 0) i (f (0 + i)) := walk_route fun j _ lt => c j (by omega)
  have two : Z.Route (f (i + 2)) (k - (i + 2)) (f (i + 2 + (k - (i + 2)))) :=
    walk_route fun j _ lt => c j (by omega)
  rw [show i + 2 + (k - (i + 2)) = k by omega, e, b] at two
  rw [Nat.zero_add, a] at one
  have := h.2 _ (Route.trans one two)
  omega

/-- Two direct ways between the same settings are the same. -/
theorem direct_unique {round : Nat → Nat → Bool} {s t : Bar n} {k m : Nat} {f g : Nat → Bar n}
    (a : Direct (rings n (plain round)) s t k f) (b : Direct (rings n (plain round)) s t m g) :
    k = m ∧ ∀ i, i ≤ k → f i = g i := by
  induction k generalizing t m with
  | zero =>
    have e : s = t := a.first.symm.trans a.last
    have : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact h
      · exact absurd (b.first.trans (e.trans b.last.symm))
          (no_loop round n g 0 m h (fun k _ lt => b.go k lt) fun k _ le => b.on k le)
    subst this
    refine ⟨rfl, fun i le => ?_⟩
    rw [Nat.le_zero.1 le, a.first, b.first]
  | succ k ih =>
    have pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        exact absurd (a.first.trans ((b.first.symm.trans b.last).trans a.last.symm))
          (no_loop round n f 0 (k + 1) (by omega) (fun k _ lt => a.go k lt) fun k _ le => a.on k le)
      · exact h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases e : f k = g m
    · have ⟨x, y⟩ := ih (t := f k) (m := m)
        ⟨a.first, rfl, fun i lt => a.go i (by omega), fun i le => a.on i (by omega)⟩
        ⟨b.first, e.symm, fun i lt => b.go i (by omega), fun i le => b.on i (by omega)⟩
      subst x
      refine ⟨rfl, fun i le => ?_⟩
      by_cases h : i = k + 1
      · rw [h, a.last, b.last]
      · exact y i (by omega)
    · exfalso
      let h : Nat → Bar n := fun i => if i ≤ k + 1 then f i else g (k + 1 + (m + 1) - i)
      have low : ∀ i, i ≤ k + 1 → h i = f i := fun i le => if_pos le
      have high : ∀ i, k + 1 ≤ i → i ≤ k + 1 + (m + 1) → h i = g (k + 1 + (m + 1) - i) := by
        intro i le _
        by_cases x : i = k + 1
        · rw [x, low _ (Nat.le_refl _), a.last, show k + 1 + (m + 1) - (k + 1) = m + 1 by omega,
            b.last]
        · exact if_neg (by omega)
      refine no_loop round n h 0 (k + 1 + (m + 1)) (by omega) ?_ ?_ ?_
      · intro i _ lt
        by_cases x : i < k + 1
        · rw [low i (by omega), low (i + 1) (by omega)]; exact a.go i x
        · rw [high i (by omega) (by omega), high (i + 1) (by omega) (by omega)]
          have := b.go (k + 1 + (m + 1) - (i + 1)) (by omega)
          rw [show k + 1 + (m + 1) - (i + 1) + 1 = k + 1 + (m + 1) - i by omega] at this
          exact rings_fair this
      · intro i _ le
        by_cases x : i + 2 ≤ k + 1
        · rw [low i (by omega), low (i + 2) x]; exact a.on i x
        · by_cases y : i = k
          · subst y
            rw [low i (by omega), high (i + 2) (by omega) (by omega),
              show i + 1 + (m + 1) - (i + 2) = m by omega]
            exact fun z => e z.symm
          · rw [high i (by omega) (by omega), high (i + 2) (by omega) (by omega)]
            have := b.on (k + 1 + (m + 1) - (i + 2)) (by omega)
            rw [show k + 1 + (m + 1) - (i + 2) + 2 = k + 1 + (m + 1) - i by omega] at this
            exact this.symm
      · rw [low 0 (by omega), high _ (by omega) (Nat.le_refl _), Nat.sub_self, a.first, b.first]

/-! ### Exact lengths -/

/-- The number of moves from `s` to `t`. If the last ring has to move, the others must first show
its pattern and then go where they belong. -/
def far (round : Nat → Nat → Bool) : (n : Nat) → Bar n → Bar n → Nat
  | 0, _, _ => 0
  | n + 1, s, t =>
    if top s = top t then far round n (cut s) (cut t)
    else far round n (cut s) (read n (round n)) + 1 + far round n (read n (round n)) (cut t)

theorem far_self (round) : ∀ (n : Nat) (s : Bar n), far round n s s = 0
  | 0, _ => rfl
  | n + 1, s => by simp [far, far_self round n]

theorem far_comm (round) : ∀ (n : Nat) (s t : Bar n), far round n s t = far round n t s
  | 0, _, _ => rfl
  | n + 1, s, t => by
    simp only [far]
    by_cases h : top s = top t
    · rw [if_pos h, if_pos h.symm, far_comm round n (cut s)]
    · rw [if_neg h, if_neg fun e => h e.symm, far_comm round n (cut s),
        far_comm round n _ (cut t)]; omega

/-- One move changes the distance by at most one. -/
theorem far_step (round) : ∀ (n : Nat) {s s' : Bar n} (t : Bar n),
    (rings n (plain round)).move s s' → far round n s' t ≤ far round n s t + 1
  | 0, _, _, _, _ => by simp [far]
  | n + 1, s, s', t, h => by
    by_cases e : top s' = top s
    · have h' := plain_rest h e
      have one := far_step round n (cut t) h'
      have two := far_step round n (read n (round n)) h'
      simp only [far, e]
      split <;> omega
    · obtain ⟨a, b⟩ := plain_last h e
      simp only [far, a, b, far_self]
      by_cases x : top s = top t
      · rw [if_neg (fun y => e (y.trans x.symm)), if_pos x]; omega
      · rw [if_neg x]; split <;> omega

theorem lift_route {ways} {u v : Bar n} {k : Nat} (b : Bool) (r : (rings n ways).Route u k v) :
    (rings (n + 1) ways).Route (put u b) k (put v b) := by
  induction r with
  | stay => exact .stay
  | move _ h ih => exact .move ih (move_iff.2 (.inl ⟨by simp, by simpa using h⟩))

theorem far_route (round) : ∀ (n : Nat) (s t : Bar n),
    (rings n (plain round)).Route s (far round n s t) t
  | 0, s, t => by rw [bar_zero s t]; exact .stay
  | n + 1, s, t => by
    have e := lift_route (top s) (far_route round n (cut s) (cut t))
    have a := lift_route (top s) (far_route round n (cut s) (read n (round n)))
    have b := lift_route (top t) (far_route round n (read n (round n)) (cut t))
    simp only [far]
    rw [put_cut] at e a
    rw [put_cut] at b
    split
    · next h => rwa [h, put_cut] at e
    · next h =>
      refine Route.trans (.move a (move_iff.2 (.inr ⟨?_, ?_, round n, ?_, ?_⟩))) b
      · simp
      · simp only [top_put]
        cases x : top s <;> cases y : top t <;> simp_all
      · exact List.mem_singleton.2 rfl
      · simp

/-- **The exact number of moves.** -/
theorem far_exact (round : Nat → Nat → Bool) (n : Nat) (s t : Bar n) :
    Fewest (rings n (plain round)) s t (far round n s t) := by
  refine ⟨far_route round n s t, fun m r => ?_⟩
  have : ∀ {m u}, (rings n (plain round)).Route s m u → far round n s u ≤ m := by
    intro m u r
    induction r with
    | stay => rw [far_self]; exact Nat.le_refl _
    | @move _ q v _ h ih =>
      have := far_step round n s h
      have a := far_comm round n s q
      have b := far_comm round n s v
      omega
  exact this r

/-- **Exactly one direct way.** However closed rings go round each other's posts on one bar, there
is exactly one way from a setting to another one that never turns straight back. -/
theorem one_direct_way (round : Nat → Nat → Bool) (s t : Bar n) :
    ∃ f, Direct (rings n (plain round)) s t (far round n s t) f ∧
      ∀ m g, Direct (rings n (plain round)) s t m g →
        m = far round n s t ∧ ∀ i, i ≤ m → g i = f i := by
  obtain ⟨f, h⟩ := (far_exact round n s t).direct
  exact ⟨f, h, fun m g h' => direct_unique h' h⟩
end WirePuzzles
