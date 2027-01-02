-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Closed rings on one bar play exactly the trees.

Prepend `Motion.lean`. Lean 4.12.0, no other library.

The Chinese rings are a row of closed rings on one long bar. Each ring hangs on a post, and it goes
round the post of the ring before it. A ring can pass the bar only if that one is on the bar and all
still earlier rings are off. Here the rings may go round any earlier posts. The law is the same:
ring `i` can go on or off exactly when the earlier rings on the bar are those whose posts it goes
round (`plain`). The player sees some reading `look` of the rings, so rings may also be hidden.

* `rings_iff_tree`. A finite puzzle is played by such rings exactly when it is a tree: all moves can
  be taken back, all positions are joined and there is no loop. `tree_rings`: a tree with `n + 1`
  positions needs at most `n` rings, each around at most one post. There the player reads only the
  last ring on the bar. With all rings in view `n` rings have `2^n` positions.
* `one_direct_way`. Between two settings there is exactly one way without turning straight back.
  `far_exact` gives its length.
* `longest_iff`. Exactly which threadings of `n` rings have two settings `2^n - 1` moves apart. The
  Chinese rings are one of them (`chinese_longest`).
* `branch_price`. In a branching set of rings, a ring at the end of a chain of `d` links gets onto
  the empty bar alone in exactly `2^d - 1` moves.
* `ways_iff_joined`. If a ring may pass at several patterns, exactly the finite puzzles without
  one-way moves and with all positions joined are played.
* `wire_small`, `wire_fair`. Finitely many states, and every move can be taken back. So rigid rings
  add no new puzzle to loose sliding blocks.

What was known. The states of the Chinese rings form a path that follows the Gray code, with `2^n`
settings. See https://arxiv.org/abs/math/0007134 and https://edoc.ub.uni-muenchen.de/21207/ for
this and for the version with a string. Cull, Merrill and Van describe a family of related puzzles
in "A tale of two puzzles: Towers of Hanoi and Spin-Out" (2013). Rings around two posts are in
US patent 4221386.

Not covered. The law of a ring is taken as the model. It is not derived from the shape of the wire,
and for rings around other posts than the one before it is an assumption.
Strings, thickness, force, and rings that pass the bar in several at once are left out.
-/

namespace WirePuzzles

open Motion

variable {P : Type} {n : Nat}

/-- Which rings are on the bar. -/
abbrev Bar (n : Nat) := Fin n → Bool

/-- Ring `i` goes on the bar or comes off it. -/
def turn (s : Bar n) (i : Fin n) : Bar n := fun j => if j = i then !s j else s j

/-- The rings before ring `i` show one of its patterns. -/
def Free (ways : Nat → List (Nat → Bool)) (s : Bar n) (i : Fin n) : Prop :=
  ∃ w, w ∈ ways i.1 ∧ ∀ j : Fin n, j.1 < i.1 → s j = w j.1

theorem turn_ne (s : Bar n) (i : Fin n) : turn s i ≠ s := by
  intro e
  have := congrFun e i
  simp only [turn, if_true] at this
  cases h : s i <;> rw [h] at this <;> exact absurd this (by decide)

/-- The puzzle whose positions are all settings of `n` rings. A move takes one ring on or off. -/
def rings (n : Nat) (ways : Nat → List (Nat → Bool)) : Puzzle (Bar n) where
  move s t := ∃ i, Free ways s i ∧ t = turn s i
  changes s := fun ⟨i, _, e⟩ => turn_ne s i e.symm

/-- The rings as a mechanism. The player sees `look`. -/
def wire (n : Nat) (ways : Nat → List (Nat → Bool)) (look : Bar n → P) : Mech P :=
  ⟨Bar n, (rings n ways).move, look⟩

/-- Plain rings. `round i j` says that ring `i` goes round the post of ring `j`. Then ring `i`
passes the bar exactly when the earlier rings on the bar are those whose posts it goes round. -/
def plain (round : Nat → Nat → Bool) : Nat → List (Nat → Bool) := fun i => [round i]

theorem turn_turn (s : Bar n) (i : Fin n) : turn (turn s i) i = s := by
  funext j
  by_cases h : j = i <;> simp [turn, h]

theorem rings_fair {ways} {s t : Bar n} : (rings n ways).move s t → (rings n ways).move t s := by
  intro ⟨i, ⟨w, mem, h⟩, e⟩
  subst e
  refine ⟨i, ⟨w, mem, fun j lt => ?_⟩, (turn_turn s i).symm⟩
  have ne : j ≠ i := fun e => by rw [e] at lt; exact Nat.lt_irrefl _ lt
  simp only [turn, if_neg ne]
  exact h j lt

theorem wire_fair (n : Nat) (ways) (look : Bar n → P) : (wire n ways look).Fair :=
  fun _ _ h => rings_fair h

/-! ### One ring more -/

def cut (s : Bar (n + 1)) : Bar n := fun i => s i.castSucc
def put (s : Bar n) (b : Bool) : Bar (n + 1) := fun i => if h : i.1 < n then s ⟨i.1, h⟩ else b
/-- The last ring. -/
def top (s : Bar (n + 1)) : Bool := s (Fin.last n)

@[simp] theorem cut_put (s : Bar n) (b : Bool) : cut (put s b) = s := by
  funext i; simp [cut, put]
@[simp] theorem top_put (s : Bar n) (b : Bool) : top (put s b) = b := by
  simp [top, put]
theorem put_cut (s : Bar (n + 1)) : put (cut s) (top s) = s := by
  funext i
  by_cases h : i.1 < n
  · simp [put, cut, h, Fin.castSucc, Fin.castAdd, Fin.castLE]
  · have : i = Fin.last n := Fin.ext (by simp; omega)
    subst this; simp [put, top]

theorem same_bar {s t : Bar (n + 1)} (a : cut s = cut t) (b : top s = top t) : s = t := by
  rw [← put_cut s, ← put_cut t, a, b]

/-- The first `n` values of a pattern. -/
def read (n : Nat) (w : Nat → Bool) : Bar n := fun i => w i.1

/-- **A move of `n + 1` rings** is a move of the first `n`, or the last ring moves while the
others show one of its patterns. -/
theorem move_iff {ways} {s t : Bar (n + 1)} : (rings (n + 1) ways).move s t ↔
    (top s = top t ∧ (rings n ways).move (cut s) (cut t)) ∨
      (cut s = cut t ∧ top t = !top s ∧ ∃ w, w ∈ ways n ∧ cut s = read n w) := by
  constructor
  · intro ⟨i, ⟨w, mem, h⟩, e⟩
    subst e
    by_cases lt : i.1 < n
    · left
      have ne : Fin.last n ≠ i := fun e => by rw [← e] at lt; simp at lt
      refine ⟨by simp [top, turn, ne], ⟨i.1, lt⟩, ⟨w, mem, fun j lt' => h j.castSucc lt'⟩, ?_⟩
      funext j
      simp only [cut, turn, Fin.ext_iff, Fin.coe_castSucc]
    · right
      have e : i = Fin.last n := Fin.ext (by simp; omega)
      subst e
      refine ⟨?_, by simp [top, turn], w, mem, ?_⟩
      · funext j
        have : j.castSucc ≠ Fin.last n := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        simp [cut, turn, this]
      · funext j
        exact h j.castSucc (by simp)
  · rintro (⟨a, i, ⟨w, mem, h⟩, e⟩ | ⟨a, b, w, mem, h⟩)
    · refine ⟨i.castSucc, ⟨w, mem, fun j lt => ?_⟩, same_bar ?_ ?_⟩
      · have lt' : j.1 < i.1 := lt
        exact h ⟨j.1, by omega⟩ lt'
      · rw [e]; funext j
        simp only [cut, turn, Fin.ext_iff, Fin.coe_castSucc]
      · have : Fin.last n ≠ i.castSucc := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        rw [← a]; simp [top, turn, this]
    · refine ⟨Fin.last n, ⟨w, mem, fun j lt => ?_⟩, same_bar ?_ ?_⟩
      · exact congrFun h ⟨j.1, lt⟩
      · rw [← a]; funext j
        have : j.castSucc ≠ Fin.last n := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        simp [cut, turn, this]
      · rw [b]; simp [top, turn]

theorem bar_zero (s t : Bar 0) : s = t := funext fun i => i.elim0

/-- All settings of `n` rings. -/
def bars : (n : Nat) → List (Bar n)
  | 0 => [fun i => i.elim0]
  | n + 1 => (bars n).map (put · false) ++ (bars n).map (put · true)

theorem bars_complete : (n : Nat) → ∀ s : Bar n, s ∈ bars n
  | 0, s => by rw [bar_zero s]; exact List.mem_singleton.2 rfl
  | n + 1, s => by
    have h := bars_complete n (cut s)
    rw [← put_cut s]
    cases top s
    · exact List.mem_append_left _ (List.mem_map_of_mem _ h)
    · exact List.mem_append_right _ (List.mem_map_of_mem _ h)

theorem bars_length : (n : Nat) → (bars n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [bars, bars_length n, Nat.pow_succ]; omega

instance : Listed (Bar n) := ⟨bars n, bars_complete n⟩

/-- **Rings add nothing that loose blocks can't do.** They play like a finite mechanism, and every
move can be taken back. -/
theorem wire_small (n : Nat) (ways) (look : Bar n → P) : (wire n ways look).Small :=
  ⟨wire n ways look, ⟨inferInstanceAs (Listed (Bar n))⟩, Alike.refl _⟩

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

/-! ### The longest rings -/

/-- No two settings of `n` rings are more than `2^n - 1` moves apart. -/
theorem far_lt (round) : ∀ (n : Nat) (s t : Bar n), far round n s t + 1 ≤ 2 ^ n
  | 0, _, _ => by simp [far]
  | n + 1, s, t => by
    have a := far_lt round n (cut s) (cut t)
    have b := far_lt round n (cut s) (read n (round n))
    have c := far_lt round n (read n (round n)) (cut t)
    simp only [far, Nat.pow_succ]
    split <;> omega

/-- Ring `k + 2` goes round the same posts as ring `k + 1`, except that it treats the post of ring
`k` the other way. Its own neighbor `k + 1` is free to choose. -/
def Swap (round : Nat → Nat → Bool) (k : Nat) : Prop :=
  (∀ j, j < k → round (k + 2) j = round (k + 1) j) ∧ round (k + 2) k = !round (k + 1) k

/-- The pattern of ring `n` with its last value turned round. -/
def far_end (round : Nat → Nat → Bool) : (n : Nat) → Bar n
  | 0 => fun i => i.elim0
  | n + 1 => put (read n (round (n + 1))) (!round (n + 1) n)

theorem cut_read (w : Nat → Bool) : cut (read (n + 1) w) = read n w := rfl
theorem top_read (w : Nat → Bool) : top (read (n + 1) w) = w n := rfl

theorem far_end_cut {round} (h : ∀ k, k + 2 ≤ n + 1 → Swap round k) :
    read n (round (n + 1)) = far_end round n := by
  cases n with
  | zero => exact bar_zero _ _
  | succ k =>
    obtain ⟨a, b⟩ := h k (Nat.le_refl _)
    refine same_bar ?_ ?_
    · rw [cut_read, far_end, cut_put]
      exact funext fun j => a j.1 j.2
    · rw [top_read, far_end, top_put]; exact b

theorem bool_ne {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

theorem far_full (round) : ∀ (n : Nat) (s : Bar n), far round n s (read n (round n)) + 1 = 2 ^ n ↔
    (∀ k, k + 2 ≤ n → Swap round k) ∧ s = far_end round n
  | 0, s => ⟨fun _ => ⟨fun k h => by omega, bar_zero _ _⟩, fun _ => rfl⟩
  | n + 1, s => by
    have a := far_lt round n (cut s) (read n (round (n + 1)))
    have b := far_lt round n (cut s) (read n (round n))
    have c := far_lt round n (read n (round (n + 1))) (read n (round n))
    have sym := far_comm round n (read n (round n)) (read n (round (n + 1)))
    have pos : 0 < 2 ^ n := Nat.pos_pow_of_pos n (by decide)
    have left := far_full round n (cut s)
    have right := far_full round n (read n (round (n + 1)))
    constructor
    · intro h
      simp only [far, cut_read, top_read, Nat.pow_succ] at h
      split at h
      · omega
      · next ne =>
        obtain ⟨p, q⟩ := left.1 (by omega)
        obtain ⟨_, r⟩ := right.1 (by omega)
        refine ⟨fun k le => ?_, same_bar ?_ ?_⟩
        · rcases Nat.lt_or_ge (k + 1) n with lt | ge
          · exact p k (by omega)
          · have e : n = k + 1 := by omega
            subst e
            refine ⟨fun j lt => ?_, ?_⟩
            · have := congrFun (congrArg cut r) ⟨j, lt⟩
              rw [cut_read, far_end, cut_put] at this
              exact this
            · have := congrArg top r
              rwa [top_read, far_end, top_put] at this
        · rw [q, far_end, cut_put, r]
        · rw [far_end, top_put]; exact bool_ne ne
    · rintro ⟨h, rfl⟩
      have e := far_end_cut h
      have p : ∀ k, k + 2 ≤ n → Swap round k := fun k le => h k (by omega)
      have r := right.2 ⟨p, e⟩
      have ne : top (far_end round (n + 1)) ≠ top (read (n + 1) (round (n + 1))) := by
        rw [far_end, top_put, top_read]; cases round (n + 1) n <;> decide
      simp only [far, if_neg ne, Nat.pow_succ]
      rw [far_end, cut_put, cut_read]
      omega

/-- **Which rings are as long as possible.** Among `n + 1` plain rings there are two settings
`2^(n+1) - 1` moves apart, so that every setting lies on the way, exactly when each ring from the
third on goes round the same posts as the ring before it, except that it treats the post two
places back the other way. -/
theorem longest_iff (round : Nat → Nat → Bool) (n : Nat) :
    (∃ s t, Fewest (rings (n + 1) (plain round)) s t (2 ^ (n + 1) - 1)) ↔
      ∀ k, k + 2 ≤ n → Swap round k := by
  have pos : 0 < 2 ^ n := Nat.pos_pow_of_pos n (by decide)
  constructor
  · intro ⟨s, t, _, b⟩
    have h := b _ (far_route round _ s t)
    have x := far_lt round n (cut s) (cut t)
    have y := far_lt round n (cut s) (read n (round n))
    have z := far_lt round n (read n (round n)) (cut t)
    simp only [far] at h
    split at h
    · omega
    · exact ((far_full round n (cut s)).1 (by omega)).1
  · intro h
    have f := (far_full round n _).2 ⟨h, rfl⟩
    refine ⟨put (far_end round n) false, put (far_end round n) true, ?_⟩
    have := far_exact round (n + 1) (put (far_end round n) false) (put (far_end round n) true)
    have g := far_comm round n (read n (round n)) (far_end round n)
    have e : far round (n + 1) (put (far_end round n) false) (put (far_end round n) true) =
        2 ^ (n + 1) - 1 := by
      simp only [far, top_put, cut_put]
      rw [if_neg (by decide)]
      omega
    rwa [e] at this

/-- The Chinese rings. Ring `i` goes round the post of the ring before it. -/
def chinese (i j : Nat) : Bool := decide (j + 1 = i)

/-- The Chinese rings are as long as possible. -/
theorem chinese_longest (n : Nat) :
    ∃ s t, Fewest (rings (n + 1) (plain chinese)) s t (2 ^ (n + 1) - 1) := by
  refine (longest_iff chinese n).2 fun k _ => ⟨fun j lt => ?_, ?_⟩
  · simp only [chinese]; rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · simp [chinese]

/-! ### Rings that branch -/

/-- Ring `i` goes round one post, that of ring `up i - 1`, or round none when `up i = 0`. -/
def branch (up : Nat → Nat) (i j : Nat) : Bool := decide (j + 1 = up i)

/-- Only ring `p - 1` is on the bar. For `p = 0` the bar is empty. -/
def only (n p : Nat) : Bar n := fun i => decide (i.1 + 1 = p)

/-- **The price of a deep ring.** If the chain of posts below a ring has `deep` links, getting it
onto the empty bar with nothing else takes exactly `2^deep - 1` moves. -/
theorem branch_price (up deep : Nat → Nat) (lower : ∀ i, up i ≤ i) (zero : deep 0 = 0)
    (next : ∀ i, deep (i + 1) = deep (up i) + 1) (n p : Nat) (le : p ≤ n) :
    Fewest (rings n (plain (branch up))) (only n 0) (only n p) (2 ^ deep p - 1) := by
  have main : ∀ n p, p ≤ n → far (branch up) n (only n 0) (only n p) + 1 = 2 ^ deep p := by
    intro n
    induction n with
    | zero => intro p le; rw [Nat.le_zero.1 le, zero]; rfl
    | succ n ih =>
      intro p le
      have cuts : ∀ q, cut (only (n + 1) q) = only n q := fun q => rfl
      have tops : ∀ q, top (only (n + 1) q) = decide (n + 1 = q) := fun q => rfl
      simp only [far, cuts, tops]
      by_cases e : p = n + 1
      · subst e
        have r : read n (branch up n) = only n (up n) := rfl
        have a : only n (n + 1) = only n 0 := funext fun i => by
          have := i.2
          simp only [only]; rw [decide_eq_false (by omega), decide_eq_false (by omega)]
        have h := ih (up n) (lower n)
        have c := far_comm (branch up) n (only n (up n)) (only n 0)
        rw [if_neg (by simp), r, a, next, Nat.pow_succ]
        omega
      · rw [if_pos (by rw [decide_eq_false (by omega), decide_eq_false (by omega)])]
        exact ih p (by omega)
  have h := main n p le
  have := far_exact (branch up) n (only n 0) (only n p)
  rwa [show far (branch up) n (only n 0) (only n p) = 2 ^ deep p - 1 by omega] at this

/-! ### No visible loop -/

/-- What is seen along the row `f` up to `m` never turns straight back: if the look leaves `a` for
`b` and later leaves `b`, it does not go to `a`. -/
def Onward {S : Type} (look : S → P) (m : Nat) (f : Nat → S) : Prop :=
  ∀ i j, i + 1 < j → j ≤ m → (∀ k, i < k → k < j → look (f k) = look (f (i + 1))) →
    look (f i) = look (f j) → look (f (i + 1)) = look (f i)

/-- A closed walk of plain rings that never visibly turns back shows nothing but its start. -/
theorem no_visible_loop (round : Nat → Nat → Bool) (look : Bar n → P) :
    ∀ (m : Nat) (f : Nat → Bar n), (∀ i, i < m → (rings n (plain round)).move (f i) (f (i + 1))) →
      f 0 = f m → Onward look m f → ∀ k, k ≤ m → look (f k) = look (f 0)
  | 0, f, _, _, _ => fun k le => by rw [Nat.le_zero.1 le]
  | m + 1, f, go, e, on => by
    by_cases turn : ∃ p, p + 2 ≤ m + 1 ∧ f (p + 2) = f p
    · obtain ⟨p, le, back⟩ := turn
      have mid : look (f (p + 1)) = look (f p) := on p (p + 2) (by omega) le
        (fun k a b => by rw [show k = p + 1 by omega]) (by rw [back])
      let g : Nat → Bar n := fun i => if i < p then f i else f (i + 2)
      have low : ∀ i, i ≤ p → g i = f i := by
        intro i le
        by_cases h : i < p
        · exact if_pos h
        · have : i = p := by omega
          subst this; exact (if_neg h).trans back
      have high : ∀ i, p ≤ i → g i = f (i + 2) := fun i le => if_neg (by omega)
      have ih := no_visible_loop round look (m - 1) g ?_ ?_ ?_
      · intro k kle
        have start : g 0 = f 0 := low 0 (by omega)
        rw [← start]
        by_cases a : k ≤ p
        · rw [← low k a]; exact ih k (by omega)
        · by_cases b : k = p + 1
          · rw [b, mid, ← low p (Nat.le_refl _)]; exact ih p (by omega)
          · have := ih (k - 2) (by omega)
            rwa [high (k - 2) (by omega), show k - 2 + 2 = k by omega] at this
      · intro i lt
        by_cases a : i < p
        · rw [low i (by omega), low (i + 1) a]; exact go i (by omega)
        · rw [high i (by omega), high (i + 1) (by omega)]; exact go (i + 2) (by omega)
      · rw [low 0 (by omega), high (m - 1) (by omega), show m - 1 + 2 = m + 1 by omega]; exact e
      · intro i j ij jm same ends
        by_cases a : j ≤ p
        · rw [low i (by omega), low (i + 1) (by omega)]
          refine on i j ij (by omega) (fun k x y => ?_) (by rwa [low i (by omega), low j a] at ends)
          have := same k x y
          rwa [low k (by omega), low (i + 1) (by omega)] at this
        · by_cases b : p ≤ i
          · rw [high i b, high (i + 1) (by omega)]
            have := on (i + 2) (j + 2) (by omega) (by omega) (fun k x y => by
              have := same (k - 2) (by omega) (by omega)
              rwa [high (k - 2) (by omega), high (i + 1) (by omega),
                show k - 2 + 2 = k by omega] at this)
              (by rwa [high i b, high j (by omega)] at ends)
            exact this
          · rw [low i (by omega), low (i + 1) (by omega)]
            refine on i (j + 2) (by omega) (by omega) (fun k x y => ?_)
              (by rwa [low i (by omega), high j (by omega)] at ends)
            by_cases c : k ≤ p
            · have := same k x (by omega)
              rwa [low k c, low (i + 1) (by omega)] at this
            · by_cases d : k = p + 1
              · have := same p (by omega) (by omega)
                rw [d, mid]
                rwa [low p (Nat.le_refl _), low (i + 1) (by omega)] at this
              · have := same (k - 2) (by omega) (by omega)
                rwa [high (k - 2) (by omega), low (i + 1) (by omega),
                  show k - 2 + 2 = k by omega] at this
    · exact absurd e (no_loop round n f 0 (m + 1) (by omega) (fun k _ lt => go k lt)
        fun k _ le h => turn ⟨k, le, h⟩)
  termination_by m => m
  decreasing_by omega

/-- A walk of `m` steps whose look before the last change was `b`. -/
structure Trip (M : Mech P) (b : P) (m : Nat) (f : Nat → M.State) : Prop where
  go : ∀ i, i < m → M.step (f i) (f (i + 1))
  on : Onward M.look m f
  old : ∀ i, i < m → (∀ k, i < k → k ≤ m → M.look (f k) = M.look (f m)) →
    M.look (f i) = M.look (f m) ∨ M.look (f i) = b

/-- The row `f` with the further state `c` after place `m`. -/
def more {S : Type} (f : Nat → S) (m : Nat) (c : S) : Nat → S := fun i => if i ≤ m then f i else c

theorem more_low {S : Type} (f : Nat → S) (m : Nat) (c : S) {i} (h : i ≤ m) : more f m c i = f i :=
  if_pos h
theorem more_top {S : Type} (f : Nat → S) (m : Nat) (c : S) : more f m c (m + 1) = c :=
  if_neg (by omega)

theorem Trip.still {M : Mech P} {b : P} {m f c} (t : Trip M b m f) (h : M.step (f m) c)
    (e : M.look c = M.look (f m)) : Trip M b (m + 1) (more f m c) := by
  have lo := fun {i} => more_low f m c (i := i)
  have hi := more_top f m c
  refine ⟨fun i lt => ?_, fun i j ij jm same ends => ?_, fun i lt same => ?_⟩
  · by_cases a : i = m
    · subst a; rw [lo (Nat.le_refl _), hi]; exact h
    · rw [lo (by omega), lo (by omega)]; exact t.go i (by omega)
  · rw [lo (i := i) (by omega), lo (i := i + 1) (by omega)]
    have same' : ∀ k, i < k → k < j → M.look (f k) = M.look (f (i + 1)) := fun k x y => by
      have := same k x y
      rwa [lo (by omega), lo (by omega)] at this
    by_cases a : j ≤ m
    · exact t.on i j ij a same' (by rwa [lo (by omega), lo a] at ends)
    · have : j = m + 1 := by omega
      subst this
      rw [lo (by omega), hi, e] at ends
      rw [ends]
      exact (same' m (by omega) (by omega)).symm
  · rw [hi, lo (by omega), e]
    by_cases a : i = m
    · subst a; exact .inl rfl
    · refine t.old i (by omega) fun k x y => ?_
      have := same k x (by omega)
      rwa [lo y, hi, e] at this

theorem Trip.turn {M : Mech P} {b : P} {m f c} (t : Trip M b m f) (h : M.step (f m) c)
    (e : M.look c ≠ M.look (f m)) (new : M.look c ≠ b) :
    Trip M (M.look (f m)) (m + 1) (more f m c) := by
  have lo := fun {i} => more_low f m c (i := i)
  have hi := more_top f m c
  refine ⟨fun i lt => ?_, fun i j ij jm same ends => ?_, fun i lt same => ?_⟩
  · by_cases a : i = m
    · subst a; rw [lo (Nat.le_refl _), hi]; exact h
    · rw [lo (by omega), lo (by omega)]; exact t.go i (by omega)
  · rw [lo (i := i) (by omega), lo (i := i + 1) (by omega)]
    have same' : ∀ k, i < k → k < j → M.look (f k) = M.look (f (i + 1)) := fun k x y => by
      have := same k x y
      rwa [lo (by omega), lo (by omega)] at this
    by_cases a : j ≤ m
    · exact t.on i j ij a same' (by rwa [lo (by omega), lo a] at ends)
    · have : j = m + 1 := by omega
      subst this
      rw [lo (by omega), hi] at ends
      rcases t.old i (by omega) (fun k x y => (same' k x (by omega)).trans
        (same' m (by omega) (by omega)).symm) with h | h
      · exact absurd (ends.symm.trans h) e
      · exact absurd (ends.symm.trans h) new
  · by_cases a : i = m
    · subst a; rw [lo (Nat.le_refl _)]; exact .inr rfl
    · have := same m (by omega) (by omega)
      rw [lo (Nat.le_refl _), hi] at this
      exact absurd this.symm e

/-- A trip goes on along a play with one change, if the new look is not the one before. -/
theorem Trip.play {M : Mech P} {b : P} {m f} (t : Trip M b m f) {k y} (p : M.Play (f m) k y) :
    (k = 0 → ∃ m' f', m ≤ m' ∧ (∀ i, i ≤ m → f' i = f i) ∧ f' m' = y ∧ Trip M b m' f') ∧
    (k = 1 → M.look y ≠ b → ∃ m' f', m ≤ m' ∧ (∀ i, i ≤ m → f' i = f i) ∧ f' m' = y ∧
      Trip M (M.look (f m)) m' f') := by
  induction p with
  | stay => exact ⟨fun _ => ⟨m, f, Nat.le_refl _, fun _ _ => rfl, rfl, t⟩, fun h => by omega⟩
  | @still k y c _ h e ih =>
    refine ⟨fun z => ?_, fun o ne => ?_⟩
    · obtain ⟨m', f', le, a, rfl, t'⟩ := ih.1 z
      exact ⟨m' + 1, more f' m' c, by omega, fun i x =>
        (more_low f' m' c (by omega)).trans (a i x), more_top f' m' c, t'.still h e⟩
    · obtain ⟨m', f', le, a, rfl, t'⟩ := ih.2 o (by rwa [← e])
      exact ⟨m' + 1, more f' m' c, by omega, fun i x =>
        (more_low f' m' c (by omega)).trans (a i x), more_top f' m' c, t'.still h e⟩
  | @turn k y c q h e ih =>
    refine ⟨fun z => by omega, fun o ne => ?_⟩
    obtain ⟨m', f', le, a, rfl, t'⟩ := ih.1 (by omega)
    have same : M.look (f' m') = M.look (f m) := q.same (by omega)
    have := t'.turn h e ne
    rw [same] at this
    exact ⟨m' + 1, more f' m' c, by omega, fun i x =>
      (more_low f' m' c (by omega)).trans (a i x), more_top f' m' c, this⟩

/-- Some walk in the puzzle goes on for ever without turning straight back. For a finite puzzle
this means that it has a loop. -/
def Endless (Z : Puzzle P) : Prop :=
  ∃ f : Nat → P, ∀ i, Z.move (f i) (f (i + 1)) ∧ f (i + 2) ≠ f i

/-- Plain rings play no puzzle with a loop. -/
theorem plain_no_endless {round : Nat → Nat → Bool} {look : Bar n → P} {Z : Puzzle P}
    (is : (wire n (plain round) look).Is Z) : ¬ Endless Z := by
  intro ⟨f, h⟩
  let M := wire n (plain round) look
  have next : ∀ (i : Nat) (s : M.State), M.look s = f i →
      ∃ t, M.Play s 1 t ∧ M.look t = f (i + 1) :=
    fun i s e => (is.same s 1 _).2 (e ▸ .move .stay (h i).1)
  obtain ⟨s₀, e₀⟩ := is.shows (f 0)
  let row : (i : Nat) → {s : M.State // M.look s = f i} := fun i =>
    Nat.rec ⟨s₀, e₀⟩ (fun i s => ⟨(next i s.1 s.2).choose, (next i s.1 s.2).choose_spec.2⟩) i
  have play : ∀ i, M.Play (row i).1 1 (row (i + 1)).1 :=
    fun i => (next i (row i).1 (row i).2).choose_spec.1
  obtain ⟨i, j, lt, _, e⟩ := two_share (bars n) (fun i => (row i).1) fun _ _ => bars_complete n _
  have build : ∀ d, ∃ m g, g 0 = (row i).1 ∧ g m = (row (i + 1 + d)).1 ∧
      Trip M (f (i + d)) m g ∧ ∃ k, k ≤ m ∧ M.look (g k) ≠ M.look (g 0) := by
    intro d
    induction d with
    | zero =>
      have t : Trip M (f i) 0 (fun _ => (row i).1) :=
        ⟨fun _ h => by omega, fun _ _ _ _ => by omega, fun _ h => by omega⟩
      have ne : f (i + 1) ≠ f i := fun e => Z.changes (f i) (by
        have := (h i).1; rwa [e] at this)
      obtain ⟨m, g, _, a, b, c⟩ := (t.play (play i)).2 rfl (by rw [(row (i + 1)).2]; exact ne)
      refine ⟨m, g, a 0 (Nat.le_refl _), b, by rwa [(row i).2] at c, m, Nat.le_refl _, ?_⟩
      rw [b, a 0 (Nat.le_refl _), (row (i + 1)).2, (row i).2]; exact ne
    | succ d ih =>
      obtain ⟨m, g, a, b, t, k, le, ne⟩ := ih
      have p := play (i + 1 + d)
      rw [← b] at p
      obtain ⟨m', g', le', a', b', c'⟩ := (t.play p).2 rfl (by
        have q := (h (i + d)).2
        rw [show i + d + 2 = i + 1 + d + 1 by omega] at q
        rw [(row _).2]; exact q)
      refine ⟨m', g', (a' 0 (by omega)).trans a, b', ?_, k, by omega, ?_⟩
      · rwa [b, (row _).2, show i + 1 + d = i + (d + 1) by omega] at c'
      · rwa [a' k le, a' 0 (by omega)]
  obtain ⟨m, g, a, b, t, k, le, ne⟩ := build (j - (i + 1))
  rw [show i + 1 + (j - (i + 1)) = j by omega] at b
  exact ne (no_visible_loop round look m g t.go (a.trans (e.trans b.symm)) t.on k le)

/-! ### Every tree, and with more ways every connected puzzle -/

/-- The rings play the part of `Z` with the positions in `l`. -/
structure Plays (Z : Puzzle P) (l : List P) (n : Nat) (ways : Nat → List (Nat → Bool))
    (look : Bar n → P) : Prop where
  inside : ∀ s, look s ∈ l
  legal : ∀ s t, (rings n ways).move s t → look t = look s ∨ Z.move (look s) (look t)
  room : ∀ s t, look s = look t → (wire n ways look).Play s 0 t
  edge : ∀ p q, p ∈ l → q ∈ l → Z.move p q → ∃ s t, look s = p ∧ look t = q ∧
    (rings n ways).move s t
  lone : ∀ p, p ∈ l → ∃ s, look s = p ∧ ∀ i j, s i = true → s j = true → i = j
  joined : ∀ s t, ∃ k, (rings n ways).Route s k t

theorem Plays.of_mem {Z : Puzzle P} {l l' : List P} {ways look}
    (h : Plays Z l n ways look) (same : ∀ p, p ∈ l ↔ p ∈ l') : Plays Z l' n ways look :=
  ⟨fun s => (same _).1 (h.inside s), h.legal, h.room,
    fun p q a b => h.edge p q ((same p).2 a) ((same q).2 b), fun p a => h.lone p ((same p).2 a),
    h.joined⟩

theorem Plays.is {Z : Puzzle P} {l : List P} {ways look}
    (h : Plays Z l n ways look) (all : ∀ p, p ∈ l) : (wire n ways look).Is Z := by
  refine ⟨fun p => (h.lone p (all p)).imp fun _ a => a.1, fun s k q => ⟨?_, fun r => ?_⟩⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | @turn _ b c _ m e ih =>
      exact .move ih ((h.legal b c m).resolve_left e)
  · suffices ∀ {p k q}, Z.Route p k q → ∀ s, look s = p →
        ∃ t, (wire n ways look).Play s k t ∧ look t = q from this r s rfl
    intro p k q r s e
    induction r with
    | stay => exact ⟨s, .stay, e⟩
    | @move k q r _ m ih =>
      obtain ⟨t, a, b⟩ := ih
      obtain ⟨u, v, c, d, step⟩ := h.edge q r (all q) (all r) m
      have a' := a.trans (h.room t u (b.trans c.symm))
      refine ⟨v, .turn a' step fun x => ?_, d⟩
      have x : look v = look u := x
      rw [d, c] at x
      rw [x] at m; exact Z.changes q m

/-- One position needs no ring. -/
theorem Plays.start (Z : Puzzle P) (p : P) (ways) : Plays Z [p] 0 ways fun _ => p := by
  refine ⟨fun _ => List.mem_singleton.2 rfl, fun _ _ _ => .inl rfl, fun s t _ => ?_, ?_, ?_, ?_⟩
  · rw [bar_zero s t]; exact .stay
  · intro a b ha hb m
    rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb] at m
    exact absurd m (Z.changes p)
  · exact fun q h => ⟨fun i => i.elim0, (List.mem_singleton.1 h).symm, fun i => i.elim0⟩
  · intro s t; rw [bar_zero s t]; exact ⟨0, .stay⟩

/-- The ways `ways`, but ring `n` has the ways `ws`. -/
def also (ways : Nat → List (Nat → Bool)) (n : Nat) (ws : List (Nat → Bool)) :
    Nat → List (Nat → Bool) := fun i => if i = n then ws else ways i

theorem also_move {ways ws} {s t : Bar n} :
    (rings n (also ways n ws)).move s t ↔ (rings n ways).move s t := by
  have : ∀ i : Fin n, also ways n ws i.1 = ways i.1 := fun i => if_neg (by have := i.2; omega)
  simp only [rings, Free, this]

open Classical in
/-- **One ring more, one position more.** While the new ring is on the bar the new position `q` is
seen, whatever the other rings do. -/
theorem Plays.add {Z : Puzzle P} {l : List P} {ways look} (fair : ∀ p q, Z.move p q → Z.move q p)
    (h : Plays Z l n ways look) {q : P} (new : q ∉ l) (ws : List (Nat → Bool)) (able : ws ≠ [])
    (good : ∀ w, w ∈ ws → Z.move (look (read n w)) q)
    (full : ∀ p, p ∈ l → Z.move p q → ∃ w, w ∈ ws ∧ look (read n w) = p) :
    Plays Z (q :: l) (n + 1) (also ways n ws)
      fun s => if top s = true then q else look (cut s) := by
  let L : Bar (n + 1) → P := fun s => if top s = true then q else look (cut s)
  have on : ∀ u, L (put u true) = q := fun u => by simp [L]
  have off : ∀ u, L (put u false) = look u := fun u => by simp [L]
  have here : also ways n ws n = ws := if_pos rfl
  have low : ∀ b {u v : Bar n}, (rings n ways).move u v →
      (rings (n + 1) (also ways n ws)).move (put u b) (put v b) := fun b u v m =>
    move_iff.2 (.inl ⟨by simp, by simpa using also_move.2 m⟩)
  have flip : ∀ b w, w ∈ ws →
      (rings (n + 1) (also ways n ws)).move (put (read n w) b) (put (read n w) (!b)) := fun b w m =>
    move_iff.2 (.inr ⟨by simp, by simp, w, by rwa [here], by simp⟩)
  have high : ∀ {u v k}, (rings n ways).Route u k v →
      (wire (n + 1) (also ways n ws) L).Play (put u true) 0 (put v true) := by
    intro u v k r
    induction r with
    | stay => exact .stay
    | move _ m ih => exact .still ih (low true m) ((on _).trans (on _).symm)
  have down : ∀ {u v k}, (wire n ways look).Play u k v →
      (wire (n + 1) (also ways n ws) L).Play (put u false) k (put v false) := by
    intro u v k r
    induction r with
    | stay => exact .stay
    | still _ m e ih => exact .still ih (low false m) ((off _).trans (e.trans (off _).symm))
    | turn _ m e ih =>
      exact .turn ih (low false m) fun x => e ((off _).symm.trans (x.trans (off _)))
  have lift : ∀ b {u v k}, (rings n ways).Route u k v →
      (rings (n + 1) (also ways n ws)).Route (put u b) k (put v b) := by
    intro b u v k r
    induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih (low b m)
  show Plays Z (q :: l) (n + 1) (also ways n ws) L
  refine ⟨fun s => ?_, fun s t m => ?_, fun s t e => ?_, fun p r hp hr m => ?_, fun p hp => ?_,
    fun s t => ?_⟩
  · rw [← put_cut s]
    cases top s
    · rw [off]; exact List.mem_cons_of_mem _ (h.inside _)
    · rw [on]; exact List.mem_cons_self _ _
  · rcases move_iff.1 m with ⟨a, m⟩ | ⟨a, b, w, mem, c⟩
    · rw [← put_cut s, ← put_cut t, ← a]
      cases top s
      · rw [off, off]; exact h.legal _ _ (also_move.1 m)
      · rw [on, on]; exact .inl rfl
    · rw [here] at mem
      rw [← put_cut s, ← put_cut t, b, ← a, c]
      right
      cases top s
      · rw [off, Bool.not_false, on]; exact good w mem
      · rw [on, Bool.not_true, off]; exact fair _ _ (good w mem)
  · rw [← put_cut s, ← put_cut t] at e ⊢
    cases a : top s <;> cases b : top t <;> rw [a, b] at e
    · rw [off, off] at e; exact down (h.room _ _ e)
    · rw [off, on] at e; exact absurd (e ▸ h.inside _) new
    · rw [off, on] at e; exact absurd (e.symm ▸ h.inside _) new
    · exact high (h.joined _ _).choose_spec
  · rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hr with rfl | hr'
    · exact absurd m (Z.changes _)
    · obtain ⟨w, mem, e⟩ := full r hr' (fair _ _ m)
      exact ⟨_, _, on _, (off _).trans e, flip true w mem⟩
    · obtain ⟨w, mem, e⟩ := full p hp' m
      exact ⟨_, _, (off _).trans e, on _, flip false w mem⟩
    · obtain ⟨s, t, a, b, c⟩ := h.edge p r hp' hr' m
      exact ⟨_, _, (off _).trans a, (off _).trans b, low false c⟩
  · rcases List.mem_cons.1 hp with rfl | hp'
    · refine ⟨put (fun _ => false) true, on _, fun i j a b => ?_⟩
      have : ∀ i : Fin (n + 1), put (fun _ => false) true i = true → i.1 = n := fun i a => by
        by_cases lt : i.1 < n
        · simp [put, lt] at a
        · have := i.2; omega
      exact Fin.ext ((this i a).trans (this j b).symm)
    · obtain ⟨s, e, one⟩ := h.lone p hp'
      refine ⟨put s false, (off _).trans e, fun i j a b => ?_⟩
      by_cases x : i.1 < n <;> by_cases y : j.1 < n <;> simp [put, x, y] at a b
      exact Fin.ext (by simpa using congrArg Fin.val (one _ _ a b))
  · obtain ⟨w, mem⟩ := List.exists_mem_of_ne_nil ws able
    rw [← put_cut s, ← put_cut t]
    by_cases e : top t = top s
    · rw [e]; exact (h.joined (cut s) (cut t)).imp fun _ r => lift _ r
    · obtain ⟨a, r⟩ := h.joined (cut s) (read n w)
      obtain ⟨b, r'⟩ := h.joined (read n w) (cut t)
      rw [show top t = !top s from bool_ne e]
      exact ⟨_, Route.trans (.move (lift _ r) (flip _ w mem)) (lift _ r')⟩

/-- A way from `p` that stays inside `l`. -/
inductive Inside (Z : Puzzle P) (l : List P) (p : P) : P → Prop
  | stay : Inside Z l p p
  | move {q r} : Inside Z l p q → Z.move q r → r ∈ l → Inside Z l p r

/-- Each position can be reached from each other one. -/
def Joined (Z : Puzzle P) : Prop := ∀ p q, ∃ k, Z.Route p k q

/-- **A tree.** Every move can be taken back, all positions are joined, and no walk goes on for
ever without turning straight back. For finitely many positions this is the usual meaning. -/
structure Tree (Z : Puzzle P) : Prop where
  fair : ∀ p q, Z.move p q → Z.move q p
  joined : Joined Z
  ends : ¬ Endless Z

/-- A part of a tree has a position with one neighbor only. -/
theorem leaf {Z : Puzzle P} (ends : ¬ Endless Z) (fair : ∀ p q, Z.move p q → Z.move q p)
    {l : List P} {a b : P} (ha : a ∈ l) (hb : b ∈ l) (m : Z.move a b) :
    ∃ q p, q ∈ l ∧ p ∈ l ∧ Z.move p q ∧ ∀ r, r ∈ l → Z.move r q → r = p := by
  apply Classical.byContradiction
  intro none
  have next : ∀ x : {x : P × P // x.1 ∈ l ∧ x.2 ∈ l ∧ Z.move x.1 x.2},
      ∃ y : {x : P × P // x.1 ∈ l ∧ x.2 ∈ l ∧ Z.move x.1 x.2}, y.1.1 = x.1.2 ∧ y.1.2 ≠ x.1.1 := by
    intro ⟨⟨p, q⟩, hp, hq, m⟩
    apply Classical.byContradiction
    intro no
    refine none ⟨q, p, hq, hp, m, fun r hr mr => Classical.byContradiction fun ne => ?_⟩
    exact no ⟨⟨(q, r), hq, hr, fair _ _ mr⟩, rfl, ne⟩
  let row : Nat → {x : P × P // x.1 ∈ l ∧ x.2 ∈ l ∧ Z.move x.1 x.2} := fun i =>
    Nat.rec ⟨(a, b), ha, hb, m⟩ (fun _ x => (next x).choose) i
  have step : ∀ i, (row (i + 1)).1.1 = (row i).1.2 ∧ (row (i + 1)).1.2 ≠ (row i).1.1 :=
    fun i => (next (row i)).choose_spec
  refine ends ⟨fun i => (row i).1.1, fun i => ⟨?_, ?_⟩⟩
  · show Z.move _ (row (i + 1)).1.1
    rw [(step i).1]; exact (row i).2.2.2
  · show (row (i + 1 + 1)).1.1 ≠ _
    rw [(step (i + 1)).1]; exact (step i).2

/-- Without that position the others are still joined. -/
theorem Inside.avoid {Z : Puzzle P} {l l' : List P} {q p a : P}
    (fair : ∀ p q, Z.move p q → Z.move q p)
    (rest : ∀ x, x ∈ l → x ≠ q → x ∈ l') (one : ∀ r, r ∈ l → Z.move r q → r = p)
    (ha : a ∈ l) (ne : a ≠ q) {b : P} (h : Inside Z l a b) :
    b ∈ l ∧ (b ≠ q → Inside Z l' a b) ∧ (b = q → Inside Z l' a p) := by
  induction h with
  | stay => exact ⟨ha, fun _ => .stay, fun e => absurd e ne⟩
  | @move b c _ m hc ih =>
    obtain ⟨hb, x, y⟩ := ih
    refine ⟨hc, fun nc => ?_, fun e => ?_⟩
    · by_cases e : b = q
      · subst e
        rw [one c hc (fair _ _ m)]; exact y rfl
      · exact .move (x e) m (rest c hc nc)
    · subst e
      have nb : b ≠ c := fun e => by subst e; exact Z.changes _ m
      rw [← one b hb m]; exact x nb

theorem tree_plays {Z : Puzzle P} (ends : ¬ Endless Z) (fair : ∀ p q, Z.move p q → Z.move q p) :
    ∀ (n : Nat) (l : List P), l.length = n + 1 → l.Nodup →
      (∀ p q, p ∈ l → q ∈ l → Inside Z l p q) →
      ∃ round look, Plays Z l n (plain round) look ∧
        ∀ i j k, round i j = true → round i k = true → j = k
  | 0, l, len, _, _ => by
    match l, len with
    | [p], _ =>
      exact ⟨fun _ _ => false, _, Plays.start Z p _, fun _ _ _ h _ => absurd h Bool.false_ne_true⟩
  | n + 1, l, len, nd, join => by
    have two : ∃ a b, a ∈ l ∧ b ∈ l ∧ Z.move a b := by
      match l, len, nd, join with
      | a :: b :: l, _, nd, join =>
        have ne : b ≠ a := fun e => by subst e; simp at nd
        cases join a b (by simp) (by simp) with
        | stay => exact absurd rfl ne
        | @move q _ i m _ =>
          have hq : q ∈ a :: b :: l := by
            cases i with
            | stay => simp
            | move _ _ h => exact h
          exact ⟨q, b, hq, by simp, m⟩
    obtain ⟨a, b, ha, hb, m⟩ := two
    obtain ⟨q, p, hq, hp, mpq, one⟩ := leaf ends fair ha hb m
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hq
    have same : ∀ x, x ∈ q :: (s ++ t) ↔ x ∈ s ++ q :: t := fun x => by
      simp only [List.mem_cons, List.mem_append]
      constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]
    have nd' : (q :: (s ++ t)).Nodup := (List.perm_middle.nodup_iff).1 nd
    obtain ⟨new, nd'⟩ := List.nodup_cons.1 nd'
    have rest : ∀ x, x ∈ s ++ q :: t → x ≠ q → x ∈ s ++ t := fun x h ne =>
      (List.mem_cons.1 ((same x).2 h)).resolve_left ne
    have up : ∀ x, x ∈ s ++ t → x ∈ s ++ q :: t := fun x h =>
      (same x).1 (List.mem_cons_of_mem _ h)
    have len' : (s ++ t).length = n + 1 := by
      simp only [List.length_append, List.length_cons] at len ⊢; omega
    obtain ⟨round, look, play, few⟩ := tree_plays ends fair n (s ++ t) len' nd' fun x y hx hy =>
      ((join x y (up x hx) (up y hy)).avoid fair rest one (up x hx)
        (fun e => new (e ▸ hx))).2.1 fun e => new (e ▸ hy)
    have np : p ≠ q := fun e => by subst e; exact Z.changes _ mpq
    obtain ⟨u, e, lone⟩ := play.lone p (rest p hp np)
    let w : Nat → Bool := fun j => if h : j < n then u ⟨j, h⟩ else false
    have rw' : read n w = u := funext fun i => by simp [read, w]
    have := play.add fair new [w] (by simp)
      (fun v h => by rw [List.mem_singleton.1 h, rw', e]; exact mpq)
      (fun r hr mr => ⟨w, by simp, by rw [rw', e, one r (up r hr) mr]⟩)
    refine ⟨fun i => if i = n then w else round i,
      fun s => if top s = true then q else look (cut s), ?_, ?_⟩
    · have ways : plain (fun i => if i = n then w else round i) = also (plain round) n [w] := by
        funext i; simp only [plain, also]; split <;> rfl
      rw [ways]
      exact this.of_mem same
    · intro i j k
      by_cases h : i = n
      · simp only [if_pos h, w]
        intro a b
        by_cases x : j < n <;> by_cases y : k < n <;> simp [x, y] at a b
        simpa using congrArg Fin.val (lone _ _ a b)
      · simp only [if_neg h]; exact few i j k

theorem Joined.inside {Z : Puzzle P} (h : Joined Z) {l : List P} (all : ∀ p, p ∈ l) (p q : P) :
    Inside Z l p q := by
  obtain ⟨k, r⟩ := h p q
  induction r with
  | stay => exact .stay
  | move _ m ih => exact .move ih m (all _)

/-- **Every tree.** A tree with `n + 1` positions is played by `n` plain rings on one bar, each
around at most one post. -/
theorem tree_rings {Z : Puzzle P} (tree : Tree Z) (l : List P) (nd : l.Nodup) (all : ∀ p, p ∈ l)
    (n : Nat) (len : l.length = n + 1) :
    ∃ round look, (wire n (plain round) look).Is Z ∧
      ∀ i j k, round i j = true → round i k = true → j = k := by
  obtain ⟨round, look, play, few⟩ := tree_plays tree.ends tree.fair n l len nd
    fun p q _ _ => tree.joined.inside all p q
  exact ⟨round, look, play.is all, few⟩

/-- Rings that all can move join all their settings. -/
theorem rings_joined {ways : Nat → List (Nat → Bool)} : ∀ {n : Nat}, (∀ i, i < n → ways i ≠ []) →
    ∀ s t : Bar n, ∃ k, (rings n ways).Route s k t
  | 0, _, s, t => by rw [bar_zero s t]; exact ⟨0, .stay⟩
  | n + 1, h, s, t => by
    have ih := rings_joined (n := n) fun i lt => h i (by omega)
    obtain ⟨w, mem⟩ := List.exists_mem_of_ne_nil _ (h n (by omega))
    rw [← put_cut s, ← put_cut t]
    by_cases e : top t = top s
    · rw [e]; exact (ih (cut s) (cut t)).imp fun _ r => lift_route _ r
    · obtain ⟨a, r⟩ := ih (cut s) (read n w)
      obtain ⟨b, r'⟩ := ih (read n w) (cut t)
      rw [show top t = !top s from bool_ne e]
      exact ⟨_, Route.trans (.move (lift_route _ r)
        (move_iff.2 (.inr ⟨by simp, by simp, w, mem, by simp⟩))) (lift_route _ r')⟩

/-- What rings play can be taken back and is joined. -/
theorem played {Z : Puzzle P} {ways look} (is : (wire n ways look).Is Z)
    (able : ∀ i, i < n → ways i ≠ []) : (∀ p q, Z.move p q → Z.move q p) ∧ Joined Z := by
  constructor
  · intro p q m
    obtain ⟨s, rfl⟩ := is.shows p
    obtain ⟨t, a, rfl⟩ := (is.same s 1 q).2 (.move .stay m)
    have r := (is.same t 1 _).1 ⟨s, a.back (wire_fair _ _ _), rfl⟩
    cases r with
    | move r m => cases r; exact m
  · intro p q
    obtain ⟨s, rfl⟩ := is.shows p
    obtain ⟨t, rfl⟩ := is.shows q
    obtain ⟨k, r⟩ := rings_joined able s t
    have : ∃ m, (wire n ways look).Play s m t := by
      induction r with
      | stay => exact ⟨0, .stay⟩
      | move _ m ih =>
        obtain ⟨a, x⟩ := ih
        obtain ⟨b, y, _⟩ := Mech.Play.one (M := wire n ways look) m
        exact ⟨_, x.trans y⟩
    obtain ⟨m, x⟩ := this
    exact ⟨m, (is.same s m _).1 ⟨t, x, rfl⟩⟩

theorem nodup_list {l : List P} : ∃ l' : List P, l'.Nodup ∧ ∀ p, p ∈ l' ↔ p ∈ l := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨l', nd, h⟩ := ih
    by_cases m : a ∈ l'
    · refine ⟨l', nd, fun p => ⟨fun x => List.mem_cons_of_mem _ ((h p).1 x), fun x => ?_⟩⟩
      rcases List.mem_cons.1 x with rfl | x
      · exact m
      · exact (h p).2 x
    · exact ⟨a :: l', List.nodup_cons.2 ⟨m, nd⟩, fun p => by simp [h]⟩

/-- **Closed rings on one bar play exactly the trees.** A finite puzzle is played by plain rings on
one bar, whichever posts they go round and whatever is read from them, exactly when it is a tree. -/
theorem rings_iff_tree [Listed P] [Nonempty P] (Z : Puzzle P) :
    (∃ n round look, (wire n (plain round) look).Is Z) ↔ Tree Z := by
  constructor
  · intro ⟨n, round, look, is⟩
    have ⟨a, b⟩ := played is fun i _ => by simp [plain]
    exact ⟨a, b, plain_no_endless is⟩
  · intro tree
    obtain ⟨l, nd, h⟩ := nodup_list (l := (Listed.all : List P))
    have all : ∀ p, p ∈ l := fun p => (h p).2 (Listed.complete p)
    obtain ⟨p⟩ := ‹Nonempty P›
    have pos : 0 < l.length := List.length_pos_of_mem (all p)
    obtain ⟨round, look, is, _⟩ := tree_rings tree l nd all (l.length - 1) (by omega)
    exact ⟨_, round, look, is⟩

open Classical in
theorem grow {Z : Puzzle P} (fair : ∀ p q, Z.move p q → Z.move q p) (join : Joined Z) :
    ∀ (m : Nat) (rest l : List P) (n : Nat) (ways) (look : Bar n → P), rest.length = m →
      rest.Nodup → Plays Z l n ways look → (∀ i, i < n → ways i ≠ []) → (∀ p, p ∈ l ∨ p ∈ rest) →
      (∀ p, p ∈ rest → p ∉ l) →
      ∃ ways' look', (wire (n + m) ways' look').Is Z ∧ ∀ i, i < n + m → ways' i ≠ []
  | 0, rest, l, n, ways, look, len, _, play, able, all, _ => by
    have : rest = [] := List.length_eq_zero.1 len
    subst this
    exact ⟨ways, look, play.is fun p => (all p).resolve_right (List.not_mem_nil p), able⟩
  | m + 1, rest, l, n, ways, look, len, nd, play, able, all, apart => by
    have cross : ∃ q p, q ∈ rest ∧ p ∈ l ∧ Z.move p q := by
      match rest, len with
      | q :: _, _ =>
        have a := play.inside fun _ => false
        obtain ⟨k, r⟩ := join (look fun _ => false) q
        have no := apart q (List.mem_cons_self _ _)
        apply Classical.byContradiction
        intro none
        refine no ?_
        clear no
        generalize q = z at r
        induction r with
        | stay => exact a
        | @move _ x y _ m ih =>
          exact (all y).resolve_right fun h => none ⟨y, x, h, ih, m⟩
    obtain ⟨q, p, hq, hp, mpq⟩ := cross
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hq
    have same : ∀ x, x ∈ s ++ q :: t ↔ x = q ∨ x ∈ s ++ t := fun x => by
      simp only [List.mem_cons, List.mem_append]
      constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]
    obtain ⟨new, nd'⟩ := List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 nd)
    have pick : ∀ p, ∃ w : Nat → Bool, p ∈ l → look (read n w) = p := by
      intro p
      by_cases h : p ∈ l
      · obtain ⟨u, e, _⟩ := play.lone p h
        refine ⟨fun j => if h : j < n then u ⟨j, h⟩ else false, fun _ => ?_⟩
        rw [← e]; exact congrArg look (funext fun i => by simp [read])
      · exact ⟨fun _ => false, fun x => absurd x h⟩
    let ws := (l.filter fun p => decide (Z.move p q)).map fun p => (pick p).choose
    have mem : ∀ p, p ∈ l → Z.move p q → (pick p).choose ∈ ws := fun p a b =>
      List.mem_map_of_mem _ (List.mem_filter.2 ⟨a, decide_eq_true b⟩)
    have next := play.add fair (apart q hq) ws (List.ne_nil_of_mem (mem p hp mpq))
      (fun w h => by
        obtain ⟨p, a, rfl⟩ := List.mem_map.1 h
        obtain ⟨a, b⟩ := List.mem_filter.1 a
        rw [(pick p).choose_spec a]; exact of_decide_eq_true b)
      (fun p a b => ⟨_, mem p a b, (pick p).choose_spec a⟩)
    have := grow fair join m (s ++ t) (q :: l) (n + 1) _ _
      (by simp only [List.length_append, List.length_cons] at len ⊢; omega) nd' next
      (fun i lt => by
        by_cases h : i = n
        · simp only [also, if_pos h]; exact List.ne_nil_of_mem (mem p hp mpq)
        · simp only [also, if_neg h]; exact able i (by omega))
      (fun x => by
        rcases all x with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases (same x).1 h with h | h
          · exact .inl (h ▸ List.mem_cons_self _ _)
          · exact .inr h)
      (fun x h y => by
        rcases List.mem_cons.1 y with e | y
        · exact new (e ▸ h)
        · exact apart x ((same x).2 (.inr h)) y)
    rwa [show n + 1 + m = n + (m + 1) by omega] at this

/-- **Rings with several ways.** If a ring may pass the bar at several patterns of the earlier
rings, then exactly the puzzles without one-way moves and with all positions joined are played.
Every ring has at least one pattern. -/
theorem ways_iff_joined [Listed P] [Nonempty P] (Z : Puzzle P) :
    (∃ n ways look, (∀ i, i < n → ways i ≠ []) ∧ (wire n ways look).Is Z) ↔
      (∀ p q, Z.move p q → Z.move q p) ∧ Joined Z := by
  constructor
  · exact fun ⟨n, ways, look, able, is⟩ => played is able
  · intro ⟨fair, join⟩
    obtain ⟨l, nd, h⟩ := nodup_list (l := (Listed.all : List P))
    have all : ∀ p, p ∈ l := fun p => (h p).2 (Listed.complete p)
    match l, nd, all with
    | [], _, all => obtain ⟨p⟩ := ‹Nonempty P›; exact absurd (all p) (List.not_mem_nil _)
    | p :: l, nd, all =>
      obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
      obtain ⟨ways, look, is, able⟩ := grow fair join l.length l [p] 0 (fun _ => []) _ rfl nd
        (Plays.start Z p _) (fun i h => absurd h (Nat.not_lt_zero i))
        (fun x => (List.mem_cons.1 (all x)).imp (fun e => List.mem_singleton.2 e) id)
        (fun x h y => new (List.mem_singleton.1 y ▸ h))
      exact ⟨_, ways, look, able, is⟩

/-- `n` rings show at most `2^n` positions. -/
theorem rings_needed {Z : Puzzle P} {ways look} (is : (wire n ways look).Is Z) {N : Nat}
    (name : Nat → P) (apart : ∀ i j, i < j → j < N → name i ≠ name j) : N ≤ 2 ^ n := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i, j, lt, le, e⟩ := two_share (bars n) (fun i => (is.shows (name i)).choose)
    fun _ _ => bars_complete n _
  rw [bars_length] at le
  refine apart i j lt (by omega) ?_
  rw [← (is.shows (name i)).choose_spec, ← (is.shows (name j)).choose_spec]
  exact congrArg look e

end WirePuzzles

#print axioms WirePuzzles.rings_iff_tree
#print axioms WirePuzzles.tree_rings
#print axioms WirePuzzles.one_direct_way
#print axioms WirePuzzles.far_exact
#print axioms WirePuzzles.longest_iff
#print axioms WirePuzzles.chinese_longest
#print axioms WirePuzzles.branch_price
#print axioms WirePuzzles.ways_iff_joined
#print axioms WirePuzzles.rings_needed
#print axioms WirePuzzles.wire_small
#print axioms WirePuzzles.wire_fair
