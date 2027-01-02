-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import UniversalPuzzle
import SwitchCount
set_option autoImplicit false
/-!
Bars that can be every puzzle with n states have at least n places in all.

A bar stands at one of finitely many places and slides by one place at a time. Contacts are between
pairs of bars. They say which place of one bar excludes which place of another. A puzzle is a graph
on the states 0, 1, ..., n-1. The bars, their places and the way to read the state from the places
stay fixed, and only the contacts change from puzzle to puzzle. How many places are needed if the
same bars have to be every puzzle with n states?

What is proved. Let P be the number of places of all N bars together, and let n be at least 2.

* `places_needed`. P is at least n. If every bar can move, P is at least n + 1 (`one_more_place`).
* `bars_times_places`. The number of bars times the places of the longest bar is at least n.
* `law`. The exact count behind both. There are at least as many pairs of places on different bars
  as pairs of states. So n (n - 1) is at most P² minus the sum of the squares of the numbers of
  places. It follows that N n (n - 1) is at most (N - 1) P² (`few_bars`), and with at most l places
  on each bar n (n - 1) is at most N (N - 1) l² (`bars_squared`).
* `count`. The law holds for every way to say that a machine is a puzzle, as long as one set of
  legal poses is only one puzzle. `Plays` is a weak one. Two states are joined by a move exactly
  when some play leads from one to the other and shows no state on the way.
* `three_bars`, `three_bars_universal`. Three bars with 3 n, 3 n and 3 places are every puzzle with
  n states. So the least number of places in all lies between n and 6 n + 3, and with three bars
  the product of bars and longest bar is at most 9 n. Only contacts between the two long bars depend
  on the puzzle. This also shows that the law speaks about something for every n.
* `station`, `corridor`, `corridor_ends`, `corridor_alone`, `no_jump`. These three bars are the
  puzzle in the strict sense. The poses that show one state are joined by plays that keep showing
  it. Every move has exactly one pose that shows no state, and there are no other such poses. That
  pose touches only the two states of its move.

Why it is true. A table of contacts is a yes or no for every pair of places on different bars. A
puzzle is a yes or no for every pair of states. Different puzzles need different tables, so there
are at least as many pairs of the first kind.

What is not covered. The bound 24 n for every number of bars from 3 to 6 n - 1 and the machine with
4 n + 7 places are written proofs in research/bars/relay_bars.md. The case in which labels on the
places are printed anew for each puzzle is there too. The law needs fixed names for the states. If
every puzzle may choose which poses are its states, see research/bars/on_rails.md. Loops, parallel
moves, the shape of the space of poses, and real solids are not treated. The best constant is open.

The count of tables and puzzles uses `injection_bound` and `number_onto` from SwitchCount.lean.
-/

namespace BarsTimesPlaces

open SwitchCount

/-! ### Bars and contacts -/

variable {N : Nat}

/-- A pose says for each of the `N` bars at which place it stands. -/
abbrev Pose (N : Nat) := Fin N → Nat

/-- A table of contacts. `C i a j b` says that bar `i` at place `a` blocks bar `j` at place `b`. -/
abbrev Contacts (N : Nat) := Fin N → Nat → Fin N → Nat → Prop

/-- Bar `i` has the places `0` to `len i - 1`. A pose is legal when every bar is at one of its
places and no two bars block each other. -/
def Legal (len : Nat → Nat) (C : Contacts N) (p : Pose N) : Prop :=
  (∀ i, p i < len i.val) ∧ ∀ i j, i < j → ¬ C i (p i) j (p j)

/-- One bar slides by one place. -/
def Slide (p q : Pose N) : Prop := ∃ i, (q i = p i + 1 ∨ p i = q i + 1) ∧ ∀ j, j ≠ i → q j = p j

/-! ### Counting places and pairs of places -/

/-- The number of places of the first `n` bars. -/
def places (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => places len n + len n

/-- The number of pairs of places on different bars among the first `n` bars. -/
def cross (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cross len n + places len n * len n

/-- The sum of the squares of the numbers of places. -/
def squares (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => squares len n + len n * len n

theorem places_step (len : Nat → Nat) {i : Nat} : ∀ {n : Nat}, i < n →
    places len i + len i ≤ places len n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show _ ≤ places len n + len n
    by_cases e : i = n
    · rw [e]; exact Nat.le_refl _
    · have := places_step len (by omega : i < n)
      omega

theorem cross_step (len : Nat → Nat) {j : Nat} : ∀ {n : Nat}, j < n →
    cross len j + places len j * len j ≤ cross len n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show _ ≤ cross len n + places len n * len n
    by_cases e : j = n
    · rw [e]; exact Nat.le_refl _
    · have := cross_step len (by omega : j < n)
      omega

/-- Twice the pairs on different bars are all ordered pairs without those on one bar. -/
theorem cross_double (len : Nat → Nat) : ∀ n : Nat,
    2 * cross len n + squares len n = places len n * places len n
  | 0 => rfl
  | n + 1 => by
    have ih := cross_double len n
    simp only [cross, squares, places, Nat.mul_add, Nat.add_mul]
    rw [Nat.mul_comm (len n) (places len n)]
    omega

/-- The number of the pair made of place `a` of bar `i` and place `b` of bar `j`, for `i < j`. -/
def pairNo (len : Nat → Nat) (i a j b : Nat) : Nat :=
  cross len j + (places len j * b + (places len i + a))

theorem low_place {len : Nat → Nat} {i a j : Nat} (h : i < j) (ha : a < len i) :
    places len i + a < places len j := by
  have := places_step len h
  omega

theorem pairNo_lt {len : Nat → Nat} {i a j b : Nat} (h : i < j) (ha : a < len i) (hb : b < len j) :
    pairNo len i a j b < cross len j + places len j * len j := by
  have h1 := low_place h ha
  have h2 : places len j * (b + 1) ≤ places len j * len j := Nat.mul_le_mul_left _ hb
  rw [Nat.mul_add, Nat.mul_one] at h2
  unfold pairNo
  omega

theorem bar_unique {len : Nat → Nat} {i a i' a' : Nat} (ha : a < len i) (ha' : a' < len i')
    (e : places len i + a = places len i' + a') : i = i' ∧ a = a' := by
  by_cases h : i < i'
  · have := places_step len h
    omega
  · by_cases h' : i' < i
    · have := places_step len h'
      omega
    · have e' : i = i' := by omega
      subst e'
      exact ⟨rfl, by omega⟩

theorem pairNo_inj {len : Nat → Nat} {i a j b i' a' j' b' : Nat} (h : i < j) (h' : i' < j')
    (ha : a < len i) (hb : b < len j) (ha' : a' < len i')
    (hb' : b' < len j') (e : pairNo len i a j b = pairNo len i' a' j' b') :
    i = i' ∧ a = a' ∧ j = j' ∧ b = b' := by
  have t := pairNo_lt h ha hb
  have t' := pairNo_lt h' ha' hb'
  have s : cross len j ≤ pairNo len i a j b := Nat.le_add_right _ _
  have s' : cross len j' ≤ pairNo len i' a' j' b' := Nat.le_add_right _ _
  have ej : j = j' := by
    by_cases l : j < j'
    · have := cross_step len l
      omega
    · by_cases l' : j' < j
      · have := cross_step len l'
        omega
      · omega
  subst ej
  have l := low_place h ha
  have l' := low_place h' ha'
  have e' : places len j * b + (places len i + a) = places len j * b' + (places len i' + a') :=
    Nat.add_left_cancel e
  have eb : b = b' := by
    have := congrArg (· / places len j) e'
    simpa [Nat.mul_add_div (by omega : 0 < places len j), Nat.div_eq_of_lt l,
      Nat.div_eq_of_lt l'] using this
  subst eb
  obtain ⟨ei, ea⟩ := bar_unique ha ha' (Nat.add_left_cancel e')
  exact ⟨ei, ea, rfl, rfl⟩

/-! ### One contact table is one puzzle -/

open Classical in
/-- **The count.** A puzzle on the states `0` to `n - 1` is given by a relation `G`. Only `G u v`
with `u < v < n` counts. `is L G` may be any way to say that a machine with the legal poses `L` is
the puzzle `G`, as long as one set of legal poses is only one puzzle. If the contacts can be chosen
for every puzzle, there are at least as many pairs of places on different bars as pairs of states. -/
theorem count {len : Nat → Nat} {n : Nat} (is : (Pose N → Prop) → (Nat → Nat → Prop) → Prop)
    (one : ∀ L G H, is L G → is L H → ∀ u v, u < v → v < n → (G u v ↔ H u v))
    (all : ∀ G : Nat → Nat → Prop, ∃ C, is (Legal len C) G) : pairs n ≤ cross len N := by
  let puzzle : (Fin (pairs n) → Bool) → Nat → Nat → Prop := fun w u v => isOn w (number u v) = true
  let C : (Fin (pairs n) → Bool) → Contacts N := fun w => Classical.choose (all (puzzle w))
  have good : ∀ w, is (Legal len (C w)) (puzzle w) := fun w => Classical.choose_spec (all (puzzle w))
  let code : (Fin (pairs n) → Bool) → Fin (cross len N) → Bool := fun w k =>
    decide (∃ i j : Fin N, ∃ a b, i < j ∧ a < len i ∧ b < len j ∧ pairNo len i a j b = k.val ∧
      C w i a j b)
  apply injection_bound code
  have keep : ∀ w w', code w = code w' → ∀ p, Legal len (C w) p → Legal len (C w') p := by
    intro w w' e p h
    refine ⟨h.1, fun i j lt c => h.2 i j lt ?_⟩
    have room : pairNo len i (p i) j (p j) < cross len N :=
      Nat.lt_of_lt_of_le (pairNo_lt lt (h.1 i) (h.1 j)) (cross_step len j.isLt)
    have on : code w' ⟨_, room⟩ = true :=
      decide_eq_true ⟨i, j, p i, p j, lt, h.1 i, h.1 j, rfl, c⟩
    rw [← e] at on
    obtain ⟨i', j', a, b, lt', ha, hb, e', c'⟩ := of_decide_eq_true on
    obtain ⟨h1, h2, h3, h4⟩ := pairNo_inj lt' lt ha hb (h.1 i) (h.1 j) e'
    rw [Fin.ext h1, Fin.ext h3, h2, h4] at c'
    exact c'
  intro w w' e
  have same : Legal len (C w) = Legal len (C w') :=
    funext fun p => propext ⟨keep w w' e p, keep w' w e.symm p⟩
  have both := good w'
  rw [← same] at both
  funext k
  obtain ⟨u, v, lt, hv, num⟩ := number_onto n k.val k.isLt
  have h := one _ _ _ (good w) both u v lt hv
  have val : ∀ x : Fin (pairs n) → Bool, isOn x (number u v) = x k := by
    intro x
    unfold isOn
    rw [dif_pos (by rw [num]; exact k.isLt)]
    exact congrArg x (Fin.ext num)
  have h : w k = true ↔ w' k = true := by
    rw [← val w, ← val w']
    exact h
  exact Bool.eq_iff_iff.2 h

/-! ### The names of the states are fixed -/

/-- From the pose `p` slides lead to a pose named `v`, and no pose on the way shows a state. -/
inductive Reaches (L : Pose N → Prop) (name : Pose N → Option Nat) (v : Nat) : Pose N → Prop
  | arrive {p q} : Slide p q → L q → name q = some v → Reaches L name v p
  | pass {p q} : Slide p q → L q → name q = none → Reaches L name v q → Reaches L name v p

/-- The machine is the puzzle `G`: states `u` and `v` are joined by a move exactly when some play
leads from a pose named `u` to a pose named `v` and shows no state on the way. -/
def Plays (L : Pose N → Prop) (name : Pose N → Option Nat) (n : Nat) (G : Nat → Nat → Prop) : Prop :=
  ∀ u v, u < v → v < n → (G u v ↔ ∃ p, L p ∧ name p = some u ∧ Reaches L name v p)

/-- `N` bars with these numbers of places and one fixed way to read the state can be every puzzle
on `n` named states. Only the contacts change. -/
def Universal (N : Nat) (len : Nat → Nat) (n : Nat) : Prop :=
  ∃ name : Pose N → Option Nat, ∀ G, ∃ C, Plays (Legal len C) name n G

variable {len : Nat → Nat} {n : Nat}

/-- **The law.** There are at least as many pairs of places on different bars as pairs of states. -/
theorem law (h : Universal N len n) :
    n * (n - 1) + squares len N ≤ places len N * places len N := by
  obtain ⟨name, all⟩ := h
  have h := count (fun L G => Plays L name n G)
    (fun L G H g h u v lt hv => (g u v lt hv).trans (h u v lt hv).symm) all
  have h1 := pairs_double n
  have h2 := cross_double len N
  omega

theorem square_lt {a b : Nat} (h : a * a < b * b) : a < b := by
  apply Nat.lt_of_not_le
  intro le
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul le le))

/-- **As many places as states.** All bars together have at least `n` places. -/
theorem places_needed (two : 2 ≤ n) (h : Universal N len n) : n ≤ places len N := by
  have h := law h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : m + 1 < places len N := by
    apply square_lt
    have e : (m + 2) * (m + 2 - 1) = (m + 1) * (m + 1) + (m + 1) := by
      rw [show m + 2 - 1 = m + 1 by omega, Nat.mul_comm, Nat.mul_add (m + 1) m 2,
        Nat.mul_add (m + 1) m 1]
      omega
    omega
  omega

theorem squares_ge (h : ∀ i, i < N → 2 ≤ len i) : ∀ m, m ≤ N → 2 * places len m ≤ squares len m
  | 0, _ => Nat.le_refl _
  | m + 1, le => by
    have ih := squares_ge h m (by omega)
    have := Nat.mul_le_mul_right (len m) (h m (by omega))
    simp only [places, squares]
    omega

/-- If every bar can move, one more place is needed. -/
theorem one_more_place (two : 2 ≤ n) (free : ∀ i, i < N → 2 ≤ len i) (h : Universal N len n) :
    n + 1 ≤ places len N := by
  have le := places_needed two h
  have h := law h
  have s := squares_ge free N (Nat.le_refl _)
  apply Nat.lt_of_le_of_ne le
  intro e
  rw [← e] at h s
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.mul_add (m + 2) m 2, Nat.mul_add (m + 2) m 1] at h
  omega

theorem places_le {l : Nat} (h : ∀ i, i < N → len i ≤ l) : ∀ m, m ≤ N → places len m ≤ m * l
  | 0, _ => Nat.zero_le _
  | m + 1, le => by
    have ih := places_le h m (by omega)
    have := h m (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    show places len m + len m ≤ _
    omega

/-- **Bars times places.** The number of bars times the places of the longest bar is at least the
number of states. -/
theorem bars_times_places {l : Nat} (two : 2 ≤ n) (longest : ∀ i, i < N → len i ≤ l)
    (h : Universal N len n) : n ≤ N * l :=
  Nat.le_trans (places_needed two h) (places_le longest N (Nat.le_refl _))

theorem cross_le {l : Nat} (h : ∀ i, i < N → len i ≤ l) : ∀ m, m ≤ N →
    cross len m ≤ pairs m * (l * l)
  | 0, _ => Nat.zero_le _
  | m + 1, le => by
    have ih := cross_le h m (by omega)
    have := Nat.mul_le_mul (places_le h m (by omega)) (h m (by omega))
    show cross len m + places len m * len m ≤ (pairs m + m) * (l * l)
    rw [Nat.add_mul, ← Nat.mul_assoc m l l]
    omega

/-- The same law with the factor `N (N - 1)` in place of `N²`. -/
theorem bars_squared {l : Nat} (longest : ∀ i, i < N → len i ≤ l) (h : Universal N len n) :
    n * (n - 1) ≤ N * (N - 1) * (l * l) := by
  have h := law h
  have h1 := cross_double len N
  have h2 := cross_le longest N (Nat.le_refl _)
  rw [← pairs_double N, Nat.mul_assoc]
  omega

theorem twice_le (a c : Nat) : 2 * (a * c) ≤ a * a + c * c := by
  by_cases h : a ≤ c
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d a]
    omega
  · obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_not_le h)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d c]
    omega

theorem mixed_le (len : Nat → Nat) (c : Nat) : ∀ m : Nat,
    2 * (places len m * c) ≤ squares len m + m * (c * c)
  | 0 => by simp [places, squares]
  | m + 1 => by
    have ih := mixed_le len c m
    have := twice_le (len m) c
    simp only [places, squares, Nat.add_mul, Nat.one_mul]
    omega

theorem mean_square (len : Nat → Nat) : ∀ m : Nat, places len m * places len m ≤ m * squares len m
  | 0 => Nat.le_refl _
  | m + 1 => by
    have ih := mean_square len m
    have := mixed_le len (len m) m
    simp only [places, squares, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm (len m)]
    omega

/-- **Few bars.** With `P` places in all, `N n (n - 1)` is at most `(N - 1) P²`. -/
theorem few_bars (h : Universal N len n) :
    N * (n * (n - 1)) ≤ (N - 1) * (places len N * places len N) := by
  have h1 := Nat.mul_le_mul_left N (law h)
  have h2 := mean_square len N
  rw [Nat.mul_add] at h1
  cases N with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ m =>
    rw [Nat.add_mul m 1 (places len (m + 1) * places len (m + 1)), Nat.one_mul] at h1
    show _ ≤ m * _
    omega

/-! ### Three bars are enough -/

/-- The pose of three bars. -/
def pose (a b c : Nat) : Pose 3 := fun i => if i.val = 0 then a else if i.val = 1 then b else c

/-- Two rulers with three places for each state, and a latch with three places. -/
def three (n i : Nat) : Nat := if i = 2 then 3 else 3 * n

/-- The places `3 i`, `3 i + 1` and `3 i + 2` of a ruler belong to state `i`. With the latch at 0
the first ruler avoids `3 i + 2`. With the latch at 2 the second ruler does. With the latch at 1
both stand at marks `3 i + 1`. The first ruler at the mark of `i` and the second at the mark of `j`
go together only if `i = j`, or if `i < j` and the puzzle has the move between `i` and `j`. -/
def table (G : Nat → Nat → Prop) : Contacts 3 := fun i a j b =>
  (i.val = 0 ∧ j.val = 2 ∧ ((b = 0 ∧ a % 3 = 2) ∨ (b = 1 ∧ a % 3 ≠ 1))) ∨
  (i.val = 1 ∧ j.val = 2 ∧ ((b = 2 ∧ a % 3 = 2) ∨ (b = 1 ∧ a % 3 ≠ 1))) ∨
  (i.val = 0 ∧ j.val = 1 ∧ a % 3 = 1 ∧ b % 3 = 1 ∧ a / 3 ≠ b / 3 ∧ ¬ (a / 3 < b / 3 ∧ G (a / 3) (b / 3)))

/-- The latch says which ruler shows the state. In the middle both must show the same one. -/
def state (p : Pose 3) : Option Nat :=
  if p 2 = 0 then some (p 0 / 3) else if p 2 = 2 then some (p 1 / 3)
  else if p 0 / 3 = p 1 / 3 then some (p 0 / 3) else none

/-- The legal poses, written out. -/
def Ok (n : Nat) (G : Nat → Nat → Prop) (a b c : Nat) : Prop :=
  a < 3 * n ∧ b < 3 * n ∧ c < 3 ∧ (c = 0 → a % 3 ≠ 2) ∧ (c = 2 → b % 3 ≠ 2) ∧
  (c = 1 → a % 3 = 1 ∧ b % 3 = 1) ∧
  (a % 3 = 1 → b % 3 = 1 → a / 3 = b / 3 ∨ (a / 3 < b / 3 ∧ G (a / 3) (b / 3)))

theorem legal_iff {G : Nat → Nat → Prop} {p : Pose 3} :
    Legal (three n) (table G) p ↔ Ok n G (p 0) (p 1) (p 2) := by
  constructor
  · intro ⟨h, k⟩
    have h0 : p 0 < 3 * n := h 0
    have h1 : p 1 < 3 * n := h 1
    have h2 : p 2 < 3 := h 2
    have k01 := k 0 1 (by decide)
    have k02 := k 0 2 (by decide)
    have k12 := k 1 2 (by decide)
    simp only [table] at k01 k02 k12
    refine ⟨h0, h1, h2, fun c a => k02 (.inl ⟨rfl, rfl, .inl ⟨c, a⟩⟩),
      fun c b => k12 (.inr (.inl ⟨rfl, rfl, .inl ⟨c, b⟩⟩)), fun c => ⟨?_, ?_⟩, fun a b => ?_⟩
    · exact Classical.byContradiction fun a => k02 (.inl ⟨rfl, rfl, .inr ⟨c, a⟩⟩)
    · exact Classical.byContradiction fun b => k12 (.inr (.inl ⟨rfl, rfl, .inr ⟨c, b⟩⟩))
    · refine Classical.byContradiction fun e => k01 (.inr (.inr ⟨rfl, rfl, a, b, ?_, ?_⟩))
      · exact fun h => e (.inl h)
      · exact fun h => e (.inr h)
  · intro ⟨h0, h1, h2, a0, b2, mid, both⟩
    refine ⟨fun | 0 => h0 | 1 => h1 | 2 => h2, ?_⟩
    intro i j lt k
    rcases k with ⟨hi, hj, k⟩ | ⟨hi, hj, k⟩ | ⟨hi, hj, a, b, ne, no⟩
    · have hi : i = 0 := Fin.ext hi
      have hj : j = 2 := Fin.ext hj
      subst hi hj
      exact k.elim (fun k => a0 k.1 k.2) (fun k => k.2 (mid k.1).1)
    · have hi : i = 1 := Fin.ext hi
      have hj : j = 2 := Fin.ext hj
      subst hi hj
      exact k.elim (fun k => b2 k.1 k.2) (fun k => k.2 (mid k.1).2)
    · have hi : i = 0 := Fin.ext hi
      have hj : j = 1 := Fin.ext hj
      subst hi hj
      exact (both a b).elim ne no

theorem slide_iff {p q : Pose 3} : Slide p q ↔
    ((q 0 = p 0 + 1 ∨ p 0 = q 0 + 1) ∧ q 1 = p 1 ∧ q 2 = p 2) ∨
    ((q 1 = p 1 + 1 ∨ p 1 = q 1 + 1) ∧ q 0 = p 0 ∧ q 2 = p 2) ∨
    ((q 2 = p 2 + 1 ∨ p 2 = q 2 + 1) ∧ q 0 = p 0 ∧ q 1 = p 1) := by
  constructor
  · rintro ⟨i, h, k⟩
    match i, h, k with
    | 0, h, k => exact .inl ⟨h, k 1 (by decide), k 2 (by decide)⟩
    | 1, h, k => exact .inr (.inl ⟨h, k 0 (by decide), k 2 (by decide)⟩)
    | 2, h, k => exact .inr (.inr ⟨h, k 0 (by decide), k 1 (by decide)⟩)
  · rintro (⟨h, k, l⟩ | ⟨h, k, l⟩ | ⟨h, k, l⟩)
    · exact ⟨0, h, fun | 0, n => absurd rfl n | 1, _ => k | 2, _ => l⟩
    · exact ⟨1, h, fun | 0, _ => k | 1, n => absurd rfl n | 2, _ => l⟩
    · exact ⟨2, h, fun | 0, _ => k | 1, _ => l | 2, n => absurd rfl n⟩

theorem state_some {p : Pose 3} {u : Nat} (low : p 2 < 3) : state p = some u ↔
    (p 2 = 0 ∧ p 0 / 3 = u) ∨ (p 2 = 2 ∧ p 1 / 3 = u) ∨ (p 2 = 1 ∧ p 0 / 3 = u ∧ p 1 / 3 = u) := by
  unfold state
  by_cases h0 : p 2 = 0
  · simp [h0]
  · by_cases h2 : p 2 = 2
    · simp [h2]
    · have h1 : p 2 = 1 := by omega
      by_cases e : p 0 / 3 = p 1 / 3
      · simp [h1, e]
      · simp only [h1, e, if_neg, if_false]
        constructor
        · intro h; simp at h
        · intro h; omega

theorem state_none {p : Pose 3} (low : p 2 < 3) :
    state p = none ↔ p 2 = 1 ∧ p 0 / 3 ≠ p 1 / 3 := by
  unfold state
  by_cases h0 : p 2 = 0
  · simp [h0]
  · by_cases h2 : p 2 = 2
    · simp [h2]
    · have h1 : p 2 = 1 := by omega
      by_cases e : p 0 / 3 = p 1 / 3 <;> simp [h1, e]

theorem pose_eta (p : Pose 3) : pose (p 0) (p 1) (p 2) = p :=
  funext fun | 0 => rfl | 1 => rfl | 2 => rfl

variable {G : Nat → Nat → Prop} {p q : Pose 3} {u v : Nat}

/-- **Corridors.** Every move of the puzzle has exactly one pose that shows no state, and there are
no other such poses. -/
theorem corridor : (Legal (three n) (table G) p ∧ state p = none) ↔
    ∃ u v, u < v ∧ v < n ∧ G u v ∧ p = pose (3 * u + 1) (3 * v + 1) 1 := by
  rw [legal_iff]
  constructor
  · intro ⟨⟨_, h1, low, _, _, mid, both⟩, s⟩
    obtain ⟨c, ne⟩ := (state_none low).1 s
    obtain ⟨a, b⟩ := mid c
    obtain ⟨lt, g⟩ := (both a b).resolve_left ne
    refine ⟨_, _, lt, by omega, g, ?_⟩
    have ea : 3 * (p 0 / 3) + 1 = p 0 := by omega
    have eb : 3 * (p 1 / 3) + 1 = p 1 := by omega
    rw [ea, eb, ← c, pose_eta]
  · rintro ⟨u, v, lt, hv, g, rfl⟩
    have e0 : (3 * u + 1) / 3 = u := by omega
    have e1 : (3 * v + 1) / 3 = v := by omega
    refine ⟨?_, (state_none (show 1 < 3 by decide)).2 ⟨rfl, ?_⟩⟩
    · show Ok n G (3 * u + 1) (3 * v + 1) 1
      refine ⟨by omega, by omega, by decide, by omega, by omega, by omega, fun _ _ => .inr ?_⟩
      rw [e0, e1]
      exact ⟨lt, g⟩
    · show (3 * u + 1) / 3 ≠ (3 * v + 1) / 3
      omega

/-- A corridor touches only the two states that its move joins. -/
theorem corridor_ends {w : Nat} (h : Slide (pose (3 * u + 1) (3 * v + 1) 1) q)
    (lq : Legal (three n) (table G) q) : state q = some w → w = u ∨ w = v := by
  rw [legal_iff] at lq
  obtain ⟨_, _, low, _, _, mid, _⟩ := lq
  rw [state_some low]
  rw [slide_iff] at h
  simp only [show pose (3 * u + 1) (3 * v + 1) 1 0 = 3 * u + 1 from rfl,
    show pose (3 * u + 1) (3 * v + 1) 1 1 = 3 * v + 1 from rfl,
    show pose (3 * u + 1) (3 * v + 1) 1 2 = 1 from rfl] at h
  omega

/-- No two corridors touch. -/
theorem corridor_alone (h : Slide (pose (3 * u + 1) (3 * v + 1) 1) q)
    (lq : Legal (three n) (table G) q) : state q ≠ none := by
  rw [legal_iff] at lq
  obtain ⟨_, _, low, _, _, mid, _⟩ := lq
  rw [Ne, state_none low]
  rw [slide_iff] at h
  simp only [show pose (3 * u + 1) (3 * v + 1) 1 0 = 3 * u + 1 from rfl,
    show pose (3 * u + 1) (3 * v + 1) 1 1 = 3 * v + 1 from rfl,
    show pose (3 * u + 1) (3 * v + 1) 1 2 = 1 from rfl] at h
  omega

/-- No slide leads from one state directly to another. -/
theorem no_jump (h : Slide p q) (lp : Legal (three n) (table G) p)
    (lq : Legal (three n) (table G) q) (hp : state p = some u) (hq : state q = some v) : u = v := by
  have up : ∀ {a : Nat}, a % 3 ≠ 2 → a / 3 = (a + 1) / 3 := by
    intro a _
    omega
  have near : ∀ {a b : Nat}, b = a + 1 ∨ a = b + 1 → a % 3 ≠ 2 → b % 3 ≠ 2 → a / 3 = b / 3 := by
    rintro a b (rfl | rfl) ha hb
    · exact up ha
    · exact (up hb).symm
  have no : ∀ {c x y : Nat}, x ≠ y → c = x → c = y → False := fun ne h h' => ne (h.symm.trans h')
  rw [legal_iff] at lp lq
  obtain ⟨_, _, low, a0, b2, _, _⟩ := lp
  obtain ⟨_, _, low', a0', b2', _, _⟩ := lq
  rw [state_some low] at hp
  rw [state_some low'] at hq
  rcases slide_iff.1 h with ⟨h, e, k⟩ | ⟨h, e, k⟩ | ⟨h, e, k⟩
  · rw [e, k] at hq
    rcases hp with ⟨c, x⟩ | ⟨c, x⟩ | ⟨c, _, x⟩ <;>
      rcases hq with ⟨c', y⟩ | ⟨c', y⟩ | ⟨c', _, y⟩ <;>
      first
        | exact (no (by decide) c c').elim
        | exact x.symm.trans y
        | exact x.symm.trans ((near h (a0 c) (a0' (k.trans c))).trans y)
  · rw [e, k] at hq
    rcases hp with ⟨c, x⟩ | ⟨c, x⟩ | ⟨c, x, _⟩ <;>
      rcases hq with ⟨c', y⟩ | ⟨c', y⟩ | ⟨c', y, _⟩ <;>
      first
        | exact (no (by decide) c c').elim
        | exact x.symm.trans y
        | exact x.symm.trans ((near h (b2 c) (b2' (k.trans c))).trans y)
  · rw [e, k] at hq
    have far : ∀ {c c' : Nat}, c = 0 → c' = 2 → (c' = c + 1 ∨ c = c' + 1) → False := by omega
    rcases hp with ⟨c, x⟩ | ⟨c, x⟩ | ⟨_, x, x'⟩ <;>
      rcases hq with ⟨c', y⟩ | ⟨c', y⟩ | ⟨_, y, y'⟩ <;>
      first
        | exact x.symm.trans y
        | exact x'.symm.trans y
        | exact x.symm.trans y'
        | exact (far c c' h).elim
        | exact (far c' c h.symm).elim

theorem Slide.symm {N : Nat} {p q : Pose N} (h : Slide p q) : Slide q p :=
  let ⟨i, a, k⟩ := h
  ⟨i, a.symm, fun j n => (k j n).symm⟩

theorem reaches_inv (h : Reaches (Legal (three n) (table G)) state v p)
    (lp : Legal (three n) (table G) p) :
    (∀ u, state p = some u → u = v ∨ (u < v ∧ G u v) ∨ (v < u ∧ G v u)) ∧
    (∀ i j, p = pose (3 * i + 1) (3 * j + 1) 1 → v = i ∨ v = j) := by
  induction h with
  | @arrive p q s lq nq =>
    exact ⟨fun u hu => .inl (no_jump s lp lq hu nq), fun i j e => corridor_ends (e ▸ s) lq nq⟩
  | @pass p q s lq nq _ ih =>
    obtain ⟨i, j, lt, _, g, e⟩ := corridor.1 ⟨lq, nq⟩
    have hv := (ih lq).2 i j e
    refine ⟨fun u hu => ?_, fun i j e => absurd nq (corridor_alone (e ▸ s) lq)⟩
    have hu := corridor_ends (e ▸ s.symm) lp hu
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨lt, g⟩)
    · exact .inr (.inr ⟨lt, g⟩)
    · exact .inl rfl

/-- **Three bars play every puzzle.** The names of the states are fixed, and only the contacts
between the rulers depend on the puzzle. -/
theorem three_bars (n : Nat) (G : Nat → Nat → Prop) :
    Plays (Legal (three n) (table G)) state n G := by
  intro u v lt hv
  constructor
  · intro g
    have e0 : (3 * u + 1) / 3 = u := by omega
    have e1 : (3 * v + 1) / 3 = v := by omega
    have ok : ∀ c, c < 3 → Legal (three n) (table G) (pose (3 * u + 1) (3 * v + 1) c) := by
      intro c hc
      rw [legal_iff]
      show Ok n G (3 * u + 1) (3 * v + 1) c
      refine ⟨by omega, by omega, hc, by omega, by omega, by omega, fun _ _ => .inr ?_⟩
      rw [e0, e1]
      exact ⟨lt, g⟩
    have mid := (corridor (G := G)).2 ⟨u, v, lt, hv, g, rfl⟩
    refine ⟨pose (3 * u + 1) (3 * v + 1) 0, ok 0 (by decide), congrArg some e0, ?_⟩
    refine .pass (q := pose (3 * u + 1) (3 * v + 1) 1) ?_ mid.1 mid.2
      (.arrive (q := pose (3 * u + 1) (3 * v + 1) 2) ?_ (ok 2 (by decide)) (congrArg some e1))
    · exact slide_iff.2 (.inr (.inr ⟨.inl rfl, rfl, rfl⟩))
    · exact slide_iff.2 (.inr (.inr ⟨.inl rfl, rfl, rfl⟩))
  · intro ⟨p, lp, np, r⟩
    rcases (reaches_inv r lp).1 u np with e | ⟨_, g⟩ | ⟨l, _⟩
    · omega
    · exact g
    · omega

/-- So `6 n + 3` places on three bars are enough for all puzzles with `n` states. -/
theorem three_bars_universal (n : Nat) : Universal 3 (three n) n ∧ places (three n) 3 = 6 * n + 3 := by
  refine ⟨⟨state, fun G => ⟨table G, three_bars n G⟩⟩, ?_⟩
  show 0 + 3 * n + 3 * n + 3 = _
  omega

/-- A play that stays inside the set `S`. -/
inductive Stays {N : Nat} (S : Pose N → Prop) : Pose N → Pose N → Prop
  | stop {p} : S p → Stays S p p
  | move {p q r} : S p → Slide p q → Stays S q r → Stays S p r

theorem Stays.trans {N : Nat} {S : Pose N → Prop} {p q r : Pose N} (h : Stays S p q)
    (k : Stays S q r) : Stays S p r := by
  induction h with
  | stop _ => exact k
  | move a s _ ih => exact .move a s (ih k)

theorem Stays.symm {N : Nat} {S : Pose N → Prop} {p q : Pose N} (h : Stays S p q) :
    Stays S q p := by
  induction h with
  | stop a => exact .stop a
  | @move p q r a s k ih =>
    have hq : S q := by cases k <;> assumption
    exact ih.trans (.move hq s.symm (.stop a))

/-- One bar runs from place `x` to place `y`. -/
theorem run_up {S : Pose 3 → Prop} {f : Nat → Pose 3} (hf : ∀ z, Slide (f z) (f (z + 1))) :
    ∀ (d x : Nat), (∀ z, x ≤ z → z ≤ x + d → S (f z)) → Stays S (f x) (f (x + d))
  | 0, x, h => .stop (h x (Nat.le_refl _) (Nat.le_refl _))
  | d + 1, x, h => by
    have := run_up hf d (x + 1) fun z h1 h2 => h z (by omega) (by omega)
    rw [show x + 1 + d = x + (d + 1) by omega] at this
    exact .move (h x (Nat.le_refl _) (by omega)) (hf x) this

theorem run {S : Pose 3 → Prop} (f : Nat → Pose 3) (hf : ∀ z, Slide (f z) (f (z + 1))) (x y : Nat)
    (h : ∀ z, (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x) → S (f z)) : Stays S (f x) (f y) := by
  by_cases le : x ≤ y
  · have := run_up hf (y - x) x fun z h1 h2 => h z (.inl ⟨h1, by omega⟩)
    rwa [show x + (y - x) = y by omega] at this
  · have := run_up hf (x - y) y fun z h1 h2 => h z (.inr ⟨h1, by omega⟩)
    rw [show y + (x - y) = x by omega] at this
    exact this.symm

/-- **Stations.** Any two poses that show the same state are joined by a play that shows this state
all the time. -/
theorem station (lp : Legal (three n) (table G) p) (lq : Legal (three n) (table G) q)
    (hp : state p = some u) (hq : state q = some u) :
    Stays (fun r => Legal (three n) (table G) r ∧ state r = some u) p q := by
  have home : ∀ p, Legal (three n) (table G) p → state p = some u →
      Stays (fun r => Legal (three n) (table G) r ∧ state r = some u) p
        (pose (3 * u + 1) (3 * u + 1) 1) := by
    intro p lp hp
    rw [legal_iff] at lp
    obtain ⟨h0, h1, low, a0, b2, mid, both⟩ := lp
    rw [state_some low] at hp
    have slide0 : ∀ b c z, Slide (pose z b c) (pose (z + 1) b c) := fun b c z =>
      slide_iff.2 (.inl ⟨.inl rfl, rfl, rfl⟩)
    have slide1 : ∀ a c z, Slide (pose a z c) (pose a (z + 1) c) := fun a c z =>
      slide_iff.2 (.inr (.inl ⟨.inl rfl, rfl, rfl⟩))
    have slide2 : ∀ a b z, Slide (pose a b z) (pose a b (z + 1)) := fun a b z =>
      slide_iff.2 (.inr (.inr ⟨.inl rfl, rfl, rfl⟩))
    have good : ∀ a b c, Ok n G a b c →
        (c = 0 ∧ a / 3 = u) ∨ (c = 2 ∧ b / 3 = u) ∨ (c = 1 ∧ a / 3 = u ∧ b / 3 = u) →
        Legal (three n) (table G) (pose a b c) ∧ state (pose a b c) = some u :=
      fun a b c ok s => ⟨legal_iff.2 ok, (state_some ok.2.2.1).2 s⟩
    rw [← pose_eta p]
    generalize p 0 = a at *
    generalize p 1 = b at *
    generalize p 2 = c at *
    rcases hp with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu, hu'⟩
    · have a0 := a0 rfl
      refine (run (fun z => pose z b 0) (slide0 b 0) a (3 * u) ?_).trans <|
        (run (fun z => pose (3 * u) z 0) (slide1 _ 0) b (3 * u + 1) ?_).trans <|
        (run (fun z => pose z (3 * u + 1) 0) (slide0 _ 0) (3 * u) (3 * u + 1) ?_).trans <|
        run (fun z => pose (3 * u + 1) (3 * u + 1) z) (slide2 _ _) 0 1 ?_
      · intro z hz
        have hz : z = a ∨ z = 3 * u := by omega
        rcases hz with rfl | rfl
        · exact good _ _ _ ⟨h0, h1, low, by omega, by omega, by omega, both⟩ (by omega)
        · exact good _ _ _ ⟨by omega, h1, low, by omega, by omega, by omega, by omega⟩ (by omega)
      · intro z hz
        exact good _ _ _ ⟨by omega, by omega, low, by omega, by omega, by omega, by omega⟩ (by omega)
      · intro z hz
        exact good _ _ _ ⟨by omega, by omega, low, by omega, by omega, by omega, by omega⟩ (by omega)
      · intro z hz
        exact good _ _ _ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          (by omega)
    · have b2 := b2 rfl
      refine (run (fun z => pose a z 2) (slide1 a 2) b (3 * u) ?_).trans <|
        (run (fun z => pose z (3 * u) 2) (slide0 _ 2) a (3 * u + 1) ?_).trans <|
        (run (fun z => pose (3 * u + 1) z 2) (slide1 _ 2) (3 * u) (3 * u + 1) ?_).trans <|
        run (fun z => pose (3 * u + 1) (3 * u + 1) z) (slide2 _ _) 2 1 ?_
      · intro z hz
        have hz : z = b ∨ z = 3 * u := by omega
        rcases hz with rfl | rfl
        · exact good _ _ _ ⟨h0, h1, low, by omega, by omega, by omega, both⟩ (by omega)
        · exact good _ _ _ ⟨h0, by omega, low, by omega, by omega, by omega, by omega⟩ (by omega)
      · intro z hz
        exact good _ _ _ ⟨by omega, by omega, low, by omega, by omega, by omega, by omega⟩ (by omega)
      · intro z hz
        exact good _ _ _ ⟨by omega, by omega, low, by omega, by omega, by omega, by omega⟩ (by omega)
      · intro z hz
        exact good _ _ _ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          (by omega)
    · have m := mid rfl
      have ea : a = 3 * u + 1 := by omega
      have eb : b = 3 * u + 1 := by omega
      subst ea eb
      exact .stop (good _ _ _ ⟨h0, h1, low, by omega, by omega, by omega, by omega⟩ (by omega))
  exact (home p lp hp).trans (home q lq hq).symm

/-! ### Examples -/

/-- Three bars with 15, 15 and 3 places are every puzzle with five states. -/
example : Universal 3 (three 5) 5 := (three_bars_universal 5).1

/-- Three bars with two places each are not every puzzle with six states. -/
example : ¬ Universal 3 (fun _ => 2) 6 := fun h => absurd (law h) (by decide)

/-- A ring of five states. From state 0 a move leads to state 1 and none to state 2. -/
example : let ring := fun u v => v = u + 1 ∨ (u = 0 ∧ v = 4)
    (∃ p, Legal (three 5) (table ring) p ∧ state p = some 0 ∧
      Reaches (Legal (three 5) (table ring)) state 1 p) ∧
    ¬ ∃ p, Legal (three 5) (table ring) p ∧ state p = some 0 ∧
      Reaches (Legal (three 5) (table ring)) state 2 p :=
  ⟨(three_bars 5 _ 0 1 (by decide) (by decide)).1 (by decide),
    fun h => absurd ((three_bars 5 _ 0 2 (by decide) (by decide)).2 h) (by decide)⟩

end BarsTimesPlaces

#print axioms BarsTimesPlaces.count
#print axioms BarsTimesPlaces.law
#print axioms BarsTimesPlaces.places_needed
#print axioms BarsTimesPlaces.one_more_place
#print axioms BarsTimesPlaces.bars_times_places
#print axioms BarsTimesPlaces.bars_squared
#print axioms BarsTimesPlaces.few_bars
#print axioms BarsTimesPlaces.three_bars
#print axioms BarsTimesPlaces.three_bars_universal
#print axioms BarsTimesPlaces.station
#print axioms BarsTimesPlaces.corridor
#print axioms BarsTimesPlaces.corridor_ends
#print axioms BarsTimesPlaces.corridor_alone
#print axioms BarsTimesPlaces.no_jump
