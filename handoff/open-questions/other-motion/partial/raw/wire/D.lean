-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import C
open Motion
namespace WirePuzzles
variable {P : Type} {n : Nat}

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
  have two : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  have pos : 0 < 2 ^ n := Nat.pos_pow_of_pos n (by decide)
  constructor
  · intro ⟨s, t, a, b⟩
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
end WirePuzzles
