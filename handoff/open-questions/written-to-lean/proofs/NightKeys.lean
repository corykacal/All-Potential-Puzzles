-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import NightTrack
/-!
# How many keys give every signal its shortest travel

Night Line has `n` signals with the stops left, center and right, joined to one closed track. All
start left. The goal has only the last signal right. A click moves one signal to a neighboring stop.
On every board on the way the track has to be a single loop, and a signal in the center holds one of
`k` keys. The theorems hold for every `n` from one on.

* `signal_least`: signal `i` needs at least `2 * (n - i + 1)` clicks, with any number of keys.
* `keys_sharp`: with `k` keys one script gives every signal exactly this number of clicks if and
  only if `k` is at least half of `n`, rounded up.
* `clicks_least`, `clicks_sharp`: no script is shorter than `n * (n + 1)` clicks, and `k` keys reach
  this number if and only if `k` is at least half of `n`, rounded up.
* `more_clicks`: with fewer keys every script is longer.
* `one_key_signal`, `one_key`: with one key signal `i` needs `2 ^ (n - i + 1)` clicks, one script
  gives every signal exactly this number, and the shortest script has `2 * (2 ^ n - 1)` clicks.
* `prices`, `one_key_prices`: let signal `i` charge `c i` for each click. With enough keys, and with
  one key, one script is cheapest for all price lists `c` at once. Its price is the sum of `c i`
  times the numbers above.

`Play F s w t` says that clicking the signals of the list `w` in this order leads from board `s` to
board `t`, and that on all boards on the way, `s` and `t` included, the track is a single loop and
`F` allows the set of centers. `Keys k` allows at most `k` centers. In the theorems with any `F` the
number of keys does not matter. `w.count i` is the number of clicks on signal `i`, in either
direction. `start n` has all signals left and `goal n` has only signal `n` right. `Least p m` says
that `p m` holds and that `p` holds for nothing smaller.

Boards and moves are those of NightLine.lean. A board is a list with the last signal first. `Single`
is defined from the wires in NightTrack.lean, which also proves that it is the run rule `legal`.

The bounds come from the exact price of a board for every price list, `keys_exact` in
NightLine.lean. Charging one signal only gives the bound for this signal. Charging all signals
equally gives the total. The note counts clicks directly instead. It also writes down the scripts,
which are not in this file. For numbers of keys between one and half of `n` the least number of
clicks is given by the recursion `bill` in NightLine.lean.

See research/puzzles/hand_trial.md.
-/

namespace NightKeys

open NightLine NightLine.Pos NightTrack

/-! ### Scripts -/

/-- Clicking the signals of `w` in this order leads from `s` to `t`. On every board on the way the
track is a single loop and the centers are allowed by `F`. -/
inductive Play (F : List Nat → Prop) : Board → List Nat → Board → Prop
  | nil {s : Board} : Single s → F (centers s) → Play F s [] s
  | cons {s t u : Board} {i : Nat} {w : List Nat} : Single s → F (centers s) → Move s t i →
      Play F t w u → Play F s (i :: w) u

/-- The price of a script if signal `i` charges `c i` per click. -/
def cost (c : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: w => c i + cost c w

/-- `f 1 + ... + f n`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f (n + 1)

/-- One coin for signal `i`, nothing for the others. -/
def only (i : Nat) : Nat → Nat := fun j => if j = i then 1 else 0

variable {F G : List Nat → Prop} {c : Nat → Nat} {s t : Board} {w : List Nat} {n k i m : Nat}

theorem Play.walk (h : Play F s w t) (c : Nat → Nat) : Walk F c s t (cost c w) := by
  induction h with
  | nil one ok => exact .nil ⟨(single_legal _).1 one, ok⟩
  | cons one ok m _ ih => exact .cons ⟨(single_legal _).1 one, ok⟩ m ih

theorem play_of_walk (h : Walk F c s t m) : ∃ w, Play F s w t ∧ cost c w = m := by
  induction h with
  | nil ok => exact ⟨[], .nil ((single_legal _).2 ok.1) ok.2, rfl⟩
  | cons ok m _ ih =>
    obtain ⟨w, W, e⟩ := ih
    exact ⟨_, .cons ((single_legal _).2 ok.1) ok.2 m W, by simp [cost, e]⟩

theorem Play.mono (h : Play F s w t) (up : ∀ r : Board, r.length = s.length → F (centers r) →
    G (centers r)) : Play G s w t := by
  induction h with
  | nil one ok => exact .nil one (up _ rfl ok)
  | cons one ok m _ ih => exact .cons one (up _ rfl ok) m (ih fun r e => up r (e.trans m.length_eq))

theorem centers_le : ∀ s : Board, (centers s).length ≤ s.length
  | [] => Nat.le_refl _
  | L :: s => Nat.le_succ_of_le (centers_le s)
  | C :: s => Nat.succ_le_succ (centers_le s)
  | R :: s => Nat.le_succ_of_le (centers_le s)

/-- As many keys as signals are as good as no limit. -/
theorem Play.all_keys (h : Play F s w t) (le : s.length ≤ k) : Play (Keys k) s w t :=
  h.mono fun r e _ => by have := centers_le r; unfold Keys; omega

theorem move_row (h : Move s t i) : 1 ≤ i ∧ i ≤ s.length := by
  induction h with
  | here t _ => simp
  | up x _ ih => simp; omega

theorem Play.rows (h : Play F s w t) : ∀ i ∈ w, 1 ≤ i ∧ i ≤ s.length := by
  induction h with
  | nil _ _ => simp
  | cons _ _ m _ ih =>
    intro i mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact move_row m
    · have := ih i mem; rw [m.length_eq] at this; exact this

theorem start_length (n : Nat) : (start n).length = n := by simp [start]

/-! ### Sums -/

theorem sum_add (f g : Nat → Nat) : ∀ n, sum (fun i => f i + g i) n = sum f n + sum g n
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_add f g n]; omega

theorem sum_congr {f g : Nat → Nat} : ∀ n, (∀ i, 1 ≤ i → i ≤ n → f i = g i) → sum f n = sum g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sum]
      rw [sum_congr n fun i a b => h i a (by omega), h (n + 1) (by omega) (Nat.le_refl _)]

theorem sum_le {f g : Nat → Nat} : ∀ n, (∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) → sum f n ≤ sum g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sum_le n fun i a b => h i a (by omega))
      (h (n + 1) (by omega) (Nat.le_refl _))

/-- Equal sums of terms that are ordered one by one have equal terms. -/
theorem sum_tight {f g : Nat → Nat} : ∀ n, (∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) →
    sum g n ≤ sum f n → ∀ i, 1 ≤ i → i ≤ n → g i = f i
  | 0, _, _ => fun i a b => by omega
  | n + 1, h, e => by
      have a := sum_le n fun i a b => h i a (by omega)
      have b := h (n + 1) (by omega) (Nat.le_refl _)
      simp only [sum] at e
      intro i lo hi
      by_cases q : i = n + 1
      · subst q; omega
      · exact sum_tight n (fun i a b => h i a (by omega)) (by omega) i lo (by omega)

theorem sum_zero : ∀ n, sum (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [sum, sum_zero n]

theorem sum_only (c : Nat → Nat) (j : Nat) : ∀ n, 1 ≤ j → j ≤ n →
    sum (fun i => if i = j then c i else 0) n = c j
  | 0, a, b => by omega
  | n + 1, a, b => by
      simp only [sum]
      by_cases q : n + 1 = j
      · subst q
        rw [if_pos rfl, sum_congr (g := fun _ => 0) n fun i _ h => if_neg (by omega), sum_zero]
        omega
      · rw [if_neg q, sum_only c j n a (by omega)]; rfl

/-- A price is the sum over the signals of price times number of clicks. -/
theorem cost_count (c : Nat → Nat) (n : Nat) : ∀ w : List Nat, (∀ i ∈ w, 1 ≤ i ∧ i ≤ n) →
    cost c w = sum (fun i => c i * w.count i) n
  | [], _ => by simp [cost, sum_zero]
  | j :: w, h => by
      have b := h j (List.mem_cons_self _ _)
      have ih := cost_count c n w fun i m => h i (List.mem_cons_of_mem _ m)
      have e : sum (fun i => c i * (j :: w).count i) n =
          sum (fun i => c i * w.count i + if i = j then c i else 0) n :=
        sum_congr n fun i _ _ => by
          by_cases q : i = j
          · subst q; simp [Nat.mul_add]
          · have q' : ¬ (j = i) := fun e => q e.symm
            simp [List.count_cons, q, q']
      rw [e, sum_add, sum_only c j n b.1 b.2, ← ih]
      simp [cost, Nat.add_comm]

theorem cost_only (i : Nat) : ∀ w : List Nat, cost (only i) w = w.count i
  | [] => rfl
  | j :: w => by
      by_cases q : j = i <;> simp [cost, only, List.count_cons, cost_only i w, q, Nat.add_comm]

theorem cost_unit : ∀ w : List Nat, cost unit w = w.length
  | [] => rfl
  | _ :: w => by simp [cost, unit, cost_unit w, Nat.add_comm]

theorem length_count (h : Play F (start n) w t) : w.length = sum (fun i => w.count i) n := by
  rw [← cost_unit, cost_count unit n w fun i m => by have := h.rows i m; rwa [start_length] at this]
  exact sum_congr n fun i _ _ => by simp [unit]

/-! ### The price of one signal -/

theorem total_only (pos : 1 ≤ i) : ∀ m, total (only i) m = if i ≤ m then 1 else 0
  | 0 => by rw [if_neg (by omega)]; rfl
  | m + 1 => by
      simp only [total, total_only pos m, only]
      split <;> split <;> split <;> omega

theorem total_unit : ∀ m, total unit m = m
  | 0 => rfl
  | m + 1 => by simp [total, unit, total_unit m]

theorem bill_only (pos : 1 ≤ i) (k : Nat) : ∀ n, n ≤ 2 * (k + 1) →
    bill k (only i) n = 2 * (n + 1 - i)
  | 0, _ => by rw [bill]; omega
  | n + 1, le => by
      have e : n + 1 - 2 * (k + 1) = 0 := by omega
      rw [bill, e, bill_only pos k n (by omega), total_only pos, total_only pos]
      simp only [bill]
      split <;> split <;> omega

theorem bill_unit (k : Nat) : ∀ n, n ≤ 2 * (k + 1) → bill k unit n = n * (n + 1)
  | 0, _ => by rw [bill]
  | n + 1, le => by
      have e : n + 1 - 2 * (k + 1) = 0 := by omega
      rw [bill, e, bill_unit k n (by omega), total_unit, total_unit]
      simp only [bill, Nat.add_mul, Nat.mul_add]
      omega

theorem bill_twice (k : Nat) : ∀ n, 2 * n ≤ bill k unit n
  | 0 => Nat.zero_le _
  | n + 1 => by
      have := bill_twice k n
      rw [bill, total_unit, total_unit]
      omega

theorem bill_more (k : Nat) : ∀ n, n * (n + 1) ≤ bill k unit n ∧
    (2 * (k + 1) < n → n * (n + 1) < bill k unit n)
  | 0 => ⟨by simp, by omega⟩
  | n + 1 => by
      have ih := (bill_more k n).1
      have d := bill_twice k (n + 1 - 2 * (k + 1))
      have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [bill, total_unit, total_unit, e]
      constructor
      · omega
      · intro lt; omega

theorem bill_one (pos : 1 ≤ i) : ∀ n, bill 0 (only i) n = if n < i then 0 else 2 ^ (n - i + 1)
  | 0 => by rw [if_pos (by omega), bill]
  | 1 => by
      rw [bill, bill_one pos 0, total_only pos, total_only pos]
      by_cases q : i = 1
      · subst q; simp [bill]
      · simp [bill, show ¬ i ≤ 1 by omega, show 1 < i by omega, show 0 < i by omega]
  | n + 2 => by
      have e : n + 1 + 1 - 2 * (0 + 1) = n := by omega
      rw [show n + 2 = n + 1 + 1 from rfl, bill, e, bill_one pos (n + 1), bill_one pos n,
        total_only pos, total_only pos]
      rcases Nat.lt_or_ge n i with a | a
      · rcases Nat.lt_or_ge (n + 1) i with b | b
        · rcases Nat.lt_or_ge (n + 2) i with d | d
          · rw [if_pos b, if_pos a, if_neg (by omega), if_neg (by omega), if_pos d]
          · have : i = n + 2 := by omega
            subst this
            rw [if_pos b, if_pos a, if_pos (by omega), if_neg (by omega), if_neg (by omega)]
            simp
        · have : i = n + 1 := by omega
          subst this
          rw [if_neg (by omega), if_pos a, if_pos (by omega), if_neg (by omega),
            if_neg (by omega)]
          rw [show n + 1 + 1 - (n + 1) + 1 = 2 by omega, show n + 1 - (n + 1) + 1 = 1 by omega]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos a, if_neg (by omega)]
        rw [show n + 1 - i + 1 = (n - i + 1) + 1 by omega,
          show n + 1 + 1 - i + 1 = (n - i + 1) + 1 + 1 by omega]
        simp only [Nat.pow_succ]
        omega

theorem bill_one_unit : ∀ n, bill 0 unit n = 2 * (2 ^ n - 1)
  | 0 => by rw [bill]
  | 1 => by rw [bill, bill_one_unit 0, total_unit, total_unit]
  | n + 2 => by
      have e : n + 1 + 1 - 2 * (0 + 1) = n := by omega
      rw [show n + 2 = n + 1 + 1 from rfl, bill, e, bill_one_unit (n + 1), bill_one_unit n,
        total_unit, total_unit]
      have := Nat.pos_pow_of_pos n (show 0 < 2 by decide)
      simp only [Nat.pow_succ]
      omega

theorem sum_even : ∀ n, sum (fun i => 2 * (n - i + 1)) n = n * (n + 1) := by
  have gen : ∀ n d, sum (fun i => 2 * (n + d - i + 1)) n = n * (n + 1) + 2 * n * d := by
    intro n
    induction n with
    | zero => intro d; simp [sum]
    | succ n ih =>
      intro d
      have := ih (d + 1)
      simp only [sum]
      rw [sum_congr (g := fun i => 2 * (n + (d + 1) - i + 1)) n fun i _ _ => by
        rw [show n + 1 + d = n + (d + 1) by omega], this,
        show n + 1 + d - (n + 1) + 1 = d + 1 by omega]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
  intro n
  simpa using gen n 0

theorem sum_pow : ∀ n, sum (fun i => 2 ^ (n - i + 1)) n = 2 * (2 ^ n - 1)
  | 0 => rfl
  | n + 1 => by
      have dbl : ∀ m, m ≤ n → sum (fun i => 2 ^ (n + 1 - i + 1)) m =
          2 * sum (fun i => 2 ^ (n - i + 1)) m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro le
          simp only [sum, ih (by omega)]
          rw [show n + 1 - (m + 1) + 1 = (n - (m + 1) + 1) + 1 by omega, Nat.pow_succ]
          omega
      simp only [sum, dbl n (Nat.le_refl _), sum_pow n]
      have := Nat.pos_pow_of_pos n (show 0 < 2 by decide)
      rw [show n + 1 - (n + 1) + 1 = 1 by omega, Nat.pow_succ]
      omega

/-! ### Any number of keys -/

/-- Signal `i` needs at least `2 * (n - i + 1)` clicks, whatever centers are allowed. -/
theorem signal_least (h : Play F (start n) w (goal n)) (lo : 1 ≤ i) (hi : i ≤ n) :
    2 * (n - i + 1) ≤ w.count i := by
  have W := (h.all_keys (k := n + 1) (by rw [start_length]; omega)).walk (only i)
  have b := (keys_exact n (only i) (n := n) (by omega)).2 _ W
  rw [bill_only lo n n (by omega), cost_only] at b
  omega

/-- No script is shorter than `n * (n + 1)` clicks, whatever centers are allowed. -/
theorem clicks_least (h : Play F (start n) w (goal n)) : n * (n + 1) ≤ w.length := by
  rw [length_count h, ← sum_even n]
  exact sum_le n fun i a b => signal_least h a b

/-- Without a key no signal can move. -/
theorem no_keys (h : Play (Keys 0) s w t) : s = t := by
  have none : ∀ {s t : Board} {i : Nat}, Move s t i → centers s = [] → centers t = [] → False := by
    intro s t i m
    induction m with
    | @here x y t n => cases x <;> cases y <;> simp_all [near, centers]
    | up x _ ih => cases x <;> simp_all [centers]
  have empty : ∀ {s : Board}, Keys 0 (centers s) → centers s = [] := fun o =>
    List.eq_nil_of_length_eq_zero (Nat.le_zero.1 o)
  cases h with
  | nil _ _ => rfl
  | cons _ ok m h => exact (none m (empty ok) (empty (h.walk unit).start_ok.2)).elim

/-- With fewer keys than half the number of signals, rounded up, every script is longer. -/
theorem more_clicks (pos : 0 < n) (few : k < (n + 1) / 2) (h : Play (Keys k) (start n) w (goal n)) :
    n * (n + 1) < w.length := by
  match k with
  | 0 =>
    have e := no_keys h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [start, goal, List.replicate] at e
  | k + 1 =>
    have b := (keys_exact k unit pos).2 _ (h.walk unit)
    have := (bill_more k n).2 (by omega)
    rw [cost_unit] at b
    omega

/-- One script gives every signal its least number of clicks. -/
theorem best_script (pos : 0 < n) (many : (n + 1) / 2 ≤ k) :
    ∃ w, Play (Keys k) (start n) w (goal n) ∧ w.length = n * (n + 1) ∧
      ∀ i, 1 ≤ i → i ≤ n → w.count i = 2 * (n - i + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨w, W, e⟩ := play_of_walk (keys_exact j unit pos).1
  rw [cost_unit, bill_unit j n (by omega)] at e
  refine ⟨w, W, e, sum_tight n (fun i a b => signal_least W a b) ?_⟩
  rw [← length_count W, sum_even, e]
  exact Nat.le_refl _

/-- With `k` keys all signals can have their least numbers of clicks together exactly if `k` is at
least half the number of signals, rounded up. -/
theorem keys_sharp (pos : 0 < n) (k : Nat) :
    (∃ w, Play (Keys k) (start n) w (goal n) ∧
      ∀ i, 1 ≤ i → i ≤ n → w.count i = 2 * (n - i + 1)) ↔ (n + 1) / 2 ≤ k := by
  constructor
  · rintro ⟨w, W, e⟩
    refine Nat.le_of_not_lt fun few => ?_
    have := more_clicks pos few W
    rw [length_count W, sum_congr n e, sum_even] at this
    omega
  · intro many
    obtain ⟨w, W, _, e⟩ := best_script pos many
    exact ⟨w, W, e⟩

/-- The shortest script with `k` keys has `n * (n + 1)` clicks exactly if `k` is at least half the
number of signals, rounded up. -/
theorem clicks_sharp (pos : 0 < n) (k : Nat) :
    Least (fun m => ∃ w, Play (Keys k) (start n) w (goal n) ∧ w.length = m) (n * (n + 1)) ↔
      (n + 1) / 2 ≤ k := by
  constructor
  · rintro ⟨⟨w, W, e⟩, _⟩
    refine Nat.le_of_not_lt fun few => ?_
    have := more_clicks pos few W
    omega
  · intro many
    obtain ⟨w, W, e, _⟩ := best_script pos many
    exact ⟨⟨w, W, e⟩, by rintro m ⟨v, V, rfl⟩; exact clicks_least V⟩

/-- With enough keys one script is cheapest for all price lists at once. -/
theorem prices (pos : 0 < n) (many : (n + 1) / 2 ≤ k) :
    ∃ w, Play (Keys k) (start n) w (goal n) ∧ ∀ c : Nat → Nat,
      cost c w = sum (fun i => c i * (2 * (n - i + 1))) n ∧
      ∀ F v, Play F (start n) v (goal n) → cost c w ≤ cost c v := by
  obtain ⟨w, W, _, e⟩ := best_script pos many
  have rows : ∀ {F v}, Play F (start n) v (goal n) → ∀ i ∈ v, 1 ≤ i ∧ i ≤ n := fun V i m => by
    have := V.rows i m; rwa [start_length] at this
  have p : ∀ c, cost c w = sum (fun i => c i * (2 * (n - i + 1))) n := fun c => by
    rw [cost_count c n w (rows W)]
    exact sum_congr n fun i a b => by rw [e i a b]
  refine ⟨w, W, fun c => ⟨p c, fun F v V => ?_⟩⟩
  rw [p, cost_count c n v (rows V)]
  exact sum_le n fun i a b => Nat.mul_le_mul_left _ (signal_least V a b)

/-! ### One key -/

/-- With one key signal `i` needs at least `2 ^ (n - i + 1)` clicks. -/
theorem one_key_signal (h : Play (Keys 1) (start n) w (goal n)) (lo : 1 ≤ i) (hi : i ≤ n) :
    2 ^ (n - i + 1) ≤ w.count i := by
  have b := (keys_exact 0 (only i) (n := n) (by omega)).2 _ (h.walk (only i))
  rwa [bill_one lo n, cost_only, if_neg (by omega)] at b

/-- With one key the shortest script has `2 * (2 ^ n - 1)` clicks, and one script gives every
signal its least number of clicks. -/
theorem one_key (pos : 0 < n) :
    Least (fun m => ∃ w, Play (Keys 1) (start n) w (goal n) ∧ w.length = m) (2 * (2 ^ n - 1)) ∧
    ∃ w, Play (Keys 1) (start n) w (goal n) ∧
      ∀ i, 1 ≤ i → i ≤ n → w.count i = 2 ^ (n - i + 1) := by
  obtain ⟨w, W, e⟩ := play_of_walk (keys_exact 0 unit pos).1
  rw [cost_unit, bill_one_unit] at e
  refine ⟨⟨⟨w, W, e⟩, ?_⟩, w, W, sum_tight n (fun i a b => one_key_signal W a b) ?_⟩
  · rintro m ⟨v, V, rfl⟩
    rw [length_count V, ← sum_pow n]
    exact sum_le n fun i a b => one_key_signal V a b
  · rw [← length_count W, sum_pow, e]
    exact Nat.le_refl _

/-- With one key one script is cheapest for all price lists at once. -/
theorem one_key_prices (pos : 0 < n) :
    ∃ w, Play (Keys 1) (start n) w (goal n) ∧ ∀ c : Nat → Nat,
      cost c w = sum (fun i => c i * 2 ^ (n - i + 1)) n ∧
      ∀ v, Play (Keys 1) (start n) v (goal n) → cost c w ≤ cost c v := by
  obtain ⟨_, w, W, e⟩ := one_key (n := n) pos
  have rows : ∀ {v}, Play (Keys 1) (start n) v (goal n) → ∀ i ∈ v, 1 ≤ i ∧ i ≤ n := fun V i m => by
    have := V.rows i m; rwa [start_length] at this
  have p : ∀ c, cost c w = sum (fun i => c i * 2 ^ (n - i + 1)) n := fun c => by
    rw [cost_count c n w (rows W)]
    exact sum_congr n fun i a b => by rw [e i a b]
  refine ⟨w, W, fun c => ⟨p c, fun v V => ?_⟩⟩
  rw [p, cost_count c n v (rows V)]
  exact sum_le n fun i a b => Nat.mul_le_mul_left _ (one_key_signal V a b)

end NightKeys
