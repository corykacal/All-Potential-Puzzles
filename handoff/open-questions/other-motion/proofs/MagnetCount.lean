-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
How many hidden magnets can tell whether an odd number of plates is in.

Prepend `Motion.lean` and `Magnets.lean`.

A hidden magnet adds up the pushes of all plates. So one magnet reads many plates at once, while a
rod reads the few plates that it touches. This file makes that exact for one rule, odd or even.

What is proved:

* `Chain.rest_iff`, `Chain.settles`. A chain is a row of magnets in which each one only feels the
  plates and the earlier magnets. Real pushes work both ways. Still, every chain is a real board:
  make each magnet much stronger than the later ones. The magnets of that board then rest in exactly
  one state for each setting of the plates, the one that the chain shows. They reach it from every
  state and in any order of the flips.
* `odd_iff`. A chain of K magnets, K at least 1, whose last one shows whether the number of plates
  that are in is odd exists exactly when the number of plates is smaller than 2^K. So three plates
  need two magnets, seven plates need three, and a thousand plates need ten.
* `odd_board`. The same as a board on which every push works both ways.

How the proof works. The chain first asks whether at least 2^(K-1) plates are in, takes that many
off, asks for the next power of two, and so on. For the lower bound take the first magnet. Put the
plates into pairs, and in each pair hold the one that the magnet feels more. Held one way or the
other, these plates fix the magnet, whatever the free half does. So each magnet costs half of the
free plates. When all magnets are fixed no plate may be free, because one more plate changes odd
into even.

What was known. Kautz, The realization of symmetric switching functions with linear-input logical
elements (1961), builds odd or even from about log2(n) threshold elements and gives bounds. Only
the abstract was read, so his bounds may contain `odd_iff`. Threshold circuits for this rule are
also studied by Siu, Roychowdhury and Kailath.

What is not covered. The lower bound is for chains. Magnets that feel each other in a circle might
do with fewer. The pushes differ by large factors, which real magnets allow only for short chains.
Nothing is said about rules other than odd or even. Otherwise the limits of `Magnets.lean` apply.
-/

namespace Magnets
variable {n k : Nat}

/-! ### Chains of magnets -/

/-- A chain of `k` threshold elements. Element `i` is on exactly when the sum of its pushes from the
plates and from the earlier elements is at least `goal i`. -/
structure Chain (n k : Nat) where
  pull : Fin k → Fin n → Int
  link : Fin k → Fin k → Int
  goal : Fin k → Int

/-- The push on an element. Only earlier elements count. -/
def Chain.push (C : Chain n k) (x : Fin n → Bool) (m : Fin k → Bool) (i : Fin k) : Int :=
  sum (fun j => C.pull i j * bit (x j)) +
    sum fun j => if j.val < i.val then C.link i j * bit (m j) else 0

/-- `m` is what the chain shows for the plates `x`. -/
def Chain.Shows (C : Chain n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ i, m i = true ↔ C.goal i ≤ C.push x m i

theorem Chain.push_early (C : Chain n k) (x : Fin n → Bool) {m m' : Fin k → Bool} (i : Fin k)
    (h : ∀ j : Fin k, j.val < i.val → m j = m' j) : C.push x m i = C.push x m' i := by
  unfold Chain.push
  congr 2
  funext j
  split
  · rename_i lt; rw [h j lt]
  · rfl

/-- A chain shows one thing only. -/
theorem Chain.one (C : Chain n k) {x : Fin n → Bool} {m m' : Fin k → Bool} (h : C.Shows x m)
    (h' : C.Shows x m') : m = m' := by
  have go : ∀ t, ∀ i : Fin k, i.val < t → m i = m' i := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi
      have e := C.push_early x (m := m) (m' := m') i fun j hj => ih j (by omega)
      have a := h i
      have b := h' i
      rw [e] at a
      exact Bool.eq_iff_iff.2 (a.trans b.symm)
  exact funext fun i => go (i.val + 1) i (by omega)

/-! #### Falling strength -/

theorem bit_abs (b : Bool) (c : Int) : (c * bit b).natAbs ≤ c.natAbs := by
  cases b <;> simp [bit]

theorem sum_abs : ∀ {n : Nat} (f : Fin n → Int),
    ((sum f).natAbs : Int) ≤ sum fun i => ((f i).natAbs : Int)
  | 0, _ => by simp [sum]
  | n + 1, f => by
    have := sum_abs fun i : Fin n => f i.succ
    simp only [sum]
    omega

/-- More than twice all links together. -/
def Chain.step (C : Chain n k) : Int :=
  1 + 2 * sum fun i => sum fun j => ((C.link i j).natAbs : Int)

theorem Chain.step_pos (C : Chain n k) : 1 ≤ C.step := by
  have : 0 ≤ sum fun i => sum fun j => ((C.link i j).natAbs : Int) :=
    sum_nonneg fun i => sum_nonneg fun j => by omega
  unfold Chain.step
  omega

/-- The strength of magnet `i`. Earlier magnets are much stronger. -/
def Chain.strength (C : Chain n k) (i : Fin k) : Int := C.step ^ (k - 1 - i.val)

theorem pow_pos' {a : Int} (h : 1 ≤ a) (t : Nat) : 1 ≤ a ^ t := by
  induction t with
  | zero => exact Int.le_refl _
  | succ t ih =>
    rw [Int.pow_succ]
    have := Int.mul_le_mul ih h (by omega) (by omega)
    omega

theorem pow_mono {a : Int} (h : 1 ≤ a) {s t : Nat} (le : s ≤ t) : a ^ s ≤ a ^ t := by
  obtain ⟨d, rfl⟩ := Nat.le.dest le
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih =>
    have ih := ih (by omega)
    rw [← Nat.add_assoc, Int.pow_succ]
    have p := pow_pos' h (s + d)
    have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ a ^ (s + d) by omega)
    omega

/-- The board of a chain. A link becomes a push both ways, and its strength is that of the later
magnet. So a magnet hardly feels the later ones. -/
def Chain.board (C : Chain n k) : Board n k where
  pull i j := 2 * C.strength i * C.pull i j
  pair i j := if j.val < i.val then 2 * C.strength i * C.link i j
    else if i.val < j.val then 2 * C.strength j * C.link j i else 0
  up i := C.strength i * (2 * C.goal i - 1)
  down i := C.strength i * (2 * C.goal i - 1)
  equal i j := by
    show (if j.val < i.val then _ else _) = if i.val < j.val then _ else _
    by_cases a : j.val < i.val
    · rw [if_pos a, if_neg (by omega), if_pos a]
    · by_cases b : i.val < j.val
      · rw [if_neg a, if_pos b, if_pos b]
      · rw [if_neg a, if_neg b, if_neg b, if_neg a]
  own i := by
    show (if i.val < i.val then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega)]
  gap _ := Int.le_refl _

/-- The push on a magnet of the board is the push in the chain times its strength, and a rest that
is smaller than the strength. -/
theorem Chain.board_push (C : Chain n k) (x : Fin n → Bool) (m : Fin k → Bool) (i : Fin k) :
    ∃ r : Int, r.natAbs < C.strength i ∧
      C.board.push x m i = C.strength i * (2 * C.push x m i) + r := by
  refine ⟨sum fun j => if i.val < j.val then 2 * C.strength j * C.link j i * bit (m j) else 0,
    ?_, ?_⟩
  · by_cases last : k - 1 - i.val = 0
    · have e : (fun j : Fin k => if i.val < j.val then 2 * C.strength j * C.link j i * bit (m j)
          else 0) = fun _ => 0 := by
        funext j
        rw [if_neg (by omega)]
      rw [e, sum_zero]
      unfold Chain.strength
      rw [last]
      show ((Int.natAbs 0 : Nat) : Int) < 1
      decide
    · have pos := C.step_pos
      let b := C.step ^ (k - 1 - i.val - 1)
      have bpos : 1 ≤ b := pow_pos' pos _
      have top : C.strength i = b * C.step := by
        unfold Chain.strength
        rw [← Int.pow_succ]
        congr 1
        omega
      have each : ∀ j : Fin k, (((if i.val < j.val then 2 * C.strength j * C.link j i * bit (m j)
          else 0 : Int)).natAbs : Int) ≤ b * (2 * ((C.link j i).natAbs : Int)) := by
        intro j
        split
        · rename_i lt
          have s1 : C.strength j ≤ b := pow_mono pos (by omega)
          have s0 : 1 ≤ C.strength j := pow_pos' pos _
          have h1 := bit_abs (m j) (2 * C.strength j * C.link j i)
          have h2 : ((2 * C.strength j * C.link j i).natAbs : Int) =
              C.strength j * (2 * ((C.link j i).natAbs : Int)) := by
            rw [Int.natAbs_mul, Int.ofNat_mul, Int.natAbs_mul, Int.ofNat_mul,
              Int.natAbs_of_nonneg (show 0 ≤ C.strength j by omega)]
            show 2 * C.strength j * _ = _
            rw [Int.mul_comm 2, Int.mul_assoc]
          have h3 := Int.mul_le_mul_of_nonneg_right s1
            (show 0 ≤ 2 * ((C.link j i).natAbs : Int) by omega)
          omega
        · exact Int.mul_nonneg (by omega) (by omega)
      have t := Int.le_trans (sum_abs _) (sum_le each)
      rw [sum_mul, sum_mul] at t
      have column : sum (fun j => ((C.link j i).natAbs : Int)) ≤
          sum fun i => sum fun j => ((C.link i j).natAbs : Int) :=
        sum_le fun j => le_sum (f := fun l => ((C.link j l).natAbs : Int)) (fun l => by
          show (0 : Int) ≤ ((C.link j l).natAbs : Int); omega) i
      have small : 2 * sum (fun j => ((C.link j i).natAbs : Int)) ≤ C.step - 1 := by
        unfold Chain.step
        omega
      have := Int.mul_le_mul_of_nonneg_left small (show 0 ≤ b by omega)
      rw [Int.mul_sub, ← top] at this
      have same : b * (2 * sum fun j => ((C.link j i).natAbs : Int)) =
          C.step ^ (k - 1 - i.val - 1) * (2 * sum fun j => ((C.link j i).natAbs : Int)) := rfl
      omega
  · unfold Board.push Chain.push
    have plates : sum (fun j => C.board.pull i j * bit (x j)) =
        2 * C.strength i * sum fun j => C.pull i j * bit (x j) := by
      rw [← sum_mul]
      congr 1
      funext j
      show 2 * C.strength i * C.pull i j * _ = _
      rw [Int.mul_assoc]
    have pairs : sum (fun j => C.board.pair i j * bit (m j)) =
        2 * C.strength i * sum (fun j => if j.val < i.val then C.link i j * bit (m j) else 0) +
        sum fun j => if i.val < j.val then 2 * C.strength j * C.link j i * bit (m j) else 0 := by
      rw [← sum_mul, ← sum_add]
      congr 1
      funext j
      show (if j.val < i.val then 2 * C.strength i * C.link i j
        else if i.val < j.val then 2 * C.strength j * C.link j i else 0) * bit (m j) = _
      by_cases a : j.val < i.val
      · rw [if_pos a, if_pos a, if_neg (by omega), Int.add_zero, Int.mul_assoc]
      · rw [if_neg a, if_neg a]
        split <;> simp
    rw [plates, pairs, ← Int.add_assoc, ← Int.mul_add, Int.mul_comm 2, Int.mul_assoc]

/-- **Falling strength.** The magnets of the board rest exactly when they show what the chain
shows, although every push works both ways. -/
theorem Chain.rest_iff (C : Chain n k) (x : Fin n → Bool) (m : Fin k → Bool) :
    C.board.Rest x m ↔ C.Shows x m := by
  have key : ∀ i, C.board.up i ≤ C.board.push x m i ↔ C.goal i ≤ C.push x m i := by
    intro i
    obtain ⟨r, hr, e⟩ := C.board_push x m i
    have s : 1 ≤ C.strength i := pow_pos' C.step_pos _
    rw [e]
    show C.strength i * (2 * C.goal i - 1) ≤ _ ↔ _
    constructor
    · intro h
      refine Int.not_lt.1 fun lt => ?_
      have := Int.mul_le_mul_of_nonneg_left
        (show 2 * C.push x m i ≤ 2 * C.goal i - 1 - 1 by omega) (show 0 ≤ C.strength i by omega)
      rw [Int.mul_sub _ _ 1, Int.mul_one] at this
      omega
    · intro h
      have := Int.mul_le_mul_of_nonneg_left
        (show 2 * C.goal i - 1 + 1 ≤ 2 * C.push x m i by omega) (show 0 ≤ C.strength i by omega)
      rw [Int.mul_add _ _ 1, Int.mul_one] at this
      omega
  have down : ∀ i, C.board.down i = C.board.up i := fun _ => rfl
  refine forall_congr' fun i => ?_
  rw [← key i]
  unfold Board.Wants
  rw [down]
  cases m i <;> simp <;> omega

/-- So the plates alone decide what the magnets show, in any order of the flips. -/
theorem Chain.settles (C : Chain n k) (x : Fin n → Bool) :
    ∃ m, C.Shows x m ∧ ∀ s c m', C.board.Settle x s c m' → C.board.Rest x m' → m' = m := by
  obtain ⟨_, m, _, r⟩ := comes_to_rest C.board x (all false)
  have h := (C.rest_iff x m).1 r
  exact ⟨m, h, fun _ _ m' _ r' => C.one ((C.rest_iff x m').1 r') h⟩

/-! ### Odd or even -/

/-- The number of plates that are in. -/
def count (x : Fin n → Bool) : Int := sum fun j => bit (x j)

/-- The last magnet of the chain is on exactly when the number of plates that are in is odd. -/
def Chain.Odd (C : Chain n (k + 1)) : Prop :=
  ∀ x m, C.Shows x m → (m (Fin.last k) = true ↔ count x % 2 = 1)

theorem count_bounds : ∀ {n : Nat} (x : Fin n → Bool), 0 ≤ count x ∧ count x ≤ n
  | 0, _ => ⟨Int.le_refl _, Int.le_refl _⟩
  | n + 1, x => by
    have h := count_bounds fun i => x i.succ
    have a := bit_nonneg (x 0)
    have b := bit_le (x 0)
    have e : count x = bit (x 0) + count fun i => x i.succ := rfl
    rw [e]
    omega

/-- The sum over the places before `t`. -/
def before (f : Fin k → Int) (t : Nat) : Int := sum fun j => if j.val < t then f j else 0

theorem before_zero (f : Fin k → Int) : before f 0 = 0 := by
  have e : (fun j : Fin k => if j.val < 0 then f j else 0) = fun _ => 0 := by
    funext j; rw [if_neg (by omega)]
  unfold before
  rw [e, sum_zero]

theorem before_succ (f : Fin k → Int) (i : Fin k) :
    before f (i.val + 1) = before f i.val + f i := by
  unfold before
  rw [sum_change (f := fun j : Fin k => if j.val < i.val then f j else 0) i fun j hj => by
    have : j.val ≠ i.val := fun e => hj (Fin.ext e)
    show _ = if j.val < i.val then f j else 0
    by_cases h : j.val < i.val
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]]
  rw [if_pos (by omega), if_neg (by omega)]
  omega

/-- The chain that takes off the largest powers of two first. -/
def halver (n k : Nat) : Chain n (k + 1) where
  pull _ _ := 1
  link _ j := -2 ^ (k - j.val)
  goal i := 2 ^ (k - i.val)

theorem halver_push (x : Fin n → Bool) (m : Fin (k + 1) → Bool) (i : Fin (k + 1)) :
    (halver n k).push x m i =
      count x - before (fun j => 2 ^ (k - j.val) * bit (m j)) i.val := by
  unfold Chain.push before count
  rw [Int.sub_eq_add_neg, ← sum_neg]
  congr 2
  · funext j; show 1 * _ = _; rw [Int.one_mul]
  · funext j
    show (if j.val < i.val then -2 ^ (k - j.val) * bit (m j) else 0) = _
    split
    · rw [Int.neg_mul]
    · rfl

theorem halver_odd (small : n < 2 ^ (k + 1)) : (halver n k).Odd := by
  intro x m shows'
  let f : Fin (k + 1) → Int := fun j => 2 ^ (k - j.val) * bit (m j)
  have go : ∀ t, t ≤ k → 0 ≤ count x - before f t ∧ count x - before f t < 2 ^ (k + 1 - t) ∧
      (count x - before f t) % 2 = count x % 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      have b := count_bounds x
      have c : (n : Int) < 2 ^ (k + 1) := by
        have := Int.ofNat_lt.2 small
        rw [Int.natCast_pow] at this
        exact this
      rw [before_zero, Int.sub_zero]
      exact ⟨b.1, by rw [Nat.sub_zero]; omega, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨a, b, c⟩ := ih (by omega)
      let i : Fin (k + 1) := ⟨t, by omega⟩
      have h := shows' i
      rw [halver_push] at h
      have h : m i = true ↔ 2 ^ (k - t) ≤ count x - before f t := h
      have s : before f (t + 1) = before f t + 2 ^ (k - t) * bit (m i) := before_succ f i
      have p : (2 : Int) ^ (k + 1 - t) = 2 ^ (k - t) * 2 := by
        rw [← Int.pow_succ]; congr 1; omega
      have p' : (2 : Int) ^ (k - t) = 2 ^ (k - (t + 1)) * 2 := by
        rw [← Int.pow_succ]; congr 1; omega
      have e : k + 1 - (t + 1) = k - t := by omega
      rw [s, e]
      rw [p] at b
      cases c' : m i with
      | true =>
        have h := h.1 c'
        simp only [bit, if_true, Int.mul_one]
        omega
      | false =>
        have h : ¬ 2 ^ (k - t) ≤ count x - before f t := fun q => by
          rw [h.2 q] at c'; exact absurd c' (by decide)
        simp [bit]
        omega
  obtain ⟨a, b, c⟩ := go k (Nat.le_refl _)
  have h := shows' (Fin.last k)
  rw [halver_push] at h
  have h : m (Fin.last k) = true ↔ 2 ^ (k - k) ≤ count x - before f k := h
  rw [Nat.sub_self] at h
  have e : k + 1 - k = 1 := by omega
  rw [e] at b
  have b : count x - before f k < 2 := b
  have h : m (Fin.last k) = true ↔ 1 ≤ count x - before f k := h
  rw [h]
  omega

/-! #### No chain can do with fewer -/

/-- One plate is put in the place `b`. -/
def put (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else x j

theorem put_self (x : Fin n → Bool) (i : Fin n) (b : Bool) : put x i b i = b := if_pos rfl

theorem put_other (x : Fin n → Bool) {i j : Fin n} (b : Bool) (h : j ≠ i) : put x i b j = x j :=
  if_neg h

/-- The push of the plates. -/
def weigh (a : Fin n → Int) (x : Fin n → Bool) : Int := sum fun j => a j * bit (x j)

theorem weigh_put (a : Fin n → Int) (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    weigh a (put x i b) = weigh a x + (a i * bit b - a i * bit (x i)) := by
  unfold weigh
  rw [sum_change (f := fun j => a j * bit (x j)) i fun j hj => by rw [put_other x b hj], put_self]

/-- `x` and `z` agree on all plates that are not free. -/
def Agree (free : List (Fin n)) (z x : Fin n → Bool) : Prop := ∀ j, j ∉ free → x j = z j

/-- What the halving gives: half of the free plates can be held such that the others can't bring
the push below `V`, and they can be held such that the others can't bring it above `V`. -/
def Halved (a : Fin n → Int) (free : List (Fin n)) (z : Fin n → Bool) : Prop :=
  ∃ (rest : List (Fin n)) (high low : Fin n → Bool) (V : Int), rest.Nodup ∧
    (∀ j, j ∈ rest → j ∈ free) ∧ free.length ≤ 2 * rest.length + 1 ∧ Agree free z high ∧
    Agree free z low ∧ (∀ x, Agree rest high x → V ≤ weigh a x) ∧
    ∀ x, Agree rest low x → weigh a x ≤ V

theorem some_or (c : Int) (b : Bool) : c * bit b = 0 ∨ c * bit b = c := by
  cases b <;> simp [bit]

/-- Two more plates. The heavier one is held and the lighter one stays free. -/
theorem halve_two {a : Fin n → Int} {free : List (Fin n)} {z : Fin n → Bool} (h : Halved a free z)
    {i j : Fin n} {more : List (Fin n)} (ne : i ≠ j) (hi : i ∉ free) (hj : j ∉ free)
    (heavy : (a j).natAbs ≤ (a i).natAbs) (sub : ∀ l, l ∈ more ↔ l = i ∨ l = j ∨ l ∈ free)
    (len : more.length = free.length + 2) : Halved a more z := by
  obtain ⟨rest, high, low, V, nd, inside, long, hz, lz, up, down⟩ := h
  have irest : i ∉ rest := fun h => hi (inside i h)
  have jrest : j ∉ rest := fun h => hj (inside j h)
  -- the state with both plates put back
  have back : ∀ (w x : Fin n → Bool) (b : Bool), Agree free z w → Agree (j :: rest) (put w i b) x →
      Agree rest w (put (put x i (z i)) j (z j)) ∧ x i = b := by
    intro w x b wz hx
    refine ⟨fun l hl => ?_, ?_⟩
    · by_cases lj : l = j
      · rw [lj, put_self, wz j hj]
      · rw [put_other _ _ lj]
        by_cases li : l = i
        · rw [li, put_self, wz i hi]
        · rw [put_other _ _ li, hx l (by simp [lj, hl]), put_other _ _ li]
    · rw [hx i (by simp [ne, irest]), put_self]
  have change : ∀ x, weigh a (put (put x i (z i)) j (z j)) = weigh a x +
      (a i * bit (z i) - a i * bit (x i)) + (a j * bit (z j) - a j * bit (x j)) := by
    intro x
    rw [weigh_put, weigh_put, put_other _ _ (Ne.symm ne)]
  have agree : ∀ (w : Fin n → Bool) b, Agree free z w → Agree more z (put w i b) := by
    intro w b wz l hl
    have hl := fun c => hl ((sub l).2 c)
    rw [put_other _ _ fun e => hl (.inl e)]
    exact wz l fun c => hl (.inr (.inr c))
  refine ⟨j :: rest, put high i (decide (0 < a i)), put low i (decide (a i < 0)),
    V - a i * bit (z i) - a j * bit (z j) + (if 0 < a i then a i else 0) +
      (if 0 < a j then 0 else a j), List.nodup_cons.2 ⟨jrest, nd⟩, ?_, ?_, agree _ _ hz,
      agree _ _ lz, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.1 hl with e | e
    · exact (sub l).2 (.inr (.inl e))
    · exact (sub l).2 (.inr (.inr (inside l e)))
  · rw [List.length_cons]; omega
  · intro x hx
    obtain ⟨ag, xi⟩ := back _ _ _ hz hx
    have u := up _ ag
    rw [change, xi] at u
    generalize a i * bit (z i) = p at u ⊢
    generalize a j * bit (z j) = q at u ⊢
    have w := some_or (a j) (x j)
    generalize a j * bit (x j) = r at u w
    by_cases c : 0 < a i <;> by_cases d : 0 < a j <;> simp [bit, c, d] at u ⊢ <;> omega
  · intro x hx
    obtain ⟨ag, xi⟩ := back _ _ _ lz hx
    have u := down _ ag
    rw [change, xi] at u
    generalize a i * bit (z i) = p at u ⊢
    generalize a j * bit (z j) = q at u ⊢
    have w := some_or (a j) (x j)
    generalize a j * bit (x j) = r at u w
    by_cases c : 0 < a i <;> by_cases c' : a i < 0 <;> by_cases d : 0 < a j <;>
      simp [bit, c, c', d] at u ⊢ <;> omega

theorem agree_nil {z x : Fin n → Bool} (h : Agree [] z x) : x = z :=
  funext fun j => h j (List.not_mem_nil j)

theorem halve (a : Fin n → Int) (z : Fin n → Bool) :
    ∀ free : List (Fin n), free.Nodup → Halved a free z
  | [], _ => ⟨[], z, z, weigh a z, List.nodup_nil, fun _ h => h, by simp, fun _ _ => rfl,
      fun _ _ => rfl, fun x h => by rw [agree_nil h]; exact Int.le_refl _,
      fun x h => by rw [agree_nil h]; exact Int.le_refl _⟩
  | [i], _ => by
    have ag : ∀ b, Agree [i] z (put z i b) := fun b j hj => put_other _ _ (by simpa using hj)
    refine ⟨[], put z i (decide (0 < a i)), put z i (decide (a i < 0)),
      weigh a (put z i (decide (0 < a i))), List.nodup_nil, by simp, by simp, ag _, ag _,
      fun x h => by rw [agree_nil h]; exact Int.le_refl _, fun x h => ?_⟩
    rw [agree_nil h, weigh_put, weigh_put]
    by_cases c : 0 < a i <;> by_cases c' : a i < 0 <;> simp [bit, c, c'] <;> omega
  | i :: j :: free, nd => by
    obtain ⟨hi, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    have ih := halve a z free nd
    have ne : i ≠ j := fun e => hi (by rw [e]; exact List.mem_cons_self _ _)
    have hi : i ∉ free := fun h => hi (List.mem_cons_of_mem _ h)
    by_cases heavy : (a j).natAbs ≤ (a i).natAbs
    · exact halve_two ih ne hi hj heavy (fun l => by simp) rfl
    · exact halve_two ih ne.symm hj hi (by omega)
        (fun l => by simp only [List.mem_cons]; exact or_left_comm) rfl

/-- All plates in a list. -/
def places : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (places n).map Fin.succ

theorem places_length : ∀ n, (places n).length = n
  | 0 => rfl
  | n + 1 => by rw [places, List.length_cons, List.length_map, places_length]

theorem places_nodup : ∀ n, (places n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
    · obtain ⟨j, _, e⟩ := List.mem_map.1 h
      exact Fin.succ_ne_zero j e
    · refine List.pairwise_map.2 ((places_nodup n).imp fun h e => h (Fin.succ_inj.1 e))

/-- Every magnet costs at most half of the free plates. -/
theorem Chain.stuck (C : Chain n k) : ∀ t, t ≤ k → ∃ (free : List (Fin n)) (z : Fin n → Bool)
    (v : Fin k → Bool), free.Nodup ∧ n + 1 ≤ (free.length + 1) * 2 ^ t ∧
      ∀ x m, Agree free z x → C.Shows x m → ∀ i : Fin k, i.val < t → m i = v i := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨places n, all false, all false, places_nodup n, by rw [places_length]; simp,
      fun _ _ _ _ i hi => by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨free, z, v, nd, long, fixed⟩ := ih (by omega)
    let g : Fin k := ⟨t, by omega⟩
    obtain ⟨rest, high, low, V, nd', inside, half, hz, lz, up, down⟩ := halve (C.pull g) z free nd
    let c : Int := sum fun j => if j.val < g.val then C.link g j * bit (v j) else 0
    have back : ∀ w x, Agree free z w → Agree rest w x → Agree free z x := fun w x wz h j hj =>
      (h j fun c => hj (inside j c)).trans (wz j hj)
    have value : ∀ x m, Agree free z x → C.Shows x m → C.push x m g = weigh (C.pull g) x + c :=
      fun x m hx hm => C.push_early x g fun j hj => fixed x m hx hm j hj
    have size : n + 1 ≤ (rest.length + 1) * 2 ^ (t + 1) := by
      have : (free.length + 1) * 2 ^ t ≤ ((rest.length + 1) * 2) * 2 ^ t :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t), ← Nat.mul_assoc]
      omega
    have finish : ∀ (w : Fin n → Bool) (b : Bool), Agree free z w →
        (∀ x m, Agree rest w x → C.Shows x m → m g = b) →
        ∃ (free : List (Fin n)) (z : Fin n → Bool) (v : Fin k → Bool), free.Nodup ∧
          n + 1 ≤ (free.length + 1) * 2 ^ (t + 1) ∧
          ∀ x m, Agree free z x → C.Shows x m → ∀ i : Fin k, i.val < t + 1 → m i = v i := by
      intro w b wz h
      refine ⟨rest, w, fun i => if i.val < t then v i else b, nd', size, fun x m hx hm i hi => ?_⟩
      by_cases lt : i.val < t
      · show _ = if i.val < t then v i else b
        rw [if_pos lt]
        exact fixed x m (back _ _ wz hx) hm i lt
      · show _ = if i.val < t then v i else b
        rw [if_neg lt]
        have e : i = g := Fin.ext (by show i.val = t; omega)
        rw [e]
        exact h x m hx hm
    by_cases c' : C.goal g ≤ V + c
    · refine finish high true hz fun x m hx hm => (hm g).2 ?_
      rw [value x m (back _ _ hz hx) hm]
      have := up x hx
      omega
    · refine finish low false lz fun x m hx hm => ?_
      cases e : m g with
      | false => rfl
      | true =>
        have h := (hm g).1 e
        rw [value x m (back _ _ lz hx) hm] at h
        have := down x hx
        omega

theorem Chain.Odd.small {C : Chain n (k + 1)} (odd : C.Odd) : n < 2 ^ (k + 1) := by
  obtain ⟨free, z, v, _, long, fixed⟩ := C.stuck (k + 1) (Nat.le_refl _)
  cases free with
  | nil => simp at long; omega
  | cons i free =>
    exfalso
    obtain ⟨m, hm, _⟩ := C.settles z
    obtain ⟨m', hm', _⟩ := C.settles (put z i (!z i))
    have e := fixed z m (fun _ _ => rfl) hm (Fin.last k) (by simp)
    have e' := fixed _ m' (fun j hj => put_other _ _ fun e => hj (by simp [e])) hm' (Fin.last k)
      (by simp)
    have a := odd z m hm
    have b := odd _ m' hm'
    have one : count (put z i (!z i)) = count z + (1 - 2 * bit (z i)) := by
      have := weigh_put (fun _ => 1) z i (!z i)
      unfold weigh at this
      simp only [Int.one_mul] at this
      unfold count
      rw [this, bit_flip]
      omega
    rw [e] at a
    rw [e', a, one] at b
    cases z i <;> simp [bit] at b <;> omega

/-- **Counting plates with magnets.** A chain of `k + 1` magnets whose last magnet shows whether an
odd number of `n` plates is in exists exactly when `n` is smaller than `2 ^ (k + 1)`. -/
theorem odd_iff : (∃ C : Chain n (k + 1), C.Odd) ↔ n < 2 ^ (k + 1) :=
  ⟨fun ⟨_, odd⟩ => odd.small, fun h => ⟨_, halver_odd h⟩⟩

/-- The same as a board on which every push works both ways. From every state and in every order
the magnets settle such that the last one shows odd or even. -/
theorem odd_board (h : n < 2 ^ (k + 1)) : ∃ B : Board n (k + 1), ∀ x s c m, B.Settle x s c m →
    B.Rest x m → (m (Fin.last k) = true ↔ count x % 2 = 1) :=
  ⟨(halver n k).board, fun x _ _ m _ r => halver_odd h x m ((Chain.rest_iff _ x m).1 r)⟩

end Magnets

#print axioms Magnets.Chain.rest_iff
#print axioms Magnets.Chain.settles
#print axioms Magnets.odd_iff
#print axioms Magnets.odd_board
