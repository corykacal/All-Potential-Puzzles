-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import C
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

end Magnets
