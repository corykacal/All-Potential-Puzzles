-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
namespace Magnets
open Motion

/-! ### Sums -/

/-- The sum of finitely many numbers. -/
def sum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sum fun i => f i.succ

theorem sum_zero : ∀ {n : Nat}, sum (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by rw [sum, sum_zero (n := n)]; rfl

theorem sum_add : ∀ {n : Nat} (f g : Fin n → Int), sum (fun i => f i + g i) = sum f + sum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sum]
    rw [sum_add (fun i => f i.succ) fun i => g i.succ]
    omega

theorem sum_neg : ∀ {n : Nat} (f : Fin n → Int), sum (fun i => -f i) = -sum f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sum]
    rw [sum_neg fun i => f i.succ]
    omega

theorem sum_mul : ∀ {n : Nat} (c : Int) (f : Fin n → Int), sum (fun i => c * f i) = c * sum f
  | 0, c, _ => by simp [sum]
  | n + 1, c, f => by
    simp only [sum]
    rw [sum_mul c fun i => f i.succ, Int.mul_add]

theorem sum_le : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i ≤ g i) → sum f ≤ sum g
  | 0, _, _, _ => Int.le_refl _
  | n + 1, f, g, h => by
    have a := h 0
    have b := sum_le fun i : Fin n => h i.succ
    simp only [sum]
    omega

theorem sum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f := by
  have := sum_le h
  rwa [sum_zero] at this

/-- One member of a sum of numbers that are at least zero. -/
theorem le_sum : ∀ {n : Nat} {f : Fin n → Int}, (∀ i, 0 ≤ f i) → ∀ i, f i ≤ sum f
  | 0, _, _, i => i.elim0
  | n + 1, f, h, i => by
    have a := h 0
    have b : 0 ≤ sum fun i : Fin n => f i.succ := sum_nonneg fun i => h i.succ
    simp only [sum]
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · have := le_sum (fun i : Fin n => h i.succ) j
      omega

/-- A sum with a single member that counts. -/
theorem sum_one : ∀ {n : Nat} (i : Fin n) (c : Int), sum (fun j => if j = i then c else 0) = c
  | 0, i, _ => i.elim0
  | n + 1, i, c => by
    simp only [sum]
    refine Fin.cases ?_ (fun j => ?_) i
    · have e : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then c else 0) = fun _ => 0 := by
        funext j
        rw [if_neg (Fin.succ_ne_zero j)]
      rw [e, sum_zero, if_pos rfl, Int.add_zero]
    · have e : (fun l : Fin n => if l.succ = j.succ then c else 0) =
          fun l => if l = j then c else 0 := by
        funext l
        simp only [Fin.succ_inj]
      rw [e, sum_one j c, if_neg (fun h => Fin.succ_ne_zero j h.symm), Int.zero_add]

theorem sum_swap : ∀ {n m : Nat} (f : Fin n → Fin m → Int),
    sum (fun i => sum fun j => f i j) = sum fun j => sum fun i => f i j
  | 0, m, f => by
    simp only [sum]
    exact sum_zero.symm
  | n + 1, m, f => by
    simp only [sum]
    rw [sum_swap fun i : Fin n => f i.succ, ← sum_add]

/-- Two sums that differ in one member. -/
theorem sum_change {n : Nat} {f g : Fin n → Int} (i : Fin n) (h : ∀ j, j ≠ i → g j = f j) :
    sum g = sum f + (g i - f i) := by
  have e : g = fun j => f j + if j = i then g i - f i else 0 := by
    funext j
    by_cases hj : j = i
    · rw [if_pos hj, hj]; omega
    · rw [if_neg hj, h j hj]; omega
  rw [e, sum_add, sum_one]
  simp
  omega

/-- A place as a number: 1 for on and 0 for off. -/
def bit (b : Bool) : Int := if b then 1 else 0

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> decide

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

/-! ### Boards with plates and magnets -/

variable {n k : Nat}

/-- A board with `n` plates, which the hand moves, and `k` hidden magnets with two places each.
Every part is on or off. `pull i j` is the push that plate `j` gives to magnet `i` while it is on,
and `pair i j` is the push between two magnets while both are on. Action equals reaction, so
`pair` is symmetric. A magnet goes on when the sum of all pushes is at least `up`. It goes off when
the sum is below `down`. Between the two it stays where it is. -/
structure Board (n k : Nat) where
  pull : Fin k → Fin n → Int
  pair : Fin k → Fin k → Int
  up : Fin k → Int
  down : Fin k → Int
  equal : ∀ i j, pair i j = pair j i
  own : ∀ i, pair i i = 0
  gap : ∀ i, down i ≤ up i

/-- The sum of all pushes on the magnet `i`. -/
def Board.push (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) (i : Fin k) : Int :=
  sum (fun j => B.pull i j * bit (x j)) + sum fun j => B.pair i j * bit (m j)

/-- The magnet `i` is pushed over to its other place. -/
def Board.Wants (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) (i : Fin k) : Prop :=
  (m i = false ∧ B.up i ≤ B.push x m i) ∨ (m i = true ∧ B.push x m i < B.down i)

/-- Nothing wants to flip. -/
def Board.Rest (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ i, ¬ B.Wants x m i

/-- One part changes its place. -/
def flip (m : Fin k → Bool) (i : Fin k) : Fin k → Bool := fun j => if j = i then !m i else m j

theorem flip_self (m : Fin k → Bool) (i : Fin k) : flip m i i = !m i := if_pos rfl

theorem flip_other (m : Fin k → Bool) {i j : Fin k} (h : j ≠ i) : flip m i j = m j := if_neg h

/-- The magnets settle while the plates stand still. One magnet that is pushed over flips after the
other, in any order. The number counts the flips. -/
inductive Board.Settle (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) :
    Nat → (Fin k → Bool) → Prop
  | stay : B.Settle x m 0 m
  | flip {c m' i} : B.Settle x m c m' → B.Wants x m' i → B.Settle x m (c + 1) (flip m' i)

/-! ### Settling ends -/

/-- Twice the energy of the board. -/
def Board.energy (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Int :=
  sum fun i => bit (m i) *
    (B.up i + B.down i - 1 - 2 * sum (fun j => B.pull i j * bit (x j)) -
      sum fun j => B.pair i j * bit (m j))

theorem bit_flip (b : Bool) : bit (!b) = 1 - bit b := by cases b <;> rfl

/-- How the energy changes with one flip. -/
theorem energy_flip (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) (i : Fin k) :
    B.energy x (flip m i) = B.energy x m +
      (1 - 2 * bit (m i)) * (B.up i + B.down i - 1 - 2 * B.push x m i) := by
  -- the pairs, before and after
  have inner : ∀ l, sum (fun j => B.pair l j * bit (flip m i j)) =
      sum (fun j => B.pair l j * bit (m j)) + B.pair l i * (1 - 2 * bit (m i)) := by
    intro l
    rw [sum_change (f := fun j => B.pair l j * bit (m j)) i fun j hj => by
      simp only [flip_other m hj]]
    simp only [flip_self, bit_flip, ← Int.mul_sub]
    congr 2
    omega
  have outer : sum (fun l => bit (m l) * (B.pair l i * (1 - 2 * bit (m i)))) =
      (1 - 2 * bit (m i)) * sum fun j => B.pair i j * bit (m j) := by
    rw [← sum_mul]
    congr 1
    funext l
    rw [B.equal l i, Int.mul_comm (bit (m l)), Int.mul_right_comm, Int.mul_comm]
  unfold Board.energy
  rw [sum_change (f := fun l => bit (m l) * (B.up l + B.down l - 1 -
      2 * sum (fun j => B.pull l j * bit (x j)) - sum fun j => B.pair l j * bit (flip m i j))) i
    fun j hj => by simp only [flip_other m hj]]
  have split : sum (fun l => bit (m l) * (B.up l + B.down l - 1 -
      2 * sum (fun j => B.pull l j * bit (x j)) - sum fun j => B.pair l j * bit (flip m i j))) =
      B.energy x m - (1 - 2 * bit (m i)) * sum fun j => B.pair i j * bit (m j) := by
    rw [← outer, Int.sub_eq_add_neg, ← sum_neg]
    unfold Board.energy
    rw [← sum_add]
    congr 1
    funext l
    rw [inner l, ← Int.sub_sub, Int.mul_sub, Int.sub_eq_add_neg]
  rw [split]
  simp only [flip_self, bit_flip, inner, B.own, Int.zero_mul, Int.add_zero]
  unfold Board.push Board.energy
  generalize sum (fun j => B.pair i j * bit (m j)) = p
  generalize sum (fun j => B.pull i j * bit (x j)) = q
  generalize sum (fun i => bit (m i) * (B.up i + B.down i - 1 -
    2 * sum (fun j => B.pull i j * bit (x j)) - sum fun j => B.pair i j * bit (m j))) = e
  cases m i <;> simp [bit] <;> omega

/-- **Every flip costs energy.** -/
theorem energy_falls {B : Board n k} {x : Fin n → Bool} {m : Fin k → Bool} {i : Fin k}
    (h : B.Wants x m i) : B.energy x (flip m i) < B.energy x m := by
  rw [energy_flip]
  have g := B.gap i
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> simp only [bit] <;> simp <;> omega

theorem Board.Settle.energy {B : Board n k} {x : Fin n → Bool} {m m' : Fin k → Bool} {c : Nat}
    (p : B.Settle x m c m') : B.energy x m' + c ≤ B.energy x m := by
  induction p with
  | stay => simp
  | flip _ h ih =>
    have := energy_falls h
    omega

/-- **Settling never comes back.** While the plates stand still no state is seen twice. -/
theorem no_loop {B : Board n k} {x : Fin n → Bool} {m : Fin k → Bool} {c : Nat}
    (p : B.Settle x m c m) : c = 0 := by
  have := p.energy
  omega

theorem term_low (b : Bool) (c : Int) : -(c.natAbs : Int) ≤ bit b * c := by
  cases b <;> simp only [bit] <;> simp <;> omega

/-- The energy can't fall below this. -/
def Board.floor (B : Board n k) (x : Fin n → Bool) : Int :=
  sum fun i => -((B.up i + B.down i - 1 - 2 * sum fun j => B.pull i j * bit (x j)).natAbs : Int) -
    sum fun j => ((B.pair i j).natAbs : Int)

theorem energy_floor (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) :
    B.floor x ≤ B.energy x m := by
  refine sum_le fun i => ?_
  have a : sum (fun j => B.pair i j * bit (m j)) ≤ sum fun j => ((B.pair i j).natAbs : Int) :=
    sum_le fun j => by cases m j <;> simp only [bit] <;> simp <;> omega
  have b : 0 ≤ sum fun j => ((B.pair i j).natAbs : Int) := sum_nonneg fun j => by omega
  generalize B.up i + B.down i - 1 - 2 * sum (fun j => B.pull i j * bit (x j)) = c
  revert a b
  generalize sum (fun j => B.pair i j * bit (m j)) = p
  generalize sum (fun j => ((B.pair i j).natAbs : Int)) = q
  intro a b
  cases m i <;> simp [bit] <;> omega

/-- **Settling ends.** There is a number of flips that no settling exceeds, whatever the order. -/
theorem settling_ends (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) :
    ∃ most, ∀ c m', B.Settle x m c m' → c ≤ most := by
  refine ⟨(B.energy x m - B.floor x).toNat, fun c m' p => ?_⟩
  have := p.energy
  have := energy_floor B x m'
  have := Int.self_le_toNat (B.energy x m - B.floor x)
  omega

theorem Board.Settle.trans {B : Board n k} {x : Fin n → Bool} {m m' m'' : Fin k → Bool} {c d : Nat}
    (p : B.Settle x m c m') (q : B.Settle x m' d m'') : B.Settle x m (c + d) m'' := by
  induction q with
  | stay => exact p
  | flip _ h ih => exact .flip ih h

open Classical in
/-- Every state settles to a state of rest. -/
theorem comes_to_rest (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) :
    ∃ c m', B.Settle x m c m' ∧ B.Rest x m' := by
  have go : ∀ (t : Nat) (m : Fin k → Bool), B.energy x m - B.floor x ≤ t →
      ∃ c m', B.Settle x m c m' ∧ B.Rest x m' := by
    intro t
    induction t with
    | zero =>
      intro m h
      refine ⟨0, m, .stay, fun i w => ?_⟩
      have := energy_falls w
      have := energy_floor B x (flip m i)
      omega
    | succ t ih =>
      intro m h
      by_cases r : B.Rest x m
      · exact ⟨0, m, .stay, r⟩
      · obtain ⟨i, w⟩ := Classical.not_forall.1 r
        have w := Classical.not_not.1 w
        have := energy_falls w
        obtain ⟨c, m', p, r⟩ := ih (flip m i) (by omega)
        exact ⟨_, m', (Board.Settle.flip .stay w).trans p, r⟩
  exact go (B.energy x m - B.floor x).toNat m (Int.self_le_toNat _)

end Magnets
