-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Magnets that settle by themselves: what attraction can't do, and what repulsion adds.

Prepend `Motion.lean`.

A board has plates, which the hand moves, and hidden magnets. Every part has two places, off and
on. Each plate that is on gives every magnet a fixed push, and each magnet that is on gives every
other magnet a fixed push. Action equals reaction, so the push between two magnets is the same both
ways. A magnet goes on when the sum of all pushes on it is large enough. It goes off when the sum is
small enough. Between the two it stays where it is. Nothing touches, so all of this works through a
closed wall.

What is proved:

* `comes_to_rest`, `settling_ends`, `no_loop`. While the plates stand still, the magnets come to
  rest after a bounded number of flips, and no state is seen twice. A board whose parts are all free
  is a board without plates, so without a hand it never goes round in a loop.
* `attract_iff`. Fix the pushes between the magnets. The result of every move of the hand that
  changes all pushes in one direction is independent of the order of the flips, for every choice of
  plates and of the places where the magnets go over, exactly when no two magnets push each other
  off.
* `forgets`, `forgets_in`. Let all pushes be at least zero. Put all plates in once and take them out
  again. From then on, whenever all plates are out and the magnets rest, every magnet is in its home
  place, whatever was done in between, also with plates moved while the magnets were settling.
  The same holds for all plates in.
* `no_count`. So with one such plate every press after the first one changes nothing.
* `clicks`. One plate and six magnets that also repel count presses modulo two, like the button of a
  ballpoint pen, in whatever order the magnets flip.
* `latch_iff`. One magnet and two plates are the latch of `OneLatch.lean`.
* `Board.small`. A board has finitely many states. So it adds no new puzzle to solids with a latch.

What was known. That symmetric pushes make the energy fall is due to Hopfield (1982) and, for
threshold networks, Goles. For magnets with two thresholds see Dynamic self-loops in networks of
passive and active binary elements (https://arxiv.org/abs/2412.12658), which also treats positive
pushes. The comparison of two histories (no passing, Middleton 1992) and the memory of
ferromagnets for one shared field (return point memory, Sethna and others 1993) are known in
physics. `forgets` is that idea for many plates moved one by one.

What is not covered. Places are only on and off, and flips take no time. Forces are fixed
numbers that do not depend on where a flip is halfway. Friction, weight, torque and the distance
law of real magnets are not treated. The push of the magnets on the plates is held by the hand.
Plates are always free to move. That six magnets are the fewest for a clicker is not claimed.
-/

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

/-! ### Magnets that only attract -/

/-- Everything that is on in `m` is also on in `r`. -/
def Under (m r : Fin k → Bool) : Prop := ∀ i, m i = true → r i = true

theorem Under.refl (m : Fin k → Bool) : Under m m := fun _ h => h

theorem Under.trans {a b c : Fin k → Bool} (h : Under a b) (h' : Under b c) : Under a c :=
  fun i e => h' i (h i e)

theorem Under.both {a b : Fin k → Bool} (h : Under a b) (h' : Under b a) : a = b := by
  funext i
  have h := h i
  have h' := h' i
  cases e : a i <;> cases e' : b i <;> simp_all

theorem Under.bit {a b : Fin k → Bool} (h : Under a b) (i : Fin k) : bit (a i) ≤ bit (b i) := by
  have h := h i
  cases e : a i <;> cases e' : b i <;> simp_all <;> decide

theorem under_flip_on {m : Fin k → Bool} {i : Fin k} (h : m i = false) : Under m (flip m i) := by
  intro j e
  by_cases hj : j = i
  · rw [hj, h] at e; exact absurd e (by decide)
  · rw [flip_other m hj]; exact e

theorem under_flip_off {m : Fin k → Bool} {i : Fin k} (h : m i = true) : Under (flip m i) m := by
  intro j e
  by_cases hj : j = i
  · rw [hj]; exact h
  · rw [flip_other m hj] at e; exact e

/-- No two magnets push each other off. -/
def Board.Attracts (B : Board n k) : Prop := ∀ i j, 0 ≤ B.pair i j

/-- No plate pushes a magnet off. -/
def Board.Helps (B : Board n k) : Prop := ∀ i j, 0 ≤ B.pull i j

/-- The part of the push that comes from the plates. -/
def Board.hand (B : Board n k) (x : Fin n → Bool) (i : Fin k) : Int :=
  sum fun j => B.pull i j * bit (x j)

theorem Board.Helps.mono {B : Board n k} (h : B.Helps) {x y : Fin n → Bool} (le : Under x y)
    (i : Fin k) : B.hand x i ≤ B.hand y i :=
  sum_le fun j => Int.mul_le_mul_of_nonneg_left (le.bit j) (h i j)

theorem Board.Attracts.mono {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m r : Fin k → Bool} {i : Fin k} (hand : B.hand x i ≤ B.hand y i) (le : Under m r) :
    B.push x m i ≤ B.push y r i :=
  Int.add_le_add hand (sum_le fun j => Int.mul_le_mul_of_nonneg_left (le.bit j) (h i j))

/-- **No passing, from below.** A state below a state of rest stays below it while it settles. -/
theorem Board.Attracts.below {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m r : Fin k → Bool} {i : Fin k} (rest : B.Rest y r) (hand : B.hand x i ≤ B.hand y i)
    (le : Under m r) (w : B.Wants x m i) : Under (flip m i) r := by
  rcases w with ⟨e, w⟩ | ⟨e, _⟩
  · intro j hj
    by_cases c : j = i
    · subst c
      have := h.mono hand le
      cases e' : r j with
      | true => rfl
      | false => exact absurd (Or.inl ⟨e', by omega⟩) (rest j)
    · rw [flip_other m c] at hj
      exact le j hj
  · exact (under_flip_off e).trans le

/-- **No passing, from above.** -/
theorem Board.Attracts.above {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m r : Fin k → Bool} {i : Fin k} (rest : B.Rest y r) (hand : B.hand y i ≤ B.hand x i)
    (le : Under r m) (w : B.Wants x m i) : Under r (flip m i) := by
  rcases w with ⟨e, _⟩ | ⟨e, w⟩
  · exact le.trans (under_flip_on e)
  · intro j hj
    by_cases c : j = i
    · subst c
      have := h.mono hand le
      exact absurd (Or.inr ⟨hj, by omega⟩) (rest j)
    · rw [flip_other m c]
      exact le j hj

theorem Board.Attracts.settle_below {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' r : Fin k → Bool} {c : Nat} (rest : B.Rest x r) (le : Under m r)
    (p : B.Settle x m c m') : Under m' r := by
  induction p with
  | stay => exact le
  | flip _ w ih => exact h.below rest (Int.le_refl _) ih w

theorem Board.Attracts.settle_above {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' r : Fin k → Bool} {c : Nat} (rest : B.Rest x r) (le : Under r m)
    (p : B.Settle x m c m') : Under r m' := by
  induction p with
  | stay => exact le
  | flip _ w ih => exact h.above rest (Int.le_refl _) ih w

/-- Nothing wants to go off. -/
def Board.Rising (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ i, m i = true → B.down i ≤ B.push x m i

/-- Nothing wants to go on. -/
def Board.Falling (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ i, m i = false → B.push x m i < B.up i

theorem Board.Attracts.rising {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' : Fin k → Bool} {c : Nat} (r : B.Rising x m) (p : B.Settle x m c m') :
    B.Rising x m' ∧ Under m m' := by
  induction p with
  | stay => exact ⟨r, .refl m⟩
  | @flip _ m' i _ w ih =>
    obtain ⟨r, le⟩ := ih
    rcases w with ⟨e, w⟩ | ⟨e, w⟩
    · refine ⟨fun j hj => ?_, le.trans (under_flip_on e)⟩
      have mono := h.mono (x := x) (y := x) (i := j) (Int.le_refl _) (under_flip_on e)
      by_cases hj' : j = i
      · subst hj'
        have := B.gap j
        omega
      · rw [flip_other m' hj'] at hj
        have := r j hj
        omega
    · have := r i e
      omega

theorem Board.Attracts.falling {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m m' : Fin k → Bool} {c : Nat} (r : B.Falling x m) (p : B.Settle x m c m') :
    B.Falling x m' ∧ Under m' m := by
  induction p with
  | stay => exact ⟨r, .refl m⟩
  | @flip _ m' i _ w ih =>
    obtain ⟨r, le⟩ := ih
    rcases w with ⟨e, w⟩ | ⟨e, w⟩
    · have := r i e
      omega
    · refine ⟨fun j hj => ?_, (under_flip_off e).trans le⟩
      have mono := h.mono (x := x) (y := x) (i := j) (Int.le_refl _) (under_flip_off e)
      by_cases hj' : j = i
      · subst hj'
        have := B.gap j
        omega
      · rw [flip_other m' hj'] at hj
        have := r j hj
        omega

/-- The result of settling does not depend on the order of the flips. -/
def Board.Sure (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) : Prop :=
  ∀ a b c d, B.Settle x m c a → B.Rest x a → B.Settle x m d b → B.Rest x b → a = b

theorem Board.Attracts.sure_up {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m : Fin k → Bool} (r : B.Rising x m) : B.Sure x m := fun _ _ _ _ p ra q rb =>
  (h.settle_below rb (h.rising r q).2 p).both (h.settle_below ra (h.rising r p).2 q)

theorem Board.Attracts.sure_down {B : Board n k} (h : B.Attracts) {x : Fin n → Bool}
    {m : Fin k → Bool} (r : B.Falling x m) : B.Sure x m := fun _ _ _ _ p ra q rb =>
  (h.settle_above ra (h.falling r p).2 q).both (h.settle_above rb (h.falling r q).2 p)

/-- All plates push in one direction while `x` is changed into `y`. -/
def Board.OneWay (B : Board n k) (x y : Fin n → Bool) : Prop :=
  (∀ i, B.hand x i ≤ B.hand y i) ∨ ∀ i, B.hand y i ≤ B.hand x i

/-- **Attraction makes the result sure.** The magnets rest. Then the hand moves plates, and the
pushes on all magnets change in one direction. The magnets settle to the same state in any
order. -/
theorem Board.Attracts.sure {B : Board n k} (h : B.Attracts) {x y : Fin n → Bool}
    {m : Fin k → Bool} (rest : B.Rest x m) (one : B.OneWay x y) : B.Sure y m := by
  rcases one with up | down
  · refine h.sure_up fun i e => ?_
    have := h.mono (up i) (.refl m)
    have := Int.not_lt.1 fun w => rest i (.inr ⟨e, w⟩)
    omega
  · refine h.sure_down fun i e => ?_
    have := h.mono (down i) (.refl m)
    have := Int.not_le.1 fun w => rest i (.inl ⟨e, w⟩)
    omega

theorem abs_low (a : Int) : a ≤ a.natAbs := by omega

/-- Two magnets that push each other off, and one plate that pushes both on. -/
def rivals (J : Fin k → Fin k → Int) (equal : ∀ i j, J i j = J j i) (own : ∀ i, J i i = 0)
    (a b : Fin k) : Board 1 k where
  pull i _ := if i = a ∨ i = b then 1 else 0
  pair := J
  up i := if i = a ∨ i = b then 1 else 1 + (J i a).natAbs + (J i b).natAbs
  down i := if i = a ∨ i = b then 1 else 1 + (J i a).natAbs + (J i b).natAbs
  equal := equal
  own := own
  gap _ := Int.le_refl _

/-- **Only attraction makes the result sure.** Fix the pushes between the hidden magnets. They are
all at least zero exactly when this holds for every choice of plates and of the places where the
magnets go over: after the plates have been moved from rest, with all pushes changed in one
direction, the result does not depend on the order of the flips. -/
theorem attract_iff (J : Fin k → Fin k → Int) (equal : ∀ i j, J i j = J j i)
    (own : ∀ i, J i i = 0) :
    (∀ i j, 0 ≤ J i j) ↔ ∀ (n : Nat) (B : Board n k), B.pair = J → ∀ x y m, B.Rest x m →
      B.OneWay x y → B.Sure y m := by
  constructor
  · intro h n B e x y m rest one
    exact Board.Attracts.sure (fun i j => by rw [e]; exact h i j) rest one
  · intro sure a b
    refine Int.not_lt.1 fun neg => ?_
    have ne : a ≠ b := fun e => by rw [e, own] at neg; omega
    let B := rivals J equal own a b
    let x : Fin 1 → Bool := fun _ => false
    let y : Fin 1 → Bool := fun _ => true
    let o : Fin k → Bool := fun _ => false
    have hx : ∀ i, B.hand x i = 0 := fun i => by
      simp [B, x, rivals, Board.hand, sum, bit]
    have hy : ∀ i, B.hand y i = if i = a ∨ i = b then 1 else 0 := fun i => by
      simp [B, y, rivals, Board.hand, sum, bit]
    have po : ∀ i, sum (fun j => B.pair i j * bit (o j)) = 0 := fun i => by
      have e : (fun j => B.pair i j * bit (o j)) = fun _ => 0 := by
        funext j; simp [o, bit]
      rw [e, sum_zero]
    have single : ∀ c i, sum (fun j => B.pair i j * bit (flip o c j)) = J i c := by
      intro c i
      have e : (fun j => B.pair i j * bit (flip o c j)) = fun j => if j = c then J i c else 0 := by
        funext j
        by_cases h : j = c
        · rw [if_pos h, h, flip_self]; simp [o, bit, B, rivals]
        · rw [if_neg h, flip_other o h]; simp [o, bit]
      rw [e, sum_one]
    have up : ∀ i, B.up i =
        if i = a ∨ i = b then (1 : Int) else 1 + (J i a).natAbs + (J i b).natAbs := fun _ => rfl
    have down : ∀ i, B.down i = B.up i := fun _ => rfl
    have rest : B.Rest x o := fun i w => by
      rcases w with ⟨_, w⟩ | ⟨e, _⟩
      · have hx := hx i
        have po := po i
        have up := up i
        unfold Board.push at w
        unfold Board.hand at hx
        rw [hx, po, up] at w
        split at w <;> omega
      · exact absurd e (by simp [o])
    have win : ∀ c d, (c = a ∧ d = b) ∨ (c = b ∧ d = a) → B.Settle y o 1 (flip o c) ∧
        B.Rest y (flip o c) := by
      intro c d cd
      have c' : c = a ∨ c = b := cd.elim (fun h => .inl h.1) fun h => .inr h.1
      refine ⟨.flip .stay (.inl ⟨rfl, ?_⟩), fun i w => ?_⟩
      · have hy := hy c
        have po := po c
        unfold Board.push
        unfold Board.hand at hy
        rw [hy, po, up, if_pos c', if_pos c']
        omega
      · have hy := hy i
        have po := single c i
        unfold Board.Wants Board.push at w
        unfold Board.hand at hy
        rw [hy, po, down, up] at w
        by_cases e : i = c
        · subst e
          rw [flip_self, own, if_pos c', if_pos c'] at w
          rcases w with ⟨w, _⟩ | ⟨_, w⟩
          · simp [o] at w
          · omega
        · rw [flip_other o e] at w
          rcases w with ⟨_, w⟩ | ⟨w, _⟩
          · by_cases f : i = a ∨ i = b
            · rw [if_pos f, if_pos f] at w
              have : J i c < 0 := by
                rcases cd with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at e ⊢ <;> rcases f with f | f
                · exact absurd f e
                · rw [f, equal]; exact neg
                · rw [f]; exact neg
                · exact absurd f e
              omega
            · rw [if_neg f, if_neg f] at w
              rcases cd with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at w <;> omega
          · simp [o] at w
    have one : B.OneWay x y := .inl fun i => by
      rw [hx, hy]; split <;> omega
    have wa := win a b (.inl ⟨rfl, rfl⟩)
    have wb := win b a (.inr ⟨rfl, rfl⟩)
    have e := sure 1 B rfl x y o rest one _ _ _ _ wa.1 wa.2 wb.1 wb.2
    have e := congrFun e a
    rw [flip_self, flip_other o ne] at e
    simp [o] at e

/-! ### Plays -/

/-- The board as something to play with. The hand moves any plate at any time, also while the
magnets are still settling. A magnet flips only when it is pushed over. -/
def Board.mech {P : Type} (B : Board n k) (read : (Fin n → Bool) → (Fin k → Bool) → P) :
    Mech P where
  State := (Fin n → Bool) × (Fin k → Bool)
  step s t := (t.2 = s.2 ∧ ∃ j, t.1 = flip s.1 j) ∨
    (t.1 = s.1 ∧ ∃ i, B.Wants s.1 s.2 i ∧ t.2 = flip s.2 i)
  look s := read s.1 s.2

/-- All plates out, or all plates in. -/
def all (b : Bool) : Fin n → Bool := fun _ => b

section plays
variable {P : Type} {read : (Fin n → Bool) → (Fin k → Bool) → P}

theorem Board.Attracts.play_below {B : Board n k} (h : B.Attracts) (h' : B.Helps)
    {s t : (Fin n → Bool) × (Fin k → Bool)} {r : Fin k → Bool} {q : Nat}
    (rest : B.Rest (all true) r) (le : Under s.2 r)
    (p : (B.mech read).Play s q t) : Under t.2 r := by
  have one : ∀ u v : (Fin n → Bool) × (Fin k → Bool), (B.mech read).step u v → Under u.2 r →
      Under v.2 r := by
    intro u v st le
    rcases st with ⟨e, _⟩ | ⟨_, i, w, e⟩
    · rw [e]; exact le
    · rw [e]; exact h.below rest (h'.mono (fun _ _ => rfl) i) le w
  induction p with
  | stay => exact le
  | still _ st _ ih => exact one _ _ st ih
  | turn _ st _ ih => exact one _ _ st ih

theorem Board.Attracts.play_above {B : Board n k} (h : B.Attracts) (h' : B.Helps)
    {s t : (Fin n → Bool) × (Fin k → Bool)} {r : Fin k → Bool} {q : Nat}
    (rest : B.Rest (all false) r) (le : Under r s.2)
    (p : (B.mech read).Play s q t) : Under r t.2 := by
  have one : ∀ u v : (Fin n → Bool) × (Fin k → Bool), (B.mech read).step u v → Under r u.2 →
      Under r v.2 := by
    intro u v st le
    rcases st with ⟨e, _⟩ | ⟨_, i, w, e⟩
    · rw [e]; exact le
    · rw [e]; exact h.above rest (h'.mono (fun _ h => absurd h (by simp [all])) i) le w
  induction p with
  | stay => exact le
  | still _ st _ ih => exact one _ _ st ih
  | turn _ st _ ih => exact one _ _ st ih

/-- **One sweep, and the board forgets.** All pushes are at least zero. Put all plates in, take all
plates out, and let the magnets settle both times. Call the result home. From now on the hand may
do what it likes, as often and as fast as it likes. Whenever all plates are out and the magnets
rest, every magnet is in its home place. -/
theorem forgets {B : Board n k} (h : B.Attracts) (h' : B.Helps) {m top home m' : Fin k → Bool}
    {c d q : Nat} {x : Fin n → Bool} (_up : B.Settle (all true) m c top)
    (top_rest : B.Rest (all true) top) (down : B.Settle (all false) top d home)
    (home_rest : B.Rest (all false) home) (p : (B.mech read).Play (all false, home) q (x, m'))
    (out : x = all false) (rest : B.Rest x m') : m' = home := by
  subst out
  have fall : B.Falling (all false) top := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl top)
    have := Int.not_le.1 fun w => top_rest i (.inl ⟨e, w⟩)
    omega
  have low := h.play_above h' home_rest (Under.refl home) p
  have high := h.play_below h' top_rest (h.falling fall down).2 p
  exact (h.settle_above rest high down).both low

/-- The same for all plates in. From home there is only one state of rest with all plates in. -/
theorem forgets_in {B : Board n k} (h : B.Attracts) (h' : B.Helps) {home a b : Fin k → Bool}
    {q r : Nat} {x y : Fin n → Bool} (home_rest : B.Rest (all false) home)
    (p : (B.mech read).Play (all false, home) q (x, a)) (hx : x = all true) (ra : B.Rest x a)
    (p' : (B.mech read).Play (all false, home) r (y, b)) (hy : y = all true) (rb : B.Rest y b) :
    a = b := by
  subst hx
  subst hy
  have la := h.play_above h' home_rest (Under.refl home) p
  have lb := h.play_above h' home_rest (Under.refl home) p'
  exact (h.play_below h' rb lb p).both (h.play_below h' ra la p')

end plays

/-! ### Finitely many states -/

/-- All settings of `n` parts. -/
def settings : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (settings n).bind fun f => [Fin.cases false f, Fin.cases true f]

theorem mem_settings : ∀ {n : Nat} (f : Fin n → Bool), f ∈ settings n
  | 0, f => by
    have e : f = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_singleton.2 rfl
  | n + 1, f => by
    refine List.mem_bind.2 ⟨fun i => f i.succ, mem_settings _, ?_⟩
    have e : f = Fin.cases (f 0) (fun i => f i.succ) := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    cases c : f 0 <;> rw [c] at e
    · exact List.mem_cons.2 (.inl e)
    · exact List.mem_cons.2 (.inr (List.mem_singleton.2 e))

/-- **A board is a finite mechanism.** -/
theorem Board.small {P : Type} (B : Board n k) (read : (Fin n → Bool) → (Fin k → Bool) → P) :
    (B.mech read).Small :=
  ⟨B.mech read, ⟨⟨(settings n).bind fun x => (settings k).map fun m => (x, m), fun s =>
    List.mem_bind.2 ⟨s.1, mem_settings _, List.mem_map.2 ⟨s.2, mem_settings _, rfl⟩⟩⟩⟩,
    Alike.refl _⟩

/-- One plate is pressed: it goes in, the magnets settle, it comes out, and they settle again. -/
def Board.Press (B : Board 1 k) (a b : Fin k → Bool) : Prop :=
  ∃ m c d, B.Settle (all true) a c m ∧ B.Rest (all true) m ∧ B.Settle (all false) m d b ∧
    B.Rest (all false) b

/-- **Magnets that attract can't count.** With one plate that pushes all magnets on, every press
after the first one changes nothing. -/
theorem no_count {B : Board 1 k} (h : B.Attracts) (h' : B.Helps) {a b c : Fin k → Bool}
    (p : B.Press a b) (q : B.Press b c) : c = b := by
  obtain ⟨top, _, _, _, rt, down, rb⟩ := p
  obtain ⟨mid, _, _, up', rm, down', rc⟩ := q
  have fall : B.Falling (all false) top := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl top)
    have := Int.not_le.1 fun w => rt i (.inl ⟨e, w⟩)
    omega
  have rise : B.Rising (all true) b := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl b)
    have := Int.not_lt.1 fun w => rb i (.inr ⟨e, w⟩)
    omega
  have le := h.settle_below rt (h.falling fall down).2 up'
  have ge := h.settle_above rb (h.rising rise up').2 down'
  have fall' : B.Falling (all false) mid := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl mid)
    have := Int.not_le.1 fun w => rm i (.inl ⟨e, w⟩)
    omega
  exact (h.settle_above rc ((h.falling fall' down').2.trans le) down).both ge

/-! ### A clicker with magnets that also repel -/

/-- Six numbers in a row. -/
def six (a b c d e f : Int) (i : Fin 6) : Int :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

/-- One plate and six magnets. Magnets 0 and 1 remember. The other four are on only for one state
of the plate and one state of a memory magnet. -/
def clicker : Board 1 6 where
  pull i _ := six 0 0 4 4 (-4) (-4) i
  pair i := match i.val with
    | 0 => six 0 0 2 (-2) 4 (-4)
    | 1 => six 0 0 (-4) 4 2 (-2)
    | 2 => six 2 (-4) 0 0 0 0
    | 3 => six (-2) 4 0 0 0 0
    | 4 => six 4 2 0 0 0 0
    | _ => six (-4) (-2) 0 0 0 0
  up := six 1 1 3 5 3 (-3)
  down := six 0 0 3 5 3 (-3)
  equal := by decide
  own := by decide
  gap := by decide

instance (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) (i : Fin k) :
    Decidable (B.Wants x m i) := by unfold Board.Wants; infer_instance

/-- The number of a state, with one binary digit for each magnet. -/
def code (m : Fin 6 → Bool) : Nat :=
  (m 0).toNat + 2 * (m 1).toNat + 4 * (m 2).toNat + 8 * (m 3).toNat + 16 * (m 4).toNat +
    32 * (m 5).toNat

/-- The state with this number. -/
def stand (c : Nat) (i : Fin 6) : Bool := c.testBit i.val

/-- One phase. From the state `a` only states in `l` are met, and only `b` among them rests. -/
theorem phase {x : Fin 1 → Bool} {a b : Nat} (l : List Nat) (start : code (stand a) ∈ l)
    (closed : ∀ m ∈ settings 6, code m ∈ l → ∀ i, clicker.Wants x m i → code (flip m i) ∈ l)
    (last : ∀ m ∈ settings 6, code m ∈ l → (∀ i, ¬ clicker.Wants x m i) → ∀ i, m i = stand b i)
    {c : Nat} {m : Fin 6 → Bool} (p : clicker.Settle x (stand a) c m) (r : clicker.Rest x m) :
    m = stand b := by
  have inside : code m ∈ l := by
    clear r
    induction p with
    | stay => exact start
    | flip _ w ih => exact closed _ (mem_settings _) ih _ w
  exact funext (last m (mem_settings m) inside r)

set_option maxRecDepth 20000 in
theorem phase_one {c m} (p : clicker.Settle (all true) (stand 32) c m)
    (r : clicker.Rest (all true) m) : m = stand 5 :=
  phase [0, 32, 4, 36, 5] (by decide) (by decide) (by decide) p r

set_option maxRecDepth 20000 in
theorem phase_two {c m} (p : clicker.Settle (all false) (stand 5) c m)
    (r : clicker.Rest (all false) m) : m = stand 19 :=
  phase [1, 17, 5, 21, 19] (by decide) (by decide) (by decide) p r

set_option maxRecDepth 20000 in
theorem phase_three {c m} (p : clicker.Settle (all true) (stand 19) c m)
    (r : clicker.Rest (all true) m) : m = stand 10 :=
  phase [10, 3, 19, 11, 27] (by decide) (by decide) (by decide) p r

set_option maxRecDepth 20000 in
theorem phase_four {c m} (p : clicker.Settle (all false) (stand 10) c m)
    (r : clicker.Rest (all false) m) : m = stand 32 :=
  phase [32, 2, 34, 10, 42] (by decide) (by decide) (by decide) p r

/-- **Magnets that also repel can count.** One plate and six magnets work like the button of a
ballpoint pen. Each press leads from one state to the other one and the next press leads back, in
whatever order the magnets flip. Magnet 1 shows which state it is. -/
theorem clicks : (∀ b, clicker.Press (stand 32) b ↔ b = stand 19) ∧
    (∀ b, clicker.Press (stand 19) b ↔ b = stand 32) ∧
    stand 32 1 = false ∧ stand 19 1 = true := by
  have one : ∀ b, clicker.Press (stand 32) b → b = stand 19 := fun b ⟨m, _, _, p, r, q, r'⟩ => by
    rw [phase_one p r] at q
    exact phase_two q r'
  have two : ∀ b, clicker.Press (stand 19) b → b = stand 32 := fun b ⟨m, _, _, p, r, q, r'⟩ => by
    rw [phase_three p r] at q
    exact phase_four q r'
  have some : ∀ a, ∃ b, clicker.Press a b := fun a => by
    obtain ⟨_, m, p, r⟩ := comes_to_rest clicker (all true) a
    obtain ⟨_, b, q, r'⟩ := comes_to_rest clicker (all false) m
    exact ⟨b, m, _, _, p, r, q, r'⟩
  refine ⟨fun b => ⟨one b, fun e => ?_⟩, fun b => ⟨two b, fun e => ?_⟩, by decide, by decide⟩
  · obtain ⟨c, h⟩ := some (stand 32)
    rw [e, ← one c h]; exact h
  · obtain ⟨c, h⟩ := some (stand 19)
    rw [e, ← two c h]; exact h

/-! ### One magnet and two plates are a latch -/

/-- Plate 0 pushes the magnet on with strength 2 and plate 1, the button, pushes it off with
strength 1. -/
def latch : Board 2 1 where
  pull _ j := if j = 0 then 2 else -1
  pair _ _ := 0
  up _ := 1
  down _ := 0
  equal _ _ := rfl
  own _ := rfl
  gap _ := by show (0 : Int) ≤ 1; decide

/-- **The latch.** The magnet goes on exactly when the first plate is in. It goes off exactly when
the first plate is out and the button is in. -/
theorem latch_iff (x : Fin 2 → Bool) (m : Fin 1 → Bool) :
    latch.Wants x m 0 ↔ (m 0 = false ∧ x 0 = true) ∨
      (m 0 = true ∧ x 0 = false ∧ x 1 = true) := by
  have e : latch.push x m 0 = 2 * bit (x 0) - bit (x 1) := by
    simp only [Board.push, latch, sum, Fin.isValue]
    cases x 0 <;> cases h : x 1 <;> simp [bit, h]
  unfold Board.Wants
  rw [e]
  cases m 0 <;> cases x 0 <;> cases x 1 <;> simp [latch, bit]

end Magnets

#print axioms Magnets.comes_to_rest
#print axioms Magnets.settling_ends
#print axioms Magnets.no_loop
#print axioms Magnets.attract_iff
#print axioms Magnets.forgets
#print axioms Magnets.forgets_in
#print axioms Magnets.no_count
#print axioms Magnets.clicks
#print axioms Magnets.latch_iff
#print axioms Magnets.Board.small
