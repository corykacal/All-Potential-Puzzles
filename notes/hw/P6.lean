-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Three pieces, at least one of them on -/

/-- At least one of the three pieces is on. -/
def some_on : Rule (Fin 3 ⊕ Empty) := [(.inl 0, true), (.inl 1, true), (.inl 2, true)]

/-- The three positions of the pieces in the eight phases of the example. -/
def phase : Nat → Bool × Bool × Bool
  | 0 => (false, true, true)
  | 1 => (false, true, false)
  | 2 => (false, true, true)
  | 3 => (false, false, true)
  | 4 => (true, false, true)
  | 5 => (true, false, false)
  | 6 => (true, false, true)
  | _ => (false, false, true)

/-- The position after `n` moves. -/
def posn (n : Nat) : Fin 3 ⊕ Empty → Bool
  | .inl 0 => (phase (n % 8)).1
  | .inl 1 => (phase (n % 8)).2.1
  | .inl 2 => (phase (n % 8)).2.2

/-- The piece that moves in each phase. -/
def turn : Nat → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 0
  | _ => 1

/-- The moves of the example: `k` moves after the first `n` moves. -/
def cycle (n : Nat) : Nat → List (Fin 3 ⊕ Empty)
  | 0 => []
  | k + 1 => .inl (turn (n % 8)) :: cycle (n + 1) k

theorem cycle_length : ∀ n k, (cycle n k).length = k
  | _, 0 => rfl
  | n, k + 1 => congrArg (· + 1) (cycle_length (n + 1) k)

/-- Each piece has its own plate. -/
def code3 : Fin 3 ⊕ Empty → Nat
  | .inl i => i.val

/-- The rule allows this place in this phase. -/
def open3 (k : Nat) (w : Bool × Bool) : Bool :=
  at3 (phase k).1 (phase k).2.1 (phase k).2.2 w

theorem posn_allowed (n : Nat) (w : Bool × Bool) :
    Allowed some_on (posn n) w ↔ open3 (n % 8) w = true := by
  have sharp : Sharp some_on := by
    intro i _ h
    simp [some_on] at h
  rw [allowed_met sharp (by simp [some_on])]
  have e : ∀ k : Fin 3, met some_on (posn n) k.val = posn n (.inl k) := by
    intro k
    match k with
    | 0 => exact beq_true _
    | 1 => exact beq_true _
    | 2 => exact beq_true _
  show at3 (met some_on (posn n) (0 : Fin 3).val) (met some_on (posn n) (1 : Fin 3).val)
    (met some_on (posn n) (2 : Fin 3).val) w = true ↔ _
  rw [e, e, e]
  rfl

/-- Each move turns the piece that `turn` names, and no other. -/
theorem posn_step (n : Nat) : posn (n + 1) (.inl (turn (n % 8))) ≠ posn n (.inl (turn (n % 8))) ∧
    ∀ j, j ≠ .inl (turn (n % 8)) → posn (n + 1) j = posn n j := by
  have small : ∀ k : Fin 8, ∀ j : Fin 3,
      (j = turn k.val → posn (k.val + 1) (.inl j) ≠ posn k.val (.inl j)) ∧
      (j ≠ turn k.val → posn (k.val + 1) (.inl j) = posn k.val (.inl j)) := by decide
  have up : ∀ j, posn (n + 1) j = posn (n % 8 + 1) j := by
    intro j
    have e : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    match j with
    | .inl 0 => show (phase _).1 = (phase _).1; rw [e]
    | .inl 1 => show (phase _).2.1 = (phase _).2.1; rw [e]
    | .inl 2 => show (phase _).2.2 = (phase _).2.2; rw [e]
  have at8 : ∀ j, posn n j = posn (n % 8) j := by
    intro j
    have e : n % 8 = n % 8 % 8 := by omega
    match j with
    | .inl 0 => show (phase _).1 = (phase _).1; rw [← e]
    | .inl 1 => show (phase _).2.1 = (phase _).2.1; rw [← e]
    | .inl 2 => show (phase _).2.2 = (phase _).2.2; rw [← e]
  have lt : n % 8 < 8 := Nat.mod_lt _ (by omega)
  constructor
  · rw [up, at8]
    exact (small ⟨n % 8, lt⟩ _).1 rfl
  · intro j ne
    rw [up, at8]
    match j with
    | .inl j => exact (small ⟨n % 8, lt⟩ j).2 fun e => ne (congrArg Sum.inl e)

/-- The position has to be one that `s` turns into. -/
theorem posn_next {n : Nat} {i : Fin 3 ⊕ Empty} {t : Fin 3 ⊕ Empty → Bool}
    (e : i = .inl (turn (n % 8))) (change : t i ≠ posn n i) (rest : ∀ j, j ≠ i → t j = posn n j) :
    t = posn (n + 1) := by
  obtain ⟨a, b⟩ := posn_step n
  funext j
  by_cases h : j = i
  · rw [h]
    rw [← e] at a
    revert change a
    cases t i <;> cases posn n i <;> cases posn (n + 1) i <;> simp
  · rw [rest j h, b j (e ▸ h)]

/-- How many pushes a rod has made when it is at a place in a phase. -/
def paid : Nat → Bool × Bool → Nat
  | 0, (true, false) => 2
  | 0, (false, true) => 0
  | 0, _ => 1
  | 1, _ => 2
  | 2, (true, false) => 2
  | 2, (false, true) => 4
  | 2, _ => 3
  | 3, (false, true) => 4
  | 3, _ => 3
  | 4, (false, false) => 5
  | 4, (false, true) => 4
  | 4, _ => 3
  | 5, _ => 5
  | 6, (false, false) => 5
  | 6, (false, true) => 6
  | 6, _ => 7
  | _, (false, true) => 6
  | _, _ => 7

/-- The pushes that a rod has made at least after `n` moves, when it is at place `w`. Eight moves
cost six pushes. -/
def toll (n : Nat) (w : Bool × Bool) : Nat := 6 * (n / 8) + paid (n % 8) w

theorem toll_hop {n : Nat} {w v : Bool × Bool} (hw : open3 (n % 8) w = true)
    (hv : open3 (n % 8) v = true) (h : Hop w v) : toll n v ≤ toll n w + 1 := by
  have all : ∀ k : Fin 8, ∀ a b c d : Bool, open3 k.val (a, b) = true → open3 k.val (c, d) = true →
      ((c ≠ a ∧ d = b) ∨ (c = a ∧ d ≠ b)) → paid k.val (c, d) ≤ paid k.val (a, b) + 1 := by decide
  have : paid (n % 8) v ≤ paid (n % 8) w + 1 :=
    all ⟨n % 8, Nat.mod_lt _ (by omega)⟩ w.1 w.2 v.1 v.2 hw hv h
  unfold toll
  omega

theorem toll_move {n : Nat} {w : Bool × Bool} (hw : open3 (n % 8) w = true)
    (hv : open3 ((n + 1) % 8) w = true) : toll (n + 1) w ≤ toll n w := by
  have all : ∀ k : Fin 7, ∀ a b : Bool, open3 k.val (a, b) = true →
      open3 (k.val + 1) (a, b) = true → paid (k.val + 1) (a, b) ≤ paid k.val (a, b) := by decide
  have last : ∀ a b : Bool, open3 7 (a, b) = true → open3 0 (a, b) = true →
      6 + paid 0 (a, b) ≤ paid 7 (a, b) := by decide
  unfold toll
  by_cases h : n % 8 < 7
  · have e : (n + 1) % 8 = n % 8 + 1 := by omega
    have f : (n + 1) / 8 = n / 8 := by omega
    rw [e] at hv
    have := all ⟨n % 8, h⟩ w.1 w.2 hw hv
    rw [e, f]
    exact Nat.add_le_add_left this _
  · have e : (n + 1) % 8 = 0 := by omega
    have f : (n + 1) / 8 = n / 8 + 1 := by omega
    have g : n % 8 = 7 := by omega
    rw [e] at hv
    rw [g] at hw
    have := last w.1 w.2 hw hv
    rw [e, f, g]
    show 6 * (n / 8 + 1) + paid 0 (w.1, w.2) ≤ 6 * (n / 8) + paid 7 (w.1, w.2)
    omega

theorem toll_four (j : Nat) (w : Bool × Bool) : 3 * j + 2 ≤ toll (4 * j + 1) w := by
  have a : ∀ w, paid 1 w = 2 := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  have b : ∀ w, paid 5 w = 5 := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  unfold toll
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have e : (4 * j + 1) % 8 = 1 := by omega
    rw [e, a]
    omega
  · have e : (4 * j + 1) % 8 = 5 := by omega
    rw [e, b]
    omega
