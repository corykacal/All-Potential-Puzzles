-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! Header to follow. Sectors of a disc on turning shafts. Complete and checked. Run after FourSelectors, GridMotion, UniversalPuzzle, CrossedShafts. -/
namespace ShaftSolids

open FourSelectors (Num nat)
open GridMotion (Line Continuum Continuous Around mark)

/-! ### Complete ordered fields -/

/-- The real numbers, as the field that is ordered and has no gaps. All such fields are the same up
to names. -/
class Reals (R : Type) extends Num R where
  sup' : ∀ S : R → Prop, (∃ t, S t) → (∃ u, ∀ t, S t → t ≤ u) →
    ∃ m, (∀ t, S t → t ≤ m) ∧ ∀ u, (∀ t, S t → t ≤ u) → m ≤ u

variable {R : Type}

section numbers

variable [Num R]

/-- Whole numbers inside the field. -/
def int : Int → R
  | .ofNat n => nat n
  | .negSucc n => -nat (n + 1)

theorem nat_zero : (nat 0 : R) = 0 := rfl

theorem nat_one : (nat 1 : R) = 1 := rfl

theorem nat_succ (n : Nat) : (nat (n + 1) : R) = nat n + 1 := by
  rw [FourSelectors.nat_add, nat_one]

theorem int_sub (a b : Nat) : (int ((a : Int) - b) : R) = nat a - nat b := by
  by_cases h : b ≤ a
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show ((b + c : Nat) : Int) - b = Int.ofNat c by simp; omega, FourSelectors.nat_add]
    show nat c = _
    ring
  · obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
    rw [show (a : Int) - (a + (c + 1) : Nat) = Int.negSucc c by rw [Int.negSucc_eq]; omega,
      FourSelectors.nat_add]
    show -nat (c + 1) = _
    ring

theorem int_split (n : Int) : ∃ a b : Nat, n = (a : Int) - b ∧ (int n : R) = nat a - nat b := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Nat, n = (a : Int) - b := by
    rcases Int.eq_nat_or_neg n with ⟨a, rfl | rfl⟩
    · exact ⟨a, 0, by omega⟩
    · exact ⟨0, a, by omega⟩
  exact ⟨a, b, rfl, int_sub a b⟩

theorem int_zero : (int 0 : R) = 0 := rfl

theorem int_one : (int 1 : R) = 1 := rfl

theorem int_two : (int 2 : R) = 2 := rfl

theorem int_three : (int 3 : R) = 3 := rfl

theorem int_six : (int 6 : R) = 6 := rfl

theorem int_add (m n : Int) : (int (m + n) : R) = int m + int n := by
  obtain ⟨a, b, rfl, e⟩ := int_split (R := R) m
  obtain ⟨c, d, rfl, f⟩ := int_split (R := R) n
  rw [show (a : Int) - b + (c - d) = ((a + c : Nat) : Int) - (b + d : Nat) by simp; omega, int_sub, e, f,
    FourSelectors.nat_add, FourSelectors.nat_add]
  ring

theorem int_neg (n : Int) : (int (-n) : R) = -int n := by
  obtain ⟨a, b, rfl, e⟩ := int_split (R := R) n
  rw [show -((a : Int) - b) = (b : Int) - a by omega, int_sub, e]
  ring

theorem int_minus (m n : Int) : (int (m - n) : R) = int m - int n := by
  rw [Int.sub_eq_add_neg, int_add, int_neg]
  ring

theorem int_mul (m n : Int) : (int (m * n) : R) = int m * int n := by
  obtain ⟨a, b, rfl, e⟩ := int_split (R := R) m
  obtain ⟨c, d, rfl, f⟩ := int_split (R := R) n
  rw [show ((a : Int) - b) * (c - d) = ((a * c + b * d : Nat) : Int) - (a * d + b * c : Nat) by
    simp only [Int.sub_mul, Int.mul_sub, Int.ofNat_add, Int.ofNat_mul]; omega, int_sub, e, f]
  simp only [FourSelectors.nat_add, FourSelectors.nat_mul]
  ring

theorem int_nonneg {n : Int} (h : 0 ≤ n) : (0 : R) ≤ int n := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact FourSelectors.nat_nonneg a

theorem int_le {m n : Int} (h : m ≤ n) : (int m : R) ≤ int n := by
  have := int_nonneg (R := R) (show 0 ≤ n - m by omega)
  rw [int_minus] at this
  lin

theorem int_lt {m n : Int} (h : m < n) : (int m : R) < int n := by
  have := int_le (R := R) (show m + 1 ≤ n by omega)
  rw [int_add, int_one] at this
  lin [FourSelectors.zero_lt_one (R := R)]

theorem le_int {m n : Int} (h : (int m : R) ≤ int n) : m ≤ n :=
  Int.not_lt.1 fun c => int_lt (R := R) c h

theorem lt_int {m n : Int} (h : (int m : R) < int n) : m < n :=
  Int.not_le.1 fun c => h (int_le (R := R) c)

end numbers

section line

variable [Reals R]

theorem beyond (x : R) : ∃ n : Nat, x ≤ nat n := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨m, hm, least⟩ := Reals.sup' (fun t : R => ∃ n : Nat, t = nat n) ⟨_, 0, rfl⟩
    ⟨x, fun t ⟨n, e⟩ => e ▸ FourSelectors.le_of_lt fun c => no ⟨n, c⟩⟩
  have := least (m - 1) fun t ⟨n, e⟩ => by
    have := hm _ ⟨n + 1, rfl⟩
    rw [nat_succ] at this
    rw [e]
    lin
  lin

theorem floor_exists (x : R) : ∃ k : Int, int k ≤ x ∧ x < int (k + 1) := by
  obtain ⟨a, ha⟩ := beyond (-x)
  obtain ⟨b, hb⟩ := beyond x
  have low : int (-(a : Int)) ≤ x := by
    rw [int_neg]
    show -nat a ≤ x
    lin
  have step : ∀ n : Nat, x < int (-(a : Int) + n) → ∃ k : Int, int k ≤ x ∧ x < int (k + 1) := by
    intro n
    induction n with
    | zero =>
      intro h
      rw [show -(a : Int) + (0 : Nat) = -(a : Int) by omega] at h
      exact absurd low h
    | succ n ih =>
      intro h
      rcases FourSelectors.lt_or_ge x (int (-(a : Int) + n)) with c | c
      · exact ih c
      · exact ⟨_, c, by rwa [Int.add_assoc]⟩
  refine step (a + b + 1) ?_
  rw [show -(a : Int) + (a + b + 1 : Nat) = ((b + 1 : Nat) : Int) by omega]
  show x < nat (b + 1)
  rw [nat_succ]
  lin [FourSelectors.zero_lt_one (R := R)]

/-- The largest whole number that is not above `x`. -/
noncomputable def floor (x : R) : Int := Classical.choose (floor_exists x)

theorem floor_low (x : R) : int (floor x) ≤ x := (Classical.choose_spec (floor_exists x)).1

theorem floor_high (x : R) : x < int (floor x + 1) := (Classical.choose_spec (floor_exists x)).2

theorem floor_eq {x : R} {k : Int} (h : int k ≤ x) (h' : x < int (k + 1)) : floor x = k := by
  have a := lt_int (FourSelectors.lt_of_le_of_lt (floor_low x) h')
  have b := lt_int (FourSelectors.lt_of_le_of_lt h (floor_high x))
  omega

theorem floor_add (x : R) (n : Int) : floor (x + int n) = floor x + n := by
  have a := floor_low x
  have b := floor_high x
  rw [int_add, int_one] at b
  refine floor_eq ?_ ?_
  · rw [int_add]
    lin
  · rw [int_add, int_add, int_one]
    lin

/-- The field is a line in the sense of GridMotion.lean. -/
noncomputable instance : Line R where
  le := (· ≤ ·)
  le_trans := Num.le_trans' _ _ _
  zero := 0
  shift := fun t n => t + int n
  shift_zero := fun t => by
    show t + int 0 = t
    rw [int_zero]
    ring
  shift_shift := fun t m n => by
    show t + int m + int n = t + int (m + n)
    rw [int_add]
    ring
  shift_mono := fun n h => Num.add_le' _ _ _ h
  shift_le := fun t _ _ h => by
    have := int_le (R := R) h
    show t + _ ≤ t + _
    lin
  whole := floor
  whole_zero := floor_eq (FourSelectors.le_refl _) (by
    rw [int_add, int_zero, int_one]
    lin [FourSelectors.zero_lt_one (R := R)])
  whole_mono := fun {s t} h => by
    have := lt_int (FourSelectors.lt_of_le_of_lt (floor_low s)
      (FourSelectors.lt_of_le_of_lt h (floor_high t)))
    omega
  whole_shift := floor_add

theorem shift_eq (t : R) (n : Int) : GridMotion.Line.shift t n = t + int n := rfl

theorem mark_eq (n : Int) : (mark n : R) = int n := by
  show (0 : R) + int n = _
  ring

/-- Half of the unit. -/
def half : R := Num.inv 2

theorem two_half : (2 : R) * half = 1 := by
  have two : (2 : R) ≠ 0 := (FourSelectors.ne_of_lt (FourSelectors.nat_pos 1)).symm
  rw [half, Num.mul_inv' _ two]
  exact FourSelectors.one_eq.symm

noncomputable instance : Continuum R where
  antisymm := Num.le_antisymm' _ _
  total := Num.le_total'
  dense := fun {s t} h => by
    have h : s < t := h
    have e := two_half (R := R)
    refine ⟨half * (s + t), ?_, ?_⟩
    · show s < half * (s + t)
      lin [FourSelectors.mulEQ e s, FourSelectors.mulLT (show (0 : R) < half by lin [FourSelectors.zero_lt_one (R := R)]) h]
    · show half * (s + t) < t
      lin [FourSelectors.mulEQ e t, FourSelectors.mulLT (show (0 : R) < half by lin [FourSelectors.zero_lt_one (R := R)]) h]
  sup := Reals.sup'
  floor_le := fun t => by
    show (0 : R) + int (floor t) ≤ t
    lin [floor_low t]
  neg := fun t => -t
  neg_neg := FourSelectors.neg_neg
  neg_le := fun {s t} (h : s ≤ t) => by
    show -t ≤ -s
    lin
  neg_zero := FourSelectors.neg_zero
  neg_shift := fun t n => by
    show -(t + int n) = -t + int (-n)
    rw [int_neg]
    ring

end line

/-! ### Square roots and continuity -/

section roots

open FourSelectors (mulLE mulLT mulEQ zero_lt_one lt_or_ge)

theorem square [Num R] (a : R) : 0 ≤ a * a := by
  rcases Num.le_total' 0 a with h | h
  · lin [mulLE h h]
  · lin [mulLE h h]

theorem inverse [Num R] {a : R} (h : 0 < a) : 0 < Num.inv a ∧ a * Num.inv a = 1 := by
  have e : a * Num.inv a = 1 := by
    rw [Num.mul_inv' a (FourSelectors.ne_of_lt h).symm]
    exact FourSelectors.one_eq.symm
  refine ⟨fun c => ?_, e⟩
  lin [mulLE (FourSelectors.le_of_lt h) c, zero_lt_one (R := R)]

theorem less [Num R] {a b : R} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  refine Classical.byContradiction fun c => ?_
  have c : b < a := c
  lin [mulLT c (FourSelectors.lt_of_le_of_lt hb c), mulLE hb (FourSelectors.le_of_lt c)]

/-- Nonnegative numbers with the same square are equal. -/
theorem same_root [Num R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) : a = b :=
  Num.le_antisymm' _ _ (less hb (FourSelectors.le_of_eq h)) (less ha (FourSelectors.le_of_eq h.symm))

theorem lt_trans [Num R] {a b c : R} (h : a < b) (g : b < c) : a < c :=
  FourSelectors.lt_of_lt_of_le h (FourSelectors.le_of_lt g)

variable [Reals R]

theorem root_exists (x : R) : ∃ r, 0 ≤ r ∧ (0 ≤ x → r * r = x) := by
  by_cases hx : 0 ≤ x
  · obtain ⟨m, hm, least⟩ := Reals.sup' (fun t : R => 0 ≤ t ∧ t * t ≤ x)
      ⟨0, FourSelectors.le_refl _, by lin⟩
      ⟨x + 1, fun t ⟨_, _⟩ => less (by lin [zero_lt_one (R := R)]) (by
        lin [square x, zero_lt_one (R := R)])⟩
    have m0 : 0 ≤ m := hm 0 ⟨FourSelectors.le_refl _, by lin⟩
    refine ⟨m, m0, fun _ => Num.le_antisymm' _ _ ?_ ?_⟩
    · refine Classical.byContradiction fun c => ?_
      have c : x < m * m := c
      have mp : 0 < m := fun k => by
        have : m = 0 := Num.le_antisymm' _ _ k m0
        rw [this] at c
        lin
      obtain ⟨i, e⟩ := inverse mp
      have h2 := two_half (R := R)
      have hh : (0 : R) < half := by lin [zero_lt_one (R := R)]
      -- the mean of `m` and `x / m`
      have big : x ≤ half * (m + x * Num.inv m) * (half * (m + x * Num.inv m)) := by
        have s := square (half * (m - x * Num.inv m))
        have q : half * (m + x * Num.inv m) * (half * (m + x * Num.inv m)) =
            half * (m - x * Num.inv m) * (half * (m - x * Num.inv m)) +
              (2 * half) * (2 * half) * (m * Num.inv m) * x := by ring
        rw [e, h2] at q
        lin
      have pos : 0 ≤ half * (m + x * Num.inv m) := by
        have a := mulLE hx (FourSelectors.le_of_lt i)
        have b : 0 ≤ m + x * Num.inv m := by lin
        lin [mulLE (FourSelectors.le_of_lt hh) b]
      have up := least (half * (m + x * Num.inv m)) fun t ⟨_, _⟩ => less pos (by lin)
      have a := mulLE (FourSelectors.le_of_lt mp) up
      have b := mulLT hh c
      have q : m * (half * (m + x * Num.inv m)) = half * (m * m) + half * (m * Num.inv m) * x := by ring
      rw [e] at q
      have q' : m * m = (2 * half) * (m * m) := by rw [h2]; ring
      lin
    · refine Classical.byContradiction fun c => ?_
      have c : m * m < x := c
      by_cases mz : m ≤ 0
      · have xp : 0 < x := by lin [square m]
        by_cases one : x ≤ 1
        · lin [hm x ⟨hx, by lin [mulLE hx one]⟩]
        · lin [hm 1 ⟨FourSelectors.le_of_lt zero_lt_one, by lin⟩, zero_lt_one (R := R)]
      · have mp : 0 < m := mz
        have dp : 0 < m * m + x := by lin [square m]
        obtain ⟨i, e⟩ := inverse dp
        have i0 := FourSelectors.le_of_lt i
        -- twice `m * x` over `m * m + x`
        have low : 2 * (m * x) * Num.inv (m * m + x) * (2 * (m * x) * Num.inv (m * m + x)) ≤ x := by
          have q : x * (((m * m + x) * Num.inv (m * m + x)) * ((m * m + x) * Num.inv (m * m + x))) =
              2 * (m * x) * Num.inv (m * m + x) * (2 * (m * x) * Num.inv (m * m + x)) +
                x * (((m * m - x) * Num.inv (m * m + x)) * ((m * m - x) * Num.inv (m * m + x))) := by ring
          rw [e] at q
          lin [mulLE hx (square ((m * m - x) * Num.inv (m * m + x)))]
        have pos : 0 ≤ 2 * (m * x) * Num.inv (m * m + x) := by
          have a := mulLE m0 hx
          have a : 0 ≤ m * x := by lin
          lin [mulLE a i0]
        have up := hm _ ⟨pos, low⟩
        have a := mulLT (mulLT mp c) i
        have q : m * ((m * m + x) * Num.inv (m * m + x)) = m := by rw [e]; ring
        lin
  · exact ⟨0, FourSelectors.le_refl _, fun h => absurd h hx⟩

/-- The square root. -/
noncomputable def root (x : R) : R := Classical.choose (root_exists x)

theorem root_nonneg (x : R) : 0 ≤ root x := (Classical.choose_spec (root_exists x)).1

theorem root_square {x : R} (h : 0 ≤ x) : root x * root x = x :=
  (Classical.choose_spec (root_exists x)).2 h

/-- A small step for a given bound. -/
theorem small_step {e M : R} (he : 0 < e) (hM : 0 ≤ M) : ∃ d, 0 < d ∧ d ≤ 1 ∧ M * d < e := by
  have p : 0 < M + 1 + e := by lin [zero_lt_one (R := R)]
  obtain ⟨i, q⟩ := inverse p
  have d0 : 0 < e * Num.inv (M + 1 + e) := by lin [mulLT he i]
  have k : (M + 1 + e) * (e * Num.inv (M + 1 + e)) = e := by
    have : (M + 1 + e) * (e * Num.inv (M + 1 + e)) = e * ((M + 1 + e) * Num.inv (M + 1 + e)) := by ring
    rw [this, q]
    ring
  refine ⟨_, d0, Classical.byContradiction fun c => ?_, ?_⟩
  · have c : 1 < e * Num.inv (M + 1 + e) := c
    lin [mulLT p c, zero_lt_one (R := R)]
  · lin [mulLT d0 he]

/-- Let `f` have steps in every unit cell whose square is at most `M` times the step in time. Then
it is continuous. -/
theorem steady {f : R → R} {M : R} (hM : 0 ≤ M) (cell : ∀ (k : Int) (t t' : R), int k ≤ t → t ≤ t' →
    t' ≤ int (k + 1) → (f t - f t') * (f t - f t') ≤ M * (t' - t)) : Continuous f := by
  have near : ∀ t t' : R, t ≤ t' → t' ≤ t + 1 → (f t - f t') * (f t - f t') ≤ 2 * M * (t' - t) := by
    intro t t' h h'
    have a := floor_low t
    have b := floor_high t
    rcases Num.le_total' t' (int (floor t + 1)) with c | c
    · lin [cell _ t t' a h c, mulLE hM h]
    · have c1 := cell _ t _ a (FourSelectors.le_of_lt b) (FourSelectors.le_refl _)
      have c2 := cell (floor t + 1) _ t' (FourSelectors.le_refl _) c (by
        rw [int_add _ 1, int_one]
        lin)
      lin [square (f t - f (int (floor t + 1)) - (f (int (floor t + 1)) - f t'))]
  have near : ∀ t t' d : R, t - d ≤ t' → t' ≤ t + d → d ≤ 1 →
      (f t - f t') * (f t - f t') ≤ 2 * M * d := by
    intro t t' d h h' h1
    rcases Num.le_total' t t' with c | c
    · lin [near t t' c (by lin), mulLE hM (show t' - t ≤ d by lin)]
    · lin [near t' t c (by lin), mulLE hM (show t - t' ≤ d by lin)]
  intro t u
  have go : ∀ e : R, 0 < e → Around t fun w => ¬ (e ≤ f t - f w) ∧ ¬ (e ≤ f w - f t) := by
    intro e he
    obtain ⟨d, d0, d1, hd⟩ := small_step (mulLT he he) (show 0 ≤ 2 * M by lin)
    refine ⟨t - d, t + d, show t - d < t by lin, show t < t + d by lin, fun w a b => ?_⟩
    have a : t - d < w := a
    have b : w < t + d := b
    have n := near t w d (FourSelectors.le_of_lt a) (FourSelectors.le_of_lt b) d1
    have he := FourSelectors.le_of_lt he
    constructor
    · intro c
      lin [mulLE c c, mulLE he c]
    · intro c
      lin [mulLE c c, mulLE he c]
  constructor
  · intro h
    have h : u < f t := h
    exact (go (f t - u) (by lin)).mono fun w c => show u < f w from fun k => c.1 (by lin)
  · intro h
    have h : f t < u := h
    exact (go (u - f t) (by lin)).mono fun w c => show f w < u from fun k => c.2 (by lin)

end roots

/-! ### Unit vectors -/

/-- The scalar product. For unit vectors it is the cosine of the angle between them. -/
def dot [Num R] (p q : R × R) : R := p.1 * q.1 + p.2 * q.2

/-- The cross product. For unit vectors it is the sine of the angle from the first to the
second. -/
def cross [Num R] (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

/-- A vector of length one. It stands for a turn: `p.1` is the cosine and `p.2` the sine. -/
def Unit [Num R] (p : R × R) : Prop := p.1 * p.1 + p.2 * p.2 = 1

/-- The opposite vector. -/
def opp [Num R] (p : R × R) : R × R := (-p.1, -p.2)

section vectors

open FourSelectors (mulLE mulLT mulEQ zero_lt_one lt_or_ge)

variable [Num R] {p q r : R × R}

theorem Unit.opp (h : Unit p) : Unit (opp p) := by
  show -p.1 * -p.1 + -p.2 * -p.2 = 1
  have h : p.1 * p.1 + p.2 * p.2 = 1 := h
  lin

theorem opp_opp (p : R × R) : opp (opp p) = p :=
  Prod.ext (FourSelectors.neg_neg _) (FourSelectors.neg_neg _)

theorem dot_symm (p q : R × R) : dot p q = dot q p := by
  unfold dot
  ring

theorem dot_bound (hp : Unit p) (hq : Unit q) : -1 ≤ dot p q ∧ dot p q ≤ 1 := by
  have hp : p.1 * p.1 + p.2 * p.2 = 1 := hp
  have hq : q.1 * q.1 + q.2 * q.2 = 1 := hq
  unfold dot
  constructor
  · lin [square (p.1 + q.1), square (p.2 + q.2), zero_lt_one (R := R)]
  · lin [square (p.1 - q.1), square (p.2 - q.2), zero_lt_one (R := R)]

theorem Unit.bound (h : Unit p) : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
  have h : p.1 * p.1 + p.2 * p.2 = 1 := h
  constructor
  · have := less (a := -p.1) (b := 1) FourSelectors.zero_le_one (by lin [square p.2])
    lin
  · exact less FourSelectors.zero_le_one (by lin [square p.2])

/-- The cosine and the sine of a difference, seen from a unit vector. -/
theorem seen (h : Unit r) : dot r p * cross r q - cross r p * dot r q = cross p q ∧
    dot r p * dot r q + cross r p * cross r q = dot p q := by
  have h : r.1 * r.1 + r.2 * r.2 = 1 := h
  unfold dot cross
  constructor
  · have e : (r.1 * p.1 + r.2 * p.2) * (r.1 * q.2 - r.2 * q.1) -
      (r.1 * p.2 - r.2 * p.1) * (r.1 * q.1 + r.2 * q.2) =
      (r.1 * r.1 + r.2 * r.2) * (p.1 * q.2 - p.2 * q.1) := by ring
    rw [e, h]
    ring
  · have e : (r.1 * p.1 + r.2 * p.2) * (r.1 * q.1 + r.2 * q.2) +
      (r.1 * p.2 - r.2 * p.1) * (r.1 * q.2 - r.2 * q.1) =
      (r.1 * r.1 + r.2 * r.2) * (p.1 * q.1 + p.2 * q.2) := by ring
    rw [e, h]
    ring

theorem seen_unit (h : Unit r) (hp : Unit p) : Unit (dot r p, cross r p) := by
  have := (seen (p := p) (q := p) h).2
  have hp : dot p p = 1 := hp
  rw [hp] at this
  exact this

/-- On the upper half of the circle the vectors are in the order of their cosines. -/
theorem upper (hp : Unit p) (hq : Unit q) (p0 : 0 ≤ p.2) (q0 : 0 ≤ q.2) (h : q.1 < p.1)
    (not : ¬ (p.1 = 1 ∧ q.1 = -1)) : 0 < cross p q := by
  have hp : p.1 * p.1 + p.2 * p.2 = 1 := hp
  have hq : q.1 * q.1 + q.2 * q.2 = 1 := hq
  intro c
  have c : p.1 * q.2 - p.2 * q.1 ≤ 0 := c
  have key : (p.1 * q.2 - p.2 * q.1) * (p.1 * q.2 + p.2 * q.1) = (p.1 - q.1) * (p.1 + q.1) := by
    have e1 : p.2 * p.2 = 1 - p.1 * p.1 := by lin
    have e2 : q.2 * q.2 = 1 - q.1 * q.1 := by lin
    have e : (p.1 * q.2 - p.2 * q.1) * (p.1 * q.2 + p.2 * q.1) =
      p.1 * p.1 * (q.2 * q.2) - p.2 * p.2 * (q.1 * q.1) := by ring
    rw [e, e1, e2]
    ring
  rcases lt_or_ge 0 (p.1 + q.1) with s | s
  · have a : 0 ≤ p.1 := by lin
    have a := mulLE a q0
    lin [mulLT h s, mulLE c (show 0 ≤ p.1 * q.2 + p.2 * q.1 by lin)]
  · rcases lt_or_ge (p.1 + q.1) 0 with s' | s'
    · have a : q.1 ≤ 0 := by lin
      have a := mulLE p0 a
      lin [mulLT h s', mulLE c (show p.1 * q.2 + p.2 * q.1 ≤ 0 by lin)]
    · have e : q.1 = -p.1 := by lin
      have a : 0 < p.1 := by lin
      rw [e] at c
      have b : p.2 + q.2 ≤ 0 := Classical.byContradiction fun k => by
        have k : 0 < p.2 + q.2 := k
        lin [mulLT a k]
      have z : p.2 = 0 := by lin
      rw [z] at hp
      have one : p.1 = 1 := by
        refine Num.le_antisymm' _ _ (less FourSelectors.zero_le_one ?_) (less (FourSelectors.le_of_lt a) ?_)
        · lin
        · lin
      exact not ⟨one, by rw [e, one]⟩

end vectors

/-! ### Turning a unit vector around the circle

`hand a t` is a unit vector for every number `t`. It goes around once while `t` goes up by 6. At the
whole numbers 0 to 6 its first coordinate is `1`, `a`, `-a`, `-1`, `-a`, `a` and `1`, and between
them the first coordinate changes evenly. -/

section clock

open FourSelectors (mulLE mulLT mulEQ zero_lt_one lt_or_ge)

def corner [Num R] (a : R) (k : Int) : R :=
  if k % 6 = 0 then 1 else if k % 6 = 1 then a else if k % 6 = 2 then -a else
    if k % 6 = 3 then -1 else if k % 6 = 4 then -a else a

def side [Num R] (k : Int) : R := if k % 6 < 3 then 1 else -1

theorem corner_flip [Num R] (a : R) (k : Int) : corner a (k + 3) = -corner a k := by
  unfold corner
  rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with
    h | h | h | h | h | h
  · rw [h, show (k + 3) % 6 = 3 by omega]; simp
  · rw [h, show (k + 3) % 6 = 4 by omega]; simp
  · rw [h, show (k + 3) % 6 = 5 by omega]; simp; ring
  · rw [h, show (k + 3) % 6 = 0 by omega]; simp; ring
  · rw [h, show (k + 3) % 6 = 1 by omega]; simp; ring
  · rw [h, show (k + 3) % 6 = 2 by omega]; simp

theorem side_flip [Num R] (k : Int) : (side (k + 3) : R) = -side k := by
  unfold side
  by_cases h : k % 6 < 3
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
    ring

theorem side_square [Num R] (k : Int) : (side k * side k : R) = 1 := by
  unfold side
  split <;> ring

variable [Reals R] {a : R}

/-- The first coordinate in the cell that starts at `k`. -/
def even (a : R) (k : Int) (t : R) : R := corner a k + (t - int k) * (corner a (k + 1) - corner a k)

noncomputable def hand (a : R) (t : R) : R × R :=
  (even a (floor t) t, side (floor t) * root (1 - even a (floor t) t * even a (floor t) t))

theorem corner_bound (a0 : 0 < a) (a1 : a < 1) (k : Int) : -1 ≤ corner a k ∧ corner a k ≤ 1 := by
  unfold corner
  repeat' split
  all_goals constructor <;> lin [zero_lt_one (R := R)]

theorem even_start (k : Int) : even a k (int k) = corner a k := by
  unfold even
  ring

theorem even_end (k : Int) : even a k (int (k + 1)) = corner a (k + 1) := by
  unfold even
  rw [int_add, int_one]
  ring

theorem even_bound (a0 : 0 < a) (a1 : a < 1) {k : Int} {t : R} (h : int k ≤ t)
    (h' : t ≤ int (k + 1)) : -1 ≤ even a k t ∧ even a k t ≤ 1 := by
  have p := corner_bound a0 a1 k
  have q := corner_bound a0 a1 (k + 1)
  rw [int_add, int_one] at h'
  unfold even
  constructor
  · lin [mulLE h q.1, mulLE h' p.1]
  · lin [mulLE h q.2, mulLE h' p.2]

/-- The formula of a cell is right at both of its ends. -/
theorem hand_cell {k : Int} {t : R} (h : int k ≤ t) (h' : t ≤ int (k + 1)) :
    hand a t = (even a k t, side k * root (1 - even a k t * even a k t)) := by
  rcases lt_or_ge t (int (k + 1)) with c | c
  · unfold hand
    rw [floor_eq h c]
  · have e : t = int (k + 1) := Num.le_antisymm' _ _ h' c
    have f : floor t = k + 1 := floor_eq c (by rw [e]; exact int_lt (by omega))
    unfold hand
    rw [f, e, even_start, even_end]
    by_cases s : k % 6 = 2 ∨ k % 6 = 5
    · have z : root (1 - corner a (k + 1) * corner a (k + 1)) = 0 := by
        have one : corner a (k + 1) * corner a (k + 1) = 1 := by
          unfold corner
          rcases s with s | s
          · rw [show (k + 1) % 6 = 3 by omega]; simp; ring
          · rw [show (k + 1) % 6 = 0 by omega]; simp; ring
        rw [one]
        have r0 := root_nonneg (1 - 1 : R)
        have r1 := root_square (x := (1 - 1 : R)) (by lin)
        exact same_root r0 (FourSelectors.le_refl _) (by lin)
      rw [z, FourSelectors.mul_zero, FourSelectors.mul_zero]
    · have : (side (k + 1) : R) = side k := by
        unfold side
        by_cases h : k % 6 < 3
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      rw [this]

theorem hand_unit (a0 : 0 < a) (a1 : a < 1) (t : R) : Unit (hand a t) := by
  have b := even_bound a0 a1 (floor_low t) (FourSelectors.le_of_lt (floor_high t))
  have r := root_square (x := 1 - even a (floor t) t * even a (floor t) t) (by lin [mulLE b.1 b.2])
  show even a (floor t) t * even a (floor t) t + side (floor t) * root _ * (side (floor t) * root _) = _
  have e : ∀ x y : R, x * y * (x * y) = x * x * (y * y) := fun x y => by ring
  rw [e, side_square, r]
  ring

theorem hand_flip (t : R) : hand a (t + 3) = opp (hand a t) := by
  have f : floor (t + 3) = floor t + 3 := by rw [← int_three, floor_add]
  have g : even a (floor t + 3) (t + 3) = -even a (floor t) t := by
    unfold even
    rw [show floor t + 3 + 1 = floor t + 1 + 3 by omega, corner_flip, corner_flip, int_add, int_three]
    ring
  unfold hand opp
  rw [f, g, side_flip]
  refine Prod.ext rfl ?_
  show -side (floor t) * root (1 - -even a (floor t) t * -even a (floor t) t) =
    -(side (floor t) * root (1 - even a (floor t) t * even a (floor t) t))
  rw [show 1 - -even a (floor t) t * -even a (floor t) t = 1 - even a (floor t) t * even a (floor t) t by
    ring]
  ring

/-- Inside one cell the square of a step of a coordinate is at most four times the step of `t`. -/
theorem hand_steps (a0 : 0 < a) (a1 : a < 1) :
    (∀ (k : Int) (t t' : R), int k ≤ t → t ≤ t' → t' ≤ int (k + 1) →
      ((hand a t).1 - (hand a t').1) * ((hand a t).1 - (hand a t').1) ≤ 4 * (t' - t)) ∧
    (∀ (k : Int) (t t' : R), int k ≤ t → t ≤ t' → t' ≤ int (k + 1) →
      ((hand a t).2 - (hand a t').2) * ((hand a t).2 - (hand a t').2) ≤ 4 * (t' - t)) := by
  have step : ∀ (k : Int) (t t' : R), int k ≤ t → t ≤ t' → t' ≤ int (k + 1) →
      (even a k t - even a k t') * (even a k t - even a k t') ≤ 4 * (t' - t) ∧
      even a k t * even a k t - even a k t' * even a k t' ≤ 4 * (t' - t) ∧
      even a k t' * even a k t' - even a k t * even a k t ≤ 4 * (t' - t) := by
    intro k t t' h i h'
    have p := corner_bound a0 a1 k
    have q := corner_bound a0 a1 (k + 1)
    have b := even_bound a0 a1 h (Num.le_trans' _ _ _ i h')
    have b' := even_bound a0 a1 (Num.le_trans' _ _ _ h i) h'
    rw [int_add, int_one] at h'
    have e : even a k t - even a k t' = (t - t') * (corner a (k + 1) - corner a k) := by
      unfold even
      ring
    have s1 : even a k t - even a k t' ≤ 2 * (t' - t) := by
      rw [e]
      lin [mulLE i (show -2 ≤ corner a (k + 1) - corner a k by lin)]
    have s2 : even a k t' - even a k t ≤ 2 * (t' - t) := by
      lin [mulLE i (show corner a (k + 1) - corner a k ≤ 2 by lin)]
    refine ⟨?_, ?_, ?_⟩
    · rcases Num.le_total' (even a k t) (even a k t') with c | c
      · lin [mulLE c s2, mulLE c b'.2, mulLE c b.1]
      · lin [mulLE c s1, mulLE c b.2, mulLE c b'.1]
    · rcases Num.le_total' (even a k t) (even a k t') with c | c
      · lin [mulLE s2 b'.1, mulLE s2 b.1, mulLE c b'.1, mulLE c b.1]
      · lin [mulLE s1 b'.2, mulLE s1 b.2, mulLE c b'.2, mulLE c b.2]
    · rcases Num.le_total' (even a k t) (even a k t') with c | c
      · lin [mulLE s2 b'.2, mulLE s2 b.2, mulLE c b'.2, mulLE c b.2]
      · lin [mulLE s1 b'.1, mulLE s1 b.1, mulLE c b'.1, mulLE c b.1]
  constructor
  · intro k t t' h i h'
    rw [hand_cell h (Num.le_trans' _ _ _ i h'), hand_cell (Num.le_trans' _ _ _ h i) h']
    exact (step k t t' h i h').1
  · intro k t t' h i h'
    have b := even_bound a0 a1 h (Num.le_trans' _ _ _ i h')
    have b' := even_bound a0 a1 (Num.le_trans' _ _ _ h i) h'
    have ⟨_, s1, s2⟩ := step k t t' h i h'
    rw [hand_cell h (Num.le_trans' _ _ _ i h'), hand_cell (Num.le_trans' _ _ _ h i) h']
    show (side k * root (1 - even a k t * even a k t) - side k * root (1 - even a k t' * even a k t')) *
      (side k * root (1 - even a k t * even a k t) - side k * root (1 - even a k t' * even a k t')) ≤ _
    have r := root_square (x := 1 - even a k t * even a k t) (by lin [mulLE b.1 b.2])
    have r' := root_square (x := 1 - even a k t' * even a k t') (by lin [mulLE b'.1 b'.2])
    have n := root_nonneg (1 - even a k t * even a k t)
    have n' := root_nonneg (1 - even a k t' * even a k t')
    have e : ∀ x y z : R, (x * y - x * z) * (x * y - x * z) = x * x * ((y - z) * (y - z)) :=
      fun x y z => by ring
    rw [e, side_square]
    rcases Num.le_total' (root (1 - even a k t * even a k t)) (root (1 - even a k t' * even a k t')) with c | c
    · lin [mulLE c n]
    · lin [mulLE c n']

/-- Both coordinates change continuously. -/
theorem hand_continuous (a0 : 0 < a) (a1 : a < 1) :
    Continuous (fun t => (hand a t).1) ∧ Continuous (fun t => (hand a t).2) :=
  ⟨steady (FourSelectors.nat_nonneg 4) (hand_steps a0 a1).1,
    steady (FourSelectors.nat_nonneg 4) (hand_steps a0 a1).2⟩

theorem corner_values (a : R) : corner a 0 = 1 ∧ corner a 1 = a ∧ corner a 2 = -a ∧ corner a 3 = -1 := by
  unfold corner
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- On the first half of the circle the second coordinate is not negative. -/
theorem first_half {t : R} (h : 0 ≤ t) (h' : t ≤ 3) : 0 ≤ (hand a t).2 := by
  have a0 := floor_low t
  have k0 : 0 ≤ floor t := by
    have := lt_int (m := 0) (FourSelectors.lt_of_le_of_lt h (floor_high t))
    omega
  rcases lt_or_ge t 3 with c | c
  · have k3 : floor t < 3 := lt_int (FourSelectors.lt_of_le_of_lt a0 c)
    have s : (side (floor t) : R) = 1 := if_pos (by omega)
    show 0 ≤ side (floor t) * root _
    rw [s, FourSelectors.one_mul]
    exact root_nonneg _
  · have e : t = int (2 + 1) := Num.le_antisymm' _ _ h' c
    rw [hand_cell (k := 2) (by rw [e]; exact int_le (by omega)) (FourSelectors.le_of_eq e)]
    show 0 ≤ side 2 * root _
    rw [show (side 2 : R) = 1 from if_pos (by omega), FourSelectors.one_mul]
    exact root_nonneg _

/-- On the first half of the circle the first coordinate goes down. -/
theorem first_falls (a0 : 0 < a) (a1 : a < 1) {t t' : R} (h : 0 ≤ t) (i : t < t') (h' : t' ≤ 3) :
    (hand a t').1 < (hand a t).1 := by
  obtain ⟨c0, c1, c2, c3⟩ := corner_values a
  have drop : ∀ k : Int, 0 ≤ k → k < 3 → corner a (k + 1) < corner a k := by
    intro k p q
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · show corner a 1 < _
      lin
    · show corner a 2 < _
      lin
    · show corner a 3 < _
      lin
  -- inside one cell
  have cell : ∀ (k : Int) (t t' : R), 0 ≤ k → k < 3 → int k ≤ t → t < t' → t' ≤ int (k + 1) →
      (hand a t').1 < (hand a t).1 := by
    intro k t t' p q h i h'
    rw [hand_cell h (Num.le_trans' _ _ _ (FourSelectors.le_of_lt i) h'),
      hand_cell (Num.le_trans' _ _ _ h (FourSelectors.le_of_lt i)) h']
    show even a k t' < even a k t
    unfold even
    lin [mulLT i (drop k p q)]
  have two : ∀ (k : Int) (t t' : R), 0 ≤ k → k < 3 → int k ≤ t → t < t' →
      t' ≤ 3 → (hand a t').1 < (hand a t).1 := by
    have last : ∀ (t t' : R), int 2 ≤ t → t < t' → t' ≤ 3 → (hand a t').1 < (hand a t).1 :=
      fun t t' h i h' => cell 2 t t' (by omega) (by omega) h i h'
    have mid : ∀ (t t' : R), int 1 ≤ t → t < t' → t' ≤ 3 →
        (hand a t').1 < (hand a t).1 := by
      intro t t' h i h'
      rcases lt_or_ge (int 2) t' with c | c
      · rcases lt_or_ge t (int 2) with d | d
        · exact lt_trans (last _ _ (FourSelectors.le_refl _) c h')
            (cell 1 t (int 2) (by omega) (by omega) h d (FourSelectors.le_refl _))
        · exact last _ _ d i h'
      · exact cell 1 t t' (by omega) (by omega) h i c
    intro k t t' p q h i h'
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rcases lt_or_ge (int 1) t' with c | c
      · rcases lt_or_ge t (int 1) with d | d
        · exact lt_trans (mid _ _ (FourSelectors.le_refl _) c h')
            (cell 0 t (int 1) (by omega) (by omega) h d (FourSelectors.le_refl _))
        · exact mid _ _ d i h'
      · exact cell 0 t t' (by omega) (by omega) h i c
    · exact mid _ _ h i h'
    · exact last _ _ h i h'
  have k0 := lt_int (m := 0) (FourSelectors.lt_of_le_of_lt h (floor_high t))
  have k3 := lt_int (n := 3) (FourSelectors.lt_of_le_of_lt (floor_low t) (FourSelectors.lt_of_lt_of_le i h'))
  exact two (floor t) t t' (by omega) k3 (floor_low t) i h'

theorem hand_zero : hand a 0 = (1, 0) := by
  have e := hand_cell (a := a) (k := 0) (t := 0) (FourSelectors.le_refl _)
    (int_le (m := 0) (n := 0 + 1) (by omega))
  have f : even a 0 0 = 1 := (even_start (a := a) 0).trans (corner_values a).1
  rw [e, f]
  have r1 := root_square (x := (1 - 1 * 1 : R)) (by lin)
  have z : root (1 - 1 * 1 : R) = 0 := same_root (root_nonneg _) (FourSelectors.le_refl _) (by lin)
  rw [z, FourSelectors.mul_zero]

theorem hand_turn (t : R) (m : Int) : hand a (t + int (6 * m)) = hand a t := by
  have up : ∀ t : R, hand a (t + 6) = hand a t := fun t => by
    rw [show t + 6 = t + 3 + 3 by ring, hand_flip, hand_flip, opp_opp]
  have ups : ∀ (n : Nat) (t : R), hand a (t + int (6 * n)) = hand a t := by
    intro n
    induction n with
    | zero =>
      intro t
      rw [show (6 * ((0 : Nat) : Int)) = 0 by omega, int_zero, FourSelectors.add_zero]
    | succ n ih =>
      intro t
      rw [show 6 * ((n + 1 : Nat) : Int) = 6 * n + 6 by omega, int_add, int_six,
        show t + (int (6 * n) + 6) = t + int (6 * n) + 6 by ring, up, ih]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact ups n t
  · rw [← ups n (t + int (6 * -(n : Int))), show (6 * -(n : Int)) = -(6 * n) by omega, int_neg]
    congr 1
    ring

/-- **The order on the circle.** From `t` to a later `t'` that is less than half a turn ahead the
sine of the angle is positive. -/
theorem hand_order (a0 : 0 < a) (a1 : a < 1) {t t' : R} (h : t < t') (h' : t' < t + 3) :
    0 < cross (hand a t) (hand a t') := by
  -- first both in the first half
  have easy : ∀ t t' : R, 0 ≤ t → t < t' → t' ≤ 3 → t' < t + 3 → 0 < cross (hand a t) (hand a t') := by
    intro t t' p q r s
    refine upper (hand_unit a0 a1 _) (hand_unit a0 a1 _)
      (first_half p (Num.le_trans' _ _ _ (FourSelectors.le_of_lt q) r))
      (first_half (Num.le_trans' _ _ _ p (FourSelectors.le_of_lt q)) r) (first_falls a0 a1 p q r) ?_
    intro ⟨c, d⟩
    rcases lt_or_ge 0 t with k | k
    · have := first_falls a0 a1 (FourSelectors.le_refl _) k (Num.le_trans' _ _ _ (FourSelectors.le_of_lt q) r)
      rw [hand_zero, c] at this
      exact FourSelectors.lt_irrefl _ this
    · rcases lt_or_ge t' 3 with l | l
      · have := first_falls a0 a1 (Num.le_trans' _ _ _ p (FourSelectors.le_of_lt q)) l (FourSelectors.le_refl _)
        rw [d] at this
        have := (hand_unit a0 a1 3).bound.1
        lin
      · lin
  -- then the first one in the first half
  have next : ∀ t t' : R, 0 ≤ t → t ≤ 3 → t < t' → t' < t + 3 → 0 < cross (hand a t) (hand a t') := by
    intro t t' p q r s
    rcases Num.le_total' t' 3 with c | _
    · exact easy t t' p r c s
    · rcases lt_or_ge 3 t' with _ | d
      · have := easy (t' - 3) t (by lin) (by lin) q (by lin)
        have e := hand_flip (a := a) (t' - 3)
        rw [show t' - 3 + 3 = t' by ring] at e
        rw [e]
        unfold cross opp at *
        show 0 < (hand a t).1 * -(hand a (t' - 3)).2 - (hand a t).2 * -(hand a (t' - 3)).1
        lin
      · exact easy t t' p r d s
  -- then turned back by whole and half turns
  have k := floor_low t
  have k' := floor_high t
  have back : ∀ s : R, hand a s = hand a (s + int (6 * -(floor t / 6))) := fun s => (hand_turn s _).symm
  rw [back t, back t']
  have lo : 0 ≤ t + int (6 * -(floor t / 6)) := by
    have : (0 : R) ≤ int (floor t) + int (6 * -(floor t / 6)) := by
      rw [← int_add]
      exact int_nonneg (by omega)
    lin
  have hi : t + int (6 * -(floor t / 6)) ≤ 6 := by
    have : int (floor t + 1) + int (6 * -(floor t / 6)) ≤ (6 : R) := by
      rw [← int_add, ← int_six]
      exact int_le (by omega)
    lin
  generalize (int (6 * -(floor t / 6)) : R) = z at lo hi ⊢
  rcases Num.le_total' (t + z) 3 with c | c
  · exact next _ _ lo c (by lin) (by lin)
  · have := next (t + z - 3) (t' + z - 3) (by lin) (by lin) (by lin) (by lin)
    have e := hand_flip (a := a) (t + z - 3)
    have e' := hand_flip (a := a) (t' + z - 3)
    rw [show t + z - 3 + 3 = t + z by ring] at e
    rw [show t' + z - 3 + 3 = t' + z by ring] at e'
    rw [e, e']
    unfold cross opp at *
    show 0 < -(hand a (t + z - 3)).1 * -(hand a (t' + z - 3)).2 - -(hand a (t + z - 3)).2 * -(hand a (t' + z - 3)).1
    lin

/-- Seen from the place `s`, the cosine goes down for half a turn. -/
theorem hand_falls (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s ≤ t) (i : t ≤ t') (h' : t' ≤ s + 3) :
    dot (hand a s) (hand a t') ≤ dot (hand a s) (hand a t) := by
  have us := hand_unit a0 a1 s
  have ut := hand_unit a0 a1 t
  have ut' := hand_unit a0 a1 t'
  rcases lt_or_ge s t with h | g
  · rcases lt_or_ge t' (s + 3) with h' | g'
    · rcases lt_or_ge t t' with i | g
      · have p := hand_order a0 a1 h (lt_trans i h')
        have q := hand_order a0 a1 (lt_trans h i) h'
        have r := hand_order a0 a1 i (by lin)
        rw [← (seen us).1] at r
        refine Classical.byContradiction fun c => ?_
        have := upper (seen_unit us ut') (seen_unit us ut) (FourSelectors.le_of_lt q)
          (FourSelectors.le_of_lt p) c (fun d => by
            have n : dot (hand a s) (hand a t') = 1 := d.1
            have u := seen_unit us ut'
            have u : dot (hand a s) (hand a t') * dot (hand a s) (hand a t') +
              cross (hand a s) (hand a t') * cross (hand a s) (hand a t') = 1 := u
            rw [n] at u
            lin [mulLT q q])
        have this : 0 < dot (hand a s) (hand a t') * cross (hand a s) (hand a t) -
          cross (hand a s) (hand a t') * dot (hand a s) (hand a t) := this
        lin
      · rw [Num.le_antisymm' _ _ i g]
        exact FourSelectors.le_refl _
    · rw [Num.le_antisymm' _ _ h' g', hand_flip]
      have b := (dot_bound us ut).1
      have u : (hand a s).1 * (hand a s).1 + (hand a s).2 * (hand a s).2 = 1 := us
      have e : dot (hand a s) (opp (hand a s)) = -1 := by
        show (hand a s).1 * -(hand a s).1 + (hand a s).2 * -(hand a s).2 = -1
        lin
      rw [e]
      exact b
  · rw [Num.le_antisymm' _ _ g h]
    have u : dot (hand a s) (hand a s) = 1 := us
    rw [u]
    exact (dot_bound us ut').2

/-- Seen from the place `s`, the sine is not negative for half a turn. -/
theorem hand_ahead (a0 : 0 < a) (a1 : a < 1) {s t : R} (h : s ≤ t) (h' : t ≤ s + 3) :
    0 ≤ cross (hand a s) (hand a t) := by
  rcases lt_or_ge s t with g | g
  · rcases lt_or_ge t (s + 3) with g' | g'
    · exact FourSelectors.le_of_lt (hand_order a0 a1 g g')
    · rw [Num.le_antisymm' _ _ h' g', hand_flip]
      show 0 ≤ (hand a s).1 * -(hand a s).2 - (hand a s).2 * -(hand a s).1
      lin
  · rw [Num.le_antisymm' _ _ g h]
    show 0 ≤ (hand a s).1 * (hand a s).2 - (hand a s).2 * (hand a s).1
    lin

theorem hand_drops (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s ≤ t) (i : t < t') (h' : t' ≤ s + 3) :
    dot (hand a s) (hand a t') < dot (hand a s) (hand a t) := by
  have us := hand_unit a0 a1 s
  have ut := seen_unit us (hand_unit a0 a1 t)
  have ut' := seen_unit us (hand_unit a0 a1 t')
  have le := hand_falls a0 a1 h (FourSelectors.le_of_lt i) h'
  intro c
  have e : dot (hand a s) (hand a t) = dot (hand a s) (hand a t') := Num.le_antisymm' _ _ c le
  have ut : dot (hand a s) (hand a t) * dot (hand a s) (hand a t) +
    cross (hand a s) (hand a t) * cross (hand a s) (hand a t) = 1 := ut
  have ut' : dot (hand a s) (hand a t') * dot (hand a s) (hand a t') +
    cross (hand a s) (hand a t') * cross (hand a s) (hand a t') = 1 := ut'
  have f : cross (hand a s) (hand a t) = cross (hand a s) (hand a t') :=
    same_root (hand_ahead a0 a1 h (by lin)) (hand_ahead a0 a1 (by lin) h') (by rw [e] at ut; lin)
  rcases lt_or_ge t' (t + 3) with n | n
  · have p := hand_order a0 a1 i n
    rw [← (seen us).1, e, f] at p
    lin
  · have z : t = s := Num.le_antisymm' _ _ (by lin) h
    have z' : t' = s + 3 := by lin
    have u : (hand a s).1 * (hand a s).1 + (hand a s).2 * (hand a s).2 = 1 := us
    rw [z, z', hand_flip] at e
    have e : (hand a s).1 * (hand a s).1 + (hand a s).2 * (hand a s).2 =
      (hand a s).1 * -(hand a s).1 + (hand a s).2 * -(hand a s).2 := e
    lin [zero_lt_one (R := R)]

/-- Seen from the place `s`, the cosine goes up in the half turn before it. -/
theorem hand_rises (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s - 3 ≤ t) (i : t ≤ t') (h' : t' ≤ s) :
    dot (hand a s) (hand a t) ≤ dot (hand a s) (hand a t') := by
  have := hand_falls a0 a1 h i (by lin)
  have e := hand_flip (a := a) (s - 3)
  rw [show s - 3 + 3 = s by ring] at e
  rw [e]
  unfold dot opp at *
  show -(hand a (s - 3)).1 * (hand a t).1 + -(hand a (s - 3)).2 * (hand a t).2 ≤
    -(hand a (s - 3)).1 * (hand a t').1 + -(hand a (s - 3)).2 * (hand a t').2
  lin

theorem hand_climbs (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s - 3 ≤ t) (i : t < t') (h' : t' ≤ s) :
    dot (hand a s) (hand a t) < dot (hand a s) (hand a t') := by
  have := hand_drops a0 a1 h i (by lin)
  have e := hand_flip (a := a) (s - 3)
  rw [show s - 3 + 3 = s by ring] at e
  rw [e]
  unfold dot opp at *
  show -(hand a (s - 3)).1 * (hand a t).1 + -(hand a (s - 3)).2 * (hand a t).2 <
    -(hand a (s - 3)).1 * (hand a t').1 + -(hand a (s - 3)).2 * (hand a t').2
  lin

/-- Every unit vector is reached. -/
theorem hand_onto (a0 : 0 < a) (a1 : a < 1) {p : R × R} (hp : Unit p) : ∃ t, hand a t = p := by
  obtain ⟨c0, c1, c2, c3⟩ := corner_values a
  have top : ∀ p : R × R, Unit p → 0 ≤ p.2 → ∃ t, hand a t = p := by
    intro p hp h
    have ⟨b0, b1⟩ := hp.bound
    have hp : p.1 * p.1 + p.2 * p.2 = 1 := hp
    have use : ∀ k : Int, 0 ≤ k → k < 3 → corner a (k + 1) < corner a k → corner a (k + 1) ≤ p.1 →
        p.1 ≤ corner a k → ∃ t, hand a t = p := by
      intro k k0 k3 d l u
      obtain ⟨i, e⟩ := inverse (show 0 < corner a k - corner a (k + 1) by lin)
      have i0 := FourSelectors.le_of_lt i
      have low : int k ≤ int k + (corner a k - p.1) * Num.inv (corner a k - corner a (k + 1)) := by
        lin [mulLE u i0]
      have high : int k + (corner a k - p.1) * Num.inv (corner a k - corner a (k + 1)) ≤ int (k + 1) := by
        rw [int_add, int_one]
        lin [mulLE l i0]
      refine ⟨_, (hand_cell low high).trans ?_⟩
      have f : even a k (int k + (corner a k - p.1) * Num.inv (corner a k - corner a (k + 1))) = p.1 := by
        unfold even
        have : corner a k + (int k + (corner a k - p.1) * Num.inv (corner a k - corner a (k + 1)) - int k) *
            (corner a (k + 1) - corner a k) = corner a k - (corner a k - p.1) *
              ((corner a k - corner a (k + 1)) * Num.inv (corner a k - corner a (k + 1))) := by ring
        rw [this, e]
        ring
      rw [f]
      refine Prod.ext rfl ?_
      show side k * root _ = p.2
      rw [show (side k : R) = 1 from if_pos (by omega), FourSelectors.one_mul]
      exact same_root (root_nonneg _) h ((root_square (by lin [square p.2])).trans (by lin))
    rcases Num.le_total' a p.1 with c | c
    · exact use 0 (by omega) (by omega) (by show corner a 1 < _; lin) (by show corner a 1 ≤ _; lin) (by lin)
    · rcases Num.le_total' (-a) p.1 with d | d
      · exact use 1 (by omega) (by omega) (by show corner a 2 < _; lin) (by show corner a 2 ≤ _; lin) (by lin)
      · exact use 2 (by omega) (by omega) (by show corner a 3 < _; lin) (by show corner a 3 ≤ _; lin) (by lin)
  rcases Num.le_total' 0 p.2 with h | h
  · exact top p hp h
  · obtain ⟨t, e⟩ := top (opp p) hp.opp (show 0 ≤ -p.2 by lin)
    exact ⟨t + 3, by rw [hand_flip, e, opp_opp]⟩

end clock

/-! ### Sectors of a disc -/

section sectors

open FourSelectors (mulLE mulLT mulEQ zero_lt_one lt_or_ge)

/-- A sector of a disc of radius `l` around the axis. The unit vector `d` is its middle line, and
`k` is the cosine of the angle from there to its edges. A point at the distance `ρ` from the axis
is in it if `ρ ≤ l` and the angle to the middle line is at most the angle of the edges. -/
def Sector [Num R] (l k : R) (d : R × R) (u v : R) : Prop :=
  ∃ ρ, 0 ≤ ρ ∧ ρ ≤ l ∧ u * u + v * v = ρ * ρ ∧ ρ * k ≤ u * d.1 + v * d.2

/-- The shape `S` after the turn `p` around the axis. A point is in it if the point that is turned
back is in `S`. -/
def Turned [Num R] (p : R × R) (S : R → R → Prop) (u v : R) : Prop :=
  S (p.1 * u + p.2 * v) (p.1 * v - p.2 * u)

/-- The direction on the part that points to the other layer after the turn `q`. -/
def toward (q : R × R) : R × R := (q.2, q.1)

variable [Num R]

/-- A turned fan, seen from the direction to the other layer. -/
theorem fan_iff {p : R × R} (hp : Unit p) (q : R × R) (l k u v : R) :
    Turned p (Sector l k (toward q)) u v ↔
      ∃ ρ, 0 ≤ ρ ∧ ρ ≤ l ∧ u * u + v * v = ρ * ρ ∧ ρ * k ≤ v * dot q p - u * cross q p := by
  have hp : p.1 * p.1 + p.2 * p.2 = 1 := hp
  have e1 : (p.1 * u + p.2 * v) * (p.1 * u + p.2 * v) + (p.1 * v - p.2 * u) * (p.1 * v - p.2 * u) =
      u * u + v * v := by
    have : (p.1 * u + p.2 * v) * (p.1 * u + p.2 * v) + (p.1 * v - p.2 * u) * (p.1 * v - p.2 * u) =
      (p.1 * p.1 + p.2 * p.2) * (u * u + v * v) := by ring
    rw [this, hp]
    ring
  have e2 : (p.1 * u + p.2 * v) * q.2 + (p.1 * v - p.2 * u) * q.1 = v * dot q p - u * cross q p := by
    unfold dot cross
    ring
  unfold Turned Sector toward
  rw [e1, e2]

/-- Two unit vectors on the upper half of the circle that are in the order of their angles are in
the order of their cosines. -/
theorem upper_le {p q : R × R} (hp : Unit p) (hq : Unit q) (p0 : 0 ≤ p.2) (q0 : 0 ≤ q.2)
    (c : cross p q ≤ 0) (d : 0 < dot p q) : p.1 ≤ q.1 := by
  refine Classical.byContradiction fun h => ?_
  refine upper hp hq p0 q0 h (fun ⟨a, b⟩ => ?_) c
  have hp : p.1 * p.1 + p.2 * p.2 = 1 := hp
  have hq : q.1 * q.1 + q.2 * q.2 = 1 := hq
  have d : 0 < p.1 * q.1 + p.2 * q.2 := d
  rw [a] at hp d
  rw [b] at hq d
  lin [square (p.2 - q.2)]

/-- **The tolerance for thick fans.** Let `z` be the angle of a fan to the crossing line and `w` the
angle of its edges, and let a point of the fan be seen from the line at the angle `e`, which is at
most `d`. Then `z` is at most `w + d`. All angles are given by their cosine and sine. -/
theorem tolerance {z w d e : R × R} (hz : Unit z) (hw : Unit w) (hd : Unit d) (he : Unit e)
    (z0 : 0 ≤ z.2) (w0 : 0 ≤ w.2) (d0 : 0 ≤ d.2) (e0 : 0 ≤ e.2) (dp : 0 < d.1) (ep : 0 < e.1)
    (slope : e.2 * d.1 ≤ d.2 * e.1) (room : 0 ≤ w.2 * d.1 + w.1 * d.2)
    (touch : w.1 ≤ z.1 * e.1 + z.2 * e.2) : w.1 * d.1 - w.2 * d.2 ≤ z.1 := by
  have hz' : z.1 * z.1 + z.2 * z.2 = 1 := hz
  have hw' : w.1 * w.1 + w.2 * w.2 = 1 := hw
  have hd' : d.1 * d.1 + d.2 * d.2 = 1 := hd
  have he' : e.1 * e.1 + e.2 * e.2 = 1 := he
  have w1 := hw.bound.2
  refine Classical.byContradiction fun c => ?_
  have c : z.1 < w.1 * d.1 - w.2 * d.2 := c
  have dp' := FourSelectors.le_of_lt dp
  have ep' := FourSelectors.le_of_lt ep
  -- the sum `w + d`
  have hs : Unit (w.1 * d.1 - w.2 * d.2, w.2 * d.1 + w.1 * d.2) := by
    have e : (w.1 * d.1 - w.2 * d.2) * (w.1 * d.1 - w.2 * d.2) +
      (w.2 * d.1 + w.1 * d.2) * (w.2 * d.1 + w.1 * d.2) =
      (w.1 * w.1 + w.2 * w.2) * (d.1 * d.1 + d.2 * d.2) := by ring
    rw [hw', hd'] at e
    show (w.1 * d.1 - w.2 * d.2) * (w.1 * d.1 - w.2 * d.2) +
      (w.2 * d.1 + w.1 * d.2) * (w.2 * d.1 + w.1 * d.2) = 1
    lin
  have low : z.1 < d.1 := by lin [mulLE w1 dp', mulLE w0 d0]
  -- `z` is at least `d`
  have a1 : 0 ≤ z.2 * d.1 - z.1 * d.2 := by
    rcases Num.le_total' z.1 0 with n | n
    · lin [mulLE n d0, mulLE z0 dp']
    · have q : d.2 ≤ z.2 := less z0 (by lin [mulLE n (FourSelectors.le_of_lt low), mulLE dp' (FourSelectors.le_of_lt low)])
      lin [mulLE q dp', mulLE d0 (FourSelectors.le_of_lt low)]
  have a2 : 0 ≤ z.2 * e.1 - z.1 * e.2 := by
    rcases Num.le_total' z.1 0 with n | n
    · lin [mulLE n e0, mulLE z0 ep']
    · refine Classical.byContradiction fun k => ?_
      have k : z.2 * e.1 - z.1 * e.2 < 0 := k
      lin [mulLT dp k, mulLE n slope, mulLE ep' a1]
  have turn : ∀ x y : R × R, Unit x → Unit y → Unit (x.1 * y.1 + x.2 * y.2, x.2 * y.1 - x.1 * y.2) := by
    intro x y hx hy
    have hx : x.1 * x.1 + x.2 * x.2 = 1 := hx
    have hy : y.1 * y.1 + y.2 * y.2 = 1 := hy
    have e : (x.1 * y.1 + x.2 * y.2) * (x.1 * y.1 + x.2 * y.2) +
      (x.2 * y.1 - x.1 * y.2) * (x.2 * y.1 - x.1 * y.2) =
      (x.1 * x.1 + x.2 * x.2) * (y.1 * y.1 + y.2 * y.2) := by ring
    rw [hx, hy] at e
    show (x.1 * y.1 + x.2 * y.2) * (x.1 * y.1 + x.2 * y.2) +
      (x.2 * y.1 - x.1 * y.2) * (x.2 * y.1 - x.1 * y.2) = 1
    lin
  -- `z - e` is at least `z - d`
  have b1 := upper_le (turn z e hz he) (turn z d hz hd) a2 a1 (by
    show (z.1 * e.1 + z.2 * e.2) * (z.2 * d.1 - z.1 * d.2) -
      (z.2 * e.1 - z.1 * e.2) * (z.1 * d.1 + z.2 * d.2) ≤ 0
    have e : (z.1 * e.1 + z.2 * e.2) * (z.2 * d.1 - z.1 * d.2) -
      (z.2 * e.1 - z.1 * e.2) * (z.1 * d.1 + z.2 * d.2) =
      (z.1 * z.1 + z.2 * z.2) * (e.2 * d.1 - d.2 * e.1) := by ring
    rw [e, hz']
    lin) (by
    show 0 < (z.1 * e.1 + z.2 * e.2) * (z.1 * d.1 + z.2 * d.2) +
      (z.2 * e.1 - z.1 * e.2) * (z.2 * d.1 - z.1 * d.2)
    have e : (z.1 * e.1 + z.2 * e.2) * (z.1 * d.1 + z.2 * d.2) +
      (z.2 * e.1 - z.1 * e.2) * (z.2 * d.1 - z.1 * d.2) =
      (z.1 * z.1 + z.2 * z.2) * (e.1 * d.1 + e.2 * d.2) := by ring
    rw [e, hz']
    lin [mulLT ep dp, mulLE e0 d0])
  have b1 : z.1 * e.1 + z.2 * e.2 ≤ z.1 * d.1 + z.2 * d.2 := b1
  -- and `z - d` is more than `w`
  have b2 : 0 < (w.1 * d.1 - w.2 * d.2) * z.2 - (w.2 * d.1 + w.1 * d.2) * z.1 :=
    upper hs hz room z0 c (fun ⟨p, n⟩ => by
      have p : w.1 * d.1 - w.2 * d.2 = 1 := p
      have q := hd.bound.2
      have one : 1 ≤ w.1 := Classical.byContradiction fun k => by
        have k : w.1 < 1 := k
        lin [mulLT k dp, mulLE w0 d0]
      have zz : z.2 ≤ 0 := less (FourSelectors.le_refl _) (by rw [n] at hz'; lin)
      rw [n] at touch
      lin [mulLE zz e0, zero_lt_one (R := R)])
  have y1 : w.1 ≤ z.1 * d.1 + z.2 * d.2 := Num.le_trans' _ _ _ touch b1
  have uy := turn z d hz hd
  rcases lt_or_ge w.1 (z.1 * d.1 + z.2 * d.2) with m | m
  · have b3 : 0 < (z.1 * d.1 + z.2 * d.2) * w.2 - (z.2 * d.1 - z.1 * d.2) * w.1 :=
      upper uy hw a1 w0 m (fun ⟨_, n⟩ => by
        have n : w.1 = -1 := n
        rw [n] at hw' room c
        have w2 : w.2 ≤ 0 := less (FourSelectors.le_refl _) (by lin)
        have d2 : d.2 ≤ 0 := by lin [mulLE w2 dp']
        have d1 : 1 ≤ d.1 := less dp' (by lin [mulLE d2 d0])
        lin [hz.bound.1, mulLE w0 d0])
    lin
  · have e1 : w.1 = z.1 * d.1 + z.2 * d.2 := Num.le_antisymm' _ _ y1 m
    have uy : (z.1 * d.1 + z.2 * d.2) * (z.1 * d.1 + z.2 * d.2) +
      (z.2 * d.1 - z.1 * d.2) * (z.2 * d.1 - z.1 * d.2) = 1 := uy
    have e2 : w.2 = z.2 * d.1 - z.1 * d.2 := same_root w0 a1 (by rw [← e1] at uy; lin)
    have e3 : (w.1 * d.1 - w.2 * d.2) * z.2 - (w.2 * d.1 + w.1 * d.2) * z.1 =
      w.1 * (z.2 * d.1 - z.1 * d.2) - w.2 * (z.1 * d.1 + z.2 * d.2) := by ring
    rw [e3, ← e1, ← e2] at b2
    lin

/-- **The turning lemma for thick fans.** A shaft turns away from the crossing line, and then it is
at the cosine `C'`. Before that it was at the cosine `C`, on the same side of the line. If now the
fan reaches the height `v` inside the strip, it did before. -/
theorem easing {C S C' S' l k u v t : R} (hz : C * C + S * S = 1) (hz' : C' * C' + S' * S' = 1)
    (near : C' ≤ C) (same : (0 ≤ S ∧ 0 ≤ S') ∨ (S ≤ 0 ∧ S' ≤ 0)) (k2 : 2 * k ≤ 1)
    (ut : -t ≤ u ∧ u ≤ t) (tv : t ≤ v) (vp : 0 < v)
    (h : ∃ ρ, 0 ≤ ρ ∧ ρ ≤ l ∧ u * u + v * v = ρ * ρ ∧ ρ * k ≤ v * C' - u * S') :
    ∃ u', (-t ≤ u' ∧ u' ≤ t) ∧
      ∃ ρ, 0 ≤ ρ ∧ ρ ≤ l ∧ u' * u' + v * v = ρ * ρ ∧ ρ * k ≤ v * C - u' * S := by
  obtain ⟨ρ, r0, rl, e, touch⟩ := h
  have v0 := FourSelectors.le_of_lt vp
  rcases Num.le_total' k C with c | c
  · have rv : v ≤ ρ := less r0 (by lin [square u])
    exact ⟨0, by constructor <;> lin, v, v0, Num.le_trans' _ _ _ rv rl, by ring, by lin [mulLE c v0]⟩
  · -- the offset on the near side
    have go : ∀ m T T' : R, 0 ≤ m → m ≤ v → 0 ≤ T → 0 ≤ T' → C * C + T * T = 1 →
        C' * C' + T' * T' = 1 → v * C' + m * T' ≤ v * C + m * T := by
      intro m T T' m0 mv p q a b
      have f : ∀ x y : R, 2 * x ≤ 1 → 0 ≤ y → x * x + y * y = 1 → x ≤ y := by
        intro x y a b c
        rcases Num.le_total' x 0 with n | n
        · lin
        · exact less b (by lin [mulLE a n, mulLE n n])
      have f1 := f C T (by lin) p a
      have f2 := f C' T' (by lin) q b
      have g : 0 ≤ v * (T + T') - m * (C + C') := by
        lin [mulLE mv (show 0 ≤ T + T' by lin), mulLE m0 (show C + C' ≤ T + T' by lin)]
      rcases lt_or_ge 0 (T + T') with n | n
      · refine Classical.byContradiction fun o => ?_
        have o : v * C + m * T < v * C' + m * T' := o
        have i : (v * C + m * T - (v * C' + m * T')) * (T + T') =
            (C - C') * (v * (T + T') - m * (C + C')) + m * ((C * C + T * T) - (C' * C' + T' * T')) := by
          ring
        rw [a, b] at i
        lin [mulLT n o, mulLE near g]
      · have z : T = 0 := by lin
        have z' : T' = 0 := by lin
        rw [z, z']
        lin [mulLE near v0]
    have bound : (0 ≤ u ∧ u ≤ v) ∨ (u ≤ 0 ∧ -u ≤ v) := by
      rcases Num.le_total' 0 u with n | n
      · exact .inl ⟨n, by lin⟩
      · exact .inr ⟨n, by lin⟩
    have both : ∀ m : R, 0 ≤ m → m ≤ v → m ≤ t → m * m = u * u → (ρ * k ≤ v * C' + m * S' ∨
        ρ * k ≤ v * C' - m * S') → ∃ u', (-t ≤ u' ∧ u' ≤ t) ∧
        ∃ ρ, 0 ≤ ρ ∧ ρ ≤ l ∧ u' * u' + v * v = ρ * ρ ∧ ρ * k ≤ v * C - u' * S := by
      intro m m0 mv mt mu d
      rcases same with ⟨s, s'⟩ | ⟨s, s'⟩
      · refine ⟨-m, by constructor <;> lin, ρ, r0, rl, by rw [← e, ← mu]; ring, ?_⟩
        have := go m S S' m0 mv s s' hz hz'
        rcases d with d | d
        · lin
        · lin [mulLE m0 s']
      · refine ⟨m, by constructor <;> lin, ρ, r0, rl, by rw [← e, ← mu], ?_⟩
        have := go m (-S) (-S') m0 mv (by lin) (by lin) (by lin) (by lin)
        rcases d with d | d
        · lin [mulLE m0 s']
        · lin
    rcases bound with ⟨n, n'⟩ | ⟨n, n'⟩
    · exact both u n n' ut.2 rfl (.inr touch)
    · exact both (-u) (by lin) n' (by lin) (by ring) (.inl (by lin))

end sectors

/-! ### Fans at places of a shaft

From now on a shaft has whole numbers of units for its angles, with `N` units for each of the six
parts of the circle. -/

section places

open FourSelectors (mulLE mulLT mulEQ zero_lt_one lt_or_ge)
open CrossedShafts (Within Amid)

variable [Reals R] {a : R} {N : Int}

/-- The unit vector of a shaft at the angle `θ`. -/
noncomputable def pose (a : R) (N : Int) (θ : R) : R × R := hand a (θ * Num.inv (int N))

theorem unit_pos (hN : 0 < N) : 0 < (Num.inv (int N) : R) ∧ (int N : R) * Num.inv (int N) = 1 :=
  inverse (int_lt (R := R) hN)

theorem pose_mark (hN : 0 < N) (k : Int) : pose a N (mark (N * k)) = hand a (int k) := by
  unfold pose
  rw [mark_eq, int_mul]
  congr 1
  have : (int N * int k * Num.inv (int N) : R) = int N * Num.inv (int N) * int k := by ring
  rw [this, (unit_pos hN).2]
  ring

theorem pose_unit (a0 : 0 < a) (a1 : a < 1) (θ : R) : Unit (pose a N θ) := hand_unit a0 a1 _

theorem pose_turn (hN : 0 < N) (θ : R) (m : Int) : pose a N (θ + int (6 * N * m)) = pose a N θ := by
  unfold pose
  rw [← hand_turn (θ * Num.inv (int N)) m, int_mul, int_mul, int_mul]
  congr 1
  have : (θ + int 6 * int N * int m) * Num.inv (int N) =
    θ * Num.inv (int N) + int 6 * (int N * Num.inv (int N)) * int m := by ring
  rw [this, (unit_pos hN).2]
  ring

theorem pose_onto (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {p : R × R} (hp : Unit p) :
    ∃ θ, pose a N θ = p := by
  obtain ⟨t, e⟩ := hand_onto a0 a1 hp
  refine ⟨t * int N, ?_⟩
  unfold pose
  rw [← e]
  congr 1
  have : t * int N * Num.inv (int N) = t * (int N * Num.inv (int N)) := by ring
  rw [this, (unit_pos hN).2]
  ring

theorem pose_continuous (N : Int) (a0 : 0 < a) (a1 : a < 1) {f : R → R} (hf : Continuous f) :
    Continuous (fun t => (pose a N (f t)).1) ∧ Continuous (fun t => (pose a N (f t)).2) := by
  have scale : Continuous fun t : R => t * Num.inv (int N) := by
    refine steady (M := Num.inv (int N) * Num.inv (int N)) (square _) fun k t t' h i h' => ?_
    rw [int_add, int_one] at h'
    have e : (t * Num.inv (int N) - t' * Num.inv (int N)) * (t * Num.inv (int N) - t' * Num.inv (int N)) =
      Num.inv (int N) * Num.inv (int N) * ((t' - t) * (t' - t)) := by ring
    rw [e]
    have d : (t' - t) * (t' - t) ≤ t' - t := by lin [mulLE i (show t' - t ≤ 1 by lin)]
    lin [mulLE (square (Num.inv (int N) : R)) d]
  have ⟨c, s⟩ := hand_continuous a0 a1
  exact ⟨c.comp (scale.comp hf), s.comp (scale.comp hf)⟩

theorem scaled (hN : 0 < N) {s t : R} (h : s ≤ t) : s * Num.inv (int N) ≤ t * Num.inv (int N) := by
  lin [mulLE h (FourSelectors.le_of_lt (unit_pos (R := R) hN).1)]

theorem scaled_half (hN : 0 < N) (s : R) :
    (s + int (3 * N)) * Num.inv (int N) = s * Num.inv (int N) + 3 := by
  have : (s + int 3 * int N) * Num.inv (int N) = s * Num.inv (int N) + int 3 * (int N * Num.inv (int N)) := by
    ring
  rw [int_mul, this, (unit_pos hN).2, int_three]
  ring

theorem pose_falls (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s ≤ t) (i : t ≤ t')
    (h' : t' ≤ s + int (3 * N)) :
    dot (pose a N s) (pose a N t') ≤ dot (pose a N s) (pose a N t) := by
  refine hand_falls a0 a1 (scaled hN h) (scaled hN i) ?_
  rw [← scaled_half hN]
  exact scaled hN h'

theorem pose_rises (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s ≤ t + int (3 * N))
    (i : t ≤ t') (h' : t' ≤ s) : dot (pose a N s) (pose a N t) ≤ dot (pose a N s) (pose a N t') := by
  refine hand_rises a0 a1 ?_ (scaled hN i) (scaled hN h')
  have := scaled hN h
  rw [scaled_half hN] at this
  lin

theorem pose_ahead (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {s t : R} (h : s ≤ t)
    (h' : t ≤ s + int (3 * N)) : 0 ≤ cross (pose a N s) (pose a N t) := by
  refine hand_ahead a0 a1 (scaled hN h) ?_
  rw [← scaled_half hN]
  exact scaled hN h'

theorem pose_behind (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {s t : R} (h : s ≤ t + int (3 * N))
    (h' : t ≤ s) : cross (pose a N s) (pose a N t) ≤ 0 := by
  have := pose_ahead hN a0 a1 h' h
  unfold cross at *
  lin

theorem scaled_lt (hN : 0 < N) {s t : R} (h : s < t) : s * Num.inv (int N) < t * Num.inv (int N) := by
  lin [mulLT h (unit_pos (R := R) hN).1]

theorem pose_drops (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s ≤ t) (i : t < t')
    (h' : t' ≤ s + int (3 * N)) :
    dot (pose a N s) (pose a N t') < dot (pose a N s) (pose a N t) := by
  refine hand_drops a0 a1 (scaled hN h) (scaled_lt hN i) ?_
  rw [← scaled_half hN]
  exact scaled hN h'

theorem pose_climbs (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {s t t' : R} (h : s ≤ t + int (3 * N))
    (i : t < t') (h' : t' ≤ s) : dot (pose a N s) (pose a N t) < dot (pose a N s) (pose a N t') := by
  refine hand_climbs a0 a1 ?_ (scaled_lt hN i) (scaled hN h')
  have := scaled hN h
  rw [scaled_half hN] at this
  lin

/-- If the cosine seen from the place `p` is at least the one at `w` units to both sides, then the
angle is within `w` units of the place, up to whole turns. -/
theorem from_cosine (hN : 0 < N) (a0 : 0 < a) (a1 : a < 1) {w p : Int} (w0 : 0 ≤ w) (w3 : w ≤ 3 * N)
    {k θ : R} (i : dot (pose a N (mark p)) (pose a N (mark (p + w))) ≤ k)
    (j : dot (pose a N (mark p)) (pose a N (mark (p - w))) ≤ k)
    (h : k ≤ dot (pose a N (mark p)) (pose a N θ)) : ∃ m : Int, Within w (p + 6 * N * m) θ := by
  have f0 := floor_low θ
  have f1 := floor_high θ
  -- bring the angle to the half turns around the place
  have e := Int.ediv_add_emod (floor θ - p + 3 * N) (6 * N)
  have e0 := Int.emod_nonneg (floor θ - p + 3 * N) (show 6 * N ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos (floor θ - p + 3 * N) (show 0 < 6 * N by omega)
  generalize (floor θ - p + 3 * N) / (6 * N) = m at e
  generalize (floor θ - p + 3 * N) % (6 * N) = z at e e0 e1
  have back : pose a N θ = pose a N (θ + int (6 * N * -m)) := (pose_turn hN _ _).symm
  have up : 0 ≤ (int w : R) := int_nonneg w0
  have up' : (int w : R) ≤ int (3 * N) := int_le w3
  have minus : (int (6 * N * -m) : R) = -int (6 * N * m) := by rw [Int.mul_neg, int_neg]
  rw [back, minus] at h
  have l : int p - int (3 * N) + int (6 * N * m) ≤ θ := by
    refine Num.le_trans' _ _ _ ?_ f0
    rw [← int_minus, ← int_add]
    exact int_le (by omega)
  have u : θ ≤ int p + int (3 * N) + int (6 * N * m) := by
    refine Num.le_trans' _ _ _ (FourSelectors.le_of_lt f1) ?_
    rw [← int_add, ← int_add]
    exact int_le (by omega)
  refine ⟨m, ?_, ?_⟩
  · show mark (p + 6 * N * m - w) ≤ θ
    refine Classical.byContradiction fun c => ?_
    have c : θ < mark (p + 6 * N * m - w) := c
    rw [mark_eq, int_minus, int_add] at c
    refine FourSelectors.lt_irrefl _ (FourSelectors.lt_of_lt_of_le (FourSelectors.lt_of_le_of_lt h
      (pose_climbs hN a0 a1 ?_ ?_ ?_)) j)
    · rw [mark_eq]
      lin
    · rw [mark_eq, int_minus]
      lin
    · rw [mark_eq, mark_eq, int_minus]
      lin
  · show θ ≤ mark (p + 6 * N * m + w)
    refine Classical.byContradiction fun c => ?_
    have c : mark (p + 6 * N * m + w) < θ := c
    rw [mark_eq, int_add, int_add] at c
    refine FourSelectors.lt_irrefl _ (FourSelectors.lt_of_lt_of_le (FourSelectors.lt_of_le_of_lt h
      (pose_drops hN a0 a1 ?_ ?_ ?_)) i)
    · rw [mark_eq, mark_eq, int_add]
      lin
    · rw [mark_eq, int_add]
      lin
    · rw [mark_eq]
      lin

/-- A shaft whose places are `space` units apart, with a fan for some of them. `k` is the cosine of
half the angle of the fan. `w` units from a place the fan stands on the line, and at `w'` units it
has left the strip, where the cosine is below `k'`. -/
structure Dial (a : R) (N space w w' : Int) (k k' : R) : Prop where
  pos : 0 < N
  above : 0 < a
  below : a < 1
  w_pos : 0 ≤ w
  grow : w ≤ w'
  clear : w' < space
  most : space ≤ 3 * N
  inner : ∀ n : Int, k ≤ dot (pose a N (mark (n * space))) (pose a N (mark (n * space + w))) ∧
    k ≤ dot (pose a N (mark (n * space))) (pose a N (mark (n * space - w)))
  outer : ∀ n : Int, dot (pose a N (mark (n * space))) (pose a N (mark (n * space + w'))) < k' ∧
    dot (pose a N (mark (n * space))) (pose a N (mark (n * space - w'))) < k'

variable {space w w' : Int} {k k' : R}

theorem Dial.near (D : Dial a N space w w' k k') {n : Int} {θ : R} (h : Within w (n * space) θ) :
    k ≤ dot (pose a N (mark (n * space))) (pose a N θ) := by
  have ⟨i, j⟩ := D.inner n
  have h1 : mark (n * space - w) ≤ θ := h.1
  have h2 : θ ≤ mark (n * space + w) := h.2
  have := D.grow
  have := D.clear
  have := D.most
  have lim : (int w : R) ≤ int (3 * N) := int_le (by omega)
  rcases Num.le_total' (mark (n * space)) θ with c | c
  · refine Num.le_trans' _ _ _ i (pose_falls D.pos D.above D.below c h2 ?_)
    rw [mark_eq, mark_eq, int_add]
    lin
  · refine Num.le_trans' _ _ _ j (pose_rises D.pos D.above D.below ?_ h1 c)
    rw [mark_eq, mark_eq, int_minus]
    lin

theorem Dial.far (D : Dial a N space w w' k k') {n : Int} {θ : R}
    (h : k' ≤ dot (pose a N (mark (n * space))) (pose a N θ)) :
    ∃ m : Int, Within w' (n * space + 6 * N * m) θ :=
  have := D.w_pos
  have := D.grow
  have := D.clear
  have := D.most
  from_cosine D.pos D.above D.below (by omega) (by omega) (FourSelectors.le_of_lt (D.outer n).1)
    (FourSelectors.le_of_lt (D.outer n).2) h

/-- The fan for the place `n`, after a turn of its shaft by `θ`. -/
def Dial.Fan (_ : Dial a N space w w' k k') (l : R) (n : Int) (θ u v : R) : Prop :=
  Turned (pose a N θ) (Sector l k (toward (pose a N (mark (n * space))))) u v

theorem Dial.stands (D : Dial a N space w w' k k') {l : R} {n : Int} {θ v : R}
    (h : Within w (n * space) θ) (v0 : 0 ≤ v) (vl : v ≤ l) : D.Fan l n θ 0 v :=
  (fan_iff (pose_unit D.above D.below _) _ _ _ _ _).2 ⟨v, v0, vl, by ring, by
    lin [mulLE (D.near h) v0]⟩

/-- The distance from a shaft to the corner of the other fan, `g` up and `t` to the side. -/
noncomputable def corner_far (g t : R) : R := root (g * g + t * t)

theorem corner_pos {g t : R} (gp : 0 < g) : 0 < corner_far g t ∧
    corner_far g t * corner_far g t = g * g + t * t := by
  have e := root_square (x := g * g + t * t) (by lin [square g, square t])
  refine ⟨fun c => ?_, e⟩
  have c : root (g * g + t * t) ≤ 0 := c
  have r := root_nonneg (g * g + t * t)
  have z : root (g * g + t * t) = 0 := Num.le_antisymm' _ _ c r
  rw [z] at e
  lin [mulLT gp gp, square t]

/-- A thick fan that reaches into the strip is close to the crossing line. Its edges have the cosine
`k` and the sine `s`. The strip has the half width `t` and starts at the height `g`. -/
theorem leaves {k s t g C S l u v : R} (hk : k * k + s * s = 1) (s0 : 0 ≤ s)
    (hz : C * C + S * S = 1) (t0 : 0 ≤ t) (gp : 0 < g) (room : 0 ≤ s * g + k * t)
    (ut : -t ≤ u ∧ u ≤ t) (gv : g ≤ v)
    (h : ∃ ρ, 0 ≤ ρ ∧ ρ ≤ l ∧ u * u + v * v = ρ * ρ ∧ ρ * k ≤ v * C - u * S) :
    (k * g - s * t) * Num.inv (corner_far g t) ≤ C := by
  obtain ⟨ρ, r0, _, e, touch⟩ := h
  have vp : 0 < v := by lin
  have rp : 0 < ρ := fun c => by
    have c : ρ ≤ 0 := c
    lin [mulLT vp vp, square u, mulLE c r0]
  obtain ⟨hp, hh⟩ := corner_pos (t := t) gp
  generalize corner_far g t = h at hp hh ⊢
  obtain ⟨i, ie⟩ := inverse rp
  obtain ⟨j, je⟩ := inverse hp
  generalize Num.inv ρ = I at i ie
  generalize Num.inv h = J at j je ⊢
  have i0 := FourSelectors.le_of_lt i
  have j0 := FourSelectors.le_of_lt j
  have use : ∀ m T : R, 0 ≤ m → m ≤ t → 0 ≤ T → m * m = u * u → C * C + T * T = 1 →
      ρ * k ≤ v * C + m * T → (k * g - s * t) * J ≤ C := by
    intro m T m0 mt T0 mu hT to
    have ue : Unit (v * I, m * I) := by
      show v * I * (v * I) + m * I * (m * I) = 1
      have : v * I * (v * I) + m * I * (m * I) = (m * m + v * v) * (I * I) := by ring
      rw [this, mu, e]
      have : ρ * ρ * (I * I) = ρ * I * (ρ * I) := by ring
      rw [this, ie]
      ring
    have ud : Unit (g * J, t * J) := by
      show g * J * (g * J) + t * J * (t * J) = 1
      have : g * J * (g * J) + t * J * (t * J) = (g * g + t * t) * (J * J) := by ring
      rw [this, ← hh]
      have : h * h * (J * J) = h * J * (h * J) := by ring
      rw [this, je]
      ring
    have q := tolerance (z := (C, T)) (w := (k, s)) hT hk ud ue T0 s0
      (show 0 ≤ t * J by lin [mulLE t0 j0]) (show 0 ≤ m * I by lin [mulLE m0 i0])
      (show 0 < g * J by lin [mulLT gp j]) (show 0 < v * I by lin [mulLT vp i])
      (show m * I * (g * J) ≤ t * J * (v * I) by
        have a : 0 ≤ (t * v - m * g) * (I * J) := by
          have b : 0 ≤ t * v - m * g := by
            lin [mulLE mt (show 0 ≤ g by lin), mulLE t0 gv]
          lin [mulLE b (show 0 ≤ I * J by lin [mulLE i0 j0])]
        lin)
      (show 0 ≤ s * (g * J) + k * (t * J) by lin [mulLE room j0])
      (show k ≤ C * (v * I) + T * (m * I) by
        have b : ρ * k * I = ρ * I * k := by ring
        rw [ie] at b
        lin [mulLE to i0])
    have q : k * (g * J) - s * (t * J) ≤ C := q
    lin
  rcases Num.le_total' 0 u with n | n <;> rcases Num.le_total' 0 S with o | o
  · exact use u S n ut.2 o rfl hz (by lin [mulLE n o])
  · exact use u (-S) n ut.2 (by lin) rfl (by lin) (by lin)
  · exact use (-u) S (by lin) (by lin) o (by ring) hz (by lin)
  · exact use (-u) (-S) (by lin) (by lin) (by lin) (by ring) (by lin) (by lin [mulLE n o])

/-- What is asked of the edges of a fan. Their cosine is `k` and their sine `s`. Seen from the
shaft the strip has the half width `t` and starts at the height `g`. -/
structure Edge (k s t g k' : R) : Prop where
  unit : k * k + s * s = 1
  s_pos : 0 ≤ s
  wide : 2 * k ≤ 1
  t_pos : 0 ≤ t
  thin : t ≤ g
  g_pos : 0 < g
  room : 0 ≤ s * g + k * t
  bound : k' = (k * g - s * t) * Num.inv (corner_far g t)

variable {s t g l : R}

theorem strip {t : Int} {u : R} : Within t 0 u ↔ -(int t) ≤ u ∧ u ≤ int t := by
  have e : ∀ x : Int, (mark x : R) = int x := mark_eq
  show mark (0 - t) ≤ u ∧ u ≤ mark (0 + t) ↔ _
  rw [e, e, Int.zero_add, int_minus, int_zero]
  constructor <;> exact fun ⟨_, b⟩ => ⟨by lin, b⟩

theorem Dial.seen_pose (D : Dial a N space w w' k k') (p θ : R) :
    dot (pose a N p) (pose a N θ) * dot (pose a N p) (pose a N θ) +
      cross (pose a N p) (pose a N θ) * cross (pose a N p) (pose a N θ) = 1 :=
  seen_unit (pose_unit D.above D.below p) (pose_unit D.above D.below θ)

theorem Dial.leaves (D : Dial a N space w w' k k') (E : Edge k s t g k') {n : Int} {θ u v : R}
    (h : D.Fan l n θ u v) (ut : -t ≤ u ∧ u ≤ t) (gv : g ≤ v) :
    ∃ m : Int, Within w' (n * space + 6 * N * m) θ := by
  refine D.far ?_
  rw [E.bound]
  exact ShaftSolids.leaves E.unit E.s_pos (D.seen_pose _ θ) E.t_pos E.g_pos E.room ut gv
    ((fan_iff (pose_unit D.above D.below _) _ _ _ _ _).1 h)

/-- **Turning straight to a place brings no fan closer.** The shaft turns from `θ` to `θ'` on the way
to the place `n` that it shows. A fan that is in the strip at `θ'` was there at `θ`. -/
theorem Dial.eases (D : Dial a N space w w' k k') (E : Edge k s t g k') {turns : Int}
    (round : 6 * N = turns * space) {n p : Int} {θ θ' u v : R} (near : Within w (n * space) θ)
    (mid : Amid θ' θ (mark (n * space))) (h : D.Fan l p θ' u v) (ut : -t ≤ u ∧ u ≤ t) (gv : g ≤ v) :
    ∃ u', (-t ≤ u' ∧ u' ≤ t) ∧ D.Fan l p θ u' v := by
  have hN := D.pos
  have hw := D.w_pos
  have hg := D.grow
  have hc := D.clear
  have hm := D.most
  obtain ⟨m, close⟩ := D.leaves E h ut gv
  have vp : 0 < v := by lin [E.g_pos]
  -- the same place, counted near to `θ'`
  have same : pose a N (mark (p * space) : R) = pose a N (mark ((p + turns * m) * space)) := by
    rw [mark_eq, mark_eq, ← pose_turn hN _ m, ← int_add]
    congr 2
    rw [Int.add_mul, round, Int.mul_right_comm]
  have place : p * space + 6 * N * m = (p + turns * m) * space := by
    rw [Int.add_mul, round, Int.mul_right_comm]
  rw [place] at close
  unfold Dial.Fan at *
  rw [same] at h ⊢
  generalize p + turns * m = q at *
  have h := (fan_iff (pose_unit D.above D.below _) _ _ _ _ _).1 h
  have go : ∀ {C S C' S' : R}, C = dot (pose a N (mark (q * space))) (pose a N θ) →
      S = cross (pose a N (mark (q * space))) (pose a N θ) →
      C' = dot (pose a N (mark (q * space))) (pose a N θ') →
      S' = cross (pose a N (mark (q * space))) (pose a N θ') →
      C' ≤ C → ((0 ≤ S ∧ 0 ≤ S') ∨ (S ≤ 0 ∧ S' ≤ 0)) →
      ∃ u', (-t ≤ u' ∧ u' ≤ t) ∧
        Turned (pose a N θ) (Sector l k (toward (pose a N (mark (q * space))))) u' v := by
    intro C S C' S' e1 e2 e3 e4 c o
    subst e1 e2 e3 e4
    obtain ⟨u', b, r⟩ := easing (D.seen_pose _ θ) (D.seen_pose _ θ') c o E.wide ut
      (Num.le_trans' _ _ _ E.thin gv) vp h
    exact ⟨u', b, (fan_iff (pose_unit D.above D.below _) _ _ _ _ _).2 r⟩
  have n1 : mark (n * space - w) ≤ θ := near.1
  have n2 : θ ≤ mark (n * space + w) := near.2
  have c1 : mark (q * space - w') ≤ θ' := close.1
  have c2 : θ' ≤ mark (q * space + w') := close.2
  have half : (int w' : R) ≤ int (3 * N) := int_le (by omega)
  rw [mark_eq] at n1 n2 c1 c2
  rcases (by omega : q = n ∨ q < n ∨ n < q) with e | e | e
  · rw [e] at h ⊢
    refine ⟨0, by constructor <;> lin [E.t_pos], (fan_iff (pose_unit D.above D.below _) _ _ _ _ _).2
      ⟨v, FourSelectors.le_of_lt vp, ?_, by ring, by
        lin [mulLE (D.near near) (FourSelectors.le_of_lt vp)]⟩⟩
    obtain ⟨ρ, r0, rl, r, _⟩ := h
    exact Num.le_trans' _ _ _ (less r0 (by lin [square u])) rl
  · have gap := Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ n by omega) (show 0 ≤ space by omega)
    rw [Int.add_mul] at gap
    -- the place `n` is ahead
    have x1 : θ' ≤ int (n * space) := Num.le_trans' _ _ _ c2 (int_le (by omega))
    have x2 : int (q * space) ≤ θ := Num.le_trans' _ _ _ (int_le (by omega)) n1
    have x3 : θ ≤ θ' := by
      rcases mid with ⟨i, _⟩ | ⟨i, _⟩
      · exact i
      · have i : mark (n * space) ≤ θ' := i
        rw [mark_eq] at i
        have := lt_int (R := R) (m := n * space) (n := q * space + w' + 1)
          (by rw [int_add _ 1, int_one]; lin [zero_lt_one (R := R)])
        omega
    have x4 : θ' ≤ int (q * space) + int (3 * N) := by
      rw [int_add] at c2
      lin
    rw [← mark_eq] at x2 x4
    exact go rfl rfl rfl rfl (pose_falls hN D.above D.below x2 x3 x4)
      (.inl ⟨pose_ahead hN D.above D.below x2 (by lin),
        pose_ahead hN D.above D.below (by lin) x4⟩)
  · have gap := Int.mul_le_mul_of_nonneg_right (show n + 1 ≤ q by omega) (show 0 ≤ space by omega)
    rw [Int.add_mul] at gap
    have x1 : int (n * space) ≤ θ' := Num.le_trans' _ _ _ (int_le (by omega)) c1
    have x2 : θ ≤ int (q * space) := Num.le_trans' _ _ _ n2 (int_le (by omega))
    have x3 : θ' ≤ θ := by
      rcases mid with ⟨_, i⟩ | ⟨_, i⟩
      · have i : θ' ≤ mark (n * space) := i
        rw [mark_eq] at i
        have := lt_int (R := R) (m := q * space - w' - 1) (n := n * space)
          (by rw [int_minus _ 1, int_one]; lin [zero_lt_one (R := R)])
        omega
      · exact i
    have x4 : int (q * space) ≤ θ' + int (3 * N) := by
      rw [int_minus] at c1
      lin
    rw [← mark_eq] at x2 x4
    exact go rfl rfl rfl rfl (pose_rises hN D.above D.below x4 x3 x2)
      (.inr ⟨pose_behind hN D.above D.below (by lin) x2,
        pose_behind hN D.above D.below x4 (by lin)⟩)

theorem hand_int (a : R) (n : Int) :
    hand a (int n) = (corner a n, side n * root (1 - corner a n * corner a n)) := by
  rw [hand_cell (FourSelectors.le_refl _) (int_le (by omega)), even_start]

/-- The cosine to a fixed direction changes continuously. -/
theorem dot_continuous (a0 : 0 < a) (a1 : a < 1) {q : R × R} (hq : Unit q) :
    Continuous fun t => dot q (hand a t) := by
  have ⟨c, s⟩ := hand_steps a0 a1
  refine steady (M := 16) (FourSelectors.nat_nonneg 16) fun k t t' h i h' => ?_
  have hq : q.1 * q.1 + q.2 * q.2 = 1 := hq
  have c := c k t t' h i h'
  have s := s k t t' h i h'
  unfold dot
  generalize (hand a t).1 = x at *
  generalize (hand a t').1 = x' at *
  generalize (hand a t).2 = y at *
  generalize (hand a t').2 = y' at *
  have e : (q.1 * x + q.2 * y - (q.1 * x' + q.2 * y')) * (q.1 * x + q.2 * y - (q.1 * x' + q.2 * y')) +
      (q.1 * (y - y') - q.2 * (x - x')) * (q.1 * (y - y') - q.2 * (x - x')) =
      (q.1 * q.1 + q.2 * q.2) * ((x - x') * (x - x') + (y - y') * (y - y')) := by ring
  rw [hq] at e
  lin [square (q.1 * (y - y') - q.2 * (x - x'))]

/-- With small units the fan leaves the strip one unit before the next place. -/
theorem fine_units (a0 : 0 < a) (a1 : a < 1) (c : Int) {k' : R}
    (far : ∀ n : Int, dot (hand a (int (c * n))) (hand a (int (c * n + c))) < k' ∧
      dot (hand a (int (c * n))) (hand a (int (c * n - c))) < k') :
    ∃ M : Nat, 0 < M ∧ ∀ N : Int, (M : Int) ≤ N → ∀ n : Int,
      dot (pose a N (mark (n * (c * N)))) (pose a N (mark (n * (c * N) + (c * N - 1)))) < k' ∧
      dot (pose a N (mark (n * (c * N)))) (pose a N (mark (n * (c * N) - (c * N - 1)))) < k' := by
  have one : ∀ e : Nat, Around (0 : R) fun w =>
      dot (hand a (int (c * e))) (hand a (w + int (c * e + c))) < k' ∧
      dot (hand a (int (c * e))) (hand a (w + int (c * e - c))) < k' := by
    intro e
    have cont := dot_continuous a0 a1 (hand_unit a0 a1 (int (c * e)))
    have go : ∀ z : Int, dot (hand a (int (c * e))) (hand a (int z)) < k' →
        Around (0 : R) fun w => dot (hand a (int (c * e))) (hand a (w + int z)) < k' := by
      intro z h
      refine ((cont.comp (GridMotion.continuous_shift z)) 0 k').2 ?_
      show dot (hand a (int (c * e))) (hand a (0 + int z)) < k'
      rwa [FourSelectors.zero_add]
    exact (go _ (far e).1).and (go _ (far e).2)
  obtain ⟨l, r, hl, hr, near⟩ := Around.all one (List.range 6)
  have hl : l < 0 := hl
  have hr : 0 < r := hr
  obtain ⟨i, ie⟩ := inverse hr
  obtain ⟨j, je⟩ := inverse (show 0 < -l by lin)
  obtain ⟨m, hm⟩ := beyond (Num.inv r + Num.inv (-l))
  refine ⟨m + 1, by omega, fun N hN n => ?_⟩
  have big : (nat m : R) < int N := int_lt (m := m) (by omega)
  have Np : 0 < N := by omega
  obtain ⟨p, pe⟩ := unit_pos (R := R) Np
  have small : Num.inv (int N) < r := Classical.byContradiction fun c => by
    have c : r ≤ Num.inv (int N) := FourSelectors.not_lt c
    have b : Num.inv r < int N := by lin
    lin [mulLT hr b, mulLE c (show (0 : R) ≤ int N by lin)]
  have small' : Num.inv (int N) < -l := Classical.byContradiction fun c => by
    have c : -l ≤ Num.inv (int N) := FourSelectors.not_lt c
    have b : Num.inv (-l) < int N := by lin
    lin [mulLT (show 0 < -l by lin) b, mulLE c (show (0 : R) ≤ int N by lin)]
  have q0 := Int.ediv_add_emod n 6
  have q1 := Int.emod_nonneg n (show (6 : Int) ≠ 0 by omega)
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le q1
  have member : e ∈ List.range 6 := List.mem_range.2 (by omega)
  have back : ∀ x : R, ∀ z : Int, hand a (x + int (c * n + z)) = hand a (x + int (c * e + z)) := by
    intro x z
    rw [← hand_turn (x + int (c * e + z)) (c * (n / 6))]
    congr 1
    have : c * n + z = c * e + z + 6 * (c * (n / 6)) := by
      rw [← he, ← Int.mul_assoc, Int.mul_comm 6 c, Int.mul_assoc]
      have : c * n = c * (6 * (n / 6)) + c * (n % 6) := by rw [← Int.mul_add, q0]
      omega
    rw [this, int_add (c * e + z)]
    ring
  have back0 : hand a (int (c * n)) = hand a (int (c * e)) := by
    have b := back 0 0
    rwa [Int.add_zero, Int.add_zero, FourSelectors.zero_add, FourSelectors.zero_add] at b
  have here : pose a N (mark (n * (c * N))) = hand a (int (c * n)) := by
    rw [← pose_mark Np]
    congr 2
    rw [← Int.mul_assoc, Int.mul_comm]
    congr 1
    exact Int.mul_comm _ _
  have there : ∀ (s z : Int), pose a N (mark (N * z + s)) = hand a (int s * Num.inv (int N) + int z) := by
    intro s z
    unfold pose
    rw [mark_eq, int_add, int_mul]
    congr 1
    have : (int N * int z + int s) * Num.inv (int N) = (
      int s * Num.inv (int N) + int N * Num.inv (int N) * int z : R) := by ring
    rw [this, pe]
    ring
  have l1 : n * (c * N) + (c * N - 1) = N * (c * n + c) + -1 := by
    rw [Int.mul_add, Int.mul_comm N (c * n), Int.mul_comm N c, ← Int.mul_assoc, Int.mul_comm n c]
    omega
  have l2 : n * (c * N) - (c * N - 1) = N * (c * n - c) + 1 := by
    rw [Int.mul_sub, Int.mul_comm N (c * n), Int.mul_comm N c, ← Int.mul_assoc, Int.mul_comm n c]
    omega
  have m1 : (int (-1) : R) * Num.inv (int N) = -Num.inv (int N) := by
    rw [int_neg, int_one]
    ring
  have m2 : (int 1 : R) * Num.inv (int N) = Num.inv (int N) := by
    rw [int_one]
    ring
  rw [here, back0, l1, l2, there, there, m1, m2, back, Int.sub_eq_add_neg, back]
  exact ⟨(near _ (show l < -Num.inv (int N) by lin) (show -Num.inv (int N) < r by lin) e member).1,
    (near _ (show l < Num.inv (int N) by lin) small e member).2⟩

/-- The edges of a switch fan are exactly `2 * N` units from its place. -/
theorem switch_edges {N : Int} (Np : 0 < N) (n : Int) :
    dot (pose a N (mark (n * (3 * N)))) (pose a N (mark (n * (3 * N) + 2 * N))) = -a ∧
      dot (pose a N (mark (n * (3 * N)))) (pose a N (mark (n * (3 * N) - 2 * N))) = -a := by
  rw [show n * (3 * N) = N * (3 * n) by rw [Int.mul_left_comm, Int.mul_comm n N, Int.mul_left_comm],
    show N * (3 * n) + 2 * N = N * (3 * n + 2) by rw [Int.mul_add, Int.mul_comm N 2],
    show N * (3 * n) - 2 * N = N * (3 * n - 2) by rw [Int.mul_sub, Int.mul_comm N 2],
    pose_mark Np, pose_mark Np, pose_mark Np, hand_int, hand_int, hand_int]
  have z : ∀ x : R, x * x = 1 → root (1 - x * x) = 0 := fun x h => by
    rw [h]
    exact same_root (root_nonneg _) (FourSelectors.le_refl _)
      (by lin [root_square (x := (1 - 1 : R)) (by lin)])
  unfold dot
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · have c0 : corner a (3 * n) = 1 := by unfold corner; rw [show 3 * n % 6 = 0 by omega]; simp
    have c1 : corner a (3 * n + 2) = -a := by
      unfold corner; rw [show (3 * n + 2) % 6 = 2 by omega]; simp
    have c2 : corner a (3 * n - 2) = -a := by
      unfold corner; rw [show (3 * n - 2) % 6 = 4 by omega]; simp
    rw [c0, c1, c2, z 1 (by ring)]
    dsimp only
    constructor <;> lin
  · have c0 : corner a (3 * n) = -1 := by unfold corner; rw [show 3 * n % 6 = 3 by omega]; simp
    have c1 : corner a (3 * n + 2) = a := by
      unfold corner; rw [show (3 * n + 2) % 6 = 5 by omega]; simp
    have c2 : corner a (3 * n - 2) = a := by
      unfold corner; rw [show (3 * n - 2) % 6 = 1 by omega]; simp
    rw [c0, c1, c2, z (-1) (by ring)]
    dsimp only
    constructor <;> lin

/-- The dial of a switch. Its two places are opposite. -/
theorem switch_dial (a0 : 0 < a) (a1 : a < 1) {k' : R} (hk : -1 < k') :
    ∃ M : Nat, 0 < M ∧ ∀ N : Int, (M : Int) ≤ N → Dial a N (3 * N) (2 * N) (3 * N - 1) (-a) k' := by
  have val : ∀ n : Int, dot (hand a (int (3 * n))) (hand a (int (3 * n + 3))) = -1 ∧
      dot (hand a (int (3 * n))) (hand a (int (3 * n - 3))) = -1 := by
    intro n
    have u : (hand a (int (3 * n))).1 * (hand a (int (3 * n))).1 +
      (hand a (int (3 * n))).2 * (hand a (int (3 * n))).2 = 1 := hand_unit a0 a1 _
    have e := hand_flip (a := a) (int (3 * n))
    have e' := hand_flip (a := a) (int (3 * n - 3))
    rw [← int_three, ← int_add] at e e'
    rw [Int.sub_add_cancel] at e'
    have e' : hand a (int (3 * n - 3)) = opp (hand a (int (3 * n))) := by rw [e', opp_opp]
    rw [e, e']
    unfold dot opp
    dsimp only
    constructor <;> lin
  obtain ⟨M, Mp, fine⟩ := fine_units a0 a1 3 (k' := k') fun n => by
    rw [(val n).1, (val n).2]
    exact ⟨hk, hk⟩
  refine ⟨M, Mp, fun N hN => ⟨by omega, a0, a1, by omega, by omega, by omega, by omega, fun n => ?_, fine N hN⟩⟩
  have e := switch_edges (a := a) (show 0 < N by omega) n
  rw [e.1, e.2]
  exact ⟨FourSelectors.le_refl _, FourSelectors.le_refl _⟩

theorem half_pos : (0 : R) < half ∧ half < (1 : R) := by
  have h := two_half (R := R)
  constructor <;> lin [zero_lt_one (R := R)]

/-- The places of a rule shaft are 60 degrees apart for even and odd numbers together. -/
theorem sixty (k : Int) :
    dot (hand half (int k)) (hand half (int (k + 1)) : R × R) = half ∧
      dot (hand half (int k)) (hand half (int (k + 2)) : R × R) = -half := by
  have h := two_half (R := R)
  have hh : (half * half * 4 : R) = 1 := by
    have : (half * half * 4 : R) = 2 * half * (2 * half) := by ring
    rw [this, h]
    ring
  have z : ∀ x : R, x * x = 1 → root (1 - x * x) = 0 := fun x h => by
    rw [h]
    exact same_root (root_nonneg _) (FourSelectors.le_refl _)
      (by lin [root_square (x := (1 - 1 : R)) (by lin)])
  have z1 := z 1 (by ring)
  have z2 := z (-1) (by ring)
  have q := root_square (x := (1 - half * half : R)) (by lin [zero_lt_one (R := R)])
  have m : (1 - -half * -half : R) = 1 - half * half := by ring
  rw [hand_int, hand_int, hand_int]
  unfold dot
  rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with
    e | e | e | e | e | e
  · rw [show corner half k = (1 : R) by unfold corner; rw [e]; simp,
      show corner half (k + 1) = (half : R) by unfold corner; rw [show (k + 1) % 6 = 1 by omega]; simp,
      show corner half (k + 2) = (-half : R) by unfold corner; rw [show (k + 2) % 6 = 2 by omega]; simp, z1]
    dsimp only
    constructor <;> ring
  · rw [show corner half k = (half : R) by unfold corner; rw [e]; simp,
      show corner half (k + 1) = (-half : R) by unfold corner; rw [show (k + 1) % 6 = 2 by omega]; simp,
      show corner half (k + 2) = (-1 : R) by unfold corner; rw [show (k + 2) % 6 = 3 by omega]; simp, z2, m,
      show (side k : R) = 1 from if_pos (by omega), show (side (k + 1) : R) = 1 from if_pos (by omega)]
    dsimp only
    constructor <;> lin
  · rw [show corner half k = (-half : R) by unfold corner; rw [e]; simp,
      show corner half (k + 1) = (-1 : R) by unfold corner; rw [show (k + 1) % 6 = 3 by omega]; simp,
      show corner half (k + 2) = (-half : R) by unfold corner; rw [show (k + 2) % 6 = 4 by omega]; simp, z2, m,
      show (side k : R) = 1 from if_pos (by omega), show (side (k + 2) : R) = -1 from if_neg (by omega)]
    dsimp only
    constructor <;> lin
  · rw [show corner half k = (-1 : R) by unfold corner; rw [e]; simp,
      show corner half (k + 1) = (-half : R) by unfold corner; rw [show (k + 1) % 6 = 4 by omega]; simp,
      show corner half (k + 2) = (half : R) by unfold corner; rw [show (k + 2) % 6 = 5 by omega]; simp, z2]
    dsimp only
    constructor <;> ring
  · rw [show corner half k = (-half : R) by unfold corner; rw [e]; simp,
      show corner half (k + 1) = (half : R) by unfold corner; rw [show (k + 1) % 6 = 5 by omega]; simp,
      show corner half (k + 2) = (1 : R) by unfold corner; rw [show (k + 2) % 6 = 0 by omega]; simp, z1, m,
      show (side k : R) = -1 from if_neg (by omega), show (side (k + 1) : R) = -1 from if_neg (by omega)]
    dsimp only
    constructor <;> lin
  · rw [show corner half k = (half : R) by unfold corner; rw [e]; simp,
      show corner half (k + 1) = (1 : R) by unfold corner; rw [show (k + 1) % 6 = 0 by omega]; simp,
      show corner half (k + 2) = (half : R) by unfold corner; rw [show (k + 2) % 6 = 1 by omega]; simp, z1,
      show (side k : R) = -1 from if_neg (by omega), show (side (k + 2) : R) = 1 from if_pos (by omega)]
    dsimp only
    constructor <;> lin

/-- The dial of a rule shaft. Its three places are 120 degrees apart. -/
theorem rule_dial {k k' : R} (hk : 2 * k ≤ 1) (hk' : -half < k') :
    ∃ M : Nat, 0 < M ∧ ∀ N : Int, (M : Int) ≤ N → Dial (half : R) N (2 * N) N (2 * N - 1) k k' := by
  have ⟨h0, h1⟩ := half_pos (R := R)
  have h := two_half (R := R)
  have down : ∀ k : Int, dot (hand half (int k)) (hand half (int (k - 1)) : R × R) = half ∧
      dot (hand half (int k)) (hand half (int (k - 2)) : R × R) = -half := by
    intro k
    have a := (sixty (R := R) (k - 1)).1
    have b := (sixty (R := R) (k - 2)).2
    rw [Int.sub_add_cancel, dot_symm] at a b
    exact ⟨a, b⟩
  obtain ⟨M, Mp, fine⟩ := fine_units h0 h1 2 (k' := k') fun n => by
    rw [(sixty _).2, (down _).2]
    exact ⟨hk', hk'⟩
  refine ⟨M, Mp, fun N hN => ⟨by omega, h0, h1, by omega, by omega, by omega, by omega, fun n => ?_, fine N hN⟩⟩
  have Np : 0 < N := by omega
  rw [show n * (2 * N) = N * (2 * n) by rw [Int.mul_left_comm, Int.mul_comm n N, Int.mul_left_comm],
    show N * (2 * n) + N = N * (2 * n + 1) by rw [Int.mul_add, Int.mul_one],
    show N * (2 * n) - N = N * (2 * n - 1) by rw [Int.mul_sub, Int.mul_one],
    pose_mark Np, pose_mark Np, pose_mark Np, (sixty _).1, (down _).1]
  constructor <;> lin

end places

/-! ### The box -/

section box

open FourSelectors (mulLE mulLT mulEQ zero_lt_one lt_or_ge)
open CrossedShafts (Within Amid Shapes box widths Box Widths Angles Clean Shows Single Watch Motion sharp wish)
open UniversalPuzzle (Listed Puzzle Rule Meets)

/-- The sizes of a box. Lengths are whole numbers of some unit. `thick` is half of the thickness of a
plate. The edges of a fan are given by the cosine and the sine of the angle between its middle line
and its edges.

`switch_cos` and `switch_sin` belong to the fans of the switch shafts. This angle is more than 90
degrees (`switch_wide`). With the angle `d` whose tangent is `thick / (height - reach)` it stays
below 180 degrees (`switch_room`, which says that the sine of the sum is positive). The angle of the
rule fans is at least 60 degrees (`rule_wide`), and with `d` it stays below 120 degrees
(`rule_room`). `root 3` is the square root of 3. -/
structure Design (R : Type) [Reals R] where
  height : Int
  reach : Int
  axle : Int
  thick : Int
  pitch : Int
  switch_cos : R
  switch_sin : R
  rule_cos : R
  rule_sin : R
  thick_pos : 0 ≤ thick
  thin : thick ≤ height - reach
  axle_pos : 0 ≤ axle
  axle_clear : reach + axle < height
  overlap : height ≤ 2 * reach
  room : 2 * reach < pitch
  switch_unit : Unit (switch_cos, switch_sin)
  switch_top : 0 ≤ switch_sin
  switch_wide : switch_cos < 0
  switch_room : 0 < switch_sin * int (height - reach) + switch_cos * int thick
  rule_unit : Unit (rule_cos, rule_sin)
  rule_top : 0 ≤ rule_sin
  rule_wide : 2 * rule_cos ≤ 1
  rule_room : (root 3 * rule_sin - rule_cos) * int thick <
    (root 3 * rule_cos + rule_sin) * int (height - reach)

/-- The turn at which a switch shaft shows a value. The two places are opposite. -/
def spot [Num R] (b : Bool) : R × R := if b then (-1, 0) else (1, 0)

/-- The turns at which a rule shaft stands for its wish number 0, 1 or 2. They are 120 degrees
apart. -/
noncomputable def third [Reals R] (n : Nat) : R × R :=
  if n = 0 then (1, 0) else if n = 1 then (-half, half * root 3) else (-half, -(half * root 3))

variable [Reals R] {K : Type} (D : Design R) (F : List (Rule K)) (row : K → Int)
  (col : Fin (sharp F).length → Int)

/-- The fan of switch shaft `i` for the rule `c`. It points to the other layer when the switch shows
a value that the rule does not ask for. -/
def lowFan (c : Rule K) (i : K) : R → R → Prop := fun u v =>
  ∃ b, (i, b) ∈ c ∧ Sector (int D.reach) D.switch_cos (toward (spot !b)) u v

/-- The fan of the shaft of the rule `c` above switch shaft `i`. It points to the other layer when
the shaft stands for a wish about this switch. A rule with one or two wishes repeats them. -/
def highFan (c : Rule K) (i : K) : R → R → Prop := fun u v =>
  ∃ n b, n < 3 ∧ c.get? (n % c.length) = some (i, b) ∧
    Sector (int D.reach) D.rule_cos (toward (third n)) u v

/-- The cross section of a shaft. -/
def rod (u v : R) : Prop := u * u + v * v ≤ int D.axle * int D.axle

/-- The solid part `j` as it is made. The coordinate `w` runs along the axis of the part and `u`, `v`
are across it. It is a straight shaft with one plate for every crossing. -/
def body (j : K ⊕ Fin (sharp F).length) (w u v : R) : Prop :=
  match j with
  | .inl i => rod D u v ∨ ∃ r, (-(int D.thick) ≤ w - int (col r * D.pitch) ∧
      w - int (col r * D.pitch) ≤ int D.thick) ∧ lowFan D ((sharp F).get r) i u v
  | .inr r => rod D u v ∨ ∃ i, (-(int D.thick) ≤ w - int (row i * D.pitch) ∧
      w - int (row i * D.pitch) ≤ int D.thick) ∧ highFan D ((sharp F).get r) i u v

/-- The points of space in part `j` when it is in its bearing and turned by the unit vector `p`.
Switch shafts lie along `x` at the height 0, and `v` is up. Rule shafts lie along `y` at the height
`D.height`, and `v` is down. -/
def placed (j : K ⊕ Fin (sharp F).length) (p : R × R) (x y z : R) : Prop :=
  match j with
  | .inl i => Turned p (body D F row col (.inl i) x) (y - int (row i * D.pitch)) z
  | .inr r => Turned p (body D F row col (.inr r) y) (x - int (col r * D.pitch)) (int D.height - z)

/-- A pose fits when no two parts share a point of space. -/
def Fits (p : K ⊕ Fin (sharp F).length → R × R) : Prop :=
  ∀ j j', j ≠ j' → ∀ x y z, ¬ (placed D F row col j (p j) x y z ∧ placed D F row col j' (p j') x y z)

/-- The setting `x` is shown by a pose. The angle between each switch shaft and the place of its
value is at most the angle of the edges. In the border between its places a shaft shows both
values. -/
def Reads (p : K ⊕ Fin (sharp F).length → R × R) (x : K → Bool) : Prop :=
  ∀ i, D.switch_cos ≤ dot (spot (x i)) (p (.inl i))

/-- What an observer may have written down by the time `t`. This is `Watch` of CrossedShafts.lean for
any picture that changes with time. `record_watch` says so. -/
inductive Record {X P : Type} (shows : R → X → Prop) (near : X → X → Prop) (read : X → P) (s : R)
    (x : X) : Nat → R → X → Prop
  | start : shows s x → Record shows near read s x 0 s x
  | wait {k t u y} : Record shows near read s x k t y → t ≤ u →
      (∀ v, t ≤ v → v ≤ u → shows v y) → Record shows near read s x k u y
  | still {k t y z} : Record shows near read s x k t y → near y z → shows t z → read z = read y →
      Record shows near read s x k t z
  | turn {k t y z} : Record shows near read s x k t y → near y z → shows t z → read z ≠ read y →
      Record shows near read s x (k + 1) t z

/-- A continuous motion from the pose `a` to the pose `b`. Every shaft turns on its fixed axle, and
all of them may turn at once. At every time no two parts share a point. An observer starts with the
record `x` and ends with the record `y`, and his picture has changed `k` times. -/
def Turning {P : Type} (read : (K → Bool) → P) (a : K ⊕ Fin (sharp F).length → R × R) (x : K → Bool)
    (k : Nat) (b : K ⊕ Fin (sharp F).length → R × R) (y : K → Bool) : Prop :=
  ∃ (path : R → K ⊕ Fin (sharp F).length → R × R) (s e : R),
    (∀ j, Continuous (fun t => (path t j).1) ∧ Continuous fun t => (path t j).2) ∧
    (∀ t j, Unit (path t j)) ∧ (∀ t, Fits D F row col (path t)) ∧ path s = a ∧ path e = b ∧
    Record (fun t => Reads D F (path t)) Single read s x k e y

section proof

variable {D F row col}

/-- The edges of the switch fans, and the cosine where such a fan leaves the strip. -/
theorem switch_edge (D : Design R) : ∃ k', -1 < k' ∧
    Edge D.switch_cos D.switch_sin (int D.thick) (int (D.height - D.reach)) k' := by
  have unit : D.switch_cos * D.switch_cos + D.switch_sin * D.switch_sin = 1 := D.switch_unit
  have room := D.switch_room
  have g0 : (0 : R) < int (D.height - D.reach) := int_lt (m := 0) (by
    have := D.axle_clear
    have := D.axle_pos
    omega)
  refine ⟨_, ?_, unit, D.switch_top, by lin [D.switch_wide, zero_lt_one (R := R)],
    int_nonneg D.thick_pos, int_le D.thin, g0, FourSelectors.le_of_lt room, rfl⟩
  obtain ⟨hp, hh⟩ := corner_pos (t := int D.thick) g0
  generalize corner_far (int (D.height - D.reach)) (int D.thick : R) = h at hp hh ⊢
  generalize (int (D.height - D.reach) : R) = g at *
  generalize (int D.thick : R) = t at *
  obtain ⟨_, ie⟩ := inverse hp
  intro c
  have sum : (D.switch_cos * g - D.switch_sin * t) * (D.switch_cos * g - D.switch_sin * t) +
      (D.switch_sin * g + D.switch_cos * t) * (D.switch_sin * g + D.switch_cos * t) = h * h := by
    have : (D.switch_cos * g - D.switch_sin * t) * (D.switch_cos * g - D.switch_sin * t) +
      (D.switch_sin * g + D.switch_cos * t) * (D.switch_sin * g + D.switch_cos * t) =
      (D.switch_cos * D.switch_cos + D.switch_sin * D.switch_sin) * (g * g + t * t) := by ring
    rw [this, unit, hh]
    ring
  have x : (D.switch_cos * g - D.switch_sin * t) ≤ -h := by
    have a := mulLE c (FourSelectors.le_of_lt hp)
    have b : (D.switch_cos * g - D.switch_sin * t) * Num.inv h * h =
      (D.switch_cos * g - D.switch_sin * t) * (h * Num.inv h) := by ring
    rw [ie] at b
    lin
  generalize D.switch_cos * g - D.switch_sin * t = X at *
  generalize D.switch_sin * g + D.switch_cos * t = Y at *
  lin [mulLT room room, mulLE x x, mulLE x (FourSelectors.le_of_lt hp)]

/-- The same for the rule fans. -/
theorem rule_edge (D : Design R) : ∃ k', -half < k' ∧
    Edge D.rule_cos D.rule_sin (int D.thick) (int (D.height - D.reach)) k' := by
  have unit : D.rule_cos * D.rule_cos + D.rule_sin * D.rule_sin = 1 := D.rule_unit
  have room := D.rule_room
  have s0 := D.rule_top
  have t0 : (0 : R) ≤ int D.thick := int_nonneg D.thick_pos
  have g0 : (0 : R) < int (D.height - D.reach) := int_lt (m := 0) (by
    have := D.axle_clear
    have := D.axle_pos
    omega)
  obtain ⟨hp, hh⟩ := corner_pos (t := int D.thick) g0
  have thin := int_le (R := R) D.thin
  have wide := D.rule_wide
  have r0 := root_nonneg (3 : R)
  have r3 := root_square (x := (3 : R)) (FourSelectors.nat_nonneg 3)
  have top : 0 ≤ D.rule_sin * int (D.height - D.reach) + D.rule_cos * int D.thick := by
    refine Classical.byContradiction fun c => ?_
    have _ : D.rule_sin * int (D.height - D.reach) + D.rule_cos * int D.thick < 0 := c
    have a := mulLE s0 (FourSelectors.le_of_lt g0)
    have b : D.rule_cos ≤ 0 := Classical.byContradiction fun k => by
      have k : 0 < D.rule_cos := k
      lin [mulLE (FourSelectors.le_of_lt k) t0]
    have d : D.rule_cos * int (D.height - D.reach) - D.rule_sin * int D.thick ≤ 0 := by
      lin [mulLE b (FourSelectors.le_of_lt g0), mulLE s0 t0]
    lin [mulLE r0 d]
  refine ⟨_, ?_, unit, s0, wide, t0, thin, g0, top, rfl⟩
  generalize corner_far (int (D.height - D.reach)) (int D.thick : R) = h at hp hh ⊢
  generalize (int (D.height - D.reach) : R) = g at *
  generalize (int D.thick : R) = t at *
  obtain ⟨_, ie⟩ := inverse hp
  intro c
  have sum : (D.rule_cos * g - D.rule_sin * t) * (D.rule_cos * g - D.rule_sin * t) +
      (D.rule_sin * g + D.rule_cos * t) * (D.rule_sin * g + D.rule_cos * t) = h * h := by
    have : (D.rule_cos * g - D.rule_sin * t) * (D.rule_cos * g - D.rule_sin * t) +
      (D.rule_sin * g + D.rule_cos * t) * (D.rule_sin * g + D.rule_cos * t) =
      (D.rule_cos * D.rule_cos + D.rule_sin * D.rule_sin) * (g * g + t * t) := by ring
    rw [this, unit, hh]
    ring
  have x : 2 * (D.rule_cos * g - D.rule_sin * t) ≤ -h := by
    have a := mulLE c (FourSelectors.le_of_lt hp)
    have b : (D.rule_cos * g - D.rule_sin * t) * Num.inv h * h =
      (D.rule_cos * g - D.rule_sin * t) * (h * Num.inv h) := by ring
    rw [ie] at b
    lin [mulEQ (two_half (R := R)) h]
  have y : 0 < root 3 * (D.rule_cos * g - D.rule_sin * t) + (D.rule_sin * g + D.rule_cos * t) := by lin
  generalize D.rule_cos * g - D.rule_sin * t = X at *
  generalize D.rule_sin * g + D.rule_cos * t = Y at *
  generalize root (3 : R) = r at *
  -- `Y` is more than `- r * X`, so its square is more than three times the square of `X`
  have n : X ≤ 0 := by lin
  have m : 0 ≤ -(r * X) := by lin [mulLE r0 n]
  have q : r * X * (r * X) < Y * Y := by lin [mulLT y y, mulLE (FourSelectors.le_of_lt y) m]
  have q' : r * X * (r * X) = r * r * (X * X) := by ring
  rw [r3] at q'
  lin [mulLE x x, mulLE x (FourSelectors.le_of_lt hp)]

/-- All that the proof uses about the two kinds of shafts. The unit `N` is fine enough for both. -/
structure Works (D : Design R) (N : Int) (k1 k2 : R) : Prop where
  pos : 0 < N
  switch : Dial (-D.switch_cos) N (3 * N) (2 * N) (3 * N - 1) D.switch_cos k1
  switch_edge : Edge D.switch_cos D.switch_sin (int D.thick) (int (D.height - D.reach)) k1
  rule : Dial half N (2 * N) N (2 * N - 1) D.rule_cos k2
  rule_edge : Edge D.rule_cos D.rule_sin (int D.thick) (int (D.height - D.reach)) k2

theorem works (D : Design R) : ∃ N k1 k2, Works D N k1 k2 := by
  obtain ⟨k1, h1, e1⟩ := switch_edge D
  obtain ⟨k2, h2, e2⟩ := rule_edge D
  have a0 : 0 < -D.switch_cos := by lin [D.switch_wide]
  have a1 : -D.switch_cos < 1 := by
    have b := D.switch_unit.bound.1
    have unit : D.switch_cos * D.switch_cos + D.switch_sin * D.switch_sin = 1 := D.switch_unit
    have b : -1 ≤ D.switch_cos := b
    intro c
    have e : D.switch_cos = -1 := Num.le_antisymm' _ _ (by lin) b
    have room := D.switch_room
    rw [e] at unit room
    have z : D.switch_sin ≤ 0 := less (FourSelectors.le_refl _) (by lin)
    have g : (0 : R) ≤ int (D.height - D.reach) := e1.g_pos |> FourSelectors.le_of_lt
    lin [mulLE z g, e1.t_pos]
  obtain ⟨M1, p1, d1⟩ := switch_dial a0 a1 h1
  obtain ⟨M2, _, d2⟩ := rule_dial D.rule_wide h2
  refine ⟨(M1 + M2 : Nat), k1, k2, by omega, ?_, e1, d2 _ (by omega), e2⟩
  have := d1 (M1 + M2 : Nat) (by omega)
  rwa [FourSelectors.neg_neg] at this

/-- The angles in units, for the plan of CrossedShafts.lean. -/
def units (N : Int) (pos : 0 < N) : Angles where
  turn := 6 * N
  third := 2 * N
  half := 3 * N
  rule_in := N
  rule_out := 2 * N - 1
  switch_in := 2 * N
  switch_out := 3 * N - 1
  third_pos := by omega
  thirds := by omega
  halves := by omega
  rule_cover := by omega
  rule_grow := by omega
  rule_clear := by omega
  switch_cover := by omega
  switch_grow := by omega
  switch_clear := by omega

variable {N : Int} {k1 k2 : R}

theorem spot_pose (pos : 0 < N) (a : R) (n : Int) :
    pose a N (mark (n * (3 * N))) = spot (decide (n % 2 = 1)) := by
  have z : ∀ x : R, x * x = 1 → root (1 - x * x) = 0 := fun x h => by
    rw [h]
    exact same_root (root_nonneg _) (FourSelectors.le_refl _)
      (by lin [root_square (x := (1 - 1 : R)) (by lin)])
  rw [show n * (3 * N) = N * (3 * n) by rw [Int.mul_left_comm, Int.mul_comm n N, Int.mul_left_comm],
    pose_mark pos, hand_int]
  unfold spot
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · rw [show corner a (3 * n) = 1 by unfold corner; rw [show 3 * n % 6 = 0 by omega]; simp, z 1 (by ring),
      FourSelectors.mul_zero, h]
    rfl
  · rw [show corner a (3 * n) = -1 by unfold corner; rw [show 3 * n % 6 = 3 by omega]; simp,
      z (-1) (by ring), FourSelectors.mul_zero, h]
    rfl

theorem third_pose (pos : 0 < N) (n : Int) :
    pose (half : R) N (mark (n * (2 * N))) = third (n % 3).toNat := by
  have h := two_half (R := R)
  have q := root_square (x := (1 - half * half : R)) (by
    lin [zero_lt_one (R := R), mulEQ h half, half_pos (R := R)])
  have r3 := root_square (x := (3 : R)) (FourSelectors.nat_nonneg 3)
  have side1 : root (1 - half * half : R) = half * root 3 := by
    refine same_root (root_nonneg _) ?_ ?_
    · lin [mulLE (FourSelectors.le_of_lt (half_pos (R := R)).1) (root_nonneg (3 : R))]
    · rw [q]
      have : (half * root 3 * (half * root 3) : R) = half * half * (root 3 * root 3) := by ring
      rw [this, r3]
      lin [mulEQ h half]
  have side2 : (1 - -half * -half : R) = 1 - half * half := by ring
  rw [show n * (2 * N) = N * (2 * n) by rw [Int.mul_left_comm, Int.mul_comm n N, Int.mul_left_comm],
    pose_mark pos, hand_int]
  unfold third
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with e | e | e
  · rw [show corner (half : R) (2 * n) = 1 by unfold corner; rw [show 2 * n % 6 = 0 by omega]; simp, e]
    have z : root (1 - 1 * 1 : R) = 0 := same_root (root_nonneg _) (FourSelectors.le_refl _)
      (by lin [root_square (x := (1 - 1 * 1 : R)) (by lin)])
    rw [z, FourSelectors.mul_zero]
    rfl
  · rw [show corner (half : R) (2 * n) = -half by unfold corner; rw [show 2 * n % 6 = 2 by omega]; simp,
      side2, side1, show (side (2 * n) : R) = 1 from if_pos (by omega), FourSelectors.one_mul, e]
    rfl
  · rw [show corner (half : R) (2 * n) = -half by unfold corner; rw [show 2 * n % 6 = 4 by omega]; simp,
      side2, side1, show (side (2 * n) : R) = -1 from if_neg (by omega), e]
    exact Prod.ext rfl (show (-1 : R) * (half * root 3) = -(half * root 3) by ring)

theorem turned_rod {p : R × R} (hp : Unit p) (u v : R) : Turned p (rod D) u v ↔ rod D u v := by
  have hp : p.1 * p.1 + p.2 * p.2 = 1 := hp
  have e : (p.1 * u + p.2 * v) * (p.1 * u + p.2 * v) + (p.1 * v - p.2 * u) * (p.1 * v - p.2 * u) =
      u * u + v * v := by
    have : (p.1 * u + p.2 * v) * (p.1 * u + p.2 * v) + (p.1 * v - p.2 * u) * (p.1 * v - p.2 * u) =
      (p.1 * p.1 + p.2 * p.2) * (u * u + v * v) := by ring
    rw [this, hp]
    ring
  unfold Turned rod
  rw [e]

/-- The turned fan of a switch shaft, place by place. -/
theorem low_iff (W : Works D N k1 k2) {c : Rule K} {i : K} {θ u v : R} :
    Turned (pose (-D.switch_cos) N θ) (lowFan D c i) u v ↔
      ∃ n b, (i, b) ∈ c ∧ decide (n % 2 = 1) = !b ∧ W.switch.Fan (int D.reach) n θ u v := by
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨if b then 0 else 1, b, hb, by cases b <;> rfl, ?_⟩
    unfold Dial.Fan
    rw [spot_pose W.pos, show decide ((if b then (0 : Int) else 1) % 2 = 1) = !b by cases b <;> rfl]
    exact h
  · rintro ⟨n, b, hb, e, h⟩
    unfold Dial.Fan at h
    rw [spot_pose W.pos, e] at h
    exact ⟨b, hb, h⟩

/-- The turned fan of a rule shaft, place by place. -/
theorem high_iff (W : Works D N k1 k2) {c : Rule K} {i : K} {φ u v : R} :
    Turned (pose half N φ) (highFan D c i) u v ↔
      ∃ (n : Int) (b : Bool), c.get? ((n % 3).toNat % c.length) = some (i, b) ∧
        W.rule.Fan (int D.reach) n φ u v := by
  constructor
  · rintro ⟨n, b, small, hb, h⟩
    have e : ((n : Int) % 3).toNat = n := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      rfl
    refine ⟨n, b, by rwa [e], ?_⟩
    unfold Dial.Fan
    rw [third_pose W.pos, e]
    exact h
  · rintro ⟨n, b, hb, h⟩
    unfold Dial.Fan at h
    rw [third_pose W.pos] at h
    have small : (n % 3).toNat < 3 := (Int.toNat_lt (Int.emod_nonneg n (by omega))).2
      (Int.emod_lt_of_pos n (show (0 : Int) < 3 by omega))
    exact ⟨_, b, small, hb, h⟩

variable {clean : Clean F}

theorem spoils_iff {A : Angles} {w : Int} {i : K} {r : Fin (sharp F).length} {θ : R} :
    (box A F clean).Spoils w i r θ ↔
      ∃ n b, (i, b) ∈ (sharp F).get r ∧ decide (n % 2 = 1) = !b ∧ Within w (n * A.half) θ := by
  constructor
  · rintro ⟨n, l, hl, e, no, h⟩
    obtain ⟨⟨j, b⟩, hm, rfl⟩ := List.mem_map.1 hl
    obtain rfl : j = i := e
    refine ⟨n, b, hm, ?_, h⟩
    have no : ¬ decide (n % 2 = 1) = b := no
    revert no
    cases decide (n % 2 = 1) <;> cases b <;> simp
  · rintro ⟨n, b, hm, e, h⟩
    refine ⟨n, _, List.mem_map.2 ⟨_, hm, rfl⟩, rfl, ?_, h⟩
    show ¬ decide (n % 2 = 1) = b
    rw [e]
    cases b <;> simp

theorem asks_iff {A : Angles} {w : Int} {i : K} {r : Fin (sharp F).length} {φ : R} :
    (box A F clean).Asks w i r φ ↔ ∃ (n : Int) (b : Bool),
      ((sharp F).get r).get? ((n % 3).toNat % ((sharp F).get r).length) = some (i, b) ∧
        Within w (n * A.third) φ := by
  have e : ∀ n : Int, wish ((box A F clean).rule r) n =
      (((sharp F).get r).get? ((n % 3).toNat % ((sharp F).get r).length)).map
        fun l => (l.1, fun b => b = l.2) := by
    intro n
    show (((sharp F).get r).map _).get? (_ % (((sharp F).get r).map _).length) = _
    rw [List.length_map, List.get?_eq_getElem?, List.get?_eq_getElem?, List.getElem?_map]
  constructor
  · rintro ⟨n, l, hl, i', h⟩
    rw [e] at hl
    obtain ⟨⟨j, b⟩, hm, rfl⟩ := Option.map_eq_some'.1 hl
    obtain rfl : j = i := i'
    exact ⟨n, b, hm, h⟩
  · rintro ⟨n, b, hm, h⟩
    exact ⟨n, _, by rw [e, hm]; rfl, rfl, h⟩

theorem fan_small {p : R × R} (hp : Unit p) {q : R × R} {l : Int} {k u v : R} (l0 : 0 ≤ l)
    (h : Turned p (Sector (int l) k (toward q)) u v) : CrossedShafts.Inside l u v := by
  obtain ⟨ρ, r0, rl, e, _⟩ := (fan_iff hp _ _ _ _ _).1 h
  have l0 := int_nonneg (R := R) l0
  have sq := mulLE r0 rl
  have big : ρ * ρ ≤ int l * int l := by lin [mulLE l0 rl]
  refine ⟨strip.2 ⟨?_, less l0 (by lin [square v])⟩, strip.2 ⟨?_, less l0 (by lin [square u])⟩⟩
  · have := less (a := -u) l0 (by lin [square v])
    lin
  · have := less (a := -v) l0 (by lin [square u])
    lin

/-- **Sectors of a disc have the properties that CrossedShafts.lean asks for.** -/
noncomputable def shapes (W : Works D N k1 k2) (clean : Clean F) (ri : ∀ i j, row i = row j → i = j)
    (ci : ∀ r s, col r = col s → r = s) :
    Shapes (box (units N W.pos) F clean) (widths (units N W.pos) F clean) R :=
  have gap : ∀ {v : R}, GridMotion.Line.le (mark (D.height - D.reach)) v → int (D.height - D.reach) ≤ v :=
    fun {v} h => by
      have h : mark (D.height - D.reach) ≤ v := h
      rwa [mark_eq] at h
  have top : ∀ {v : R}, GridMotion.Line.le v (mark D.reach) → v ≤ int D.reach := fun {v} h => by
    have h : v ≤ mark D.reach := h
    rwa [mark_eq] at h
  have m0 : (mark 0 : R) = 0 := mark_eq 0
  have reach0 : 0 ≤ D.reach := by
    have := D.axle_clear
    have := D.axle_pos
    have := D.overlap
    omega
  have u1 : ∀ θ : R, Unit (pose (-D.switch_cos) N θ) := pose_unit W.switch.above W.switch.below
  have u2 : ∀ θ : R, Unit (pose (half : R) N θ) := pose_unit W.rule.above W.rule.below
  { height := D.height
    reach := D.reach
    axle := D.axle
    thick := D.thick
    pitch := D.pitch
    row := row
    col := col
    low := fun i r θ u v => Turned (pose (-D.switch_cos) N θ) (lowFan D ((sharp F).get r) i) u v
    high := fun i r φ u v => Turned (pose half N φ) (highFan D ((sharp F).get r) i) u v
    bar := rod D
    row_apart := ri
    col_apart := ci
    thick_pos := D.thick_pos
    thick_small := by
      have := D.thin
      have := D.overlap
      omega
    axle_pos := D.axle_pos
    axle_clear := D.axle_clear
    overlap := D.overlap
    room := D.room
    bar_small := fun {u v} h => by
      have h : u * u + v * v ≤ int D.axle * int D.axle := h
      have l0 := int_nonneg (R := R) D.axle_pos
      refine ⟨strip.2 ⟨?_, less l0 (by lin [square v])⟩, strip.2 ⟨?_, less l0 (by lin [square u])⟩⟩
      · have := less (a := -u) l0 (by lin [square v])
        lin
      · have := less (a := -v) l0 (by lin [square u])
        lin
    low_small := fun {_ _ θ _ _} ⟨_, _, h⟩ => fan_small (u1 θ) reach0 h
    high_small := fun {_ _ φ _ _} ⟨_, _, _, _, h⟩ => fan_small (u2 φ) reach0 h
    low_stands := fun h a b => by
      obtain ⟨n, c, hm, e, h⟩ := spoils_iff.1 h
      rw [m0]
      exact (low_iff W).2 ⟨n, c, hm, e, W.switch.stands h (by lin [gap a, W.switch_edge.g_pos]) (top b)⟩
    high_stands := fun h a b => by
      obtain ⟨n, c, hm, h⟩ := asks_iff.1 h
      rw [m0]
      exact (high_iff W).2 ⟨n, c, hm, W.rule.stands h (by lin [gap a, W.rule_edge.g_pos]) (top b)⟩
    low_clear := fun h hu hv => by
      obtain ⟨n, c, hm, e, h⟩ := (low_iff W).1 h
      obtain ⟨m, h⟩ := W.switch.leaves W.switch_edge h (strip.1 hu) (gap hv)
      refine spoils_iff.2 ⟨n + 2 * m, c, hm, ?_, ?_⟩
      · rw [← e, show (n + 2 * m) % 2 = n % 2 by omega]
      · show Within (3 * N - 1) ((n + 2 * m) * (3 * N)) _
        rwa [Int.add_mul, show 2 * m * (3 * N) = 6 * N * m by
          rw [Int.mul_right_comm, ← Int.mul_assoc]; congr 1]
    high_clear := fun h hu hv => by
      obtain ⟨n, c, hm, h⟩ := (high_iff W).1 h
      obtain ⟨m, h⟩ := W.rule.leaves W.rule_edge h (strip.1 hu) (gap hv)
      refine asks_iff.2 ⟨n + 3 * m, c, ?_, ?_⟩
      · rwa [show (n + 3 * m) % 3 = n % 3 by omega]
      · show Within (2 * N - 1) ((n + 3 * m) * (2 * N)) _
        rwa [Int.add_mul, show 3 * m * (2 * N) = 6 * N * m by
          rw [Int.mul_right_comm, ← Int.mul_assoc]; congr 1]
    low_ease := fun near mid h hu hv => by
      obtain ⟨n, c, hm, e, h⟩ := (low_iff W).1 h
      obtain ⟨u', b, h⟩ := W.switch.eases W.switch_edge (turns := 2) (by omega) near mid h (strip.1 hu)
        (gap hv)
      exact ⟨u', strip.2 b, (low_iff W).2 ⟨n, c, hm, e, h⟩⟩
    high_ease := fun near mid h hu hv => by
      obtain ⟨n, c, hm, h⟩ := (high_iff W).1 h
      obtain ⟨u', b, h⟩ := W.rule.eases W.rule_edge (turns := 3) (by omega) near mid h (strip.1 hu)
        (gap hv)
      exact ⟨u', strip.2 b, (high_iff W).2 ⟨n, c, hm, h⟩⟩
    low_whole := fun {_ _ θ _ _} m h => by
      have h : Turned (pose (-D.switch_cos) N (θ + int (6 * N * m))) _ _ _ := h
      rwa [pose_turn W.pos] at h
    high_whole := fun {_ _ θ _ _} m h => by
      have h : Turned (pose half N (θ + int (6 * N * m))) _ _ _ := h
      rwa [pose_turn W.pos] at h }

/-! ### From unit vectors to angles and back -/

/-- The unit vectors of all shafts at the angles `θ`. -/
noncomputable def vectors (D : Design R) (N : Int) (θ : K ⊕ Fin (sharp F).length → R) :
    K ⊕ Fin (sharp F).length → R × R
  | .inl i => pose (-D.switch_cos) N (θ (.inl i))
  | .inr r => pose half N (θ (.inr r))

theorem vectors_unit (W : Works D N k1 k2) (θ : K ⊕ Fin (sharp F).length → R) (j) :
    Unit (vectors D N θ j) := by
  cases j with
  | inl i => exact pose_unit W.switch.above W.switch.below _
  | inr r => exact pose_unit W.rule.above W.rule.below _

/-- Every pose has angles. -/
theorem angles_exist (W : Works D N k1 k2) {p : K ⊕ Fin (sharp F).length → R × R}
    (hp : ∀ j, Unit (p j)) : ∃ θ, vectors D N θ = p := by
  have one : ∀ j, ∃ t : R, (match j with
      | .inl _ => pose (-D.switch_cos) N t
      | .inr _ => pose half N t) = p j := by
    intro j
    cases j with
    | inl i => exact pose_onto W.pos W.switch.above W.switch.below (hp _)
    | inr r => exact pose_onto W.pos W.rule.above W.rule.below (hp _)
  obtain ⟨θ, h⟩ := Classical.axiomOfChoice one
  refine ⟨θ, funext fun j => ?_⟩
  rw [← h j]
  cases j <;> rfl

/-- The solid part at an angle is the part of CrossedShafts.lean. -/
theorem part_iff (W : Works D N k1 k2) (ri : ∀ i j, row i = row j → i = j)
    (ci : ∀ r s, col r = col s → r = s) (θ : K ⊕ Fin (sharp F).length → R) (j) (x y z : R) :
    (shapes W clean ri ci).part j (θ j) x y z ↔ placed D F row col j (vectors D N θ j) x y z := by
  have mid : ∀ (n : Int) (x : R), Within D.thick n x ↔ -(int D.thick) ≤ x - int n ∧ x - int n ≤ int D.thick := by
    intro n x
    have e : ∀ m : Int, (mark m : R) = int m := mark_eq
    show mark (n - D.thick) ≤ x ∧ x ≤ mark (n + D.thick) ↔ _
    rw [e, e, int_minus, int_add]
    constructor <;> exact fun ⟨_, _⟩ => ⟨by lin, by lin⟩
  have back : ∀ (n : Int) (x : R), GridMotion.Line.shift x (-n) = x - int n := by
    intro n x
    show x + int (-n) = _
    rw [int_neg]
    ring
  have over : GridMotion.Line.shift (GridMotion.Continuum.neg z) D.height = int D.height - z := by
    show -z + int D.height = _
    ring
  have u := vectors_unit W θ
  cases j with
  | inl i =>
    show (rod D (GridMotion.Line.shift y (-(row i * D.pitch))) z ∨
      ∃ r, Within D.thick (col r * D.pitch) x ∧ Turned (pose (-D.switch_cos) N (θ (.inl i)))
        (lowFan D ((sharp F).get r) i) (GridMotion.Line.shift y (-(row i * D.pitch))) z) ↔
      (Turned (vectors D N θ (.inl i)) (rod D) (y - int (row i * D.pitch)) z ∨ _)
    rw [turned_rod (u _), back]
    refine or_congr Iff.rfl (exists_congr fun r => ?_)
    rw [mid]
    exact Iff.rfl
  | inr r =>
    show (rod D (GridMotion.Line.shift x (-(col r * D.pitch)))
        (GridMotion.Line.shift (GridMotion.Continuum.neg z) D.height) ∨
      ∃ i, Within D.thick (row i * D.pitch) y ∧ Turned (pose half N (θ (.inr r)))
        (highFan D ((sharp F).get r) i) (GridMotion.Line.shift x (-(col r * D.pitch)))
          (GridMotion.Line.shift (GridMotion.Continuum.neg z) D.height)) ↔
      (Turned (vectors D N θ (.inr r)) (rod D) (x - int (col r * D.pitch)) (int D.height - z) ∨ _)
    rw [turned_rod (u _), back, over]
    refine or_congr Iff.rfl (exists_congr fun i => ?_)
    rw [mid]
    exact Iff.rfl

theorem fits_iff (W : Works D N k1 k2) (ri : ∀ i j, row i = row j → i = j)
    (ci : ∀ r s, col r = col s → r = s) (θ : K ⊕ Fin (sharp F).length → R) :
    (shapes W clean ri ci).Fits θ ↔ Fits D F row col (vectors D N θ) := by
  unfold Shapes.Fits Fits
  simp only [part_iff W ri ci θ]

theorem reads_iff (W : Works D N k1 k2) (θ : K ⊕ Fin (sharp F).length → R) (x : K → Bool) :
    Shows (box (units N W.pos) F clean) (widths (units N W.pos) F clean) θ x ↔
      Reads D F (vectors D N θ) x := by
  have name : ∀ b : Bool, decide ((if b then (1 : Int) else 0) % 2 = 1) = b := fun b => by
    cases b <;> rfl
  constructor
  · intro h i
    obtain ⟨n, near, e⟩ := h i
    have e : decide (n % 2 = 1) = x i := e
    have := W.switch.near (n := n) near
    rwa [spot_pose W.pos, e] at this
  · intro h i
    have h := h i
    have p := spot_pose W.pos (-D.switch_cos) (if x i then 1 else 0)
    rw [name] at p
    rw [← p] at h
    have c := switch_edges (a := -D.switch_cos) W.pos (if x i then 1 else 0)
    rw [FourSelectors.neg_neg] at c
    have Np := W.pos
    obtain ⟨m, near⟩ := from_cosine W.pos W.switch.above W.switch.below (by omega) (by omega)
      (FourSelectors.le_of_eq c.1) (FourSelectors.le_of_eq c.2) h
    refine ⟨(if x i then 1 else 0) + 2 * m, ?_, ?_⟩
    · show Within (2 * N) (((if x i then 1 else 0) + 2 * m) * (3 * N)) _
      rwa [Int.add_mul, show 2 * m * (3 * N) = 6 * N * m by
        rw [Int.mul_right_comm, ← Int.mul_assoc]; congr 1]
    · show decide (((if x i then 1 else 0) + 2 * m) % 2 = 1) = x i
      rw [show ((if x i then (1 : Int) else 0) + 2 * m) % 2 = (if x i then 1 else 0) % 2 by omega, name]

section record

variable {X P J : Type} {near : X → X → Prop} {read : X → P} {path : R → J → R} {s e : R} {x y : X} {k : Nat}

/-- The record of an observer is the one of CrossedShafts.lean. -/
theorem record_watch {shows : (J → R) → X → Prop} : Record (fun t => shows (path t)) near read s x k e y ↔
    Watch shows near read path s x k e y := by
  constructor
  · intro w
    induction w with
    | start h => exact .start h
    | wait _ l h ih => exact .wait ih l h
    | still _ n h r ih => exact .still ih n h r
    | turn _ n h r ih => exact .turn ih n h r
  · intro w
    induction w with
    | start h => exact .start h
    | wait _ l h ih => exact .wait ih l h
    | still _ n h r ih => exact .still ih n h r
    | turn _ n h r ih => exact .turn ih n h r

theorem Record.same {shows shows' : R → X → Prop} (i : ∀ t z, shows t z ↔ shows' t z) :
    Record shows near read s x k e y ↔ Record shows' near read s x k e y := by
  have : shows = shows' := funext fun t => funext fun z => propext (i t z)
  rw [this]

end record

variable {P : Type} {read : (K → Bool) → P}

theorem core (W : Works D N k1 k2) (ri : ∀ i j, row i = row j → i = j)
    (ci : ∀ r s, col r = col s → r = s) {θ : K ⊕ Fin (sharp F).length → R}
    (h : Fits D F row col (vectors D N θ)) (i r) :
    ¬ ((box (units N W.pos) F clean).Spoils ((widths (units N W.pos) F clean).switch_in i) i r (θ (.inl i)) ∧
      (box (units N W.pos) F clean).Asks (widths (units N W.pos) F clean).rule_in i r (θ (.inr r))) :=
  fun ⟨a, b⟩ => ((shapes W clean ri ci).fits_iff θ).1 ((fits_iff W ri ci θ).2 h) i r
    ((shapes W clean ri ci).contacts.inner a b)

/-- **The solid box plays exactly the rules.** Switches have two places and every rule has one to
three wishes. The parts are straight shafts with plates that are sectors of a disc, and each part
only turns on its fixed axle. Take two poses in which no two parts share a point, and settings that
they show. There is a continuous motion between them with exactly `k` changes of the picture if and
only if the rules have a play with exactly `k` changes. -/
theorem solids_play [Listed K] (D : Design R) (clean : Clean F) (ri : ∀ i j, row i = row j → i = j)
    (ci : ∀ r s, col r = col s → r = s) {a b : K ⊕ Fin (sharp F).length → R × R} {x y : K → Bool} {k : Nat}
    (ua : ∀ j, Unit (a j)) (fa : Fits D F row col a) (sa : Reads D F a x)
    (ub : ∀ j, Unit (b j)) (fb : Fits D F row col b) (sb : Reads D F b y) :
    Turning D F row col read a x k b y ↔ ∃ m, UniversalPuzzle.Play (Meets F) read x k m y := by
  obtain ⟨N, k1, k2, W⟩ := works D
  constructor
  · rintro ⟨path, s, e, _, unit, fit, _, _, w⟩
    obtain ⟨θ, hθ⟩ := Classical.axiomOfChoice fun t => angles_exist W (unit t)
    have w : Record (fun t => Shows (box (units N W.pos) F clean) (widths (units N W.pos) F clean) (θ t))
        Single read s x k e y := (Record.same fun t z => by rw [reads_iff W, hθ]).2 w
    exact CrossedShafts.box_walk.1 (CrossedShafts.watch_walk
      (fun t i r => core W ri ci (by rw [hθ]; exact fit t) i r) (record_watch.1 w))
  · intro play
    obtain ⟨α, rfl⟩ := angles_exist W ua
    obtain ⟨β, rfl⟩ := angles_exist W ub
    obtain ⟨path, s, e, cont, fit, ea, eb, w⟩ :=
      (CrossedShafts.shafts_play (shapes W clean ri ci) ((fits_iff W ri ci α).2 fa)
        ((reads_iff W α x).2 sa) ((fits_iff W ri ci β).2 fb) ((reads_iff W β y).2 sb)).2 play
    have same : ∀ {c d : K ⊕ Fin (sharp F).length → R}, CrossedShafts.Same (units N W.pos).turn c d →
        vectors D N c = vectors D N d := by
      intro c d h
      funext j
      obtain ⟨m, e⟩ := h j
      have e : d j = c j + int (6 * N * m) := e
      cases j with
      | inl i =>
        show pose _ N _ = pose _ N _
        rw [e, pose_turn W.pos]
      | inr r =>
        show pose _ N _ = pose _ N _
        rw [e, pose_turn W.pos]
    refine ⟨fun t => vectors D N (path t), s, e, fun j => ?_, fun t => vectors_unit W _,
      fun t => (fits_iff W ri ci _).1 (fit t), same ea, same eb,
      (Record.same fun t z => (reads_iff W (path t) z).symm).2 (record_watch.2 w)⟩
    cases j with
    | inl i => exact pose_continuous N W.switch.above W.switch.below (cont (.inl i))
    | inr r => exact pose_continuous N W.rule.above W.rule.below (cont (.inr r))

/-- Every legal setting is shown by a pose that fits. -/
theorem solids_show (D : Design R) (clean : Clean F) (ri : ∀ i j, row i = row j → i = j)
    (ci : ∀ r s, col r = col s → r = s) {x : K → Bool} (ok : Meets F x) :
    ∃ a, (∀ j, Unit (a j)) ∧ Fits D F row col a ∧ Reads D F a x := by
  obtain ⟨N, k1, k2, W⟩ := works D
  obtain ⟨θ, fit, h⟩ := CrossedShafts.shafts_show (shapes (row := row) (col := col) W clean ri ci) ok
  exact ⟨_, vectors_unit W θ, (fits_iff W ri ci θ).1 fit, (reads_iff W θ x).1 h⟩

/-- **The box can be filled from above.** In every pose that fits, a rule shaft can be lifted
straight up by any amount `d` without turning it, and it meets no switch shaft on the way. -/
theorem solids_lift (D : Design R) (clean : Clean F) (ri : ∀ i j, row i = row j → i = j)
    (ci : ∀ r s, col r = col s → r = s) {a : K ⊕ Fin (sharp F).length → R × R}
    (ua : ∀ j, Unit (a j)) (fa : Fits D F row col a) (i : K) (r) {d : R} (d0 : 0 ≤ d) (x y z : R) :
    ¬ (placed D F row col (.inl i) (a (.inl i)) x y z ∧
      placed D F row col (.inr r) (a (.inr r)) x y (z - d)) := by
  obtain ⟨N, k1, k2, W⟩ := works D
  obtain ⟨θ, rfl⟩ := angles_exist W ua
  have sizes : D.reach + D.axle < D.height := D.axle_clear
  have reach0 : 0 ≤ D.reach := by
    have := D.axle_pos
    have := D.overlap
    omega
  have h1 : (int D.reach : R) + int D.axle < int D.height := by
    rw [← int_add]
    exact int_lt sizes
  have h2 : (int D.axle : R) < int D.reach := int_lt (by have := D.overlap; omega)
  have l0 : (0 : R) ≤ int D.axle := int_nonneg D.axle_pos
  have rod_top : ∀ {u v : R}, rod D u v → v ≤ int D.axle := fun {u v} h => by
    have h : u * u + v * v ≤ int D.axle * int D.axle := h
    exact less l0 (by lin [square u])
  rintro ⟨h, h'⟩
  rcases h with h | ⟨r', nx, h⟩
  · have low := rod_top ((turned_rod (vectors_unit W θ _) _ _).1 h)
    rcases h' with h' | ⟨i', _, h'⟩
    · have := rod_top ((turned_rod (vectors_unit W θ _) _ _).1 h')
      lin
    · obtain ⟨_, _, _, _, h'⟩ := h'
      have := (strip.1 (fan_small (vectors_unit W θ (.inr r)) reach0 h').2).2
      lin
  · obtain ⟨b, hb, s⟩ := h
    have inside := fan_small (vectors_unit W θ (.inl i)) reach0 s
    have low := (strip.1 inside.2).2
    rcases h' with h' | ⟨i', ny, h'⟩
    · have := rod_top ((turned_rod (vectors_unit W θ _) _ _).1 h')
      lin
    · obtain ⟨n, b', small, hb', s'⟩ := h'
      have inside' := fan_small (vectors_unit W θ (.inr r)) reach0 s'
      have side := strip.1 inside.1
      have side' := strip.1 inside'.1
      have room : (2 * int D.reach : R) < int D.pitch := by
        rw [← int_two, ← int_mul]
        exact int_lt D.room
      have thin : (int D.thick : R) ≤ int D.reach := int_le (by
        have := D.thin
        have := D.overlap
        omega)
      -- both plates belong to this crossing
      have single : ∀ {m n : Int} {w : R}, -(int D.thick) ≤ w - int (m * D.pitch) ∧
          w - int (m * D.pitch) ≤ int D.thick → -(int D.reach) ≤ w - int (n * D.pitch) →
          w - int (n * D.pitch) ≤ int D.reach → m = n := by
        intro m n w h p q
        have big : (0 : R) ≤ int D.pitch := by lin
        have far : ∀ m n : Int, m < n → (int (m * D.pitch) : R) + int D.pitch ≤ int (n * D.pitch) := by
          intro m n h
          rw [int_mul, int_mul]
          have := int_le (R := R) (show m + 1 ≤ n by omega)
          rw [int_add, int_one] at this
          lin [mulLE this big]
        rcases Int.lt_trichotomy m n with c | c | c
        · have := far _ _ c
          exfalso
          lin
        · exact c
        · have := far _ _ c
          exfalso
          lin
      obtain rfl := ci _ _ (single nx side'.1 side'.2)
      obtain rfl := ri _ _ (single ny side.1 side.2)
      -- the rule fan is there all the way down
      have v1 : 0 < int D.height - z := by lin
      have v2 : 0 < int D.height - (z - d) := by lin
      obtain ⟨j, je⟩ := inverse v2
      have unit := vectors_unit W θ (.inr r')
      obtain ⟨ρ, p0, pl, pe, pt⟩ := (fan_iff unit _ _ _ _ _).1 s'
      generalize Num.inv (int D.height - (z - d)) = J at j je
      generalize hm : (int D.height - z) * J = m
      have m0 : 0 ≤ m := by
        rw [← hm]
        lin [mulLT v1 j]
      have mv : m * (int D.height - (z - d)) = int D.height - z := by
        rw [← hm]
        have : (int D.height - z) * J * (int D.height - (z - d)) =
          (int D.height - z) * ((int D.height - (z - d)) * J) := by ring
        rw [this, je]
        ring
      have m1 : m ≤ 1 := Classical.byContradiction fun c => by
        have c : 1 < m := c
        lin [mulLT c v2]
      have s'' : Turned (vectors D N θ (.inr r')) (Sector (int D.reach) D.rule_cos (toward (third n)))
          (m * (x - int (col r' * D.pitch))) (int D.height - z) := by
        refine (fan_iff unit _ _ _ _ _).2 ⟨m * ρ, by lin [mulLE m0 p0], by lin [mulLE m1 p0], ?_, ?_⟩
        · rw [← mv]
          have : ∀ m u v : R, m * u * (m * u) + m * v * (m * v) = m * m * (u * u + v * v) :=
            fun m u v => by ring
          rw [this, pe]
          ring
        · rw [← mv]
          have := mulLE m0 pt
          lin
      have tight := nx
      have shrink : -(int D.thick) ≤ m * (x - int (col r' * D.pitch)) ∧
          m * (x - int (col r' * D.pitch)) ≤ int D.thick := by
        have t0 : (0 : R) ≤ int D.thick := int_nonneg D.thick_pos
        constructor
        · lin [mulLE m0 tight.1, mulLE m1 t0]
        · lin [mulLE m0 tight.2, mulLE m1 t0]
      have e : ∀ c u : R, c + u - c = u := fun c u => by ring
      refine fa (.inl i') (.inr r') (by simp) (int (col r' * D.pitch) + m * (x - int (col r' * D.pitch))) y z
        ⟨.inr ⟨r', ?_, b, hb, s⟩, .inr ⟨i', ny, n, b', small, hb', ?_⟩⟩
      · rw [e]
        exact shrink
      · rw [e]
        exact s''

/-- The solid box plays the puzzle `Z`. It can show every position. From one pose that fits to
another there is a motion with exactly `k` changes of the picture exactly when the puzzle has a
solution with exactly `k` moves. -/
structure SolidPlays (D : Design R) (F : List (Rule K)) (row : K → Int) (col : Fin (sharp F).length → Int)
    (read : (K → Bool) → P) (Z : Puzzle P) : Prop where
  all : ∀ p, ∃ a x, (∀ j, Unit (a j)) ∧ Fits D F row col a ∧ Reads D F a x ∧ read x = p
  same : ∀ k a x b y, (∀ j, Unit (a j)) → Fits D F row col a → Reads D F a x → (∀ j, Unit (b j)) →
    Fits D F row col b → Reads D F b y →
      (Turning D F row col read a x k b y ↔ Z.Route (read x) k (read y))

end proof

/-- The sizes of the program lab/crossed_shafts.py in millimeters. Plates are 2 thick, fans reach 12
from the axis, shafts have the radius 3, the layers are 20 apart and the shafts 28. The half angle
of a switch fan has the cosine `-88 / 137` and that of a rule fan `23 / 265`. This is 129.97 and
85.02 degrees. The program uses 130 and 85. -/
noncomputable def printed : Design R where
  height := 20
  reach := 12
  axle := 3
  thick := 1
  pitch := 28
  switch_cos := -(88 * Num.inv 137)
  switch_sin := 105 * Num.inv 137
  rule_cos := 23 * Num.inv 265
  rule_sin := 264 * Num.inv 265
  thick_pos := by omega
  thin := by omega
  axle_pos := by omega
  axle_clear := by omega
  overlap := by omega
  room := by omega
  switch_unit := by
    have e := (inverse (FourSelectors.nat_pos (R := R) 136)).2
    have e : (137 : R) * Num.inv 137 = 1 := e
    show -(88 * Num.inv 137) * -(88 * Num.inv 137) + 105 * Num.inv 137 * (105 * Num.inv 137) = (1 : R)
    have : (-(88 * Num.inv 137) * -(88 * Num.inv 137) + 105 * Num.inv 137 * (105 * Num.inv 137) : R) =
      137 * Num.inv 137 * (137 * Num.inv 137) := by ring
    rw [this, e]
    ring
  switch_top := by
    have i := (inverse (FourSelectors.nat_pos (R := R) 136)).1
    have i : 0 < (Num.inv 137 : R) := i
    lin
  switch_wide := by
    have i := (inverse (FourSelectors.nat_pos (R := R) 136)).1
    have i : 0 < (Num.inv 137 : R) := i
    lin
  switch_room := by
    have i := (inverse (FourSelectors.nat_pos (R := R) 136)).1
    have i : 0 < (Num.inv 137 : R) := i
    show (0 : R) < 105 * Num.inv 137 * 8 + -(88 * Num.inv 137) * 1
    lin
  rule_unit := by
    have e := (inverse (FourSelectors.nat_pos (R := R) 264)).2
    have e : (265 : R) * Num.inv 265 = 1 := e
    show 23 * Num.inv 265 * (23 * Num.inv 265) + 264 * Num.inv 265 * (264 * Num.inv 265) = (1 : R)
    have : (23 * Num.inv 265 * (23 * Num.inv 265) + 264 * Num.inv 265 * (264 * Num.inv 265) : R) =
      265 * Num.inv 265 * (265 * Num.inv 265) := by ring
    rw [this, e]
    ring
  rule_top := by
    have i := (inverse (FourSelectors.nat_pos (R := R) 264)).1
    have i : 0 < (Num.inv 265 : R) := i
    lin
  rule_wide := by
    have ⟨i, e⟩ := inverse (FourSelectors.nat_pos (R := R) 264)
    have i : 0 < (Num.inv 265 : R) := i
    have e : (265 : R) * Num.inv 265 = 1 := e
    lin
  rule_room := by
    have i := (inverse (FourSelectors.nat_pos (R := R) 264)).1
    have i : 0 < (Num.inv 265 : R) := i
    have r0 := root_nonneg (3 : R)
    have r2 : root (3 : R) ≤ 2 := less (FourSelectors.nat_nonneg 2) (by
      rw [root_square (x := (3 : R)) (FourSelectors.nat_nonneg 3)]
      lin [zero_lt_one (R := R)])
    show ((root 3 * (264 * Num.inv 265) - 23 * Num.inv 265) * 1 : R) <
      (root 3 * (23 * Num.inv 265) + 264 * Num.inv 265) * 8
    lin [mulLE r2 (FourSelectors.le_of_lt i), mulLE r0 (FourSelectors.le_of_lt i)]

/-- **Parts that only turn play exactly the finite puzzles whose moves can be reversed.** Every part
is a straight shaft with plates that are sectors of a disc, and it turns on its own fixed axle. Take
any finite puzzle. A move may change many parts at once, like a turn of the Rubik's Cube. Each of its
moves can be reversed if and only if there are switches, a list of rules with one to three wishes and
a picture for every setting, so that the solid box of these rules is the puzzle, for all sizes that
satisfy the inequalities of `Design`. A turn is a unit vector, and the field `R` is any ordered
field without gaps, which means the real numbers. -/
theorem solids_iff_undoable (R : Type) [Reals R] (P : Type) [Listed P] (start : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (_ : Clean F) (read : (K → Bool) → P),
      ∀ (D : Design R) (row : K → Int) (col : Fin (sharp F).length → Int),
        (∀ i j, row i = row j → i = j) → (∀ r s, col r = col s → r = s) →
          SolidPlays D F row col read Z := by
  constructor
  · intro undo
    obtain ⟨K, listed, F, read, d, short, plays⟩ :=
      (UniversalPuzzle.machine_iff_undoable P start Z).1 undo
    have clean : Clean F := fun c hc => ⟨fun e => by
      obtain ⟨s, ok, _⟩ := plays.shows start
      obtain ⟨l, hl, _⟩ := ok c hc
      rw [e] at hl
      exact List.not_mem_nil _ hl, short c hc⟩
    refine ⟨K, listed, F, clean, read, fun D row col ri ci => ⟨fun p => ?_,
      fun k a x b y ua fa sa ub fb sb => ?_⟩⟩
    · obtain ⟨x, ok, e⟩ := plays.shows p
      obtain ⟨a, ua, fa, sa⟩ := solids_show D clean ri ci ok
      exact ⟨a, x, ua, fa, sa, e⟩
    · have play := fun {k a x b y} => solids_play (read := read) (k := k) (a := a) (x := x) (b := b)
        (y := y) D clean ri ci
      have legal : ∀ {c z}, (∀ j, Unit (c j)) → Fits D F row col c → Reads D F c z → Meets F z := by
        intro c z uc fc sc
        obtain ⟨N, k1, k2, W⟩ := works D
        obtain ⟨θ, rfl⟩ := angles_exist W uc
        exact CrossedShafts.box_legal.1 (CrossedShafts.shown_legal
          (core (clean := clean) W ri ci fc) ((reads_iff W θ z).2 sc))
      exact (play ua fa sa ub fb sb).trans (plays.same k x y (legal ua fa sa) (legal ub fb sb))
  · rintro ⟨K, _, F, clean, read, plays⟩
    obtain ⟨row, hr⟩ := CrossedShafts.numbered (K := K)
    have hc : ∀ r s : Fin (sharp F).length, (r.1 : Int) = s.1 → r = s := fun r s e =>
      Fin.ext (Int.ofNat_inj.1 e)
    have h := plays printed row (fun r => r.1) hr hc
    intro p q pq
    obtain ⟨a, x, ua, fa, sa, ra⟩ := h.all p
    obtain ⟨b, y, ub, fb, sb, rb⟩ := h.all q
    have go : Z.Route (read x) 1 (read y) := by
      rw [ra, rb]
      exact .move .stay pq
    obtain ⟨m, play⟩ := (solids_play printed clean hr hc ua fa sa ub fb sb).1
      ((h.same 1 a x b y ua fa sa ub fb sb).2 go)
    have back := (h.same 1 b y a x ub fb sb ua fa sa).1
      ((solids_play printed clean hr hc ub fb sb ua fa sa).2 ⟨m, play.symm⟩)
    rw [ra, rb] at back
    cases back with
    | move r step =>
      cases r with
      | stay => exact step

end box

end ShaftSolids

#print axioms ShaftSolids.hand_order
#print axioms ShaftSolids.hand_continuous
#print axioms ShaftSolids.tolerance
#print axioms ShaftSolids.leaves
#print axioms ShaftSolids.Dial.eases
#print axioms ShaftSolids.shapes
#print axioms ShaftSolids.solids_play
#print axioms ShaftSolids.solids_show
#print axioms ShaftSolids.solids_lift
#print axioms ShaftSolids.solids_iff_undoable
