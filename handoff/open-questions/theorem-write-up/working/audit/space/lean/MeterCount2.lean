-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
prelude
import Init

/-!
2n + 5 travel meters are enough for complexes of dimension n.
This is the finite part of research/universal/meter_count.md.

A witness gives every vertex v of a complex a height p v between 0 and h
levels. One level is 3 R units long. Level k reads the set of vertices
whose height is at least k levels. It can be read if no height lies
strictly between level k - 1 and level k. The player may claim "at level
k the set is F" for a face F. Two rows of additive charges check all
claims of one level, and one more row asks for at least one claim.
Charges are counted in units of 1/R. Every row may have an allowance e
with e < R on top of its exact cap.

What is proved.
1. A claim made in full passes its two rows only if it is true up to the
   allowance: `claim_exact`. True claims pass: `claims_pass`. Without
   allowance a true claim is exactly the reading: `holds_zero`.
2. The rows force at least one true claim: `some_claim_holds`.
3. Claims that are true of one witness are descending, which means that
   higher levels carry smaller faces and equal levels equal faces:
   `holds_descending`. Every descending choice of claims has a witness
   and solves the whole system: `descending_solves`. Both directions
   together: `solvable_iff_descending`.
4. A witness with at most h positive heights, one of them at the top, has
   a level that can be read, and that reading is nonempty and lies inside
   the support: `readable_level`. So h levels are enough for faces with at
   most h vertices: `point_has_claim`. With h - 1 levels the reading can
   fail: `fewer_levels_fail`.
5. Heights can be corrected by a small amount so that no charge grows when
   an earlier row saw a slightly larger height or a later row a slightly
   smaller one: `settle_up` and `settle_down`.
6. The count is 2 n + 5, and it is below 2 (n + 1) (n - 1) + 5 from n = 2
   on: `meters_linear` and `fewer_meters`.
7. The boundary of a triangle is worked out as an example.

What is not covered. Lean does not speak about homotopy, about continuous
motions or about the solid. Those arguments are in the note.
-/

namespace MeterCount

/-- The sum of f 0, ..., f (n - 1). -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_le {f g : Nat → Nat} : ∀ n, (∀ v, v < n → f v ≤ g v) → sum n f ≤ sum n g
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sum_le n fun v hv => h v (Nat.lt_succ_of_lt hv)) (h n (Nat.lt_succ_self n))

theorem sum_add (f g : Nat → Nat) : ∀ n, sum n (fun v => f v + g v) = sum n f + sum n g
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_add f g n]; omega

theorem sum_mul (r : Nat) (f : Nat → Nat) : ∀ n, sum n (fun v => r * f v) = r * sum n f
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_mul r f n, Nat.mul_add]

theorem sum_congr {f g : Nat → Nat} : ∀ n, (∀ v, v < n → f v = g v) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sum, sum_congr n fun v hv => h v (Nat.lt_succ_of_lt hv), h n (Nat.lt_succ_self n)]

theorem sum_zero : ∀ n, sum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_zero n]

theorem le_sum {f : Nat → Nat} : ∀ n v, v < n → f v ≤ sum n f
  | 0, v, h => absurd h (Nat.not_lt_zero v)
  | n + 1, v, h => by
    by_cases hv : v = n
    · subst hv; exact Nat.le_add_left _ _
    · have := le_sum (f := f) n v (by omega)
      simp only [sum]; omega

/-- A sum with one term that can be nonzero. -/
theorem sum_single {f : Nat → Nat} : ∀ n i, i < n → (∀ j, j < n → j ≠ i → f j = 0) → sum n f = f i
  | 0, i, h, _ => absurd h (Nat.not_lt_zero i)
  | n + 1, i, h, hz => by
    by_cases hi : i = n
    · subst hi
      have : sum i f = 0 := by
        rw [sum_congr (g := fun _ => 0) i fun v hv => hz v (by omega) (by omega)]
        exact sum_zero i
      simp only [sum, this]; omega
    · have h1 := sum_single (f := f) n i (by omega) fun j hj hne => hz j (by omega) hne
      have h2 := hz n (by omega) (by omega)
      simp only [sum, h1, h2]; omega

/-- The binary code of a set of vertices below n. -/
def code (n : Nat) (F : Nat → Bool) : Nat := sum n fun v => if F v then 2 ^ v else 0

/-- The code of the set of all vertices below n. -/
def top (n : Nat) : Nat := sum n fun v => 2 ^ v

theorem top_lt : ∀ n, top n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have := top_lt n
    have : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
    simp only [top, sum] at *; omega

theorem code_le_top (n : Nat) (F : Nat → Bool) : code n F ≤ top n := by
  apply sum_le; intro v _; show (if F v then 2 ^ v else 0) ≤ 2 ^ v
  cases F v <;> simp

/-- Equal codes mean equal sets. -/
theorem code_inj {F G : Nat → Bool} : ∀ n, code n F = code n G → ∀ v, v < n → F v = G v
  | 0, _, v, hv => absurd hv (Nat.not_lt_zero v)
  | n + 1, h, v, hv => by
    have hF := Nat.lt_of_le_of_lt (code_le_top n F) (top_lt n)
    have hG := Nat.lt_of_le_of_lt (code_le_top n G) (top_lt n)
    have h' : code n F + (if F n then 2 ^ n else 0) = code n G + (if G n then 2 ^ n else 0) := h
    have hn : F n = G n := by
      cases hf : F n <;> cases hg : G n <;> simp [hf, hg] at h' <;> first | rfl | omega
    have hr : code n F = code n G := by
      rw [hn] at h'; exact Nat.add_right_cancel h'
    by_cases e : v = n
    · subst e; exact hn
    · exact code_inj n hr v (by omega)

/-- Code of a set plus code of its complement. -/
theorem code_compl (n : Nat) (F : Nat → Bool) : code n F + code n (fun v => !F v) = top n := by
  unfold code top
  rw [← sum_add]
  apply sum_congr; intro v _
  cases h : F v <;> simp [h]

/-! ## The charges -/

/-- Charge on the row k+. It rises from 0 to R just above level k - 1. -/
def up (R k q : Nat) : Nat := min R (q - 3 * R * (k - 1))

/-- Charge on the row k-. It falls from R to 0 just below level k. -/
def down (R k q : Nat) : Nat := min R (3 * R * k - q)

theorem level_step {R k : Nat} (hk : 1 ≤ k) : 3 * R * k = 3 * R * (k - 1) + 3 * R := by
  have h : k = (k - 1) + 1 := by omega
  rw [h, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]

/-- At every height one of the two charges is full. -/
theorem up_or_down (R k q : Nat) (hk : 1 ≤ k) : up R k q = R ∨ down R k q = R := by
  have := level_step (R := R) hk
  unfold up down; omega

theorem up_mono {R k q r : Nat} (h : q ≤ r) : up R k q ≤ up R k r := by unfold up; omega
theorem down_anti {R k q r : Nat} (h : q ≤ r) : down R k r ≤ down R k q := by unfold down; omega

/-- The complex, as a list of m faces on n vertices, with h levels. -/
structure Design where
  n : Nat
  m : Nat
  h : Nat
  face : Nat → Nat → Bool
  R : Nat
  e : Nat

variable (D : Design)

/-- Row k+. Heights are p, and y k i is how far the claim "at level k the
set is face i" is made, from 0 to 3 R. -/
def RowPlus (p : Nat → Nat) (y : Nat → Nat → Nat) (k : Nat) : Prop :=
  sum D.n (fun v => 2 ^ v * up D.R k (p v)) +
    sum D.m (fun i => up D.R 1 (y k i) * (top D.n - code D.n (D.face i))) ≤ D.R * top D.n + D.e

/-- Row k-. -/
def RowMinus (p : Nat → Nat) (y : Nat → Nat → Nat) (k : Nat) : Prop :=
  sum D.n (fun v => 2 ^ v * down D.R k (p v)) +
    sum D.m (fun i => up D.R 1 (y k i) * code D.n (D.face i)) ≤ D.R * top D.n + D.e

/-- The vote. The charge of a claim falls from R to 0 as y goes from 2 R to
3 R, and the cap is one full charge below the number of claims. -/
def Vote (y : Nat → Nat → Nat) : Prop :=
  sum D.h (fun k => sum D.m (fun i => down D.R 1 (y (k + 1) i))) + D.R ≤ D.R * (D.h * D.m) + D.e

/-- All 2 h + 1 rows. -/
def Solves (p : Nat → Nat) (y : Nat → Nat → Nat) : Prop :=
  Vote D y ∧ ∀ k, 1 ≤ k → k ≤ D.h → RowPlus D p y k ∧ RowMinus D p y k

/-- The claim "at level k the set is F" is true up to the allowance. -/
def Holds (p : Nat → Nat) (k : Nat) (F : Nat → Bool) : Prop :=
  sum D.n (fun v => if F v then 0 else 2 ^ v * up D.R k (p v)) ≤ D.e ∧
  sum D.n (fun v => if F v then 2 ^ v * down D.R k (p v) else 0) ≤ D.e

/-- A full claim that passes its two rows is true up to the allowance. -/
theorem claim_exact {p : Nat → Nat} {y : Nat → Nat → Nat} {k i : Nat}
    (he : D.e < D.R) (hk : 1 ≤ k) (hi : i < D.m) (hy : D.R ≤ y k i)
    (hp : RowPlus D p y k) (hm : RowMinus D p y k) : Holds D p k (D.face i) := by
  have hup : up D.R 1 (y k i) = D.R := by unfold up; omega
  have a1 := le_sum (f := fun i => up D.R 1 (y k i) * (top D.n - code D.n (D.face i))) D.m i hi
  have a2 := le_sum (f := fun i => up D.R 1 (y k i) * code D.n (D.face i)) D.m i hi
  simp only [hup] at a1 a2
  have hct := code_le_top D.n (D.face i)
  have b : D.R * (top D.n - code D.n (D.face i)) + D.R * code D.n (D.face i) = D.R * top D.n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hct]
  have P : sum D.n (fun v => 2 ^ v * up D.R k (p v)) ≤ D.R * code D.n (D.face i) + D.e := by
    unfold RowPlus at hp; omega
  have M : sum D.n (fun v => 2 ^ v * down D.R k (p v)) ≤
      D.R * (top D.n - code D.n (D.face i)) + D.e := by
    unfold RowMinus at hm; omega
  -- the vertices with a charge on k- that is not full
  let G : Nat → Bool := fun v => decide (down D.R k (p v) < D.R)
  have g1 : D.R * code D.n G ≤ sum D.n (fun v => 2 ^ v * up D.R k (p v)) := by
    unfold code; rw [← sum_mul]; apply sum_le; intro v _
    by_cases hd : down D.R k (p v) < D.R
    · have : up D.R k (p v) = D.R := by
        cases up_or_down D.R k (p v) hk with
        | inl h => exact h
        | inr h => omega
      simp [G, hd, this, Nat.mul_comm]
    · simp [G, hd]
  have g2 : D.R * code D.n (fun v => !G v) ≤ sum D.n (fun v => 2 ^ v * down D.R k (p v)) := by
    unfold code; rw [← sum_mul]; apply sum_le; intro v _
    by_cases hd : down D.R k (p v) < D.R
    · simp [G, hd]
    · have : down D.R k (p v) = D.R := by
        have : down D.R k (p v) ≤ D.R := by unfold down; omega
        omega
      simp [G, this, Nat.mul_comm]
  have hcc := code_compl D.n G
  have small : ∀ a b, D.R * a ≤ D.R * b + D.e → a ≤ b := by
    intro a b hab
    by_cases hlt : b < a
    · have h1 : D.R * (b + 1) ≤ D.R * a := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    · omega
  have c1 := small _ _ (Nat.le_trans g1 P)
  have c2 := small _ _ (Nat.le_trans g2 M)
  have ceq : code D.n G = code D.n (D.face i) := by omega
  have GF := code_inj D.n ceq
  have split1 : sum D.n (fun v => 2 ^ v * up D.R k (p v)) =
      D.R * code D.n (D.face i) +
      sum D.n (fun v => if D.face i v then 0 else 2 ^ v * up D.R k (p v)) := by
    unfold code; rw [← sum_mul, ← sum_add]; apply sum_congr; intro v hv
    have hg := GF v hv
    cases hf : D.face i v
    · simp
    · rw [hf] at hg
      have hd : down D.R k (p v) < D.R := of_decide_eq_true hg
      have : up D.R k (p v) = D.R := by
        cases up_or_down D.R k (p v) hk with
        | inl h => exact h
        | inr h => omega
      simp [this, Nat.mul_comm]
  have hc2 : top D.n - code D.n (D.face i) = code D.n (fun v => !D.face i v) := by
    have := code_compl D.n (D.face i); omega
  have split2 : sum D.n (fun v => 2 ^ v * down D.R k (p v)) =
      D.R * (top D.n - code D.n (D.face i)) +
      sum D.n (fun v => if D.face i v then 2 ^ v * down D.R k (p v) else 0) := by
    rw [hc2]; unfold code; rw [← sum_mul, ← sum_add]; apply sum_congr; intro v hv
    have hg := GF v hv
    cases hf : D.face i v
    · rw [hf] at hg
      have hd : ¬ down D.R k (p v) < D.R := of_decide_eq_false hg
      have hle : down D.R k (p v) ≤ D.R := by unfold down; omega
      have : down D.R k (p v) = D.R := by omega
      simp [hf, this, Nat.mul_comm]
    · simp [hf]
  constructor <;> omega

/-- True claims pass, if no other claim is started at their level. -/
theorem claims_pass {p : Nat → Nat} {y : Nat → Nat → Nat} {k i : Nat} (hi : i < D.m)
    (hone : ∀ j, j < D.m → j ≠ i → y k j = 0) (hold : Holds D p k (D.face i)) :
    RowPlus D p y k ∧ RowMinus D p y k := by
  have hct := code_le_top D.n (D.face i)
  have hc2 : top D.n - code D.n (D.face i) = code D.n (fun v => !D.face i v) := by
    have := code_compl D.n (D.face i); omega
  have b : D.R * (top D.n - code D.n (D.face i)) + D.R * code D.n (D.face i) = D.R * top D.n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hct]
  have hz : ∀ j, j < D.m → j ≠ i → up D.R 1 (y k j) = 0 := by
    intro j hj hne; rw [hone j hj hne]; unfold up; omega
  have hu : up D.R 1 (y k i) ≤ D.R := by unfold up; omega
  have s1 := sum_single (f := fun i => up D.R 1 (y k i) * (top D.n - code D.n (D.face i)))
    D.m i hi (fun j hj hne => by simp [hz j hj hne])
  have s2 := sum_single (f := fun i => up D.R 1 (y k i) * code D.n (D.face i))
    D.m i hi (fun j hj hne => by simp [hz j hj hne])
  have t1 := Nat.mul_le_mul_right (top D.n - code D.n (D.face i)) hu
  have t2 := Nat.mul_le_mul_right (code D.n (D.face i)) hu
  have q1 : sum D.n (fun v => 2 ^ v * up D.R k (p v)) ≤ D.R * code D.n (D.face i) +
      sum D.n (fun v => if D.face i v then 0 else 2 ^ v * up D.R k (p v)) := by
    unfold code; rw [← sum_mul, ← sum_add]; apply sum_le; intro v _
    have : up D.R k (p v) ≤ D.R := by unfold up; omega
    have := Nat.mul_le_mul_left (2 ^ v) this
    cases hf : D.face i v <;> simp [hf, Nat.mul_comm D.R] <;> omega
  have q2 : sum D.n (fun v => 2 ^ v * down D.R k (p v)) ≤
      D.R * (top D.n - code D.n (D.face i)) +
      sum D.n (fun v => if D.face i v then 2 ^ v * down D.R k (p v) else 0) := by
    rw [hc2]; unfold code; rw [← sum_mul, ← sum_add]; apply sum_le; intro v _
    have : down D.R k (p v) ≤ D.R := by unfold down; omega
    have := Nat.mul_le_mul_left (2 ^ v) this
    cases hf : D.face i v <;> simp [hf, Nat.mul_comm D.R] <;> omega
  have := hold.1; have := hold.2
  unfold RowPlus RowMinus
  constructor
  · rw [s1]; show _ + up D.R 1 (y k i) * (top D.n - code D.n (D.face i)) ≤ _; omega
  · rw [s2]; show _ + up D.R 1 (y k i) * code D.n (D.face i) ≤ _; omega

/-- A level without claims passes. -/
theorem no_claims_pass {p : Nat → Nat} {y : Nat → Nat → Nat} {k : Nat}
    (hz : ∀ j, j < D.m → y k j = 0) : RowPlus D p y k ∧ RowMinus D p y k := by
  have hu : ∀ j, j < D.m → up D.R 1 (y k j) = 0 := by
    intro j hj; rw [hz j hj]; unfold up; omega
  have s1 : sum D.m (fun i => up D.R 1 (y k i) * (top D.n - code D.n (D.face i))) = 0 := by
    rw [sum_congr (g := fun _ => 0) D.m fun v hv => by simp [hu v hv]]; exact sum_zero _
  have s2 : sum D.m (fun i => up D.R 1 (y k i) * code D.n (D.face i)) = 0 := by
    rw [sum_congr (g := fun _ => 0) D.m fun v hv => by simp [hu v hv]]; exact sum_zero _
  have q1 : sum D.n (fun v => 2 ^ v * up D.R k (p v)) ≤ D.R * top D.n := by
    unfold top; rw [← sum_mul]; apply sum_le; intro v _
    have : up D.R k (p v) ≤ D.R := by unfold up; omega
    rw [Nat.mul_comm D.R]; exact Nat.mul_le_mul_left _ this
  have q2 : sum D.n (fun v => 2 ^ v * down D.R k (p v)) ≤ D.R * top D.n := by
    unfold top; rw [← sum_mul]; apply sum_le; intro v _
    have : down D.R k (p v) ≤ D.R := by unfold down; omega
    rw [Nat.mul_comm D.R]; exact Nat.mul_le_mul_left _ this
  unfold RowPlus RowMinus; rw [s1, s2]; constructor <;> omega

/-- What a true claim says about one vertex. -/
theorem holds_vertex {p : Nat → Nat} {k : Nat} {F : Nat → Bool} (h : Holds D p k F)
    (he : D.e < D.R) {v : Nat} (hv : v < D.n) :
    (F v = false → p v ≤ 3 * D.R * (k - 1) + D.e) ∧ (F v = true → 3 * D.R * k ≤ p v + D.e) := by
  have h1 := Nat.le_trans (le_sum (f := fun v => if F v then 0 else 2 ^ v * up D.R k (p v)) D.n v hv) h.1
  have h2 := Nat.le_trans (le_sum (f := fun v => if F v then 2 ^ v * down D.R k (p v) else 0) D.n v hv) h.2
  have pos : 1 ≤ 2 ^ v := Nat.pos_pow_of_pos v (by decide)
  constructor
  · intro hf
    simp only [hf] at h1
    have := Nat.mul_le_mul_right (up D.R k (p v)) pos
    simp at h1
    unfold up at *; omega
  · intro hf
    simp only [hf] at h2
    have := Nat.mul_le_mul_right (down D.R k (p v)) pos
    simp at h2
    unfold down at *; omega

/-- Without allowance a claim is true exactly if no height lies strictly
between the two levels and the set is the reading. -/
theorem holds_zero {p : Nat → Nat} {k : Nat} {F : Nat → Bool} (hR : 0 < D.R) (he : D.e = 0) :
    Holds D p k F ↔ ∀ v, v < D.n →
      (F v = false → p v ≤ 3 * D.R * (k - 1)) ∧ (F v = true → 3 * D.R * k ≤ p v) := by
  constructor
  · intro h v hv
    have := holds_vertex D h (by omega) hv
    rw [he] at this; exact this
  · intro h
    have z1 : sum D.n (fun v => if F v then 0 else 2 ^ v * up D.R k (p v)) = 0 := by
      rw [sum_congr (g := fun _ => 0) D.n]
      · exact sum_zero _
      · intro v hv
        cases hf : F v
        · have := (h v hv).1 hf
          have : up D.R k (p v) = 0 := by unfold up; omega
          simp [this]
        · simp
    have z2 : sum D.n (fun v => if F v then 2 ^ v * down D.R k (p v) else 0) = 0 := by
      rw [sum_congr (g := fun _ => 0) D.n]
      · exact sum_zero _
      · intro v hv
        cases hf : F v
        · simp
        · have := (h v hv).2 hf
          have : down D.R k (p v) = 0 := by unfold down; omega
          simp [this]
    exact ⟨by omega, by omega⟩

/-- The vote forces one claim beyond two thirds. -/
theorem vote_claim {y : Nat → Nat → Nat} (he : D.e < D.R) (hv : Vote D y) :
    ∃ k i, 1 ≤ k ∧ k ≤ D.h ∧ i < D.m ∧ 2 * D.R < y k i := by
  apply Classical.byContradiction
  intro hno
  have full : ∀ k, k < D.h → ∀ i, i < D.m → down D.R 1 (y (k + 1) i) = D.R := by
    intro k hk i hi
    have : ¬ 2 * D.R < y (k + 1) i := fun h => hno ⟨k + 1, i, by omega, by omega, hi, h⟩
    unfold down; omega
  have const : ∀ c n, sum n (fun _ => c) = c * n := by
    intro c n; induction n with
    | zero => rfl
    | succ n ih => simp only [sum, ih, Nat.mul_add, Nat.mul_one]
  have s : sum D.h (fun k => sum D.m (fun i => down D.R 1 (y (k + 1) i))) = D.R * (D.h * D.m) := by
    rw [sum_congr (g := fun _ => D.R * D.m) D.h fun k hk => by
      rw [sum_congr (g := fun _ => D.R) D.m fun i hi => full k hk i hi, const]]
    rw [const, Nat.mul_assoc, Nat.mul_comm D.m]
  unfold Vote at hv; omega

/-- Every solution of the rows contains a true claim. -/
theorem some_claim_holds {p : Nat → Nat} {y : Nat → Nat → Nat} (he : D.e < D.R)
    (hs : Solves D p y) : ∃ k i, 1 ≤ k ∧ k ≤ D.h ∧ i < D.m ∧ Holds D p k (D.face i) := by
  obtain ⟨k, i, h1, h2, h3, h4⟩ := vote_claim D he hs.1
  have r := hs.2 k h1 h2
  exact ⟨k, i, h1, h2, h3, claim_exact D he h1 h3 (by omega) r.1 r.2⟩

/-- Two true claims are equal at equal levels and nested otherwise. -/
theorem holds_descending {p : Nat → Nat} {k k' : Nat} {F F' : Nat → Bool}
    (he : 2 * D.e < D.R) (hk : 1 ≤ k) (h : Holds D p k F) (h' : Holds D p k' F') :
    (k < k' → ∀ v, v < D.n → F' v = true → F v = true) ∧
    (k = k' → ∀ v, v < D.n → F v = F' v) := by
  have key : ∀ {a b : Nat} {A B : Nat → Bool}, 1 ≤ a → a ≤ b → Holds D p a A → Holds D p b B →
      ∀ v, v < D.n → B v = true → A v = true := by
    intro a b A B ha hab hA hB v hv hb
    have x := (holds_vertex D hB (by omega) hv).2 hb
    cases haf : A v
    · have z := (holds_vertex D hA (by omega) hv).1 haf
      have s := level_step (R := D.R) ha
      have m := Nat.mul_le_mul_left (3 * D.R) hab
      omega
    · rfl
  constructor
  · intro hlt; exact key hk (by omega) h h'
  · intro heq v hv; subst heq
    cases hf : F v <;> cases hf' : F' v
    · rfl
    · have := key hk (Nat.le_refl _) h h' v hv hf'; rw [hf] at this; exact this
    · have := key hk (Nat.le_refl _) h' h v hv hf; rw [hf'] at this; exact this.symm
    · rfl

/-! ## Descending claims have a witness -/

/-- A choice of claims, c k i says that face i is claimed at level k.
It is descending if there is at most one claim per level and higher levels
carry smaller faces. -/
def Descending (c : Nat → Nat → Bool) : Prop :=
  (∃ k i, 1 ≤ k ∧ k ≤ D.h ∧ i < D.m ∧ c k i = true) ∧
  (∀ k i j, 1 ≤ k → k ≤ D.h → i < D.m → j < D.m → c k i = true → c k j = true → i = j) ∧
  (∀ k k' i j, 1 ≤ k → k < k' → k' ≤ D.h → i < D.m → j < D.m → c k i = true → c k' j = true →
    ∀ v, v < D.n → D.face j v = true → D.face i v = true)

/-- Is there a claim at level k whose face contains v? -/
def carries (c : Nat → Nat → Bool) (k v : Nat) : Nat → Bool
  | 0 => false
  | m + 1 => carries c k v m || (c k m && D.face m v)

theorem carries_iff (c : Nat → Nat → Bool) (k v : Nat) :
    ∀ m, carries D c k v m = true ↔ ∃ i, i < m ∧ c k i = true ∧ D.face i v = true
  | 0 => by
    constructor
    · intro h; exact Bool.noConfusion h
    · intro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero i)
  | m + 1 => by
    simp only [carries, Bool.or_eq_true, Bool.and_eq_true, carries_iff c k v m]
    constructor
    · intro h
      cases h with
      | inl h => obtain ⟨i, hi, h⟩ := h; exact ⟨i, by omega, h⟩
      | inr h => exact ⟨m, by omega, h⟩
    · intro ⟨i, hi, h⟩
      by_cases e : i = m
      · subst e; exact Or.inr h
      · exact Or.inl ⟨i, by omega, h⟩

/-- The highest level up to h at which a claimed face contains v. -/
def height (c : Nat → Nat → Bool) (v : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => if carries D c (h + 1) v D.m then h + 1 else height c v h

theorem height_le (c : Nat → Nat → Bool) (v : Nat) : ∀ h, height D c v h ≤ h
  | 0 => Nat.le_refl _
  | h + 1 => by
    have := height_le c v h
    unfold height; split <;> omega

theorem height_ge (c : Nat → Nat → Bool) (v : Nat) {k : Nat} (hc : carries D c k v D.m = true) (hk : 1 ≤ k) :
    ∀ h, k ≤ h → k ≤ height D c v h
  | 0, hh => by omega
  | h + 1, hh => by
    unfold height; split
    · exact hh
    · rename_i hn
      by_cases e : k = h + 1
      · subst e; exact absurd hc hn
      · exact height_ge c v hc hk h (by omega)

theorem height_carries (c : Nat → Nat → Bool) (v : Nat) :
    ∀ h, 0 < height D c v h → carries D c (height D c v h) v D.m = true
  | 0, hh => absurd hh (Nat.lt_irrefl 0)
  | h + 1, hh => by
    unfold height at hh ⊢
    split
    · assumption
    · rename_i hn
      simp only [hn] at hh
      exact height_carries c v h hh

/-- Every descending choice of claims is made true by one witness. The
witness and the claims solve all rows, already without allowance. -/
theorem descending_solves {c : Nat → Nat → Bool} (hd : Descending D c) :
    Solves D (fun v => 3 * D.R * height D c v D.h) (fun k i => if c k i then 3 * D.R else 0) := by
  have holds : ∀ k i, 1 ≤ k → k ≤ D.h → i < D.m → c k i = true →
      Holds D (fun v => 3 * D.R * height D c v D.h) k (D.face i) := by
    intro k i h1 h2 hi hc
    have each : ∀ v, v < D.n → (D.face i v = false → height D c v D.h ≤ k - 1) ∧
        (D.face i v = true → k ≤ height D c v D.h) := by
      intro v hv; constructor
      · intro hf
        apply Classical.byContradiction; intro hgt
        have hpos : 0 < height D c v D.h := by omega
        obtain ⟨j, hj, hcj, hfj⟩ := (carries_iff D c _ v D.m).1 (height_carries D c v D.h hpos)
        have hle := height_le D c v D.h
        by_cases e : height D c v D.h = k
        · rw [e] at hcj
          have := hd.2.1 k i j h1 h2 hi hj hc hcj
          subst this; rw [hf] at hfj; exact Bool.noConfusion hfj
        · have := hd.2.2 k _ i j h1 (by omega) hle hi hj hc hcj v hv hfj
          rw [hf] at this; exact Bool.noConfusion this
      · intro hf
        exact height_ge D c v ((carries_iff D c k v D.m).2 ⟨i, hi, hc, hf⟩) h1 D.h h2
    have z1 : sum D.n (fun v => if D.face i v then 0 else
        2 ^ v * up D.R k (3 * D.R * height D c v D.h)) = 0 := by
      rw [sum_congr (g := fun _ => 0) D.n]
      · exact sum_zero _
      · intro v hv
        cases hf : D.face i v
        · have := Nat.mul_le_mul_left (3 * D.R) ((each v hv).1 hf)
          have : up D.R k (3 * D.R * height D c v D.h) = 0 := by unfold up; omega
          simp [this]
        · simp
    have z2 : sum D.n (fun v => if D.face i v then
        2 ^ v * down D.R k (3 * D.R * height D c v D.h) else 0) = 0 := by
      rw [sum_congr (g := fun _ => 0) D.n]
      · exact sum_zero _
      · intro v hv
        cases hf : D.face i v
        · simp
        · have := Nat.mul_le_mul_left (3 * D.R) ((each v hv).2 hf)
          have : down D.R k (3 * D.R * height D c v D.h) = 0 := by unfold down; omega
          simp [this]
    exact ⟨by rw [z1]; exact Nat.zero_le _, by rw [z2]; exact Nat.zero_le _⟩
  constructor
  · -- the vote: all charges are at most R and one is zero
    obtain ⟨k, i, h1, h2, hi, hc⟩ := hd.1
    have bound : ∀ (f : Nat → Nat) (n j b : Nat), j < n → (∀ l, l < n → f l ≤ b) →
        sum n f + b ≤ b * n + f j := by
      intro f n j b hj hb
      induction n with
      | zero => exact absurd hj (Nat.not_lt_zero j)
      | succ n ih =>
        have hn := hb n (by omega)
        rw [Nat.mul_add, Nat.mul_one]
        by_cases e : j = n
        · subst e
          have all : sum j f ≤ b * j := by
            have := sum_le (f := f) (g := fun _ => b) j fun l hl => hb l (by omega)
            have hc : ∀ n, sum n (fun _ => b) = b * n := by
              intro n; induction n with
              | zero => rfl
              | succ n ih => simp only [sum, ih, Nat.mul_add, Nat.mul_one]
            rw [hc] at this; exact this
          simp only [sum]; omega
        · have := ih (by omega) fun l hl => hb l (by omega)
          simp only [sum]; omega
    have inner : ∀ l, l < D.h →
        sum D.m (fun i => down D.R 1 (if c (l + 1) i then 3 * D.R else 0)) ≤ D.R * D.m := by
      intro l _
      have hc : ∀ n, sum n (fun _ => D.R) = D.R * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp only [sum, ih, Nat.mul_add, Nat.mul_one]
      rw [← hc]; apply sum_le; intro i _; unfold down; omega
    have hk : k - 1 + 1 = k := by omega
    have at_k := bound (fun i => down D.R 1 (if c k i then 3 * D.R else 0)) D.m i D.R hi
      (by intro l _; show down _ _ _ ≤ _; unfold down; omega)
    have zero : down D.R 1 (if c k i then 3 * D.R else 0) = 0 := by rw [hc]; simp [down]
    have outer := bound (fun l => sum D.m (fun i => down D.R 1 (if c (l + 1) i then 3 * D.R else 0)))
      D.h (k - 1) (D.R * D.m) (by omega) inner
    simp only [hk] at outer
    simp only [zero] at at_k
    have comm : D.R * (D.h * D.m) = D.R * D.m * D.h := by
      rw [Nat.mul_comm D.h, Nat.mul_assoc]
    unfold Vote; rw [comm]
    show sum D.h (fun l => sum D.m (fun i => down D.R 1 (if c (l + 1) i then 3 * D.R else 0))) + D.R ≤ _
    omega
  · intro k h1 h2
    by_cases hex : ∃ i, i < D.m ∧ c k i = true
    · obtain ⟨i, hi, hc⟩ := hex
      refine claims_pass D hi ?_ (holds k i h1 h2 hi hc)
      intro j hj hne
      have : c k j = false := by
        cases hcj : c k j
        · rfl
        · exact absurd (hd.2.1 k j i h1 h2 hj hi hcj hc) hne
      simp [this]
    · refine no_claims_pass D ?_
      intro j hj
      have : c k j = false := by
        cases hcj : c k j
        · rfl
        · exact absurd ⟨j, hj, hcj⟩ hex
      simp [this]

/-- Two indices with the same face are equal. -/
def Distinct : Prop :=
  ∀ i j, i < D.m → j < D.m → (∀ v, v < D.n → D.face i v = D.face j v) → i = j

/-- The sets of claims that can be made in full at the same time are
exactly the descending ones. -/
theorem solvable_iff_descending (c : Nat → Nat → Bool) (hdist : Distinct D) (he : 2 * D.e < D.R) :
    (∃ p, Solves D p fun k i => if c k i then 3 * D.R else 0) ↔ Descending D c := by
  constructor
  · intro ⟨p, hs⟩
    have true_of : ∀ k i, 1 ≤ k → k ≤ D.h → i < D.m → c k i = true → Holds D p k (D.face i) := by
      intro k i h1 h2 hi hc
      have r := hs.2 k h1 h2
      refine claim_exact D (by omega) h1 hi ?_ r.1 r.2
      show D.R ≤ if c k i then 3 * D.R else 0
      rw [hc]; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k, i, h1, h2, hi, hy⟩ := vote_claim D (by omega) hs.1
      refine ⟨k, i, h1, h2, hi, ?_⟩
      cases hc : c k i
      · simp [hc] at hy
      · rfl
    · intro k i j h1 h2 hi hj hci hcj
      apply hdist i j hi hj
      exact (holds_descending D he h1 (true_of k i h1 h2 hi hci) (true_of k j h1 h2 hj hcj)).2 rfl
    · intro k k' i j h1 hlt h2 hi hj hci hcj
      exact (holds_descending D he h1 (true_of k i h1 (by omega) hi hci)
        (true_of k' j (by omega) h2 hj hcj)).1 hlt
  · intro hd; exact ⟨_, descending_solves D hd⟩

/-! ## h levels are enough -/

/-- How many v below n satisfy P. -/
def count (P : Nat → Bool) (n : Nat) : Nat := sum n fun v => if P v then 1 else 0

theorem count_mono {P Q : Nat → Bool} (n : Nat) (h : ∀ v, v < n → P v = true → Q v = true) :
    count P n ≤ count Q n := by
  apply sum_le; intro v hv
  show (if P v then 1 else 0) ≤ if Q v then 1 else 0
  cases hp : P v
  · simp
  · rw [h v hv hp]; simp

theorem count_lt {P Q : Nat → Bool} : ∀ n u, u < n → (∀ v, v < n → P v = true → Q v = true) →
    P u = false → Q u = true → count P n + 1 ≤ count Q n
  | 0, u, hu, _, _, _ => absurd hu (Nat.not_lt_zero u)
  | n + 1, u, hu, h, hp, hq => by
    have step : (if P n then 1 else 0) ≤ if Q n then 1 else 0 := by
      cases hpn : P n
      · simp
      · rw [h n (by omega) hpn]; simp
    show count P n + (if P n then 1 else 0) + 1 ≤ count Q n + if Q n then 1 else 0
    by_cases e : u = n
    · subst e
      have := count_mono u fun v hv => h v (by omega)
      rw [hp, hq]; simp; omega
    · have := count_lt n u (by omega) (fun v hv => h v (by omega)) hp hq
      omega

/-- Level k can be read if no height lies strictly between k - 1 and k. -/
def Readable (L n : Nat) (p : Nat → Nat) (k : Nat) : Prop :=
  ∀ v, v < n → p v ≤ L * (k - 1) ∨ L * k ≤ p v

theorem unreadable_count {L n : Nat} {p : Nat → Nat} : ∀ h,
    (∀ k, 1 ≤ k → k ≤ h → ¬ Readable L n p k) →
    h ≤ count (fun v => decide (0 < p v) && decide (p v < L * h)) n
  | 0, _ => Nat.zero_le _
  | h + 1, hbad => by
    have ih := unreadable_count h fun k h1 h2 => hbad k h1 (by omega)
    have hb := hbad (h + 1) (by omega) (Nat.le_refl _)
    have : ∃ u, u < n ∧ L * h < p u ∧ p u < L * (h + 1) := by
      apply Classical.byContradiction; intro hno
      apply hb; intro v hv
      simp only [Nat.add_sub_cancel]
      by_cases h1 : p v ≤ L * h
      · exact Or.inl h1
      · by_cases h2 : L * (h + 1) ≤ p v
        · exact Or.inr h2
        · exact absurd ⟨v, hv, by omega, by omega⟩ hno
    obtain ⟨u, hu, h1, h2⟩ := this
    have := count_lt (P := fun v => decide (0 < p v) && decide (p v < L * h))
      (Q := fun v => decide (0 < p v) && decide (p v < L * (h + 1))) n u hu
      (by intro v _ hv; simp at hv ⊢; omega) (by simp; omega) (by simp; omega)
    omega

/-- A witness with at most h positive heights, one of them at the top, has
a level that can be read. The reading is nonempty and lies in the support. -/
theorem readable_level {L n h : Nat} {p : Nat → Nat} (hL : 0 < L) (hh : 1 ≤ h)
    (hsupp : count (fun v => decide (0 < p v)) n ≤ h) (htop : ∃ u, u < n ∧ p u = L * h) :
    ∃ k, 1 ≤ k ∧ k ≤ h ∧ Readable L n p k ∧ (∃ u, u < n ∧ L * k ≤ p u) ∧
      ∀ v, L * k ≤ p v → 0 < p v := by
  obtain ⟨u, hu, hp⟩ := htop
  have hpos : 0 < L * h := Nat.mul_pos hL hh
  have : ∃ k, 1 ≤ k ∧ k ≤ h ∧ Readable L n p k := by
    apply Classical.byContradiction; intro hno
    have a := unreadable_count (L := L) (n := n) (p := p) h
      fun k h1 h2 h3 => hno ⟨k, h1, h2, h3⟩
    have b := count_lt (P := fun v => decide (0 < p v) && decide (p v < L * h))
      (Q := fun v => decide (0 < p v)) n u hu (by intro v _ hv; simp at hv ⊢; omega)
      (by simp; omega) (by simp; omega)
    omega
  obtain ⟨k, h1, h2, h3⟩ := this
  refine ⟨k, h1, h2, h3, ⟨u, hu, ?_⟩, ?_⟩
  · rw [hp]; exact Nat.mul_le_mul_left _ h2
  · intro v hv
    have := Nat.mul_pos hL h1
    omega

/-- The faces form a complex: every nonempty part of a face is a face. -/
def Closed : Prop :=
  ∀ i, i < D.m → ∀ G : Nat → Bool, (∃ v, v < D.n ∧ G v = true) →
    (∀ v, v < D.n → G v = true → D.face i v = true) → ∃ j, j < D.m ∧ ∀ v, v < D.n → D.face j v = G v

/-- Let the positive heights of p form a face with at most h vertices, and
let one of them be at the top. Then some claim is true of p. This is why
h levels are enough for a complex of dimension h - 1. -/
theorem point_has_claim (hcl : Closed D) (hR : 0 < D.R) (hh : 1 ≤ D.h) {p : Nat → Nat} {i : Nat}
    (hi : i < D.m) (hface : ∀ v, v < D.n → (0 < p v ↔ D.face i v = true))
    (hsize : count (D.face i) D.n ≤ D.h) (htop : ∃ u, u < D.n ∧ p u = 3 * D.R * D.h) :
    ∃ k j, 1 ≤ k ∧ k ≤ D.h ∧ j < D.m ∧ Holds D p k (D.face j) := by
  have hL : 0 < 3 * D.R := by omega
  have hsupp : count (fun v => decide (0 < p v)) D.n ≤ D.h :=
    Nat.le_trans (count_mono D.n fun v hv h => (hface v hv).1 (of_decide_eq_true h)) hsize
  obtain ⟨k, h1, h2, hread, ⟨u, hu, hpu⟩, hpos⟩ := readable_level hL hh hsupp htop
  obtain ⟨j, hj, hjv⟩ := hcl i hi (fun v => decide (3 * D.R * k ≤ p v)) ⟨u, hu, decide_eq_true hpu⟩
    fun v hv h => (hface v hv).1 (hpos v (of_decide_eq_true h))
  refine ⟨k, j, h1, h2, hj, ?_⟩
  have strong : Holds { D with e := 0 } p k (D.face j) := by
    refine (holds_zero { D with e := 0 } hR rfl).2 ?_
    intro v hv
    have e := hjv v hv
    constructor
    · intro hf; rw [hf] at e
      cases hread v hv with
      | inl h => exact h
      | inr h => exact absurd h (of_decide_eq_false e.symm)
    · intro hf; rw [hf] at e; exact of_decide_eq_true e.symm
  exact ⟨Nat.le_trans strong.1 (Nat.zero_le _), Nat.le_trans strong.2 (Nat.zero_le _)⟩

/-- Two positive heights and a single level: nothing can be read. So the
number of levels cannot be lowered in this argument. -/
theorem fewer_levels_fail : ∃ p : Nat → Nat,
    count (fun v => decide (0 < p v)) 2 ≤ 2 ∧ (∃ u, u < 2 ∧ p u = 3 * 1) ∧
    ∀ k, 1 ≤ k → k ≤ 1 → ¬ Readable 3 2 p k := by
  refine ⟨fun v => if v = 0 then 3 else 1, by decide, ⟨0, by decide, rfl⟩, ?_⟩
  intro k h1 h2 hr
  have : k = 1 := by omega
  subst this
  have := hr 1 (by decide)
  simp at this

/-! ## Correcting a height -/

/-- The correction inside one level, r below 3 R is the height above the
level. Near the lower level it moves down by x, near the upper level up. -/
def settle (R x r : Nat) : Nat :=
  if r < R + x then r - x
  else if 2 * R ≤ r + x then min (3 * R) (r + x)
  else R + (r - (R + x)) * R / (R - 2 * x)

theorem settle_between {R x r : Nat} (h1 : R + x ≤ r) (h2 : r + x < 2 * R) :
    R ≤ settle R x r ∧ settle R x r ≤ 2 * R := by
  have n1 : ¬ r < R + x := by omega
  have n2 : ¬ 2 * R ≤ r + x := by omega
  simp only [settle, n1, n2, if_false]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have : (r - (R + x)) * R / (R - 2 * x) ≤ R := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right R (by omega)
  omega

theorem settle_le {R x r : Nat} (hx : 4 * x ≤ R) (hr : r ≤ 3 * R) :
    settle R x r ≤ 3 * R := by
  by_cases h1 : r < R + x
  · simp only [settle, h1, if_true]; omega
  · by_cases h2 : 2 * R ≤ r + x
    · simp only [settle, h1, h2, if_false, if_true]; omega
    · have := settle_between (by omega : R + x ≤ r) (by omega : r + x < 2 * R); omega

/-- The charge on k+ at the corrected height is at most the charge at a
height lower by x. Here j + 1 is the level above the height. -/
theorem settle_up {R x r j k : Nat} (hx : 4 * x ≤ R) (hR : 0 < R) (hr : r ≤ 3 * R) :
    up R k (3 * R * j + settle R x r) ≤ up R k (3 * R * j + r - x) := by
  have hs := settle_le hx hr
  by_cases c : k - 1 < j
  · -- both heights are above the rise
    have := Nat.mul_le_mul_left (3 * R) (show k - 1 + 1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    unfold up; omega
  · by_cases c2 : k - 1 = j
    · subst c2
      by_cases h1 : r < R + x
      · simp only [settle, h1, if_true]; unfold up; omega
      · unfold up; omega
    · have := Nat.mul_le_mul_left (3 * R) (show j + 1 ≤ k - 1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      unfold up; omega

/-- The charge on k- at the corrected height is at most the charge at a
height larger by x. -/
theorem settle_down {R x r j k : Nat} (hx : 4 * x ≤ R) (hR : 0 < R) (hr : r ≤ 3 * R) :
    down R k (3 * R * j + settle R x r) ≤ down R k (3 * R * j + r + x) := by
  have hs := settle_le hx hr
  by_cases c : k ≤ j
  · have := Nat.mul_le_mul_left (3 * R) c
    unfold down; omega
  · by_cases c2 : k = j + 1
    · subst c2
      have e : 3 * R * (j + 1) = 3 * R * j + 3 * R := by rw [Nat.mul_add, Nat.mul_one]
      by_cases h1 : 2 * R ≤ r + x
      · have h0 : ¬ r < R + x := by omega
        simp only [settle, h0, h1, if_false, if_true]; unfold down; omega
      · unfold down; omega
    · have := Nat.mul_le_mul_left (3 * R) (show j + 1 + 1 ≤ k by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one] at this
      unfold down; omega

/-! ## The count -/

/-- Two meters for order, one for the vote and two for each level. -/
def meters (levels : Nat) : Nat := 2 + (2 * levels + 1)

theorem meters_linear (n : Nat) : meters (n + 1) = 2 * n + 5 := by unfold meters; omega

/-- From dimension two on this is less than the earlier count. -/
theorem fewer_meters {n : Nat} (hn : 2 ≤ n) : meters (n + 1) < 2 * (n + 1) * (n - 1) + 5 := by
  rw [meters_linear]
  have h : 2 * (n + 1) * 1 ≤ 2 * (n + 1) * (n - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## Example: the boundary of a triangle -/

/-- Three vertices 0, 1, 2. The faces are 0, 1, 2, 01, 12 and 02. -/
def triangle : Design where
  n := 3
  m := 6
  h := 2
  face := fun i v => match i with
    | 0 => v == 0
    | 1 => v == 1
    | 2 => v == 2
    | 3 => v == 0 || v == 1
    | 4 => v == 1 || v == 2
    | _ => v == 0 || v == 2
  R := 4
  e := 1

/-- Claim the edge 01 at level one and the vertex 1 at level two. -/
def pick : Nat → Nat → Bool := fun k i => (k == 1 && i == 3) || (k == 2 && i == 1)

theorem pick_cases {k i : Nat} (h : pick k i = true) : (k = 1 ∧ i = 3) ∨ (k = 2 ∧ i = 1) := by
  simpa [pick] using h

theorem pick_descending : Descending triangle pick := by
  refine ⟨⟨1, 3, by decide, by decide, by decide, rfl⟩, ?_, ?_⟩
  · intro k i j _ _ _ _ a b
    have := pick_cases a; have := pick_cases b; omega
  · intro k k' i j _ hlt _ _ _ a b
    have ha := pick_cases a; have hb := pick_cases b
    have e1 : i = 3 := by omega
    have e2 : j = 1 := by omega
    subst e1; subst e2
    decide

/-- The rows of the triangle have a solution with these two claims. -/
theorem triangle_solution : ∃ p, Solves triangle p fun k i => if pick k i then 3 * triangle.R else 0 :=
  ⟨_, descending_solves triangle pick_descending⟩

theorem triangle_distinct : Distinct triangle := by
  have : ∀ i, i < 6 → ∀ j, j < 6 → (∀ v, v < 3 → triangle.face i v = triangle.face j v) → i = j := by decide
  intro i j hi hj
  exact this i hi j hj

theorem triangle_closed : Closed triangle := by
  have key : ∀ a b c : Bool, (a || b || c) = true → (a && b && c) = false →
      ∃ j, j < 6 ∧ triangle.face j 0 = a ∧ triangle.face j 1 = b ∧ triangle.face j 2 = c := by
    intro a b c
    cases a <;> cases b <;> cases c <;> intro h1 h2
    · exact absurd h1 (by decide)
    · exact ⟨2, by decide, rfl, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl, rfl⟩
    · exact ⟨4, by decide, rfl, rfl, rfl⟩
    · exact ⟨0, by decide, rfl, rfl, rfl⟩
    · exact ⟨5, by decide, rfl, rfl, rfl⟩
    · exact ⟨3, by decide, rfl, rfl, rfl⟩
    · exact absurd h2 (by decide)
  have proper : ∀ i, i < 6 →
      (triangle.face i 0 && triangle.face i 1 && triangle.face i 2) = false := by decide
  intro i hi G ⟨v, hv, hG⟩ hsub
  have three : ∀ w, w < 3 → w = 0 ∨ w = 1 ∨ w = 2 := by omega
  have h1 : (G 0 || G 1 || G 2) = true := by
    rcases three v hv with h | h | h <;> subst h <;> simp [hG]
  have h2 : (G 0 && G 1 && G 2) = false := by
    have hp := proper i hi
    have s0 := hsub 0 (by decide); have s1 := hsub 1 (by decide); have s2 := hsub 2 (by decide)
    cases h0 : G 0 <;> cases h1 : G 1 <;> cases h2 : G 2 <;> simp
    rw [s0 h0, s1 h1, s2 h2] at hp; exact absurd hp (by decide)
  obtain ⟨j, hj, e0, e1, e2⟩ := key _ _ _ h1 h2
  refine ⟨j, hj, ?_⟩
  intro w hw
  rcases three w hw with h | h | h <;> subst h <;> assumption

/-- The same picture for a point of the triangle: height 2 levels at
vertex 0 and half a level at vertex 1. Level two can be read. -/
theorem triangle_point : ∃ k j, 1 ≤ k ∧ k ≤ 2 ∧ j < 6 ∧
    Holds triangle (fun v => if v = 0 then 24 else if v = 1 then 6 else 0) k (triangle.face j) := by
  refine point_has_claim triangle triangle_closed (by decide) (by decide) (i := 3) (by decide) ?_
    (by decide) ⟨0, by decide, rfl⟩
  have : ∀ v, v < 3 → (0 < (if v = 0 then 24 else if v = 1 then 6 else 0) ↔ triangle.face 3 v = true) := by
    decide
  exact this

end MeterCount

#print axioms MeterCount.claim_exact
#print axioms MeterCount.claims_pass
#print axioms MeterCount.holds_zero
#print axioms MeterCount.some_claim_holds
#print axioms MeterCount.holds_descending
#print axioms MeterCount.descending_solves
#print axioms MeterCount.solvable_iff_descending
#print axioms MeterCount.readable_level
#print axioms MeterCount.point_has_claim
#print axioms MeterCount.fewer_levels_fail
#print axioms MeterCount.settle_up
#print axioms MeterCount.settle_down
#print axioms MeterCount.fewer_meters
#print axioms MeterCount.triangle_solution
#print axioms MeterCount.triangle_distinct
#print axioms MeterCount.triangle_closed
#print axioms MeterCount.triangle_point
