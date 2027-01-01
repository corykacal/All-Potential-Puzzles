import Init

/-!
Adjacent-rank transfer for the small-cube tower bound. Rows carry arbitrary
natural weights, so the estimate applies directly to path counts. Columns
are a list of positions. The rectangle-free hypothesis is that every pair
of rows shares at most one occupied position. Put a full row first if one
exists and take the row count no greater than the column count.

This file proves the local squared-norm estimate and exponential margin,
and numerical bounds for endpoint pairs and length-three blocks. The
identification of rank graphs, their orientation, the combinatorial
bounds on short paths and global equality analysis are separate arguments.
-/

namespace TowerNorm

variable {I J : Type}

def sum (xs : List I) (f : I → Nat) : Nat :=
  match xs with
  | [] => 0
  | i :: ys => f i + sum ys f

private theorem plus (xs : List I) (f g : I → Nat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [sum, ih]; omega

private theorem scale (xs : List I) (k : Nat) (f : I → Nat) :
    sum xs (fun i => k * f i) = k * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons i xs ih => simp only [sum, ih, Nat.mul_add]

private theorem twice (x y : Nat) : 2*x*y ≤ x*x + y*y := by
  have aux (a b : Nat) (hab : a ≤ b) : 2*a*b ≤ a*a + b*b := by
    have h := Nat.mul_le_mul_right (b-a) hab
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm b a] at h
    have h1 := Nat.mul_le_mul_left a hab
    have h2 := Nat.mul_le_mul_right b hab
    rw [Nat.mul_assoc]
    omega
  rcases Nat.le_total x y with h | h
  · exact aux x y h
  · rw [Nat.mul_right_comm, Nat.add_comm]
    exact aux y x h

structure Row (J : Type) where
  mark : J → Bool
  x : Nat

def mass (rs : List (Row J)) := sum rs Row.x
def energy (rs : List (Row J)) := sum rs (fun r => r.x * r.x)

private theorem mass_cons (r : Row J) (rs : List (Row J)) :
    mass (r :: rs) = r.x + mass rs := rfl

private theorem energy_cons (r : Row J) (rs : List (Row J)) :
    energy (r :: rs) = r.x*r.x + energy rs := rfl

theorem weighted (a b x : Nat) (rs : List (Row J)) :
    2*a*b*x*mass rs ≤ rs.length*(a*x*(a*x)) + b*b*energy rs := by
  induction rs with
  | nil => simp [energy, mass, sum]
  | cons r rs ih =>
    have h : 2*a*b*x*r.x ≤ a*x*(a*x) + b*b*(r.x*r.x) := by
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using twice (a*x) (b*r.x)
    rw [mass_cons, energy_cons, List.length_cons, Nat.succ_mul rs.length, Nat.mul_add, Nat.mul_add]
    omega

private theorem expand (x y : Nat) :
    (x+y)*(x+y) = x*x + 2*x*y + y*y := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm y x, Nat.mul_assoc]
  omega

theorem cauchy (rs : List (Row J)) : mass rs * mass rs ≤ rs.length * energy rs := by
  induction rs with
  | nil => simp [mass, sum]
  | cons r rs ih =>
    have h := weighted 1 1 r.x rs
    simp only [Nat.mul_one, Nat.one_mul] at h
    rw [mass_cons, energy_cons, List.length_cons, expand, Nat.succ_mul rs.length, Nat.mul_add rs.length]
    omega

def degree (cs : List J) (r : Row J) := sum cs (fun j => if r.mark j then 1 else 0)
def common (cs : List J) (r u : Row J) :=
  sum cs (fun j => if r.mark j && u.mark j then 1 else 0)

def Free (cs : List J) (rs : List (Row J)) :=
  rs.Pairwise (fun r u => common cs r u ≤ 1)

def entry (r : Row J) (j : J) := if r.mark j then r.x else 0
def output (rs : List (Row J)) (j : J) := sum rs (fun r => entry r j)
def bill (cs : List J) (rs : List (Row J)) := sum cs (fun j => output rs j * output rs j)

theorem diagonal (cs : List J) (r : Row J) : degree cs r ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons j cs ih =>
    change (if r.mark j then 1 else 0) + degree cs r ≤ cs.length + 1
    split <;> omega

theorem full_common (cs : List J) (r u : Row J) (full : degree cs r = cs.length) :
    common cs r u = degree cs u := by
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    have bound := diagonal cs r
    change (if r.mark j then 1 else 0) + degree cs r = cs.length + 1 at full
    have hj : r.mark j = true := by by_cases h : r.mark j = true <;> simp [h] at full ⊢ <;> omega
    simp [hj] at full
    change (if r.mark j && u.mark j then 1 else 0) + common cs r u =
      (if u.mark j then 1 else 0) + degree cs u
    simp only [hj, Bool.true_and, ih (by omega)]

private theorem inner (cs : List J) (r u : Row J) :
    sum cs (fun j => entry r j * entry u j) = common cs r u * (r.x*u.x) := by
  induction cs with
  | nil => simp [common, sum]
  | cons j cs ih =>
    unfold common at *
    simp only [sum, ih, Nat.add_mul]
    cases h : r.mark j <;> cases h' : u.mark j <;> simp [entry, h, h']

private theorem zero_sum (cs : List J) : sum cs (fun _ => 0) = 0 := by
  induction cs <;> simp_all [sum]

theorem cross_bound (cs : List J) (r : Row J) (rs : List (Row J))
    (ok : ∀ u ∈ rs, common cs r u ≤ 1) :
    sum cs (fun j => entry r j * output rs j) ≤ r.x * mass rs := by
  induction rs with
  | nil =>
    have h := zero_sum cs
    simp [mass, output, sum, h]
  | cons u rs ih =>
    have first := Nat.mul_le_mul_right (r.x * u.x) (ok u (by simp))
    rw [Nat.one_mul] at first
    have tail := ih (fun k hk => ok k (by simp [hk]))
    change sum cs (fun j => entry r j * (entry u j + output rs j)) ≤ _
    simp only [Nat.mul_add, plus, inner, mass_cons]
    exact Nat.add_le_add first tail

theorem extend (cs : List J) (r : Row J) (rs : List (Row J))
    (ok : ∀ u ∈ rs, common cs r u ≤ 1) :
    bill cs (r :: rs) ≤ degree cs r * (r.x*r.x) + 2*(r.x*mass rs) + bill cs rs := by
  have h := cross_bound cs r rs ok
  have identity : common cs r r = degree cs r := by simp [common, degree]
  change sum cs (fun j => (entry r j + output rs j)*(entry r j + output rs j)) ≤ _
  simp only [expand, Nat.mul_assoc 2, plus, scale, inner, identity]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 2 h)) (Nat.le_refl _)

theorem gram_bound (cs : List J) (rs : List (Row J)) (k : Nat)
    (free : Free cs rs) (cap : ∀ r ∈ rs, degree cs r ≤ k+1) :
    bill cs rs ≤ k * energy rs + mass rs * mass rs := by
  induction rs with
  | nil =>
    have h := zero_sum cs
    simp [bill, output, sum, h]
  | cons r rs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp free
    have tail := ih rest (fun u hu => cap u (by simp [hu]))
    have hd := Nat.mul_le_mul_right (r.x*r.x) (cap r (by simp))
    rw [Nat.succ_mul] at hd
    have head := extend cs r rs first
    rw [energy_cons, mass_cons, expand, Nat.mul_add k, Nat.mul_assoc 2]
    omega

/-- Six times the local squared-norm multiplier, where s = m+n. -/
def limit (s : Nat) := if s = 4 then 16 else 6*s - 9

theorem no_full (cs : List J) (rs : List (Row J)) (cols : 2 ≤ cs.length)
    (free : Free cs rs) (none : ∀ u ∈ rs, degree cs u < cs.length) :
    6 * bill cs rs ≤ limit (rs.length + cs.length) * energy rs := by
  have h := gram_bound cs rs (cs.length - 2) free (fun u hu => by have := none u hu; omega)
  have bound : bill cs rs ≤ (cs.length - 2 + rs.length) * energy rs := by
    rw [Nat.add_mul]
    exact Nat.le_trans h (Nat.add_le_add (Nat.le_refl _) (cauchy rs))
  refine Nat.le_trans (Nat.mul_le_mul_left 6 bound) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold limit; split <;> omega)

theorem full_bound (cs : List J) (r : Row J) (rs : List (Row J))
    (free : Free cs (r :: rs)) (full : degree cs r = cs.length) :
    bill cs (r :: rs) ≤ cs.length * (r.x*r.x) + 2*(r.x*mass rs) +
      rs.length * energy rs := by
  obtain ⟨ok, rest⟩ := List.pairwise_cons.mp free
  have h := gram_bound cs rs 0 rest (by
    intro u hu
    rw [← full_common cs r u full]
    exact ok u hu)
  rw [Nat.zero_mul, Nat.zero_add] at h
  have step := extend cs r rs ok
  rw [full] at step
  exact Nat.le_trans step (Nat.add_le_add (Nat.le_refl _) (Nat.le_trans h (cauchy rs)))

theorem full_large (cs : List J) (r : Row J) (rs : List (Row J))
    (rows : 1 ≤ rs.length) (cols : 3 ≤ cs.length)
    (free : Free cs (r :: rs)) (full : degree cs r = cs.length) :
    6 * bill cs (r :: rs) ≤ limit ((r :: rs).length + cs.length) * energy (r :: rs) := by
  have h := full_bound cs r rs free full
  have w := weighted 1 2 r.x rs
  simp only [Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at w
  have h1 := Nat.mul_le_mul_right (r.x*r.x) rows
  have h2 := Nat.mul_le_mul_right (energy rs) cols
  have coeff : limit ((r :: rs).length + cs.length) + 9 =
      6*(rs.length + cs.length) + 6 := by
    unfold limit
    rw [List.length_cons]
    split <;> omega
  have f := congrArg (fun n => n * (r.x*r.x + energy rs)) coeff
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at f
  rw [energy_cons, Nat.mul_add]
  simp only [Nat.mul_assoc] at h h1 h2
  omega

theorem full_small (cs : List J) (r : Row J) (rs : List (Row J))
    (rows : rs.length = 1) (cols : cs.length = 2)
    (free : Free cs (r :: rs)) (full : degree cs r = cs.length) :
    6 * bill cs (r :: rs) ≤ limit ((r :: rs).length + cs.length) * energy (r :: rs) := by
  have h := full_bound cs r rs free full
  have w := weighted 2 3 r.x rs
  rw [rows, cols] at h
  rw [rows] at w
  have hw : 12 * (r.x * mass rs) ≤ 4 * (r.x*r.x) + 9 * energy rs := by
    change (2*2*3)*(r.x*mass rs) ≤ (2*2)*(r.x*r.x) + (3*3)*energy rs
    simpa only [Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using w
  rw [energy_cons, List.length_cons, rows, cols]
  change 6 * bill cs (r :: rs) ≤ 16 * _
  omega

theorem norm_bound (cs : List J) (r : Row J) (rs : List (Row J))
    (rows : 2 ≤ (r :: rs).length) (orient : (r :: rs).length ≤ cs.length)
    (free : Free cs (r :: rs))
    (ordered : degree cs r = cs.length ∨ ∀ u ∈ r :: rs, degree cs u < cs.length) :
    6 * bill cs (r :: rs) ≤ limit ((r :: rs).length + cs.length) * energy (r :: rs) := by
  rcases ordered with full | none
  · simp only [List.length_cons] at rows orient
    by_cases large : 3 ≤ cs.length
    · exact full_large cs r rs (by omega) large free full
    · exact full_small cs r rs (by omega) (by omega) free full
  · exact no_full cs _ (Nat.le_trans rows orient) free none

/-- 27/20 is a strict rational lower bound on the fifth root of 9/2. -/
theorem fifth_root : 2 * 27^5 < 9 * 20^5 := by decide

private theorem grow (s : Nat) (hs : 5 ≤ s) :
    limit (s+1) * 20 ≤ limit s * 27 := by
  unfold limit
  split <;> split <;> omega

/-- After clearing denominators this reads
limit s / 6 < (199/200)^2 * 2 * (27/20)^(s-3). -/
theorem margin (s : Nat) (hs : 4 ≤ s) :
    limit s * 200^2 * 20^(s-3) < (6*199^2*2) * 27^(s-3) := by
  by_cases small : s = 4
  · subst s
    decide
  obtain ⟨k, hk⟩ : ∃ k, s = 5+k := ⟨s-5, by omega⟩
  subst s
  clear hs small
  induction k with
  | zero => decide
  | succ k ih =>
    have g := grow (5+k) (by omega)
    have step := Nat.mul_le_mul_right (200^2 * 20^(5+k-3)) g
    have strict := Nat.mul_lt_mul_of_pos_right ih (show 0 < 27 by decide)
    rw [show 5+(k+1)-3 = (5+k-3)+1 by omega, Nat.pow_succ 20, Nat.pow_succ 27]
    rw [← Nat.mul_assoc (6*199^2*2)]
    apply Nat.lt_of_le_of_lt _ strict
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using step

/-- Applied to the vector of actual integer path counts. -/
theorem transfer (cs : List J) (r : Row J) (rs : List (Row J))
    (rows : 2 ≤ (r :: rs).length) (orient : (r :: rs).length ≤ cs.length)
    (free : Free cs (r :: rs))
    (ordered : degree cs r = cs.length ∨ ∀ u ∈ r :: rs, degree cs u < cs.length) :
    let p := (r :: rs).length + cs.length - 3
    bill cs (r :: rs) * 200^2 * 20^p ≤
      199^2 * 2 * 27^p * energy (r :: rs) := by
  dsimp only
  have hn := norm_bound cs r rs rows orient free ordered
  have hm := margin ((r :: rs).length + cs.length) (by omega)
  have h := Nat.mul_le_mul_right (200^2 * 20^((r :: rs).length + cs.length - 3)) hn
  have hs := Nat.mul_le_mul_right (energy (r :: rs)) (Nat.le_of_lt hm)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 by decide)
  rw [Nat.mul_right_comm _ (energy _), ← Nat.mul_assoc _ (200^2)] at h
  simp only [Nat.mul_assoc] at h hs ⊢
  exact Nat.le_trans h hs

private theorem raise_ratio {c d k : Nat} (h : c * 20^k < d * 27^k) (n : Nat) :
    c * 20^(k+n) < d * 27^(k+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.pow_succ 20, Nat.pow_succ 27, ← Nat.mul_assoc, ← Nat.mul_assoc d]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide))
      (Nat.mul_le_mul_left _ (by decide))

private theorem endpoint_base (v : Nat) (hv : 2 ≤ v) :
    v * 200^4 * 20^(v+1) < 199^4 * 27^(v+1) := by
  by_cases small : v = 2
  · subst v
    decide
  obtain ⟨k, hk⟩ : ∃ k, v = 3+k := ⟨v-3, by omega⟩
  subst v
  clear hv small
  induction k with
  | zero => decide
  | succ k ih =>
    have g : (3+k+1)*20 ≤ (3+k)*27 := by omega
    have step := Nat.mul_le_mul_right (200^4 * 20^(3+k+1)) g
    have strict := Nat.mul_lt_mul_of_pos_right ih (show 0 < 27 by decide)
    rw [Nat.pow_succ 20 (3+k.succ), Nat.pow_succ 27 (3+k.succ), ← Nat.mul_assoc (199^4)]
    apply Nat.lt_of_le_of_lt _ strict
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using step

/-- The two-step bound has squared norm at most 4v when each entry
is at most two. Its squared allowance is 4 B^(2u+v-5). -/
theorem endpoint_margin (u v : Nat) (hu : 3 ≤ u) (hv : 2 ≤ v) :
    v * 200^4 * 20^(2*u+v-5) < 199^4 * 27^(2*u+v-5) := by
  rw [show 2*u+v-5 = v+1+(2*u-6) by omega]
  exact raise_ratio (endpoint_base v hv) _

theorem endpoints (u : Nat) (xs : List Nat) (hu : 3 ≤ u) (hv : 2 ≤ xs.length)
    (two : ∀ x ∈ xs, x ≤ 2) :
    sum xs (fun x => x*x) * 200^4 * 20^(2*u+xs.length-5) <
      4 * 199^4 * 27^(2*u+xs.length-5) := by
  have aux (ys : List Nat) (bound : ∀ x ∈ ys, x ≤ 2) :
      sum ys (fun x => x*x) ≤ 4*ys.length := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      have h := bound y (by simp)
      have p := Nat.mul_le_mul h h
      have q := ih (fun x hx => bound x (by simp [hx]))
      rw [sum, List.length_cons]
      omega
  have h := Nat.mul_le_mul_right (20^(2*u+xs.length-5))
    (Nat.mul_le_mul_right (200^4) (aux xs two))
  refine Nat.lt_of_le_of_lt h ?_
  simpa only [Nat.mul_assoc] using
    Nat.mul_lt_mul_of_pos_left (endpoint_margin u xs.length hu hv) (show 0 < 4 by decide)

private theorem three_large (s : Nat) (hs : 7 ≤ s) :
    s^2 * 200^6 * 20^(2*s-7) < 8*199^6 * 27^(2*s-7) := by
  obtain ⟨k, hk⟩ : ∃ k, s = 7+k := ⟨s-7, by omega⟩
  subst s
  clear hs
  induction k with
  | zero => decide
  | succ k ih =>
    have g : (7+k+1)*20 ≤ (7+k)*27 := by omega
    have gg : (7+k+1)^2 * 20^2 ≤ (7+k)^2 * 27^2 := by
      simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using Nat.mul_le_mul g g
    have step := Nat.mul_le_mul_right (200^6 * 20^(2*(7+k)-7)) gg
    have strict := Nat.mul_lt_mul_of_pos_right ih (show 0 < 27^2 by decide)
    rw [show 2*(7+k.succ)-7 = (2*(7+k)-7)+2 by omega, Nat.pow_add 20, Nat.pow_add 27,
      ← Nat.mul_assoc (8*199^6)]
    apply Nat.lt_of_le_of_lt _ strict
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using step

/-- For a length-three block, s is the sum of the two internal widths.
The combinatorial argument supplies the hypotheses on the count w, with
the exceptional equality case s = w = 6 treated separately. -/
theorem three_margin (s w : Nat) (hs : 4 ≤ s) (bound : w ≤ s)
    (small : s ≤ 6 → w < s) :
    w^2 * 200^6 * 20^(2*s-7) < 8*199^6 * 27^(2*s-7) := by
  have mono (z : Nat) (h : w ≤ z) :
      w^2 * 200^6 * 20^(2*s-7) ≤ z^2 * 200^6 * 20^(2*s-7) := by
    have h2 : w^2 ≤ z^2 := by simpa [Nat.pow_succ] using Nat.mul_le_mul h h
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  by_cases big : 7 ≤ s
  · exact Nat.lt_of_le_of_lt (mono s bound) (three_large s big)
  have h := small (by omega)
  have cases : s = 4 ∨ s = 5 ∨ s = 6 := by omega
  rcases cases with rfl | rfl | rfl
  · exact Nat.lt_of_le_of_lt (mono 3 (by omega)) (by decide)
  · exact Nat.lt_of_le_of_lt (mono 4 (by omega)) (by decide)
  · exact Nat.lt_of_le_of_lt (mono 5 (by omega)) (by decide)

end TowerNorm
