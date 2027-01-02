-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A
namespace WeighPour
open Motion Scale

/-! ### Two jugs with whole numbers: the exact puzzle -/

/-- The moves of two jugs, written out for whole numbers. -/
theorem move_iff {p q x y : Int} {t : Int × Int} : (jugs p q).move (x, y) t ↔ t ≠ (x, y) ∧
    (t = (p, y) ∨ t = (x, q) ∨ t = (0, y) ∨ t = (x, 0) ∨
      (x + y ≤ q ∧ t = (0, x + y)) ∨ (q < x + y ∧ t = (x + y - q, q)) ∨
      (x + y ≤ p ∧ t = (x + y, 0)) ∨ (p < x + y ∧ t = (p, x + y - p))) := by
  show (t ≠ (x, y) ∧ ∃ a, act p q a (x, y) = t) ↔ _
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro ⟨a, e⟩
    cases a with
    | fillLeft => exact .inl e.symm
    | fillRight => exact .inr (.inl e.symm)
    | emptyLeft => exact .inr (.inr (.inl e.symm))
    | emptyRight => exact .inr (.inr (.inr (.inl e.symm)))
    | pourRight =>
      refine .inr (.inr (.inr (.inr ?_)))
      rcases pourRight_cases p q (x, y) with ⟨c, h⟩ | ⟨c, h⟩
      · exact .inl ⟨c, e.symm.trans h⟩
      · exact .inr (.inl ⟨Int.not_le.1 c, e.symm.trans h⟩)
    | pourLeft =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      rcases pourLeft_cases p q (x, y) with ⟨c, h⟩ | ⟨c, h⟩
      · exact .inl ⟨c, e.symm.trans h⟩
      · exact .inr ⟨Int.not_le.1 c, e.symm.trans h⟩
  · rintro (h | h | h | h | ⟨c, h⟩ | ⟨c, h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · exact ⟨.fillLeft, h.symm⟩
    · exact ⟨.fillRight, h.symm⟩
    · exact ⟨.emptyLeft, h.symm⟩
    · exact ⟨.emptyRight, h.symm⟩
    · exact ⟨.pourRight, (if_pos c).trans h.symm⟩
    · exact ⟨.pourRight, (if_neg (Int.not_le.2 c)).trans h.symm⟩
    · exact ⟨.pourLeft, (if_pos c).trans h.symm⟩
    · exact ⟨.pourLeft, (if_neg (Int.not_le.2 c)).trans h.symm⟩

/-- The total after `k` rounds. Each round adds `p`, and what goes beyond `p + q` starts again at
zero. -/
def total (p q k : Nat) : Nat := k * p % (p + q)

/-- The contents with a given total when the left jug has as much as it can. -/
def leftFirst (p T : Nat) : Int × Int := (min p T, T - min p T)

/-- The contents with a given total when the right jug has as much as it can. -/
def rightFirst (q T : Nat) : Int × Int := (T - min q T, min q T)

/-- The places of the ring. -/
def place (p q i : Nat) : Int × Int :=
  if i % 2 = 1 then leftFirst p (total p q ((i + 1) / 2))
  else rightFirst q (total p q ((i + 1) / 2))

theorem place_odd (p q k : Nat) : place p q (2 * k + 1) = leftFirst p (total p q (k + 1)) := by
  unfold place
  rw [if_pos (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega]

theorem place_even (p q k : Nat) : place p q (2 * k) = rightFirst q (total p q k) := by
  unfold place
  rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

section ring
variable {p q : Nat}

theorem total_lt (hp : 0 < p) (k : Nat) : total p q k < p + q := Nat.mod_lt _ (by omega)

/-- One more round fills the left jug or empties the right one. -/
theorem total_succ (hp : 0 < p) (k : Nat) :
    (total p q k < q ∧ total p q (k + 1) = total p q k + p) ∨
      (q ≤ total p q k ∧ total p q (k + 1) + q = total p q k) := by
  have lt := total_lt (q := q) hp k
  have e : total p q (k + 1) = (total p q k + p) % (p + q) := by
    unfold total
    rw [Nat.add_one_mul, Nat.mod_add_mod]
  by_cases c : total p q k < q
  · exact .inl ⟨c, by rw [e, Nat.mod_eq_of_lt (by omega)]⟩
  · refine .inr ⟨by omega, ?_⟩
    rw [e, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem total_zero : total p q 0 = 0 := by simp [total]

theorem total_all : total p q (p + q) = 0 := by simp [total]

theorem total_inj (co : Nat.gcd p q = 1) {i j : Nat} (lt : i < j) (hj : j < p + q) :
    total p q i ≠ total p q j := by
  intro e
  have d : p + q ∣ (j - i) * p := by
    refine ⟨j * p / (p + q) - i * p / (p + q), ?_⟩
    have a := Nat.div_add_mod (i * p) (p + q)
    have b := Nat.div_add_mod (j * p) (p + q)
    have e : i * p % (p + q) = j * p % (p + q) := e
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
    omega
  have d' : p + q ∣ (j - i) * q := by
    have : (j - i) * q = (j - i) * (p + q) - (j - i) * p := by
      rw [Nat.mul_add]
      omega
    rw [this]
    exact Nat.dvd_sub (Nat.mul_le_mul_left _ (by omega)) (Nat.dvd_mul_left _ _) d
  have g := Nat.dvd_gcd d d'
  rw [Nat.gcd_mul_left, co, Nat.mul_one] at g
  have := Nat.le_of_dvd (by omega) g
  omega

theorem total_onto (hp : 0 < p) (co : Nat.gcd p q = 1) {T : Nat} (h : T < p + q) :
    ∃ k, k < p + q ∧ total p q k = T := by
  apply Classical.byContradiction
  intro no
  have len : ((List.range (p + q)).erase T).length = p + q - 1 := by
    rw [List.length_erase_of_mem (List.mem_range.2 h), List.length_range]
  obtain ⟨i, j, lt, le, e⟩ := two_share ((List.range (p + q)).erase T) (total p q) (by
    intro i hi
    rw [len] at hi
    exact (List.mem_erase_of_ne fun e => no ⟨i, by omega, e⟩).2 (List.mem_range.2 (total_lt hp i)))
  rw [len] at le
  exact total_inj co lt (by omega) e

/-- The four contents in which both jugs are full or empty. -/
def Corner (p q : Nat) (t : Int × Int) : Prop :=
  t = (0, 0) ∨ t = ((p : Int), 0) ∨ t = (0, (q : Int)) ∨ t = ((p : Int), (q : Int))

theorem left_cases (p T : Nat) : (T ≤ p ∧ leftFirst p T = ((T : Int), 0)) ∨
    (p < T ∧ leftFirst p T = ((p : Int), (T : Int) - p)) := by
  unfold leftFirst
  by_cases c : T ≤ p
  · exact .inl ⟨c, by rw [Nat.min_eq_right c, Int.min_eq_right (by omega), Int.sub_self]⟩
  · exact .inr ⟨by omega, by
      rw [Nat.min_eq_left (by omega), Int.min_eq_left (by omega)]⟩

theorem right_cases (q T : Nat) : (T ≤ q ∧ rightFirst q T = (0, (T : Int))) ∨
    (q < T ∧ rightFirst q T = ((T : Int) - q, (q : Int))) := by
  unfold rightFirst
  by_cases c : T ≤ q
  · exact .inl ⟨c, by rw [Nat.min_eq_right c, Int.min_eq_right (by omega), Int.sub_self]⟩
  · exact .inr ⟨by omega, by
      rw [Nat.min_eq_left (by omega), Int.min_eq_left (by omega)]⟩

theorem left_zero (p : Nat) : leftFirst p 0 = (0, 0) := by
  rcases left_cases p 0 with h | h
  · exact h.2
  · omega

theorem right_zero (q : Nat) : rightFirst q 0 = (0, 0) := by
  rcases right_cases q 0 with h | h
  · exact h.2
  · omega

/-- Pouring back and forth. -/
theorem pour_step (hp : 0 < p) (hq : 0 < q) {T : Nat} (pos : 0 < T) (lt : T < p + q) :
    (jugs (p : Int) q).move (leftFirst p T) (rightFirst q T) ∧
      (jugs (p : Int) q).move (rightFirst q T) (leftFirst p T) := by
  rcases left_cases p T with ⟨c, e⟩ | ⟨c, e⟩ <;> rcases right_cases q T with ⟨d, f⟩ | ⟨d, f⟩ <;>
    rw [e, f, move_iff, move_iff] <;>
    refine ⟨⟨?_, .inr (.inr (.inr (.inr ?_)))⟩,
      ?_, .inr (.inr (.inr (.inr (.inr (.inr ?_)))))⟩ <;>
    simp only [ne_eq, Prod.mk.injEq, and_true, true_and] <;> omega

/-- Filling the left jug or emptying the right one. -/
theorem fill_step (hp : 0 < p) (hq : 0 < q) {T T' : Nat} (lt : T < p + q)
    (next : (T < q ∧ T' = T + p) ∨ (q ≤ T ∧ T' + q = T)) :
    (jugs (p : Int) q).move (rightFirst q T) (leftFirst p T') ∧
      (jugs (p : Int) q).move (leftFirst p T') (rightFirst q T) := by
  rcases next with ⟨n, n'⟩ | ⟨n, n'⟩
  · have e : rightFirst q T = (0, (T : Int)) := by
      rcases right_cases q T with h | h
      · exact h.2
      · omega
    have f : leftFirst p T' = ((p : Int), (T : Int)) := by
      rcases left_cases p T' with h | h <;> rw [h.2, Prod.mk.injEq] <;> omega
    rw [e, f, move_iff, move_iff]
    refine ⟨⟨?_, .inl rfl⟩, ?_, .inr (.inr (.inl rfl))⟩ <;>
      simp only [ne_eq, Prod.mk.injEq, and_true, true_and] <;> omega
  · have e : rightFirst q T = ((T' : Int), (q : Int)) := by
      rcases right_cases q T with h | h <;> rw [h.2, Prod.mk.injEq] <;> omega
    have f : leftFirst p T' = ((T' : Int), 0) := by
      rcases left_cases p T' with h | h
      · exact h.2
      · omega
    rw [e, f, move_iff, move_iff]
    refine ⟨⟨?_, .inr (.inr (.inr (.inl rfl)))⟩, ?_, .inr (.inl rfl)⟩ <;>
      simp only [ne_eq, Prod.mk.injEq, and_true, true_and] <;> omega

/-- From contents with a full left jug or an empty right one there are two moves along the ring.
Every other move ends in a corner. -/
theorem from_left (hp : 0 < p) {T T' : Nat} (lt : T < p + q)
    (next : (T < q ∧ T' = T + p) ∨ (q ≤ T ∧ T' + q = T)) {t : Int × Int}
    (m : (jugs (p : Int) q).move (leftFirst p T') t) :
    t = rightFirst q T' ∨ t = rightFirst q T ∨ Corner p q t := by
  obtain ⟨x, y⟩ := t
  rcases left_cases p T' with ⟨c, e⟩ | ⟨c, e⟩ <;>
    rcases right_cases q T' with ⟨d, f⟩ | ⟨d, f⟩ <;>
    rcases right_cases q T with ⟨d', f'⟩ | ⟨d', f'⟩ <;>
    rw [e, move_iff] at m <;> rw [f, f'] <;>
    obtain ⟨ne, m⟩ := m <;> unfold Corner <;>
    simp only [ne_eq, Prod.mk.injEq, and_true, true_and] at ne m ⊢ <;>
    rcases next with next | next <;>
    rcases m with m | m | m | m | m | m | m | m <;> omega

theorem from_right (hp : 0 < p) {T T' : Nat} (lt : T < p + q)
    (next : (T < q ∧ T' = T + p) ∨ (q ≤ T ∧ T' + q = T)) {t : Int × Int}
    (m : (jugs (p : Int) q).move (rightFirst q T) t) :
    t = leftFirst p T ∨ t = leftFirst p T' ∨ Corner p q t := by
  obtain ⟨x, y⟩ := t
  rcases right_cases q T with ⟨c, e⟩ | ⟨c, e⟩ <;>
    rcases left_cases p T with ⟨d, f⟩ | ⟨d, f⟩ <;>
    rcases left_cases p T' with ⟨d', f'⟩ | ⟨d', f'⟩ <;>
    rw [e, move_iff] at m <;> rw [f, f'] <;>
    obtain ⟨ne, m⟩ := m <;> unfold Corner <;>
    simp only [ne_eq, Prod.mk.injEq, and_true, true_and] at ne m ⊢ <;>
    rcases next with next | next <;>
    rcases m with m | m | m | m | m | m | m | m <;> omega

theorem from_full {t : Int × Int} (m : (jugs (p : Int) q).move ((p : Int), (q : Int)) t) :
    t = ((p : Int), 0) ∨ t = (0, (q : Int)) := by
  rw [move_iff] at m
  obtain ⟨x, y⟩ := t
  simp only [ne_eq, Prod.mk.injEq, and_true, true_and] at m ⊢
  omega

/-! #### The ring -/

theorem place_zero : place p q 0 = (0, 0) := by
  rw [show (0 : Nat) = 2 * 0 from rfl, place_even, total_zero, right_zero]

theorem place_last (hp : 0 < p) : place p q (2 * (p + q) - 1) = (0, 0) := by
  rw [show 2 * (p + q) - 1 = 2 * (p + q - 1) + 1 by omega, place_odd,
    show p + q - 1 + 1 = p + q by omega, total_all, left_zero]

theorem place_sum (i : Nat) :
    (place p q i).1 + (place p q i).2 = total p q ((i + 1) / 2) := by
  unfold place leftFirst rightFirst
  split <;> simp only <;> omega

/-- The total is not zero before the ring closes. -/
theorem total_pos (co : Nat.gcd p q = 1) {k : Nat} (pos : 0 < k) (lt : k < p + q) :
    0 < total p q k := by
  have := total_inj co pos lt
  rw [total_zero] at this
  omega

theorem next_total (hp : 0 < p) (k : Nat) :
    (total p q k < q ∧ total p q (k + 1) = total p q k + p) ∨
      (q ≤ total p q k ∧ total p q (k + 1) + q = total p q k) := total_succ hp k

/-- Neighbors on the ring are joined both ways. -/
theorem ring_step (hp : 0 < p) (hq : 0 < q) (co : Nat.gcd p q = 1) {i : Nat}
    (lt : i < 2 * (p + q) - 1) :
    (jugs (p : Int) q).move (place p q i) (place p q (i + 1)) ∧
      (jugs (p : Int) q).move (place p q (i + 1)) (place p q i) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    rw [place_even, place_odd]
    exact fill_step hp hq (total_lt hp k) (next_total hp k)
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    rw [place_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, place_even]
    exact pour_step hp hq (total_pos co (by omega) (by omega)) (total_lt hp _)

theorem ring_moves (hp : 0 < p) {i : Nat} {t : Int × Int}
    (m : (jugs (p : Int) q).move (place p q i) t) :
    t = place p q (i + 1) ∨ (∃ j, j + 1 = i ∧ t = place p q j) ∨ Corner p q t := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    rw [place_even] at m
    rw [place_odd]
    rcases from_right hp (total_lt hp k) (next_total hp k) m with h | h | h
    · cases k with
      | zero =>
        refine .inr (.inr (.inl ?_))
        rw [h, total_zero, left_zero]
      | succ k => exact .inr (.inl ⟨2 * k + 1, by omega, by rw [place_odd]; exact h⟩)
    · exact .inl h
    · exact .inr (.inr h)
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    rw [place_odd] at m
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, place_even]
    rcases from_left hp (total_lt hp k) (next_total hp k) m with h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨2 * k, rfl, by rw [place_even]; exact h⟩)
    · exact .inr (.inr h)

theorem place_one (hp : 0 < p) (hq : 0 < q) : place p q 1 = ((p : Int), 0) := by
  have h := place_odd p q 0
  have t : total p q 1 = p := by
    have := next_total (q := q) hp 0
    rw [total_zero, Nat.zero_add] at this
    omega
  rw [Nat.zero_add, t] at h
  rw [show (1 : Nat) = 2 * 0 + 1 from rfl, h]
  rcases left_cases p p with h | h
  · exact h.2
  · omega

theorem place_back (hp : 0 < p) (hq : 0 < q) :
    place p q (2 * (p + q) - 2) = (0, (q : Int)) := by
  have t : total p q (p + q - 1) = q := by
    have := next_total (q := q) hp (p + q - 1)
    rw [show p + q - 1 + 1 = p + q by omega, total_all] at this
    omega
  rw [show 2 * (p + q) - 2 = 2 * (p + q - 1) by omega, place_even, t]
  rcases right_cases q q with h | h
  · exact h.2
  · omega

theorem place_inj (hp : 0 < p) (hq : 0 < q) (co : Nat.gcd p q = 1) {i j : Nat}
    (hi : i < 2 * (p + q) - 1)
    (hj : j < 2 * (p + q) - 1) (e : place p q i = place p q j) : i = j := by
  have s : total p q ((i + 1) / 2) = total p q ((j + 1) / 2) := by
    have a := place_sum (p := p) (q := q) i
    have b := place_sum (p := p) (q := q) j
    rw [e] at a
    omega
  have half : (i + 1) / 2 = (j + 1) / 2 := by
    rcases Nat.lt_trichotomy ((i + 1) / 2) ((j + 1) / 2) with h | h | h
    · exact absurd s (total_inj co h (by omega))
    · exact h
    · exact absurd s.symm (total_inj co h (by omega))
  by_cases ne : i = j
  · exact ne
  · exfalso
    have key : ∀ k, k < p + q - 1 → place p q (2 * k + 1) ≠ place p q (2 * k + 2) := by
      intro k hk h
      rw [place_odd, show 2 * k + 2 = 2 * (k + 1) by omega, place_even] at h
      exact (pour_step hp hq (total_pos co (by omega) (by omega)) (total_lt hp _)).1.1 h.symm
    rcases Nat.lt_or_ge i j with h | h
    · refine key (i / 2) (by omega) ?_
      rwa [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) + 2 = j by omega]
    · refine key (j / 2) (by omega) ?_
      rw [show 2 * (j / 2) + 1 = j by omega, show 2 * (j / 2) + 2 = i by omega]
      exact e.symm

theorem place_not_full (hp : 0 < p) (i : Nat) : place p q i ≠ ((p : Int), (q : Int)) := by
  intro e
  have a := place_sum (p := p) (q := q) i
  have b := total_lt (q := q) hp ((i + 1) / 2)
  rw [e] at a
  simp only at a
  omega

/-- Every place of the ring is reached in `i` moves one way around. -/
theorem go_up (hp : 0 < p) (hq : 0 < q) (co : Nat.gcd p q = 1) : ∀ i, i ≤ 2 * (p + q) - 1 →
    (jugs (p : Int) q).Route (0, 0) i (place p q i)
  | 0, _ => by rw [place_zero]; exact .stay
  | i + 1, h => .move (go_up hp hq co i (by omega)) (ring_step hp hq co (by omega)).1

theorem go_down (hp : 0 < p) (hq : 0 < q) (co : Nat.gcd p q = 1) : ∀ d, d ≤ 2 * (p + q) - 1 →
    (jugs (p : Int) q).Route (0, 0) d (place p q (2 * (p + q) - 1 - d))
  | 0, _ => by rw [Nat.sub_zero, place_last hp]; exact .stay
  | d + 1, h => by
    have m := (ring_step hp hq co (i := 2 * (p + q) - 1 - (d + 1)) (by omega)).2
    rw [show 2 * (p + q) - 1 - (d + 1) + 1 = 2 * (p + q) - 1 - d by omega] at m
    exact .move (go_down hp hq co d (by omega)) m

/-- After `k` moves the player is at a place that is at most `k` steps along the ring, or both jugs
are full. -/
theorem route_bound (hp : 0 < p) (hq : 0 < q) {k : Nat} {s : Int × Int}
    (r : (jugs (p : Int) q).Route (0, 0) k s) : s = ((p : Int), (q : Int)) ∨
      ∃ i, i < 2 * (p + q) - 1 ∧ s = place p q i ∧ min i (2 * (p + q) - 1 - i) ≤ k := by
  induction r with
  | stay => exact .inr ⟨0, by omega, place_zero.symm, by omega⟩
  | @move k s t _ m ih =>
    have corner : Corner p q t → t = ((p : Int), (q : Int)) ∨
        ∃ i, i < 2 * (p + q) - 1 ∧ t = place p q i ∧ min i (2 * (p + q) - 1 - i) ≤ k + 1 := by
      rintro (h | h | h | h)
      · exact .inr ⟨0, by omega, h.trans place_zero.symm, by omega⟩
      · exact .inr ⟨1, by omega, h.trans (place_one hp hq).symm, by omega⟩
      · exact .inr ⟨2 * (p + q) - 2, by omega, h.trans (place_back hp hq).symm, by omega⟩
      · exact .inl h
    rcases ih with h | ⟨i, lt, h, le⟩
    · subst h
      rcases from_full m with h | h
      · exact corner (.inr (.inl h))
      · exact corner (.inr (.inr (.inl h)))
    · subst h
      rcases ring_moves hp m with h | ⟨j, e, h⟩ | h
      · by_cases c : i + 1 = 2 * (p + q) - 1
        · refine .inr ⟨0, by omega, ?_, by omega⟩
          rw [h, c, place_last hp, place_zero]
        · exact .inr ⟨i + 1, by omega, h, by omega⟩
      · exact .inr ⟨j, by omega, h, by omega⟩
      · exact corner h

/-- **Two jugs are a ring.** Two jugs hold `p` and `q` whole units without a common divisor. There
are a tap and a sink, and both jugs are empty at first. The contents that can be reached are those
with a jug that is full or empty. They are the `2 (p + q) - 1` different places of a ring, and one
more, both jugs full. Neighbors on the ring are joined by moves both ways. From both full one comes
to the two neighbors of both empty. Every other move ends in one of the four corners. The fewest
moves to a place are the steps along the ring, the shorter way around. -/
theorem two_jugs (hp : 0 < p) (hq : 0 < q) (co : Nat.gcd p q = 1) :
    (place p q 0 = (0, 0) ∧ place p q (2 * (p + q) - 1) = (0, 0)) ∧
    (∀ i j, i < 2 * (p + q) - 1 → j < 2 * (p + q) - 1 → place p q i = place p q j → i = j) ∧
    (∀ s, Reached (p : Int) q s ↔
      s = ((p : Int), (q : Int)) ∨ ∃ i, i < 2 * (p + q) - 1 ∧ s = place p q i) ∧
    (∀ i, i < 2 * (p + q) - 1 → place p q i ≠ ((p : Int), (q : Int)) ∧
      (jugs (p : Int) q).move (place p q i) (place p q (i + 1)) ∧
      (jugs (p : Int) q).move (place p q (i + 1)) (place p q i) ∧
      ∀ t, (jugs (p : Int) q).move (place p q i) t →
        t = place p q (i + 1) ∨ (∃ j, j + 1 = i ∧ t = place p q j) ∨ Corner p q t) ∧
    (∀ t, (jugs (p : Int) q).move ((p : Int), (q : Int)) t ↔
      t = ((p : Int), 0) ∨ t = (0, (q : Int))) ∧
    (∀ i, i < 2 * (p + q) - 1 →
      (jugs (p : Int) q).Route (0, 0) (min i (2 * (p + q) - 1 - i)) (place p q i) ∧
      ∀ k, (jugs (p : Int) q).Route (0, 0) k (place p q i) →
        min i (2 * (p + q) - 1 - i) ≤ k) := by
  refine ⟨⟨place_zero, place_last hp⟩, fun i j hi hj => place_inj hp hq co hi hj, fun s => ⟨?_, ?_⟩,
    fun i hi => ⟨place_not_full hp i, (ring_step hp hq co hi).1, (ring_step hp hq co hi).2,
      fun t m => ring_moves hp m⟩, fun t => ⟨from_full, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · intro ⟨k, r⟩
    rcases route_bound hp hq r with h | ⟨i, lt, h, _⟩
    · exact .inl h
    · exact .inr ⟨i, lt, h⟩
  · rintro (h | ⟨i, lt, h⟩)
    · subst h
      have a : Reached (p : Int) q ((p : Int), 0) :=
        ⟨1, place_one hp hq ▸ go_up hp hq co 1 (by omega)⟩
      exact a.act .fillRight
    · exact ⟨i, h ▸ go_up hp hq co i (by omega)⟩
  · rintro (h | h) <;> subst h <;> rw [move_iff]
    · exact ⟨by simp only [ne_eq, Prod.mk.injEq, true_and]; omega, .inr (.inr (.inr (.inl rfl)))⟩
    · exact ⟨by simp only [ne_eq, Prod.mk.injEq, and_true]; omega, .inr (.inr (.inl rfl))⟩
  · by_cases c : i ≤ 2 * (p + q) - 1 - i
    · rw [Nat.min_eq_left c]
      exact go_up hp hq co i (by omega)
    · rw [Nat.min_eq_right (by omega)]
      have := go_down hp hq co (2 * (p + q) - 1 - i) (by omega)
      rwa [show 2 * (p + q) - 1 - (2 * (p + q) - 1 - i) = i by omega] at this
  · intro k r
    rcases route_bound hp hq r with h | ⟨j, lt, h, le⟩
    · exact absurd h (place_not_full hp i)
    · rw [place_inj hp hq co hi lt h]
      exact le

/-- **How to measure `d` units in the right jug.** There is a number of rounds `k` with
`k p = d` up to whole multiples of `p + q`. Then the fewest moves are exactly
`2 min (k, p + q - 1 - k)`. -/
theorem measure (hp : 0 < p) (hq : 0 < q) (co : Nat.gcd p q = 1) {d : Nat} (pos : 0 < d)
    (lt : d < q) : ∃ k, k < p + q ∧ k * p % (p + q) = d ∧
      (∃ x, (jugs (p : Int) q).Route (0, 0) (2 * min k (p + q - 1 - k)) (x, (d : Int))) ∧
      ∀ m x, (jugs (p : Int) q).Route (0, 0) m (x, (d : Int)) →
        2 * min k (p + q - 1 - k) ≤ m := by
  obtain ⟨k, hk, e⟩ := total_onto hp co (T := d) (by omega)
  have next : total p q (k + 1) = d + p := by
    have := next_total (q := q) hp k
    omega
  refine ⟨k, hk, e, ?_, ?_⟩
  · by_cases c : k ≤ p + q - 1 - k
    · refine ⟨0, ?_⟩
      have r := go_up hp hq co (2 * k) (by omega)
      rw [place_even, e] at r
      rw [Nat.min_eq_left c]
      have : rightFirst q d = (0, (d : Int)) := by
        rcases right_cases q d with h | h
        · exact h.2
        · omega
      rwa [this] at r
    · refine ⟨(p : Int), ?_⟩
      have r := go_down hp hq co (2 * (p + q - 1 - k)) (by omega)
      rw [show 2 * (p + q) - 1 - 2 * (p + q - 1 - k) = 2 * k + 1 by omega, place_odd, next] at r
      rw [Nat.min_eq_right (by omega)]
      have : leftFirst p (d + p) = ((p : Int), (d : Int)) := by
        rcases left_cases p (d + p) with h | h <;> rw [h.2, Prod.mk.injEq] <;> omega
      rwa [this] at r
  · intro m x r
    rcases route_bound hp hq r with h | ⟨i, hi, h, le⟩
    · have := congrArg Prod.snd h
      simp only at this
      omega
    · rcases Nat.mod_two_eq_zero_or_one i with c | c
      · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
        rw [place_even] at h
        have t : total p q j = d := by
          rcases right_cases q (total p q j) with g | g <;> rw [g.2, Prod.mk.injEq] at h <;> omega
        have : j = k := by
          rcases Nat.lt_trichotomy j k with g | g | g
          · exact absurd (t.trans e.symm) (total_inj co g hk)
          · exact g
          · exact absurd (e.trans t.symm) (total_inj co g (by omega))
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j + 1 := ⟨i / 2, by omega⟩
        rw [place_odd] at h
        have t : total p q (j + 1) = d + p := by
          rcases left_cases p (total p q (j + 1)) with g | g <;>
            rw [g.2, Prod.mk.injEq] at h <;> omega
        have : total p q j = d := by
          have a := next_total (q := q) hp j
          have b := total_lt (q := q) hp j
          omega
        have : j = k := by
          rcases Nat.lt_trichotomy j k with g | g | g
          · exact absurd (this.trans e.symm) (total_inj co g hk)
          · exact g
          · exact absurd (e.trans this.symm) (total_inj co g (by omega))
        omega

end ring
end WeighPour

#print axioms WeighPour.two_jugs
#print axioms WeighPour.measure
