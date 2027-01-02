-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import ScalarMeter

/-!
WORK IN PROGRESS. How many travel meters does a ring of positions need?

A travel meter adds up how far one reading of a puzzle moves. `ScalarMeter.lean` proves that one
meter cannot show the distances between the corners of a filled polygon with four or more sides,
and that two meters can for the square. This file counts the meters for a filled polygon with m
corners. Filled means that the region of positions has no hole, so every closed play can be shrunk
to a point.

What is proved.
1. Each meter is judged by its own best play. It shows the least travel of its reading between two
   positions, and these numbers are added. `ScalarMeter.two_meters` adds in this way. Let a region
   without holes contain m positions, m at least four. Let the sum for any two of them be a fixed
   positive multiple of their distance around the ring of these m positions. Then there are at
   least m/2 meters. See `meters_at_least`. `half_circles_needed` is the count behind it.

Unfinished. These statements are worked out on paper and checked by a small program for 3 to 10
corners, but not proved in Lean yet.
2. m/2 meters, rounded up, are enough when m is at least four. One meter is enough for a triangle.
3. If one play has to serve all meters at once, two meters are enough for every m.
4. If the sum is taken of how far each dial stands from its goal position, the least number of
   dials is m/2, rounded up, for every m from three on.
Next step: give the readings for statement 2 on the filled polygon with 2 m corners.
-/

open ScalarMeter
universe u v

namespace PolygonMeters

/-! ### Adding up several readings -/

/-- The sum t 0 + ... + t (K - 1). -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | K + 1, t => total K t + t K

theorem total_add (K : Nat) (u v : Nat → Nat) :
    total K (fun i => u i + v i) = total K u + total K v := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [total]; omega

theorem total_congr {K : Nat} {u v : Nat → Nat} (h : ∀ i, i < K → u i = v i) :
    total K u = total K v := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h K (by omega)]

theorem total_mono {K : Nat} {u v : Nat → Nat} (h : ∀ i, i < K → u i ≤ v i) :
    total K u ≤ total K v := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h K (by omega)
    simp only [total]; omega

/-- If nothing is larger and the sums agree, every summand agrees. -/
theorem total_tight {K : Nat} {u v : Nat → Nat} (h : ∀ i, i < K → u i ≤ v i)
    (e : total K u = total K v) : ∀ i, i < K → u i = v i := by
  induction K with
  | zero => intro i hi; omega
  | succ K ih =>
    have a := total_mono (fun i (hi : i < K) => h i (by omega))
    have b := h K (by omega)
    simp only [total] at e
    intro i hi
    by_cases c : i = K
    · subst c; omega
    · exact ih (fun i hi => h i (by omega)) (by omega) i (by omega)

/-- A larger sum has a larger summand. -/
theorem total_larger {K : Nat} {u v : Nat → Nat} (e : total K u < total K v) :
    ∃ i, i < K ∧ u i < v i := by
  apply Classical.byContradiction
  intro no
  have := total_mono (K := K) (u := v) (v := u) (fun i hi => by
    apply Classical.byContradiction
    intro bad
    exact no ⟨i, hi, by omega⟩)
  omega

theorem total_zero (K : Nat) : total K (fun _ => 0) = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [total, ih]

theorem total_split (a b : Nat) (u : Nat → Nat) :
    total (a + b) u = total a u + total b (fun i => u (a + i)) := by
  induction b with
  | zero => simp only [total, Nat.add_zero]
  | succ b ih =>
    show total (a + b) u + u (a + b) = total a u + (total b (fun i => u (a + i)) + u (a + b))
    rw [ih]; omega

/-! ### Counting -/

/-- How many of the numbers below m have the property. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => count p m + (if p m then 1 else 0)

theorem count_one {p : Nat → Bool} {m : Nat} (h : 1 ≤ count p m) :
    ∃ a, a < m ∧ p a = true := by
  induction m with
  | zero => simp only [count] at h; omega
  | succ m ih =>
    by_cases c : p m = true
    · exact ⟨m, by omega, c⟩
    · simp only [count, c] at h
      obtain ⟨a, ha, pa⟩ := ih (by simpa using h)
      exact ⟨a, by omega, pa⟩

theorem count_two {p : Nat → Bool} {m : Nat} (h : 2 ≤ count p m) :
    ∃ a b, a < b ∧ b < m ∧ p a = true ∧ p b = true := by
  induction m with
  | zero => simp only [count] at h; omega
  | succ m ih =>
    by_cases c : p m = true
    · simp only [count, c, if_true] at h
      obtain ⟨a, ha, pa⟩ := count_one (p := p) (m := m) (by omega)
      exact ⟨a, m, ha, by omega, pa, c⟩
    · simp only [count, c] at h
      obtain ⟨a, b, ab, hb, pa, pb⟩ := ih (by simpa using h)
      exact ⟨a, b, ab, by omega, pa, pb⟩

theorem count_three {p : Nat → Bool} {m : Nat} (h : 3 ≤ count p m) :
    ∃ a b c, a < b ∧ b < c ∧ c < m ∧ p a = true ∧ p b = true ∧ p c = true := by
  induction m with
  | zero => simp only [count] at h; omega
  | succ m ih =>
    by_cases c : p m = true
    · simp only [count, c, if_true] at h
      obtain ⟨a, b, ab, hb, pa, pb⟩ := count_two (p := p) (m := m) (by omega)
      exact ⟨a, b, m, ab, hb, by omega, pa, pb, c⟩
    · simp only [count, c] at h
      obtain ⟨a, b, d, ab, bd, hd, pa, pb, pd⟩ := ih (by simpa using h)
      exact ⟨a, b, d, ab, bd, by omega, pa, pb, pd⟩

theorem total_unit {K c : Nat} (hc : c < K) :
    total K (fun i => if (c == i) = true then 1 else 0) = 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases e : c = K
    · subst e
      have z : total c (fun i => if (c == i) = true then 1 else 0) = 0 := by
        rw [total_congr (v := fun _ => 0), total_zero]
        intro i hi
        have : (c == i) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp [this]
      simp only [total, z]
      simp
    · have : (c == K) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact e
      simp only [total, ih (by omega), this]
      simp

/-- Everything has one colour, so the colour classes add up to everything. -/
theorem classes {K m : Nat} (colour : Nat → Nat) (h : ∀ j, j < m → colour j < K) :
    total K (fun i => count (fun j => colour j == i) m) = m := by
  induction m with
  | zero => simp only [count]; exact total_zero K
  | succ m ih =>
    simp only [count]
    rw [total_add, ih (fun j hj => h j (by omega)), total_unit (h m (by omega))]

/-- If no colour is used three times, there are at least half as many colours as things. -/
theorem pigeon {K m : Nat} (colour : Nat → Nat) (h : ∀ j, j < m → colour j < K)
    (no : ∀ a b c, a < b → b < c → c < m → colour a = colour b → colour b = colour c → False) :
    m ≤ 2 * K := by
  have all := classes colour h
  have le : total K (fun i => count (fun j => colour j == i) m) ≤ total K (fun _ => 2) := by
    apply total_mono
    intro i _
    apply Classical.byContradiction
    intro big
    obtain ⟨a, b, c, ab, bc, hc, pa, pb, pc⟩ :=
      count_three (p := fun j => colour j == i) (m := m) (by omega)
    have ea : colour a = i := by simpa using pa
    have eb : colour b = i := by simpa using pb
    have ec : colour c = i := by simpa using pc
    exact no a b c ab bc hc (by omega) (by omega)
  have two : total K (fun _ => 2) = 2 * K := by
    clear all le h no
    induction K with
    | zero => rfl
    | succ K ih => simp only [total, ih]; omega
  omega

/-! ### What the least travel of one reading satisfies -/

/-- The three facts about the least travel of one reading that the count uses. The last one is
the four point condition of `ScalarMeter.four_point_layered`. -/
structure Tree (t : Nat → Nat → Nat) : Prop where
  symm : ∀ x y, t x y = t y x
  short : ∀ x y z, t x z ≤ t x y + t y z
  four : ∀ x y z w, t x z + t y w ≤ max (t x y + t z w) (t y z + t x w)

/-- The next corner of a polygon with m corners. -/
def next (m j : Nat) : Nat := if j + 1 < m then j + 1 else j + 1 - m

/-- The corner half way round, k steps on. -/
def far (m k j : Nat) : Nat := if j + k < m then j + k else j + k - m

/-- One reading belongs to the half circle that starts after corner j: it moves on the two end
edges of the half circle and does not move inside it. -/
def Serves (m k : Nat) (t : Nat → Nat → Nat) (j : Nat) : Prop :=
  0 < t j (next m j) ∧ t (next m j) (far m k j) = 0 ∧
    0 < t (far m k j) (next m (far m k j))

/-- The comparison of the two ways to pair four corners decides which half circle is served. -/
theorem serves_of_gap {m k j : Nat} {t : Nat → Nat → Nat} (tree : Tree t)
    (one : t j (next m j) + t (next m j) (far m k j) = t j (far m k j))
    (two : t (next m j) (far m k j) + t (far m k j) (next m (far m k j)) =
      t (next m j) (next m (far m k j)))
    (gap : t (next m j) (far m k j) + t j (next m (far m k j)) <
      t j (far m k j) + t (next m j) (next m (far m k j))) : Serves m k t j := by
  have q := tree.four j (next m j) (far m k j) (next m (far m k j))
  have a := tree.short (far m k j) j (next m (far m k j))
  have b := tree.short j (next m (far m k j)) (next m j)
  have s1 := tree.symm (far m k j) j
  have s2 := tree.symm (next m (far m k j)) (next m j)
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ### Steps around the polygon -/

/-- Corner b is s steps on from corner a, going round the polygon with m corners once at most. -/
def Steps (m a s b : Nat) : Prop := a < m ∧ b < m ∧ (b = a + s ∨ b + m = a + s)

theorem around_steps {m a s b : Nat} (h : Steps m a s b) (hs : 2 * s ≤ m) : around m a b = s := by
  obtain ⟨ha, hb, h | h⟩ := h
  · subst h; unfold around; omega
  · have : a = b + m - s := by omega
    subst this; unfold around; omega

theorem around_half (m a b : Nat) : 2 * around m a b ≤ m := by
  unfold around; omega

theorem around_join {m a b e s r : Nat} (h : Steps m a s b) (g : Steps m b r e)
    (few : 2 * (s + r) ≤ m) : around m a b + around m b e = around m a e := by
  have j : Steps m a (s + r) e := by
    obtain ⟨ha, hb, h⟩ := h
    obtain ⟨_, he, g⟩ := g
    exact ⟨ha, he, by omega⟩
  rw [around_steps h (by omega), around_steps g (by omega), around_steps j few]

theorem next_steps {m j : Nat} (hm : 2 ≤ m) (hj : j < m) : Steps m j 1 (next m j) := by
  unfold next Steps; split <;> omega

theorem far_steps {m k j : Nat} (hk : k ≤ m) (hj : j < m) : Steps m j k (far m k j) := by
  unfold far Steps; split <;> omega

/-- One reading does not serve two half circles whose starts are fewer than k steps apart. -/
theorem serves_apart {m k i j s : Nat} {t : Nat → Nat → Nat} (half : 2 * k ≤ m)
    (add : ∀ a b e, a < m → b < m → e < m → around m a b + around m b e = around m a e →
      t a b + t b e = t a e)
    (one : 1 ≤ s) (few : s < k) (step : Steps m i s j)
    (si : Serves m k t i) (sj : Serves m k t j) : False := by
  have flat := si.2.1
  have moves := sj.1
  obtain ⟨hi, hj, _⟩ := id step
  have hp := next_steps (by omega : 2 ≤ m) hi
  have hq := far_steps (by omega : k ≤ m) hi
  have hr := next_steps (by omega : 2 ≤ m) hj
  clear si sj
  generalize next m i = p at *
  generalize far m k i = q at *
  generalize next m j = r at *
  have pj : Steps m p (s - 1) j := by unfold Steps at *; omega
  have jq : Steps m j (k - s) q := by unfold Steps at *; omega
  have rq : Steps m r (k - s - 1) q := by unfold Steps at *; omega
  have a1 := add p j q pj.1 hj jq.2.1 (around_join pj jq (by omega))
  have a2 := add j r q hj rq.1 rq.2.1 (around_join hr rq (by omega))
  omega

/-- **The count.** Let K functions of two corners satisfy the facts in `Tree` and add up to a
positive multiple of the distance around a polygon with m corners, where m is at least four.
Then m is at most 2 * K. -/
theorem half_circles_needed {m K c : Nat} (hm : 4 ≤ m) (hc : 0 < c)
    (t : Nat → Nat → Nat → Nat) (tree : ∀ i, i < K → Tree (t i))
    (sum : ∀ a b, a < m → b < m → total K (fun i => t i a b) = c * around m a b) :
    m ≤ 2 * K := by
  obtain ⟨k, hk, half, odd⟩ : ∃ k, 2 ≤ k ∧ 2 * k ≤ m ∧ m ≤ 2 * k + 1 :=
    ⟨m / 2, by omega, by omega, by omega⟩
  have add : ∀ i, i < K → ∀ a b e, a < m → b < m → e < m →
      around m a b + around m b e = around m a e → t i a b + t i b e = t i a e := by
    intro i hi a b e ha hb he h
    have eq := total_tight (K := K) (u := fun i => t i a e) (v := fun i => t i a b + t i b e)
      (fun i hi => (tree i hi).short a b e) (by
        rw [total_add, sum a b ha hb, sum b e hb he, sum a e ha he, ← Nat.mul_add, h])
    exact (eq i hi).symm
  have served : ∀ j, j < m → ∃ i, i < K ∧ Serves m k (t i) j := by
    intro j hj
    have hp := next_steps (by omega : 2 ≤ m) hj
    have hq := far_steps (by omega : k ≤ m) hj
    have hr := next_steps (by omega : 2 ≤ m) hq.2.1
    have pq : Steps m (next m j) (k - 1) (far m k j) := by unfold Steps at *; omega
    have pr : Steps m (next m j) k (next m (far m k j)) := by unfold Steps at *; omega
    have d1 := around_steps hq half
    have d2 := around_steps pr half
    have d3 := around_steps pq (by omega)
    have d4 := around_half m j (next m (far m k j))
    have less : total K (fun i => t i (next m j) (far m k j) + t i j (next m (far m k j))) <
        total K (fun i => t i j (far m k j) + t i (next m j) (next m (far m k j))) := by
      rw [total_add, total_add, sum _ _ hp.2.1 hq.2.1, sum _ _ hj hr.2.1, sum _ _ hj hq.2.1,
        sum _ _ hp.2.1 hr.2.1, d1, d2, d3]
      have x : c * k = c * (k - 1) + c := by
        rw [← Nat.mul_succ]; congr 1; omega
      have y := Nat.mul_le_mul_left c (by omega : around m j (next m (far m k j)) ≤ k)
      omega
    obtain ⟨i, hi, gap⟩ := total_larger less
    exact ⟨i, hi, serves_of_gap (tree i hi)
      (add i hi _ _ _ hj hp.2.1 hq.2.1 (around_join hp pq (by omega)))
      (add i hi _ _ _ hp.2.1 hq.2.1 hr.2.1 (around_join pq hr (by omega))) gap⟩
  have pick : ∃ colour : Nat → Nat, ∀ j, j < m →
      colour j < K ∧ Serves m k (t (colour j)) j := by
    refine ⟨fun j => if h : j < m then Classical.choose (served j h) else 0, ?_⟩
    intro j hj
    have := Classical.choose_spec (served j hj)
    simp only [hj, dif_pos]
    exact this
  obtain ⟨colour, spec⟩ := pick
  refine pigeon colour (fun j hj => (spec j hj).1) ?_
  intro a b e ab be he same1 same2
  have sa := (spec a (by omega)).2
  have sb := (spec b (by omega)).2
  have se := (spec e he).2
  have hi := (spec e he).1
  rw [same1, same2] at sa
  rw [same2] at sb
  have clash : ∀ i j s, 1 ≤ s → Steps m i s j → Serves m k (t (colour e)) i →
      Serves m k (t (colour e)) j → k ≤ s := by
    intro i j s one step si sj
    apply Classical.byContradiction
    intro bad
    exact serves_apart half (add _ hi) one (by omega) step si sj
  have far1 := clash a b (b - a) (by omega) ⟨by omega, by omega, by omega⟩ sa sb
  have far2 := clash b e (e - b) (by omega) ⟨by omega, by omega, by omega⟩ sb se
  have far3 := clash e a (a + m - e) (by omega) ⟨by omega, by omega, by omega⟩ se sa
  omega

/-! ### Meters that are judged one by one -/

/-- In a region without holes the least travel of one layered reading satisfies `Tree`. -/
theorem least_travel_tree {V : Type u} {R : Region V} {f : V → Int} (sc : SimplyConnected R)
    (lay : Layered R f) (seats : Nat → V) : Tree (fun a b => D R f (seats a) (seats b)) where
  symm _ _ := D_symm sc _ _
  short x y z := by
    obtain ⟨p, hp⟩ := D_attained (f := f) sc (seats x) (seats y)
    obtain ⟨q, hq⟩ := D_attained (f := f) sc (seats y) (seats z)
    have := D_le (f := f) (p.append q)
    rw [travel_append, hp, hq] at this
    exact this
  four _ _ _ _ := four_point_layered sc lay _ _ _ _

/-- **At least half as many meters as positions.** A puzzle region without holes contains m
positions, m at least four. The least travels of K readings, taken one reading at a time and
added, show a fixed positive multiple of the distance around the ring of these m positions. Then
m is at most 2 * K. -/
theorem meters_at_least {V : Type u} {R : Region V} (sc : SimplyConnected R) {m K c : Nat}
    (hm : 4 ≤ m) (hc : 0 < c) (f : Nat → V → Int) (lay : ∀ i, i < K → Layered R (f i))
    (seats : Nat → V)
    (sum : ∀ a b, a < m → b < m →
      total K (fun i => D R (f i) (seats a) (seats b)) = c * around m a b) : m ≤ 2 * K :=
  half_circles_needed hm hc (fun i a b => D R (f i) (seats a) (seats b))
    (fun i hi => least_travel_tree sc (lay i hi) seats) sum

end PolygonMeters

#print axioms PolygonMeters.meters_at_least
