-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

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
