-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import ScalarMeter
set_option autoImplicit false
/-!
A meter with different prices for up and down still cannot show one-way prices.

This is the finite form of Theorem 3 in research/universal/one_dial.md. It uses the regions, walks
and deformations of ScalarMeter.lean. A reading shows one number for every pose. A gauge charges one
price for every unit up and another for every unit down. The price from x to y is the least bill of
any walk from x to y.

What is proved for readings.

* `cost_split`. Let one reading charge a for up and b for down. Twice the price from x to y is
  (a + b) times the symmetric travel distance, plus (a - b) times the height of y minus the height
  of x. So the price is a symmetric distance plus a difference of potentials. This needs no
  assumption on holes.
* `round_trip`, `four_round_trips`. There and back costs (a + b) times the travel distance. So in a
  region without a hole the prices of round trips obey the four-point inequality of ScalarMeter.lean,
  for all a and b.
* `square_no_gauge`. Two commands commute, each can be used once, and each costs something to use or
  to take back. If the region has no hole, no single reading shows these prices, whatever it charges
  for up and for down. Two readings do, one for each command (`two_gauges`).
* `there_and_back`, `three_seats`. For any number of readings the price there minus the price back
  is a difference of potentials. So a round tour costs the same in both directions.
* `no_one_way_ring`. If every step ahead on a ring of seats costs at most p and every step back at
  least q, then q is at most p. This holds for any number of readings, with or without a hole.

What is proved for dials. A dial turns by whole ticks and may come back turned after a trip around
a hole. It charges one price for a tick forward and another for a tick back.

* `equal_rates`. If every dial charges the same in both directions, so does the least price.
* `filled_loop`. A closed walk that shrinks to a point costs the same as its reverse.
* `no_filled_ring`, `no_ring_without_hole`, `filled_ring`. So dials cannot make a filled ring of
  commands one-way either.
* `open_ring`. On a ring of n states that is not filled, one dial that charges 1 forward and n - 1
  back shows the one-way distances exactly. A one-way counter works exactly where the ring stays
  open.

Why it is true. On every walk the ticks forward minus the ticks back are fixed by the two ends, or
for a dial by the way around the holes. The ticks forward plus the ticks back are the travel. A bill
is a combination of the two.

What is not covered. A region is a finite or infinite list of vertices, edges and filled triangles,
a motion is a walk along edges, and prices are whole numbers. The step from continuous motion to
this form is not checked here. The theorems on one reading and holes ask that the reading changes by
at most one along each edge (`Slow`). Lean does not check that a real machine has no hole. That
prices of this form are called weightable quasi-metrics is known, see `weighted_distances` in
index/known.md.
-/

namespace DirectedPrice

open ScalarMeter

universe u

variable {V : Type u} {R : Region V} {a b c x y z w : V}

/-! ### Dials and bills -/

/-- A dial turns by a whole number of ticks along every edge. Going back along the edge turns it
back, and going around a filled triangle turns it by nothing in all. -/
structure Dial (R : Region V) where
  turn : V → V → Int
  back : ∀ {a b}, R.Adj a b → turn b a = - turn a b
  face : ∀ {a b c}, R.Tri a b c → turn a b + turn b c = turn a c

/-- A reading shows one number for every pose, so it is a dial that never goes around. -/
def reading (R : Region V) (f : V → Int) : Dial R where
  turn a b := f b - f a
  back _ := (Int.neg_sub _ _).symm
  face _ := by simp only; omega

/-- A dial with a price `up` for every tick forward and a price `down` for every tick back. -/
structure Meter (R : Region V) where
  dial : Dial R
  up : Nat
  down : Nat

/-- The ticks forward along a walk. -/
def rise (d : Dial R) : {a b : V} → Walk R a b → Nat
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => (d.turn a b).toNat + rise d p

/-- The ticks back along a walk. -/
def fall (d : Dial R) : {a b : V} → Walk R a b → Nat
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => (- d.turn a b).toNat + fall d p

/-- What one meter charges for a walk. -/
def Meter.bill (m : Meter R) (p : Walk R a b) : Nat := m.up * rise m.dial p + m.down * fall m.dial p

/-- What several meters charge together. -/
def bill (ms : List (Meter R)) (p : Walk R a b) : Nat :=
  match ms with
  | [] => 0
  | m :: ms => m.bill p + bill ms p

/-- The turn of the dial from the start of a walk to its end. -/
def net (d : Dial R) : {a b : V} → Walk R a b → Int
  | _, _, .stay _ => 0
  | a, _, .step (b := b) _ p => d.turn a b + net d p

/-- The net turn of all dials, each weighted by the difference of its two prices. -/
def drift (ms : List (Meter R)) (p : Walk R a b) : Int :=
  match ms with
  | [] => 0
  | m :: ms => ((m.up : Int) - m.down) * net m.dial p + drift ms p

theorem toNat_cases (k : Int) : (0 ≤ k ∧ (k.toNat : Int) = k) ∨ (k < 0 ∧ k.toNat = 0) := by
  cases k with
  | ofNat n => exact .inl ⟨Int.ofNat_nonneg n, rfl⟩
  | negSucc n => exact .inr ⟨Int.negSucc_lt_zero n, rfl⟩

theorem rise_fall (d : Dial R) (p : Walk R a b) : (rise d p : Int) - fall d p = net d p := by
  induction p with
  | stay _ => rfl
  | @step a b c _ p ih =>
    have : ((d.turn a b).toNat : Int) - (- d.turn a b).toNat = d.turn a b := Int.toNat_sub_toNat_neg _
    simp only [rise, fall, net]
    omega

theorem rise_append (d : Dial R) (p : Walk R a b) (q : Walk R b c) :
    rise d (p.append q) = rise d p + rise d q := by
  induction p with
  | stay _ => simp [Walk.append, rise]
  | step _ p ih => simp [Walk.append, rise, ih, Nat.add_assoc]

theorem fall_append (d : Dial R) (p : Walk R a b) (q : Walk R b c) :
    fall d (p.append q) = fall d p + fall d q := by
  induction p with
  | stay _ => simp [Walk.append, fall]
  | step _ p ih => simp [Walk.append, fall, ih, Nat.add_assoc]

/-- A walk in reverse trades ticks forward for ticks back. -/
theorem rise_back (d : Dial R) (p : Walk R a b) :
    rise d p.back = fall d p ∧ fall d p.back = rise d p := by
  induction p with
  | stay _ => exact ⟨rfl, rfl⟩
  | @step a b c h p ih =>
    have e := d.back h
    simp only [Walk.back, rise_append, fall_append, rise, fall, ih.1, ih.2, e, Int.neg_neg]
    omega

/-- **Bills in both directions.** A walk costs more than its reverse by exactly the drift. -/
theorem bill_back (ms : List (Meter R)) (p : Walk R a b) :
    (bill ms p : Int) - bill ms p.back = drift ms p := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨h1, h2⟩ := rise_back m.dial p
    simp only [bill, drift, Meter.bill, h1, h2, ← rise_fall m.dial p, Int.mul_sub, Int.sub_mul,
      Int.ofNat_add, Int.ofNat_mul]
    omega

theorem bill_append (ms : List (Meter R)) (p : Walk R a b) (q : Walk R b c) :
    bill ms (p.append q) = bill ms p + bill ms q := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [bill, Meter.bill, rise_append, fall_append, ih, Nat.mul_add]
    omega

/-! ### Deformations -/

/-- Deforming a walk does not change the net turn of a dial. -/
theorem net_deform (d : Dial R) {p q : Walk R a b} (h : Deform p q) : net d p = net d q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later _ _ ih => simp only [net, ih]
  | backtrack h p =>
    have := d.back h
    simp only [net]
    omega
  | push t p =>
    have := d.face t
    simp only [net]
    omega

theorem drift_deform (ms : List (Meter R)) {p q : Walk R a b} (h : Deform p q) :
    drift ms p = drift ms q := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [drift, ih, net_deform m.dial h]

/-- **A filled loop costs the same both ways.** If a closed walk can be shrunk to a point, no
collection of meters charges more for it than for its reverse. Dials that go around are allowed. -/
theorem filled_loop (ms : List (Meter R)) {p : Walk R a a} (h : Deform p (.stay a)) :
    bill ms p = bill ms p.back := by
  have zero : ∀ ms : List (Meter R), drift ms (.stay a) = 0 := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [drift, net, ih, Int.mul_zero, Int.add_zero]
  have := bill_back ms p
  rw [drift_deform ms h, zero] at this
  omega

/-! ### Least prices -/

open Classical in
/-- The least bill over all walks from `x` to `y`. It is 0 by convention if no walk joins them. -/
noncomputable def price (ms : List (Meter R)) (x y : V) : Nat :=
  if h : ∃ m, (∃ p : Walk R x y, bill ms p = m) ∧ ∀ q : Walk R x y, m ≤ bill ms q
  then Classical.choose h else 0

theorem price_spec (ms : List (Meter R)) (p : Walk R x y) :
    (∃ q : Walk R x y, bill ms q = price ms x y) ∧ ∀ q : Walk R x y, price ms x y ≤ bill ms q := by
  have h : ∃ m, (∃ p : Walk R x y, bill ms p = m) ∧ ∀ q : Walk R x y, m ≤ bill ms q := by
    obtain ⟨m, hm, low⟩ := least_exists (fun m => ∃ p : Walk R x y, bill ms p = m) _ ⟨p, rfl⟩
    exact ⟨m, hm, fun q => low _ ⟨q, rfl⟩⟩
  have e : price ms x y = Classical.choose h := by
    unfold price
    rw [dif_pos h]
  rw [e]
  exact Classical.choose_spec h

theorem price_le (ms : List (Meter R)) (p : Walk R x y) : price ms x y ≤ bill ms p :=
  (price_spec ms p).2 p

/-- A least price is a bill that some walk attains and no walk undercuts. -/
theorem price_eq (ms : List (Meter R)) {n : Nat} (p : Walk R x y) (hp : bill ms p = n)
    (low : ∀ q : Walk R x y, n ≤ bill ms q) : price ms x y = n := by
  obtain ⟨⟨q, hq⟩, least⟩ := price_spec ms p
  have h1 := least p
  have h2 := low q
  omega

/-- If every meter charges the same in both directions, so does the least price. -/
theorem equal_rates (ms : List (Meter R)) (same : ∀ m ∈ ms, m.up = m.down)
    (some : Nonempty (Walk R x y)) : price ms x y = price ms y x := by
  have zero : ∀ {a b : V} (p : Walk R a b), drift ms p = 0 := by
    intro a b p
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [drift, same m (List.mem_cons_self _ _), Int.sub_self, Int.zero_mul, Int.zero_add]
      exact ih fun m h => same m (List.mem_cons_of_mem _ h)
  obtain ⟨p⟩ := some
  obtain ⟨⟨q, hq⟩, _⟩ := price_spec ms p
  obtain ⟨⟨r, hr⟩, _⟩ := price_spec ms p.back
  have h1 := price_le ms q.back
  have h2 := price_le ms r.back
  have h3 := bill_back ms q
  have h4 := bill_back ms r
  rw [zero] at h3 h4
  omega

/-! ### Readings: the two directions differ by a potential -/

/-- A reading with a price for every unit up and a price for every unit down. -/
structure Gauge (V : Type u) where
  height : V → Int
  up : Nat
  down : Nat

/-- The gauge as a meter. -/
def Gauge.meter (R : Region V) (g : Gauge V) : Meter R := ⟨reading R g.height, g.up, g.down⟩

/-- The potential of several gauges. Each height counts with the difference of its two prices. -/
def potential (gs : List (Gauge V)) (x : V) : Int :=
  match gs with
  | [] => 0
  | g :: gs => ((g.up : Int) - g.down) * g.height x + potential gs x

theorem net_reading (f : V → Int) (p : Walk R a b) : net (reading R f) p = f b - f a := by
  induction p with
  | stay _ => simp only [net, Int.sub_self]
  | @step a b c _ p ih =>
    rw [net, ih]
    show f b - f a + (f c - f b) = _
    omega

theorem drift_potential (gs : List (Gauge V)) (p : Walk R a b) :
    drift (gs.map (Gauge.meter R)) p = potential gs b - potential gs a := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, drift, potential, ih, Gauge.meter, net_reading, Int.mul_sub]
    omega

/-- **Both directions.** For any number of readings, each with its own prices up and down, the
least price there and the least price back differ by a difference of potentials. Holes in the
region do not matter. -/
theorem there_and_back (gs : List (Gauge V)) (some : Nonempty (Walk R x y)) :
    (price (gs.map (Gauge.meter R)) x y : Int) - price (gs.map (Gauge.meter R)) y x =
      potential gs y - potential gs x := by
  obtain ⟨p⟩ := some
  obtain ⟨⟨q, hq⟩, _⟩ := price_spec (gs.map (Gauge.meter R)) p
  obtain ⟨⟨r, hr⟩, _⟩ := price_spec (gs.map (Gauge.meter R)) p.back
  have h1 := price_le (gs.map (Gauge.meter R)) q.back
  have h2 := price_le (gs.map (Gauge.meter R)) r.back
  have h3 := bill_back (gs.map (Gauge.meter R)) q
  have h4 := bill_back (gs.map (Gauge.meter R)) r
  rw [drift_potential] at h3 h4
  omega

/-- A trip through three seats costs the same in both orders. -/
theorem three_seats (gs : List (Gauge V)) (joined : ∀ a b : V, Nonempty (Walk R a b)) (x y z : V) :
    let E := price (gs.map (Gauge.meter R))
    E x y + E y z + E z x = E x z + E z y + E y x := by
  have h1 := there_and_back gs (joined x y)
  have h2 := there_and_back gs (joined y z)
  have h3 := there_and_back gs (joined z x)
  simp only
  omega

/-- The sum of `f i` for `i` below `n`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

theorem sum_le {f : Nat → Nat} {c : Nat} : ∀ n, (∀ i, i < n → f i ≤ c) → sum f n ≤ n * c
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have := sum_le n fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [sum, Nat.add_mul, Nat.one_mul]
    omega

theorem sum_ge {f : Nat → Nat} {c : Nat} : ∀ n, (∀ i, i < n → c ≤ f i) → n * c ≤ sum f n
  | 0, _ => by simp
  | n + 1, h => by
    have := sum_ge n fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [sum, Nat.add_mul, Nat.one_mul]
    omega

/-- **No one-way ring.** Let seats `s 0, s 1, ..., s n = s 0` lie on a closed tour. If every step
forward costs at most `p` and every step back at least `q`, then `q` is at most `p`. So readings
never make a ring of commands cheaper in one direction, with or without a hole. -/
theorem no_one_way_ring (gs : List (Gauge V)) (s : Nat → V) {n p q : Nat} (pos : 0 < n)
    (closed : s n = s 0) (joined : ∀ i, i < n → Nonempty (Walk R (s i) (s (i + 1))))
    (forward : ∀ i, i < n → price (gs.map (Gauge.meter R)) (s i) (s (i + 1)) ≤ p)
    (backward : ∀ i, i < n → q ≤ price (gs.map (Gauge.meter R)) (s (i + 1)) (s i)) : q ≤ p := by
  have tele : ∀ m, m ≤ n →
      (sum (fun i => price (gs.map (Gauge.meter R)) (s i) (s (i + 1))) m : Int) -
        sum (fun i => price (gs.map (Gauge.meter R)) (s (i + 1)) (s i)) m =
      potential gs (s m) - potential gs (s 0) := by
    intro m
    induction m with
    | zero => intro _; simp [sum]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := there_and_back gs (joined m (by omega))
      simp only [sum]
      omega
  have h := tele n (Nat.le_refl _)
  rw [closed] at h
  have h1 := sum_le n forward
  have h2 := sum_ge n backward
  exact Nat.le_of_mul_le_mul_left (by omega : n * q ≤ n * p) pos

theorem bill_stay (ms : List (Meter R)) (x : V) : bill ms (.stay x) = 0 := by
  induction ms with
  | nil => rfl
  | cons _ _ ih => simp only [bill, Meter.bill, rise, fall, ih, Nat.mul_zero, Nat.add_zero]

/-- The tour that is made of `n` walks. -/
def tour (s : Nat → V) (w : ∀ i, Walk R (s i) (s (i + 1))) : (n : Nat) → Walk R (s 0) (s n)
  | 0 => .stay _
  | n + 1 => (tour s w n).append (w n)

theorem back_append (p : Walk R a b) (q : Walk R b c) (ms : List (Meter R)) :
    bill ms (p.append q).back = bill ms p.back + bill ms q.back := by
  have h1 := bill_back ms (p.append q)
  have h2 := bill_back ms p
  have h3 := bill_back ms q
  have h4 := bill_append ms p q
  have h5 : ∀ ms : List (Meter R), drift ms (p.append q) = drift ms p + drift ms q := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have e : net m.dial (p.append q) = net m.dial p + net m.dial q := by
        rw [← rise_fall, ← rise_fall, ← rise_fall, rise_append, fall_append]
        omega
      simp only [drift, ih, e, Int.mul_add]
      omega
  rw [h5] at h1
  omega

/-- The same walk, when its end has a second name. -/
def rename (e : b = c) (p : Walk R a b) : Walk R a c := e ▸ p

theorem bill_rename (ms : List (Meter R)) (e : b = c) (p : Walk R a b) :
    bill ms (rename e p) = bill ms p ∧ bill ms (rename e p).back = bill ms p.back := by
  subst e
  exact ⟨rfl, rfl⟩

/-- **No one-way ring on dials either, if the ring is filled.** Here the meters may be dials that go
around. Let each step forward have a walk that costs at most `p`, and let the tour of these walks
shrink to a point. If every step back costs at least `q`, then `q` is at most `p`. -/
theorem no_filled_ring (ms : List (Meter R)) (s : Nat → V) (w : ∀ i, Walk R (s i) (s (i + 1)))
    {n p q : Nat} (pos : 0 < n) (closed : s n = s 0)
    (filled : Deform (rename closed (tour s w n)) (.stay _))
    (forward : ∀ i, i < n → bill ms (w i) ≤ p)
    (backward : ∀ i, i < n → q ≤ price ms (s (i + 1)) (s i)) : q ≤ p := by
  have there : ∀ m, bill ms (tour s w m) = sum (fun i => bill ms (w i)) m := by
    intro m
    induction m with
    | zero => exact bill_stay ms _
    | succ m ih => simp only [tour, bill_append, ih, sum]
  have back : ∀ m, bill ms (tour s w m).back = sum (fun i => bill ms (w i).back) m := by
    intro m
    induction m with
    | zero => exact bill_stay ms _
    | succ m ih => simp only [tour, back_append, ih, sum]
  have h := filled_loop ms filled
  rw [(bill_rename ms closed _).1, (bill_rename ms closed _).2, there, back] at h
  have h1 := sum_le n forward
  have h2 := sum_ge (f := fun i => bill ms (w i).back) n fun i hi =>
    Nat.le_trans (backward i hi) (price_le ms (w i).back)
  exact Nat.le_of_mul_le_mul_left (by omega : n * q ≤ n * p) pos

/-- In a region without a hole every ring is filled. -/
theorem no_ring_without_hole (ms : List (Meter R)) (sc : SimplyConnected R) (s : Nat → V)
    {n p q : Nat} (pos : 0 < n) (closed : s n = s 0)
    (forward : ∀ i, i < n → price ms (s i) (s (i + 1)) ≤ p)
    (backward : ∀ i, i < n → q ≤ price ms (s (i + 1)) (s i)) : q ≤ p := by
  have best : ∀ i, ∃ w : Walk R (s i) (s (i + 1)), bill ms w = price ms (s i) (s (i + 1)) :=
    fun i => let ⟨w⟩ := sc.joined (s i) (s (i + 1)); (price_spec ms w).1
  refine no_filled_ring ms s (fun i => Classical.choose (best i)) pos closed (sc.contract _ _)
    (fun i hi => ?_) backward
  rw [Classical.choose_spec (best i)]
  exact forward i hi

/-! ### One reading: a symmetric distance and a potential -/

theorem rise_add_fall (f : V → Int) (p : Walk R a b) :
    rise (reading R f) p + fall (reading R f) p = travel f p := by
  induction p with
  | stay _ => rfl
  | @step a b c _ p ih =>
    have e : (f b - f a).toNat + (- (f b - f a)).toNat = (f a - f b).natAbs := by
      have h1 := toNat_cases (f b - f a)
      have h2 := toNat_cases (- (f b - f a))
      omega
    simp only [rise, fall, travel, ← ih, ← e]
    show (f b - f a).toNat + _ + ((- (f b - f a)).toNat + _) = _
    omega

/-- The least price of one reading with its own prices up and down. -/
noncomputable abbrev cost (R : Region V) (g : Gauge V) (x y : V) : Nat := price [g.meter R] x y

theorem bill_split (g : Gauge V) (p : Walk R a b) : (2 * bill [g.meter R] p : Int) =
    ((g.up + g.down) * travel g.height p : Nat) +
      ((g.up : Int) - g.down) * (g.height b - g.height a) := by
  have h1 := rise_add_fall g.height p
  have h2 := rise_fall (reading R g.height) p
  rw [net_reading] at h2
  rw [← h1, ← h2]
  simp only [bill, Meter.bill, Gauge.meter, Int.ofNat_add, Int.ofNat_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_add, Int.add_mul]
  omega

/-- **The split.** Twice the least price is the symmetric travel distance times the sum of the two
prices, plus a potential difference times their difference. -/
theorem cost_split (g : Gauge V) (some : Nonempty (Walk R x y)) : (2 * cost R g x y : Int) =
    ((g.up + g.down) * D R g.height x y : Nat) +
      ((g.up : Int) - g.down) * (g.height y - g.height x) := by
  obtain ⟨p⟩ := some
  obtain ⟨⟨q, hq⟩, _⟩ := price_spec [g.meter R] p
  obtain ⟨⟨r, hr⟩, low⟩ := D_spec (f := g.height) p
  have h1 := bill_split g q
  have h2 := bill_split g r
  have h3 := price_le [g.meter R] r
  have h4 := Nat.mul_le_mul_left (g.up + g.down) (low q)
  rw [hq] at h1
  rw [hr] at h2
  show (2 * price [g.meter R] x y : Int) = _
  omega

/-- There and back costs the symmetric distance times the sum of the two prices. -/
theorem round_trip (g : Gauge V) (some : Nonempty (Walk R x y)) :
    cost R g x y + cost R g y x = (g.up + g.down) * D R g.height x y := by
  have h1 := cost_split g some
  have h2 := cost_split g (some.elim fun p => ⟨p.back⟩ : Nonempty (Walk R y x))
  have e : D R g.height y x = D R g.height x y := by
    obtain ⟨p⟩ := some
    obtain ⟨⟨q, hq⟩, low⟩ := D_spec (f := g.height) p
    obtain ⟨⟨r, hr⟩, low'⟩ := D_spec (f := g.height) p.back
    have l := low r.back
    have l' := low' q.back
    rw [travel_back] at l l'
    omega
  rw [e] at h2
  simp only [Int.mul_sub] at h1 h2
  omega

/-- **The four-point limit.** In a region without a hole the round trips priced by one reading obey
the same inequality as its travel, for all prices up and down. -/
theorem four_round_trips (g : Gauge V) (sc : SimplyConnected R) (slow : Slow R g.height)
    (x y z w : V) :
    let T := fun a b => cost R g a b + cost R g b a
    T x z + T y w ≤ max (T x y + T z w) (T y z + T x w) := by
  simp only [round_trip g (sc.joined _ _), ← Nat.mul_add]
  have h := four_point sc slow x y z w
  rcases Nat.le_total (D R g.height x y + D R g.height z w) (D R g.height y z + D R g.height x w)
    with le | le
  · rw [Nat.max_eq_right le] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_max_right _ _)
  · rw [Nat.max_eq_left le] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_max_left _ _)

/-- What a command costs: `p` to use it, `q` to take it back. -/
def toll (p q : Nat) : Bool → Bool → Nat
  | false, true => p
  | true, false => q
  | _, _ => 0

/-- The price between two states of two commands that commute, each used at most once. -/
def square (p q p' q' : Nat) (s t : State) : Nat := toll p q s.1 t.1 + toll p' q' s.2 t.2

/-- **The filled square.** Two commands commute, each can be used once, and each costs something to
use or to take back. In a region without a hole no single reading shows these prices, whatever it
charges for up and down. -/
theorem square_no_gauge (g : Gauge V) (sc : SimplyConnected R) (slow : Slow R g.height)
    (seat : State → V) {p q p' q' : Nat} (first : 0 < p + q) (second : 0 < p' + q') :
    ¬ ∀ s t, cost R g (seat s) (seat t) = square p q p' q' s t := by
  intro h
  have key := four_round_trips g sc slow (seat (false, false)) (seat (true, false))
    (seat (true, true)) (seat (false, true))
  simp only [h, square, toll] at key
  omega

/-! ### Two readings are enough for the square -/

/-- A reading charges at least for the difference of its two end values. -/
theorem bill_low (g : Gauge V) (p : Walk R a b) :
    g.up * (g.height b - g.height a).toNat + g.down * (g.height a - g.height b).toNat ≤
      (g.meter R).bill p := by
  have h := rise_fall (reading R g.height) p
  rw [net_reading] at h
  have h1 := toNat_cases (g.height b - g.height a)
  have h2 := toNat_cases (g.height a - g.height b)
  have e1 : (g.height b - g.height a).toNat ≤ rise (reading R g.height) p := by omega
  have e2 : (g.height a - g.height b).toNat ≤ fall (reading R g.height) p := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)

/-- It charges no more if the walk has no detour. -/
theorem bill_tight (g : Gauge V) (p : Walk R a b)
    (h : travel g.height p = (g.height a - g.height b).natAbs) : (g.meter R).bill p =
      g.up * (g.height b - g.height a).toNat + g.down * (g.height a - g.height b).toNat := by
  have h1 := rise_fall (reading R g.height) p
  have h2 := rise_add_fall g.height p
  have h3 := toNat_cases (g.height b - g.height a)
  have h4 := toNat_cases (g.height a - g.height b)
  rw [net_reading] at h1
  have e1 : rise (reading R g.height) p = (g.height b - g.height a).toNat := by omega
  have e2 : fall (reading R g.height) p = (g.height a - g.height b).toNat := by omega
  show g.up * rise (reading R g.height) p + g.down * fall (reading R g.height) p = _
  rw [e1, e2]

/-- On the filled square of ScalarMeter.lean one reading for each command shows all the prices. -/
theorem two_gauges (p q p' q' : Nat) (s t : State) :
    price [Gauge.meter (cone rim) ⟨meterA, p, q⟩, Gauge.meter (cone rim) ⟨meterB, p', q'⟩]
      (some s) (some t) = square p q p' q' s t := by
  have charge : p * (meterA (some t) - meterA (some s)).toNat +
        q * (meterA (some s) - meterA (some t)).toNat +
      (p' * (meterB (some t) - meterB (some s)).toNat +
        q' * (meterB (some s) - meterB (some t)).toNat) = square p q p' q' s t := by
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;>
      simp [square, toll, meterA, meterB] <;> rfl
  obtain ⟨w, ha, hb⟩ := two_step s t
  have gapA : (meterA (some s) - meterA (some t)).natAbs = (if s.1 = t.1 then 0 else 1) := by
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;> rfl
  have gapB : (meterB (some s) - meterB (some t)).natAbs = (if s.2 = t.2 then 0 else 1) := by
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;> rfl
  rw [← charge]
  refine price_eq _ w ?_ fun r => ?_
  · show Meter.bill _ w + (Meter.bill _ w + 0) = _
    rw [bill_tight ⟨meterA, p, q⟩ w (ha.trans gapA.symm),
      bill_tight ⟨meterB, p', q'⟩ w (hb.trans gapB.symm), Nat.add_zero]
  · show _ ≤ Meter.bill _ r + (Meter.bill _ r + 0)
    have h1 := bill_low (R := cone rim) ⟨meterA, p, q⟩ r
    have h2 := bill_low (R := cone rim) ⟨meterB, p', q'⟩ r
    exact Nat.add_le_add h1 h2

/-! ### An open ring has a one-way counter -/

/-- Vertex `j` comes right after vertex `i` on the ring. -/
def Next (n : Nat) (i j : Fin n) : Prop := i.val + 1 = j.val ∨ (j.val = 0 ∧ i.val + 1 = n)

instance (n : Nat) (i j : Fin n) : Decidable (Next n i j) := by unfold Next; infer_instance

/-- The dial counts one tick forward for every step ahead and one tick back for every step back. -/
def counter (n : Nat) (three : 3 ≤ n) : Meter (ring n) where
  dial :=
    { turn := fun i j => if Next n i j then 1 else -1
      back := by
        intro i j h
        have h' : i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := h
        have hi := i.isLt
        have hj := j.isLt
        by_cases e : Next n i j
        · have : ¬ Next n j i := by unfold Next at e ⊢; omega
          simp only [e, this, if_true, if_false]
        · have : Next n j i := by unfold Next at e ⊢; omega
          simp only [e, this, if_true, if_false]
          rfl
      face := fun h => h.elim }
  up := 1
  down := n - 1

/-- The number of steps ahead from `i` to `j`. -/
def ahead (n i j : Nat) : Nat := if i ≤ j then j - i else n - i + j

theorem ahead_low {n : Nat} (three : 3 ≤ n) {i j : Fin n} (p : Walk (ring n) i j) :
    ahead n i j ≤ bill [counter n three] p := by
  induction p with
  | stay _ => unfold ahead; split <;> omega
  | @step a b c h p ih =>
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have short : ahead n a c ≤ n - 1 := by unfold ahead; split <;> omega
    have e : bill [counter n three] (.step h p) =
        (if Next n a b then 1 else n - 1) + bill [counter n three] p := by
      show 1 * ((if Next n a b then (1 : Int) else -1).toNat + _) +
        (n - 1) * ((- if Next n a b then (1 : Int) else -1).toNat + _) + 0 =
        _ + (1 * _ + (n - 1) * _ + 0)
      split
      · simp only [show (1 : Int).toNat = 1 from rfl, show (-1 : Int).toNat = 0 from rfl]
        rw [Nat.zero_add]
        omega
      · simp only [show (- (-1) : Int).toNat = 1 from rfl, show (-1 : Int).toNat = 0 from rfl]
        rw [Nat.mul_add (n - 1) 1]
        omega
    rw [e]
    by_cases f : Next n a b
    · rw [if_pos f]
      unfold Next at f
      unfold ahead at ih ⊢
      split at ih <;> split <;> omega
    · rw [if_neg f]
      omega

theorem ahead_walk {n : Nat} (three : 3 ≤ n) : ∀ (k : Nat) (i j : Fin n), ahead n i j = k →
    ∃ p : Walk (ring n) i j, bill [counter n three] p = k
  | 0, i, j, h => by
    have hi := i.isLt
    have hj := j.isLt
    have : i = j := Fin.ext (by unfold ahead at h; split at h <;> omega)
    subst this
    exact ⟨.stay i, bill_stay _ _⟩
  | k + 1, i, j, h => by
    have hi := i.isLt
    have hj := j.isLt
    obtain ⟨m, next⟩ : ∃ m : Fin n, Next n i m := by
      by_cases last : i.val + 1 = n
      · exact ⟨⟨0, by omega⟩, .inr ⟨rfl, last⟩⟩
      · exact ⟨⟨i.val + 1, by omega⟩, .inl rfl⟩
    have less : ahead n m j = k := by
      have hm := m.isLt
      unfold Next at next
      unfold ahead at h ⊢
      split at h <;> split <;> omega
    obtain ⟨p, hp⟩ := ahead_walk three k m j less
    have edge : (ring n).Adj i m := next.elim .inl fun h => .inr (.inr (.inr h))
    refine ⟨.step edge p, ?_⟩
    rw [← hp]
    show 1 * ((if Next n i m then (1 : Int) else -1).toNat + _) +
      (n - 1) * ((- if Next n i m then (1 : Int) else -1).toNat + _) + 0 = 1 * _ + (n - 1) * _ + 0 + 1
    rw [if_pos next]
    simp only [show (1 : Int).toNat = 1 from rfl, show (-1 : Int).toNat = 0 from rfl]
    rw [Nat.zero_add]
    omega

/-- **The open ring.** A dial that charges 1 for a tick forward and `n - 1` for a tick back shows
the one-way distances on a ring of `n` states exactly, if the ring is not filled. -/
theorem open_ring {n : Nat} (three : 3 ≤ n) (i j : Fin n) :
    price [counter n three] i j = ahead n i j := by
  obtain ⟨p, hp⟩ := ahead_walk three _ i j rfl
  exact price_eq _ p hp (ahead_low three)

/-- **The filled ring.** Fill the same ring from a centre. Then no collection of meters, with dials
or without, shows the one-way distances. -/
theorem filled_ring {n : Nat} (three : 3 ≤ n) (ms : List (Meter (cone (ring n)))) :
    ¬ ∀ i j : Fin n, price ms (some i) (some j) = ahead n i j := by
  intro h
  have pos : 0 < n := by omega
  let s : Nat → Option (Fin n) := fun k => some ⟨k % n, Nat.mod_lt _ pos⟩
  have step : ∀ k, k < n → k % n = k ∧ ((k + 1) % n = k + 1 ∧ k + 1 < n ∨ (k + 1) % n = 0 ∧ k + 1 = n) := by
    intro k hk
    refine ⟨Nat.mod_eq_of_lt hk, ?_⟩
    by_cases e : k + 1 = n
    · exact .inr ⟨by rw [e, Nat.mod_self], e⟩
    · exact .inl ⟨Nat.mod_eq_of_lt (by omega), by omega⟩
  have := no_ring_without_hole ms (cone_simply_connected (ring n)) s (p := 1) (q := n - 1) pos
    (by simp only [s, Nat.mod_self, Nat.zero_mod])
    (fun k hk => by
      obtain ⟨e, f⟩ := step k hk
      rw [h]
      show ahead n (k % n) ((k + 1) % n) ≤ 1
      unfold ahead
      split <;> omega)
    (fun k hk => by
      obtain ⟨e, f⟩ := step k hk
      rw [h]
      show n - 1 ≤ ahead n ((k + 1) % n) (k % n)
      unfold ahead
      split <;> omega)
  omega

/-! ### Examples -/

/-- A one-way ring of three commands. A step ahead costs 1 and a step back costs 2. -/
example : price [counter 3 (by decide)] 0 1 = 1 ∧ price [counter 3 (by decide)] 1 0 = 2 :=
  ⟨open_ring _ 0 1, open_ring _ 1 0⟩

/-- On the filled square no reading charges 2 for using a command and 5 for taking it back. -/
example (f : Option State → Int) (slow : Slow (cone rim) f) (up down : Nat) :
    ¬ ∀ s t : State, cost (cone rim) ⟨f, up, down⟩ (some s) (some t) = square 2 5 2 5 s t :=
  square_no_gauge ⟨f, up, down⟩ (cone_simply_connected rim) slow some (by decide) (by decide)

/-- Two readings do. -/
example : price [Gauge.meter (cone rim) ⟨meterA, 2, 5⟩, Gauge.meter (cone rim) ⟨meterB, 2, 5⟩]
    (some (true, false)) (some (false, true)) = 7 := two_gauges 2 5 2 5 _ _

end DirectedPrice

#print axioms DirectedPrice.cost_split
#print axioms DirectedPrice.round_trip
#print axioms DirectedPrice.four_round_trips
#print axioms DirectedPrice.square_no_gauge
#print axioms DirectedPrice.two_gauges
#print axioms DirectedPrice.there_and_back
#print axioms DirectedPrice.three_seats
#print axioms DirectedPrice.no_one_way_ring
#print axioms DirectedPrice.equal_rates
#print axioms DirectedPrice.filled_loop
#print axioms DirectedPrice.no_filled_ring
#print axioms DirectedPrice.no_ring_without_hole
#print axioms DirectedPrice.filled_ring
#print axioms DirectedPrice.open_ring
