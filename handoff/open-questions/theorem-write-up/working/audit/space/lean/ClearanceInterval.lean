-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# When a little more room changes nothing

Parts slide and never turn. A clearance is the gap left between two parts that would touch in the
ideal drawing. This file proves, for two kinds of puzzles, that every position at a safe clearance
has one direction of motion that opens all touching faces at once. That is the test which, in
`research/universal/clearance_critical.md`, keeps the shape of the whole position space.

**Parts made of unit cubes.** A cell is `N` units wide and every contact has a gap of `r` units.
Let there be `k` moving parts with `(k + 1) * r < N`.
* `opening`: from every legal position a straight motion leads to a whole arrangement. All
  positions on the way are legal, the fixed parts stay, and every touching pair of faces moves
  apart at a speed of at least `r` units per full trip.
* `same_demands`: a family of demands "this cube stays on that side of that cube" can be met with
  gaps exactly when it can be met by whole places without gaps. So the ideal puzzle and the
  printed puzzle have the same pattern of rooms and of common walls between rooms.

**Blocks of any sizes in a box.** Along one axis the box is `W` units long and block `i` is `w i`
units long.
* `row_opens`: if no set of blocks has total length exactly `W`, every position has a direction
  that opens all faces that touch along this axis.
* `row_jams`: if the blocks of a list have total length exactly `W` and stand in a row from wall to
  wall, no direction opens all their contacts.

So blocks in a box can change their behaviour only at sizes where some blocks exactly fill a row.

Places are whole numbers of units, and a unit can be as small as you like. So all rational places
are covered. Real places follow by rounding them down to whole units: if `N` and `r` are whole
numbers of units, rounding keeps every demand and every contact.

The shift in `good_shift` is the one of `GridMotion.lean`, which proves that the same small gaps do
not change what can be reached. Here it gives the direction of motion, which says more: loops and
holes of the position space survive too. That last step is a written proof in the note and is not
part of this file. Turning is not covered.
-/

namespace ClearanceInterval

/-! ## Parts made of unit cubes -/

section Cubes

variable {P A : Type}

/-- A list that contains all numbers below `n` has at least `n` entries. -/
theorem many : ∀ (n : Nat) (l : List Nat), (∀ i, i < n → i ∈ l) → n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, l, h => by
    have m := h n (by omega)
    have r := many n (l.erase n) fun i k => (List.mem_erase_of_ne (by omega)).2 (h i (by omega))
    rw [List.length_erase_of_mem m] at r
    have := List.length_pos_of_mem m
    omega

open Classical in
/-- If every part spoils at most one number, then some number up to the number of parts is good. -/
theorem spare (l : List P) (Bad : P → Nat → Prop) (one : ∀ p i j, Bad p i → Bad p j → i = j) :
    ∃ i, i ≤ l.length ∧ ∀ p, p ∈ l → ¬ Bad p i := by
  refine Classical.byContradiction fun no => ?_
  have r := many (l.length + 1) (l.map fun p => if h : ∃ i, Bad p i then choose h else 0) ?_
  · rw [List.length_map] at r
    omega
  · intro i hi
    obtain ⟨p, hp, bad⟩ : ∃ p, p ∈ l ∧ Bad p i := Classical.byContradiction fun c =>
      no ⟨i, by omega, fun p hp bad => c ⟨p, hp, bad⟩⟩
    refine List.mem_map.2 ⟨p, hp, ?_⟩
    have h : ∃ i, Bad p i := ⟨i, bad⟩
    rw [dif_pos h]
    exact one p _ _ (choose_spec h) bad

/-- Two shifts that are both spoiled by one part would be a whole cell apart. -/
theorem spoil {N r F : Int} {k i j : Nat} (nonneg : 0 ≤ r) (small : (k + 1 : Int) * r < N)
    (ij : i < j) (jk : j ≤ k) {q q' : Int} (h : F + i * r < N * q) (h' : N * q ≤ F + i * r + r)
    (u : F + j * r < N * q') (u' : N * q' ≤ F + j * r + r) : False := by
  have a : ((i : Int) + 1) * r ≤ j * r := Int.mul_le_mul_of_nonneg_right (by omega) nonneg
  have b : (j : Int) * r ≤ k * r := Int.mul_le_mul_of_nonneg_right (by omega) nonneg
  have c : 0 ≤ (i : Int) * r := Int.mul_nonneg (by omega) nonneg
  rw [Int.add_mul, Int.one_mul] at a small
  have l : q < q' := Int.lt_of_mul_lt_mul_left (by omega : N * q < N * q') (by omega)
  have m : N * (q + 1) ≤ N * q' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add] at m
  omega

/-- **A good shift.** Along one axis, `k` parts stand anywhere and all others at whole places. If
`(k + 1) * r < N`, some shift `s` puts no part less than `r` units before the end of its cell. -/
theorem good_shift {movers : List P} {N r : Int} (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < N) {x : P → Int}
    (seat : ∀ p, p ∉ movers → ∃ c, x p = N * c) :
    ∃ s, 0 ≤ s ∧ s + r < N ∧ ∀ p q, N * q ≤ x p + s + r → N * q ≤ x p + s := by
  obtain ⟨i, hi, free⟩ := spare movers (fun p i => i ≤ movers.length ∧
    ∃ q, x p + i * r < N * q ∧ N * q ≤ x p + i * r + r) (by
      rintro p i j ⟨hi, q, h, h'⟩ ⟨hj, q', u, u'⟩
      rcases Nat.lt_trichotomy i j with c | c | c
      · exact (spoil nonneg small c hj h h' u u').elim
      · exact c
      · exact (spoil nonneg small c hi u u' h h').elim)
  have low : 0 ≤ (i : Int) * r := Int.mul_nonneg (by omega) nonneg
  have high : (i : Int) * r ≤ movers.length * r :=
    Int.mul_le_mul_of_nonneg_right (by omega) nonneg
  rw [Int.add_mul, Int.one_mul] at small
  refine ⟨i * r, low, by omega, fun p q h => ?_⟩
  by_cases m : p ∈ movers
  · exact Classical.byContradiction fun c => free p m ⟨hi, q, by omega, h⟩
  · obtain ⟨c, e⟩ := seat p m
    rw [e] at h ⊢
    have b : N * q < N * (c + 1) := by
      rw [Int.mul_add]
      omega
    have b := Int.lt_of_mul_lt_mul_left b (by omega)
    have b : N * q ≤ N * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **Whole places for one axis.** They meet every demand that the given places meet up to the gap.
One choice of whole places serves all demands at once. -/
theorem whole_places {movers : List P} {N r : Int} (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < N) {x : P → Int}
    (seat : ∀ p, p ∉ movers → ∃ c, x p = N * c) :
    ∃ y : P → Int, (∀ p, p ∉ movers → N * y p = x p) ∧
      ∀ i j m, x i + (N * m - r) ≤ x j → y i + m ≤ y j := by
  obtain ⟨s, low, high, good⟩ := good_shift nonneg small seat
  have pos : 0 < N := by omega
  refine ⟨fun p => (x p + s) / N, fun p hp => ?_, fun i j m h => ?_⟩
  · obtain ⟨c, e⟩ := seat p hp
    show N * ((x p + s) / N) = x p
    rw [e, Int.add_comm, Int.add_mul_ediv_left _ _ (by omega : N ≠ 0),
      Int.ediv_eq_zero_of_lt low (by omega), Int.zero_add]
  · show (x i + s) / N + m ≤ (x j + s) / N
    have d := Int.mul_ediv_self_le (x := x i + s) (k := N) (by omega)
    rw [Int.le_ediv_iff_mul_le pos, Int.mul_comm]
    refine good j _ ?_
    rw [Int.mul_add]
    omega

/-- The demand "along axis `a` part `q` stays at least `m` cells ahead of part `p`", with a gap of
`r` units. `N * m - r` is the distance at which the two faces touch. -/
def Meets (N r : Int) (x : P → A → Int) (p q : P) (a : A) (m : Int) : Prop :=
  x p a + (N * m - r) ≤ x q a

/-- The two faces of this demand touch. -/
def Touch (N r : Int) (x : P → A → Int) (p q : P) (a : A) (m : Int) : Prop :=
  x p a + (N * m - r) = x q a

/-- Solids made of unit cubes, trimmed so that every contact has a gap of `r` units. Any two cubes
of different parts are apart along some axis. `shape p c` says that part `p` has the cube `c`. -/
def Legal (shape : P → (A → Int) → Prop) (N r : Int) (x : P → A → Int) : Prop :=
  ∀ p q, p ≠ q → ∀ c d, shape p c → shape q d →
    ∃ a, Meets N r x p q a (c a + 1 - d a) ∨ Meets N r x q p a (d a + 1 - c a)

/-- The place after `t` of `n` equal pieces of the straight trip from `x` to the whole places `y`.
To stay with whole numbers all lengths are multiplied by `n`. -/
def trip (N : Int) (x y : P → A → Int) (n t : Int) : P → A → Int :=
  fun p a => (n - t) * x p a + t * (N * y p a)

theorem trip_meets {N r : Int} (nonneg : 0 ≤ r) {x y : P → A → Int} {p q : P} {a : A} {m n t : Int}
    (h : Meets N r x p q a m) (h' : y p a + m ≤ y q a) (pos : 0 ≤ N) (ht : 0 ≤ t) (tn : t ≤ n) :
    Meets (n * N) (n * r) (trip N x y n t) p q a m := by
  show (n - t) * x p a + t * (N * y p a) + (n * N * m - n * r) ≤
    (n - t) * x q a + t * (N * y q a)
  have u := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ n - t)
  have v := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h' pos) ht
  have w : 0 ≤ t * r := Int.mul_nonneg ht nonneg
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, ← Int.mul_assoc] at u v ⊢
  omega

/-- **Every position of a printed cube puzzle opens.** Let the parts outside the list `movers` be
fixed at whole places, and let one gap for every moving part and one more add up to less than a
cell. Then every legal position `x` has a whole arrangement `y` such that

* the fixed parts do not move,
* `y` is legal without any gap,
* every position on the straight trip from `x` to `y` is legal with the gap,
* every pair of touching faces moves apart, by at least `r` units during the trip. -/
theorem opening {shape : P → (A → Int) → Prop} {movers : List P} {N r : Int} (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < N) {x : P → A → Int}
    (seat : ∀ p, p ∉ movers → ∀ a, ∃ c, x p a = N * c) (ok : Legal shape N r x) :
    ∃ y : P → A → Int, (∀ p, p ∉ movers → ∀ a, N * y p a = x p a) ∧
      Legal shape 1 0 y ∧
      (∀ n t, 0 ≤ t → t ≤ n → Legal shape (n * N) (n * r) (trip N x y n t)) ∧
      ∀ p q a m, Touch N r x p q a m →
        r ≤ (N * y q a - x q a) - (N * y p a - x p a) := by
  have each := fun a => whole_places (x := fun p => x p a) nonneg small fun p hp => seat p hp a
  have pos : 0 ≤ N := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega
  refine ⟨fun p a => Classical.choose (each a) p, fun p hp a => (Classical.choose_spec (each a)).1 p hp,
    fun p q ne c d hc hd => ?_, fun n t ht tn p q ne c d hc hd => ?_, fun p q a m h => ?_⟩
  · obtain ⟨a, h | h⟩ := ok p q ne c d hc hd
    · have := (Classical.choose_spec (each a)).2 _ _ _ h
      exact ⟨a, Or.inl (by
        show Classical.choose (each a) p + (1 * (c a + 1 - d a) - 0) ≤ Classical.choose (each a) q
        omega)⟩
    · have := (Classical.choose_spec (each a)).2 _ _ _ h
      exact ⟨a, Or.inr (by
        show Classical.choose (each a) q + (1 * (d a + 1 - c a) - 0) ≤ Classical.choose (each a) p
        omega)⟩
  · obtain ⟨a, h | h⟩ := ok p q ne c d hc hd
    · exact ⟨a, Or.inl (trip_meets nonneg h ((Classical.choose_spec (each a)).2 _ _ _ h) pos ht tn)⟩
    · exact ⟨a, Or.inr (trip_meets nonneg h ((Classical.choose_spec (each a)).2 _ _ _ h) pos ht tn)⟩
  · have e : x p a + (N * m - r) = x q a := h
    have u := Int.mul_le_mul_of_nonneg_left
      ((Classical.choose_spec (each a)).2 p q m (by show x p a + _ ≤ x q a; omega)) pos
    rw [Int.mul_add] at u
    show r ≤ (N * Classical.choose (each a) q - x q a) - (N * Classical.choose (each a) p - x p a)
    omega

/-- **The same demands can be met together.** Take any family `D` of demands. Some places meet all
of them with a gap of `r` units exactly when some whole places meet all of them without a gap. The
fixed parts stand at the given whole places `g` in both. -/
theorem same_demands {movers : List P} {N r : Int} (nonneg : 0 ≤ r)
    (small : (movers.length + 1 : Int) * r < N) (g : P → A → Int)
    (D : P → P → A → Int → Prop) :
    (∃ x : P → A → Int, (∀ p, p ∉ movers → ∀ a, x p a = N * g p a) ∧
      ∀ p q a m, D p q a m → Meets N r x p q a m) ↔
    ∃ y : P → A → Int, (∀ p, p ∉ movers → ∀ a, y p a = g p a) ∧
      ∀ p q a m, D p q a m → Meets 1 0 y p q a m := by
  have pos : 0 < N := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ movers.length + 1) nonneg
    omega
  constructor
  · rintro ⟨x, seat, ok⟩
    have each := fun a => whole_places (x := fun p => x p a) nonneg small
      fun p hp => ⟨g p a, seat p hp a⟩
    refine ⟨fun p a => Classical.choose (each a) p, fun p hp a => ?_, fun p q a m h => ?_⟩
    · have := (Classical.choose_spec (each a)).1 p hp
      exact Int.eq_of_mul_eq_mul_left (by omega) (this.trans (seat p hp a))
    · have := (Classical.choose_spec (each a)).2 p q m (ok p q a m h)
      show Classical.choose (each a) p + (1 * m - 0) ≤ Classical.choose (each a) q
      omega
  · rintro ⟨y, seat, ok⟩
    refine ⟨fun p a => N * y p a, fun p hp a => by
      show N * y p a = N * g p a
      rw [seat p hp a], fun p q a m h => ?_⟩
    have h : y p a + (1 * m - 0) ≤ y q a := ok p q a m h
    have u := Int.mul_le_mul_of_nonneg_left (by omega : y p a + m ≤ y q a) (by omega : 0 ≤ N)
    rw [Int.mul_add] at u
    show N * y p a + (N * m - r) ≤ N * y q a
    omega

end Cubes

/-! ## Blocks of any sizes in a box -/

section Rows

variable {P : Type}

/-- The total length of a list of blocks. -/
def total (w : P → Int) : List P → Int
  | [] => 0
  | p :: l => w p + total w l

/-- The list, read from its last entry to its first, is a row of touching blocks that begins at the
left wall. `x p` is the place of the left end of block `p`. -/
def Row (x w : P → Int) : List P → Prop
  | [] => False
  | [p] => x p = 0
  | p :: q :: l => x q + w q = x p ∧ Row x w (q :: l)

/-- The head of a row stands as far from the wall as the blocks behind it are long. -/
theorem Row.place {x w : P → Int} : ∀ {p : P} {l : List P}, Row x w (p :: l) → x p = total w l
  | _, [], h => h
  | _, q :: l, h => by
    have := Row.place h.2
    have e := h.1
    show _ = w q + total w l
    omega

/-- All blocks behind the head of a row stand strictly further left. -/
theorem Row.behind {x w : P → Int} (pos : ∀ p, 0 < w p) :
    ∀ {p : P} {l : List P}, Row x w (p :: l) → ∀ q, q ∈ l → x q < x p
  | _, [], _, _, m => nomatch m
  | p, q :: l, h, u, m => by
    have e := h.1
    have := pos q
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := Row.behind pos h.2 u m
      omega

/-- No block occurs twice in a row. -/
theorem Row.nodup {x w : P → Int} (pos : ∀ p, 0 < w p) :
    ∀ {l : List P}, Row x w l → l.Nodup
  | [], h => h.elim
  | [_], _ => List.nodup_cons.2 ⟨nofun, List.nodup_nil⟩
  | p :: q :: l, h =>
    List.nodup_cons.2 ⟨fun m => by
      have := Row.behind pos h p m
      omega, Row.nodup pos h.2⟩

/-- **If no set of blocks exactly fills the box along an axis, every position opens along it.**
Blocks that the left wall could push move right, all others move left. -/
theorem row_opens {x w : P → Int} {W : Int} (pos : ∀ p, 0 < w p)
    (inside : ∀ p, 0 ≤ x p ∧ x p + w p ≤ W)
    (never : ∀ l : List P, l.Nodup → total w l = W → l = []) :
    ∃ v : P → Int, (∀ p, x p = 0 → 0 < v p) ∧ (∀ p, x p + w p = W → v p < 0) ∧
      ∀ p q, x p + w p = x q → v p < v q := by
  have step : ∀ p q, x p + w p = x q → (∃ l, Row x w (p :: l)) → ∃ l, Row x w (q :: l) :=
    fun p q e ⟨l, h⟩ => ⟨p :: l, e, h⟩
  have far : ∀ p l, Row x w (p :: l) → x p + w p ≠ W := fun p l h e => by
    have a := h.place
    have := never (p :: l) (Row.nodup pos h) (by show w p + total w l = W; omega)
    exact nomatch this
  refine ⟨fun p => open Classical in if ∃ l, Row x w (p :: l) then x p + 1 else x p - W - 1,
    fun p e => ?_, fun p e => ?_, fun p q e => ?_⟩
  · have h : ∃ l, Row x w (p :: l) := ⟨[], e⟩
    simp only [if_pos h]
    omega
  · have h : ¬ ∃ l, Row x w (p :: l) := fun ⟨l, h⟩ => far p l h e
    have := pos p
    simp only [if_neg h]
    omega
  · have a := pos p
    have b := inside p
    have _ := inside q
    by_cases h : ∃ l, Row x w (p :: l)
    · simp only [if_pos h, if_pos (step p q e h)]
      omega
    · by_cases h' : ∃ l, Row x w (q :: l)
      · simp only [if_neg h, if_pos h']
        omega
      · simp only [if_neg h, if_neg h']
        omega

/-- **A full row is jammed.** If a row of touching blocks reaches from wall to wall, no direction
opens both walls and every contact in the row. -/
theorem row_jams {x w : P → Int} {W : Int} {p : P} {l : List P} (row : Row x w (p :: l))
    (full : x p + w p = W) :
    ¬ ∃ v : P → Int, (∀ p, x p = 0 → 0 < v p) ∧ (∀ p, x p + w p = W → v p < 0) ∧
      ∀ p q, x p + w p = x q → v p < v q := by
  rintro ⟨v, left, right, apart⟩
  have ahead : ∀ (l : List P) (p : P), Row x w (p :: l) → 0 < v p := by
    intro l
    induction l with
    | nil => exact fun p h => left p h
    | cons q l ih =>
      intro p h
      have a := ih q h.2
      have b := apart q p h.1
      omega
  have a := ahead l p row
  have b := right p full
  omega

/-- A list of blocks can be put into a row. So a set of blocks with total length `W` does reach a
jammed position, as long as nothing else is in the way. -/
theorem row_exists [DecidableEq P] {w : P → Int} :
    ∀ l : List P, l.Nodup → l ≠ [] → ∃ x : P → Int, Row x w l
  | [], _, h => absurd rfl h
  | [p], _, _ => ⟨fun _ => 0, rfl⟩
  | p :: q :: l, nd, _ => by
    obtain ⟨x, h⟩ := row_exists (q :: l) (List.nodup_cons.1 nd).2 (by simp)
    have fresh := (List.nodup_cons.1 nd).1
    refine ⟨fun u => if u = p then x q + w q else x u, ?_, ?_⟩
    · have ne : q ≠ p := fun e => fresh (e ▸ List.mem_cons_self _ _)
      simp only [if_neg ne, if_pos]
    · have keep : ∀ m : List P, p ∉ m → Row x w m →
          Row (fun u => if u = p then x q + w q else x u) w m := by
        intro m
        induction m with
        | nil => exact fun _ h => h
        | cons a m ih =>
          intro hp hm
          have na : a ≠ p := fun e => hp (e ▸ List.mem_cons_self _ _)
          cases m with
          | nil =>
            show (if a = p then _ else _) = (0 : Int)
            rw [if_neg na]
            exact hm
          | cons b m =>
            have nb : b ≠ p := fun e => hp (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _))
            refine ⟨?_, ih (fun k => hp (List.mem_cons_of_mem _ k)) hm.2⟩
            show (if b = p then _ else _) + w b = (if a = p then _ else _)
            rw [if_neg na, if_neg nb]
            exact hm.1
      exact keep _ fresh h

end Rows

#print axioms opening
#print axioms same_demands
#print axioms row_opens
#print axioms row_jams
#print axioms row_exists

end ClearanceInterval
