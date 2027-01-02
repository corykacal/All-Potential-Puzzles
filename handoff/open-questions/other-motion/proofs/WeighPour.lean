-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Two jugs of water, and what a balance saves.

Prepend `Motion.lean`.

Two jugs stand between a tap and a sink. The player fills a jug to the rim, empties it, or pours
from one into the other until the giver is empty or the taker is full. Both jugs are empty at first.
This is a puzzle with two parts. Its positions are the contents of the jugs.

What is proved:

* `small_iff`. Two jugs are like a mechanism with finitely many states exactly when some number of
  fillings of one jug is as much as some number of fillings of the other. This holds for amounts on
  any scale: whole numbers, fractions or real numbers.
* `silver_not_small`. Jugs that hold 1 and `√2` are an example that is not finite. Filling the left
  jug, pouring it over and emptying the right jug whenever it is full never leads back to the same
  contents (`walk_ne`). No box with finitely many arrangements imitates them, with a latch or
  without.
* `fair_iff`. Every move of two jugs can be taken back by one move exactly when the jugs have the
  same size.
* `two_jugs`. Let the jugs hold `p` and `q` whole units without a common divisor. The contents that
  can be reached are `2 (p + q)`. All but one lie on a ring of `2 (p + q) - 1` places, and
  neighbors are joined both ways. The last one is both jugs full. Every other move ends in a corner,
  which means that both jugs are full or empty. The fewest moves to a place are its distance along
  the ring from both empty.
* `measure`. The fewest moves to have `d` units in the right jug, `0 < d < q`, are exactly
  `2 min (k, p + q - 1 - k)`, where `k p` leaves the remainder `d` after division by `p + q`.

* `compare`. Two rows of `n` plates show two numbers, and the left one shall be at most the right
  one. One balance does this. Without hidden pieces rods need exactly `2 ^ n - 1`, even if a rod may
  look at any number of plates.
* `even_rule`. An even number of `n + 1` plates shall be on. Side by side this takes `2 ^ n`
  balances, and as many rods are enough. So here a balance is no better than a rod.
* `balances_needed` and `rods_needed` are the two counting lemmas behind this, for any rule.
* `beam_fair`. A beam falls at once when the load is large enough and stays where it was while the
  load is in a dead zone. Every step can be taken back exactly when no single step of the player
  leads out of the dead zone.
* `no_memory`. Without a dead zone the side of the beam follows from the weights, and every step can
  be taken back. `beam_small`: with finitely many settings of the weights a beam is like a finite
  mechanism.
* `rocker_moves` and `rocker_one_way`. One weight with the places left pan, table and right pan, and
  one beam with a dead zone. The beam leaves the left side only through the weight in the right pan.
  It leaves the right side only through the weight in the left pan. So the beam remembers which
  pan had the weight last. The latch of `OneLatch.lean` is different: it goes in at any time.

How it works. Pouring keeps the total. For each total the jugs have only two contents with a jug
that is full or empty, one with as much as possible in the left jug and one with as much as possible
in the right. Pouring goes back and forth between them. Filling the left jug adds `p` to the total
and emptying the right one takes `q` away. So the total goes around like a hand that moves `p` marks
at a time on a dial with `p + q` marks. A rod that forbids two settings forbids every mixture of
them. A balance that forbids two settings forbids one setting of each pair that uses the same plates
together. For two numbers the settings `(k, k - 1)` show that rods can't share. For the even rule
all odd settings show that balances can't share.

What was known. That amounts are measured exactly when the greatest common divisor divides them is
classical, and so is the way around the ring. Boldi, Santini and Vigna, Measuring with jugs
(Theoretical Computer Science, 2002), and later work with sharper bounds for any number of jugs
(https://ir.lib.nycu.edu.tw/bitstream/11536/9338/1/000256199100005.pdf) count the steps up to
small constants. The full list of moves and the exact dividing line between finite and infinite were
not found in a short search. The count for the even rule is due to Jeroslow (Discrete Mathematics,
1975), see the introduction of https://arxiv.org/abs/1311.3255. Balances as computers were proposed
in Balance machines: computing = balancing
(https://www.cs.auckland.ac.nz/~cristian/crispapers/balance_machines.pdf).

What is not covered. Amounts are exact, and the player cannot stop a pour in between. Nothing is
spilled. More than two jugs are not treated. The beam has no weight and no swing of its own, and
it stops
nothing. If the beam also blocks other parts, it can be one-way without a dead zone. The beam is not
joined to the box of `OneLatch.lean`. With hidden pieces far fewer rods can do for `compare`.
-/

namespace WeighPour
open Motion

/-! ### Amounts -/

/-- A scale for amounts. Amounts can be added, subtracted and compared. Whole numbers, fractions
and real numbers are scales. -/
class Scale (G : Type) extends Add G, Sub G, LE G where
  zero : G
  add_assoc : ∀ x y z : G, x + y + z = x + (y + z)
  add_comm : ∀ x y : G, x + y = y + x
  zero_plus : ∀ x : G, zero + x = x
  sub_add : ∀ x y : G, x - y + y = x
  cancel : ∀ x y z : G, x + z = y + z → x = y
  le_refl : ∀ x : G, x ≤ x
  le_trans : ∀ x y z : G, x ≤ y → y ≤ z → x ≤ z
  le_antisymm : ∀ x y : G, x ≤ y → y ≤ x → x = y
  le_total : ∀ x y : G, x ≤ y ∨ y ≤ x
  add_le : ∀ x y z : G, x ≤ y → x + z ≤ y + z

instance : Scale Int where
  zero := 0
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_plus := Int.zero_add
  sub_add x y := by omega
  cancel x y z h := by omega
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans
  le_antisymm _ _ := Int.le_antisymm
  le_total := Int.le_total
  add_le x y z h := by omega

instance (priority := 50) {G : Type} [Scale G] : OfNat G 0 := ⟨Scale.zero⟩

attribute [instance 50] Scale.toAdd Scale.toSub Scale.toLE

namespace Scale

variable {G : Type} [Scale G] {x y z w p q : G} {m n : Nat}

instance : Std.Associative (α := G) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := G) (· + ·) := ⟨add_comm⟩

theorem zero_add (x : G) : 0 + x = x := zero_plus x

theorem add_zero (x : G) : x + 0 = x := (add_comm _ _).trans (zero_add x)

theorem sub_eq (h : x = z + y) : x - y = z := cancel _ _ y (by rw [sub_add, h])

theorem add_sub (x y : G) : x + y - y = x := sub_eq rfl

theorem sub_self (x : G) : x - x = 0 := sub_eq (zero_add x).symm

theorem le_of_add (h : x + z ≤ y + z) : x ≤ y := by
  rcases le_total x y with a | a
  · exact a
  · have e := cancel _ _ _ (le_antisymm _ _ h (add_le _ _ z a))
    rw [e]
    exact le_refl _

theorem add_le_add (a : x ≤ y) (b : z ≤ w) : x + z ≤ y + w := by
  have c := add_le _ _ y b
  rw [add_comm z, add_comm w] at c
  exact le_trans _ _ _ (add_le _ _ z a) c

theorem sub_nonneg (h : y ≤ x) : 0 ≤ x - y := by
  apply le_of_add (z := y)
  rw [zero_add, sub_add]
  exact h

theorem sub_le (h : 0 ≤ y) : x - y ≤ x := by
  apply le_of_add (z := y)
  rw [sub_add]
  have := add_le_add (le_refl x) h
  rwa [add_zero] at this

/-- The same amount `m` times. -/
def times : Nat → G → G
  | 0, _ => 0
  | m + 1, x => times m x + x

theorem times_add (m n : Nat) (x : G) : times (m + n) x = times m x + times n x := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    show times (m + n) x + x = times m x + (times n x + x)
    rw [ih, add_assoc]

theorem times_nonneg (h : 0 ≤ x) : ∀ m, 0 ≤ times m x
  | 0 => le_refl _
  | m + 1 => by
    have := add_le_add (times_nonneg h m) h
    rwa [zero_add] at this

theorem times_le (h : 0 ≤ x) (le : m ≤ n) : times m x ≤ times n x := by
  obtain ⟨d, rfl⟩ := Nat.le.dest le
  rw [times_add]
  have := add_le_add (le_refl (times m x)) (times_nonneg h d)
  rwa [add_zero] at this

/-- A sum of amounts that are at least zero is zero only if both are. -/
theorem zero_of_sum (a : 0 ≤ x) (b : 0 ≤ y) (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have c : x ≤ 0 := by
    have := add_le_add (le_refl x) b
    rwa [add_zero, h] at this
  have d : y ≤ 0 := by
    have := add_le_add a (le_refl y)
    rwa [zero_add, h] at this
  exact ⟨le_antisymm _ _ c a, le_antisymm _ _ d b⟩

theorem times_ne (h : 0 ≤ x) (ne : x ≠ 0) (pos : 0 < m) : times m x ≠ 0 := by
  cases m with
  | zero => omega
  | succ m => exact fun e => ne (zero_of_sum (times_nonneg h m) h e).2

/-- More times is more. -/
theorem le_of_times (h : 0 ≤ x) (ne : x ≠ 0) (le : times m x ≤ times n x) : m ≤ n := by
  rcases Nat.lt_or_ge n m with lt | ge
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_lt lt)
    rw [times_add, add_comm] at le
    have a : times d x ≤ 0 := le_of_add (z := times n x) (by rwa [zero_add])
    exact times_ne h ne (m := d) (by omega) (le_antisymm _ _ a (times_nonneg h d))
  · exact ge

end Scale

open Scale

/-! ### Two jugs, a tap and a sink -/

variable {G : Type} [Scale G] {p q : G}

/-- What the player can do. The first jug is called left. -/
inductive Act
  | fillLeft | fillRight | emptyLeft | emptyRight | pourRight | pourLeft

open Classical in
/-- The contents after an action, for jugs that hold `p` and `q`. Filling goes up to the rim. Who
pours stops when the giver is empty or the taker is full. -/
noncomputable def act (p q : G) : Act → G × G → G × G
  | .fillLeft, s => (p, s.2)
  | .fillRight, s => (s.1, q)
  | .emptyLeft, s => (0, s.2)
  | .emptyRight, s => (s.1, 0)
  | .pourRight, s => if s.1 + s.2 ≤ q then (0, s.1 + s.2) else (s.1 + s.2 - q, q)
  | .pourLeft, s => if s.1 + s.2 ≤ p then (s.1 + s.2, 0) else (p, s.1 + s.2 - p)

theorem pourRight_cases (p q : G) (s : G × G) :
    (s.1 + s.2 ≤ q ∧ act p q .pourRight s = (0, s.1 + s.2)) ∨
      (¬ s.1 + s.2 ≤ q ∧ act p q .pourRight s = (s.1 + s.2 - q, q)) := by
  by_cases c : s.1 + s.2 ≤ q
  · exact .inl ⟨c, if_pos c⟩
  · exact .inr ⟨c, if_neg c⟩

theorem pourLeft_cases (p q : G) (s : G × G) :
    (s.1 + s.2 ≤ p ∧ act p q .pourLeft s = (s.1 + s.2, 0)) ∨
      (¬ s.1 + s.2 ≤ p ∧ act p q .pourLeft s = (p, s.1 + s.2 - p)) := by
  by_cases c : s.1 + s.2 ≤ p
  · exact .inl ⟨c, if_pos c⟩
  · exact .inr ⟨c, if_neg c⟩

/-- The puzzle with two jugs. An action that changes nothing is no move. -/
def jugs (p q : G) : Puzzle (G × G) where
  move s t := t ≠ s ∧ ∃ a, act p q a s = t
  changes _ h := h.1 rfl

/-- The contents that can be reached with two jugs that are empty at first. -/
def Reached (p q : G) (s : G × G) : Prop := ∃ k, (jugs p q).Route (0, 0) k s

theorem Reached.empty : Reached p q (0, 0) := ⟨0, .stay⟩

theorem Reached.act {s : G × G} (h : Reached p q s) (a : Act) : Reached p q (act p q a s) := by
  by_cases e : WeighPour.act p q a s = s
  · rwa [e]
  · obtain ⟨k, r⟩ := h
    exact ⟨k + 1, .move r ⟨e, a, rfl⟩⟩

/-- What holds at first and survives every action holds for all contents that can be reached. -/
theorem Reached.all {C : G × G → Prop} (zero : C (0, 0))
    (keep : ∀ a s, C s → C (WeighPour.act p q a s))
    {s : G × G} (h : Reached p q s) : C s := by
  obtain ⟨k, r⟩ := h
  induction r with
  | stay => exact zero
  | move _ m ih =>
    obtain ⟨_, a, e⟩ := m
    exact e ▸ keep a _ ih

/-- Two jugs as a mechanism. They start empty and the contents can be seen. -/
def fromEmpty (p q : G) : Mech (G × G) where
  State := { s : G × G // Reached p q s }
  step s t := (jugs p q).move s.1 t.1
  look s := s.1

/-- Some number of fillings of one jug is as much as some number of fillings of the other one. -/
def Common (p q : G) : Prop := ∃ m n, 0 < m ∧ 0 < n ∧ times m p = times n q

/-! ### Jugs with a common measure have finitely many states -/

/-- An amount that is `i` times `p` without `j` times `q`. -/
def Mixed (p q x : G) : Prop := ∃ i j, x + times j q = times i p

section mixed
variable {x y : G} {m n : Nat}

theorem Mixed.zero : Mixed p q 0 := ⟨0, 0, zero_add _⟩

theorem Mixed.add (a : Mixed p q x) (b : Mixed p q y) : Mixed p q (x + y) := by
  obtain ⟨i, j, e⟩ := a
  obtain ⟨i', j', e'⟩ := b
  refine ⟨i + i', j + j', ?_⟩
  rw [times_add, times_add, ← e, ← e']
  ac_rfl

theorem Mixed.left : Mixed p q p := ⟨1, 0, by rw [times, times, times, add_zero, zero_add]⟩

theorem Mixed.right (pos : 0 < n) (e : times m p = times n q) : Mixed p q q := by
  cases n with
  | zero => omega
  | succ n => exact ⟨m, n, by rw [e, times, add_comm]⟩

theorem Mixed.sub_right (a : Mixed p q x) : Mixed p q (x - q) := by
  obtain ⟨i, j, e⟩ := a
  refine ⟨i, j + 1, ?_⟩
  rw [← e, times, add_comm _ q, ← add_assoc, sub_add]

theorem Mixed.sub_left (pos : 0 < m) (e : times m p = times n q) (a : Mixed p q x) :
    Mixed p q (x - p) := by
  obtain ⟨i, j, h⟩ := a
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨i + m, j + n, ?_⟩
    apply cancel _ _ p
    have : times (i + m) p + p = times i p + times (m + 1) p := by
      rw [times_add, times, add_assoc]
    rw [this, ← h, e, times_add]
    calc x - p + (times j q + times n q) + p = x - p + p + (times j q + times n q) := by ac_rfl
      _ = _ := by rw [sub_add, add_assoc]

/-- The numbers in a mixed amount can be kept small. -/
theorem Mixed.small (hp : 0 ≤ p) (np : p ≠ 0) (hq : 0 ≤ q) (nq : q ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (e : times m p = times n q) (hx : 0 ≤ x) (le : x ≤ times m p) :
    ∀ j i, x + times j q = times i p → ∃ i' j', i' ≤ m + m ∧ j' ≤ n ∧ x = times i' p - times j' q
  | j, i, h => by
    by_cases c : n ≤ j ∧ m ≤ i
    · obtain ⟨j', rfl⟩ := Nat.le.dest c.1
      obtain ⟨i', rfl⟩ := Nat.le.dest c.2
      rw [Nat.add_comm n, Nat.add_comm m, times_add, times_add, ← add_assoc, e] at h
      exact Mixed.small hp np hq nq hm hn e hx le j' i' (cancel _ _ _ h)
    · refine ⟨i, j, ?_, ?_, (sub_eq h.symm).symm⟩
      · by_cases lt : j ≤ n
        · apply le_of_times hp np
          rw [← h, times_add]
          have := times_le hq lt
          rw [← e] at this
          exact add_le_add le this
        · omega
      · by_cases lt : i ≤ m
        · apply le_of_times hq nq
          rw [← e]
          refine le_trans _ _ _ ?_ (times_le hp lt)
          rw [← h]
          have := add_le_add hx (le_refl (times j q))
          rwa [zero_add] at this
        · omega
  termination_by j => j
  decreasing_by omega

/-- A list of all small mixed amounts. -/
def smallList (p q : G) (m n : Nat) : List G :=
  (List.range (m + m + 1)).bind fun i => (List.range (n + 1)).map fun j => times i p - times j q

theorem mem_smallList {i j : Nat} (hi : i ≤ m + m) (hj : j ≤ n) :
    times i p - times j q ∈ smallList p q m n := by
  unfold smallList
  rw [List.mem_bind]
  exact ⟨i, List.mem_range.2 (by omega), List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩⟩

end mixed

open Classical in
/-- If all things with a property are in a list, then the things with this property can be
listed. -/
noncomputable def listedOf {α : Type} {C : α → Prop} (l : List α) (h : ∀ a, C a → a ∈ l) :
    Listed { a // C a } where
  all := l.filterMap fun a => if c : C a then some ⟨a, c⟩ else none
  complete a := by
    rw [List.mem_filterMap]
    exact ⟨a.1, h _ a.2, by rw [dif_pos a.2]⟩

/-- Every action keeps the contents between zero and the sizes of the jugs. -/
theorem act_fits (hp : 0 ≤ p) (hq : 0 ≤ q) (a : Act) (s : G × G)
    (h : (0 ≤ s.1 ∧ s.1 ≤ p) ∧ 0 ≤ s.2 ∧ s.2 ≤ q) :
    (0 ≤ (act p q a s).1 ∧ (act p q a s).1 ≤ p) ∧ 0 ≤ (act p q a s).2 ∧ (act p q a s).2 ≤ q := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := h
  have sum : 0 ≤ s.1 + s.2 := by
    have := add_le_add a0 b0
    rwa [zero_add] at this
  cases a with
  | fillLeft => exact ⟨⟨hp, le_refl _⟩, b0, b1⟩
  | fillRight => exact ⟨⟨a0, a1⟩, hq, le_refl _⟩
  | emptyLeft => exact ⟨⟨le_refl _, hp⟩, b0, b1⟩
  | emptyRight => exact ⟨⟨a0, a1⟩, le_refl _, hq⟩
  | pourRight =>
    rcases pourRight_cases p q s with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e]
    · exact ⟨⟨le_refl _, hp⟩, sum, c⟩
    · refine ⟨⟨sub_nonneg ((le_total _ _).resolve_left c), ?_⟩, hq, le_refl _⟩
      apply le_of_add (z := q)
      rw [sub_add]
      exact add_le_add a1 b1
  | pourLeft =>
    rcases pourLeft_cases p q s with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e]
    · exact ⟨⟨sum, c⟩, le_refl _, hq⟩
    · refine ⟨⟨hp, le_refl _⟩, sub_nonneg ((le_total _ _).resolve_left c), ?_⟩
      apply le_of_add (z := p)
      rw [sub_add, add_comm q]
      exact add_le_add a1 b1

theorem reached_fits (hp : 0 ≤ p) (hq : 0 ≤ q) {s : G × G} (h : Reached p q s) :
    (0 ≤ s.1 ∧ s.1 ≤ p) ∧ 0 ≤ s.2 ∧ s.2 ≤ q :=
  h.all (C := fun s => (0 ≤ s.1 ∧ s.1 ≤ p) ∧ 0 ≤ s.2 ∧ s.2 ≤ q)
    ⟨⟨le_refl _, hp⟩, le_refl _, hq⟩ (act_fits hp hq)

theorem small_of_common (hp : 0 ≤ p) (np : p ≠ 0) (hq : 0 ≤ q) (nq : q ≠ 0) (c : Common p q) :
    (fromEmpty p q).Small := by
  obtain ⟨m, n, hm, hn, e⟩ := c
  have zero : Mixed p q 0 := .zero
  have left : Mixed p q p := .left
  have right : Mixed p q q := .right hn e
  have mixed : ∀ s, Reached p q s → Mixed p q s.1 ∧ Mixed p q s.2 := fun s h =>
    h.all (C := fun s => Mixed p q s.1 ∧ Mixed p q s.2) ⟨zero, zero⟩ (by
      intro a s ⟨x, y⟩
      cases a with
      | fillLeft => exact ⟨left, y⟩
      | fillRight => exact ⟨x, right⟩
      | emptyLeft => exact ⟨zero, y⟩
      | emptyRight => exact ⟨x, zero⟩
      | pourRight =>
        rcases pourRight_cases p q s with ⟨_, e'⟩ | ⟨_, e'⟩ <;> rw [e']
        · exact ⟨zero, x.add y⟩
        · exact ⟨(x.add y).sub_right, right⟩
      | pourLeft =>
        rcases pourLeft_cases p q s with ⟨_, e'⟩ | ⟨_, e'⟩ <;> rw [e']
        · exact ⟨x.add y, zero⟩
        · exact ⟨left, (x.add y).sub_left hm e⟩)
  have inList : ∀ x, Mixed p q x → 0 ≤ x → x ≤ times m p → x ∈ smallList p q m n := by
    intro x ⟨i, j, h⟩ x0 x1
    obtain ⟨i', j', a, b, h⟩ := Mixed.small hp np hq nq hm hn e x0 x1 j i h
    rw [h]
    exact mem_smallList a b
  have one : ∀ {x : G}, times 1 x = x := fun {x} => zero_add x
  have pm : p ≤ times m p := by
    have := times_le hp (m := 1) (n := m) hm
    rwa [one] at this
  have qm : q ≤ times m p := by
    have := times_le hq (m := 1) (n := n) hn
    rwa [one, ← e] at this
  refine ⟨fromEmpty p q, ⟨listedOf ((smallList p q m n).bind fun x =>
    (smallList p q m n).map fun y => (x, y)) ?_⟩, .refl _⟩
  intro s h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := reached_fits hp hq h
  obtain ⟨x, y⟩ := mixed s h
  rw [List.mem_bind]
  exact ⟨s.1, inList _ x a0 (le_trans _ _ _ a1 pm), List.mem_map.2
    ⟨s.2, inList _ y b0 (le_trans _ _ _ b1 qm), rfl⟩⟩

/-! ### Jugs without a common measure never come back -/

open Classical in
/-- Fill the left jug and pour it over. Whenever the right jug is full, empty it. -/
noncomputable def walk (p q : G) : Nat → G × G
  | 0 => (0, 0)
  | k + 1 => act p q .pourRight
      (act p q (if (walk p q k).2 = q then .emptyRight else .fillLeft) (walk p q k))

theorem walk_reached (p q : G) : ∀ k, Reached p q (walk p q k)
  | 0 => .empty
  | k + 1 => ((walk_reached p q k).act _).act _

/-- Pouring keeps the sum. -/
theorem pour_sum (s : G × G) : (act p q .pourRight s).1 + (act p q .pourRight s).2 = s.1 + s.2 := by
  rcases pourRight_cases p q s with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact zero_add _
  · exact sub_add _ _

/-- After pouring the giver is empty or the taker is full. -/
theorem poured_full (s : G × G) :
    (act p q .pourRight s).1 = 0 ∨ (act p q .pourRight s).2 = q := by
  rcases pourRight_cases p q s with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact .inl rfl
  · exact .inr rfl

/-- After `k` rounds the left jug was filled `i` times and the right one was emptied `j` times. -/
theorem walk_sum (p q : G) : ∀ k, ((walk p q k).1 = 0 ∨ (walk p q k).2 = q) ∧
    ∃ i j, i + j = k ∧ (walk p q k).1 + (walk p q k).2 + times j q = times i p
  | 0 => ⟨.inl rfl, 0, 0, rfl, by
      show (0 : G) + 0 + 0 = 0
      rw [zero_add, zero_add]⟩
  | k + 1 => by
    obtain ⟨full, i, j, e, h⟩ := walk_sum p q k
    constructor
    · exact poured_full _
    · show ∃ i j, i + j = k + 1 ∧
        (act p q .pourRight _).1 + (act p q .pourRight _).2 + times j q = times i p
      rw [pour_sum]
      split
      · next c =>
        refine ⟨i, j + 1, by omega, ?_⟩
        show (walk p q k).1 + 0 + (times j q + q) = times i p
        rw [← h, c, add_zero]
        ac_rfl
      · next c =>
        refine ⟨i + 1, j, by omega, ?_⟩
        show p + (walk p q k).2 + times j q = times i p + p
        rw [← h, full.resolve_right c, zero_add]
        ac_rfl

theorem walk_ne (hp : 0 ≤ p) (np : p ≠ 0) (hq : 0 ≤ q) (nq : q ≠ 0) (c : ¬ Common p q)
    {a b : Nat} (lt : a < b) : walk p q a ≠ walk p q b := by
  intro same
  obtain ⟨_, i, j, e, h⟩ := walk_sum p q a
  obtain ⟨_, i', j', e', h'⟩ := walk_sum p q b
  rw [← same] at h'
  have key : times i p + times j' q = times i' p + times j q := by
    rw [← h, ← h']
    ac_rfl
  by_cases le : i ≤ i'
  · obtain ⟨m, rfl⟩ := Nat.le.dest le
    rw [times_add, add_assoc, add_comm (times i p), add_comm (times i p)] at key
    have key := cancel _ _ _ key
    by_cases le' : j ≤ j'
    · obtain ⟨n, rfl⟩ := Nat.le.dest le'
      rw [times_add, add_comm (times j q)] at key
      have key := cancel _ _ _ key
      rcases Nat.eq_zero_or_pos m with z | pos
      · subst z
        exact times_ne hq nq (m := n) (by omega) key
      · rcases Nat.eq_zero_or_pos n with z | pos'
        · subst z
          exact times_ne hp np pos key.symm
        · exact c ⟨m, n, pos, pos', key.symm⟩
    · obtain ⟨n, rfl⟩ := Nat.le.dest (Nat.le_of_not_le le')
      rw [times_add, add_comm (times j' q), ← add_assoc] at key
      have key : 0 = times m p + times n q := cancel _ _ (times j' q) (by rw [zero_add]; exact key)
      exact times_ne hq nq (m := n) (by omega)
        (zero_of_sum (times_nonneg hp m) (times_nonneg hq n) key.symm).2
  · obtain ⟨m, rfl⟩ := Nat.le.dest (Nat.le_of_not_le le)
    obtain ⟨n, rfl⟩ := Nat.le.dest (show j ≤ j' by omega)
    rw [times_add, times_add] at key
    have key : times m p + times n q = 0 := by
      apply cancel _ _ (times i' p + times j q)
      rw [zero_add]
      exact Eq.trans (by ac_rfl) key
    exact times_ne hp np (m := m) (by omega)
      (zero_of_sum (times_nonneg hp m) (times_nonneg hq n) key).1

theorem common_of_small (hp : 0 ≤ p) (np : p ≠ 0) (hq : 0 ≤ q) (nq : q ≠ 0)
    (small : (fromEmpty p q).Small) : Common p q := by
  apply Classical.byContradiction
  intro c
  obtain ⟨i, j, lt, rel, h, r⟩ := small.twins fun k => (⟨walk p q k, walk_reached p q k⟩ :
    { s : G × G // Reached p q s })
  exact walk_ne hp np hq nq c lt (h.look r).symm

/-- **Two jugs are like a finite mechanism exactly when their sizes have a common measure.** -/
theorem small_iff (hp : 0 ≤ p) (np : p ≠ 0) (hq : 0 ≤ q) (nq : q ≠ 0) :
    (fromEmpty p q).Small ↔ Common p q :=
  ⟨common_of_small hp np hq nq, small_of_common hp np hq nq⟩

/-! ### One-way moves -/

/-- Both jugs are full or empty. -/
def corner (p : G) (x : Bool × Bool) : G × G := (if x.1 then p else 0, if x.2 then p else 0)

/-- What an action does when both jugs are full or empty and have the same size. -/
def swap : Act → Bool × Bool → Bool × Bool
  | .fillLeft, x => (true, x.2)
  | .fillRight, x => (x.1, true)
  | .emptyLeft, x => (false, x.2)
  | .emptyRight, x => (x.1, false)
  | .pourRight, x => (x.1 && x.2, x.1 || x.2)
  | .pourLeft, x => (x.1 || x.2, x.1 && x.2)

theorem act_corner (hp : 0 ≤ p) (np : p ≠ 0) (a : Act) (x : Bool × Bool) :
    act p p a (corner p x) = corner p (swap a x) := by
  have no : ¬ p + p ≤ p := by
    intro h
    have h : p + p ≤ 0 + p := by rwa [zero_add]
    exact np (le_antisymm _ _ (le_of_add h) hp)
  have low : (0 : G) + 0 ≤ p := by rwa [zero_add]
  have one : p + 0 ≤ p := by rw [add_zero]; exact le_refl _
  have one' : 0 + p ≤ p := by rw [zero_add]; exact le_refl _
  obtain ⟨x, y⟩ := x
  cases a with
  | fillLeft => rfl
  | fillRight => rfl
  | emptyLeft => rfl
  | emptyRight => rfl
  | pourRight =>
    cases x <;> cases y
    · exact (if_pos low).trans (congrArg (Prod.mk (0 : G)) (zero_add 0))
    · exact (if_pos one').trans (congrArg (Prod.mk (0 : G)) (zero_add p))
    · exact (if_pos one).trans (congrArg (Prod.mk (0 : G)) (add_zero p))
    · exact (if_neg no).trans (congrArg (fun z : G => (z, p)) (add_sub p p))
  | pourLeft =>
    cases x <;> cases y
    · exact (if_pos low).trans (congrArg (fun z : G => (z, (0 : G))) (zero_add 0))
    · exact (if_pos one').trans (congrArg (fun z : G => (z, (0 : G))) (zero_add p))
    · exact (if_pos one).trans (congrArg (fun z : G => (z, (0 : G))) (add_zero p))
    · exact (if_neg no).trans (congrArg (Prod.mk p) (add_sub p p))

theorem swap_back (a : Act) (x : Bool × Bool) : swap a x = x ∨ ∃ b, swap b (swap a x) = x := by
  obtain ⟨x, y⟩ := x
  cases a <;> cases x <;> cases y <;>
    first
    | exact .inl rfl
    | exact .inr ⟨.emptyLeft, rfl⟩
    | exact .inr ⟨.emptyRight, rfl⟩
    | exact .inr ⟨.fillLeft, rfl⟩
    | exact .inr ⟨.fillRight, rfl⟩
    | exact .inr ⟨.pourLeft, rfl⟩
    | exact .inr ⟨.pourRight, rfl⟩

/-- Jugs of one size can only be full or empty, and then every move can be taken back. -/
theorem fair_of_same (hp : 0 ≤ p) (np : p ≠ 0) : (fromEmpty p p).Fair := by
  intro s t ⟨ne, a, e⟩
  obtain ⟨x, hx⟩ : ∃ x, s.1 = corner p x := s.2.all (C := fun s => ∃ x, s = corner p x)
    ⟨(false, false), rfl⟩ fun a s ⟨x, h⟩ => ⟨swap a x, by rw [h, act_corner hp np]⟩
  rw [hx, act_corner hp np] at e
  refine ⟨ne.symm, ?_⟩
  rcases swap_back a x with h | ⟨b, h⟩
  · exact absurd (by rw [← e, h, hx]) ne
  · exact ⟨b, by rw [← e, act_corner hp np, h, hx]⟩

/-- If the left jug is smaller, then emptying the right one can't be taken back after the left one
was poured into it. -/
theorem same_of_fair (hp : 0 ≤ p) (np : p ≠ 0) (hq : 0 ≤ q) (nq : q ≠ 0)
    (fair : (fromEmpty p q).Fair) : p = q := by
  have low : (0 : G) + 0 ≤ p := by rwa [zero_add]
  have low' : (0 : G) + 0 ≤ q := by rwa [zero_add]
  -- What can be reached from the empty jugs in one move.
  have first : ∀ t, (jugs p q).move (0, 0) t → t = (p, 0) ∨ t = (0, q) := by
    intro t ⟨ne, a, e⟩
    cases a with
    | fillLeft => exact .inl e.symm
    | fillRight => exact .inr e.symm
    | emptyLeft => exact absurd e.symm ne
    | emptyRight => exact absurd e.symm ne
    | pourRight =>
      refine absurd (e.symm.trans ((if_pos low').trans
        (congrArg (Prod.mk (0 : G)) (zero_add 0)))) ne
    | pourLeft =>
      refine absurd (e.symm.trans ((if_pos low).trans
        (congrArg (fun z : G => (z, (0 : G))) (zero_add 0)))) ne
  rcases le_total p q with le | le
  · have e : act p q .pourRight (act p q .fillLeft (0, 0)) = (0, p) := by
      have : p + 0 ≤ q := by rwa [add_zero]
      exact (if_pos this).trans (congrArg (Prod.mk (0 : G)) (add_zero p))
    have r : Reached p q (0, p) := e ▸ (Reached.empty.act .fillLeft).act .pourRight
    have back := fair ⟨_, r⟩ ⟨_, .empty⟩ ⟨fun h => np (congrArg Prod.snd h).symm, .emptyRight, rfl⟩
    rcases first _ back with h | h
    · exact absurd (congrArg Prod.snd h) np
    · exact congrArg Prod.snd h
  · have e : act p q .pourLeft (act p q .fillRight (0, 0)) = (q, 0) := by
      have : 0 + q ≤ p := by rwa [zero_add]
      exact (if_pos this).trans (congrArg (fun z : G => (z, (0 : G))) (zero_add q))
    have r : Reached p q (q, 0) := e ▸ (Reached.empty.act .fillRight).act .pourLeft
    have back := fair ⟨_, r⟩ ⟨_, .empty⟩ ⟨fun h => nq (congrArg Prod.fst h).symm, .emptyLeft, rfl⟩
    rcases first _ back with h | h
    · exact (congrArg Prod.fst h).symm
    · exact absurd (congrArg Prod.fst h) nq

/-- **Every move of two jugs can be taken back exactly when they have the same size.** -/
theorem fair_iff (hp : 0 ≤ p) (np : p ≠ 0) (hq : 0 ≤ q) (nq : q ≠ 0) :
    (fromEmpty p q).Fair ↔ p = q :=
  ⟨same_of_fair hp np hq nq, fun e => e ▸ fair_of_same hp np⟩

/-! ### An example without a common measure -/

/-- The amount `a + b √2`. -/
structure Silver where
  a : Int
  b : Int

namespace Silver

theorem ext {x y : Silver} (h : x.a = y.a) (h' : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

/-- The fractions 1/1, 3/2, 7/5, 17/12 and so on close in on `√2`, in turns from below and from
above. `gauge x n` is `a + b √2` times the `n`-th denominator, with the `n`-th fraction in place of
`√2`. The row of these numbers starts with `b` and `a + b`. -/
def gauge (x : Silver) : Nat → Int
  | 0 => x.b
  | 1 => x.a + x.b
  | n + 2 => 2 * gauge x (n + 1) + gauge x n

/-- An amount is at least zero if two fractions in a row say so, one from each side. -/
def Plus (x : Silver) : Prop := ∃ n, 0 ≤ x.gauge n ∧ 0 ≤ x.gauge (n + 1)

instance : Add Silver := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Silver := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩

theorem gauge_add (x y : Silver) : ∀ n, (x + y).gauge n = x.gauge n + y.gauge n
  | 0 => rfl
  | 1 => by
    show x.a + y.a + (x.b + y.b) = x.a + x.b + (y.a + y.b)
    omega
  | n + 2 => by
    simp only [gauge, gauge_add x y n, gauge_add x y (n + 1)]
    omega

theorem gauge_sub (x y : Silver) : ∀ n, (x - y).gauge n = x.gauge n - y.gauge n
  | 0 => rfl
  | 1 => by
    show x.a - y.a + (x.b - y.b) = x.a + x.b - (y.a + y.b)
    omega
  | n + 2 => by
    simp only [gauge, gauge_sub x y n, gauge_sub x y (n + 1)]
    omega

/-- Once two gauges in a row are at least zero, all later ones are. -/
theorem later {x : Silver} {n : Nat} (h : 0 ≤ x.gauge n ∧ 0 ≤ x.gauge (n + 1)) :
    ∀ d, 0 ≤ x.gauge (n + d) ∧ 0 ≤ x.gauge (n + d + 1)
  | 0 => h
  | d + 1 => by
    obtain ⟨a, b⟩ := later h d
    refine ⟨b, ?_⟩
    show 0 ≤ 2 * x.gauge (n + d + 1) + x.gauge (n + d)
    omega

theorem Plus.add {x y : Silver} : x.Plus → y.Plus → (x + y).Plus
  | ⟨n, h⟩, ⟨m, h'⟩ => by
    have a := later h m
    have b := later h' n
    rw [Nat.add_comm m n] at b
    refine ⟨n + m, ?_⟩
    rw [gauge_add, gauge_add]
    omega

/-- The signs can't change forever, because the gauges get smaller when they do. -/
theorem sign (x : Silver) : ∀ (k n : Nat), x.gauge n ≤ k → -k ≤ x.gauge n →
    ∃ m, (0 ≤ x.gauge m ∧ 0 ≤ x.gauge (m + 1)) ∨ (x.gauge m ≤ 0 ∧ x.gauge (m + 1) ≤ 0)
  | 0, n, h, h' => by
    refine ⟨n, ?_⟩
    omega
  | k + 1, n, h, h' => by
    have next : x.gauge (n + 2) = 2 * x.gauge (n + 1) + x.gauge n := rfl
    by_cases same : (0 ≤ x.gauge n ∧ 0 ≤ x.gauge (n + 1)) ∨ (x.gauge n ≤ 0 ∧ x.gauge (n + 1) ≤ 0)
    · exact ⟨n, same⟩
    · by_cases same' : (0 ≤ x.gauge (n + 1) ∧ 0 ≤ x.gauge (n + 2)) ∨
          (x.gauge (n + 1) ≤ 0 ∧ x.gauge (n + 2) ≤ 0)
      · exact ⟨n + 1, same'⟩
      · exact sign x k (n + 2) (by omega) (by omega)

theorem zero_back {x : Silver} : ∀ n, x.gauge n = 0 → x.gauge (n + 1) = 0 → x = ⟨0, 0⟩
  | 0, h, h' => by
    have h : x.b = 0 := h
    have h' : x.a + x.b = 0 := h'
    exact ext (by show x.a = 0; omega) h
  | n + 1, h, h' => by
    have h' : 2 * x.gauge (n + 1) + x.gauge n = 0 := h'
    exact zero_back n (by omega) h

instance : Scale Silver where
  le x y := (y - x).Plus
  zero := ⟨0, 0⟩
  add_assoc x y z := ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm x y := ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero_plus x := ext (Int.zero_add _) (Int.zero_add _)
  sub_add x y := ext (Int.sub_add_cancel _ _) (Int.sub_add_cancel _ _)
  cancel x y z h := by
    have e : x.a + z.a = y.a + z.a := congrArg Silver.a h
    have e' : x.b + z.b = y.b + z.b := congrArg Silver.b h
    exact ext (by omega) (by omega)
  le_refl x := ⟨0, by rw [gauge_sub, gauge_sub]; omega⟩
  le_trans x y z h h' := by
    have e : z - x = (y - x) + (z - y) := by
      apply ext
      · show z.a - x.a = y.a - x.a + (z.a - y.a)
        omega
      · show z.b - x.b = y.b - x.b + (z.b - y.b)
        omega
    show (z - x).Plus
    rw [e]
    exact Plus.add h h'
  le_antisymm x y h h' := by
    obtain ⟨n, h⟩ := h
    obtain ⟨m, h'⟩ := h'
    have a := later h m
    have b := later h' n
    rw [Nat.add_comm m n] at b
    rw [gauge_sub, gauge_sub] at a b
    have e := zero_back (x := x - y) (n + m) (by rw [gauge_sub]; omega) (by rw [gauge_sub]; omega)
    have e1 : x.a - y.a = 0 := congrArg Silver.a e
    have e2 : x.b - y.b = 0 := congrArg Silver.b e
    exact ext (by omega) (by omega)
  le_total x y := by
    obtain ⟨m, h⟩ := sign (y - x) ((y - x).gauge 0).natAbs 0 (by omega) (by omega)
    rcases h with h | h
    · exact .inl ⟨m, h⟩
    · refine .inr ⟨m, ?_⟩
      rw [gauge_sub, gauge_sub] at h ⊢
      omega
  add_le x y z h := by
    have e : y + z - (x + z) = y - x := by
      apply ext
      · show y.a + z.a - (x.a + z.a) = y.a - x.a
        omega
      · show y.b + z.b - (x.b + z.b) = y.b - x.b
        omega
    show (y + z - (x + z)).Plus
    rw [e]
    exact h

/-- One unit, and `√2` units. -/
def one : Silver := ⟨1, 0⟩
def root : Silver := ⟨0, 1⟩

theorem times_one : ∀ m, times m one = ⟨m, 0⟩
  | 0 => rfl
  | m + 1 => by
    show times m one + one = _
    rw [times_one m]
    exact ext (by show (m : Int) + 1 = ((m + 1 : Nat) : Int); omega) rfl

theorem times_root : ∀ m, times m root = ⟨0, m⟩
  | 0 => rfl
  | m + 1 => by
    show times m root + root = _
    rw [times_root m]
    exact ext rfl (by show (m : Int) + 1 = ((m + 1 : Nat) : Int); omega)

end Silver

/-- **Jugs that hold `1` and `√2` are not like any finite mechanism.** -/
theorem silver_not_small : ¬ (fromEmpty Silver.one Silver.root).Small := by
  intro small
  have a : (0 : Silver) ≤ Silver.one := ⟨0, by decide⟩
  have b : (0 : Silver) ≤ Silver.root := ⟨0, by decide⟩
  obtain ⟨m, n, hm, _, e⟩ := (small_iff a
    (by intro h; exact absurd (congrArg Silver.a h) (by decide))
    b (by intro h; exact absurd (congrArg Silver.b h) (by decide))).1 small
  rw [Silver.times_one, Silver.times_root] at e
  have : (m : Int) = 0 := congrArg Silver.a e
  omega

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

/-! ### Balances against rods -/

variable {I : Type}

/-- A seesaw. The plates in `parts` lie on it while they are on. A plate with a positive weight
lies on the left and one with a negative weight on the right. A stop at the beam allows the setting
as long as the left side is not heavier by more than `limit`. -/
structure Balance (I : Type) where
  parts : List I
  weight : I → Int
  limit : Int

/-- The weight of the plates that are on. -/
def weigh (w : I → Int) (s : I → Bool) : List I → Int
  | [] => 0
  | i :: l => (if s i then w i else 0) + weigh w s l

def Balance.Allows (b : Balance I) (s : I → Bool) : Prop := weigh b.weight s b.parts ≤ b.limit

/-- A rod is a list of plates with one place each. It forbids the settings in which every plate of
the list is at its place. It may look at any number of plates. -/
abbrev Rod (I : Type) := List (I × Bool)

def Rod.Forbids (r : Rod I) (s : I → Bool) : Prop := ∀ a, a ∈ r → s a.1 = a.2

/-- If two settings together use each plate as often as two others, they weigh the same. -/
theorem weigh_pair (w : I → Int) {s t u v : I → Bool}
    (h : ∀ x, (s x = u x ∧ t x = v x) ∨ (s x = v x ∧ t x = u x)) :
    ∀ l, weigh w s l + weigh w t l = weigh w u l + weigh w v l
  | [] => rfl
  | i :: l => by
    have ih := weigh_pair w h l
    simp only [weigh]
    rcases h i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> omega

/-- **A lower bound for balances.** Take `m` forbidden settings. Suppose that any two of them can be
rearranged, plate by plate, into two allowed settings. Then `m` balances are needed. -/
theorem balances_needed {R : (I → Bool) → Prop} (bs : List (Balance I))
    (same : ∀ s, (∀ b, b ∈ bs → b.Allows s) ↔ R s) {m : Nat} (u : Nat → I → Bool)
    (bad : ∀ k, k < m → ¬ R (u k))
    (mix : ∀ i j, i < j → j < m → ∃ s t, R s ∧ R t ∧
      ∀ x, (s x = u i x ∧ t x = u j x) ∨ (s x = u j x ∧ t x = u i x)) : m ≤ bs.length := by
  apply Nat.le_of_not_lt
  intro lt
  have pick : ∀ k, k < m → ∃ b, b ∈ bs ∧ ¬ b.Allows (u k) := by
    intro k hk
    apply Classical.byContradiction
    intro no
    exact bad k hk ((same _).1 fun b hb => Classical.byContradiction fun c => no ⟨b, hb, c⟩)
  let f : Nat → Balance I := fun k => if h : k < m then (pick k h).choose else ⟨[], fun _ => 0, 0⟩
  have hf : ∀ k, k < m → f k ∈ bs ∧ ¬ (f k).Allows (u k) := by
    intro k hk
    show (if h : k < m then (pick k h).choose else _) ∈ bs ∧ _
    have e : f k = (pick k hk).choose := dif_pos hk
    rw [dif_pos hk, e]
    exact (pick k hk).choose_spec
  obtain ⟨i, j, ij, le, e⟩ := two_share bs f fun k hk => (hf k (by omega)).1
  obtain ⟨s, t, hs, ht, h⟩ := mix i j ij (by omega)
  have a := (hf i (by omega)).2
  have b := (hf j (by omega)).2
  rw [← e] at b
  have c := (same s).2 hs (f i) (hf i (by omega)).1
  have d := (same t).2 ht (f i) (hf i (by omega)).1
  have sum := weigh_pair (f i).weight h (f i).parts
  unfold Balance.Allows at a b c d
  omega

/-- **A lower bound for rods.** Here one allowed mixture of every two settings is enough. -/
theorem rods_needed {R : (I → Bool) → Prop} (rs : List (Rod I))
    (same : ∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ R s) {m : Nat} (u : Nat → I → Bool)
    (bad : ∀ k, k < m → ¬ R (u k))
    (mix : ∀ i j, i < j → j < m → ∃ s, R s ∧ ∀ x, s x = u i x ∨ s x = u j x) :
    m ≤ rs.length := by
  apply Nat.le_of_not_lt
  intro lt
  have pick : ∀ k, k < m → ∃ r, r ∈ rs ∧ r.Forbids (u k) := by
    intro k hk
    apply Classical.byContradiction
    intro no
    exact bad k hk ((same _).1 fun r hr c => no ⟨r, hr, c⟩)
  let f : Nat → Rod I := fun k => if h : k < m then (pick k h).choose else []
  have hf : ∀ k, k < m → f k ∈ rs ∧ (f k).Forbids (u k) := by
    intro k hk
    have e : f k = (pick k hk).choose := dif_pos hk
    rw [e]
    exact (pick k hk).choose_spec
  obtain ⟨i, j, ij, le, e⟩ := two_share rs f fun k hk => (hf k (by omega)).1
  obtain ⟨s, hs, h⟩ := mix i j ij (by omega)
  refine (same s).2 hs (f i) (hf i (by omega)).1 fun a ha => ?_
  rcases h a.1 with h | h <;> rw [h]
  · exact (hf i (by omega)).2 a ha
  · exact (hf j (by omega)).2 a (e ▸ ha)

/-! #### Numbers on plates -/

/-- The number that a row of plates shows. The plates weigh 1, 2, 4, 8 and so on. -/
def num : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f 0 then 1 else 0) + 2 * num n fun i => f i.succ

/-- The row of plates that shows the number `k`. -/
def bits (k : Nat) {n : Nat} (i : Fin n) : Bool := k.testBit i.val

theorem bits_zero (k : Nat) {n : Nat} : bits k (0 : Fin (n + 1)) = decide (k % 2 = 1) := by
  show k.testBit 0 = _
  rw [Nat.testBit_zero]

theorem bits_succ (k : Nat) {n : Nat} (i : Fin n) : bits k i.succ = bits (k / 2) i := by
  show k.testBit (i.val + 1) = _
  rw [Nat.testBit_succ]
  rfl

theorem num_bits : ∀ (n k : Nat), k < 2 ^ n → num n (bits k) = k
  | 0, k, h => by
    have : k < 1 := h
    show 0 = k
    omega
  | n + 1, k, h => by
    have e : (fun i : Fin n => bits k i.succ) = bits (k / 2) := funext (bits_succ k)
    have := Nat.pow_succ 2 n
    unfold num
    rw [e, num_bits n (k / 2) (by omega), bits_zero]
    by_cases c : k % 2 = 1 <;> simp [c] <;> omega

theorem num_lt : ∀ (n : Nat) (f : Fin n → Bool), num n f < 2 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, f => by
    have := num_lt n fun i => f i.succ
    have := Nat.pow_succ 2 n
    unfold num
    split <;> omega

theorem bits_num : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n), bits (num n f) i = f i
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [bits_zero]
      unfold num
      cases f 0 <;> simp <;> omega
    · rw [bits_succ, ← bits_num n (fun i => f i.succ) i]
      congr 1
      rw [num]
      split <;> omega

/-- More plates show a larger number. -/
theorem num_mono (n : Nat) : ∀ {f g : Fin n → Bool}, (∀ i, f i = true → g i = true) →
    num n f ≤ num n g := by
  induction n with
  | zero => exact fun _ => Nat.le_refl _
  | succ n ih =>
    intro f g h
    have := ih (f := fun i => f i.succ) (g := fun i => g i.succ) fun i => h i.succ
    have a := h 0
    unfold num
    cases c : f 0
    · simp
      split <;> omega
    · rw [a c]
      simp
      omega

/-! #### Comparing two numbers -/

/-- The left row shows at most as much as the right row. -/
def AtMost (n : Nat) (s : Bool × Fin n → Bool) : Prop :=
  num n (fun i => s (true, i)) ≤ num n fun i => s (false, i)

def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem mem_fins : ∀ {n : Nat} (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases (List.mem_cons_self _ _) (fun i => ?_) i
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)

theorem weigh_append (w : I → Int) (s : I → Bool) (l' : List I) :
    ∀ l, weigh w s (l ++ l') = weigh w s l + weigh w s l'
  | [] => by simp [weigh]
  | i :: l => by
    show _ + weigh w s (l ++ l') = _ + weigh w s l + _
    rw [weigh_append w s l' l]
    omega

theorem weigh_map {J : Type} (w : I → Int) (s : I → Bool) (g : J → I) :
    ∀ l, weigh w s (l.map g) = weigh (fun j => w (g j)) (fun j => s (g j)) l
  | [] => rfl
  | j :: l => by
    show _ + weigh w s (l.map g) = _
    rw [weigh_map w s g l]
    rfl

theorem weigh_num : ∀ (n : Nat) (c : Int) (f : Fin n → Bool),
    weigh (fun i : Fin n => c * ((2 ^ i.val : Nat) : Int)) f (fins n) = c * (num n f : Int)
  | 0, c, _ => by simp [fins, weigh, num]
  | n + 1, c, f => by
    have e : (fun j : Fin n => c * ((2 ^ j.succ.val : Nat) : Int)) =
        fun j : Fin n => (c * 2) * ((2 ^ j.val : Nat) : Int) := by
      funext j
      rw [show j.succ.val = j.val + 1 from rfl, Nat.pow_succ, Nat.mul_comm, Int.ofNat_mul,
        Int.mul_assoc]
      rfl
    unfold fins weigh num
    rw [weigh_map, e, weigh_num n (c * 2), Int.ofNat_add, Int.ofNat_mul, Int.mul_add,
      ← Int.mul_assoc]
    cases f 0 <;> simp

/-- The seesaw with the weights 1, 2, 4, 8 on both sides. -/
def scales (n : Nat) : Balance (Bool × Fin n) where
  parts := (fins n).map (fun i => (true, i)) ++ (fins n).map fun i => (false, i)
  weight x := (if x.1 then 1 else -1) * ((2 ^ x.2.val : Nat) : Int)
  limit := 0

theorem scales_allow (n : Nat) (s : Bool × Fin n → Bool) : (scales n).Allows s ↔ AtMost n s := by
  unfold Balance.Allows AtMost scales
  simp only
  rw [weigh_append, weigh_map, weigh_map]
  have a := weigh_num n 1 fun i => s (true, i)
  have b := weigh_num n (-1) fun i => s (false, i)
  simp only [if_true] at a ⊢
  rw [a]
  simp only [Bool.false_eq_true, if_false]
  rw [b]
  omega

/-- The rod for the number `k` stops a left row that contains the plates of `k`, while the right row
has no plate outside `k - 1`. -/
def compareRod (n k : Nat) : Rod (Bool × Fin n) :=
  ((fins n).filter fun i => bits k i).map (fun i => ((true, i), true)) ++
    ((fins n).filter fun i => !bits (k - 1) i).map fun i => ((false, i), false)

theorem compareRod_iff {n k : Nat} {s : Bool × Fin n → Bool} : (compareRod n k).Forbids s ↔
    (∀ i, bits k i = true → s (true, i) = true) ∧
      ∀ i, s (false, i) = true → bits (k - 1) i = true := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · exact h ((true, i), true) (List.mem_append_left _ (List.mem_map.2
        ⟨i, List.mem_filter.2 ⟨mem_fins i, hi⟩, rfl⟩))
    · cases c : bits (k - 1) i with
      | true => rfl
      | false =>
        have := h ((false, i), false) (List.mem_append_right _ (List.mem_map.2
          ⟨i, List.mem_filter.2 ⟨mem_fins i, by simp [c]⟩, rfl⟩))
        simp only at this
        rw [this] at hi
        exact absurd hi (by decide)
  · intro ⟨h, h'⟩ a ha
    rcases List.mem_append.1 ha with m | m
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      subst e
      exact h i (List.mem_filter.1 hi).2
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      subst e
      have c := (List.mem_filter.1 hi).2
      show s (false, i) = false
      cases d : s (false, i) with
      | false => rfl
      | true =>
        rw [h' i d] at c
        exact absurd c (by decide)

/-- A larger number always has a witness. -/
theorem witness : ∀ (n : Nat) (x y : Fin n → Bool), num n y < num n x → ∃ k, 0 < k ∧ k < 2 ^ n ∧
    (∀ i, bits k i = true → x i = true) ∧ ∀ i, y i = true → bits (k - 1) i = true
  | 0, _, _, h => absurd h (by simp [num])
  | n + 1, x, y, h => by
    have _pow := Nat.pow_succ 2 n
    by_cases c : num n (fun i => y i.succ) < num n fun i => x i.succ
    · obtain ⟨k, pos, lt, hx, hy⟩ := witness n _ _ c
      refine ⟨2 * k, by omega, by omega, fun i => ?_, fun i => ?_⟩
      · refine Fin.cases (fun h => ?_) (fun i h => ?_) i
        · rw [bits_zero] at h
          exact absurd (of_decide_eq_true h) (by omega)
        · rw [bits_succ, show 2 * k / 2 = k by omega] at h
          exact hx i h
      · refine Fin.cases (fun _ => ?_) (fun i h => ?_) i
        · rw [bits_zero]
          exact decide_eq_true (by omega)
        · rw [bits_succ, show (2 * k - 1) / 2 = k - 1 by omega]
          exact hy i h
    · have lt := num_lt (n + 1) x
      have hx := bits_num (n + 1) x
      have hy := bits_num (n + 1) y
      have e : num (n + 1) y = num (n + 1) x - 1 := by
        have small : (if x 0 then 1 else 0 : Nat) ≤ 1 := by split <;> decide
        unfold num at h ⊢
        omega
      refine ⟨num (n + 1) x, Nat.lt_of_le_of_lt (Nat.zero_le _) h, lt, fun i h => ?_, fun i h => ?_⟩
      · rwa [hx] at h
      · rw [← e, hy]
        exact h

/-- **One seesaw does the work of `2 ^ n - 1` rods.** Two rows of `n` plates show two numbers, and
the left one shall be at most the right one. One balance does this. Rods do it too, `2 ^ n - 1` of
them, and with fewer rods it is impossible, however many plates a rod looks at. No hidden pieces
are allowed here. -/
theorem compare (n : Nat) :
    (∃ b : Balance (Bool × Fin n), ∀ s, b.Allows s ↔ AtMost n s) ∧
    (∃ rs : List (Rod (Bool × Fin n)), rs.length = 2 ^ n - 1 ∧
      ∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ AtMost n s) ∧
    ∀ rs : List (Rod (Bool × Fin n)), (∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ AtMost n s) →
      2 ^ n - 1 ≤ rs.length := by
  refine ⟨⟨scales n, scales_allow n⟩, ⟨(List.range (2 ^ n - 1)).map fun k => compareRod n (k + 1),
    by rw [List.length_map, List.length_range], fun s => ⟨fun h => ?_, fun h r hr f => ?_⟩⟩,
    fun rs same => ?_⟩
  · apply Nat.le_of_not_lt
    intro lt
    obtain ⟨k, pos, hk, hx, hy⟩ := witness n _ _ lt
    refine h (compareRod n k) (List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), ?_⟩)
      (compareRod_iff.2 ⟨hx, hy⟩)
    rw [show k - 1 + 1 = k by omega]
  · obtain ⟨k, hk, e⟩ := List.mem_map.1 hr
    have hk := List.mem_range.1 hk
    subst e
    obtain ⟨hx, hy⟩ := compareRod_iff.1 f
    have a := num_mono n hx
    have b := num_mono n hy
    rw [num_bits n _ (by omega)] at a b
    unfold AtMost at h
    omega
  · let u : Nat → Bool × Fin n → Bool := fun k x => if x.1 then bits (k + 1) x.2 else bits k x.2
    refine rods_needed rs same u (fun k hk h => ?_) fun i j ij hj => ?_
    · have h : num n (fun i => bits (k + 1) i) ≤ num n fun i => bits k i := h
      rw [num_bits n _ (by omega), num_bits n _ (by omega)] at h
      omega
    · refine ⟨fun x => if x.1 then bits (i + 1) x.2 && bits (j + 1) x.2
        else bits i x.2 || bits j x.2, ?_, ?_⟩
      · have a : num n (fun x => bits (i + 1) x && bits (j + 1) x) ≤ num n (bits (i + 1)) :=
          num_mono n fun x h => ((Bool.and_eq_true _ _).mp h).1
        have b : num n (bits j) ≤ num n fun x => bits i x || bits j x :=
          num_mono n fun x h => by rw [h, Bool.or_true]
        rw [num_bits n _ (by omega)] at a b
        exact Nat.le_trans a (Nat.le_trans (by omega) b)
      · intro ⟨r, x⟩
        cases r
        · show (bits i x || bits j x) = bits i x ∨ (bits i x || bits j x) = bits j x
          cases bits i x <;> cases bits j x <;> decide
        · show (bits (i + 1) x && bits (j + 1) x) = bits (i + 1) x ∨
            (bits (i + 1) x && bits (j + 1) x) = bits (j + 1) x
          cases bits (i + 1) x <;> cases bits (j + 1) x <;> decide

/-! #### An even number of plates -/

/-- The number of plates that are on is odd. -/
def odd : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f 0) (odd n fun i => f i.succ)

/-- One plate is moved. -/
def flip {n : Nat} (i : Fin n) (f : Fin n → Bool) (x : Fin n) : Bool := if x = i then !f x else f x

theorem odd_flip : ∀ {n : Nat} (i : Fin n) (f : Fin n → Bool), odd n (flip i f) = !odd n f
  | 0, i, _ => i.elim0
  | n + 1, i, f => by
    refine Fin.cases ?_ (fun i => ?_) i
    · have e : (fun j : Fin n => flip 0 f j.succ) = fun j => f j.succ :=
        funext fun j => if_neg (Fin.succ_ne_zero j)
      unfold odd
      rw [e, show flip 0 f 0 = !f 0 from if_pos rfl]
      cases f 0 <;> cases odd n (fun j => f j.succ) <;> rfl
    · have e : (fun j : Fin n => flip i.succ f j.succ) = flip i fun j => f j.succ := by
        funext j
        unfold flip
        by_cases h : j = i
        · rw [if_pos h, if_pos (congrArg Fin.succ h)]
        · rw [if_neg h, if_neg fun e => h (Fin.succ_inj.1 e)]
      unfold odd
      rw [e, odd_flip i, show flip i.succ f 0 = f 0 from if_neg (Fin.succ_ne_zero i).symm]
      cases f 0 <;> cases odd n (fun j => f j.succ) <;> rfl

/-- The `k`-th setting with an odd number. The first plate is put where it makes the number odd. -/
def oddOne (n k : Nat) : Fin (n + 1) → Bool := Fin.cases (!odd n (bits k)) (bits k)

theorem oddOne_odd (n k : Nat) : odd (n + 1) (oddOne n k) = true := by
  show xor (!odd n (bits k)) (odd n (bits k)) = true
  cases odd n (bits k) <;> rfl

/-- A rod that forbids a single setting. -/
def single {n : Nat} (f : Fin n → Bool) : Rod (Fin n) := (fins n).map fun i => (i, f i)

theorem single_iff {n : Nat} {f s : Fin n → Bool} : (single f).Forbids s ↔ s = f := by
  constructor
  · exact fun h => funext fun i => h (i, f i) (List.mem_map.2 ⟨i, mem_fins i, rfl⟩)
  · rintro rfl a ha
    obtain ⟨i, _, e⟩ := List.mem_map.1 ha
    subst e
    rfl

/-- **For an even number a seesaw is no better than a rod.** An even number of `n + 1` plates shall
be on. Then `2 ^ n` balances are needed when all of them have to allow the setting. And `2 ^ n` rods
are enough. -/
theorem even_rule (n : Nat) :
    (∀ bs : List (Balance (Fin (n + 1))),
      (∀ s, (∀ b, b ∈ bs → b.Allows s) ↔ odd (n + 1) s = false) → 2 ^ n ≤ bs.length) ∧
    ∃ rs : List (Rod (Fin (n + 1))), rs.length = 2 ^ n ∧
      ∀ s, (∀ r, r ∈ rs → ¬ r.Forbids s) ↔ odd (n + 1) s = false := by
  refine ⟨fun bs same => balances_needed bs same (oddOne n)
    (fun k _ h => by rw [oddOne_odd] at h; exact absurd h (by decide)) fun i j ij hj => ?_,
    (List.range (2 ^ n)).map fun k => single (oddOne n k),
    by rw [List.length_map, List.length_range], fun s => ⟨fun h => ?_, fun h r hr f => ?_⟩⟩
  · -- The two settings differ at some plate. That plate is moved in both.
    obtain ⟨x, hx⟩ : ∃ x : Fin n, bits i x ≠ bits j x := by
      apply Classical.byContradiction
      intro no
      have e : (bits i : Fin n → Bool) = bits j :=
        funext fun x => Classical.byContradiction fun h => no ⟨x, h⟩
      have a := num_bits n i (by omega)
      rw [e, num_bits n j hj] at a
      omega
    have hx : oddOne n i x.succ ≠ oddOne n j x.succ := hx
    refine ⟨flip x.succ (oddOne n i), flip x.succ (oddOne n j), by rw [odd_flip, oddOne_odd]; rfl,
      by rw [odd_flip, oddOne_odd]; rfl, fun y => ?_⟩
    unfold flip
    by_cases h : y = x.succ
    · subst h
      rw [if_pos rfl, if_pos rfl]
      right
      revert hx
      cases oddOne n i x.succ <;> cases oddOne n j x.succ <;> decide
    · rw [if_neg h, if_neg h]
      exact .inl ⟨rfl, rfl⟩
  · cases c : odd (n + 1) s with
    | false => rfl
    | true =>
      exfalso
      have tail : (fun i : Fin n => s i.succ) = bits (num n fun i => s i.succ) :=
        funext fun i => (bits_num n (fun i : Fin n => s i.succ) i).symm
      refine h _ (List.mem_map.2 ⟨num n fun i => s i.succ, List.mem_range.2 (num_lt n _), rfl⟩)
        (single_iff.2 (funext fun i => ?_))
      refine Fin.cases ?_ (fun i => ?_) i
      · show s 0 = !odd n (bits _)
        rw [← tail]
        unfold odd at c
        revert c
        cases s 0 <;> cases odd n (fun i => s i.succ) <;> decide
      · exact (bits_num n (fun i : Fin n => s i.succ) i).symm
  · obtain ⟨k, _, e⟩ := List.mem_map.1 hr
    subst e
    rw [single_iff.1 f, oddOne_odd] at h
    exact absurd h (by decide)

/-! ### A beam with a dead zone -/

section beam
variable {W : Type} (touch : W → W → Prop) (load : W → Int) (low high : Int)

/-- Where the beam comes to rest. It falls to the left (`true`) when the load is at least `high` and
to the right when it is below `low`. In between it stays where it was. -/
def rest (d : Int) (before : Bool) : Bool :=
  if high ≤ d then true else if d < low then false else before

/-- A beam with its weights. The player moves the weights by steps of `touch`. The beam then falls
at once. States in which the beam would still fall are left out. Everything can be seen. -/
def beam : Mech (W × Bool) where
  State := { s : W × Bool // rest low high (load s.1) s.2 = s.2 }
  step s t := touch s.1.1 t.1.1 ∧ t.1.2 = rest low high (load t.1.1) s.1.2
  look s := s.1

/-- The load is too small to move the beam either way. -/
def Dead (x : W) : Prop := low ≤ load x ∧ load x < high

/-- **When a beam is one-way.** The weights themselves can be moved both ways. Then every step of
the beam can be taken back exactly when no single step of the player leads out of the dead zone. -/
theorem beam_fair (sym : ∀ x y, touch x y → touch y x) :
    (beam touch load low high).Fair ↔
      ∀ x y, touch x y → Dead load low high x → Dead load low high y := by
  have keep : ∀ x b, Dead load low high x → rest low high (load x) b = b := by
    intro x b ⟨h, h'⟩
    unfold rest
    rw [if_neg (by omega), if_neg (by omega)]
  have firm : ∀ x b c, ¬ Dead load low high x →
      rest low high (load x) b = rest low high (load x) c := by
    intro x b c h
    unfold Dead at h
    unfold rest
    by_cases a : high ≤ load x
    · rw [if_pos a, if_pos a]
    · rw [if_neg a, if_neg a, if_pos (by omega), if_pos (by omega)]
  constructor
  · intro fair x y t dx
    apply Classical.byContradiction
    intro dy
    -- Before the step the beam lies on the side to which it will not fall.
    let c := rest low high (load y) true
    have back := fair ⟨(x, !c), keep x _ dx⟩
      ⟨(y, c), firm y _ _ dy⟩ ⟨t, firm y _ _ dy⟩
    have e : (!c) = rest low high (load x) c := back.2
    rw [keep x _ dx] at e
    revert e
    cases c <;> decide
  · intro stay ⟨⟨x, b⟩, hx⟩ ⟨⟨y, c⟩, hy⟩ ⟨t, e⟩
    refine ⟨sym _ _ t, ?_⟩
    show b = rest low high (load x) c
    have hx : rest low high (load x) b = b := hx
    have e : c = rest low high (load y) b := e
    by_cases dx : Dead load low high x
    · rw [keep y _ (stay x y t dx)] at e
      rw [keep x _ dx, e]
    · rw [firm x c b dx, hx]

/-- **Without a dead zone the beam has no memory.** It lies to the left exactly when the load is at
least `low`, and every step can be taken back. -/
theorem no_memory (sym : ∀ x y, touch x y → touch y x) :
    (beam touch load low low).Fair ∧
      ∀ s : (beam touch load low low).State, (s.1.2 = true ↔ low ≤ load s.1.1) := by
  refine ⟨(beam_fair touch load low low sym).2
    fun x y _ h => absurd h.1 (Int.not_le.2 h.2), fun ⟨⟨x, b⟩, h⟩ => ?_⟩
  have h : rest low low (load x) b = b := h
  show b = true ↔ low ≤ load x
  unfold rest at h
  by_cases c : low ≤ load x
  · rw [if_pos c] at h
    exact ⟨fun _ => c, fun _ => h.symm⟩
  · rw [if_neg c, if_pos (by omega)] at h
    rw [← h]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h c⟩

/-- With finitely many settings of the weights a beam is like a finite mechanism. -/
theorem beam_small (weights : Listed W) : (beam touch load low high).Small :=
  ⟨_, ⟨listedOf ((weights.all).bind fun x => [(x, true), (x, false)]) fun ⟨x, b⟩ _ => by
    rw [List.mem_bind]
    exact ⟨x, weights.complete x, by cases b <;> simp⟩⟩, .refl _⟩

end beam

/-- The places of one weight of the player. -/
inductive Spot | left | table | right
  deriving DecidableEq

/-- The weight is carried between the table and a pan. -/
def carried (x y : Spot) : Prop := x ≠ y ∧ (x = .table ∨ y = .table)

def pull : Spot → Int
  | .left => 1
  | .table => 0
  | .right => -1

/-- One weight and a beam that stays while the load is zero. -/
def rocker : Mech (Spot × Bool) := beam carried pull 0 1

/-- **One beam and one weight are a memory.** The moves are exactly these. From the table the weight
goes to the left pan and then the beam lies to the left. It goes to the right pan and then the beam
lies to the right. Taken back to the table it leaves the beam as it is. So the beam leaves the left
only through the weight in the right pan. -/
theorem rocker_moves (s t : rocker.State) : rocker.step s t ↔
    (s.1.1 = .table ∧ (t.1 = (.left, true) ∨ t.1 = (.right, false))) ∨
      (s.1.1 ≠ .table ∧ t.1 = (.table, s.1.2)) := by
  obtain ⟨⟨x, b⟩, hx⟩ := s
  obtain ⟨⟨y, c⟩, hy⟩ := t
  show (carried x y ∧ c = rest 0 1 (pull y) b) ↔ (x = .table ∧ ((y, c) = _ ∨ (y, c) = _)) ∨
    (x ≠ .table ∧ (y, c) = (.table, b))
  unfold carried
  cases x <;> cases y <;> cases b <;> cases c <;> decide

/-- Some step of this beam can't be taken back by one step. -/
theorem rocker_one_way : ¬ rocker.Fair := by
  intro fair
  have h := (beam_fair carried pull 0 1 (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)).1 fair
    .table .left ⟨by decide, .inl rfl⟩ ⟨by decide, by decide⟩
  exact absurd h.2 (by decide)

end WeighPour

#print axioms WeighPour.small_iff
#print axioms WeighPour.fair_iff
#print axioms WeighPour.silver_not_small
#print axioms WeighPour.two_jugs
#print axioms WeighPour.measure
#print axioms WeighPour.balances_needed
#print axioms WeighPour.rods_needed
#print axioms WeighPour.compare
#print axioms WeighPour.even_rule
#print axioms WeighPour.beam_fair
#print axioms WeighPour.no_memory
#print axioms WeighPour.beam_small
#print axioms WeighPour.rocker_moves
#print axioms WeighPour.rocker_one_way
