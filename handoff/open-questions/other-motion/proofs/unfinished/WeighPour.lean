-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
-- Accepted so far by Lean. Missing: the exact ring of whole-number jugs, balances, notes.
import Motion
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

instance {G : Type} [Scale G] : OfNat G 0 := ⟨Scale.zero⟩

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
theorem Reached.all {C : G × G → Prop} (zero : C (0, 0)) (keep : ∀ a s, C s → C (WeighPour.act p q a s))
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
  obtain ⟨m, n, hm, _, e⟩ := (small_iff a (by intro h; exact absurd (congrArg Silver.a h) (by decide))
    b (by intro h; exact absurd (congrArg Silver.b h) (by decide))).1 small
  rw [Silver.times_one, Silver.times_root] at e
  have : (m : Int) = 0 := congrArg Silver.a e
  omega

end WeighPour

#print axioms WeighPour.small_iff
#print axioms WeighPour.fair_iff
#print axioms WeighPour.silver_not_small
