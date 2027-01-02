-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Parts that are brought in from outside: a shelf, coins that are swallowed, and bins without a limit.

Prepend `Motion.lean`.

A player may hold parts in the hand. He puts them into the box and sometimes gets them back. Does
this allow puzzles that a closed box of sliding solids can't play? The answer depends only on what
happens to the parts.

What is proved:

* `shelf_adds_nothing`. Finitely many parts lie on a shelf and can be put in and taken out. This
  box plays like the closed box in which each part has one more place. `equal_parts` says that
  equal parts can be exchanged and no play notices it.
* `price`. A one-way move costs a fall. Take any mechanism of parts that slide and parts that fall,
  and let it show only moves of the puzzle. Each play then uses at least as many falls as it shows
  one-way moves. In `price` a fallen part is never lifted again. `price_lifted` counts the falls
  themselves and holds also when the hand lifts parts. A fall goes from one rest to the next, and
  what shows only on the way is not seen.
* `coins_exact`. This is the least price. In the coin box each coin falls from the hand to the top
  ledge of a shaft, then from ledge to ledge, and then out of the box, where it is lost. With `h`
  ledges a coin falls `h + 1` times. The box plays every puzzle, and `j` one-way moves use exactly
  `j / (h + 1)` coins, rounded up. Moves that can be reversed are free. So one coin with one ledge
  pays for two one-way moves and not only for one. In the file `h` is `g + 1`, so that there is
  at least one ledge.
* `endless_is`, `round_is`. With coins without end the box is the puzzle. One single coin is also
  enough, if it lands in a tray and the hand lifts it back to the top.
* `swallowed_exactly`. So swallowed coins without end are worth exactly one latch. They give the
  mechanisms that play like finite ones, and no others.
* `cards_exactly`, `fair_cards_exactly`. Pieces that stay in bins and can be taken out again give
  more. Let the inside be finite and let there be `d` bins for equal pieces. The moves can be
  written on finitely many cards "needs these pieces, leaves those" exactly when spare pieces get
  in nobody's way and no move shifts more than a fixed number of pieces. These are the vector
  addition systems with states, also called Petri nets.
* `bin_not_small`. One bin without a limit and a wheel with three colors play like no finite
  mechanism, although every step can be reversed.
* `bounded_bins`, `bounded_needs`. If each bin holds at most `c` pieces there are `(c + 1) ^ d`
  arrangements for each place of the inside, and in the example none of them can be saved.
* `debt_small`. With the same cards and counts that may go below zero, the inside alone plays the
  same. So a count matters only because it can run out.

What was known. Vector addition systems are due to Karp and Miller, Parallel program schemata
(1969), and with states to Hopcroft and Pansiot (1979). An overview is
https://en.wikipedia.org/wiki/Vector_addition_system. That finitely many least stocks are enough is
Dickson's lemma, https://en.wikipedia.org/wiki/Dickson%27s_lemma, and it is proved here again as
`least_stocks`. `cards_exactly` is a short consequence of it. One latch for all one-way moves is in
`OneLatch.lean`. A short search found no earlier source for the price in falls.

What is not covered. In the coin box the coin moves no solid part while it falls. A coin that strikes
a flap on its way is allowed in `price` and not in the box. Coins and ledges are places with rules here. Their shapes are not drawn, and
it is a house rule that a coin falls and never climbs. That finite reversible rules for the solids
can be built as loose blocks is the subject of `UniversalPuzzle.lean` and `PlatesOnRods.lean`. The
list of cards says what a move needs. A hand that brings one piece at a time is not modelled.
Nothing is said about how to find a solution.
-/

namespace OutsideSupply
open Motion

variable {P : Type}

/-! ### The route that a play shows -/

/-- The positions that a play shows, the latest one first. -/
inductive Shows (M : Mech P) (a : M.State) : List P → M.State → Prop
  | stay : Shows M a [M.look a] a
  | still {l b c} : Shows M a l b → M.step b c → M.look c = M.look b → Shows M a l c
  | turn {l b c} : Shows M a l b → M.step b c → M.look c ≠ M.look b →
      Shows M a (M.look c :: l) c

/-- A route of the puzzle, the latest position first. The number counts its one-way moves. -/
inductive Path (Z : Puzzle P) (p : P) : Nat → List P → Prop
  | stay : Path Z p 0 [p]
  | both {j q r l} : Path Z p j (q :: l) → Z.move q r → Z.move r q → Path Z p j (r :: q :: l)
  | oneWay {j q r l} : Path Z p j (q :: l) → Z.move q r → ¬ Z.move r q →
      Path Z p (j + 1) (r :: q :: l)

section routes

variable {M : Mech P} {a b c : M.State} {l : List P} {Z : Puzzle P} {p q : P} {j k : Nat}

theorem Shows.head (h : Shows M a l b) : ∃ m, l = M.look b :: m := by
  induction h with
  | stay => exact ⟨[], rfl⟩
  | still _ _ e ih => rw [e]; exact ih
  | turn => exact ⟨_, rfl⟩

/-- A play with `k` changes shows `k + 1` positions. -/
theorem play_iff : M.Play a k b ↔ ∃ l, l.length = k + 1 ∧ Shows M a l b := by
  constructor
  · intro h
    induction h with
    | stay => exact ⟨[M.look a], rfl, .stay⟩
    | still _ s e ih =>
      obtain ⟨l, n, h⟩ := ih
      exact ⟨l, n, .still h s e⟩
    | turn _ s e ih =>
      obtain ⟨l, n, h⟩ := ih
      exact ⟨_, congrArg (· + 1) n, .turn h s e⟩
  · intro ⟨l, n, h⟩
    induction h generalizing k with
    | stay =>
      have : k = 0 := by simpa using n.symm
      rw [this]; exact .stay
    | still _ s e ih => exact .still (ih n) s e
    | @turn l b c h s e ih =>
      cases k with
      | zero =>
        obtain ⟨m, e'⟩ := h.head
        rw [e'] at n
        simp at n
      | succ k => exact .turn (ih (by simpa using n)) s e

/-- A route with its one-way moves counted is a route. -/
theorem route_iff {k : Nat} : Z.Route p k q ↔ ∃ j m, m.length = k ∧ Path Z p j (q :: m) := by
  constructor
  · intro h
    induction h with
    | stay => exact ⟨0, [], rfl, .stay⟩
    | @move k q r _ s ih =>
      obtain ⟨j, m, n, h⟩ := ih
      by_cases o : Z.move r q
      · exact ⟨j, q :: m, congrArg (· + 1) n, .both h s o⟩
      · exact ⟨j + 1, q :: m, congrArg (· + 1) n, .oneWay h s o⟩
  · intro ⟨j, m, n, h⟩
    generalize e : q :: m = l at h
    induction h generalizing q m k with
    | stay => cases e; cases n; exact .stay
    | both _ s _ ih => cases e; cases n; exact .move (ih _ rfl rfl) s
    | oneWay _ s _ ih => cases e; cases n; exact .move (ih _ rfl rfl) s

/-- The route settles how many of its moves are one-way. -/
theorem Path.count (h : Path Z p j l) (h' : Path Z p k l) : j = k := by
  induction h generalizing k with
  | stay => cases h'; rfl
  | both _ _ o ih =>
    cases h' with
    | both h' _ _ => exact ih h'
    | oneWay _ _ o' => exact absurd o o'
  | oneWay _ _ o ih =>
    cases h' with
    | both _ _ o' => exact absurd o' o
    | oneWay h' _ _ => exact congrArg (· + 1) (ih h')

end routes

/-! ### The price of a one-way move -/

/-- Solid parts that slide, and parts that fall. A slide can be taken back. A fall can't. Every
loose part that can fall has only so many falls left, and `left` is the sum over all of them, in
the hand and in the box. Nothing else is asked. There may be any number of parts, of any shape. -/
structure Falling (P : Type) where
  State : Type
  slide : State → State → Prop
  fall : State → State → Prop
  look : State → P
  left : State → Nat
  back : ∀ {s t}, slide s t → slide t s
  keeps : ∀ {s t}, slide s t → left t = left s
  costs : ∀ {s t}, fall s t → left t < left s

def Falling.mech (N : Falling P) : Mech P := ⟨N.State, fun s t => N.slide s t ∨ N.fall s t, N.look⟩

/-- The mechanism never shows a move that the puzzle does not have. -/
def Honest (M : Mech P) (Z : Puzzle P) : Prop :=
  ∀ s t, M.step s t → M.look t ≠ M.look s → Z.move (M.look s) (M.look t)

/-- **A one-way move costs a fall.** Whatever route an honest mechanism of sliding and falling
parts shows, it is a route of the puzzle, and the falls that are gone afterwards are at least as
many as the one-way moves on it. -/
theorem price (N : Falling P) {Z : Puzzle P} (honest : Honest N.mech Z) {s t : N.State}
    {l : List P} (h : Shows N.mech s l t) :
    ∃ j, Path Z (N.look s) j l ∧ j + N.left t ≤ N.left s := by
  induction h with
  | stay => exact ⟨0, .stay, by simp⟩
  | @still l b c _ m _ ih =>
    obtain ⟨j, p, le⟩ := ih
    refine ⟨j, p, ?_⟩
    rcases m with m | m
    · rw [N.keeps m]; exact le
    · have := N.costs m
      omega
  | @turn l b c h m ne ih =>
    obtain ⟨j, p, le⟩ := ih
    obtain ⟨l', e⟩ := h.head
    subst e
    have go := honest b c m ne
    by_cases o : Z.move (N.mech.look c) (N.mech.look b)
    · refine ⟨j, .both p go o, ?_⟩
      rcases m with m | m
      · rw [N.keeps m]; exact le
      · have := N.costs m
        omega
    · refine ⟨j + 1, .oneWay p go o, ?_⟩
      rcases m with m | m
      · exact absurd (honest c b (.inl (N.back m)) fun e => ne e.symm) o
      · have := N.costs m
        omega

/-- Parts that slide and parts that fall, when a fallen part may also be lifted again. A lift is a
slide here, because the hand can lower the part again. Nothing is counted in the states. -/
structure Lifting (P : Type) where
  State : Type
  slide : State → State → Prop
  fall : State → State → Prop
  look : State → P
  back : ∀ {s t}, slide s t → slide t s

def Lifting.mech (N : Lifting P) : Mech P := ⟨N.State, fun s t => N.slide s t ∨ N.fall s t, N.look⟩

open Classical in
/-- The positions that a play shows, the latest one first. The number counts the falls in it. -/
inductive Lifting.Falls (N : Lifting P) (a : N.State) : Nat → List P → N.State → Prop
  | stay : N.Falls a 0 [N.look a] a
  | slide {f l b c} : N.Falls a f l b → N.slide b c →
      N.Falls a f (if N.look c = N.look b then l else N.look c :: l) c
  | fall {f l b c} : N.Falls a f l b → N.fall b c →
      N.Falls a (f + 1) (if N.look c = N.look b then l else N.look c :: l) c

open Classical in
/-- **The price when parts may be lifted again.** A play that shows a route with `j` one-way moves
contains at least `j` falls. So lifting a part makes the coins last, and it saves no fall. -/
theorem price_lifted (N : Lifting P) {Z : Puzzle P} (honest : Honest N.mech Z) {s t : N.State}
    {f : Nat} {l : List P} (h : N.Falls s f l t) :
    ∃ j, Path Z (N.look s) j l ∧ j ≤ f ∧ ∃ m, l = N.look t :: m := by
  induction h with
  | stay => exact ⟨0, .stay, Nat.le_refl _, [], rfl⟩
  | @slide f l b c _ m ih =>
    obtain ⟨j, p, le, l', e⟩ := ih
    subst e
    by_cases same : N.look c = N.look b
    · rw [if_pos same, same]
      exact ⟨j, p, le, l', rfl⟩
    · rw [if_neg same]
      exact ⟨j, .both p (honest b c (.inl m) same)
        (honest c b (.inl (N.back m)) fun e => same e.symm), le, _, rfl⟩
  | @fall f l b c _ m ih =>
    obtain ⟨j, p, le, l', e⟩ := ih
    subst e
    by_cases same : N.look c = N.look b
    · rw [if_pos same, same]
      exact ⟨j, p, Nat.le_succ_of_le le, l', rfl⟩
    · rw [if_neg same]
      by_cases o : Z.move (N.look c) (N.look b)
      · exact ⟨j, .both p (honest b c (.inr m) same) o, Nat.le_succ_of_le le, _, rfl⟩
      · exact ⟨j + 1, .oneWay p (honest b c (.inr m) same) o, Nat.succ_le_succ le, _, rfl⟩

/-! ### The coin box -/

/-- The arrangements of a coin box for the puzzle `Z`. There is one shaft with `g + 1` ledges. The
second entry is the place of the coin. Zero says that the shaft is empty, and ledge `g + 1` is the
highest one. In `rest p c` the solids show `p`. In `before` and `after` the solids are in the
passage for the one-way move from `u` to `v` that is made for a coin which starts at `c`. They are
the same solids in the same places. Before the fall the coin is at `c`, and after it one place
lower. -/
inductive Inside (Z : Puzzle P) (g : Nat)
  | rest (p : P) (c : Fin (g + 2))
  | before (u v : P) (go : Z.move u v) (no : ¬ Z.move v u) (c : Fin (g + 2))
  | after (u v : P) (go : Z.move u v) (no : ¬ Z.move v u) (c : Fin (g + 2))

/-- Where a coin lands. From a ledge it falls to the next one, and from the lowest one out of the
box. Into an empty shaft a coin falls from the hand and lands on the highest ledge. -/
def lower {g : Nat} (c : Fin (g + 2)) : Fin (g + 2) :=
  if c.val = 0 then ⟨g + 1, by omega⟩ else ⟨c.val - 1, by omega⟩

namespace Inside

variable {Z : Puzzle P} {g : Nat}

def look : Inside Z g → P
  | rest p _ => p
  | before u _ _ _ _ => u
  | after _ v _ _ _ => v

def coin : Inside Z g → Fin (g + 2)
  | rest _ c => c
  | before _ _ _ _ c => c
  | after _ _ _ _ c => lower c

/-- Where the solid parts are, without the coin. -/
def solids : Inside Z g → P ⊕ (P × P × Fin (g + 2))
  | rest p _ => .inl p
  | before u v _ _ c => .inr (u, v, c)
  | after u v _ _ c => .inr (u, v, c)

/-- The solid parts slide. -/
inductive Slide : Inside Z g → Inside Z g → Prop
  | move {p q c} : Z.move p q → Z.move q p → Slide (rest p c) (rest q c)
  | enter {u v go no c} : Slide (rest u c) (before u v go no c)
  | retreat {u v go no c} : Slide (before u v go no c) (rest u c)
  | leave {u v go no c} : Slide (after u v go no c) (rest v (lower c))
  | return {u v go no c} : Slide (rest v (lower c)) (after u v go no c)

/-- The coin falls. -/
inductive Fall : Inside Z g → Inside Z g → Prop
  | fall {u v go no c} : Fall (before u v go no c) (after u v go no c)

theorem Slide.back {s t : Inside Z g} (h : Slide s t) : Slide t s := by
  cases h with
  | move a b => exact .move b a
  | enter => exact .retreat
  | retreat => exact .enter
  | leave => exact .return
  | «return» => exact .leave

theorem lower_ne (c : Fin (g + 2)) : lower c ≠ c := by
  intro e
  have := congrArg Fin.val e
  unfold lower at this
  split at this <;> simp at this <;> omega

/-- The model keeps to the physical picture. An arrangement is settled by the places of the solids
and of the coin. While solids slide the coin stays where it is. While the coin falls the solids
stay where they are, and it falls from its place to the next lower one. -/
theorem picture : (∀ s t : Inside Z g, s.solids = t.solids → s.coin = t.coin → s = t) ∧
    (∀ s t : Inside Z g, Slide s t → t.coin = s.coin) ∧
    ∀ s t : Inside Z g, Fall s t → t.solids = s.solids ∧ t.coin = lower s.coin := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t e e'
    cases s <;> cases t <;> simp only [solids, coin, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at e e'
    · rw [e, e']
    · obtain ⟨a, b, c⟩ := e; subst a b c; rfl
    · obtain ⟨a, b, c⟩ := e; subst a b c; exact absurd e'.symm (lower_ne _)
    · obtain ⟨a, b, c⟩ := e; subst a b c; exact absurd e' (lower_ne _)
    · obtain ⟨a, b, c⟩ := e; subst a b c; rfl
  · intro s t h
    cases h <;> rfl
  · intro s t h
    cases h
    exact ⟨rfl, rfl⟩

end Inside

open Inside

variable {g : Nat}

theorem fall_coin {n : Nat} (c : Fin (g + 2)) :
    (n + if c.val = 0 then 1 else 0) * (g + 2) + c.val = n * (g + 2) + (lower c).val + 1 := by
  unfold lower
  split <;> rename_i z
  · rw [z, Nat.add_mul]
    simp only
    omega
  · rw [Nat.add_zero]
    simp only
    omega

/-- **The coin box with a pile of coins in the hand.** The second entry counts the coins in the
hand. A coin from the hand is used exactly when something falls into the empty shaft. A coin that
falls out of the shaft is swallowed. -/
def pile (Z : Puzzle P) (g : Nat) : Falling P where
  State := Inside Z g × Nat
  slide s t := Slide s.1 t.1 ∧ t.2 = s.2
  fall s t := Fall s.1 t.1 ∧ s.2 = t.2 + if s.1.coin.val = 0 then 1 else 0
  look s := s.1.look
  left s := s.2 * (g + 2) + s.1.coin.val
  back h := ⟨h.1.back, h.2.symm⟩
  keeps {s t} h := by
    show t.2 * (g + 2) + t.1.coin.val = s.2 * (g + 2) + s.1.coin.val
    rw [h.2, picture.2.1 _ _ h.1]
  costs {s t} h := by
    show t.2 * (g + 2) + t.1.coin.val < s.2 * (g + 2) + s.1.coin.val
    rw [h.2, (picture.2.2 _ _ h.1).2, fall_coin]
    exact Nat.lt_succ_self _

variable {Z : Puzzle P} {s t : (pile Z g).State} {l : List P} {j : Nat}

/-- A fall costs exactly one. -/
theorem pile_fall (h : (pile Z g).fall s t) : (pile Z g).left s = (pile Z g).left t + 1 := by
  show s.2 * (g + 2) + s.1.coin.val = t.2 * (g + 2) + t.1.coin.val + 1
  rw [h.2, (picture.2.2 _ _ h.1).2, fall_coin]

theorem slide_look {s t : Inside Z g} (h : Slide s t) :
    t.look = s.look ∨ (Z.move s.look t.look ∧ Z.move t.look s.look) := by
  cases h with
  | move a b => exact .inr ⟨a, b⟩
  | enter => exact .inl rfl
  | retreat => exact .inl rfl
  | leave => exact .inl rfl
  | «return» => exact .inl rfl

theorem fall_look {s t : Inside Z g} (h : Fall s t) :
    Z.move s.look t.look ∧ ¬ Z.move t.look s.look := by
  cases h with
  | fall => exact ⟨by assumption, by assumption⟩

/-- Every play of the coin box shows a route, and every one-way move on it costs exactly one
fall. -/
theorem pile_shows (h : Shows (pile Z g).mech s l t) :
    ∃ j, Path Z s.1.look j l ∧ j + (pile Z g).left t = (pile Z g).left s := by
  induction h with
  | stay => exact ⟨0, .stay, Nat.zero_add _⟩
  | @still l b c _ m e ih =>
    obtain ⟨j, p, le⟩ := ih
    refine ⟨j, p, ?_⟩
    rcases m with m | m
    · rw [(pile Z g).keeps m]; exact le
    · have a := fall_look m.1
      have e : c.1.look = b.1.look := e
      rw [e] at a
      exact absurd a.1 a.2
  | @turn l b c h m ne ih =>
    obtain ⟨j, p, le⟩ := ih
    obtain ⟨l', e⟩ := h.head
    subst e
    rcases m with m | m
    · rcases slide_look m.1 with e | ⟨go, o⟩
      · exact absurd e ne
      · refine ⟨j, .both p go o, ?_⟩
        rw [(pile Z g).keeps m]; exact le
    · have a := fall_look m.1
      refine ⟨j + 1, .oneWay p a.1 a.2, ?_⟩
      have := pile_fall m
      omega

/-- From every arrangement the solids can come to rest without a coin and without a change. -/
theorem come_to_rest (s : Inside Z g) :
    ∃ c, c = s.coin ∧ (s = .rest s.look c ∨ Slide s (.rest s.look c)) := by
  cases s with
  | rest p c => exact ⟨c, rfl, .inl rfl⟩
  | before u v go no c => exact ⟨c, rfl, .inr .retreat⟩
  | after u v go no c => exact ⟨lower c, rfl, .inr .leave⟩

/-- Every route can be shown as long as the falls last. -/
theorem pile_plays (h : Path Z s.1.look j l) (le : j ≤ (pile Z g).left s) :
    ∃ q m c n, l = q :: m ∧ Shows (pile Z g).mech s l (.rest q c, n) ∧
      j + (pile Z g).left (.rest q c, n) = (pile Z g).left s := by
  induction h with
  | stay =>
    obtain ⟨c, e, r⟩ := come_to_rest s.1
    have same : (pile Z g).left (.rest s.1.look c, s.2) = (pile Z g).left s := by
      show s.2 * (g + 2) + c.val = s.2 * (g + 2) + s.1.coin.val
      rw [e]
    refine ⟨_, [], c, s.2, rfl, ?_, by rw [same, Nat.zero_add]⟩
    rcases r with r | r
    · have : s = (.rest s.1.look c, s.2) := Prod.ext r rfl
      have h := Shows.stay (M := (pile Z g).mech) (a := s)
      rw [← this]
      exact h
    · exact .still .stay (.inl ⟨r, rfl⟩) rfl
  | @both j q r l _ go o ih =>
    obtain ⟨_, _, c, n, e, h, le'⟩ := ih le
    cases e
    have ne : r ≠ q := fun e => Z.changes q (by rw [e] at go; exact go)
    have h : Shows (pile Z g).mech s (r :: q :: l) (.rest r c, n) :=
      @Shows.turn P (pile Z g).mech s _ _ (.rest r c, n) h (.inl ⟨.move go o, rfl⟩) ne
    exact ⟨r, _, c, n, rfl, h, le'⟩
  | @oneWay j q r l _ go no ih =>
    obtain ⟨_, _, c, n, e, h, le'⟩ := ih (Nat.le_of_succ_le le)
    cases e
    have some : ∃ m, n = m + if c.val = 0 then 1 else 0 := by
      split <;> rename_i z
      · cases n with
        | zero =>
          have : (pile Z g).left (.rest q c, 0) = 0 := by
            show 0 * (g + 2) + c.val = 0
            omega
          omega
        | succ m => exact ⟨m, rfl⟩
      · exact ⟨n, rfl⟩
    obtain ⟨m, e⟩ := some
    have ne : r ≠ q := fun e => Z.changes q (by rw [e] at go; exact go)
    have f : (pile Z g).fall (.before q r go no c, n) (.after q r go no c, m) := ⟨.fall, e⟩
    have h1 : Shows (pile Z g).mech s (q :: l) (.before q r go no c, n) :=
      .still h (.inl ⟨.enter, rfl⟩) rfl
    have h2 : Shows (pile Z g).mech s (r :: q :: l) (.after q r go no c, m) :=
      .turn h1 (.inr f) ne
    have h3 : Shows (pile Z g).mech s (r :: q :: l) (.rest r (lower c), m) :=
      .still h2 (.inl ⟨.leave, rfl⟩) rfl
    refine ⟨r, _, lower c, m, rfl, h3, ?_⟩
    have a := pile_fall f
    have b : (pile Z g).left (.before q r go no c, n) = (pile Z g).left (.rest q c, n) := rfl
    have b' : (pile Z g).left (.after q r go no c, m) = (pile Z g).left (.rest r (lower c), m) :=
      rfl
    omega

/-- **The exact price.** Take a coin box with `g + 1` ledges in its shaft, an empty shaft and `n`
coins in the hand. It can show a route exactly when the route has at most `n (g + 2)` one-way
moves. A play that shows a route with `j` one-way moves uses exactly `j / (g + 2)` coins, rounded
up. -/
theorem coins_exact (Z : Puzzle P) (g n : Nat) (p : P) (l : List P) :
    ((∃ t, Shows (pile Z g).mech (.rest p 0, n) l t) ↔
      ∃ j, Path Z p j l ∧ j ≤ n * (g + 2)) ∧
    ∀ t j, Shows (pile Z g).mech (.rest p 0, n) l t → Path Z p j l →
      t.2 + (j + g + 1) / (g + 2) = n := by
  have full : (pile Z g).left (.rest p 0, n) = n * (g + 2) := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ⟨t, h⟩
    obtain ⟨j, p, e⟩ := pile_shows h
    exact ⟨j, p, by omega⟩
  · intro ⟨j, h, le⟩
    obtain ⟨q, m, c, n', _, h, _⟩ :=
      pile_plays (s := ((.rest p 0, n) : Inside Z g × Nat)) h (by rw [full]; exact le)
    exact ⟨_, h⟩
  · intro t j h p
    obtain ⟨j', p', e⟩ := pile_shows h
    cases p.count p'
    have e : j + (t.2 * (g + 2) + t.1.coin.val) = n * (g + 2) := e
    have small := t.1.coin.isLt
    have le : t.2 ≤ n := by
      refine Nat.le_of_not_lt fun lt => ?_
      have := Nat.mul_le_mul_right (g + 2) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_mul] at e
    have : (j + g + 1) / (g + 2) = d := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · omega
      · rw [Nat.succ_mul]; omega
    rw [this]

/-! ### Coins without end, and one coin that comes back -/

/-- The coin box with an endless supply of coins, all of them swallowed. Nobody has to count. -/
def endless (Z : Puzzle P) (g : Nat) : Mech P :=
  ⟨Inside Z g, fun s t => Slide s t ∨ Fall s t, Inside.look⟩

/-- The coin box with a single coin. A coin that falls out of the shaft lands in a tray, and the
hand takes it back. So the second entry, the coins in the hand, is 1 when the shaft is empty and 0
otherwise. -/
def round (Z : Puzzle P) (g : Nat) : Mech P where
  State := {s : Inside Z g × Nat // s.2 + (if s.1.coin.val = 0 then 0 else 1) = 1}
  step s t := (Slide s.1.1 t.1.1 ∧ t.1.2 = s.1.2) ∨
    (Fall s.1.1 t.1.1 ∧ s.1.2 + (if t.1.1.coin.val = 0 then 1 else 0) =
      t.1.2 + if s.1.1.coin.val = 0 then 1 else 0)
  look s := s.1.1.look

theorem round_alike (Z : Puzzle P) (g : Nat) : Alike (round Z g) (endless Z g) := by
  have one : ∀ s t : (round Z g).State, (round Z g).step s t → (endless Z g).step s.1.1 t.1.1 :=
    fun s t h => h.imp And.left And.left
  have lift : ∀ (s : (round Z g).State) (t : Inside Z g), (endless Z g).step s.1.1 t →
      ∃ t' : (round Z g).State, t'.1.1 = t ∧ (round Z g).step s t' := by
    intro ⟨⟨s, n⟩, e⟩ t h
    have e : n + (if s.coin.val = 0 then 0 else 1) = 1 := e
    rcases h with h | h
    · refine ⟨⟨(t, n), ?_⟩, rfl, .inl ⟨h, rfl⟩⟩
      show n + (if t.coin.val = 0 then 0 else 1) = 1
      rw [picture.2.1 _ _ h]; exact e
    · refine ⟨⟨(t, if t.coin.val = 0 then 1 else 0), ?_⟩, rfl, .inr ⟨h, ?_⟩⟩
      · show (if t.coin.val = 0 then 1 else 0) + (if t.coin.val = 0 then 0 else 1) = 1
        split <;> rfl
      · show n + (if t.coin.val = 0 then 1 else 0) = (if t.coin.val = 0 then 1 else 0) +
          if s.coin.val = 0 then 1 else 0
        split <;> split at e <;> simp_all
  refine ⟨fun s t => s.1.1 = t, Match.of_steps ?_ ?_ ?_, fun s => ⟨_, rfl⟩, fun t => ?_⟩
  · intro s t e
    rw [← e]; rfl
  · intro s t s' e h
    subst e
    obtain ⟨k, p, o⟩ := Mech.Play.one (one _ _ h)
    exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
      fun e => o.elim (fun o => absurd o.2 e) And.left⟩
  · intro s t t' e h
    subst e
    obtain ⟨u, rfl, h'⟩ := lift _ _ h
    obtain ⟨k, p, o⟩ := Mech.Play.one h'
    exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
      fun e => o.elim (fun o => absurd o.2 e) And.left⟩
  · refine ⟨⟨(t, if t.coin.val = 0 then 1 else 0), ?_⟩, rfl⟩
    show (if t.coin.val = 0 then 1 else 0) + (if t.coin.val = 0 then 0 else 1) = 1
    split <;> rfl

/-- **Coins without end play every puzzle.** The coin box shows every position, and from every
arrangement it reaches by `k` changes just the positions that the puzzle reaches by `k` moves.
Here the puzzle may have infinitely many positions. -/
theorem endless_is (Z : Puzzle P) (g : Nat) : (endless Z g).Is Z := by
  refine ⟨fun p => ⟨.rest p 0, rfl⟩, fun s k q => ⟨?_, ?_⟩⟩
  · intro ⟨t, h, e⟩
    induction h generalizing q with
    | stay => exact e ▸ .stay
    | still _ _ same ih => exact ih q (same.symm.trans e)
    | @turn k b c _ m ne ih =>
      refine e ▸ .move (ih _ rfl) ?_
      rcases m with m | m
      · exact (slide_look m).elim (fun e => absurd e ne) And.left
      · exact (fall_look m).1
  · intro h
    suffices ∃ c, (endless Z g).Play s k (.rest q c) by
      obtain ⟨c, h⟩ := this
      exact ⟨_, h, rfl⟩
    induction h with
    | stay =>
      obtain ⟨c, _, r⟩ := come_to_rest s
      refine ⟨c, ?_⟩
      rcases r with r | r
      · show (endless Z g).Play s 0 (.rest s.look c)
        rw [← r]
        exact .stay
      · exact .still .stay (.inl r) rfl
    | @move k q r _ go ih =>
      obtain ⟨c, h⟩ := ih
      have ne : r ≠ q := fun e => Z.changes q (by rw [e] at go; exact go)
      by_cases o : Z.move r q
      · exact ⟨c, @Mech.Play.turn P (endless Z g) s _ _ (.rest r c) h (.inl (.move go o)) ne⟩
      · have h1 : (endless Z g).Play s k (.before q r go o c) := .still h (.inl .enter) rfl
        have h2 : (endless Z g).Play s (k + 1) (.after q r go o c) :=
          .turn h1 (.inr .fall) ne
        exact ⟨lower c, .still h2 (.inl .leave) rfl⟩

/-- **One coin that comes back is enough for ever.** -/
theorem round_is (Z : Puzzle P) (g : Nat) : (round Z g).Is Z :=
  Mech.is_iff.2 ((round_alike Z g).trans (Mech.is_iff.1 (endless_is Z g)))

/-! ### Swallowed coins are worth exactly one latch -/

/-- The same mechanism, and the player sees less of it. -/
def relook {R : Type} (M : Mech P) (f : P → R) : Mech R := ⟨M.State, M.step, fun s => f (M.look s)⟩

theorem relook_play {R : Type} {M : Mech P} (f : P → R) {a b : M.State} {k : Nat}
    (h : M.Play a k b) (le : k ≤ 1) : ∃ k', (relook M f).Play a k' b ∧
      (f (M.look b) = f (M.look a) → k' = 0) ∧ (f (M.look b) ≠ f (M.look a) → k' = 1) := by
  induction h with
  | stay => exact ⟨0, .stay, fun _ => rfl, fun h => absurd rfl h⟩
  | @still k b c _ m e ih =>
    obtain ⟨k', p, z, o⟩ := ih le
    rw [e]
    exact ⟨k', .still p m (congrArg f e), z, o⟩
  | @turn k b c h m _ ih =>
    have same := h.same (by omega)
    obtain ⟨k', p, z, _⟩ := ih (by omega)
    cases z (congrArg f same)
    by_cases e : f (M.look c) = f (M.look b)
    · exact ⟨0, .still p m e, fun _ => rfl, fun n => absurd (e.trans (congrArg f same)) n⟩
    · exact ⟨1, .turn p m e, fun n => absurd (n.trans (congrArg f same).symm) e, fun _ => rfl⟩

theorem match_relook {R : Type} {M N : Mech P} {rel : M.State → N.State → Prop} (f : P → R)
    (h : Match M N rel) : Match (relook M f) (relook N f) rel := by
  refine Match.of_steps (fun r => congrArg f (h.look r)) ?_ ?_
  · intro s t s' r m
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := M) m
    obtain ⟨t', q, r'⟩ := h.forth r p
    obtain ⟨k', q', z, w⟩ := relook_play f q (by omega)
    rw [h.look r, h.look r'] at z w
    exact ⟨k', t', q', r', z, w⟩
  · intro s t t' r m
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := N) m
    obtain ⟨s', q, r'⟩ := h.back r p
    obtain ⟨k', q', z, w⟩ := relook_play f q (by omega)
    rw [← h.look r, ← h.look r'] at z w
    exact ⟨k', s', q', r', z, w⟩

theorem alike_relook {R : Type} {M N : Mech P} (f : P → R) :
    Alike M N → Alike (relook M f) (relook N f)
  | ⟨_, h, l, r⟩ => ⟨_, match_relook f h, l, r⟩

/-- **An endless supply of swallowed coins is worth exactly one latch.** A mechanism plays like a
coin box for a finite puzzle, perhaps with some of it hidden, exactly when it plays like a finite
mechanism. One latch in a box of sliding solids gives the same class. -/
theorem swallowed_exactly (M : Mech P) (g : Nat) : M.Small ↔
    ∃ (S : Type) (_ : Nonempty (Listed S)) (Z : Puzzle S) (f : S → P),
      Alike M (relook (endless Z g) f) := by
  constructor
  · intro ⟨F, fin, a⟩
    let Z : Puzzle F.State := ⟨fun s t => F.step s t ∧ s ≠ t, fun _ h => h.2 rfl⟩
    refine ⟨F.State, fin, Z, F.look, a.trans ?_⟩
    refine Alike.trans ?_ (alike_relook F.look (Mech.is_iff.1 (endless_is Z g))).symm
    refine ⟨fun s t => s = t, Match.of_steps (fun r => by rw [r]; rfl) ?_ ?_, fun s => ⟨s, rfl⟩,
      fun s => ⟨s, rfl⟩⟩
    · intro s t s' r m
      subst r
      by_cases e : s = s'
      · subst e
        exact ⟨0, s, .stay, rfl, fun _ => rfl, fun h => absurd rfl h⟩
      · obtain ⟨k, p, o⟩ := Mech.Play.one (M := relook Z.mech F.look) (a := s) (b := s') ⟨m, e⟩
        exact ⟨k, s', p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
          fun e => o.elim (fun o => absurd o.2 e) And.left⟩
    · intro s t t' r m
      subst r
      obtain ⟨k, p, o⟩ := Mech.Play.one (M := F) m.1
      exact ⟨k, t', p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
          fun e => o.elim (fun o => absurd o.2 e) And.left⟩
  · intro ⟨S, fin, Z, f, a⟩
    exact ⟨relook Z.mech f, fin, a.trans (alike_relook f (Mech.is_iff.1 (endless_is Z g)))⟩


/-! ### Lists of everything -/

/-- All ways to give each of `n` things a member of a list. -/
def funs {B : Type} (l : List B) : (n : Nat) → List (Fin n → B)
  | 0 => [fun i => i.elim0]
  | n + 1 => l.bind fun b => (funs l n).map fun f => Fin.cases b f

theorem cases_eta {B : Type} {n : Nat} (f : Fin (n + 1) → B) :
    (Fin.cases (f 0) fun i => f i.succ : Fin (n + 1) → B) = f := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem mem_funs {B : Type} {l : List B} : ∀ {n : Nat} {f : Fin n → B},
    (∀ i, f i ∈ l) → f ∈ funs l n
  | 0, f, _ => by
    have : f = fun i => i.elim0 := funext fun i => i.elim0
    rw [this]
    exact List.mem_singleton.2 rfl
  | n + 1, f, h => by
    refine List.mem_bind.2 ⟨f 0, h 0, List.mem_map.2 ⟨fun i => f i.succ, ?_, cases_eta f⟩⟩
    exact mem_funs fun i => h i.succ

theorem of_mem_funs {B : Type} {l : List B} : ∀ {n : Nat} {f : Fin n → B},
    f ∈ funs l n → ∀ i, f i ∈ l
  | 0, _, _ => fun i => i.elim0
  | n + 1, f, h => by
    obtain ⟨b, hb, h1⟩ := List.mem_bind.1 h
    obtain ⟨f', h2, e⟩ := List.mem_map.1 h1
    subst e
    intro i
    refine Fin.cases hb (fun i => ?_) i
    exact of_mem_funs h2 i

theorem length_funs {B : Type} (l : List B) : ∀ n, (funs l n).length = l.length ^ n
  | 0 => rfl
  | n + 1 => by
    have : ∀ m : List B, (m.bind fun b => (funs l n).map fun f =>
        (Fin.cases b f : Fin (n + 1) → B)).length = m.length * l.length ^ n := by
      intro m
      induction m with
      | nil => simp
      | cons b m ih =>
        rw [List.bind_cons, List.length_append, ih, List.length_map, length_funs l n,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    show (l.bind _).length = _
    rw [this, Nat.pow_succ, Nat.mul_comm]

/-! ### A shelf beside the box -/

section shelf

variable {n : Nat} {A S : Type}

/-- Where the parts are as the box feels it. A part on the shelf has no place in the box. -/
def felt (s : Fin n → A ⊕ S) : Fin n → Option A := fun i =>
  match s i with
  | .inl a => some a
  | .inr _ => none

/-- A box with `n` parts that may also lie on a shelf outside. `A` are the places in the box and
`S` are the spots on the shelf. The rules `law` of the box know only who is inside and where. What
lies on the shelf may be moved about on the shelf at any time. -/
def shelf (law : (Fin n → Option A) → (Fin n → Option A) → Prop) (look : (Fin n → Option A) → P) :
    Mech P :=
  ⟨Fin n → A ⊕ S, fun s t => law (felt s) (felt t) ∨ felt t = felt s, fun s => look (felt s)⟩

/-- The closed box in which every part has one more place, called `none`. -/
def closed (law : (Fin n → Option A) → (Fin n → Option A) → Prop) (look : (Fin n → Option A) → P) :
    Mech P := ⟨Fin n → Option A, law, look⟩

/-- **A shelf adds nothing.** A box with finitely many parts that are taken out and put back plays
like the closed box in which every part has one more place. With `a` places the closed box has
`(a + 1) ^ n` arrangements. If the moves of the box can be reversed, all moves can. -/
theorem shelf_adds_nothing [Listed A] (spot : S)
    (law : (Fin n → Option A) → (Fin n → Option A) → Prop) (look : (Fin n → Option A) → P) :
    Alike (shelf (S := S) law look) (closed law look) ∧
    (∃ l : Listed (closed law look).State, @size _ l = (size A + 1) ^ n) ∧
    (shelf (S := S) law look).Small ∧
    ((∀ s t, law s t → law t s) → (shelf (S := S) law look).Fair ∧ (closed law look).Fair) := by
  let put (x : Fin n → Option A) : Fin n → A ⊕ S := fun i =>
    match x i with
    | some a => .inl a
    | none => .inr spot
  have put_felt : ∀ x, felt (put x) = x := by
    intro x
    funext i
    simp only [felt, put]
    cases x i <;> rfl
  have alike : Alike (shelf (S := S) law look) (closed law look) := by
    refine ⟨fun s x => felt s = x, Match.of_steps ?_ ?_ ?_, fun s => ⟨_, rfl⟩,
      fun x => ⟨put x, put_felt x⟩⟩
    · intro s x r
      rw [← r]; rfl
    · intro s x s' r h
      subst r
      rcases h with h | h
      · obtain ⟨k, p, o⟩ := Mech.Play.one (M := closed law look) h
        exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
          fun e => o.elim (fun o => absurd o.2 e) And.left⟩
      · exact ⟨0, _, .stay, h, fun _ => rfl, fun e => absurd (congrArg look h) e⟩
    · intro s x x' r h
      subst r
      have h : (shelf (S := S) law look).step s (put x') := .inl (by rw [put_felt]; exact h)
      obtain ⟨k, p, o⟩ := Mech.Play.one h
      have e' : (shelf (S := S) law look).look (put x') = look x' := congrArg look (put_felt x')
      rw [e'] at o
      exact ⟨k, _, p, put_felt x', fun e => o.elim And.left fun o => absurd e o.2,
        fun e => o.elim (fun o => absurd o.2 e) And.left⟩
  have list : ∃ l : Listed (closed law look).State, @size _ l = (size A + 1) ^ n := by
    refine ⟨⟨funs (none :: Listed.all.map some) n, fun x => mem_funs fun i => ?_⟩, ?_⟩
    · cases x i with
      | none => exact List.mem_cons_self _ _
      | some a => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, Listed.complete a, rfl⟩)
    · show (funs _ _).length = _
      rw [length_funs, List.length_cons, List.length_map]
      rfl
  exact ⟨alike, list, ⟨_, ⟨list.choose⟩, alike⟩,
    fun h => ⟨fun _ _ m => m.imp (h _ _) Eq.symm, fun _ _ => h _ _⟩⟩

/-- **Equal parts are twins.** If the rules and the look stay the same whenever the parts change
places by `f`, which `g` takes back, then no play can tell an arrangement from the one with the
parts exchanged. So of equal parts only the number at each place matters. -/
theorem equal_parts {I B : Type} (law : (I → B) → (I → B) → Prop) (look : (I → B) → P)
    (f g : I → I) (gf : ∀ i, g (f i) = i)
    (same : ∀ s, look (fun i => s (f i)) = look s)
    (there : ∀ s t, law s t → law (fun i => s (f i)) fun i => t (f i))
    (back : ∀ s t, law (fun i => s (f i)) (fun i => t (f i)) → law s t) (s : I → B) :
    Twins ⟨I → B, law, look⟩ s fun i => s (f i) := by
  refine ⟨fun s t => t = fun i => s (f i), Match.of_steps ?_ ?_ ?_, rfl⟩
  · intro s t r
    rw [r]; exact same s
  · intro s t s' r h
    subst r
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := ⟨I → B, law, look⟩) (there _ _ h)
    have o : (k = 0 ∧ look (fun i => s' (f i)) = look (fun i => s (f i))) ∨
      (k = 1 ∧ look (fun i => s' (f i)) ≠ look (fun i => s (f i))) := o
    rw [same, same] at o
    exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
      fun e => o.elim (fun o => absurd o.2 e) And.left⟩
  · intro s t t' r h
    subst r
    have e : t' = fun i => (fun j => t' (g j)) (f i) := funext fun i => (congrArg t' (gf i)).symm
    have h : law s fun j => t' (g j) := back _ _ (by rw [← e]; exact h)
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := ⟨I → B, law, look⟩) h
    have o : (k = 0 ∧ look (fun j => t' (g j)) = look s) ∨
      (k = 1 ∧ look (fun j => t' (g j)) ≠ look s) := o
    have a : look t' = look fun j => t' (g j) := (congrArg look e).trans (same fun j => t' (g j))
    have b : look (fun i => s (f i)) = look s := same s
    refine ⟨k, _, p, e, fun h => ?_, fun h => ?_⟩
    · have h : look t' = look fun i => s (f i) := h
      rw [a, b] at h
      exact o.elim And.left fun o => absurd h o.2
    · have h : look t' ≠ look fun i => s (f i) := h
      rw [a, b] at h
      exact o.elim (fun o => absurd o.2 h) And.left

end shelf

/-! ### Bins -/

/-- What is in the `d` bins. The pieces in one bin are all equal, so only their number counts. -/
abbrev Stock (d : Nat) := Fin d → Nat

def add {d : Nat} (x e : Stock d) : Stock d := fun i => x i + e i

/-- A move written on a card. The inside goes from `start` to `finish`. Out of each bin the hand
takes as many pieces as `take` says, and then it puts in as many as `give` says. -/
structure Card (Q : Type) (d : Nat) where
  start : Q
  take : Stock d
  give : Stock d
  finish : Q

/-- The card can be played if there are enough pieces. `e` is what stays in the bins. -/
def Card.Plays {Q : Type} {d : Nat} (c : Card Q d) (s t : Q × Stock d) : Prop :=
  s.1 = c.start ∧ t.1 = c.finish ∧ ∃ e, s.2 = add c.take e ∧ t.2 = add c.give e

def Card.back {Q : Type} {d : Nat} (c : Card Q d) : Card Q d := ⟨c.finish, c.give, c.take, c.start⟩

variable {Q : Type} {d : Nat}

theorem Card.back_plays {c : Card Q d} {s t : Q × Stock d} (h : c.Plays s t) : c.back.Plays t s :=
  let ⟨a, b, e, x, y⟩ := h
  ⟨b, a, e, y, x⟩

/-- **Spare pieces get in nobody's way.** What can be done can also be done with more pieces in the
bins, and the extra ones stay. So no bin can feel that it is empty. -/
def Careless (law : Q × Stock d → Q × Stock d → Prop) : Prop :=
  ∀ q r x y e, law (q, x) (r, y) → law (q, add x e) (r, add y e)

/-- One move changes each bin by at most `b` pieces. -/
def Gradual (b : Nat) (law : Q × Stock d → Q × Stock d → Prop) : Prop :=
  ∀ s t, law s t → ∀ i, s.2 i ≤ t.2 i + b ∧ t.2 i ≤ s.2 i + b

/-- **Dickson's lemma.** If more pieces never hurt, then finitely many stocks are the least ones
that are enough. -/
theorem least_stocks : ∀ {d : Nat} (U : Stock d → Prop), (∀ x e, U x → U (add x e)) →
    ∃ l : List (Stock d), (∀ b, b ∈ l → U b) ∧ ∀ x, U x → ∃ b, b ∈ l ∧ ∃ e, x = add b e
  | 0, U, _ => by
    have one : ∀ x y : Stock 0, x = y := fun x y => funext fun i => i.elim0
    by_cases h : U fun i => i.elim0
    · refine ⟨[fun i => i.elim0], fun b m => ?_,
        fun x _ => ⟨_, List.mem_singleton.2 rfl, x, one _ _⟩⟩
      rw [List.mem_singleton.1 m]
      exact h
    · exact ⟨[], fun _ m => (nomatch m), fun x hx =>
        absurd (by rw [one x fun i => i.elim0] at hx; exact hx) h⟩
  | d + 1, U, up => by
    let cons (n : Nat) (x : Stock d) : Stock (d + 1) := Fin.cases n x
    have join : ∀ n m x e, add (cons n x) (cons m e) = cons (n + m) (add x e) := by
      intro n m x e
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    have shape : ∀ x : Stock (d + 1), ∃ n y, x = cons n y := fun x => ⟨_, _, (cases_eta x).symm⟩
    have up' : ∀ n x e, U (cons n x) → U (cons n (add x e)) := by
      intro n x e h
      have := up _ (cons 0 e) h
      rwa [join] at this
    have more : ∀ n m x, n ≤ m → U (cons n x) → U (cons m x) := by
      intro n m x le h
      have := up _ (cons (m - n) fun _ => 0) h
      rw [join] at this
      have e : n + (m - n) = m := by omega
      rw [e] at this
      exact this
    obtain ⟨w, hw, cover⟩ := least_stocks (fun x => ∃ n, U (cons n x))
      fun x e ⟨n, h⟩ => ⟨n, up' n x e h⟩
    have bound : ∀ w : List (Stock d), (∀ b, b ∈ w → ∃ n, U (cons n b)) →
        ∃ N, ∀ b, b ∈ w → U (cons N b) := by
      intro w
      induction w with
      | nil => exact fun _ => ⟨0, fun _ m => nomatch m⟩
      | cons a w ih =>
        intro h
        obtain ⟨n, hn⟩ := h a (List.mem_cons_self _ _)
        obtain ⟨N, hN⟩ := ih fun b m => h b (List.mem_cons_of_mem _ m)
        refine ⟨n + N, fun b m => ?_⟩
        rcases List.mem_cons.1 m with e | m
        · rw [e]; exact more _ _ _ (by omega) hn
        · exact more _ _ _ (by omega) (hN b m)
    obtain ⟨N, hN⟩ := bound w hw
    have rows : ∀ n, ∃ l : List (Stock d), (∀ b, b ∈ l → U (cons n b)) ∧
        ∀ x, U (cons n x) → ∃ b, b ∈ l ∧ ∃ e, x = add b e :=
      fun n => least_stocks (fun x => U (cons n x)) (up' n)
    refine ⟨(List.range (N + 1)).bind fun n => (rows n).choose.map (cons n), ?_, ?_⟩
    · intro b m
      obtain ⟨n, _, m⟩ := List.mem_bind.1 m
      obtain ⟨x, m, e⟩ := List.mem_map.1 m
      rw [← e]
      exact (rows n).choose_spec.1 x m
    · intro x hx
      obtain ⟨n, y, rfl⟩ := shape x
      by_cases small : n ≤ N
      · obtain ⟨b, m, e, r⟩ := (rows n).choose_spec.2 y hx
        refine ⟨cons n b, List.mem_bind.2 ⟨n, List.mem_range.2 (by omega),
          List.mem_map.2 ⟨b, m, rfl⟩⟩, cons 0 e, ?_⟩
        rw [join, r]
        rfl
      · obtain ⟨b, m, e, r⟩ := cover y ⟨n, hx⟩
        have hy : U (cons N y) := r ▸ up' N b e (hN b m)
        obtain ⟨b, m, e, r⟩ := (rows N).choose_spec.2 y hy
        refine ⟨cons N b, List.mem_bind.2 ⟨N, List.mem_range.2 (by omega),
          List.mem_map.2 ⟨b, m, rfl⟩⟩, cons (n - N) e, ?_⟩
        have h : N + (n - N) = n := by omega
        rw [join, h, r]

/-- **Exactly the finite decks of cards.** Let the inside of a box have finitely many positions and
let it have `d` bins for equal pieces. Its moves can be written on finitely many cards exactly when
spare pieces get in nobody's way and one move changes every bin by a bounded number of pieces. -/
theorem cards_exactly [Listed Q] (law : Q × Stock d → Q × Stock d → Prop) :
    (∃ deck : List (Card Q d), ∀ s t, law s t ↔ ∃ c, c ∈ deck ∧ c.Plays s t) ↔
      Careless law ∧ ∃ b, Gradual b law := by
  constructor
  · intro ⟨deck, h⟩
    constructor
    · intro q r x y e l
      obtain ⟨c, m, a, b, f, hx, hy⟩ := (h _ _).1 l
      refine (h _ _).2 ⟨c, m, a, b, add f e, ?_, ?_⟩
      · show add x e = _
        rw [show x = add c.take f from hx]
        funext i; exact Nat.add_assoc _ _ _
      · show add y e = _
        rw [show y = add c.give f from hy]
        funext i; exact Nat.add_assoc _ _ _
    · have top : ∀ {d : Nat} (x : Stock d), ∃ b, ∀ i, x i ≤ b := by
        intro d x
        induction d with
        | zero => exact ⟨0, fun i => i.elim0⟩
        | succ d ih =>
          obtain ⟨b, hb⟩ := ih fun i => x i.succ
          refine ⟨x 0 + b, fun i => ?_⟩
          refine Fin.cases (by omega) (fun i => ?_) i
          have := hb i
          omega
      have bound : ∀ deck : List (Card Q d), ∃ b, ∀ c, c ∈ deck → ∀ i,
          c.take i ≤ b ∧ c.give i ≤ b := by
        intro deck
        induction deck with
        | nil => exact ⟨0, fun _ m => nomatch m⟩
        | cons a deck ih =>
          obtain ⟨b, hb⟩ := ih
          obtain ⟨u, hu⟩ := top a.take
          obtain ⟨v, hv⟩ := top a.give
          refine ⟨u + v + b, fun c m i => ?_⟩
          rcases List.mem_cons.1 m with e | m
          · have := hu i
            have := hv i
            rw [e]; omega
          · have := hb c m i
            omega
      obtain ⟨b, hb⟩ := bound deck
      refine ⟨b, fun s t l i => ?_⟩
      obtain ⟨c, m, _, _, f, hx, hy⟩ := (h _ _).1 l
      have := hb c m i
      rw [hx, hy]
      show c.take i + f i ≤ c.give i + f i + b ∧ c.give i + f i ≤ c.take i + f i + b
      omega
  · intro ⟨free, b, gradual⟩
    -- for each way to change the bins by at most `b`, the least stocks that are enough
    have part : ∀ k : Q × Q × Stock d × Stock d, ∃ deck : List (Card Q d),
        (∀ c, c ∈ deck → ∀ s t, c.Plays s t → law s t) ∧
        ∀ e, law (k.1, add k.2.2.1 e) (k.2.1, add k.2.2.2 e) →
          ∃ c, c ∈ deck ∧ c.Plays (k.1, add k.2.2.1 e) (k.2.1, add k.2.2.2 e) := by
      intro ⟨q, r, u, v⟩
      obtain ⟨l, good, cover⟩ := least_stocks (fun e => law (q, add u e) (r, add v e)) (by
        intro x e h
        have h := free _ _ _ _ e h
        have a : ∀ u, add (add u x) e = add u (add x e) :=
          fun u => funext fun i => Nat.add_assoc _ _ _
        rwa [a, a] at h)
      refine ⟨l.map fun e => ⟨q, add u e, add v e, r⟩, ?_, ?_⟩
      · intro c m ⟨s, x⟩ ⟨t, y⟩ ⟨a, b, f, hx, hy⟩
        obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
        cases a; cases b; cases hx; cases hy
        exact free _ _ _ _ f (good e m')
      · intro e h
        obtain ⟨e', m, f, rfl⟩ := cover e h
        refine ⟨_, List.mem_map.2 ⟨e', m, rfl⟩, rfl, rfl, f, ?_, ?_⟩
        · exact funext fun i => (Nat.add_assoc _ _ _).symm
        · exact funext fun i => (Nat.add_assoc _ _ _).symm
    let low := funs (List.range (b + 1)) d
    let keys : List (Q × Q × Stock d × Stock d) :=
      Listed.all.bind fun q => Listed.all.bind fun r =>
        low.bind fun u => low.map fun v => (q, r, u, v)
    have key : ∀ q r u v, u ∈ low → v ∈ low → (q, r, u, v) ∈ keys := fun q r u v hu hv =>
      List.mem_bind.2 ⟨q, Listed.complete q, List.mem_bind.2 ⟨r, Listed.complete r,
        List.mem_bind.2 ⟨u, hu, List.mem_map.2 ⟨v, hv, rfl⟩⟩⟩⟩
    refine ⟨keys.bind fun k => (part k).choose, fun s t => ⟨?_, ?_⟩⟩
    · obtain ⟨q, x⟩ := s
      obtain ⟨r, y⟩ := t
      intro h
      let e : Stock d := fun i => min (x i) (y i)
      let u : Stock d := fun i => x i - y i
      let v : Stock d := fun i => y i - x i
      have hx : x = add u e := funext fun i => by
        show x i = (x i - y i) + min (x i) (y i)
        omega
      have hy : y = add v e := funext fun i => by
        show y i = (y i - x i) + min (x i) (y i)
        omega
      have near := gradual _ _ h
      have hu : u ∈ low := mem_funs fun i => List.mem_range.2 (by
        have : x i ≤ y i + b ∧ y i ≤ x i + b := near i
        show x i - y i < b + 1
        omega)
      have hv : v ∈ low := mem_funs fun i => List.mem_range.2 (by
        have : x i ≤ y i + b ∧ y i ≤ x i + b := near i
        show y i - x i < b + 1
        omega)
      rw [hx, hy] at h ⊢
      obtain ⟨c, m, p⟩ := (part (q, r, u, v)).choose_spec.2 e h
      exact ⟨c, List.mem_bind.2 ⟨_, key q r u v hu hv, m⟩, p⟩
    · intro ⟨c, m, p⟩
      obtain ⟨k, _, m⟩ := List.mem_bind.1 m
      exact (part k).choose_spec.1 c m s t p

/-- The same for boxes of solids, where every move can be reversed. Then with every card the deck
has the card for the way back. -/
theorem fair_cards_exactly [Listed Q] (law : Q × Stock d → Q × Stock d → Prop) :
    (∃ deck : List (Card Q d), (∀ c, c ∈ deck → c.back ∈ deck) ∧
      ∀ s t, law s t ↔ ∃ c, c ∈ deck ∧ c.Plays s t) ↔
      (∀ s t, law s t → law t s) ∧ Careless law ∧ ∃ b, Gradual b law := by
  constructor
  · intro ⟨deck, sym, h⟩
    refine ⟨fun s t l => ?_, (cards_exactly law).1 ⟨deck, h⟩⟩
    obtain ⟨c, m, p⟩ := (h s t).1 l
    exact (h t s).2 ⟨_, sym c m, c.back_plays p⟩
  · intro ⟨sym, more⟩
    obtain ⟨deck, h⟩ := (cards_exactly law).2 more
    refine ⟨deck ++ deck.map Card.back, ?_, ?_⟩
    · intro c m
      rcases List.mem_append.1 m with m | m
      · exact List.mem_append_right _ (List.mem_map.2 ⟨c, m, rfl⟩)
      · obtain ⟨c', m', rfl⟩ := List.mem_map.1 m
        exact List.mem_append_left _ m'
    · intro s t
      constructor
      · intro l
        obtain ⟨c, m, p⟩ := (h s t).1 l
        exact ⟨c, List.mem_append_left _ m, p⟩
      · intro ⟨c, m, p⟩
        rcases List.mem_append.1 m with m | m
        · exact (h s t).2 ⟨c, m, p⟩
        · obtain ⟨c', m', rfl⟩ := List.mem_map.1 m
          exact sym _ _ ((h t s).2 ⟨c', m', c'.back.back_plays p⟩)

/-! ### What bins add -/

/-- A box with bins. Each bin holds at most the numbers that `room` allows. The player sees the
inside. -/
def bins (deck : List (Card Q d)) (room : Nat → Prop) (look : Q → P) : Mech P where
  State := {s : Q × Stock d // ∀ i, room (s.2 i)}
  step s t := ∃ c, c ∈ deck ∧ c.Plays s.1 t.1
  look s := look s.1.1

/-- The color wheel. It has three colors and one bin. Each piece that goes into the bin turns the
wheel one color on, and each piece that is taken out turns it one color back. -/
def wheelDeck : List (Card (Fin 3) 1) :=
  [⟨0, fun _ => 0, fun _ => 1, 1⟩, ⟨1, fun _ => 0, fun _ => 1, 2⟩, ⟨2, fun _ => 0, fun _ => 1, 0⟩,
   ⟨1, fun _ => 1, fun _ => 0, 0⟩, ⟨2, fun _ => 1, fun _ => 0, 1⟩, ⟨0, fun _ => 1, fun _ => 0, 2⟩]

def wheel (room : Nat → Prop) : Mech (Fin 3) := bins wheelDeck room id

theorem wheel_step {room : Nat → Prop} {s t : (wheel room).State} (h : (wheel room).step s t) :
    (t.1.1 = s.1.1 + 1 ∧ t.1.2 0 = s.1.2 0 + 1) ∨ (t.1.1 = s.1.1 + 2 ∧ s.1.2 0 = t.1.2 0 + 1) := by
  obtain ⟨c, m, a, b, e, x, y⟩ := h
  have x := congrFun x 0
  have y := congrFun y 0
  simp only [add] at x y
  simp only [wheelDeck, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m | m | m <;> subst m <;> rw [a, b] <;> simp only at x y
  · exact .inl ⟨rfl, by omega⟩
  · exact .inl ⟨rfl, by omega⟩
  · exact .inl ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega⟩

theorem wheel_take {room : Nat → Prop} (down : ∀ n, room (n + 1) → room n)
    (s : (wheel room).State) (n : Nat) (e : s.1.2 0 = n + 1) :
    ∃ t : (wheel room).State, (wheel room).step s t ∧ t.1.1 = s.1.1 + 2 ∧ t.1.2 0 = n := by
  refine ⟨⟨(s.1.1 + 2, fun _ => n), fun _ => down n (e ▸ s.2 0)⟩, ?_, rfl, rfl⟩
  refine ⟨⟨s.1.1, fun _ => 1, fun _ => 0, s.1.1 + 2⟩, ?_, rfl, rfl, fun _ => n, ?_, ?_⟩
  · generalize s.1.1 = q
    revert q
    intro q
    match q with
    | 0 => simp [wheelDeck]
    | 1 => simp [wheelDeck]
    | 2 => simp [wheelDeck]
  · funext i
    have : i = 0 := by omega
    rw [this, e]
    exact Nat.add_comm _ _
  · funext i
    exact (Nat.zero_add _).symm

theorem turned : ∀ q : Fin 3, q + 1 ≠ q ∧ q + 2 ≠ q ∧ q + 1 ≠ q + 2 := by decide

/-- A play with one change is a single step, as every step turns the wheel. -/
theorem wheel_one {room : Nat → Prop} {s t : (wheel room).State} {k : Nat}
    (h : (wheel room).Play s k t) : (k = 0 → t = s) ∧ (k = 1 → (wheel room).step s t) := by
  have ne : ∀ {s t : (wheel room).State}, (wheel room).step s t →
      (wheel room).look t ≠ (wheel room).look s := by
    intro s t h e
    have e : t.1.1 = s.1.1 := e
    rcases wheel_step h with ⟨a, _⟩ | ⟨a, _⟩
    · exact (turned s.1.1).1 (a.symm.trans e)
    · exact (turned s.1.1).2.1 (a.symm.trans e)
  induction h with
  | stay => exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | still _ m e => exact absurd e (ne m)
  | turn _ m _ ih =>
    refine ⟨fun h => (nomatch h), fun h => ?_⟩
    rw [ih.1 (Nat.succ.inj h)] at m
    exact m

theorem wheel_count {room : Nat → Prop} (down : ∀ n, room (n + 1) → room n)
    {rel : (wheel room).State → (wheel room).State → Prop}
    (h : Match (wheel room) (wheel room) rel) :
    ∀ n (s t : (wheel room).State), rel s t → s.1.2 0 = n → t.1.2 0 ≤ n := by
  intro n
  induction n with
  | zero =>
    intro s t r e
    cases e' : t.1.2 0 with
    | zero => exact Nat.le_refl _
    | succ m =>
      exfalso
      obtain ⟨u, p, a, _⟩ := wheel_take down t m e'
      obtain ⟨k, p, o⟩ := Mech.Play.one p
      have one : k = 1 := o.elim (fun o => absurd (a.symm.trans o.2) (turned _).2.1) And.left
      obtain ⟨v, q, r'⟩ := h.back r p
      have see : t.1.1 = s.1.1 := h.look r
      have see' : u.1.1 = v.1.1 := h.look r'
      rcases wheel_step ((wheel_one q).2 one) with ⟨b, _⟩ | ⟨_, b⟩
      · rw [← see', a, see] at b
        exact (turned _).2.2 b.symm
      · omega
  | succ n ih =>
    intro s t r e
    cases e' : t.1.2 0 with
    | zero => exact Nat.zero_le _
    | succ m =>
      obtain ⟨u, p, a, c⟩ := wheel_take down t m e'
      obtain ⟨k, p, o⟩ := Mech.Play.one p
      have one : k = 1 := o.elim (fun o => absurd (a.symm.trans o.2) (turned _).2.1) And.left
      obtain ⟨v, q, r'⟩ := h.back r p
      have see : t.1.1 = s.1.1 := h.look r
      have see' : u.1.1 = v.1.1 := h.look r'
      rcases wheel_step ((wheel_one q).2 one) with ⟨b, _⟩ | ⟨_, b⟩
      · rw [← see', a, see] at b
        exact absurd b.symm (turned _).2.2
      · have := ih v u r' (by omega)
        omega

/-- Different arrangements of the color wheel can always be told apart by playing on. -/
theorem wheel_twins {room : Nat → Prop} (down : ∀ n, room (n + 1) → room n)
    {s t : (wheel room).State} (h : Twins (wheel room) s t) :
    s.1.1 = t.1.1 ∧ s.1.2 0 = t.1.2 0 := by
  obtain ⟨rel, h, r⟩ := h
  have a := wheel_count down h _ s t r rfl
  have b := wheel_count down h.symm _ t s r rfl
  exact ⟨(h.look r).symm, by omega⟩

theorem back_step {s t : Q × Stock d} {deck : List (Card Q d)}
    (sym : ∀ c, c ∈ deck → c.back ∈ deck) (h : ∃ c, c ∈ deck ∧ c.Plays s t) :
    ∃ c, c ∈ deck ∧ c.Plays t s :=
  let ⟨c, m, p⟩ := h
  ⟨_, sym c m, c.back_plays p⟩

/-- **One bin without a limit is more than any finite mechanism,** and no latch is needed. Every
step of the color wheel can be reversed, and only three colors are seen. -/
theorem bin_not_small : (wheel fun _ => True).Fair ∧ ¬ (wheel fun _ => True).Small := by
  refine ⟨fun a b h => back_step ?_ h, fun small => ?_⟩
  · intro c m
    simp only [wheelDeck, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with m | m | m | m | m | m <;> subst m <;> simp [Card.back]
  · obtain ⟨i, j, lt, h⟩ := small.twins fun n => ⟨(0, fun _ => n), fun _ => trivial⟩
    have := (wheel_twins (fun _ h => h) h).2
    exact absurd this (Nat.ne_of_lt lt)

/-- Arrangements that can be told apart stay apart in every mechanism that plays alike. -/
theorem needs {M F : Mech P} (fin : Listed F.State) (alike : Alike M F) (f : Nat → M.State)
    (k : Nat) (apart : ∀ i j, i < j → j < k → ¬ Twins M (f i) (f j)) : k ≤ size F.State := by
  obtain ⟨rel, h, l, _⟩ := alike
  refine Nat.le_of_not_lt fun lt => ?_
  obtain ⟨i, j, ij, le, e⟩ := two_share fin.all (fun i => (l (f i)).choose)
    fun _ _ => fin.complete _
  refine apart i j ij (Nat.lt_of_le_of_lt le lt) ⟨_, h.trans h.symm, (l (f i)).choose,
    (l (f i)).choose_spec, ?_⟩
  have e : (l (f i)).choose = (l (f j)).choose := e
  rw [e]
  exact (l (f j)).choose_spec

/-- **Bins with a limit.** If every one of the `d` bins holds at most `c` pieces, the box has
`(c + 1) ^ d` arrangements for each place of the inside. So it is finite. -/
theorem bounded_bins [Listed Q] (deck : List (Card Q d)) (c : Nat) (look : Q → P) :
    ∃ l : Listed (bins deck (· ≤ c) look).State, @size _ l = size Q * (c + 1) ^ d := by
  let fit : {x // x ∈ funs (List.range (c + 1)) d} → Q → (bins deck (· ≤ c) look).State :=
    fun x q => ⟨(q, x.1), fun i => Nat.le_of_lt_succ (List.mem_range.1 (of_mem_funs x.2 i))⟩
  refine ⟨⟨Listed.all.bind fun q => (funs (List.range (c + 1)) d).attach.map fun x => fit x q, ?_⟩,
    ?_⟩
  · intro ⟨⟨q, x⟩, h⟩
    have m : x ∈ funs (List.range (c + 1)) d :=
      mem_funs fun i => List.mem_range.2 (Nat.lt_succ_of_le (h i))
    exact List.mem_bind.2 ⟨q, Listed.complete q, List.mem_map.2 ⟨⟨x, m⟩, List.mem_attach _ _, rfl⟩⟩
  · show (List.bind _ _).length = _
    have : ∀ l : List Q, (l.bind fun q => (funs (List.range (c + 1)) d).attach.map fun x =>
        fit x q).length = l.length * (c + 1) ^ d := by
      intro l
      induction l with
      | nil => simp
      | cons q l ih =>
        rw [List.bind_cons, List.length_append, ih, List.length_map, List.length_attach,
          length_funs, List.length_range, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact this _

/-- **All of them can matter.** The color wheel whose bin holds at most `c` pieces has `3 (c + 1)`
arrangements, and every finite mechanism that plays like it has at least as many. -/
theorem bounded_needs (c : Nat) (F : Mech (Fin 3)) (fin : Listed F.State)
    (alike : Alike (wheel (· ≤ c)) F) : 3 * (c + 1) ≤ size F.State := by
  have low : ∀ i, min (i / 3) c ≤ c := fun i => Nat.min_le_right _ _
  refine needs fin alike (fun i => ⟨(⟨i % 3, Nat.mod_lt _ (by omega)⟩, fun _ => min (i / 3) c),
    fun _ => low i⟩) _ ?_
  intro i j ij jk h
  obtain ⟨a, b⟩ := wheel_twins (fun n (h : n + 1 ≤ c) => Nat.le_of_succ_le h) h
  have a : i % 3 = j % 3 := congrArg Fin.val a
  have b : min (i / 3) c = min (j / 3) c := b
  omega

/-- A box with the same cards whose counts may go below zero, as for a string wound around a post.
Then a card never lacks pieces. -/
def debt (deck : List (Card Q d)) (look : Q → P) : Mech P where
  State := Q × (Fin d → Int)
  step s t := ∃ c, c ∈ deck ∧ s.1 = c.start ∧ t.1 = c.finish ∧
    ∀ i, t.2 i = s.2 i - c.take i + c.give i
  look s := look s.1

/-- **A count matters only because it can run out.** With the same cards and counts that may go
below zero, the box plays like its inside alone. So it is finite. -/
theorem debt_small [fin : Listed Q] (deck : List (Card Q d)) (look : Q → P) :
    (debt deck look).Small := by
  let F : Mech P := ⟨Q, fun q r => ∃ c, c ∈ deck ∧ q = c.start ∧ r = c.finish, look⟩
  refine ⟨F, ⟨fin⟩, fun s q => s.1 = q, Match.of_steps ?_ ?_ ?_, fun s => ⟨_, rfl⟩,
    fun q => ⟨(q, fun _ => 0), rfl⟩⟩
  · intro s t r
    rw [← r]; rfl
  · intro s t s' r ⟨c, m, a, b, _⟩
    subst r
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := F) (a := s.1) (b := s'.1) ⟨c, m, a, b⟩
    exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
      fun e => o.elim (fun o => absurd o.2 e) And.left⟩
  · intro s t t' r ⟨c, m, a, b⟩
    subst r
    obtain ⟨k, p, o⟩ := Mech.Play.one (M := debt deck look) (a := s)
      (b := (t', fun i => s.2 i - c.take i + c.give i)) ⟨c, m, a, b, fun _ => rfl⟩
    exact ⟨k, _, p, rfl, fun e => o.elim And.left fun o => absurd e o.2,
      fun e => o.elim (fun o => absurd o.2 e) And.left⟩

end OutsideSupply

#print axioms OutsideSupply.price
#print axioms OutsideSupply.price_lifted
#print axioms OutsideSupply.coins_exact
#print axioms OutsideSupply.round_is
#print axioms OutsideSupply.swallowed_exactly
#print axioms OutsideSupply.cards_exactly
#print axioms OutsideSupply.fair_cards_exactly
#print axioms OutsideSupply.bin_not_small
#print axioms OutsideSupply.bounded_bins
#print axioms OutsideSupply.bounded_needs
#print axioms OutsideSupply.debt_small
#print axioms OutsideSupply.shelf_adds_nothing
#print axioms OutsideSupply.equal_parts
