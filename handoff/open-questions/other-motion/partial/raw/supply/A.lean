-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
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

end OutsideSupply

#print axioms OutsideSupply.price
#print axioms OutsideSupply.coins_exact
#print axioms OutsideSupply.round_is
#print axioms OutsideSupply.swallowed_exactly
