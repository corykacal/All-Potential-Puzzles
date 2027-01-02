-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Least travel: monotone plays, and words

Two exact statements about travel, for plays recorded as finite lists of positions.

Part 1 is the first step of research/universal/exact_travel.md. A reading gives every
position a whole number. The travel of a play is the sum of all changes of the reading,
up and down. It is never less than the distance between the first and the last value,
and it equals that distance exactly when the reading never turns back
(`exact_minimum`). A play exceeds the minimum by at most 2d exactly when it goes back by
at most d in all (`near_minimum`), and then no later value is more than d behind an
earlier one (`drop_bound`). If all readings of a family rise and together tell all
positions apart, the sum of the readings is a clock: equal sums mean equal positions
(`clock`).

Part 2 is the price statement used by step E, see research/universal/loose_distance.md.
Commands act on seats as partial one-to-one maps. A word is a list of commands, each
done or undone. The device has a track for every possible command at every seat. It rises
from the seat to height H and falls to the next seat. Plays may wait, turn back anywhere,
jitter, and do all this as often as they like. There is slack: below height a all tracks
at a seat run together, and above height b a play may cut across the tip. A meter counts
travel between the heights a and b only. Then

* every play from p to q performs a word that leads from p to q, and its travel on every
  meter is at least the price of that word (`play_word`);
* every word is performed by a play of exactly that travel (`word_play`);
* so the least travel over all plays is the price of a letter times the length of the
  shortest word (`least_travel`, `least_length`), for every budget a play exists exactly
  when an affordable word exists (`budget`), also with a separate cap on every meter
  (`caps`).

The meter must not count near the tip: `raw_short` gives a play that is cheaper than the
full height when it does.

`ClassPrice.lean` already proves the same equality for walks that pay 1 for every unit step, and there
also class by class and with filled words. This file adds travel measured by a
reading, plays that cut corners where the meter does not count, and several meters at once.

This is a model on a graph with whole-number heights. It proves nothing about solids, and
it does not prove the theorems on loops and spheres of solution spaces in those notes.
-/

namespace ExactTravel

/-! ## Plays and travel -/

/-- The total change of the reading `h` along the play that starts at `x` and then visits `l`. -/
def travel {X : Type} (h : X → Int) : X → List X → Nat
  | _, [] => 0
  | x, y :: l => (h y - h x).natAbs + travel h y l

/-- The last position of a play. -/
def final {X : Type} : X → List X → X
  | x, [] => x
  | _, y :: l => final y l

/-- The part of the travel that lowers the reading. -/
def back {X : Type} (h : X → Int) : X → List X → Nat
  | _, [] => 0
  | x, y :: l => (h x - h y).toNat + back h y l

/-- The reading never falls: every later value is at least every earlier one. -/
def Rising {X : Type} (h : X → Int) (x : X) (l : List X) : Prop :=
  (x :: l).Pairwise fun u v => h u ≤ h v

/-! ## Part 1. The exact minimum -/

section Minimum
variable {X : Type} (h : X → Int)

theorem travel_back (x : X) (l : List X) :
    (travel h x l : Int) = h (final x l) - h x + 2 * back h x l := by
  induction l generalizing x with
  | nil => simp [travel, final, back]
  | cons y l ih =>
    have := ih y
    have := Int.toNat_eq_max (h x - h y)
    simp only [travel, final, back]
    omega

/-- No play travels less than the distance between its first and last value. -/
theorem travel_ge (x : X) (l : List X) : (h (final x l) - h x).natAbs ≤ travel h x l := by
  induction l generalizing x with
  | nil => simp [travel, final]
  | cons y l ih =>
    have := ih y
    simp only [travel, final]
    omega

theorem travel_neg (x : X) (l : List X) : travel (fun u => - h u) x l = travel h x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [travel, ih]
    omega

/-- Going back by at most `d` in all keeps every later value within `d` of every earlier one. -/
theorem drop_bound (d : Nat) (x : X) (l : List X) (small : back h x l ≤ d) :
    (x :: l).Pairwise fun u v => h u - d ≤ h v := by
  have first : ∀ (l : List X) (x : X), ∀ v ∈ l, h x - back h x l ≤ h v := by
    intro l
    induction l with
    | nil => intro x v hv; cases hv
    | cons y l ih =>
      intro x v hv
      have := Int.toNat_eq_max (h x - h y)
      simp only [back]
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have := ih y v hv
        omega
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    refine List.Pairwise.cons ?_ (ih y ?_)
    · intro v hv
      have := first (y :: l) x v hv
      omega
    · simp only [back] at small
      omega

theorem rising_iff (x : X) (l : List X) : Rising h x l ↔ back h x l = 0 := by
  constructor
  · intro up
    induction l generalizing x with
    | nil => rfl
    | cons y l ih =>
      have ⟨a, b⟩ := List.pairwise_cons.mp up
      have := a y (List.mem_cons_self ..)
      have := ih y b
      have := Int.toNat_eq_max (h x - h y)
      simp only [back]
      omega
  · intro zero
    have := drop_bound h 0 x l (by omega)
    exact this.imp (by intro u v; omega)

/-- **Near the minimum.** For a play that ends no lower than it starts, the travel exceeds the
minimum by at most `2d` exactly when the play goes back by at most `d` in all. -/
theorem near_minimum (d : Nat) (x : X) (l : List X) (up : h x ≤ h (final x l)) :
    travel h x l ≤ (h (final x l) - h x).natAbs + 2 * d ↔ back h x l ≤ d := by
  have := travel_back h x l
  omega

/-- **The exact minimum.** A play has the least travel that its two ends allow exactly when its
reading is monotone. -/
theorem exact_minimum (x : X) (l : List X) :
    travel h x l = (h (final x l) - h x).natAbs ↔
      Rising h x l ∨ Rising (fun u => - h u) x l := by
  rw [rising_iff, rising_iff]
  have a := travel_back h x l
  have b := travel_back (fun u => - h u) x l
  rw [travel_neg] at b
  omega

/-- The sum of a list of readings at a position. -/
def total {X : Type} : List (X → Int) → X → Int
  | [], _ => 0
  | h :: hs, u => h u + total hs u

/-- **The clock.** Suppose every reading of a list rises along a play and the list tells all
positions apart. If the sum of the readings is the same at two positions of the play, then they
are the same position. So the sum can replace time. -/
theorem clock (hs : List (X → Int)) (apart : ∀ u v, (∀ h ∈ hs, h u = h v) → u = v)
    (x : X) (l : List X) (up : ∀ h ∈ hs, Rising h x l) :
    (x :: l).Pairwise fun u v => total hs u = total hs v → u = v := by
  have all : (x :: l).Pairwise fun u v => ∀ h ∈ hs, h u ≤ h v := by
    clear apart
    induction hs with
    | nil => exact List.pairwise_of_forall (by intro u v h hh; cases hh)
    | cons h hs ih =>
      have rest := ih fun g hg => up g (List.mem_cons_of_mem _ hg)
      refine ((up h (List.mem_cons_self ..)).and rest).imp ?_
      rintro u v ⟨a, b⟩ g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact a
      · exact b g hg
  refine all.imp ?_
  intro u v le sum
  refine apart u v ?_
  clear apart up all
  have mono : ∀ hs : List (X → Int), (∀ h ∈ hs, h u ≤ h v) →
      total hs u ≤ total hs v := by
    intro hs
    induction hs with
    | nil => intro _; exact Int.le_refl _
    | cons h hs ih =>
      intro le
      have a := le h (List.mem_cons_self ..)
      have b := ih fun g hg => le g (List.mem_cons_of_mem _ hg)
      simp only [total]
      omega
  induction hs with
  | nil => intro h hh; cases hh
  | cons h hs ih =>
    have a := le h (List.mem_cons_self ..)
    have le' : ∀ g ∈ hs, g u ≤ g v := fun g hg => le g (List.mem_cons_of_mem _ hg)
    have b := mono hs le'
    simp only [total] at sum
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · omega
    · exact ih le' (by omega) g hg

end Minimum

/-! ## Part 2. Words -/

/-- Commands act on seats. A command may be impossible at a seat, and it can be undone. -/
structure Rules (S C : Type) where
  act : C → S → Option S
  inj : ∀ {c s s' t}, act c s = some t → act c s' = some t → s = s'

/-- A letter is a command together with `true` for doing it and `false` for undoing it. -/
abbrev Letter (C : Type) := C × Bool

variable {S C K : Type}

/-- The letter takes seat `s` to seat `t`. -/
def Rules.Go (R : Rules S C) : Letter C → S → S → Prop
  | (c, true), s, t => R.act c s = some t
  | (c, false), s, t => R.act c t = some s

/-- The word can be performed from seat `s` and then ends at seat `t`. -/
inductive Rules.Leads (R : Rules S C) : S → List (Letter C) → S → Prop
  | nil (s) : Leads R s [] s
  | cons {x s t u W} : R.Go x s t → Leads R t W u → Leads R s (x :: W) u

theorem Rules.Go.unique {R : Rules S C} {x : Letter C} {s t t'} (a : R.Go x s t) (b : R.Go x s t') :
    t = t' := by
  obtain ⟨c, _ | _⟩ := x
  · exact R.inj a b
  · exact Option.some.inj (a.symm.trans b)

/-- A word performed from a given seat has only one end. -/
theorem Rules.Leads.unique {R : Rules S C} {s t t' W} (a : R.Leads s W t) (b : R.Leads s W t') :
    t = t' := by
  induction a with
  | nil => cases b; rfl
  | cons g _ ih =>
    cases b with
    | cons g' b => exact ih (g.unique g' ▸ b)

theorem Rules.Leads.append {R : Rules S C} {s t u W V} (a : R.Leads s W t) (b : R.Leads t V u) :
    R.Leads s (W ++ V) u := by
  induction a with
  | nil => exact b
  | cons g _ ih => exact .cons g (ih b)

theorem Rules.Leads.snoc {R : Rules S C} {s t u W x} (a : R.Leads s W t) (g : R.Go x t u) :
    R.Leads s (W ++ [x]) u := a.append (.cons g (.nil _))

/-- Where a play can be: at a seat, or on the track of command `c` from seat `s`, after `i` units
of its length. -/
inductive Pos (S C : Type)
  | seat (s : S)
  | on (s : S) (c : C) (i : Nat)

/-- Sizes of a device. Each track rises by `H` and falls by `H`. Below height `a` the tracks at a
seat are not separated, and above height `b` a play may cut across the tip. A single step along a
track is at most `grain` units long. -/
structure Size where
  H : Nat
  a : Nat
  b : Nat
  grain : Nat
  low : a ≤ b
  high : b ≤ H
  some : 0 < H
  fine : 0 < grain

/-- Meters. Meter `k` shows `show k c z` when the play is at height `z` on a track of command `c`.
It shows nothing below `a`, never falls as the height grows, and is constant above `b`. -/
structure Meters (Z : Size) (K C : Type) where
  val : K → C → Nat → Nat
  quiet : ∀ k c, val k c Z.a = 0
  mono : ∀ k c {y z}, y ≤ z → val k c y ≤ val k c z
  top : ∀ k c, val k c Z.H = val k c Z.b

/-- The position `x` is `i` units along the track of command `c` from seat `s` to seat `t`. The two
ends of the track are the seats themselves. -/
def At (Z : Size) (s : S) (c : C) (t : S) (i : Nat) (x : Pos S C) : Prop :=
  (i = 0 ∧ x = .seat s) ∨ (i = 2 * Z.H ∧ x = .seat t) ∨ (0 < i ∧ i < 2 * Z.H ∧ x = .on s c i)

/-- The height after `i` units of a track. -/
def Size.height (Z : Size) (i : Nat) : Nat := min i (2 * Z.H - i)

/-- The position `x` is at the seat `v` or below height `a` on a track that starts or ends there. -/
inductive Foot (R : Rules S C) (Z : Size) (v : S) : Pos S C → Prop
  | seat : Foot R Z v (.seat v)
  | start {c t i x} : R.act c v = some t → At Z v c t i x → i ≤ Z.a → Foot R Z v x
  | stop {s c i x} : R.act c s = some v → At Z s c v i x → i ≤ 2 * Z.H → 2 * Z.H ≤ i + Z.a →
      Foot R Z v x

/-- One recorded step of a play. It may
* slide by at most `grain` units on one side of a track, in either direction, or not at all;
* cut across the tip of a track above height `b`;
* move in any way below height `a` at one seat, in particular from one track to another. -/
inductive Step (R : Rules S C) (Z : Size) : Pos S C → Pos S C → Prop
  | slide {s c t i j x y} : R.act c s = some t → At Z s c t i x → At Z s c t j y →
      (i ≤ Z.H ∧ j ≤ Z.H) ∨ (Z.H ≤ i ∧ Z.H ≤ j) → i ≤ j + Z.grain → j ≤ i + Z.grain → Step R Z x y
  | tip {s c t i j x y} : R.act c s = some t → At Z s c t i x → At Z s c t j y →
      Z.b ≤ Z.height i → Z.b ≤ Z.height j → Step R Z x y
  | foot {v x y} : Foot R Z v x → Foot R Z v y → Step R Z x y

/-- A play from `x` to `z` is a list of positions in which each one is a step from the one before. -/
inductive Play (R : Rules S C) (Z : Size) : Pos S C → List (Pos S C) → Pos S C → Prop
  | stop (x) : Play R Z x [] x
  | move {x y z l} : Step R Z x y → Play R Z y l z → Play R Z x (y :: l) z

/-- What meter `k` shows at a position. -/
def Meters.read {Z : Size} (M : Meters Z K C) (k : K) : Pos S C → Int
  | .seat _ => 0
  | .on _ c i => M.val k c (Z.height i)

/-- The price of a word on meter `k`: twice the full reading of its command for each letter. -/
def Meters.price {Z : Size} (M : Meters Z K C) (k : K) : List (Letter C) → Nat
  | [] => 0
  | x :: W => 2 * M.val k x.1 Z.H + M.price k W

section Proofs
variable {R : Rules S C} {Z : Size} {M : Meters Z K C}

theorem Meters.price_append (k : K) (W V : List (Letter C)) :
    M.price k (W ++ V) = M.price k W + M.price k V := by
  induction W with
  | nil => simp [Meters.price]
  | cons x W ih =>
    show 2 * _ + M.price k (W ++ V) = _
    rw [ih, Meters.price]; omega

theorem Meters.price_snoc (k : K) (W : List (Letter C)) (x : Letter C) :
    M.price k (W ++ [x]) = M.price k W + 2 * M.val k x.1 Z.H := by
  simp [M.price_append, Meters.price]

theorem Meters.zero (M : Meters Z K C) (k : K) (c : C) {z : Nat} (h : z ≤ Z.a) : M.val k c z = 0 :=
  Nat.le_zero.mp (M.quiet k c ▸ M.mono k c h)

theorem Meters.full (M : Meters Z K C) (k : K) (c : C) {z : Nat} (h : Z.b ≤ z) (h' : z ≤ Z.H) :
    M.val k c z = M.val k c Z.H :=
  Nat.le_antisymm (M.mono k c h') (M.top k c ▸ M.mono k c h)

theorem read_at {k : K} {s : S} {c t i x} (h : At Z s c t i x) :
    M.read k x = M.val k c (Z.height i) := by
  have z := M.zero k c (Nat.zero_le Z.a)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
  · simp [Meters.read, Size.height, z]
  · simp [Meters.read, Size.height, z]
  · rfl

/-- Travel needed to reach the point `i` of a track from its start, along the track. -/
def Meters.far (M : Meters Z K C) (k : K) (c : C) (i : Nat) : Nat :=
  if i ≤ Z.H then M.val k c i else 2 * M.val k c Z.H - M.val k c (2 * Z.H - i)

theorem height_low {i : Nat} (h : i ≤ Z.H) : Z.height i = i := by
  simp only [Size.height]; omega

theorem height_high {i : Nat} (h : Z.H ≤ i) : Z.height i = 2 * Z.H - i := by
  simp only [Size.height]; omega

/-- What has been paid for when a play from seat `p` is at a point of a track: a word to one of its
two seats, and the way from that seat along the track. -/
def Paid (R : Rules S C) (M : Meters Z K C) (p : S) (T : K → Nat) (s : S) (c : C) (t : S) (i : Nat) :
    Prop :=
  (∃ W, R.Leads p W s ∧ ∀ k, M.price k W + M.far k c i ≤ T k) ∨
  (∃ W, R.Leads p W t ∧ ∀ k, M.price k W + (2 * M.val k c Z.H - M.far k c i) ≤ T k)

/-- The same for an arbitrary position. -/
inductive Inv (R : Rules S C) (M : Meters Z K C) (p : S) (T : K → Nat) : Pos S C → Prop
  | seat {W v} : R.Leads p W v → (∀ k, M.price k W ≤ T k) → Inv R M p T (.seat v)
  | on {s c t i} : R.act c s = some t → Paid R M p T s c t i → Inv R M p T (.on s c i)

theorem far_zero (k : K) (c : C) {i : Nat} (h : i ≤ Z.a) : M.far k c i = 0 := by
  have := Z.low; have := Z.high
  rw [Meters.far, if_pos (by omega), M.zero k c h]

theorem far_end (k : K) (c : C) {i : Nat} (h : 2 * Z.H ≤ i + Z.a) :
    M.far k c i = 2 * M.val k c Z.H := by
  have := Z.low; have := Z.high
  by_cases e : i ≤ Z.H
  · have : i = Z.H := by omega
    have z : M.val k c Z.H = 0 := M.zero k c (by omega)
    subst this
    rw [Meters.far, if_pos (by omega), z]
  · rw [Meters.far, if_neg e, M.zero k c (show 2 * Z.H - i ≤ Z.a by omega)]
    omega

theorem paid_start {p s c t i} {T : K → Nat} (e : R.act c s = some t) (low : i ≤ Z.a) :
    Paid R M p T s c t i ↔ ∃ W, R.Leads p W s ∧ ∀ k, M.price k W ≤ T k := by
  constructor
  · rintro (⟨W, a, b⟩ | ⟨W, a, b⟩)
    · exact ⟨W, a, fun k => by have := b k; omega⟩
    · refine ⟨W ++ [(c, false)], a.snoc e, fun k => ?_⟩
      have := b k
      rw [far_zero k c low] at this
      rw [M.price_snoc]
      simpa using this
  · rintro ⟨W, a, b⟩
    exact .inl ⟨W, a, fun k => by have := b k; rw [far_zero k c low]; omega⟩

theorem paid_stop {p s c t i} {T : K → Nat} (e : R.act c s = some t) (low : 2 * Z.H ≤ i + Z.a) :
    Paid R M p T s c t i ↔ ∃ W, R.Leads p W t ∧ ∀ k, M.price k W ≤ T k := by
  constructor
  · rintro (⟨W, a, b⟩ | ⟨W, a, b⟩)
    · refine ⟨W ++ [(c, true)], a.snoc e, fun k => ?_⟩
      have := b k
      rw [far_end k c low] at this
      rw [M.price_snoc]
      simpa using this
    · exact ⟨W, a, fun k => by have := b k; omega⟩
  · rintro ⟨W, a, b⟩
    exact .inr ⟨W, a, fun k => by have := b k; rw [far_end k c low]; omega⟩

theorem inv_seat {p v} {T : K → Nat} :
    Inv R M p T (.seat v) ↔ ∃ W, R.Leads p W v ∧ ∀ k, M.price k W ≤ T k :=
  ⟨fun h => by cases h with | seat a b => exact ⟨_, a, b⟩, fun ⟨_, a, b⟩ => .seat a b⟩

theorem inv_at {p s c t i x} {T : K → Nat} (e : R.act c s = some t) (h : At Z s c t i x) :
    Inv R M p T x ↔ Paid R M p T s c t i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
  · rw [inv_seat, paid_start e (Nat.zero_le _)]
  · rw [inv_seat, paid_stop e (Nat.le_add_right _ _)]
  · constructor
    · intro h
      cases h with
      | on e' h => exact Option.some.inj (e'.symm.trans e) ▸ h
    · exact .on e

theorem inv_foot {p v x} {T : K → Nat} (h : Foot R Z v x) :
    Inv R M p T x ↔ ∃ W, R.Leads p W v ∧ ∀ k, M.price k W ≤ T k := by
  cases h with
  | seat => exact inv_seat
  | start e h low => rw [inv_at e h, paid_start e low]
  | stop e h _ low => rw [inv_at e h, paid_stop e low]

theorem paid_step {p s c t i j} {T U : K → Nat}
    (near : ∀ k, M.far k c j ≤ M.far k c i + U k ∧ M.far k c i ≤ M.far k c j + U k)
    (h : Paid R M p T s c t i) : Paid R M p (fun k => T k + U k) s c t j := by
  rcases h with ⟨W, a, b⟩ | ⟨W, a, b⟩
  · exact .inl ⟨W, a, fun k => by have := b k; have := near k; simp only; omega⟩
  · exact .inr ⟨W, a, fun k => by have := b k; have := near k; simp only; omega⟩

/-- On one side of a track, or across its tip, the meter sees exactly the change of `far`. -/
theorem far_near (k : K) (c : C) {i j : Nat} (i2 : i ≤ 2 * Z.H) (j2 : j ≤ 2 * Z.H)
    (h : ((i ≤ Z.H ∧ j ≤ Z.H) ∨ (Z.H ≤ i ∧ Z.H ≤ j)) ∨ (Z.b ≤ Z.height i ∧ Z.b ≤ Z.height j)) :
    M.far k c j ≤ M.far k c i +
        ((M.val k c (Z.height j) : Int) - M.val k c (Z.height i)).natAbs ∧
    M.far k c i ≤ M.far k c j +
        ((M.val k c (Z.height j) : Int) - M.val k c (Z.height i)).natAbs := by
  have up : ∀ n, n ≤ Z.H → M.far k c n = M.val k c n := fun n h => by rw [Meters.far, if_pos h]
  have down : ∀ n, Z.H ≤ n →
      M.far k c n = 2 * M.val k c Z.H - M.val k c (2 * Z.H - n) := by
    intro n h
    by_cases e : n ≤ Z.H
    · have : n = Z.H := by omega
      subst this
      rw [up _ e, show 2 * Z.H - Z.H = Z.H by omega]
      omega
    · rw [Meters.far, if_neg e]
  have le : ∀ n, Z.H ≤ n → M.val k c (2 * Z.H - n) ≤ M.val k c Z.H :=
    fun n h => M.mono k c (by omega)
  rcases h with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
  · rw [up i a, up j b, height_low a, height_low b]
    omega
  · have := le i a; have := le j b
    rw [down i a, down j b, height_high a, height_high b]
    omega
  · have mid : ∀ n, n ≤ 2 * Z.H → Z.b ≤ Z.height n → M.far k c n = M.val k c Z.H := by
      intro n n2 h
      by_cases e : n ≤ Z.H
      · rw [height_low e] at h
        rw [up n e, M.full k c h e]
      · rw [height_high (by omega)] at h
        rw [down n (by omega), M.full k c h (by omega)]
        omega
    rw [mid i i2 a, mid j j2 b]
    omega

theorem At.le {s : S} {c : C} {t i x} (h : At Z s c t i x) : i ≤ 2 * Z.H := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega

theorem inv_step {p x y} {T : K → Nat} (h : Step R Z x y) (now : Inv R M p T x) :
    Inv R M p (fun k => T k + (M.read k y - M.read k x).natAbs) y := by
  cases h with
  | slide e hx hy side _ _ =>
    rw [inv_at e hy]
    rw [inv_at e hx] at now
    refine paid_step (fun k => ?_) now
    rw [read_at hx, read_at hy]
    exact far_near k _ hx.le hy.le (.inl side)
  | tip e hx hy bx by' =>
    rw [inv_at e hy]
    rw [inv_at e hx] at now
    refine paid_step (fun k => ?_) now
    rw [read_at hx, read_at hy]
    exact far_near k _ hx.le hy.le (.inr ⟨bx, by'⟩)
  | foot hx hy =>
    obtain ⟨W, a, b⟩ := (inv_foot hx).mp now
    exact (inv_foot hy).mpr ⟨W, a, fun k => Nat.le_trans (b k) (Nat.le_add_right _ _)⟩

theorem inv_play {p x l z} {T : K → Nat} (h : Play R Z x l z) (now : Inv R M p T x) :
    Inv R M p (fun k => T k + travel (M.read k) x l) z := by
  induction h generalizing T with
  | stop x => simpa [travel] using now
  | move s _ ih =>
    have := ih (inv_step s now)
    simpa only [travel, Nat.add_assoc] using this

/-- **Every play performs a word it has paid for.** One word serves all meters at once. -/
theorem play_word (M : Meters Z K C) {p q l} (h : Play R Z (.seat p) l (.seat q)) :
    ∃ W, R.Leads p W q ∧ ∀ k, M.price k W ≤ travel (M.read k) (.seat p) l := by
  have start : Inv R M p (fun _ => 0) (.seat p) := .seat (.nil p) fun _ => Nat.le_refl 0
  simpa [inv_seat] using inv_play h start

/-! ### Playing a word -/

theorem Play.append {x y z l m} (a : Play R Z x l y) (b : Play R Z y m z) :
    Play R Z x (l ++ m) z := by
  induction a with
  | stop => exact b
  | move s _ ih => exact .move s (ih b)

theorem travel_append {X : Type} (h : X → Int) (x : X) (l m : List X) :
    travel h x (l ++ m) = travel h x l + travel h (final x l) m := by
  induction l generalizing x with
  | nil => simp [travel, final]
  | cons y l ih =>
    show _ + travel h y (l ++ m) = _
    rw [ih, travel, final]; omega

theorem Play.final {x l z} (a : Play R Z x l z) : final x l = z := by
  induction a with
  | stop => rfl
  | move _ _ ih => exact ih

theorem Step.symm {x y} (h : Step R Z x y) : Step R Z y x := by
  cases h with
  | slide e a b side u v => exact .slide e b a (side.imp And.symm And.symm) v u
  | tip e a b u v => exact .tip e b a v u
  | foot a b => exact .foot b a

/-- A play from `x` to `z` whose travel on meter `k` is exactly `T k`, for all meters. -/
def Exact (R : Rules S C) (M : Meters Z K C) (x z : Pos S C) (T : K → Nat) : Prop :=
  ∃ l, Play R Z x l z ∧ ∀ k, travel (M.read k) x l = T k

theorem Exact.trans {x y z} {T U : K → Nat} (a : Exact R M x y T) (b : Exact R M y z U) :
    Exact R M x z fun k => T k + U k := by
  obtain ⟨l, p, s⟩ := a
  obtain ⟨m, q, t⟩ := b
  exact ⟨l ++ m, p.append q, fun k => by rw [travel_append, p.final, s, t]⟩

theorem Exact.symm {x z} {T : K → Nat} (a : Exact R M x z T) : Exact R M z x T := by
  obtain ⟨l, p, s⟩ := a
  have flip : ∃ m, Play R Z z m x ∧ ∀ k, travel (M.read k) z m = travel (M.read k) x l := by
    clear s
    induction p with
    | stop => exact ⟨[], .stop _, fun _ => rfl⟩
    | @move x y z l st _ ih =>
      obtain ⟨m, q, t⟩ := ih
      refine ⟨m ++ [x], q.append (.move st.symm (.stop _)), fun k => ?_⟩
      rw [travel_append, q.final, t]
      simp only [travel]
      omega
  obtain ⟨m, q, t⟩ := flip
  exact ⟨m, q, fun k => (t k).trans (s k)⟩

/-- The point `i` units along a track. -/
def point (Z : Size) (s : S) (c : C) (t : S) (i : Nat) : Pos S C :=
  if i = 0 then .seat s else if i = 2 * Z.H then .seat t else .on s c i

theorem point_at (s : S) (c : C) (t : S) {i : Nat} (h : i ≤ 2 * Z.H) :
    At Z s c t i (point Z s c t i) := by
  unfold point
  by_cases a : i = 0
  · exact .inl ⟨a, by rw [if_pos a]⟩
  · by_cases b : i = 2 * Z.H
    · exact .inr (.inl ⟨b, by rw [if_neg a, if_pos b]⟩)
    · exact .inr (.inr ⟨by omega, by omega, by rw [if_neg a, if_neg b]⟩)

/-- Climb one side of a track by single units. -/
theorem climb {s c t} (e : R.act c s = some t) (n : Nat) (h : n ≤ Z.H) :
    Exact R M (.seat s) (point Z s c t n) fun k => M.val k c n := by
  have := Z.fine
  induction n with
  | zero => exact ⟨[], .stop _, fun k => by simp [travel, M.zero k c (Nat.zero_le _)]⟩
  | succ n ih =>
    have a := point_at (Z := Z) s c t (i := n) (by omega)
    have b := point_at (Z := Z) s c t (i := n + 1) (by omega)
    have one : Exact R M (point Z s c t n) (point Z s c t (n + 1))
        fun k => M.val k c (n + 1) - M.val k c n := by
      refine ⟨[_], .move (.slide e a b (.inl ⟨by omega, h⟩) (by omega) (by omega)) (.stop _), ?_⟩
      intro k
      have := M.mono k c (show n ≤ n + 1 by omega)
      simp only [travel]
      rw [read_at a, read_at b, height_low (show n ≤ Z.H by omega), height_low h]
      omega
    obtain ⟨l, p, s⟩ := (ih (by omega)).trans one
    refine ⟨l, p, fun k => (s k).trans ?_⟩
    have := M.mono k c (show n ≤ n + 1 by omega)
    show M.val k c n + (M.val k c (n + 1) - M.val k c n) = M.val k c (n + 1)
    omega

/-- Descend the other side by single units, from height `n`. -/
theorem descend {s c t} (e : R.act c s = some t) (n : Nat) (h : n ≤ Z.H) :
    Exact R M (point Z s c t (2 * Z.H - n)) (.seat t) fun k => M.val k c n := by
  have := Z.fine; have := Z.some
  induction n with
  | zero =>
    have : point Z s c t (2 * Z.H - 0) = .seat t := by
      unfold point; rw [if_neg (by omega), if_pos (by omega)]
    rw [this]
    exact ⟨[], .stop _, fun k => by simp [travel, M.zero k c (Nat.zero_le _)]⟩
  | succ n ih =>
    have a := point_at (Z := Z) s c t (i := 2 * Z.H - (n + 1)) (by omega)
    have b := point_at (Z := Z) s c t (i := 2 * Z.H - n) (by omega)
    have one : Exact R M (point Z s c t (2 * Z.H - (n + 1))) (point Z s c t (2 * Z.H - n))
        fun k => M.val k c (n + 1) - M.val k c n := by
      refine ⟨[_], .move (.slide e a b (.inr ⟨by omega, by omega⟩) (by omega) (by omega))
        (.stop _), ?_⟩
      intro k
      have := M.mono k c (show n ≤ n + 1 by omega)
      simp only [travel]
      rw [read_at a, read_at b, height_high (show Z.H ≤ 2 * Z.H - (n + 1) by omega),
        height_high (show Z.H ≤ 2 * Z.H - n by omega),
        show 2 * Z.H - (2 * Z.H - (n + 1)) = n + 1 by omega,
        show 2 * Z.H - (2 * Z.H - n) = n by omega]
      omega
    obtain ⟨l, p, s⟩ := one.trans (ih (by omega))
    refine ⟨l, p, fun k => (s k).trans ?_⟩
    have := M.mono k c (show n ≤ n + 1 by omega)
    show M.val k c (n + 1) - M.val k c n + M.val k c n = M.val k c (n + 1)
    omega

theorem letter_play {s t} (x : Letter C) (g : R.Go x s t) :
    Exact R M (.seat s) (.seat t) fun k => 2 * M.val k x.1 Z.H := by
  have track : ∀ {s c t}, R.act c s = some t →
      Exact R M (.seat s) (.seat t) fun k => 2 * M.val k c Z.H := by
    intro s c t e
    have down := descend (M := M) e Z.H (Nat.le_refl _)
    rw [show 2 * Z.H - Z.H = Z.H by omega] at down
    obtain ⟨l, p, s⟩ := (climb (M := M) e Z.H (Nat.le_refl _)).trans down
    refine ⟨l, p, fun k => (s k).trans ?_⟩
    show M.val k c Z.H + M.val k c Z.H = 2 * M.val k c Z.H
    omega
  obtain ⟨c, _ | _⟩ := x
  · exact (track g).symm
  · exact track g

/-- **Every word is performed by a play of exactly its price**, in steps of one unit. -/
theorem word_play (M : Meters Z K C) {p q W} (h : R.Leads p W q) :
    ∃ l, Play R Z (.seat p) l (.seat q) ∧ ∀ k, travel (M.read k) (.seat p) l = M.price k W := by
  have : Exact R M (.seat p) (.seat q) fun k => M.price k W := by
    induction h with
    | nil => exact ⟨[], .stop _, fun _ => rfl⟩
    | cons g _ ih => exact (letter_play _ g).trans ih
  exact this

/-! ### Least travel -/

/-- `n` is the least number with the property `P`. -/
def Least (P : Nat → Prop) (n : Nat) : Prop := P n ∧ ∀ m, P m → n ≤ m

/-- `n` is the length of a word from `p` to `q`. -/
def WordLength (R : Rules S C) (p q : S) (n : Nat) : Prop := ∃ W, R.Leads p W q ∧ W.length = n

/-- `n` is the travel on meter `k` of a play from seat `p` to seat `q`. -/
def PlayTravel (R : Rules S C) (M : Meters Z K C) (k : K) (p q : S) (n : Nat) : Prop :=
  ∃ l, Play R Z (.seat p) l (.seat q) ∧ travel (M.read k) (.seat p) l = n

/-- **Separate caps.** Some play from `p` to `q` respects a cap on every meter exactly when some word
does. -/
theorem caps (M : Meters Z K C) (B : K → Nat) (p q : S) :
    (∃ l, Play R Z (.seat p) l (.seat q) ∧ ∀ k, travel (M.read k) (.seat p) l ≤ B k) ↔
      ∃ W, R.Leads p W q ∧ ∀ k, M.price k W ≤ B k := by
  constructor
  · rintro ⟨l, h, cap⟩
    obtain ⟨W, a, b⟩ := play_word M h
    exact ⟨W, a, fun k => Nat.le_trans (b k) (cap k)⟩
  · rintro ⟨W, h, cap⟩
    obtain ⟨l, a, b⟩ := word_play M h
    exact ⟨l, a, fun k => by rw [b]; exact cap k⟩

theorem price_length {k : K} {w : Nat} (same : ∀ c, M.val k c Z.H = w) (W : List (Letter C)) :
    M.price k W = 2 * w * W.length := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    rw [Meters.price, ih, same, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- **Every budget.** If meter `k` has the same full reading `w` for every command, a play from `p` to
`q` of travel at most `B` exists exactly when there is a word of length `n` with `2wn` at most `B`. -/
theorem budget {k : K} {w : Nat} (same : ∀ c, M.val k c Z.H = w) (B : Nat) (p q : S) :
    (∃ n, PlayTravel R M k p q n ∧ n ≤ B) ↔ ∃ n, WordLength R p q n ∧ 2 * w * n ≤ B := by
  constructor
  · rintro ⟨_, ⟨l, h, rfl⟩, cap⟩
    obtain ⟨W, a, b⟩ := play_word M h
    exact ⟨_, ⟨W, a, rfl⟩, by rw [← price_length same W]; exact Nat.le_trans (b k) cap⟩
  · rintro ⟨_, ⟨W, h, rfl⟩, cap⟩
    obtain ⟨l, a, b⟩ := word_play M h
    exact ⟨_, ⟨l, a, rfl⟩, by rw [b, price_length same W]; exact cap⟩

/-- **Least travel is shortest word length.** If the shortest word from `p` to `q` has `d` letters, the
least travel over all plays from `p` to `q` is `2wd`, and some play attains it. -/
theorem least_travel {k : K} {w : Nat} (same : ∀ c, M.val k c Z.H = w) {p q : S} {d : Nat}
    (h : Least (WordLength R p q) d) : Least (PlayTravel R M k p q) (2 * w * d) := by
  obtain ⟨⟨W, a, rfl⟩, least⟩ := h
  constructor
  · obtain ⟨l, b, c⟩ := word_play M a
    exact ⟨l, b, by rw [c, price_length same W]⟩
  · rintro _ ⟨l, b, rfl⟩
    obtain ⟨V, c, e⟩ := play_word M b
    refine Nat.le_trans ?_ (e k)
    rw [price_length same V]
    exact Nat.mul_le_mul_left _ (least _ ⟨V, c, rfl⟩)

theorem least_exists (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, Least P n := by
  obtain ⟨n, h⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases c : ∃ m, m < n ∧ P m
    · obtain ⟨m, a, b⟩ := c
      exact ih m a b
    · exact ⟨n, h, fun m b => Nat.le_of_not_lt fun a => c ⟨m, a, b⟩⟩

/-- **Reading the length off the meter.** If the meter counts at all, a least travel `T` over all plays
from `p` to `q` is `2wd` for the shortest word length `d`. -/
theorem least_length {k : K} {w : Nat} (same : ∀ c, M.val k c Z.H = w) {p q : S} {T : Nat}
    (h : Least (PlayTravel R M k p q) T) : ∃ d, Least (WordLength R p q) d ∧ T = 2 * w * d := by
  obtain ⟨⟨l, a, _⟩, _⟩ := id h
  obtain ⟨W, b, _⟩ := play_word M a
  obtain ⟨d, c⟩ := least_exists (WordLength R p q) ⟨_, W, b, rfl⟩
  have e := least_travel (M := M) same c
  exact ⟨d, c, Nat.le_antisymm (h.2 _ e.1) (e.2 _ h.1)⟩

/-- A play from `p` to `q` exists exactly when a word does. -/
theorem play_iff_word (p q : S) :
    (∃ l, Play R Z (.seat p) l (.seat q)) ↔ ∃ W, R.Leads p W q := by
  let M : Meters Z Unit C :=
    ⟨fun _ _ _ => 0, fun _ _ => rfl, fun _ _ {_ _} _ => Nat.le_refl _, fun _ _ => rfl⟩
  exact ⟨fun ⟨_, h⟩ => (play_word M h).imp fun _ h => h.1,
    fun ⟨_, h⟩ => (word_play M h).imp fun _ h => h.1⟩

end Proofs

/-! ## Meters with windows -/

/-- The reading of a slit that shows heights from `u` to `v`. -/
def clip (u v z : Nat) : Nat := min v (max u z) - u

/-- The total reading of several slits at height `z`. -/
def shown (z : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | w :: l => clip w.1 w.2 z + shown z l

/-- A plate with several slits for every meter and every command. All of them lie between the
heights `a` and `b`. -/
def slits (Z : Size) (K C : Type) (ws : K → C → List (Nat × Nat))
    (inside : ∀ k c, ∀ w ∈ ws k c, Z.a ≤ w.1 ∧ w.2 ≤ Z.b) : Meters Z K C where
  val k c z := shown z (ws k c)
  quiet k c := by
    have := inside k c
    show shown Z.a (ws k c) = 0
    generalize ws k c = l at this
    induction l with
    | nil => rfl
    | cons w l ih =>
      have a := this w (List.mem_cons_self ..)
      have b := ih fun v hv => this v (List.mem_cons_of_mem _ hv)
      simp only [shown, clip]; omega
  mono k c {y z} h := by
    show shown y (ws k c) ≤ shown z (ws k c)
    generalize ws k c = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons w l ih => simp only [shown, clip]; omega
  top k c := by
    have hi := Z.high
    have := inside k c
    show shown Z.H (ws k c) = shown Z.b (ws k c)
    generalize ws k c = l at this
    induction l with
    | nil => rfl
    | cons w l ih =>
      have a := this w (List.mem_cons_self ..)
      have b := ih fun v hv => this v (List.mem_cons_of_mem _ hv)
      simp only [shown, clip]; omega

/-! ## Why the tip must not be counted -/

/-- The height of a position above the seats. -/
def Pos.height (Z : Size) : Pos S C → Int
  | .seat _ => 0
  | .on _ _ i => Z.height i

/-- **Raw travel is too cheap.** Plays may cut across the tip above height `b`. If a meter adds up all
changes of height, some play performs a letter for `2b`. That is less than twice the full height `H`
whenever `b` is less than `H`. -/
theorem raw_short {R : Rules S C} (Z : Size) (x : Letter C) {s t : S} (g : R.Go x s t) :
    ∃ l, Play R Z (.seat s) l (.seat t) ∧ travel (Pos.height Z) (.seat s) l = 2 * Z.b := by
  -- In the same device without slack the height itself is a meter.
  let Y : Size := ⟨Z.H, 0, Z.H, Z.grain, Nat.zero_le _, Nat.le_refl _, Z.some, Z.fine⟩
  let M : Meters Y Unit C :=
    ⟨fun _ _ z => z, fun _ _ => rfl, fun _ _ {_ _} h => h, fun _ _ => rfl⟩
  have hi := Z.high
  have foot : ∀ {v} {y : Pos S C}, Foot R Y v y → Foot R Z v y := by
    intro v y h
    cases h with
    | seat => exact .seat
    | start e h low => exact .start e h (Nat.le_trans low (Nat.zero_le _))
    | stop e h le low => exact .stop e h le (Nat.le_trans low (Nat.add_le_add_left (Nat.zero_le _) _))
  have step : ∀ {y z : Pos S C}, Step R Y y z → Step R Z y z := by
    intro y z h
    cases h with
    | slide e a b side u v => exact .slide e a b side u v
    | tip e a b u v => exact .tip e a b (Nat.le_trans hi u) (Nat.le_trans hi v)
    | foot a b => exact .foot (foot a) (foot b)
  have play : ∀ {y z : Pos S C} {l}, Play R Y y l z → Play R Z y l z := by
    intro y z l h
    induction h with
    | stop => exact .stop _
    | move a _ ih => exact .move (step a) ih
  have same : M.read () = (Pos.height Z : Pos S C → Int) := by
    funext y
    cases y <;> rfl
  have track : ∀ {c s t}, R.act c s = some t →
      ∃ l, Play R Z (.seat s) l (.seat t) ∧ travel (Pos.height Z) (.seat s) l = 2 * Z.b := by
    intro c s t e
    obtain ⟨l, p, u⟩ := climb (M := M) e Z.b hi
    obtain ⟨m, q, v⟩ := descend (M := M) e Z.b hi
    have a := point_at (Z := Y) s c t (i := Z.b) (by show _ ≤ 2 * Z.H; omega)
    have b := point_at (Z := Y) s c t (i := 2 * Z.H - Z.b) (by show _ ≤ 2 * Z.H; omega)
    have cut : Step R Z (point Y s c t Z.b) (point Y s c t (2 * Z.H - Z.b)) :=
      .tip e a b (by simp only [Size.height]; omega) (by simp only [Size.height]; omega)
    refine ⟨l ++ _ :: m, (play p).append (.move cut (play q)), ?_⟩
    have u' := u ()
    have v' := v ()
    have a' := read_at (M := M) (k := ()) a
    have b' := read_at (M := M) (k := ()) b
    rw [same] at u' v' a' b'
    have ha : Y.height Z.b = Z.b := height_low hi
    have hb : Y.height (2 * Z.H - Z.b) = Z.b := by
      simp only [Size.height, Y]; omega
    rw [ha] at a'
    rw [hb] at b'
    rw [travel_append, p.final, travel, a', b', u']
    change travel (Pos.height Z) (point Y s c t (2 * Z.H - Z.b)) m = Z.b at v'
    rw [v']
    show Z.b + (((Z.b : Int) - Z.b).natAbs + Z.b) = _
    omega
  obtain ⟨c, _ | _⟩ := x
  · obtain ⟨l, p, u⟩ := track g
    -- Undoing a command is the same play backwards.
    have flip : ∀ {y z : Pos S C} {l}, Play R Z y l z →
        ∃ m, Play R Z z m y ∧ travel (Pos.height Z) z m = travel (Pos.height Z) y l := by
      intro y z l h
      induction h with
      | stop => exact ⟨[], .stop _, rfl⟩
      | @move x y z l st _ ih =>
        obtain ⟨m, q, t⟩ := ih
        refine ⟨m ++ [x], q.append (.move st.symm (.stop _)), ?_⟩
        rw [travel_append, q.final, t]
        simp only [travel]
        omega
    obtain ⟨m, q, v⟩ := flip p
    exact ⟨m, q, v.trans u⟩
  · exact track g

/-! ## An example -/

namespace Example

/-- Four seats 0, 1, 2, 3. Command `false` goes one seat up and is impossible at seat 3. Command `true`
exchanges the seats 0 and 2 and is impossible elsewhere. -/
def act : Bool → Fin 4 → Option (Fin 4)
  | false, 0 => some 1
  | false, 1 => some 2
  | false, 2 => some 3
  | true, 0 => some 2
  | true, 2 => some 0
  | _, _ => none

def rules : Rules (Fin 4) Bool where
  act := act
  inj := by
    intro c s s' t
    revert c s s' t
    decide

/-- Tracks of height 6, with slack below height 1 and above height 5, in steps of one unit. -/
def size : Size := ⟨6, 1, 5, 1, by decide, by decide, by decide, by decide⟩

/-- One meter with slits from 1 to 2 and from 3 to 5. Its full reading is 3. -/
def meter : Meters size Unit Bool :=
  slits size Unit Bool (fun _ _ => [(1, 2), (3, 5)]) (by
    intro _ _ w hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> decide)

theorem full (c : Bool) : meter.val () c size.H = 3 := rfl

/-- From seat 0 to seat 3 the shortest word has two letters: exchange, then one up. -/
theorem shortest : Least (WordLength rules 0 3) 2 := by
  constructor
  · exact ⟨[(true, true), (false, true)],
      .cons (t := 2) (show act true 0 = some 2 from rfl)
        (.cons (t := 3) (show act false 2 = some 3 from rfl) (.nil _)), rfl⟩
  · rintro _ ⟨W, h, rfl⟩
    match W, h with
    | [], h => cases h
    | [(c, b)], h =>
      cases h with
      | cons g h =>
        cases h
        have no : ∀ c, act c 0 ≠ some 3 ∧ act c 3 ≠ some 0 := by decide
        cases b
        · exact absurd g (no c).2
        · exact absurd g (no c).1
    | _ :: _ :: _, _ => simp only [List.length_cons]; omega

/-- So the least travel from seat 0 to seat 3 over all plays is 12. -/
theorem travel_twelve : Least (PlayTravel rules meter () 0 3) 12 :=
  least_travel full shortest

/-- The raw travel of one letter can be 10, although the track rises by 6 and falls by 6. -/
theorem raw_ten : ∃ l, Play rules size (.seat 0) l (.seat 1) ∧
    travel (Pos.height size) (.seat 0) l = 10 :=
  raw_short size (false, true) (show act false 0 = some 1 from rfl)

end Example

end ExactTravel

#print axioms ExactTravel.exact_minimum
#print axioms ExactTravel.near_minimum
#print axioms ExactTravel.drop_bound
#print axioms ExactTravel.clock
#print axioms ExactTravel.play_word
#print axioms ExactTravel.word_play
#print axioms ExactTravel.caps
#print axioms ExactTravel.budget
#print axioms ExactTravel.least_travel
#print axioms ExactTravel.least_length
#print axioms ExactTravel.play_iff_word
#print axioms ExactTravel.raw_short
#print axioms ExactTravel.Example.travel_twelve
#print axioms ExactTravel.Example.raw_ten
