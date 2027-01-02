-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import UniversalBox

/-!
Unfinished. Proved so far: the count of falls and lifts, that one direction has no memory, and what
a latch with a release needs. Missing: the smallest such latch. Next step: prove the latch of two
parts that a search found, a loose cube and a falling part of three cubes in a housing of eight
cells.

# What a falling part costs

Some parts of a puzzle fall. After every push of the hand they go down while they can. So a push
and the fall after it can be a move that cannot be undone. This file says what that costs. It holds
for any number of solids of unit cubes of any shape in any housing.
-/

namespace FallCount

open UniversalBox (Cells Place Fits Apart Legal Slide)

/-! ## Boxes with falling parts -/

/-- A housing, the solid of each part, and which parts fall. The other parts are hand parts. -/
structure Box (P : Type) where
  room : Cells
  shape : P → Cells
  falls : P → Prop

variable {P : Type} {B : Box P}

/-- All parts lie in the housing and no two overlap. -/
def Ok (B : Box P) (a : P → Place) : Prop := Legal B.room B.shape a

/-- The hand pushes. A group of parts moves by one cube along one axis, and a hand part is in
the group. Falling parts may be taken along, whether they touch the hand part or not. -/
def Push (B : Box P) (a b : P → Place) : Prop :=
  Ok B a ∧ Ok B b ∧ Slide a b ∧ ∃ q, ¬ B.falls q ∧ b q ≠ a q

/-- A group of falling parts goes down by one cube. -/
def Drop (B : Box P) (a b : P → Place) : Prop :=
  Ok B a ∧ Ok B b ∧
    (∀ p, b p = a p ∨ (B.falls p ∧ b p = ⟨(a p).x, (a p).y, (a p).z - 1⟩)) ∧ ∃ p, b p ≠ a p

/-- No group of falling parts can go down. -/
def Rest (B : Box P) (a : P → Place) : Prop := Ok B a ∧ ∀ b, ¬ Drop B a b

/-- Falling parts go down any number of times. -/
inductive Fall (B : Box P) (a : P → Place) : (P → Place) → Prop
  | stop : Fall B a a
  | drop {b c} : Fall B a b → Drop B b c → Fall B a c

/-- A turn is one push of the hand and then the fall, until all parts rest. -/
def Turn (B : Box P) (a c : P → Place) : Prop := ∃ b, Push B a b ∧ Fall B b c ∧ Rest B c

theorem place_eq {p q : Place} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; simp only at hx hy hz; rw [hx, hy, hz]

theorem px {p q : Place} (h : p = q) : p.x = q.x := by rw [h]
theorem py {p q : Place} (h : p = q) : p.y = q.y := by rw [h]
theorem pz {p q : Place} (h : p = q) : p.z = q.z := by rw [h]

/-! ## Falls are paid for by lifts -/

/-- The sum of the heights of the listed parts. -/
def height : List P → (P → Place) → Int
  | [], _ => 0
  | p :: L, a => (a p).z + height L a

/-- How many cubes the listed parts go down from `a` to `b`, all together. Parts that go up do
not count. So `down L b a` is how many cubes they go up. -/
def down : List P → (P → Place) → (P → Place) → Nat
  | [], _, _ => 0
  | p :: L, a, b => ((a p).z - (b p).z).toNat + down L a b

/-- A play from `a` in which the hand may push at any time and parts may fall at any time. It
counts the falls `n`, the pushes `u` in which a hand part moves up, and the cubes `f` and `r` by
which the parts in `L` went down and up. -/
inductive Play (B : Box P) (L : List P) (a : P → Place) : Nat → Nat → Nat → Nat → (P → Place) → Prop
  | start : Play B L a 0 0 0 0 a
  | fall {n u f r b c} : Play B L a n u f r b → Drop B b c →
      Play B L a (n + 1) u (f + down L b c) (r + down L c b) c
  | lift {n u f r b c} : Play B L a n u f r b → Push B b c →
      (∃ q, ¬ B.falls q ∧ (b q).z < (c q).z) →
      Play B L a n (u + 1) (f + down L b c) (r + down L c b) c
  | push {n u f r b c} : Play B L a n u f r b → Push B b c →
      (∀ q, ¬ B.falls q → (c q).z ≤ (b q).z) →
      Play B L a n u (f + down L b c) (r + down L c b) c

/-- The cubes of a way down, as a whole number that is never negative. -/
theorem way_down (x y : Int) :
    ((x - y).toNat : Int) = if y ≤ x then x - y else 0 := by
  split
  · exact Int.toNat_of_nonneg (by omega)
  · have : (x - y).toNat = 0 := by
      cases h : (x - y).toNat with
      | zero => rfl
      | succ k => have := Int.toNat_sub_toNat_neg (x - y); have := Int.toNat_of_nonneg (show 0 ≤ -(x - y) by omega); omega
    omega

theorem height_step (L : List P) (a b : P → Place) :
    height L b + down L a b = height L a + down L b a := by
  induction L with
  | nil => simp [height, down]
  | cons p L ih =>
    have h := way_down (a p).z (b p).z
    have h' := way_down (b p).z (a p).z
    simp only [height, down]
    split at h <;> split at h' <;> omega

/-- **Law of height.** What the parts went down is what they went up, plus the height they
lost. -/
theorem height_law {L : List P} {a b : P → Place} {n u f r : Nat} (h : Play B L a n u f r b) :
    height L b + f = height L a + r := by
  induction h with
  | start => rfl
  | @fall _ _ _ _ b c _ _ ih => have := height_step L b c; omega
  | @lift _ _ _ _ b c _ _ _ ih => have := height_step L b c; omega
  | @push _ _ _ _ b c _ _ _ ih => have := height_step L b c; omega

/-! ## How many falls a play can have -/

/-- A push moves a part up only together with a hand part. -/
theorem lift_needs_hand {b c : P → Place} (h : Push B b c) {p : P} (up : (b p).z < (c p).z) :
    ∃ q, ¬ B.falls q ∧ (c q).z = (b q).z + 1 := by
  obtain ⟨-, -, ⟨dx, dy, dz, one, each⟩, q, hand, moved⟩ := h
  refine ⟨q, hand, ?_⟩
  rcases each q with e | e
  · exact absurd e moved
  · rcases each p with e' | e'
    · have := pz e'; omega
    · have h1 := pz e; have h2 := pz e'; simp only at h1 h2; omega

theorem push_one_up {b c : P → Place} (h : Push B b c) (p : P) : (c p).z ≤ (b p).z + 1 := by
  obtain ⟨-, -, ⟨dx, dy, dz, one, each⟩, -⟩ := h
  rcases each p with e | e
  · have := pz e; omega
  · have := pz e; simp only at this; omega

theorem drop_low {b c : P → Place} (h : Drop B b c) (p : P) :
    (c p).z ≤ (b p).z ∧ (b p).z ≤ (c p).z + 1 := by
  rcases h.2.2.1 p with e | ⟨-, e⟩
  · have := pz e; omega
  · have := pz e; simp only at this; omega

theorem down_zero (L : List P) {b c : P → Place} (h : ∀ p, (b p).z ≤ (c p).z) :
    down L b c = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have e := way_down (b p).z (c p).z
    have := h p
    simp only [down]
    split at e <;> omega

theorem down_le (L : List P) {b c : P → Place} (h : ∀ p, (b p).z ≤ (c p).z + 1) :
    down L b c ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons p L ih =>
    have e := way_down (b p).z (c p).z
    have := h p
    simp only [down, List.length_cons]
    split at e <;> omega

theorem down_pos {L : List P} {b c : P → Place} {p : P} (mem : p ∈ L) (h : (c p).z < (b p).z) :
    1 ≤ down L b c := by
  induction L with
  | nil => exact absurd mem (List.not_mem_nil _)
  | cons q L ih =>
    simp only [down]
    rcases List.mem_cons.1 mem with e | m
    · subst e
      have e := way_down (b p).z (c p).z
      split at e <;> omega
    · have := ih m; omega

/-- Every fall costs the falling parts at least one cube of height. -/
theorem drop_pays {L : List P} (all : ∀ p, B.falls p → p ∈ L) {b c : P → Place}
    (h : Drop B b c) : 1 ≤ down L b c := by
  obtain ⟨p, moved⟩ := h.2.2.2
  rcases h.2.2.1 p with e | ⟨f, e⟩
  · exact absurd e moved
  · refine down_pos (all p f) ?_
    have := pz e; simp only at this; omega

/-- Without a push in which a hand part moves up, no part moves up. In general every such push
lifts each part by at most one cube. -/
theorem rise_at_most {L : List P} {a b : P → Place} {n u f r : Nat} (h : Play B L a n u f r b) :
    r ≤ u * L.length := by
  induction h with
  | start => exact Nat.zero_le _
  | @fall _ u _ _ b c _ d ih =>
    have := down_zero L (fun p => (drop_low d p).1); omega
  | @lift _ u _ _ b c _ p _ ih =>
    have := down_le L (push_one_up p)
    rw [Nat.succ_mul]; omega
  | @push _ u _ _ b c _ p low ih =>
    have : down L c b = 0 := down_zero L fun p' => by
      by_cases up : (b p').z < (c p').z
      · obtain ⟨q, hand, e⟩ := lift_needs_hand p up
        have := low q hand; omega
      · omega
    omega

theorem falls_pay {L : List P} (all : ∀ p, B.falls p → p ∈ L) {a b : P → Place}
    {n u f r : Nat} (h : Play B L a n u f r b) : n ≤ f := by
  induction h with
  | start => exact Nat.le_refl _
  | fall _ d ih => have := drop_pays all d; omega
  | lift _ _ _ ih => omega
  | push _ _ _ ih => omega

/-- **The number of falls.** Let `L` list the falling parts, and let `H` be the height they can
lose together. Then a play has at most `H` falls, plus one for each falling part and each push in
which a hand part moves up. If the hand never lifts, it has at most `H` falls. -/
theorem falls_at_most {L : List P} (all : ∀ p, B.falls p → p ∈ L) {a b : P → Place}
    {H : Int} (room : height L a - height L b ≤ H) {n u f r : Nat} (h : Play B L a n u f r b) :
    (n : Int) ≤ H + (u * L.length : Nat) := by
  have := height_law h
  have := rise_at_most h
  have := falls_pay all h
  omega

/-- **A play that returns to its start.** The parts went down as many cubes as they went up. The
falls are at most the lifting pushes times the falling parts. So a play with a fall returns only
if some hand part moves up. -/
theorem return_law {L : List P} (all : ∀ p, B.falls p → p ∈ L) {a : P → Place}
    {n u f r : Nat} (h : Play B L a n u f r a) :
    f = r ∧ n ≤ u * L.length ∧ (0 < n → 0 < u) := by
  have h1 := height_law h
  have h2 := rise_at_most h
  have h3 := falls_pay all h
  refine ⟨by omega, by omega, fun pos => ?_⟩
  rcases Nat.eq_zero_or_pos u with e | e
  · subst e; rw [Nat.zero_mul] at h2; omega
  · exact e

theorem fall_head {a b c : P → Place} (d : Drop B a b) (h : Fall B b c) : Fall B a c := by
  induction h with
  | stop => exact .drop .stop d
  | drop _ d' ih => exact .drop ih d'

/-- If the falling parts are finitely many and have a floor, then they always come to rest. -/
theorem comes_to_rest {L : List P} (all : ∀ p, B.falls p → p ∈ L) {m : Int}
    (floor : ∀ b, Ok B b → m ≤ height L b) {a : P → Place} (ok : Ok B a) :
    ∃ c, Fall B a c ∧ Rest B c := by
  have key : ∀ k : Nat, ∀ a, Ok B a → height L a ≤ m + k → ∃ c, Fall B a c ∧ Rest B c := by
    intro k
    induction k with
    | zero =>
      intro a ok le
      refine ⟨a, .stop, ok, fun b d => ?_⟩
      have h1 := height_step L a b
      have h2 := down_zero L (fun p => (drop_low d p).1)
      have h3 := drop_pays all d
      have h4 := floor b d.2.1
      omega
    | succ k ih =>
      intro a ok le
      by_cases r : ∃ b, Drop B a b
      · obtain ⟨b, d⟩ := r
        have h1 := height_step L a b
        have h2 := down_zero L (fun p => (drop_low d p).1)
        have h3 := drop_pays all d
        obtain ⟨c, f, rest⟩ := ih b d.2.1 (by omega)
        exact ⟨c, fall_head d f, rest⟩
      · exact ⟨a, .stop, ok, fun b d => r ⟨b, d⟩⟩
  have := floor a ok
  exact key (height L a - m).toNat a ok (by
    have := Int.toNat_of_nonneg (show 0 ≤ height L a - m by omega); omega)

/-! ## One direction has no memory -/

/-- A vertical step. A group of parts moves up by one cube or down by one cube. -/
def Step (B : Box P) (a b : P → Place) : Prop :=
  Ok B a ∧ Ok B b ∧ ∃ d : Int, (d = 1 ∨ d = -1) ∧
    ∀ p, b p = a p ∨ b p = ⟨(a p).x, (a p).y, (a p).z + d⟩

/-- Any number of vertical steps. -/
inductive Line (B : Box P) (a : P → Place) : (P → Place) → Prop
  | start : Line B a a
  | step {b c} : Line B a b → Step B b c → Line B a c

theorem step_back {a b : P → Place} (h : Step B a b) : Step B b a := by
  obtain ⟨ok, ok', d, one, each⟩ := h
  refine ⟨ok', ok, -d, by omega, fun p => ?_⟩
  rcases each p with e | e
  · exact .inl e.symm
  · refine .inr (place_eq ?_ ?_ ?_)
    · have := px e; simp only at this ⊢; omega
    · have := py e; simp only at this ⊢; omega
    · have := pz e; simp only at this ⊢; omega

theorem line_trans {a b c : P → Place} (h : Line B a b) (h' : Line B b c) : Line B a c := by
  induction h' with
  | start => exact h
  | step _ s ih => exact .step ih s

theorem line_back {a b : P → Place} (h : Line B a b) : Line B b a := by
  induction h with
  | start => exact .start
  | step _ s ih => exact line_trans (.step .start (step_back s)) ih

theorem line_ok {a b : P → Place} (h : Line B a b) (ok : Ok B a) : Ok B b := by
  cases h with
  | start => exact ok
  | step _ s => exact s.2.1

theorem line_side {a b : P → Place} (h : Line B a b) (p : P) :
    (b p).x = (a p).x ∧ (b p).y = (a p).y := by
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | step _ s ih =>
    obtain ⟨-, -, d, -, each⟩ := s
    rcases each p with e | e
    · rw [e]; exact ih
    · rw [e]; exact ih

theorem drop_step {a b : P → Place} (h : Drop B a b) : Step B a b := by
  refine ⟨h.1, h.2.1, -1, .inr rfl, fun p => ?_⟩
  rcases h.2.2.1 p with e | ⟨-, e⟩
  · exact .inl e
  · exact .inr e

theorem fall_line {a b : P → Place} (h : Fall B a b) : Line B a b := by
  induction h with
  | stop => exact .start
  | drop _ d ih => exact .step ih (drop_step d)

/-- A number that changes by at most one in each step takes every value on the way. -/
theorem between {g : (P → Place) → Int}
    (slow : ∀ b c, Step B b c → g c ≤ g b + 1 ∧ g b ≤ g c + 1) {a c : P → Place}
    (h : Line B a c) : ∀ v, (g a ≤ v ∧ v ≤ g c ∨ g c ≤ v ∧ v ≤ g a) →
      ∃ b, Line B a b ∧ g b = v := by
  induction h with
  | start => exact fun v h => ⟨a, .start, by omega⟩
  | @step b c l s ih =>
    intro v h
    by_cases e : g c = v
    · exact ⟨c, .step l s, e⟩
    · have := slow b c s
      exact ih v (by omega)

theorem slow_height (p : P) : ∀ b c, Step B b c →
    (c p).z ≤ (b p).z + 1 ∧ (b p).z ≤ (c p).z + 1 := by
  intro b c ⟨_, _, d, one, each⟩
  rcases each p with e | e
  · have := pz e; omega
  · have := pz e; simp only at this; omega

theorem slow_gap (p q : P) : ∀ b c, Step B b c →
    (c p).z - (c q).z ≤ (b p).z - (b q).z + 1 ∧ (b p).z - (b q).z ≤ (c p).z - (c q).z + 1 := by
  intro b c ⟨_, _, d, one, each⟩
  rcases each p with e | e <;> rcases each q with e' | e' <;>
    (have h1 := pz e; have h2 := pz e'; simp only at h1 h2; omega)

/-- Whether two solids overlap depends only on the place of one relative to the other. -/
theorem apart_move {C D : Cells} {p q p' q' : Place} (h : Apart C p D q)
    (hx : p'.x - q'.x = p.x - q.x) (hy : p'.y - q'.y = p.y - q.y) (hz : p'.z - q'.z = p.z - q.z) :
    Apart C p' D q' := by
  intro x y z hc hd
  refine h (x - p'.x + p.x) (y - p'.y + p.y) (z - p'.z + p.z) ?_ ?_
  · rw [show x - p'.x + p.x - p.x = x - p'.x by omega, show y - p'.y + p.y - p.y = y - p'.y by omega,
      show z - p'.z + p.z - p.z = z - p'.z by omega]
    exact hc
  · rw [show x - p'.x + p.x - q.x = x - q'.x by omega, show y - p'.y + p.y - q.y = y - q'.y by omega,
      show z - p'.z + p.z - q.z = z - q'.z by omega]
    exact hd

theorem apart_symm {C D : Cells} {p q : Place} (h : Apart C p D q) : Apart D q C p :=
  fun x y z hd hc => h x y z hc hd

open Classical in
/-- The arrangement `a` with the parts in `G` lowered by one cube. -/
noncomputable def lowered (G : P → Prop) (a : P → Place) : P → Place := fun p =>
  if G p then ⟨(a p).x, (a p).y, (a p).z - 1⟩ else a p

/-- **The lowest place.** Let `a` be at rest and let `c` be reached from `a` by vertical steps. If
no hand part is more than `k` cubes higher in `a` than in `c`, then no part is. -/
theorem rest_low {a c : P → Place} (rest : Rest B a) (l : Line B a c) {k : Int} (k0 : 0 ≤ k)
    (hand : ∀ q, ¬ B.falls q → (a q).z ≤ (c q).z + k) (p : P) : (a p).z ≤ (c p).z + k := by
  by_cases hp : (a p).z ≤ (c p).z + k
  · exact hp
  exfalso
  let G : P → Prop := fun p => (c p).z + k < (a p).z
  have inn : ∀ p, G p → lowered G a p = ⟨(a p).x, (a p).y, (a p).z - 1⟩ := fun p h => if_pos h
  have out : ∀ p, ¬ G p → lowered G a p = a p := fun p h => if_neg h
  have mix : ∀ p q, p ≠ q → G p → ¬ G q →
      Apart (B.shape p) (lowered G a p) (B.shape q) (lowered G a q) := by
    intro p q ne gp gq
    obtain ⟨b, lb, e⟩ := between (slow_gap p q) l ((a p).z - (a q).z - 1) (by omega)
    have sp := line_side lb p
    have sq := line_side lb q
    have ap := (line_ok lb rest.1).2 p q ne
    rw [inn p gp, out q gq]
    exact apart_move ap (by simp only; omega) (by simp only; omega) (by simp only; omega)
  refine rest.2 (lowered G a) ⟨rest.1, ⟨fun p => ?_, fun p q ne => ?_⟩, fun p => ?_, p, ?_⟩
  · by_cases gp : G p
    · obtain ⟨b, lb, e⟩ := between (slow_height p) l ((a p).z - 1) (by omega)
      have sp := line_side lb p
      have := (line_ok lb rest.1).1 p
      rw [inn p gp, ← show b p = ⟨(a p).x, (a p).y, (a p).z - 1⟩ from place_eq sp.1 sp.2 e]
      exact this
    · rw [out p gp]; exact rest.1.1 p
  · by_cases gp : G p
    · by_cases gq : G q
      · rw [inn p gp, inn q gq]
        exact apart_move (rest.1.2 p q ne) (by simp only) (by simp only) (by simp only; omega)
      · exact mix p q ne gp gq
    · by_cases gq : G q
      · exact apart_symm (mix q p (Ne.symm ne) gq gp)
      · rw [out p gp, out q gq]; exact rest.1.2 p q ne
  · by_cases gp : G p
    · refine .inr ⟨?_, inn p gp⟩
      by_cases f : B.falls p
      · exact f
      · have := hand p f; omega
    · exact .inl (out p gp)
  · have gp : G p := by show (c p).z + k < (a p).z; omega
    rw [inn p gp]
    intro e; have := pz e; simp only at this; omega

theorem fall_hand {a b : P → Place} (h : Fall B a b) {q : P} (hand : ¬ B.falls q) :
    b q = a q := by
  induction h with
  | stop => rfl
  | drop _ d ih =>
    rcases d.2.2.1 q with e | ⟨f, -⟩
    · exact e.trans ih
    · exact absurd f hand

theorem fall_low {a b : P → Place} (h : Fall B a b) (p : P) : (b p).z ≤ (a p).z := by
  induction h with
  | stop => exact Int.le_refl _
  | drop _ d ih => have := (drop_low d p).1; omega

theorem fall_strict {a b : P → Place} (h : Fall B a b) :
    b = a ∨ ∃ p, B.falls p ∧ (b p).z < (a p).z := by
  cases h with
  | stop => exact .inl rfl
  | drop l d =>
    obtain ⟨p, moved⟩ := d.2.2.2
    rcases d.2.2.1 p with e | ⟨f, e⟩
    · exact absurd e moved
    · have h1 := pz e; have h2 := fall_low l p
      exact .inr ⟨p, f, by simp only at h1; omega⟩

/-- Two arrangements at rest that are joined by vertical steps are equal when their hand parts
have the same heights. -/
theorem same_hand {a c : P → Place} (ra : Rest B a) (rc : Rest B c) (l : Line B a c)
    (hand : ∀ q, ¬ B.falls q → (c q).z = (a q).z) : c = a := by
  funext p
  have h1 := rest_low ra l (Int.le_refl 0) (fun q h => by have := hand q h; omega) p
  have h2 := rest_low rc (line_back l) (Int.le_refl 0) (fun q h => by have := hand q h; omega) p
  have h3 := line_side l p
  exact place_eq h3.1 h3.2 (by omega)

/-- **One way to fall.** The parts come to rest in the same arrangement in whatever order they
fall. -/
theorem one_end {b c c' : P → Place} (f : Fall B b c) (f' : Fall B b c') (r : Rest B c)
    (r' : Rest B c') : c' = c :=
  same_hand r r' (line_trans (line_back (fall_line f)) (fall_line f')) fun q h => by
    rw [fall_hand f h, fall_hand f' h]

theorem push_back {a b : P → Place} (h : Push B a b) : Push B b a := by
  obtain ⟨ok, ok', ⟨dx, dy, dz, one, each⟩, q, hand, moved⟩ := h
  refine ⟨ok', ok, ⟨-dx, -dy, -dz, by omega, fun p => ?_⟩, q, hand, Ne.symm moved⟩
  rcases each p with e | e
  · exact .inl e.symm
  · refine .inr (place_eq ?_ ?_ ?_)
    · have := px e; simp only at this ⊢; omega
    · have := py e; simp only at this ⊢; omega
    · have := pz e; simp only at this ⊢; omega

/-- No part moves sideways. -/
def Upright (a b : P → Place) : Prop := ∀ p, (b p).x = (a p).x ∧ (b p).y = (a p).y

/-- No part changes its height. -/
def Level (a b : P → Place) : Prop := ∀ p, (b p).z = (a p).z

theorem push_kind {a b : P → Place} (h : Push B a b) : Upright a b ∨ Level a b := by
  obtain ⟨-, -, ⟨dx, dy, dz, one, each⟩, -⟩ := h
  by_cases z : dz = 0
  · refine .inr fun p => ?_
    rcases each p with e | e
    · rw [e]
    · have := pz e; simp only at this; omega
  · refine .inl fun p => ?_
    rcases each p with e | e
    · rw [e]; exact ⟨rfl, rfl⟩
    · have h1 := px e; have h2 := py e; simp only at h1 h2; omega

theorem upright_step {a b : P → Place} (h : Push B a b) (v : Upright a b) : Step B a b := by
  obtain ⟨ok, ok', ⟨dx, dy, dz, one, each⟩, q, -, moved⟩ := h
  have v' := v q
  have e : b q = ⟨(a q).x + dx, (a q).y + dy, (a q).z + dz⟩ := (each q).resolve_left moved
  have h1 := px e; have h2 := py e; simp only at h1 h2
  refine ⟨ok, ok', dz, by omega, fun p => (each p).imp id fun e => ?_⟩
  rw [e]
  exact place_eq (by simp only; omega) (by simp only; omega) rfl

/-- **One direction has no memory.** A push along the vertical line, with the fall after it, can be
undone by one push. -/
theorem one_direction {a b c : P → Place} (rest : Rest B a) (h : Push B a b) (v : Upright a b)
    (f : Fall B b c) (r : Rest B c) : Turn B c a := by
  have l : Line B a c := line_trans (.step .start (upright_step h v)) (fall_line f)
  obtain ⟨-, -, d, one, each⟩ := upright_step h v
  have hand : ∀ q, ¬ B.falls q → (c q).z = (a q).z ∨ (c q).z = (a q).z + d := fun q n => by
    rw [fall_hand f n]
    rcases each q with e | e
    · exact .inl (pz e)
    · exact .inr (pz e)
  have all : ∀ p, (c p).z = (a p).z ∨ (c p).z = (a p).z + d := by
    intro p
    rcases one with e | e
    · have h1 := rest_low rest l (Int.le_refl 0) (fun q n => by have := hand q n; omega) p
      have h2 := rest_low r (line_back l) (k := 1) (by omega)
        (fun q n => by have := hand q n; omega) p
      omega
    · have h1 := rest_low rest l (k := 1) (by omega) (fun q n => by have := hand q n; omega) p
      have h2 := rest_low r (line_back l) (Int.le_refl 0)
        (fun q n => by have := hand q n; omega) p
      omega
  obtain ⟨-, -, -, q, n, moved⟩ := h
  refine ⟨a, ⟨r.1, rest.1, ⟨0, 0, -d, by omega, fun p => ?_⟩, q, n, fun e => moved ?_⟩, .stop, rest⟩
  · have s := line_side l p
    rcases all p with e | e
    · exact .inl (place_eq s.1.symm s.2.symm e.symm)
    · refine .inr (place_eq ?_ ?_ ?_) <;> simp only <;> omega
  · rw [← fall_hand f n]; exact e.symm

/-- `n` turns, one after the other. -/
inductive Turns (B : Box P) (a : P → Place) : Nat → (P → Place) → Prop
  | start : Turns B a 0 a
  | turn {n b c} : Turns B a n b → Turn B b c → Turns B a (n + 1) c

theorem turns_head {a b c : P → Place} {n : Nat} (t : Turn B a b) (h : Turns B b n c) :
    Turns B a (n + 1) c := by
  induction h with
  | start => exact .turn .start t
  | turn _ t' ih => exact .turn ih t'

theorem turns_rest {a c : P → Place} {n : Nat} (h : Turns B a n c) (r : Rest B a) : Rest B c := by
  cases h with
  | start => exact r
  | turn _ t => obtain ⟨_, -, -, r'⟩ := t; exact r'

/-- **A machine with one direction.** If every push is along the vertical line, then `n` turns can
be taken back by `n` turns. And the places of the falling parts follow from the places of the hand
parts: if the hand parts are back where they were, then all parts are. -/
theorem no_memory (line : ∀ x y, Push B x y → Upright x y) {a c : P → Place} {n : Nat}
    (r : Rest B a) (h : Turns B a n c) :
    Turns B c n a ∧ ((∀ q, ¬ B.falls q → c q = a q) → c = a) := by
  have both : Turns B c n a ∧ Line B a c := by
    induction h with
    | start => exact ⟨.start, .start⟩
    | turn t s ih =>
      have rb := turns_rest t r
      obtain ⟨b', p, f, rc⟩ := s
      have v := line _ _ p
      exact ⟨turns_head (one_direction rb p v f rc) ih.1,
        line_trans ih.2 (line_trans (.step .start (upright_step p v)) (fall_line f))⟩
  exact ⟨both.1, fun e => same_hand r (turns_rest h r) both.2 fun q n => by rw [e q n]⟩

/-! ## What a latch needs -/

theorem turn_hand {a c : P → Place} (t : Turn B a c) : ∃ b, Push B a b ∧
    (∀ q, ¬ B.falls q → c q = b q) ∧ (∀ p, (c p).z ≤ (b p).z) ∧ Upright b c := by
  obtain ⟨b, h, f, -⟩ := t
  exact ⟨b, h, fun q n => fall_hand f n, fall_low f, line_side (fall_line f)⟩

/-- **A move that one turn cannot undo.** Its push is sideways, and some falling part ends lower. -/
theorem sideways {a c : P → Place} (rest : Rest B a) (t : Turn B a c) (no : ¬ Turn B c a) :
    (∀ q, ¬ B.falls q → (c q).z = (a q).z) ∧ (∃ q, ¬ B.falls q ∧ c q ≠ a q) ∧
      ∃ p, B.falls p ∧ (c p).z < (a p).z := by
  obtain ⟨b, h, f, r⟩ := t
  rcases push_kind h with v | v
  · exact absurd (one_direction rest h v f r) no
  · refine ⟨fun q n => by rw [fall_hand f n]; exact v q, ?_, ?_⟩
    · obtain ⟨-, -, -, q, n, moved⟩ := h
      exact ⟨q, n, by rw [fall_hand f n]; exact moved⟩
    · rcases fall_strict f with e | ⟨p, n, low⟩
      · subst e; exact absurd ⟨a, push_back h, .stop, rest⟩ no
      · exact ⟨p, n, by have := v p; omega⟩

/-- A turn that ends with some part higher has a push along the vertical line, and a hand part moves
up in it. -/
theorem turn_up {a c : P → Place} (t : Turn B a c) {p : P} (up : (a p).z < (c p).z) :
    Upright a c ∧ ∃ q, ¬ B.falls q ∧ (a q).z < (c q).z := by
  obtain ⟨b, h, hand, low, side⟩ := turn_hand t
  have := low p
  obtain ⟨q, n, e⟩ := lift_needs_hand h (p := p) (by omega)
  refine ⟨?_, q, n, by rw [hand q n]; omega⟩
  rcases push_kind h with v | v
  · exact fun p => ⟨(side p).1.trans (v p).1, (side p).2.trans (v p).2⟩
  · have := v p; omega

/-- On a way that ends with some part higher there is a turn in which this part and a hand part
both end higher. -/
theorem way_up {a c : P → Place} {n : Nat} (h : Turns B a n c) {p : P} (up : (a p).z < (c p).z) :
    ∃ m x y k, Turns B a m x ∧ Turn B x y ∧ Turns B y k c ∧ m + 1 + k = n ∧ (x p).z < (y p).z ∧
      ∃ q, ¬ B.falls q ∧ (x q).z < (y q).z := by
  induction h with
  | start => omega
  | @turn n b c l t ih =>
    by_cases e : (a p).z < (b p).z
    · obtain ⟨m, x, y, k, h1, h2, h3, h4, h5⟩ := ih e
      exact ⟨m, x, y, k + 1, h1, h2, .turn h3 t, by omega, h5⟩
    · have up' : (b p).z < (c p).z := by omega
      exact ⟨n, b, c, 0, l, t, .start, rfl, up', (turn_up t up').2⟩

/-- **The law of the release.** Suppose a turn from `a` to `c` cannot be undone by one turn, and
`n` turns lead back from `c` to `a`. Then a hand part moves sideways in the first turn and some
falling part ends lower. On the way back one turn lifts this part together with a hand part. And
the way back has at least three turns. -/
theorem release {a c : P → Place} {n : Nat} (rest : Rest B a) (t : Turn B a c)
    (no : ¬ Turn B c a) (back : Turns B c n a) :
    3 ≤ n ∧ (∃ q, ¬ B.falls q ∧ (c q).z = (a q).z ∧ c q ≠ a q) ∧
      ∃ p, B.falls p ∧ (c p).z < (a p).z ∧ ∃ m x y k, Turns B c m x ∧ Turn B x y ∧
        Turns B y k a ∧ m + 1 + k = n ∧ (x p).z < (y p).z ∧
          ∃ q, ¬ B.falls q ∧ (x q).z < (y q).z := by
  obtain ⟨flat, ⟨q, hq, moved⟩, p, hp, low⟩ := sideways rest t no
  refine ⟨?_, ⟨q, hq, flat q hq, moved⟩, p, hp, low, way_up back low⟩
  cases back with
  | start => omega
  | @turn n x _ l t1 =>
    cases l with
    | start => exact absurd t1 no
    | @turn n y _ l t2 =>
      cases l with
      | turn _ _ => omega
      | start =>
        exfalso
        by_cases e : (c p).z < (x p).z
        · obtain ⟨v, q', h', up⟩ := turn_up t2 e
          obtain ⟨b, h, hand, -, -⟩ := turn_hand t1
          rcases push_kind h with w | w
          · refine moved (place_eq ?_ ?_ (flat q hq))
            · rw [hand q hq, (w q).1, (v q).1]
            · rw [hand q hq, (w q).2, (v q).2]
          · have h1 := flat q' h'
            have h2 := w q'
            rw [hand q' h'] at h1; omega
        · have up : (x p).z < (a p).z := by omega
          obtain ⟨v, q', h', up'⟩ := turn_up t1 up
          obtain ⟨b, h, hand, -, -⟩ := turn_hand t2
          rcases push_kind h with w | w
          · refine moved (place_eq ?_ ?_ (flat q hq))
            · rw [(v q).1, hand q hq, (w q).1]
            · rw [(v q).2, hand q hq, (w q).2]
          · have h1 := flat q' h'
            have h2 := w q'
            rw [hand q' h'] at up'; omega

/-- **Three parts.** Suppose every hand part slides along one line: either it never changes its
height, or it never moves sideways. Then a turn that one turn cannot undo, but that can be undone by
a longer way, needs two different hand parts besides a falling part. -/
theorem three_parts
    (straight : ∀ q, ¬ B.falls q → (∀ x y, Push B x y → (y q).z = (x q).z) ∨
      (∀ x y, Push B x y → (y q).x = (x q).x ∧ (y q).y = (x q).y))
    {a c : P → Place} {n : Nat} (rest : Rest B a) (t : Turn B a c) (no : ¬ Turn B c a)
    (back : Turns B c n a) :
    ∃ p q q', B.falls p ∧ ¬ B.falls q ∧ ¬ B.falls q' ∧ q ≠ q' := by
  obtain ⟨-, ⟨q, hq, flat, moved⟩, p, hp, -, m, x, y, k, -, t', -, -, -, q', hq', up⟩ :=
    release rest t no back
  refine ⟨p, q, q', hp, hq, hq', fun e => ?_⟩
  subst e
  obtain ⟨b, h, hand, -⟩ := turn_hand t
  obtain ⟨b', h', hand', -⟩ := turn_hand t'
  rcases straight q hq with s | s
  · have := s _ _ h'; rw [hand' q hq] at up; omega
  · have := s _ _ h
    exact moved (place_eq (by rw [hand q hq]; exact this.1) (by rw [hand q hq]; exact this.2) flat)

/-! ## A latch of two parts -/

/-- The parts of the small latch. The hand moves the knob. The pawl falls. -/
inductive Two
  | knob
  | pawl
  deriving DecidableEq

open Two

/-- The hollow of the housing has eight cells in one upright plane. -/
def Hollow (x y z : Int) : Prop :=
  y = 0 ∧ ((x = -1 ∧ -1 ≤ z ∧ z ≤ 0) ∨ (x = 0 ∧ -1 ≤ z ∧ z ≤ 2) ∨ (x = 1 ∧ 1 ≤ z ∧ z ≤ 2))

/-- The pawl: two cubes upright, and a third cube beside the upper one. -/
def Hook (x y z : Int) : Prop := y = 0 ∧ ((x = 0 ∧ 0 ≤ z ∧ z ≤ 1) ∨ (x = 1 ∧ z = 1))

/-- The small latch. The knob is one cube. -/
def two : Box Two where
  room := Hollow
  shape
    | knob => fun x y z => x = 0 ∧ y = 0 ∧ z = 0
    | pawl => Hook
  falls
    | knob => False
    | pawl => True

theorem two_ok {a : Two → Place} : Ok two a ↔
    Hollow (a knob).x (a knob).y (a knob).z ∧ (a pawl).y = 0 ∧
    (((a pawl).x = 0 ∧ 0 ≤ (a pawl).z ∧ (a pawl).z ≤ 1) ∨ ((a pawl).x = -1 ∧ (a pawl).z = -1)) ∧
    ¬ Hook ((a knob).x - (a pawl).x) ((a knob).y - (a pawl).y) ((a knob).z - (a pawl).z) := by
  constructor
  · rintro ⟨fits, apart⟩
    have k : Hollow _ _ _ := fits knob 0 0 0 ⟨rfl, rfl, rfl⟩
    have w1 : Hollow _ _ _ := fits pawl 0 0 0 ⟨rfl, .inl ⟨rfl, by omega, by omega⟩⟩
    have w2 : Hollow _ _ _ := fits pawl 0 0 1 ⟨rfl, .inl ⟨rfl, by omega, by omega⟩⟩
    have w3 : Hollow _ _ _ := fits pawl 1 0 1 ⟨rfl, .inr ⟨rfl, rfl⟩⟩
    have h : ¬ Hook ((a knob).x - (a pawl).x) ((a knob).y - (a pawl).y)
        ((a knob).z - (a pawl).z) :=
      apart knob pawl (by decide) _ _ _ ⟨Int.sub_self _, Int.sub_self _, Int.sub_self _⟩
    simp only [Int.zero_add] at k
    refine ⟨k, ?_, ?_, h⟩ <;> unfold Hollow at w1 w2 w3 <;> omega
  · rintro ⟨k, w, s, h⟩
    unfold Hook at h
    refine ⟨fun p x y z c => ?_, fun p q ne x y z c c' => ?_⟩
    · cases p with
      | knob =>
        have c' : x = 0 ∧ y = 0 ∧ z = 0 := c
        rw [c'.1, c'.2.1, c'.2.2, Int.zero_add, Int.zero_add, Int.zero_add]; exact k
      | pawl =>
        have c' : Hook x y z := c
        unfold Hook at c'
        show Hollow _ _ _
        unfold Hollow; omega
    · cases p <;> cases q
      · exact ne rfl
      · have e : x - (a knob).x = 0 ∧ y - (a knob).y = 0 ∧ z - (a knob).z = 0 := c
        have e' : Hook (x - (a pawl).x) (y - (a pawl).y) (z - (a pawl).z) := c'
        unfold Hook at e'; omega
      · have e : x - (a knob).x = 0 ∧ y - (a knob).y = 0 ∧ z - (a knob).z = 0 := c'
        have e' : Hook (x - (a pawl).x) (y - (a pawl).y) (z - (a pawl).z) := c
        unfold Hook at e'; omega
      · exact ne rfl

def bit (b : Bool) : Int := if b then 1 else 0

theorem bit01 (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

/-- The knob at `(x, z)` and the pawl at height `h`. -/
def stand (x z h : Int) : Two → Place
  | knob => ⟨x, 0, z⟩
  | pawl => ⟨0, 0, h⟩

theorem stand_ok {x z h : Int} : Ok two (stand x z h) ↔
    Hollow x 0 z ∧ 0 ≤ h ∧ h ≤ 1 ∧ ¬ (x = 0 ∧ h ≤ z ∧ z ≤ h + 1) ∧ ¬ (x = 1 ∧ z = h + 1) := by
  refine two_ok.trans ?_
  show (Hollow x 0 z ∧ (0 : Int) = 0 ∧ (((0 : Int) = 0 ∧ 0 ≤ h ∧ h ≤ 1) ∨ ((0 : Int) = -1 ∧ h = -1)) ∧
    ¬ Hook (x - 0) (0 - 0) (z - h)) ↔ _
  unfold Hook
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-- The height of the pawl at rest: it lies on the knob in the first arrangement only. -/
def low (l b : Bool) : Int := if l || b then 0 else 1

/-- The four arrangements at rest. With `l` the knob is on the left, with `b` it is at the bottom. -/
def settled (l b : Bool) : Two → Place := stand (-bit l) (-bit b) (low l b)

theorem rest_settled {c : Two → Place} {l b : Bool} (r : Rest two c)
    (k : c knob = ⟨-bit l, 0, -bit b⟩) (x : (c pawl).x = 0) : c = settled l b := by
  have ok := two_ok.1 r.1
  have y := ok.2.1
  have e : c = stand (-bit l) (-bit b) (c pawl).z := by
    funext p
    cases p with
    | knob => exact k
    | pawl => exact place_eq x y rfl
  have ok' := r.1
  rw [e, stand_ok] at ok'
  have no : ¬ Ok two (stand (-bit l) (-bit b) ((c pawl).z - 1)) := by
    intro ok2
    refine r.2 _ ⟨r.1, ok2, fun p => ?_, pawl, fun h => ?_⟩
    · cases p with
      | knob => exact .inl k.symm
      | pawl => exact .inr ⟨trivial, place_eq x.symm y.symm rfl⟩
    · have := pz h; simp only [stand] at this; omega
  rw [stand_ok] at no
  have h : (c pawl).z = low l b := by
    unfold Hollow at ok' no
    cases l <;> cases b <;> simp only [bit, low] at * <;> simp at * <;> omega
  rw [e, h]; rfl

end FallCount

#print axioms FallCount.height_law
#print axioms FallCount.falls_at_most
#print axioms FallCount.return_law
#print axioms FallCount.comes_to_rest
#print axioms FallCount.rest_low
#print axioms FallCount.one_end
#print axioms FallCount.one_direction
#print axioms FallCount.no_memory
#print axioms FallCount.sideways
#print axioms FallCount.release
#print axioms FallCount.three_parts
