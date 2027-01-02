import UniversalBox

/-!
Unfinished. Proved so far: the count of falls and lifts, and that one direction has no memory.
Missing: what a latch with a release needs, and the fewest parts of such a latch. Next step: show
that such a latch has a sideways push and a later push that lifts a falling part.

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

end FallCount

#print axioms FallCount.height_law
#print axioms FallCount.falls_at_most
#print axioms FallCount.return_law
#print axioms FallCount.comes_to_rest
#print axioms FallCount.rest_low
#print axioms FallCount.one_end
#print axioms FallCount.one_direction
#print axioms FallCount.no_memory
