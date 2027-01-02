-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import UniversalBox

/-!
WORK IN PROGRESS. The count of falls and lifts is proved. The results on one
direction and on the fewest parts are still missing.

# What a falling part costs

Some parts of a puzzle fall. After every push of the hand they go down while
they can. So a push and the fall after it can be a move that cannot be undone.
This file says what that costs. It holds for any number of solids of unit cubes
of any shape in any housing.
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

end FallCount

#print axioms FallCount.height_law
#print axioms FallCount.falls_at_most
#print axioms FallCount.return_law
#print axioms FallCount.comes_to_rest
