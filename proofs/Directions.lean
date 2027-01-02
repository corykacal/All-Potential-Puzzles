/-!
# How many directions of sliding a puzzle needs

WORK IN PROGRESS. Done: one direction is too few. Not proved here yet: hidden parts on a line that
do not touch each other cannot hold "at least one of three", and a box of solids that plays every
puzzle with two directions.

All parts of a box are solids of any shape. They only slide. How many directions do they need?

**One direction is too few.** Let all parts slide along one line, hidden parts included. Two
solids whose shadows overlap can never pass each other. So every contact is a fixed inequality
between two places, and the legal places are closed under taking the smaller or the larger place
of every part. Such a puzzle is always easy.

* `joined_iff`: two arrangements are joined exactly when no part has to pass another. Nothing else
  can be in the way, so there is nothing to search for.
* `pushes_exact`: groups of parts may be pushed together. Then the least number of pushes is the
  largest rise plus the largest fall, and every part moves straight to its place.
* `slides_exact`, `visible_exact`: one part moves at a time. Then the shortest play moves every
  part by exactly its distance, and the least number of visible moves is the sum of the visible
  distances. No part ever turns back.
* `three_off`: if each of three pieces can be on alone, then all three can be off together. So
  "at least one of three" has no box with one direction, whatever is hidden in it.

Not covered: places are whole numbers of cells. Gravity, springs and turning are not treated.
-/

namespace Directions

/-! ## One direction -/

section Line

variable {P Y : Type}

/-- A solid on a line. `s u y` says that it fills the place `u` along the line and `y` across it.
The cross-section `Y` can be anything. -/
abbrev Bar (Y : Type) := Int → Y → Prop

/-- The solid `s` at `a` and the solid `t` at `b` share a cell. -/
def Meet (s t : Bar Y) (a b : Int) : Prop := ∃ u y, s (u - a) y ∧ t (u - b) y

/-- No two parts share a cell. The walls are a part as well. -/
def Clear (shape : P → Bar Y) (x : P → Int) : Prop :=
  ∀ p q, p ≠ q → ¬ Meet (shape p) (shape q) (x p) (x q)

/-- `x` and `y` lie on the same side of every contact: no part is ahead of another in `x`
and behind it in `y`. -/
def Side (shape : P → Bar Y) (x y : P → Int) : Prop :=
  ∀ p q, p ≠ q → ∀ a b, Meet (shape p) (shape q) a b →
    (x p - x q < a - b ↔ y p - y q < a - b)

/-- One push. The parts in `S` move together by one cell, all up or all down. -/
structure Push (loose : P → Prop) (up : Bool) (S : P → Prop) (x y : P → Int) : Prop where
  free : ∀ p, S p → loose p
  moved : ∀ p, S p → y p = x p + (if up then 1 else -1)
  still : ∀ p, ¬ S p → y p = x p

/-- The counters after one more move of every part in `S`. -/
def Count (S : P → Prop) (n m : P → Nat) : Prop :=
  (∀ p, S p → m p = n p + 1) ∧ ∀ p, ¬ S p → m p = n p

/-- A play of `u` pushes up and `d` pushes down. Part `p` takes part in `n p` of them. -/
inductive Pushes (shape : P → Bar Y) (loose : P → Prop) (x : P → Int) :
    Nat → Nat → (P → Nat) → (P → Int) → Prop where
  | stop : Pushes shape loose x 0 0 (fun _ => 0) x
  | up {u d n m S y z} : Pushes shape loose x u d n y → Push loose true S y z →
      Clear shape z → Count S n m → Pushes shape loose x (u + 1) d m z
  | down {u d n m S y z} : Pushes shape loose x u d n y → Push loose false S y z →
      Clear shape z → Count S n m → Pushes shape loose x u (d + 1) m z

/-- A play in which one part moves at a time, by one cell. Part `p` makes `n p` moves. -/
inductive Slides (shape : P → Bar Y) (loose : P → Prop) (x : P → Int) :
    (P → Nat) → (P → Int) → Prop where
  | stop : Slides shape loose x (fun _ => 0) x
  | next {n m b p y z} : Slides shape loose x n y → Push loose b (fun q => q = p) y z →
      Clear shape z → Count (fun q => q = p) n m → Slides shape loose x m z

variable {shape : P → Bar Y} {loose : P → Prop} {x y z : P → Int}

theorem meet_shift {s t : Bar Y} {a b c d : Int} (h : Meet s t a b) (e : a - b = c - d) :
    Meet s t c d := by
  obtain ⟨u, w, hs, ht⟩ := h
  refine ⟨u - a + c, w, ?_, ?_⟩
  · rwa [show u - a + c - c = u - a by omega]
  · rwa [show u - a + c - d = u - b by omega]

theorem Clear.off (c : Clear shape x) {p q : P} (ne : p ≠ q) {a b : Int}
    (h : Meet (shape p) (shape q) a b) : x p - x q ≠ a - b :=
  fun e => c p q ne (meet_shift h e.symm)

theorem Side.refl : Side shape x x := fun _ _ _ _ _ _ => Iff.rfl

theorem Side.symm (h : Side shape x y) : Side shape y x :=
  fun p q ne a b m => (h p q ne a b m).symm

theorem Side.trans (h : Side shape x y) (k : Side shape y z) : Side shape x z :=
  fun p q ne a b m => (h p q ne a b m).trans (k p q ne a b m)

/-- A push cannot take two parts past each other. -/
theorem Push.side {b : Bool} {S : P → Prop} (h : Push loose b S x y) (cx : Clear shape x)
    (cy : Clear shape y) : Side shape x y := by
  intro p q ne a c hm
  have nx := cx.off ne hm
  have ny := cy.off ne hm
  by_cases sp : S p <;> by_cases sq : S q
  · have e := h.moved p sp; have f := h.moved q sq
    cases b <;> simp at e f <;> omega
  · have e := h.moved p sp; have f := h.still q sq
    cases b <;> simp at e <;> omega
  · have e := h.still p sp; have f := h.moved q sq
    cases b <;> simp at f <;> omega
  · have e := h.still p sp; have f := h.still q sq
    omega

theorem Push.symm {b : Bool} {S : P → Prop} (h : Push loose b S x y) :
    Push loose (!b) S y x where
  free := h.free
  moved p s := by have e := h.moved p s; cases b <;> simp at e ⊢ <;> omega
  still p s := (h.still p s).symm

/-- The key step. If every distance between two parts lies between its values in `x` and in `y`,
then the arrangement fits and lies on the same side. -/
theorem side_between (cx : Clear shape x) (cy : Clear shape y) (h : Side shape x y)
    (k : ∀ p q, z p - z q ≤ max (x p - x q) (y p - y q)) :
    Clear shape z ∧ Side shape x z := by
  have key : ∀ p q, p ≠ q → ∀ a b, Meet (shape p) (shape q) a b →
      z p - z q ≠ a - b ∧ (x p - x q < a - b ↔ z p - z q < a - b) := by
    intro p q ne a b hm
    have nx := cx.off ne hm
    have ny := cy.off ne hm
    have hs := h p q ne a b hm
    have k1 := k p q
    have k2 := k q p
    omega
  exact ⟨fun p q ne hm => (key p q ne _ _ hm).1 rfl, fun p q ne a b hm => (key p q ne a b hm).2⟩

/-- The arrangements on one side of every contact are closed under taking the smaller place of
every part. -/
theorem side_low (cx : Clear shape x) (cy : Clear shape y) (h : Side shape x y) :
    Clear shape (fun p => min (x p) (y p)) ∧ Side shape x (fun p => min (x p) (y p)) :=
  side_between cx cy h (fun p q => by show min (x p) (y p) - min (x q) (y q) ≤ _; omega)

/-- They are closed under taking the larger place, even after one of the two is moved as a whole. -/
theorem side_high (cx : Clear shape x) (cy : Clear shape y) (h : Side shape x y) (t : Int) :
    Clear shape (fun p => max (x p) (y p + t)) ∧ Side shape x (fun p => max (x p) (y p + t)) :=
  side_between cx cy h (fun p q => by show max (x p) (y p + t) - max (x q) (y q + t) ≤ _; omega)

/-! ### Groups of parts may move together -/

theorem Pushes.keeps {u d : Nat} {n : P → Nat} (w : Pushes shape loose x u d n y)
    (cx : Clear shape x) : Clear shape y ∧ Side shape x y ∧ (∀ p, ¬ loose p → y p = x p) ∧
      ∀ p, y p - x p ≤ u ∧ x p - y p ≤ d ∧ (y p - x p).natAbs ≤ n p := by
  induction w with
  | stop => exact ⟨cx, Side.refl, fun _ _ => rfl, fun p => by omega⟩
  | @up u d n m S y z _ h cz c ih =>
    obtain ⟨cy, s, f, k⟩ := ih
    refine ⟨cz, s.trans (h.side cy cz), fun p l => ?_, fun p => ?_⟩
    · rw [h.still p (fun sp => l (h.free p sp)), f p l]
    · have kp := k p
      by_cases sp : S p
      · have e := h.moved p sp; have g := c.1 p sp; simp at e; omega
      · have e := h.still p sp; have g := c.2 p sp; omega
  | @down u d n m S y z _ h cz c ih =>
    obtain ⟨cy, s, f, k⟩ := ih
    refine ⟨cz, s.trans (h.side cy cz), fun p l => ?_, fun p => ?_⟩
    · rw [h.still p (fun sp => l (h.free p sp)), f p l]
    · have kp := k p
      by_cases sp : S p
      · have e := h.moved p sp; have g := c.1 p sp; simp at e; omega
      · have e := h.still p sp; have g := c.2 p sp; omega

theorem Pushes.recount {u d : Nat} {n m : P → Nat} (w : Pushes shape loose x u d n y)
    (h : ∀ p, n p = m p) (k : ∀ p, y p = z p) : Pushes shape loose x u d m z := by
  have e : n = m := funext h
  have f : y = z := funext k
  subst e; subst f; exact w

/-- If no part has to pass another, then the parts can be brought from `x` to `y`: first all
parts that have to go up, then all that have to go down. No part ever turns back. -/
theorem push_across (cx : Clear shape x) (cy : Clear shape y) (h : Side shape x y)
    (fixed : ∀ p, ¬ loose p → y p = x p) {u d : Nat} (k : ∀ p, y p - x p ≤ u ∧ x p - y p ≤ d) :
    Pushes shape loose x u d (fun p => (y p - x p).natAbs) y := by
  have free : ∀ p, y p ≠ x p → loose p := fun p ne => Classical.byContradiction (fun l => ne (fixed p l))
  have rise : ∀ i : Nat, i ≤ u → Pushes shape loose x i 0
      (fun p => (max (x p) (y p + ((i : Int) - u)) - x p).natAbs)
      (fun p => max (x p) (y p + ((i : Int) - u))) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Pushes.stop.recount (fun p => by have := k p; omega)
        (fun p => by have := k p; omega)
    | succ i ih =>
      intro hi
      refine Pushes.up (S := fun p => x p < y p + ((i : Int) + 1 - u)) (ih (by omega))
        ⟨fun p s => free p (by omega), fun p s => ?_, fun p s => ?_⟩
        (by have := (side_high cx cy h ((i + 1 : Nat) - u)).1; exact this)
        ⟨fun p s => ?_, fun p s => ?_⟩
      · simp only [if_true]; omega
      · show max (x p) _ = max (x p) _
        omega
      · dsimp only at s ⊢; omega
      · dsimp only at s ⊢; omega
  have fall : ∀ i : Nat, i ≤ d → Pushes shape loose x u i
      (fun p => (max (x p) (y p) - x p).natAbs + (max (x p) (y p) - max (y p) (x p - i)).natAbs)
      (fun p => max (y p) (x p - i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact (rise u (Nat.le_refl u)).recount (fun p => by omega)
        (fun p => by omega)
    | succ i ih =>
      intro hi
      refine Pushes.down (S := fun p => y p < x p - i) (ih (by omega))
        ⟨fun p s => free p (by omega), fun p s => ?_, fun p s => ?_⟩
        (by have := (side_high cy cx h.symm (-((i + 1 : Nat) : Int))).1; exact this)
        ⟨fun p s => ?_, fun p s => ?_⟩
      · simp only [if_false, Bool.false_eq_true]; omega
      · show max (y p) _ = max (y p) _
        omega
      · dsimp only at s ⊢; omega
      · dsimp only at s ⊢; omega
  exact (fall d (Nat.le_refl d)).recount (fun p => by have := k p; omega)
    (fun p => by have := k p; omega)

/-- The parts can be brought from `x` to `y` by pushes. -/
def Joined (shape : P → Bar Y) (loose : P → Prop) (x y : P → Int) : Prop :=
  ∃ u d n, Pushes shape loose x u d n y

/-- Which arrangements are joined. Nothing can be jammed in one direction: `x` and `y` are joined
exactly when no part has to pass another, the walls stand still, and no part has to travel
infinitely far. For finitely many parts the last condition always holds. -/
theorem joined_iff (cx : Clear shape x) :
    Joined shape loose x y ↔ Clear shape y ∧ Side shape x y ∧ (∀ p, ¬ loose p → y p = x p) ∧
      ∃ k : Nat, ∀ p, (y p - x p).natAbs ≤ k := by
  constructor
  · rintro ⟨u, d, n, w⟩
    obtain ⟨cy, s, f, k⟩ := w.keeps cx
    exact ⟨cy, s, f, u + d, fun p => by have := k p; omega⟩
  · rintro ⟨cy, s, f, k, h⟩
    exact ⟨k, k, _, push_across cx cy s f (fun p => by have := h p; omega)⟩

/-- **The exact price in pushes.** If `x` and `y` are joined at all, then `u` pushes up and `d`
pushes down are enough exactly when no part has to rise by more than `u` or fall by more than `d`.
The same pushes can be chosen so that every part moves straight to its place. -/
theorem pushes_exact (cx : Clear shape x) (j : Joined shape loose x y) (u d : Nat) :
    ((∃ n, Pushes shape loose x u d n y) ↔ ∀ p, y p - x p ≤ u ∧ x p - y p ≤ d) ∧
    ((∃ n, Pushes shape loose x u d n y) →
      Pushes shape loose x u d (fun p => (y p - x p).natAbs) y) := by
  obtain ⟨_, _, _, w⟩ := j
  obtain ⟨cy, s, f, _⟩ := w.keeps cx
  have go : (∃ n, Pushes shape loose x u d n y) → ∀ p, y p - x p ≤ u ∧ x p - y p ≤ d := by
    rintro ⟨n, v⟩ p
    have := (v.keeps cx).2.2.2 p
    omega
  exact ⟨⟨go, fun k => ⟨_, push_across cx cy s f k⟩⟩, fun h => push_across cx cy s f (go h)⟩

/-- Joined arrangements stay joined when the smaller or the larger place of every part is taken. -/
theorem joined_low_high (cx : Clear shape x) (j : Joined shape loose x y) :
    Joined shape loose x (fun p => min (x p) (y p)) ∧
    Joined shape loose x (fun p => max (x p) (y p)) := by
  obtain ⟨cy, s, f, k, h⟩ := (joined_iff cx).mp j
  have l := side_low cx cy s
  have g := side_high cx cy s 0
  simp only [Int.add_zero] at g
  refine ⟨(joined_iff cx).mpr ⟨l.1, l.2, fun p q => ?_, k, fun p => ?_⟩,
    (joined_iff cx).mpr ⟨g.1, g.2, fun p q => ?_, k, fun p => ?_⟩⟩
  · show min (x p) (y p) = x p
    have := f p q; omega
  · show (min (x p) (y p) - x p).natAbs ≤ k
    have := h p; omega
  · show max (x p) (y p) = x p
    have := f p q; omega
  · show (max (x p) (y p) - x p).natAbs ≤ k
    have := h p; omega

/-- **One direction cannot say "at least one of three".** Three pieces `a`, `b`, `c` each have an
off place and an on place, in whatever order along the line. If the three settings with exactly
one piece on are joined, then the setting with all three off is joined to them as well. The other
parts, hidden or not, are arbitrary. -/
theorem three_off {a b c : P} {off on : P → Int} {x₁ x₂ x₃ : P → Int} (c₁ : Clear shape x₁)
    (j₂ : Joined shape loose x₁ x₂) (j₃ : Joined shape loose x₁ x₃)
    (h₁ : x₁ a = on a ∧ x₁ b = off b ∧ x₁ c = off c)
    (h₂ : x₂ a = off a ∧ x₂ b = on b ∧ x₂ c = off c)
    (h₃ : x₃ a = off a ∧ x₃ b = off b ∧ x₃ c = on c) :
    ∃ x, Joined shape loose x₁ x ∧ x a = off a ∧ x b = off b ∧ x c = off c := by
  have l₂ := joined_low_high c₁ j₂
  have l₃ := joined_low_high c₁ j₃
  have l₂₃ : Joined shape loose x₁ (fun p => min (x₂ p) (x₃ p)) ∧
      Joined shape loose x₁ (fun p => max (x₂ p) (x₃ p)) := by
    obtain ⟨cy, s, f, k, h⟩ := (joined_iff c₁).mp j₂
    obtain ⟨cz, s', f', k', h'⟩ := (joined_iff c₁).mp j₃
    have l := side_low cy cz (s.symm.trans s')
    have g := side_high cy cz (s.symm.trans s') 0
    simp only [Int.add_zero] at g
    refine ⟨(joined_iff c₁).mpr ⟨l.1, s.trans l.2, fun p q => ?_, k + k', fun p => ?_⟩,
      (joined_iff c₁).mpr ⟨g.1, s.trans g.2, fun p q => ?_, k + k', fun p => ?_⟩⟩
    · show min (x₂ p) (x₃ p) = x₁ p
      have := f p q; have := f' p q; omega
    · show (min (x₂ p) (x₃ p) - x₁ p).natAbs ≤ k + k'
      have := h p; have := h' p; omega
    · show max (x₂ p) (x₃ p) = x₁ p
      have := f p q; have := f' p q; omega
    · show (max (x₂ p) (x₃ p) - x₁ p).natAbs ≤ k + k'
      have := h p; have := h' p; omega
  obtain ⟨a₁, b₁, e₁⟩ := h₁
  obtain ⟨a₂, b₂, e₂⟩ := h₂
  obtain ⟨a₃, b₃, e₃⟩ := h₃
  have low : ∀ p, off p ≤ on p → min (on p) (off p) = off p ∧ min (off p) (on p) = off p :=
    fun p h => ⟨Int.min_eq_right h, Int.min_eq_left h⟩
  have high : ∀ p, ¬ off p ≤ on p → max (on p) (off p) = off p ∧ max (off p) (on p) = off p :=
    fun p h => ⟨Int.max_eq_right (Int.le_of_lt (Int.not_le.mp h)),
      Int.max_eq_left (Int.le_of_lt (Int.not_le.mp h))⟩
  have stay : ∀ p, min (off p) (off p) = off p ∧ max (off p) (off p) = off p :=
    fun p => ⟨Int.min_eq_left (Int.le_refl _), Int.max_eq_left (Int.le_refl _)⟩
  by_cases ha : off a ≤ on a
  · by_cases hb : off b ≤ on b
    · refine ⟨_, l₂.1, ?_, ?_, ?_⟩ <;> simp only [a₁, b₁, e₁, a₂, b₂, e₂, low a ha, low b hb, stay]
    · by_cases hc : off c ≤ on c
      · refine ⟨_, l₃.1, ?_, ?_, ?_⟩ <;> simp only [a₁, b₁, e₁, a₃, b₃, e₃, low a ha, low c hc, stay]
      · refine ⟨_, l₂₃.2, ?_, ?_, ?_⟩ <;>
          simp only [a₂, b₂, e₂, a₃, b₃, e₃, high b hb, high c hc, stay]
  · by_cases hb : off b ≤ on b
    · by_cases hc : off c ≤ on c
      · refine ⟨_, l₂₃.1, ?_, ?_, ?_⟩ <;> simp only [a₂, b₂, e₂, a₃, b₃, e₃, low b hb, low c hc, stay]
      · refine ⟨_, l₃.2, ?_, ?_, ?_⟩ <;> simp only [a₁, b₁, e₁, a₃, b₃, e₃, high a ha, high c hc, stay]
    · refine ⟨_, l₂.2, ?_, ?_, ?_⟩ <;> simp only [a₁, b₁, e₁, a₂, b₂, e₂, high a ha, high b hb, stay]

/-! ### One part at a time -/

theorem Slides.recount {n m : P → Nat} (w : Slides shape loose x n y)
    (h : ∀ p, n p = m p) (k : ∀ p, y p = z p) : Slides shape loose x m z := by
  have e : n = m := funext h
  have f : y = z := funext k
  subst e; subst f; exact w

theorem Slides.keeps {n : P → Nat} (w : Slides shape loose x n y) (cx : Clear shape x) :
    Clear shape y ∧ Side shape x y ∧ ∀ p, (y p - x p).natAbs ≤ n p := by
  induction w with
  | stop => exact ⟨cx, Side.refl, fun p => by omega⟩
  | @next n m b r y z _ h cz c ih =>
    obtain ⟨cy, s, k⟩ := ih
    refine ⟨cz, s.trans (h.side cy cz), fun p => ?_⟩
    have kp := k p
    by_cases sp : p = r
    · have e := h.moved p sp; have g := c.1 p sp; cases b <;> simp at e <;> omega
    · have e := h.still p sp; have g := c.2 p sp; omega

theorem Slides.trans {n m : P → Nat} (w : Slides shape loose x n y)
    (v : Slides shape loose y m z) : Slides shape loose x (fun p => n p + m p) z := by
  induction v with
  | stop => exact w
  | @next k m b r y' z _ h cz c ih =>
    refine .next ih h cz ⟨fun p s => ?_, fun p s => ?_⟩
    · have := c.1 p s; dsimp only; omega
    · have := c.2 p s; dsimp only; omega

open Classical in
theorem Slides.symm {n : P → Nat} (w : Slides shape loose x n y) (cx : Clear shape x) :
    Slides shape loose y n x := by
  induction w with
  | stop => exact .stop
  | @next n m b r y z w h _ c ih =>
    have one : Slides shape loose z (fun q => if q = r then 1 else 0) y :=
      .next .stop h.symm (w.keeps cx).1
        ⟨fun p s => by have s' : p = r := s; simp [s'], fun p s => by have s' : p ≠ r := s; simp [s']⟩
    refine (one.trans ih).recount (fun p => ?_) (fun _ => rfl)
    by_cases sp : p = r
    · have := c.1 p sp; simp [sp] at this ⊢; omega
    · have := c.2 p sp; simp [sp] at this ⊢; omega

/-- Follow any play, but never let a part fall back and never let it pass its place in `m`. -/
theorem climb {m : P → Int} (cx : Clear shape x) (cm : Clear shape m) (sm : Side shape x m)
    (le : ∀ p, x p ≤ m p) {n : P → Nat} (w : Slides shape loose x n y) :
    ∃ j, Slides shape loose x (fun p => (j p - x p).natAbs) j ∧ Clear shape j ∧ Side shape x j ∧
      ∀ p, x p ≤ j p ∧ j p ≤ m p ∧ min (y p) (m p) ≤ j p := by
  induction w with
  | stop => exact ⟨x, Slides.stop.recount (fun p => by omega) (fun _ => rfl), cx, Side.refl,
      fun p => by have := le p; omega⟩
  | @next n k b r y z w h cz c ih =>
    obtain ⟨j, v, cj, sj, l⟩ := ih
    have sz : Side shape x z := (w.keeps cx).2.1.trans (h.side (w.keeps cx).1 cz)
    have low := side_low cz cm (sz.symm.trans sm)
    have top := side_high cj low.1 (sj.symm.trans (sz.trans low.2)) 0
    simp only [Int.add_zero] at top
    have moved : ∀ p, p ≠ r → max (j p) (min (z p) (m p)) = j p := by
      intro p ne
      have := h.still p ne; have := l p; omega
    have near : max (j r) (min (z r) (m r)) = j r ∨ max (j r) (min (z r) (m r)) = j r + 1 := by
      have e := h.moved r rfl; have := l r; cases b <;> simp at e <;> omega
    rcases near with e | e
    · refine ⟨j, v, cj, sj, fun p => ?_⟩
      have := l p
      by_cases ne : p = r
      · subst ne; omega
      · have := moved p ne; omega
    · refine ⟨fun p => max (j p) (min (z p) (m p)), ?_, top.1, sj.trans top.2, fun p => ?_⟩
      · refine .next (b := true) (p := r) v ⟨h.free, fun p s => ?_, fun p s => moved p s⟩ top.1
          ⟨fun p s => ?_, fun p s => ?_⟩
        · have s' : p = r := s
          subst s'; simpa using e
        · have s' : p = r := s
          subst s'; have := l p; dsimp only; omega
        · have := moved p s; dsimp only; rw [this]
      · have := l p; dsimp only; omega

/-- **The exact price, one part at a time.** If `y` can be reached from `x`, then it can be
reached so that every part `p` makes exactly `|y p - x p|` moves, and no play gets by with fewer
moves of any part. So no part ever has to turn back, hidden parts included. -/
theorem slides_exact (cx : Clear shape x) {n : P → Nat} (w : Slides shape loose x n y) :
    Slides shape loose x (fun p => (y p - x p).natAbs) y ∧ ∀ p, (y p - x p).natAbs ≤ n p := by
  obtain ⟨cy, s, k⟩ := w.keeps cx
  have top := side_high cx cy s 0
  simp only [Int.add_zero] at top
  obtain ⟨i, v, _, _, l⟩ := climb cx top.1 top.2 (fun p => by omega) w
  obtain ⟨j, v', _, _, l'⟩ := climb cy top.1 (s.symm.trans top.2) (fun p => by omega) (w.symm cx)
  have e : i = j := funext (fun p => by have := l p; have := l' p; omega)
  subst e
  refine ⟨(v.trans (v'.symm cy)).recount (fun p => ?_) (fun _ => rfl), k⟩
  have := l p; have := l' p; omega

/-- The moves of the parts in the list `V`, added up. -/
def total (n : P → Nat) : List P → Nat
  | [] => 0
  | p :: V => n p + total n V

theorem total_le {n m : P → Nat} (h : ∀ p, n p ≤ m p) : ∀ V, total n V ≤ total m V
  | [] => Nat.le_refl 0
  | p :: V => Nat.add_le_add (h p) (total_le h V)

/-- The same for what the player sees. `V` lists the visible parts. Between two joined
arrangements the least number of visible moves is the sum of the distances that the visible parts
have to travel. It does not depend on the places of the hidden parts. -/
theorem visible_exact (cx : Clear shape x) {n : P → Nat} (w : Slides shape loose x n y)
    (V : List P) :
    (∃ m, Slides shape loose x m y ∧ total m V = total (fun p => (y p - x p).natAbs) V) ∧
      total (fun p => (y p - x p).natAbs) V ≤ total n V :=
  ⟨⟨_, (slides_exact cx w).1, rfl⟩, total_le (slides_exact cx w).2 V⟩

end Line

end Directions

#print axioms Directions.joined_iff
#print axioms Directions.pushes_exact
#print axioms Directions.visible_exact
#print axioms Directions.three_off
