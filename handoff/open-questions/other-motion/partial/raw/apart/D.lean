-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace TakeApart
open Motion

/-! ### Bars in a box with a comb -/

/-- A solid made of unit cubes. -/
abbrev Solid := Int → Int → Int → Prop

/-- What the builder has to know. There are `n` bars, `long + 1` cubes long, and the box lets them
shift lengthwise by `play` cubes. Bar `i` has one pin, `pin i` cubes from its left end, and teeth at
the places `tooth i`. The lanes in `shut` are closed at the top of the comb. -/
structure Plan (n : Nat) where
  long : Int
  play : Int
  pin : Fin n → Int
  tooth : Fin n → Int → Prop
  shut : Int → Prop
  long_pos : 1 ≤ long
  play_pos : 0 ≤ play
  pin_even : ∀ i, pin i % 2 = 0
  pin_in : ∀ i, 0 ≤ pin i ∧ pin i ≤ long
  tooth_even : ∀ i x, tooth i x → x % 2 = 0
  tooth_in : ∀ i x, tooth i x → 0 ≤ x ∧ x ≤ long

variable {n : Nat}

/-- Bar `i` at home. It lies along the first axis at the height `i`. Its pin points backward and its
teeth point forward. -/
def Plan.bar (D : Plan n) (i : Fin n) : Solid := fun x y z =>
  z = (i.val : Int) ∧ ((y = 0 ∧ 0 ≤ x ∧ x ≤ D.long) ∨ (y = -1 ∧ x = D.pin i) ∨
    (y = 1 ∧ D.tooth i x))

/-- The box without the stops of the closed lanes. It has a floor, four side walls, a roof over the
back half and two rows of upright slats, one in front of the bars and one behind the shaft. -/
def Plan.shell (D : Plan n) : Solid := fun x y z =>
  -1 ≤ x ∧ x ≤ D.long + D.play + 1 ∧ -5 ≤ y ∧ y ≤ 4 ∧ -2 ≤ z ∧ z ≤ n ∧
  (x = -1 ∨ x = D.long + D.play + 1 ∨ y = -5 ∨ y = 4 ∨ z = -2 ∨ (z = n ∧ y ≤ 0) ∨
    (y = 1 ∧ 0 ≤ z ∧ x % 2 = 1) ∨ (y = 3 ∧ x % 2 = 1))

/-- The box. A closed lane has a stop at the top. -/
def Plan.box (D : Plan n) : Solid := fun x y z =>
  D.shell x y z ∨ (y = 1 ∧ z = n ∧ 0 ≤ x ∧ x ≤ D.long + D.play ∧ D.shut x)

/-- Bar `j` has room after a shift by `(a, b, c)`. It meets neither the box nor a bar at home. The
bars that are out in `S` don't count. -/
def Plan.Room (D : Plan n) (S : Out (Fin n)) (j : Fin n) (a b c : Int) : Prop :=
  ∀ x y z, D.bar j (x - a) (y - b) (z - c) →
    ¬ D.box x y z ∧ ∀ i, i ≠ j → S i = false → ¬ D.bar i x y z

/-- The places that bar `j` reaches from home by sliding one cube at a time along the three axes,
while all other bars stay where they are. -/
inductive Plan.Reach (D : Plan n) (S : Out (Fin n)) (j : Fin n) : Int → Int → Int → Prop
  | home : D.Reach S j 0 0 0
  | slide {a b c a' b' c'} : D.Reach S j a b c →
      (((a' = a + 1 ∨ a' = a - 1) ∧ b' = b ∧ c' = c) ∨
       (a' = a ∧ (b' = b + 1 ∨ b' = b - 1) ∧ c' = c) ∨
       (a' = a ∧ b' = b ∧ (c' = c + 1 ∨ c' = c - 1))) →
      D.Room S j a' b' c' → D.Reach S j a' b' c'

/-- Bar `j` can be brought out. It reaches a place where all of it is above the box. -/
def Plan.Leaves (D : Plan n) (S : Out (Fin n)) (j : Fin n) : Prop :=
  ∃ a b c, D.Reach S j a b c ∧ ∀ x y z, D.bar j (x - a) (y - b) (z - c) → (n : Int) < z

/-- The box as a mechanism. The house rule is that the player brings a bar all the way out, or all
the way home, before touching the next one. A bar goes home on the way on which it came out. -/
def Plan.mech (D : Plan n) : Mech (Out (Fin n)) where
  State := Out (Fin n)
  step S S' := ∃ j, Differ j S S' ∧ D.Leaves S j
  look := id

/-- A lane through which bar `j` can leave. -/
def Plan.Lane (D : Plan n) (S : Out (Fin n)) (j : Fin n) (s : Int) : Prop :=
  0 ≤ s ∧ s ≤ D.play ∧ s % 2 = 0 ∧ ¬ D.shut (D.pin j + s) ∧
    ∀ i, i ≠ j → S i = false → ¬ D.tooth i (D.pin j + s)

section geometry

variable {D : Plan n} {S : Out (Fin n)} {j : Fin n}

/-- What the free places of a bar look like inside the box. It is in the back half, or on the
floor, or in the shaft. In the shaft its pin is in a lane without teeth up to this height. -/
def Plan.Inside (D : Plan n) (S : Out (Fin n)) (j : Fin n) (a b c : Int) : Prop :=
  0 ≤ a ∧ a ≤ D.play ∧ -1 ≤ j.val + c ∧ j.val + c ≤ n ∧
  ((-3 ≤ b ∧ b ≤ 0 ∧ j.val + c ≤ n - 1) ∨ (j.val + c = -1 ∧ -3 ≤ b ∧ b ≤ 2) ∨
   (b = 2 ∧ 0 ≤ j.val + c ∧ a % 2 = 0 ∧ (j.val + c = n → ¬ D.shut (D.pin j + a)) ∧
     ∀ i : Fin n, i ≠ j → S i = false → (i.val : Int) ≤ j.val + c → ¬ D.tooth i (D.pin j + a)))

/-- What the walls say about a place where a bar has room. -/
theorem walls {a b c : Int} (room : D.Room S j a b c) (b0 : -4 ≤ b) (b1 : b ≤ 3)
    (c0 : -2 ≤ j.val + c) (c1 : j.val + c ≤ n) :
    0 ≤ a ∨ a < -1 := by
  refine Classical.byContradiction fun h => ?_
  refine (room a b (j.val + c) ⟨by omega, .inl ⟨by omega, by omega, ?_⟩⟩).1
    (.inl ⟨by omega, ?_, by omega, by omega, c0, c1, .inl (by omega)⟩)
  · have := D.long_pos; omega
  · have := D.long_pos; have := D.play_pos; omega

theorem walls' {a b c : Int} (room : D.Room S j a b c) (b0 : -4 ≤ b) (b1 : b ≤ 3)
    (c0 : -2 ≤ j.val + c) (c1 : j.val + c ≤ n) (a0 : 0 ≤ a) :
    a ≠ D.play + 1 ∧ (a ≤ D.play → j.val + c ≠ -2 ∧ b ≠ -4 ∧ ¬ (j.val + c = n ∧ b ≤ 0) ∧
      ¬ (b = 1 ∧ 0 ≤ j.val + c) ∧ b ≠ 3 ∧ (b = 2 → 0 ≤ j.val + c → a % 2 = 0)) := by
  have l1 := D.long_pos
  have p0 := D.play_pos
  have pe := D.pin_even j
  have pin := D.pin_in j
  have cell : ∀ t, 0 ≤ t → t ≤ D.long → ¬ D.shell (t + a) b (j.val + c) := fun t t0 t1 x =>
    (room (t + a) b (j.val + c) ⟨by omega, .inl (by omega)⟩).1 (.inl x)
  have tip : ¬ D.shell (D.pin j + a) (b - 1) (j.val + c) := fun x =>
    (room (D.pin j + a) (b - 1) (j.val + c) ⟨by omega, .inr (.inl (by omega))⟩).1 (.inl x)
  refine ⟨fun e => cell D.long (by omega) (by omega)
    ⟨by omega, by omega, by omega, by omega, c0, c1, .inr (.inl (by omega))⟩, fun a1 => ?_⟩
  have odd : ∃ t, 0 ≤ t ∧ t ≤ D.long ∧ (t + a) % 2 = 1 := by
    by_cases o : a % 2 = 1
    · exact ⟨0, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  obtain ⟨t, t0, t1, ot⟩ := odd
  refine ⟨fun e => cell 0 (by omega) (by omega)
      ⟨by omega, by omega, by omega, by omega, c0, c1, .inr (.inr (.inr (.inr (.inl e))))⟩,
    fun e => tip ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inl (by omega)))⟩,
    fun e => cell 0 (by omega) (by omega) ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inr (.inr (.inr (.inl e)))))⟩,
    fun e => cell t t0 t1 ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e.1, e.2, ot⟩))))))⟩,
    fun e => cell t t0 t1 ⟨by omega, by omega, by omega, by omega, c0, c1,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e, ot⟩))))))⟩,
    fun e z => Classical.byContradiction fun o => tip ⟨by omega, by omega, by omega, by omega,
      c0, c1, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, z, by omega⟩))))))⟩⟩

set_option maxHeartbeats 1000000 in
/-- A bar that is still inside either stays inside or has found a free lane. -/
theorem inside_step {a b c a' b' c' : Int} (h : D.Inside S j a b c)
    (near : ((a' = a + 1 ∨ a' = a - 1) ∧ b' = b ∧ c' = c) ∨
       (a' = a ∧ (b' = b + 1 ∨ b' = b - 1) ∧ c' = c) ∨
       (a' = a ∧ b' = b ∧ (c' = c + 1 ∨ c' = c - 1)))
    (room : D.Room S j a' b' c') : D.Inside S j a' b' c' ∨ ∃ s, D.Lane S j s := by
  have jn := j.isLt
  have l1 := D.long_pos
  have p0 := D.play_pos
  have pin := D.pin_in j
  have tip := room (D.pin j + a') (b' - 1) (j.val + c') ⟨by omega, .inr (.inl (by omega))⟩
  by_cases old : b = 2 ∧ 0 ≤ j.val + c
  · obtain ⟨b2, z0⟩ := old
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h5 : a % 2 = 0 ∧ (j.val + c = n → ¬ D.shut (D.pin j + a)) ∧
        ∀ i : Fin n, i ≠ j → S i = false → (i.val : Int) ≤ j.val + c →
          ¬ D.tooth i (D.pin j + a) := by
      rcases h5 with h5 | h5 | h5
      · omega
      · omega
      · exact h5.2.2
    obtain ⟨even, h6, h7⟩ := h5
    by_cases top : j.val + c = n
    · exact .inr ⟨a, h1, h2, even, h6 top, fun i ne o => h7 i ne o (by omega)⟩
    · have bounds : -4 ≤ b' ∧ b' ≤ 3 ∧ -2 ≤ j.val + c' ∧ j.val + c' ≤ n := by omega
      obtain ⟨b0, b1, c0, c1⟩ := bounds
      have w := walls room b0 b1 c0 c1
      have a0 : 0 ≤ a' := by omega
      obtain ⟨w1, w2⟩ := walls' room b0 b1 c0 c1 a0
      have a1 : a' ≤ D.play := by omega
      obtain ⟨w3, w4, w5, w6, w7, w8⟩ := w2 a1
      have both : a' = a ∧ b' = b := by
        clear w w1 w2 w3 w4 w5 tip pin jn a0 a1 b0 b1 c0 c1 top
        rcases near with ⟨q, r, t⟩ | ⟨q, r, t⟩ | ⟨q, r, t⟩
        · have := w8 (r.trans b2) (by rw [t]; exact z0)
          omega
        · rcases r with r | r
          · exact absurd (by omega) w7
          · exact absurd ⟨by omega, by rw [t]; exact z0⟩ w6
        · exact ⟨q, r⟩
      obtain ⟨aa, bb⟩ := both
      clear w w1 w2 w3 w4 w5 w6 w7 w8
      subst aa; subst bb; subst b2
      refine .inl ⟨h1, h2, by omega, by omega, ?_⟩
      by_cases low : j.val + c' = -1
      · exact .inr (.inl (by omega))
      · refine .inr (.inr ⟨rfl, by omega, even, fun e sh => tip.1 (.inr ?_), fun i ne o le t => ?_⟩)
        · exact ⟨by omega, e, by omega, by omega, sh⟩
        · by_cases eq : (i.val : Int) = j.val + c'
          · exact tip.2 i ne o ⟨eq.symm, .inr (.inr ⟨by omega, t⟩)⟩
          · exact h7 i ne o (by omega) t
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h5 : (-3 ≤ b ∧ b ≤ 0 ∧ j.val + c ≤ n - 1) ∨ (j.val + c = -1 ∧ -3 ≤ b ∧ b ≤ 2) := by
      rcases h5 with h5 | h5 | h5
      · exact .inl h5
      · exact .inr h5
      · exact absurd ⟨h5.1, h5.2.1⟩ old
    clear old
    have bounds : -4 ≤ b' ∧ b' ≤ 3 ∧ -2 ≤ j.val + c' ∧ j.val + c' ≤ n := by omega
    obtain ⟨b0, b1, c0, c1⟩ := bounds
    have w := walls room b0 b1 c0 c1
    have a0 : 0 ≤ a' := by omega
    obtain ⟨w1, w2⟩ := walls' room b0 b1 c0 c1 a0
    have a1 : a' ≤ D.play := by omega
    obtain ⟨w3, w4, w5, w6, w7, w8⟩ := w2 a1
    by_cases new : b' = 2 ∧ 0 ≤ j.val + c'
    · obtain ⟨b2, z0⟩ := new
      subst b2
      refine .inl ⟨by omega, by omega, by omega, by omega, .inr (.inr ⟨rfl, z0, by omega,
        fun e sh => tip.1 (.inr ?_), fun i ne o le t => ?_⟩)⟩
      · exact ⟨by omega, e, by omega, by omega, sh⟩
      · exact tip.2 i ne o ⟨by omega, .inr (.inr ⟨by omega, t⟩)⟩
    · clear tip room
      refine .inl ⟨by omega, by omega, by omega, by omega, ?_⟩
      have : (-3 ≤ b' ∧ b' ≤ 0 ∧ j.val + c' ≤ n - 1) ∨
          (j.val + c' = -1 ∧ -3 ≤ b' ∧ b' ≤ 2) := by omega
      exact this.imp id .inl

theorem lane_of_leaves (h : D.Leaves S j) : ∃ s, D.Lane S j s := by
  obtain ⟨a, b, c, r, above⟩ := h
  have jn := j.isLt
  have key : D.Inside S j a b c ∨ ∃ s, D.Lane S j s := by
    induction r with
    | home =>
      have := D.play_pos
      exact .inl ⟨by omega, by omega, by omega, by omega, .inl (by omega)⟩
    | slide _ near room ih =>
      -- the induction does not use that the last place is above the box
      rename_i r'
      have gen : ∀ {a b c}, D.Reach S j a b c → D.Inside S j a b c ∨ ∃ s, D.Lane S j s := by
        intro a b c r
        induction r with
        | home =>
          have := D.play_pos
          exact .inl ⟨by omega, by omega, by omega, by omega, .inl (by omega)⟩
        | slide _ near room ih =>
          rcases ih with h | h
          · exact inside_step h near room
          · exact .inr h
      exact gen (.slide r' near room)
  rcases key with h | h
  · have := above a b (j.val + c) ⟨by omega, .inl ⟨by omega, by omega, by
      have := D.long_pos; omega⟩⟩
    have := h.2.2.2.1
    omega
  · exact h

/-- Going along a line. -/
theorem along (P : Int → Prop) (C : Int → Prop) (up : ∀ t, P t → C (t + 1) → P (t + 1))
    (down : ∀ t, P t → C (t - 1) → P (t - 1)) {a b : Int} (start : P a)
    (ok : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → C t) : P b := by
  have hi : ∀ k : Nat, a + k ≤ b → P (a + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using start
    | succ k ih =>
      intro le
      have := up (a + k) (ih (by omega)) (ok _ (.inl (by omega)))
      have e : a + ((k + 1 : Nat) : Int) = a + k + 1 := by omega
      rw [e]; exact this
  have lo : ∀ k : Nat, b ≤ a - k → P (a - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using start
    | succ k ih =>
      intro le
      have := down (a - k) (ih (by omega)) (ok _ (.inr (by omega)))
      have e : a - ((k + 1 : Nat) : Int) = a - k - 1 := by omega
      rw [e]; exact this
  by_cases h : a ≤ b
  · have := Int.toNat_of_nonneg (show 0 ≤ b - a by omega)
    have := hi (b - a).toNat (by omega)
    have e : a + ((b - a).toNat : Int) = b := by omega
    rwa [e] at this
  · have := Int.toNat_of_nonneg (show 0 ≤ a - b by omega)
    have := lo (a - b).toNat (by omega)
    have e : a - ((a - b).toNat : Int) = b := by omega
    rwa [e] at this

/-- Where a bar has room. -/
theorem room_of {a b c : Int} (a0 : 0 ≤ a) (a1 : a ≤ D.play)
    (h : (a = 0 ∧ c = 0 ∧ -3 ≤ b ∧ b ≤ 0) ∨ (b = -3 ∧ -1 ≤ j.val + c ∧ j.val + c ≤ j.val) ∨
      (a % 2 = 0 ∧ -3 ≤ b ∧ b ≤ 2 ∧ j.val + c = -1) ∨
      (b = 2 ∧ -1 ≤ j.val + c ∧ D.Lane S j a)) : D.Room S j a b c := by
  intro x y z ⟨hz, hc⟩
  have jn := j.isLt
  have pe := D.pin_even j
  have pin := D.pin_in j
  -- the cube is part of the bar, the pin or a tooth
  have hc : (y = b ∧ 0 ≤ x - a ∧ x - a ≤ D.long) ∨ (y = b - 1 ∧ x = D.pin j + a) ∨
      (y = b + 1 ∧ (x - a) % 2 = 0 ∧ 0 ≤ x - a ∧ x - a ≤ D.long) := by
    rcases hc with h | h | h
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · have h1 := D.tooth_even j _ h.2
      have h2 := D.tooth_in j _ h.2
      exact .inr (.inr (by omega))
  constructor
  · intro hb
    rcases hb with hb | ⟨y1, zn, _, _, sh⟩
    · unfold Plan.shell at hb
      rcases h with h | h | h | ⟨h1, h2, h3⟩
      · omega
      · omega
      · omega
      · have := h3.2.2.1
        omega
    · rcases h with h | h | h | ⟨h1, h2, h3⟩
      · omega
      · omega
      · omega
      · refine h3.2.2.2.1 ?_
        have : x = D.pin j + a := by omega
        rwa [← this]
  · intro i ne o ⟨hz', hi⟩
    have ne' : (i.val : Int) ≠ j.val := fun e => ne (Fin.ext (by omega))
    have pi := D.pin_in i
    have hi' : (y = 0 ∧ 0 ≤ x) ∨ y = -1 ∨ (y = 1 ∧ D.tooth i x) := by
      rcases hi with h | h | h
      · exact .inl ⟨h.1, h.2.1⟩
      · exact .inr (.inl h.1)
      · exact .inr (.inr h)
    have hi2 : -1 ≤ y ∧ y ≤ 1 := by
      rcases hi' with h | h | h <;> omega
    rcases h with h | h | h | ⟨h1, h2, h3⟩
    · omega
    · omega
    · omega
    · have y1 : y = 1 ∧ x = D.pin j + a := by omega
      rcases hi' with h | h | h
      · omega
      · omega
      · exact h3.2.2.2.2 i ne o (y1.2 ▸ h.2)

theorem leaves_of_lane {s : Int} (h : D.Lane S j s) : D.Leaves S j := by
  have jn := j.isLt
  have s0 := h.1
  have s1 := h.2.1
  have se := h.2.2.1
  have l1 := D.play_pos
  have back : D.Reach S j 0 (-3) 0 :=
    along (fun t => D.Reach S j 0 t 0) (fun t => D.Room S j 0 t 0)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) .home
      fun t ht => room_of (by omega) (by omega) (.inl (by omega))
  have side : D.Reach S j s (-3) 0 :=
    along (fun t => D.Reach S j t (-3) 0) (fun t => D.Room S j t (-3) 0)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) back
      fun t ht => room_of (by omega) (by omega) (.inr (.inl (by omega)))
  have down : D.Reach S j s (-3) (-1 - j.val) :=
    along (fun t => D.Reach S j s (-3) t) (fun t => D.Room S j s (-3) t)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) side
      fun t ht => room_of (by omega) (by omega) (.inr (.inl (by omega)))
  have front : D.Reach S j s 2 (-1 - j.val) :=
    along (fun t => D.Reach S j s t (-1 - j.val)) (fun t => D.Room S j s t (-1 - j.val))
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) down
      fun t ht => room_of (by omega) (by omega) (.inr (.inr (.inl (by omega))))
  have up : D.Reach S j s 2 (n + 1 - j.val) :=
    along (fun t => D.Reach S j s 2 t) (fun t => D.Room S j s 2 t)
      (fun _ r c => .slide r (by omega) c) (fun _ r c => .slide r (by omega) c) front
      fun t ht => room_of (by omega) (by omega) (.inr (.inr (.inr ⟨rfl, by omega, h⟩)))
  exact ⟨_, _, _, up, fun x y z hz => by have := hz.1; omega⟩

/-- **A bar can come out exactly when one of its lanes is free.** -/
theorem leaves_iff : D.Leaves S j ↔ ∃ s, D.Lane S j s :=
  ⟨lane_of_leaves, fun ⟨_, h⟩ => leaves_of_lane h⟩

/-- With all bars at home nothing overlaps. -/
theorem home_room : D.Room S j 0 0 0 :=
  room_of (Int.le_refl _) D.play_pos (.inl (by omega))

end geometry

end TakeApart
