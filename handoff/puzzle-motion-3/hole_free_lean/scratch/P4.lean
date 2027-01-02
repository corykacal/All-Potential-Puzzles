
/-! ## Every simple graph with three visible bars -/

/-- **Sliding down a rank.** Every pose of `S` except `t` can move by `f` to a pose of lower rank.
It has no other neighbour of lower rank, and two neighbours of equal rank form a square with their
images. Then `S` is simple. -/
theorem simple_of_rank {A : Table X} {S : X → Prop} {t : X} (rank : X → Nat) (f : X → X) (N : Nat)
    (bound : ∀ x, S x → rank x ≤ N) (ht : S t) (low : rank t = 0)
    (zero : ∀ x, S x → rank x = 0 → x = t)
    (down : ∀ x, S x → rank x ≠ 0 → S (f x) ∧ rank (f x) < rank x ∧ A.step x (f x))
    (one : ∀ x y, S x → S y → A.step x y → rank y < rank x → f x = y)
    (flat : ∀ x y, S x → S y → A.step x y → rank x = rank y → A.square x y (f y) (f x)) :
    Simple A S := by
  have all : ∀ k, Simple A fun x => S x ∧ rank x ≤ k := by
    intro k
    induction k with
    | zero => exact .point ⟨ht, by omega⟩ fun x h => zero x h.1 (by omega)
    | succ k ih =>
      refine Simple.push ih (fun x h => ⟨h.1, by omega⟩)
        (fun x => if rank x = k + 1 then f x else x) ?_ ?_ ?_
      · intro x h
        by_cases e : rank x = k + 1
        · have := down x h.1 (by omega)
          simp only [if_pos e]
          exact ⟨this.1, by omega⟩
        · simp only [if_neg e]
          exact ⟨h.1, by omega⟩
      · intro x h
        by_cases e : rank x = k + 1
        · simp only [if_pos e]
          exact .inr (down x h.1 (by omega)).2.2
        · simp only [if_neg e]
          exact .inl trivial
      · intro x y hx hy m
        by_cases e : rank x = k + 1 <;> by_cases e' : rank y = k + 1
        · simp only [if_pos e, if_pos e']
          exact .inr (.inr (flat x y hx.1 hy.1 m (by omega)))
        · have := one x y hx.1 hy.1 m (by omega)
          simp only [if_pos e, if_neg e']
          exact .inl ⟨this, .inr trivial⟩
        · have := one y x hy.1 hx.1 (A.sym m) (by omega)
          simp only [if_neg e, if_pos e']
          exact .inl ⟨this.symm, .inl trivial⟩
        · simp only [if_neg e, if_neg e']
          exact .inr (.inl ⟨trivial, trivial⟩)
  exact (all N).congr fun x => ⟨fun h => h.1, fun h => ⟨h, bound x h⟩⟩

/-- The three visible bars. -/
inductive Bar
  | x | y | z
deriving DecidableEq

/-- The card with `n` columns and `n` rows. At `x = 0` the peg is in a row: `z` is `3j` or `3j+1`
and `y` runs. At `x = 2` it is in a column: `y` is `3i` or `3i+1` and `z` runs. The position
`x = 1` needs `y = 3i+1` and `z = 3j+1`, and this cell of the board between `y` and `z` is open
only for a mark. -/
def card (n : Nat) (mark : Nat → Nat → Prop) : Machine Bar where
  top
    | .x => 2
    | .y => 3 * n - 2
    | .z => 3 * n - 2
  ok
    | .x, .y => fun a b => a = 0 ∨ b % 3 = 1 ∨ (a = 2 ∧ b % 3 = 0)
    | .x, .z => fun a b => a = 2 ∨ b % 3 = 1 ∨ (a = 0 ∧ b % 3 = 0)
    | .y, .z => fun a b => a % 3 = 1 → b % 3 = 1 → mark (a / 3) (b / 3)
    | _, _ => fun _ _ => True

section Card

variable {n : Nat} {mark : Nat → Nat → Prop} {p q r s : Bar → Nat} {b c : Bar}

/-- The legal poses of the card. -/
structure Good (n : Nat) (mark : Nat → Nat → Prop) (p : Bar → Nat) : Prop where
  low : p .x ≤ 2 ∧ p .y ≤ 3 * n - 2 ∧ p .z ≤ 3 * n - 2
  xy : p .x = 0 ∨ p .y % 3 = 1 ∨ (p .x = 2 ∧ p .y % 3 = 0)
  xz : p .x = 2 ∨ p .z % 3 = 1 ∨ (p .x = 0 ∧ p .z % 3 = 0)
  yz : p .y % 3 = 1 → p .z % 3 = 1 → mark (p .y / 3) (p .z / 3)

theorem card_legal : (card n mark).Legal p ↔ Good n mark p := by
  constructor
  · intro h
    exact ⟨⟨h.low .x, h.low .y, h.low .z⟩, h.fit .x .y (by decide), h.fit .x .z (by decide),
      h.fit .y .z (by decide)⟩
  · intro h
    constructor
    · rintro (_ | _ | _)
      · exact h.low.1
      · exact h.low.2.1
      · exact h.low.2.2
    · rintro (_ | _ | _) (_ | _ | _) ne
      · exact absurd rfl ne
      · exact h.xy
      · exact h.xz
      · trivial
      · exact absurd rfl ne
      · exact h.yz
      · trivial
      · trivial
      · exact absurd rfl ne

/-- Rows are `(false, j)` and columns are `(true, i)`. They are joined at the marks. -/
def grid (n : Nat) (mark : Nat → Nat → Prop) : Table (Bool × Nat) where
  ok v := v.2 < n
  step u v := (u.1 = false ∧ v.1 = true ∧ mark v.2 u.2) ∨ (u.1 = true ∧ v.1 = false ∧ mark u.2 v.2)
  square _ _ _ _ := False
  sym h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inr ⟨h2, h1, h3⟩
    · exact .inl ⟨h2, h1, h3⟩
  irr h := by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [h1] at h2; exact Bool.noConfusion h2
    · rw [h1] at h2; exact Bool.noConfusion h2
  sides h := h.elim

/-- The row or column of a pose. The middle position `x = 1` counts to its row. -/
def place (p : Bar → Nat) : Bool × Nat := if p .x = 2 then (true, p .y / 3) else (false, p .z / 3)

theorem place_column (h : p .x = 2) : place p = (true, p .y / 3) := if_pos h

theorem place_row (h : p .x ≠ 2) : place p = (false, p .z / 3) := if_neg h

/-- A pose is known by its three positions. -/
theorem bar_ext (h1 : p .x = q .x) (h2 : p .y = q .y) (h3 : p .z = q .z) : p = q := by
  funext b; cases b <;> assumption

/-- What a step does to the three positions. -/
theorem slide_cases (m : Slide b p q) :
    (b = .x ∧ (q .x = p .x + 1 ∨ p .x = q .x + 1) ∧ q .y = p .y ∧ q .z = p .z) ∨
    (b = .y ∧ q .x = p .x ∧ (q .y = p .y + 1 ∨ p .y = q .y + 1) ∧ q .z = p .z) ∨
    (b = .z ∧ q .x = p .x ∧ q .y = p .y ∧ (q .z = p .z + 1 ∨ p .z = q .z + 1)) := by
  cases b with
  | x => exact .inl ⟨rfl, m.one, m.rest .y (by decide), m.rest .z (by decide)⟩
  | y => exact .inr (.inl ⟨rfl, m.rest .x (by decide), m.one, m.rest .z (by decide)⟩)
  | z => exact .inr (.inr ⟨rfl, m.rest .x (by decide), m.rest .y (by decide), m.one⟩)

/-- In a column the remainder of `y` is 0 or 1. -/
theorem Good.column (h : Good n mark p) (c : p .x = 2) : p .y % 3 ≠ 2 := by
  have := h.xy; omega

/-- In a row the remainder of `z` is 0 or 1. -/
theorem Good.row (h : Good n mark p) (c : p .x ≠ 2) : p .z % 3 ≠ 2 := by
  have := h.xz; omega

/-- The middle position of `x` needs the two cells of a mark. -/
theorem Good.middle (h : Good n mark p) (c : p .x = 1) : p .y % 3 = 1 ∧ p .z % 3 = 1 := by
  have h1 := h.xy; have h2 := h.xz
  constructor
  · omega
  · omega

/-- A step of `y` or `z` stays in its row or column. -/
theorem stay (hp : Good n mark p) (hq : Good n mark q) (m : Slide b p q) (ne : b ≠ .x) :
    place q = place p := by
  rcases slide_cases m with ⟨e, _⟩ | ⟨-, e1, e2, e3⟩ | ⟨-, e1, e2, e3⟩
  · exact absurd e ne
  · by_cases c : p .x = 2
    · have h1 := hp.column c
      have h2 := hq.column (e1.trans c)
      rw [place_column c, place_column (e1.trans c)]
      have : q .y / 3 = p .y / 3 := by omega
      rw [this]
    · rw [place_row c, place_row (by rw [e1]; exact c), e3]
  · by_cases c : p .x = 2
    · rw [place_column c, place_column (e1.trans c), e2]
    · have c' : q .x ≠ 2 := by rw [e1]; exact c
      have h1 := hp.row c
      have h2 := hq.row c'
      rw [place_row c, place_row c']
      have : q .z / 3 = p .z / 3 := by omega
      rw [this]

/-- At `x = 1` no other bar can move. -/
theorem alone (hp : Good n mark p) (hq : Good n mark q) (m : Slide b p q) (ne : b ≠ .x)
    (c : p .x = 1) : False := by
  obtain ⟨h1, h2⟩ := hp.middle c
  rcases slide_cases m with ⟨e, _⟩ | ⟨-, e1, e2, e3⟩ | ⟨-, e1, e2, e3⟩
  · exact ne e
  · have := (hq.middle (e1.trans c)).1; omega
  · have := (hq.middle (e1.trans c)).2; omega

/-- No legal square contains a step of `x`. -/
theorem no_x (hp : Good n mark p) (hq : Good n mark q) (hr : Good n mark r) (hs : Good n mark s)
    (m1 : Slide .x p q) (ne : c ≠ .x) (m2 : Slide c q r) (m3 : Slide c p s) : False := by
  have l1 := hp.low.1; have l2 := hq.low.1; have o : q .x = p .x + 1 ∨ p .x = q .x + 1 := m1.one
  have : p .x = 1 ∨ q .x = 1 := by omega
  rcases this with h | h
  · exact alone hp hs m3 ne h
  · exact alone hq hr m2 ne h

/-- A step between a row and a column is the step of `x` at a mark. -/
theorem crossing_at (hp : Good n mark p) (hq : Good n mark q) (m : Slide b p q)
    (ne : place q ≠ place p) : ((p .x = 1 ∧ q .x = 2) ∨ (p .x = 2 ∧ q .x = 1)) ∧ q .y = p .y ∧
      q .z = p .z ∧ p .y % 3 = 1 ∧ p .z % 3 = 1 ∧ mark (p .y / 3) (p .z / 3) := by
  have l1 := hp.low.1; have l2 := hq.low.1
  rcases slide_cases m with ⟨-, a1, a2, a3⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · have x2 : p .x = 2 ∨ q .x = 2 := by
      refine Classical.byContradiction fun no => ne ?_
      rw [place_row fun z => no (.inl z), place_row fun z => no (.inr z), a3]
    have both : (p .x = 1 ∧ q .x = 2) ∨ (p .x = 2 ∧ q .x = 1) := by omega
    have yz : p .y % 3 = 1 ∧ p .z % 3 = 1 := by
      rcases both with ⟨h, _⟩ | ⟨_, h⟩
      · exact hp.middle h
      · rw [← a2, ← a3]; exact hq.middle h
    exact ⟨both, a2, a3, yz.1, yz.2, hp.yz yz.1 yz.2⟩
  · exact absurd (stay hp hq m (by rw [e]; decide)) ne
  · exact absurd (stay hp hq m (by rw [e]; decide)) ne

/-- The pose with the given positions. -/
def at3 (a b c : Nat) : Bar → Nat
  | .x => a
  | .y => b
  | .z => c

theorem slide_x {a a' b c : Nat} (h : a' = a + 1 ∨ a = a' + 1) :
    Slide .x (at3 a b c) (at3 a' b c) :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

/-- Both ends of a mark. -/
theorem mark_ends {i j : Nat} (hi : i < n) (hj : j < n) (k : mark i j) {a : Nat} (h : a ≤ 2) :
    Good n mark (at3 a (3 * i + 1) (3 * j + 1)) := by
  refine ⟨⟨h, ?_, ?_⟩, .inr (.inl ?_), .inr (.inl ?_), fun _ _ => ?_⟩
  · show 3 * i + 1 ≤ 3 * n - 2; omega
  · show 3 * j + 1 ≤ 3 * n - 2; omega
  · show (3 * i + 1) % 3 = 1; omega
  · show (3 * j + 1) % 3 = 1; omega
  · show mark ((3 * i + 1) / 3) ((3 * j + 1) / 3)
    rw [show (3 * i + 1) / 3 = i by omega, show (3 * j + 1) / 3 = j by omega]
    exact k

/-- The step of one bar that lowers its position. -/
theorem lower (b : Bar) (p : Bar → Nat) (h : p b ≠ 0) : Slide b p (put b (p b - 1) p) := by
  have := put_slide (i := b) (a := p b) (b := p b - 1) (by omega) p
  rwa [put_self] at this
