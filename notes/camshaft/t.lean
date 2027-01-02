-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
namespace OneKey
section Puzzles
variable {V : Type}
def OneMove (x y : V → Bool) : Prop := ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j
inductive Route (R : (V → Bool) → Prop) (x : V → Bool) : Nat → (V → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k : Nat} {y z : V → Bool} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z
def Differ (m : Nat) (x y : V → Bool) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = m ∧ ∀ i, i ∈ l ↔ y i ≠ x i
end Puzzles
abbrev Cells := Int → Int → Int → Prop
structure Place where
  x : Int
  y : Int
  z : Int
inductive Axis
  | x | y | z
  deriving DecidableEq
def Place.slide (p : Place) (a : Axis) (t : Int) : Place :=
  match a with
  | .x => ⟨p.x + t, p.y, p.z⟩
  | .y => ⟨p.x, p.y + t, p.z⟩
  | .z => ⟨p.x, p.y, p.z + t⟩

/-! ## Long pushes: what the cams say -/

section Cams

variable {V : Type} {R : (V → Bool) → Prop} {c : (V → Bool) → Int} {L : Int}

/-- Numbers for the positions. Different positions have different numbers. Pushing in more pieces
never makes the number smaller. -/
structure Numbers (c : (V → Bool) → Int) : Prop where
  inj : ∀ {x y}, c x = c y → x = y
  mono : ∀ {x y}, (∀ i, x i = true → y i = true) → c x ≤ c y
  zero : c (fun _ => false) = 0

/-- The position `y` is the position `x` with the piece `i` pulled out. -/
structure Drop (i : V) (x y : V → Bool) : Prop where
  before : x i = true
  after : y i = false
  rest : ∀ j, j ≠ i → y j = x j

/-- The key stands in the row of `x` and in the column of `y`, and the piece `i` leads from one to
the other. -/
structure Gate (R : (V → Bool) → Prop) (c : (V → Bool) → Int) (i : V) (Y Z : Int)
    (x y : V → Bool) : Prop where
  big : R x
  small : R y
  row : Y = 2 * c x
  col : Z = 2 * c y
  drop : Drop i x y

/-- The key stands in row `Y` and column `Z`, and it is `d` cells ahead of plate `i`. The cams leave
room for the plate exactly when this holds. Rows and columns with even numbers belong to the allowed
positions. For a plate at one of its ends, the first layer of the key reads the row and the second
layer reads the column. At a gate the plate can pass from one end to the other. -/
def Open (R : (V → Bool) → Prop) (c : (V → Bool) → Int) (L : Int) (i : V) (d Y Z : Int) : Prop :=
  Z ≤ Y ∧
    ((d = 0 ∧ ∃ x, R x ∧ Y = 2 * c x ∧ x i = false) ∨
     (d = -L ∧ ∃ x, R x ∧ Y = 2 * c x ∧ x i = true) ∨
     (d = 1 ∧ ∃ y, R y ∧ Z = 2 * c y ∧ y i = false) ∨
     (d = 1 - L ∧ ∃ y, R y ∧ Z = 2 * c y ∧ y i = true) ∨
     (-L < d ∧ d < 1 ∧ ∃ x y, Gate R c i Y Z x y))

/-- Plates pushed in by `s` cells and a key at `h` that the cams allow. -/
structure Stand (R : (V → Bool) → Prop) (c : (V → Bool) → Int) (L : Int) (s : V → Int) (h : Place) :
    Prop where
  between : ∀ i, 0 ≤ s i ∧ s i ≤ L
  layer : h.x = 0 ∨ h.x = 1
  low : 0 ≤ h.y ∧ 0 ≤ h.z
  high : h.y ≤ 2 * c (fun _ => true) ∧ h.z ≤ 2 * c (fun _ => true)
  cams : ∀ i, Open R c L i (h.x - s i) h.y h.z

theorem Gate.unique (num : Numbers c) {i j : V} {Y Z : Int} {x y x' y' : V → Bool}
    (g : Gate R c i Y Z x y) (g' : Gate R c j Y Z x' y') : i = j ∧ x = x' ∧ y = y' := by
  have ex : x = x' := num.inj (by have := g.row; have := g'.row; omega)
  have ey : y = y' := num.inj (by have := g.col; have := g'.col; omega)
  refine ⟨Classical.byContradiction fun ij => ?_, ex, ey⟩
  have a := g.drop.rest j (Ne.symm ij)
  rw [ex, ey, g'.drop.before, g'.drop.after] at a
  cases a

variable {s s' : V → Int} {h h' : Place} {i : V} {m x y : V → Bool}

/-! In the first layer a plate at an end reads the row, and in the second layer the column. -/

theorem Stand.row_out (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L) (h0 : h.x = 0)
    (hs : s i = 0) (e : h.y = 2 * c x) : x i = false ∨ ∃ y, Gate R c i h.y h.z x y := by
  obtain ⟨_, ⟨_, x', _, e', o⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, _, x', y, g⟩⟩ := st.cams i
  · obtain rfl : x = x' := num.inj (by omega)
    exact Or.inl o
  · omega
  · omega
  · omega
  · obtain rfl : x = x' := num.inj (by have := g.row; omega)
    exact Or.inr ⟨y, g⟩

theorem Stand.row_in (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L) (h0 : h.x = 0)
    (hs : s i = L) (e : h.y = 2 * c x) : x i = true := by
  obtain ⟨_, ⟨d, _⟩ | ⟨_, x', _, e', o⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨d, _⟩⟩ := st.cams i
  · omega
  · obtain rfl : x = x' := num.inj (by omega)
    exact o
  all_goals omega

theorem Stand.row_mid (st : Stand R c L s h) (h0 : h.x = 0) (hs : 0 < s i ∧ s i < L) :
    ∃ y, R y ∧ h.z = 2 * c y ∧ (y i = true ∨ ∃ x, Gate R c i h.y h.z x y) := by
  obtain ⟨_, ⟨d, _⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, y, r, e, o⟩ | ⟨_, _, x, y, g⟩⟩ := st.cams i
  · omega
  · omega
  · omega
  · exact ⟨y, r, e, Or.inl o⟩
  · exact ⟨y, g.small, g.col, Or.inr ⟨x, g⟩⟩

theorem Stand.col_out (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L) (h1 : h.x = 1)
    (hs : s i = 0) (e : h.z = 2 * c y) : y i = false := by
  obtain ⟨_, ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, y', _, e', o⟩ | ⟨d, _⟩ | ⟨_, d, _⟩⟩ := st.cams i
  · omega
  · omega
  · obtain rfl : y = y' := num.inj (by omega)
    exact o
  all_goals omega

theorem Stand.col_in (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L) (h1 : h.x = 1)
    (hs : s i = L) (e : h.z = 2 * c y) : y i = true ∨ ∃ x, Gate R c i h.y h.z x y := by
  obtain ⟨_, ⟨d, _⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, y', _, e', o⟩ | ⟨_, _, x, y', g⟩⟩ := st.cams i
  · omega
  · omega
  · omega
  · obtain rfl : y = y' := num.inj (by omega)
    exact Or.inl o
  · obtain rfl : y = y' := num.inj (by have := g.col; omega)
    exact Or.inr ⟨x, g⟩

theorem Stand.col_mid (st : Stand R c L s h) (h1 : h.x = 1) (hs : 0 < s i ∧ s i < L) :
    ∃ x, R x ∧ h.y = 2 * c x ∧ (x i = false ∨ ∃ y, Gate R c i h.y h.z x y) := by
  obtain ⟨_, ⟨_, x, r, e, o⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, _, x, y, g⟩⟩ := st.cams i
  · exact ⟨x, r, e, Or.inl o⟩
  · omega
  · omega
  · omega
  · exact ⟨x, g.big, g.row, Or.inr ⟨y, g⟩⟩

/-- In the first layer the key always stands in the row of an allowed position. -/
theorem Stand.row (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L) (i0 : V) (h0 : h.x = 0) :
    ∃ x, R x ∧ h.y = 2 * c x := by
  by_cases all : ∀ i, 0 < s i ∧ s i < L
  · by_cases g : ∃ i x y, Gate R c i h.y h.z x y
    · obtain ⟨_, x, _, g⟩ := g
      exact ⟨x, g.big, g.row⟩
    · obtain ⟨y, ry, e, _⟩ := st.row_mid h0 (all i0)
      have full : y = fun _ => true := by
        funext i
        obtain ⟨y', _, e', o⟩ := st.row_mid h0 (all i)
        obtain rfl : y = y' := num.inj (by omega)
        exact o.elim id fun ⟨x, g'⟩ => (g ⟨_, _, _, g'⟩).elim
      refine ⟨y, ry, ?_⟩
      have a := (st.cams i0).1
      have b := st.high.1
      rw [← full] at b
      omega
  · obtain ⟨i, hi⟩ := Classical.not_forall.1 all
    have b := st.between i
    obtain ⟨_, ⟨_, x, r, e, _⟩ | ⟨_, x, r, e, _⟩ | ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, _, x, _, g⟩⟩ := st.cams i
    · exact ⟨x, r, e⟩
    · exact ⟨x, r, e⟩
    · omega
    · omega
    · exact ⟨x, g.big, g.row⟩

/-- In the second layer it always stands in the column of an allowed position. -/
theorem Stand.col (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L) (i0 : V) (h1 : h.x = 1) :
    ∃ y, R y ∧ h.z = 2 * c y := by
  by_cases all : ∀ i, 0 < s i ∧ s i < L
  · by_cases g : ∃ i x y, Gate R c i h.y h.z x y
    · obtain ⟨_, _, y, g⟩ := g
      exact ⟨y, g.small, g.col⟩
    · obtain ⟨x, rx, e, _⟩ := st.col_mid h1 (all i0)
      have none : x = fun _ => false := by
        funext i
        obtain ⟨x', _, e', o⟩ := st.col_mid h1 (all i)
        obtain rfl : x = x' := num.inj (by omega)
        exact o.elim id fun ⟨y, g'⟩ => (g ⟨_, _, _, g'⟩).elim
      refine ⟨x, rx, ?_⟩
      have a := (st.cams i0).1
      have b := st.low.2
      have z := num.zero
      rw [← none] at z
      omega
  · obtain ⟨i, hi⟩ := Classical.not_forall.1 all
    have b := st.between i
    obtain ⟨_, ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, y, r, e, _⟩ | ⟨_, y, r, e, _⟩ | ⟨_, _, _, y, g⟩⟩ := st.cams i
    · omega
    · omega
    · exact ⟨y, r, e⟩
    · exact ⟨y, r, e⟩
    · exact ⟨y, g.small, g.col⟩

/-- Every plate at an end shows what the position `m` says. -/
def Reads (L : Int) (m : V → Bool) (s : V → Int) (j : V) : Prop :=
  (s j = 0 → m j = false) ∧ (s j = L → m j = true)

/-- At a gate all other plates show the same piece of both positions. -/
theorem Gate.reads (g : Gate R c i h.y h.z x y) (num : Numbers c) (hL : 2 ≤ L)
    (st : Stand R c L s h) {j : V} (ji : j ≠ i) : Reads L x s j := by
  have e := g.drop.rest j ji
  rcases st.layer with h0 | h1
  · refine ⟨fun hs => (st.row_out num hL h0 hs g.row).elim id fun ⟨_, g'⟩ => ?_,
      fun hs => st.row_in num hL h0 hs g.row⟩
    exact (ji (g'.unique num g).1).elim
  · refine ⟨fun hs => e ▸ st.col_out num hL h1 hs g.col, fun hs =>
      (st.col_in num hL h1 hs g.col).elim (fun a => e ▸ a) fun ⟨_, g'⟩ => ?_⟩
    exact (ji (g'.unique num g).1).elim

/-- Away from all gates every plate reads the row in the first layer. -/
theorem Stand.row_reads (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L)
    (no : ¬ ∃ i x y, Gate R c i h.y h.z x y) (h0 : h.x = 0) (e : h.y = 2 * c x) (j : V) :
    Reads L x s j :=
  ⟨fun hs => (st.row_out num hL h0 hs e).elim id fun ⟨_, g⟩ => (no ⟨_, _, _, g⟩).elim,
    fun hs => st.row_in num hL h0 hs e⟩

/-- Away from all gates every plate reads the column in the second layer. -/
theorem Stand.col_reads (st : Stand R c L s h) (num : Numbers c) (hL : 2 ≤ L)
    (no : ¬ ∃ i x y, Gate R c i h.y h.z x y) (h1 : h.x = 1) (e : h.z = 2 * c y) (j : V) :
    Reads L y s j :=
  ⟨fun hs => st.col_out num hL h1 hs e,
    fun hs => (st.col_in num hL h1 hs e).elim id fun ⟨_, g⟩ => (no ⟨_, _, _, g⟩).elim⟩

/-- The box shows the position `m`, and the key stands in its row, in its column or at a gate. -/
def At (R : (V → Bool) → Prop) (c : (V → Bool) → Int) (m : V → Bool) (h : Place) : Prop :=
  (h.x = 0 ∧ h.y = 2 * c m) ∨ (h.x = 1 ∧ h.z = 2 * c m) ∨
    ∃ i x y, Gate R c i h.y h.z x y ∧ (m = x ∨ m = y)

/-- What stays true during every play. -/
structure Knows (R : (V → Bool) → Prop) (c : (V → Bool) → Int) (L : Int) (m : V → Bool)
    (s : V → Int) (h : Place) : Prop where
  allowed : R m
  place : At R c m h
  reads : ∀ j, Reads L m s j

/-- The position that the box shows. A plate between its two ends still counts as being at the end
where it was last. -/
def shows (stroke : V → Int) (m : V → Bool) (s : V → Int) (i : V) : Bool :=
  if s i = 0 then false else if s i = stroke i then true else m i

theorem shows_same (r : ∀ j, Reads L m s j) : shows (fun _ => L) m s = m := by
  funext j
  simp only [shows]
  split
  · exact ((r j).1 (by assumption)).symm
  · split
    · exact ((r j).2 (by assumption)).symm
    · rfl

theorem shows_reads (hL : 2 ≤ L) (j : V) : Reads L (shows (fun _ => L) m s) s j := by
  constructor
  · intro e
    simp only [shows, e, if_true]
  · intro e
    have : ¬ L = 0 := by omega
    simp only [shows, e, this, if_true, if_false]

/-- A plate that reads `m` keeps its piece. -/
theorem shows_keeps {j : V} (r : Reads L m s j) : shows (fun _ => L) m s j = m j := by
  simp only [shows]
  split
  · exact (r.1 (by assumption)).symm
  · split
    · exact (r.2 (by assumption)).symm
    · rfl

/-- The key slides across the shaft. No plate moves. -/
theorem Stand.turn (num : Numbers c) (hL : 2 ≤ L) (i0 : V) (st : Stand R c L s h)
    (st' : Stand R c L s h') (k : Knows R c L m s h) (ex : h'.x = h.x)
    (one : (h'.y = h.y ∧ (h'.z = h.z + 1 ∨ h'.z = h.z - 1)) ∨
      (h'.z = h.z ∧ (h'.y = h.y + 1 ∨ h'.y = h.y - 1))) : At R c m h' := by
  rcases st.layer with h0 | h1
  · obtain ⟨x, _, e⟩ := st.row num hL i0 h0
    obtain ⟨x', _, e'⟩ := st'.row num hL i0 (by omega)
    have same : h'.y = h.y := by omega
    rcases k.place with ⟨_, e1⟩ | ⟨e1, _⟩ | ⟨i, x, y, g, rfl | rfl⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
    · exact Or.inl ⟨by omega, by have := g.row; omega⟩
    · have gr := g.row
      have gc := g.col
      have r := k.reads i
      have b := st.between i
      by_cases s0 : s i = 0
      · rcases st'.row_out num hL (x := x) (by omega) s0 (by omega) with q | ⟨y', q⟩
        · rw [g.drop.before] at q
          cases q
        · have := q.col
          omega
      · by_cases sL : s i = L
        · have q := r.2 sL
          rw [g.drop.after] at q
          cases q
        · obtain ⟨y', _, q, _⟩ := st'.row_mid (i := i) (by omega) (by omega)
          omega
  · obtain ⟨x, _, e⟩ := st.col num hL i0 h1
    obtain ⟨x', _, e'⟩ := st'.col num hL i0 (by omega)
    have same : h'.z = h.z := by omega
    rcases k.place with ⟨e1, _⟩ | ⟨_, e1⟩ | ⟨i, x, y, g, rfl | rfl⟩
    · omega
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have gr := g.row
      have gc := g.col
      have r := k.reads i
      have b := st.between i
      by_cases sL : s i = L
      · rcases st'.col_in num hL (y := y) (by omega) sL (by omega) with q | ⟨y', q⟩
        · rw [g.drop.after] at q
          cases q
        · have := q.row
          omega
      · by_cases s0 : s i = 0
        · have q := r.1 s0
          rw [g.drop.before] at q
          cases q
        · obtain ⟨y', _, q, _⟩ := st'.col_mid (i := i) (by omega) (by omega)
          omega
    · exact Or.inr (Or.inl ⟨by omega, by have := g.col; omega⟩)

/-- Parts slide along the shaft while the key stands at a gate. -/
theorem Stand.gate_step (num : Numbers c) (hL : 2 ≤ L) (st' : Stand R c L s' h')
    (k : Knows R c L m s h) (ey : h'.y = h.y) (ez : h'.z = h.z) (g : Gate R c i h.y h.z x y) :
    Knows R c L (shows (fun _ => L) m s') s' h' ∧
      (shows (fun _ => L) m s' = m ∨ OneMove m (shows (fun _ => L) m s')) := by
  have g1 : Gate R c i h'.y h'.z x y := by rw [ey, ez]; exact g
  have hm : m = x ∨ m = y := by
    rcases k.place with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, x', y', g', o⟩
    · exact Or.inl (num.inj (by have := g.row; omega))
    · exact Or.inr (num.inj (by have := g.col; omega))
    · obtain ⟨_, rfl, rfl⟩ := g'.unique num g
      exact o
  have others : ∀ j, j ≠ i → m j = x j := fun j ji => by
    rcases hm with rfl | rfl
    · rfl
    · exact g.drop.rest j ji
  have keep : ∀ j, j ≠ i → shows (fun _ => L) m s' j = m j := fun j ji => by
    have r := g1.reads num hL st' ji
    rw [Reads, ← others j ji] at r
    exact shows_keeps r
  have new : shows (fun _ => L) m s' = x ∨ shows (fun _ => L) m s' = y := by
    cases e : shows (fun _ => L) m s' i
    · refine Or.inr (funext fun j => ?_)
      by_cases ji : j = i
      · rw [ji, e, g.drop.after]
      · rw [keep j ji, others j ji, g.drop.rest j ji]
    · refine Or.inl (funext fun j => ?_)
      by_cases ji : j = i
      · rw [ji, e, g.drop.before]
      · rw [keep j ji, others j ji]
  refine ⟨⟨?_, Or.inr (Or.inr ⟨i, x, y, g1, new⟩), fun j => shows_reads hL j⟩, ?_⟩
  · rcases new with e | e <;> rw [e]
    · exact g.big
    · exact g.small
  · by_cases e : shows (fun _ => L) m s' i = m i
    · refine Or.inl (funext fun j => ?_)
      by_cases ji : j = i
      · rw [ji, e]
      · exact keep j ji
    · exact Or.inr ⟨i, e, keep⟩

/-- Parts slide along the shaft while the key stands at no gate. Then the box goes on showing the
same position. -/
theorem Stand.plain_step (num : Numbers c) (hL : 2 ≤ L) (i0 : V) {t : Int}
    (st : Stand R c L s h) (st' : Stand R c L s' h') (k : Knows R c L m s h)
    (ey : h'.y = h.y) (ez : h'.z = h.z) (ex : h'.x = h.x ∨ h'.x = h.x + t)
    (plates : ∀ i, s' i = s i ∨ s' i = s i + t) (no : ¬ ∃ i x y, Gate R c i h.y h.z x y) :
    At R c m h' ∧ ∀ j, Reads L m s' j := by
  have no' : ¬ ∃ i x y, Gate R c i h'.y h'.z x y := by rw [ey, ez]; exact no
  have below := (st.cams i0).1
  rcases k.place with ⟨h0, e⟩ | ⟨h1, e⟩ | ⟨i, x, y, g, _⟩
  · rcases st'.layer with h0' | h1'
    · exact ⟨Or.inl ⟨h0', by omega⟩, st'.row_reads num hL no' h0' (by omega)⟩
    · obtain ⟨y, _, e'⟩ := st'.col num hL i0 h1'
      have same : y = m := by
        refine num.inj (Int.le_antisymm (by omega) (num.mono fun i mi => ?_))
        refine Classical.byContradiction fun yi => ?_
        have b := st.between i
        have b' := st'.between i
        have p := plates i
        have r := k.reads i
        have s0 : s i ≠ 0 := fun q => by rw [r.1 q] at mi; cases mi
        by_cases sL : s i = L
        · exact yi ((st'.col_reads num hL no' h1' e' i).2 (by omega))
        · obtain ⟨y', _, q, o⟩ := st.row_mid (i := i) h0 (by omega)
          obtain rfl : y = y' := num.inj (by omega)
          exact o.elim yi fun ⟨_, g⟩ => no ⟨_, _, _, g⟩
      subst same
      exact ⟨Or.inr (Or.inl ⟨h1', e'⟩), st'.col_reads num hL no' h1' e'⟩
  · rcases st'.layer with h0' | h1'
    · obtain ⟨x, _, e'⟩ := st'.row num hL i0 h0'
      have same : x = m := by
        refine num.inj (Int.le_antisymm (num.mono fun i xi => ?_) (by omega))
        refine Classical.byContradiction fun mi => ?_
        have b := st.between i
        have b' := st'.between i
        have p := plates i
        have r := k.reads i
        have sL : s i ≠ L := fun q => mi (r.2 q)
        by_cases s0 : s i = 0
        · have q := (st'.row_reads num hL no' h0' e' i).1 (by omega)
          rw [xi] at q
          cases q
        · obtain ⟨x', _, q, o⟩ := st.col_mid (i := i) h1 (by omega)
          obtain rfl : x = x' := num.inj (by omega)
          refine o.elim (fun q => ?_) fun ⟨_, g⟩ => no ⟨_, _, _, g⟩
          rw [xi] at q
          cases q
      subst same
      exact ⟨Or.inl ⟨h0', e'⟩, st'.row_reads num hL no' h0' e'⟩
    · exact ⟨Or.inr (Or.inl ⟨h1', by omega⟩), st'.col_reads num hL no' h1' (by omega)⟩
  · exact (no ⟨i, x, y, g⟩).elim

/-- **Every step is clean.** When any group of parts slides by one cell, the box goes on showing the
same position, or one piece changes and the new position is allowed. -/
theorem Stand.next (num : Numbers c) (hL : 2 ≤ L) (i0 : V) {a : Axis} {t : Int}
    (ht : t = 1 ∨ t = -1) (st : Stand R c L s h) (st' : Stand R c L s' h') (k : Knows R c L m s h)
    (key : h' = h ∨ h' = h.slide a t) (plates : ∀ i, s' i = s i ∨ (Axis.x = a ∧ s' i = s i + t)) :
    Knows R c L (shows (fun _ => L) m s') s' h' ∧
      (shows (fun _ => L) m s' = m ∨ OneMove m (shows (fun _ => L) m s')) := by
  by_cases ax : a = Axis.x
  · subst ax
    have ey : h'.y = h.y := by rcases key with rfl | rfl <;> rfl
    have ez : h'.z = h.z := by rcases key with rfl | rfl <;> rfl
    have ex : h'.x = h.x ∨ h'.x = h.x + t := by
      rcases key with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases g : ∃ i x y, Gate R c i h.y h.z x y
    · obtain ⟨i, x, y, g⟩ := g
      exact st'.gate_step num hL k ey ez g
    · obtain ⟨p, r⟩ := st.plain_step num hL i0 st' k ey ez ex
        (fun i => (plates i).imp id fun q => q.2) g
      rw [shows_same r]
      exact ⟨⟨k.allowed, p, r⟩, Or.inl rfl⟩
  · have es : s' = s := funext fun i => (plates i).elim id fun q => (ax q.1.symm).elim
    subst es
    rw [shows_same k.reads]
    refine ⟨⟨k.allowed, ?_, k.reads⟩, Or.inl rfl⟩
    rcases key with rfl | rfl
    · exact k.place
    · refine st.turn num hL i0 st' k ?_ ?_
      · cases a
        · exact (ax rfl).elim
        · rfl
        · rfl
      · cases a
        · exact (ax rfl).elim
        · exact Or.inr ⟨rfl, by show h.y + t = h.y + 1 ∨ h.y + t = h.y - 1; omega⟩
        · exact Or.inl ⟨rfl, by show h.z + t = h.z + 1 ∨ h.z + t = h.z - 1; omega⟩

end Cams
end OneKey
