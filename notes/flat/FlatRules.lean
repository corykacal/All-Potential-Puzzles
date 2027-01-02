-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlatesOnRods

/-!
WORK IN PROGRESS. Unfinished.

Every finite puzzle whose moves can be undone is a flat tray: loose tiles in one layer that only
slide, with one visible tile for each two-place piece. The written proof and a program that moves
the actual tiles are in `research/universal/flat_puzzles.md` and `lab/flat_puzzles.py`.

Done here: the tiles, their rooms, the free floor, the conditions `Good` that describe the contacts,
and that an arrangement with these conditions fits into the tray (`Good.fits`).

Missing here: the other direction, that no slide leaves the rooms, and that the plays are the
solutions of the rules with the same number of moves.
-/

namespace FlatRules
open PlatesOnRods

/-! ### The tiles

The first coordinate of a cell counts upward in the plane, the second counts to the right, and the
third is the height above the table, which is always 0. Rules stand side by side as columns of
width 3. Pieces lie above each other as rows of height 7. -/

/-- The loose tiles: one frame for each piece, one crossing and one push bar for each piece and
each rule. -/
inductive Tile (N M : Nat)
  | frame (k : Fin N)
  | cross (k : Fin N) (r : Fin M)
  | bar (k : Fin N) (r : Fin M)
  deriving DecidableEq

variable {N M : Nat}

/-- The frame of piece `k` runs around all lower frames: two arms in row `7 * k + 2`, two legs
and a bar below. -/
def frame (M k : Nat) : Solid := fun y x z => z = 0 ∧
  ((y = 7 * k + 2 ∧ (-3 * k - 3 ≤ x ∧ x ≤ -1 ∨ 3 * M + 1 ≤ x ∧ x ≤ 3 * M + 3 * k + 3)) ∨
   (-2 * k - 2 ≤ y ∧ y ≤ 7 * k + 2 ∧ (x = -3 * k - 3 ∨ x = 3 * M + 3 * k + 3)) ∨
   (y = -2 * k - 2 ∧ -3 * k - 3 ≤ x ∧ x ≤ 3 * M + 3 * k + 3))

/-- The crossing of row `k` and column `r` is a square of side 3. Its lower left corner is cut off
if the rule names the piece in place 1, its lower right corner if it names it in place 0. -/
def cross (c : Rule (Fin N)) (k : Fin N) (r : Nat) : Solid := fun y x z => z = 0 ∧
  7 * k.val ≤ y ∧ y ≤ 7 * k.val + 2 ∧ 3 * r ≤ x ∧ x ≤ 3 * r + 2 ∧
  (y = 7 * k.val → x = 3 * r → (k, true) ∉ c) ∧
  (y = 7 * k.val → x = 3 * r + 2 → (k, false) ∉ c)

/-- The push bar above the crossing of row `k` and column `r`, with a bump on its right side. -/
def bar (k r : Nat) : Solid := fun y x z => z = 0 ∧
  ((x = 3 * r + 2 ∧ 7 * k + 3 ≤ y ∧ y ≤ 7 * k + 6) ∨ (x = 3 * r + 3 ∧ y = 7 * k + 4))

/-- The cells of a tile at its drawn place. -/
def shape (F : Fin M → Rule (Fin N)) : Tile N M → Solid
  | .frame k => frame M k.val
  | .cross k r => cross (F r) k r.val
  | .bar k r => bar k.val r.val

/-- The places of a tile in its own room: a frame goes one step to the right, a crossing two steps
to the right and one step up, a push bar one step up. -/
def InRoom : Tile N M → Place → Prop
  | .frame _, d => d.1 = 0 ∧ 0 ≤ d.2.1 ∧ d.2.1 ≤ 1 ∧ d.2.2 = 0
  | .cross _ _, d => 0 ≤ d.1 ∧ d.1 ≤ 1 ∧ 0 ≤ d.2.1 ∧ d.2.1 ≤ 2 ∧ d.2.2 = 0
  | .bar _ _, d => 0 ≤ d.1 ∧ d.1 ≤ 1 ∧ d.2.1 = 0 ∧ d.2.2 = 0

/-- The free floor is what the tiles cover in their rooms. Everything from row `7 * N` up is wall,
and a fixed pin stands at the bottom of each column. -/
def floor (F : Fin M → Rule (Fin N)) : Solid := fun y x z =>
  y < 7 * N ∧ (∀ r : Fin M, ¬ (y = 0 ∧ x = 3 * r.val + 2)) ∧
  ∃ t d, InRoom t d ∧ Covers (shape F t) d y x z

/-- The flat tray for the rules `F`. Only the frames are marked as visible pieces. -/
def tray (F : Fin M → Rule (Fin N)) : Box (Fin N) where
  Part := Tile N M
  hollow := floor F
  shape := shape F
  shown := .frame

/-- Every tile is in its own room. -/
def Home (a : Tile N M → Place) : Prop := ∀ t, InRoom t (a t)

/-- The same floor, described by rows. -/
theorem floor_cases {F : Fin M → Rule (Fin N)} {y x z : Int} (h : floor F y x z) :
    z = 0 ∧ ∃ k : Nat, k < N ∧
      ((7 * k ≤ y ∧ y ≤ 7 * k + 3 ∧ 0 ≤ x ∧ x ≤ 3 * M + 1) ∨
       (∃ r : Nat, r < M ∧ ((7 * k + 4 ≤ y ∧ y ≤ 7 * k + 5 ∧ 3 * r + 2 ≤ x ∧ x ≤ 3 * r + 3) ∨
         (y = 7 * k + 6 ∧ x = 3 * r + 2) ∨ (y = 7 * k + 7 ∧ x = 3 * r + 2 ∧ k + 1 < N))) ∨
       (y = 7 * k + 2 ∧ (-3 * k - 3 ≤ x ∧ x ≤ 0 ∨ 3 * M + 1 ≤ x ∧ x ≤ 3 * M + 3 * k + 4)) ∨
       (-2 * k - 2 ≤ y ∧ y ≤ 7 * k + 2 ∧ (-3 * k - 3 ≤ x ∧ x ≤ -3 * k - 2 ∨
         3 * M + 3 * k + 3 ≤ x ∧ x ≤ 3 * M + 3 * k + 4)) ∨
       (y = -2 * k - 2 ∧ -3 * k - 3 ≤ x ∧ x ≤ 3 * M + 3 * k + 4)) := by
  obtain ⟨top, -, t, d, room, cover⟩ := h
  cases t with
  | frame k =>
    have hk := k.isLt
    simp only [InRoom] at room
    simp only [Covers, shape, frame] at cover
    obtain ⟨r0, r1, r2, r3⟩ := room
    rcases cover with ⟨c0, ⟨c1, ⟨c2, c3⟩ | ⟨c2, c3⟩⟩ | ⟨c1, c2, c3 | c3⟩ | ⟨c1, c2, c3⟩⟩
    all_goals refine ⟨by omega, k.val, hk, ?_⟩
    · exact .inr (.inr (.inl ⟨by omega, .inl ⟨by omega, by omega⟩⟩))
    · exact .inr (.inr (.inl ⟨by omega, .inr ⟨by omega, by omega⟩⟩))
    · exact .inr (.inr (.inr (.inl ⟨by omega, by omega, .inl ⟨by omega, by omega⟩⟩)))
    · exact .inr (.inr (.inr (.inl ⟨by omega, by omega, .inr ⟨by omega, by omega⟩⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩)))
  | cross k r =>
    have hk := k.isLt
    have hr := r.isLt
    simp only [InRoom] at room
    obtain ⟨c0, c1, c2, c3, c4, -, -⟩ := cover
    exact ⟨by omega, k.val, hk, .inl (by omega)⟩
  | bar k r =>
    have hk := k.isLt
    have hr := r.isLt
    simp only [InRoom] at room
    simp only [Covers, shape, bar] at cover
    refine ⟨by omega, k.val, hk, ?_⟩
    by_cases low : y ≤ 7 * k.val + 3
    · exact .inl (by omega)
    · exact .inr (.inl ⟨r.val, hr, by omega⟩)

/-! ### What the contacts say -/

/-- A notch of the crossing stands over the push bar below it. This happens only when the piece
is in a place that the rule names. -/
def Swallow (F : Fin M → Rule (Fin N)) (k : Fin N) (r : Fin M) (p : Int) : Prop :=
  (p = 2 ∧ (k, true) ∈ F r) ∨ (p = 0 ∧ (k, false) ∈ F r)

/-- The conditions for an arrangement in which every tile is in its room. -/
structure Good (F : Fin M → Rule (Fin N)) (a : Tile N M → Place) : Prop where
  home : Home a
  left : ∀ k r, r.val = 0 → (a (.frame k)).2.1 ≤ (a (.cross k r)).2.1
  step : ∀ k r s, r.val + 1 = s.val → (a (.cross k r)).2.1 ≤ (a (.cross k s)).2.1
  right : ∀ k r, r.val + 1 = M → (a (.cross k r)).2.1 ≤ (a (.frame k)).2.1 + 1
  pin : ∀ k r, k.val = 0 → (a (.cross k r)).1 = 1 ∨ Swallow F k r (a (.cross k r)).2.1
  lift : ∀ j k r, j.val + 1 = k.val → (a (.bar j r)).1 = 1 →
    (a (.cross k r)).1 = 1 ∨ Swallow F k r (a (.cross k r)).2.1
  push : ∀ k r, (a (.cross k r)).1 ≤ (a (.bar k r)).1
  top : ∀ k r, k.val + 1 = N → (a (.bar k r)).1 = 0

section contacts
set_option linter.unusedVariables false
variable {F : Fin M → Rule (Fin N)} {a : Tile N M → Place} {y x z : Int}

/-- The smallest rectangle around a frame. -/
theorem frame_bounds {k : Nat} (h : frame M k y x z) :
    -2 * k - 2 ≤ y ∧ y ≤ 7 * k + 2 ∧ -3 * k - 3 ≤ x ∧ x ≤ 3 * M + 3 * k + 3 := by
  rcases h with ⟨-, ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩⟩ <;> omega

/-- Every cell of a frame lies on the rim of this rectangle. -/
theorem frame_rim {k : Nat} (h : frame M k y x z) :
    y = 7 * k + 2 ∨ x = -3 * k - 3 ∨ x = 3 * M + 3 * k + 3 ∨ y = -2 * k - 2 := by
  rcases h with ⟨-, ⟨h1, -⟩ | ⟨-, -, h3 | h3⟩ | ⟨h1, -⟩⟩
  · exact .inl h1
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr h1))

/-- No frame reaches into the columns, except for the ends of its arms. -/
theorem frame_side {k : Nat} (h : frame M k y x z) :
    (y = 7 * k + 2 ∧ x ≤ -1) ∨ (y = 7 * k + 2 ∧ 3 * M + 1 ≤ x) ∨ x ≤ -3 ∨ 3 * M + 3 ≤ x ∨ y < 0 := by
  rcases h with ⟨-, ⟨h1, h2 | h2⟩ | ⟨-, -, h3 | h3⟩ | ⟨h1, -⟩⟩
  · exact .inl ⟨h1, h2.2⟩
  · exact .inr (.inl ⟨h1, h2.1⟩)
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl (by omega))))
  · exact .inr (.inr (.inr (.inr (by omega))))

theorem frame_frame (home : Home a) {j k : Fin N} (jk : j.val < k.val)
    (c : Covers (shape F (.frame j)) (a (.frame j)) y x z)
    (d : Covers (shape F (.frame k)) (a (.frame k)) y x z) : False := by
  obtain ⟨h1, h2, h3, -⟩ := home (.frame j)
  obtain ⟨e1, e2, e3, -⟩ := home (.frame k)
  obtain ⟨c1, c2, c3, c4⟩ := frame_bounds c
  rcases frame_rim d with d | d | d | d <;> omega

theorem frame_cross (g : Good F a) {j k : Fin N} {r : Fin M}
    (c : Covers (shape F (.frame j)) (a (.frame j)) y x z)
    (d : Covers (shape F (.cross k r)) (a (.cross k r)) y x z) : False := by
  obtain ⟨h1, h2, h3, -⟩ := g.home (.frame j)
  obtain ⟨e1, e2, e3, e4, -⟩ := g.home (.cross k r)
  have hr := r.isLt
  obtain ⟨-, d1, d2, d3, d4, -, -⟩ := d
  have row : y - (a (.frame j)).1 = 7 * j.val + 2 → j = k := fun e => Fin.ext (by omega)
  rcases frame_side c with ⟨c1, c2⟩ | ⟨c1, c2⟩ | c | c | c
  · obtain rfl := row c1
    have hl := g.left j r
    omega
  · obtain rfl := row c1
    have hR := g.right j r
    omega
  all_goals omega

theorem frame_bar (home : Home a) {j k : Fin N} {r : Fin M}
    (c : Covers (shape F (.frame j)) (a (.frame j)) y x z)
    (d : Covers (shape F (.bar k r)) (a (.bar k r)) y x z) : False := by
  obtain ⟨h1, h2, h3, -⟩ := home (.frame j)
  obtain ⟨e1, e2, e3, -⟩ := home (.bar k r)
  have hr := r.isLt
  have col : 3 * r.val + 2 ≤ x ∧ x ≤ 3 * r.val + 3 ∧ 7 * k.val + 3 ≤ y := by
    rcases d with ⟨-, ⟨d1, d2, d3⟩ | ⟨d1, d2⟩⟩ <;> omega
  rcases frame_side c with ⟨c1, c2⟩ | ⟨c1, c2⟩ | c | c | c <;> omega

theorem cross_cross (g : Good F a) {j k : Fin N} {r s : Fin M} (ne : Tile.cross j r ≠ .cross k s)
    (c : Covers (shape F (.cross j r)) (a (.cross j r)) y x z)
    (d : Covers (shape F (.cross k s)) (a (.cross k s)) y x z) : False := by
  obtain ⟨h1, h2, h3, h4, -⟩ := g.home (.cross j r)
  obtain ⟨e1, e2, e3, e4, -⟩ := g.home (.cross k s)
  obtain ⟨-, c1, c2, c3, c4, -, -⟩ := c
  obtain ⟨-, d1, d2, d3, d4, -, -⟩ := d
  by_cases jk : j = k
  · subst jk
    have rs : r.val ≠ s.val := fun e => ne (by rw [Fin.ext e])
    have i1 := g.step j r s
    have i2 := g.step j s r
    clear ne
    omega
  · have jk' : j.val ≠ k.val := fun e => jk (Fin.ext e)
    clear ne
    omega

theorem cross_bar (g : Good F a) {j k : Fin N} {r s : Fin M}
    (c : Covers (shape F (.cross k r)) (a (.cross k r)) y x z)
    (d : Covers (shape F (.bar j s)) (a (.bar j s)) y x z) : False := by
  obtain ⟨h1, h2, h3, h4, -⟩ := g.home (.cross k r)
  obtain ⟨e1, e2, e3, -⟩ := g.home (.bar j s)
  obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := c
  obtain ⟨-, d⟩ := d
  have rs : r = s := Fin.ext (by clear c5 c6; omega)
  subst rs
  by_cases jk : j = k
  · subst jk
    have := g.push j r
    clear c5 c6
    omega
  · have jk' : j.val ≠ k.val := fun e => jk (Fin.ext e)
    have below : j.val + 1 = k.val := by clear c5 c6; omega
    have up : (a (.bar j r)).1 = 1 := by clear c5 c6; omega
    have bottom : y - (a (.cross k r)).1 = 7 * k.val := by clear c5 c6; omega
    have col : x = 3 * r.val + 2 := by clear c5 c6; omega
    rcases g.lift j k r below up with h | ⟨h, m⟩ | ⟨h, m⟩
    · clear c5 c6
      omega
    · exact c5 bottom (by omega) m
    · exact c6 bottom (by omega) m

theorem bar_bar (home : Home a) {j k : Fin N} {r s : Fin M} (ne : Tile.bar j r ≠ .bar k s)
    (c : Covers (shape F (.bar j r)) (a (.bar j r)) y x z)
    (d : Covers (shape F (.bar k s)) (a (.bar k s)) y x z) : False := by
  obtain ⟨h1, h2, h3, -⟩ := home (.bar j r)
  obtain ⟨e1, e2, e3, -⟩ := home (.bar k s)
  simp only [Covers, shape, bar] at c d
  have jk : j = k := Fin.ext (by clear ne; omega)
  have rs : r = s := Fin.ext (by clear ne; omega)
  exact ne (by rw [jk, rs])

/-- Under these conditions no two tiles meet. -/
theorem Good.apart (g : Good F a) : ∀ s t, s ≠ t → ∀ y x z,
    Covers (shape F s) (a s) y x z → Covers (shape F t) (a t) y x z → False
  | .frame j, .frame k, ne, y, x, z, c, d => by
    have jk : j.val ≠ k.val := fun e => ne (by rw [Fin.ext e])
    by_cases lt : j.val < k.val
    · exact frame_frame g.home lt c d
    · exact frame_frame g.home (by omega) d c
  | .frame _, .cross _ _, _, _, _, _, c, d => frame_cross g c d
  | .frame _, .bar _ _, _, _, _, _, c, d => frame_bar g.home c d
  | .cross _ _, .frame _, _, _, _, _, c, d => frame_cross g d c
  | .cross _ _, .cross _ _, ne, _, _, _, c, d => cross_cross g ne c d
  | .cross _ _, .bar _ _, _, _, _, _, c, d => cross_bar g c d
  | .bar _ _, .frame _, _, _, _, _, c, d => frame_bar g.home d c
  | .bar _ _, .cross _ _, _, _, _, _, c, d => cross_bar g d c
  | .bar _ _, .bar _ _, ne, _, _, _, c, d => bar_bar g.home ne c d

theorem Good.below (g : Good F a) : ∀ t, Covers (shape F t) (a t) y x z → y < 7 * N
  | .frame k, cover => by
    have hk := k.isLt
    obtain ⟨h1, h2, h3, -⟩ := g.home (.frame k)
    have := (frame_bounds cover).2.1
    omega
  | .cross k r, cover => by
    have hk := k.isLt
    obtain ⟨h1, h2, h3, h4, -⟩ := g.home (.cross k r)
    obtain ⟨-, c1, c2, -⟩ := cover
    omega
  | .bar k r, cover => by
    have hk := k.isLt
    obtain ⟨h1, h2, h3, -⟩ := g.home (.bar k r)
    have := g.top k r
    simp only [Covers, shape, bar] at cover
    omega

theorem Good.pins (g : Good F a) (s : Fin M) (y0 : y = 0) (xs : x = 3 * s.val + 2) :
    ∀ t, Covers (shape F t) (a t) y x z → False
  | .frame k, cover => by
    have hs := s.isLt
    obtain ⟨h1, h2, h3, -⟩ := g.home (.frame k)
    rcases frame_side cover with ⟨c1, c2⟩ | ⟨c1, c2⟩ | c | c | c <;> omega
  | .cross k r, cover => by
    obtain ⟨h1, h2, h3, h4, -⟩ := g.home (.cross k r)
    obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := cover
    have rs : r = s := Fin.ext (by clear c5 c6; omega)
    subst rs
    have bottom : y - (a (.cross k r)).1 = 7 * k.val := by clear c5 c6; omega
    rcases g.pin k r (by clear c5 c6; omega) with h | ⟨h, m⟩ | ⟨h, m⟩
    · clear c5 c6
      omega
    · exact c5 bottom (by omega) m
    · exact c6 bottom (by omega) m
  | .bar k r, cover => by
    obtain ⟨h1, h2, h3, -⟩ := g.home (.bar k r)
    simp only [Covers, shape, bar] at cover
    omega

/-- Under these conditions the arrangement fits into the tray. -/
theorem Good.fits (g : Good F a) : (tray F).Fits a :=
  ⟨fun t _ _ _ cover => ⟨g.below t cover, fun s h => g.pins s h.1 h.2 t cover, t, a t, g.home t,
    cover⟩, g.apart⟩

end contacts

end FlatRules
