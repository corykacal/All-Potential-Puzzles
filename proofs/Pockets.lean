/-
Pockets: a cube with six pockets rolls over a board and collects up to six pegs.
Core Lean 4.12, no Mathlib.   Check:  lean proofs/Pockets.lean

The board is any predicate on Int x Int, so it may have any size and shape,
even an infinite one. The pegs are any finite list with different cells and
different shapes. The words and pictures are in
lab/snake-cube/pockets/THEOREM.md.
-/
namespace Pockets

/-! ## The cube -/

inductive Dir | E | W | N | S
  deriving DecidableEq, Repr

/-- Shape ids 0 to 5: star, disc, square, plus, clover, pinwheel. -/
abbrev Shape := Fin 6

/-- Which pocket points to which side of space. -/
structure Cube where
  up : Shape
  down : Shape
  north : Shape
  south : Shape
  east : Shape
  west : Shape
  deriving DecidableEq, Repr

/-- An east roll takes up to east, east to down, down to west, west to up. -/
def roll : Dir → Cube → Cube
  | .E, c => ⟨c.west, c.east, c.north, c.south, c.up, c.down⟩
  | .W, c => ⟨c.east, c.west, c.north, c.south, c.down, c.up⟩
  | .N, c => ⟨c.south, c.north, c.up, c.down, c.east, c.west⟩
  | .S, c => ⟨c.north, c.south, c.down, c.up, c.east, c.west⟩

def back : Dir → Dir
  | .E => .W | .W => .E | .N => .S | .S => .N

def turns : List Dir → Cube → Cube
  | [], c => c
  | d :: w, c => turns w (roll d c)

theorem roll_back (d : Dir) (c : Cube) : roll (back d) (roll d c) = c := by
  cases d <;> rfl

theorem back_roll (d : Dir) (c : Cube) : roll d (roll (back d) c) = c := by
  cases d <;> rfl

theorem turns_append : ∀ (u v : List Dir) (c : Cube), turns (u ++ v) c = turns v (turns u c)
  | [], _, _ => rfl
  | d :: u, v, c => turns_append u v (roll d c)

/-- The star is down at the start, as in the contract. -/
def home : Cube := ⟨1, 0, 2, 3, 4, 5⟩

/-- The four 2x2 blocks that have a given cell as a corner. -/
inductive Quarter | ne | nw | sw | se
  deriving DecidableEq, Repr

def Quarter.h : Quarter → Dir
  | ne => .E | nw => .W | sw => .W | se => .E

def Quarter.v : Quarter → Dir
  | ne => .N | nw => .N | sw => .S | se => .S

/-- Once around a 2x2 block, and the same loop the other way round. -/
def loop (q : Quarter) : List Dir := [q.h, q.v, back q.h, back q.v]
def pool (q : Quarter) : List Dir := [q.v, q.h, back q.v, back q.h]

/-- Twelve closed routes around two blocks, none longer than twelve rolls. -/
def routes (q r : Quarter) : List (List Dir) :=
  [[], loop q, loop r, pool q, pool r,
   loop q ++ loop r, loop q ++ pool r, loop r ++ loop q,
   pool q ++ loop r, pool q ++ pool r, pool r ++ pool q,
   loop q ++ loop r ++ loop q]

/-- The 12 ways to stand that an even number of rolls can give from `home`, as
    (up, down, north, south, east, west), and the 12 that an odd number can give. -/
def evens : List Cube :=
  [⟨1, 0, 2, 3, 4, 5⟩, ⟨0, 1, 2, 3, 5, 4⟩, ⟨3, 2, 5, 4, 1, 0⟩,
   ⟨2, 3, 4, 5, 1, 0⟩, ⟨3, 2, 4, 5, 0, 1⟩, ⟨2, 3, 5, 4, 0, 1⟩,
   ⟨5, 4, 1, 0, 3, 2⟩, ⟨4, 5, 1, 0, 2, 3⟩, ⟨0, 1, 3, 2, 4, 5⟩,
   ⟨5, 4, 0, 1, 2, 3⟩, ⟨4, 5, 0, 1, 3, 2⟩, ⟨1, 0, 3, 2, 5, 4⟩]
def odds : List Cube :=
  [⟨5, 4, 2, 3, 1, 0⟩, ⟨4, 5, 2, 3, 0, 1⟩, ⟨0, 1, 5, 4, 3, 2⟩,
   ⟨0, 1, 4, 5, 2, 3⟩, ⟨1, 0, 4, 5, 3, 2⟩, ⟨1, 0, 5, 4, 2, 3⟩,
   ⟨2, 3, 1, 0, 5, 4⟩, ⟨3, 2, 1, 0, 4, 5⟩, ⟨5, 4, 3, 2, 0, 1⟩,
   ⟨3, 2, 0, 1, 5, 4⟩, ⟨2, 3, 0, 1, 4, 5⟩, ⟨4, 5, 3, 2, 1, 0⟩]

theorem home_even : home ∈ evens := by decide
theorem evens_twelve : evens.length = 12 ∧ evens.Nodup := by decide
theorem odds_twelve : odds.length = 12 ∧ odds.Nodup := by decide
theorem even_not_odd : ∀ c ∈ evens, c ∉ odds := by decide
theorem roll_even (d : Dir) : ∀ c ∈ evens, roll d c ∈ odds := by cases d <;> decide
theorem roll_odd (d : Dir) : ∀ c ∈ odds, roll d c ∈ evens := by cases d <;> decide

/-- A 2x2 loop is a third-turn. -/
theorem third_turn (q : Quarter) : ∀ c ∈ evens ++ odds,
    turns (loop q) c ≠ c ∧ turns (loop q ++ loop q ++ loop q) c = c := by
  cases q <;> decide

set_option maxRecDepth 20000 in
/-- **Group fact.** Two different 2x2 loops through a cell give all 12 ways to stand there. -/
theorem group_even (q r : Quarter) (h : q ≠ r) :
    ∀ c ∈ evens, ∀ c' ∈ evens, ∃ w ∈ routes q r, turns w c = c' := by
  cases q <;> cases r <;> first | exact absurd rfl h | decide

set_option maxRecDepth 20000 in
theorem group_odd (q r : Quarter) (h : q ≠ r) :
    ∀ c ∈ odds, ∀ c' ∈ odds, ∃ w ∈ routes q r, turns w c = c' := by
  cases q <;> cases r <;> first | exact absurd rfl h | decide

/-- With either parity, any pocket can come down on any neighboring cell. -/
theorem any_pocket (d : Dir) (f : Shape) :
    (∃ c ∈ evens, (roll d c).down = f) ∧ (∃ c ∈ odds, (roll d c).down = f) := by
  cases d <;> revert f <;> decide

/-! ## The board and the rules -/

/-- x grows east, y grows north. -/
abbrev Cell := Int × Int

def go : Dir → Cell → Cell
  | .E, p => (p.1 + 1, p.2)
  | .W, p => (p.1 - 1, p.2)
  | .N, p => (p.1, p.2 + 1)
  | .S, p => (p.1, p.2 - 1)

theorem go_back (d : Dir) (p : Cell) : go (back d) (go d p) = p := by
  cases d <;> simp only [go, back] <;> apply Prod.ext <;> simp <;> omega

structure Peg where
  cell : Cell
  shape : Shape
  deriving DecidableEq

/-- All that changes during play: where the cube is, how it stands, the pegs
    still on the board, and the pockets already full. -/
structure State where
  pos : Cell
  cube : Cube
  pegs : List Peg
  full : List Shape

/-- One legal roll. `floor c` says that `c` is a cell of the board without a post. -/
inductive Roll (floor : Cell → Prop) (s : State) : State → Prop
  /-- onto a bare cell, any pocket down -/
  | bare (d : Dir) (ok : floor (go d s.pos)) (free : ∀ g ∈ s.pegs, g.cell ≠ go d s.pos) :
      Roll floor s ⟨go d s.pos, roll d s.cube, s.pegs, s.full⟩
  /-- onto a peg, only if its own pocket comes down and is still empty -/
  | take (d : Dir) (g : Peg) (ok : floor (go d s.pos)) (mem : g ∈ s.pegs)
      (at_ : g.cell = go d s.pos) (fits : (roll d s.cube).down = g.shape)
      (empty : g.shape ∉ s.full) :
      Roll floor s ⟨go d s.pos, roll d s.cube, s.pegs.filter (· ≠ g), g.shape :: s.full⟩

/-- `Play floor n s t`: n legal rolls lead from s to t. -/
inductive Play (floor : Cell → Prop) : Nat → State → State → Prop
  | stop (s : State) : Play floor 0 s s
  | step {n : Nat} {s t u : State} : Play floor n s t → Roll floor t u → Play floor (n + 1) s u

/-- From s the last peg can be collected with n rolls. -/
def WinsIn (floor : Cell → Prop) (n : Nat) (s : State) : Prop :=
  ∃ t, Play floor n s t ∧ t.pegs = []

def CanWin (floor : Cell → Prop) (s : State) : Prop := ∃ n, WinsIn floor n s

/-- On the board, no post, no peg left. -/
def Bare (floor : Cell → Prop) (P : List Peg) (c : Cell) : Prop :=
  floor c ∧ ∀ g ∈ P, g.cell ≠ c

/-- What the set-up guarantees: a real cube on a bare cell, pegs in different cells
    and of different shapes, and an empty pocket waiting for each of them. -/
structure Fair (floor : Cell → Prop) (s : State) : Prop where
  real : s.cube ∈ evens ∨ s.cube ∈ odds
  here : Bare floor s.pegs s.pos
  cells : ∀ g ∈ s.pegs, ∀ h ∈ s.pegs, g.cell = h.cell → g = h
  shapes : ∀ g ∈ s.pegs, ∀ h ∈ s.pegs, g.shape = h.shape → g = h
  empty : ∀ g ∈ s.pegs, g.shape ∉ s.full

variable {floor : Cell → Prop}

theorem Play.trans {m n : Nat} {s t u : State} (h : Play floor m s t) (k : Play floor n t u) :
    Play floor (m + n) s u := by
  induction k with
  | stop => exact h
  | step _ r ih => exact .step (ih h) r

theorem mem_rest {P : List Peg} {g h : Peg} : h ∈ P.filter (· ≠ g) ↔ h ∈ P ∧ h ≠ g := by
  simp [List.mem_filter]

theorem roll_real {c : Cube} (d : Dir) (h : c ∈ evens ∨ c ∈ odds) :
    roll d c ∈ evens ∨ roll d c ∈ odds :=
  h.elim (fun h => .inr (roll_even d c h)) (fun h => .inl (roll_odd d c h))

theorem Fair.roll {s t : State} (F : Fair floor s) (h : Roll floor s t) : Fair floor t := by
  cases h with
  | bare d ok free => exact ⟨roll_real d F.real, ⟨ok, free⟩, F.cells, F.shapes, F.empty⟩
  | take d g ok mem at_ fits empty =>
    refine ⟨roll_real d F.real, ⟨ok, ?_⟩, ?_, ?_, ?_⟩
    · intro h hh e
      have hh := mem_rest.1 hh
      exact hh.2 (F.cells h hh.1 g mem (e.trans at_.symm))
    · intro h hh k hk
      exact F.cells h (mem_rest.1 hh).1 k (mem_rest.1 hk).1
    · intro h hh k hk
      exact F.shapes h (mem_rest.1 hh).1 k (mem_rest.1 hk).1
    · intro h hh e
      have hh := mem_rest.1 hh
      rcases List.mem_cons.1 e with e | e
      · exact hh.2 (F.shapes h hh.1 g mem e)
      · exact F.empty h hh.1 e

theorem Fair.play {n : Nat} {s t : State} (F : Fair floor s) (h : Play floor n s t) :
    Fair floor t := by
  induction h with
  | stop => exact F
  | step _ r ih => exact (ih F).roll r

/-- Rolling onto a bare cell, stated for any list of pegs. -/
theorem roam {p q : Cell} {c e : Cube} {P : List Peg} {L : List Shape} (d : Dir)
    (hq : go d p = q) (he : Pockets.roll d c = e) (ok : Bare floor P q) :
    Play floor 1 ⟨p, c, P, L⟩ ⟨q, e, P, L⟩ := by
  subst hq he
  exact .step (.stop _) (.bare (s := ⟨p, c, P, L⟩) d ok.1 ok.2)

/-! ## (A) Never stuck -/

/-- No roll adds a peg. -/
theorem fewer_pegs {s t : State} (h : Roll floor s t) : ∀ g ∈ t.pegs, g ∈ s.pegs := by
  cases h with
  | bare => exact fun g h => h
  | take => exact fun g h => (mem_rest.1 h).1

/-- Every play can be rolled back, and the pegs collected on the way stay collected. -/
theorem retrace {n : Nat} {s t : State} (F : Fair floor s) (h : Play floor n s t) :
    ∀ (P : List Peg) (L : List Shape), (∀ g ∈ P, g ∈ t.pegs) →
      Play floor n ⟨t.pos, t.cube, P, L⟩ ⟨s.pos, s.cube, P, L⟩ := by
  induction h with
  | stop => intro P L _; exact .stop _
  | @step n s t u h r ih =>
    intro P L sub
    have ht : Fair floor t := F.play h
    have sub' : ∀ g ∈ P, g ∈ t.pegs := fun g hg => fewer_pegs r g (sub g hg)
    have bare : Bare floor P t.pos := ⟨ht.here.1, fun g hg => ht.here.2 g (sub' g hg)⟩
    have one : Play floor 1 ⟨u.pos, u.cube, P, L⟩ ⟨t.pos, t.cube, P, L⟩ := by
      cases r with
      | bare d _ _ => exact roam (back d) (go_back d _) (roll_back d _) bare
      | take d _ _ _ _ _ _ => exact roam (back d) (go_back d _) (roll_back d _) bare
    have := one.trans (ih F P L sub')
    rwa [Nat.add_comm] at this

/-- With fewer pegs on the board the same rolls still work. -/
theorem fewer_is_easier {n : Nat} {s t : State} (F : Fair floor s) (h : Play floor n s t)
    (P : List Peg) (L : List Shape) (G : Fair floor ⟨s.pos, s.cube, P, L⟩)
    (sub : ∀ g ∈ P, g ∈ s.pegs) :
    ∃ P' L', Play floor n ⟨s.pos, s.cube, P, L⟩ ⟨t.pos, t.cube, P', L'⟩ ∧
      ∀ g ∈ P', g ∈ t.pegs := by
  induction h with
  | stop => exact ⟨P, L, .stop _, sub⟩
  | @step n s t u h r ih =>
    obtain ⟨P', L', play, sub'⟩ := ih F G sub
    have ht : Fair floor t := F.play h
    have G' := G.play play
    cases r with
    | bare d ok free =>
      exact ⟨P', L', .step play (.bare d ok fun g hg => free g (sub' g hg)), sub'⟩
    | take d g ok mem at_ fits empty =>
      by_cases hg : g ∈ P'
      · refine ⟨_, _, .step play (.take d g ok hg at_ fits (G'.empty g hg)), ?_⟩
        intro k hk
        have hk := mem_rest.1 hk
        exact mem_rest.2 ⟨sub' k hk.1, hk.2⟩
      · refine ⟨P', L', .step play (.bare d ok ?_), ?_⟩
        · intro k hk e
          have : k = g := ht.cells k (sub' k hk) g mem (e.trans at_.symm)
          exact hg (this ▸ hk)
        · intro k hk
          exact mem_rest.2 ⟨sub' k hk, fun e => hg (e ▸ hk)⟩

/-- **(A) Never stuck.** If the start can be won in n rolls, then after any k legal
    rolls the game can still be won, in k + n rolls. -/
theorem never_stuck {k n : Nat} {s t : State} (F : Fair floor s) (win : WinsIn floor n s)
    (h : Play floor k s t) : WinsIn floor (k + n) t := by
  obtain ⟨u, play, none⟩ := win
  have home := retrace F h t.pegs t.full fun _ h => h
  have sub : ∀ g ∈ t.pegs, g ∈ s.pegs := by
    clear home
    induction h with
    | stop => exact fun _ h => h
    | step _ r ih => exact fun g hg => ih F play g (fewer_pegs r g hg)
  obtain ⟨P', L', play', sub'⟩ :=
    fewer_is_easier F play t.pegs t.full ((F.play h).play home) sub
  refine ⟨_, home.trans play', ?_⟩
  cases P' with
  | nil => rfl
  | cons g _ => exact absurd (none ▸ sub' g (List.mem_cons_self _ _)) (List.not_mem_nil _)

/-! ## Walks, rooms and turning on the spot -/

/-- `Walk ok n p q`: n steps from p to q, and every cell after p is ok. -/
inductive Walk (ok : Cell → Prop) : Nat → Cell → Cell → Prop
  | stop (p : Cell) : Walk ok 0 p p
  | step {n : Nat} {p q : Cell} (d : Dir) : Walk ok n p q → ok (go d q) → Walk ok (n + 1) p (go d q)

/-- p and q are joined by ok cells. -/
def Joined (ok : Cell → Prop) (p q : Cell) : Prop := ∃ n, Walk ok n p q

theorem Walk.trans {ok : Cell → Prop} {m n : Nat} {p q r : Cell} (h : Walk ok m p q)
    (k : Walk ok n q r) : Walk ok (m + n) p r := by
  induction k with
  | stop => exact h
  | step d _ o ih => exact .step d (ih h) o

theorem Walk.mono {ok ok' : Cell → Prop} (f : ∀ c, ok c → ok' c) {n : Nat} {p q : Cell}
    (h : Walk ok n p q) : Walk ok' n p q := by
  induction h with
  | stop => exact .stop _
  | step d _ o ih => exact .step d ih (f _ o)

theorem Walk.last {ok : Cell → Prop} {n : Nat} {p q : Cell} (hp : ok p) (h : Walk ok n p q) :
    ok q := by
  cases h with
  | stop => exact hp
  | step _ _ o => exact o

theorem Walk.symm {ok : Cell → Prop} {n : Nat} {p q : Cell} (hp : ok p) (h : Walk ok n p q) :
    Walk ok n q p := by
  induction h with
  | stop => exact .stop _
  | @step n p q d w _ ih =>
    have one : Walk ok 1 (go d q) q := by
      have := Walk.step (ok := ok) (back d) (.stop (go d q)) (by rw [go_back]; exact w.last hp)
      rwa [go_back] at this
    have := one.trans (ih hp)
    rwa [Nat.add_comm] at this

/-- The word w leads from p to q over ok cells. -/
def Trail (ok : Cell → Prop) : List Dir → Cell → Cell → Prop
  | [], p, q => p = q
  | d :: w, p, q => ok (go d p) ∧ Trail ok w (go d p) q

theorem Trail.append {ok : Cell → Prop} : ∀ {u v : List Dir} {p q r : Cell},
    Trail ok u p q → Trail ok v q r → Trail ok (u ++ v) p r
  | [], _, _, _, _, h, k => by cases h; exact k
  | _ :: _, _, _, _, _, h, k => ⟨h.1, Trail.append h.2 k⟩

theorem Trail.mono {ok ok' : Cell → Prop} (f : ∀ c, ok c → ok' c) :
    ∀ {w : List Dir} {p q : Cell}, Trail ok w p q → Trail ok' w p q
  | [], _, _, h => h
  | _ :: _, _, _, h => ⟨f _ h.1, Trail.mono f h.2⟩

/-- Both stances can occur on one cell: both even or both odd. -/
def Same (c e : Cube) : Prop := (c ∈ evens ∧ e ∈ evens) ∨ (c ∈ odds ∧ e ∈ odds)

/-- **The cube can turn freely at b**: closed routes of at most K rolls over ok cells take
    any stance at b to any other of the same parity. -/
def Free (ok : Cell → Prop) (K : Nat) (b : Cell) : Prop :=
  ∀ c e, Same c e → ∃ w, w.length ≤ K ∧ Trail ok w b b ∧ turns w c = e

theorem Free.mono {ok ok' : Cell → Prop} (f : ∀ c, ok c → ok' c) {K : Nat} {b : Cell}
    (h : Free ok K b) : Free ok' K b := fun c e s =>
  let ⟨w, len, t, turn⟩ := h c e s
  ⟨w, len, t.mono f, turn⟩

/-- The 2x2 block on side q of the cell b is ok. -/
def Block (ok : Cell → Prop) (b : Cell) (q : Quarter) : Prop :=
  ok b ∧ ok (go q.h b) ∧ ok (go q.v b) ∧ ok (go q.v (go q.h b))

/-- **A room**: two different 2x2 blocks of ok cells that share the cell b. -/
def Room (ok : Cell → Prop) (b : Cell) : Prop :=
  ∃ q r : Quarter, q ≠ r ∧ Block ok b q ∧ Block ok b r

/-- A block 3 wide and 2 high is a room, seen from the middle of its south side. -/
theorem room_wide {ok : Cell → Prop} (x y : Int)
    (h : ∀ i j : Int, 0 ≤ i → i ≤ 2 → 0 ≤ j → j ≤ 1 → ok (x + i, y + j)) :
    Room ok (x + 1, y) := by
  have a := h 0 0 (by omega) (by omega) (by omega) (by omega)
  have b := h 1 0 (by omega) (by omega) (by omega) (by omega)
  have c := h 2 0 (by omega) (by omega) (by omega) (by omega)
  have d := h 0 1 (by omega) (by omega) (by omega) (by omega)
  have e := h 1 1 (by omega) (by omega) (by omega) (by omega)
  have f := h 2 1 (by omega) (by omega) (by omega) (by omega)
  have s1 : x + 1 - 1 = x := by omega
  have s2 : x + 1 + 1 = x + 2 := by omega
  simp only [Int.add_zero] at a b c d e f
  refine ⟨.ne, .nw, by decide, ⟨b, ?_, e, ?_⟩, ⟨b, ?_, e, ?_⟩⟩ <;>
    simp only [go, Quarter.h, Quarter.v, s1, s2] <;> assumption

/-- So is a block 2 wide and 3 high, seen from the middle of its west side. -/
theorem room_tall {ok : Cell → Prop} (x y : Int)
    (h : ∀ i j : Int, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ 2 → ok (x + i, y + j)) :
    Room ok (x, y + 1) := by
  have a := h 0 0 (by omega) (by omega) (by omega) (by omega)
  have b := h 0 1 (by omega) (by omega) (by omega) (by omega)
  have c := h 0 2 (by omega) (by omega) (by omega) (by omega)
  have d := h 1 0 (by omega) (by omega) (by omega) (by omega)
  have e := h 1 1 (by omega) (by omega) (by omega) (by omega)
  have f := h 1 2 (by omega) (by omega) (by omega) (by omega)
  have s1 : y + 1 - 1 = y := by omega
  have s2 : y + 1 + 1 = y + 2 := by omega
  simp only [Int.add_zero] at a b c d e f
  refine ⟨.ne, .se, by decide, ⟨b, e, ?_, ?_⟩, ⟨b, e, ?_, ?_⟩⟩ <;>
    simp only [go, Quarter.h, Quarter.v, s1, s2] <;> assumption

theorem trail_loop {ok : Cell → Prop} {b : Cell} {q : Quarter} (h : Block ok b q) :
    Trail ok (loop q) b b := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e1 : go (back q.h) (go q.v (go q.h b)) = go q.v b := by
    cases q <;> simp only [go, back, Quarter.h, Quarter.v] <;> apply Prod.ext <;> simp <;> omega
  have e2 : go (back q.v) (go q.v b) = b := go_back _ _
  simp only [loop, Trail, e1, e2]
  exact ⟨h1, h3, h2, h0, trivial⟩

theorem trail_pool {ok : Cell → Prop} {b : Cell} {q : Quarter} (h : Block ok b q) :
    Trail ok (pool q) b b := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e0 : go q.h (go q.v b) = go q.v (go q.h b) := by cases q <;> rfl
  have e1 : go (back q.v) (go q.v (go q.h b)) = go q.h b := go_back _ _
  have e2 : go (back q.h) (go q.h b) = b := go_back _ _
  simp only [pool, Trail, e0, e1, e2]
  exact ⟨h2, h3, h1, h0, trivial⟩

theorem trail_routes {ok : Cell → Prop} {b : Cell} {q r : Quarter} (hq : Block ok b q)
    (hr : Block ok b r) : ∀ w ∈ routes q r, w.length ≤ 12 ∧ Trail ok w b b := by
  have a := trail_loop hq
  have b := trail_loop hr
  have a' := trail_pool hq
  have b' := trail_pool hr
  intro w hw
  simp only [routes, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨by decide, rfl⟩
  · exact ⟨by simp [loop], a⟩
  · exact ⟨by simp [loop], b⟩
  · exact ⟨by simp [pool], a'⟩
  · exact ⟨by simp [pool], b'⟩
  · exact ⟨by simp [loop], a.append b⟩
  · exact ⟨by simp [loop, pool], a.append b'⟩
  · exact ⟨by simp [loop], b.append a⟩
  · exact ⟨by simp [loop, pool], a'.append b⟩
  · exact ⟨by simp [pool], a'.append b'⟩
  · exact ⟨by simp [pool], b'.append a'⟩
  · exact ⟨by simp [loop], (a.append b).append a⟩

/-- **Room lemma.** In a room the cube can turn freely, with at most 12 rolls. -/
theorem room_free {ok : Cell → Prop} {b : Cell} : Room ok b → Free ok 12 b := by
  intro ⟨q, r, ne, hq, hr⟩ c e same
  have turn : ∃ w ∈ routes q r, turns w c = e := by
    rcases same with ⟨hc, he⟩ | ⟨hc, he⟩
    · exact group_even q r ne c hc e he
    · exact group_odd q r ne c hc e he
  obtain ⟨w, hw, turn⟩ := turn
  obtain ⟨len, t⟩ := trail_routes hq hr w hw
  exact ⟨w, len, t, turn⟩

/-! ## Twelve ways to stand on every cell -/

/-- Color of the cell on a checkerboard against parity of the cube. No roll changes it. -/
def Hue (p : Cell) (c : Cube) : Prop := (p.1 + p.2) % 2 = 0 ↔ c ∈ evens

theorem hue_roll (d : Dir) (p : Cell) {c : Cube} (h : c ∈ evens ∨ c ∈ odds) :
    Hue (go d p) (roll d c) ↔ Hue p c := by
  have flip : (roll d c ∈ evens) ↔ ¬ c ∈ evens := by
    rcases h with h | h
    · exact ⟨fun k => absurd (roll_even d c h) (even_not_odd _ k), fun k => absurd h k⟩
    · exact ⟨fun _ k => even_not_odd _ k h, fun _ => roll_odd d c h⟩
  have cell : ((go d p).1 + (go d p).2) % 2 = 0 ↔ ¬ (p.1 + p.2) % 2 = 0 := by
    cases d <;> simp only [go] <;> omega
  unfold Hue
  rw [flip, cell]
  exact ⟨fun h => ⟨fun a => Classical.byContradiction fun b => h.2 b a,
      fun b => Classical.byContradiction fun a => h.1 a b⟩,
    fun h => ⟨fun a b => a (h.2 b), fun b a => b (h.1 a)⟩⟩

theorem play_trail {P : List Peg} {L : List Shape} : ∀ {w : List Dir} {p q : Cell} {c : Cube},
    Trail (Bare floor P) w p q → Play floor w.length ⟨p, c, P, L⟩ ⟨q, turns w c, P, L⟩
  | [], _, _, _, h => by cases h; exact .stop _
  | d :: w, _, _, c, h => by
    have := (roam (L := L) (c := c) d rfl rfl h.1).trans (play_trail (w := w) h.2)
    rwa [Nat.add_comm] at this

/-- Follow a bare walk from a given stance. -/
theorem forth {P : List Peg} {L : List Shape} {n : Nat} {p q : Cell}
    (w : Walk (Bare floor P) n p q) (c : Cube) (hc : c ∈ evens ∨ c ∈ odds) :
    ∃ e, (e ∈ evens ∨ e ∈ odds) ∧ (Hue q e ↔ Hue p c) ∧
      Play floor n ⟨p, c, P, L⟩ ⟨q, e, P, L⟩ := by
  induction w with
  | stop => exact ⟨c, hc, Iff.rfl, .stop _⟩
  | step d _ o ih =>
    obtain ⟨e, he, hue, play⟩ := ih
    exact ⟨roll d e, roll_real d he, (hue_roll d _ he).trans hue, play.trans (roam d rfl rfl o)⟩

/-- Follow a bare walk so as to arrive in a given stance. -/
theorem into {P : List Peg} {L : List Shape} {n : Nat} {p q : Cell}
    (w : Walk (Bare floor P) n p q) : ∀ (e : Cube), (e ∈ evens ∨ e ∈ odds) →
    ∃ c, (c ∈ evens ∨ c ∈ odds) ∧ (Hue q e ↔ Hue p c) ∧
      Play floor n ⟨p, c, P, L⟩ ⟨q, e, P, L⟩ := by
  induction w with
  | stop => intro e he; exact ⟨e, he, Iff.rfl, .stop _⟩
  | @step n p q d _ o ih =>
    intro e he
    obtain ⟨c, hc, hue, play⟩ := ih (roll (back d) e) (roll_real _ he)
    have h := hue_roll d q (roll_real (back d) he)
    rw [back_roll] at h
    exact ⟨c, hc, h.trans hue, play.trans (roam d rfl (back_roll d e) o)⟩

/-- **Twelve ways to stand.** If n bare steps lead to a cell b where the cube can turn
    freely and m more lead to q, then the cube can stand on q in every way that the
    parity allows, after at most n + K + m rolls and without touching a peg. -/
theorem every_stance {P : List Peg} {L : List Shape} {n m K : Nat} {p b q : Cell} {c e : Cube}
    (hc : c ∈ evens ∨ c ∈ odds) (he : e ∈ evens ∨ e ∈ odds)
    (w : Walk (Bare floor P) n p b) (free : Free (Bare floor P) K b)
    (w' : Walk (Bare floor P) m b q) (hue : Hue q e ↔ Hue p c) :
    ∃ k, k ≤ n + K + m ∧ Play floor k ⟨p, c, P, L⟩ ⟨q, e, P, L⟩ := by
  obtain ⟨c1, r1, h1, p1⟩ := forth (L := L) w c hc
  obtain ⟨c2, r2, h2, p2⟩ := into (L := L) w' e he
  have iff : c1 ∈ evens ↔ c2 ∈ evens := by
    have : Hue b c1 ↔ Hue b c2 := h1.trans (hue.symm.trans h2)
    unfold Hue at this
    by_cases even : (b.1 + b.2) % 2 = 0
    · simp only [even, true_iff] at this; exact this
    · simp only [even, false_iff] at this; exact Decidable.not_iff_not.1 this
  have same : Same c1 c2 := by
    rcases r1 with r1 | r1
    · exact .inl ⟨r1, iff.1 r1⟩
    · rcases r2 with r2 | r2
      · exact absurd r1 (even_not_odd _ (iff.2 r2))
      · exact .inr ⟨r1, r2⟩
  obtain ⟨t, len, trail, turn⟩ := free c1 c2 same
  have mid := play_trail (L := L) (c := c1) trail
  rw [turn] at mid
  exact ⟨n + t.length + m, by omega, (p1.trans mid).trans p2⟩

/-! ## (B) The room theorem -/

/-- **One pickup.** n steps to b, at most K rolls there, m steps to a cell beside the peg,
    and one more roll take the peg, whatever its shape. -/
theorem collect {s : State} (F : Fair floor s) {n m K : Nat} {b q : Cell} {d : Dir} {g : Peg}
    (w : Walk (Bare floor s.pegs) n s.pos b) (free : Free (Bare floor s.pegs) K b)
    (w' : Walk (Bare floor s.pegs) m b q) (hg : g ∈ s.pegs) (at_ : g.cell = go d q)
    (ok : floor g.cell) :
    ∃ k c, k ≤ n + K + m + 1 ∧
      Play floor k s ⟨g.cell, c, s.pegs.filter (· ≠ g), g.shape :: s.full⟩ := by
  have pick : ∃ e, (e ∈ evens ∨ e ∈ odds) ∧ (Hue q e ↔ Hue s.pos s.cube) ∧
      (roll d e).down = g.shape := by
    obtain ⟨⟨e, he, fe⟩, ⟨o, ho, fo⟩⟩ := any_pocket d g.shape
    have ne : o ∉ evens := fun h => even_not_odd _ h ho
    by_cases even : (q.1 + q.2) % 2 = 0 <;> by_cases hue : Hue s.pos s.cube
    · exact ⟨e, .inl he, by simp [Hue, even, he]; exact hue, fe⟩
    · exact ⟨o, .inr ho, by simp [Hue, even, ne]; exact hue, fo⟩
    · exact ⟨o, .inr ho, by simp [Hue, even, ne]; exact hue, fo⟩
    · exact ⟨e, .inl he, by simp [Hue, even, he]; exact hue, fe⟩
  obtain ⟨e, he, hue, fits⟩ := pick
  obtain ⟨k, hk, play⟩ := every_stance (L := s.full) F.real he w free w' hue
  rw [at_] at ok
  refine ⟨k + 1, roll d e, by omega, ?_⟩
  rw [at_]
  exact .step play (.take (s := ⟨q, e, s.pegs, s.full⟩) d g ok hg at_ fits (F.empty g hg))

/-- A walk over the floor either meets no peg or meets a first one. -/
theorem first_peg {P : List Peg} {n : Nat} {p r : Cell} (w : Walk floor n p r) :
    Walk (Bare floor P) n p r ∨ ∃ m q d g, m + 1 ≤ n ∧ g ∈ P ∧
      Walk (Bare floor P) m p q ∧ g.cell = go d q ∧ floor g.cell := by
  induction w with
  | stop => exact .inl (.stop _)
  | @step n p q d _ o ih =>
    rcases ih with ih | ⟨m, q', d', g, le, rest⟩
    · by_cases h : ∃ g ∈ P, g.cell = go d q
      · obtain ⟨g, hg, e⟩ := h
        exact .inr ⟨n, q, d, g, Nat.le_refl _, hg, ih, e, e ▸ o⟩
      · exact .inl (.step d ih ⟨o, fun g hg e => h ⟨g, hg, e⟩⟩)
    · exact .inr ⟨m, q', d', g, Nat.le_succ_of_le le, rest⟩

theorem one_fewer {g : Peg} : ∀ {P : List Peg}, g ∈ P → (P.filter (· ≠ g)).length + 1 ≤ P.length
  | h :: P, hg => by
    by_cases e : h = g
    · have := List.length_filter_le (fun x => decide (x ≠ g)) P
      simp [List.filter_cons, e] at this ⊢
      omega
    · have mem : g ∈ P := by
        rcases List.mem_cons.1 hg with k | k
        · exact absurd k.symm e
        · exact k
      have := one_fewer mem
      simp [List.filter_cons, e] at this ⊢
      omega

/-- **Roll bound.** Let the cube be able to turn freely at b with K rolls, and let the cube
    and every peg be within D steps of b. Then each peg costs at most 2D + K rolls. -/
theorem win_within (D K : Nat) (b : Cell) : ∀ (k : Nat) (s : State), s.pegs.length ≤ k →
    Fair floor s → Bare floor s.pegs b → (∃ n, n ≤ D ∧ Walk (Bare floor s.pegs) n s.pos b) →
    Free (Bare floor s.pegs) K b → (∀ g ∈ s.pegs, ∃ i, i ≤ D ∧ Walk floor i b g.cell) →
    ∃ n, n ≤ k * (2 * D + K) ∧ WinsIn floor n s := by
  intro k
  induction k with
  | zero =>
    intro s hk _ _ _ _ _
    exact ⟨0, Nat.zero_le _, s, .stop s, List.length_eq_zero.1 (Nat.le_zero.1 hk)⟩
  | succ k ih =>
    intro s hk F hb near free far
    cases hp : s.pegs with
    | nil => exact ⟨0, Nat.zero_le _, s, .stop s, hp⟩
    | cons g0 rest =>
      have h0 : g0 ∈ s.pegs := hp ▸ List.mem_cons_self _ _
      obtain ⟨i0, le0, w0⟩ := far g0 h0
      obtain ⟨m, q, d, g, le, hg, wq, at_, ok⟩ : ∃ m q d g, m + 1 ≤ i0 ∧ g ∈ s.pegs ∧
          Walk (Bare floor s.pegs) m b q ∧ g.cell = go d q ∧ floor g.cell := by
        rcases first_peg (P := s.pegs) w0 with h | h
        · exact absurd rfl ((h.last hb).2 g0 h0)
        · exact h
      obtain ⟨n, len, wb⟩ := near
      obtain ⟨j, c, hj, play⟩ := collect F wb free wq hg at_ ok
      have easier : ∀ c, Bare floor s.pegs c → Bare floor (s.pegs.filter (· ≠ g)) c :=
        fun c h => ⟨h.1, fun x hx => h.2 x (mem_rest.1 hx).1⟩
      have home : Walk (Bare floor (s.pegs.filter (· ≠ g))) (1 + m) g.cell b := by
        have one : Walk (Bare floor (s.pegs.filter (· ≠ g))) 1 g.cell q := by
          have := Walk.step (ok := Bare floor (s.pegs.filter (· ≠ g))) (back d) (.stop g.cell)
            (by rw [at_, go_back]; exact easier _ (wq.last hb))
          rwa [show go (back d) g.cell = q by rw [at_, go_back]] at this
        exact one.trans ((wq.symm hb).mono easier)
      obtain ⟨i, hi, t, play', done⟩ := ih ⟨g.cell, c, s.pegs.filter (· ≠ g), g.shape :: s.full⟩
        (by have := one_fewer hg; simp only; omega) (F.play play) (easier b hb)
        ⟨1 + m, by omega, home⟩ (free.mono easier) (fun x hx => far x (mem_rest.1 hx).1)
      refine ⟨j + i, ?_, t, play.trans play', done⟩
      rw [Nat.succ_mul]
      omega

/-- Every collected peg was rolled onto, so it was joined to the start. -/
theorem visited {n : Nat} {s t : State} (h : Play floor n s t) :
    Walk floor n s.pos t.pos ∧ ∀ g ∈ s.pegs, g ∈ t.pegs ∨ Joined floor s.pos g.cell := by
  induction h with
  | stop => exact ⟨.stop _, fun g hg => .inl hg⟩
  | step _ r ih =>
    obtain ⟨w, all⟩ := ih
    cases r with
    | bare d ok _ => exact ⟨.step d w ok, all⟩
    | take d g ok _ at_ _ _ =>
      refine ⟨.step d w ok, fun x hx => ?_⟩
      rcases all x hx with h | h
      · by_cases e : x = g
        · exact .inr ⟨_, by rw [e, at_]; exact .step d w ok⟩
        · exact .inl (mem_rest.2 ⟨h, e⟩)
      · exact .inr h

/-- Finitely many walks have a common bound. -/
theorem common_bound {ok : Cell → Prop} {b : Cell} : ∀ (P : List Peg),
    (∀ g ∈ P, Joined ok b g.cell) → ∃ D, ∀ g ∈ P, ∃ i, i ≤ D ∧ Walk ok i b g.cell
  | [], _ => ⟨0, fun g hg => absurd hg (List.not_mem_nil _)⟩
  | h :: P, all => by
    obtain ⟨D, hD⟩ := common_bound P fun g hg => all g (List.mem_cons_of_mem _ hg)
    obtain ⟨i, w⟩ := all h (List.mem_cons_self _ _)
    refine ⟨D + i, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with e | hg
    · exact ⟨i, by omega, e ▸ w⟩
    · obtain ⟨j, le, w⟩ := hD g hg
      exact ⟨j, by omega, w⟩

/-- **(B), general form.** If the cube can reach, over bare cells, a cell where it can turn
    freely, then the game can be won exactly when no peg is cut off by posts or edges. -/
theorem turning_theorem {s : State} (F : Fair floor s) {b : Cell} {K : Nat}
    (near : Joined (Bare floor s.pegs) s.pos b) (free : Free (Bare floor s.pegs) K b) :
    CanWin floor s ↔ ∀ g ∈ s.pegs, Joined floor s.pos g.cell := by
  constructor
  · intro ⟨n, t, play, done⟩ g hg
    rcases (visited play).2 g hg with h | h
    · rw [done] at h; exact absurd h (List.not_mem_nil _)
    · exact h
  · intro all
    obtain ⟨n, wb⟩ := near
    have home : Walk floor n b s.pos := (wb.symm F.here).mono fun _ h => h.1
    obtain ⟨D, hD⟩ := common_bound (ok := floor) (b := b) s.pegs fun g hg =>
      let ⟨i, w⟩ := all g hg
      ⟨n + i, home.trans w⟩
    obtain ⟨m, _, win⟩ := win_within (D + n) K b _ s (Nat.le_refl _) F (wb.last F.here)
      ⟨n, by omega, wb⟩ free fun g hg =>
        let ⟨i, le, w⟩ := hD g hg
        ⟨i, by omega, w⟩
    exact ⟨m, win⟩

/-- **(B) Room theorem.** If the cube can walk over bare cells to two different bare 2x2
    blocks that share a cell, for example to a bare 2x3 block, then the game can be won
    exactly when no peg is cut off from the cube by posts or by the edge. -/
theorem room_theorem {s : State} (F : Fair floor s) {b : Cell}
    (near : Joined (Bare floor s.pegs) s.pos b) (room : Room (Bare floor s.pegs) b) :
    CanWin floor s ↔ ∀ g ∈ s.pegs, Joined floor s.pos g.cell :=
  turning_theorem F near (room_free room)

/-- The room theorem for a bare block of 3 x 2 or 2 x 3 cells with south-west corner (x, y). -/
theorem block_theorem {s : State} (F : Fair floor s) (x y w h : Int)
    (size : (w = 3 ∧ h = 2) ∨ (w = 2 ∧ h = 3))
    (bare : ∀ i j : Int, 0 ≤ i → i < w → 0 ≤ j → j < h → Bare floor s.pegs (x + i, y + j))
    (near : Joined (Bare floor s.pegs) s.pos (x, y)) :
    CanWin floor s ↔ ∀ g ∈ s.pegs, Joined floor s.pos g.cell := by
  obtain ⟨n, walk⟩ := near
  rcases size with ⟨hw, hh⟩ | ⟨hw, hh⟩ <;> subst hw hh
  · have b := bare 1 0 (by omega) (by omega) (by omega) (by omega)
    rw [Int.add_zero] at b
    exact room_theorem F ⟨_, .step .E walk b⟩
      (room_wide x y fun i j a b c d => bare i j a (by omega) c (by omega))
  · have b := bare 0 1 (by omega) (by omega) (by omega) (by omega)
    rw [Int.add_zero] at b
    exact room_theorem F ⟨_, .step .N walk b⟩
      (room_tall x y fun i j a b c d => bare i j a (by omega) c (by omega))

/-- **Roll bound for a room.** If the cube and all pegs are within D steps of the shared
    cell, the whole game takes at most 2D + 12 rolls for each peg. -/
theorem room_bound {s : State} (F : Fair floor s) {b : Cell} {D : Nat}
    (room : Room (Bare floor s.pegs) b)
    (near : ∃ n, n ≤ D ∧ Walk (Bare floor s.pegs) n s.pos b)
    (far : ∀ g ∈ s.pegs, ∃ i, i ≤ D ∧ Walk floor i b g.cell) :
    ∃ n, n ≤ s.pegs.length * (2 * D + 12) ∧ WinsIn floor n s :=
  have here : Bare floor s.pegs b := let ⟨_, _, _, q, _⟩ := room; q.1
  win_within D 12 b _ s (Nat.le_refl _) F here near (room_free room) far

/-! ## What the generator may use -/

/-- **Never stuck, both ways.** No legal play changes whether the game can be won, so a
    solver may take any peg it can get, in any order, and never has to go back. -/
theorem solvable_iff {k : Nat} {s t : State} (F : Fair floor s) (h : Play floor k s t) :
    CanWin floor s ↔ CanWin floor t :=
  ⟨fun ⟨_, win⟩ => ⟨_, never_stuck F win h⟩,
   fun ⟨_, u, play, done⟩ => ⟨_, u, h.trans play, done⟩⟩

/-- **No check needed.** With a room, neither the shapes nor the first twist matter: two
    set-ups with the cube and the pegs in the same cells can both be won or neither. -/
theorem shapes_never_matter {s t : State} (F : Fair floor s) (G : Fair floor t)
    (start : t.pos = s.pos)
    (cells : ∀ c, (∃ g ∈ s.pegs, g.cell = c) ↔ (∃ g ∈ t.pegs, g.cell = c)) {b : Cell}
    (near : Joined (Bare floor s.pegs) s.pos b) (room : Room (Bare floor s.pegs) b) :
    CanWin floor s ↔ CanWin floor t := by
  have bare : ∀ c, Bare floor s.pegs c → Bare floor t.pegs c := fun c h =>
    ⟨h.1, fun g hg e => by
      obtain ⟨x, hx, ex⟩ := (cells c).2 ⟨g, hg, e⟩
      exact h.2 x hx ex⟩
  obtain ⟨n, w⟩ := near
  rw [turning_theorem F ⟨n, w⟩ (room_free room),
    turning_theorem G (b := b) ⟨n, start ▸ w.mono bare⟩ ((room_free room).mono bare), start]
  constructor
  · intro all g hg
    obtain ⟨x, hx, e⟩ := (cells g.cell).2 ⟨g, hg, rfl⟩
    exact e ▸ all x hx
  · intro all g hg
    obtain ⟨x, hx, e⟩ := (cells g.cell).1 ⟨g, hg, rfl⟩
    exact e ▸ all x hx

/-- Pockets and pegs run out together: if at the start every pocket is either full or has
    its peg on the board, then this stays so, and at a win every pocket is full. -/
theorem cube_is_whole {n : Nat} {s t : State} (F : Fair floor s)
    (kit : ∀ f, f ∈ s.full ∨ ∃ g ∈ s.pegs, g.shape = f) (h : Play floor n s t)
    (done : t.pegs = []) : ∀ f, f ∈ t.full := by
  have keep : ∀ f, f ∈ t.full ∨ ∃ g ∈ t.pegs, g.shape = f := by
    clear done
    induction h with
    | stop => exact kit
    | step _ r ih =>
      cases r with
      | bare => exact ih F kit
      | take d g _ _ _ _ _ =>
        intro f
        rcases ih F kit f with h | ⟨x, hx, e⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · by_cases same : x = g
          · exact .inl (by rw [← e, same]; exact List.mem_cons_self _ _)
          · exact .inr ⟨x, mem_rest.2 ⟨hx, same⟩, e⟩
  intro f
  rcases keep f with h | ⟨g, hg, _⟩
  · exact h
  · rw [done] at hg; exact absurd hg (List.not_mem_nil _)

/-! ## Smaller shapes are not enough

Two boards with one peg that is not cut off and still cannot be collected. Each proof
lists every place and stance the cube can have (`R`) and checks that no roll leaves the list. -/

/-- If the finite list R is closed under rolls and never fits the peg, the game is lost. -/
theorem lost (B : List Cell) (g : Peg) (R : List (Cell × Cube)) (s : State)
    (start : (s.pos, s.cube) ∈ R ∧ s.pegs = [g])
    (shut : ∀ x ∈ R, ∀ d ∈ [Dir.E, .W, .N, .S], go d x.1 ∈ B →
      (g.cell = go d x.1 → (roll d x.2).down ≠ g.shape) ∧
      (g.cell ≠ go d x.1 → (go d x.1, roll d x.2) ∈ R)) : ¬ CanWin (· ∈ B) s := by
  intro ⟨n, t, play, done⟩
  have dirs : ∀ d : Dir, d ∈ [Dir.E, .W, .N, .S] := by intro d; cases d <;> decide
  have stay : (t.pos, t.cube) ∈ R ∧ t.pegs = [g] := by
    clear done
    induction play with
    | stop => exact start
    | step _ r ih =>
      obtain ⟨inR, pegs⟩ := ih start
      cases r with
      | bare d ok free =>
        exact ⟨(shut _ inR d (dirs d) ok).2 (free g (pegs ▸ List.mem_cons_self _ _)), pegs⟩
      | take d x ok mem at_ fits _ =>
        have e : x = g := by rw [pegs] at mem; exact List.mem_singleton.1 mem
        subst e
        exact absurd fits ((shut _ inR d (dirs d) ok).1 at_)
  rw [done] at stay
  exact absurd stay.2 (by simp)

/-- The places and stances met while rolling along a word. -/
def along : List Dir → Cell × Cube → List (Cell × Cube)
  | [], x => [x]
  | d :: w, x => x :: along w (go d x.1, roll d x.2)

/-- The cube stands on (0,0) with the full star pocket down; one peg of shape f lies on c. -/
def one (c : Cell) (f : Shape) : State := ⟨(0, 0), home, [⟨c, f⟩], [0]⟩

theorem one_fair (B : List Cell) (c : Cell) (f : Shape) (h : (0, 0) ∈ B) (hc : c ≠ (0, 0))
    (hf : f ≠ 0) : Fair (· ∈ B) (one c f) := by
  refine ⟨.inl home_even, ⟨h, ?_⟩, ?_, ?_, ?_⟩ <;> simp [one] <;> assumption

/-- A 2x2 block with a peg beside it. -/
def blockBoard : List Cell := [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)]

/-- A ring of eight cells around one post, with a peg beside it. -/
def ringBoard : List Cell :=
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (3, 0)]

theorem walk_east (B : List Cell) : ∀ n : Nat, (∀ i : Nat, i < n → ((i : Int) + 1, 0) ∈ B) →
    Walk (· ∈ B) n (0, 0) ((n : Int), 0)
  | 0, _ => .stop _
  | n + 1, h => by
    have := Walk.step (ok := (· ∈ B)) .E (walk_east B n fun i hi => h i (by omega)) (h n (by omega))
    simpa [go] using this

/-- **A 2x2 block is not enough.** The square beside it is not cut off but is out of reach.
    The disc in the same cell takes two rolls, so here the shape decides. -/
theorem block_is_not_enough :
    Fair (· ∈ blockBoard) (one (2, 0) 2) ∧ Joined (· ∈ blockBoard) (0, 0) (2, 0) ∧
    ¬ CanWin (· ∈ blockBoard) (one (2, 0) 2) ∧ WinsIn (· ∈ blockBoard) 2 (one (2, 0) 1) := by
  refine ⟨one_fair _ _ _ (by decide) (by decide) (by decide),
    ⟨2, walk_east _ 2 (by decide)⟩, ?_, ?_⟩
  · exact lost _ ⟨(2, 0), 2⟩ (along [.E, .N, .W, .S, .E, .N, .W, .S, .E, .N, .W] ((0, 0), home)) _
      ⟨by decide, rfl⟩ (by decide)
  · refine ⟨_, .step (.step (.stop _) (.bare .E ?_ ?_)) (.take .E ⟨(2, 0), 1⟩ ?_ ?_ ?_ ?_ ?_), ?_⟩ <;>
      decide

/-- **A ring around one post is not enough.** A lap changes nothing: the cube comes back
    exactly as it was, so only one pocket can ever come down on the peg. -/
theorem ring_is_not_enough :
    (∀ c ∈ evens ++ odds, turns [.E, .E, .N, .N, .W, .W, .S, .S] c = c) ∧
    Joined (· ∈ ringBoard) (0, 0) (3, 0) ∧
    ∀ f, f ≠ 0 → f ≠ 5 →
      Fair (· ∈ ringBoard) (one (3, 0) f) ∧ ¬ CanWin (· ∈ ringBoard) (one (3, 0) f) := by
  refine ⟨by decide, ⟨3, walk_east _ 3 (by decide)⟩, fun f h0 h5 =>
    ⟨one_fair _ _ _ (by decide) (by decide) h0, ?_⟩⟩
  refine lost _ ⟨(3, 0), f⟩ (along [.E, .E, .N, .N, .W, .W, .S] ((0, 0), home)) _
    ⟨List.mem_cons_self _ _, rfl⟩ ?_
  revert f
  decide

end Pockets

#print axioms Pockets.never_stuck
#print axioms Pockets.solvable_iff
#print axioms Pockets.every_stance
#print axioms Pockets.win_within
#print axioms Pockets.turning_theorem
#print axioms Pockets.room_theorem
#print axioms Pockets.block_theorem
#print axioms Pockets.room_bound
#print axioms Pockets.shapes_never_matter
#print axioms Pockets.cube_is_whole
#print axioms Pockets.block_is_not_enough
#print axioms Pockets.ring_is_not_enough
