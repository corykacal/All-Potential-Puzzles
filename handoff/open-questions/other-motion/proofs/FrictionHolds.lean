-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A hand that only pushes needs no latch: one loose plate that it can't touch is enough.

Prepend `Motion.lean`.

Solid parts that are free to slide can always slide back. `OneLatch.lean` adds one latch and gets
every finite puzzle, also with one-way moves. This file asks what happens without a latch when the
hand only pushes. The parts are solids made of unit cubes, of any shape and number, in a hollow of
any shape. The hand holds a part and goes one step. What is in the way is pushed ahead. Nothing is
pulled, and what is not pushed stays where it is, because friction holds it. If something would
have to go into a wall, the push fails.

What is proved:

* `touch_all`. If one finger can touch every part, then every play can be taken back. Pushing
  alone, without pulling, makes no move of no return.
* `hands_fair`. If the hands can hold several parts at once, one push takes one push back.
* `one_loose_plate`. Two moving parts are enough for every finite puzzle, one-way moves included,
  when the hand can touch only one of them. The hand moves a peg in the groove of a fixed board. A
  loose plate with bumps lies on the board. The board and the peg are the same for all puzzles with
  N positions, and only the bumps of the plate change. The groove measures 5 N by 4 N cells. Plays
  in which the shown position changes k times are the solutions with k moves.
* `every_puzzle`. So every finite puzzle with at least one position is such a board.
* `out_of_reach_needed` and `plate_in_reach`. A part out of reach is needed. If every part can be
  touched, every move of the puzzle can be taken back by some row of moves. In the board above this
  happens as soon as one finger can also push the plate.
* `plate_one_piece` and `walls_one_piece`. The plate is one solid piece and so are the walls.
* `ends_iff` and `gaps_close`. Blocks in a channel that are pushed only from its two ends lose
  their gaps one after the other and never get them back.

How the board works. Tiles lie in N rows and N columns. The plate has one step of room, from west
to east. While it is in the west, its bumps close all columns, the peg can walk in its row, and the
row is the position. While it is in the east, its bumps close all rows, the peg can walk in its
column, and the column is the position. In the tile of row u and column v there is a bump beside
the peg only if the puzzle has a move from u to v. There the peg can push the plate to the east.
Then it is in column v. It can't push the plate back there, because the bump is ahead of it and not
behind it. Only in the tile with row v and column v there is a bump on the other side. There the
peg pushes the plate to the west and is in row v.

What was known. J. Culberson, Sokoban is PSPACE-complete (1997, technical report TR 97-02,
University of Alberta, https://era.library.ualberta.ca/files/zw12z681d/TR97-02.pdf), has a passage
that a pusher can use in one direction as often as it likes, with a box that stays there. So one
pusher and one box for every one-way move were known to be enough for a walk. Bosboom, Demaine and
others (2020, https://arxiv.org/abs/2006.01256) show that closing doors simulate every finite
gadget. That one pushed part in all is enough, with exact move counts, was not found in a short
search. That is not a proof that no earlier source exists.

What is not covered. Friction is used only as the rule that a part stays when it is not pushed. Its
size, jamming and tilting are not treated. Parts are whole cubes, they never turn, and nothing is
said about gaps. The hollow is closed, so how the hand holds the peg is not treated, and the lid
has to come off to exchange the plate. The steps of the peg between two moves are not counted. The
starts are the homes of the peg with the plate in the west. For the row of blocks, a push from an
end is given as a rule about places and not derived from solids.
-/

namespace FrictionHolds
open Motion Classical

/-! ### Solids and a hand that pushes -/

/-- A unit cube of space, or a shift by whole cubes. -/
@[ext] structure Cell where
  x : Int
  y : Int
  z : Int

/-- The six directions of a push. -/
inductive Dir
  | east | west | north | south | up | down

def Dir.flip : Dir → Dir
  | east => west
  | west => east
  | north => south
  | south => north
  | up => down
  | down => up

/-- The cube one step further. -/
def Cell.go (c : Cell) : Dir → Cell
  | .east => ⟨c.x + 1, c.y, c.z⟩
  | .west => ⟨c.x - 1, c.y, c.z⟩
  | .north => ⟨c.x, c.y + 1, c.z⟩
  | .south => ⟨c.x, c.y - 1, c.z⟩
  | .up => ⟨c.x, c.y, c.z + 1⟩
  | .down => ⟨c.x, c.y, c.z - 1⟩

/-- Solid parts made of unit cubes in a hollow. Everything that is not hollow is wall. -/
structure Box (I : Type) where
  solid : I → Cell → Prop
  hollow : Cell → Prop

variable {I P : Type}

/-- In the arrangement `a` the part `i` fills the cube `c`. Parts shift and never turn. -/
def Box.Fills (B : Box I) (a : I → Cell) (i : I) (c : Cell) : Prop :=
  B.solid i ⟨c.x - (a i).x, c.y - (a i).y, c.z - (a i).z⟩

/-- No part is in a wall and no two parts share a cube. -/
structure Box.Legal (B : Box I) (a : I → Cell) : Prop where
  inside : ∀ i c, B.Fills a i c → B.hollow c
  apart : ∀ i j c, i ≠ j → B.Fills a i c → B.Fills a j c → False

/-- The parts that move when the hand holds the parts in `H` and goes one step in direction `d`.
These are the held parts, the parts in their way, the parts in the way of those, and so on. -/
inductive Box.Pushed (B : Box I) (a : I → Cell) (d : Dir) (H : I → Prop) : I → Prop
  | held {i} : H i → B.Pushed a d H i
  | next {i j c} : B.Pushed a d H i → B.Fills a i c → B.Fills a j (c.go d) → B.Pushed a d H j

/-- The parts in `M` go one step. All others stay where they are. -/
noncomputable def moved (a : I → Cell) (d : Dir) (M : I → Prop) (i : I) : Cell :=
  if M i then (a i).go d else a i

/-- One push. `hold H` says that the hand can hold exactly the parts in `H`. What is in the way is
pushed ahead. Nothing is pulled, and what is not pushed stays. If a part would have to go into a
wall, the push fails. -/
def Box.Push (B : Box I) (hold : (I → Prop) → Prop) (a b : I → Cell) : Prop :=
  ∃ H d, hold H ∧ B.Legal b ∧ b = moved a d (B.Pushed a d H)

/-- The hand holds one part at a time, and only parts that it can touch. -/
def finger (touch : I → Prop) (H : I → Prop) : Prop := ∃ h, touch h ∧ H = fun i => i = h

/-- The hand holds as many parts as it likes at a time, and only parts that it can touch. -/
def hands (touch : I → Prop) (H : I → Prop) : Prop := ∀ i, H i → touch i

/-- What pushes can make of an arrangement. -/
inductive Box.Reach (B : Box I) (hold : (I → Prop) → Prop) (a : I → Cell) : (I → Cell) → Prop
  | stay : B.Reach hold a a
  | push {b c} : B.Reach hold a b → B.Push hold b c → B.Reach hold a c

/-- The box as a mechanism. Its states are the arrangements that pushes reach from a start. -/
def Box.mech (B : Box I) (hold : (I → Prop) → Prop) (start : (I → Cell) → Prop)
    (look : (I → Cell) → P) : Mech P where
  State := { a : I → Cell // ∃ b, start b ∧ B.Reach hold b a }
  step a b := B.Push hold a.1 b.1
  look a := look a.1

/-! ### A hand that can touch everything loses nothing -/

theorem go_flip (c : Cell) (d : Dir) : (c.go d).go d.flip = c := by
  cases d <;> simp [Cell.go, Dir.flip]

theorem flip_go (c : Cell) (d : Dir) : (c.go d.flip).go d = c := by
  cases d <;> simp [Cell.go, Dir.flip]

section back

variable {B : Box I} {a : I → Cell} {d : Dir} {D : I → Prop} {i : I} {c : Cell}

theorem fills_moved (h : D i) : B.Fills (moved a d D) i (c.go d) ↔ B.Fills a i c := by
  have e : moved a d D i = (a i).go d := if_pos h
  unfold Box.Fills
  rw [e]
  have : ∀ p q : Cell, p = q → (B.solid i p ↔ B.solid i q) := fun p q h => by rw [h]
  apply this
  cases d <;> simp only [Cell.go, Cell.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega

theorem fills_still (h : ¬ D i) : B.Fills (moved a d D) i c ↔ B.Fills a i c := by
  have e : moved a d D i = a i := if_neg h
  unfold Box.Fills
  rw [e]

/-- While the parts in `D` are one step ahead of a legal arrangement, pushing some of them back
moves only parts that are ahead. Fewer parts `E` are ahead then, and the arrangement is legal. -/
theorem pull_back (H : I → Prop) (ha : B.Legal a) (hr : B.Legal (moved a d D))
    (sub : ∀ i, H i → D i) : ∃ E : I → Prop,
      (∀ i, E i ↔ D i ∧ ¬ B.Pushed (moved a d D) d.flip H i) ∧
      moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) = moved a d E ∧
      B.Legal (moved a d E) := by
  have key : ∀ i, B.Pushed (moved a d D) d.flip H i → D i := by
    intro i p
    induction p with
    | held h => exact sub _ h
    | @next i j c _ f g ih =>
      apply Classical.byContradiction
      intro no
      rw [fills_still no] at g
      have f' : B.Fills a i (c.go d.flip) := by
        rw [← fills_moved (d := d) ih, flip_go]
        exact f
      exact ha.apart i j _ (fun e => no (e ▸ ih)) f' g
  obtain ⟨E, hE⟩ : ∃ E : I → Prop, ∀ i, E i ↔ D i ∧ ¬ B.Pushed (moved a d D) d.flip H i :=
    ⟨_, fun _ => Iff.rfl⟩
  have up : ∀ {i c}, E i → B.Fills (moved a d E) i c → B.Fills (moved a d D) i c := by
    intro i c p f
    rw [← flip_go c d] at f ⊢
    rw [fills_moved p] at f
    rw [fills_moved ((hE i).1 p).1]
    exact f
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · funext i
    by_cases p : B.Pushed (moved a d D) d.flip H i
    · have q : D i := key i p
      have r : ¬ E i := fun h => ((hE i).1 h).2 p
      have e : moved a d D i = (a i).go d := if_pos q
      have e' : moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) i =
        (moved a d D i).go d.flip := if_pos p
      have e'' : moved a d E i = a i := if_neg r
      rw [e', e'', e, go_flip]
    · have e' : moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) i =
        moved a d D i := if_neg p
      rw [e']
      by_cases q : D i <;> simp [moved, hE, p, q]
  · intro i c f
    by_cases p : E i
    · exact hr.inside i c (up p f)
    · rw [fills_still p] at f
      exact ha.inside i c f
  · have half : ∀ i j c, E i → ¬ E j → i ≠ j → B.Fills (moved a d E) i c →
        B.Fills (moved a d E) j c → False := by
      intro i j c p q ne f g
      rw [fills_still q] at g
      have f' := up p f
      by_cases dj : D j
      · have pj : B.Pushed (moved a d D) d.flip H j :=
          Classical.byContradiction fun no => q ((hE j).2 ⟨dj, no⟩)
        have g' : B.Fills (moved a d D) j (c.go d) := (fills_moved dj).2 g
        exact ((hE i).1 p).2 (.next pj g' (by rw [go_flip]; exact f'))
      · exact hr.apart i j c ne f' ((fills_still dj).2 g)
    intro i j c ne f g
    by_cases p : E i
    · by_cases q : E j
      · rw [← flip_go c d] at f g
        rw [fills_moved p] at f
        rw [fills_moved q] at g
        exact ha.apart i j _ ne f g
      · exact half i j c p q ne f g
    · by_cases q : E j
      · exact half j i c q p ne.symm g f
      · rw [fills_still p] at f
        rw [fills_still q] at g
        exact ha.apart i j _ ne f g

/-- How many members of a list have a property. -/
noncomputable def count (D : I → Prop) (l : List I) : Nat := (l.filter fun i => decide (D i)).length

theorem count_le {D E : I → Prop} (sub : ∀ i, E i → D i) : ∀ l, count E l ≤ count D l
  | [] => Nat.le_refl _
  | i :: l => by
    have := count_le sub l
    unfold count at this ⊢
    by_cases e : E i
    · simp only [List.filter_cons, e, sub i e, decide_True, if_true, List.length_cons]
      omega
    · by_cases d : D i <;>
        simp only [List.filter_cons, e, d, decide_True, decide_False, if_true, List.length_cons,
          Bool.false_eq_true, if_false] <;> omega

theorem count_lt {D E : I → Prop} (sub : ∀ i, E i → D i) {i : I} (yes : D i) (no : ¬ E i) :
    ∀ l, i ∈ l → count E l < count D l
  | j :: l, h => by
    have := count_le sub l
    by_cases e : j = i
    · subst e
      unfold count at this ⊢
      simp only [List.filter_cons, yes, no, decide_True, decide_False, if_true, List.length_cons,
        Bool.false_eq_true, if_false]
      omega
    · have := count_lt sub yes no l ((List.mem_cons.1 h).resolve_left fun h => e h.symm)
      unfold count at this ⊢
      by_cases e : E j
      · simp only [List.filter_cons, e, sub j e, decide_True, if_true, List.length_cons]
        omega
      · by_cases d : D j <;>
          simp only [List.filter_cons, e, d, decide_True, decide_False, if_true, List.length_cons,
            Bool.false_eq_true, if_false] <;> omega

/-- One finger brings back all the parts that are ahead, one after the other. -/
theorem bring_back [Listed I] (touch : I → Prop) (all : ∀ i, touch i) (ha : B.Legal a) :
    ∀ n (D : I → Prop), count D Listed.all ≤ n → B.Legal (moved a d D) →
      B.Reach (finger touch) (moved a d D) a := by
  intro n
  induction n with
  | zero =>
    intro D small _
    have none : ∀ i, ¬ D i := fun i yes => by
      have := count_lt (D := D) (E := fun _ => False) (fun _ h => h.elim) yes id _
        (Listed.complete i)
      omega
    have e : moved a d D = a := by
      funext i
      simp [moved, none i]
    rw [e]
    exact .stay
  | succ n ih =>
    intro D small hr
    by_cases some : ∃ i, D i
    · obtain ⟨i, yes⟩ := some
      obtain ⟨E, hE, e, legal⟩ := pull_back (fun j => j = i) ha hr fun j h => h ▸ yes
      have less := count_lt (D := D) (E := E) (fun j h => ((hE j).1 h).1) yes
        (fun h => ((hE i).1 h).2 (.held rfl)) _ (Listed.complete i)
      have rest := ih _ (by omega) legal
      have first : B.Push (finger touch) (moved a d D) (moved a d E) :=
        ⟨_, d.flip, ⟨i, all i, rfl⟩, legal, e.symm⟩
      have join : ∀ {x y z : I → Cell}, B.Push (finger touch) x y → B.Reach (finger touch) y z →
          B.Reach (finger touch) x z := by
        intro x y z s r
        induction r with
        | stay => exact .push .stay s
        | push _ t ih => exact .push ih t
      exact join first rest
    · have e : moved a d D = a := by
        funext i
        exact if_neg fun h => some ⟨i, h⟩
      rw [e]
      exact .stay

end back

/-- Arrangements that pushes reach from a legal start are legal. -/
theorem reach_legal {B : Box I} {hold : (I → Prop) → Prop} {a b : I → Cell} (ha : B.Legal a)
    (r : B.Reach hold a b) : B.Legal b := by
  cases r with
  | stay => exact ha
  | push _ s =>
    obtain ⟨_, _, _, h, _⟩ := s
    exact h

/-- Pushes are steps of the mechanism. -/
theorem reach_play {B : Box I} {hold : (I → Prop) → Prop} {start : (I → Cell) → Prop}
    {look : (I → Cell) → P} {a b : I → Cell} (r : B.Reach hold a b) :
    ∀ ha, ∃ k hb, (B.mech hold start look).Play ⟨a, ha⟩ k ⟨b, hb⟩ := by
  intro ha
  induction r with
  | stay => exact ⟨0, ha, .stay⟩
  | @push b c _ s ih =>
    obtain ⟨k, hb, p⟩ := ih
    have hc : ∃ b, start b ∧ B.Reach hold b c := by
      obtain ⟨b', h, r⟩ := hb
      exact ⟨b', h, .push r s⟩
    have s' : (B.mech hold start look).step ⟨b, hb⟩ ⟨c, hc⟩ := s
    obtain ⟨j, q, _⟩ := Mech.Play.one s'
    exact ⟨k + j, _, p.trans q⟩

/-- **A hand that can touch every part loses nothing.** It holds one part at a time, it only
pushes, and every part that is not pushed stays. Still every push can be taken back, in several
pushes if need be. So there are no dead ends and no move is lost for good. The parts may have any
shape, and there may be any number of them. -/
theorem touch_all [Listed I] (B : Box I) (touch : I → Prop) (all : ∀ i, touch i)
    (start : (I → Cell) → Prop) (ok : ∀ a, start a → B.Legal a) (look : (I → Cell) → P)
    {s t : (B.mech (finger touch) start look).State} {k : Nat}
    (p : (B.mech (finger touch) start look).Play s k t) :
    ∃ j, (B.mech (finger touch) start look).Play t j s := by
  have one : ∀ {s t}, (B.mech (finger touch) start look).step s t →
      ∃ j, (B.mech (finger touch) start look).Play t j s := by
    intro s t h
    obtain ⟨H, d, _, legal, e⟩ := h
    obtain ⟨b, hb, r⟩ := s.2
    have back := bring_back touch all (reach_legal (ok b hb) r) _ (B.Pushed s.1 d H)
      (Nat.le_refl _) (e ▸ legal)
    rw [← e] at back
    obtain ⟨j, _, q⟩ := reach_play (start := start) (look := look) back t.2
    exact ⟨j, q⟩
  induction p with
  | stay => exact ⟨0, .stay⟩
  | still _ h _ ih =>
    obtain ⟨j, q⟩ := ih
    obtain ⟨m, r⟩ := one h
    exact ⟨m + j, r.trans q⟩
  | turn _ h _ ih =>
    obtain ⟨j, q⟩ := ih
    obtain ⟨m, r⟩ := one h
    exact ⟨m + j, r.trans q⟩

/-- **With both hands one push is enough.** If the hands can hold all the parts that have moved,
then every push is taken back by one push. -/
theorem hands_fair (B : Box I) (touch : I → Prop) (all : ∀ i, touch i)
    (start : (I → Cell) → Prop) (ok : ∀ a, start a → B.Legal a) (look : (I → Cell) → P) :
    (B.mech (hands touch) start look).Fair := by
  intro s t ⟨H, d, _, legal, e⟩
  obtain ⟨b, hb, r⟩ := s.2
  have ha := reach_legal (ok b hb) r
  rw [e] at legal
  obtain ⟨E, hE, e', _⟩ := pull_back (B.Pushed s.1 d H) ha legal fun _ h => h
  have back : moved s.1 d E = s.1 := by
    funext i
    exact if_neg fun h => ((hE i).1 h).2 (.held ((hE i).1 h).1)
  refine ⟨B.Pushed s.1 d H, d.flip, fun i _ => all i, ha, ?_⟩
  rw [e, e', back]

/-! ### The groove board, the plate and the peg -/

/-- The two moving parts. The hand holds the peg and can't touch the plate. -/
inductive Part
  | peg | plate

instance : Listed Part := ⟨[.peg, .plate], fun i => by cases i <;> simp⟩

/-- The groove in the board below. Every tile has five by four cells. -/
def Groove (N : Nat) (x y : Int) : Prop :=
  (0 ≤ x ∧ x < 5 * N ∧ 0 ≤ y ∧ y < 4 * N) ∧
    (x % 5 = 1 ∨ (x % 5 = 2 ∧ y % 4 ≤ 1) ∨ (x % 5 = 3 ∧ 1 ≤ y % 4) ∨ (x % 5 = 4 ∧ y % 4 = 3) ∨
      (x % 5 = 0 ∧ 2 ≤ y % 4))

/-- The bumps of the plate. The first two are in every tile. They close the columns or the rows.
The third one is in the tile of row `u` and column `v` only if the puzzle has a move from `u` to
`v`. The last one is in the tiles with `u = v`. -/
def Bump (link : Int → Int → Prop) (x y : Int) : Prop :=
  (x % 5 = 0 ∧ y % 4 = 3) ∨ (x % 5 = 3 ∧ y % 4 = 2) ∨
    (x % 5 = 2 ∧ y % 4 = 0 ∧ link (x / 5) (y / 4)) ∨ (x % 5 = 0 ∧ y % 4 = 0 ∧ x / 5 = y / 4)

/-- The hollow does not depend on the puzzle. Level 0 is the groove. Levels 1 and 2 are a tray in
which the plate has one step of room to the east and none to the other sides. -/
def Room (N : Nat) (c : Cell) : Prop :=
  (c.z = 0 ∧ Groove N c.x c.y) ∨
    ((c.z = 1 ∨ c.z = 2) ∧ -2 ≤ c.x ∧ c.x < 5 * N + 3 ∧ -1 ≤ c.y ∧ c.y < 4 * N + 1)

/-- The peg is a domino that stands upright. The plate is a full rectangle on level 2 with bumps
below it on level 1. -/
def Solid (N : Nat) (link : Int → Int → Prop) : Part → Cell → Prop
  | .peg, c => c.x = 0 ∧ c.y = 0 ∧ (c.z = 0 ∨ c.z = 1)
  | .plate, c => (-2 ≤ c.x ∧ c.x < 5 * N + 2 ∧ -1 ≤ c.y ∧ c.y < 4 * N + 1) ∧
      (c.z = 2 ∨ (c.z = 1 ∧ Bump link c.x c.y))

def board (N : Nat) (link : Int → Int → Prop) : Box Part := ⟨Solid N link, Room N⟩

/-- The peg stands at `x`, `y`. The plate has gone `b` steps to the east. -/
def at_ (x y b : Int) : Part → Cell
  | .peg => ⟨x, y, 0⟩
  | .plate => ⟨b, 0, 0⟩

section steps

variable {N : Nat} {link : Int → Int → Prop} {x y b x' y' : Int}

theorem fills_peg {c : Cell} : (board N link).Fills (at_ x y b) .peg c ↔
    c.x = x ∧ c.y = y ∧ (c.z = 0 ∨ c.z = 1) := by
  show (c.x - x = 0 ∧ c.y - y = 0 ∧ (c.z - 0 = 0 ∨ c.z - 0 = 1)) ↔ _
  omega

theorem fills_plate {c : Cell} : (board N link).Fills (at_ x y b) .plate c ↔
    (-2 ≤ c.x - b ∧ c.x - b < 5 * N + 2 ∧ -1 ≤ c.y ∧ c.y < 4 * N + 1) ∧
      (c.z = 2 ∨ (c.z = 1 ∧ Bump link (c.x - b) c.y)) := by
  show ((-2 ≤ c.x - b ∧ c.x - b < 5 * N + 2 ∧ -1 ≤ c.y - 0 ∧ c.y - 0 < 4 * N + 1) ∧
      (c.z - 0 = 2 ∨ (c.z - 0 = 1 ∧ Bump link (c.x - b) (c.y - 0)))) ↔ _
  simp only [Int.sub_zero]

/-- Where the peg and the plate may be. -/
theorem legal_at (g : Groove N x y) (two : b = 0 ∨ b = 1) (free : ¬ Bump link (x - b) y) :
    (board N link).Legal (at_ x y b) := by
  have no : ∀ c, (board N link).Fills (at_ x y b) .peg c →
      (board N link).Fills (at_ x y b) .plate c → False := by
    intro c f g
    rw [fills_peg] at f
    rw [fills_plate] at g
    obtain ⟨e, e', z⟩ := f
    rcases g.2 with h | ⟨_, h⟩
    · omega
    · rw [e, e'] at h
      exact free h
  constructor
  · intro i c f
    cases i with
    | peg =>
      rw [fills_peg] at f
      obtain ⟨e, e', z⟩ := f
      have g' := g.1
      rcases z with z | z
      · exact .inl ⟨z, by rw [e, e']; exact g⟩
      · refine .inr ⟨.inl z, ?_⟩
        omega
    | plate =>
      rw [fills_plate] at f
      obtain ⟨r, h⟩ := f
      refine .inr ⟨?_, ?_⟩
      · rcases h with h | h
        · exact .inr h
        · exact .inl h.1
      · omega
  · intro i j c ne f g
    cases i <;> cases j
    · exact ne rfl
    · exact no c f g
    · exact no c g f
    · exact ne rfl

/-- The peg is a neighbor of the place `x'`, `y'` and goes there in direction `d`. -/
def Goes (d : Dir) (x y x' y' : Int) : Prop := (Cell.mk x y 0).go d = ⟨x', y', 0⟩

theorem goes_any (h : Goes d x y x' y') (z : Int) : (Cell.mk x y z).go d = ⟨x', y', z⟩ := by
  cases d <;> simp [Goes, Cell.go] at h ⊢ <;> omega

/-- The peg alone moves when no bump is in its way. -/
theorem free_push (g : Groove N x' y') (two : b = 0 ∨ b = 1) (go : Goes d x y x' y')
    (free : ¬ Bump link (x' - b) y') :
    (board N link).Push (finger (· = .peg)) (at_ x y b) (at_ x' y' b) := by
  refine ⟨_, d, ⟨.peg, rfl, rfl⟩, legal_at g two free, ?_⟩
  have only : ∀ i, (board N link).Pushed (at_ x y b) d (fun i => i = .peg) i → i = .peg := by
    intro i p
    induction p with
    | held h => exact h
    | @next i j c _ f h ih =>
      subst ih
      cases j with
      | peg => rfl
      | plate =>
        rw [fills_peg] at f
        obtain ⟨e, e', z⟩ := f
        have ec : c = ⟨x, y, c.z⟩ := by rw [← e, ← e']
        rw [ec, goes_any go, fills_plate] at h
        rcases h.2 with h | ⟨_, h⟩
        · simp only at h
          omega
        · exact absurd h free
  have peg : (board N link).Pushed (at_ x y b) d (fun i => i = .peg) .peg := .held rfl
  funext i
  cases i with
  | peg =>
    have : moved (at_ x y b) d _ .peg = (at_ x y b .peg).go d := if_pos peg
    rw [this]
    exact go.symm
  | plate =>
    have no : ¬ (board N link).Pushed (at_ x y b) d (fun i => i = .peg) .plate :=
      fun h => Part.noConfusion (only _ h)
    have : moved (at_ x y b) d _ .plate = at_ x y b .plate := if_neg no
    rw [this]
    rfl

/-- The peg takes the plate along when a bump is in its way. -/
theorem bump_push {b' : Int} (g : Groove N x' y') (two : b' = 0 ∨ b' = 1) (go : Goes d x y x' y')
    (plate : (Cell.mk b 0 0).go d = ⟨b', 0, 0⟩) (hit : Bump link (x' - b) y')
    (range : 0 ≤ b ∧ b ≤ 1) (free : ¬ Bump link (x' - b') y') :
    (board N link).Push (finger (· = .peg)) (at_ x y b) (at_ x' y' b') := by
  refine ⟨_, d, ⟨.peg, rfl, rfl⟩, legal_at g two free, ?_⟩
  have peg : (board N link).Pushed (at_ x y b) d (fun i => i = .peg) .peg := .held rfl
  have both : (board N link).Pushed (at_ x y b) d (fun i => i = .peg) .plate := by
    refine .next (c := ⟨x, y, 1⟩) peg (fills_peg.2 ⟨rfl, rfl, .inr rfl⟩) ?_
    rw [goes_any go, fills_plate]
    have g' := g.1
    refine ⟨?_, .inr ⟨rfl, hit⟩⟩
    simp only
    omega
  funext i
  cases i with
  | peg =>
    have : moved (at_ x y b) d _ .peg = (at_ x y b .peg).go d := if_pos peg
    rw [this]
    exact go.symm
  | plate =>
    have : moved (at_ x y b) d _ .plate = (at_ x y b .plate).go d := if_pos both
    rw [this]
    exact plate.symm

/-- There are no other pushes. -/
theorem push_cases {t : Part → Cell} (g : Groove N x y) (two : b = 0 ∨ b = 1)
    (h : (board N link).Push (finger (· = .peg)) (at_ x y b) t) :
    ∃ x' y' b', t = at_ x' y' b' ∧ Groove N x' y' ∧ (b' = 0 ∨ b' = 1) ∧ ¬ Bump link (x' - b') y' ∧
      ((b' = b ∧ ((y' = y ∧ (x' = x + 1 ∨ x' = x - 1)) ∨ (x' = x ∧ (y' = y + 1 ∨ y' = y - 1)))) ∨
        (b = 0 ∧ b' = 1 ∧ x' = x + 1 ∧ y' = y ∧ Bump link (x' - b) y') ∨
        (b = 1 ∧ b' = 0 ∧ x' = x - 1 ∧ y' = y ∧ Bump link (x' - b) y')) := by
  obtain ⟨H, d, ⟨i, hi, hH⟩, legal, e⟩ := h
  have hi : i = .peg := hi
  subst hi
  subst hH
  have peg : (board N link).Pushed (at_ x y b) d (fun i => i = .peg) .peg := .held rfl
  have tp : t .peg = (Cell.mk x y 0).go d := by
    rw [e]
    exact if_pos peg
  have g1 := g.1
  have inn : ∀ i s, Solid N link i s → Room N ⟨s.x + (t i).x, s.y + (t i).y, s.z + (t i).z⟩ := by
    intro i s h
    apply legal.inside i
    show Solid N link i ⟨s.x + (t i).x - (t i).x, s.y + (t i).y - (t i).y, s.z + (t i).z - (t i).z⟩
    simp only [Int.add_sub_cancel]
    exact h
  have low := inn .peg ⟨0, 0, 0⟩ ⟨rfl, rfl, .inl rfl⟩
  have high := inn .peg ⟨0, 0, 1⟩ ⟨rfl, rfl, .inr rfl⟩
  have corner := inn .plate ⟨-2, -1, 2⟩ ⟨by simp only; omega, .inl rfl⟩
  have corner' := inn .plate ⟨5 * N + 1, 4 * N, 2⟩ ⟨by simp only; omega, .inl rfl⟩
  have flat : ∀ {x' y' b'}, t = at_ x' y' b' → Groove N x' y' ∧ (b' = 0 ∨ b' = 1) ∧
      ¬ Bump link (x' - b') y' := by
    intro x' y' b' e
    rw [e] at low corner corner' legal
    have l : Groove N x' y' := by
      rcases low with ⟨_, l⟩ | ⟨l, _⟩
      · simpa only [at_, Int.zero_add] using l
      · simp only [at_] at l
        omega
    have two : b' = 0 ∨ b' = 1 := by
      simp only [Room, at_] at corner corner'
      omega
    refine ⟨l, two, fun hit => ?_⟩
    have l1 := l.1
    exact legal.apart .peg .plate ⟨x', y', 1⟩ (fun h => Part.noConfusion h)
      (fills_peg.2 ⟨rfl, rfl, .inr rfl⟩) (fills_plate.2 ⟨by simp only; omega, .inr ⟨rfl, hit⟩⟩)
  by_cases both : (board N link).Pushed (at_ x y b) d (fun i => i = .peg) .plate
  · have tq : t .plate = (Cell.mk b 0 0).go d := by
      rw [e]
      exact if_pos both
    have hit : ∀ {x' y'}, Goes d x y x' y' → Bump link (x' - b) y' := by
      intro x' y' go
      have only : ∀ i, (board N link).Pushed (at_ x y b) d (fun i => i = .peg) i → i = .plate →
          Bump link (x' - b) y' := by
        intro i p
        induction p with
        | held h =>
          intro h'
          exact Part.noConfusion (h.symm.trans h')
        | @next i j c _ f h ih =>
          intro hj
          subst hj
          cases i with
          | plate => exact ih rfl
          | peg =>
            rw [fills_peg] at f
            obtain ⟨e, e', z⟩ := f
            have ec : c = ⟨x, y, c.z⟩ := by rw [← e, ← e']
            rw [ec, goes_any go, fills_plate] at h
            rcases h.2 with h | ⟨_, h⟩
            · simp only at h
              omega
            · exact h
      exact only _ both rfl
    rw [tp] at low high
    rw [tq] at corner corner'
    have whole : ∀ {x' y' b'}, (Cell.mk x y 0).go d = ⟨x', y', 0⟩ →
        (Cell.mk b 0 0).go d = ⟨b', 0, 0⟩ → t = at_ x' y' b' := by
      intro x' y' b' h h'
      funext i
      cases i
      · exact tp.trans h
      · exact tq.trans h'
    cases d with
    | east =>
      have w := whole (x' := x + 1) (y' := y) (b' := b + 1) rfl rfl
      obtain ⟨p, q, r⟩ := flat w
      exact ⟨_, _, _, w, p, q, r, .inr (.inl ⟨by omega, by omega, rfl, rfl, hit rfl⟩)⟩
    | west =>
      have w := whole (x' := x - 1) (y' := y) (b' := b - 1) rfl rfl
      obtain ⟨p, q, r⟩ := flat w
      exact ⟨_, _, _, w, p, q, r, .inr (.inr ⟨by omega, by omega, rfl, rfl, hit rfl⟩)⟩
    | north =>
      simp only [Room, Cell.go] at corner'
      omega
    | south =>
      simp only [Room, Cell.go] at corner
      omega
    | up =>
      simp only [Room, Cell.go] at corner
      omega
    | down =>
      simp only [Room, Cell.go] at low
      omega
  · have tq : t .plate = ⟨b, 0, 0⟩ := by
      rw [e]
      exact if_neg both
    rw [tp] at low high
    have whole : ∀ {x' y'}, (Cell.mk x y 0).go d = ⟨x', y', 0⟩ → t = at_ x' y' b := by
      intro x' y' h
      funext i
      cases i
      · exact tp.trans h
      · exact tq
    cases d with
    | east =>
      have w := whole (x' := x + 1) (y' := y) rfl
      obtain ⟨p, q, r⟩ := flat w
      exact ⟨_, _, _, w, p, q, r, .inl ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩⟩
    | west =>
      have w := whole (x' := x - 1) (y' := y) rfl
      obtain ⟨p, q, r⟩ := flat w
      exact ⟨_, _, _, w, p, q, r, .inl ⟨rfl, .inl ⟨rfl, .inr rfl⟩⟩⟩
    | north =>
      have w := whole (x' := x) (y' := y + 1) rfl
      obtain ⟨p, q, r⟩ := flat w
      exact ⟨_, _, _, w, p, q, r, .inl ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩⟩
    | south =>
      have w := whole (x' := x) (y' := y - 1) rfl
      obtain ⟨p, q, r⟩ := flat w
      exact ⟨_, _, _, w, p, q, r, .inl ⟨rfl, .inr ⟨rfl, .inr rfl⟩⟩⟩
    | up =>
      exfalso
      apply both
      refine .next (c := ⟨x, y, 1⟩) peg (fills_peg.2 ⟨rfl, rfl, .inr rfl⟩) ?_
      rw [fills_plate]
      simp only [Cell.go]
      omega
    | down =>
      simp only [Room, Cell.go] at low
      omega

end steps

section puzzle

/-- A row or column number that is never too large. -/
def spot (n : Nat) (i : Int) : Fin (n + 1) := ⟨min i.toNat n, by omega⟩

theorem spot_val {n : Nat} {i : Int} (u : Fin (n + 1)) (h : (u : Int) = i) : spot n i = u := by
  apply Fin.ext
  have := u.2
  subst h
  show min (Int.toNat (u.val : Int)) n = u.val
  rw [Int.toNat_ofNat]
  omega

variable {n : Nat} (name : Fin (n + 1) → P) (Z : Puzzle P)

/-- The bumps that the puzzle asks for. -/
def links (i j : Int) : Prop :=
  ∃ u v : Fin (n + 1), (u : Int) = i ∧ (v : Int) = j ∧ Z.move (name u) (name v)

/-- How to read the board. While the plate is in the west, the row of the peg is the position. While
the plate is in the east, its column is the position. Rows are counted from west to east and run
north, and columns are counted from south to north and run east. -/
noncomputable def shown (a : Part → Cell) : P :=
  if (a .plate).x = 0 then name (spot n ((a .peg).x / 5)) else name (spot n ((a .peg).y / 4))

/-- The peg may be put at the home of any position, while the plate is in the west. -/
def home (a : Part → Cell) : Prop :=
  ∃ u : Fin (n + 1), a = at_ (5 * (u : Int) + 1) (4 * (u : Int) + 1) 0

/-- The groove board, the plate of the puzzle and a hand that holds the peg. -/
noncomputable def game : Mech P :=
  (board (n + 1) (links name Z)).mech (finger (· = .peg)) (home (n := n)) (shown name)

theorem shown_west (x y : Int) : shown name (at_ x y 0) = name (spot n (x / 5)) := if_pos rfl

theorem shown_east (x y : Int) : shown name (at_ x y 1) = name (spot n (y / 4)) :=
  if_neg fun h : (1 : Int) = 0 => by omega

/-- The places that the peg reaches. While the plate is in the west, the northern dead end of a
tile is out of reach. -/
def Good (x y b : Int) : Prop :=
  Groove (n + 1) x y ∧
    ((b = 0 ∧ ¬ Bump (links name Z) x y ∧ x % 5 ≠ 4 ∧ ¬ (x % 5 = 3 ∧ y % 4 = 3)) ∨
      (b = 1 ∧ ¬ Bump (links name Z) (x - 1) y))

variable {name Z}

theorem bump_not {link : Int → Int → Prop} {x y : Int} (h : ¬ Bump link x y) :
    ¬ (x % 5 = 0 ∧ y % 4 = 3) ∧ ¬ (x % 5 = 3 ∧ y % 4 = 2) :=
  ⟨fun k => h (.inl k), fun k => h (.inr (.inl k))⟩

/-- A push leaves the shown position alone or makes a move of the puzzle. -/
theorem good_push {x y b : Int} {t : Part → Cell} (g : Good name Z x y b)
    (h : (board (n + 1) (links name Z)).Push (finger (· = .peg)) (at_ x y b) t) :
    ∃ x' y' b', t = at_ x' y' b' ∧ Good name Z x' y' b' ∧
      (shown name t = shown name (at_ x y b) ∨
        Z.move (shown name (at_ x y b)) (shown name t)) := by
  obtain ⟨gr, st⟩ := g
  have two : b = 0 ∨ b = 1 := st.imp And.left And.left
  obtain ⟨x', y', b', e, gr', _, free, how⟩ := push_cases gr two h
  subst e
  refine ⟨x', y', b', rfl, ?_⟩
  have nf := bump_not free
  have gr1 := gr
  have gr2 := gr'
  unfold Groove at gr1 gr2
  rcases how with ⟨rfl, near⟩ | ⟨rfl, rfl, rfl, rfl, hit⟩ | ⟨rfl, rfl, rfl, rfl, hit⟩
  · rcases st with ⟨rfl, no, p, q⟩ | ⟨rfl, no⟩
    · have no := bump_not no
      simp only [Int.sub_zero] at nf free
      refine ⟨⟨gr', .inl ⟨rfl, free, by omega, by omega⟩⟩, .inl ?_⟩
      rw [shown_west, shown_west]
      have : x' / 5 = x / 5 := by omega
      rw [this]
    · have no := bump_not no
      refine ⟨⟨gr', .inr ⟨rfl, free⟩⟩, .inl ?_⟩
      rw [shown_east, shown_east]
      have : y' / 4 = y / 4 := by omega
      rw [this]
  · refine ⟨⟨gr', .inr ⟨rfl, free⟩⟩, .inr ?_⟩
    rcases st with ⟨_, _, p, q⟩ | ⟨h, _⟩
    · simp only [Int.sub_zero] at hit
      rcases hit with h | h | ⟨h, _, u, v, hu, hv, m⟩ | h
      · omega
      · omega
      · rw [shown_west, shown_east, spot_val u (by omega), spot_val v (by omega)]
        exact m
      · omega
    · omega
  · have free' : ¬ Bump (links name Z) (x - 1) y' := by simpa only [Int.sub_zero] using free
    refine ⟨⟨gr', .inl ⟨rfl, free', ?_, ?_⟩⟩, .inl ?_⟩
    all_goals rcases hit with h | h | ⟨h, h', _⟩ | h
    all_goals first | omega | skip
    rw [shown_west, shown_east]
    have : (x - 1) / 5 = y' / 4 := by omega
    rw [this]

theorem good_reach {a b : Part → Cell} (h : home (n := n) a)
    (r : (board (n + 1) (links name Z)).Reach (finger (· = .peg)) a b) :
    ∃ x y c, b = at_ x y c ∧ Good name Z x y c := by
  induction r with
  | stay =>
    obtain ⟨u, e⟩ := h
    have := u.2
    refine ⟨_, _, _, e, ⟨by omega, .inl (by omega)⟩, .inl ⟨rfl, ?_, by omega, by omega⟩⟩
    rintro (h | h | h | h) <;> omega
  | push _ s ih =>
    obtain ⟨x, y, c, e, g⟩ := ih
    rw [e] at s
    obtain ⟨x', y', c', e', g', _⟩ := good_push g s
    exact ⟨x', y', c', e', g'⟩

/-- Every play of the board is a solution with as many moves. -/
theorem play_route {s t : (game name Z).State} {k : Nat} (p : (game name Z).Play s k t) :
    Z.Route ((game name Z).look s) k ((game name Z).look t) := by
  have one : ∀ {s t : (game name Z).State}, (game name Z).step s t →
      (game name Z).look t = (game name Z).look s ∨
        Z.move ((game name Z).look s) ((game name Z).look t) := by
    intro s t h
    obtain ⟨a, ha, r⟩ := s.2
    obtain ⟨x, y, c, e, g⟩ := good_reach ha r
    have h : (board (n + 1) (links name Z)).Push (finger (· = .peg)) s.1 t.1 := h
    rw [e] at h
    obtain ⟨_, _, _, _, _, r⟩ := good_push g h
    show shown name t.1 = shown name s.1 ∨ Z.move (shown name s.1) (shown name t.1)
    rw [e]
    exact r
  induction p with
  | stay => exact .stay
  | still _ h e ih => rwa [e]
  | turn _ h e ih => exact .move ih ((one h).resolve_left e)

end puzzle

section play

variable {n : Nat} {name : Fin (n + 1) → P} {Z : Puzzle P}

/-- From `a` the hand gets to `b` and the shown position never changes. -/
def Calm (name : Fin (n + 1) → P) (Z : Puzzle P) (a b : Part → Cell) : Prop :=
  ∀ ha, ∃ hb, (game name Z).Play ⟨a, ha⟩ 0 ⟨b, hb⟩

theorem Calm.refl (a : Part → Cell) : Calm name Z a a := fun ha => ⟨ha, .stay⟩

theorem Calm.trans {a b c : Part → Cell} (h : Calm name Z a b) (h' : Calm name Z b c) :
    Calm name Z a c := by
  intro ha
  obtain ⟨hb, p⟩ := h ha
  obtain ⟨hc, q⟩ := h' hb
  exact ⟨hc, p.trans q⟩

theorem push_home {a b : Part → Cell}
    (s : (board (n + 1) (links name Z)).Push (finger (· = .peg)) a b)
    (ha : ∃ c, home (n := n) c ∧
      (board (n + 1) (links name Z)).Reach (finger (· = .peg)) c a) :
    ∃ c, home (n := n) c ∧ (board (n + 1) (links name Z)).Reach (finger (· = .peg)) c b := by
  obtain ⟨c, h, r⟩ := ha
  exact ⟨c, h, .push r s⟩

theorem Calm.one {a b : Part → Cell}
    (s : (board (n + 1) (links name Z)).Push (finger (· = .peg)) a b)
    (e : shown name b = shown name a) : Calm name Z a b := by
  intro ha
  have hb := push_home s ha
  have s' : (game name Z).step ⟨a, ha⟩ ⟨b, hb⟩ := s
  exact ⟨hb, .still .stay s' e⟩

theorem go_dir {x y x' y' : Int} (h : (y' = y ∧ (x' = x + 1 ∨ x' = x - 1)) ∨
    (x' = x ∧ (y' = y + 1 ∨ y' = y - 1))) : ∃ d, Goes d x y x' y' := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨.east, rfl⟩
  · exact ⟨.west, rfl⟩
  · exact ⟨.north, rfl⟩
  · exact ⟨.south, rfl⟩

/-- One step of the peg in a row. -/
theorem calm_row {x y x' y' : Int} (g : Groove (n + 1) x' y')
    (near : (y' = y ∧ (x' = x + 1 ∨ x' = x - 1)) ∨ (x' = x ∧ (y' = y + 1 ∨ y' = y - 1)))
    (row : x' / 5 = x / 5) (free : ¬ Bump (links name Z) x' y') :
    Calm name Z (at_ x y 0) (at_ x' y' 0) := by
  obtain ⟨d, go⟩ := go_dir near
  refine .one (free_push g (.inl rfl) go (by rwa [Int.sub_zero])) ?_
  rw [shown_west, shown_west, row]

/-- One step of the peg in a column. -/
theorem calm_column {x y x' y' : Int} (g : Groove (n + 1) x' y')
    (near : (y' = y ∧ (x' = x + 1 ∨ x' = x - 1)) ∨ (x' = x ∧ (y' = y + 1 ∨ y' = y - 1)))
    (column : y' / 4 = y / 4) (free : ¬ Bump (links name Z) (x' - 1) y') :
    Calm name Z (at_ x y 1) (at_ x' y' 1) := by
  obtain ⟨d, go⟩ := go_dir near
  refine .one (free_push g (.inr rfl) go free) ?_
  rw [shown_east, shown_east, column]

/-- No bump is in the way along the middle line of a row. -/
theorem free_row {link : Int → Int → Prop} {x y : Int} (h : x % 5 = 1) : ¬ Bump link x y := by
  rintro (k | k | k | k) <;> omega

/-- The peg walks along its row. -/
theorem walk_row {u : Int} (h : 0 ≤ u ∧ u < n + 1) : ∀ (k : Nat) (y : Int), 0 ≤ y →
    y + k < 4 * (n + 1) →
    Calm name Z (at_ (5 * u + 1) y 0) (at_ (5 * u + 1) (y + k) 0) ∧
      Calm name Z (at_ (5 * u + 1) (y + k) 0) (at_ (5 * u + 1) y 0)
  | 0, y, _, _ => by
    have e : y + ((0 : Nat) : Int) = y := by omega
    rw [e]
    exact ⟨.refl _, .refl _⟩
  | k + 1, y, low, high => by
    obtain ⟨p, q⟩ := walk_row h k y low (by omega)
    have g : ∀ z, 0 ≤ z → z < 4 * ((n : Int) + 1) → Groove (n + 1) (5 * u + 1) z :=
      fun z h h' => ⟨by omega, .inl (by omega)⟩
    exact ⟨p.trans (calm_row (g _ (by omega) (by omega)) (by omega) rfl (free_row (by omega))),
      .trans (calm_row (g _ (by omega) (by omega)) (by omega) rfl (free_row (by omega))) q⟩

theorem row_any {u y y' : Int} (h : 0 ≤ u ∧ u < n + 1) (a : 0 ≤ y ∧ y < 4 * (n + 1))
    (b : 0 ≤ y' ∧ y' < 4 * (n + 1)) :
    Calm name Z (at_ (5 * u + 1) y 0) (at_ (5 * u + 1) y' 0) := by
  by_cases le : y ≤ y'
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = y' - y :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have := (walk_row (name := name) (Z := Z) h k y a.1 (by omega)).1
    have e : y + (k : Int) = y' := by omega
    rwa [e] at this
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = y - y' :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have := (walk_row (name := name) (Z := Z) h k y' b.1 (by omega)).2
    have e : y' + (k : Int) = y := by omega
    rwa [e] at this

/-- Places in a column with the plate in the east, given by the tile and the cell in it. -/
theorem step_column {u v i j u' i' j' : Int} (h : 0 ≤ u' ∧ u' < n + 1) (h' : 0 ≤ v ∧ v < n + 1)
    (cell : (i' = 1 ∧ 0 < j' ∧ j' < 3) ∨ (i' = 2 ∧ 0 ≤ j' ∧ j' ≤ 1) ∨ (i' = 3 ∧ 1 ≤ j' ∧ j' ≤ 3) ∨
      (i' = 4 ∧ j' = 3) ∨ (i' = 0 ∧ 2 ≤ j' ∧ j' ≤ 3))
    (old : 0 ≤ j ∧ j ≤ 3)
    (near : (j' = j ∧ (5 * u' + i' = 5 * u + i + 1 ∨ 5 * u' + i' = 5 * u + i - 1)) ∨
      (5 * u' + i' = 5 * u + i ∧ (j' = j + 1 ∨ j' = j - 1))) :
    Calm name Z (at_ (5 * u + i) (4 * v + j) 1) (at_ (5 * u' + i') (4 * v + j') 1) := by
  refine calm_column ⟨by omega, by omega⟩ (by omega) (by omega) ?_
  rintro (k | k | k | k) <;> omega

/-- The peg goes through one tile of its column, in both directions. -/
theorem tile_column {u v : Int} (h : 0 ≤ u ∧ u + 1 < n + 1) (h' : 0 ≤ v ∧ v < n + 1) :
    Calm name Z (at_ (5 * u + 1) (4 * v + 1) 1) (at_ (5 * (u + 1) + 1) (4 * v + 1) 1) ∧
      Calm name Z (at_ (5 * (u + 1) + 1) (4 * v + 1) 1) (at_ (5 * u + 1) (4 * v + 1) 1) := by
  have s : ∀ i j u' i' j', _ := fun i j u' i' j' =>
    step_column (name := name) (Z := Z) (u := u) (v := v) (i := i) (j := j) (u' := u') (i' := i')
      (j' := j')
  have s' : ∀ i j u' i' j', _ := fun i j u' i' j' =>
    step_column (name := name) (Z := Z) (u := u + 1) (v := v) (i := i) (j := j) (u' := u')
      (i' := i') (j' := j')
  constructor
  · refine (s 1 1 u 2 1 ?_ h' ?_ ?_ ?_).trans <| (s 2 1 u 3 1 ?_ h' ?_ ?_ ?_).trans <|
      (s 3 1 u 3 2 ?_ h' ?_ ?_ ?_).trans <| (s 3 2 u 3 3 ?_ h' ?_ ?_ ?_).trans <|
      (s 3 3 u 4 3 ?_ h' ?_ ?_ ?_).trans <| (s 4 3 (u + 1) 0 3 ?_ h' ?_ ?_ ?_).trans <|
      (s' 0 3 (u + 1) 0 2 ?_ h' ?_ ?_ ?_).trans <| (s' 0 2 (u + 1) 1 2 ?_ h' ?_ ?_ ?_).trans <|
      s' 1 2 (u + 1) 1 1 ?_ h' ?_ ?_ ?_ <;> omega
  · refine (s' 1 1 (u + 1) 1 2 ?_ h' ?_ ?_ ?_).trans <| (s' 1 2 (u + 1) 0 2 ?_ h' ?_ ?_ ?_).trans <|
      (s' 0 2 (u + 1) 0 3 ?_ h' ?_ ?_ ?_).trans <| (s' 0 3 u 4 3 ?_ h' ?_ ?_ ?_).trans <|
      (s 4 3 u 3 3 ?_ h' ?_ ?_ ?_).trans <| (s 3 3 u 3 2 ?_ h' ?_ ?_ ?_).trans <|
      (s 3 2 u 3 1 ?_ h' ?_ ?_ ?_).trans <| (s 3 1 u 2 1 ?_ h' ?_ ?_ ?_).trans <|
      s 2 1 u 1 1 ?_ h' ?_ ?_ ?_ <;> omega

theorem walk_column {v : Int} (h' : 0 ≤ v ∧ v < n + 1) : ∀ (k : Nat) (u : Int), 0 ≤ u →
    u + k < n + 1 →
    Calm name Z (at_ (5 * u + 1) (4 * v + 1) 1) (at_ (5 * (u + k) + 1) (4 * v + 1) 1) ∧
      Calm name Z (at_ (5 * (u + k) + 1) (4 * v + 1) 1) (at_ (5 * u + 1) (4 * v + 1) 1)
  | 0, u, _, _ => by
    have e : u + ((0 : Nat) : Int) = u := by omega
    rw [e]
    exact ⟨.refl _, .refl _⟩
  | k + 1, u, low, high => by
    obtain ⟨p, q⟩ := walk_column h' k u low (by omega)
    obtain ⟨p', q'⟩ := tile_column (name := name) (Z := Z) (u := u + k) (by omega) h'
    have e : u + ((k + 1 : Nat) : Int) = u + k + 1 := by omega
    rw [e]
    exact ⟨p.trans p', q'.trans q⟩

theorem column_any {u u' v : Int} (h' : 0 ≤ v ∧ v < n + 1) (a : 0 ≤ u ∧ u < n + 1)
    (b : 0 ≤ u' ∧ u' < n + 1) :
    Calm name Z (at_ (5 * u + 1) (4 * v + 1) 1) (at_ (5 * u' + 1) (4 * v + 1) 1) := by
  by_cases le : u ≤ u'
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = u' - u :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have := (walk_column (name := name) (Z := Z) h' k u a.1 (by omega)).1
    have e : u + (k : Int) = u' := by omega
    rwa [e] at this
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = u - u' :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have := (walk_column (name := name) (Z := Z) h' k u' b.1 (by omega)).2
    have e : u' + (k : Int) = u := by omega
    rwa [e] at this

/-- In the tile with equal row and column the peg takes the plate back to the west. -/
theorem go_back {v : Int} (h : 0 ≤ v ∧ v < n + 1) :
    Calm name Z (at_ (5 * v + 1) (4 * v + 1) 1) (at_ (5 * v + 1) (4 * v) 0) := by
  refine (step_column (i := 1) (j := 1) (u' := v) (i' := 2) (j' := 1) h h (by omega) (by omega)
    (by omega)).trans ((step_column (i := 2) (j := 1) (u' := v) (i' := 2) (j' := 0) h h (by omega)
    (by omega) (by omega)).trans ?_)
  have e : 4 * v + 0 = 4 * v := by omega
  rw [e]
  refine .one (bump_push (d := .west) (b' := 0) ⟨by omega, .inl (by omega)⟩ (.inl rfl) ?_ rfl
    (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩))) (by omega) ?_) ?_
  · show Cell.mk (5 * v + 2 - 1) (4 * v) 0 = ⟨5 * v + 1, 4 * v, 0⟩
    congr 1
    omega
  · rw [Int.sub_zero]
    exact free_row (by omega)
  · rw [shown_west, shown_east]
    have : (5 * v + 1) / 5 = 4 * v / 4 := by omega
    rw [this]

theorem index {u : Int} (h : 0 ≤ u ∧ u < n + 1) : ∃ w : Fin (n + 1), (w : Int) = u := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = u := ⟨_, Int.toNat_of_nonneg h.1⟩
  exact ⟨⟨k, by omega⟩, hk⟩

/-- From everywhere the peg gets home, and the shown position does not change. -/
theorem go_home {x y b : Int} (g : Good name Z x y b) : ∃ u : Fin (n + 1),
    shown name (at_ x y b) = name u ∧
      Calm name Z (at_ x y b) (at_ (5 * (u : Int) + 1) (4 * (u : Int) + 1) 0) := by
  obtain ⟨⟨r, c⟩, ⟨rfl, no, p, q⟩ | ⟨rfl, no⟩⟩ := g
  · obtain ⟨u, i, hu, hi, ex⟩ : ∃ u i : Int, x / 5 = u ∧ x % 5 = i ∧ x = 5 * u + i :=
      ⟨_, _, rfl, rfl, by omega⟩
    have no := bump_not no
    have hr : 0 ≤ u ∧ u < n + 1 := by omega
    obtain ⟨w, hw⟩ := index hr
    refine ⟨w, ?_, ?_⟩
    · rw [shown_west, spot_val w (by omega)]
    rw [hw]
    have mid : ∀ y', 0 ≤ y' → y' < 4 * ((n : Int) + 1) →
        Calm name Z (at_ (5 * u + 1) y' 0) (at_ (5 * u + 1) (4 * u + 1) 0) :=
      fun y' h h' => row_any hr ⟨h, h'⟩ (by omega)
    have inn : ∀ x y, (x = 5 * u ∨ x = 5 * u + 2) → 0 ≤ y → y < 4 * ((n : Int) + 1) →
        Calm name Z (at_ x y 0) (at_ (5 * u + 1) y 0) := fun x y h l l' =>
      calm_row ⟨by omega, .inl (by omega)⟩ (by omega) (by omega) (free_row (by omega))
    by_cases one : i = 1
    · rw [ex, one]
      exact mid y (by omega) (by omega)
    · by_cases three : i = 3
      · refine .trans (calm_row (x' := 5 * u + 2) (y' := y) ⟨by omega, .inr (.inl (by omega))⟩
          (by omega) (by omega) ?_) ((inn _ y (by omega) (by omega) (by omega)).trans
            (mid y (by omega) (by omega)))
        rintro (k | k | k | k) <;> omega
      · exact (inn x y (by omega) (by omega) (by omega)).trans (mid y (by omega) (by omega))
  · obtain ⟨u, i, hu, hi, ex⟩ : ∃ u i : Int, x / 5 = u ∧ x % 5 = i ∧ x = 5 * u + i :=
      ⟨_, _, rfl, rfl, by omega⟩
    obtain ⟨v, j, hv, hj, ey⟩ : ∃ v j : Int, y / 4 = v ∧ y % 4 = j ∧ y = 4 * v + j :=
      ⟨_, _, rfl, rfl, by omega⟩
    have no := bump_not no
    have hr : 0 ≤ u ∧ u < n + 1 := by omega
    have hc : 0 ≤ v ∧ v < n + 1 := by omega
    obtain ⟨w, hw⟩ := index hc
    refine ⟨w, ?_, ?_⟩
    · rw [shown_east, spot_val w (by omega)]
    rw [hw]
    have last : Calm name Z (at_ (5 * u + 1) (4 * v + 1) 1) (at_ (5 * v + 1) (4 * v + 1) 0) :=
      (column_any hc hr hc).trans ((go_back hc).trans (row_any hc (by omega) (by omega)))
    have s : ∀ i j i' j', _ := fun i j i' j' => step_column (name := name) (Z := Z) (u := u)
      (v := v) (i := i) (j := j) (u' := u) (i' := i') (j' := j') hr hc
    have c21 := (s 2 1 1 1 (by omega) (by omega) (by omega)).trans last
    have c31 := (s 3 1 2 1 (by omega) (by omega) (by omega)).trans c21
    have c32 := (s 3 2 3 1 (by omega) (by omega) (by omega)).trans c31
    have c33 := (s 3 3 3 2 (by omega) (by omega) (by omega)).trans c32
    have c12 := (s 1 2 1 1 (by omega) (by omega) (by omega)).trans last
    have c02 := (s 0 2 1 2 (by omega) (by omega) (by omega)).trans c12
    rw [ex, ey]
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    have c : i = 1 ∨ (i = 2 ∧ j ≤ 1) ∨ (i = 3 ∧ 1 ≤ j) ∨ (i = 4 ∧ j = 3) ∨ (i = 0 ∧ 2 ≤ j) := by
      rw [hi, hj] at c
      exact c
    have top : ¬ (i = 1 ∧ j = 3) := fun k => no.1 ⟨by omega, by omega⟩
    clear no r hu hi hv hj
    rcases c with a | ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;> subst a
    · rcases js with b | b | b | b <;> subst b
      · exact (s 1 0 1 1 (by omega) (by omega) (by omega)).trans last
      · exact last
      · exact c12
      · exact absurd ⟨rfl, rfl⟩ top
    · rcases js with b | b | b | b <;> subst b
      · exact (s 2 0 2 1 (by omega) (by omega) (by omega)).trans c21
      · exact c21
      · omega
      · omega
    · rcases js with b | b | b | b <;> subst b
      · omega
      · exact c31
      · exact c32
      · exact c33
    · subst c
      exact (s 4 3 3 3 (by omega) (by omega) (by omega)).trans c33
    · rcases js with b | b | b | b <;> subst b
      · omega
      · omega
      · exact c02
      · exact (s 0 3 0 2 (by omega) (by omega) (by omega)).trans c02

/-- A move of the puzzle is one push of the plate to the east. -/
theorem make_move {u v : Fin (n + 1)} (m : Z.move (name u) (name v)) :
    (board (n + 1) (links name Z)).Push (finger (· = .peg))
      (at_ (5 * (u : Int) + 1) (4 * (v : Int)) 0) (at_ (5 * (u : Int) + 2) (4 * (v : Int)) 1) := by
  have hu := u.2
  have hv := v.2
  refine bump_push (d := .east) ⟨by omega, .inr (.inl (by omega))⟩ (.inr rfl) ?_ rfl
    (.inr (.inr (.inl ⟨by omega, by omega, u, v, by omega, by omega, m⟩))) (by omega) ?_
  · show Cell.mk (5 * (u : Int) + 1 + 1) (4 * (v : Int)) 0 = ⟨5 * (u : Int) + 2, 4 * (v : Int), 0⟩
    congr 1
  · exact free_row (by omega)

/-- Every solution is a play of the board with as many changes. -/
theorem route_play (onto : ∀ p, ∃ u, name u = p) {s : (game name Z).State} {k : Nat} {q : P}
    (r : Z.Route ((game name Z).look s) k q) :
    ∃ t, (game name Z).Play s k t ∧ (game name Z).look t = q := by
  induction r with
  | stay => exact ⟨s, .stay, rfl⟩
  | @move k p q _ m ih =>
    obtain ⟨⟨t, a, ha, r⟩, play, e⟩ := ih
    obtain ⟨x, y, b, et, g⟩ := good_reach ha r
    subst et
    obtain ⟨u, eu, calm⟩ := go_home g
    obtain ⟨v, ev⟩ := onto q
    have hu := u.2
    have hv := v.2
    have ep : name u = p := eu.symm.trans e
    obtain ⟨hb, p1⟩ := (calm.trans (row_any (y' := 4 * (v : Int)) (by omega) (by omega)
      (by omega))) ⟨a, ha, r⟩
    have m' : Z.move (name u) (name v) := by rwa [ep, ev]
    have s1 := make_move m'
    have hc := push_home s1 hb
    have s2 : (game name Z).step ⟨_, hb⟩ ⟨_, hc⟩ := s1
    have l1 : (game name Z).look ⟨_, hb⟩ = p := by
      show shown name (at_ (5 * (u : Int) + 1) (4 * (v : Int)) 0) = p
      rw [shown_west, spot_val u (by omega), ep]
    have l2 : (game name Z).look ⟨_, hc⟩ = q := by
      show shown name (at_ (5 * (u : Int) + 2) (4 * (v : Int)) 1) = q
      rw [shown_east, spot_val v (by omega), ev]
    refine ⟨_, .turn (play.trans p1) s2 ?_, l2⟩
    rw [l1, l2]
    intro h
    rw [h] at m
    exact Z.changes _ m

/-- **One peg and one loose plate play every puzzle.** -/
theorem game_is (onto : ∀ p, ∃ u, name u = p) : (game name Z).Is Z := by
  refine ⟨fun p => ?_, fun s k q => ⟨?_, route_play onto⟩⟩
  · obtain ⟨u, e⟩ := onto p
    refine ⟨⟨_, _, ⟨u, rfl⟩, .stay⟩, ?_⟩
    show shown name (at_ (5 * (u : Int) + 1) (4 * (u : Int) + 1) 0) = p
    rw [shown_west, spot_val u (by omega), e]
  · intro ⟨t, p, e⟩
    rw [← e]
    exact play_route p

end play

/-! ### The theorems about the board -/

/-- The peg can be put at every home. -/
theorem home_legal {n : Nat} {name : Fin (n + 1) → P} {Z : Puzzle P} {a : Part → Cell}
    (h : home (n := n) a) : (board (n + 1) (links name Z)).Legal a := by
  obtain ⟨u, e⟩ := h
  have := u.2
  rw [e]
  refine legal_at ⟨by omega, .inl (by omega)⟩ (.inl rfl) ?_
  rw [Int.sub_zero]
  exact free_row (by omega)

/-- **Two moving parts are enough, and the hand touches only one of them.** The hand moves a peg
that only pushes. One loose plate lies in its way and stays where it is left. There is one hollow
and one peg such that every puzzle with positions `name 0` to `name n`, one-way moves included, has
a plate with which the box is this puzzle. Plays with `k` changes of the shown position are
solutions with `k` moves. -/
theorem one_loose_plate (n : Nat) {name : Fin (n + 1) → P} (onto : ∀ p, ∃ u, name u = p) :
    ∃ (hollow peg : Cell → Prop), ∀ Z : Puzzle P, ∃ B : Box Part,
      B.hollow = hollow ∧ B.solid .peg = peg ∧
        (∀ a, home (n := n) a → B.Legal a) ∧
        (B.mech (finger (· = .peg)) (home (n := n)) (shown name)).Is Z :=
  ⟨Room (n + 1), Solid (n + 1) (fun _ _ => False) .peg, fun Z =>
    ⟨board (n + 1) (links name Z), rfl, rfl, fun _ h => home_legal h, game_is onto⟩⟩

/-- **Every finite puzzle is such a board.** -/
theorem every_puzzle [l : Listed P] (p : P) (Z : Puzzle P) :
    ∃ (n : Nat) (name : Fin (n + 1) → P), (game name Z).Is Z := by
  cases h : l.all with
  | nil =>
    have := l.complete p
    rw [h] at this
    exact absurd this (List.not_mem_nil _)
  | cons q r =>
    refine ⟨r.length, fun u => (q :: r).get u, game_is fun p => ?_⟩
    have := l.complete p
    rw [h] at this
    exact List.get_of_mem this

/-- **The plate has to be out of reach.** If one finger can push the plate as well as the peg,
then in the same board every play can be taken back. -/
theorem plate_in_reach {n : Nat} {name : Fin (n + 1) → P} {Z : Puzzle P}
    {s t : ((board (n + 1) (links name Z)).mech (finger fun _ => True) (home (n := n))
      (shown name)).State} {k : Nat} (p : Mech.Play _ s k t) :
    ∃ j, Mech.Play _ t j s :=
  touch_all _ (fun _ => True) (fun _ => trivial) _ (fun _ h => home_legal h) _ p

/-- **A puzzle with a move of no return needs a part that the hand can't touch.** If a box of any
solids is the puzzle `Z` and one finger can touch every part, then every move of `Z` can be taken
back by some row of moves. -/
theorem out_of_reach_needed [Listed I] (B : Box I) (touch : I → Prop) (all : ∀ i, touch i)
    (start : (I → Cell) → Prop) (ok : ∀ a, start a → B.Legal a) (look : (I → Cell) → P)
    {Z : Puzzle P} (is : (B.mech (finger touch) start look).Is Z) {p q : P} (m : Z.move p q) :
    ∃ j, Z.Route q j p := by
  obtain ⟨s, e⟩ := is.shows p
  obtain ⟨t, play, e'⟩ := (is.same s 1 q).2 (by rw [e]; exact .move .stay m)
  obtain ⟨j, back⟩ := touch_all B touch all start ok look play
  refine ⟨j, ?_⟩
  rw [← e']
  exact (is.same t j p).1 ⟨s, back, e⟩

/-! ### The parts and the walls are in one piece -/

/-- A walk from cube to neighboring cube inside a solid. -/
inductive Joined (S : Cell → Prop) (a : Cell) : Cell → Prop
  | stay : S a → Joined S a a
  | go {b} (d : Dir) : Joined S a b → S (b.go d) → Joined S a (b.go d)

theorem Joined.trans {S : Cell → Prop} {a b c : Cell} (h : Joined S a b) (h' : Joined S b c) :
    Joined S a c := by
  induction h' with
  | stay => exact h
  | go d _ s ih => exact .go d ih s

/-- A straight walk. -/
theorem line {S : Cell → Prop} (f : Int → Cell) (d : Dir) (next : ∀ i, (f i).go d = f (i + 1))
    (i j : Int) (ok : ∀ m, (i ≤ m ∧ m ≤ j) ∨ (j ≤ m ∧ m ≤ i) → S (f m)) : Joined S (f i) (f j) := by
  have up : ∀ k : Nat, (∀ m, i ≤ m ∧ m ≤ i + k → S (f m)) → Joined S (f i) (f (i + k)) := by
    intro k
    induction k with
    | zero =>
      intro ok
      have e : i + ((0 : Nat) : Int) = i := by omega
      rw [e]
      exact .stay (ok i (by omega))
    | succ k ih =>
      intro ok
      have e : i + ((k + 1 : Nat) : Int) = i + k + 1 := by omega
      rw [e, ← next]
      exact .go d (ih fun m h => ok m (by omega)) (by rw [next]; exact ok _ (by omega))
  have down : ∀ k : Nat, (∀ m, i - k ≤ m ∧ m ≤ i → S (f m)) → Joined S (f i) (f (i - k)) := by
    intro k
    induction k with
    | zero =>
      intro ok
      have e : i - ((0 : Nat) : Int) = i := by omega
      rw [e]
      exact .stay (ok i (by omega))
    | succ k ih =>
      intro ok
      have e : f (i - ((k + 1 : Nat) : Int)) = (f (i - k)).go d.flip := by
        have : i - (k : Int) = i - ((k + 1 : Nat) : Int) + 1 := by omega
        rw [this, ← next, go_flip]
      rw [e]
      exact .go _ (ih fun m h => ok m (by omega)) (by rw [← e]; exact ok _ (by omega))
  by_cases le : i ≤ j
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = j - i := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have e : i + (k : Int) = j := by omega
    have := up k fun m h => ok m (by omega)
    rwa [e] at this
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = i - j := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have e : i - (k : Int) = j := by omega
    have := down k fun m h => ok m (by omega)
    rwa [e] at this

/-- **The plate is one piece.** From each of its cubes one can walk inside it to one corner. -/
theorem plate_one_piece {N : Nat} {link : Int → Int → Prop} {c : Cell}
    (h : Solid N link .plate c) : Joined (Solid N link .plate) c ⟨-2, -1, 2⟩ := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨r, l⟩ := h
  simp only at r l
  have top : Joined (Solid N link .plate) ⟨x, y, 2⟩ ⟨-2, -1, 2⟩ :=
    (line (fun i => ⟨i, y, 2⟩) .east (fun _ => rfl) x (-2) fun m h =>
      ⟨by simp only; omega, .inl rfl⟩).trans
    (line (fun i => ⟨-2, i, 2⟩) .north (fun _ => rfl) y (-1) fun m h =>
      ⟨by simp only; omega, .inl rfl⟩)
  rcases l with rfl | ⟨rfl, b⟩
  · exact top
  · have s : Joined (Solid N link .plate) ⟨x, y, 1⟩ ⟨x, y, 1⟩ := .stay ⟨r, .inr ⟨rfl, b⟩⟩
    exact (Joined.go .up s ⟨r, .inl rfl⟩).trans top

/-- **The walls are one piece.** -/
theorem walls_one_piece {N : Nat} {c : Cell} (h : ¬ Room N c) :
    Joined (fun c => ¬ Room N c) c ⟨0, 0, -1⟩ := by
  have below : ∀ c : Cell, c.z = -1 → ¬ Room N c := by
    intro c h k
    simp only [Room] at k
    omega
  have outside : ∀ c : Cell, (c.x < -2 ∨ 5 * N + 3 ≤ c.x ∨ c.y < -1 ∨ 4 * N + 1 ≤ c.y) →
      ¬ Room N c := by
    intro c h k
    simp only [Room, Groove] at k
    omega
  have floor : ∀ x y, Joined (fun c => ¬ Room N c) ⟨x, y, -1⟩ ⟨0, 0, -1⟩ := fun x y =>
    (line (fun i => ⟨i, y, -1⟩) .east (fun _ => rfl) x 0 fun m _ => below _ rfl).trans
      (line (fun i => ⟨0, i, -1⟩) .north (fun _ => rfl) y 0 fun m _ => below _ rfl)
  obtain ⟨x, y, z⟩ := c
  by_cases low : z ≤ 0
  · refine (line (fun i => ⟨x, y, i⟩) .up (fun _ => rfl) z (-1) fun m hm => ?_).trans (floor x y)
    by_cases e : m = z
    · rw [e]
      exact h
    · intro k
      simp only [Room] at k
      omega
  · by_cases out : x < -2 ∨ 5 * N + 3 ≤ x ∨ y < -1 ∨ 4 * N + 1 ≤ y
    · exact (line (fun i => ⟨x, y, i⟩) .up (fun _ => rfl) z (-1) fun m _ => outside _ out).trans
        (floor x y)
    · have high : 3 ≤ z := by
        simp only [Room] at h
        omega
      refine (line (fun i => ⟨i, y, z⟩) .east (fun _ => rfl) x (-3) fun m _ k => ?_).trans
        ((line (fun i => ⟨-3, y, i⟩) .up (fun _ => rfl) z (-1) fun m _ =>
          outside _ (.inl (by simp only; omega))).trans (floor _ _))
      simp only [Room] at k
      omega

/-! ### A row of blocks that is pushed from its two ends -/

/-- Blocks stand in a row in a channel. `y i` is the free length to the west of block `i`, without
the lengths of the other blocks. A finger comes in from the west end and pushes until all free
places are at least `f`, or it comes in from the east end and pushes until they are at most `f`.
Then it goes out again. -/
inductive Ends (y : Nat → Int) : (Nat → Int) → Prop
  | stay : Ends y y
  | west {z} (f : Int) : Ends y z → Ends y fun i => max (z i) f
  | east {z} (f : Int) : Ends y z → Ends y fun i => min (z i) f

/-- **Gaps close and never open again.** What pushes from the two ends can make of a row of blocks
is exactly this: keep all places between `f` and `g` and bring the others to the nearer one of the
two, or push all the blocks together and take them anywhere. -/
theorem ends_iff {y z : Nat → Int} (low : ∃ m, ∀ i, m ≤ y i) (high : ∃ m, ∀ i, y i ≤ m) :
    Ends y z ↔ (∃ f g, f ≤ g ∧ z = fun i => min (max (y i) f) g) ∨ ∃ f, z = fun _ => f := by
  constructor
  · intro h
    induction h with
    | stay =>
      obtain ⟨a, ha⟩ := low
      obtain ⟨b, hb⟩ := high
      refine .inl ⟨a, max a b, by omega, ?_⟩
      funext i
      have := ha i
      have := hb i
      omega
    | @west z f _ ih =>
      rcases ih with ⟨a, b, le, e⟩ | ⟨a, e⟩
      · by_cases h : f ≤ b
        · refine .inl ⟨max a f, b, by omega, ?_⟩
          funext i
          rw [e]
          simp only
          omega
        · refine .inr ⟨f, ?_⟩
          funext i
          rw [e]
          simp only
          omega
      · exact .inr ⟨max a f, by rw [e]⟩
    | @east z f _ ih =>
      rcases ih with ⟨a, b, le, e⟩ | ⟨a, e⟩
      · by_cases h : a ≤ f
        · refine .inl ⟨a, min b f, by omega, ?_⟩
          funext i
          rw [e]
          simp only
          omega
        · refine .inr ⟨f, ?_⟩
          funext i
          rw [e]
          simp only
          omega
      · exact .inr ⟨min a f, by rw [e]⟩
  · rintro (⟨f, g, _, e⟩ | ⟨f, e⟩)
    · rw [e]
      exact .east g (.west f .stay)
    · obtain ⟨b, _⟩ := high
      have : z = fun i => min (max (y i) (max b f)) f := by
        rw [e]
        funext i
        omega
      rw [this]
      exact .east f (.west _ .stay)

/-- No gap between two blocks ever grows. -/
theorem gaps_close {y z : Nat → Int} (h : Ends y z) (sorted : ∀ i j, i ≤ j → y i ≤ y j) {i j : Nat}
    (le : i ≤ j) : z i ≤ z j ∧ z j - z i ≤ y j - y i := by
  induction h with
  | stay =>
    have := sorted i j le
    omega
  | west | east =>
    simp only
    omega

end FrictionHolds

#print axioms FrictionHolds.touch_all
#print axioms FrictionHolds.hands_fair
#print axioms FrictionHolds.one_loose_plate
#print axioms FrictionHolds.every_puzzle
#print axioms FrictionHolds.out_of_reach_needed
#print axioms FrictionHolds.plate_in_reach
#print axioms FrictionHolds.plate_one_piece
#print axioms FrictionHolds.walls_one_piece
#print axioms FrictionHolds.ends_iff
#print axioms FrictionHolds.gaps_close
