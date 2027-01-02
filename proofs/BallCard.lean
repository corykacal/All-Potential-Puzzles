-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import FallingLatch

/-!
WORK IN PROGRESS. Unfinished. The definitions are final. Proved so far: the counting frame
(`plays_match`), the table of a puzzle (`table_walk`), that the ball never leaves, the card cannot move
and the lift only goes up and down by two cells, whatever group of parts the hand pushes
(`ball_stays`), and all turns in numbers (`turn_data`, `turn_still`). Missing: the theorems named at the
end of this comment. The next step is that every turn keeps the lane or makes one move of the table.

One ball plays every puzzle. Only a punched card is exchanged.

A puzzle has positions with the numbers 0, 1, ... and a table. The table says from which position to
which position one move leads. Here the table itself is the machine. A box has lower lanes in one
direction and upper lanes across them. A flat card lies between the two levels. It has a hole where
upper lane i crosses lower lane j exactly when the puzzle has the move from i to j. One ball runs in
the lanes. Lane number i, upper or lower, means position i.

**The flat box, without weight.** N upper lanes `x = 2i` at height 2, N lower lanes `y = 2j` at height
0, the card at height 1. The card also has every hole (i, i). The box measures 2N+3 by 2N+3 by 5 and the
card 2N+2 by 2N+1 by 1.

**The falling box, with weight.** The third axis points up. All numbers are cells of a cube grid.

* The block is -2 ≤ x ≤ 3N, -2 ≤ y ≤ 2N, -5 ≤ z ≤ 3. This is 3N+3 by 2N+3 by 9.
* Upper lane i is the row x = 3i, 0 ≤ y ≤ 2N-2 at z = 2. At every crossing it has a bay of one cell
  at x = 3i+1, y = 2j. The ball passes a crossing in the lane and goes into the bay only on purpose.
* The card fills z = 1, -2 ≤ x ≤ 3N-1, -1 ≤ y ≤ 2N-1. This is 3N+2 by 2N+1 by 1. It goes in through a
  slot at x = -2. Its table holes are at (3i+1, 2j), under the bays. Every card also has the N holes
  (3j, 2j) for the lift.
* Lower lane j is the row y = 2j, 0 ≤ x ≤ 3N-2 at z = 0.
* Under (3j, 2j) a shaft goes down from every lower lane into the room of the lift at -4 ≤ z ≤ -2.
* The lift is one loose piece. It is a plate at z = -4 with N posts of height 4 at (3j, 2j) and a
  handle that leaves the box at y = 0, x < 0. It goes up by two cells. Then the ball that lay on post j
  in lower lane j lies in upper lane j.
* A strip at x = -3, z = 1 closes the slot after the card is in.

The hand pushes the ball sideways or moves the lift. The ball falls whenever it can.

Theorems to come: `flat_ball`, `falling_ball`, `every_puzzle`, `one_piece_box`, `card_goes_in`,
`ball_stays`, `weight_needed`.

Checked by program for N up to 4: every table for N up to 3, and every table without moves from a
position to itself for N = 4.
-/

namespace BallCard

open UniversalBox (Cells Place Fits Apart Legal Slide Face Path OnePiece one_piece)
open FallingLatch (place_eq px py pz push_back)

/-! ### Puzzles and plays -/

/-- `k` moves of the table `T` lead from `i` to `j`. -/
inductive Walk {L : Type} (T : L → L → Prop) (i : L) : Nat → L → Prop
  | start : Walk T i 0 i
  | move {k j l} : Walk T i k j → T j l → Walk T i (k + 1) l

/-- A play that counts some of its steps. The steps of the kind `loud` are counted, those of the kind
`quiet` are not. -/
inductive Run {S : Type} (quiet loud : S → S → Prop) (a : S) : Nat → S → Prop
  | start : Run quiet loud a 0 a
  | quiet {k b c} : Run quiet loud a k b → quiet b c → Run quiet loud a k c
  | loud {k b c} : Run quiet loud a k b → loud b c → Run quiet loud a (k + 1) c

/-! ### The falling box -/

/-- All that is hollow in the falling box: the upper lanes with their bays, the place of the card, the
lower lanes, the shafts, the room of the lift, and the opening for the handle. -/
def Hollow (N : Int) : Cells := fun x y z =>
  (z = 2 ∧ 0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧
    (x % 3 = 0 ∨ (x % 3 = 1 ∧ y % 2 = 0))) ∨
  (z = 1 ∧ -2 ≤ x ∧ x ≤ 3 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∨
  (z = 0 ∧ 0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ y % 2 = 0) ∨
  (z = -1 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 2 * x = 3 * y) ∨
  (-4 ≤ z ∧ z ≤ -2 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∨
  (-4 ≤ z ∧ z ≤ -2 ∧ -2 ≤ x ∧ x ≤ -1 ∧ y = 0)

/-- The falling box. It depends on `N` and on nothing else. -/
def Box (N : Int) : Cells := fun x y z =>
  (-2 ≤ x ∧ x ≤ 3 * N ∧ -2 ≤ y ∧ y ≤ 2 * N ∧ -5 ≤ z ∧ z ≤ 3) ∧ ¬ Hollow N x y z

/-- The strip that closes the slot. -/
def Strip (N : Int) : Cells := fun x y z => x = -3 ∧ -2 ≤ y ∧ y ≤ 2 * N ∧ z = 1

/-- The holes of the card: one for every move of the table, and one for every post of the lift. -/
def Hole (N : Int) (T : Int → Int → Prop) (x y : Int) : Prop :=
  0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧
    ((x % 3 = 1 ∧ y % 2 = 0 ∧ T (x / 3) (y / 2)) ∨ 2 * x = 3 * y)

/-- The card of the table `T`. -/
def Card (N : Int) (T : Int → Int → Prop) : Cells := fun x y z =>
  (z = 1 ∧ -2 ≤ x ∧ x ≤ 3 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∧ ¬ Hole N T x y

/-- The lift: a plate, its posts and its handle. -/
def Lift (N : Int) : Cells := fun x y z =>
  (z = -4 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∨
  (-4 ≤ z ∧ z ≤ -1 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 2 * x = 3 * y) ∨
  (z = -4 ∧ -3 ≤ x ∧ x ≤ -1 ∧ y = 0)

/-- The ball is one cube. -/
def Ball : Cells := fun x y z => x = 0 ∧ y = 0 ∧ z = 0

/-- The three loose parts. -/
inductive Part | ball | lift | card
  deriving DecidableEq

/-- The solids of the loose parts. Only the card looks at the table. -/
def shape (N : Int) (T : Int → Int → Prop) : Part → Cells
  | .ball => Ball
  | .lift => Lift N
  | .card => Card N T

/-- All space outside the closed box. The ball is not assumed to be inside. -/
def room (N : Int) : Cells := fun x y z => ¬ Box N x y z ∧ ¬ Strip N x y z

/-- No part cuts into the box or into another part. Every shift of every part is allowed. -/
abbrev Ok (N : Int) (T : Int → Int → Prop) (a : Part → Place) : Prop := Legal (room N) (shape N T) a

/-- The ball is at `p`, the lift is raised by `h` and the card is in its place. -/
def stand (p : Place) (h : Int) : Part → Place
  | .ball => p
  | .lift => ⟨0, 0, h⟩
  | .card => ⟨0, 0, 0⟩

/-! ### Weight -/

/-- The ball goes down by one cell. -/
def lower (a : Part → Place) : Part → Place
  | .ball => ⟨(a .ball).x, (a .ball).y, (a .ball).z - 1⟩
  | .lift => a .lift
  | .card => a .card

/-- The ball falls by some cells. -/
inductive Fall (N : Int) (T : Int → Int → Prop) (a : Part → Place) : (Part → Place) → Prop
  | stay : Fall N T a a
  | drop {b} : Fall N T a b → Ok N T (lower b) → Fall N T a (lower b)

/-- The ball lies still. -/
def Rest (N : Int) (T : Int → Int → Prop) (a : Part → Place) : Prop := Ok N T a ∧ ¬ Ok N T (lower a)

/-- One push of the hand by one cell. It takes any group of parts along. It changes the height of the
ball only if it moves the lift, so the hand itself pushes the ball only sideways. -/
def Push (N : Int) (T : Int → Int → Prop) (a b : Part → Place) : Prop :=
  Ok N T a ∧ Ok N T b ∧ Slide a b ∧ ((b .ball).z ≠ (a .ball).z → b .lift ≠ a .lift)

/-- One push, and then the ball falls until it lies still. -/
def Turn (N : Int) (T : Int → Int → Prop) (a c : Part → Place) : Prop :=
  ∃ b, Push N T a b ∧ Fall N T b c ∧ Rest N T c

/-- The number of the lane with the ball. A ball in the layer of the card counts for the upper lane. -/
def lane (a : Part → Place) : Int := if (a .ball).z ≤ 0 then (a .ball).y / 2 else (a .ball).x / 3

/-- The ball went down through a table hole. -/
def Through (a c : Part → Place) : Prop := 1 ≤ (a .ball).z ∧ (c .ball).z = 0 ∧ (c .ball).x % 3 = 1

/-- The box plays from `a` to `b` and the ball falls through exactly `k` table holes. -/
def Falls (N : Int) (T : Int → Int → Prop) (a : Part → Place) (k : Nat) (b : Part → Place) : Prop :=
  Run (fun a c => Turn N T a c ∧ ¬ Through a c) (fun a c => Turn N T a c ∧ Through a c) a k b

/-! ### The flat box -/

/-- The flat box has no lift. Its upper lanes have no bays. -/
def FlatBox (N : Int) : Cells := fun x y z =>
  (-2 ≤ x ∧ x ≤ 2 * N ∧ -2 ≤ y ∧ y ≤ 2 * N ∧ -1 ≤ z ∧ z ≤ 3) ∧
  ¬ ((z = 2 ∧ 0 ≤ x ∧ x ≤ 2 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ x % 2 = 0) ∨
    (z = 1 ∧ -2 ≤ x ∧ x ≤ 2 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∨
    (z = 0 ∧ 0 ≤ x ∧ x ≤ 2 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ y % 2 = 0))

/-- The holes of the flat card: one for every move, and one where lane `i` crosses lane `i`. -/
def FlatHole (N : Int) (T : Int → Int → Prop) (x y : Int) : Prop :=
  0 ≤ x ∧ x ≤ 2 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ x % 2 = 0 ∧ y % 2 = 0 ∧
    (x = y ∨ T (x / 2) (y / 2))

/-- The flat card of the table `T`. -/
def FlatCard (N : Int) (T : Int → Int → Prop) : Cells := fun x y z =>
  (z = 1 ∧ -2 ≤ x ∧ x ≤ 2 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∧ ¬ FlatHole N T x y

/-- The flat box holds the ball (`true`) and the card (`false`). -/
def flatShape (N : Int) (T : Int → Int → Prop) : Bool → Cells
  | true => Ball
  | false => FlatCard N T

/-- All space outside the closed flat box. -/
def flatRoom (N : Int) : Cells := fun x y z => ¬ FlatBox N x y z ∧ ¬ Strip N x y z

/-- One slide of any group of parts of the flat box. -/
def FlatSlide (N : Int) (T : Int → Int → Prop) (a b : Bool → Place) : Prop :=
  Legal (flatRoom N) (flatShape N T) a ∧ Legal (flatRoom N) (flatShape N T) b ∧ Slide a b

/-- The number of the lane with the ball in the flat box. -/
def flatLane (a : Bool → Place) : Int := if (a true).z ≤ 0 then (a true).y / 2 else (a true).x / 2

/-- The flat box plays from `a` to `b` and the lane number changes exactly `k` times. -/
def Changes (N : Int) (T : Int → Int → Prop) (a : Bool → Place) (k : Nat) (b : Bool → Place) : Prop :=
  Run (fun a c => FlatSlide N T a c ∧ flatLane c = flatLane a)
    (fun a c => FlatSlide N T a c ∧ flatLane c ≠ flatLane a) a k b

/-! ### Runs and walks -/

theorem Run.trans {S : Type} {q l : S → S → Prop} {a b c : S} {m k : Nat} (h : Run q l a m b)
    (g : Run q l b k c) : Run q l a (m + k) c := by
  induction g with
  | start => exact h
  | quiet _ s ih => exact ih.quiet s
  | loud _ s ih => exact ih.loud s

theorem Run.after {S : Type} {q l : S → S → Prop} {a b c : S} {k : Nat} (h : Run q l a k b)
    (g : Run q l b 0 c) : Run q l a k c := h.trans g

theorem Run.before {S : Type} {q l : S → S → Prop} {a b c : S} {k : Nat} (h : Run q l a 0 b)
    (g : Run q l b k c) : Run q l a k c := by
  have := h.trans g
  rwa [Nat.zero_add] at this

/-- A play without counted steps stays one when more steps are called quiet. -/
theorem Run.widen {S : Type} {q l q' l' : S → S → Prop} {good : S → Prop} {a b : S}
    (more : ∀ x y, good x → q x y → good y ∧ q' x y) (ha : good a) (h : Run q l a 0 b) :
    Run q' l' a 0 b := by
  have : ∀ k b, Run q l a k b → k = 0 → good b ∧ Run q' l' a 0 b := by
    intro k b h
    induction h with
    | start => exact fun _ => ⟨ha, .start⟩
    | quiet _ s ih =>
      intro e
      obtain ⟨g, r⟩ := ih e
      obtain ⟨g', s'⟩ := more _ _ g s
      exact ⟨g', r.quiet s'⟩
    | loud _ _ _ => intro e; exact absurd e (Nat.succ_ne_zero _)
  exact (this 0 b h rfl).2

/-- Steps between neighbors on a line join to a play without counted steps. -/
theorem along {S : Type} {q l : S → S → Prop} (f : Int → S) {lo hi : Int}
    (step : ∀ m n, lo ≤ m → m ≤ hi → lo ≤ n → n ≤ hi → (n = m + 1 ∨ n = m - 1) → q (f m) (f n))
    {m n : Int} (hm : lo ≤ m) (hm' : m ≤ hi) (hn : lo ≤ n) (hn' : n ≤ hi) :
    Run q l (f m) 0 (f n) := by
  have : ∀ (d : Nat) (m : Int), lo ≤ m → m ≤ hi → (n - m).natAbs = d → Run q l (f m) 0 (f n) := by
    intro d
    induction d with
    | zero =>
      intro m _ _ e
      have : m = n := by omega
      subst this
      exact .start
    | succ d ih =>
      intro m h1 h2 e
      by_cases c : m < n
      · exact (Run.quiet .start (step m (m + 1) h1 h2 (by omega) (by omega) (.inl rfl))).before
          (ih (m + 1) (by omega) (by omega) (by omega))
      · exact (Run.quiet .start (step m (m - 1) h1 h2 (by omega) (by omega) (.inr rfl))).before
          (ih (m - 1) (by omega) (by omega) (by omega))
  exact this _ m hm hm' rfl

/-- The frame of all counts below. Quiet steps keep the reading and counted steps make a move of `T`.
Every arrangement is joined to the home of its reading and back without counted steps. Every move is
possible from home. Then the plays with `k` counted steps are exactly the walks of `k` moves. -/
theorem plays_match {S L : Type} {q l : S → S → Prop} {good : S → Prop} {read : S → L}
    {home : L → S} {T : L → L → Prop}
    (still : ∀ {a b}, good a → q a b → good b ∧ read b = read a)
    (moves : ∀ {a b}, good a → l a b → good b ∧ T (read a) (read b))
    (back : ∀ {a}, good a → Run q l a 0 (home (read a)))
    (out : ∀ {a}, good a → Run q l (home (read a)) 0 a)
    (play : ∀ {a j}, good a → T (read a) j →
      ∃ b, good b ∧ read b = j ∧ Run q l (home (read a)) 1 b)
    {a b : S} (ha : good a) (hb : good b) (k : Nat) :
    Run q l a k b ↔ Walk T (read a) k (read b) := by
  constructor
  · intro h
    have : good b ∧ Walk T (read a) k (read b) := by
      clear hb
      induction h with
      | start => exact ⟨ha, .start⟩
      | quiet _ s ih =>
        obtain ⟨g, w⟩ := ih
        obtain ⟨g', e⟩ := still g s
        exact ⟨g', e ▸ w⟩
      | loud _ s ih =>
        obtain ⟨g, w⟩ := ih
        obtain ⟨g', t⟩ := moves g s
        exact ⟨g', w.move t⟩
    exact this.2
  · intro w
    have all : ∀ {k j}, Walk T (read a) k j → ∃ c, good c ∧ read c = j ∧ Run q l a k c := by
      intro k j w
      induction w with
      | start => exact ⟨a, ha, rfl, .start⟩
      | move _ t ih =>
        obtain ⟨c, gc, e, r⟩ := ih
        subst e
        obtain ⟨d, gd, e', r'⟩ := play gc t
        exact ⟨d, gd, e', (r.after (back gc)).trans r'⟩
    obtain ⟨c, gc, e, r⟩ := all w
    have last := out hb
    rw [← e] at last
    exact (r.after (back gc)).after last

/-- The table of a puzzle whose positions carry different numbers below `N`. -/
def table {P : Type} {N : Nat} (num : P → Fin N) (M : P → P → Prop) (i j : Int) : Prop :=
  ∃ p q, ((num p).val : Int) = i ∧ ((num q).val : Int) = j ∧ M p q

/-- A table of moves between the numbers 0 to `N - 1`. -/
def Within (N : Int) (T : Int → Int → Prop) : Prop :=
  ∀ i j, T i j → (0 ≤ i ∧ i < N) ∧ 0 ≤ j ∧ j < N

theorem table_within {P : Type} {N : Nat} (num : P → Fin N) (M : P → P → Prop) :
    Within N (table num M) := by
  rintro i j ⟨p, q, rfl, rfl, _⟩
  have := (num p).isLt
  have := (num q).isLt
  omega

theorem table_walk {P : Type} {N : Nat} {num : P → Fin N} (inj : ∀ p q, num p = num q → p = q)
    {M : P → P → Prop} (p q : P) (k : Nat) :
    Walk (table num M) ((num p).val : Int) k ((num q).val : Int) ↔ Walk M p k q := by
  have same : ∀ p q : P, ((num p).val : Int) = ((num q).val : Int) → p = q := fun p q e =>
    inj p q (Fin.ext (by omega))
  constructor
  · intro w
    have : ∀ {k j}, Walk (table num M) ((num p).val : Int) k j →
        ∃ q, ((num q).val : Int) = j ∧ Walk M p k q := by
      intro k j w
      induction w with
      | start => exact ⟨p, rfl, .start⟩
      | move _ t ih =>
        obtain ⟨r, e, w⟩ := ih
        obtain ⟨r', s, e', e'', m⟩ := t
        have : r' = r := same _ _ (e'.trans e.symm)
        subst this
        exact ⟨s, e'', w.move m⟩
    obtain ⟨r, e, w⟩ := this w
    rw [← same _ _ e]
    exact w
  · intro w
    induction w with
    | start => exact .start
    | move _ m ih => exact ih.move ⟨_, _, rfl, rfl, m⟩

/-! ### Where the parts of the falling box fit -/

/-- The places of the ball while the lift is raised by `h`: an upper lane or bay, a hole of the card, a
lower lane. It is never inside a post of the lift. -/
def Spot (N : Int) (T : Int → Int → Prop) (h : Int) (p : Place) : Prop :=
  (0 ≤ p.x ∧ p.x ≤ 3 * N - 2 ∧ 0 ≤ p.y ∧ p.y ≤ 2 * N - 2) ∧
  ((p.z = 2 ∧ (p.x % 3 = 0 ∨ (p.x % 3 = 1 ∧ p.y % 2 = 0))) ∨
    (p.z = 1 ∧ ((p.x % 3 = 1 ∧ p.y % 2 = 0 ∧ T (p.x / 3) (p.y / 2)) ∨ 2 * p.x = 3 * p.y)) ∨
    (p.z = 0 ∧ p.y % 2 = 0)) ∧
  (2 * p.x = 3 * p.y → h ≤ p.z)

theorem room_of_hollow {N x y z : Int} (h : Hollow N x y z) : room N x y z := by
  refine ⟨fun b => b.2 h, fun s => ?_⟩
  have : x = -3 := s.1
  unfold Hollow at h
  omega

/-- A free cell of the block lies in the hollow. -/
theorem hollow_of_room {N x y z : Int} (r : room N x y z) (hx : -2 ≤ x ∧ x ≤ 3 * N)
    (hy : -2 ≤ y ∧ y ≤ 2 * N) (hz : -5 ≤ z ∧ z ≤ 3) : Hollow N x y z :=
  Classical.byContradiction fun n => r.1 ⟨⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩, n⟩

theorem spot_hollow {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (s : Spot N T h p) :
    Hollow N p.x p.y p.z := by
  obtain ⟨b, c, _⟩ := s
  unfold Hollow
  rcases c with ⟨z, c⟩ | ⟨z, _⟩ | ⟨z, c⟩
  · exact .inl ⟨z, b.1, b.2.1, b.2.2.1, b.2.2.2, c⟩
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))

theorem ball_cell {p : Place} {x y z : Int} (h : Ball (x - p.x) (y - p.y) (z - p.z)) :
    x = p.x ∧ y = p.y ∧ z = p.z := by
  obtain ⟨a, b, c⟩ := h
  omega

/-- A ball in a lane, the lift in its room and the card in its slot do not touch. -/
theorem legal_of_spot {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (h0 : 0 ≤ h)
    (h2 : h ≤ 2) (s : Spot N T h p) : Ok N T (stand p h) := by
  have bl : Apart Ball p (Lift N) ⟨0, 0, h⟩ := by
    intro x y z b l
    obtain ⟨ex, ey, ez⟩ := ball_cell b
    obtain ⟨_, c, k⟩ := s
    have l : Lift N (x - 0) (y - 0) (z - h) := l
    unfold Lift at l
    have z0 : 0 ≤ p.z := by
      rcases c with c | c | c
      · have := c.1; omega
      · have := c.1; omega
      · have := c.1; omega
    clear c b
    rcases l with l | l | l
    · omega
    · have := k (by omega); omega
    · omega
  have bc : Apart Ball p (Card N T) ⟨0, 0, 0⟩ := by
    intro x y z b l
    obtain ⟨ex, ey, ez⟩ := ball_cell b
    obtain ⟨b', c, _⟩ := s
    have l : Card N T (x - 0) (y - 0) (z - 0) := l
    obtain ⟨l, n⟩ := l
    rcases c with c | c | c
    · have := c.1; omega
    · refine n ⟨by omega, by omega, by omega, by omega, ?_⟩
      have e1 : x - 0 = p.x := by omega
      have e2 : y - 0 = p.y := by omega
      rw [e1, e2]
      exact c.2
    · have := c.1; omega
  have lc : Apart (Lift N) ⟨0, 0, h⟩ (Card N T) ⟨0, 0, 0⟩ := by
    intro x y z l c
    have l : Lift N (x - 0) (y - 0) (z - h) := l
    have c : Card N T (x - 0) (y - 0) (z - 0) := c
    obtain ⟨c, n⟩ := c
    unfold Lift at l
    rcases l with l | l | l
    · omega
    · exact n ⟨by omega, by omega, by omega, by omega, .inr (by omega)⟩
    · omega
  constructor
  · intro q
    cases q
    · rintro x y z ⟨rfl, rfl, rfl⟩
      show room N (0 + p.x) (0 + p.y) (0 + p.z)
      rw [Int.zero_add, Int.zero_add, Int.zero_add]
      exact room_of_hollow (spot_hollow s)
    · intro x y z l
      show room N (x + 0) (y + 0) (z + h)
      rw [Int.add_zero, Int.add_zero]
      have l : Lift N x y z := l
      unfold Lift at l
      by_cases c : x = -3
      · refine ⟨fun b => ?_, fun t => ?_⟩
        · have := b.1.1; omega
        · have : z + h = 1 := t.2.2.2
          omega
      · apply room_of_hollow
        unfold Hollow
        rcases l with l | l | l
        · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
        · by_cases e1 : z + h = 1
          · exact .inr (.inl (by omega))
          · by_cases e2 : z + h = 0
            · exact .inr (.inr (.inl (by omega)))
            · by_cases e3 : z + h = -1
              · exact .inr (.inr (.inr (.inl (by omega))))
              · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
        · exact .inr (.inr (.inr (.inr (.inr (by omega)))))
    · intro x y z c
      show room N (x + 0) (y + 0) (z + 0)
      rw [Int.add_zero, Int.add_zero, Int.add_zero]
      exact room_of_hollow (.inr (.inl c.1))
  · intro q r ne
    cases q <;> cases r
    · exact absurd rfl ne
    · exact bl
    · exact bc
    · exact bl.symm
    · exact absurd rfl ne
    · exact lc
    · exact bc.symm
    · exact lc.symm
    · exact absurd rfl ne

/-- The card cannot move while the slot is closed. -/
theorem card_still {N : Int} {T : Int → Int → Prop} (hN : 1 ≤ N) {dx dy dz : Int}
    (one : dx.natAbs + dy.natAbs + dz.natAbs = 1)
    (f : Fits (room N) (Card N T) ⟨dx, dy, dz⟩) : False := by
  have cell : ∀ x y, (x < 0 ∨ x = 3 * N - 1) → -2 ≤ x → -1 ≤ y → y ≤ 2 * N - 1 →
      room N (x + dx) (y + dy) (1 + dz) := fun x y a b c d =>
    f x y 1 ⟨⟨rfl, b, by omega, c, d⟩, fun h => by
      have := h.1; have := h.2.1; omega⟩
  by_cases c1 : dx = -1
  · have r := cell (-2) (-1) (by omega) (by omega) (by omega) (by omega)
    exact r.2 ⟨by omega, by omega, by omega, by omega⟩
  by_cases c2 : dx = 1
  · have r := hollow_of_room (cell (3 * N - 1) (-1) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
    unfold Hollow at r
    omega
  by_cases c3 : dy = 1
  · have r := hollow_of_room (cell (-2) (2 * N - 1) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
    unfold Hollow at r
    omega
  have r := hollow_of_room (cell (-2) (-1) (by omega) (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)
  unfold Hollow at r
  omega

/-- The lift goes only up and down, and by two cells in all. -/
theorem lift_still {N h : Int} (hN : 1 ≤ N) (h0 : 0 ≤ h) (h2 : h ≤ 2) {dx dy dz : Int}
    (one : dx.natAbs + dy.natAbs + dz.natAbs = 1)
    (f : Fits (room N) (Lift N) ⟨dx, dy, h + dz⟩) :
    dx = 0 ∧ dy = 0 ∧ 0 ≤ h + dz ∧ h + dz ≤ 2 := by
  by_cases c1 : dz = 0
  · have r : room N (0 + dx) (0 + dy) ((-1 - h) + (h + dz)) :=
      f 0 0 (-1 - h) (.inr (.inl (by omega)))
    have r := hollow_of_room r (by omega) (by omega) (by omega)
    unfold Hollow at r
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · apply Classical.byContradiction
    intro n
    have r : room N (0 + dx) (0 + dy) (-4 + (h + dz)) := f 0 0 (-4) (.inl (by omega))
    have r := hollow_of_room r (by omega) (by omega) (by omega)
    unfold Hollow at r
    omega
  · apply Classical.byContradiction
    intro n
    have r : room N (-1 + dx) (0 + dy) (-4 + (h + dz)) := f (-1) 0 (-4) (.inr (.inr (by omega)))
    have r := hollow_of_room r (by omega) (by omega) (by omega)
    unfold Hollow at r
    omega

/-! ### One push of the hand -/

theorem spot_height {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (s : Spot N T h p) :
    0 ≤ p.z ∧ p.z ≤ 2 := by
  obtain ⟨_, c, _⟩ := s
  rcases c with c | c | c
  · have := c.1; omega
  · have := c.1; omega
  · have := c.1; omega

/-- A ball near the lanes that touches nothing is in a lane, a bay, a hole or above a post. -/
theorem spot_of_ok {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (ok : Ok N T (stand p h)) (bx : -1 ≤ p.x ∧ p.x ≤ 3 * N - 1) (bv : -1 ≤ p.y ∧ p.y ≤ 2 * N - 1)
    (bz : -1 ≤ p.z ∧ p.z ≤ 3) : Spot N T h p := by
  have own : Ball (p.x - p.x) (p.y - p.y) (p.z - p.z) := ⟨by omega, by omega, by omega⟩
  have fit : Hollow N p.x p.y p.z := by
    have t : room N (0 + p.x) (0 + p.y) (0 + p.z) := ok.1 .ball 0 0 0 ⟨rfl, rfl, rfl⟩
    rw [Int.zero_add, Int.zero_add, Int.zero_add] at t
    exact hollow_of_room t (by omega) (by omega) (by omega)
  have nl : ¬ Lift N (p.x - 0) (p.y - 0) (p.z - h) :=
    ok.2 .ball .lift (by decide) p.x p.y p.z own
  have nc : ¬ Card N T (p.x - 0) (p.y - 0) (p.z - 0) :=
    ok.2 .ball .card (by decide) p.x p.y p.z own
  rw [Int.sub_zero, Int.sub_zero] at nl
  rw [Int.sub_zero, Int.sub_zero, Int.sub_zero] at nc
  have post : 0 ≤ p.x ∧ p.x ≤ 3 * N - 3 → 2 * p.x = 3 * p.y → p.z < h → False := fun b e l =>
    nl (.inr (.inl ⟨by omega, by omega, b.1, b.2, e⟩))
  rcases fit with f | f | f | f | f | f
  · exact ⟨⟨by omega, by omega, by omega, by omega⟩, .inl ⟨f.1, f.2.2.2.2.2⟩, fun _ => by omega⟩
  · have o : Hole N T p.x p.y :=
      Classical.byContradiction fun n => nc ⟨⟨f.1, by omega, by omega, by omega, by omega⟩, n⟩
    obtain ⟨b1, b2, b3, b4, o⟩ := o
    exact ⟨⟨b1, b2, b3, b4⟩, .inr (.inl ⟨f.1, o⟩), fun e =>
      Classical.byContradiction fun n => post (by omega) e (by omega)⟩
  · exact ⟨⟨by omega, by omega, by omega, by omega⟩, .inr (.inr ⟨f.1, by omega⟩), fun e =>
      Classical.byContradiction fun n => post (by omega) e (by omega)⟩
  · exact (post (by omega) (by omega) (by omega)).elim
  · omega
  · omega

/-- One push in numbers: the ball, the lift or both go one cell along one axis, the lift only up or
down. -/
def Step (p : Place) (h : Int) (p' : Place) (h' : Int) : Prop :=
  ∃ dx dy dz : Int, dx.natAbs + dy.natAbs + dz.natAbs = 1 ∧
    (p' = p ∨ p' = ⟨p.x + dx, p.y + dy, p.z + dz⟩) ∧
    (h' = h ∨ (dx = 0 ∧ dy = 0 ∧ h' = h + dz))

theorem slide_of_step {p p' : Place} {h h' : Int} (s : Step p h p' h') :
    Slide (stand p h) (stand p' h') := by
  obtain ⟨dx, dy, dz, one, b, l⟩ := s
  refine ⟨dx, dy, dz, one, fun q => ?_⟩
  cases q
  · exact b
  · rcases l with rfl | ⟨rfl, rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · exact .inl rfl

/-- Whatever group of parts the hand pushes, the ball stays in the lanes, the lift in its room and the
card in its slot. -/
theorem slide_cases {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (s : Spot N T h p) {b : Part → Place} (ok : Ok N T b) (sl : Slide (stand p h) b) :
    ∃ p' h', b = stand p' h' ∧ 0 ≤ h' ∧ h' ≤ 2 ∧ Spot N T h' p' ∧ Step p h p' h' := by
  obtain ⟨dx, dy, dz, one, m⟩ := sl
  have sz := spot_height s
  have hN : 1 ≤ N := by have := s.1; omega
  have card : b .card = ⟨0, 0, 0⟩ := by
    rcases m .card with e | e
    · exact e
    · have e : b .card = ⟨0 + dx, 0 + dy, 0 + dz⟩ := e
      rw [Int.zero_add, Int.zero_add, Int.zero_add] at e
      have f := ok.1 .card
      rw [e] at f
      exact (card_still hN one f).elim
  have lift : ∃ h', b .lift = ⟨0, 0, h'⟩ ∧ 0 ≤ h' ∧ h' ≤ 2 ∧
      (h' = h ∨ (dx = 0 ∧ dy = 0 ∧ h' = h + dz)) := by
    rcases m .lift with e | e
    · exact ⟨h, e, h0, h2, .inl rfl⟩
    · have e : b .lift = ⟨0 + dx, 0 + dy, h + dz⟩ := e
      rw [Int.zero_add, Int.zero_add] at e
      have f := ok.1 .lift
      rw [e] at f
      obtain ⟨rfl, rfl, l0, l2⟩ := lift_still hN h0 h2 one f
      exact ⟨h + dz, e, l0, l2, .inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨h', el, l0, l2, l⟩ := lift
  have eb : b = stand (b .ball) h' := by
    funext q
    cases q
    · rfl
    · exact el
    · exact card
  have mb : b .ball = p ∨ b .ball = ⟨p.x + dx, p.y + dy, p.z + dz⟩ := m .ball
  have near : (-1 ≤ (b .ball).x ∧ (b .ball).x ≤ 3 * N - 1) ∧
      (-1 ≤ (b .ball).y ∧ (b .ball).y ≤ 2 * N - 1) ∧ -1 ≤ (b .ball).z ∧ (b .ball).z ≤ 3 := by
    have := s.1
    rcases mb with e | e
    · rw [e]; omega
    · rw [e]
      show (-1 ≤ p.x + dx ∧ p.x + dx ≤ 3 * N - 1) ∧ (-1 ≤ p.y + dy ∧ p.y + dy ≤ 2 * N - 1) ∧
        -1 ≤ p.z + dz ∧ p.z + dz ≤ 3
      omega
  rw [eb] at ok
  exact ⟨b .ball, h', eb, l0, l2, spot_of_ok l0 l2 ok near.1 near.2.1 near.2.2,
    dx, dy, dz, one, mb, l⟩

/-- The ball never leaves, with or without weight: after any number of pushes of any groups of parts it
is in a lane, a bay, a hole or above a post, the lift is in its room and the card is in its slot. -/
theorem ball_stays {N : Int} {T : Int → Int → Prop} {a b : Part → Place} {k : Nat}
    (r : Run (fun a b => Ok N T b ∧ Slide a b) (fun a b => Ok N T b ∧ Slide a b) a k b)
    (ha : ∃ p h, a = stand p h ∧ 0 ≤ h ∧ h ≤ 2 ∧ Spot N T h p) :
    ∃ p h, b = stand p h ∧ 0 ≤ h ∧ h ≤ 2 ∧ Spot N T h p := by
  induction r with
  | start => exact ha
  | quiet _ s ih =>
    obtain ⟨p, h, rfl, h0, h2, sp⟩ := ih
    obtain ⟨p', h', e, a, b, c, _⟩ := slide_cases h0 h2 sp s.1 s.2
    exact ⟨p', h', e, a, b, c⟩
  | loud _ s ih =>
    obtain ⟨p, h, rfl, h0, h2, sp⟩ := ih
    obtain ⟨p', h', e, a, b, c, _⟩ := slide_cases h0 h2 sp s.1 s.2
    exact ⟨p', h', e, a, b, c⟩

/-! ### One turn: a push and a fall -/

theorem lower_stand (p : Place) (h : Int) : lower (stand p h) = stand ⟨p.x, p.y, p.z - 1⟩ h := by
  funext q
  cases q <;> rfl

theorem ok_below {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (s : Spot N T h p) (ok : Ok N T (lower (stand p h))) : Spot N T h ⟨p.x, p.y, p.z - 1⟩ := by
  rw [lower_stand] at ok
  have := spot_height s
  have := s.1
  exact spot_of_ok h0 h2 ok (by show -1 ≤ p.x ∧ p.x ≤ 3 * N - 1; omega)
    (by show -1 ≤ p.y ∧ p.y ≤ 2 * N - 1; omega) (by show -1 ≤ p.z - 1 ∧ p.z - 1 ≤ 3; omega)

/-- The ball lies still when the cell below it is not free. -/
theorem rest_iff {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (s : Spot N T h p) : Rest N T (stand p h) ↔ ¬ Spot N T h ⟨p.x, p.y, p.z - 1⟩ := by
  constructor
  · intro r t
    refine r.2 ?_
    rw [lower_stand]
    exact legal_of_spot h0 h2 t
  · exact fun n => ⟨legal_of_spot h0 h2 s, fun ok => n (ok_below h0 h2 s ok)⟩

/-- A falling ball passes free cells only. -/
theorem fall_spots {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (s : Spot N T h p) {c : Part → Place} (f : Fall N T (stand p h) c) :
    ∃ z, c = stand ⟨p.x, p.y, z⟩ h ∧ z ≤ p.z ∧
      ∀ m, z ≤ m → m ≤ p.z → Spot N T h ⟨p.x, p.y, m⟩ := by
  induction f with
  | stay =>
    refine ⟨p.z, rfl, Int.le_refl _, fun m a b => ?_⟩
    have e : m = p.z := by omega
    subst e
    exact s
  | drop _ ok ih =>
    obtain ⟨z, rfl, l, all⟩ := ih
    have low := ok_below h0 h2 (all z (Int.le_refl _) l) ok
    refine ⟨z - 1, lower_stand _ _, by omega, fun m a b => ?_⟩
    by_cases c : z ≤ m
    · exact all m c b
    · have e : m = z - 1 := by omega
      subst e
      exact low

/-- All turns from an arrangement in numbers. -/
theorem turn_data {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (s : Spot N T h p) {c : Part → Place} (t : Turn N T (stand p h) c) :
    ∃ p' h' z, c = stand ⟨p'.x, p'.y, z⟩ h' ∧ 0 ≤ h' ∧ h' ≤ 2 ∧ Step p h p' h' ∧
      (p'.z ≠ p.z → h' ≠ h) ∧ z ≤ p'.z ∧
      (∀ m, z ≤ m → m ≤ p'.z → Spot N T h' ⟨p'.x, p'.y, m⟩) ∧
      ¬ Spot N T h' ⟨p'.x, p'.y, z - 1⟩ := by
  obtain ⟨b, ⟨_, okb, sl, w⟩, f, r⟩ := t
  obtain ⟨p', h', rfl, a, b, s', st⟩ := slide_cases h0 h2 s okb sl
  obtain ⟨z, rfl, l, all⟩ := fall_spots a b s' f
  refine ⟨p', h', z, rfl, a, b, st, fun n e => w n ?_, l, all, ?_⟩
  · subst e; rfl
  · exact (rest_iff a b (all z (Int.le_refl _) l)).1 r

/-- A push after which the ball does not fall is a turn. -/
theorem turn_still {N : Int} {T : Int → Int → Prop} {h h' : Int} {p p' : Place} (h0 : 0 ≤ h)
    (h2 : h ≤ 2) (s : Spot N T h p) (h0' : 0 ≤ h') (h2' : h' ≤ 2) (s' : Spot N T h' p')
    (st : Step p h p' h') (w : p'.z ≠ p.z → h' ≠ h) (r : ¬ Spot N T h' ⟨p'.x, p'.y, p'.z - 1⟩) :
    Turn N T (stand p h) (stand p' h') :=
  ⟨_, ⟨legal_of_spot h0 h2 s, legal_of_spot h0' h2' s', slide_of_step st,
    fun n e => w n (congrArg Place.z e)⟩, .stay, (rest_iff h0' h2' s').2 r⟩

/-! ### What a turn does to the lane number -/

theorem spot_two {N : Int} {T : Int → Int → Prop} {h x y : Int} :
    Spot N T h ⟨x, y, 2⟩ ↔ (0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∧
      (x % 3 = 0 ∨ (x % 3 = 1 ∧ y % 2 = 0)) ∧ (2 * x = 3 * y → h ≤ 2) := by
  constructor
  · rintro ⟨b, c, k⟩
    refine ⟨b, ?_, k⟩
    rcases c with c | c | c
    · exact c.2
    · exact absurd (show (2 : Int) = 1 from c.1) (by decide)
    · exact absurd (show (2 : Int) = 0 from c.1) (by decide)
  · rintro ⟨b, c, k⟩
    exact ⟨b, .inl ⟨rfl, c⟩, k⟩

theorem spot_one {N : Int} {T : Int → Int → Prop} {h x y : Int} :
    Spot N T h ⟨x, y, 1⟩ ↔ (0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∧
      ((x % 3 = 1 ∧ y % 2 = 0 ∧ T (x / 3) (y / 2)) ∨ (2 * x = 3 * y ∧ h ≤ 1)) := by
  constructor
  · rintro ⟨b, c, k⟩
    refine ⟨b, ?_⟩
    rcases c with c | c | c
    · exact absurd (show (1 : Int) = 2 from c.1) (by decide)
    · rcases c.2 with c | c
      · exact .inl c
      · exact .inr ⟨c, k c⟩
    · exact absurd (show (1 : Int) = 0 from c.1) (by decide)
  · rintro ⟨b, c⟩
    refine ⟨b, .inr (.inl ⟨rfl, ?_⟩), fun e => ?_⟩
    · rcases c with c | c
      · exact .inl c
      · exact .inr c.1
    · have e : 2 * x = 3 * y := e
      rcases c with c | c
      · have := c.1; omega
      · exact c.2

theorem spot_zero {N : Int} {T : Int → Int → Prop} {h x y : Int} :
    Spot N T h ⟨x, y, 0⟩ ↔ (0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∧
      y % 2 = 0 ∧ (2 * x = 3 * y → h ≤ 0) := by
  constructor
  · rintro ⟨b, c, k⟩
    refine ⟨b, ?_, k⟩
    rcases c with c | c | c
    · exact absurd (show (0 : Int) = 2 from c.1) (by decide)
    · exact absurd (show (0 : Int) = 1 from c.1) (by decide)
    · exact c.2
  · rintro ⟨b, c, k⟩
    exact ⟨b, .inr (.inr ⟨rfl, c⟩), k⟩

/-- No place lies below the lower lanes. -/
theorem spot_low {N : Int} {T : Int → Int → Prop} {h x y : Int} : ¬ Spot N T h ⟨x, y, 0 - 1⟩ :=
  fun s => absurd (show (0 : Int) ≤ 0 - 1 from (spot_height s).1) (by decide)

/-- The height at which a fall ends. -/
theorem fall_end {N : Int} {T : Int → Int → Prop} {h x y t z : Int} (l : z ≤ t)
    (all : ∀ m, z ≤ m → m ≤ t → Spot N T h ⟨x, y, m⟩) (r : ¬ Spot N T h ⟨x, y, z - 1⟩) :
    (z = 2 ∧ t = 2) ∨ (z = 1 ∧ 2 * x = 3 * y ∧ h = 1) ∨
      (z = 0 ∧ (t = 0 ∨ (1 ≤ t ∧ x % 3 = 1 ∧ y % 2 = 0 ∧ T (x / 3) (y / 2)) ∨
        (2 * x = 3 * y ∧ h ≤ 0))) := by
  have h1 := spot_height (all z (Int.le_refl _) l)
  have h2 := spot_height (all t l (Int.le_refl _))
  have h1 : 0 ≤ z ∧ z ≤ 2 := h1
  have h2 : 0 ≤ t ∧ t ≤ 2 := h2
  by_cases z2 : z = 2
  · exact .inl ⟨z2, by omega⟩
  by_cases z1 : z = 1
  · subst z1
    obtain ⟨b, c⟩ := spot_one.1 (all 1 (Int.le_refl _) l)
    have n : ¬ Spot N T h ⟨x, y, 0⟩ := r
    refine .inr (.inl ⟨rfl, ?_⟩)
    rcases c with c | c
    · refine absurd (spot_zero.2 ⟨b, c.2.1, fun e => ?_⟩) n
      have := c.1; omega
    · refine ⟨c.1, Classical.byContradiction fun m => n (spot_zero.2 ⟨b, ?_, fun _ => ?_⟩)⟩
      · have := c.1; omega
      · have := c.2; omega
  have z0 : z = 0 := by omega
  subst z0
  refine .inr (.inr ⟨rfl, ?_⟩)
  by_cases t0 : t = 0
  · exact .inl t0
  obtain ⟨_, c⟩ := spot_one.1 (all 1 (by decide) (by omega))
  rcases c with c | c
  · exact .inr (.inl ⟨by omega, c⟩)
  · exact .inr (.inr ⟨c.1, (spot_zero.1 (all 0 (Int.le_refl _) l)).2.2 c.1⟩)

/-- **A turn from rest either makes one move of the table and falls through its hole, or it keeps the
lane number.** -/
theorem turn_reads {N : Int} {T : Int → Int → Prop} {h : Int} {p : Place} (s : Spot N T h p)
    (r : ¬ Spot N T h ⟨p.x, p.y, p.z - 1⟩) {p' : Place} {h' z : Int} (st : Step p h p' h')
    (l : z ≤ p'.z)
    (all : ∀ m, z ≤ m → m ≤ p'.z → Spot N T h' ⟨p'.x, p'.y, m⟩)
    (r' : ¬ Spot N T h' ⟨p'.x, p'.y, z - 1⟩) :
    ((1 ≤ p.z ∧ z = 0 ∧ p'.x % 3 = 1) ∧ T (p.x / 3) (p'.y / 2)) ∨
      (¬ (1 ≤ p.z ∧ z = 0 ∧ p'.x % 3 = 1) ∧
        (if z ≤ 0 then p'.y / 2 else p'.x / 3) = if p.z ≤ 0 then p.y / 2 else p.x / 3) := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := p'
  have l : z ≤ t' := l
  have all : ∀ m, z ≤ m → m ≤ t' → Spot N T h' ⟨x', y', m⟩ := all
  have r' : ¬ Spot N T h' ⟨x', y', z - 1⟩ := r'
  have r : ¬ Spot N T h ⟨x, y, t - 1⟩ := r
  have e := fall_end l all r'
  have e0 := fall_end (Int.le_refl t) (fun m a b => by
    have : m = t := by omega
    subst this; exact s) r
  have top := all t' l (Int.le_refl _)
  show ((1 ≤ t ∧ z = 0 ∧ x' % 3 = 1) ∧ T (x / 3) (y' / 2)) ∨
      (¬ (1 ≤ t ∧ z = 0 ∧ x' % 3 = 1) ∧
        (if z ≤ 0 then y' / 2 else x' / 3) = if t ≤ 0 then y / 2 else x / 3)
  obtain ⟨dx, dy, dz, one, b, lft⟩ := st
  have b : (x' = x ∧ y' = y ∧ t' = t) ∨ (x' = x + dx ∧ y' = y + dy ∧ t' = t + dz) := by
    rcases b with b | b
    · exact .inl ⟨px b, py b, pz b⟩
    · exact .inr ⟨px b, py b, pz b⟩
  have near : (x' = x ∨ x' = x + 1 ∨ x' = x - 1) ∧ (y' = y ∨ y' = y + 1 ∨ y' = y - 1) ∧
      (t' = t ∨ ((t' = t + 1 ∨ t' = t - 1) ∧ x' = x ∧ y' = y)) ∧ (x' = x ∨ y' = y) := by
    clear e e0 top all s r r'
    omega
  clear b lft one
  rcases e0 with ⟨e0, _⟩ | ⟨e0, k0, _⟩ | ⟨e0, _⟩
  · subst e0
    have m : x % 3 = 0 ∨ x % 3 = 1 := by
      rcases (spot_two.1 s).2.1 with c | c
      · exact .inl c
      · exact .inr c.1
    clear s r r' all
    rw [if_neg (show ¬ (2 : Int) ≤ 0 by decide)]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, k, _⟩ | ⟨rfl, e⟩
    · have m' : x' % 3 = 0 ∨ x' % 3 = 1 := by
        rcases (spot_two.1 top).2.1 with c | c
        · exact .inl c
        · exact .inr c.1
      exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · rcases e with e | ⟨_, k, _, mv⟩ | ⟨k, _⟩
      · omega
      · have same : x' / 3 = x / 3 := by clear mv; omega
        rw [same] at mv
        exact .inl ⟨⟨by decide, rfl, k⟩, mv⟩
      · exact .inr ⟨by omega, by rw [if_pos (by decide)]; omega⟩
  · subst e0
    clear s r r' all top
    rw [if_neg (show ¬ (1 : Int) ≤ 0 by decide)]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, k, _⟩ | ⟨rfl, e⟩
    · exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · exact .inr ⟨by omega, by rw [if_neg (by decide)]; omega⟩
    · rcases e with e | ⟨_, k, _, mv⟩ | ⟨k, _⟩
      · exact .inr ⟨by omega, by rw [if_pos (by decide)]; omega⟩
      · have same : x' / 3 = x / 3 := by clear mv; omega
        rw [same] at mv
        exact .inl ⟨⟨by decide, rfl, k⟩, mv⟩
      · exact .inr ⟨by omega, by rw [if_pos (by decide)]; omega⟩
  · subst e0
    have m := (spot_zero.1 s).2.1
    rw [if_pos (show (0 : Int) ≤ 0 by decide)]
    refine .inr ⟨fun c => absurd c.1 (by decide), ?_⟩
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, k, _⟩ | ⟨rfl, _⟩
    · clear s r r' all top; omega
    · clear s r r' all top
      rw [if_neg (by decide)]; omega
    · have m' := (spot_zero.1 (all 0 (Int.le_refl _) l)).2.1
      clear s r r' all top
      rw [if_pos (by decide)]; omega

end BallCard
