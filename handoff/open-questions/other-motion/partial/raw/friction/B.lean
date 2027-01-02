-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A

namespace FrictionHolds
open Motion Classical

variable {P : Type}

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

end FrictionHolds
