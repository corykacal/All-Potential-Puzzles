-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import B

namespace FrictionHolds
open Motion Classical

variable {P : Type}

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
def home (a : Part → Cell) : Prop := ∃ u : Fin (n + 1), a = at_ (5 * (u : Int) + 1) (4 * (u : Int) + 1) 0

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
      rcases hit with h | h | ⟨h, h', u, v, hu, hv, m⟩ | h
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

end FrictionHolds
