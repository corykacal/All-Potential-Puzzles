-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import C

namespace FrictionHolds
open Motion Classical

variable {P : Type}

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

end FrictionHolds
