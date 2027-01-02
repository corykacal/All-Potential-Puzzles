-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import D

namespace FrictionHolds
open Motion Classical

variable {I P : Type}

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
    · obtain ⟨b, hb⟩ := high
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
