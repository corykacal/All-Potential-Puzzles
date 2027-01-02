-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Which puzzles are a straight corridor in disguise?

A puzzle is a collection of positions with moves and solved positions. Two positions of two puzzles
are `SameFair` if some matching relates them, relates solved only with solved, and answers every
single move on either side by exactly one move on the other side. Such a matching keeps the length
of every solution and every dead end. It forgets how many good and bad moves there are.

The corridor with rooms 0, 1, ..., D has a move between neighbouring rooms. Room 0 is solved.

* `corridor_iff`: let all moves of a puzzle be undoable, let `d` be the number of moves still needed.
  The puzzle is fair-equal to a corridor of D+1 rooms exactly when, among the positions that can be
  reached, no move leaves `d` unchanged, `d` is at most D, and every position with `d` below D has a
  move that makes things worse by one. The start is then room `d start`.
* `switches`: n light switches that must all go off are a corridor of n+1 rooms.
* `wolf_is_rings`: the wolf, the goat and the cabbage are fair-equal to the puzzle with three Chinese
  rings started with only the last ring on. Both are the corridor of eight rooms from its far end.

The criterion was found by running `lab/raw_types.py` on real puzzles. Nothing here says that such
puzzles feel alike: the number of wrong moves, the pieces and the names of moves are forgotten.
-/

namespace CorridorForm

structure Puzzle where
  Pos : Type
  move : Pos → Pos → Prop
  goal : Pos → Prop

inductive Reach (P : Puzzle) : P.Pos → P.Pos → Prop
  | stay (p) : Reach P p p
  | step {p q r} : Reach P p q → P.move q r → Reach P p r

/-- A matching in which each move is answered by exactly one move. -/
structure Fair (P Q : Puzzle) (R : P.Pos → Q.Pos → Prop) : Prop where
  goal : ∀ {p q}, R p q → (P.goal p ↔ Q.goal q)
  there : ∀ {p q p'}, R p q → P.move p p' → ∃ q', Q.move q q' ∧ R p' q'
  back : ∀ {p q q'}, R p q → Q.move q q' → ∃ p', P.move p p' ∧ R p' q'

def SameFair (P : Puzzle) (p : P.Pos) (Q : Puzzle) (q : Q.Pos) : Prop := ∃ R, Fair P Q R ∧ R p q

theorem SameFair.symm {P Q : Puzzle} {p : P.Pos} {q : Q.Pos} : SameFair P p Q q → SameFair Q q P p
  | ⟨R, f, h⟩ => ⟨fun y x => R x y, ⟨fun r => (f.goal r).symm, fun r m => f.back r m, fun r m => f.there r m⟩, h⟩

theorem SameFair.trans {P Q S : Puzzle} {p : P.Pos} {q : Q.Pos} {s : S.Pos} :
    SameFair P p Q q → SameFair Q q S s → SameFair P p S s := by
  rintro ⟨R, f, h⟩ ⟨R', f', h'⟩
  refine ⟨fun x z => ∃ y, R x y ∧ R' y z, ⟨?_, ?_, ?_⟩, q, h, h'⟩
  · rintro x z ⟨y, a, b⟩
    exact (f.goal a).trans (f'.goal b)
  · rintro x z x' ⟨y, a, b⟩ m
    obtain ⟨y', m', a'⟩ := f.there a m
    obtain ⟨z', m'', b'⟩ := f'.there b m'
    exact ⟨z', m'', y', a', b'⟩
  · rintro x z z' ⟨y, a, b⟩ m
    obtain ⟨y', m', b'⟩ := f'.back b m
    obtain ⟨x', m'', a'⟩ := f.back a m'
    exact ⟨x', m'', y', a', b'⟩

/-- `d p` is the least number of moves from `p` to a solved position. -/
structure Distance (P : Puzzle) (d : P.Pos → Nat) : Prop where
  zero : ∀ p, d p = 0 ↔ P.goal p
  nearer : ∀ {p n}, d p = n + 1 → ∃ q, P.move p q ∧ d q = n
  slow : ∀ {p q}, P.move p q → d p ≤ d q + 1

def corridor (D : Nat) : Puzzle where
  Pos := Nat
  move i j := j = i + 1 ∧ j ≤ D ∨ i = j + 1
  goal i := i = 0

theorem corridor_distance (D : Nat) : Distance (corridor D) (fun i => i) where
  zero _ := Iff.rfl
  nearer {p n} h := ⟨n, .inr h, rfl⟩
  slow {p q} m := by rcases m with ⟨h, _⟩ | h <;> omega

/-- A fair matching keeps the number of moves still needed. -/
theorem distance_le {P Q : Puzzle} {R} (f : Fair P Q R) {d : P.Pos → Nat} {e : Q.Pos → Nat}
    (hd : Distance P d) (he : Distance Q e) : ∀ (n : Nat) {p q}, R p q → d p = n → e q ≤ n
  | 0, p, q, r, h => by
    have := (he.zero q).2 ((f.goal r).1 ((hd.zero p).1 h))
    omega
  | n + 1, p, q, r, h => by
    obtain ⟨p', m, h'⟩ := hd.nearer h
    obtain ⟨q', m', r'⟩ := f.there r m
    have := distance_le f hd he n r' h'
    have := he.slow m'
    omega

theorem same_distance {P Q : Puzzle} {R} (f : Fair P Q R) {d : P.Pos → Nat} {e : Q.Pos → Nat}
    (hd : Distance P d) (he : Distance Q e) {p q} (r : R p q) : d p = e q := by
  have a := distance_le f hd he _ r rfl
  have g : Fair Q P (fun y x => R x y) :=
    ⟨fun r => (f.goal r).symm, fun r m => f.back r m, fun r m => f.there r m⟩
  have b := distance_le g he hd _ r rfl
  omega

/-- Every reachable position has a partner. -/
theorem partner {P Q : Puzzle} {R} (f : Fair P Q R) {s : P.Pos} {t : Q.Pos} (r : R s t) {p : P.Pos}
    (h : Reach P s p) : ∃ q, R p q := by
  induction h with
  | stay => exact ⟨t, r⟩
  | step _ m ih =>
    obtain ⟨q, r⟩ := ih
    obtain ⟨q', _, r'⟩ := f.there r m
    exact ⟨q', r'⟩

/-- **Corridors in disguise.** -/
theorem corridor_iff {P : Puzzle} {d : P.Pos → Nat} (hd : Distance P d)
    (undo : ∀ {p q}, P.move p q → P.move q p) (s : P.Pos) (D : Nat) :
    (∃ i, i ≤ D ∧ SameFair P s (corridor D) i) ↔
      (∀ p q, Reach P s p → P.move p q → d p ≠ d q) ∧
      (∀ p, Reach P s p → d p ≤ D) ∧
      (∀ p, Reach P s p → d p < D → ∃ q, P.move p q ∧ d q = d p + 1) := by
  constructor
  · rintro ⟨i, hi, R, f, r⟩
    have room : ∀ {p}, Reach P s p → R p (d p) := by
      intro p h
      obtain ⟨j, rj⟩ := partner f r h
      have e : d p = j := same_distance f hd (corridor_distance D) rj
      rw [e]; exact rj
    have top : ∀ {p}, Reach P s p → d p ≤ D := by
      intro p h
      have key : ∀ j : Nat, R p j → j ≤ D := by
        induction h with
        | stay =>
          intro j rj
          have a : d s = i := same_distance f hd (corridor_distance D) r
          have b : d s = j := same_distance f hd (corridor_distance D) rj
          omega
        | @step p q h m ih =>
          intro j rj
          obtain ⟨k, mk, rk⟩ := f.there (room h) m
          have a : d q = k := same_distance f hd (corridor_distance D) rk
          have b : d q = j := same_distance f hd (corridor_distance D) rj
          have c := ih _ (room h)
          rcases mk with ⟨x, y⟩ | x <;> omega
      exact key _ (room h)
    refine ⟨fun p q h m e => ?_, fun p h => top h, fun p h lt => ?_⟩
    · obtain ⟨k, mk, rk⟩ := f.there (room h) m
      have a : d q = k := same_distance f hd (corridor_distance D) rk
      rcases mk with ⟨x, _⟩ | x <;> omega
    · have mk : (corridor D).move (d p) (d p + 1) := .inl ⟨rfl, lt⟩
      obtain ⟨q, m, rq⟩ := f.back (room h) mk
      exact ⟨q, m, same_distance f hd (corridor_distance D) rq⟩
  · rintro ⟨level, top, worse⟩
    refine ⟨d s, top s (.stay s), fun p i => Reach P s p ∧ i = d p, ⟨?_, ?_, ?_⟩, .stay s, rfl⟩
    · rintro p i ⟨_, rfl⟩
      exact (hd.zero p).symm
    · rintro p i q ⟨h, rfl⟩ m
      refine ⟨d q, ?_, h.step m, rfl⟩
      have a := hd.slow m
      have b := hd.slow (undo m)
      have c := level p q h m
      have t := top q (h.step m)
      rcases Nat.lt_or_gt_of_ne c with x | x
      · exact .inl ⟨by omega, t⟩
      · exact .inr (by omega)
    · rintro p i j ⟨h, rfl⟩ m
      rcases m with ⟨e, le⟩ | e
      · obtain ⟨q, m, hq⟩ := worse p h (by omega)
        exact ⟨q, m, h.step m, e.trans hq.symm⟩
      · obtain ⟨q, m, hq⟩ := hd.nearer e
        exact ⟨q, m, h.step m, hq.symm⟩

/-! ### Light switches -/

/-- A row of `n` switches. A move turns one of them. Solved means all off. -/
def switch : List Bool → List Bool → Prop
  | a :: l, b :: m => (a ≠ b ∧ l = m) ∨ (a = b ∧ switch l m)
  | _, _ => False

def count : List Bool → Nat
  | [] => 0
  | true :: l => count l + 1
  | false :: l => count l

def Switches : Puzzle := ⟨List Bool, switch, fun l => count l = 0⟩

theorem switch_symm : ∀ {l m : List Bool}, switch l m → switch m l
  | [], _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, .inl ⟨h, e⟩ => .inl ⟨fun x => h x.symm, e.symm⟩
  | _ :: _, _ :: _, .inr ⟨e, h⟩ => .inr ⟨e.symm, switch_symm h⟩

theorem switch_count : ∀ {l m : List Bool}, switch l m →
    l.length = m.length ∧ (count m = count l + 1 ∨ count l = count m + 1)
  | [], _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: l, b :: m, .inl ⟨h, e⟩ => by subst e; cases a <;> cases b <;> simp_all [count]
  | a :: l, b :: m, .inr ⟨e, h⟩ => by
    subst e
    obtain ⟨x, y⟩ := switch_count h
    cases a <;> simp only [count, List.length_cons] <;> omega

theorem switch_off : ∀ {l : List Bool} {n}, count l = n + 1 → ∃ m, switch l m ∧ count m = n
  | true :: l, n, h => ⟨false :: l, .inl ⟨by simp, rfl⟩, by simpa [count] using h⟩
  | false :: l, n, h => by
    obtain ⟨m, a, b⟩ := switch_off (l := l) (by simpa [count] using h)
    exact ⟨false :: m, .inr ⟨rfl, a⟩, b⟩

theorem switch_on : ∀ {l : List Bool}, count l < l.length → ∃ m, switch l m ∧ count m = count l + 1
  | [], h => absurd h (Nat.lt_irrefl _)
  | false :: l, _ => ⟨true :: l, .inl ⟨by simp, rfl⟩, rfl⟩
  | true :: l, h => by
    obtain ⟨m, a, b⟩ := switch_on (l := l) (by simpa [count] using h)
    exact ⟨true :: m, .inr ⟨rfl, a⟩, by simp [count, b]⟩

theorem count_le : ∀ l : List Bool, count l ≤ l.length
  | [] => Nat.le_refl _
  | true :: l => by have := count_le l; simp only [count, List.length_cons]; omega
  | false :: l => by have := count_le l; simp only [count, List.length_cons]; omega

theorem switch_distance : Distance Switches count where
  zero _ := Iff.rfl
  nearer h := switch_off h
  slow m := by have := (switch_count m).2; omega

theorem switch_length {s p : List Bool} (h : Reach Switches s p) : p.length = s.length := by
  induction h with
  | stay => rfl
  | step _ m ih => have := (switch_count m).1; omega

/-- **Any number of switches is a corridor.** Each position counts only by how many are on. -/
theorem switches (s : List Bool) : SameFair Switches s (corridor s.length) (count s) := by
  have h := (corridor_iff switch_distance switch_symm s s.length).2
    ⟨fun p q _ m e => by have := (switch_count m).2; omega,
     fun p r => by have := count_le p; have := switch_length r; omega,
     fun p r lt => switch_on (by have := switch_length r; omega)⟩
  obtain ⟨i, _, R, f, r⟩ := h
  have e : count s = i := same_distance f switch_distance (corridor_distance _) r
  exact ⟨R, f, e ▸ r⟩

/-! ### Wolf, goat, cabbage and three rings -/

/-- Man, wolf, goat, cabbage. True is the first bank. -/
abbrev Banks := Bool × Bool × Bool × Bool

/-- Nobody is eaten: wolf and goat, or goat and cabbage, are not together without the man. -/
def safe : Banks → Bool
  | (m, w, g, c) => (g == m) || ((g != w) && (g != c))

/-- The man crosses alone or with one passenger from his bank. -/
def rows : Banks → Banks → Bool
  | (m, w, g, c), (m', w', g', c') => safe (m, w, g, c) && safe (m', w', g', c') && (m' == !m) &&
      (((w' == w) && (g' == g) && (c' == c)) || ((w == m) && (w' == !w) && (g' == g) && (c' == c)) ||
       ((g == m) && (g' == !g) && (w' == w) && (c' == c)) || ((c == m) && (c' == !c) && (w' == w) && (g' == g)))

def Wolf : Puzzle := ⟨Banks, fun p q => rows p q = true, fun p => p = (false, false, false, false)⟩

/-- Three rings. The first is free. The next one after the first ring that is on may change. -/
def ring : Bool × Bool × Bool → Bool × Bool × Bool → Bool
  | (a, b, c), (a', b', c') => ((a' == !a) && (b' == b) && (c' == c)) ||
      (a && (b' == !b) && (a' == a) && (c' == c)) || (!a && b && (c' == !c) && (a' == a) && (b' == b))

def Rings : Puzzle := ⟨Bool × Bool × Bool, fun p q => ring p q = true, fun p => p = (false, false, false)⟩

/-- How many crossings are still needed. -/
def crossings : Banks → Nat
  | (false, false, false, false) => 0
  | (true, false, true, false) => 1
  | (false, false, true, false) => 2
  | (true, true, true, false) | (true, false, true, true) => 3
  | (false, true, false, false) | (false, false, false, true) => 4
  | (true, true, false, true) => 5
  | (false, true, false, true) => 6
  | (true, true, true, true) => 7
  | _ => 8

/-- How many ring moves are still needed. -/
def ringMoves : Bool × Bool × Bool → Nat
  | (false, false, false) => 0 | (true, false, false) => 1 | (true, true, false) => 2 | (false, true, false) => 3
  | (false, true, true) => 4 | (true, true, true) => 5 | (true, false, true) => 6 | (false, false, true) => 7

/-- **The ferryman plays the rings.** Seven crossings against seven ring moves, room by room. -/
theorem wolf_is_rings : SameFair Wolf (true, true, true, true) Rings (false, false, true) := by
  have a : ∀ m w g c x y z : Bool, crossings (m, w, g, c) = ringMoves (x, y, z) →
      ((m, w, g, c) = (false, false, false, false) ↔ (x, y, z) = (false, false, false)) := by decide
  have b : ∀ m w g c x y z : Bool, crossings (m, w, g, c) = ringMoves (x, y, z) →
      ∀ m' w' g' c' : Bool, rows (m, w, g, c) (m', w', g', c') = true →
      ∃ x' y' z' : Bool, ring (x, y, z) (x', y', z') = true ∧
        crossings (m', w', g', c') = ringMoves (x', y', z') := by decide
  have c : ∀ m w g c x y z : Bool, crossings (m, w, g, c) = ringMoves (x, y, z) →
      ∀ x' y' z' : Bool, ring (x, y, z) (x', y', z') = true →
      ∃ m' w' g' c' : Bool, rows (m, w, g, c) (m', w', g', c') = true ∧
        crossings (m', w', g', c') = ringMoves (x', y', z') := by decide
  refine ⟨fun p q => crossings p = ringMoves q, ⟨?_, ?_, ?_⟩, rfl⟩
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _⟩ r
    exact a _ _ _ _ _ _ _ r
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _, _⟩ r m
    obtain ⟨x, y, z, h⟩ := b _ _ _ _ _ _ _ r _ _ _ _ m
    exact ⟨(x, y, z), h⟩
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ r m
    obtain ⟨m', w', g', c', h⟩ := c _ _ _ _ _ _ _ r _ _ _ m
    exact ⟨(m', w', g', c'), h⟩

#print axioms corridor_iff
#print axioms switches
#print axioms wolf_is_rings

end CorridorForm
