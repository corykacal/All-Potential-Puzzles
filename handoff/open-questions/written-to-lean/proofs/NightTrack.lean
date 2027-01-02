-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import NightLine
/-!
# The single track of Night Line is the run rule

Night Line joins `n` signals to one closed track. Each signal is a strip with the pictures left,
center and right, and each picture shows three sites where the track passes. The player may use only
boards on which the track is one loop. This file starts from the wires and proves the rule that
NightLine.lean and the notes use instead.

* `single_legal`: on every board the track is a single loop if and only if the board is `legal`.
  That means: each center except signal 1 has a right signal directly above it, and in the list of
  right signals each run of supporting ones after a non-supporting one is even (`legal_eq` in
  NightLine.lean).
* `track_get`: the word `track n` passes each of its `3 * n` sites exactly twice, at the visits
  `early n X` and `late n X`.

`track n` is the circular order of visits from the note, `A1 A1 A2 Q1 A2 P1 A3 Q2 A3 P2 ...`, then
`Qn Pn`, then all `Q` and all `P` in descending order. A stretch of track leads from each visit to
the next one. A site has four ends. `a` and `b` are where the track comes in and leaves on the first
visit, `c` and `d` the same on the second visit. `panel x X` is the picture at site `X` when its
signal is in position `x`, as in the table of the note. It joins the ends in two pairs, for example
`adbc` joins `a` with `d` and `b` with `c`. `Meet s p q` says that the board `s` joins stretches `p`
and `q` at a site. `Along s p q` says that one comes from stretch `p` to stretch `q` by following
such joints. Every end of a stretch is joined to exactly one other end, so the stretches form closed
loops, and `Single s` says that there is just one: from each stretch one comes to every other.

Boards are lists of positions with the last signal first, as in NightLine.lean.

The proof colors the stretches with two colors so that joined stretches have the same color. There
is one loop exactly if only one color can occur (`single_iff`). Take the signals from the last one
down. The part of the track on the signals from `i` on has four open ends, and they are joined in
one of two ways (`State`). Each signal either keeps or changes this, or closes a loop. The steps are
those of the scanner `scan` in NightLine.lean. The note counts loops with a determinant over the
numbers 0 and 1 instead.

Nothing here is about the drawing of the track in the plane, its bridges or a built board.
See research/puzzles/hand_trial.md.
-/

namespace NightTrack

open NightLine NightLine.Pos

/-! ### The track -/

/-- The places where the track passes a strip. Each signal `i` has three of them. -/
inductive Site
  | A (i : Nat)
  | P (i : Nat)
  | Q (i : Nat)
deriving DecidableEq, Repr

open Site

def Site.row : Site → Nat
  | A i => i
  | P i => i
  | Q i => i

/-- `A1 A1`, then `A2 Q1 A2 P1`, then `A3 Q2 A3 P2`, up to signal `n`. -/
def front : Nat → List Site
  | 0 => []
  | 1 => [A 1, A 1]
  | n + 2 => front (n + 1) ++ [A (n + 2), Q (n + 1), A (n + 2), P (n + 1)]

/-- `X n, ..., X 1`. -/
def falling (X : Nat → Site) : Nat → List Site
  | 0 => []
  | n + 1 => X (n + 1) :: falling X n

/-- The circular order in which the track passes the sites. Every site is passed twice. -/
def track (n : Nat) : List Site := front n ++ [Q n, P n] ++ falling Q n ++ falling P n

/-- The three ways to join the four ends `a b c d` at a site. The track comes in at `a` and leaves
at `b` on its first visit, and it comes in at `c` and leaves at `d` on its second visit. -/
inductive Panel
  | abcd
  | acbd
  | adbc
deriving DecidableEq, Repr

open Panel

/-- The picture on the strip of a signal in position `x`, at each of its sites. -/
def panel : Pos → Site → Panel
  | C, A i => if i = 1 then acbd else adbc
  | R, P _ => acbd
  | R, Q _ => adbc
  | _, _ => abcd

/-- The panel joins `p` with `q`. -/
def Panel.Joins : Panel → (a b c d p q : Nat) → Prop
  | abcd, a, b, c, d, p, q => (p = a ∧ q = b) ∨ (p = c ∧ q = d)
  | acbd, a, b, c, d, p, q => (p = a ∧ q = c) ∨ (p = b ∧ q = d)
  | adbc, a, b, c, d, p, q => (p = a ∧ q = d) ∨ (p = b ∧ q = c)

/-- The position of signal `i`. Boards list the last signal first. -/
def stop (s : Board) (i : Nat) : Pos := s.getD (s.length - i) L

/-- The stretch of track that arrives at visit `p`. Stretch `p` leads from visit `p` to the next
one, and the last stretch leads back to visit 0. -/
def before (n p : Nat) : Nat := if p = 0 then 6 * n - 1 else p - 1

/-- Two stretches are joined at a site. -/
inductive Meet (s : Board) : Nat → Nat → Prop
  | at (X : Site) {i j p q : Nat} : i < j → (track s.length)[i]? = some X →
      (track s.length)[j]? = some X →
      (panel (stop s X.row) X).Joins (before s.length i) i (before s.length j) j p q → Meet s p q

/-- Following the track from stretch `p` one comes to stretch `q`. -/
inductive Along (s : Board) : Nat → Nat → Prop
  | refl (p : Nat) : Along s p p
  | on {p q r : Nat} : Along s p q → Meet s q r → Along s p r
  | back {p q r : Nat} : Along s p q → Meet s r q → Along s p r

/-- The track is one loop: from every stretch one comes to every other. -/
def Single (s : Board) : Prop := ∀ p q, p < 6 * s.length → q < 6 * s.length → Along s p q


/-! ### Colorings

A coloring gives every stretch one of two colors. It fits if joined stretches have equal colors. The
track is one loop exactly if every coloring that fits has a single color. -/

def Good (s : Board) (f : Nat → Bool) : Prop := ∀ p q, Meet s p q → f p = f q

theorem Good.along {s : Board} {f : Nat → Bool} (h : Good s f) {p q : Nat} (a : Along s p q) :
    f p = f q := by
  induction a with
  | refl => rfl
  | on _ m ih => exact ih.trans (h _ _ m)
  | back _ m ih => exact ih.trans (h _ _ m).symm

theorem single_iff (s : Board) : Single s ↔ ∀ f, Good s f →
    ∀ p q, p < 6 * s.length → q < 6 * s.length → f p = f q := by
  constructor
  · intro h f g p q a b
    exact g.along (h p q a b)
  · intro h p q a b
    let _ := Classical.propDecidable
    have := h (fun r => decide (Along s p r)) (fun u v m => by
      have : Along s p u ↔ Along s p v := ⟨fun h => h.on m, fun h => h.back m⟩
      simp [this]) p q a b
    simpa [Along.refl] using this

/-- The colors at the four ends of a site fit its panel. -/
def Fit : Panel → Bool → Bool → Bool → Bool → Prop
  | abcd, a, b, c, d => a = b ∧ c = d
  | acbd, a, b, c, d => a = c ∧ b = d
  | adbc, a, b, c, d => a = d ∧ b = c

theorem fit_iff (f : Nat → Bool) (x : Panel) (a b c d : Nat) :
    Fit x (f a) (f b) (f c) (f d) ↔ ∀ p q, x.Joins a b c d p q → f p = f q := by
  cases x <;> constructor <;> intro h
  all_goals first
    | (rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> first | exact h.1 | exact h.2)
    | exact ⟨h _ _ (.inl ⟨rfl, rfl⟩), h _ _ (.inr ⟨rfl, rfl⟩)⟩

/-! ### Where the sites are in the word -/

/-- The first visit of a site. -/
def early (n : Nat) : Site → Nat
  | A i => if i = 1 then 0 else 4 * i - 6
  | Q i => if i = n then 4 * n - 2 else 4 * i - 1
  | P i => if i = n then 4 * n - 1 else 4 * i + 1

/-- The second visit of a site. -/
def late (n : Nat) : Site → Nat
  | A i => if i = 1 then 1 else 4 * i - 4
  | Q i => 5 * n - i
  | P i => 6 * n - i

theorem front_length : ∀ n, (front (n + 1)).length = 4 * n + 2
  | 0 => rfl
  | n + 1 => by simp [front, front_length n]; omega

theorem falling_length (X : Nat → Site) : ∀ n, (falling X n).length = n
  | 0 => rfl
  | n + 1 => by simp [falling, falling_length X n]

theorem falling_get (X : Nat → Site) : ∀ n p, (falling X n)[p]? =
    if p < n then some (X (n - p)) else none
  | 0, p => by simp [falling]
  | n + 1, 0 => by simp [falling]
  | n + 1, p + 1 => by
      simp only [falling, List.getElem?_cons_succ, falling_get X n p]
      by_cases h : p < n
      · rw [if_pos h, if_pos (by omega), show n + 1 - (p + 1) = n - p by omega]
      · rw [if_neg h, if_neg (by omega)]

/-- The sites in the front part of the word. -/
def inFront (n p : Nat) : Site → Prop
  | A i => 1 ≤ i ∧ i ≤ n + 1 ∧ (p = early (n + 1) (A i) ∨ p = late (n + 1) (A i))
  | Q i => 1 ≤ i ∧ i ≤ n ∧ p = 4 * i - 1
  | P i => 1 ≤ i ∧ i ≤ n ∧ p = 4 * i + 1

theorem front_get : ∀ n p X, (front (n + 1))[p]? = some X ↔ inFront n p X
  | 0, p, X => by
      match p with
      | 0 => cases X <;> simp [front, inFront, early, late] <;> (repeat' split) <;> omega
      | 1 => cases X <;> simp [front, inFront, early, late] <;> (repeat' split) <;> omega
      | p + 2 => cases X <;> simp [front, inFront, early, late] <;> (repeat' split) <;> omega
  | n + 1, p, X => by
      have l := front_length n
      have ih := front_get n p X
      show (front (n + 1) ++ _)[p]? = _ ↔ _
      rcases Nat.lt_or_ge p (4 * n + 2) with h | h
      · rw [List.getElem?_append_left (by omega), ih]
        cases X <;> simp only [inFront, early, late] <;> (repeat' split) <;> omega
      · rw [List.getElem?_append_right (by omega), l]
        obtain ⟨q, rfl⟩ : ∃ q, p = 4 * n + 2 + q := ⟨p - (4 * n + 2), by omega⟩
        rw [show 4 * n + 2 + q - (4 * n + 2) = q by omega]
        match q with
        | 0 => cases X <;> simp [inFront, early, late] <;> (repeat' split) <;> omega
        | 1 => cases X <;> simp [inFront, early, late] <;> (repeat' split) <;> omega
        | 2 => cases X <;> simp [inFront, early, late] <;> (repeat' split) <;> omega
        | 3 => cases X <;> simp [inFront, early, late] <;> (repeat' split) <;> omega
        | q + 4 => cases X <;> simp [inFront, early, late] <;> (repeat' split) <;> omega

theorem track_get {n : Nat} (pos : 1 ≤ n) (p : Nat) (X : Site) : (track n)[p]? = some X ↔
    1 ≤ X.row ∧ X.row ≤ n ∧ (p = early n X ∨ p = late n X) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have l := front_length m
  have lq := falling_length Q (m + 1)
  have ih := front_get m p X
  unfold track
  rw [List.append_assoc, List.append_assoc]
  rcases Nat.lt_or_ge p (4 * m + 2) with h | h
  · rw [List.getElem?_append_left (by omega), ih]
    cases X <;> simp only [inFront, early, late, Site.row] <;> (repeat' split) <;> omega
  rw [List.getElem?_append_right (by omega), l]
  rcases Nat.lt_or_ge p (4 * m + 4) with h' | h'
  · rw [List.getElem?_append_left (by simp; omega)]
    rcases (show p = 4 * m + 2 ∨ p = 4 * m + 3 by omega) with e | e
    · subst e
      rw [Nat.sub_self]
      cases X <;> simp [early, late, Site.row] <;> (repeat' split) <;> omega
    · subst e
      rw [show 4 * m + 3 - (4 * m + 2) = 1 by omega]
      cases X <;> simp [early, late, Site.row] <;> (repeat' split) <;> omega
  rw [List.getElem?_append_right (by simp; omega)]
  rcases Nat.lt_or_ge p (5 * m + 5) with h2 | h2
  · rw [List.getElem?_append_left (by rw [lq]; simp; omega), falling_get, if_pos (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    cases X <;> simp only [Option.some.injEq, Site.Q.injEq, reduceCtorEq, false_iff, early, late, Site.row] <;>
      (repeat' split) <;> omega
  · rw [List.getElem?_append_right (by rw [lq]; simp; omega), lq, falling_get]
    simp only [List.length_cons, List.length_nil]
    split
    · cases X <;> simp only [Option.some.injEq, Site.P.injEq, reduceCtorEq, false_iff, early, late, Site.row] <;>
        (repeat' split) <;> omega
    · cases X <;> simp only [reduceCtorEq, false_iff, early, late, Site.row] <;> (repeat' split) <;> omega

/-! ### The equations of a coloring -/

/-- The colors fit at the site `X`. -/
def At (s : Board) (f : Nat → Bool) (X : Site) : Prop :=
  Fit (panel (stop s X.row) X) (f (before s.length (early s.length X))) (f (early s.length X))
    (f (before s.length (late s.length X))) (f (late s.length X))

theorem early_lt_late {n : Nat} {X : Site} (a : 1 ≤ X.row) (b : X.row ≤ n) : early n X < late n X := by
  cases X <;> simp only [early, late, Site.row] at * <;> (repeat' split) <;> omega

theorem good_iff {s : Board} (pos : 1 ≤ s.length) (f : Nat → Bool) :
    Good s f ↔ ∀ X : Site, 1 ≤ X.row → X.row ≤ s.length → At s f X := by
  constructor
  · intro h X a b
    have lt := early_lt_late a b
    exact (fit_iff f _ _ _ _ _).2 fun p q j => h p q
      (.at X lt ((track_get pos _ X).2 ⟨a, b, .inl rfl⟩) ((track_get pos _ X).2 ⟨a, b, .inr rfl⟩) j)
  · rintro h p q ⟨X, lt, ei, ej, j⟩
    obtain ⟨a, b, hi⟩ := (track_get pos _ X).1 ei
    obtain ⟨_, _, hj⟩ := (track_get pos _ X).1 ej
    have lt' := early_lt_late a b
    have e1 := hi.resolve_right (by omega)
    have e2 := hj.resolve_left (by omega)
    subst e1 e2
    exact (fit_iff f _ _ _ _ _).1 (h X a b) p q j

variable {s : Board} {f : Nat → Bool} {n i : Nat}

theorem at_first (e : s.length = n) : At s f (A 1) ↔
    Fit (panel (stop s 1) (A 1)) (f (6 * n - 1)) (f 0) (f 0) (f 1) := by
  simp [At, early, late, before, Site.row, e]

theorem at_A (e : s.length = n) (lo : 1 ≤ i) : At s f (A (i + 1)) ↔
    Fit (panel (stop s (i + 1)) (A (i + 1))) (f (4 * i - 3)) (f (4 * i - 2)) (f (4 * i - 1))
      (f (4 * i)) := by
  simp only [At, early, late, before, Site.row, e, if_neg (show ¬ i + 1 = 1 by omega)]
  rw [if_neg (by omega), if_neg (by omega), show 4 * (i + 1) - 6 - 1 = 4 * i - 3 by omega,
    show 4 * (i + 1) - 6 = 4 * i - 2 by omega, show 4 * (i + 1) - 4 - 1 = 4 * i - 1 by omega,
    show 4 * (i + 1) - 4 = 4 * i by omega]

theorem at_Q (e : s.length = n) (lo : 1 ≤ i) (hi : i < n) : At s f (Q i) ↔
    Fit (panel (stop s i) (Q i)) (f (4 * i - 2)) (f (4 * i - 1)) (f (5 * n - i - 1))
      (f (5 * n - i)) := by
  simp only [At, early, late, before, Site.row, e, if_neg (show ¬ i = n by omega)]
  rw [if_neg (by omega), if_neg (by omega), show 4 * i - 1 - 1 = 4 * i - 2 by omega]

theorem at_P (e : s.length = n) (lo : 1 ≤ i) (hi : i < n) : At s f (P i) ↔
    Fit (panel (stop s i) (P i)) (f (4 * i)) (f (4 * i + 1)) (f (6 * n - i - 1))
      (f (6 * n - i)) := by
  simp only [At, early, late, before, Site.row, e, if_neg (show ¬ i = n by omega)]
  rw [if_neg (by omega), if_neg (by omega), show 4 * i + 1 - 1 = 4 * i by omega]

theorem at_last_Q (e : s.length = n) (pos : 1 ≤ n) : At s f (Q n) ↔
    Fit (panel (stop s n) (Q n)) (f (4 * n - 3)) (f (4 * n - 2)) (f (4 * n - 1)) (f (4 * n)) := by
  simp only [At, early, late, before, Site.row, e, if_pos]
  rw [if_neg (by omega), if_neg (by omega), show 4 * n - 2 - 1 = 4 * n - 3 by omega,
    show 5 * n - n - 1 = 4 * n - 1 by omega, show 5 * n - n = 4 * n by omega]

theorem at_last_P (e : s.length = n) (pos : 1 ≤ n) : At s f (P n) ↔
    Fit (panel (stop s n) (P n)) (f (4 * n - 2)) (f (4 * n - 1)) (f (5 * n - 1)) (f (5 * n)) := by
  simp only [At, early, late, before, Site.row, e, if_pos]
  rw [if_neg (by omega), if_neg (by omega), show 4 * n - 1 - 1 = 4 * n - 2 by omega,
    show 6 * n - n - 1 = 5 * n - 1 by omega, show 6 * n - n = 5 * n by omega]

/-! ### Panels and the run rule -/

theorem panel_A (z : Pos) (lo : 1 ≤ i) : panel z (A (i + 1)) = if z = C then adbc else abcd := by
  cases z <;> simp [panel] <;> omega

theorem panel_Q (z : Pos) (i : Nat) : panel z (Q i) = if z = R then adbc else abcd := by
  cases z <;> rfl

theorem panel_P (z : Pos) (i : Nat) : panel z (P i) = if z = R then acbd else abcd := by
  cases z <;> rfl

/-- The signals `i, ..., 1`. -/
def rest (s : Board) (i : Nat) : Board := s.drop (s.length - i)

theorem rest_cons (lo : 1 ≤ i) (hi : i ≤ s.length) : rest s i = stop s i :: rest s (i - 1) := by
  have lt : s.length - i < s.length := by omega
  unfold rest stop
  have e : s.getD (s.length - i) L = s[s.length - i] := by
    simp [List.getD, List.getElem?_eq_getElem lt]
  rw [List.drop_eq_getElem_cons lt, e, show s.length - i + 1 = s.length - (i - 1) by omega]

theorem scan_step (below odd : Bool) (z : Pos) (t : Board) : scan below odd (z :: t) =
    ((if z = R then below || !odd else !below) &&
      scan (z == C) (if z = R then below && !odd else odd) t) := by
  cases below <;> cases odd <;> cases z <;> simp [scan]

/-! ### A legal board has one loop -/

/-- How the four open ends of the part of the track on the signals from `i` on are joined. -/
def State (odd x y u v : Bool) : Prop := if odd then x = u ∧ y = v else x = y ∧ u = v

theorem state_step {below odd x b c d y x' y' u v' v : Bool} {z : Pos}
    (hA : Fit (if below = true then adbc else abcd) x b c d)
    (hQ : Fit (if z = R then adbc else abcd) b c y' y)
    (hP : Fit (if z = R then acbd else abcd) d x' v' v)
    (st : State odd x' y' u v')
    (ok : (if z = R then below || !odd else !below) = true) :
    State (if z = R then below && !odd else odd) x y u v ∧
      ∀ w, (w = b ∨ w = c ∨ w = d ∨ w = x' ∨ w = y' ∨ w = u ∨ w = v') →
        (w = x ∨ w = y ∨ w = u ∨ w = v) := by
  cases below <;> cases odd <;> cases z <;> simp [Fit, State] at * <;>
    (obtain ⟨rfl, rfl⟩ := hA; obtain ⟨h1, h2⟩ := hQ; obtain ⟨h3, h4⟩ := hP
     obtain ⟨h5, h6⟩ := st; subst_vars; simp)

/-- The stretches between the sites of the signals from `k` on. -/
def Zone (n k p : Nat) : Prop := (4 * k - 3 ≤ p ∧ p ≤ 5 * n - k) ∨ (5 * n - 1 ≤ p ∧ p ≤ 6 * n - k)

instance (n k p : Nat) : Decidable (Zone n k p) := inferInstanceAs (Decidable (_ ∨ _))

theorem one_color (e : s.length = n) (pos : 1 ≤ n) (g : Good s f) : ∀ i, i + 1 ≤ n → ∀ odd,
    scan (stop s (i + 1) == C) odd (rest s i) = true →
    State odd (f (4 * (i + 1) - 3)) (f (5 * n - (i + 1))) (f (5 * n - 1)) (f (6 * n - (i + 1))) →
    (∀ p, Zone n (i + 1) p → f p = f (4 * (i + 1) - 3) ∨ f p = f (5 * n - (i + 1)) ∨
      f p = f (5 * n - 1) ∨ f p = f (6 * n - (i + 1))) →
    ∀ p, p < 6 * n → f p = f 0 := by
  have good := (good_iff (by omega) f).1 g
  intro i
  induction i with
  | zero =>
    intro _ odd _ st cover p hp
    have a := (at_first e).1 (good (A 1) (Nat.le_refl _) (by simp [Site.row]; omega))
    have q : f (6 * n - 1) = f 0 ∧ f 0 = f 1 := by
      revert a; cases stop s 1 <;> simp [panel, Fit]
    simp only [Nat.zero_add, Nat.mul_one, show 4 - 3 = 1 from rfl] at st cover
    have all : f (5 * n - 1) = f 0 := by
      unfold State at st
      split at st
      · rw [← st.1, q.2]
      · rw [st.2, q.1]
    rcases Nat.eq_zero_or_pos p with z | z
    · rw [z]
    · rcases cover p (by unfold Zone; omega) with h | h | h | h
      · rw [h, q.2]
      · rw [h, all]
      · rw [h, all]
      · rw [h, q.1]
  | succ i ih =>
    intro le odd sc st cover
    rw [rest_cons (by omega) (by omega), scan_step] at sc
    simp only [Bool.and_eq_true] at sc
    have a := (at_A e (i := i + 1) (by omega)).1 (good _ (by simp [Site.row]) (by simp [Site.row]; omega))
    have b := (at_Q e (i := i + 1) (by omega) (by omega)).1
      (good _ (by simp [Site.row]) (by simp [Site.row]; omega))
    have c := (at_P e (i := i + 1) (by omega) (by omega)).1
      (good _ (by simp [Site.row]) (by simp [Site.row]; omega))
    rw [panel_A _ (by omega)] at a
    rw [panel_Q] at b
    rw [panel_P] at c
    have e1 : 4 * (i + 1 + 1) - 3 = 4 * (i + 1) + 1 := by omega
    have e2 : 5 * n - (i + 1 + 1) = 5 * n - (i + 1) - 1 := by omega
    have e3 : 6 * n - (i + 1 + 1) = 6 * n - (i + 1) - 1 := by omega
    rw [e1, e2, e3] at st cover
    have a' : Fit (if (stop s (i + 1 + 1) == C) = true then adbc else abcd)
        (f (4 * (i + 1) - 3)) (f (4 * (i + 1) - 2)) (f (4 * (i + 1) - 1)) (f (4 * (i + 1))) := by
      simpa using a
    obtain ⟨st', cov⟩ := state_step a' b c st sc.1
    refine ih (by omega) _ sc.2 st' fun p hp => ?_
    by_cases z : Zone n (i + 1 + 1) p
    · exact cov _ (.inr (.inr (.inr (cover p z))))
    · unfold Zone at hp z
      rcases (show p = 4 * (i + 1) - 3 ∨ p = 4 * (i + 1) - 2 ∨ p = 4 * (i + 1) - 1 ∨
        p = 4 * (i + 1) ∨ p = 5 * n - (i + 1) ∨ p = 6 * n - (i + 1) by omega) with
        h | h | h | h | h | h
      · exact .inl (by rw [h])
      · exact cov _ (.inl (by rw [h]))
      · exact cov _ (.inr (.inl (by rw [h])))
      · exact cov _ (.inr (.inr (.inl (by rw [h]))))
      · exact .inr (.inl (by rw [h]))
      · exact .inr (.inr (.inr (by rw [h])))

theorem single_of_legal (pos : 1 ≤ s.length) (h : legal s = true) : Single s := by
  refine (single_iff s).2 fun f g => ?_
  have good := (good_iff pos f).1 g
  obtain ⟨n, e⟩ : ∃ n, s.length = n := ⟨_, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have b := (at_last_Q e (by omega)).1 (good _ (by simp [Site.row]) (by simp [Site.row]; omega))
  have c := (at_last_P e (by omega)).1 (good _ (by simp [Site.row]) (by simp [Site.row]; omega))
  rw [panel_Q] at b
  rw [panel_P] at c
  have sc : scan false false (rest s (m + 1)) = true := by
    unfold rest; rw [e, Nat.sub_self]; exact h
  rw [rest_cons (by omega) (by omega), scan_step] at sc
  have o : (if stop s (m + 1) = R then false && !false else false) = false := by split <;> rfl
  rw [o] at sc
  simp only [Bool.and_eq_true] at sc
  have e1 : 5 * (m + 1) - (m + 1) = 4 * (m + 1) := by omega
  have e2 : 6 * (m + 1) - (m + 1) = 5 * (m + 1) := by omega
  have key := one_color e (by omega) g m (Nat.le_refl _) false sc.2
    (by
      rw [e1, e2]
      revert b c
      cases stop s (m + 1) <;> simp [Fit, State] <;> intros <;> simp_all)
    (by
      intro p hp
      rw [e1, e2]
      unfold Zone at hp
      rcases (show p = 4 * (m + 1) - 3 ∨ p = 4 * (m + 1) - 2 ∨ p = 4 * (m + 1) - 1 ∨
        p = 4 * (m + 1) ∨ p = 5 * (m + 1) - 1 ∨ p = 5 * (m + 1) by omega) with
        h | h | h | h | h | h
      · exact .inl (by rw [h])
      · rw [h]; revert b c; cases stop s (m + 1) <;> simp [Fit] <;> intros <;> simp_all
      · rw [h]; revert b c; cases stop s (m + 1) <;> simp [Fit] <;> intros <;> simp_all
      · exact .inr (.inl (by rw [h]))
      · exact .inr (.inr (.inl (by rw [h])))
      · exact .inr (.inr (.inr (by rw [h]))))
  intro p q a b
  rw [e] at a b
  rw [key p a, key q b]

/-! ### An illegal board has a second loop -/

/-- The colors fit at all sites of the signals from `k` on, except perhaps at `A k`. -/
def Upto (s : Board) (f : Nat → Bool) (k : Nat) : Prop :=
  ∀ X : Site, k ≤ X.row → X.row ≤ s.length → X ≠ A k → At s f X

/-- All colorings of the open ends that respect `State` extend to the sites from `k` on. -/
def Paint (s : Board) (k : Nat) (odd : Bool) : Prop := ∀ α β : Bool, ∃ f, Upto s f k ∧
  f (4 * k - 3) = α ∧ f (5 * s.length - k) = (if odd then β else α) ∧
  f (5 * s.length - 1) = (if odd then α else β) ∧ f (6 * s.length - k) = β

/-- Extend a coloring by the six stretches that the sites of signal `i` add. -/
def glue (n i : Nat) (f : Nat → Bool) (x b c d y v : Bool) (p : Nat) : Bool :=
  if Zone n (i + 1) p then f p else if p = 4 * i - 3 then x else if p = 4 * i - 2 then b else
  if p = 4 * i - 1 then c else if p = 4 * i then d else if p = 5 * n - i then y else
  if p = 6 * n - i then v else false

section
variable {x b c d y v : Bool}

theorem glue_zone {p : Nat} (h : Zone n (i + 1) p) : glue n i f x b c d y v p = f p := if_pos h

theorem glue_new (lo : 1 ≤ i) (hi : i < n) :
    glue n i f x b c d y v (4 * i - 3) = x ∧ glue n i f x b c d y v (4 * i - 2) = b ∧
    glue n i f x b c d y v (4 * i - 1) = c ∧ glue n i f x b c d y v (4 * i) = d ∧
    (1 < i ∨ f (5 * n - 1) = y → glue n i f x b c d y v (5 * n - i) = y) ∧
    glue n i f x b c d y v (6 * n - i) = v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold glue Zone; rw [if_neg (by omega), if_pos rfl]
  · unfold glue Zone; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  · unfold glue Zone; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  · unfold glue Zone
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  · intro h
    by_cases q : i = 1
    · subst q
      rw [glue_zone (by unfold Zone; omega)]
      rcases h with h | h
      · omega
      · exact h
    · unfold glue Zone
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl]
  · unfold glue Zone
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem glue_low {p : Nat} (top : f (5 * n - 1) = false) (lo : 1 ≤ i) (hi : i < n)
    (h : p ≤ 4 * i - 3 ∨ (5 * n - i ≤ p ∧ p ≤ 5 * n - 1) ∨ 6 * n - i ≤ p) :
    glue n i f false b c d false false p = false := by
  by_cases z : Zone n (i + 1) p
  · rw [glue_zone z]
    unfold Zone at z
    rw [show p = 5 * n - 1 by omega, top]
  · unfold glue
    rw [if_neg z]
    split
    · rfl
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    split
    · rfl
    · split <;> rfl

theorem glue_upto (e : s.length = n) (lo : 1 ≤ i) (hi : i < n) (h : Upto s f (i + 1))
    (side : 1 < i ∨ f (5 * n - 1) = y)
    (hA : Fit (if stop s (i + 1) = C then adbc else abcd) x b c d)
    (hQ : Fit (if stop s i = R then adbc else abcd) b c (f (5 * n - (i + 1))) y)
    (hP : Fit (if stop s i = R then acbd else abcd) d (f (4 * (i + 1) - 3)) (f (6 * n - (i + 1))) v) :
    Upto s (glue n i f x b c d y v) i := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := glue_new (n := n) (f := f) (x := x) (b := b) (c := c) (d := d)
    (y := y) (v := v) lo hi
  intro X a r ne
  rw [e] at r
  cases X with
  | A j =>
    simp only [Site.row] at a r
    have q : j ≠ i := fun q => ne (by rw [q])
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [at_A e (by omega)]
    by_cases q : j = i
    · subst q
      rw [n1, n2, n3, n4, panel_A _ lo]; exact hA
    · have := (at_A e (i := j) (by omega)).1 (h (A (j + 1)) (by simp [Site.row]; omega)
        (by rw [e]; exact r) (by simp; omega))
      rw [glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega),
        glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega)]
      exact this
  | Q j =>
    simp only [Site.row] at a r
    by_cases q : j = i
    · subst q
      rw [at_Q e lo hi, n2, n3, n5 side, panel_Q, glue_zone (by unfold Zone; omega)]
      exact hQ
    · have old := h (Q j) (by simp [Site.row]; omega) (by rw [e]; exact r) (by simp)
      by_cases q' : j = n
      · subst q'
        rw [at_last_Q e (by omega)] at old ⊢
        rw [glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega),
          glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega)]
        exact old
      · rw [at_Q e (by omega) (by omega)] at old ⊢
        rw [glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega),
          glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega)]
        exact old
  | P j =>
    simp only [Site.row] at a r
    by_cases q : j = i
    · subst q
      rw [at_P e lo hi, n4, n6, panel_P, glue_zone (by unfold Zone; omega),
        glue_zone (by unfold Zone; omega)]
      exact hP
    · have old := h (P j) (by simp [Site.row]; omega) (by rw [e]; exact r) (by simp)
      by_cases q' : j = n
      · subst q'
        rw [at_last_P e (by omega)] at old ⊢
        rw [glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega),
          glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega)]
        exact old
      · rw [at_P e (by omega) (by omega)] at old ⊢
        rw [glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega),
          glue_zone (by unfold Zone; omega), glue_zone (by unfold Zone; omega)]
        exact old

end

/-- There is a coloring that fits and has two colors. -/
def TwoColors (s : Board) : Prop :=
  ∃ f, Good s f ∧ ∃ p q, p < 6 * s.length ∧ q < 6 * s.length ∧ f p ≠ f q

/-- At the first step that breaks the run rule a loop closes. It gets a color of its own. -/
theorem close {b c d : Bool} (e : s.length = n) (lo : 1 ≤ i) (hi : i < n) (h : Upto s f (i + 1))
    (top : f (5 * n - 1) = false)
    (hA : Fit (if stop s (i + 1) = C then adbc else abcd) false b c d)
    (hQ : Fit (if stop s i = R then adbc else abcd) b c (f (5 * n - (i + 1))) false)
    (hP : Fit (if stop s i = R then acbd else abcd) d (f (4 * (i + 1) - 3)) (f (6 * n - (i + 1)))
      false) (hc : c = true) : TwoColors s := by
  have up := glue_upto e lo hi h (.inr top) hA hQ hP
  have low := fun {p} => glue_low (p := p) (b := b) (c := c) (d := d) top lo hi
  obtain ⟨n1, _, n3, _⟩ := glue_new (n := n) (f := f) (x := false) (b := b) (c := c)
    (d := d) (y := false) (v := false) lo hi
  have flat : ∀ X, Fit X false false false false := fun X => by cases X <;> simp [Fit]
  refine ⟨glue n i f false b c d false false, (good_iff (by omega) _).2 fun X a r => ?_,
    4 * i - 3, 4 * i - 1, by omega, by omega, by rw [n1, n3, hc]; simp⟩
  rw [e] at r
  by_cases q : i ≤ X.row ∧ X ≠ A i
  · exact up X q.1 (by rw [e]; exact r) q.2
  cases X with
  | A j =>
    simp only [Site.row] at a r q
    have q : j ≤ i := by
      refine Nat.le_of_not_lt fun lt => q ⟨by omega, fun z => ?_⟩
      injection z with z; omega
    by_cases one : j = 1
    · subst one
      rw [at_first e, low (by omega), low (by omega), low (by omega)]
      exact flat _
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [at_A e (by omega), low (by omega), low (by omega), low (by omega), low (by omega)]
      exact flat _
  | Q j =>
    simp only [Site.row] at a r q
    have q : j < i := Nat.lt_of_not_le fun le => q ⟨le, by simp⟩
    rw [at_Q e (by omega) (by omega), low (by omega), low (by omega), low (by omega),
      low (by omega)]
    exact flat _
  | P j =>
    simp only [Site.row] at a r q
    have q : j < i := Nat.lt_of_not_le fun le => q ⟨le, by simp⟩
    rw [at_P e (by omega) (by omega), low (by omega), low (by omega), low (by omega),
      low (by omega)]
    exact flat _

theorem paint_step {odd : Bool} (e : s.length = n) (lo : 1 < i) (hi : i < n)
    (pt : Paint s (i + 1) odd)
    (ok : (if stop s i = R then (stop s (i + 1) == C) || !odd else !(stop s (i + 1) == C)) = true) :
    Paint s i (if stop s i = R then (stop s (i + 1) == C) && !odd else odd) := by
  intro α β
  -- it is enough to choose the old colors and the new ones
  have put : ∀ {f x b c d y v}, Upto s f (i + 1) →
      Fit (if stop s (i + 1) = C then adbc else abcd) x b c d →
      Fit (if stop s i = R then adbc else abcd) b c (f (5 * n - (i + 1))) y →
      Fit (if stop s i = R then acbd else abcd) d (f (4 * (i + 1) - 3)) (f (6 * n - (i + 1))) v →
      ∃ g, Upto s g i ∧ g (4 * i - 3) = x ∧ g (5 * n - i) = y ∧ g (5 * n - 1) = f (5 * n - 1) ∧
        g (6 * n - i) = v := by
    intro f x b c d y v h hA hQ hP
    obtain ⟨n1, _, _, _, n5, n6⟩ := glue_new (n := n) (f := f) (x := x) (b := b) (c := c) (d := d)
      (y := y) (v := v) (by omega) hi
    exact ⟨_, glue_upto e (by omega) hi h (.inl lo) hA hQ hP, n1, n5 (.inl lo),
      glue_zone (by unfold Zone; omega), n6⟩
  rw [e]
  by_cases z : stop s i = R
  · simp only [if_pos z] at ok put ⊢
    by_cases w : stop s (i + 1) = C
    · have w' : (stop s (i + 1) == C) = true := by simp [w]
      simp only [if_pos w] at put
      rw [w', Bool.true_and]
      obtain ⟨f, h, f1, f2, f3, f4⟩ := pt β α
      rw [e] at f2 f3 f4
      cases odd
      · obtain ⟨g, u, g1, g2, g3, g4⟩ := put (x := α) (b := β) (c := β) (d := α) (y := β) (v := β) h
          ⟨rfl, rfl⟩ ⟨rfl, f2.symm⟩ ⟨f4.symm, f1⟩
        exact ⟨g, u, g1, g2, g3.trans f3, g4⟩
      · obtain ⟨g, u, g1, g2, g3, g4⟩ := put (x := α) (b := α) (c := α) (d := α) (y := α) (v := β) h
          ⟨rfl, rfl⟩ ⟨rfl, f2.symm⟩ ⟨f4.symm, f1⟩
        exact ⟨g, u, g1, g2, g3.trans f3, g4⟩
    · have w' : (stop s (i + 1) == C) = false := by simpa using w
      simp only [if_neg w] at put
      rw [w', Bool.false_or] at ok
      rw [w', Bool.false_and]
      cases odd
      · obtain ⟨f, h, f1, f2, f3, f4⟩ := pt β β
        rw [e] at f2 f3 f4
        obtain ⟨g, u, g1, g2, g3, g4⟩ := put (x := α) (b := α) (c := β) (d := β) (y := α) (v := β) h
          ⟨rfl, rfl⟩ ⟨rfl, f2.symm⟩ ⟨f4.symm, f1⟩
        exact ⟨g, u, g1, g2, g3.trans f3, g4⟩
      · simp at ok
  · simp only [if_neg z] at ok put ⊢
    have w : stop s (i + 1) ≠ C := by simpa using ok
    simp only [if_neg w] at put
    obtain ⟨f, h, f1, f2, f3, f4⟩ := pt α β
    rw [e] at f2 f3 f4
    obtain ⟨g, u, g1, g2, g3, g4⟩ := put (x := α) (b := α) (c := α) (d := α)
      (y := if odd then β else α) (v := β) h ⟨rfl, rfl⟩ ⟨rfl, f2⟩ ⟨f1.symm, f4⟩
    exact ⟨g, u, g1, g2, g3.trans f3, g4⟩

theorem two_colors (e : s.length = n) : ∀ i, i + 1 ≤ n → ∀ odd,
    scan (stop s (i + 1) == C) odd (rest s i) = false → (1 ≤ i → Paint s (i + 1) odd) →
    TwoColors s := by
  intro i
  induction i with
  | zero =>
    intro _ odd h _
    have : rest s 0 = [] := by unfold rest; simp
    rw [this] at h
    simp [scan] at h
  | succ i ih =>
    intro le odd sc pt
    have pt := pt (by omega)
    rw [rest_cons (by omega) (by omega), scan_step] at sc
    by_cases ok : (if stop s (i + 1) = R then (stop s (i + 1 + 1) == C) || !odd
        else !(stop s (i + 1 + 1) == C)) = true
    · rw [ok, Bool.true_and] at sc
      exact ih (by omega) _ sc fun lo => paint_step e (by omega) (by omega) pt ok
    · by_cases z : stop s (i + 1) = R
      · rw [if_pos z] at ok
        simp only [Bool.or_eq_true, not_or] at ok
        have w : stop s (i + 1 + 1) ≠ C := by simpa using ok.1
        have o : odd = true := by simpa using ok.2
        subst o
        obtain ⟨f, h, f1, f2, f3, f4⟩ := pt false true
        rw [e] at f2 f3 f4
        refine close (b := false) (c := true) (d := true) e (by omega) (by omega) h f3 ?_ ?_ ?_ rfl
        · rw [if_neg w]; exact ⟨rfl, rfl⟩
        · rw [if_pos z]; exact ⟨rfl, f2.symm⟩
        · rw [if_pos z]; exact ⟨f4.symm, f1⟩
      · rw [if_neg z] at ok
        have w : stop s (i + 1 + 1) = C := by simpa using ok
        obtain ⟨f, h, f1, f2, f3, f4⟩ := pt false false
        rw [e] at f2 f3 f4
        have f2 : f (5 * n - (i + 1 + 1)) = false := by rw [f2]; split <;> rfl
        have f3 : f (5 * n - 1) = false := by rw [f3]; split <;> rfl
        refine close (b := true) (c := true) (d := false) e (by omega) (by omega) h f3 ?_ ?_ ?_ rfl
        · rw [if_pos w]; exact ⟨rfl, rfl⟩
        · rw [if_neg z]; exact ⟨rfl, f2⟩
        · rw [if_neg z]; exact ⟨f1.symm, f4⟩

theorem paint_last (two : 2 ≤ s.length) : Paint s s.length false := by
  intro α β
  let m := if stop s s.length = R then β else α
  let f := fun p => if p = 4 * s.length - 3 ∨ p = 4 * s.length then α else
    if p = 4 * s.length - 2 ∨ p = 4 * s.length - 1 then m else β
  have f1 : f (4 * s.length - 3) = α := if_pos (.inl rfl)
  have f2 : f (4 * s.length - 2) = m := by
    show (if _ then _ else _) = _; rw [if_neg (by omega), if_pos (.inl rfl)]
  have f3 : f (4 * s.length - 1) = m := by
    show (if _ then _ else _) = _; rw [if_neg (by omega), if_pos (.inr rfl)]
  have f4 : f (4 * s.length) = α := if_pos (.inr rfl)
  have f5 : f (5 * s.length - 1) = β := by
    show (if _ then _ else _) = _; rw [if_neg (by omega), if_neg (by omega)]
  have f6 : f (5 * s.length) = β := by
    show (if _ then _ else _) = _; rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨f, fun X a r ne => ?_, f1, by rw [show 5 * s.length - s.length = 4 * s.length by omega]; exact f4,
    f5, by rw [show 6 * s.length - s.length = 5 * s.length by omega]; exact f6⟩
  have q := Nat.le_antisymm r a
  cases X with
  | A j => exact absurd (by rw [← q]; rfl) ne
  | Q j =>
    simp only [Site.row] at q; subst q
    rw [at_last_Q rfl (by omega), f1, f2, f3, f4, panel_Q]
    show Fit _ _ m m _
    by_cases z : stop s s.length = R
    · rw [if_pos z]; exact ⟨rfl, rfl⟩
    · rw [if_neg z, show m = α from if_neg z]; exact ⟨rfl, rfl⟩
  | P j =>
    simp only [Site.row] at q; subst q
    rw [at_last_P rfl (by omega), f2, f3, f5, f6, panel_P]
    by_cases z : stop s s.length = R
    · rw [if_pos z, show m = β from if_pos z]; exact ⟨rfl, rfl⟩
    · rw [if_neg z]; exact ⟨rfl, rfl⟩

theorem legal_of_single (pos : 1 ≤ s.length) (h : Single s) : legal s = true := by
  by_cases ok : legal s = true
  · exact ok
  exfalso
  have sc : scan false false (rest s s.length) = false := by
    unfold rest; rw [Nat.sub_self]; simpa [legal] using ok
  rw [rest_cons pos (Nat.le_refl _), scan_step] at sc
  have o : (if stop s s.length = R then false && !false else false) = false := by split <;> rfl
  have o' : (if stop s s.length = R then false || !false else !false) = true := by split <;> rfl
  rw [o, o', Bool.true_and] at sc
  have m : s.length - 1 + 1 = s.length := by omega
  obtain ⟨f, g, p, q, a, b, ne⟩ := two_colors (s := s) rfl (s.length - 1) (by omega) false
    (by rw [m]; exact sc) (fun lo => by rw [m]; exact paint_last (by omega))
  exact ne ((single_iff s).1 h f g p q a b)

/-- **The wiring.** The track on a board is a single loop if and only if the board satisfies the run
rule. -/
theorem single_legal (s : Board) : Single s ↔ legal s = true := by
  match s with
  | [] => exact ⟨fun _ => rfl, fun _ p q a _ => absurd a (Nat.not_lt_zero p)⟩
  | x :: t =>
    have pos : 1 ≤ (x :: t).length := Nat.succ_le_succ (Nat.zero_le _)
    exact ⟨legal_of_single pos, single_of_legal pos⟩

end NightTrack
