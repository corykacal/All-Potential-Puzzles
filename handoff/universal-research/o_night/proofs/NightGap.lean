/-!
# Short edits connect all shortest Night Line solutions

Prepend NightLine.lean. A script is a list of clicks. A click names a row and says whether its
counter moves right. An edit replaces at most `k` consecutive clicks by equally many others.
`Link k S u v` says that such edits lead from `u` to `v` inside the set `S`. Every click costs one.

`Up F D a A B` is the set of shortest scripts from the board with parked set `A` to the board with
parked set `B` and one more row, which is right. `Down` is the same set with every script undone.

* `Up.skip_cases` and `Up.park_cases` take every shortest script apart. `shape` lists what can
  happen while the last row is held in the center.
* `lag` bounds how long two scripts to parked sets of different value must differ, and `tie` does
  so for two sets of equal value.
* `joined` connects all shortest transfers on `m` rows by edits of at most `max 2 (2 ^ (m - 3))`
  clicks, for every rule. `widest` is the case of the home challenge.
* `six` needs only edits of two clicks through six rows. `four` has one script through four rows.

NightReach.lean shows that these bounds are exact and which rules reach them.
-/

namespace NightGap
open NightLine NightLine.Pos

/-- A click names a row and says whether its counter moves right. -/
abbrev Click := Nat × Bool

/-- The direction of a move between neighboring stops. -/
def dir : Pos → Pos → Option Bool
  | L, C => some true
  | C, R => some true
  | C, L => some false
  | R, C => some false
  | _, _ => none

inductive Step : Board → Board → Click → Prop
  | here {x y : Pos} {b : Bool} (t : Board) : dir x y = some b →
      Step (x :: t) (y :: t) (t.length + 1, b)
  | up (x : Pos) {s t : Board} {i : Click} : Step s t i → Step (x :: s) (x :: t) i

/-- The word `w` leads from `s` to `t` and every board on the way satisfies `G`. -/
inductive Run (G : Board → Prop) : Board → List Click → Board → Prop
  | nil {s : Board} : G s → Run G s [] s
  | cons {s t u : Board} {i : Click} {w : List Click} : G s → Step s t i → Run G t w u →
      Run G s (i :: w) u

def turn (i : Click) : Click := (i.1, !i.2)

/-- The word that undoes `w`. -/
def back (w : List Click) : List Click := (w.map turn).reverse

variable {F : List Nat → Prop} {D a P : Nat → Int} {G H : Board → Prop}

@[simp] theorem back_length (w : List Click) : (back w).length = w.length := by simp [back]

@[simp] theorem back_nil : back [] = [] := rfl

theorem back_append (u v : List Click) : back (u ++ v) = back v ++ back u := by simp [back]

@[simp] theorem turn_turn (i : Click) : turn (turn i) = i := by simp [turn]

@[simp] theorem back_back (w : List Click) : back (back w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have : back (i :: w) = back w ++ [turn i] := by simp [back]
    rw [this, back_append, ih]
    simp [back]

theorem back_cons (i : Click) (w : List Click) : back (i :: w) = back w ++ [turn i] := by
  simp [back]

/-! ### Steps and runs -/

theorem dir_near {x y : Pos} {b : Bool} (h : dir x y = some b) : near x y = true := by
  cases x <;> cases y <;> simp_all [dir, near]

theorem near_dir {x y : Pos} (h : near x y = true) : ∃ b, dir x y = some b := by
  cases x <;> cases y <;> simp_all [dir, near]

theorem dir_symm {x y : Pos} {b : Bool} (h : dir x y = some b) : dir y x = some (!b) := by
  cases x <;> cases y <;> simp_all [dir]

theorem Step.move {s t : Board} {i : Click} (h : Step s t i) : Move s t i.1 := by
  induction h with
  | here t h => exact .here t (dir_near h)
  | up x _ ih => exact .up x ih

theorem step_of_move {s t : Board} {i : Nat} (h : Move s t i) : ∃ b, Step s t (i, b) := by
  induction h with
  | here t h => obtain ⟨b, e⟩ := near_dir h; exact ⟨b, .here t e⟩
  | up x _ ih => obtain ⟨b, e⟩ := ih; exact ⟨b, .up x e⟩

theorem Step.length_eq {s t : Board} {i : Click} (h : Step s t i) : t.length = s.length :=
  h.move.length_eq

theorem Step.symm {s t : Board} {i : Click} (h : Step s t i) : Step t s (turn i) := by
  induction h with
  | here t h => exact .here t (dir_symm h)
  | up x _ ih => exact .up x ih

theorem Step.low {s t : Board} {i : Click} (h : Step s t i) : i.1 ≤ s.length := by
  induction h with
  | here t _ => simp
  | up x _ ih => simp; omega

theorem Step.unique {s t t' : Board} {i : Click} (h : Step s t i) (g : Step s t' i) : t = t' := by
  induction h generalizing t' with
  | @here x y b t n =>
    cases g with
    | @here _ y' _ _ n' =>
      have : y = y' := by cases x <;> cases y <;> cases y' <;> cases b <;> simp_all [dir]
      rw [this]
    | up _ g => have := g.low; simp at this; omega
  | @up x s t i m ih =>
    cases g with
    | here _ n => have := m.low; simp at this; omega
    | up _ g => rw [ih g]

theorem dir_irrefl {x : Pos} {b : Bool} : dir x x ≠ some b := by cases x <;> simp [dir]

theorem Step.click {s t : Board} {i i' : Click} (h : Step s t i) (g : Step s t i') : i = i' := by
  induction h with
  | here t n =>
    cases g with
    | here _ n' => rw [n] at n'; injection n' with e; rw [e]
    | up _ _ => exact absurd n dir_irrefl
  | up x m ih =>
    cases g with
    | here _ n => exact absurd n dir_irrefl
    | up _ g => exact ih g

theorem Run.first {s t : Board} {w : List Click} (h : Run G s w t) : G s := by
  cases h <;> assumption

theorem Run.last {s t : Board} {w : List Click} (h : Run G s w t) : G t := by
  induction h <;> assumption

theorem Run.length_eq {s t : Board} {w : List Click} (h : Run G s w t) : t.length = s.length := by
  induction h with
  | nil _ => rfl
  | cons _ m _ ih => rw [ih, m.length_eq]

theorem Run.append {s t u : Board} {v w : List Click} (h : Run G s v t) (g : Run G t w u) :
    Run G s (v ++ w) u := by
  induction h with
  | nil _ => exact g
  | cons ok m _ ih => exact .cons ok m (ih g)

theorem Run.one {s t : Board} {i : Click} (hs : G s) (m : Step s t i) (ht : G t) :
    Run G s [i] t := .cons hs m (.nil ht)

theorem Run.undo {s t : Board} {w : List Click} (h : Run G s w t) : Run G t (back w) s := by
  induction h with
  | nil ok => exact .nil ok
  | cons ok m g ih =>
    rw [back_cons]
    exact ih.append (.one g.first m.symm ok)

theorem Run.lift {x : Pos} {s t : Board} {w : List Click} (up : ∀ r, G r → H (x :: r))
    (h : Run G s w t) : Run H (x :: s) w (x :: t) := by
  induction h with
  | nil ok => exact .nil (up _ ok)
  | cons ok m _ ih => exact .cons (up _ ok) (.up x m) ih

theorem Run.mono {s t : Board} {w : List Click} (up : ∀ r, G r → H r) (h : Run G s w t) :
    Run H s w t := by
  induction h with
  | nil ok => exact .nil (up _ ok)
  | cons ok m _ ih => exact .cons (up _ ok) m ih

theorem Run.nil_eq {s t : Board} (h : Run G s [] t) : s = t := by cases h; rfl

theorem Run.unique {s t t' : Board} {w : List Click} (h : Run G s w t) (g : Run G s w t') :
    t = t' := by
  induction h with
  | nil _ => exact g.nil_eq
  | cons _ m _ ih =>
    cases g with
    | cons _ m' g => rw [← m.unique m'] at g; exact ih g

theorem Run.split {s t : Board} {v : List Click} : ∀ {u : List Click}, Run G s (u ++ v) t →
    ∃ m, Run G s u m ∧ Run G m v t := by
  intro u
  induction u generalizing s with
  | nil => exact fun h => ⟨s, .nil h.first, h⟩
  | cons i u ih =>
    intro h
    cases h with
    | cons ok m h => obtain ⟨q, A, B⟩ := ih h; exact ⟨q, .cons ok m A, B⟩

/-- All clicks are on rows up to `m`. -/
def Below (m : Nat) (w : List Click) : Prop := ∀ i ∈ w, i.1 ≤ m

theorem Run.within {s t : Board} {w : List Click} (h : Run G s w t) : Below s.length w := by
  induction h with
  | nil _ => intro i m; simp at m
  | cons _ m _ ih =>
    intro i k
    rcases List.mem_cons.1 k with rfl | k
    · exact m.low
    · have := ih i k; rw [m.length_eq] at this; exact this

theorem Run.left {s t : Board} {w : List Click} (h : Run (Ok F) s w t) :
    Run (Ok F) (L :: s) w (L :: t) := h.lift fun _ o => o.left

theorem Run.right {s t : Board} {w : List Click} (h : Run (Ok F) s w t) :
    Run (Ok F) (R :: s) w (R :: t) := h.lift fun _ o => o.right

theorem Run.walk {s t : Board} {w : List Click} (h : Run (Ok F) s w t) :
    Walk F unit s t w.length := by
  induction h with
  | nil ok => exact .nil ok
  | cons ok m _ ih =>
    have := Walk.cons ok m.move ih
    simpa [unit, Nat.add_comm] using this

theorem run_of_walk {s t : Board} {n : Nat} (h : Walk F unit s t n) :
    ∃ w, Run (Ok F) s w t ∧ w.length = n := by
  induction h with
  | nil ok => exact ⟨[], .nil ok, rfl⟩
  | @cons s t u i n ok m _ ih =>
    obtain ⟨w, W, e⟩ := ih
    obtain ⟨b, g⟩ := step_of_move m
    exact ⟨_, .cons ok g W, by simp [e, unit, Nat.add_comm]⟩

/-- Cut a run at the first click of the last row. -/
theorem Run.cut {A E : Board} {w : List Click} (h : Run G A w E) : ∀ {x y : Pos} {s t : Board},
    A = x :: s → E = y :: t →
    (x = y ∧ Run (fun r => G (x :: r)) s w t) ∨
    ∃ u b v r z, w = u ++ (s.length + 1, b) :: v ∧ Run (fun r => G (x :: r)) s u r ∧
      dir x z = some b ∧ Run G (z :: r) v (y :: t) := by
  induction h with
  | nil ok =>
    intro x y s t e f
    subst e
    injection f with f g
    subst f g
    exact .inl ⟨rfl, .nil ok⟩
  | @cons A B E i w ok m W ih =>
    intro x y s t e f
    subst e f
    cases m with
    | @here _ z b _ n => exact .inr ⟨[], b, w, s, z, rfl, .nil ok, n, W⟩
    | @up _ _ r _ m =>
      have len := m.length_eq
      rcases ih rfl rfl with ⟨e, V⟩ | ⟨u, b, v, q, z, rfl, V, n, W⟩
      · exact .inl ⟨e, .cons ok m V⟩
      · exact .inr ⟨i :: u, b, v, q, z, by simp [len], .cons ok m V, n, W⟩

/-! ### Edits -/

/-- One replacement of at most `k` consecutive clicks by equally many. -/
def Near (k : Nat) (u v : List Click) : Prop :=
  ∃ p x y q, u = p ++ x ++ q ∧ v = p ++ y ++ q ∧ x.length = y.length ∧ x.length ≤ k

/-- A chain of such replacements inside the set `S`. -/
inductive Link (k : Nat) (S : List Click → Prop) : List Click → List Click → Prop
  | refl {u : List Click} : S u → Link k S u u
  | step {u v w : List Click} : S u → Near k u v → Link k S v w → Link k S u w

variable {k : Nat} {S S' : List Click → Prop} {u v w : List Click}

theorem Near.symm (h : Near k u v) : Near k v u := by
  obtain ⟨p, x, y, q, rfl, rfl, e, l⟩ := h
  exact ⟨p, y, x, q, rfl, rfl, e.symm, e ▸ l⟩

theorem Near.context (h : Near k u v) (p q : List Click) : Near k (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨p', x, y, q', rfl, rfl, e, l⟩ := h
  exact ⟨p ++ p', x, y, q' ++ q, by simp, by simp, e, l⟩

theorem Near.back (h : Near k u v) : Near k (NightGap.back u) (NightGap.back v) := by
  obtain ⟨p, x, y, q, rfl, rfl, e, l⟩ := h
  exact ⟨NightGap.back q, NightGap.back x, NightGap.back y, NightGap.back p,
    by simp [back_append], by simp [back_append], by simp [e], by simpa using l⟩

theorem Link.first (h : Link k S u v) : S u := by cases h <;> assumption

theorem Link.last (h : Link k S u v) : S v := by induction h <;> assumption

theorem Link.trans (h : Link k S u v) (g : Link k S v w) : Link k S u w := by
  induction h with
  | refl _ => exact g
  | step s n _ ih => exact .step s n (ih g)

theorem Link.single (hu : S u) (n : Near k u v) (hv : S v) : Link k S u v := .step hu n (.refl hv)

theorem Link.symm (h : Link k S u v) : Link k S v u := by
  induction h with
  | refl s => exact .refl s
  | step s n g ih => exact ih.trans (.single g.first n.symm s)

theorem Link.map (h : Link k S u v) {f : List Click → List Click} (hs : ∀ w, S w → S' (f w))
    (hn : ∀ x y, Near k x y → Near k (f x) (f y)) : Link k S' (f u) (f v) := by
  induction h with
  | refl s => exact .refl (hs _ s)
  | step s n _ ih => exact .step (hs _ s) (hn _ _ n) ih

theorem Link.wider {k' : Nat} (h : Link k S u v) (le : k ≤ k') : Link k' S u v := by
  induction h with
  | refl s => exact .refl s
  | step s n _ ih =>
    obtain ⟨p, x, y, q, e, f, g, l⟩ := n
    exact .step s ⟨p, x, y, q, e, f, g, Nat.le_trans l le⟩ ih

/-- A single click is never the whole difference. -/
theorem near_one {s t : Board} {u v : List Click} (U : Run G s u t) (V : Run G s v t)
    (n : Near 1 u v) : u = v := by
  obtain ⟨p, x, y, q, rfl, rfl, e, l⟩ := n
  match x, y, e, l with
  | [], [], _, _ => rfl
  | [i], [i'], _, _ =>
    obtain ⟨m, A, B⟩ := U.split
    obtain ⟨m', A', B'⟩ := A.split
    obtain ⟨k, A2, B2⟩ := V.split
    obtain ⟨k', A3, B3⟩ := A2.split
    have e1 := A'.unique A3
    subst e1
    have e2 := B.undo.unique B2.undo
    subst e2
    cases B' with
    | cons _ g Z =>
      cases B3 with
      | cons _ g' Z' =>
        have e3 := Z.nil_eq
        have e4 := Z'.nil_eq
        subst e3 e4
        rw [g.click g']

/-! ### Shortest transfers -/

theorem price (law : Law F unit D a P) (m : Nat) : D (m + 1) = 2 * (1 + D m - P (m + 1)) := by
  simpa [unit] using law.step m

theorem worth (law : Law F unit D a P) (m : Nat) : a (m + 1) = D (m + 1) - D m - 1 := by
  simpa [unit] using law.gain m

theorem worth_one (law : Law F unit D a P) : a 1 = 1 := by
  simpa [unit] using gain_one law

theorem Conf.board_inj : ∀ {x y : Conf}, x.board = y.board → x = y
  | .nil, .nil, _ => rfl
  | .nil, .one, h => by simp [Conf.board] at h
  | .nil, .skip _, h => by simp [Conf.board] at h
  | .nil, .park _, h => by simp [Conf.board] at h
  | .one, .nil, h => by simp [Conf.board] at h
  | .one, .one, _ => rfl
  | .one, .skip _, h => by simp [Conf.board] at h
  | .one, .park _, h => by simp [Conf.board] at h
  | .skip _, .nil, h => by simp [Conf.board] at h
  | .skip _, .one, h => by simp [Conf.board] at h
  | .skip x, .skip y, h => by
      have : x = y := Conf.board_inj (by simpa [Conf.board] using h)
      rw [this]
  | .skip _, .park _, h => by simp [Conf.board] at h
  | .park _, .nil, h => by simp [Conf.board] at h
  | .park _, .one, h => by simp [Conf.board] at h
  | .park _, .skip _, h => by simp [Conf.board] at h
  | .park x, .park y, h => by
      have : x = y := Conf.board_inj (by simpa [Conf.board] using h)
      rw [this]

theorem rows_zero {T : Conf} (h : T.rows = 0) : T = .nil := by
  cases T <;> simp [Conf.rows] at h ⊢

theorem rows_one {T : Conf} (h : T.rows = 1) : T = .one ∨ T = .skip .nil := by
  cases T with
  | nil => simp [Conf.rows] at h
  | one => exact .inl rfl
  | skip x => exact .inr (by rw [rows_zero (T := x) (by simpa [Conf.rows] using h)])
  | park x => simp [Conf.rows] at h

/-- Shortest scripts from `X_A` to `Y_B`. -/
def Up (F : List Nat → Prop) (D a : Nat → Int) (A B : Conf) (w : List Click) : Prop :=
  Run (Ok F) A.board w (R :: B.board) ∧ (w.length : Int) = D A.rows - A.val a - B.val a

/-- Shortest scripts from `Y_B` to `X_A`. -/
def Down (F : List Nat → Prop) (D a : Nat → Int) (B A : Conf) (w : List Click) : Prop :=
  Run (Ok F) (R :: B.board) w A.board ∧ (w.length : Int) = D A.rows - A.val a - B.val a

theorem Up.undo {A B : Conf} {w : List Click} (h : Up F D a A B w) : Down F D a B A (back w) :=
  ⟨h.1.undo, by simpa using h.2⟩

theorem Down.undo {A B : Conf} {w : List Click} (h : Down F D a B A w) : Up F D a A B (back w) :=
  ⟨h.1.undo, by simpa using h.2⟩

theorem Up.rows {A B : Conf} {w : List Click} (h : Up F D a A B w) : A.rows = B.rows + 1 := by
  simpa using h.1.length_eq.symm

theorem Down.rows {A B : Conf} {w : List Click} (h : Down F D a B A w) : A.rows = B.rows + 1 :=
  h.undo.rows

theorem Up.left_ok {A B : Conf} {u : List Click} (U : Up F D a A B u) : F A.set := by
  simpa using U.1.first.2

theorem Up.right_ok {A B : Conf} {u : List Click} (U : Up F D a A B u) : F B.set := by
  simpa using U.1.last.of_right.2

theorem Up.below {A B : Conf} {w : List Click} (h : Up F D a A B w) : Below A.rows w := by
  have := h.1.within
  simpa using this

theorem up_least (h : Rule F) (law : Law F unit D a P) {A B : Conf} {w : List Click}
    (W : Run (Ok F) A.board w (R :: B.board)) : D A.rows - A.val a - B.val a ≤ w.length := by
  have e : A.rows = B.rows + 1 := by simpa using W.length_eq.symm
  rw [e]
  exact lower h law B.rows A B _ e rfl W.walk

theorem down_least (h : Rule F) (law : Law F unit D a P) {A B : Conf} {w : List Click}
    (W : Run (Ok F) (R :: B.board) w A.board) : D A.rows - A.val a - B.val a ≤ w.length := by
  simpa using up_least h law W.undo

theorem up_exists (h : Rule F) (law : Law F unit D a P) {A B : Conf} (e : A.rows = B.rows + 1)
    (fA : F A.set) (fB : F B.set) : ∃ w, Up F D a A B w := by
  obtain ⟨n, W, l⟩ := upper h law B.rows A B e rfl fA fB
  obtain ⟨w, V, rfl⟩ := run_of_walk W
  exact ⟨w, V, by rw [e]; exact l⟩

theorem down_exists (h : Rule F) (law : Law F unit D a P) {A B : Conf} (e : A.rows = B.rows + 1)
    (fA : F A.set) (fB : F B.set) : ∃ w, Down F D a B A w := by
  obtain ⟨w, W⟩ := up_exists h law e fA fB
  exact ⟨_, W.undo⟩

theorem vary_run (h : Rule F) (law : Law F unit D a P) {S T : Conf} {w : List Click}
    (W : Run (Ok F) S.board w T.board) : T.val a - S.val a ≤ w.length :=
  vary h law (K := S.rows) (fun k _ => lower h law k) (Nat.le_refl _) W.walk

theorem side_run (h : Rule F) (law : Law F unit D a P) {S T : Conf} {w : List Click}
    (W : Run (Ok F) (R :: S.board) w (R :: T.board)) : T.val a - S.val a ≤ w.length :=
  vary_right h law (lower h law S.rows) rfl W.walk

/-! ### The last row enters and leaves the center at a parked board -/

theorem gate {z : Pos} {s : Board} {j : Nat} (nz : z ≠ C) (len : s.length = j + 1)
    (oz : Ok F (z :: s)) (oc : Ok F (C :: s)) :
    ∃ T : Conf, T.rows = j ∧ s = R :: T.board ∧ F ((j + 2) :: T.set) := by
  match s with
  | [] => simp at len
  | L :: _ => have := oc.1; simp [legal, scan] at this
  | C :: _ => have := oc.1; simp [legal, scan] at this
  | R :: r =>
    have h1 : scan false true r = true := by simpa [legal, scan] using oc.1
    have h2 : scan false false r = true := by
      cases z <;> first | exact absurd rfl nz | simpa [legal, scan] using oz.1
    obtain ⟨T, eT⟩ := regular h1 h2
    subst eT
    have rT : T.rows = j := by simpa using len
    exact ⟨T, rT, rfl, by simpa [centers, rT] using oc.2⟩

/-- Legal boards above the support of a held center. -/
def Odd (F : List Nat → Prop) (s : Board) : Prop := scan false true s = true ∧ F (centers s)

theorem held {s t : Board} {w : List Click} (h : Rule F)
    (W : Run (fun r => Ok F (C :: r)) s w t) : ∀ {q : Board}, s = R :: q →
    ∃ q', t = R :: q' ∧ Run (Odd F) q w q' := by
  have odd : ∀ q, Ok F (C :: R :: q) → Odd F q := fun q o =>
    ⟨by simpa [legal, scan] using o.1, h.tail (by simpa [centers] using o.2)⟩
  induction W with
  | nil ok => rintro q rfl; exact ⟨q, rfl, .nil (odd q ok)⟩
  | cons ok m W ih =>
    rintro q rfl
    cases m with
    | @here _ y _ _ n =>
      have := W.first.1
      cases y <;> simp [dir] at n
      simp [legal, scan] at this
    | up _ m =>
      obtain ⟨q', e, V⟩ := ih rfl
      exact ⟨q', e, .cons (odd q ok) m V⟩

theorem odd_left {A E : Board} {w : List Click} (W : Run (Odd F) A w E) : ∀ {s : Board},
    s ≠ [] → A = L :: s → ∃ t, E = L :: t ∧ Run (Odd F) s w t := by
  have odd : ∀ s, Odd F (L :: s) → Odd F s := fun s o =>
    ⟨by simpa [scan] using o.1, by simpa [centers] using o.2⟩
  induction W with
  | nil ok => rintro s _ rfl; exact ⟨s, rfl, .nil (odd s ok)⟩
  | cons ok m W ih =>
    rintro s ne rfl
    cases m with
    | @here _ y _ _ n =>
      have o := W.first.1
      have o' := ok.1
      cases y <;> simp [dir] at n
      match s with
      | [] => exact absurd rfl ne
      | L :: _ => simp [scan] at o
      | C :: _ => simp [scan] at o
      | R :: _ => simp [scan] at o'
    | @up _ _ t _ m =>
      have ne' : t ≠ [] := by
        rintro rfl
        have := m.length_eq
        exact ne (List.eq_nil_of_length_eq_zero this.symm)
      obtain ⟨q', e, V⟩ := ih ne' rfl
      exact ⟨q', e, .cons (odd s ok) m V⟩

theorem odd_park {A E : Board} {w : List Click} (h : Rule F) (W : Run (Odd F) A w E) :
    ∀ {s : Board}, A = C :: R :: s → ∃ t, E = C :: R :: t ∧ Run (Ok F) s w t := by
  have ok' : ∀ s, Odd F (C :: R :: s) → Ok F s := fun s o =>
    ⟨by simpa [legal, scan] using o.1, h.tail (by simpa [centers] using o.2)⟩
  induction W with
  | nil ok => rintro s rfl; exact ⟨s, rfl, .nil (ok' s ok)⟩
  | cons ok m W ih =>
    rintro s rfl
    cases m with
    | @here _ y _ _ n =>
      have o := W.first.1
      cases y <;> simp [dir] at n <;> simp [scan] at o
    | up _ m =>
      cases m with
      | @here _ y _ _ n =>
        have o := W.first.1
        cases y <;> simp [dir] at n
        simp [scan] at o
      | up _ m =>
        obtain ⟨q', e, V⟩ := ih rfl
        exact ⟨q', e, .cons (ok' s ok) m V⟩

def skips : Nat → Conf → Conf
  | 0, x => x
  | d + 1, x => .skip (skips d x)

/-- What can happen in a shortest script while the last row is held. -/
inductive Wait (F : List Nat → Prop) (a : Nat → Int) : Conf → List Click → Conf → Prop
  | stay (x : Conf) : Wait F a x [] x
  | add (d : Nat) : Wait F a (skips d (.skip .nil)) [(1, true)] (skips d .one)
  | deep (d : Nat) {y z : Conf} {w : List Click} : Run (Ok F) y.board w z.board →
      (w.length : Int) = z.val a - y.val a →
      Wait F a (skips d (.park y)) w (skips d (.park z))

theorem Wait.skip {x T : Conf} {w : List Click} (h : Wait F a x w T) :
    Wait F a (.skip x) w (.skip T) := by
  cases h with
  | stay x => exact .stay _
  | add d => exact .add (d + 1)
  | deep d W e => exact .deep (d + 1) W e

theorem held_least (h : Rule F) (law : Law F unit D a P) : ∀ (x T : Conf) {w : List Click},
    Run (Odd F) x.board w T.board → T.val a - x.val a ≤ w.length := by
  have one := worth_one law
  intro x
  induction x with
  | nil =>
    intro T w W
    have e : T.rows = 0 := by simpa [Conf.board] using W.length_eq
    obtain rfl := rows_zero e
    simp [Conf.val]; omega
  | one =>
    intro T w W
    have e : T.rows = 1 := by simpa [Conf.board] using W.length_eq
    rcases rows_one e with rfl | rfl <;> simp [Conf.val, one] <;> omega
  | skip x ih =>
    intro T w W
    match k : x.rows with
    | 0 =>
      have e : T.rows = 1 := by simpa [Conf.board, k] using W.length_eq
      obtain rfl := rows_zero k
      rcases rows_one e with rfl | rfl
      · cases w with
        | nil => have := W.nil_eq; simp [Conf.board] at this
        | cons i w => simp [Conf.val, one]; omega
      · simp [Conf.val]; omega
    | n + 1 =>
      have ne : x.board ≠ [] := by
        intro z
        have := congrArg List.length z
        simp [k] at this
      obtain ⟨t, e, V⟩ := odd_left W ne rfl
      cases T with
      | nil => simp [Conf.board] at e
      | one => simp [Conf.board] at e
      | park _ => simp [Conf.board] at e
      | skip T =>
        have e : T.board = t := by simpa [Conf.board] using e
        subst e
        simpa [Conf.val] using ih T V
  | park x _ =>
    intro T w W
    obtain ⟨t, e, V⟩ := odd_park h W rfl
    have len := V.length_eq
    cases T with
    | nil => simp [Conf.board] at e
    | one => simp [Conf.board] at e
    | skip _ => simp [Conf.board] at e
    | park T =>
      have e : T.board = t := by simpa [Conf.board] using e
      subst e
      have r : T.rows = x.rows := by simpa using len
      have := vary_run h law V
      simp [Conf.val, r]
      omega

theorem shape (h : Rule F) (law : Law F unit D a P) : ∀ (x T : Conf) {w : List Click},
    Run (Odd F) x.board w T.board → (w.length : Int) = T.val a - x.val a → Wait F a x w T := by
  have one := worth_one law
  intro x
  induction x with
  | nil =>
    intro T w W l
    have e : T.rows = 0 := by simpa [Conf.board] using W.length_eq
    obtain rfl := rows_zero e
    have : w = [] := List.eq_nil_of_length_eq_zero (by simp [Conf.val] at l; omega)
    subst this
    exact .stay _
  | one =>
    intro T w W l
    have e : T.rows = 1 := by simpa [Conf.board] using W.length_eq
    rcases rows_one e with rfl | rfl
    · have : w = [] := List.eq_nil_of_length_eq_zero (by simp [Conf.val] at l; omega)
      subst this
      exact .stay _
    · simp [Conf.val, one] at l
  | skip x ih =>
    intro T w W l
    match k : x.rows with
    | 0 =>
      have e : T.rows = 1 := by simpa [Conf.board, k] using W.length_eq
      obtain rfl := rows_zero k
      rcases rows_one e with rfl | rfl
      · have l : w.length = 1 := by simp [Conf.val, one] at l; omega
        match w, l with
        | [i], _ =>
          cases W with
          | cons _ m W =>
            have e := W.nil_eq
            subst e
            have : i = (1, true) := by
              cases m with
              | here _ n => simp [dir] at n; simp [← n, Conf.rows]
            subst this
            exact .add 0
      · have : w = [] := List.eq_nil_of_length_eq_zero (by simp [Conf.val] at l; omega)
        subst this
        exact .stay _
    | n + 1 =>
      have ne : x.board ≠ [] := by
        intro z
        have := congrArg List.length z
        simp [k] at this
      obtain ⟨t, e, V⟩ := odd_left W ne rfl
      cases T with
      | nil => simp [Conf.board] at e
      | one => simp [Conf.board] at e
      | park _ => simp [Conf.board] at e
      | skip T =>
        have e : T.board = t := by simpa [Conf.board] using e
        subst e
        exact (ih T V (by simpa [Conf.val] using l)).skip
  | park x _ =>
    intro T w W l
    obtain ⟨t, e, V⟩ := odd_park h W rfl
    have len := V.length_eq
    cases T with
    | nil => simp [Conf.board] at e
    | one => simp [Conf.board] at e
    | skip _ => simp [Conf.board] at e
    | park T =>
      have e : T.board = t := by simpa [Conf.board] using e
      subst e
      have r : T.rows = x.rows := by simpa using len
      exact .deep 0 V (by simp [Conf.val, r] at l; omega)

theorem Wait.same {x T : Conf} {w : List Click} (h : Wait F a x w T) (l : w = []) : T = x := by
  cases h with
  | stay => rfl
  | add d => simp at l
  | deep d W _ => subst l; rw [Conf.board_inj W.nil_eq]

/-! ### How every shortest transfer is built -/

theorem dir_center {z y : Pos} {b : Bool} (nz : z ≠ C) (h : dir z y = some b) : y = C := by
  cases z <;> cases y <;> simp_all [dir]

theorem dir_from {z : Pos} {b : Bool} (h : dir C z = some b) : z ≠ C := by
  cases z <;> simp_all [dir]

/-- After the last row is held, a shortest script waits, releases it to the right and never
touches it again. -/
theorem Up.park_cases (h : Rule F) (law : Law F unit D a P) {x B : Conf} {u : List Click}
    (U : Up F D a (.park x) B u) : ∃ (T : Conf) (w v : List Click), T.rows = x.rows ∧
      F ((x.rows + 2) :: T.set) ∧ (w.length : Int) = T.val a - x.val a ∧ Wait F a x w T ∧
      Run (fun r => Ok F (C :: r)) (R :: x.board) w (R :: T.board) ∧
      Down F D a T B v ∧ u = w ++ (x.rows + 2, true) :: v := by
  have rB : B.rows = x.rows + 1 := by have := U.rows; simp [Conf.rows] at this; omega
  have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
  have len : (u.length : Int) = 1 + D (x.rows + 1) - x.val a - B.val a := by
    have := U.2
    simp [Conf.rows, Conf.val] at this
    omega
  rcases U.1.cut rfl rfl with ⟨e, _⟩ | ⟨w, b, v, r, z, rfl, W, n, V⟩
  · exact absurd e (by simp)
  have nz := dir_from n
  obtain ⟨q, rfl, O⟩ := held h W rfl
  have lq : q.length = x.rows := by simpa using O.length_eq
  obtain ⟨T, rT, eT, fT⟩ := gate (j := x.rows) nz (by simp [lq]) V.first W.last
  have eT : q = T.board := by simpa using eT
  subst eT
  have l1 := held_least h law x T O
  simp at len
  rcases V.cut rfl rfl with ⟨rfl, V'⟩ | ⟨v1, b', v2, r2, z', rfl, V1, n', V2⟩
  · have V' : Run (Ok F) (R :: T.board) v B.board := V'.mono fun _ o => o.of_right
    have l2 := down_least h law V'
    rw [rB] at l2
    have bt : b = true := by simpa [dir, eq_comm] using n
    subst bt
    refine ⟨T, w, v, rT, fT, by omega, shape h law x T O (by omega), W, ⟨V', by rw [rB]; omega⟩, ?_⟩
    simp
  · exfalso
    have ez := dir_center nz n'
    subst ez
    obtain ⟨T2, rT2, rfl, _⟩ := gate (j := x.rows) nz
      (by have := V1.length_eq; simp at this; omega) V1.last V2.first
    have V1' : Run (Ok F) (R :: T.board) v1 (R :: T2.board) := by
      cases z with
      | L => exact V1.mono fun _ o => o.of_left
      | R => exact V1.mono fun _ o => o.of_right
      | C => exact absurd rfl nz
    have l2 := side_run h law V1'
    have l3 := up_least h law (A := .park T2) V2
    simp [Conf.rows, Conf.val, rT2] at l3
    simp at len
    omega

/-- A shortest script crosses the last row once, at a best parked set, without a pause. -/
theorem Up.skip_cases (h : Rule F) (law : Law F unit D a P) {x B : Conf} {u : List Click} {j : Nat}
    (rx : x.rows = j + 1) (U : Up F D a (.skip x) B u) : ∃ (T : Conf) (w v : List Click),
      T.rows = j ∧ F ((j + 2) :: T.set) ∧ T.val a = P (j + 2) ∧ Up F D a x T w ∧
      Down F D a T B v ∧ u = w ++ (j + 2, true) :: (j + 2, true) :: v := by
  have rB : B.rows = j + 1 := by have := U.rows; simp [Conf.rows] at this; omega
  have s : D (j + 2) = 2 * (1 + D (j + 1) - P (j + 2)) := price law (j + 1)
  have g : a (j + 2) = D (j + 2) - D (j + 1) - 1 := worth law (j + 1)
  have len : (u.length : Int) = D (j + 2) - x.val a - B.val a := by
    have := U.2
    simp [Conf.rows, Conf.val, rx] at this
    exact this
  rcases U.1.cut rfl rfl with ⟨e, _⟩ | ⟨w, b, v, r, z, rfl, W, n, V⟩
  · exact absurd e (by simp)
  have ez := dir_center (by simp) n
  subst ez
  obtain ⟨T, rT, rfl, fT⟩ := gate (j := j) (z := L) (by simp)
    (by have := W.length_eq; simp [rx] at this; omega) W.last V.first
  have W' : Run (Ok F) x.board w (R :: T.board) := W.mono fun _ o => o.of_left
  have l1 := up_least h law W'
  have l2 := up_least h law (A := .park T) V
  have best := law.le T (by rw [rT]; exact fT)
  simp [Conf.rows, Conf.val, rT] at l2
  simp at len
  rw [rx] at l1
  rw [rT] at best
  have bt : b = true := by simpa [dir, eq_comm] using n
  subst bt
  have top : T.val a = P (j + 2) := by omega
  have V' : Up F D a (.park T) B v := ⟨V, by simp [Conf.rows, Conf.val, rT]; omega⟩
  obtain ⟨T', w', v', rT', fT', lw, sh, _, Q, rfl⟩ := V'.park_cases h law
  have best' := law.le T' (by rw [rT']; exact fT')
  rw [rT', rT] at best'
  have : w' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  have same : T' = T := by
    cases sh with
    | stay => rfl
    | deep d W _ => rw [Conf.board_inj W.nil_eq]
  subst same
  exact ⟨T', w, v', rT, fT, top, ⟨W', by rw [rx]; omega⟩, Q, by simp [rx, rT]⟩

/-! ### Building shortest transfers -/

theorem Up.cross (law : Law F unit D a P) {x T B : Conf} {j : Nat} {w v : List Click}
    (rT : T.rows = j) (f : F ((j + 2) :: T.set)) (top : T.val a = P (j + 2))
    (W : Up F D a x T w) (V : Down F D a T B v) :
    Up F D a (.skip x) B (w ++ (j + 2, true) :: (j + 2, true) :: v) := by
  have rx := W.rows
  have rB := V.rows
  have s : D (j + 2) = 2 * (1 + D (j + 1) - P (j + 2)) := price law (j + 1)
  have ok := ok_held (F := F) T (by simpa [rT] using f)
  have n : (R :: T.board).length + 1 = j + 2 := by simp [rT]
  have m1 : Step (L :: R :: T.board) (C :: R :: T.board) (j + 2, true) := n ▸ .here _ rfl
  have m2 : Step (C :: R :: T.board) (R :: R :: T.board) (j + 2, true) := n ▸ .here _ rfl
  refine ⟨W.1.left.append (.cons W.1.last.left m1 (.cons ok m2 V.1.right)), ?_⟩
  have l1 := W.2
  have l2 := V.2
  rw [rx, rT] at l1
  rw [rB, rT] at l2
  have e : ((w ++ (j + 2, true) :: (j + 2, true) :: v).length : Int) = w.length + v.length + 2 := by
    simp; omega
  have r : (Conf.skip x).rows = j + 2 := by simp [Conf.rows, rx, rT]
  rw [e, r]
  show _ = D (j + 2) - x.val a - B.val a
  omega

theorem Up.free (law : Law F unit D a P) {x B : Conf} {v : List Click}
    (f : F ((x.rows + 2) :: x.set)) (V : Down F D a x B v) :
    Up F D a (.park x) B ((x.rows + 2, true) :: v) := by
  have rB := V.rows
  have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
  have n : (R :: x.board).length + 1 = x.rows + 2 := by simp
  have m : Step (C :: R :: x.board) (R :: R :: x.board) (x.rows + 2, true) := n ▸ .here _ rfl
  refine ⟨.cons (ok_held x f) m V.1.right, ?_⟩
  have l := V.2
  rw [rB] at l
  simp [Conf.rows, Conf.val]
  omega

theorem Down.cross (law : Law F unit D a P) {Q T U : Conf} {j : Nat} {w v : List Click}
    (rT : T.rows = j) (f : F ((j + 2) :: T.set)) (top : T.val a = P (j + 2))
    (W : Up F D a Q T w) (V : Down F D a T U v) :
    Down F D a Q (.skip U) (w ++ (j + 2, false) :: (j + 2, false) :: v) := by
  have := (Up.cross law rT f top V.undo W.undo).undo
  simpa [back_append, back_cons, turn] using this

theorem Down.free (law : Law F unit D a P) {Q x : Conf} {w : List Click}
    (f : F ((x.rows + 2) :: x.set)) (W : Up F D a Q x w) :
    Down F D a Q (.park x) (w ++ [(x.rows + 2, false)]) := by
  have := (Up.free law f W.undo).undo
  simpa [back_append, back_cons, turn] using this

/-! ### Numbers -/

/-- How far the price stays below the price with a single washer. -/
def short (D : Nat → Int) (m : Nat) : Int := 2 ^ (m + 1) - 2 - D m

theorem peak_nonneg (h : Rule F) (law : Law F unit D a P) (m : Nat) : 0 ≤ P (m + 1) := by
  match m with
  | 0 => simp [law.one]
  | m + 1 =>
    have := law.le (.home m) (by simpa [Conf.home_set] using h.single _)
    simpa [Conf.home_val, Conf.home_rows] using this

theorem short_zero (law : Law F unit D a P) : short D 0 = 0 := by simp [short, law.zero]

theorem short_step (law : Law F unit D a P) (m : Nat) :
    short D (m + 1) = 2 * short D m + 2 * P (m + 1) := by
  have e : (2 : Int) ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := Int.pow_succ 2 (m + 1)
  unfold short
  rw [price law, e]
  omega

theorem short_nonneg (h : Rule F) (law : Law F unit D a P) : ∀ m, 0 ≤ short D m
  | 0 => by rw [short_zero law]; omega
  | m + 1 => by
      have := short_nonneg h law m
      have := peak_nonneg h law m
      rw [short_step law]; omega

theorem short_even (law : Law F unit D a P) (m : Nat) : short D m % 2 = 0 := by
  match m with
  | 0 => rw [short_zero law]; rfl
  | m + 1 => rw [short_step law]; omega

/-- The allowance in the lag lemma. -/
def slack (D : Nat → Int) (m : Nat) : Int := if short D m = 0 then 0 else 2 * short D m - 2

theorem slack_step (h : Rule F) (law : Law F unit D a P) (m : Nat) :
    0 ≤ slack D m ∧ slack D m ≤ slack D (m + 1) ∧ slack D m ≤ 2 * short D m ∧
      2 * slack D m ≤ slack D (m + 1) ∧
      (0 < short D (m + 1) → slack D (m + 1) = 4 * short D m + 4 * P (m + 1) - 2) ∧
      (short D (m + 1) = 0 → slack D (m + 1) = 0 ∧ slack D m = 0 ∧ P (m + 1) = 0) := by
  have s := short_step law m
  have n := short_nonneg h law m
  have n' := short_nonneg h law (m + 1)
  have e := short_even law m
  have p := peak_nonneg h law m
  unfold slack
  split <;> split <;> omega

theorem val_nonneg (h : Rule F) (law : Law F unit D a P) : ∀ T : Conf, 0 ≤ T.val a
  | .nil => Int.le_refl _
  | .one => by simp [Conf.val, worth_one law]
  | .skip x => val_nonneg h law x
  | .park x => by
      have := val_nonneg h law x
      have := gain_nonneg h law (x.rows + 1)
      simp only [Conf.val]
      have e : x.rows + 1 + 1 = x.rows + 2 := rfl
      rw [e] at this
      omega

theorem worth_pos (h : Rule F) (law : Law F unit D a P) (m : Nat) : 1 ≤ a (m + 1) := by
  match m with
  | 0 => rw [worth_one law]; exact Int.le_refl _
  | m + 1 =>
    have := gain_nonneg h law m
    rcases gain_pos h law (m + 1) with l | l
    · simp [unit] at l; omega
    · omega

theorem half (h : Rule F) (law : Law F unit D a P) {T : Conf} (f : F T.set) :
    2 * T.val a ≤ D T.rows := (law_grow h law T.rows).2.2 T (Nat.le_refl _) f

theorem short_mono (h : Rule F) (law : Law F unit D a P) (m : Nat) : ∀ i,
    short D m ≤ short D (m + i)
  | 0 => Int.le_refl _
  | i + 1 => by
      have := short_mono h law m i
      have s := short_step law (m + i)
      have := short_nonneg h law (m + i)
      have := peak_nonneg h law (m + i)
      show short D m ≤ short D (m + i + 1)
      omega

theorem short_below (h : Rule F) (law : Law F unit D a P) {k m : Nat} (e : short D k = 0)
    (le : m ≤ k) : short D m = 0 := by
  have := short_mono h law m (k - m)
  rw [show m + (k - m) = k by omega] at this
  have := short_nonneg h law m
  omega

/-! ### Two scripts with a common start -/

/-- From every start, some shortest scripts to `X_U` and `X_V` agree until at most `r` clicks of
the second remain. -/
def Fork (F : List Nat → Prop) (D a : Nat → Int) (U V : Conf) (r : Int) : Prop :=
  ∀ Q : Conf, U.rows = Q.rows + 1 → F Q.set → ∃ p u v : List Click,
    Down F D a Q U (p ++ u) ∧ Down F D a Q V (p ++ v) ∧ (v.length : Int) ≤ r

/-- The same for scripts to `Y_U` and `Y_V`. -/
def Rise (F : List Nat → Prop) (D a : Nat → Int) (U V : Conf) (r : Int) : Prop :=
  ∀ Q : Conf, Q.rows = U.rows + 1 → F Q.set → ∃ p u v : List Click,
    Up F D a Q U (p ++ u) ∧ Up F D a Q V (p ++ v) ∧ (v.length : Int) ≤ r

theorem Fork.le {U V : Conf} {r r' : Int} (h : Fork F D a U V r) (le : r ≤ r') :
    Fork F D a U V r' := fun Q e f => by
  obtain ⟨p, u, v, x, y, l⟩ := h Q e f
  exact ⟨p, u, v, x, y, by omega⟩

theorem fork_any (h : Rule F) (law : Law F unit D a P) {U V : Conf} (e : V.rows = U.rows)
    (fU : F U.set) (fV : F V.set) : Fork F D a U V (D U.rows - V.val a) := fun Q r f => by
  obtain ⟨u, x⟩ := down_exists h law r fU f
  obtain ⟨v, y⟩ := down_exists h law (e.trans r) fV f
  refine ⟨[], u, v, x, y, ?_⟩
  have := y.2
  have := val_nonneg h law Q
  rw [e] at *
  omega

theorem Fork.rise (h : Rule F) (law : Law F unit D a P) {U V : Conf} {r : Int}
    (K : Fork F D a U V r) (e : V.rows = U.rows) (pos : 0 ≤ r) (fU : F U.set) :
    Rise F D a U V r := by
  intro Q rQ fQ
  have small : U.rows = 0 → ∃ p u v : List Click,
      Up F D a Q U (p ++ u) ∧ Up F D a Q V (p ++ v) ∧ (v.length : Int) ≤ r := by
    intro z
    obtain rfl := rows_zero z
    obtain rfl := rows_zero (e.trans z)
    obtain ⟨w, W⟩ := up_exists h law rQ fQ fU
    exact ⟨w, [], [], by simpa using W, by simpa using W, by simpa using pos⟩
  cases Q with
  | nil => simp [Conf.rows] at rQ
  | one => exact small (by simp [Conf.rows] at rQ; omega)
  | skip Q =>
    match k : U.rows with
    | 0 => exact small k
    | j + 1 =>
      have rQ : Q.rows = j + 1 := by simp [Conf.rows, k] at rQ; exact rQ
      obtain ⟨T, rT, fT, vT⟩ := law.eq j
      obtain ⟨w, W⟩ := up_exists h law (A := Q) (B := T) (by omega) fQ (h.tail fT)
      obtain ⟨p, u, v, x, y, l⟩ := K T (by omega) (h.tail fT)
      refine ⟨w ++ (j + 2, true) :: (j + 2, true) :: p, u, v, ?_, ?_, l⟩
      · simpa using Up.cross law rT fT vT W x
      · simpa using Up.cross law rT fT vT W y
  | park Q =>
    obtain ⟨p, u, v, x, y, l⟩ := K Q (by simp [Conf.rows] at rQ; omega) (h.tail fQ)
    refine ⟨(Q.rows + 2, true) :: p, u, v, ?_, ?_, l⟩
    · simpa using Up.free law fQ x
    · simpa using Up.free law fQ y

theorem Fork.skip (h : Rule F) (law : Law F unit D a P) {U V : Conf} {r : Int} {j : Nat}
    (K : Fork F D a U V r) (rU : U.rows = j + 1) : Fork F D a (.skip U) (.skip V) r := by
  intro Q rQ fQ
  have rQ : Q.rows = j + 1 := by simp [Conf.rows] at rQ; omega
  obtain ⟨T, rT, fT, vT⟩ := law.eq j
  obtain ⟨w, W⟩ := up_exists h law (A := Q) (B := T) (by omega) fQ (h.tail fT)
  obtain ⟨p, u, v, x, y, l⟩ := K T (by omega) (h.tail fT)
  refine ⟨w ++ (j + 2, false) :: (j + 2, false) :: p, u, v, ?_, ?_, l⟩
  · simpa using Down.cross law rT fT vT W x
  · simpa using Down.cross law rT fT vT W y

theorem Rise.park (law : Law F unit D a P) {U V : Conf} {r : Int} (K : Rise F D a U V r)
    (fU : F ((U.rows + 2) :: U.set)) (fV : F ((V.rows + 2) :: V.set)) :
    Fork F D a (.park U) (.park V) (r + 1) := by
  intro Q rQ fQ
  obtain ⟨p, u, v, x, y, l⟩ := K Q (by simp [Conf.rows] at rQ; omega) fQ
  refine ⟨p, u ++ [(U.rows + 2, false)], v ++ [(V.rows + 2, false)], ?_, ?_, by simp; omega⟩
  · simpa using Down.free law fU x
  · simpa using Down.free law fV y

/-- The last row is parked only in the second set. -/
theorem Rise.enter (h : Rule F) (law : Law F unit D a P) {x y T : Conf} {r : Int}
    (K : Rise F D a T y r) (rT : T.rows = y.rows) (rx : x.rows = y.rows + 1)
    (fT : F ((y.rows + 2) :: T.set)) (vT : T.val a = P (y.rows + 2)) (fx : F x.set)
    (fy : F ((y.rows + 2) :: y.set)) : Fork F D a (.skip x) (.park y) (r + 1) := by
  intro Q rQ fQ
  have rQ : Q.rows = y.rows + 1 := by simp [Conf.rows] at rQ; omega
  obtain ⟨p, u, v, A, B, l⟩ := K Q (by omega) fQ
  obtain ⟨w, W⟩ := down_exists h law (A := x) (B := T) (by omega) fx (h.tail fT)
  refine ⟨p, u ++ (y.rows + 2, false) :: (y.rows + 2, false) :: w, v ++ [(y.rows + 2, false)],
    ?_, ?_, by simp; omega⟩
  · simpa using Down.cross law rT fT vT A W
  · simpa using Down.free law fy B

theorem enter_best (h : Rule F) (law : Law F unit D a P) {x y : Conf} (rx : x.rows = y.rows + 1)
    (fx : F x.set) (fy : F ((y.rows + 2) :: y.set)) (best : y.val a = P (y.rows + 2)) :
    Fork F D a (.skip x) (.park y) 0 := by
  intro Q rQ fQ
  have rQ : Q.rows = y.rows + 1 := by simp [Conf.rows] at rQ; omega
  obtain ⟨w, W⟩ := up_exists h law (A := Q) (B := y) rQ fQ (h.tail fy)
  obtain ⟨w', W'⟩ := down_exists h law (A := x) (B := y) rx fx (h.tail fy)
  refine ⟨w ++ [(y.rows + 2, false)], (y.rows + 2, false) :: w', [], ?_, ?_, by simp⟩
  · simpa using Down.cross law rfl fy best W W'
  · simpa using Down.free law fy W

/-- The last row is parked only in the first set. -/
theorem Rise.pass (h : Rule F) (law : Law F unit D a P) {x y T : Conf} {r : Int}
    (K : Rise F D a x T r) (rT : T.rows = x.rows) (ry : y.rows = x.rows + 1)
    (fT : F ((x.rows + 2) :: T.set)) (vT : T.val a = P (x.rows + 2)) (fy : F y.set)
    (fx : F ((x.rows + 2) :: x.set)) :
    Fork F D a (.park x) (.skip y) (r + 2 + D (x.rows + 1) - y.val a - P (x.rows + 2)) := by
  intro Q rQ fQ
  have rQ : Q.rows = x.rows + 1 := by simp [Conf.rows] at rQ; omega
  obtain ⟨p, u, v, A, B, l⟩ := K Q (by omega) fQ
  obtain ⟨w, W⟩ := down_exists h law (A := y) (B := T) (by omega) fy (h.tail fT)
  refine ⟨p, u ++ [(x.rows + 2, false)], v ++ (x.rows + 2, false) :: (x.rows + 2, false) :: w,
    ?_, ?_, ?_⟩
  · simpa using Down.free law fx A
  · simpa using Down.cross law rT fT vT B W
  · have l := W.2
    rw [ry] at l
    simp only [List.length_append, List.length_cons]
    omega

theorem pass_best (h : Rule F) (law : Law F unit D a P) {x y : Conf} (ry : y.rows = x.rows + 1)
    (fy : F y.set) (fx : F ((x.rows + 2) :: x.set)) (best : x.val a = P (x.rows + 2)) :
    Fork F D a (.park x) (.skip y) (1 + D (x.rows + 1) - y.val a - P (x.rows + 2)) := by
  intro Q rQ fQ
  have rQ : Q.rows = x.rows + 1 := by simp [Conf.rows] at rQ; omega
  obtain ⟨w, W⟩ := up_exists h law (A := Q) (B := x) rQ fQ (h.tail fx)
  obtain ⟨w', W'⟩ := down_exists h law (A := y) (B := x) ry fy (h.tail fx)
  refine ⟨w ++ [(x.rows + 2, false)], [], (x.rows + 2, false) :: w', ?_, ?_, ?_⟩
  · simpa using Down.free law fx W
  · simpa using Down.cross law rfl fx best W W'
  · have l := W'.2
    rw [ry] at l
    simp only [List.length_cons]
    omega

/-- The lag lemma. The dearer of two parked sets is reached soon after the scripts part. -/
theorem lag (h : Rule F) (law : Law F unit D a P) : ∀ (s : Nat) (U V : Conf), U.rows = s →
    V.rows = s → F U.set → F V.set → U.val a < V.val a →
    Fork F D a U V (V.val a - 1 + slack D s) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
  intro U V rU rV fU fV lt
  have one := worth_one law
  have sl0 : 0 ≤ slack D s := (slack_step h law s).1
  cases U with
  | nil =>
    obtain rfl := rows_zero (rV.trans rU.symm)
    exact absurd lt (by simp)
  | one =>
    rcases rows_one (rV.trans rU.symm) with rfl | rfl
    · exact absurd lt (by simp)
    · simp [Conf.val, one] at lt
  | skip x =>
    cases V with
    | nil => simp [Conf.rows] at rU rV; omega
    | one =>
      have : x.rows = 0 := by simp [Conf.rows] at rU rV; omega
      obtain rfl := rows_zero this
      intro Q rQ fQ
      obtain rfl : Q = .nil := rows_zero (by simp [Conf.rows] at rQ; omega)
      have d1 : D 1 = 2 := by
        have := price law 0
        simp [law.zero, law.one] at this
        exact this
      have okL : Ok F [L] := (Conf.ok_board .nil fQ).left
      have okC : Ok F [C] := Conf.ok_board .one fV
      have okR : Ok F [R] := (Conf.ok_board .nil fQ).right
      refine ⟨[(1, false)], [(1, false)], [], ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact .cons okR (.here (y := C) [] rfl) (.one okC (.here [] rfl) okL)
      · simp [Conf.rows, Conf.val, d1]
      · exact .one okR (.here [] rfl) okC
      · simp [Conf.rows, Conf.val, d1, one]
      · simp [Conf.val, one]; omega
    | skip y =>
      match k : x.rows with
      | 0 =>
        obtain rfl := rows_zero k
        obtain rfl : y = .nil := rows_zero (by simp [Conf.rows] at rU rV; omega)
        exact absurd lt (by simp)
      | j + 1 =>
        have es : s = j + 1 + 1 := by simp [Conf.rows, k] at rU; omega
        subst es
        have K := ih (j + 1) (by omega) x y k (by simp [Conf.rows] at rV; omega) fU fV
          (by simpa [Conf.val] using lt)
        have mono := (slack_step h law (j + 1)).2.1
        exact (K.skip h law k).le (by simp only [Conf.val]; omega)
    | park y =>
      have rx : x.rows = y.rows + 1 := by simp [Conf.rows] at rU rV; omega
      have es : s = y.rows + 1 + 1 := by simp [Conf.rows] at rV; omega
      subst es
      have g : a (y.rows + 2) = D (y.rows + 2) - D (y.rows + 1) - 1 := worth law (y.rows + 1)
      have q : D (y.rows + 2) = 2 * (1 + D (y.rows + 1) - P (y.rows + 2)) := price law (y.rows + 1)
      have le : y.val a ≤ P (y.rows + 2) := law.le y fV
      have vy := val_nonneg h law y
      have pos : 1 ≤ a (y.rows + 2) := worth_pos h law (y.rows + 1)
      by_cases best : y.val a = P (y.rows + 2)
      · exact (enter_best h law rx fU fV best).le (by simp only [Conf.val]; omega)
      · obtain ⟨T, rT, fT, vT⟩ := law.eq y.rows
        have K := (fork_any h law (U := T) (V := y) rT.symm (h.tail fT) (h.tail fV)).rise h law
          rT.symm (by have := half h law (h.tail fV); rw [rT]; omega) (h.tail fT)
        refine (K.enter h law rT rx fT vT fU fV).le ?_
        have sp := (slack_step h law (y.rows + 1)).2.2.2.2
        have st := short_step law (y.rows + 1)
        have sn := short_nonneg h law (y.rows + 1)
        have e : P (y.rows + 1 + 1) = P (y.rows + 2) := rfl
        have ge : D y.rows + 2 ≤ D (y.rows + 1) := by
          have := worth law y.rows
          have := worth_pos h law y.rows
          omega
        have := sp.1 (by omega)
        simp only [Conf.val]
        rw [rT]
        omega
  | park x =>
    cases V with
    | nil => simp [Conf.rows] at rU rV; omega
    | one => simp [Conf.rows] at rU rV; omega
    | park y =>
      have rx : y.rows = x.rows := by simp [Conf.rows] at rU rV; omega
      have es : s = x.rows + 1 + 1 := by simp [Conf.rows] at rU; omega
      subst es
      have K := ih x.rows (by omega) x y rfl rx (h.tail fU) (h.tail fV)
        (by simp only [Conf.val, rx] at lt; omega)
      have vx := val_nonneg h law x
      have lt' : x.val a < y.val a := by simp only [Conf.val, rx] at lt; omega
      have s1 := slack_step h law x.rows
      have s2 := slack_step h law (x.rows + 1)
      have K' := (K.rise h law rx (by omega) (h.tail fU)).park law fU fV
      refine K'.le ?_
      have : 1 ≤ a (y.rows + 2) := worth_pos h law (y.rows + 1)
      simp only [Conf.val]
      omega
    | skip y =>
      have ry : y.rows = x.rows + 1 := by simp [Conf.rows] at rU rV; omega
      have es : s = x.rows + 1 + 1 := by simp [Conf.rows] at rU; omega
      subst es
      have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
      have q : D (x.rows + 2) = 2 * (1 + D (x.rows + 1) - P (x.rows + 2)) := price law (x.rows + 1)
      have le : x.val a ≤ P (x.rows + 2) := law.le x fU
      have vx := val_nonneg h law x
      have s1 := slack_step h law x.rows
      have s2 := slack_step h law (x.rows + 1)
      have n1 := short_nonneg h law (x.rows + 1)
      have n3 := short_nonneg h law (x.rows + 1 + 1)
      have st := short_step law x.rows
      have dn := (law_grow h law (x.rows + 1)).2.1
      have e : (P (x.rows + 1 + 1)) = P (x.rows + 2) := rfl
      have lt : a (x.rows + 2) + x.val a < y.val a := by simpa [Conf.val] using lt
      by_cases best : x.val a = P (x.rows + 2)
      · exact (pass_best h law ry fV fU best).le (by simp only [Conf.val]; omega)
      · obtain ⟨T, rT, fT, vT⟩ := law.eq x.rows
        have K := (ih x.rows (by omega) x T rfl rT (h.tail fU) (h.tail fT) (by omega)).rise h law
          rT (by omega) (h.tail fU)
        exact (K.pass h law rT ry fT vT fV fU).le (by simp only [Conf.val]; omega)

/-- Where nothing has been saved, two scripts to different values need not differ at all before
the second one ends. -/
theorem lag_flat (h : Rule F) (law : Law F unit D a P) : ∀ (s : Nat) (U V : Conf), U.rows = s →
    V.rows = s → short D s = 0 → F U.set → F V.set → U.val a < V.val a → Fork F D a U V 0 := by
  intro s
  induction s with
  | zero =>
    intro U V rU rV _ _ _ lt
    obtain rfl := rows_zero rU
    obtain rfl := rows_zero rV
    exact absurd lt (by simp)
  | succ s ih =>
  intro U V rU rV e fU fV lt
  have one := worth_one law
  cases U with
  | nil => simp [Conf.rows] at rU
  | one =>
    rcases rows_one (rV.trans rU.symm) with rfl | rfl
    · exact absurd lt (by simp)
    · simp [Conf.val, one] at lt
  | skip x =>
    have rx : x.rows = s := by simpa [Conf.rows] using rU
    cases V with
    | nil => simp [Conf.rows] at rV
    | one =>
      have s0 : s = 0 := by simpa [Conf.rows] using rV.symm
      subst s0
      obtain rfl := rows_zero rx
      have := lag h law 1 _ _ rU rV fU fV lt
      refine this.le ?_
      have z : slack D 1 = 0 := by unfold slack; simp [e]
      rw [show (Conf.one).val a = a 1 from rfl, one, z]
      omega
    | skip y =>
      have ry : y.rows = s := by simpa [Conf.rows] using rV
      match s with
      | 0 =>
        obtain rfl := rows_zero rx
        obtain rfl := rows_zero ry
        exact absurd lt (by simp)
      | j + 1 =>
        exact (ih x y rx ry (short_below h law e (by omega)) fU fV lt).skip h law rx
    | park y =>
      have ry : s = y.rows + 1 := by simp [Conf.rows] at rV; omega
      subst ry
      have le : y.val a ≤ P (y.rows + 2) := law.le y fV
      have z := short_step law (y.rows + 1)
      have n := short_nonneg h law (y.rows + 1)
      have n' := peak_nonneg h law (y.rows + 1)
      have vy := val_nonneg h law y
      have e' : P (y.rows + 1 + 1) = P (y.rows + 2) := rfl
      exact enter_best h law rx fU fV (by omega)
  | park x =>
    have rx : s = x.rows + 1 := by simp [Conf.rows] at rU; omega
    subst rx
    have z := short_step law (x.rows + 1)
    have n := short_nonneg h law (x.rows + 1)
    have n' := peak_nonneg h law (x.rows + 1)
    have vx := val_nonneg h law x
    have e' : P (x.rows + 1 + 1) = P (x.rows + 2) := rfl
    cases V with
    | nil => simp [Conf.rows] at rV
    | one => simp [Conf.rows] at rV
    | park y =>
      have ry : y.rows = x.rows := by simp [Conf.rows] at rV; omega
      have le : y.val a ≤ P (y.rows + 2) := law.le y fV
      have lt : a (x.rows + 2) + x.val a < a (y.rows + 2) + y.val a := lt
      rw [ry] at lt le
      omega
    | skip y =>
      have ry : y.rows = x.rows + 1 := by simpa [Conf.rows] using rV
      have b := half h law (T := y) fV
      rw [ry] at b
      have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
      have q : D (x.rows + 2) = 2 * (1 + D (x.rows + 1) - P (x.rows + 2)) :=
        price law (x.rows + 1)
      have lt : a (x.rows + 2) + x.val a < y.val a := lt
      have vy := val_nonneg h law y
      omega

/-! ### Ties -/

theorem two_pow_pos (m : Nat) : (1 : Int) ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Int.pow_succ]; omega

theorem worth_odd (law : Law F unit D a P) (m : Nat) : a (m + 1) % 2 = 1 := by
  have := worth law m
  have := price law m
  match m with
  | 0 => rw [worth_one law]; rfl
  | m + 1 => have := price law m; omega

theorem worth_up (h : Rule F) (law : Law F unit D a P) (m : Nat) :
    a (m + 1) + 2 ≤ a (m + 2) := by
  show a (m + 1) + 2 ≤ a (m + 1 + 1)
  rcases gain_pos h law (m + 1) with l | l
  · simp [unit] at l; omega
  · omega

theorem slack_room (D : Nat → Int) (m : Nat) :
    (short D m = 0 ∧ slack D m = 0) ∨ slack D m + 2 = 2 * short D m := by
  unfold slack
  split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr (by omega)

/-- The case in which the script to the cheaper set uses the whole bound below. -/
def Tight (D a P : Nat → Int) (j : Nat) (U W : Conf) : Prop :=
  U.val a = 1 ∧ short D j = 0 ∧ P (j + 1) ≤ 1 ∧ ∃ W', W = .park W' ∧ W'.val a = 0

/-- The script to the cheaper of two parked sets, where the other set may be a best one. -/
theorem small_sharp (h : Rule F) (law : Law F unit D a P) {j : Nat} {U W : Conf}
    (rU : U.rows = j + 1) (rW : W.rows = j + 1) (fU : F U.set) (fW : F W.set)
    (lt : U.val a < W.val a) (full : U.val a = 0 → 0 < short D j) :
    Fork F D a W U (2 ^ (j + 1) - 3) ∨
      (Tight D a P j U W ∧ Fork F D a W U (2 ^ (j + 1) - 2)) := by
  have one := worth_one law
  have n := short_nonneg h law j
  have ev := short_even law j
  have p := two_pow_pos j
  have p1 : (2 : Int) ^ (j + 1) = 2 ^ j * 2 := Int.pow_succ 2 j
  cases U with
  | nil => simp [Conf.rows] at rU
  | one =>
    rcases rows_one (rW.trans rU.symm) with rfl | rfl <;> simp [Conf.val, one] at lt
  | park U =>
    left
    have rj : j = U.rows + 1 := by simp [Conf.rows] at rU; omega
    subst rj
    have n' := short_nonneg h law U.rows
    have vU := val_nonneg h law U
    have hU := half h law (h.tail fU)
    unfold short at n'
    cases W with
    | nil => simp [Conf.rows] at rW
    | one => simp [Conf.rows] at rW
    | park W =>
      have r : W.rows = U.rows := by simp [Conf.rows] at rW; omega
      have K := (fork_any h law (U := W) (V := U) r.symm (h.tail fW) (h.tail fU)).rise h law
        r.symm (by rw [r]; omega) (h.tail fW)
      exact (K.park law fW fU).le (by rw [r]; omega)
    | skip W =>
      have r : W.rows = U.rows + 1 := by simp [Conf.rows] at rW; omega
      obtain ⟨T, rT, fT, vT⟩ := law.eq U.rows
      have K := (fork_any h law (U := T) (V := U) rT.symm (h.tail fT) (h.tail fU)).rise h law
        rT.symm (by rw [rT]; omega) (h.tail fT)
      exact (K.enter h law rT r fT vT fW fU).le (by rw [rT]; omega)
  | skip U =>
    have rj : U.rows = j := by simpa [Conf.rows] using rU
    have vU := val_nonneg h law U
    have full : U.val a = 0 → 0 < short D j := full
    cases W with
    | nil => simp [Conf.rows] at rW
    | one =>
      have j0 : j = 0 := by simpa [Conf.rows] using rW.symm
      subst j0
      obtain rfl := rows_zero rj
      have := full rfl
      rw [short_zero law] at this
      omega
    | skip W =>
      left
      have r : W.rows = j := by simpa [Conf.rows] using rW
      match j with
      | 0 =>
        obtain rfl := rows_zero rj
        obtain rfl := rows_zero r
        exact absurd lt (by simp)
      | i + 1 =>
        have K := fork_any h law (U := W) (V := U) (by omega) fW fU
        have sd : short D (i + 1) = 2 ^ (i + 1 + 1) - 2 - D (i + 1) := rfl
        exact (K.skip h law r).le (by rw [r]; omega)
    | park W =>
      have r : j = W.rows + 1 := by simp [Conf.rows] at rW; omega
      subst r
      have vW := val_nonneg h law W
      have le : W.val a ≤ P (W.rows + 2) := law.le W fW
      have room := slack_room D W.rows
      have st := short_step law W.rows
      have pn := peak_nonneg h law W.rows
      have sd : short D (W.rows + 1) = 2 ^ (W.rows + 1 + 1) - 2 - D (W.rows + 1) := rfl
      have sl := (slack_step h law W.rows).1
      have all : Fork F D a (.park W) (.skip U) (2 ^ (W.rows + 1 + 1) - 2) ∧
          (¬ (U.val a = 1 ∧ short D (W.rows + 1) = 0 ∧ P (W.rows + 2) ≤ 1 ∧ W.val a = 0) →
            Fork F D a (.park W) (.skip U) (2 ^ (W.rows + 1 + 1) - 3)) := by
        by_cases best : W.val a = P (W.rows + 2)
        · have K := pass_best h law rj fU fW best
          exact ⟨K.le (by omega), fun no => K.le (by omega)⟩
        · obtain ⟨T, rT, fT, vT⟩ := law.eq W.rows
          by_cases z : short D W.rows = 0
          · have K := (lag_flat h law W.rows W T rfl rT z (h.tail fW) (h.tail fT)
              (by omega)).rise h law rT (by omega) (h.tail fW)
            have K := K.pass h law rT rj fT vT fU fW
            exact ⟨K.le (by omega), fun no => K.le (by omega)⟩
          · have K := (lag h law W.rows W T rfl rT (h.tail fW) (h.tail fT) (by omega)).rise h law
              rT (by omega) (h.tail fW)
            have K := K.pass h law rT rj fT vT fU fW
            exact ⟨K.le (by omega), fun no => K.le (by omega)⟩
      by_cases tight : U.val a = 1 ∧ short D (W.rows + 1) = 0 ∧ P (W.rows + 2) ≤ 1 ∧ W.val a = 0
      · exact .inr ⟨⟨tight.1, tight.2.1, tight.2.2.1, W, rfl, tight.2.2.2⟩, all.1⟩
      · exact .inl (all.2 tight)

theorem small (h : Rule F) (law : Law F unit D a P) {j : Nat} {U W : Conf} (rU : U.rows = j + 1)
    (rW : W.rows = j + 1) (fU : F U.set) (fW : F W.set) (lt : U.val a < W.val a)
    (full : U.val a = 0 → 0 < short D j) : Fork F D a W U (2 ^ (j + 1) - 2) := by
  rcases small_sharp h law rU rW fU fW lt full with K | ⟨_, K⟩
  · exact K.le (by omega)
  · exact K

/-- If nothing has been saved then no two rows may be centered together. -/
theorem flat (h : Rule F) (law : Law F unit D a P) : ∀ S : Conf, short D S.rows = 0 → F S.set →
    S.val a = 0 ∨ S.val a % 2 = 1
  | .nil, _, _ => .inl rfl
  | .one, _, _ => .inr (by simp [Conf.val, worth_one law])
  | .skip x, e, f => flat h law x (by
      have s := short_step law x.rows
      have := short_nonneg h law x.rows
      have := peak_nonneg h law x.rows
      have e : short D (x.rows + 1) = 0 := e
      omega) f
  | .park x, e, f => by
      have s := short_step law (x.rows + 1)
      have := short_nonneg h law (x.rows + 1)
      have := peak_nonneg h law (x.rows + 1)
      have e : short D (x.rows + 1 + 1) = 0 := e
      have le : x.val a ≤ P (x.rows + 1 + 1) := law.le x f
      have := val_nonneg h law x
      have o : a (x.rows + 2) % 2 = 1 := worth_odd law (x.rows + 1)
      right
      simp only [Conf.val]
      have z : x.val a = 0 := by omega
      rw [z, Int.add_zero]
      exact o

/-- A set of value exactly `a (j + 3)` in the rows above needs two rows that share the center. -/
theorem crowded (h : Rule F) (law : Law F unit D a P) {j : Nat} {X : Conf} (rX : X.rows = j + 2)
    (f : F X.set) (e : X.val a = a (j + 3)) : 0 < short D j := by
  have n := short_nonneg h law j
  by_cases z : short D j = 0
  case neg => omega
  exfalso
  have u1 := worth_up h law j
  have u2 : a (j + 2) + 2 ≤ a (j + 3) := worth_up h law (j + 1)
  have o1 := worth_odd law j
  have o2 : a (j + 2) % 2 = 1 := worth_odd law (j + 1)
  have o3 : a (j + 3) % 2 = 1 := worth_odd law (j + 2)
  cases X with
  | nil => simp [Conf.rows] at rX
  | one => simp [Conf.rows] at rX
  | park S =>
    have r : S.rows = j := by simpa [Conf.rows] using rX
    have e : a (j + 2) + S.val a = a (j + 3) := by simpa [Conf.val, r] using e
    rcases flat h law S (by rw [r]; exact z) (h.tail f) with s | s <;> omega
  | skip Y =>
    have r : Y.rows = j + 1 := by simpa [Conf.rows] using rX
    have e : Y.val a = a (j + 3) := e
    cases Y with
    | nil => simp [Conf.rows] at r
    | one =>
      have j0 : j = 0 := by simpa [Conf.rows] using r.symm
      subst j0
      have e : a 1 = a 3 := e
      have u1 : a 1 + 2 ≤ a 2 := u1
      have u2 : a 2 + 2 ≤ a 3 := u2
      omega
    | skip Z =>
      have r : Z.rows = j := by simpa [Conf.rows] using r
      have e : Z.val a = a (j + 3) := e
      have b := half h law (T := Z) f
      rw [r] at b
      match j with
      | 0 =>
        have := law.zero
        have : 1 ≤ a (0 + 3) := worth_pos h law 2
        omega
      | i + 1 =>
        have s := short_step law i
        have := short_nonneg h law i
        have := peak_nonneg h law i
        have u0 : a (i + 1) + 2 ≤ a (i + 2) := worth_up h law i
        have e1 := worth law i
        have e2 := price law i
        have u1 : a (i + 2) + 2 ≤ a (i + 3) := u1
        have u2 : a (i + 3) + 2 ≤ a (i + 4) := u2
        have e : Z.val a = a (i + 4) := e
        omega
    | park Z =>
      have r : j = Z.rows + 1 := by simp [Conf.rows] at r; omega
      subst r
      have s := short_step law Z.rows
      have := short_nonneg h law Z.rows
      have := peak_nonneg h law Z.rows
      have e : a (Z.rows + 2) + Z.val a = a (Z.rows + 1 + 3) := e
      have u1 : a (Z.rows + 2) + 2 ≤ a (Z.rows + 1 + 2) := u1
      have o1 : a (Z.rows + 2) % 2 = 1 := o1
      rcases flat h law Z (by omega) (h.tail f) with s | s <;> omega

theorem Fork.swap {U V : Conf} {r : Int} (K : Fork F D a U V r) (e : V.rows = U.rows)
    (v : U.val a = V.val a) : Fork F D a V U r := fun Q rQ fQ => by
  obtain ⟨p, u, w, A, B, l⟩ := K Q (by omega) fQ
  refine ⟨p, w, u, B, A, ?_⟩
  have l1 := A.2
  have l2 := B.2
  simp only [List.length_append] at l1 l2
  rw [e] at l2
  omega

/-- The main case of a tie. The last row is parked in just one of two sets of equal value. -/
theorem tie_once (h : Rule F) (law : Law F unit D a P) {x y : Conf} (ry : y.rows = x.rows + 1)
    (fx : F ((x.rows + 2) :: x.set)) (fy : F y.set) (e : a (x.rows + 2) + x.val a = y.val a) :
    Fork F D a (.skip y) (.park x) (2 ^ x.rows - 1) := by
  have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
  have q : D (x.rows + 2) = 2 * (1 + D (x.rows + 1) - P (x.rows + 2)) := price law (x.rows + 1)
  have le : x.val a ≤ P (x.rows + 2) := law.le x fx
  have b := half h law fy
  rw [ry] at b
  have pos : 1 ≤ a (x.rows + 2) := worth_pos h law (x.rows + 1)
  have less : x.val a < P (x.rows + 2) := by omega
  obtain ⟨T, rT, fT, vT⟩ := law.eq x.rows
  match k : x.rows with
  | 0 =>
    exfalso
    obtain rfl := rows_zero k
    obtain rfl := rows_zero (rT.trans k)
    omega
  | j + 1 =>
    have S := small h law (U := x) (W := T) k (by omega) (h.tail fx) (h.tail fT) (by omega)
      (fun z => crowded h law (X := y) (by omega) fy (by
        have e' : a (x.rows + 2) = a (j + 3) := by rw [k]
        omega))
    have p := two_pow_pos j
    have K := S.rise h law (by omega) (by omega) (h.tail fT)
    exact (K.enter h law rT ry fT vT fy fx).le (by omega)

/-- **The tie lemma.** Scripts to two different parked sets of equal value can be chosen to agree
except for the last quarter of `2 ^ s` clicks. -/
theorem tie (h : Rule F) (law : Law F unit D a P) : ∀ (s : Nat) (T T' : Conf), T.rows = s →
    T'.rows = s → F T.set → F T'.set → T.val a = T'.val a → T ≠ T' →
    ∃ R : Int, 0 ≤ R ∧ 4 * (R + 1) ≤ 2 ^ s ∧ Fork F D a T T' R := by
  intro s
  have one := worth_one law
  induction s using Nat.strongRecOn with
  | ind s ih =>
  intro T T' rT rT' fT fT' v ne
  cases T with
  | nil =>
    obtain rfl := rows_zero (rT'.trans rT.symm)
    exact absurd rfl ne
  | one =>
    rcases rows_one (rT'.trans rT.symm) with rfl | rfl
    · exact absurd rfl ne
    · simp [Conf.val, one] at v
  | skip x =>
    cases T' with
    | nil => simp [Conf.rows] at rT rT'; omega
    | one =>
      have : x.rows = 0 := by simp [Conf.rows] at rT rT'; omega
      obtain rfl := rows_zero this
      simp [Conf.val, one] at v
    | skip y =>
      match k : x.rows with
      | 0 =>
        obtain rfl := rows_zero k
        obtain rfl : y = .nil := rows_zero (by simp [Conf.rows] at rT rT'; omega)
        exact absurd rfl ne
      | j + 1 =>
        have es : s = j + 1 + 1 := by simp [Conf.rows, k] at rT; omega
        subst es
        obtain ⟨R, pos, l, K⟩ := ih (j + 1) (by omega) x y k (by simp [Conf.rows] at rT'; omega)
          fT fT' v (fun e => ne (by rw [e]))
        exact ⟨R, pos, by omega, K.skip h law k⟩
    | park y =>
      have es : s = y.rows + 1 + 1 := by simp [Conf.rows] at rT'; omega
      subst es
      have K := tie_once h law (x := y) (y := x) (by simp [Conf.rows] at rT; omega) fT' fT v.symm
      have p := two_pow_pos y.rows
      exact ⟨_, by omega, by omega, K⟩
  | park x =>
    cases T' with
    | nil => simp [Conf.rows] at rT rT'; omega
    | one => simp [Conf.rows] at rT rT'; omega
    | skip y =>
      have es : s = x.rows + 1 + 1 := by simp [Conf.rows] at rT; omega
      subst es
      have ry : y.rows = x.rows + 1 := by simp [Conf.rows] at rT'; omega
      have K := (tie_once h law ry fT fT' v).swap (by simp [Conf.rows]; omega) v.symm
      have p := two_pow_pos x.rows
      exact ⟨_, by omega, by omega, K⟩
    | park y =>
      have es : s = x.rows + 1 + 1 := by simp [Conf.rows] at rT; omega
      subst es
      have ry : y.rows = x.rows := by simp [Conf.rows] at rT'; omega
      obtain ⟨R, pos, l, K⟩ := ih x.rows (by omega) x y rfl ry (h.tail fT) (h.tail fT')
        (by simp only [Conf.val, ry] at v; omega) (fun e => ne (by rw [e]))
      exact ⟨R + 1, by omega, by omega, (K.rise h law ry pos (h.tail fT)).park law fT fT'⟩

/-! ### Every rule is connected by short edits -/

/-- The edit width that always suffices on `m` rows. -/
def room (m : Nat) : Nat := max 2 (2 ^ (m - 3))

theorem cast_pow (m : Nat) : ((2 ^ m : Nat) : Int) = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, ih]; rfl

theorem room_mono (m : Nat) : room m ≤ room (m + 1) := by
  have : 2 ^ (m - 3) ≤ 2 ^ (m + 1 - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold room
  omega

/-- A wait, a release and a continuation make a shortest script. -/
theorem Up.hold (law : Law F unit D a P) {x T B : Conf} {w v : List Click} (rT : T.rows = x.rows)
    (W : Run (fun r => Ok F (C :: r)) (R :: x.board) w (R :: T.board))
    (l : (w.length : Int) = T.val a - x.val a) (V : Down F D a T B v) :
    Up F D a (.park x) B (w ++ (x.rows + 2, true) :: v) := by
  have rB := V.rows
  have g : a (x.rows + 2) = D (x.rows + 2) - D (x.rows + 1) - 1 := worth law (x.rows + 1)
  have n : (R :: T.board).length + 1 = x.rows + 2 := by simp [rT]
  have m : Step (C :: R :: T.board) (R :: R :: T.board) (x.rows + 2, true) := n ▸ .here _ rfl
  have W' : Run (Ok F) (C :: R :: x.board) w (C :: R :: T.board) := W.lift fun _ o => o
  refine ⟨W'.append (.cons W'.last m V.1.right), ?_⟩
  have l' := V.2
  rw [rB, rT] at l'
  simp only [Conf.rows, Conf.val, List.length_append, List.length_cons]
  omega

theorem skips_rows (d : Nat) (x : Conf) : (skips d x).rows = x.rows + d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [skips, Conf.rows, ih]; omega

theorem skips_val (d : Nat) (x : Conf) : (skips d x).val a = x.val a := by
  induction d with
  | zero => rfl
  | succ _ ih => exact ih

theorem skips_set (d : Nat) (x : Conf) : (skips d x).set = x.set := by
  induction d with
  | zero => rfl
  | succ _ ih => exact ih

theorem Run.skips {s t : Conf} {w : List Click} (h : Run (Ok F) s.board w t.board) :
    ∀ d, Run (Ok F) (skips d s).board w (skips d t).board
  | 0 => h
  | d + 1 => (Run.skips h d).left

/-- Some shortest script first releases the lowest parked row. -/
theorem up_release (h : Rule F) (law : Law F unit D a P) (z : Conf) : ∀ (d : Nat) (S : Conf),
    S.rows + 1 = (skips d (.park z)).rows → F S.set → F (skips d (.park z)).set →
    ∃ v, Up F D a (skips d (.park z)) S ((z.rows + 2, true) :: v) := by
  intro d
  induction d with
  | zero =>
    intro S r f g
    obtain ⟨v, V⟩ := down_exists h law (A := S) (B := z) (by simp [skips, Conf.rows] at r; omega) f
      (h.tail g)
    exact ⟨v, Up.free law g V⟩
  | succ d ih =>
    intro S r f g
    have rx := skips_rows d (.park z)
    obtain ⟨j, e⟩ : ∃ j, (skips d (.park z)).rows = j + 1 := ⟨z.rows + d + 1, by
      rw [rx]; simp [Conf.rows]; omega⟩
    obtain ⟨T, rT, fT, vT⟩ := law.eq j
    obtain ⟨v, V⟩ := ih T (by omega) (h.tail fT) g
    obtain ⟨w, W⟩ := down_exists h law (A := S) (B := T)
      (by simp [skips, Conf.rows] at r; omega) f (h.tail fT)
    exact ⟨_, Up.cross law rT fT vT V W⟩

theorem down_release (h : Rule F) (law : Law F unit D a P) (z : Conf) (d : Nat) (B : Conf)
    (r : B.rows = (skips d (.park z)).rows + 1) (f : F B.set) (g : F (skips d (.park z)).set) :
    ∃ v, Down F D a (skips d (.park z)) B ((z.rows + 2, true) :: v) := by
  have rx := skips_rows d (.park z)
  simp only [Conf.rows] at rx
  cases B with
  | nil => simp [Conf.rows] at r
  | one => simp [Conf.rows] at r; omega
  | skip B =>
    obtain ⟨j, _⟩ : ∃ j, (skips d (.park z)).rows = j + 1 := ⟨z.rows + d + 1, by omega⟩
    obtain ⟨T, rT, fT, vT⟩ := law.eq j
    obtain ⟨v, V⟩ := up_release h law z d T (by omega) (h.tail fT) g
    obtain ⟨w, W⟩ := down_exists h law (A := B) (B := T)
      (by simp [Conf.rows] at r; omega) f (h.tail fT)
    exact ⟨_, Down.cross law rT fT vT V W⟩
  | park B =>
    obtain ⟨v, V⟩ := up_release h law z d B (by simp [Conf.rows] at r; omega) (h.tail f) g
    exact ⟨_, Down.free law f V⟩

theorem add_step : ∀ d : Nat, Step (skips d (.skip .nil)).board (skips d .one).board (1, true)
  | 0 => .here (x := L) (y := C) [] rfl
  | d + 1 => .up L (add_step d)

theorem ok_skips {z : Conf} (o : Ok F (R :: R :: z.board)) : ∀ d : Nat,
    Ok F (List.replicate d L ++ R :: R :: z.board)
  | 0 => o
  | d + 1 => (ok_skips o d).left

theorem park_release (z : Conf) : ∀ d : Nat, Step (skips d (.park z)).board
    (List.replicate d L ++ R :: R :: z.board) (z.rows + 2, true)
  | 0 => by
      have n : (R :: z.board).length + 1 = z.rows + 2 := by simp
      exact n ▸ .here _ rfl
  | d + 1 => .up L (park_release z d)

theorem run_skips {s t : Board} {w : List Click} (h : Run (Ok F) s w t) : ∀ d : Nat,
    Run (Ok F) (List.replicate d L ++ s) w (List.replicate d L ++ t)
  | 0 => h
  | d + 1 => (run_skips h d).left

/-- A wait can be removed by one edit after choosing the continuation well. -/
theorem settle (h : Rule F) (law : Law F unit D a P) {x B : Conf} {u : List Click}
    (fx : F ((x.rows + 2) :: x.set)) (fB : F B.set)
    (ih : ∀ (T : Conf) (v v' : List Click), Down F D a T B v → Down F D a T B v' →
      Link (room (x.rows + 1)) (Down F D a T B) v v')
    (U : Up F D a (.park x) B u) : ∃ v, Down F D a x B v ∧
      Link (room (x.rows + 2)) (Up F D a (.park x) B) u ((x.rows + 2, true) :: v) := by
  obtain ⟨T, w, v, rT, fT, l, sh, W, V, rfl⟩ := U.park_cases h law
  have mono := room_mono (x.rows + 1)
  cases sh with
  | stay => exact ⟨v, V, .refl U⟩
  | add d =>
    have V' : Down F D a (skips d (.skip .nil)) B ((1, true) :: v) := by
      refine ⟨.cons ((Conf.ok_board _ (h.tail fx)).right) (.up R (add_step d)) V.1, ?_⟩
      have := V.2
      simp only [skips_val, Conf.val, worth_one law, List.length_cons] at this ⊢
      omega
    refine ⟨_, V', .single U ?_ (Up.free law fx V')⟩
    exact ⟨[], [(1, true), ((skips d (.skip .nil)).rows + 2, true)],
      [((skips d (.skip .nil)).rows + 2, true), (1, true)], v, by simp, by simp, rfl, by
        unfold room; simp only [List.length_cons, List.length_nil]; omega⟩
  | @deep d y z _ K k =>
    have rz : z.rows = y.rows := by simpa [skips_rows, Conf.rows] using rT
    obtain ⟨v1, V1⟩ := down_release h law z d B (by have := V.rows; exact this) fB (h.tail fT)
    have K' := (ih _ v _ V V1).map (f := fun q => w ++ ((skips d (.park y)).rows + 2, true) :: q)
      (S' := Up F D a (.park (skips d (.park y))) B)
      (fun q Q => Up.hold law rT W l Q)
      (fun p q n => by simpa using n.context (w ++ [((skips d (.park y)).rows + 2, true)]) [])
    have okz : Ok F z.board := K.last
    have rest : Run (Ok F) (R :: (List.replicate d L ++ R :: R :: z.board)) v1 B.board := by
      cases V1.1 with
      | cons _ m V2 =>
        have e := m.unique (.up R (park_release z d))
        rwa [e] at V2
    have V3 : Down F D a (skips d (.park y)) B (((z.rows + 2, true) :: w) ++ v1) := by
      refine ⟨.cons (Conf.ok_board _ (h.tail fx)).right
        (.up R (by rw [rz]; exact park_release y d)) ((run_skips K.right.right d).right.append rest), ?_⟩
      have := V1.2
      have e : a (z.rows + 2) = a (y.rows + 2) := by rw [rz]
      simp only [skips_val, Conf.val, List.length_cons, List.length_append] at this l ⊢
      omega
    refine ⟨_, V3, (K'.wider mono).trans (.single K'.last ?_ (Up.free law fx V3))⟩
    refine ⟨[], w ++ [((skips d (.park y)).rows + 2, true), (z.rows + 2, true)],
      ((skips d (.park y)).rows + 2, true) :: (z.rows + 2, true) :: w, v1, by simp, by simp,
      by simp, ?_⟩
    have hz := half h law (T := z) (by simpa using okz.2)
    have vy := val_nonneg h law y
    have n := short_nonneg h law z.rows
    unfold short at n
    have c := cast_pow z.rows
    have e1 : (2 : Int) ^ (z.rows + 1) = 2 ^ z.rows * 2 := Int.pow_succ 2 z.rows
    simp only [skips_val, Conf.val, rz] at l
    rw [rz] at hz n c e1
    have big : 2 ^ (y.rows + 1) ≤ 2 ^ ((skips d (.park y)).rows + 1 + 1 - 3) :=
      Nat.pow_le_pow_right (by omega) (by rw [skips_rows]; simp [Conf.rows]; omega)
    have p : 1 ≤ 2 ^ y.rows := Nat.one_le_two_pow
    unfold room
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Two scripts with long common starts on both sides of the crossing differ by one edit. -/
theorem bridge_of (h : Rule F) (law : Law F unit D a P) {j k : Nat} {x B T T' : Conf} {r : Int}
    (rx : x.rows = j + 1) (rB : B.rows = j + 1) (fx : F x.set) (fB : F B.set)
    (rT : T.rows = j) (rT' : T'.rows = j) (fT : F T.set) (v : T.val a = T'.val a)
    (pos : 0 ≤ r) (K : Fork F D a T T' r) (le : 2 * r + 2 ≤ k) :
    ∃ w w' y y', Up F D a x T w ∧ Up F D a x T' w' ∧ Down F D a T B y ∧ Down F D a T' B y' ∧
      Near k (w ++ (j + 2, true) :: (j + 2, true) :: y)
        (w' ++ (j + 2, true) :: (j + 2, true) :: y') := by
  have K := K.rise h law (rT'.trans rT.symm) pos fT
  obtain ⟨p, u, u', A, A', l⟩ := K x (by omega) fx
  obtain ⟨q, z, z', E, E', l'⟩ := K B (by omega) fB
  have n1 : u.length = u'.length := by
    have := A.2
    have := A'.2
    simp only [List.length_append] at *
    omega
  have n2 : z.length = z'.length := by
    have := E.2
    have := E'.2
    simp only [List.length_append] at *
    omega
  refine ⟨_, _, _, _, A, A', E.undo, E'.undo, p, u ++ (j + 2, true) :: (j + 2, true) :: back z,
    u' ++ (j + 2, true) :: (j + 2, true) :: back z', back q, by simp [back_append],
    by simp [back_append], by simp [n1, n2], ?_⟩
  simp only [List.length_append, List.length_cons, back_length]
  omega

/-- Two scripts through different parked sets differ by one edit if chosen well. -/
theorem bridge (h : Rule F) (law : Law F unit D a P) {j : Nat} {x B T T' : Conf}
    (rx : x.rows = j + 1) (rB : B.rows = j + 1) (fx : F x.set) (fB : F B.set)
    (rT : T.rows = j) (rT' : T'.rows = j) (fT : F T.set) (fT' : F T'.set)
    (v : T.val a = T'.val a) (ne : T ≠ T') : ∃ w w' y y', Up F D a x T w ∧ Up F D a x T' w' ∧
      Down F D a T B y ∧ Down F D a T' B y' ∧ Near (room (j + 2))
        (w ++ (j + 2, true) :: (j + 2, true) :: y) (w' ++ (j + 2, true) :: (j + 2, true) :: y') := by
  obtain ⟨r, pos, l, K⟩ := tie h law j T T' rT rT' fT fT' v ne
  refine bridge_of h law rx rB fx fB rT rT' fT v pos K ?_
  match j with
  | 0 => simp at l; omega
  | i + 1 =>
    have c := cast_pow i
    have e : i + 1 + 2 - 3 = i := by omega
    unfold room
    rw [e]
    omega

theorem Link.down (k : Nat) {A B : Conf} {v v' : List Click}
    (ih : ∀ u u', Up F D a A B u → Up F D a A B u' → Link k (Up F D a A B) u u')
    (V : Down F D a B A v) (V' : Down F D a B A v') : Link k (Down F D a B A) v v' := by
  have := (ih _ _ V.undo V'.undo).map (f := back) (S' := Down F D a B A) (fun _ W => W.undo)
    (fun _ _ n => n.back)
  simpa using this

/-- Edits on the two sides of the crossing. -/
theorem through (law : Law F unit D a P) {k j : Nat} {x S B : Conf}
    {w w' v v' : List Click} (rS : S.rows = j) (fS : F ((j + 2) :: S.set))
    (vS : S.val a = P (j + 2)) (K : Link k (Up F D a x S) w w')
    (K' : Link k (Down F D a S B) v v') : Link k (Up F D a (.skip x) B)
      (w ++ (j + 2, true) :: (j + 2, true) :: v) (w' ++ (j + 2, true) :: (j + 2, true) :: v') := by
  have one := K.map (f := fun q => q ++ (j + 2, true) :: (j + 2, true) :: v)
    (S' := Up F D a (.skip x) B) (fun q Q => Up.cross law rS fS vS Q K'.first)
    (fun p q n => by simpa using n.context [] ((j + 2, true) :: (j + 2, true) :: v))
  have two := K'.map (f := fun q => w' ++ (j + 2, true) :: (j + 2, true) :: q)
    (S' := Up F D a (.skip x) B) (fun q Q => Up.cross law rS fS vS K.last Q)
    (fun p q n => by simpa using n.context (w' ++ [(j + 2, true), (j + 2, true)]) [])
  exact one.trans two

theorem price_one (law : Law F unit D a P) : D 1 = 2 := by
  have := price law 0
  simp [law.zero, law.one] at this
  exact this

/-- On one row there is a single shortest script. -/
theorem tiny (law : Law F unit D a P) {A B : Conf} {u : List Click} (r : A.rows = 1)
    (U : Up F D a A B u) : u = List.replicate u.length (1, true) := by
  have rB : B.rows = 0 := by have := U.rows; omega
  obtain rfl := rows_zero rB
  have l := U.2
  rw [r, price_one law] at l
  rcases rows_one r with rfl | rfl
  · simp only [Conf.val, worth_one law] at l
    have l : u.length = 1 := by omega
    match u, l with
    | [i], _ =>
      cases U.1 with
      | cons _ m W =>
        have e := W.nil_eq
        cases m with
        | @here _ y b _ n =>
          simp [Conf.board] at e
          subst e
          simp [dir] at n
          simp [n, List.replicate]
        | up _ m => cases m
  · simp only [Conf.val] at l
    have l : u.length = 2 := by omega
    match u, l with
    | [i, i'], _ =>
      cases U.1 with
      | cons _ m W =>
        cases W with
        | cons _ m' W =>
          have e := W.nil_eq
          cases m with
          | @here _ y b _ n =>
            cases m' with
            | @here _ y' b' _ n' =>
              simp [Conf.board] at e
              subst e
              cases y <;> simp [dir] at n n'
              simp [n, n', Conf.rows, List.replicate]
            | up _ m => cases m
          | up _ m => cases m

theorem same_length {A B : Conf} {u u' : List Click} (U : Up F D a A B u) (U' : Up F D a A B u') :
    u.length = u'.length := by
  have := U.2
  have := U'.2
  omega

theorem tiny_eq (law : Law F unit D a P) {A B : Conf} {u u' : List Click} (r : A.rows = 1)
    (U : Up F D a A B u) (U' : Up F D a A B u') : u = u' := by
  rw [tiny law r U, tiny law r U', same_length U U']

/-- **Short edits connect all shortest transfers, for every rule.** -/
theorem joined (h : Rule F) (law : Law F unit D a P) : ∀ (m : Nat) (A B : Conf) (u u' : List Click),
    A.rows = m → F A.set → F B.set → Up F D a A B u → Up F D a A B u' →
    Link (room m) (Up F D a A B) u u' := by
  intro m
  induction m with
  | zero =>
    intro A B u u' r _ _ U _
    have := U.rows
    omega
  | succ m ih =>
    intro A B u u' r fA fB U U'
    have rB : B.rows = m := by have := U.rows; omega
    have down : ∀ (T : Conf) (v v' : List Click), Down F D a T B v → Down F D a T B v' →
        F T.set → Link (room m) (Down F D a T B) v v' := fun T v v' V V' f =>
      Link.down _ (fun y y' Y Y' => ih B T y y' rB fB f Y Y') V V'
    have base : A.rows = 1 → Link (room (m + 1)) (Up F D a A B) u u' := fun r => by
      have e := tiny_eq law r U U'
      subst e
      exact .refl U
    cases A with
    | nil => simp [Conf.rows] at r
    | one => exact base rfl
    | skip x =>
      match m with
      | 0 => exact base r
      | j + 1 =>
        have rx : x.rows = j + 1 := by simpa [Conf.rows] using r
        obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ := U.skip_cases h law rx
        obtain ⟨T', w', v', rT', fT', vT', W', V', rfl⟩ := U'.skip_cases h law rx
        have mono := room_mono (j + 1)
        by_cases e : T = T'
        · subst e
          exact (through law rT fT vT (ih x T w w' rx fA (h.tail fT) W W')
            (down T v v' V V' (h.tail fT))).wider mono
        · obtain ⟨z, z', y, y', Z, Z', Y, Y', n⟩ := bridge h law rx rB fA fB rT rT' (h.tail fT)
            (h.tail fT') (vT.trans vT'.symm) e
          have one := (through law rT fT vT (ih x T w z rx fA (h.tail fT) W Z)
            (down T v y V Y (h.tail fT))).wider mono
          have two := (through law rT' fT' vT' (ih x T' z' w' rx fA (h.tail fT') Z' W')
            (down T' y' v' Y' V' (h.tail fT'))).wider mono
          exact one.trans (.step one.last n two)
    | park x =>
      have em : m = x.rows + 1 := by simp [Conf.rows] at r; omega
      subst em
      have down' : ∀ (T : Conf) (v v' : List Click), Down F D a T B v → Down F D a T B v' →
          Link (room (x.rows + 1)) (Down F D a T B) v v' := fun T v v' V V' =>
        down T v v' V V' (by simpa using (V.1.first.of_right).2)
      obtain ⟨v, V, K⟩ := settle h law fA fB down' U
      obtain ⟨v', V', K'⟩ := settle h law fA fB down' U'
      have mid := (down' x v v' V V').map (f := fun q => (x.rows + 2, true) :: q)
        (S' := Up F D a (.park x) B) (fun q Q => Up.free law fA Q)
        (fun p q n => by simpa using n.context [(x.rows + 2, true)] [])
      exact K.trans ((mid.wider (room_mono _)).trans K'.symm)

/-! ### The home challenge -/

/-- Shortest scripts from all rows left to only the last row right. -/
def Shortest (F : List Nat → Prop) (n : Nat) (u : List Click) : Prop :=
  Run (Ok F) (start n) u (goal n) ∧
    ∀ v, Run (Ok F) (start n) v (goal n) → u.length ≤ v.length

theorem home_start (k : Nat) : (Conf.home k).board = start k := Conf.home_board k

theorem home_goal (k : Nat) : R :: (Conf.home k).board = goal (k + 1) := by
  rw [Conf.home_board]; rfl

theorem shortest_iff (h : Rule F) (law : Law F unit D a P) (k : Nat) (u : List Click) :
    Shortest F (k + 1) u ↔ Up F D a (.home (k + 1)) (.home k) u := by
  have f : ∀ m, F (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  unfold Shortest
  rw [← home_start, ← home_goal]
  constructor
  · rintro ⟨U, m⟩
    obtain ⟨w, W⟩ := up_exists h law (A := .home (k + 1)) (B := .home k) (by simp [Conf.home_rows])
      (f _) (f _)
    refine ⟨U, ?_⟩
    have := m w W.1
    have := up_least h law U
    have := W.2
    omega
  · rintro ⟨U, l⟩
    refine ⟨U, fun v V => ?_⟩
    have := up_least h law V
    omega

theorem no_start {u : List Click} (U : Shortest F 0 u) : False := by
  have := U.1.length_eq
  simp [start, goal] at this

theorem link_shortest (h : Rule F) (law : Law F unit D a P) {m k : Nat} {u v : List Click}
    (K : Link k (Up F D a (.home (m + 1)) (.home m)) u v) : Link k (Shortest F (m + 1)) u v := by
  have := K.map (f := id) (S' := Shortest F (m + 1)) (fun w W => (shortest_iff h law m w).2 W)
    (fun _ _ n => n)
  exact this

/-- For every rule, edits of at most `max 2 (2 ^ (n - 3))` clicks connect all shortest scripts. -/
theorem widest (h : Rule F) {n : Nat} {u v : List Click} (U : Shortest F n u)
    (V : Shortest F n v) : Link (room n) (Shortest F n) u v := by
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  match n with
  | 0 => exact (no_start U).elim
  | m + 1 =>
    have f : ∀ m, F (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
    exact link_shortest h law (joined h law (m + 1) _ _ u v (Conf.home_rows _) (f _) (f _)
      ((shortest_iff h law m u).1 U) ((shortest_iff h law m v).1 V))

theorem link_one {n k : Nat} {u v : List Click} (lt : k < 2) (K : Link k (Shortest F n) u v) :
    u = v := by
  induction K with
  | refl _ => rfl
  | step s n K ih =>
    obtain ⟨p, x, y, q, e, e', g, l⟩ := n
    rw [near_one s.1 K.first.1 ⟨p, x, y, q, e, e', g, by omega⟩, ih]

theorem shortest_exists (h : Rule F) {n : Nat} (pos : 0 < n) : ∃ u, Shortest F n u := by
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  have f : ∀ m, F (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, U⟩ := up_exists h law (A := .home (m + 1)) (B := .home m) (by simp [Conf.home_rows])
    (f _) (f _)
  exact ⟨u, (shortest_iff h law m u).2 U⟩

/-! ### Small boards -/

/-- There are no ties on four rows or fewer. -/
theorem no_tie (h : Rule F) (law : Law F unit D a P) {s : Nat} (small : s ≤ 4) {T T' : Conf}
    (r : T.rows = s) (r' : T'.rows = s) (v : T.val a = T'.val a) : T = T' := by
  have m := mem_confs T
  have m' := mem_confs T'
  rw [r] at m
  rw [r'] at m'
  have o1 := worth_one law
  have u1 : a 1 + 2 ≤ a 2 := worth_up h law 0
  have u2 : a 2 + 2 ≤ a 3 := worth_up h law 1
  have u3 : a 3 + 2 ≤ a 4 := worth_up h law 2
  have o2 : a 2 % 2 = 1 := worth_odd law 1
  have o3 : a 3 % 2 = 1 := worth_odd law 2
  have o4 : a 4 % 2 = 1 := worth_odd law 3
  match s with
  | 0 => rw [rows_zero r, rows_zero r']
  | 1 =>
    simp [confs] at m m'
    rcases m with rfl | rfl <;> rcases m' with rfl | rfl <;> first | rfl | (simp [Conf.val, Conf.rows] at v; omega)
  | 2 =>
    simp [confs] at m m'
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | rfl | (simp [Conf.val, Conf.rows] at v; omega)
  | 3 =>
    simp [confs] at m m'
    rcases m with rfl | rfl | rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [Conf.val, Conf.rows] at v; omega)
  | 4 =>
    simp [confs] at m m'
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases m' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [Conf.val, Conf.rows] at v; omega)

/-- From all rows left, one more row costs nothing in width while there are no ties. -/
theorem lifted (h : Rule F) (law : Law F unit D a P) {k c : Nat} (le : c ≤ 4)
    (base : ∀ (A B : Conf) (u u' : List Click), A.rows ≤ c → F A.set → F B.set →
      Up F D a A B u → Up F D a A B u' → Link k (Up F D a A B) u u') :
    ∀ (m : Nat) (B : Conf) (u u' : List Click), m ≤ c + 1 → F B.set →
      Up F D a (.home m) B u → Up F D a (.home m) B u' → Link k (Up F D a (.home m) B) u u' := by
  have f : ∀ m, F (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  intro m B u u' lm fB U U'
  by_cases small : m ≤ c
  · exact base _ B u u' (by rw [Conf.home_rows]; exact small) (f m) fB U U'
  have rB := U.rows
  rw [Conf.home_rows] at rB
  match m with
  | 0 => omega
  | 1 =>
    have e := tiny_eq law (A := .home 1) rfl U U'
    subst e
    exact .refl U
  | i + 2 =>
    obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ := Up.skip_cases h law (Conf.home_rows (i + 1)) U
    obtain ⟨T', w', v', rT', fT', vT', W', V', rfl⟩ :=
      Up.skip_cases h law (Conf.home_rows (i + 1)) U'
    obtain rfl := no_tie h law (s := i) (by omega) rT rT' (vT.trans vT'.symm)
    exact through law rT fT vT
      (base _ T w w' (by rw [Conf.home_rows]; omega) (f _) (h.tail fT) W W')
      (Link.down k (fun y y' Y Y' => base B T y y' (by omega) fB (h.tail fT) Y Y') V V')

theorem lifted_home (h : Rule F) (law : Law F unit D a P) {k c n : Nat} (le : c ≤ 4)
    (base : ∀ (A B : Conf) (u u' : List Click), A.rows ≤ c → F A.set → F B.set →
      Up F D a A B u → Up F D a A B u' → Link k (Up F D a A B) u u') (ln : n ≤ c + 2)
    {u v : List Click} (U : Shortest F n u) (V : Shortest F n v) : Link k (Shortest F n) u v := by
  have f : ∀ m, F (Conf.home m).set := fun m => by simpa [Conf.home_set] using h.nil
  have step := lifted h law le base
  match n with
  | 0 => exact (no_start U).elim
  | 1 =>
    exact link_shortest h law (step 1 _ u v (by omega) (f 0) ((shortest_iff h law 0 u).1 U)
      ((shortest_iff h law 0 v).1 V))
  | i + 2 =>
    obtain ⟨T, w, y, rT, fT, vT, W, Y, rfl⟩ :=
      Up.skip_cases h law (Conf.home_rows (i + 1)) ((shortest_iff h law (i + 1) _).1 U)
    obtain ⟨T', w', y', rT', fT', vT', W', Y', rfl⟩ :=
      Up.skip_cases h law (Conf.home_rows (i + 1)) ((shortest_iff h law (i + 1) _).1 V)
    obtain rfl := no_tie h law (s := i) (by omega) rT rT' (vT.trans vT'.symm)
    have fT := fT
    exact link_shortest h law (through law rT fT vT (step _ T w w' (by omega) (h.tail fT) W W')
      (Link.down k (fun z z' Z Z' => step _ T z z' (by omega) (h.tail fT) Z Z') Y Y'))

/-- Through six rows, edits of two clicks suffice for every rule. -/
theorem six (h : Rule F) {n : Nat} (le : n ≤ 6) {u v : List Click} (U : Shortest F n u)
    (V : Shortest F n v) : Link 2 (Shortest F n) u v := by
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  refine lifted_home h law (k := 2) (c := 4) (by omega) (fun A B u u' r fA fB U U' => ?_) le U V
  have := joined h law A.rows A B u u' rfl fA fB U U'
  refine this.wider ?_
  unfold room
  have : 2 ^ (A.rows - 3) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem Link.zero {S : List Click → Prop} {u v : List Click} (K : Link 0 S u v) : u = v := by
  induction K with
  | refl _ => rfl
  | step _ n _ ih =>
    obtain ⟨p, x, y, q, rfl, rfl, e, l⟩ := n
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy
    exact ih

/-- Through four rows every rule has a single shortest script. -/
theorem four (h : Rule F) {n : Nat} (le : n ≤ 4) {u v : List Click} (U : Shortest F n u)
    (V : Shortest F n v) : u = v := by
  obtain ⟨D, a, P, law⟩ := law_exists h unit
  refine (lifted_home h law (k := 0) (c := 2) (by omega) (fun A B u u' r _ _ U U' => ?_) le
    U V).zero
  have rB := U.rows
  have one : A.rows = 1 → Link 0 (Up F D a A B) u u' := fun r => by
    obtain rfl := tiny_eq law r U U'
    exact .refl U
  have down : ∀ {T : Conf} {v v' : List Click}, B.rows = 1 → Down F D a T B v →
      Down F D a T B v' → v = v' := fun r V V' => by
    have := tiny_eq law r V.undo V'.undo
    have := congrArg back this
    simpa using this
  cases A with
  | nil => simp [Conf.rows] at rB
  | one => exact one rfl
  | skip x =>
    match k : x.rows with
    | 0 => exact one (by simp [Conf.rows, k])
    | j + 1 =>
      have j0 : j = 0 := by simp [Conf.rows, k] at r; omega
      subst j0
      have r1 : B.rows = 1 := by simp [Conf.rows, k] at rB; omega
      have keep := U
      obtain ⟨T, w, v, rT, fT, vT, W, V, rfl⟩ := U.skip_cases h law k
      obtain ⟨T', w', v', rT', fT', vT', W', V', rfl⟩ := U'.skip_cases h law k
      obtain rfl := rows_zero rT
      obtain rfl := rows_zero rT'
      obtain rfl := tiny_eq law k W W'
      obtain rfl := down r1 V V'
      exact .refl keep
  | park x =>
    have x0 : x.rows = 0 := by simp [Conf.rows] at r; omega
    obtain rfl := rows_zero x0
    have r1 : B.rows = 1 := by simp [Conf.rows] at rB; omega
    have keep := U
    obtain ⟨T, w, v, rT, _, l, _, _, V, rfl⟩ := U.park_cases h law
    obtain ⟨T', w', v', rT', _, l', _, _, V', rfl⟩ := U'.park_cases h law
    obtain rfl := rows_zero rT
    obtain rfl := rows_zero rT'
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by simp [Conf.val] at l; omega)
    have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by simp [Conf.val] at l'; omega)
    subst hw hw'
    obtain rfl := down r1 V V'
    exact .refl keep

end NightGap
