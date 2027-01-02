-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
One ball in a grid maze plays every finite puzzle.

MODEL. A maze is a set of open unit cells in space. One ball sits in an open cell. A tilt names one
of the six axis directions. The ball then runs in this direction and stops in front of the first
closed cell ("full tilt"). Cells with a coordinate 0 are always closed, so the maze is inside a
closed block.

PUZZLE. A puzzle is a finite directed graph `G`: `N` positions, and position `u` has `deg u` moves;
move number `k` of `u` leads to position `tgt u k`. The number `deg u` is arbitrary. Moves from a
position to itself and several moves between the same two positions are allowed. No move has to have
a reverse move.

THE MAZE. Let S = N + M, where M is the number of all moves. There are S nodes on the diagonal
(j+1, 1, j+1). Each position owns one run of nodes: first its home node, then one node for each of
its moves. Neighbour nodes of the same position are joined by a stair of one extra cell. Above a
home node stands a column of full height. Above the node j of a move stands a column up to the
level 2j+2. In the plane y = 2j+2 lies one wire: along x to the column of the goal position, and then
along z into that column. The cell where the wire meets the goal column is the GATE of the move.

WHAT IS SHOWN. The name of a move is shown each time the ball leaves the gate of this move along the
column (a tilt +y or -y). Each rest cell carries the name of one position (`place`).

WHAT IS PROVED.
* `exact`: for the ball at the start cell of `u`, the list `w` of moves can be shown with the ball at
  the end in a cell of position `v`, if and only if `w` is a walk of the graph from `u` to `v`.
  So the number of shown moves is exactly the number of moves of the puzzle.
* `exact_later`: the same is true from every rest cell that occurs in any play.
* `never_stuck`: in every rest cell that occurs, each move of the present position can still be done,
  and no other move is shown on the way.
* `one_result`: in every rest cell that occurs, each of the six tilts has exactly one result.
* `rests_all`, `rests_length`: all rest cells are in an explicit list of 6 (N + M) cells.
* `in_box`: all open cells are in a box with sides S, 2S+2, S.

WHAT IS NOT PROVED HERE. Tilts in other directions than the six axis directions, a ball with a size,
friction and speed are not in this file. The count of open cells is not linear: wires can be long.
-/

set_option linter.unusedVariables false

namespace OneBallTilt

structure Cell where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

inductive Tilt | xp | xm | yp | ym | zp | zm
deriving DecidableEq, Repr

/-- the cell n steps away in the direction of the tilt -/
def shift : Tilt → Nat → Cell → Cell
  | .xp, n, c => ⟨c.x + n, c.y, c.z⟩
  | .xm, n, c => ⟨c.x - n, c.y, c.z⟩
  | .yp, n, c => ⟨c.x, c.y + n, c.z⟩
  | .ym, n, c => ⟨c.x, c.y - n, c.z⟩
  | .zp, n, c => ⟨c.x, c.y, c.z + n⟩
  | .zm, n, c => ⟨c.x, c.y, c.z - n⟩

/-- `Rolls Open d p q`: with the tilt d the ball runs from p and stops at q. -/
inductive Rolls (Open : Cell → Prop) (d : Tilt) : Cell → Cell → Prop
  | stop (p : Cell) : ¬ Open (shift d 1 p) → Rolls Open d p p
  | go (p q : Cell) : Open (shift d 1 p) → Rolls Open d (shift d 1 p) q → Rolls Open d p q

theorem rolls_unique {Open : Cell → Prop} {d : Tilt} {p q r : Cell}
    (h : Rolls Open d p q) : Rolls Open d p r → q = r := by
  induction h with
  | stop p hp => intro h; cases h with
    | stop => rfl
    | go _ _ h1 _ => exact absurd h1 hp
  | go p q h1 _ ih => intro h; cases h with
    | stop _ hp => exact absurd h1 hp
    | go _ _ _ h2 => exact ih h2

theorem shift_shift (d : Tilt) (m : Nat) (p : Cell) :
    shift d m (shift d 1 p) = shift d (m + 1) p := by
  cases d <;> simp [shift] <;> omega

theorem shift_zero (d : Tilt) (p : Cell) : shift d 0 p = p := by
  cases d <;> simp [shift]

theorem run {Open : Cell → Prop} (d : Tilt) : ∀ (n : Nat) (p : Cell),
    (∀ m, 1 ≤ m → m ≤ n → Open (shift d m p)) → ¬ Open (shift d (n + 1) p) →
    Rolls Open d p (shift d n p)
  | 0, p, _, h2 => by
      rw [shift_zero]; exact Rolls.stop p (by simpa using h2)
  | n + 1, p, h1, h2 => by
      have h := run d n (shift d 1 p)
        (fun m _ hm => by rw [shift_shift]; exact h1 (m + 1) (by omega) (by omega))
        (by rw [shift_shift]; exact h2)
      rw [shift_shift] at h
      exact Rolls.go p _ (h1 1 (by omega) (by omega)) h

/-- The code of a maze: J nodes; `home j` says that node j is a home node; for the other nodes
    `goal j` is the home node to which the wire of node j leads. -/
structure Code where
  J : Nat
  home : Nat → Bool
  goal : Nat → Nat

structure Code.Valid (C : Code) : Prop where
  pos : 0 < C.J
  first : C.home 0 = true
  goal_lt : ∀ j, j < C.J → C.home j = false → C.goal j < C.J
  goal_home : ∀ j, j < C.J → C.home j = false → C.home (C.goal j) = true

def Code.top (C : Code) (j : Nat) : Nat := if C.home j then 2 * C.J + 2 else 2 * j + 2

def Btw (a b c : Nat) : Prop := (b ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ b)

/-- open cells -/
def Code.Open (C : Code) (c : Cell) : Prop :=
  (∃ j, j < C.J ∧ c.x = j + 1 ∧ c.z = j + 1 ∧ 1 ≤ c.y ∧ c.y ≤ C.top j) ∨
  (∃ j, j + 1 < C.J ∧ C.home (j + 1) = false ∧ c.y = 1 ∧ c.x = j + 2 ∧ c.z = j + 1) ∨
  (∃ j, j < C.J ∧ C.home j = false ∧ c.y = 2 * j + 2 ∧
    ((c.z = j + 1 ∧ Btw c.x (j + 1) (C.goal j + 1)) ∨
     (c.x = C.goal j + 1 ∧ Btw c.z (j + 1) (C.goal j + 1))))

/-- names of the rest places: node, step of a stair, top of a home column, top of an exit column,
    corner of a wire, gate -/
inductive Rest
  | node (j : Nat) | step (j : Nat) | high (j : Nat)
  | lift (j : Nat) | turn (j : Nat) | join (j : Nat)
deriving DecidableEq, Repr

def Code.cell (C : Code) : Rest → Cell
  | .node j => ⟨j + 1, 1, j + 1⟩
  | .step j => ⟨j + 2, 1, j + 1⟩
  | .high j => ⟨j + 1, 2 * C.J + 2, j + 1⟩
  | .lift j => ⟨j + 1, 2 * j + 2, j + 1⟩
  | .turn j => ⟨C.goal j + 1, 2 * j + 2, j + 1⟩
  | .join j => ⟨C.goal j + 1, 2 * j + 2, C.goal j + 1⟩

def Code.Ok (C : Code) : Rest → Prop
  | .node j => j < C.J
  | .step j => j + 1 < C.J ∧ C.home (j + 1) = false
  | .high j => j < C.J ∧ C.home j = true
  | .lift j | .turn j | .join j => j < C.J ∧ C.home j = false

/-- table of rolls -/
def Code.move (C : Code) : Tilt → Rest → Rest
  | .xp, .node j => if j + 1 < C.J ∧ C.home (j + 1) = false then .step j else .node j
  | .zm, .node j => if C.home j = false then .step (j - 1) else .node j
  | .yp, .node j => if C.home j = false then .lift j else .high j
  | _, .node j => .node j
  | .xm, .step j => .node j
  | .zp, .step j => .node (j + 1)
  | _, .step j => .step j
  | .ym, .high j => .node j
  | _, .high j => .high j
  | .ym, .lift j => .node j
  | .xp, .lift j => if j < C.goal j then .turn j else .lift j
  | .xm, .lift j => if C.goal j < j then .turn j else .lift j
  | _, .lift j => .lift j
  | .xp, .turn j => if C.goal j < j then .lift j else .turn j
  | .xm, .turn j => if j < C.goal j then .lift j else .turn j
  | .zp, .turn j => if j < C.goal j then .join j else .turn j
  | .zm, .turn j => if C.goal j < j then .join j else .turn j
  | _, .turn j => .turn j
  | .zp, .join j => if C.goal j < j then .turn j else .join j
  | .zm, .join j => if j < C.goal j then .turn j else .join j
  | .yp, .join j => .high (C.goal j)
  | .ym, .join j => .node (C.goal j)
  | _, .join j => .join j

theorem goal_ne {C : Code} (V : C.Valid) {j : Nat} (h : j < C.J) (e : C.home j = false) :
    C.goal j ≠ j := by
  intro h2
  have := V.goal_home j h e
  rw [h2, e] at this
  exact Bool.noConfusion this

theorem exit_pos {C : Code} (V : C.Valid) {j : Nat} (e : C.home j = false) : 1 ≤ j := by
  cases j with
  | zero => rw [V.first] at e; exact Bool.noConfusion e
  | succ n => omega

theorem ok_move {C : Code} (V : C.Valid) (d : Tilt) (r : Rest) (h : C.Ok r) :
    C.Ok (C.move d r) := by
  cases r with
  | node j =>
    have h' : j < C.J := h
    cases d <;> simp only [Code.move] <;> (try split) <;> simp_all [Code.Ok]
    have := exit_pos V ‹C.home j = false›
    have e : j - 1 + 1 = j := by omega
    rw [e]; exact ⟨h', ‹_›⟩
  | step j => cases d <;> simp_all [Code.move, Code.Ok] <;> omega
  | high j => cases d <;> simp_all [Code.move, Code.Ok]
  | lift j => cases d <;> simp only [Code.move] <;> (try split) <;> simp_all [Code.Ok]
  | turn j => cases d <;> simp only [Code.move] <;> (try split) <;> simp_all [Code.Ok]
  | join j =>
    obtain ⟨h1, h2⟩ := h
    have a := V.goal_lt j h1 h2
    have b := V.goal_home j h1 h2
    cases d <;> simp only [Code.move] <;> (try split) <;> simp_all [Code.Ok]

/-- closedness helper: a cell is closed if each of the three kinds is refuted. -/
theorem closed {C : Code} {c : Cell}
    (h1 : ∀ j, j < C.J → c.x = j + 1 → c.z = j + 1 → 1 ≤ c.y → c.y ≤ C.top j → False)
    (h2 : ∀ j, j + 1 < C.J → C.home (j + 1) = false → c.y = 1 → c.x = j + 2 → c.z = j + 1 → False)
    (h3 : ∀ j, j < C.J → C.home j = false → c.y = 2 * j + 2 →
      ((c.z = j + 1 ∧ Btw c.x (j + 1) (C.goal j + 1)) ∨
       (c.x = C.goal j + 1 ∧ Btw c.z (j + 1) (C.goal j + 1))) → False) :
    ¬ C.Open c := by
  rintro (⟨j, a, b, c, d, e⟩ | ⟨j, a, b, c, d, e⟩ | ⟨j, a, b, c, d⟩)
  · exact h1 j a b c d e
  · exact h2 j a b c d e
  · exact h3 j a b c d

theorem top_le (C : Code) {j : Nat} (h : j < C.J) : C.top j ≤ 2 * C.J + 2 := by
  unfold Code.top; split <;> omega

theorem top_exit (C : Code) {j : Nat} (e : C.home j = false) : C.top j = 2 * j + 2 := by
  simp [Code.top, e]

theorem top_home (C : Code) {j : Nat} (e : C.home j = true) : C.top j = 2 * C.J + 2 := by
  simp [Code.top, e]

theorem rolls_move {C : Code} (V : C.Valid) (d : Tilt) (r : Rest) (h : C.Ok r) :
    Rolls C.Open d (C.cell r) (C.cell (C.move d r)) := by
  have stay : ∀ p : Cell, ¬ C.Open (shift d 1 p) → Rolls C.Open d p p := fun p hp => Rolls.stop p hp
  cases r with
  | node j =>
    have h' : j < C.J := h
    cases d with
    | xp =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .xp 1 (C.cell (.node j))
          (fun m _ _ => by
            have : m = 1 := by omega
            subst this
            exact Or.inr (Or.inl ⟨j, c.1, c.2, rfl, rfl, rfl⟩))
          (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ _ a b => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
        exact this
      · next c =>
        refine stay _ (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i p q _ a b => ?_)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
        simp [shift, Code.cell] at a b
        have : i = j := by omega
        subst this
        exact c ⟨p, q⟩
    | xm =>
      refine stay _ (closed (fun i _ a b _ _ => ?_) (fun i _ _ _ a b => ?_) (fun i _ _ a _ => ?_)) <;>
        simp [shift, Code.cell] at * <;> omega
    | ym =>
      refine stay _ (closed (fun i _ a b c _ => ?_) (fun i _ _ c a b => ?_) (fun i _ _ a _ => ?_)) <;>
        simp [shift, Code.cell] at * 
    | zp =>
      refine stay _ (closed (fun i _ a b _ _ => ?_) (fun i _ _ _ a b => ?_) (fun i _ _ a _ => ?_)) <;>
        simp [shift, Code.cell] at * <;> omega
    | zm =>
      simp only [Code.move]; split
      · next c =>
        have p := exit_pos V c
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have := run (Open := C.Open) .zm 1 (C.cell (.node (i + 1)))
          (fun m _ _ => by
            have : m = 1 := by omega
            subst this
            exact Or.inr (Or.inl ⟨i, h', c, rfl, rfl, rfl⟩))
          (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ _ a b => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
        exact this
      · next c =>
        refine stay _ (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i p q _ a b => ?_)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
        simp [shift, Code.cell] at a b
        have : j = i + 1 := by omega
        subst this
        exact c q
    | yp =>
      simp only [Code.move]; split
      · next c =>
        have p := exit_pos V c
        have t := top_exit C c
        have := run (Open := C.Open) .yp (2 * j + 1) (C.cell (.node j))
          (fun m _ _ => Or.inl ⟨j, h', rfl, rfl, by simp [shift, Code.cell], by
            simp [shift, Code.cell, t] <;> omega⟩)
          (closed (fun i _ a b _ e => by
              simp [shift, Code.cell] at a b e; subst a; omega)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a <;> omega)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
        have e : shift .yp (2 * j + 1) (C.cell (.node j)) = C.cell (.lift j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · next c =>
        have c' : C.home j = true := by simpa using c
        have t := top_home C c'
        have := run (Open := C.Open) .yp (2 * C.J + 1) (C.cell (.node j))
          (fun m _ _ => Or.inl ⟨j, h', rfl, rfl, by simp [shift, Code.cell], by
            simp [shift, Code.cell, t] <;> omega⟩)
          (closed (fun i _ a b _ e => by
              simp [shift, Code.cell] at a b e; subst a; omega)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a <;> omega)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
        have e : shift .yp (2 * C.J + 1) (C.cell (.node j)) = C.cell (.high j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
  | step j =>
    obtain ⟨h1, h2⟩ := h
    have gen : d ≠ .xm → d ≠ .zp → ¬ C.Open (shift d 1 (C.cell (.step j))) := by
      intro n1 n2
      cases d <;> first | exact absurd rfl n1 | exact absurd rfl n2 | skip
      all_goals
        refine closed (fun i _ a b c _ => ?_) (fun i _ _ c a b => ?_) (fun i _ e a b => ?_) <;>
          simp [shift, Code.cell] at * <;> first | omega | skip
      have := exit_pos V e
      omega
    cases d with
    | xm =>
      exact run (Open := C.Open) .xm 1 (C.cell (.step j))
        (fun m _ _ => by
          have : m = 1 := by omega
          subst this
          exact Or.inl ⟨j, by omega, rfl, rfl, Nat.le_refl _, by unfold Code.top; simp [shift, Code.cell]; split <;> omega⟩)
        (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ _ a b => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
    | zp =>
      exact run (Open := C.Open) .zp 1 (C.cell (.step j))
        (fun m _ _ => by
          have : m = 1 := by omega
          subst this
          exact Or.inl ⟨j + 1, h1, rfl, rfl, Nat.le_refl _, by unfold Code.top; simp [shift, Code.cell]; split <;> omega⟩)
        (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ _ a b => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
    | xp => exact stay _ (gen (by decide) (by decide))
    | yp => exact stay _ (gen (by decide) (by decide))
    | ym => exact stay _ (gen (by decide) (by decide))
    | zm => exact stay _ (gen (by decide) (by decide))
  | high j =>
    obtain ⟨h1, h2⟩ := h
    have t := top_home C h2
    have gen : d ≠ .ym → ¬ C.Open (shift d 1 (C.cell (.high j))) := by
      intro n1
      cases d <;> first | exact absurd rfl n1 | skip
      all_goals
        refine closed (fun i p a b c e => ?_) (fun i _ _ c a b => ?_) (fun i _ e a b => ?_) <;>
          simp [shift, Code.cell] at * <;> first | omega | skip
      have := top_le C p
      omega
    cases d with
    | ym =>
      have := run (Open := C.Open) .ym (2 * C.J + 1) (C.cell (.high j))
          (fun m _ _ => Or.inl ⟨j, h1, rfl, rfl, by simp [shift, Code.cell] <;> omega, by
            simp [shift, Code.cell, t] <;> omega⟩)
          (closed (fun i _ a b c e => by
              simp [shift, Code.cell] at c)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a))
      have e : shift .ym (2 * C.J + 1) (C.cell (.high j)) = C.cell (.node j) := by
          simp [shift, Code.cell]; omega
      rw [e] at this; exact this
    | xp => exact stay _ (gen (by decide))
    | xm => exact stay _ (gen (by decide))
    | yp => exact stay _ (gen (by decide))
    | zp => exact stay _ (gen (by decide))
    | zm => exact stay _ (gen (by decide))
  | lift j =>
    obtain ⟨h1, h2⟩ := h
    have p := exit_pos V h2
    have g := goal_ne V h1 h2
    have gl := V.goal_lt j h1 h2
    have t := top_exit C h2
    have wall : ∀ n, d ≠ .ym → (d = .xp → C.goal j < j) → (d = .xm → j < C.goal j) → n = 1 →
        ¬ C.Open (shift d n (C.cell (.lift j))) := by
      intro n n1 n2 n3 hn
      subst hn
      refine closed (fun i q a b c e => ?_) (fun i _ _ c a b => ?_) (fun i _ e a b => ?_)
      · cases d <;> simp [shift, Code.cell] at * <;> try omega
        subst a; omega
      · cases d <;> simp [shift, Code.cell] at *
      · have : d ≠ .yp := by
          intro hd; subst hd; simp [shift, Code.cell] at a; omega
        have : i = j := by
          cases d <;> simp [shift, Code.cell] at * <;> omega
        subst this
        cases d <;> simp [shift, Code.cell, Btw] at * <;> omega
    cases d with
    | ym =>
      have := run (Open := C.Open) .ym (2 * j + 1) (C.cell (.lift j))
          (fun m _ _ => Or.inl ⟨j, h1, rfl, rfl, by simp [shift, Code.cell] <;> omega, by
            simp [shift, Code.cell, t] <;> omega⟩)
          (closed (fun i _ a b c e => by
              simp [shift, Code.cell] at c)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a))
      have e : shift .ym (2 * j + 1) (C.cell (.lift j)) = C.cell (.node j) := by
          simp [shift, Code.cell]; omega
      rw [e] at this; exact this
    | yp => exact stay _ (wall 1 (by decide) (by simp) (by simp) rfl)
    | zp => exact stay _ (wall 1 (by decide) (by simp) (by simp) rfl)
    | zm => exact stay _ (wall 1 (by decide) (by simp) (by simp) rfl)
    | xp =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .xp (C.goal j - j) (C.cell (.lift j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inl ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a)
            (fun i _ _ a b => by
              have : i = j := by simp [shift, Code.cell] at a; omega
              subst this
              simp [shift, Code.cell, Btw] at b; omega))
        have e : shift .xp (C.goal j - j) (C.cell (.lift j)) = C.cell (.turn j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall 1 (by decide) (by intro; omega) (by simp) rfl)
    | xm =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .xm (j - C.goal j) (C.cell (.lift j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inl ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a)
            (fun i _ _ a b => by
              have : i = j := by simp [shift, Code.cell] at a; omega
              subst this
              simp [shift, Code.cell, Btw] at b; omega))
        have e : shift .xm (j - C.goal j) (C.cell (.lift j)) = C.cell (.turn j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall 1 (by decide) (by simp) (by intro; omega) rfl)
  | turn j =>
    obtain ⟨h1, h2⟩ := h
    have p := exit_pos V h2
    have g := goal_ne V h1 h2
    have gl := V.goal_lt j h1 h2
    have wall : (d = .xp → j < C.goal j) → (d = .xm → C.goal j < j) →
        (d = .zp → C.goal j < j) → (d = .zm → j < C.goal j) →
        ¬ C.Open (shift d 1 (C.cell (.turn j))) := by
      intro n1 n2 n3 n4
      refine closed (fun i q a b c e => ?_) (fun i _ _ c a b => ?_) (fun i _ e a b => ?_)
      · cases d <;> simp [shift, Code.cell] at * <;> omega
      · cases d <;> simp [shift, Code.cell] at * <;> omega
      · have : d ≠ .yp := by
          intro hd; subst hd; simp [shift, Code.cell] at a; omega
        have : d ≠ .ym := by
          intro hd; subst hd; simp [shift, Code.cell] at a; omega
        have : i = j := by
          cases d <;> simp [shift, Code.cell] at * <;> omega
        subst this
        cases d <;> simp [shift, Code.cell, Btw] at * <;> omega
    have back : ∀ q, q ∈ [Tilt.xp, Tilt.xm] →
        ¬ C.Open (shift q (C.goal j - j + (j - C.goal j) + 1) (C.cell (.turn j))) ∨
        (q = .xp ∧ j < C.goal j) ∨ (q = .xm ∧ C.goal j < j) := by
      intro q hq
      by_cases c : j < C.goal j
      · by_cases hh : q = .xp
        · exact Or.inr (Or.inl ⟨hh, c⟩)
        · left
          have : q = .xm := by simpa [hh] using hq
          subst this
          refine closed (fun i _ a b _ _ => ?_) (fun i _ _ a _ _ => ?_) (fun i _ _ a b => ?_)
          · simp [shift, Code.cell] at a b; omega
          · simp [shift, Code.cell] at a
          · have : i = j := by simp [shift, Code.cell] at a; omega
            subst this
            simp [shift, Code.cell, Btw] at b; omega
      · by_cases hh : q = .xm
        · exact Or.inr (Or.inr ⟨hh, by omega⟩)
        · left
          have : q = .xp := by simpa [hh] using hq
          subst this
          refine closed (fun i _ a b _ _ => ?_) (fun i _ _ a _ _ => ?_) (fun i _ _ a b => ?_)
          · simp [shift, Code.cell] at a b; omega
          · simp [shift, Code.cell] at a
          · have : i = j := by simp [shift, Code.cell] at a; omega
            subst this
            simp [shift, Code.cell, Btw] at b; omega
    have zend : ∀ q, q ∈ [Tilt.zp, Tilt.zm] →
        (q = .zp → j < C.goal j) → (q = .zm → C.goal j < j) →
        ¬ C.Open (shift q (C.goal j - j + (j - C.goal j) + 1) (C.cell (.turn j))) := by
      intro q hq e1 e2
      refine closed (fun i _ a b _ _ => ?_) (fun i _ _ a _ _ => ?_) (fun i _ _ a b => ?_)
      · rcases List.mem_cons.1 hq with e | e
        · subst e; simp [shift, Code.cell] at *; omega
        · have : q = .zm := by simpa using e
          subst this; simp [shift, Code.cell] at *; omega
      · rcases List.mem_cons.1 hq with e | e
        · subst e; simp [shift, Code.cell] at *
        · have : q = .zm := by simpa using e
          subst this; simp [shift, Code.cell] at *
      · rcases List.mem_cons.1 hq with e | e
        · subst e
          have : i = j := by simp [shift, Code.cell] at a; omega
          subst this
          simp [shift, Code.cell, Btw] at *; omega
        · have : q = .zm := by simpa using e
          subst this
          have : i = j := by simp [shift, Code.cell] at a; omega
          subst this
          simp [shift, Code.cell, Btw] at *; omega
    cases d with
    | yp => exact stay _ (wall (by simp) (by simp) (by simp) (by simp))
    | ym => exact stay _ (wall (by simp) (by simp) (by simp) (by simp))
    | xp =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .xp (C.goal j - j + (j - C.goal j)) (C.cell (.turn j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inl ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (by
            rcases back .xp (by simp) with h | h | h
            · exact h
            · omega
            · exact absurd h.1 (by decide))
        have e : shift .xp (C.goal j - j + (j - C.goal j)) (C.cell (.turn j)) = C.cell (.lift j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall (by intro; omega) (by simp) (by simp) (by simp))
    | xm =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .xm (C.goal j - j + (j - C.goal j)) (C.cell (.turn j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inl ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (by
            rcases back .xm (by simp) with h | h | h
            · exact h
            · exact absurd h.1 (by decide)
            · omega)
        have e : shift .xm (C.goal j - j + (j - C.goal j)) (C.cell (.turn j)) = C.cell (.lift j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall (by simp) (by intro; omega) (by simp) (by simp))
    | zp =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .zp (C.goal j - j + (j - C.goal j)) (C.cell (.turn j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inr ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (zend .zp (by simp) (fun _ => c) (by simp))
        have e : shift .zp (C.goal j - j + (j - C.goal j)) (C.cell (.turn j)) = C.cell (.join j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall (by simp) (by simp) (by intro; omega) (by simp))
    | zm =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .zm (C.goal j - j + (j - C.goal j)) (C.cell (.turn j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inr ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (zend .zm (by simp) (by simp) (fun _ => c))
        have e : shift .zm (C.goal j - j + (j - C.goal j)) (C.cell (.turn j)) = C.cell (.join j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall (by simp) (by simp) (by simp) (by intro; omega))
  | join j =>
    obtain ⟨h1, h2⟩ := h
    have p := exit_pos V h2
    have g := goal_ne V h1 h2
    have gl := V.goal_lt j h1 h2
    have gh := V.goal_home j h1 h2
    have t := top_home C gh
    have wall : d ≠ .yp → d ≠ .ym → (d = .zp → j < C.goal j) → (d = .zm → C.goal j < j) →
        ¬ C.Open (shift d 1 (C.cell (.join j))) := by
      intro n1 n2 n3 n4
      refine closed (fun i q a b c e => ?_) (fun i _ _ c a b => ?_) (fun i _ e a b => ?_)
      · cases d <;> simp [shift, Code.cell] at * <;> omega
      · cases d <;> simp [shift, Code.cell] at * <;> omega
      · have : i = j := by
          cases d <;> simp [shift, Code.cell] at * <;> omega
        subst this
        cases d <;> simp [shift, Code.cell, Btw] at * <;> omega
    cases d with
    | xp => exact stay _ (wall (by decide) (by decide) (by simp) (by simp))
    | xm => exact stay _ (wall (by decide) (by decide) (by simp) (by simp))
    | yp =>
      have := run (Open := C.Open) .yp (2 * C.J - 2 * j) (C.cell (.join j))
          (fun m _ _ => Or.inl ⟨C.goal j, gl, rfl, rfl, by simp [shift, Code.cell] <;> omega, by
            simp [shift, Code.cell, t] <;> omega⟩)
          (closed (fun i _ a b c e => by
              simp [shift, Code.cell] at a b c e; subst a; omega)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a <;> omega)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a <;> omega))
      have e : shift .yp (2 * C.J - 2 * j) (C.cell (.join j)) = C.cell (.high (C.goal j)) := by
          simp [shift, Code.cell]; omega
      rw [e] at this; exact this
    | ym =>
      have := run (Open := C.Open) .ym (2 * j + 1) (C.cell (.join j))
          (fun m _ _ => Or.inl ⟨C.goal j, gl, rfl, rfl, by simp [shift, Code.cell] <;> omega, by
            simp [shift, Code.cell, t] <;> omega⟩)
          (closed (fun i _ a b c e => by
              simp [shift, Code.cell] at c)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a)
            (fun i _ _ a _ => by simp [shift, Code.cell] at a))
      have e : shift .ym (2 * j + 1) (C.cell (.join j)) = C.cell (.node (C.goal j)) := by
          simp [shift, Code.cell]; omega
      rw [e] at this; exact this
    | zp =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .zp (j - C.goal j) (C.cell (.join j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inr ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a)
            (fun i _ _ a b => by
              have : i = j := by simp [shift, Code.cell] at a; omega
              subst this
              simp [shift, Code.cell, Btw] at b; omega))
        have e : shift .zp (j - C.goal j) (C.cell (.join j)) = C.cell (.turn j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall (by decide) (by decide) (by intro; omega) (by simp))
    | zm =>
      simp only [Code.move]; split
      · next c =>
        have := run (Open := C.Open) .zm (C.goal j - j) (C.cell (.join j))
          (fun m _ _ => Or.inr (Or.inr ⟨j, h1, h2, rfl, Or.inr ⟨rfl, by
            simp [shift, Code.cell, Btw]; omega⟩⟩))
          (closed (fun i _ a b _ _ => by simp [shift, Code.cell] at a b; omega)
            (fun i _ _ a _ _ => by simp [shift, Code.cell] at a)
            (fun i _ _ a b => by
              have : i = j := by simp [shift, Code.cell] at a; omega
              subst this
              simp [shift, Code.cell, Btw] at b; omega))
        have e : shift .zm (C.goal j - j) (C.cell (.join j)) = C.cell (.turn j) := by
          simp [shift, Code.cell]; omega
        rw [e] at this; exact this
      · exact stay _ (wall (by decide) (by decide) (by simp) (by intro; omega))


/-! ## Graphs -/

/-- position u < N has the moves (u, 0), ..., (u, deg u - 1); move (u, k) leads to tgt u k -/
structure Graph where
  N : Nat
  deg : Nat → Nat
  tgt : Nat → Nat → Nat

structure Graph.Valid (G : Graph) : Prop where
  pos : 0 < G.N
  tgt_lt : ∀ u, u < G.N → ∀ k, k < G.deg u → G.tgt u k < G.N

/-- walks of the graph with the list of their moves -/
inductive Graph.Walk (G : Graph) : Nat → List (Nat × Nat) → Nat → Prop
  | nil (u : Nat) : Graph.Walk G u [] u
  | cons (u k : Nat) (w : List (Nat × Nat)) (v : Nat) : k < G.deg u →
      Graph.Walk G (G.tgt u k) w v → Graph.Walk G u ((u, k) :: w) v

/-- number of moves of the positions below u; `moves N` is M -/
def Graph.moves (G : Graph) : Nat → Nat
  | 0 => 0
  | u + 1 => G.moves u + G.deg u

/-- home node of position u -/
def Graph.base (G : Graph) (u : Nat) : Nat := u + G.moves u

theorem base_succ (G : Graph) (u : Nat) : G.base (u + 1) = G.base u + 1 + G.deg u := by
  simp [Graph.base, Graph.moves]; omega

theorem base_mono (G : Graph) {u v : Nat} (h : u < v) : G.base u + 1 + G.deg u ≤ G.base v := by
  induction v with
  | zero => omega
  | succ v ih =>
    have e := base_succ G v
    by_cases c : u = v
    · subst c; omega
    · have := ih (by omega); omega

def Graph.loc (G : Graph) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if G.base (n + 1) ≤ j then n + 1 else G.loc j n

theorem loc_base (G : Graph) {u k : Nat} (hk : k ≤ G.deg u) :
    ∀ n, u ≤ n → G.loc (G.base u + k) n = u
  | 0, h => by simp [Graph.loc]; omega
  | n + 1, h => by
    unfold Graph.loc
    by_cases c : u = n + 1
    · subst c; simp
    · have := base_mono G (show u < n + 1 by omega)
      rw [if_neg (by omega)]
      exact loc_base G hk n (by omega)

theorem loc_spec (G : Graph) {j : Nat} : ∀ n, j < G.base (n + 1) →
    G.loc j n ≤ n ∧ G.base (G.loc j n) ≤ j ∧ j ≤ G.base (G.loc j n) + G.deg (G.loc j n)
  | 0, h => by
    have e := base_succ G 0
    have z : G.base 0 = 0 := rfl
    simp only [Graph.loc]; omega
  | n + 1, h => by
    unfold Graph.loc
    have e := base_succ G (n + 1)
    split
    · next c => exact ⟨Nat.le_refl _, c, by omega⟩
    · next c =>
      have q := loc_spec G n (Nat.lt_of_not_le c)
      exact ⟨Nat.le_succ_of_le q.1, q.2⟩

/-- position that owns node j -/
def Graph.own (G : Graph) (j : Nat) : Nat := G.loc j (G.N - 1)

def Graph.code (G : Graph) : Code where
  J := G.base G.N
  home := fun j => decide (j = G.base (G.own j))
  goal := fun j => G.base (G.tgt (G.own j) (j - G.base (G.own j) - 1))

theorem own_base (G : Graph) {u k : Nat} (hu : u < G.N) (hk : k ≤ G.deg u) :
    G.own (G.base u + k) = u := loc_base G hk _ (by omega)

theorem own_spec (G : Graph) (V : G.Valid) {j : Nat} (h : j < G.base G.N) :
    ∃ u k, u < G.N ∧ k ≤ G.deg u ∧ j = G.base u + k ∧ G.own j = u := by
  have p := V.pos
  have h' : j < G.base (G.N - 1 + 1) := by
    have : G.N - 1 + 1 = G.N := by omega
    rw [this]; exact h
  have ⟨a, b, c⟩ := loc_spec G (G.N - 1) h'
  exact ⟨G.loc j (G.N - 1), j - G.base (G.loc j (G.N - 1)), by omega, by omega, by omega, rfl⟩

theorem base_lt (G : Graph) {u k : Nat} (hu : u < G.N) (hk : k ≤ G.deg u) :
    G.base u + k < G.base G.N := by
  have := base_mono G hu; omega

theorem home_base (G : Graph) {u : Nat} (hu : u < G.N) : G.code.home (G.base u) = true := by
  have := own_base G hu (Nat.zero_le _)
  simp only [Nat.add_zero] at this
  simp [Graph.code, this]

theorem home_exit (G : Graph) {u k : Nat} (hu : u < G.N) (hk : k < G.deg u) :
    G.code.home (G.base u + k + 1) = false := by
  have := own_base G hu (show k + 1 ≤ G.deg u by omega)
  rw [← Nat.add_assoc] at this
  simp [Graph.code, this]; omega

theorem goal_exit (G : Graph) {u k : Nat} (hu : u < G.N) (hk : k < G.deg u) :
    G.code.goal (G.base u + k + 1) = G.base (G.tgt u k) := by
  have := own_base G hu (show k + 1 ≤ G.deg u by omega)
  rw [← Nat.add_assoc] at this
  have e : G.base u + k + 1 - G.base u - 1 = k := by omega
  simp [Graph.code, this, e]

/-- every node that is not a home is the start of exactly one move -/
theorem exit_spec (G : Graph) (V : G.Valid) {j : Nat} (h : j < G.base G.N)
    (e : G.code.home j = false) :
    ∃ u k, u < G.N ∧ k < G.deg u ∧ j = G.base u + k + 1 ∧ G.own j = u := by
  obtain ⟨u, k, hu, hk, hj, ho⟩ := own_spec G V h
  cases k with
  | zero =>
    rw [hj, Nat.add_zero, home_base G hu] at e
    exact Bool.noConfusion e
  | succ k => exact ⟨u, k, hu, by omega, by omega, ho⟩

theorem code_valid (G : Graph) (V : G.Valid) : G.code.Valid where
  pos := by
    have := base_mono G V.pos
    show 0 < G.base G.N
    omega
  first := home_base G V.pos
  goal_lt := by
    intro j h e
    obtain ⟨u, k, hu, hk, rfl, _⟩ := exit_spec G V h e
    rw [goal_exit G hu hk]
    exact base_lt G (V.tgt_lt u hu k hk) (Nat.zero_le _)
  goal_home := by
    intro j h e
    obtain ⟨u, k, hu, hk, rfl, _⟩ := exit_spec G V h e
    rw [goal_exit G hu hk]
    exact home_base G (V.tgt_lt u hu k hk)

/-! ## The maze of a graph and its plays -/

/-- start cell of position u -/
def Graph.start (G : Graph) (u : Nat) : Cell := ⟨G.base u + 1, 1, G.base u + 1⟩

/-- gate cell of the move a = (u, k) -/
def Graph.gate (G : Graph) (a : Nat × Nat) : Cell :=
  ⟨G.base (G.tgt a.1 a.2) + 1, 2 * (G.base a.1 + a.2 + 1) + 2, G.base (G.tgt a.1 a.2) + 1⟩

/-- name of the position that is written at a cell -/
def Graph.place (G : Graph) (c : Cell) : Nat :=
  if c.y = 1 then G.own (c.z - 1)
  else if c.y = 2 * G.base G.N + 2 then G.own (c.x - 1)
  else G.own ((c.y - 2) / 2)

/-- the tilt d in the cell c shows the move a -/
def Graph.Shown (G : Graph) (a : Nat × Nat) (c : Cell) (d : Tilt) : Prop :=
  (d = .yp ∨ d = .ym) ∧ a.1 < G.N ∧ a.2 < G.deg a.1 ∧ c = G.gate a

/-- plays of the ball with the list of shown moves -/
inductive Graph.Play (G : Graph) : Cell → List (Nat × Nat) → Cell → Prop
  | rest (c : Cell) : Graph.Play G c [] c
  | silent (d : Tilt) (c c' e : Cell) (w : List (Nat × Nat)) :
      Rolls G.code.Open d c c' → (¬ ∃ a, G.Shown a c d) → Graph.Play G c' w e →
      Graph.Play G c w e
  | shown (d : Tilt) (a : Nat × Nat) (c c' e : Cell) (w : List (Nat × Nat)) :
      Rolls G.code.Open d c c' → G.Shown a c d → Graph.Play G c' w e →
      Graph.Play G c (a :: w) e

theorem play_append {G : Graph} {a b c : Cell} {v w : List (Nat × Nat)}
    (h : G.Play a v b) (k : G.Play b w c) : G.Play a (v ++ w) c := by
  induction h with
  | rest => exact k
  | silent d c c' e w r s _ ih => exact Graph.Play.silent d _ _ _ _ r s (ih k)
  | shown d a c c' e w r s _ ih => exact Graph.Play.shown d a _ _ _ _ r s (ih k)

/-- position of a rest place -/
def Graph.pos (G : Graph) : Rest → Nat
  | .node j | .step j | .high j | .lift j | .turn j | .join j => G.own j

theorem place_cell (G : Graph) (r : Rest) (h : G.code.Ok r) :
    G.place (G.code.cell r) = G.pos r := by
  have e : G.code.J = G.base G.N := rfl
  cases r with
  | node j => simp [Graph.place, Code.cell, Graph.pos]
  | step j => simp [Graph.place, Code.cell, Graph.pos]
  | high j => simp [Graph.place, Code.cell, Graph.pos, e]
  | lift j =>
    have := h.1
    have q : ¬ (2 * j + 2 = 2 * G.base G.N + 2) := by omega
    simp only [Graph.place, Code.cell, Graph.pos]
    rw [if_neg (by omega), if_neg q]; congr 1; omega
  | turn j =>
    have := h.1
    have q : ¬ (2 * j + 2 = 2 * G.base G.N + 2) := by omega
    simp only [Graph.place, Code.cell, Graph.pos]
    rw [if_neg (by omega), if_neg q]; congr 1; omega
  | join j =>
    have := h.1
    have q : ¬ (2 * j + 2 = 2 * G.base G.N + 2) := by omega
    simp only [Graph.place, Code.cell, Graph.pos]
    rw [if_neg (by omega), if_neg q]; congr 1; omega

theorem gate_cell (G : Graph) {u k : Nat} (hu : u < G.N) (hk : k < G.deg u) :
    G.gate (u, k) = G.code.cell (.join (G.base u + k + 1)) := by
  simp only [Graph.gate, Code.cell, goal_exit G hu hk]

/-- a tilt shows a move only from the gate of that move -/
theorem shown_only {G : Graph} (V : G.Valid) {r : Rest} {d : Tilt} {a : Nat × Nat}
    (h : G.code.Ok r) (s : G.Shown a (G.code.cell r) d) :
    r = .join (G.base a.1 + a.2 + 1) := by
  obtain ⟨_, hu, hk, hc⟩ := s
  have CV := code_valid G V
  have hc' : G.code.cell r = G.code.cell (.join (G.base a.1 + a.2 + 1)) := by
    rw [hc]; exact gate_cell G hu hk
  have lt : G.base a.1 + a.2 + 1 < G.code.J := base_lt G hu (show a.2 + 1 ≤ _ by omega)
  have he := home_exit G hu hk
  generalize G.base a.1 + a.2 + 1 = i at *
  cases r with
  | node j => simp [Code.cell] at hc'
  | step j => simp [Code.cell] at hc'
  | high j => simp [Code.cell] at hc'; omega
  | lift j =>
    have := goal_ne CV h.1 h.2
    simp [Code.cell] at hc'
    obtain ⟨p, q, _⟩ := hc'
    have q' : j = i := by omega
    rw [q'] at p this; omega
  | turn j =>
    have := goal_ne CV h.1 h.2
    simp [Code.cell] at hc'
    obtain ⟨p, q, s⟩ := hc'
    omega
  | join j =>
    simp [Code.cell] at hc'
    have q : j = i := by omega
    rw [q]

theorem own_step (G : Graph) (V : G.Valid) {j : Nat} (h : j + 1 < G.base G.N)
    (e : G.code.home (j + 1) = false) : G.own (j + 1) = G.own j := by
  obtain ⟨u, k, hu, hk, hj, ho⟩ := exit_spec G V h e
  have : j = G.base u + k := by omega
  rw [ho, this, own_base G hu (by omega)]

/-- one roll from a rest place: either silent, and the position stays, or it shows one move
    of the present position and the position becomes the goal of that move. -/
theorem roll_sound (G : Graph) (V : G.Valid) (r : Rest) (h : G.code.Ok r) (d : Tilt) (q : Cell)
    (hr : Rolls G.code.Open d (G.code.cell r) q) :
    ∃ r', G.code.Ok r' ∧ q = G.code.cell r' ∧
      (((¬ ∃ a, G.Shown a (G.code.cell r) d) ∧ G.pos r' = G.pos r) ∨
       (∃ a, G.Shown a (G.code.cell r) d ∧ a.1 = G.pos r ∧ G.pos r' = G.tgt a.1 a.2)) := by
  have CV := code_valid G V
  have hq := rolls_unique hr (rolls_move CV d r h)
  refine ⟨G.code.move d r, ok_move CV d r h, hq, ?_⟩
  by_cases s : ∃ a, G.Shown a (G.code.cell r) d
  · right
    obtain ⟨a, sa⟩ := s
    refine ⟨a, sa, ?_⟩
    have e := shown_only V h sa
    obtain ⟨hd, hu, hk, _⟩ := sa
    subst e
    have hb := own_base G (V.tgt_lt _ hu _ hk) (Nat.zero_le _)
    rw [Nat.add_zero] at hb
    refine ⟨?_, ?_⟩
    · have := own_base G hu (show a.2 + 1 ≤ G.deg a.1 by omega)
      rw [← Nat.add_assoc] at this
      exact this.symm
    · rcases hd with rfl | rfl <;>
        simp only [Code.move, Graph.pos, goal_exit G hu hk, hb]
  · left
    refine ⟨s, ?_⟩
    cases r with
    | node j =>
      have h' : j < G.base G.N := h
      cases d <;> simp only [Code.move] <;> (try split) <;> simp only [Graph.pos]
      next c =>
      have p := exit_pos CV c
      have := own_step G V (j := j - 1) (by omega) (by
        have : j - 1 + 1 = j := by omega
        rw [this]; exact c)
      rw [← this]; congr 1; omega
    | step j =>
      have := own_step G V h.1 h.2
      cases d <;> simp only [Code.move, Graph.pos, this]
    | high j => cases d <;> simp only [Code.move, Graph.pos]
    | lift j => cases d <;> simp only [Code.move] <;> (try split) <;> simp only [Graph.pos]
    | turn j => cases d <;> simp only [Code.move] <;> (try split) <;> simp only [Graph.pos]
    | join j =>
      obtain ⟨u, k, hu, hk, hj, _⟩ := exit_spec G V h.1 h.2
      have sh : ∀ d, (d = .yp ∨ d = .ym) → G.Shown (u, k) (G.code.cell (.join j)) d := by
        intro d hd
        exact ⟨hd, hu, hk, by rw [gate_cell G hu hk, hj]⟩
      cases d with
      | yp => exact absurd ⟨_, sh .yp (Or.inl rfl)⟩ s
      | ym => exact absurd ⟨_, sh .ym (Or.inr rfl)⟩ s
      | xp => rfl
      | xm => rfl
      | zp => simp only [Code.move]; split <;> rfl
      | zm => simp only [Code.move]; split <;> rfl

theorem play_sound (G : Graph) (V : G.Valid) {c e : Cell} {w : List (Nat × Nat)}
    (h : G.Play c w e) : ∀ r, G.code.Ok r → c = G.code.cell r →
    ∃ r', G.code.Ok r' ∧ e = G.code.cell r' ∧ G.Walk (G.pos r) w (G.pos r') := by
  induction h with
  | rest c => intro r h e; exact ⟨r, h, e, Graph.Walk.nil _⟩
  | silent d c c' e w hr s _ ih =>
    intro r h ec
    subst ec
    obtain ⟨r1, o1, e1, h1⟩ := roll_sound G V r h d c' hr
    rcases h1 with ⟨_, p⟩ | ⟨a, sa, _⟩
    · obtain ⟨r2, o2, e2, w2⟩ := ih r1 o1 e1
      exact ⟨r2, o2, e2, by rw [← p]; exact w2⟩
    · exact absurd ⟨a, sa⟩ s
  | shown d a c c' e w hr s _ ih =>
    intro r h ec
    subst ec
    obtain ⟨r1, o1, e1, h1⟩ := roll_sound G V r h d c' hr
    rcases h1 with ⟨n, _⟩ | ⟨b, sb, p1, p2⟩
    · exact absurd ⟨a, s⟩ n
    · have ab : a = b := by
        have x := shown_only V h s
        have y := shown_only V h sb
        have z : G.base a.1 + a.2 + 1 = G.base b.1 + b.2 + 1 := by
          rw [x] at y; injection y
        have a1 := own_base G s.2.1 (Nat.le_of_lt s.2.2.1)
        have b1 := own_base G sb.2.1 (Nat.le_of_lt sb.2.2.1)
        have z' : G.base a.1 + a.2 = G.base b.1 + b.2 := by omega
        rw [z', b1] at a1
        have a2 : a.2 = b.2 := by rw [a1] at z'; omega
        exact Prod.ext a1.symm a2
      subst ab
      obtain ⟨r2, o2, e2, w2⟩ := ih r1 o1 e1
      refine ⟨r2, o2, e2, ?_⟩
      have : a = (G.pos r, a.2) := Prod.ext p1 rfl
      rw [this]
      refine Graph.Walk.cons _ _ _ _ (by rw [← p1]; exact s.2.2.1) ?_
      rw [← p1, ← p2]; exact w2

/-! ## The player can always do each move of the present position -/

/-- a silent roll of the table -/
theorem quiet {G : Graph} (V : G.Valid) {r r' : Rest} {e : Cell} {w : List (Nat × Nat)} (d : Tilt)
    (h : G.code.Ok r) (m : G.code.move d r = r')
    (n : (∀ j, r ≠ .join j) ∨ (d ≠ .yp ∧ d ≠ .ym))
    (k : G.Play (G.code.cell r') w e) : G.Play (G.code.cell r) w e := by
  refine Graph.Play.silent d _ _ _ _ (rolls_move (code_valid G V) d r h) ?_ (by rw [m]; exact k)
  rintro ⟨a, sa⟩
  rcases n with n | n
  · exact n _ (shown_only V h sa)
  · rcases sa.1 with e | e
    · exact n.1 e
    · exact n.2 e

/-- from every node of a position the ball can go down the stairs to the home node -/
theorem stairs_down (G : Graph) (V : G.Valid) {u : Nat} (hu : u < G.N) :
    ∀ k, k ≤ G.deg u → G.Play (G.code.cell (.node (G.base u + k))) [] (G.start u)
  | 0, _ => Graph.Play.rest _
  | k + 1, hk => by
    have hh := home_exit G hu (show k < G.deg u by omega)
    have lt : G.base u + k + 1 < G.base G.N := base_lt G hu hk
    have o1 : G.code.Ok (.node (G.base u + (k + 1))) := lt
    have o2 : G.code.Ok (.step (G.base u + k)) := ⟨lt, hh⟩
    refine quiet V .zm o1 (r' := .step (G.base u + k)) ?_ (Or.inl (by simp)) ?_
    · show (if G.code.home (G.base u + k + 1) = false then Rest.step (G.base u + k + 1 - 1) else _) = _
      rw [if_pos hh]; rfl
    · exact quiet V .xm o2 rfl (Or.inl (by simp)) (stairs_down G V hu k (by omega))

theorem stairs_up (G : Graph) (V : G.Valid) {u : Nat} (hu : u < G.N) :
    ∀ k, k ≤ G.deg u → G.Play (G.start u) [] (G.code.cell (.node (G.base u + k)))
  | 0, _ => Graph.Play.rest _
  | k + 1, hk => by
    have hh := home_exit G hu (show k < G.deg u by omega)
    have lt : G.base u + k + 1 < G.base G.N := base_lt G hu hk
    have o1 : G.code.Ok (.node (G.base u + k)) := Nat.lt_of_succ_lt lt
    have o2 : G.code.Ok (.step (G.base u + k)) := ⟨lt, hh⟩
    have a : G.Play (G.code.cell (.node (G.base u + k))) []
        (G.code.cell (.node (G.base u + (k + 1)))) := by
      refine quiet V .xp o1 (r' := .step (G.base u + k)) ?_ (Or.inl (by simp)) ?_
      · simp only [Code.move]; exact if_pos ⟨lt, hh⟩
      · exact quiet V .zp o2 rfl (Or.inl (by simp)) (Graph.Play.rest _)
    exact play_append (stairs_up G V hu k (by omega)) a

/-- from every rest place the ball can return to the home node of its position,
    and no move is shown on the way. -/
theorem go_home (G : Graph) (V : G.Valid) (r : Rest) (h : G.code.Ok r) :
    G.Play (G.code.cell r) [] (G.start (G.pos r)) ∧ G.pos r < G.N := by
  have node : ∀ j, j < G.base G.N →
      G.Play (G.code.cell (.node j)) [] (G.start (G.own j)) ∧ G.own j < G.N := by
    intro j hj
    obtain ⟨u, k, hu, hk, e, o⟩ := own_spec G V hj
    rw [o]; subst e
    exact ⟨stairs_down G V hu k hk, hu⟩
  have CV := code_valid G V
  have lift : ∀ j, j < G.base G.N → G.code.home j = false →
      G.Play (G.code.cell (.lift j)) [] (G.start (G.own j)) := fun j a b =>
    quiet V .ym (r := .lift j) ⟨a, b⟩ rfl (Or.inl (by simp)) (node j a).1
  have turn : ∀ j, j < G.base G.N → G.code.home j = false →
      G.Play (G.code.cell (.turn j)) [] (G.start (G.own j)) := by
    intro j a b
    have ne := goal_ne CV a b
    by_cases c : G.code.goal j < j
    · exact quiet V .xp (r := .turn j) ⟨a, b⟩ (if_pos c) (Or.inl (by simp)) (lift j a b)
    · exact quiet V .xm (r := .turn j) ⟨a, b⟩ (if_pos (by omega)) (Or.inl (by simp)) (lift j a b)
  cases r with
  | node j => exact node j h
  | step j =>
    have h1 : j < G.base G.N := Nat.lt_of_succ_lt h.1
    exact ⟨quiet V .xm h rfl (Or.inl (by simp)) (node j h1).1, (node j h1).2⟩
  | high j => exact ⟨quiet V .ym h rfl (Or.inl (by simp)) (node j h.1).1, (node j h.1).2⟩
  | lift j => exact ⟨lift j h.1 h.2, (node j h.1).2⟩
  | turn j => exact ⟨turn j h.1 h.2, (node j h.1).2⟩
  | join j =>
    refine ⟨?_, (node j h.1).2⟩
    have ne := goal_ne CV h.1 h.2
    by_cases c : G.code.goal j < j
    · exact quiet V .zp h (if_pos c) (Or.inr (by decide)) (turn j h.1 h.2)
    · exact quiet V .zm h (if_pos (by omega)) (Or.inr (by decide)) (turn j h.1 h.2)

/-- from the home node of u each move of u can be done, and exactly that move is shown. -/
theorem do_move (G : Graph) (V : G.Valid) {u k : Nat} (hu : u < G.N) (hk : k < G.deg u) :
    G.Play (G.start u) [(u, k)] (G.start (G.tgt u k)) := by
  have CV := code_valid G V
  have up := stairs_up G V hu (k + 1) (by omega)
  have hh := home_exit G hu hk
  have hg := goal_exit G hu hk
  have lt : G.base u + k + 1 < G.base G.N := base_lt G hu (show k + 1 ≤ _ by omega)
  have ok : G.code.Ok (.lift (G.base u + k + 1)) := ⟨lt, hh⟩
  have ne := goal_ne CV lt hh
  have last : G.Play (G.code.cell (.join (G.base u + k + 1))) [(u, k)] (G.start (G.tgt u k)) := by
    refine Graph.Play.shown .ym (u, k) _ _ _ _ (rolls_move CV .ym (.join (G.base u + k + 1)) ok)
      ⟨Or.inr rfl, hu, hk, (gate_cell G hu hk).symm⟩ ?_
    have : G.code.cell (G.code.move .ym (.join (G.base u + k + 1))) = G.start (G.tgt u k) := by
      simp only [Code.move, hg]; rfl
    rw [this]; exact Graph.Play.rest _
  have t : G.Play (G.code.cell (.turn (G.base u + k + 1))) [(u, k)] (G.start (G.tgt u k)) := by
    by_cases c : G.base u + k + 1 < G.code.goal (G.base u + k + 1)
    · exact quiet V .zp (r := .turn _) ok (if_pos c) (Or.inl (by simp)) last
    · exact quiet V .zm (r := .turn _) ok (if_pos (by omega)) (Or.inl (by simp)) last
  have l : G.Play (G.code.cell (.lift (G.base u + k + 1))) [(u, k)] (G.start (G.tgt u k)) := by
    by_cases c : G.base u + k + 1 < G.code.goal (G.base u + k + 1)
    · exact quiet V .xp (r := .lift _) ok (if_pos c) (Or.inl (by simp)) t
    · exact quiet V .xm (r := .lift _) ok (if_pos (by omega)) (Or.inl (by simp)) t
  have n : G.Play (G.code.cell (.node (G.base u + (k + 1)))) [(u, k)] (G.start (G.tgt u k)) :=
    quiet V .yp (r := .node (G.base u + k + 1)) lt (if_pos hh) (Or.inl (by simp)) l
  exact play_append up n

/-! ## Main theorems -/

/-- Exactness. From the start cell of position u the ball can be tilted so that the list of
    shown moves is w and the ball ends at position v, if and only if w is a walk of the graph
    from u to v. -/
theorem exact (G : Graph) (V : G.Valid) (u : Nat) (hu : u < G.N) (w : List (Nat × Nat)) (v : Nat) :
    (∃ c, G.Play (G.start u) w c ∧ G.place c = v) ↔ G.Walk u w v := by
  have os : G.own (G.base u) = u := own_base G hu (Nat.zero_le _)
  constructor
  · rintro ⟨c, p, hc⟩
    obtain ⟨r, o, e, k⟩ := play_sound G V p (.node (G.base u)) (base_lt G hu (Nat.zero_le _)) rfl
    have : G.pos (.node (G.base u)) = u := os
    rw [this] at k
    rw [← hc, e, place_cell G r o]; exact k
  · intro k
    have : G.Play (G.start u) w (G.start v) ∧ v < G.N := by
      induction k with
      | nil u => exact ⟨Graph.Play.rest _, hu⟩
      | cons u k w v hk _ ih =>
        have t := V.tgt_lt u hu k hk
        have q := ih t (own_base G t (Nat.zero_le _))
        exact ⟨play_append (do_move G V hu hk) q.1, q.2⟩
    exact ⟨_, this.1, by
      have a := place_cell G (.node (G.base v)) (base_lt G this.2 (Nat.zero_le _))
      have b : G.own (G.base v) = v := own_base G this.2 (Nat.zero_le _)
      exact a.trans b⟩

/-- No hidden dead end. Wherever the ball rests after a play, every move of the present
    position can still be done, and nothing else is shown first. -/
theorem never_stuck (G : Graph) (V : G.Valid) (u : Nat) (hu : u < G.N) (w : List (Nat × Nat))
    (c : Cell) (h : G.Play (G.start u) w c) :
    G.place c < G.N ∧ ∀ k, k < G.deg (G.place c) →
      G.Play c [(G.place c, k)] (G.start (G.tgt (G.place c) k)) := by
  obtain ⟨r, o, e, _⟩ := play_sound G V h (.node (G.base u)) (base_lt G hu (Nat.zero_le _)) rfl
  subst e
  rw [place_cell G r o]
  have g := go_home G V r o
  exact ⟨g.2, fun k hk => play_append g.1 (do_move G V g.2 hk)⟩

/-- Exactness from every later rest place, not only from the start. -/
theorem exact_later (G : Graph) (V : G.Valid) (u : Nat) (hu : u < G.N) (w w' : List (Nat × Nat))
    (c : Cell) (h : G.Play (G.start u) w c) (v : Nat) :
    (∃ e, G.Play c w' e ∧ G.place e = v) ↔ G.Walk (G.place c) w' v := by
  obtain ⟨r, o, e, _⟩ := play_sound G V h (.node (G.base u)) (base_lt G hu (Nat.zero_le _)) rfl
  subst e
  have g := go_home G V r o
  rw [place_cell G r o, ← exact G V _ g.2]
  constructor
  · rintro ⟨e, p, q⟩
    obtain ⟨r', o', e', k⟩ := play_sound G V p r o rfl
    have := (exact G V _ g.2 w' (G.pos r')).2 k
    obtain ⟨f, a, b⟩ := this
    exact ⟨f, a, by rw [b, ← q, e', place_cell G r' o']⟩
  · rintro ⟨e, p, q⟩
    exact ⟨e, play_append g.1 p, q⟩

/-- Every tilt has exactly one result in every rest cell that occurs. -/
theorem one_result (G : Graph) (V : G.Valid) (u : Nat) (hu : u < G.N) (w : List (Nat × Nat))
    (c : Cell) (h : G.Play (G.start u) w c) (d : Tilt) :
    ∃ q, Rolls G.code.Open d c q ∧ ∀ q', Rolls G.code.Open d c q' → q' = q := by
  obtain ⟨r, o, e, _⟩ := play_sound G V h (.node (G.base u)) (base_lt G hu (Nat.zero_le _)) rfl
  subst e
  have k := rolls_move (code_valid G V) d r o
  exact ⟨_, k, fun q' h' => rolls_unique h' k⟩

/-! ## Size -/

theorem base_total (G : Graph) : G.base G.N = G.N + G.moves G.N := rfl

/-- All cells on which the ball can ever rest: 6 (N + M) entries, N positions, M moves. -/
def Graph.rests (G : Graph) : List Cell :=
  (List.range (G.base G.N)).bind fun j =>
    [G.code.cell (.node j), G.code.cell (.step j), G.code.cell (.high j),
     G.code.cell (.lift j), G.code.cell (.turn j), G.code.cell (.join j)]

theorem rests_length (G : Graph) : G.rests.length = 6 * (G.N + G.moves G.N) := by
  have : ∀ l : List Nat, (l.bind fun j =>
    [G.code.cell (.node j), G.code.cell (.step j), G.code.cell (.high j),
     G.code.cell (.lift j), G.code.cell (.turn j), G.code.cell (.join j)]).length = 6 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.bind_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  unfold Graph.rests
  rw [this, List.length_range, base_total]

theorem rests_all (G : Graph) (V : G.Valid) (u : Nat) (hu : u < G.N) (w : List (Nat × Nat))
    (c : Cell) (h : G.Play (G.start u) w c) : c ∈ G.rests := by
  obtain ⟨r, o, e, _⟩ := play_sound G V h (.node (G.base u)) (base_lt G hu (Nat.zero_le _)) rfl
  subst e
  unfold Graph.rests
  rw [List.mem_bind]
  cases r with
  | node j => exact ⟨j, List.mem_range.2 o, by simp⟩
  | step j => exact ⟨j, List.mem_range.2 (Nat.lt_of_succ_lt o.1), by simp⟩
  | high j => exact ⟨j, List.mem_range.2 o.1, by simp⟩
  | lift j => exact ⟨j, List.mem_range.2 o.1, by simp⟩
  | turn j => exact ⟨j, List.mem_range.2 o.1, by simp⟩
  | join j => exact ⟨j, List.mem_range.2 o.1, by simp⟩

/-- All open cells lie inside a box with sides S, 2 S + 2 and S, where S = N + M. -/
theorem in_box (G : Graph) (V : G.Valid) (c : Cell) (h : G.code.Open c) :
    1 ≤ c.x ∧ c.x ≤ G.N + G.moves G.N ∧ 1 ≤ c.y ∧ c.y ≤ 2 * (G.N + G.moves G.N) + 2 ∧
    1 ≤ c.z ∧ c.z ≤ G.N + G.moves G.N := by
  have CV := code_valid G V
  have e : G.code.J = G.N + G.moves G.N := rfl
  rcases h with ⟨j, a, b, c, d, f⟩ | ⟨j, a, b, c, d, f⟩ | ⟨j, a, b, c, d⟩
  · have := top_le G.code a
    omega
  · omega
  · have := CV.goal_lt j a b
    rcases d with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> unfold Btw at d2 <;> omega

end OneBallTilt

#print axioms OneBallTilt.exact
#print axioms OneBallTilt.exact_later
#print axioms OneBallTilt.never_stuck
#print axioms OneBallTilt.one_result
#print axioms OneBallTilt.rests_all
#print axioms OneBallTilt.rests_length
#print axioms OneBallTilt.in_box
