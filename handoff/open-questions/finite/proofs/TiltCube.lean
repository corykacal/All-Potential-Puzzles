-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# The tilt cube

Three boards lie on three faces of a cube that meet at a corner. Each holds one
ball, and all three balls answer to the same tips of the cube. This file states
the coupling between the balls for every three boards, whatever their walls, and
then checks small cubes completely.

A tip puts a new side underneath. While side `d` gives way to side `e`, a ball
whose board ends level stays where it is, a ball whose board was level makes one
clean run toward `e`, and the third ball rolls toward `e` but falls into the
first opening on side `d`. A deep lean is the same motion, set back afterwards. A
light lean is too gentle for the ball on the level board, so it moves only the
third ball. See research/puzzles/tilt_cube.md and classics/tiltcube/tiltcube.js.
-/

namespace TiltCube

/-- A side of the cube: one of three axes and a sign. -/
structure Side where
  axis : Fin 3
  up : Bool
deriving DecidableEq

/-- A board tells, for each side and cell, the neighbor toward that side, or
`none` when a wall is in the way. -/
abbrev Board (C : Type) := Side → C → Option C

variable {C : Type}

/-- One clean run toward side `e`. -/
inductive Slide (B : Board C) (e : Side) : C → C → Prop
  | stop {c} : B e c = none → Slide B e c c
  | go {c c₁ c'} : B e c = some c₁ → Slide B e c₁ c' → Slide B e c c'

/-- The run while the pull swings from `d` to `e` within the board. The ball falls
toward `d` whenever it can and otherwise rolls toward `e`. -/
inductive Swing (B : Board C) (d e : Side) : C → C → Prop
  | stop {c} : B d c = none → B e c = none → Swing B d e c c
  | fall {c c₁ c'} : B d c = some c₁ → Swing B d e c₁ c' → Swing B d e c c'
  | roll {c c₁ c'} : B d c = none → B e c = some c₁ → Swing B d e c₁ c' → Swing B d e c c'

/-- What happens to ball `a`, whose board is level when a side of axis `a` is
underneath, while side `d` gives way to side `e`. -/
def Pull (B : Board C) (a : Fin 3) (d e : Side) (c c' : C) : Prop :=
  if e.axis = a then c' = c else if d.axis = a then Slide B e c c' else Swing B d e c c'

/-- The side underneath and the cell of each ball. -/
structure Pos (C : Type) where
  side : Side
  ball : Fin 3 → C

inductive Kind
  | tip | deep | light
deriving DecidableEq

structure Move where
  kind : Kind
  to : Side

/-- One move from a position to another. -/
def Step (B : Fin 3 → Board C) (s : Pos C) (m : Move) (t : Pos C) : Prop :=
  s.side.axis ≠ m.to.axis ∧
  match m.kind with
  | .tip => t.side = m.to ∧ ∀ a, Pull (B a) a s.side m.to (s.ball a) (t.ball a)
  | .deep => t.side = s.side ∧ ∀ a, Pull (B a) a s.side m.to (s.ball a) (t.ball a)
  | .light => t.side = s.side ∧ ∀ a, if s.side.axis = a then t.ball a = s.ball a
      else Pull (B a) a s.side m.to (s.ball a) (t.ball a)

/-- A play, with the condition `I` holding at every position on the way. -/
inductive Play (B : Fin 3 → Board C) (I : Pos C → Prop) : Pos C → List Move → Pos C → Prop
  | nil {s} : I s → Play B I s [] s
  | cons {s m t w u} : I s → Step B s m t → Play B I t w u → Play B I s (m :: w) u

/-- Every ball lies still: it is on a level board or has a wall underneath. -/
def Settled (B : Fin 3 → Board C) (s : Pos C) : Prop :=
  ∀ a, s.side.axis ≠ a → B a s.side (s.ball a) = none

/-- All three balls are on their targets. -/
def Home (h : Fin 3 → C) (s : Pos C) : Prop := ∀ a, s.ball a = h a

/-! ## Each move, ball by ball -/

theorem slide_end {B : Board C} {e : Side} {c c' : C} (h : Slide B e c c') : B e c' = none := by
  induction h with
  | stop h => exact h
  | go _ _ ih => exact ih

theorem swing_end {B : Board C} {d e : Side} {c c' : C} (h : Swing B d e c c') :
    B d c' = none ∧ B e c' = none := by
  induction h with
  | stop h h' => exact ⟨h, h'⟩
  | fall _ _ ih => exact ih
  | roll _ _ _ ih => exact ih

theorem slide_still {B : Board C} {e : Side} {c c' : C} (w : B e c = none) (h : Slide B e c c') :
    c' = c := by
  cases h with
  | stop _ => rfl
  | go h _ => rw [w] at h; cases h

theorem swing_still {B : Board C} {d e : Side} {c c' : C} (w : B d c = none) (w' : B e c = none)
    (h : Swing B d e c c') : c' = c := by
  cases h with
  | stop _ _ => rfl
  | fall h _ => rw [w] at h; cases h
  | roll _ h _ => rw [w'] at h; cases h

/-- After a pull the ball has a wall toward the new side, unless its board is level. -/
theorem pull_end {B : Board C} {a : Fin 3} {d e : Side} {c c' : C} (h : Pull B a d e c c')
    (ne : e.axis ≠ a) : B e c' = none := by
  unfold Pull at h
  rw [if_neg ne] at h
  split at h
  · exact slide_end h
  · exact (swing_end h).2

/-- A ball with walls on both sides, or on a level board, does not move. -/
theorem pull_still {B : Board C} {a : Fin 3} {d e : Side} {c c' : C} (h : Pull B a d e c c')
    (w : d.axis ≠ a → B d c = none) (w' : e.axis ≠ a → B e c = none) : c' = c := by
  unfold Pull at h
  split at h
  · exact h
  · rename_i he
    split at h
    · exact slide_still (w' he) h
    · rename_i hd
      exact swing_still (w hd) (w' he) h

/-- Every move leaves the balls settled. -/
theorem step_settled {B : Fin 3 → Board C} {s t : Pos C} {m : Move} (hs : Settled B s)
    (h : Step B s m t) : Settled B t := by
  obtain ⟨k, e⟩ := m
  obtain ⟨hax, h⟩ := h
  have deep : ∀ a, s.side.axis ≠ a → Pull (B a) a s.side e (s.ball a) (t.ball a) →
      B a s.side (t.ball a) = none := by
    intro a ha p
    unfold Pull at p
    split at p
    · rw [p]; exact hs a ha
    · rw [if_neg ha] at p; exact (swing_end p).1
  cases k with
  | tip =>
    obtain ⟨h1, h2⟩ := h
    intro a ha
    rw [h1] at ha ⊢
    exact pull_end (h2 a) ha
  | deep =>
    obtain ⟨h1, h2⟩ := h
    intro a ha
    rw [h1] at ha ⊢
    exact deep a ha (h2 a)
  | light =>
    obtain ⟨h1, h2⟩ := h
    intro a ha
    rw [h1] at ha ⊢
    have := h2 a
    rw [if_neg ha] at this
    exact deep a ha this

theorem play_settled {B : Fin 3 → Board C} {I : Pos C → Prop} {s t : Pos C} {w : List Move}
    (p : Play B I s w t) (hs : Settled B s) : Settled B t := by
  induction p with
  | nil _ => exact hs
  | cons _ h _ ih => exact ih (step_settled hs h)

/-! ## The coupling -/

/-- No tip moves all three balls: the ball of the axis that the cube is tipped
onto stays where it was. -/
theorem tip_spares_one {B : Fin 3 → Board C} {s t : Pos C} {e : Side}
    (h : Step B s ⟨.tip, e⟩ t) : t.ball e.axis = s.ball e.axis := by
  have := h.2.2 e.axis
  unfold Pull at this
  rwa [if_pos rfl] at this

/-- So the three balls can never arrive together. Before the last tip at least one
of them is already home. -/
theorem one_home_before {B : Fin 3 → Board C} {s t : Pos C} {e : Side} {h : Fin 3 → C}
    (st : Step B s ⟨.tip, e⟩ t) (w : Home h t) : s.ball e.axis = h e.axis := by
  rw [← tip_spares_one st]; exact w _

/-- A light lean moves only the ball whose axis is neither of the two sides. -/
theorem light_moves_one {B : Fin 3 → Board C} {s t : Pos C} {e : Side}
    (h : Step B s ⟨.light, e⟩ t) {a : Fin 3} (ha : a = s.side.axis ∨ a = e.axis) :
    t.ball a = s.ball a := by
  have := h.2.2 a
  split at this
  · exact this
  · rename_i hd
    rcases ha with ha | ha
    · exact absurd ha.symm hd
    · unfold Pull at this
      rwa [if_pos ha.symm] at this

/-- From a settled position a deep lean does exactly what tipping and tipping back
does. Deep leans change lengths and never what can be reached. -/
theorem deep_is_two_tips {B : Fin 3 → Board C} {s t : Pos C} {e : Side} (hs : Settled B s) :
    Step B s ⟨.deep, e⟩ t ↔ ∃ m, Step B s ⟨.tip, e⟩ m ∧ Step B m ⟨.tip, s.side⟩ t := by
  constructor
  · rintro ⟨hax, h1, h2⟩
    refine ⟨⟨e, t.ball⟩, ⟨hax, rfl, h2⟩, fun h => hax h.symm, h1, ?_⟩
    intro a
    show Pull (B a) a e s.side (t.ball a) (t.ball a)
    have p := h2 a
    unfold Pull at p ⊢
    by_cases hd : s.side.axis = a
    · rw [if_pos hd]
    · rw [if_neg hd]
      by_cases he : e.axis = a
      · rw [if_pos he] at p ⊢
        rw [p]; exact .stop (hs a hd)
      · rw [if_neg he, if_neg hd] at p
        rw [if_neg he]
        exact .stop (swing_end p).2 (swing_end p).1
  · rintro ⟨m, ⟨hax, h1, h2⟩, ⟨_, h3, h4⟩⟩
    refine ⟨hax, h3, fun a => ?_⟩
    have p := h2 a
    have q := h4 a
    have : t.ball a = m.ball a := by
      refine pull_still q (fun h => ?_) (fun h => ?_)
      · rw [h1] at h ⊢; exact pull_end p h
      · have hd : s.side.axis ≠ a := h
        unfold Pull at p
        split at p
        · show B a s.side (m.ball a) = none
          rw [p]; exact hs a hd
        · rw [if_neg hd] at p; exact (swing_end p).1
    rw [this]; exact p

/-- The targets on which all three balls can lie still with side `e` underneath:
both balls whose boards stand upright need a wall toward `e`. The third target is
free. -/
theorem rest_iff {B : Fin 3 → Board C} {h : Fin 3 → C} {e : Side} :
    Settled B ⟨e, h⟩ ↔ ∀ a, e.axis ≠ a → B a e (h a) = none := Iff.rfl

/-- So a triple of targets can be won only when two of them have a wall toward the
same side, on the axis of the third. -/
theorem win_needs_wall {B : Fin 3 → Board C} {I : Pos C → Prop} {s t : Pos C} {w : List Move}
    {h : Fin 3 → C} (hs : Settled B s) (p : Play B I s w t) (win : Home h t) :
    ∃ e : Side, ∀ a, e.axis ≠ a → B a e (h a) = none :=
  ⟨t.side, fun a ha => by rw [← win a]; exact play_settled p hs a ha⟩

/-! ## Counting pulls -/

/-- 1 when a move made on side `d` pulls ball `a`, otherwise 0. -/
def pulled (d : Side) (m : Move) (a : Fin 3) : Nat :=
  if m.to.axis = a then 0 else if m.kind = .light ∧ d.axis = a then 0 else 1

/-- The side underneath after a move. -/
def after (d : Side) (m : Move) : Side := if m.kind = .tip then m.to else d

/-- How many moves of a script pull ball `a`. -/
def pulls (a : Fin 3) : Side → List Move → Nat
  | _, [] => 0
  | d, m :: w => pulled d m a + pulls a (after d m) w

def lights : List Move → Nat
  | [] => 0
  | m :: w => (if m.kind = .light then 1 else 0) + lights w

theorem after_side {B : Fin 3 → Board C} {s t : Pos C} {m : Move} (h : Step B s m t) :
    t.side = after s.side m := by
  obtain ⟨k, e⟩ := m
  cases k <;> exact h.2.1

/-- A ball that is not pulled stays. -/
theorem unpulled_stays {B : Fin 3 → Board C} {s t : Pos C} {m : Move} (h : Step B s m t)
    {a : Fin 3} (z : pulled s.side m a = 0) : t.ball a = s.ball a := by
  obtain ⟨k, e⟩ := m
  unfold pulled at z
  by_cases he : e.axis = a
  · cases k with
    | light => exact light_moves_one h (.inr he.symm)
    | tip => have := h.2.2 a; unfold Pull at this; rwa [if_pos he] at this
    | deep => have := h.2.2 a; unfold Pull at this; rwa [if_pos he] at this
  · rw [if_neg he] at z
    split at z
    · rename_i hk
      obtain ⟨hk, hd⟩ := hk
      cases k with
      | light => exact light_moves_one h (.inl hd.symm)
      | tip => cases hk
      | deep => cases hk
    · cases z

theorem pulled_sum : ∀ (k : Kind) (d e : Fin 3) (u v : Bool), d ≠ e →
    pulled ⟨d, u⟩ ⟨k, ⟨e, v⟩⟩ 0 + pulled ⟨d, u⟩ ⟨k, ⟨e, v⟩⟩ 1 + pulled ⟨d, u⟩ ⟨k, ⟨e, v⟩⟩ 2
      + (if k = .light then 1 else 0) = 2 := by
  intro k d e u v
  cases k <;> revert d e <;> cases u <;> cases v <;> decide

/-- Every tip and deep lean pulls two balls and every light lean pulls one. -/
theorem pulls_sum {B : Fin 3 → Board C} {I : Pos C → Prop} {s t : Pos C} {w : List Move}
    (p : Play B I s w t) :
    pulls 0 s.side w + pulls 1 s.side w + pulls 2 s.side w + lights w = 2 * w.length := by
  induction p with
  | nil _ => rfl
  | @cons s m t w u _ h _ ih =>
    have hx := pulled_sum m.kind s.side.axis m.to.axis s.side.up m.to.up h.1
    rw [after_side h] at ih
    simp only [pulls, lights, List.length_cons]
    have : pulled s.side m 0 + pulled s.side m 1 + pulled s.side m 2
        + (if m.kind = .light then 1 else 0) = 2 := hx
    omega

/-- The half-sum bound. If bringing ball `a` home takes at least `k a` pulls, then
a win of all three takes at least half of `k 0 + k 1 + k 2` moves. -/
theorem half_sum {B : Fin 3 → Board C} {I : Pos C → Prop} {s t : Pos C} {w : List Move}
    {h : Fin 3 → C} (k : Fin 3 → Nat)
    (each : ∀ a w t, Play B I s w t → t.ball a = h a → k a ≤ pulls a s.side w)
    (p : Play B I s w t) (win : Home h t) : k 0 + k 1 + k 2 ≤ 2 * w.length := by
  have := pulls_sum p
  have h0 := each 0 w t p (win 0)
  have h1 := each 1 w t p (win 1)
  have h2 := each 2 w t p (win 2)
  omega

/-! ## Parking two balls and steering the third -/

/-- Every run on the board comes to an end. -/
def Ends (B : Board C) : Prop :=
  (∀ e c, ∃ c', Slide B e c c') ∧ ∀ d e, d.axis ≠ e.axis → ∀ c, ∃ c', Swing B d e c c'

/-- A cell of board `a` that holds its ball while only sides in `Z` are used. -/
def Holds (B : Board C) (a : Fin 3) (Z : Side → Prop) (x : C) : Prop :=
  ∀ e, Z e → e.axis ≠ a → B e x = none

/-- The moves of one ball on its own, with the cube standing only on sides in `Z`.
A light lean may go toward any side. -/
inductive Alone (B : Board C) (z : Fin 3) (Z : Side → Prop) : Side → C → Side → C → Prop
  | done {d c} : Alone B z Z d c d c
  | tip {d c e c₁ f c'} : d.axis ≠ e.axis → Z e → Pull B z d e c c₁ →
      Alone B z Z e c₁ f c' → Alone B z Z d c f c'
  | lean {d c e c₁ f c'} : d.axis ≠ e.axis → d.axis ≠ z → e.axis ≠ z → Pull B z d e c c₁ →
      Alone B z Z d c₁ f c' → Alone B z Z d c f c'

theorem pull_exists {B : Board C} (t : Ends B) (a : Fin 3) {d e : Side} (hax : d.axis ≠ e.axis)
    (c : C) : ∃ c', Pull B a d e c c' := by
  unfold Pull
  by_cases he : e.axis = a
  · exact ⟨c, by rw [if_pos he]⟩
  · by_cases hd : d.axis = a
    · obtain ⟨c', h⟩ := t.1 e c
      exact ⟨c', by rw [if_neg he, if_pos hd]; exact h⟩
    · obtain ⟨c', h⟩ := t.2 d e hax c
      exact ⟨c', by rw [if_neg he, if_neg hd]; exact h⟩

theorem third : ∀ a d e z : Fin 3, d ≠ e → d ≠ z → e ≠ z → a ≠ z → a = d ∨ a = e := by decide

/-- Any script for one ball alone lifts to the whole cube, and every ball that is
parked at a cell that holds stays there all the way. -/
theorem lift {B : Fin 3 → Board C} (ends : ∀ a, Ends (B a)) {z : Fin 3} {Z : Side → Prop}
    {d : Side} {c : C} {f : Side} {c' : C} (h : Alone (B z) z Z d c f c') :
    ∀ (s : Pos C) (K : Fin 3 → Prop), s.side = d → s.ball z = c → Z d → Settled B s →
      (∀ a, K a → a ≠ z ∧ Holds (B a) a Z (s.ball a)) →
      ∃ w t, Play B (fun p => ∀ a, K a → p.ball a = s.ball a) s w t ∧ t.side = f ∧
        t.ball z = c' ∧ Settled B t ∧ Z f := by
  induction h with
  | done =>
    intro s K hd hc hz hs _
    exact ⟨[], s, .nil (fun _ _ => rfl), hd, hc, hs, hz⟩
  | @tip d c e c₁ f c' hax hz' hp _ ih =>
    intro s K hd hc hz hs hK
    subst hd
    subst hc
    have ex : ∀ a, ∃ y, Pull (B a) a s.side e (s.ball a) y ∧ (a = z → y = c₁) := by
      intro a
      by_cases ha : a = z
      · subst ha; exact ⟨c₁, hp, fun _ => rfl⟩
      · obtain ⟨y, hy⟩ := pull_exists (ends a) a hax (s.ball a)
        exact ⟨y, hy, fun h => absurd h ha⟩
    have pick := fun a => Classical.choose_spec (ex a)
    let t : Pos C := ⟨e, fun a => Classical.choose (ex a)⟩
    have st : Step B s ⟨.tip, e⟩ t := ⟨hax, rfl, fun a => (pick a).1⟩
    have keep : ∀ a, K a → t.ball a = s.ball a := fun a ka =>
      pull_still (pick a).1 (fun h => (hK a ka).2 _ hz h) (fun h => (hK a ka).2 _ hz' h)
    obtain ⟨w, u, pl, h1, h2, h3, h4⟩ := ih t K rfl ((pick z).2 rfl) hz' (step_settled hs st)
      (fun a ka => ⟨(hK a ka).1, by rw [keep a ka]; exact (hK a ka).2⟩)
    refine ⟨⟨.tip, e⟩ :: w, u, .cons (fun _ _ => rfl) st ?_, h1, h2, h3, h4⟩
    have : (fun p : Pos C => ∀ a, K a → p.ball a = t.ball a)
        = (fun p => ∀ a, K a → p.ball a = s.ball a) := by
      funext p
      exact propext ⟨fun g a ka => (g a ka).trans (keep a ka),
        fun g a ka => (g a ka).trans (keep a ka).symm⟩
    rw [← this]; exact pl
  | @lean d c e c₁ f c' hax hdz hez hp _ ih =>
    intro s K hd hc hz hs hK
    subst hd
    subst hc
    let t : Pos C := ⟨s.side, fun a => if a = z then c₁ else s.ball a⟩
    have tz : t.ball z = c₁ := if_pos rfl
    have other : ∀ a, a ≠ z → t.ball a = s.ball a := fun a ha => if_neg ha
    have st : Step B s ⟨.light, e⟩ t := by
      refine ⟨hax, rfl, fun a => ?_⟩
      by_cases ha : a = z
      · subst ha
        rw [if_neg hdz, tz]; exact hp
      · rw [other a ha]
        split
        · rfl
        · rename_i hd
          rcases third a _ _ z hax hdz hez ha with h | h
          · exact absurd h.symm hd
          · unfold Pull; rw [if_pos h.symm]
    have keep : ∀ a, K a → t.ball a = s.ball a := fun a ka => other a (hK a ka).1
    obtain ⟨w, u, pl, h1, h2, h3, h4⟩ := ih t K rfl tz hz (step_settled hs st)
      (fun a ka => ⟨(hK a ka).1, by rw [keep a ka]; exact (hK a ka).2⟩)
    refine ⟨⟨.light, e⟩ :: w, u, .cons (fun _ _ => rfl) st ?_, h1, h2, h3, h4⟩
    have : (fun p : Pos C => ∀ a, K a → p.ball a = t.ball a)
        = (fun p => ∀ a, K a → p.ball a = s.ball a) := by
      funext p
      exact propext ⟨fun g a ka => (g a ka).trans (keep a ka),
        fun g a ka => (g a ka).trans (keep a ka).symm⟩
    rw [← this]; exact pl

/-- Parking. Suppose all three targets can be at rest with side `e` underneath, and
the target on the level board has a wall toward some side `p` of another axis. Then
with the two balls of these axes parked at home, the third ball `z` can follow
every script for it alone that stands on `e` and `p` and leans at will. Neither of
the other two ever leaves. -/
theorem park {B : Fin 3 → Board C} (ends : ∀ a, Ends (B a)) {h : Fin 3 → C} {e p : Side}
    (rest : Settled B ⟨e, h⟩) (hp : p.axis ≠ e.axis) (wall : B e.axis p (h e.axis) = none)
    {z : Fin 3} (hz : z ≠ e.axis) (hz' : z ≠ p.axis) {d f : Side} {c c' : C}
    (script : Alone (B z) z (fun q => q = e ∨ q = p) d c f c')
    {s : Pos C} (hs : Settled B s) (hd : s.side = d) (hZ : d = e ∨ d = p) (hc : s.ball z = c)
    (home : ∀ a, a ≠ z → s.ball a = h a) :
    ∃ w t, Play B (fun q => ∀ a, a ≠ z → q.ball a = h a) s w t ∧ t.side = f ∧ t.ball z = c' := by
  obtain ⟨w, t, pl, h1, h2, _, _⟩ := lift ends script s (fun a => a ≠ z) hd hc hZ hs (by
    intro a ha
    refine ⟨ha, ?_⟩
    intro q hq hqa
    rw [home a ha]
    rcases hq with rfl | rfl
    · exact rest a hqa
    · rcases third a _ _ z hp hz'.symm hz.symm ha with h | h
      · exact absurd h.symm hqa
      · rw [h]; exact wall)
  refine ⟨w, t, ?_, h1, h2⟩
  have : (fun q : Pos C => ∀ a, a ≠ z → q.ball a = h a)
      = (fun q => ∀ a, a ≠ z → q.ball a = s.ball a) := by
    funext q
    exact propext ⟨fun g a ka => (g a ka).trans (home a ka).symm,
      fun g a ka => (g a ka).trans (home a ka)⟩
  rw [this]; exact pl

/-- The sides on which a ball parked at `x` stays put. -/
def Keep (B : Board C) (a : Fin 3) (x : C) (e : Side) : Prop := e.axis = a ∨ B e x = none

/-- From every settled place on a side in `Z`, ball `a` alone can get to `x`. -/
def Sure (B : Board C) (a : Fin 3) (Z : Side → Prop) (x : C) : Prop :=
  ∀ d c, Z d → (d.axis ≠ a → B d c = none) → ∃ e, Alone B a Z d c e x

/-- One ball after another. If ball `a` gets home alone, ball `b` gets home alone on
the sides that keep `a`, and ball `z` gets home alone on the sides that keep both,
then the three targets can be won from every settled position, and no ball that has
been brought home leaves again. -/
theorem staged {B : Fin 3 → Board C} (ends : ∀ a, Ends (B a)) {h : Fin 3 → C} {a b z : Fin 3}
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (ha : Sure (B a) a (fun _ => True) (h a))
    (hb : Sure (B b) b (Keep (B a) a (h a)) (h b))
    (hz : Sure (B z) z (fun e => Keep (B a) a (h a) e ∧ Keep (B b) b (h b) e) (h z))
    {s : Pos C} (hs : Settled B s) :
    ∃ w₁ w₂ w₃ t₁ t₂ t, Play B (fun _ => True) s w₁ t₁ ∧
      Play B (fun p => p.ball a = h a) t₁ w₂ t₂ ∧
      Play B (fun p => p.ball a = h a ∧ p.ball b = h b) t₂ w₃ t ∧ Home h t := by
  have keepOf : ∀ (x : Fin 3) (t : Pos C), Settled B t → t.ball x = h x →
      Keep (B x) x (h x) t.side := by
    intro x t ht hx
    by_cases hax : t.side.axis = x
    · exact .inl hax
    · exact .inr (by rw [← hx]; exact ht x hax)
  obtain ⟨e₁, p₁⟩ := ha s.side (s.ball a) trivial (hs a)
  obtain ⟨w₁, t₁, pl₁, _, b₁, s₁, _⟩ := lift ends p₁ s (fun _ => False) rfl rfl trivial hs
    (fun _ f => f.elim)
  have k₁ := keepOf a t₁ s₁ b₁
  obtain ⟨e₂, p₂⟩ := hb t₁.side (t₁.ball b) k₁ (s₁ b)
  obtain ⟨w₂, t₂, pl₂, d₂, b₂, s₂, z₂⟩ := lift ends p₂ t₁ (fun x => x = a) rfl rfl k₁ s₁ (by
    rintro x rfl
    refine ⟨hab, fun e he hea => ?_⟩
    rw [b₁]; exact he.resolve_left hea)
  have a₂ : t₂.ball a = h a := by
    have : ∀ {s w t} {I : Pos C → Prop}, Play B I s w t → I t := by
      intro s w t I p
      induction p with
      | nil h => exact h
      | cons _ _ _ ih => exact ih
    rw [this pl₂ a rfl, b₁]
  have k₂ := keepOf b t₂ s₂ b₂
  have k₂' := keepOf a t₂ s₂ a₂
  obtain ⟨e₃, p₃⟩ := hz t₂.side (t₂.ball z) ⟨k₂', k₂⟩ (s₂ z)
  obtain ⟨w₃, t₃, pl₃, _, b₃, _, _⟩ := lift ends p₃ t₂ (fun x => x ≠ z) rfl rfl ⟨k₂', k₂⟩ s₂ (by
    intro x hx
    refine ⟨hx, fun e he hea => ?_⟩
    have : x = a ∨ x = b := by revert a b z x; decide
    rcases this with rfl | rfl
    · rw [a₂]; exact he.1.resolve_left hea
    · rw [b₂]; exact he.2.resolve_left hea)
  have mono : ∀ {I J : Pos C → Prop} {s w t}, (∀ p, I p → J p) → Play B I s w t →
      Play B J s w t := by
    intro I J s w t g p
    induction p with
    | nil h => exact .nil (g _ h)
    | cons h st _ ih => exact .cons (g _ h) st ih
  have last : ∀ {s w t} {I : Pos C → Prop}, Play B I s w t → I t := by
    intro s w t I p
    induction p with
    | nil h => exact h
    | cons _ _ _ ih => exact ih
  refine ⟨w₁, w₂, w₃, t₁, t₂, t₃, mono (fun _ _ => trivial) pl₁,
    mono (fun p g => (g a rfl).trans b₁) pl₂,
    mono (fun p g => ⟨(g a haz).trans a₂, (g b hbz).trans b₂⟩) pl₃, ?_⟩
  intro x
  by_cases hx : x = z
  · subst hx; exact b₃
  · have : x = a ∨ x = b := by revert a b z x; decide
    rcases this with rfl | rfl
    · rw [last pl₃ x hx, a₂]
    · rw [last pl₃ x hx, b₂]

end TiltCube

#print axioms TiltCube.lift
#print axioms TiltCube.park
#print axioms TiltCube.staged
#print axioms TiltCube.half_sum
#print axioms TiltCube.deep_is_two_tips
#print axioms TiltCube.win_needs_wall
#print axioms TiltCube.one_home_before
