/-!
The smallest one-way part.

Prepend `PlatesOnRods.lean` and `OneLatch.lean`.

What a puzzle player can take away. A puzzle with one-way moves needs only one ratchet, no matter
how many one-way moves it has. The smallest ratchet has three stops for one round. With two stops
the next turn of the wheel leads back, so nothing is one-way. Lift the pawl, and the puzzle can go
back to its start by the way it came.

The setting. A puzzle is a collection of positions with moves between them, and some moves may be
one-way. A machine has plates with two places each, rules on at most three parts each, and one
special part. Every plate can always go back. The special part has stops, and a relation says from
which stop it can turn to which other one. It may be a wheel, a slider or anything else. The machine
is the puzzle if it shows every position and if the following holds between any two legal states.
There is a play that changes the shown position exactly k times if and only if the puzzle has a
solution with k moves.

What is proved:

* `three_stops_enough`. A wheel with three stops turns one way only, from 0 to 1 to 2 to 0. One such
  wheel makes every finite puzzle. For at most N positions, with N at least 3, there are 4 N - 6
  plates and 2 N^2 + N - 3 rules. If the wheel may also turn back, the same machine is the puzzle
  with every move made reversible.
* `part_iff`. One copy of a part is enough for all finite puzzles if and only if the part can be
  used again. This means that it has a turn that can't be taken back, and that after this turn it
  can still get to the stop from which it came (`Again`). `one_part` gives the sizes, which are the
  same for every such part. `part_plays` says that the exact rule for the part does not matter.
* `three_stops`, `two_stops` and `wheel_again`. Such a part has at least three stops. So a wheel
  with m stops that turns one way is enough exactly when m is at least 3. `three_stop_parts` lists
  all parts with three stops that are enough. By `tooth_again` it is enough to block one of the
  turns.
* `four_places` and `square_again`. A single block that slides by whole cubes needs four places, and
  four are enough. This is why the wheel in `OneLatch.lean` has four stops.
* `closed_moves`, `no_ring` and `team_again`. A part that can't be used again is not enough. If all
  other parts of a machine can always go back, then every move that lies on a closed solution can be
  reversed. So the one-way ring of three positions is out of reach. More parts of this kind do not
  help, because a team of them is again such a part.
* `reset` and `reset_box`. Every play can be played backwards once the pawl is lifted, with the same
  number of moves. All hidden parts come back too.
* `one_ratchet_box`. The solid box of `OneLatch.lean` has 3 N^2 + 4 N - 8 parts. Let one ratchet with
  three stops lead its latch plate and its button plate. Then the box is every puzzle with at most N
  positions, each with its own setting of the switch plates.
* `one_ratchet` puts the main points into one statement.

How it works. There are two rows of plates with one plate for every position. At stop 0 the left row
is read, and only one of its plates is on. At stop 1 the right row is read, and only one of its
plates is on. At stop 2 both rows are equal. To move from u to v, turn on v in the right row and
turn u off there. The rules allow this only if the puzzle has this move. Then turn the wheel from 0
to 1. Now v is shown. The wheel goes on to stop 2 only after the left row has caught up. From stop 2
to stop 0 it turns freely. The shown position changes in the turn from 0 to 1 and at no other time.

What the third stop is for. The turn from 0 to 1 is the one-way move. To make the next move, the
wheel has to come back to 0. If it turned straight back, it would take the move back. The third stop
is another way home, and it checks on the way that both rows agree. It does the work of the button
in `OneLatch.lean`, and it makes the part usable again. For this reason one ratchet is enough for
all one-way moves of a puzzle.

Two stops. A part with two stops can turn back, or it goes in once and never comes out. So it is
either reversible or it can be used once. What parts of the second kind can do is not treated here.
Here they are only shown to be not enough.

What was known. Bosboom, Demaine and others, Walking through doors is hard, even without staircases
(2020, https://arxiv.org/abs/2006.01256), Theorem 2.4, show that a door with two states which closes
behind a walker simulates every finite gadget. Their constructions may use many doors, and a part of
the state is the place of the walker. Chung, Demaine and others, Gadgets and gizmos (2026,
https://arxiv.org/abs/2612.10147), Sections 4 and 5, sort such gadgets into classes. Reversible ones
and ones that can be used only a bounded number of times are classes of their own, and the door is
universal for a large class. Those are statements about which gadgets suffice in unlimited number.
A targeted search found no earlier source for one irreversible part in all or for three stops as the
least number. That is not a proof that none exists.

What is not covered. The ratchet is a house rule. Its shape, its pawl and its spring are not built
from solid blocks. In the solid box the third stop has two places, because there two plates show the
stop of the wheel. Nothing turns in the box. Turns of the wheel and moves that change nothing that
is shown are not counted. Puzzles with infinitely many positions are not treated.
-/

namespace SmallestRatchet
open PlatesOnRods OneLatch

variable {S X Y P : Type} {n : Nat}

/-! ### Parts that turn from stop to stop -/

/-- The part can get from the stop `a` to the stop `b` by allowed turns. -/
inductive Reaches (turns : S → S → Prop) (a : S) : S → Prop
  | here : Reaches turns a a
  | on {b c} : Reaches turns a b → turns b c → Reaches turns a c

section reaches

variable {turns : S → S → Prop} {a b c : S}

theorem Reaches.trans (p : Reaches turns a b) (q : Reaches turns b c) : Reaches turns a c := by
  induction q with
  | here => exact p
  | on _ h ih => exact ih.on h

theorem Reaches.one (h : turns a b) : Reaches turns a b := Reaches.here.on h

/-- A way that leads to another stop has a first turn that leaves the old stop. -/
theorem Reaches.leave (p : Reaches turns a b) (ne : a ≠ b) :
    ∃ c, c ≠ a ∧ turns a c ∧ Reaches turns c b := by
  induction p with
  | here => exact absurd rfl ne
  | @on c d p h ih =>
    by_cases e : a = c
    · subst e
      exact ⟨d, fun e => ne e.symm, h, .here⟩
    · obtain ⟨x, hx, t, q⟩ := ih e
      exact ⟨x, hx, t, q.on h⟩

end reaches

/-- **A part that can be used again.** It has a turn that can't be taken back, and after this turn
it can still get to the stop from which it came. -/
def Again (turns : S → S → Prop) : Prop :=
  ∃ a b, turns a b ∧ ¬ turns b a ∧ Reaches turns b a

/-- The part with its pawl lifted. Every turn can also be taken back. -/
def Lifted (turns : S → S → Prop) (a b : S) : Prop := turns a b ∨ turns b a

/-- A wheel with `m` stops. It turns from every stop to the next one and never back. -/
def wheel (m : Nat) (a b : Fin m) : Prop := b.val = (a.val + 1) % m

/-- **Three stops are the least.** A part that can be used again has at least three stops. -/
theorem three_stops {turns : S → S → Prop} (h : Again turns) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ turns a b ∧ ¬ turns b a ∧ turns b c ∧ Reaches turns c a := by
  obtain ⟨a, b, go, no, way⟩ := h
  have ab : a ≠ b := fun e => by
    subst e
    exact no go
  obtain ⟨c, cb, bc, ca⟩ := way.leave fun e => ab e.symm
  exact ⟨a, b, c, ab, fun e => cb e.symm, fun e => by
    subst e
    exact no bc, go, no, bc, ca⟩

/-- **Two stops are not enough.** A part with two stops can't be used again. Either all its turns can
be taken back, or it turns once and then stays. -/
theorem two_stops (turns : Bool → Bool → Prop) : ¬ Again turns := by
  intro h
  obtain ⟨a, b, c, ab, bc, ca, _⟩ := three_stops h
  revert ab bc ca
  cases a <;> cases b <;> cases c <;> simp

/-- **A wheel needs three stops.** With two stops the next turn leads back, so nothing is
one-way. -/
theorem wheel_again (m : Nat) : Again (wheel m) ↔ 3 ≤ m := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, go, no, _⟩
    unfold wheel at go no
    simp only at go no
    refine Classical.byContradiction fun small => ?_
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl <;> omega
  · intro h
    have climb : ∀ k, (hk : k + 1 < m) →
        Reaches (wheel m) ⟨1, by omega⟩ ⟨k + 1, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact .here
      | succ k ih =>
        intro hk
        refine (ih (by omega)).on ?_
        show k + 1 + 1 = (k + 1 + 1) % m
        rw [Nat.mod_eq_of_lt hk]
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
    · show 1 = (0 + 1) % m
      rw [Nat.mod_eq_of_lt (by omega)]
    · show ¬ 0 = (1 + 1) % m
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · refine (climb (m - 2) (by omega)).on ?_
      show 0 = (m - 2 + 1 + 1) % m
      rw [show m - 2 + 1 + 1 = m by omega, Nat.mod_self]

/-! ### Plays -/

/-- If every change of the reading is a move of the puzzle, then every play is a solution. -/
theorem run_route {step : X → X → Prop} {read : X → P} {Z : Puzzle P}
    (one : ∀ s t, step s t → read t ≠ read s → Z.move (read s) (read t)) {s t : X} {k : Nat}
    (p : Run step read s k t) : Z.Route (read s) k (read t) := by
  induction p with
  | stay => exact .stay
  | still _ _ e ih => exact e ▸ ih
  | turn _ h e ih => exact .move ih (one _ _ h e)

/-- If there is a resting state for every position, and every move leads from resting state to
resting state, then every solution can be played from every state to every state. -/
theorem route_run {U : Type} {step : X → X → Prop} {read : X → P} {Z : Puzzle P} {good : X → Prop}
    {name : U → P} (onto : ∀ p, ∃ u, name u = p) (rest : U → X)
    (home : ∀ s, good s → ∃ u, name u = read s ∧ Run step read s 0 (rest u) ∧
      Run step read (rest u) 0 s)
    (same : ∀ u v, name u = name v → Run step read (rest u) 0 (rest v))
    (one : ∀ u v, Z.move (name u) (name v) → Run step read (rest u) 1 (rest v))
    {s t : X} {k : Nat} (hs : good s) (ht : good t) (r : Z.Route (read s) k (read t)) :
    Run step read s k t := by
  have reach : ∀ {k q}, Z.Route (read s) k q → ∃ v, name v = q ∧ Run step read s k (rest v) := by
    intro k q r
    induction r with
    | stay =>
      obtain ⟨u, e, go, _⟩ := home s hs
      exact ⟨u, e, go⟩
    | @move k q r _ step ih =>
      obtain ⟨v, hv, p⟩ := ih
      obtain ⟨w, hw⟩ := onto r
      rw [← hv, ← hw] at step
      exact ⟨w, hw, p.trans (one v w step)⟩
  obtain ⟨v, hv, p⟩ := reach r
  obtain ⟨w, hw, _, back⟩ := home t ht
  exact (p.trans (same v w (hv.trans hw.symm))).trans back

/-- Hidden parts that never get in the way can be left out. `f` forgets them. -/
theorem forget {step : X → X → Prop} {step' : Y → Y → Prop} {read : X → P} {good : Y → Prop}
    (f : Y → X) (down : ∀ y z, step' y z → f z = f y ∨ step (f y) (f z))
    (up : ∀ s t, step s t → ∃ y z, good y ∧ good z ∧ f y = s ∧ f z = t ∧ step' y z)
    (joined : ∀ y z, good y → good z → f y = f z → Run step' (fun y => read (f y)) y 0 z)
    {y z : Y} (hy : good y) (hz : good z) (k : Nat) :
    Run step' (fun y => read (f y)) y k z ↔ Run step read (f y) k (f z) := by
  constructor
  · intro p
    clear hz
    induction p with
    | stay => exact .stay
    | still _ h e ih =>
      rcases down _ _ h with same | h
      · exact same ▸ ih
      · exact .still ih h e
    | turn _ h e ih =>
      rcases down _ _ h with same | h
      · exact absurd (congrArg read same) e
      · exact .turn ih h e
  · intro p
    have reach : ∀ {k t}, Run step read (f y) k t → ∀ z, good z → f z = t →
        Run step' (fun y => read (f y)) y k z := by
      intro k t p
      induction p with
      | stay => exact fun z hz e => joined y z hy hz e.symm
      | @still k s t _ h e ih =>
        intro z hz ez
        obtain ⟨y', z', gy, gz, ey, ez', go⟩ := up _ _ h
        exact (Run.still (ih y' gy ey) go (by simp only [ey, ez', e])).trans
          (joined z' z gz hz (ez'.trans ez.symm))
      | @turn k s t _ h e ih =>
        intro z hz ez
        obtain ⟨y', z', gy, gz, ey, ez', go⟩ := up _ _ h
        exact (Run.turn (ih y' gy ey) go (by simp only [ey, ez']; exact e)).trans
          (joined z' z gz hz (ez'.trans ez.symm))
    exact reach p z hz rfl


/-! ### Machines with one part -/

/-- A state of a machine with one part and with plates. It says at which stop the part stands and
which plates are in. -/
abbrev State (S I : Type) := S × (I → Bool)

/-- What the rules can see. They see the place of every plate. For every set of stops they also see
whether the part stands at one of them. -/
def sight {I : Type} (s : State S I) : I ⊕ (S → Bool) → Bool
  | .inl i => s.2 i
  | .inr A => A s.1

/-- The states in which all rules are met. -/
def Good {I : Type} (F : List (Rule (I ⊕ (S → Bool)))) (s : State S I) : Prop := Meets F (sight s)

/-- One step between two legal states. Either one plate goes to its other place, or the part makes
a turn that is allowed. -/
def Goes {I : Type} (turns : S → S → Prop) (L : State S I → Prop) (s t : State S I) : Prop :=
  L s ∧ L t ∧ ((t.1 = s.1 ∧ OneMove s.2 t.2) ∨ (turns s.1 t.1 ∧ t.2 = s.2))

/-- **The machine is the puzzle `Z`.** It shows every position. Between any two legal states there
is a play that changes the shown position exactly `k` times if and only if the puzzle has a solution
with `k` moves. -/
structure Is {I : Type} (turns : S → S → Prop) (L : State S I → Prop) (read : State S I → P)
    (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ s, L s ∧ read s = p
  same : ∀ k s t, L s → L t →
    (Run (Goes turns L) read s k t ↔ Z.Route (read s) k (read t))

/-! ### The machine without helpers

There are two rows of plates with one plate for every position. Two stops of the part are marked.
At the stop `a` the left row is read, at the stop `b` the right row is read, and at every other stop
both rows are equal. -/

/-- The two rows of plates. -/
abbrev Row (n : Nat) := Fin (n + 3) ⊕ Fin (n + 3)

/-- The stops that are used. The part gets to them from `b`, and from there it gets to `a`. -/
def Ring (turns : S → S → Prop) (a b : S) (c : S) : Prop := Reaches turns b c ∧ Reaches turns c a

section stops

open Classical

/-- The set that contains only the stop `b`. -/
noncomputable def spot (b c : S) : Bool := decide (c = b)

/-- The set of all stops other than `a` and `b`. -/
noncomputable def away (a b c : S) : Bool := decide (c ≠ a ∧ c ≠ b)

/-- The set of the stops that are used. -/
noncomputable def used (turns : S → S → Prop) (a b c : S) : Bool := decide (Ring turns a b c)

theorem used_iff {turns : S → S → Prop} {a b c : S} : used turns a b c = true ↔ Ring turns a b c :=
  decide_eq_true_iff _

theorem spot_self (b : S) : spot b b = true := decide_eq_true rfl

theorem spot_ne {b c : S} (h : c ≠ b) : spot b c = false := decide_eq_false h

theorem away_left (a b : S) : away a b a = false := decide_eq_false fun h => h.1 rfl

theorem away_right (a b : S) : away a b b = false := decide_eq_false fun h => h.2 rfl

theorem away_ne {a b c : S} (h : c ≠ a) (h' : c ≠ b) : away a b c = true := decide_eq_true ⟨h, h'⟩

end stops

/-- The same state seen as a state of the latch machine. The latch is in at the stop `b`, and the
button is in at the stops that are not marked. -/
noncomputable def view (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a b : S) (s : State S (Row n)) :
    Shown n → Bool :=
  state σ (fun u => s.2 (.inl u)) (fun v => s.2 (.inr v)) (spot b s.1) (away a b s.1)

/-- The legal states. -/
def Sound (turns : S → S → Prop) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a b : S)
    (s : State S (Row n)) : Prop := Legal (view σ a b s) ∧ Ring turns a b s.1

section level

variable {turns : S → S → Prop} {σ : Fin (n + 3) → Fin (n + 2) → Bool} {a b c d : S}
  {A B : Fin (n + 3) → Bool} {u v : Fin (n + 3)}

theorem view_left (ne : a ≠ b) : view σ a b (a, join A B) = state σ A B false false := by
  show state σ A B (spot b a) (away a b a) = _
  rw [spot_ne ne, away_left]

theorem view_right : view σ a b (b, join A B) = state σ A B true false := by
  show state σ A B (spot b b) (away a b b) = _
  rw [spot_self, away_right]

theorem view_other (ca : c ≠ a) (cb : c ≠ b) :
    view σ a b (c, join A B) = state σ A B false true := by
  show state σ A B (spot b c) (away a b c) = _
  rw [spot_ne cb, away_ne ca cb]

/-- The shown position. -/
noncomputable def shown (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a b : S) (s : State S (Row n)) :
    Fin (n + 3) := seen (view σ a b s)

/-- **A turn of the part.** The shown position stays, or the part turns from `a` to `b` and the step
is allowed, or the part turns from `b` to `a` and the same step is made backwards. -/
theorem shown_turn {x : Row n → Bool} (hc : Legal (view σ a b (c, x)))
    (hd : Legal (view σ a b (d, x))) : shown σ a b (d, x) = shown σ a b (c, x) ∨
      (c = a ∧ d = b ∧ Linked σ (shown σ a b (c, x)) (shown σ a b (d, x))) ∨
      (c = b ∧ d = a ∧ Linked σ (shown σ a b (d, x)) (shown σ a b (c, x))) := by
  have out : ∀ {e : S}, e ≠ b → view σ a b (e, x) .latch = false := fun h => spot_ne h
  have into : view σ a b (b, x) .latch = true := spot_self b
  have press : ∀ {e : S}, e ≠ a → e ≠ b → view σ a b (e, x) .button = true := fun h h' =>
    away_ne h h'
  by_cases cb : c = b
  · by_cases db : d = b
    · rw [cb, db]
      exact Or.inl rfl
    · subst cb
      have l := hd.left (out db)
      have r := hc.right into
      by_cases da : d = a
      · exact Or.inr (Or.inr ⟨rfl, da, fun i e => hd.linked _ i l (e ▸ r)⟩)
      · exact Or.inl ((hd.left_iff (out db) _).1 (hd.home (press da db) _ r)).symm
  · by_cases db : d = b
    · subst db
      have l := hc.left (out cb)
      have r := hd.right into
      by_cases ca : c = a
      · exact Or.inr (Or.inl ⟨ca, rfl, fun i e => hc.linked _ i l (e ▸ r)⟩)
      · exact Or.inl ((hc.left_iff (out cb) _).1 (hc.home (press ca cb) _ r))
    · exact Or.inl ((hd.left_iff (out db) _).1 (hc.left (out cb))).symm

/-- **A move of a plate never changes the shown position.** -/
theorem shown_plate {x y : Row n → Bool} (hx : Legal (view σ a b (c, x)))
    (hy : Legal (view σ a b (c, y))) (move : OneMove x y) :
    shown σ a b (c, y) = shown σ a b (c, x) := by
  have go : OneMove (view σ a b (c, x)) (view σ a b (c, y)) := by
    obtain ⟨i, hi, rest⟩ := move
    cases i with
    | inl u =>
      refine ⟨.left u, hi, fun j hj => ?_⟩
      cases j with
      | left w => exact rest _ fun e => hj (by rw [Sum.inl.inj e])
      | right w => exact rest _ (by simp)
      | _ => rfl
    | inr v =>
      refine ⟨.right v, hi, fun j hj => ?_⟩
      cases j with
      | left w => exact rest _ (by simp)
      | right w => exact rest _ fun e => hj (by rw [Sum.inr.inj e])
      | _ => rfl
  have same : view σ a b (c, y) .latch = view σ a b (c, x) .latch := rfl
  rcases seen_step hx hy go (fun _ _ => rfl) with h | ⟨p, q, _⟩ | ⟨p, q, _⟩
  · exact h
  · rw [same, p] at q
    exact absurd q (by simp)
  · rw [same, p] at q
    exact absurd q (by simp)

end level

section plays

variable {turns law : S → S → Prop} {σ : Fin (n + 3) → Fin (n + 2) → Bool} {a b c d : S}
  {A B : Fin (n + 3) → Bool} {u v : Fin (n + 3)}

/-- What the machine tells the player. -/
noncomputable def label (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a b : S)
    (s : State S (Row n)) : P := name (shown σ a b s)

/-- The part stands at `c`, and only `v` is on in both rows. -/
def level (v : Fin (n + 3)) (c : S) : State S (Row n) := (c, join (only v) (only v))

theorem legal_left (ne : a ≠ b) (some : ∃ v, B v = true) (link : ∀ v, B v = true → Linked σ u v) :
    Legal (view σ a b (a, join (only u) B)) := by
  rw [view_left ne]
  exact legal_out some link (by simp)

theorem legal_right (some : ∃ u, A u = true) (link : ∀ u, A u = true → Linked σ u v) :
    Legal (view σ a b (b, join A (only v))) := by
  rw [view_right]
  exact legal_in some link (by simp)

theorem shown_left (ne : a ≠ b) (h : Legal (view σ a b (a, join (only u) B))) :
    shown σ a b (a, join (only u) B) = u := by
  unfold shown
  rw [view_left ne] at h ⊢
  exact seen_out h

theorem shown_right (h : Legal (view σ a b (b, join A (only v)))) :
    shown σ a b (b, join A (only v)) = v := by
  unfold shown
  rw [view_right] at h ⊢
  exact seen_in h

theorem level_legal (ne : a ≠ b) (v : Fin (n + 3)) (c : S) :
    Legal (view σ a b (level v c)) ∧ shown σ a b (level v c) = v := by
  by_cases ca : c = a
  · subst ca
    have h := legal_left (σ := σ) ne (some_only v) link_from
    exact ⟨h, shown_left ne h⟩
  · by_cases cb : c = b
    · subst cb
      have h := legal_right (a := a) (b := c) (σ := σ) (some_only v) link_to
      exact ⟨h, shown_right h⟩
    · have h : Legal (view σ a b (level v c)) := by
        unfold level
        rw [view_other ca cb]
        exact legal_out (some_only v) link_from fun _ x hx => only_iff.1 hx
      refine ⟨h, ?_⟩
      unfold shown
      unfold level at h ⊢
      rw [view_other ca cb] at h ⊢
      exact seen_out h

/-- A step that keeps the shown position. -/
theorem calm_step {name : Fin (n + 3) → P} {s t : State S (Row n)}
    (h : Goes law (Sound turns σ a b) s t) (e : shown σ a b t = shown σ a b s) :
    Run (Goes law (Sound turns σ a b)) (label name σ a b) s 0 t := .one h (congrArg name e)

variable (name : Fin (n + 3) → P) (ne : a ≠ b) (go : turns a b) (way : Reaches turns b a)
  (sub : ∀ c d, turns c d → law c d)

include ne sub in
/-- While both rows are equal, the part can be turned freely. -/
theorem walk (p : Reaches turns c d) : Reaches turns b c → Reaches turns d a →
    Run (Goes law (Sound turns σ a b)) (label name σ a b) (level v c) 0 (level v d) := by
  induction p with
  | here => exact fun _ _ => .stay
  | @on d e p h ih =>
    intro bc ea
    have da : Reaches turns d a := (Reaches.one h).trans ea
    have l := level_legal (σ := σ) ne v d
    have l' := level_legal (σ := σ) ne v e
    exact (ih bc da).then (calm_step ⟨⟨l.1, bc.trans p, da⟩, ⟨l'.1, (bc.trans p).on h, ea⟩,
      Or.inr ⟨sub _ _ h, rfl⟩⟩ (l'.2.trans l.2.symm))

include ne way in
/-- At the stop `a` the right row can be changed as one likes. -/
theorem change_right {C : Fin (n + 3) → Bool} (hB : ∃ v, B v = true) (hC : ∃ v, C v = true)
    (linkB : ∀ v, B v = true → Linked σ u v) (linkC : ∀ v, C v = true → Linked σ u v) :
    Run (Goes law (Sound turns σ a b)) (label name σ a b) (a, join (only u) B) 0
      (a, join (only u) C) := by
  refine exchange (fun D => ((a, join (only u) D) : State S (Row n)))
    (fun D => (∃ v, D v = true) ∧ ∀ v, D v = true → Linked σ u v) ?_ B C ?_
  · intro D E hD hE ⟨x, hx, rest⟩
    have lD := legal_left ne hD.1 hD.2
    have lE := legal_left ne hE.1 hE.2
    refine ⟨⟨⟨lD, way, .here⟩, ⟨lE, way, .here⟩, Or.inl ⟨rfl, .inr x, hx, ?_⟩⟩,
      congrArg name ((shown_left ne lE).trans (shown_left ne lD).symm)⟩
    intro y hy
    cases y with
    | inl y => rfl
    | inr y => exact rest y fun e => hy (by rw [e])
  · intro D big small
    refine ⟨?_, fun v hv => (small v hv).elim (linkB v) (linkC v)⟩
    rcases big with h | h
    · obtain ⟨v, hv⟩ := hB
      exact ⟨v, h v hv⟩
    · obtain ⟨v, hv⟩ := hC
      exact ⟨v, h v hv⟩

include way in
/-- At the stop `b` the left row can be changed as one likes. -/
theorem change_left {C : Fin (n + 3) → Bool} (hA : ∃ u, A u = true) (hC : ∃ u, C u = true)
    (linkA : ∀ u, A u = true → Linked σ u v) (linkC : ∀ u, C u = true → Linked σ u v) :
    Run (Goes law (Sound turns σ a b)) (label name σ a b) (b, join A (only v)) 0
      (b, join C (only v)) := by
  refine exchange (fun D => ((b, join D (only v)) : State S (Row n)))
    (fun D => (∃ u, D u = true) ∧ ∀ u, D u = true → Linked σ u v) ?_ A C ?_
  · intro D E hD hE ⟨x, hx, rest⟩
    have lD := legal_right (a := a) (b := b) hD.1 hD.2
    have lE := legal_right (a := a) (b := b) hE.1 hE.2
    refine ⟨⟨⟨lD, .here, way⟩, ⟨lE, .here, way⟩, Or.inl ⟨rfl, .inl x, hx, ?_⟩⟩,
      congrArg name ((shown_right lE).trans (shown_right lD).symm)⟩
    intro y hy
    cases y with
    | inl y => exact rest y fun e => hy (by rw [e])
    | inr y => rfl
  · intro D big small
    refine ⟨?_, fun v hv => (small v hv).elim (linkA v) (linkC v)⟩
    rcases big with h | h
    · obtain ⟨v, hv⟩ := hA
      exact ⟨v, h v hv⟩
    · obtain ⟨v, hv⟩ := hC
      exact ⟨v, h v hv⟩

include ne go way sub in
/-- **Every state can be put in order, and every state can be reached from there.** The shown
position stays the same all the time. -/
theorem order {s : State S (Row n)} (hs : Sound turns σ a b s) :
    Run (Goes law (Sound turns σ a b)) (label name σ a b) s 0 (level (shown σ a b s) a) ∧
      Run (Goes law (Sound turns σ a b)) (label name σ a b) (level (shown σ a b s) a) 0 s := by
  obtain ⟨c, x⟩ := s
  obtain ⟨legal, ring⟩ := hs
  obtain ⟨v, hv⟩ : ∃ v, v = shown σ a b (c, x) := ⟨_, rfl⟩
  rw [← hv]
  have ex : x = join (fun u => x (.inl u)) fun u => x (.inr u) := join_eta x
  by_cases cb : c = b
  · subst cb
    have into : view σ a c (c, x) .latch = true := spot_self c
    have right : (fun u => x (.inr u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, only_iff, hv]
      exact legal.right_iff into u
    have left : ∀ u, x (.inl u) = true → Linked σ u v := fun u hu i e =>
      legal.linked u i hu (by rw [e, hv]; exact legal.right into)
    rw [right] at ex
    rw [ex]
    exact ⟨(change_left name way legal.someLeft (some_only v) left link_to).then
        (walk name ne sub way .here .here),
      (walk name ne sub (.one go) way way).then
        (change_left name way (some_only v) legal.someLeft link_to left)⟩
  · have out : view σ a b (c, x) .latch = false := spot_ne cb
    have left : (fun u => x (.inl u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, only_iff, hv]
      exact legal.left_iff out u
    by_cases ca : c = a
    · subst ca
      have right : ∀ u, x (.inr u) = true → Linked σ v u := fun u hu i e =>
        legal.linked v i (by rw [hv]; exact legal.left out) (by rw [e]; exact hu)
      rw [left] at ex
      rw [ex]
      exact ⟨change_right name ne way legal.someRight (some_only v) right link_from,
        change_right name ne way (some_only v) legal.someRight link_from right⟩
    · have right : (fun u => x (.inr u)) = only v := by
        have small : ∀ u, x (.inr u) = true → u = v := fun u hu => by
          rw [hv]
          exact (legal.left_iff out u).1 (legal.home (away_ne ca cb) u hu)
        funext u
        rw [Bool.eq_iff_iff, only_iff]
        refine ⟨small u, fun e => ?_⟩
        obtain ⟨w, hw⟩ := legal.someRight
        have hw : x (.inr w) = true := hw
        rw [e, ← small w hw]
        exact hw
      rw [left, right] at ex
      rw [ex]
      exact ⟨walk name ne sub ring.2 ring.1 .here,
        walk name ne sub ((Reaches.one go).trans ring.1) way ring.2⟩

include ne go way sub in
/-- **A step.** When the step from `u` to `v` is allowed, one turn of the part from `a` to `b` makes
it. The reading changes once, or not at all if the two positions have the same name. -/
theorem step_on (link : Linked σ u v) :
    (name v = name u →
        Run (Goes law (Sound turns σ a b)) (label name σ a b) (level u a) 0 (level v a)) ∧
      (name v ≠ name u →
        Run (Goes law (Sound turns σ a b)) (label name σ a b) (level u a) 1 (level v a)) := by
  have l := legal_left (a := a) (b := b) ne (some_only v)
    (fun x hx => (only_iff.1 hx) ▸ link : ∀ x, only v x = true → Linked σ u x)
  have l' := legal_right (a := a) (b := b) (some_only u)
    (fun x hx => (only_iff.1 hx) ▸ link : ∀ x, only u x = true → Linked σ x v)
  have sound' : Sound turns σ a b (b, join (only u) (only v)) := ⟨l', .here, way⟩
  have turn : Goes law (Sound turns σ a b) (a, join (only u) (only v))
      (b, join (only u) (only v)) :=
    ⟨⟨l, way, .here⟩, sound', Or.inr ⟨sub _ _ go, rfl⟩⟩
  have before : label name σ a b (a, join (only u) (only v)) = name u :=
    congrArg name (shown_left ne l)
  have after : label name σ a b (b, join (only u) (only v)) = name v :=
    congrArg name (shown_right l')
  have first : Run (Goes law (Sound turns σ a b)) (label name σ a b) (level u a) 0
      (a, join (only u) (only v)) :=
    change_right name ne way (some_only u) (some_only v) link_from
      fun x hx => (only_iff.1 hx) ▸ link
  have last := (order name ne go way sub sound').1
  rw [shown_right l'] at last
  exact ⟨fun e => (first.still turn (by rw [before, after, e])).then last,
    fun e => (first.turn turn (by rw [before, after]; exact e)).trans last⟩

include ne go way sub in
/-- If the part can also turn back from `b` to `a`, the same step can be made backwards. -/
theorem step_back (free : law b a) (link : Linked σ u v) (differ : name u ≠ name v) :
    Run (Goes law (Sound turns σ a b)) (label name σ a b) (level v a) 1 (level u a) := by
  have l := legal_left (a := a) (b := b) ne (some_only v)
    (fun x hx => (only_iff.1 hx) ▸ link : ∀ x, only v x = true → Linked σ u x)
  have l' := legal_right (a := a) (b := b) (some_only u)
    (fun x hx => (only_iff.1 hx) ▸ link : ∀ x, only u x = true → Linked σ x v)
  have sound : Sound turns σ a b (a, join (only u) (only v)) := ⟨l, way, .here⟩
  have sound' : Sound turns σ a b (b, join (only u) (only v)) := ⟨l', .here, way⟩
  have before : label name σ a b (a, join (only u) (only v)) = name u :=
    congrArg name (shown_left ne l)
  have after : label name σ a b (b, join (only u) (only v)) = name v :=
    congrArg name (shown_right l')
  have first := (order name ne go way sub sound').2
  have last := (order name ne go way sub sound).1
  rw [shown_right l'] at first
  rw [shown_left ne l] at last
  exact (first.turn ⟨sound', sound, Or.inr ⟨free, rfl⟩⟩ (by rw [before, after]; exact differ)).trans
    last

include ne go way sub in
/-- **The machine without helpers is the puzzle.** As long as the part can't turn back from `b` to
`a`, its other turns do not matter. If it can turn back from `b` to `a`, the same machine is the
puzzle with every move made reversible. -/
theorem sound_plays (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) {s t : State S (Row n)}
    (hs : Sound turns (code name Z) a b s) (ht : Sound turns (code name Z) a b t) (k : Nat) :
    (¬ law b a →
      (Run (Goes law (Sound turns (code name Z) a b)) (label name (code name Z) a b) s k t ↔
        Z.Route (label name (code name Z) a b s) k (label name (code name Z) a b t))) ∧
      (law b a →
      (Run (Goes law (Sound turns (code name Z) a b)) (label name (code name Z) a b) s k t ↔
        (both Z).Route (label name (code name Z) a b s) k (label name (code name Z) a b t))) := by
  have link : ∀ {u v}, Linked (code name Z) u v → name v ≠ name u → Z.move (name u) (name v) :=
    fun h e => (code_linked.1 h).resolve_left fun h => e h.symm
  have one : ∀ s t, Goes law (Sound turns (code name Z) a b) s t →
      label name (code name Z) a b t ≠ label name (code name Z) a b s →
      Z.move (label name (code name Z) a b s) (label name (code name Z) a b t) ∨
        (law b a ∧ Z.move (label name (code name Z) a b t) (label name (code name Z) a b s)) := by
    rintro ⟨c, x⟩ ⟨d, y⟩ ⟨hs, ht, ⟨e, m⟩ | ⟨t, e⟩⟩ differ
    · have e : d = c := e
      subst e
      exact absurd (congrArg name (shown_plate hs.1 ht.1 m)) differ
    · have e : y = x := e
      subst e
      rcases shown_turn hs.1 ht.1 with h | ⟨_, _, h⟩ | ⟨h1, h2, h⟩
      · exact absurd (congrArg name h) differ
      · exact Or.inl (link h differ)
      · have h1 : c = b := h1
        have h2 : d = a := h2
        subst h1 h2
        exact Or.inr ⟨t, link h fun e => differ e.symm⟩
  have home : ∀ s, Sound turns (code name Z) a b s → ∃ u, name u = label name (code name Z) a b s ∧
      Run (Goes law (Sound turns (code name Z) a b)) (label name (code name Z) a b)
        s 0 (level u a) ∧
      Run (Goes law (Sound turns (code name Z) a b)) (label name (code name Z) a b)
        (level u a) 0 s :=
    fun s hs => ⟨_, rfl, order name ne go way sub hs⟩
  have same : ∀ u v, name u = name v →
      Run (Goes law (Sound turns (code name Z) a b)) (label name (code name Z) a b)
        (level u a) 0 (level v a) := fun u v e =>
    (step_on name ne go way sub (code_linked.2 (Or.inl e))).1 e.symm
  have forward : ∀ u v, Z.move (name u) (name v) →
      Run (Goes law (Sound turns (code name Z) a b)) (label name (code name Z) a b)
        (level u a) 1 (level v a) := fun u v m =>
    (step_on name ne go way sub (code_linked.2 (Or.inr m))).2 fun e => Z.changes _ (e ▸ m)
  constructor
  · intro no
    exact ⟨run_route fun s t h e => (one s t h e).resolve_right fun h => no h.1,
      route_run onto (fun u => level u a) home same forward hs ht⟩
  · intro free
    refine ⟨run_route (Z := both Z) fun s t h e => (one s t h e).imp id And.right,
      route_run (Z := both Z) onto (fun u => level u a) home same ?_ hs ht⟩
    rintro u v (m | m)
    · exact forward u v m
    · exact step_back name ne go way sub free (code_linked.2 (Or.inr m))
        fun e => Z.changes _ (e ▸ m)

end plays

/-! ### Rules on at most three parts -/

/-- All plates of the machine. There are two rows and the helpers of `OneLatch.lean`. -/
abbrev Plate (n : Nat) := Row n ⊕ Helper n

/-- The rules of the latch machine are read as rules for the part. The latch stands for the stop
`b`, and the button stands for the stops that are not marked. The machine is made for one puzzle and
has no switches. Where a rule of the latch machine names a switch, it now names the set of all stops
or the empty set. -/
noncomputable def role (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a b : S) :
    Shown n ⊕ Helper n → Plate n ⊕ (S → Bool)
  | .inl (.switch u i) => .inr fun _ => σ u i
  | .inl (.left u) => .inl (.inl (.inl u))
  | .inl (.right v) => .inl (.inl (.inr v))
  | .inl .latch => .inr (spot b)
  | .inl .button => .inr (away a b)
  | .inr h => .inl (.inr h)

/-- All rules of the machine. The first one says at which stops the part may stand. -/
noncomputable def laws (turns : S → S → Prop) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a b : S) :
    List (Rule (Plate n ⊕ (S → Bool))) :=
  [(.inr (used turns a b), true)] ::
    (rules n).map fun c => c.map fun l => (role σ a b l.1, l.2)

/-- The state without its helpers. -/
def bare (s : State S (Plate n)) : State S (Row n) := (s.1, fun i => s.2 (.inl i))

section rules

variable {turns law : S → S → Prop} {σ : Fin (n + 3) → Fin (n + 2) → Bool} {a b : S}

theorem laws_short : ∀ c, c ∈ laws turns σ a b → c.length ≤ 3 := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Nat.le_add_left 1 2
  · obtain ⟨c, mem, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map]
    exact rules_small c mem

theorem laws_length : (laws (n := n) turns σ a b).length = 2 * ((n + 3) * (n + 2)) + 3 * n + 6 := by
  show ((rules n).map _).length + 1 = _
  rw [List.length_map, rules_length]

theorem good_iff {s : State S (Plate n)} : Good (laws turns σ a b) s ↔
    Ring turns a b s.1 ∧ Written (rules n) (view σ a b (bare s)) fun i => s.2 (.inr i) := by
  have see : ∀ i, sight s (role σ a b i) =
      join (view σ a b (bare s)) (fun i => s.2 (.inr i)) i := by
    intro i
    rcases i with (_ | _ | _ | _ | _) | _ <;> rfl
  have holds : ∀ c : Rule (Shown n ⊕ Helper n),
      Holds (c.map fun l => (role σ a b l.1, l.2)) (sight s) ↔
        Holds c (join (view σ a b (bare s)) fun i => s.2 (.inr i)) := by
    intro c
    constructor
    · rintro ⟨l, hl, e⟩
      obtain ⟨l, mem, rfl⟩ := List.mem_map.1 hl
      exact ⟨l, mem, (see _).symm.trans e⟩
    · rintro ⟨l, hl, e⟩
      exact ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, (see _).trans e⟩
  constructor
  · intro all
    constructor
    · obtain ⟨l, hl, e⟩ := all _ (List.mem_cons_self _ _)
      rw [List.mem_singleton.1 hl] at e
      exact used_iff.1 e
    · intro c hc
      exact (holds c).1 (all _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc, rfl⟩)))
  · intro ⟨ring, all⟩ c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, List.mem_cons_self _ _, used_iff.2 ring⟩
    · obtain ⟨c, mem, rfl⟩ := List.mem_map.1 hc
      exact (holds c).2 (all c mem)

theorem good_sound {s : State S (Plate n)} (h : Good (laws turns σ a b) s) :
    Sound turns σ a b (bare s) :=
  ⟨(rules_same.positions _).2 ⟨_, (good_iff.1 h).2⟩, (good_iff.1 h).1⟩

/-- Two legal states that differ in at most one piece of each row have a setting of the helpers in
common. -/
theorem common {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t)
    (left : ∀ u v, s (.left u) ≠ t (.left u) → s (.left v) ≠ t (.left v) → u = v)
    (right : ∀ u v, s (.right u) ≠ t (.right u) → s (.right v) ≠ t (.right v) → u = v) :
    ∃ h, Written (rules n) s h ∧ Written (rules n) t h := by
  obtain ⟨u, su, tu⟩ := row_shared (f := fun u => s (.left u)) (g := fun u => t (.left u))
    hs.someLeft ht.someLeft left
  obtain ⟨v, sv, tv⟩ := row_shared (f := fun u => s (.right u)) (g := fun u => t (.right u))
    hs.someRight ht.someRight right
  exact ⟨join (toward u) (toward v),
    written_iff.2 ⟨(legal_iff.1 hs).1, links_toward (f := fun u => s (.left u)) su,
      links_toward (f := fun u => s (.right u)) sv⟩,
    written_iff.2 ⟨(legal_iff.1 ht).1, links_toward (f := fun u => t (.left u)) tu,
      links_toward (f := fun u => t (.right u)) tv⟩⟩

/-- Moves of the helpers alone change nothing that is shown. -/
theorem helpers_run {read : State S (Row n) → P} {c : S} {x : Row n → Bool}
    (ring : Ring turns a b c) {h g : Helper n → Bool} {y : Shown n → Bool} {k : Nat}
    (p : Play (Written (rules n)) (view σ a b (c, x)) h k y g) (zero : k = 0) :
    y = view σ a b (c, x) ∧ Run (Goes law (Good (laws turns σ a b))) (fun s => read (bare s))
      (c, join x h) 0 (c, join x g) := by
  have good : ∀ {g}, Written (rules n) (view σ a b (c, x)) g →
      Good (laws turns σ a b) ((c, join x g) : State S (Plate n)) := fun w => good_iff.2 ⟨ring, w⟩
  induction p with
  | stay _ => exact ⟨rfl, .stay⟩
  | @hidden k y g g' before move ok ih =>
    obtain ⟨e, r⟩ := ih zero
    subst e
    obtain ⟨i, hi, rest⟩ := move
    refine ⟨rfl, r.still
      ⟨good before.finish, good ok, Or.inl ⟨rfl, .inr i, hi, fun j hj => ?_⟩⟩ rfl⟩
    cases j with
    | inl j => rfl
    | inr j => exact rest j fun e => hj (by rw [e])
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- **The helpers never get in the way.** -/
theorem good_sound_run (read : State S (Row n) → P) {s t : State S (Plate n)}
    (hs : Good (laws turns σ a b) s) (ht : Good (laws turns σ a b) t) (k : Nat) :
    Run (Goes law (Good (laws turns σ a b))) (fun s => read (bare s)) s k t ↔
      Run (Goes law (Sound turns σ a b)) read (bare s) k (bare t) := by
  refine forget bare ?_ ?_ ?_ hs ht k
  · rintro ⟨c, x⟩ ⟨d, y⟩ ⟨hs, ht, ⟨e, i, hi, rest⟩ | ⟨t, e⟩⟩
    · have e : d = c := e
      subst e
      cases i with
      | inl i =>
        exact Or.inr ⟨good_sound hs, good_sound ht, Or.inl ⟨rfl, i, hi, fun j hj => rest (.inl j)
          fun e => hj (Sum.inl.inj e)⟩⟩
      | inr i =>
        refine Or.inl (Prod.ext rfl (funext fun j => rest (.inl j) (by simp)))
    · have e : y = x := e
      subst e
      exact Or.inr ⟨good_sound hs, good_sound ht, Or.inr ⟨t, rfl⟩⟩
  · rintro ⟨c, x⟩ ⟨d, y⟩ ⟨hs, ht, ⟨e, i, hi, rest⟩ | ⟨t, e⟩⟩
    · have e : d = c := e
      subst e
      have near : ∀ {j : Row n}, x j ≠ y j → j = i := fun {j} h =>
        Classical.byContradiction fun ne => h (rest j ne).symm
      obtain ⟨h, w, w'⟩ := common hs.1 ht.1
        (fun u v hu hv => Sum.inl.inj ((near hu).trans (near hv).symm))
        (fun u v hu hv => Sum.inr.inj ((near hu).trans (near hv).symm))
      refine ⟨(d, join x h), (d, join y h), good_iff.2 ⟨hs.2, w⟩, good_iff.2 ⟨ht.2, w'⟩, rfl, rfl,
        good_iff.2 ⟨hs.2, w⟩, good_iff.2 ⟨ht.2, w'⟩, Or.inl ⟨rfl, .inl i, hi, fun j hj => ?_⟩⟩
      cases j with
      | inl j => exact rest j fun e => hj (by rw [e])
      | inr j => rfl
    · have e : y = x := e
      subst e
      obtain ⟨h, w, w'⟩ := common hs.1 ht.1 (fun u v hu _ => absurd rfl hu)
        (fun u v hu _ => absurd rfl hu)
      exact ⟨(c, join y h), (d, join y h), good_iff.2 ⟨hs.2, w⟩, good_iff.2 ⟨ht.2, w'⟩, rfl, rfl,
        good_iff.2 ⟨hs.2, w⟩, good_iff.2 ⟨ht.2, w'⟩, Or.inr ⟨t, rfl⟩⟩
  · rintro ⟨c, x⟩ ⟨d, y⟩ hs ht e
    obtain ⟨ring, w⟩ := good_iff.1 hs
    have w' := (good_iff.1 ht).2
    have ex : x = join (fun i => x (.inl i)) fun i => x (.inr i) := join_eta x
    have ey : y = join (fun i => y (.inl i)) fun i => y (.inr i) := join_eta y
    have e1 : c = d := congrArg Prod.fst e
    have e2 : (fun i => x (.inl i)) = fun i => y (.inl i) := congrArg Prod.snd e
    subst e1
    rw [ex, ey, ← e2]
    have w' : Written (rules n) (view σ a b (c, fun i => x (.inl i))) fun i => y (.inr i) := by
      rw [e2]
      exact w'
    exact (helpers_run ring (helpers_joined w w') rfl).2

end rules

/-! ### One part is enough -/

theorem size_plate : size (Plate n) = 4 * n + 6 := by
  rw [size_sum, size_sum, size_sum, size_fin, size_fin]
  omega

/-- **The machine with its rules is the puzzle.** The rules are made for a part with the turns
`turns`. The part may be allowed to make more turns. If it still can't turn back from `b` to `a`,
then the machine is the puzzle `Z`. If it can, the machine is the puzzle `Z` with every move made
reversible. -/
theorem part_plays {turns law : S → S → Prop} {a b : S} (go : turns a b) (no : ¬ turns b a)
    (way : Reaches turns b a) (sub : ∀ c d, turns c d → law c d) {name : Fin (n + 3) → P}
    (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    (¬ law b a → Is law (Good (laws turns (code name Z) a b))
        (fun s => label name (code name Z) a b (bare s)) Z) ∧
      (law b a → Is law (Good (laws turns (code name Z) a b))
        (fun s => label name (code name Z) a b (bare s)) (both Z)) := by
  have ne : a ≠ b := fun e => by
    subst e
    exact no go
  have shows : ∀ p, ∃ s, Good (laws turns (code name Z) a b) s ∧
      label name (code name Z) a b (bare s) = p := by
    intro p
    obtain ⟨u, hu⟩ := onto p
    obtain ⟨legal, at_u⟩ := level_legal (σ := code name Z) ne u a
    obtain ⟨h, w⟩ := (rules_same.positions _).1 legal
    exact ⟨(a, join (join (only u) (only u)) h), good_iff.2 ⟨⟨way, .here⟩, w⟩,
      (congrArg name at_u).trans hu⟩
  exact ⟨fun h => ⟨shows, fun k s t hs ht => (good_sound_run _ hs ht k).trans
      ((sound_plays name ne go way sub onto Z (good_sound hs) (good_sound ht) k).1 h)⟩,
    fun h => ⟨shows, fun k s t hs ht => (good_sound_run _ hs ht k).trans
      ((sound_plays name ne go way sub onto Z (good_sound hs) (good_sound ht) k).2 h)⟩⟩

/-- A finite collection with a member has enough names. -/
theorem names [Listed P] (p : P) (le : size P ≤ n + 3) :
    ∀ q, ∃ u : Fin (n + 3), ((Listed.all : List P)[u.val]?).getD p = q := by
  intro q
  obtain ⟨i, hi⟩ := List.mem_iff_get?.mp (Listed.complete q)
  have lt : i < size P := (List.getElem?_eq_some.mp (by rw [← List.get?_eq_getElem?]; exact hi)).1
  refine ⟨⟨i, by omega⟩, ?_⟩
  show ((Listed.all : List P)[i]?).getD p = q
  rw [← List.get?_eq_getElem?, hi]
  rfl

/-- **One part that can be used again makes every finite puzzle.** Let the puzzle have at most
`N = n + 3` positions. The machine has one copy of the part, `4 N - 6` plates with two places each
and `2 N ^ 2 + N - 3` rules on at most three parts each. It is the puzzle, one-way moves included,
and it keeps the number of moves. With the pawl of the part lifted the same machine is the puzzle
with every move made reversible. -/
theorem one_part {turns : S → S → Prop} (again : Again turns) [Listed P] (p : P) (Z : Puzzle P)
    (le : size P ≤ n + 3) :
    ∃ (F : List (Rule (Plate n ⊕ (S → Bool)))) (read : State S (Plate n) → P),
      (∀ c, c ∈ F → c.length ≤ 3) ∧ size (Plate n) = 4 * n + 6 ∧
      F.length = 2 * ((n + 3) * (n + 2)) + 3 * n + 6 ∧
      Is turns (Good F) read Z ∧ Is (Lifted turns) (Good F) read (both Z) := by
  obtain ⟨a, b, go, no, way⟩ := again
  exact ⟨_, _, laws_short, size_plate, laws_length,
    (part_plays go no way (fun _ _ h => h) (names p le) Z).1 no,
    (part_plays go no way (fun _ _ h => Or.inl h) (names p le) Z).2 (Or.inr go)⟩

/-! ### A part that can't be used again is not enough -/

/-- A run of the machine moves the part along a way of turns. -/
theorem run_reaches {step : X → X → Prop} {stop : X → S} {turns : S → S → Prop}
    (fair : ∀ s t, step s t → (stop t = stop s ∧ step t s) ∨
      (turns (stop s) (stop t) ∧ (turns (stop t) (stop s) → step t s)))
    {read : X → P} {s t : X} {k : Nat} (p : Run step read s k t) :
    Reaches turns (stop s) (stop t) := by
  have one : ∀ {b c}, Reaches turns (stop s) (stop b) → step b c →
      Reaches turns (stop s) (stop c) := by
    intro b c r h
    rcases fair _ _ h with ⟨e, _⟩ | ⟨t, _⟩
    · rw [e]
      exact r
    · exact r.on t
  induction p with
  | stay => exact .here
  | still _ h _ ih => exact one ih h
  | turn _ h _ ih => exact one ih h

/-- **Without a part that can be used again, every play that can be closed can be reversed.** Take
any machine at all. A step leaves the special part alone, and then it can be taken back. Or it turns
the special part, and then it can be taken back whenever the part can turn back. Let the part be one
that can't be used again. If the part can get from its last stop to its first stop, then the whole
play can be played backwards. -/
theorem run_back {step : X → X → Prop} {stop : X → S} {turns : S → S → Prop}
    (once : ¬ Again turns) (fair : ∀ s t, step s t → (stop t = stop s ∧ step t s) ∨
      (turns (stop s) (stop t) ∧ (turns (stop t) (stop s) → step t s)))
    {read : X → P} {s t : X} {k : Nat} (p : Run step read s k t)
    (home : Reaches turns (stop t) (stop s)) : Run step read t k s := by
  have one : ∀ {b c k}, Run step read s k b → step b c → Reaches turns (stop c) (stop s) →
      step c b ∧ Reaches turns (stop b) (stop s) := by
    intro b c k p h r
    have around := r.trans (run_reaches fair p)
    rcases fair _ _ h with ⟨e, back⟩ | ⟨t, back⟩
    · exact ⟨back, e ▸ r⟩
    · refine ⟨back (Classical.byContradiction fun no => once ⟨_, _, t, no, around⟩), ?_⟩
      exact (Reaches.one t).trans r
  induction p with
  | stay => exact .stay
  | still p h e ih =>
    obtain ⟨h', r⟩ := one p h home
    have q := (Run.one h' e.symm).trans (ih r)
    rwa [Nat.zero_add] at q
  | turn p h e ih =>
    obtain ⟨h', r⟩ := one p h home
    have q := (Run.turn .stay h' fun c => e c.symm).trans (ih r)
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- **What a part that can't be used again can't do.** If such a machine is the puzzle `Z`, then
every move of `Z` that lies on a closed solution can be reversed. -/
theorem closed_moves {step : X → X → Prop} {stop : X → S} {turns : S → S → Prop}
    (once : ¬ Again turns) (fair : ∀ s t, step s t → (stop t = stop s ∧ step t s) ∨
      (turns (stop s) (stop t) ∧ (turns (stop t) (stop s) → step t s)))
    {good : X → Prop} {read : X → P} {Z : Puzzle P} (shows : ∀ p, ∃ s, good s ∧ read s = p)
    (same : ∀ k s t, good s → good t → (Run step read s k t ↔ Z.Route (read s) k (read t)))
    {p q : P} {k : Nat} (m : Z.move p q) (r : Z.Route q k p) : Z.move q p := by
  obtain ⟨s, hs, rfl⟩ := shows p
  obtain ⟨t, ht, rfl⟩ := shows q
  have go := (same 1 s t hs ht).2 (.move .stay m)
  have back := run_back once fair go (run_reaches fair ((same k t s ht hs).2 r))
  have r := (same 1 t s ht hs).1 back
  cases r with
  | move r m =>
    cases r
    exact m

/-- The ring of three positions with one-way moves. -/
def ring : Puzzle (Fin 3) where
  move := wheel 3
  changes p := by
    unfold wheel
    omega

/-- **The part makes the puzzle.** There are finitely many plates and finitely many rules on at most
three parts each such that the machine with these plates and one copy of the part is the puzzle. -/
def Makes (turns : S → S → Prop) (Z : Puzzle P) : Prop :=
  ∃ (I : Type) (_ : Listed I) (F : List (Rule (I ⊕ (S → Bool)))) (read : State S I → P),
    (∀ c, c ∈ F → c.length ≤ 3) ∧ Is turns (Good F) read Z

theorem flip_back {I : Type} {x y : I → Bool} (h : OneMove x y) : OneMove y x :=
  let ⟨i, hi, rest⟩ := h
  ⟨i, fun e => hi e.symm, fun j hj => (rest j hj).symm⟩

/-- The machines of this file are fair. Only the part can make a step that can't be taken back. -/
theorem goes_fair {I : Type} {turns : S → S → Prop} {L : State S I → Prop} (s t : State S I)
    (h : Goes turns L s t) : (t.1 = s.1 ∧ Goes turns L t s) ∨
      (turns s.1 t.1 ∧ (turns t.1 s.1 → Goes turns L t s)) := by
  obtain ⟨hs, ht, ⟨e, m⟩ | ⟨m, e⟩⟩ := h
  · exact Or.inl ⟨e, ht, hs, Or.inl ⟨e.symm, flip_back m⟩⟩
  · exact Or.inr ⟨m, fun m' => ⟨ht, hs, Or.inr ⟨m', e.symm⟩⟩⟩

/-- A part that can't be used again does not make the one-way ring of three positions. The rules may
have any length, and there may be any number of plates. -/
theorem no_ring {I : Type} {turns : S → S → Prop} (once : ¬ Again turns) {L : State S I → Prop}
    {read : State S I → Fin 3} (h : Is turns L read ring) : False := by
  have m : ring.move 0 1 := by
    show wheel 3 0 1
    unfold wheel
    decide
  have r : ring.Route 1 2 0 := by
    refine .move (.move .stay (r := 2) ?_) ?_
    · show wheel 3 1 2
      unfold wheel
      decide
    · show wheel 3 2 0
      unfold wheel
      decide
  have back := closed_moves once goes_fair h.shows h.same m r
  revert back
  show ¬ wheel 3 1 0
  unfold wheel
  decide

/-- **Which parts are enough.** One copy of a part, together with plates and rules on at most three
parts, makes every finite puzzle if and only if the part can be used again. -/
theorem part_iff (turns : S → S → Prop) :
    (∀ (P : Type) (_ : Listed P), P → ∀ Z : Puzzle P, Makes turns Z) ↔ Again turns := by
  constructor
  · intro all
    refine Classical.byContradiction fun once => ?_
    obtain ⟨_, _, _, _, _, h⟩ := all (Fin 3) inferInstance 0 ring
    exact no_ring once h
  · intro again P _ p Z
    obtain ⟨F, read, short, _, _, h, _⟩ := one_part (n := size P) again p Z (by omega)
    exact ⟨_, inferInstance, F, read, short, h⟩

/-- If every turn of the part can be taken back, then the machine only makes puzzles in which every
move can be reversed. -/
theorem fair_part {I : Type} {turns : S → S → Prop} (fair : ∀ a b, turns a b → turns b a)
    {L : State S I → Prop} {read : State S I → P} {Z : Puzzle P} (h : Is turns L read Z) :
    Z.Undoable := by
  intro p q m
  obtain ⟨s, hs, rfl⟩ := h.shows p
  obtain ⟨t, ht, rfl⟩ := h.shows q
  have back := Run.back (fun a b h => (goes_fair a b h).elim And.right fun ⟨m, f⟩ => f (fair _ _ m))
    ((h.same 1 s t hs ht).2 (.move .stay m))
  have r := (h.same 1 t s ht hs).1 back
  cases r with
  | move r m =>
    cases r
    exact m

/-- A team of parts. In every turn one of them turns and the others stand still. -/
def Team {D : Type} {S : D → Type} (turns : ∀ d, S d → S d → Prop) (f g : ∀ d, S d) : Prop :=
  ∃ d, turns d (f d) (g d) ∧ ∀ e, e ≠ d → g e = f e

/-- **Number does not help.** A team, finite or not, can be used again only if one of its parts
can. -/
theorem team_again {D : Type} {S : D → Type} {turns : ∀ d, S d → S d → Prop}
    (h : Again (Team turns)) : ∃ d, Again (turns d) := by
  obtain ⟨f, g, ⟨d, t, rest⟩, no, way⟩ := h
  refine ⟨d, f d, g d, t, fun back => no ⟨d, back, fun e he => (rest e he).symm⟩, ?_⟩
  clear no t rest
  induction way with
  | here => exact .here
  | @on x y _ h ih =>
    obtain ⟨e, t, rest⟩ := h
    by_cases same : d = e
    · subst same
      exact ih.on t
    · rw [rest d same]
      exact ih

/-! ### Reset -/

/-- **Reset.** Every play of the machine can be played backwards once the pawl of the part is
lifted. So every position can go back to the start by the way it came, with the same number of
moves. The hidden plates come back too. -/
theorem reset {I : Type} {turns : S → S → Prop} {L : State S I → Prop} {read : State S I → P}
    {s t : State S I} {k : Nat} (p : Run (Goes turns L) read s k t) :
    Run (Goes (Lifted turns) L) read t k s := by
  have wide : Run (Goes (Lifted turns) L) read s k t := by
    induction p with
    | stay => exact .stay
    | still _ h e ih => exact .still ih ⟨h.1, h.2.1, h.2.2.imp id fun ⟨t, e⟩ => ⟨Or.inl t, e⟩⟩ e
    | turn _ h e ih => exact .turn ih ⟨h.1, h.2.1, h.2.2.imp id fun ⟨t, e⟩ => ⟨Or.inl t, e⟩⟩ e
  exact wide.back fun a b h => (goes_fair a b h).elim And.right fun ⟨m, f⟩ => f m.symm

/-- **Three stops are enough.** One wheel with three stops that turns one way only makes every
puzzle with at most `N = n + 3` positions. The machine has `4 N - 6` plates and `2 N ^ 2 + N - 3`
rules on at most three parts each. If the wheel may also turn back, the same machine is the puzzle with every
move made reversible, and then every play that was made before can be played backwards. -/
theorem three_stops_enough [Listed P] (p : P) (Z : Puzzle P) (le : size P ≤ n + 3) :
    ∃ (F : List (Rule (Plate n ⊕ (Fin 3 → Bool)))) (read : State (Fin 3) (Plate n) → P),
      (∀ c, c ∈ F → c.length ≤ 3) ∧ size (Plate n) = 4 * n + 6 ∧
      F.length = 2 * ((n + 3) * (n + 2)) + 3 * n + 6 ∧
      Is (wheel 3) (Good F) read Z ∧ Is (Lifted (wheel 3)) (Good F) read (both Z) ∧
      ∀ s k t, Run (Goes (wheel 3) (Good F)) read s k t →
        Run (Goes (Lifted (wheel 3)) (Good F)) read t k s := by
  obtain ⟨F, read, short, plates, rules, h, h'⟩ :=
    one_part ((wheel_again 3).2 (Nat.le_refl 3)) p Z le
  exact ⟨F, read, short, plates, rules, h, h', fun _ _ _ => reset⟩

/-! ### Sliding parts need four stops -/

/-- If the stops have two colours and every turn changes the colour, then a part that can be used
again has at least four stops. -/
theorem four_stops {turns : S → S → Prop} (f : S → Bool) (flip : ∀ a b, turns a b → f b ≠ f a)
    (h : Again turns) : ∃ a b c d, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      turns a b ∧ turns b c ∧ Reaches turns c d ∧ turns d a := by
  obtain ⟨a, b, c, ab, bc, ca, go, no, next, way⟩ := three_stops h
  cases way with
  | here => exact absurd rfl ca
  | @on d _ way last =>
    have differ : ∀ {x y}, f x ≠ f y → x ≠ y := fun h e => h (congrArg f e)
    have h1 := flip _ _ go
    have h2 := flip _ _ next
    have h3 := flip _ _ last
    have ac : f a = f c := by
      revert h1 h2
      cases f a <;> cases f b <;> cases f c <;> simp
    exact ⟨a, b, c, d, ⟨ab, fun e => ca e.symm, fun e => h3 (congrArg f e), bc,
      fun e => no (e ▸ last), differ (ac ▸ h3)⟩, go, next, way, last⟩

/-- The colour of a place. It changes with every slide by one cube. -/
def colour (d : Place) : Bool := decide ((d.1 + d.2.1 + d.2.2) % 2 = 0)

/-- **A block that slides needs four places.** One block slides by one cube at a time. Some slide
can't be taken back, and still the block can come back to where it was. Then it has at least four
places. -/
theorem four_places {turns : Place → Place → Prop} (near : ∀ a b, turns a b → Near a b)
    (h : Again turns) : ∃ a b c d, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      turns a b ∧ turns b c ∧ Reaches turns c d ∧ turns d a := by
  refine four_stops colour (fun a b t e => ?_) h
  have n := near a b t
  unfold colour at e
  have e : (b.1 + b.2.1 + b.2.2) % 2 = 0 ↔ (a.1 + a.2.1 + a.2.2) % 2 = 0 := decide_eq_decide.1 e
  unfold Near at n
  omega

/-- One block goes round a square of four places. -/
def square (a b : Place) : Prop :=
  (a = (0, 0, 0) ∧ b = (1, 0, 0)) ∨ (a = (1, 0, 0) ∧ b = (1, 1, 0)) ∨
  (a = (1, 1, 0) ∧ b = (0, 1, 0)) ∨ (a = (0, 1, 0) ∧ b = (0, 0, 0))

/-- Four places are enough for a block that slides. -/
theorem square_again : (∀ a b, square a b → Near a b) ∧ Again square := by
  constructor
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> unfold Near <;> decide
  · refine ⟨(0, 0, 0), (1, 0, 0), Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · unfold square
      decide
    · have up : square (1, 0, 0) (1, 1, 0) := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have left : square (1, 1, 0) (0, 1, 0) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have down : square (0, 1, 0) (0, 0, 0) := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact ((Reaches.one up).on left).on down

/-! ### The smallest parts -/

/-- **One tooth is enough.** A wheel with three stops may turn from every stop to every other one.
Only the turn from stop 1 back to stop 0 is blocked. This part can be used again. -/
theorem tooth_again : Again fun a b : Fin 3 => ¬ (a = 1 ∧ b = 0) :=
  ⟨0, 1, by decide, by decide, (Reaches.here.on (c := 2) (by decide)).on (by decide)⟩

/-- **All parts with three stops.** Such a part can be used again exactly when it goes round all
three stops and at least one turn of the round can't be taken back. -/
theorem three_stop_parts (turns : Fin 3 → Fin 3 → Prop) : Again turns ↔
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ turns a b ∧ turns b c ∧ turns c a ∧ ¬ turns b a := by
  constructor
  · intro h
    obtain ⟨a, b, c, ab, bc, ca, go, no, next, way⟩ := three_stops h
    refine ⟨a, b, c, ab, bc, ca, go, next, ?_, no⟩
    -- The last turn of the way to `a` starts at a stop other than `a`. It isn't `b`.
    have last : ∀ {x}, Reaches turns c x → x = a → turns c a := by
      intro x p
      induction p with
      | here => exact fun e => absurd e ca
      | @on y z _ t ih =>
        intro e
        subst e
        by_cases ya : y = z
        · exact ih ya
        · have : y = b ∨ y = c := by omega
          rcases this with rfl | rfl
          · exact absurd t no
          · exact t
    exact last way rfl
  · rintro ⟨a, b, c, _, _, _, go, next, last, no⟩
    exact ⟨a, b, go, no, (Reaches.one next).on last⟩

/-! ### The box of solid blocks with one ratchet

`latchBox n` of `OneLatch.lean` has a latch plate and a button plate. Together they show the three
stops of a ratchet. The third stop has two places, because the latch comes out while the button is
in. -/

/-- The stop that the latch and the button show. At stop 0 both are out. At stop 1 the latch is in
and the button is out. At stop 2 the button is in. -/
def stop (s : Shown n → Bool) : Fin 3 := if s .button then 2 else if s .latch then 1 else 0

/-- **The ratchet.** The switches stay as they are. The wheel rests, or it turns to the next one of
its three stops. -/
def Ratchet (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ (stop t = stop s ∨ wheel 3 (stop s) (stop t))

theorem wheel_ratchet {s t : Shown n → Bool} (h : Wheel s t) : Ratchet s t := by
  refine ⟨h.1, ?_⟩
  have h := h.2
  simp only [Prod.mk.injEq] at h
  unfold stop wheel
  revert h
  cases s .latch <;> cases s .button <;> cases t .latch <;> cases t .button <;> decide

/-- For a move of one plate the ratchet obeys the rule of the latch. -/
theorem ratchet_latch {s t : Shown n → Bool} (h : Ratchet s t) (move : OneMove s t) :
    Latch s t := by
  refine ⟨h.1, fun a b => ?_⟩
  have h := h.2
  cases c : s .button with
  | true => rfl
  | false =>
    exfalso
    have d : t .button = false := by
      obtain ⟨i, _, rest⟩ := move
      by_cases e : Shown.button = i
      · have latch := rest .latch (by rw [← e]; simp)
        rw [a, b] at latch
        exact absurd latch (by simp)
      · rw [rest _ e, c]
    unfold stop wheel at h
    rw [a, b, c, d] at h
    revert h
    decide

/-- With three stops any two stops are neighbours. So the ratchet without its pawl is free. -/
theorem lifted_ratchet {s t : Shown n → Bool} : Lifted Ratchet s t ↔ Kept s t := by
  constructor
  · rintro (h | h)
    · exact h.1
    · exact fun u i => (h.1 u i).symm
  · intro kept
    have near : ∀ x y : Fin 3, (y = x ∨ wheel 3 x y) ∨ (x = y ∨ wheel 3 y x) := by
      unfold wheel
      decide
    rcases near (stop s) (stop t) with h | h
    · exact Or.inl ⟨kept, h⟩
    · exact Or.inr ⟨fun u i => (kept u i).symm, h⟩

/-- **With one ratchet the box is the puzzle.** -/
theorem ratchet_box {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Becomes Ratchet (code name Z) name Z := by
  refine becomes (fun s => wheel_ratchet (wheel_refl s)) onto fun {s t} hs ht sσ tσ k => ?_
  have both : ∀ s t : Shown n → Bool, Moves Ratchet Legal s t ↔
      Moves (fun s t => Ratchet s t ∧ Latch s t) Legal s t := fun s t =>
    ⟨fun ⟨a, b, m, h⟩ => ⟨a, b, m, h, ratchet_latch h m⟩, fun ⟨a, b, m, h, _⟩ => ⟨a, b, m, h⟩⟩
  have same : Moves (Ratchet (n := n)) Legal = Moves (fun s t => Ratchet s t ∧ Latch s t) Legal :=
    funext fun s => funext fun t => propext (both s t)
  rw [same]
  exact latch_plays (fun _ _ h => ⟨wheel_ratchet h, wheel_latch h⟩) (fun _ _ h => h.2) onto Z
    hs ht sσ tσ k

/-- **The box can be reset.** Every play of the box with its ratchet can be played backwards once
the pawl is lifted. All parts come back to where they were, the hidden ones included. -/
theorem reset_box {V : Type} {B : Box V} {law : (V → Bool) → (V → Bool) → Prop}
    {read : (B.Part → Place) → P} {a b : B.Part → Place} {k : Nat}
    (p : Run (Box.Slides B law) read a k b) : Run (Box.Slides B (Lifted law)) read b k a := by
  have wide : Run (Box.Slides B (Lifted law)) read a k b := by
    induction p with
    | stay => exact .stay
    | still _ h e ih => exact .still ih ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2⟩ e
    | turn _ h e ih => exact .turn ih ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2⟩ e
  exact wide.back fun a b ⟨fa, fb, ⟨p, move⟩, ok⟩ => ⟨fb, fa, ⟨p, slide_symm move⟩, ok.symm⟩

/-- **One box with one ratchet for every puzzle with `N = n + 3` positions or fewer.** The box has
`3 N ^ 2 + 4 N - 8` solid parts and can be made. For every puzzle the switches can be set such that
* the box with its ratchet is the puzzle, one-way moves included,
* the box with the pawl lifted is the puzzle with every move made reversible,
* and then every play that was made with the ratchet can be played backwards. -/
theorem one_ratchet_box (n : Nat) :
    size (latchBox n).Part = 3 * ((n + 3) * (n + 3)) + 4 * n + 4 ∧
    (∃ lo hi : Place, (latchBox n).Made lo hi) ∧
    ∀ (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) → ∀ Z : Puzzle P,
      ∃ σ : Fin (n + 3) → Fin (n + 2) → Bool,
        Becomes Ratchet σ name Z ∧
        Becomes (Lifted Ratchet) σ name (both Z) ∧
        ∀ a k b, Run (Box.Slides (latchBox n) Ratchet) (OneLatch.place name) a k b →
          Run (Box.Slides (latchBox n) (Lifted Ratchet)) (OneLatch.place name) b k a := by
  refine ⟨box_parts, (one_latch n).2.1, fun P name onto Z => ⟨code name Z, ratchet_box onto Z, ?_,
    fun _ _ _ => reset_box⟩⟩
  have e : Lifted (Ratchet (n := n)) = Kept :=
    funext fun s => funext fun t => propext lifted_ratchet
  rw [e]
  exact free_box onto Z

/-! ### The result in one statement -/

/-- **The smallest one-way part.** Take one copy of a part, plates with two places each and rules on
at most three parts each.
* A wheel with three stops that turns one way only makes every finite puzzle.
* A wheel with `m` stops that turns one way only makes every finite puzzle exactly when `m` is at
  least 3.
* Every part that makes every finite puzzle has at least three stops.
* If its turns are slides of one block by one cube, it has at least four places. -/
theorem one_ratchet :
    (∀ (P : Type) (_ : Listed P), P → ∀ Z : Puzzle P, Makes (wheel 3) Z) ∧
    (∀ m, (∀ (P : Type) (_ : Listed P), P → ∀ Z : Puzzle P, Makes (wheel m) Z) ↔ 3 ≤ m) ∧
    (∀ (S : Type) (turns : S → S → Prop),
      (∀ (P : Type) (_ : Listed P), P → ∀ Z : Puzzle P, Makes turns Z) →
      ∃ a b c : S, a ≠ b ∧ b ≠ c ∧ c ≠ a) ∧
    ∀ turns : Place → Place → Prop, (∀ a b, turns a b → Near a b) →
      (∀ (P : Type) (_ : Listed P), P → ∀ Z : Puzzle P, Makes turns Z) →
      ∃ a b c d : Place, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨(part_iff _).2 ((wheel_again 3).2 (Nat.le_refl 3)),
    fun m => (part_iff _).trans (wheel_again m), fun S turns all => ?_, fun turns near all => ?_⟩
  · obtain ⟨a, b, c, ab, bc, ca, _⟩ := three_stops ((part_iff turns).1 all)
    exact ⟨a, b, c, ab, bc, ca⟩
  · obtain ⟨a, b, c, d, h, _⟩ := four_places near ((part_iff turns).1 all)
    exact ⟨a, b, c, d, h⟩

end SmallestRatchet

#print axioms SmallestRatchet.one_ratchet
#print axioms SmallestRatchet.three_stops_enough
#print axioms SmallestRatchet.part_iff
#print axioms SmallestRatchet.part_plays
#print axioms SmallestRatchet.one_part
#print axioms SmallestRatchet.three_stops
#print axioms SmallestRatchet.two_stops
#print axioms SmallestRatchet.wheel_again
#print axioms SmallestRatchet.three_stop_parts
#print axioms SmallestRatchet.tooth_again
#print axioms SmallestRatchet.four_places
#print axioms SmallestRatchet.square_again
#print axioms SmallestRatchet.closed_moves
#print axioms SmallestRatchet.no_ring
#print axioms SmallestRatchet.team_again
#print axioms SmallestRatchet.fair_part
#print axioms SmallestRatchet.reset
#print axioms SmallestRatchet.reset_box
#print axioms SmallestRatchet.ratchet_box
#print axioms SmallestRatchet.one_ratchet_box
