-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
import LatchBase
/-!
One sprung pawl is the one latch.

Prepend `Motion.lean`, `PlatesOnRods.lean` and `OneLatch.lean`.

OneLatch.lean has one box for all puzzles with at most N positions. It needs one house rule: the
latch plate goes in at any time, and it comes out only while the button plate is in. Here nobody
keeps this rule. A hidden pawl with a spring does it. The pawl moves by itself as soon as it can, and
the player has no say in this.

The pawl has two places, up and down. Its spring pushes it down. While the latch is out, it lies
under the pawl and keeps it up. While the button is in, it keeps the pawl up too. So the pawl can be
down only while the latch is in and the button is out, and then it jumps down at once. The pawl blocks
the way of the latch with a flat side. The button has a slope, so it lifts the pawl when it goes in.
The hand can't reach the pawl. FallingLatch.lean has solid blocks that do all this.

What is proved:

* `pawl_is`. Take any puzzle with at most N positions, N at least 3, one-way moves included. Set the
  switches of the box for it. Then the box with the sprung pawl is this puzzle. It shows every
  position, and from every state the plays with k changes lead to the positions that the puzzle
  reaches with k moves. So it does no harm that the pawl moves without being asked.
* `pawl_latch`. Every step of the player keeps the rule `Latch` of OneLatch.lean.
* `lift_run`. Every play of the box with the house rule is a play with the pawl.

No number of hands helps against this pawl, since no hand can hold it. Springs that hands can hold
are treated in SpringHands.lean. There one spring for every hand is needed.

What was known. See OneLatch.lean for the box and FallingLatch.lean for the pawl. A spring bolt with a
slope is an old lock part. A search found no earlier theorem that one such part is enough for every
finite puzzle. That is not a proof that none exists.

What is not covered. The plates and the pawl are joined by rules here and not in one list of cubes.
The plates of PlatesOnRods.lean stop each other through rods, while the button has to push the pawl.
So a common box needs a drawing and a proof of its own. Force, time and friction are not modelled.
-/

namespace SpringLatch
open OneLatch PlatesOnRods

variable {P : Type} {n : Nat}

/-- A state of the box with the pawl. The switches stand as `σ` says. `up` is the place of the
pawl. It can be down only while the latch is in and the button is out. -/
structure State (σ : Fin (n + 3) → Fin (n + 2) → Bool) where
  at_ : Shown n → Bool
  up : Bool
  legal : Legal at_
  kept : Set σ at_
  under : up = false → at_ .latch = true ∧ at_ .button = false

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool}

/-- The pawl jumps down. -/
def Drop (a b : State σ) : Prop := a.up = true ∧ b.up = false ∧ b.at_ = a.at_

/-- Nothing jumps. -/
def Rests (a : State σ) : Prop := ∀ b, ¬ Drop a b

/-- The hand moves one plate. The pawl stays where it is, or the button goes in and lifts it. -/
def Hand (a b : State σ) : Prop :=
  OneMove a.at_ b.at_ ∧ (b.up = a.up ∨
    (a.at_ .button = false ∧ b.at_ .button = true ∧ b.up = true))

/-- The box with the pawl. The pawl is faster than the hand. -/
def pawl (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) : Motion.Mech P :=
  ⟨State σ, fun a b => Drop a b ∨ (Rests a ∧ Hand a b), fun a => reading name a.at_⟩

theorem move_one {I : Type} {s t : I → Bool} (m : OneMove s t) {i j : I} (hi : t i ≠ s i)
    (hj : t j ≠ s j) : i = j := by
  obtain ⟨k, _, rest⟩ := m
  have a : i = k := Classical.byContradiction fun e => hi (rest i e)
  have b : j = k := Classical.byContradiction fun e => hj (rest j e)
  exact a.trans b.symm

/-- **The pawl keeps the rule.** When the player acts, the latch comes out only while the button is
in. -/
theorem pawl_latch {a b : State σ} (rest : Rests a) (s : Hand a b) :
    Moves Latch Legal a.at_ b.at_ := by
  refine ⟨a.legal, b.legal, s.1, fun u i => (b.kept u i).trans (a.kept u i).symm,
    fun into out => ?_⟩
  cases c : a.at_ .button with
  | true => rfl
  | false =>
    exfalso
    rcases s.2 with e | ⟨_, y, _⟩
    · cases u : a.up with
      | true => exact rest ⟨a.at_, false, a.legal, a.kept, fun _ => ⟨into, c⟩⟩ ⟨u, rfl, rfl⟩
      | false =>
        have := (b.under (e.trans u)).1
        rw [out] at this
        exact absurd this (by decide)
    · exact absurd (move_one s.1 (i := .latch) (j := .button) (by rw [into, out]; decide)
        (by rw [c, y]; decide)) (by simp)

variable {name : Fin (n + 3) → P}

/-- A play with the pawl is a play with the house rule. -/
theorem to_run {a b : State σ} {k : Nat} (p : (pawl σ name).Play a k b) :
    Run (Moves Latch Legal) (reading name) a.at_ k b.at_ := by
  induction p with
  | stay => exact .stay
  | still _ s e ih =>
    rcases s with d | ⟨r, s⟩
    · rw [d.2.2]; exact ih
    · exact .still ih (pawl_latch r s) e
  | turn _ s e ih =>
    rcases s with d | ⟨r, s⟩
    · exact absurd (congrArg (reading name) d.2.2) e
    · exact .turn ih (pawl_latch r s) e

/-- The pawl comes to rest. -/
theorem to_rest (a : State σ) :
    ∃ b, (pawl σ name).Play a 0 b ∧ b.at_ = a.at_ ∧ Rests b := by
  by_cases c : Rests a
  · exact ⟨a, .stay, rfl, c⟩
  · obtain ⟨b, hb⟩ := Classical.not_forall.1 c
    have d := Classical.not_not.1 hb
    refine ⟨b, .still .stay (.inl d) (congrArg (reading name) d.2.2), d.2.2, fun e h => ?_⟩
    have := h.1
    rw [d.2.1] at this
    exact absurd this (by decide)

/-- **Every play with the house rule can be made with the pawl.** -/
theorem lift_run (a : State σ) {k : Nat} {t : Shown n → Bool}
    (r : Run (Moves Latch Legal) (reading name) a.at_ k t) :
    ∃ b, (pawl σ name).Play a k b ∧ b.at_ = t := by
  have one : ∀ (b : State σ) (t : Shown n → Bool), Moves Latch Legal b.at_ t →
      ∃ c d, (pawl σ name).Play b 0 c ∧ c.at_ = b.at_ ∧ (pawl σ name).step c d ∧ d.at_ = t := by
    intro b t ⟨_, ht, move, kept, latch⟩
    obtain ⟨c, p, e, rest⟩ := to_rest (name := name) b
    have set : Set σ t := fun u i => (kept u i).trans (b.kept u i)
    rw [← e] at move latch
    have up : (c.up = true ∨ (c.at_ .button = false ∧ t .button = true)) →
        ∃ d, (pawl σ name).step c d ∧ d.at_ = t := fun h =>
      ⟨⟨t, true, ht, set, fun x => absurd x (by decide)⟩,
        .inr ⟨rest, move, h.imp Eq.symm fun x => ⟨x.1, x.2, rfl⟩⟩, rfl⟩
    have all : ∃ d, (pawl σ name).step c d ∧ d.at_ = t := by
      cases u : c.up with
      | true => exact up (.inl u)
      | false =>
        have under := c.under u
        cases x : t .button with
        | true => exact up (.inr ⟨under.2, x⟩)
        | false =>
          have y : t .latch = true := by
            cases y : t .latch with
            | true => rfl
            | false => exact absurd ((latch under.1 y).symm.trans under.2) (by decide)
          exact ⟨⟨t, false, ht, set, fun _ => ⟨y, x⟩⟩, .inr ⟨rest, move, .inl u.symm⟩, rfl⟩
    obtain ⟨d, s, f⟩ := all
    exact ⟨c, d, p, e, s, f⟩
  induction r with
  | stay => exact ⟨a, .stay, rfl⟩
  | still _ m e ih =>
    obtain ⟨b, p, rfl⟩ := ih
    obtain ⟨c, d, q, x, s, rfl⟩ := one b _ m
    exact ⟨d, (p.trans q).still s (e.trans (congrArg (reading name) x).symm), rfl⟩
  | turn _ m e ih =>
    obtain ⟨b, p, rfl⟩ := ih
    obtain ⟨c, d, q, x, s, rfl⟩ := one b _ m
    exact ⟨d, (p.trans q).turn s fun y => e (y.trans (congrArg (reading name) x)), rfl⟩

/-- The same puzzle in the words of PlatesOnRods.lean. -/
def old (Z : Motion.Puzzle P) : PlatesOnRods.Puzzle P := ⟨Z.move, Z.changes⟩

theorem old_route {Z : Motion.Puzzle P} {p q : P} {k : Nat} :
    (old Z).Route p k q ↔ Z.Route p k q := by
  constructor <;> intro r <;> induction r with
  | stay => exact .stay
  | move _ m ih => exact .move ih m

/-- **One sprung pawl is enough for every finite puzzle.** Take a puzzle with at most `n + 3`
positions. Its moves may be one-way. With its switches set, the box in which a hidden pawl jumps by
itself is this puzzle, and the numbers of moves agree. -/
theorem pawl_is (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    (pawl (code name (old Z)) name).Is Z := by
  have calm : ∀ u, Set (code name (old Z)) (calm (code name (old Z)) u) := fun _ _ _ => rfl
  have plays := @latch_plays P n Latch (fun _ _ => wheel_latch) (fun _ _ h => h) name onto (old Z)
  constructor
  · intro p
    obtain ⟨u, hu⟩ := onto p
    exact ⟨⟨_, true, calm_legal _ u, calm u, fun x => absurd x (by decide)⟩,
      (congrArg name (calm_seen _ u)).trans hu⟩
  · intro a k q
    constructor
    · rintro ⟨b, p, rfl⟩
      exact old_route.1 ((plays a.legal b.legal a.kept b.kept k).1 (to_run p))
    · intro r
      obtain ⟨u, hu⟩ := onto q
      have e : reading name (OneLatch.calm (code name (old Z)) u) = q :=
        (congrArg name (calm_seen _ u)).trans hu
      have run := (plays a.legal (calm_legal _ u) a.kept (calm u) k).2
        (by rw [e]; exact old_route.2 r)
      obtain ⟨b, p, f⟩ := lift_run a run
      exact ⟨b, p, (congrArg (reading name) f).trans e⟩

end SpringLatch

#print axioms SpringLatch.pawl_latch
#print axioms SpringLatch.pawl_is
