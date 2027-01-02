-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One theorem behind the weight, the pawl, the magnet, the snap and the ratchet.

Prepend `PlatesOnRods.lean`, `OneLatch.lean`, `Motion.lean`, `OneWeight.lean`, `SpringHands.lean`, `SpringLatch.lean`, `MagnetLatch.lean`, `LimitedPush.lean`, `PushLatch.lean` and `SingleUse.lean`.

Loose rigid parts can always slide back, so they never make a one-way move. Several files add one
more thing, a weight, a sprung pawl, a magnet or a snap, and then get every finite puzzle. This file
says once what they have in common. What is added only has to keep one rule about two of the loose
parts, the latch and the button: **the latch does not come out while the button is out.**

What is proved:

* `one_way_part`. Take the box of sliding solids of `OneLatch.lean` for a finite puzzle and add
  anything to it that keeps the rule and does not get in the way (`Keeper`). Then the box is the
  puzzle, one-way moves included, and the numbers of moves agree. What keeps the rule may move by
  itself, it may need to settle, and it may have any number of states.
* `weight_keeps`, `pawl_keeps`, `magnet_keeps`, `snap_keeps`. A notched weight in a box that is
  turned over, a hidden sprung pawl, a hidden magnet and a snap against a weak hand are four
  examples. `weight_box`, `pawl_box`, `magnet_box` and `snap_box` are the theorems that follow.
* `no_keeper`. If the rule is not kept at all, so that everything that the solids allow can be done,
  the same box is the puzzle with every move made reversible.
* `round_trips`. What is added must be able to come back. Suppose that one part of any mechanism has
  all the one-way steps, and that it can take back each of its steps that lies on a round trip. Then
  every move of the puzzle that lies on a round trip can be reversed. The part must not have
  endlessly many places. With endlessly many the statement is false (`endless_fails`).
* `falling_trips` and `wearing_trips`. Weights that only fall and parts that wear out are two
  examples. `same_class`. So both of them play the same finite puzzles.

What is not covered. How strong a weight, a spring or a magnet has to be, friction, and the time that
it needs. The four examples join the added part to the box by rules and not in one list of cubes. A
peg that pushes a loose plate (`FrictionHolds.lean`) is another board with a proof of its own, and a
ratchet with three stops (`OneRatchet.lean`) is another machine. OneRatchet.lean also says exactly
which parts are enough when the other parts feel every place of the part.

What was known. The theorem for the rule itself is `OneLatch.lean`. `round_trips` is the theorem of
the same name in `OneRatchet.lean`, here for a player who only looks at the shown position. For the
literature see the two files and `research/motion/one_way_parts.md`.
-/

namespace OneWayParts
open Motion

variable {P S : Type}

/-! ### Loose parts with a latch and a button -/

/-- Loose parts. `slide` says what they allow. One part is called the latch and one the button. Each
of the two is in or out. `read` is the position that the player sees. -/
structure Parts (P S : Type) where
  slide : S → S → Prop
  latch : S → Bool
  button : S → Bool
  read : S → P

/-- Everything that the solids allow. -/
def Parts.loose (B : Parts P S) : Mech P := ⟨S, B.slide, B.read⟩

/-- The rule. The latch does not come out while the button is out. -/
def Parts.Rule (B : Parts P S) (s t : S) : Prop :=
  B.latch s = true → B.latch t = false → B.button s = true

/-- One of the four strokes latch in, button in, latch out, button out, in this order, or a slide
that leaves both of them alone. -/
def Parts.Stroke (B : Parts P S) (s t : S) : Prop :=
  (B.latch t, B.button t) = (B.latch s, B.button s) ∨
    (B.latch t, B.button t) = OneLatch.next (B.latch s, B.button s)

/-- The parts with a rule. -/
def Parts.ruled (B : Parts P S) (law : S → S → Prop) : Mech P :=
  ⟨S, fun s t => B.slide s t ∧ law s t, B.read⟩

/-- With the rule the parts play nothing but `Z`, and the four strokes are enough to play all
of `Z`. -/
structure Parts.Holds (B : Parts P S) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ s, B.read s = p
  only : ∀ {s t k}, (B.ruled B.Rule).Play s k t → Z.Route (B.read s) k (B.read t)
  all : ∀ {s k q}, Z.Route (B.read s) k q → ∃ t, (B.ruled B.Stroke).Play s k t ∧ B.read t = q

/-- **Something keeps the rule.** `M` is the box with something added, and `at_ a` says how the loose
parts stand in the state `a`. `rest a` says that nothing is about to move by itself.

* `put`: with the added thing every arrangement of the loose parts is possible.
* `obeys`: in one step the loose parts stay, or they slide as the solids allow and keep the rule.
* `lets`: nothing gets in the way. At rest each of the four strokes and each slide of another part
  can be made, if the solids allow it. Before and after it other things may happen, for example the
  box is turned over. The player sees one change, or none if the slide shows none. -/
structure Keeper (B : Parts P S) (M : Mech P) (at_ : M.State → S) (rest : M.State → Prop) :
    Prop where
  look : ∀ a, M.look a = B.read (at_ a)
  put : ∀ s, ∃ a, rest a ∧ at_ a = s
  obeys : ∀ {a b}, M.step a b → at_ b = at_ a ∨ (B.slide (at_ a) (at_ b) ∧ B.Rule (at_ a) (at_ b))
  lets : ∀ {a t}, rest a → B.slide (at_ a) t → B.Stroke (at_ a) t →
    ∃ k b, M.Play a k b ∧ rest b ∧ at_ b = t ∧
      ((k = 0 ∧ B.read t = B.read (at_ a)) ∨ (k = 1 ∧ B.read t ≠ B.read (at_ a)))

section main

variable {B : Parts P S} {M : Mech P} {at_ : M.State → S} {rest : M.State → Prop} {Z : Puzzle P}

/-- **One thing that keeps the rule is enough.** Every play shows a solution of the puzzle with the
same number of moves, and from every state of rest every solution can be played, from rest to
rest. -/
theorem one_way_part (holds : B.Holds Z) (keeps : Keeper B M at_ rest) :
    (∀ p, ∃ a, rest a ∧ M.look a = p) ∧
    (∀ a k b, M.Play a k b → Z.Route (M.look a) k (M.look b)) ∧
    ∀ a k q, rest a → Z.Route (M.look a) k q → ∃ b, rest b ∧ M.Play a k b ∧ M.look b = q := by
  refine ⟨fun p => ?_, fun a k b p => ?_, fun a k q ra r => ?_⟩
  · obtain ⟨s, e⟩ := holds.shows p
    obtain ⟨a, ra, ea⟩ := keeps.put s
    exact ⟨a, ra, by rw [keeps.look, ea, e]⟩
  · have down : (B.ruled B.Rule).Play (at_ a) k (at_ b) := by
      induction p with
      | stay => exact .stay
      | still _ h e ih =>
        rw [keeps.look, keeps.look] at e
        rcases keeps.obeys h with x | x
        · rw [x]; exact ih
        · exact .still ih x e
      | turn _ h e ih =>
        rw [keeps.look, keeps.look] at e
        rcases keeps.obeys h with x | x
        · exact absurd (by rw [x]) e
        · exact .turn ih x e
    rw [keeps.look, keeps.look]
    exact holds.only down
  · rw [keeps.look] at r
    obtain ⟨t, p, e⟩ := holds.all r
    have up : ∀ {k t}, (B.ruled B.Stroke).Play (at_ a) k t →
        ∃ b, rest b ∧ M.Play a k b ∧ at_ b = t := by
      intro k t p
      induction p with
      | stay => exact ⟨a, ra, .stay, rfl⟩
      | still _ h e ih =>
        obtain ⟨b, rb, p, rfl⟩ := ih
        obtain ⟨j, c, q, rc, ec, zero | one⟩ := keeps.lets rb h.1 h.2
        · obtain ⟨rfl, _⟩ := zero
          exact ⟨c, rc, p.trans q, ec⟩
        · exact absurd e one.2
      | turn _ h e ih =>
        obtain ⟨b, rb, p, rfl⟩ := ih
        obtain ⟨j, c, q, rc, ec, zero | one⟩ := keeps.lets rb h.1 h.2
        · exact absurd zero.2 e
        · obtain ⟨rfl, _⟩ := one
          exact ⟨c, rc, p.trans q, ec⟩
    obtain ⟨b, rb, p, eb⟩ := up p
    exact ⟨b, rb, p, by rw [keeps.look, eb, e]⟩

/-- If every state counts as a state of rest, the whole mechanism is the puzzle. -/
theorem is_puzzle (holds : B.Holds Z) (keeps : Keeper B M at_ fun _ => True) : M.Is Z := by
  obtain ⟨shows, only, all⟩ := one_way_part holds keeps
  refine ⟨fun p => (shows p).imp fun _ h => h.2, fun a k q => ⟨?_, fun r => ?_⟩⟩
  · rintro ⟨b, p, rfl⟩
    exact only a k b p
  · obtain ⟨b, _, p, e⟩ := all a k q trivial r
    exact ⟨b, p, e⟩

end main

/-! ### The box of OneLatch.lean -/

section box

open OneLatch PlatesOnRods SpringLatch

variable {n : Nat}

/-- The pieces of OneLatch.lean with their rules, switches set as `σ` says. -/
def pieces (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) :
    Parts P { s : Shown n → Bool // Legal s ∧ OneLatch.Set σ s } where
  slide s t := OneMove s.1 t.1
  latch s := s.1 .latch
  button s := s.1 .button
  read s := reading name s.1

/-- The closed box of sliding solids. It has 3 N^2 + 4 N - 8 parts for N = n + 3 positions. -/
noncomputable def solids (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) :
    Parts P { a : (latchBox n).Part → PlatesOnRods.Place // Ready σ a } where
  slide a b := ∃ p, Slide p a.1 b.1
  latch a := (latchBox n).look a.1 .latch
  button a := (latchBox n).look a.1 .button
  read a := place name a.1

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool} {name : Fin (n + 3) → P}

theorem solids_fair (a b) (h : (solids σ name).slide a b) : (solids σ name).slide b a :=
  h.imp fun _ => slide_symm

/-- Plays on the box as they are written in OneLatch.lean. -/
theorem run_solids {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    {law' : { a // Ready σ a } → { a // Ready σ a } → Prop}
    (same : ∀ a b, law ((latchBox n).look a.1) ((latchBox n).look b.1) ↔
      Kept ((latchBox n).look a.1) ((latchBox n).look b.1) ∧ law' a b)
    (kept : ∀ s t, law s t → Kept s t) {a : { a // Ready σ a }} {k : Nat} {c} :
    Run (Box.Slides (latchBox n) law) (place name) a.1 k c ↔
      ∃ h : Ready σ c, ((solids σ name).ruled law').Play a k ⟨c, h⟩ := by
  constructor
  · intro p
    have ready : ∀ {b c}, Ready σ b → Box.Slides (latchBox n) law b c → Ready σ c := fun h s =>
      ⟨s.2.1, fun u i => (kept _ _ s.2.2.2 u i).trans (h.2 u i)⟩
    induction p with
    | stay => exact ⟨a.2, .stay⟩
    | still _ h e ih =>
      obtain ⟨hb, q⟩ := ih
      exact ⟨ready hb h, q.still ⟨h.2.2.1, ((same ⟨_, hb⟩ ⟨_, ready hb h⟩).1 h.2.2.2).2⟩ e⟩
    | turn _ h e ih =>
      obtain ⟨hb, q⟩ := ih
      exact ⟨ready hb h, q.turn ⟨h.2.2.1, ((same ⟨_, hb⟩ ⟨_, ready hb h⟩).1 h.2.2.2).2⟩ e⟩
  · rintro ⟨h, p⟩
    have go : ∀ {k b}, ((solids σ name).ruled law').Play a k b →
        Run (Box.Slides (latchBox n) law) (place name) a.1 k b.1 := by
      clear p h
      intro k b p
      have one : ∀ {b c : { a // Ready σ a }}, ((solids σ name).ruled law').step b c →
          Box.Slides (latchBox n) law b.1 c.1 := fun {b c} s =>
        ⟨b.2.1, c.2.1, s.1, (same b c).2 ⟨fun u i => (c.2.2 u i).trans (b.2.2 u i).symm, s.2⟩⟩
      induction p with
      | stay => exact .stay
      | still _ s e ih => exact .still ih (one s) e
      | turn _ s e ih => exact .turn ih (one s) e
    exact go p

/-- **The box of sliding solids with the rule is the puzzle.** This is `OneLatch.latch_box`. -/
theorem solids_hold (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    (solids (code name (old Z)) name).Holds Z := by
  have loose := latch_box (law := Latch) (fun _ _ => wheel_latch) (fun _ _ h => h) onto (old Z)
  have strict := latch_box (law := Wheel) (fun _ _ h => h) (fun _ _ => wheel_latch) onto (old Z)
  refine ⟨fun p => ?_, fun {s t k} p => ?_, fun {s k q} r => ?_⟩
  · obtain ⟨a, ha, e⟩ := loose.shows p
    exact ⟨⟨a, ha⟩, e⟩
  · refine old_route.1 ((loose.same k s.1 t.1 s.2 t.2).1 ?_)
    exact (run_solids (fun _ _ => Iff.rfl) fun _ _ h => h.1).2 ⟨t.2, p⟩
  · obtain ⟨b, hb, e⟩ := loose.shows q
    subst e
    have run := (strict.same k s.1 b s.2 hb).2 (old_route.2 r)
    obtain ⟨h, p⟩ := (run_solids (fun _ _ => Iff.rfl) fun _ _ h => h.1).1 run
    exact ⟨⟨b, h⟩, p, rfl⟩

/-- The same for the pieces without solids. This is `OneLatch.latch_plays`. -/
theorem pieces_hold (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    (pieces (code name (old Z)) name).Holds Z := by
  have loose := @latch_plays P n Latch (fun _ _ => wheel_latch) (fun _ _ h => h) name onto (old Z)
  have strict := @latch_plays P n Wheel (fun _ _ h => h) (fun _ _ => wheel_latch) name onto (old Z)
  have kept : ∀ s t : { s : Shown n → Bool // Legal s ∧ OneLatch.Set (code name (old Z)) s },
      Kept s.1 t.1 := fun s t u i => (t.2.2 u i).trans (s.2.2 u i).symm
  refine ⟨fun p => ?_, fun {s t k} p => ?_, fun {s k q} r => ?_⟩
  · obtain ⟨u, hu⟩ := onto p
    exact ⟨⟨calm _ u, calm_legal _ u, fun _ _ => rfl⟩, (congrArg name (calm_seen _ u)).trans hu⟩
  · refine old_route.1 ((loose s.2.1 t.2.1 s.2.2 t.2.2 k).1 ?_)
    induction p with
    | stay => exact .stay
    | @still k b c _ h e ih => exact .still ih ⟨b.2.1, c.2.1, h.1, kept b c, h.2⟩ e
    | @turn k b c _ h e ih => exact .turn ih ⟨b.2.1, c.2.1, h.1, kept b c, h.2⟩ e
  · obtain ⟨u, hu⟩ := onto q
    have e : reading name (calm (code name (old Z)) u) = q := (congrArg name (calm_seen _ u)).trans hu
    have run := (strict s.2.1 (calm_legal (code name (old Z)) u) s.2.2 (fun _ _ => rfl) k).2
      (e.symm ▸ old_route.2 r)
    have up : ∀ {k t}, Run (Moves Wheel Legal) (reading name) s.1 k t →
        ∃ h, ((pieces (code name (old Z)) name).ruled (pieces _ name).Stroke).Play s k ⟨t, h⟩ := by
      intro k t p
      induction p with
      | stay => exact ⟨s.2, .stay⟩
      | still _ h e ih =>
        obtain ⟨hb, q⟩ := ih
        exact ⟨⟨h.2.1, fun u i => (h.2.2.2.1 u i).trans (hb.2 u i)⟩, q.still ⟨h.2.2.1, h.2.2.2.2⟩ e⟩
      | turn _ h e ih =>
        obtain ⟨hb, q⟩ := ih
        exact ⟨⟨h.2.1, fun u i => (h.2.2.2.1 u i).trans (hb.2 u i)⟩, q.turn ⟨h.2.2.1, h.2.2.2.2⟩ e⟩
    obtain ⟨h, p⟩ := up run
    exact ⟨⟨_, h⟩, p, e⟩

/-- **Without the rule nothing one-way is left.** If all slides of the solids are possible at any
time, the same box is the puzzle with every move made reversible. Any spoiled lock does this: a hand
that is strong enough for the snap, or that can hold the pawl. -/
theorem no_keeper (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    (solids (code name (old Z)) name).loose.Is (SpringHands.both Z) := by
  have free := free_box onto (old Z)
  have back : ∀ {p q k}, (OneLatch.both (old Z)).Route p k q ↔ (SpringHands.both Z).Route p k q := by
    intro p q k
    constructor <;> intro r <;> induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih m
  have same : ∀ {a b k}, (solids (code name (old Z)) name).loose.Play a k b ↔
      ((solids (code name (old Z)) name).ruled fun _ _ => True).Play a k b := by
    intro a b k
    constructor <;> intro p
    · induction p with
      | stay => exact .stay
      | still _ h e ih => exact .still ih ⟨h, trivial⟩ e
      | turn _ h e ih => exact .turn ih ⟨h, trivial⟩ e
    · have go : ∀ {k c}, ((solids (code name (old Z)) name).ruled fun _ _ => True).Play a k c →
          (solids (code name (old Z)) name).loose.Play a k c := by
        clear p
        intro k c p
        induction p with
        | stay => exact .stay
        | still _ h e ih => exact .still ih h.1 e
        | turn _ h e ih => exact .turn ih h.1 e
      exact go p
  refine ⟨fun p => ?_, fun a k q => ⟨?_, fun r => ?_⟩⟩
  · obtain ⟨a, ha, e⟩ := free.shows p
    exact ⟨⟨a, ha⟩, e⟩
  · rintro ⟨b, p, rfl⟩
    refine back.1 ((free.same k a.1 b.1 a.2 b.2).1 ?_)
    exact (run_solids (fun _ _ => (and_iff_left trivial).symm) fun _ _ h => h).2 ⟨b.2, same.1 p⟩
  · obtain ⟨b, hb, e⟩ := free.shows q
    subst e
    have run := (free.same k a.1 b a.2 hb).2 (back.2 r)
    obtain ⟨h, p⟩ := (run_solids (fun _ _ => (and_iff_left trivial).symm) fun _ _ h => h).1 run
    exact ⟨⟨b, h⟩, same.2 p, rfl⟩

end box

/-! ### Four things that keep the rule -/

/-- A stroke keeps the rule. -/
theorem Parts.Stroke.rule {B : Parts P S} {s t : S} (h : B.Stroke s t) : B.Rule s t := by
  intro a b
  unfold Parts.Stroke at h
  rw [a, b] at h
  cases c : B.button s with
  | true => rfl
  | false =>
    rw [c] at h
    simp [OneLatch.next] at h

/-- Plays in the words of OneLatch.lean. -/
theorem run_iff {step : S → S → Prop} {read : S → P} {a b : S} {k : Nat} :
    OneLatch.Run step read a k b ↔ (Mech.mk S step read).Play a k b := by
  constructor <;> intro p <;> induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

/-- **The notched weight.** The hand never touches it, and the box may be turned over. It works with
any loose parts. -/
theorem weight_keeps (B : Parts P S) (fair : ∀ s t, B.slide s t → B.slide t s) :
    Keeper B ((OneWeight.weighted B.slide fair B.latch B.button).mech B.read)
      (fun x => x.1.parts) fun _ => True where
  look _ := rfl
  put s := (OneWeight.weight_stands s).imp fun _ e => ⟨trivial, e⟩
  obeys h := OneWeight.weight_obeys h
  lets {a t} _ h o := by
    obtain ⟨b, c, p, eb, s, ec⟩ := OneWeight.weight_lets (read := B.read) a ⟨h, o.rule⟩
    obtain ⟨k, q, x⟩ := Mech.Play.one s
    have lb : ((OneWeight.weighted B.slide fair B.latch B.button).mech B.read).look b =
      B.read a.1.parts := congrArg B.read eb
    have lc : ((OneWeight.weighted B.slide fair B.latch B.button).mech B.read).look c =
      B.read t := congrArg B.read ec
    rw [lb, lc] at x
    exact ⟨0 + k, c, p.trans q, trivial, ec, by rwa [Nat.zero_add]⟩

/-- **The hidden sprung pawl** of SpringLatch.lean. -/
theorem pawl_keeps {n : Nat} (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) :
    Keeper (pieces σ name) (SpringLatch.pawl σ name) (fun a => ⟨a.at_, a.legal, a.kept⟩)
      fun _ => True where
  look _ := rfl
  put s := ⟨⟨s.1, true, s.2.1, s.2.2, fun h => absurd h (by decide)⟩, trivial, rfl⟩
  obeys h := by
    rcases h with d | ⟨r, h⟩
    · exact .inl (Subtype.ext d.2.2)
    · exact .inr ⟨h.1, (SpringLatch.pawl_latch r h).2.2.2.2⟩
  lets {a t} _ h o := by
    have m : OneLatch.Moves OneLatch.Latch OneLatch.Legal a.at_ t.1 :=
      ⟨a.legal, t.2.1, h, fun u i => (t.2.2 u i).trans (a.kept u i).symm, o.rule⟩
    by_cases e : OneLatch.reading name t.1 = OneLatch.reading name a.at_
    · obtain ⟨b, p, eb⟩ := SpringLatch.lift_run (name := name) a (.still .stay m e)
      exact ⟨0, b, p, trivial, Subtype.ext eb, .inl ⟨rfl, e⟩⟩
    · obtain ⟨b, p, eb⟩ := SpringLatch.lift_run (name := name) a (.turn .stay m e)
      exact ⟨0 + 1, b, p, trivial, Subtype.ext eb, .inr ⟨rfl, e⟩⟩

/-- The loose parts in the words of MagnetLatch.lean. -/
def magnetic (B : Parts P S) : MagnetLatch.Solids S := ⟨B.slide, B.latch, B.button⟩

/-- **The hidden magnet** of MagnetLatch.lean, with a driver outside of the box. It works with any
loose parts. The states of rest are those in which the magnet does not want to move or can't. -/
theorem magnet_keeps (B : Parts P S) :
    Keeper B ⟨S × Bool, (magnetic B).Step, fun s => B.read s.1⟩ Prod.fst (magnetic B).Calm where
  look _ := rfl
  put s := ⟨(s, B.latch s), fun w => by
    rcases w with ⟨a, b⟩ | ⟨a, b, _⟩ <;> exact absurd (a.symm.trans b) (by decide), rfl⟩
  obeys h := by
    cases h with
    | hand _ h e => exact .inr ⟨h, fun a b => absurd (a.symm.trans (e.symm.trans b)) (by decide)⟩
    | driver => exact .inl rfl
    | magnet w h e =>
      refine .inr ⟨h, fun a _ => ?_⟩
      rcases w with ⟨w, _⟩ | ⟨_, _, w⟩
      · exact absurd (w.symm.trans a) (by decide)
      · exact w
  lets {a t} r h o := by
    have calm : (magnetic B).Calm (t, B.latch t) := fun w => by
      rcases w with ⟨a, b⟩ | ⟨a, b, _⟩ <;> exact absurd (a.symm.trans b) (by decide)
    have m : (magnetic B).Ruled a.1 t := ⟨h, o.rule⟩
    by_cases e : B.read t = B.read a.1
    · exact ⟨0, _, run_iff.1 (((magnetic B).same B.read r calm).2 (.still .stay m e)), calm, rfl,
        .inl ⟨rfl, e⟩⟩
    · exact ⟨0 + 1, _, run_iff.1 (((magnetic B).same B.read r calm).2 (.turn .stay m e)), calm, rfl,
        .inr ⟨rfl, e⟩⟩

/-- The loose parts with a latch that snaps between two wells, for a hand that can do the work `F`
in each push. `S b` is the landscape of the latch while the button is in place `b`. -/
def snapping (B : Parts P S) (L : Bool → LimitedPush.Springs Int Bool) (F : Int) : Mech P :=
  B.ruled fun s t => B.latch t ≠ B.latch s → PushLatch.Can L F (B.button s) (B.latch s) (B.latch t)

/-- **The snap against a weak hand** of PushLatch.lean. It works with any loose parts. -/
theorem snap_keeps (B : Parts P S) (L : Bool → LimitedPush.Springs Int Bool) (F : Int)
    (into : PushLatch.Can L F false false true) (out : PushLatch.Can L F true true false)
    (stuck : ¬ PushLatch.Can L F false true false) :
    Keeper B (snapping B L F) id fun _ => True where
  look _ := rfl
  put s := ⟨s, trivial, rfl⟩
  obeys {s t} h := by
    refine .inr ⟨h.1, fun a b => ?_⟩
    have a : B.latch s = true := a
    have b : B.latch t = false := b
    have h := h.2 (by rw [a, b]; decide)
    rw [a, b] at h
    show B.button s = true
    cases c : B.button s with
    | true => rfl
    | false => rw [c] at h; exact absurd h stuck
  lets {s t} _ h o := by
    have law : (snapping B L F).step s t := by
      refine ⟨h, fun ne => ?_⟩
      have o : B.Stroke s t := o
      unfold Parts.Stroke at o
      rcases o with o | o
      · exact absurd (Prod.mk.inj o).1 ne
      · revert o ne
        cases B.latch s <;> cases B.button s <;> cases B.latch t <;> cases B.button t <;>
          simp [OneLatch.next, into, out]
    obtain ⟨k, p, x⟩ := Mech.Play.one law
    exact ⟨k, t, p, trivial, rfl, x⟩

section boxes

open OneLatch SpringLatch

variable {n : Nat} {name : Fin (n + 3) → P}

/-- **The box of sliding solids with one weight is the puzzle.** There are 3 N^2 + 4 N - 8 solids for
N = n + 3 positions, and the box may be turned over. -/
theorem weight_box (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    ((OneWeight.weighted (solids (code name (old Z)) name).slide solids_fair
      (solids (code name (old Z)) name).latch (solids (code name (old Z)) name).button).mech
        (solids (code name (old Z)) name).read).Is Z :=
  is_puzzle (solids_hold onto Z) (weight_keeps _ solids_fair)

/-- The pieces with the hidden pawl are the puzzle. This is `SpringLatch.pawl_is`. -/
theorem pawl_box (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    (pawl (code name (old Z)) name).Is Z :=
  is_puzzle (pieces_hold onto Z) (pawl_keeps _ _)

/-- The box of sliding solids with one magnet. This is `MagnetLatch.one_magnet`, also for plays that
end before the magnet rests. -/
theorem magnet_box (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    let B := solids (code name (old Z)) name
    let M : Mech P := ⟨_, (magnetic B).Step, fun s => B.read s.1⟩
    (∀ p, ∃ a, (magnetic B).Calm a ∧ M.look a = p) ∧
    (∀ a k b, M.Play a k b → Z.Route (M.look a) k (M.look b)) ∧
    ∀ a k q, (magnetic B).Calm a → Z.Route (M.look a) k q →
      ∃ b, (magnetic B).Calm b ∧ M.Play a k b ∧ M.look b = q :=
  one_way_part (solids_hold onto Z) (magnet_keeps _)

/-- The box of sliding solids with one snap. This is `PushLatch.snap_box`. -/
theorem snap_box : ∃ (L : Bool → LimitedPush.Springs Int Bool) (F : Int),
    ∀ {P : Type} {n : Nat} {name : Fin (n + 3) → P}, (∀ p, ∃ u, name u = p) →
      ∀ Z : Motion.Puzzle P, (snapping (solids (code name (old Z)) name) L F).Is Z := by
  obtain ⟨L, F, a, b, c⟩ := PushLatch.pair_exists
  exact ⟨L, F, fun onto Z => is_puzzle (solids_hold onto Z) (snap_keeps _ L F a b c)⟩

end boxes

/-! ### What is added must be able to come back -/

/-- A walk of one part from place to place. -/
inductive Way {E : Type} (Go : E → E → Prop) (e : E) : E → Prop
  | stay : Way Go e e
  | step {f g} : Way Go e f → Go f g → Way Go e g

theorem Way.trans {E : Type} {Go : E → E → Prop} {e f g : E} (a : Way Go e f) (b : Way Go f g) :
    Way Go e g := by
  induction b with
  | stay => exact a
  | step _ h ih => exact .step ih h

section trips

variable {M : Mech P} {Z : Puzzle P} {E : Type} {part : M.State → E} {Go : E → E → Prop}

theorem play_way (moves : ∀ a b, M.step a b → part b = part a ∨ Go (part a) (part b)) {a b k}
    (p : M.Play a k b) : Way Go (part a) (part b) := by
  induction p with
  | stay => exact .stay
  | still _ h _ ih | turn _ h _ ih =>
    rcases moves _ _ h with e | g
    · rw [e]; exact ih
    · exact ih.step g

/-- A play can be taken back if the part has a way back. -/
theorem play_back (moves : ∀ a b, M.step a b → part b = part a ∨ Go (part a) (part b))
    (fair : ∀ a b, M.step a b → (part b = part a ∨ Go (part b) (part a)) → M.step b a)
    (trips : ∀ e f, Go e f → Way Go f e → Go f e) {a b k} (p : M.Play a k b) :
    Way Go (part b) (part a) → M.Play b k a := by
  have rev : ∀ {k b c}, M.Play a k b → M.step b c → Way Go (part c) (part a) →
      M.step c b ∧ Way Go (part b) (part a) := by
    intro k b c p h back
    rcases moves _ _ h with e | g
    · exact ⟨fair _ _ h (.inl e), e ▸ back⟩
    · exact ⟨fair _ _ h (.inr (trips _ _ g (back.trans (play_way moves p)))),
        (Way.step .stay g).trans back⟩
  induction p with
  | stay => exact fun _ => .stay
  | still p h e ih =>
    intro back
    obtain ⟨h', back⟩ := rev p h back
    have q := (Mech.Play.still (M := M) .stay h' e.symm).trans (ih back)
    rwa [Nat.zero_add] at q
  | turn p h e ih =>
    intro back
    obtain ⟨h', back⟩ := rev p h back
    have q := (Mech.Play.turn (M := M) .stay h' fun x => e x.symm).trans (ih back)
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- **A one-way move on a round trip needs a part that goes round.** One part of the mechanism, or
several parts together, has all the one-way steps.

* `moves`: in one step the part stays, or it goes one step of its own.
* `fair`: a step can be taken back whenever the part can go back.
* `trips`: the part can take back each of its steps that lies on a round trip of the part.
* `again`: in an endless row of plays the part comes to some place twice.

Then every move of the puzzle that lies on a round trip of the puzzle can be reversed. -/
theorem round_trips (moves : ∀ a b, M.step a b → part b = part a ∨ Go (part a) (part b))
    (fair : ∀ a b, M.step a b → (part b = part a ∨ Go (part b) (part a)) → M.step b a)
    (trips : ∀ e f, Go e f → Way Go f e → Go f e)
    (again : ∀ f : Nat → M.State, (∀ i, ∃ k, M.Play (f i) k (f (i + 1))) →
      ∃ i j, i < j ∧ part (f i) = part (f j))
    (is : M.Is Z) {p q : P} {k : Nat} (m : Z.move p q) (r : Z.Route q k p) : Z.move q p := by
  -- From every state that shows `p` the player goes to `q` and then back to `p`.
  have go : ∀ s : { s // M.look s = p }, ∃ t, M.Play s.1 1 t ∧ M.look t = q ∧
      ∃ u : { u // M.look u = p }, M.Play t k u.1 := by
    intro ⟨s, e⟩
    obtain ⟨t, a, et⟩ := (is.same s 1 q).2 (by rw [e]; exact .move .stay m)
    obtain ⟨u, b, eu⟩ := (is.same t k p).2 (by rw [et]; exact r)
    exact ⟨t, a, et, ⟨u, eu⟩, b⟩
  obtain ⟨s0, e0⟩ := is.shows p
  let next : { s // M.look s = p } → { s // M.look s = p } := fun s =>
    (go s).choose_spec.2.2.choose
  let f : Nat → { s // M.look s = p } := fun i => Nat.rec ⟨s0, e0⟩ (fun _ s => next s) i
  have round : ∀ i, ∃ t, M.Play (f i).1 1 t ∧ M.look t = q ∧ M.Play t k (f (i + 1)).1 := fun i =>
    ⟨_, (go (f i)).choose_spec.1, (go (f i)).choose_spec.2.1,
      (go (f i)).choose_spec.2.2.choose_spec⟩
  obtain ⟨i, j, lt, same⟩ := again (fun i => (f i).1) fun i =>
    let ⟨_, a, _, b⟩ := round i; ⟨_, a.trans b⟩
  obtain ⟨t, a, et, b⟩ := round i
  have far : ∀ d, Way Go (part (f (i + 1)).1) (part (f (i + 1 + d)).1) := by
    intro d
    induction d with
    | zero => exact .stay
    | succ d ih =>
      obtain ⟨_, a, _, b⟩ := round (i + 1 + d)
      exact ih.trans (play_way moves (a.trans b))
  have home : Way Go (part t) (part (f i).1) := by
    have w := (play_way moves b).trans (far (j - (i + 1)))
    rw [show i + 1 + (j - (i + 1)) = j by omega, ← same] at w
    exact w
  have back := (is.same t 1 p).1 ⟨(f i).1, play_back moves fair trips a home, (f i).2⟩
  rw [et] at back
  cases back with
  | move r m => cases r; exact m

/-- A part with finitely many places comes to some place twice. -/
theorem finite_again [Listed E] (f : Nat → M.State) :
    ∃ i j, i < j ∧ part (f i) = part (f j) := by
  obtain ⟨i, j, lt, _, e⟩ := two_share (Listed.all : List E) (fun i => part (f i))
    fun _ _ => Listed.complete _
  exact ⟨i, j, lt, e⟩

end trips

/-- **Weights that only fall.** This is `OneWeight.no_lift`, got from `round_trips`. -/
theorem falling_trips {M : Mech P} {Z : Puzzle P} (falls : OneWeight.Falls M) (is : M.Is Z)
    {p q : P} {k : Nat} (m : Z.move p q) (r : Z.Route q k p) : Z.move q p := by
  obtain ⟨H, falls⟩ := falls
  have down : ∀ {e f : Nat}, Way (fun e f => f < e) e f → f ≤ e := by
    intro e f w
    induction w with
    | stay => exact Nat.le_refl _
    | step _ h ih => omega
  refine round_trips (part := H) (Go := fun e f => f < e) (fun a b h => ?_) (fun a b h x => ?_)
    (fun e f h w => ?_) ?_ is m r
  · have := (falls a b h).1
    omega
  · have := (falls a b h).1
    exact (falls a b h).2 (by omega)
  · have := down w
    omega
  · have go : ∀ n (f : Nat → M.State), H (f 0) ≤ n → (∀ i, ∃ k, M.Play (f i) k (f (i + 1))) →
        ∃ i j, i < j ∧ H (f i) = H (f j) := by
      intro n
      induction n with
      | zero =>
        intro f small play
        obtain ⟨_, p⟩ := play 0
        have le : H (f 1) ≤ H (f 0) := (OneWeight.falls_play falls p).1
        exact ⟨0, 1, by decide, by omega⟩
      | succ n ih =>
        intro f small play
        obtain ⟨_, p⟩ := play 0
        have le : H (f 1) ≤ H (f 0) := (OneWeight.falls_play falls p).1
        by_cases e : H (f 0) = H (f 1)
        · exact ⟨0, 1, by decide, e⟩
        · obtain ⟨i, j, lt, e⟩ := ih (fun i => f (i + 1)) (by show H (f 1) ≤ n; omega)
            fun i => play (i + 1)
          exact ⟨i + 1, j + 1, by omega, e⟩
    exact fun f play => go _ f (Nat.le_refl _) play

/-- **Parts that wear out are falling weights.** The height is the number of uses that are left. -/
theorem wearing_falls {M : Mech P} {n : Nat} {r : Fin n → Nat} (K : SingleUse.Kit M r) :
    OneWeight.Falls M := by
  refine ⟨fun s => SingleUse.total r - K.spent s, fun a b h => ?_⟩
  have up := K.step_le h
  have top : K.spent b ≤ SingleUse.total r := SingleUse.total_le (K.limit b)
  simp only
  exact ⟨by omega, fun e => K.step_back h (by omega)⟩

theorem wearing_trips {M : Mech P} {Z : Puzzle P} {n : Nat} {r : Fin n → Nat}
    (K : SingleUse.Kit M r) (is : M.Is Z) {p q : P} {k : Nat} (m : Z.move p q)
    (r : Z.Route q k p) : Z.move q p := falling_trips (wearing_falls K) is m r

/-- **Falling weights and parts that work once play the same finite puzzles**, those in which every
move on a round trip can be reversed. -/
theorem same_class [Listed P] (Z : Puzzle P) :
    ((∃ M : Mech P, OneWeight.Falls M ∧ M.Is Z) ↔ ∀ p q k, Z.move p q → Z.Route q k p → Z.move q p) ∧
    ((∃ (n : Nat) (M : Mech P), Nonempty (SingleUse.Kit M fun _ : Fin n => 1) ∧ M.Is Z) ↔
      ∀ p q k, Z.move p q → Z.Route q k p → Z.move q p) := by
  refine ⟨(OneWeight.only_falling Z).1, ⟨fun ⟨_, _, ⟨K⟩, is⟩ _ _ _ m r => wearing_trips K is m r,
    fun round => ?_⟩⟩
  have flat : ∀ {p k m q}, SingleUse.Trail Z p k m q → (∃ l, Z.Route q l p) → m = 0 := by
    intro p k m q t
    induction t with
    | stay => exact fun _ => rfl
    | both _ h _ ih => exact fun ⟨_, back⟩ => ih ⟨_, OneWeight.Route.join (.move .stay h) back⟩
    | once t h no _ =>
      exact fun ⟨_, back⟩ => absurd (round _ _ _ h (OneWeight.Route.join back t.route)) no
  have few := (SingleUse.loops_iff Z).2 fun p k m t => flat t ⟨0, .stay⟩
  exact ⟨_, (SingleUse.single_use_iff Z _).2 few⟩

/-- Three positions in a ring, and every move goes forward. -/
def ring : Puzzle (Fin 3) where
  move i j := j.val = (i.val + 1) % 3
  changes i h := by omega

/-- A long row of parts that each work once. State `s` has used `s` of them, and there is no end. -/
abbrev endless : Mech (Fin 3) := ⟨Nat, fun s t => t = s + 1, fun s => ⟨s % 3, by omega⟩⟩

/-- **With an endless supply the statement is false.** The part never comes to a place twice, so it
can take back every step that lies on a round trip, since there is none. Still the mechanism is the
ring, in which every move lies on a round trip and no move can be reversed. -/
theorem endless_fails : endless.Is ring ∧ (∀ s t : Nat, endless.step s t → s < t) ∧
    (∀ i : Fin 3, ∃ j, ring.move i j ∧ ring.Route j 2 i ∧ ¬ ring.move j i) := by
  refine ⟨Mech.is_iff.2 ⟨fun s p => p = endless.look s, Match.of_steps (fun r => r) ?_ ?_,
    fun s => ⟨_, rfl⟩, fun p => ⟨p.val, Fin.ext (by show p.val = p.val % 3; omega)⟩⟩,
    fun s _ h => h ▸ Nat.lt_succ_self s, ?_⟩
  · intro (s : Nat) p (t : Nat) e h
    have h : t = s + 1 := h
    subst h
    subst e
    have m : ring.move (endless.look s) (endless.look (s + 1)) := by
      show (s + 1) % 3 = (s % 3 + 1) % 3
      omega
    have ne : endless.look (s + 1) ≠ endless.look s := fun e => ring.changes _ (e ▸ m)
    exact ⟨1, _, .turn .stay m ne, rfl, fun e => absurd e ne, fun _ => rfl⟩
  · intro (s : Nat) p q e h
    subst e
    have h : q.val = (s % 3 + 1) % 3 := h
    have e : q = endless.look (s + 1) := Fin.ext (by show q.val = (s + 1) % 3; omega)
    have ne : q ≠ endless.look s := fun e => by
      have e : q.val = s % 3 := congrArg Fin.val e
      omega
    exact ⟨1, s + 1, .turn .stay rfl (by rw [← e]; exact ne), e, fun x => absurd x ne, fun _ => rfl⟩
  · intro i
    have step : ∀ i : Nat, ∀ h : i < 3, ring.move ⟨i, h⟩ ⟨(i + 1) % 3, by omega⟩ := fun _ _ => rfl
    refine ⟨⟨(i.val + 1) % 3, by omega⟩, rfl, ?_, fun h => ?_⟩
    · refine .move (.move .stay (step _ _)) ?_
      show i.val = ((((i.val + 1) % 3 + 1) % 3) + 1) % 3
      omega
    · have h : i.val = ((i.val + 1) % 3 + 1) % 3 := h
      omega

end OneWayParts

#print axioms OneWayParts.one_way_part
#print axioms OneWayParts.weight_box
#print axioms OneWayParts.pawl_box
#print axioms OneWayParts.magnet_box
#print axioms OneWayParts.snap_box
#print axioms OneWayParts.no_keeper
#print axioms OneWayParts.round_trips
#print axioms OneWayParts.falling_trips
#print axioms OneWayParts.wearing_trips
#print axioms OneWayParts.same_class
#print axioms OneWayParts.endless_fails
