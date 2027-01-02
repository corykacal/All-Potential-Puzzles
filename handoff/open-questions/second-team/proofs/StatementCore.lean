-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
When is an object a puzzle?

A puzzle is a set of positions with moves, which may be one-way. A machine has states, steps and a
reading, which is the position that a state shows. A step that keeps the reading is hidden.

`Implements`: what the machine shows is allowed, and from every hidden state every allowed move can
be made after some hidden steps. `Exact`: in addition every position is shown, and hidden steps join
any two states with the same reading.

What is proved:

* `same_plays`, `same_counts`, `same_state_counts`. `Implements` means the same plays, and also the
  same exact numbers of moves, from every hidden state. `Exact` means this between every two states.
* `implements_iff_branching`. `Implements` is branching bisimulation with the reading.
* `Implements.glue`, `Exact.glue`, `Implements.cover`. Both notions are kept when two machines share
  parts that are visible, and covering can be done afterwards.
* `every_housing`, `weakest`, `every_housing_states`. `Implements` is the weakest useful notion that
  survives when the object is built into a larger one.
* `Within.glue`. The hidden work before a move adds up when machines are glued.
* `two_way`, `one_latch_enough`. Steps that can be taken back give only moves that can be taken back.
  Two pictures, one button and one latch give every puzzle, one-way moves included.
* Small examples keep the notions apart: `shortcut`, `start_counts_not_kept`, `detour_start`,
  `two_sheets`, `swapped_buttons`, `idle_ring`, `hidden_pin_jams`.

Nothing here is about solids or sizes. Lean 4.12, core only.
-/
namespace StatementCore

variable {P Q R S T U C L : Type}

/-! ### Puzzles and machines -/

/-- A puzzle is a collection of positions with moves between them. A move may be one-way. It only
has to change the position. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- `Z.Walk p w q`: from `p` the puzzle can be played to `q`, and `w` lists the positions after
each move. -/
inductive Puzzle.Walk (Z : Puzzle P) : P → List P → P → Prop
  | stay {p} : Walk Z p [] p
  | move {p q w r} : Z.move p q → Walk Z q w r → Walk Z p (q :: w) r

/-- A machine has states and steps. The reading tells which position a state shows. Nothing else
about the state is visible. -/
structure Machine (S P : Type) where
  step : S → S → Prop
  read : S → P

/-- `M.Play s w t`: from `s` the machine can be played to `t`, and `w` lists the positions that
the player sees after each change of the reading. Steps that keep the reading are hidden and free. -/
inductive Machine.Play (M : Machine S P) : S → List P → S → Prop
  | stay {s} : Play M s [] s
  | hidden {s t w u} : M.step s t → M.read t = M.read s → Play M t w u → Play M s w u
  | shown {s t w u} : M.step s t → M.read t ≠ M.read s → Play M t w u →
      Play M s (M.read t :: w) u

/-- A puzzle seen as a machine without hidden states. -/
def Puzzle.self (Z : Puzzle P) : Machine P P := ⟨Z.move, id⟩

/-- **The machine implements the puzzle.** What is shown is allowed, and from every hidden state
every allowed move can be made after some hidden steps. -/
structure Machine.Implements (M : Machine S P) (Z : Puzzle P) : Prop where
  sound : ∀ s t, M.step s t → M.read t ≠ M.read s → Z.move (M.read s) (M.read t)
  lift : ∀ s q, Z.move (M.read s) q → ∃ m t, M.Play s [] m ∧ M.step m t ∧ M.read t = q

/-- **The machine is the puzzle exactly.** In addition every position is shown, and hidden steps
lead from every state to every other state with the same reading. -/
structure Machine.Exact (M : Machine S P) (Z : Puzzle P) extends M.Implements Z : Prop where
  onto : ∀ p, ∃ s, M.read s = p
  settled : ∀ s t, M.read s = M.read t → M.Play s [] t

section Basics

variable {M : Machine S P} {Z : Puzzle P} {s t u : S} {v w : List P} {p q : P}

theorem Machine.Play.append (h : M.Play s v t) (k : M.Play t w u) : M.Play s (v ++ w) u := by
  induction h with
  | stay => exact k
  | hidden a b _ ih => exact .hidden a b (ih k)
  | shown a b _ ih => exact .shown a b (ih k)

theorem Machine.Play.quiet (h : M.Play s [] t) : M.read t = M.read s := by
  generalize e : ([] : List P) = w at h
  induction h with
  | stay => rfl
  | hidden _ b _ ih => rw [ih e, b]
  | shown => cases e

/-- A set of states that hidden steps do not leave. -/
theorem Machine.Play.inside {I : S → Prop}
    (keep : ∀ s t, I s → M.step s t → M.read t = M.read s → I t)
    (h : M.Play s [] t) (i : I s) : I t := by
  generalize e : ([] : List P) = w at h
  induction h with
  | stay => exact i
  | hidden a b _ ih => exact ih (keep _ _ i a b) e
  | shown => cases e

/-- A set of states that no step leaves. -/
theorem Machine.Play.within {I : S → Prop} (keep : ∀ s t, I s → M.step s t → I t)
    (h : M.Play s w t) (i : I s) : I t := by
  induction h with
  | stay => exact i
  | hidden a _ _ ih => exact ih (keep _ _ i a)
  | shown a _ _ ih => exact ih (keep _ _ i a)

theorem Puzzle.Walk.within {I : P → Prop} (keep : ∀ s t, I s → Z.move s t → I t)
    (h : Z.Walk p w q) (i : I p) : I q := by
  induction h with
  | stay => exact i
  | move a _ ih => exact ih (keep _ _ i a)

/-- A play that shows exactly one change is hidden steps, one shown step and hidden steps. -/
theorem Machine.Play.one (h : M.Play s [q] u) :
    ∃ m t, M.Play s [] m ∧ M.step m t ∧ M.read t ≠ M.read m ∧ M.read t = q ∧ M.Play t [] u := by
  generalize e : [q] = w at h
  induction h with
  | stay => cases e
  | hidden a b _ ih =>
    obtain ⟨m, t, x, y⟩ := ih e
    exact ⟨m, t, .hidden a b x, y⟩
  | shown a b c _ =>
    cases e
    exact ⟨_, _, .stay, a, b, rfl, c⟩

/-- If every shown step is allowed, then what is shown is a walk of the puzzle. -/
theorem Machine.Play.walk (h : ∀ s t, M.step s t → M.read t ≠ M.read s → Z.move (M.read s) (M.read t))
    (k : M.Play s w t) : Z.Walk (M.read s) w (M.read t) := by
  induction k with
  | stay => exact .stay
  | hidden _ b _ ih => rw [← b]; exact ih
  | shown a b _ ih => exact .move (h _ _ a b) ih

theorem Machine.Implements.shows (h : M.Implements Z) (k : M.Play s w t) :
    Z.Walk (M.read s) w (M.read t) := k.walk h.sound

/-- Every walk of the puzzle can be played from every hidden state. -/
theorem Machine.Implements.plays (h : M.Implements Z) (k : Z.Walk p w q) :
    ∀ s, M.read s = p → ∃ t, M.Play s w t ∧ M.read t = q := by
  induction k with
  | stay => exact fun s e => ⟨s, .stay, e⟩
  | @move p r w q a _ ih =>
    intro s e
    obtain ⟨m, t, x, y, z⟩ := h.lift s r (e ▸ a)
    obtain ⟨u, k, l⟩ := ih t z
    have n : M.read t ≠ M.read m := by
      rw [z, x.quiet, e]
      intro c
      exact Z.changes p (c ▸ a)
    have := x.append (.shown y n k)
    rw [z] at this
    exact ⟨u, this, l⟩

end Basics

/-! ### Which question does the notion answer? -/

section Questions

variable {M : Machine S P} {Z : Puzzle P}

/-- **Same plays from every hidden state.** -/
theorem same_plays :
    M.Implements Z ↔ ∀ s w q, (∃ t, M.Play s w t ∧ M.read t = q) ↔ Z.Walk (M.read s) w q := by
  constructor
  · intro h s w q
    constructor
    · rintro ⟨t, k, rfl⟩
      exact h.shows k
    · exact fun k => h.plays k s rfl
  · intro h
    constructor
    · intro s t a b
      have := (h s [M.read t] (M.read t)).mp ⟨t, .shown a b .stay, rfl⟩
      cases this with | move a _ => exact a
    · intro s q a
      obtain ⟨t, k, _⟩ := (h s [q] q).mpr (.move a .stay)
      obtain ⟨m, t, x, y, _, z, _⟩ := k.one
      exact ⟨m, t, x, y, z⟩

/-- `k` shown moves lead from `s` to `t`. -/
def Machine.Count (M : Machine S P) (s : S) (k : Nat) (t : S) : Prop :=
  ∃ w, w.length = k ∧ M.Play s w t

/-- `k` moves of the puzzle lead from `p` to `q`. -/
def Puzzle.Count (Z : Puzzle P) (p : P) (k : Nat) (q : P) : Prop :=
  ∃ w, w.length = k ∧ Z.Walk p w q

theorem one_move {p q : P} : Z.Count p 1 q ↔ Z.move p q := by
  constructor
  · rintro ⟨w, e, k⟩
    cases k with
    | stay => cases e
    | move a k =>
      cases k with
      | stay => exact a
      | move => cases e
  · exact fun a => ⟨[q], rfl, .move a .stay⟩

theorem no_move {p q : P} : Z.Count p 0 q ↔ p = q := by
  constructor
  · rintro ⟨w, e, k⟩
    cases k with
    | stay => rfl
    | move => cases e
  · rintro rfl
    exact ⟨[], rfl, .stay⟩

/-- **Same exact numbers of moves from every hidden state.** Implementing a puzzle means exactly
this: whatever the hidden parts are doing, the same positions can be shown after exactly `k`
moves. It is enough to ask for one move. -/
theorem same_counts :
    M.Implements Z ↔ ∀ s k q, (∃ t, M.Count s k t ∧ M.read t = q) ↔ Z.Count (M.read s) k q := by
  constructor
  · intro h s k q
    constructor
    · rintro ⟨t, ⟨w, e, k⟩, rfl⟩
      exact ⟨w, e, h.shows k⟩
    · rintro ⟨w, e, k⟩
      obtain ⟨t, k, l⟩ := h.plays k s rfl
      exact ⟨t, ⟨w, e, k⟩, l⟩
  · intro h
    constructor
    · intro s t a b
      exact one_move.mp ((h s 1 (M.read t)).mp ⟨t, ⟨[M.read t], rfl, .shown a b .stay⟩, rfl⟩)
    · intro s q a
      obtain ⟨t, ⟨w, e, k⟩, f⟩ := (h s 1 q).mpr (one_move.mpr a)
      match w, e with
      | [r], _ =>
        obtain ⟨m, t', x, y, _, _, l⟩ := k.one
        exact ⟨m, t', x, y, by rw [← l.quiet, f]⟩

/-- **Same exact numbers of moves between every two states.** This is the stronger notion. -/
theorem same_state_counts :
    M.Exact Z ↔ (∀ p, ∃ s, M.read s = p) ∧
      ∀ s k t, M.Count s k t ↔ Z.Count (M.read s) k (M.read t) := by
  constructor
  · intro h
    refine ⟨h.onto, fun s k t => ⟨?_, ?_⟩⟩
    · rintro ⟨w, e, k⟩
      exact ⟨w, e, h.shows k⟩
    · rintro ⟨w, e, k⟩
      obtain ⟨u, k, l⟩ := h.plays k s rfl
      have := k.append (h.settled u t l)
      rw [List.append_nil] at this
      exact ⟨w, e, this⟩
  · rintro ⟨onto, h⟩
    refine ⟨same_counts.mpr fun s k q => ⟨?_, ?_⟩, onto, ?_⟩
    · rintro ⟨t, k, rfl⟩
      exact (h _ _ _).mp k
    · intro k
      obtain ⟨t, rfl⟩ := onto q
      exact ⟨t, (h _ _ _).mpr k, rfl⟩
    · intro s t e
      obtain ⟨w, l, k⟩ := (h s 0 t).mpr (no_move.mpr e)
      cases w with
      | nil => exact k
      | cons => cases l

end Questions

/-! ### Branching bisimulation -/

/-- Runs of silent actions. -/
inductive Silent (A : S → Option L → S → Prop) : S → S → Prop
  | stay {s} : Silent A s s
  | step {s t u} : A s none t → Silent A t u → Silent A s u

/-- Branching bisimulation between two systems with labelled steps, where `none` is the silent
label (van Glabbeek and Weijland). Endless silent runs are not compared. -/
structure Branching (A : S → Option L → S → Prop) (B : T → Option L → T → Prop)
    (R : S → T → Prop) : Prop where
  forth : ∀ s t a s', R s t → A s a s' →
    (a = none ∧ R s' t) ∨ ∃ m t', Silent B t m ∧ R s m ∧ B m a t' ∧ R s' t'
  back : ∀ s t a t', R s t → B t a t' →
    (a = none ∧ R s t') ∨ ∃ m s', Silent A s m ∧ R m t ∧ A m a s' ∧ R s' t'

/-- The labelled steps of a machine. A shown step carries the new reading as its label. -/
inductive Machine.Labelled (M : Machine S P) : S → Option P → S → Prop
  | hidden {s t} : M.step s t → M.read t = M.read s → Labelled M s none t
  | shown {s t} : M.step s t → M.read t ≠ M.read s → Labelled M s (some (M.read t)) t

theorem silent_play {M : Machine S P} {s t : S} (h : Silent M.Labelled s t) : M.Play s [] t := by
  induction h with
  | stay => exact .stay
  | step a _ ih => cases a with | hidden a b => exact .hidden a b ih

theorem play_silent {M : Machine S P} {s t : S} (h : M.Play s [] t) : Silent M.Labelled s t := by
  generalize e : ([] : List P) = w at h
  induction h with
  | stay => exact .stay
  | hidden a b _ ih => exact .step (.hidden a b) (ih e)
  | shown => cases e

/-- **Implementing is branching bisimulation.** A machine implements a puzzle exactly when some
branching bisimulation relates every state to the position that it shows. -/
theorem implements_iff_branching {M : Machine S P} {Z : Puzzle P} :
    M.Implements Z ↔ ∃ R, Branching M.Labelled Z.self.Labelled R ∧ ∀ s, R s (M.read s) := by
  constructor
  · intro h
    refine ⟨fun s p => M.read s = p, ⟨?_, ?_⟩, fun _ => rfl⟩
    · rintro s _ a s' rfl k
      cases k with
      | hidden _ b => exact .inl ⟨rfl, b⟩
      | shown a b => exact .inr ⟨_, M.read s', .stay, rfl, .shown (h.sound _ _ a b) b, rfl⟩
    · rintro s _ a q rfl k
      cases k with
      | hidden a b => exact absurd (b ▸ a) (Z.changes _)
      | shown a b =>
        obtain ⟨m, t, x, y, z⟩ := h.lift s q a
        have e := x.quiet
        have n : M.read t ≠ M.read m := by rw [z, e]; exact b
        refine .inr ⟨m, t, play_silent x, e, ?_, z⟩
        have := Machine.Labelled.shown y n
        rw [z] at this
        exact this
  · rintro ⟨R, h, r⟩
    have still : ∀ {p q}, Silent Z.self.Labelled p q → p = q := by
      intro p q k
      cases k with
      | stay => rfl
      | @step _ t _ a _ =>
        cases a with
        | hidden a b =>
          cases (show t = p from b)
          exact absurd a (Z.changes _)
    constructor
    · intro s t a b
      rcases h.forth s _ _ t (r s) (.shown a b) with ⟨e, _⟩ | ⟨m, q, x, _, y, _⟩
      · cases e
      · cases still x
        generalize e : some (M.read t) = l at y
        cases y with
        | hidden => cases e
        | shown c _ =>
          cases e
          exact c
    · intro s q a
      have n : (q : P) ≠ M.read s := fun e => Z.changes _ (e ▸ a)
      rcases h.back s _ (some q) q (r s) (Machine.Labelled.shown (M := Z.self) a n) with
        ⟨e, _⟩ | ⟨m, t, x, _, y, _⟩
      · cases e
      · generalize e : some q = l at y
        cases y with
        | hidden => cases e
        | shown c _ =>
          cases e
          exact ⟨m, t, silent_play x, c, rfl⟩

/-! ### Gluing two machines along shared parts -/

/-- Pairs that agree about the shared parts. -/
def Fit (f : S → C) (g : T → C) : Type := { x : S × T // f x.1 = g x.2 }

theorem Fit.same {f : S → C} {g : T → C} {x y : Fit f g} (a : x.1.1 = y.1.1) (b : x.1.2 = y.1.2) :
    x = y := Subtype.ext (Prod.ext a b)

/-- Two steps side by side. Either one side steps and the other side rests, or both sides step
because the shared parts move. -/
def Joint (A : S → S → Prop) (B : T → T → Prop) (f : S → C) (g : T → C) (x y : Fit f g) : Prop :=
  (A x.1.1 y.1.1 ∧ x.1.2 = y.1.2) ∨ (x.1.1 = y.1.1 ∧ B x.1.2 y.1.2) ∨
    (A x.1.1 y.1.1 ∧ B x.1.2 y.1.2 ∧ f x.1.1 ≠ f y.1.1)

/-- Two puzzles that share parts. The maps `f` and `g` read the shared parts. -/
def Puzzle.glue (Z : Puzzle P) (Y : Puzzle Q) (f : P → C) (g : Q → C) : Puzzle (Fit f g) where
  move := Joint Z.move Y.move f g
  changes x h := by
    rcases h with ⟨a, _⟩ | ⟨_, a⟩ | ⟨a, _⟩
    · exact Z.changes _ a
    · exact Y.changes _ a
    · exact Z.changes _ a

/-- Two machines that share parts which both of them show. -/
def Machine.glue (M : Machine S P) (N : Machine T Q) (f : P → C) (g : Q → C) :
    Machine (Fit (fun s => f (M.read s)) (fun t => g (N.read t))) (Fit f g) where
  step := Joint M.step N.step _ _
  read x := ⟨(M.read x.1.1, N.read x.1.2), x.2⟩

section Glue

variable {M : Machine S P} {N : Machine T Q} {Z : Puzzle P} {Y : Puzzle Q} {f : P → C} {g : Q → C}

theorem left_quiet {s m : S} {t : T} (h : M.Play s [] m) (e : f (M.read s) = g (N.read t)) :
    ∃ e', (M.glue N f g).Play ⟨(s, t), e⟩ [] ⟨(m, t), e'⟩ := by
  generalize i : ([] : List P) = w at h
  induction h with
  | stay => exact ⟨e, .stay⟩
  | @hidden s r _ _ a b _ ih =>
    have d : f (M.read r) = g (N.read t) := by rw [b]; exact e
    obtain ⟨e', k⟩ := ih d i
    exact ⟨e', .hidden (M := M.glue N f g) (s := ⟨(s, t), e⟩) (t := ⟨(r, t), d⟩)
      (.inl ⟨a, rfl⟩) (Fit.same b rfl) k⟩
  | shown => cases i

theorem right_quiet {s : S} {t m : T} (h : N.Play t [] m) (e : f (M.read s) = g (N.read t)) :
    ∃ e', (M.glue N f g).Play ⟨(s, t), e⟩ [] ⟨(s, m), e'⟩ := by
  generalize i : ([] : List Q) = w at h
  induction h with
  | stay => exact ⟨e, .stay⟩
  | @hidden t r _ _ a b _ ih =>
    have d : f (M.read s) = g (N.read r) := by rw [b]; exact e
    obtain ⟨e', k⟩ := ih d i
    exact ⟨e', .hidden (M := M.glue N f g) (s := ⟨(s, t), e⟩) (t := ⟨(s, r), d⟩)
      (.inr (.inl ⟨rfl, a⟩)) (Fit.same rfl b) k⟩
  | shown => cases i

/-- **Implementations can be glued.** If two machines implement two puzzles, and the shared parts
are visible, then the glued machine implements the glued puzzle. -/
theorem Machine.Implements.glue (h : M.Implements Z) (k : N.Implements Y) :
    (M.glue N f g).Implements (Z.glue Y f g) := by
  constructor
  · rintro ⟨⟨s, t⟩, e⟩ ⟨⟨s', t'⟩, e'⟩ a n
    rcases a with ⟨a, b⟩ | ⟨b, a⟩ | ⟨a, b, c⟩
    · cases (show t = t' from b)
      exact .inl ⟨h.sound _ _ a fun i => n (Fit.same i rfl), rfl⟩
    · cases (show s = s' from b)
      exact .inr (.inl ⟨rfl, k.sound _ _ a fun i => n (Fit.same rfl i)⟩)
    · refine .inr (.inr ⟨h.sound _ _ a fun i => c ?_, k.sound _ _ b fun i => c ?_, c⟩)
      · exact congrArg f i.symm
      · exact e.trans ((congrArg g i.symm).trans e'.symm)
  · rintro ⟨⟨s, t⟩, e⟩ ⟨⟨p, q⟩, d⟩ a
    rcases a with ⟨a, b⟩ | ⟨b, a⟩ | ⟨a, b, c⟩
    · obtain ⟨m, s', x, y, z⟩ := h.lift s p a
      obtain ⟨e', x⟩ := left_quiet (N := N) (g := g) (t := t) x e
      have b : N.read t = q := b
      have i : f (M.read s') = g (N.read t) := by rw [z, b]; exact d
      exact ⟨_, ⟨(s', t), i⟩, x, .inl ⟨y, rfl⟩, Fit.same z b⟩
    · obtain ⟨m, t', x, y, z⟩ := k.lift t q a
      obtain ⟨e', x⟩ := right_quiet (M := M) (f := f) (s := s) x e
      have b : M.read s = p := b
      have i : f (M.read s) = g (N.read t') := by rw [z, b]; exact d
      exact ⟨_, ⟨(s, t'), i⟩, x, .inr (.inl ⟨rfl, y⟩), Fit.same b z⟩
    · obtain ⟨m, s', x, y, z⟩ := h.lift s p a
      obtain ⟨n, t', x', y', z'⟩ := k.lift t q b
      obtain ⟨e₁, u⟩ := left_quiet (N := N) (g := g) (t := t) x e
      obtain ⟨e₂, v⟩ := right_quiet (M := M) (f := f) (s := m) x' e₁
      have i : f (M.read s') = g (N.read t') := by rw [z, z']; exact d
      refine ⟨_, ⟨(s', t'), i⟩, u.append v, .inr (.inr ⟨y, y', ?_⟩), Fit.same z z'⟩
      show f (M.read m) ≠ f (M.read s')
      rw [x.quiet, z]
      exact c

/-- **Exact machines can be glued.** -/
theorem Machine.Exact.glue (h : M.Exact Z) (k : N.Exact Y) :
    (M.glue N f g).Exact (Z.glue Y f g) := by
  refine ⟨h.toImplements.glue k.toImplements, ?_, ?_⟩
  · rintro ⟨⟨p, q⟩, e⟩
    obtain ⟨s, rfl⟩ := h.onto p
    obtain ⟨t, rfl⟩ := k.onto q
    exact ⟨⟨(s, t), e⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, e⟩ ⟨⟨s', t'⟩, e'⟩ i
    have i := congrArg Subtype.val i
    obtain ⟨e₁, u⟩ := left_quiet (N := N) (g := g) (t := t)
      (h.settled s s' (congrArg Prod.fst i)) e
    obtain ⟨_, v⟩ := right_quiet (M := M) (f := f) (s := s')
      (k.settled t t' (congrArg Prod.snd i)) e₁
    exact u.append v

end Glue

/-! ### Covering a part of the display -/

/-- The same machine with a coarser reading. -/
def Machine.cover (M : Machine S P) (h : P → Q) : Machine S Q := ⟨M.step, fun s => h (M.read s)⟩

/-- A puzzle seen through a coarser reading. -/
def Puzzle.seen (Z : Puzzle P) (h : P → Q) : Machine P Q := ⟨Z.move, h⟩

section Cover

variable {M : Machine S P} {Z : Puzzle P} {Y : Puzzle Q} {h : P → Q}

theorem cover_quiet {s t : S} (k : M.Play s [] t) : (M.cover h).Play s [] t := by
  generalize i : ([] : List P) = w at k
  induction k with
  | stay => exact .stay
  | hidden a b _ ih => exact .hidden a (congrArg h b) (ih i)
  | shown => cases i

theorem cover_follow (a : M.Implements Z) {p q : P} (k : (Z.seen h).Play p [] q) :
    ∀ s, M.read s = p → ∃ t, (M.cover h).Play s [] t ∧ M.read t = q := by
  generalize i : ([] : List Q) = w at k
  induction k with
  | stay => exact fun s e => ⟨s, .stay, e⟩
  | @hidden p r _ _ b c _ ih =>
    intro s e
    cases i
    obtain ⟨m, t, x, y, z⟩ := a.lift s r (e ▸ b)
    obtain ⟨u, v, l⟩ := ih rfl t z
    refine ⟨u, (cover_quiet x).append (w := []) (.hidden y ?_ v), l⟩
    show h (M.read t) = h (M.read m)
    rw [z, x.quiet, e]
    exact c
  | shown => cases i

/-- **Implementations can be stacked.** Build the machine with all shared parts visible, then
cover what the player should not see. -/
theorem Machine.Implements.cover (a : M.Implements Z) (b : (Z.seen h).Implements Y) :
    (M.cover h).Implements Y := by
  constructor
  · intro s t c n
    exact b.sound _ _ (a.sound s t c fun e => n (congrArg h e)) n
  · intro s q c
    obtain ⟨m, t, x, y, z⟩ := b.lift (M.read s) q c
    obtain ⟨m', x', e⟩ := cover_follow a x s rfl
    obtain ⟨m'', t', u, v, l⟩ := a.lift m' t (e ▸ y)
    exact ⟨m'', t', x'.append (w := []) (cover_quiet u), v, (congrArg h l).trans z⟩

theorem Machine.Exact.cover (a : M.Exact Z) (b : (Z.seen h).Exact Y) :
    (M.cover h).Exact Y := by
  refine ⟨a.toImplements.cover b.toImplements, ?_, ?_⟩
  · intro q
    obtain ⟨p, rfl⟩ := b.onto q
    obtain ⟨s, rfl⟩ := a.onto p
    exact ⟨s, rfl⟩
  · intro s t e
    obtain ⟨m, x, l⟩ := cover_follow a.toImplements (b.settled _ _ e) s rfl
    exact x.append (w := []) (cover_quiet (a.settled m t l))

end Cover

/-! ### The same puzzle in every housing

A housing is any puzzle that shares parts with ours. Solvability in every housing is a question
that a player or a designer can ask without knowing anything about bisimulation. -/

/-- Some play leads from `s` to `t`. -/
def Machine.Reach (M : Machine S P) (s t : S) : Prop := ∃ w, M.Play s w t

/-- Some walk leads from `p` to `q`. -/
def Puzzle.Reach (Z : Puzzle P) (p q : P) : Prop := ∃ w, Z.Walk p w q

/-- From every state the same positions can be reached. -/
def Machine.SameReach (M : Machine S P) (Z : Puzzle P) : Prop :=
  ∀ s q, (∃ t, M.Reach s t ∧ M.read t = q) ↔ Z.Reach (M.read s) q

theorem Puzzle.self_exact (Z : Puzzle P) : Z.self.Exact Z := by
  refine ⟨⟨fun _ _ a _ => a, fun s q a => ⟨s, q, .stay, a, rfl⟩⟩, fun p => ⟨p, rfl⟩, ?_⟩
  rintro s t e
  cases (show s = t from e)
  exact .stay

/-- The puzzle whose only move leads from `p` to `q`. -/
def only (p q : P) (n : p ≠ q) : Puzzle P := ⟨fun a b => a = p ∧ b = q, fun _ h => n (h.1 ▸ h.2)⟩

/-- The puzzle without moves. -/
def still (P : Type) : Puzzle P := ⟨fun _ _ => False, fun _ h => h⟩

section Housing

variable {M : Machine S P} {Z : Puzzle P}

theorem only_lift {p q : P} (n : p ≠ q) {x t w}
    (h : (M.glue (only p q n).self id id).Play x w t) (a : x.1.2 = p) (b : t.1.2 = q) :
    ∃ m u, M.Play x.1.1 [] m ∧ M.step m u ∧ M.read u = q := by
  have key : ∀ x y : Fit (fun s => id (M.read s)) (fun t => id ((only p q n).self.read t)),
      (M.glue (only p q n).self id id).step x y → x.1.2 = p →
      (y.1.2 = p → ∃ m u, M.Play y.1.1 [] m ∧ M.step m u ∧ M.read u = q) →
      ∃ m u, M.Play x.1.1 [] m ∧ M.step m u ∧ M.read u = q := by
    rintro ⟨⟨s, r⟩, e⟩ ⟨⟨s', r'⟩, e'⟩ c a ih
    have e : M.read s = r := e
    have e' : M.read s' = r' := e'
    have a : r = p := a
    rcases c with ⟨c, d⟩ | ⟨d, c⟩ | ⟨c, d, _⟩
    · have d : r = r' := d
      obtain ⟨m, u, i, j⟩ := ih (d ▸ a)
      exact ⟨m, u, .hidden c (by rw [e', e, d]) i, j⟩
    · have d : s = s' := d
      have c : r' = q := c.2
      exact absurd (by rw [← a, ← c, ← e, ← e', d]) n
    · exact ⟨s, s', .stay, c, e'.trans d.2⟩
  induction h with
  | stay => exact absurd (a.symm.trans b) n
  | hidden c _ _ ih => exact key _ _ c a fun d => ih d b
  | shown c _ _ ih => exact key _ _ c a fun d => ih d b

theorem still_kept {x t w} (h : (M.glue (still P).self id id).Play x w t) :
    M.Play x.1.1 [] t.1.1 := by
  have key : ∀ x y : Fit (fun s => id (M.read s)) (fun t => id ((still P).self.read t)),
      (M.glue (still P).self id id).step x y → M.Play y.1.1 [] t.1.1 →
      M.Play x.1.1 [] t.1.1 := by
    rintro ⟨⟨s, r⟩, e⟩ ⟨⟨s', r'⟩, e'⟩ c ih
    have e : M.read s = r := e
    have e' : M.read s' = r' := e'
    rcases c with ⟨c, d⟩ | ⟨_, c⟩ | ⟨_, c, _⟩
    · have d : r = r' := d
      exact .hidden c (by rw [e', e, d]) ih
    · exact c.elim
    · exact c.elim
  induction h with
  | stay => exact .stay
  | hidden c _ _ ih => exact key _ _ c (ih key)
  | shown c _ _ ih => exact key _ _ c (ih key)

/-- **Implementing means solvable alike in every housing.** Build the machine into any housing.
Then the same positions can be reached as in the puzzle with this housing, whatever the hidden
parts are doing at the start. Nothing is said here about the number of moves, and yet it follows
that this number is right as well. -/
theorem every_housing :
    M.Implements Z ↔ ∀ (Q C : Type) (K : Puzzle Q) (f : P → C) (g : Q → C),
      (M.glue K.self f g).SameReach (Z.glue K f g) := by
  constructor
  · intro h Q C K f g x y
    have := same_plays.mp (h.glue (f := f) (g := g) K.self_exact.toImplements)
    constructor
    · rintro ⟨t, ⟨w, k⟩, e⟩
      exact ⟨w, (this x w y).mp ⟨t, k, e⟩⟩
    · rintro ⟨w, k⟩
      obtain ⟨t, k, e⟩ := (this x w y).mpr k
      exact ⟨t, ⟨w, k⟩, e⟩
  · intro h
    constructor
    · intro s t a n
      have n' : M.read s ≠ M.read t := fun e => n e.symm
      let G := M.glue (only _ _ n').self id id
      have c : G.step ⟨(s, M.read s), rfl⟩ ⟨(t, M.read t), rfl⟩ :=
        .inr (.inr ⟨a, ⟨rfl, rfl⟩, n'⟩)
      obtain ⟨w, k⟩ :=
        (h P P (only _ _ n') id id ⟨(s, M.read s), rfl⟩ ⟨(M.read t, M.read t), rfl⟩).mp
          ⟨⟨(t, M.read t), rfl⟩, ⟨_, .shown c (fun e => n (congrArg (fun x => x.1.1) e)) .stay⟩, rfl⟩
      generalize i : (⟨(M.read t, M.read t), rfl⟩ : Fit id id) = y at k
      cases k with
      | stay => exact absurd (congrArg (fun x => x.1.1) i) n
      | @move _ r _ _ a _ =>
        obtain ⟨⟨r₁, r₂⟩, e⟩ := r
        have e : r₁ = r₂ := e
        rcases a with ⟨a, b⟩ | ⟨b, c⟩ | ⟨a, c, _⟩
        · have b : M.read s = r₂ := b
          have a : Z.move (M.read s) r₁ := a
          rw [e, ← b] at a
          exact absurd a (Z.changes _)
        · have b : M.read s = r₁ := b
          have c : r₂ = M.read t := c.2
          exact absurd (by rw [b, e, c]) n'
        · have c : r₂ = M.read t := c.2
          have a : Z.move (M.read s) r₁ := a
          rw [e, c] at a
          exact a
    · intro s q a
      have n : M.read s ≠ q := fun e => Z.changes _ (e ▸ a)
      have c : (Z.glue (only _ _ n) id id).move ⟨(M.read s, M.read s), rfl⟩ ⟨(q, q), rfl⟩ :=
        .inr (.inr ⟨a, ⟨rfl, rfl⟩, n⟩)
      obtain ⟨t, ⟨w, k⟩, e⟩ := (h P P (only _ _ n) id id ⟨(s, M.read s), rfl⟩ ⟨(q, q), rfl⟩).mpr
        ⟨_, .move c .stay⟩
      exact only_lift n k rfl (congrArg (fun x => x.1.2) e)

/-- **The weakest useful notion.** Take any notion of "the machine is the puzzle" that is kept when a
housing is added and that implies that the same positions can be reached. Then it implies
`Implements`. By `Implements.glue` and `every_housing`, `Implements` is itself such a notion. -/
theorem weakest (Is : ∀ {S P : Type}, Machine S P → Puzzle P → Prop)
    (kept : ∀ {S P : Type} {M : Machine S P} {Z : Puzzle P}, Is M Z →
      ∀ (Q C : Type) (K : Puzzle Q) (f : P → C) (g : Q → C), Is (M.glue K.self f g) (Z.glue K f g))
    (reach : ∀ {S P : Type} {M : Machine S P} {Z : Puzzle P}, Is M Z → M.SameReach Z)
    (h : Is M Z) : M.Implements Z :=
  every_housing.mpr fun Q C K f g => reach (kept h Q C K f g)

/-- **The exact notion is the same question about full states.** -/
theorem every_housing_states :
    M.Exact Z ↔ (∀ p, ∃ s, M.read s = p) ∧
      ∀ (Q C : Type) (K : Puzzle Q) (f : P → C) (g : Q → C) x t,
        (M.glue K.self f g).Reach x t ↔
          (Z.glue K f g).Reach ((M.glue K.self f g).read x) ((M.glue K.self f g).read t) := by
  constructor
  · intro h
    refine ⟨h.onto, fun Q C K f g x t => ?_⟩
    have := (same_state_counts.mp (h.glue (f := f) (g := g) K.self_exact)).2
    constructor
    · rintro ⟨w, k⟩
      obtain ⟨v, _, k⟩ := (this x _ t).mp ⟨w, rfl, k⟩
      exact ⟨v, k⟩
    · rintro ⟨w, k⟩
      obtain ⟨v, _, k⟩ := (this x _ t).mpr ⟨w, rfl, k⟩
      exact ⟨v, k⟩
  · rintro ⟨onto, h⟩
    refine ⟨every_housing.mpr fun Q C K f g x y => ?_, onto, ?_⟩
    · constructor
      · rintro ⟨t, k, rfl⟩
        exact (h Q C K f g x t).mp k
      · intro k
        obtain ⟨⟨p, q⟩, e⟩ := y
        obtain ⟨s, rfl⟩ := onto p
        exact ⟨⟨(s, q), e⟩, (h Q C K f g x ⟨(s, q), e⟩).mpr k, rfl⟩
    · intro s t e
      obtain ⟨w, k⟩ := (h P P (still P) id id ⟨(s, M.read s), rfl⟩ ⟨(t, M.read t), rfl⟩).mpr
        ⟨[], by
          have : (M.glue (still P).self id id).read ⟨(s, M.read s), rfl⟩ =
              (M.glue (still P).self id id).read ⟨(t, M.read t), rfl⟩ := Fit.same e e
          rw [this]
          exact .stay⟩
      exact still_kept k

end Housing

/-! ### One fixed start -/

/-- From the state `s` the machine shows the same plays as the puzzle. -/
def Machine.SamePlays (M : Machine S P) (Z : Puzzle P) (s : S) : Prop :=
  ∀ w, (∃ t, M.Play s w t) ↔ ∃ q, Z.Walk (M.read s) w q

/-- `Drive K f g p k w l`: while our side shows the positions `w` after `p`, the housing `K` can
go from `k` to `l`. -/
inductive Drive (K : Puzzle Q) (f : P → C) (g : Q → C) : P → Q → List P → Q → Prop
  | stay {p k} : Drive K f g p k [] k
  | own {p k l w m} : K.move k l → g l = g k → Drive K f g p l w m → Drive K f g p k w m
  | free {p q k w m} : q ≠ p → f q = f p → Drive K f g q k w m → Drive K f g p k (q :: w) m
  | both {p q k l w m} : K.move k l → f q = g l → f p ≠ f q → Drive K f g q l w m →
      Drive K f g p k (q :: w) m

section Start

variable {M : Machine S P} {Z : Puzzle P} {K : Puzzle Q} {f : P → C} {g : Q → C}

theorem drive_out {x t w} (h : (M.glue K.self f g).Play x w t) :
    ∃ v, M.Play x.1.1 v t.1.1 ∧ Drive K f g (M.read x.1.1) x.1.2 v t.1.2 := by
  have key : ∀ t x y : Fit (fun s => f (M.read s)) (fun t => g (K.self.read t)),
      (M.glue K.self f g).step x y →
      (∃ v, M.Play y.1.1 v t.1.1 ∧ Drive K f g (M.read y.1.1) y.1.2 v t.1.2) →
      ∃ v, M.Play x.1.1 v t.1.1 ∧ Drive K f g (M.read x.1.1) x.1.2 v t.1.2 := by
    rintro t ⟨⟨s, r⟩, e⟩ ⟨⟨s', r'⟩, e'⟩ c ⟨v, i, j⟩
    have e : f (M.read s) = g r := e
    have e' : f (M.read s') = g r' := e'
    rcases c with ⟨c, d⟩ | ⟨d, c⟩ | ⟨c, d, n⟩
    · cases (show r = r' from d)
      by_cases b : M.read s' = M.read s
      · refine ⟨v, .hidden c b i, ?_⟩
        show Drive K f g (M.read s) r v t.1.2
        rw [← b]
        exact j
      · exact ⟨_, .shown c b i, .free b (e'.trans e.symm) j⟩
    · cases (show s = s' from d)
      exact ⟨v, i, .own c (e'.symm.trans e) j⟩
    · have b : M.read s' ≠ M.read s := fun b => n (congrArg f b.symm)
      exact ⟨_, .shown c b i, .both d e' n j⟩
  induction h with
  | stay => exact ⟨[], .stay, .stay⟩
  | hidden c _ _ ih => exact key _ _ _ c ih
  | shown c _ _ ih => exact key _ _ _ c ih

/-- One more step in front of a play. -/
theorem Machine.Reach.cons {s t u : S} (a : M.step s t) (h : M.Reach t u) : M.Reach s u := by
  obtain ⟨w, k⟩ := h
  by_cases b : M.read t = M.read s
  · exact ⟨w, .hidden a b k⟩
  · exact ⟨_, .shown a b k⟩

theorem drive_in {p k w l} (h : Drive K f g p k w l) : ∀ {s t} (_ : M.Play s w t)
    (_ : M.read s = p) (e : f (M.read s) = g k),
    ∃ e', (M.glue K.self f g).Reach ⟨(s, k), e⟩ ⟨(t, l), e'⟩ := by
  have wait : ∀ {s w t} (_ : M.Play s w t) (q v) (_ : w = q :: v) {k} (e : f (M.read s) = g k),
      ∃ m u e₁, (M.glue K.self f g).Play ⟨(s, k), e⟩ [] ⟨(m, k), e₁⟩ ∧ M.step m u ∧
        M.read m = M.read s ∧ M.read u = q ∧ M.Play u v t := by
    intro s w t h
    induction h with
    | stay => intro q v i; cases i
    | @hidden s' t' _ _ a b _ ih =>
      intro q v i k e
      have d : f (M.read t') = g k := by rw [b]; exact e
      obtain ⟨m, u, e₁, x, y, z, j⟩ := ih q v i d
      exact ⟨m, u, e₁, .hidden (M := M.glue K.self f g) (s := ⟨(s', k), e⟩)
        (t := ⟨(t', k), d⟩) (.inl ⟨a, rfl⟩) (Fit.same b rfl) x, y,
        z.trans b, j⟩
    | shown a b c _ =>
      intro q v i k e
      cases i
      exact ⟨_, _, e, .stay, a, rfl, rfl, c⟩
  induction h with
  | stay =>
    intro s t k _ e
    obtain ⟨e', x⟩ := left_quiet (N := K.self) k e
    exact ⟨e', _, x⟩
  | @own p k l _ _ a b _ ih =>
    intro s t i j e
    obtain ⟨e', x⟩ := ih i j (e.trans b.symm)
    exact ⟨e', .cons (M := M.glue K.self f g) (t := ⟨(s, l), e.trans b.symm⟩)
      (.inr (.inl ⟨rfl, a⟩)) x⟩
  | @free p q k _ _ _ a _ ih =>
    intro s t i j e
    obtain ⟨m, u, e₁, x, y, z, i⟩ := wait i _ _ rfl e
    have d : f (M.read u) = g k := by rw [i.1, a, ← j]; exact e
    obtain ⟨e', w, r⟩ := ih i.2 i.1 d
    obtain ⟨v, r⟩ := Machine.Reach.cons (M := M.glue K.self f g) (s := ⟨(m, k), e₁⟩)
      (t := ⟨(u, k), d⟩) (.inl ⟨y, rfl⟩) ⟨w, r⟩
    exact ⟨e', _, x.append r⟩
  | @both p q k l _ _ a b n _ ih =>
    intro s t i j e
    obtain ⟨m, u, e₁, x, y, z, i⟩ := wait i _ _ rfl e
    have d : f (M.read u) = g l := by rw [i.1]; exact b
    obtain ⟨e', w, r⟩ := ih i.2 i.1 d
    obtain ⟨v, r⟩ := Machine.Reach.cons (M := M.glue K.self f g) (s := ⟨(m, k), e₁⟩)
      (t := ⟨(u, l), d⟩)
      (.inr (.inr ⟨y, a, by show f (M.read m) ≠ f (M.read u); rw [z, j, i.1]; exact n⟩)) ⟨w, r⟩
    exact ⟨e', _, x.append r⟩

/-- A puzzle without hidden states plays its own walks. -/
theorem self_play {p q : P} {w} : Z.self.Play p w q ↔ Z.Walk p w q := by
  have h := same_plays.mp Z.self_exact.toImplements p w q
  constructor
  · exact fun k => h.mp ⟨q, k, rfl⟩
  · intro k
    obtain ⟨t, k, e⟩ := h.mpr k
    cases (show t = q from e)
    exact k

/-- The script for a list of positions. It only follows the list. -/
def script (P : Type) : Puzzle (P × List P) where
  move a b := a.1 ≠ b.1 ∧ a.2 = b.1 :: b.2
  changes _ h := h.1 rfl

theorem script_word {p : P} {k w l} (h : Drive (script P) id Prod.fst p k w l) (e : k.1 = p)
    (i : l.2 = []) : w = k.2 := by
  induction h with
  | stay => exact i.symm
  | own a b _ _ => exact absurd b.symm a.1
  | free n a _ _ => exact absurd a n
  | both a b _ _ ih =>
    rw [ih b.symm i, a.2]
    exact congrArg (· :: _) b

theorem script_drive {p : P} {w q} (h : Z.Walk p w q) :
    Drive (script P) id Prod.fst p (p, w) w (q, []) := by
  induction h with
  | stay => exact .stay
  | @move p r w q a _ ih =>
    have n : p ≠ r := fun e => Z.changes _ (e ▸ a)
    exact .both (l := (r, w)) ⟨n, rfl⟩ rfl n ih

theorem script_play {s t : S} {w} (h : M.Play s w t) :
    ∃ q, Drive (script P) id Prod.fst (M.read s) (M.read s, w) w (q, []) := by
  induction h with
  | stay => exact ⟨_, .stay⟩
  | hidden _ b _ ih => rw [← b]; exact ih
  | @shown s t w _ _ b _ ih =>
    obtain ⟨q, j⟩ := ih
    exact ⟨q, .both (l := (M.read t, w)) ⟨fun e => b e.symm, rfl⟩ rfl (fun e => b e.symm) j⟩

/-- **One fixed start.** From a fixed start the machine shows the same plays as the puzzle exactly
when every goal of every housing can be reached alike. -/
theorem every_housing_start (s : S) :
    M.SamePlays Z s ↔ ∀ (Q C : Type) (K : Puzzle Q) (f : P → C) (g : Q → C) (k l : Q)
      (e : f (M.read s) = g k),
      (∃ t, (M.glue K.self f g).Reach ⟨(s, k), e⟩ t ∧ t.1.2 = l) ↔
        ∃ y, (Z.glue K f g).Reach ⟨(M.read s, k), e⟩ y ∧ y.1.2 = l := by
  have turn : ∀ (Q C : Type) (K : Puzzle Q) (f : P → C) (g : Q → C) x y,
      (Z.glue K f g).Reach x y ↔ (Z.self.glue K.self f g).Reach x y := by
    intro Q C K f g x y
    have h := same_plays.mp ((Z.self_exact.glue (f := f) (g := g) K.self_exact).toImplements)
    constructor
    · rintro ⟨w, k⟩
      obtain ⟨t, k, e⟩ := (h x w y).mpr k
      cases (show t = y from e)
      exact ⟨w, k⟩
    · rintro ⟨w, k⟩
      exact ⟨w, (h x w y).mp ⟨y, k, rfl⟩⟩
  constructor
  · intro h Q C K f g k l e
    constructor
    · rintro ⟨t, ⟨w, x⟩, rfl⟩
      obtain ⟨v, i, j⟩ := drive_out x
      obtain ⟨q, i⟩ := (h v).mp ⟨_, i⟩
      obtain ⟨e', r⟩ := drive_in j (self_play.mpr i) rfl e
      exact ⟨_, (turn _ _ _ _ _ _ _).mpr r, rfl⟩
    · rintro ⟨y, r, rfl⟩
      obtain ⟨w, x⟩ := (turn _ _ _ _ _ _ _).mp r
      obtain ⟨v, i, j⟩ := drive_out x
      obtain ⟨t, i⟩ := (h v).mpr ⟨_, self_play.mp i⟩
      obtain ⟨e', r⟩ := drive_in j i rfl e
      exact ⟨_, r, rfl⟩
  · intro h w
    have h := h _ P (script P) id Prod.fst (M.read s, w)
    constructor
    · rintro ⟨t, i⟩
      obtain ⟨q, j⟩ := script_play i
      obtain ⟨e', r⟩ := drive_in j i rfl rfl
      obtain ⟨y, r, e⟩ := (h (q, []) rfl).mp ⟨_, r, rfl⟩
      obtain ⟨u, x⟩ := (turn _ _ _ _ _ _ _).mp r
      obtain ⟨v, i, j⟩ := drive_out x
      have := script_word j rfl (by rw [e])
      rw [this] at i
      exact ⟨_, self_play.mp i⟩
    · rintro ⟨q, i⟩
      obtain ⟨e', r⟩ := drive_in (script_drive i) (self_play.mpr i) rfl rfl
      obtain ⟨t, ⟨u, x⟩, e⟩ := (h (q, []) rfl).mpr ⟨_, (turn _ _ _ _ _ _ _).mpr r, rfl⟩
      obtain ⟨v, i, j⟩ := drive_out x
      have := script_word j rfl (by rw [e])
      rw [this] at i
      exact ⟨_, i⟩

end Start

/-! ### Hidden work adds up -/

/-- `n` hidden steps lead from `s` to `t`. -/
inductive Machine.Work (M : Machine S P) : S → Nat → S → Prop
  | stay {s} : Work M s 0 s
  | step {s t n u} : M.step s t → M.read t = M.read s → Work M t n u → Work M s (n + 1) u

/-- From every hidden state every allowed move needs at most `h` hidden steps first. -/
def Machine.Within (M : Machine S P) (Z : Puzzle P) (h : Nat) : Prop :=
  ∀ s q, Z.move (M.read s) q → ∃ m t n, n ≤ h ∧ M.Work s n m ∧ M.step m t ∧ M.read t = q

section Work

variable {M : Machine S P} {N : Machine T Q} {Z : Puzzle P} {Y : Puzzle Q} {f : P → C} {g : Q → C}

theorem Machine.Work.quiet {s t n} (h : M.Work s n t) : M.read t = M.read s := by
  induction h with
  | stay => rfl
  | step _ b _ ih => exact ih.trans b

theorem Machine.Work.append {s t u a b} (h : M.Work s a t) (k : M.Work t b u) :
    M.Work s (a + b) u := by
  induction h with
  | stay => rw [Nat.zero_add]; exact k
  | step x y _ ih => rw [Nat.add_right_comm]; exact .step x y (ih k)

theorem left_work {s m : S} {t : T} {n} (h : M.Work s n m) (e : f (M.read s) = g (N.read t)) :
    ∃ e', (M.glue N f g).Work ⟨(s, t), e⟩ n ⟨(m, t), e'⟩ := by
  induction h with
  | stay => exact ⟨e, .stay⟩
  | @step s r _ _ a b _ ih =>
    have d : f (M.read r) = g (N.read t) := by rw [b]; exact e
    obtain ⟨e', k⟩ := ih d
    exact ⟨e', .step (M := M.glue N f g) (s := ⟨(s, t), e⟩) (t := ⟨(r, t), d⟩)
      (.inl ⟨a, rfl⟩) (Fit.same b rfl) k⟩

theorem right_work {s : S} {t m : T} {n} (h : N.Work t n m) (e : f (M.read s) = g (N.read t)) :
    ∃ e', (M.glue N f g).Work ⟨(s, t), e⟩ n ⟨(s, m), e'⟩ := by
  induction h with
  | stay => exact ⟨e, .stay⟩
  | @step t r _ _ a b _ ih =>
    have d : f (M.read s) = g (N.read r) := by rw [b]; exact e
    obtain ⟨e', k⟩ := ih d
    exact ⟨e', .step (M := M.glue N f g) (s := ⟨(s, t), e⟩) (t := ⟨(s, r), d⟩)
      (.inr (.inl ⟨rfl, a⟩)) (Fit.same rfl b) k⟩

/-- **The hidden work before a move adds up when machines are glued.** -/
theorem Machine.Within.glue {a b : Nat} (h : M.Within Z a) (k : N.Within Y b) :
    (M.glue N f g).Within (Z.glue Y f g) (a + b) := by
  rintro ⟨⟨s, t⟩, e⟩ ⟨⟨p, q⟩, d⟩ c
  rcases c with ⟨c, i⟩ | ⟨i, c⟩ | ⟨c, c', n⟩
  · obtain ⟨m, s', l, j, x, y, z⟩ := h s p c
    obtain ⟨e', x⟩ := left_work (N := N) (g := g) (t := t) x e
    have i : N.read t = q := i
    have o : f (M.read s') = g (N.read t) := by rw [z, i]; exact d
    exact ⟨_, ⟨(s', t), o⟩, l, by omega, x, .inl ⟨y, rfl⟩, Fit.same z i⟩
  · obtain ⟨m, t', l, j, x, y, z⟩ := k t q c
    obtain ⟨e', x⟩ := right_work (M := M) (f := f) (s := s) x e
    have i : M.read s = p := i
    have o : f (M.read s) = g (N.read t') := by rw [z, i]; exact d
    exact ⟨_, ⟨(s, t'), o⟩, l, by omega, x, .inr (.inl ⟨rfl, y⟩), Fit.same i z⟩
  · obtain ⟨m, s', l, j, x, y, z⟩ := h s p c
    obtain ⟨m', t', l', j', x', y', z'⟩ := k t q c'
    obtain ⟨e₁, u⟩ := left_work (N := N) (g := g) (t := t) x e
    obtain ⟨e₂, v⟩ := right_work (M := M) (f := f) (s := m) x' e₁
    have o : f (M.read s') = g (N.read t') := by rw [z, z']; exact d
    refine ⟨_, ⟨(s', t'), o⟩, l + l', by omega, u.append v, .inr (.inr ⟨y, y', ?_⟩), Fit.same z z'⟩
    show f (M.read m) ≠ f (M.read s')
    rw [x.quiet, z]
    exact n

end Work

/-! ### One-way moves -/

/-- **Two-way steps give two-way moves.** If every step of a machine can be taken back, and every
position is shown, then every move of its puzzle can be taken back. -/
theorem two_way {M : Machine S P} {Z : Puzzle P} (h : M.Implements Z)
    (onto : ∀ p, ∃ s, M.read s = p) (back : ∀ s t, M.step s t → M.step t s) :
    ∀ p q, Z.move p q → Z.move q p := by
  intro p q a
  obtain ⟨s, rfl⟩ := onto p
  obtain ⟨m, t, x, y, z⟩ := h.lift s q a
  have n : M.read m ≠ M.read t := by
    rw [x.quiet, z]
    exact fun e => Z.changes _ (e ▸ a)
  have := h.sound t m (back _ _ y) n
  rwa [z, x.quiet] at this

/-- Two pictures of the position, a latch and a button. -/
structure Latched (P : Type) where
  left : P
  right : P
  latch : Bool
  button : Bool

/-- The steps of the machine with one latch. With the latch out the left picture is shown and the
right one can be rewritten. With the latch in it is the other way around. The button goes in only
while both pictures agree, and while it is in nothing is rewritten. The latch goes in when the
puzzle allows the move from the left picture to the right one, or when both agree. It comes out
only while the button is in. -/
inductive LatchStep (Z : Puzzle P) : Latched P → Latched P → Prop
  | right (a b b') : LatchStep Z ⟨a, b, false, false⟩ ⟨a, b', false, false⟩
  | left (a a' b) : LatchStep Z ⟨a, b, true, false⟩ ⟨a', b, true, false⟩
  | push (a l) : LatchStep Z ⟨a, a, l, false⟩ ⟨a, a, l, true⟩
  | release (a l) : LatchStep Z ⟨a, a, l, true⟩ ⟨a, a, l, false⟩
  | click (a b) : Z.move a b → LatchStep Z ⟨a, b, false, false⟩ ⟨a, b, true, false⟩
  | rest (a) : LatchStep Z ⟨a, a, false, false⟩ ⟨a, a, true, false⟩
  | slip (a) : LatchStep Z ⟨a, a, false, true⟩ ⟨a, a, true, true⟩
  | out (a) : LatchStep Z ⟨a, a, true, true⟩ ⟨a, a, false, true⟩

/-- States that fit together. While the button is in, both pictures agree. -/
def Latched.Fits (x : Latched P) : Prop := x.button = true → x.left = x.right

/-- The machine with one latch. -/
def latched (Z : Puzzle P) : Machine { x : Latched P // x.Fits } P where
  step x y := LatchStep Z x.1 y.1
  read x := if x.1.latch = true then x.1.right else x.1.left

/-- Every step can be taken back at once, except that the latch goes in while the button is out. -/
theorem only_clicks {Z : Puzzle P} {x y : Latched P} (h : LatchStep Z x y) : LatchStep Z y x ∨
    (x.latch = false ∧ y.latch = true ∧ x.button = false) := by
  cases h with
  | right a b c => exact .inl (.right a c b)
  | left a b c => exact .inl (.left b a c)
  | push a l => exact .inl (.release a l)
  | release a l => exact .inl (.push a l)
  | click => exact .inr ⟨rfl, rfl, rfl⟩
  | rest => exact .inr ⟨rfl, rfl, rfl⟩
  | slip a => exact .inl (.out a)
  | out a => exact .inl (.slip a)

/-- **One latch is enough.** For every puzzle, one-way moves or not, the machine with two pictures,
one button and one latch is the puzzle exactly. -/
theorem one_latch_enough (Z : Puzzle P) : (latched Z).Exact Z := by
  let base (p : P) : { x : Latched P // x.Fits } := ⟨⟨p, p, false, false⟩, fun h => nomatch h⟩
  let on (a b : P) : { x : Latched P // x.Fits } := ⟨⟨a, b, true, false⟩, fun h => nomatch h⟩
  let off (a b : P) : { x : Latched P // x.Fits } := ⟨⟨a, b, false, false⟩, fun h => nomatch h⟩
  let held (a : P) (l : Bool) : { x : Latched P // x.Fits } := ⟨⟨a, a, l, true⟩, fun _ => rfl⟩
  have one : ∀ {x y : { x : Latched P // x.Fits }}, LatchStep Z x.1 y.1 →
      (latched Z).read y = (latched Z).read x → (latched Z).Play x [] y :=
    fun a b => .hidden a b .stay
  have join : ∀ {x y z}, (latched Z).Play x [] y → (latched Z).Play y [] z →
      (latched Z).Play x [] z := fun h k => h.append (w := []) k
  have home : ∀ x, (latched Z).Play x [] (base ((latched Z).read x)) := by
    rintro ⟨⟨a, b, l, k⟩, ok⟩
    cases l <;> cases k
    · exact one (y := base a) (.right a b a) rfl
    · cases (show a = b from ok rfl)
      exact one (y := base a) (.release a false) rfl
    · exact join (one (y := on b b) (.left a b b) rfl) (join (one (y := held b true) (.push b true) rfl)
        (join (one (y := held b false) (.out b) rfl) (one (y := base b) (.release b false) rfl)))
    · cases (show a = b from ok rfl)
      exact join (one (y := held a false) (.out a) rfl) (one (y := base a) (.release a false) rfl)
  have away : ∀ x, (latched Z).Play (base ((latched Z).read x)) [] x := by
    rintro ⟨⟨a, b, l, k⟩, ok⟩
    cases l <;> cases k
    · exact one (x := base a) (.right a a b) rfl
    · cases (show a = b from ok rfl)
      exact one (x := base a) (.push a false) rfl
    · exact join (one (x := base b) (y := on b b) (.rest b) rfl) (one (.left b a b) rfl)
    · cases (show a = b from ok rfl)
      exact join (one (x := base a) (y := on a a) (.rest a) rfl) (one (.push a true) rfl)
  refine ⟨⟨?_, ?_⟩, fun p => ⟨base p, rfl⟩, ?_⟩
  · rintro ⟨x, _⟩ ⟨y, _⟩ a n
    have a : LatchStep Z x y := a
    cases a with
    | click a b h => exact h
    | _ => exact absurd rfl n
  · intro s q a
    exact ⟨off ((latched Z).read s) q, on ((latched Z).read s) q,
      join (home s) (one (x := base _) (.right _ _ q) rfl), .click _ _ a, rfl⟩
  · intro s t e
    have := away t
    rw [← e] at this
    exact join (home s) this

/-! ### Small examples that separate the notions

All examples are reversible, so none of them uses a one-way step. -/

section Examples

/-- A list of two-way edges between numbered positions. -/
def Edge {n : Nat} (l : List (Nat × Nat)) (a b : Fin n) : Prop :=
  (a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l

instance {n l} (a b : Fin n) : Decidable (Edge l a b) := inferInstanceAs (Decidable (_ ∨ _))

instance {n} (p : Fin n → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (¬ ∀ i, ¬ p i)
    ⟨fun h => Classical.byContradiction fun n => h fun i hi => n ⟨i, hi⟩, fun ⟨i, hi⟩ h => h i hi⟩

/-- At most one hidden step before each move. This is easy to check by listing all cases. -/
theorem short_lift {M : Machine S P} {Z : Puzzle P}
    (sound : ∀ s t, M.step s t → M.read t ≠ M.read s → Z.move (M.read s) (M.read t))
    (lift : ∀ s q, Z.move (M.read s) q → ∃ m, (m = s ∨ M.step s m ∧ M.read m = M.read s) ∧
      ∃ t, M.step m t ∧ M.read t = q) : M.Implements Z := by
  refine ⟨sound, fun s q a => ?_⟩
  obtain ⟨m, e, t, b⟩ := lift s q a
  rcases e with rfl | ⟨c, d⟩
  · exact ⟨m, t, .stay, b⟩
  · exact ⟨m, t, .hidden c d .stay, b⟩

theorem short_settled {M : Machine S P}
    (h : ∀ s t, M.read s = M.read t → s = t ∨ M.step s t) :
    ∀ s t, M.read s = M.read t → M.Play s [] t := by
  intro s t e
  rcases h s t e with rfl | a
  · exact .stay
  · exact .hidden a e.symm .stay

/-- From the state `s` the same positions can be shown after exactly `k` moves. -/
def Machine.StartCounts (M : Machine S P) (Z : Puzzle P) (s : S) : Prop :=
  ∀ k q, (∃ t, M.Count s k t ∧ M.read t = q) ↔ Z.Count (M.read s) k q

/-! **A shortcut.** Reachability alone does not count moves. -/

def line : Puzzle (Fin 3) := ⟨Edge [(0, 1), (1, 2)], by decide⟩

def triangle : Puzzle (Fin 3) := ⟨Edge [(0, 1), (1, 2), (0, 2)], by decide⟩

theorem line_reach : ∀ p q, line.Reach p q := by
  have a : ∀ p q : Fin 3, p = q ∨ Edge [(0, 1), (1, 2)] p q ∨
      ∃ r : Fin 3, Edge [(0, 1), (1, 2)] p r ∧ Edge [(0, 1), (1, 2)] r q := by decide
  intro p q
  rcases a p q with rfl | a | ⟨r, a, b⟩
  · exact ⟨_, .stay⟩
  · exact ⟨_, .move a .stay⟩
  · exact ⟨_, .move a (.move b .stay)⟩

theorem shortcut : triangle.self.SameReach line ∧ ¬ triangle.self.Implements line := by
  constructor
  · intro s q
    refine ⟨fun _ => line_reach _ _, fun _ => ⟨q, ?_, rfl⟩⟩
    have a : ∀ p q : Fin 3, p = q ∨ Edge [(0, 1), (1, 2), (0, 2)] p q := by decide
    rcases a s q with rfl | a
    · exact ⟨_, .stay⟩
    · exact ⟨_, self_play.mpr (.move a .stay)⟩
  · intro h
    have a : Edge [(0, 1), (1, 2), (0, 2)] (0 : Fin 3) 2 := by decide
    have b : ¬ Edge [(0, 1), (1, 2)] (0 : Fin 3) 2 := by decide
    exact b (h.sound 0 2 a (by decide : (2 : Fin 3) ≠ 0))

/-! **Missing roads.** Numbers of moves from the start alone do not survive gluing. From 0 one goes
to 1 or 2, and from there to 3 or 4. The machine lacks the roads 1 to 4 and 2 to 3. -/

def roads : List (Nat × Nat) := [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4)]

def fewer : List (Nat × Nat) := [(0, 1), (0, 2), (1, 3), (2, 4)]

def full : Puzzle (Fin 5) := ⟨Edge roads, by decide⟩

def thin : Puzzle (Fin 5) := ⟨Edge fewer, by decide⟩

/-- A housing that keeps everybody away from position 2. -/
def fence : Puzzle (Fin 5) := ⟨fun a b => a ≠ b ∧ a ≠ 2 ∧ b ≠ 2, fun _ h => h.1 rfl⟩

theorem Puzzle.Walk.snoc {Z : Puzzle P} {p q r w} (h : Z.Walk p w q) (a : Z.move q r) :
    Z.Walk p (w ++ [r]) r := by
  induction h with
  | stay => exact .move a .stay
  | move b _ ih => exact .move b (ih a)

theorem Puzzle.Walk.last {Z : Puzzle P} {p r w} (h : Z.Walk p w r) : ∀ {k}, w.length = k + 1 →
    ∃ v q, v.length = k ∧ Z.Walk p v q ∧ Z.move q r := by
  induction h with
  | stay => intro k e; cases e
  | @move p q w r a b ih =>
    intro k e
    cases k with
    | zero =>
      cases b with
      | stay => exact ⟨[], p, rfl, .stay, a⟩
      | move => cases e
    | succ k =>
      obtain ⟨v, s, i, j, c⟩ := ih (Nat.succ.inj e)
      exact ⟨q :: v, s, congrArg (· + 1) i, .move a j, c⟩

/-- The three sets of positions that occur after some number of moves. -/
def layer : Fin 3 → Fin 5 → Bool
  | 0, q => q == 0
  | 1, q => q == 1 || q == 2
  | 2, q => q == 0 || q == 3 || q == 4

def phase : Nat → Fin 3
  | 0 => 0
  | k + 1 => if phase k = 1 then 2 else 1

theorem counted (l : List (Nat × Nat)) (Z : Puzzle (Fin 5)) (e : Z.move = Edge l)
    (h : ∀ (i : Fin 3) (q : Fin 5), layer (if i = 1 then 2 else 1) q = true ↔
      ∃ p, layer i p = true ∧ Edge l p q) :
    ∀ k q, Z.Count 0 k q ↔ layer (phase k) q = true := by
  intro k
  induction k with
  | zero =>
    intro q
    rw [no_move]
    revert q
    decide
  | succ k ih =>
    intro q
    rw [show phase (k + 1) = if phase k = 1 then 2 else 1 from rfl, h]
    constructor
    · rintro ⟨w, i, j⟩
      obtain ⟨v, p, a, b, c⟩ := j.last i
      exact ⟨p, (ih p).mp ⟨v, a, b⟩, e ▸ c⟩
    · rintro ⟨p, a, b⟩
      obtain ⟨v, i, j⟩ := (ih p).mpr a
      exact ⟨_, by rw [List.length_append, i]; rfl, j.snoc (e ▸ b)⟩

theorem start_counts_not_kept :
    thin.self.StartCounts full 0 ∧
      ¬ (thin.self.glue fence.self id id).StartCounts (full.glue fence id id) ⟨(0, 0), rfl⟩ := by
  constructor
  · intro k q
    have a := counted roads full rfl (by decide) k q
    have b := counted fewer thin rfl (by decide) k q
    show _ ↔ full.Count 0 k q
    rw [a, ← b]
    constructor
    · rintro ⟨t, ⟨w, i, j⟩, e⟩
      cases (show t = q from e)
      exact ⟨w, i, self_play.mp j⟩
    · rintro ⟨w, i, j⟩
      exact ⟨q, ⟨w, i, self_play.mpr j⟩, rfl⟩
  · intro h
    have a : (full.glue fence id id).move ⟨(0, 0), rfl⟩ ⟨(1, 1), rfl⟩ :=
      .inr (.inr (by show Edge roads (0 : Fin 5) 1 ∧ ((0 : Fin 5) ≠ 1 ∧ _) ∧ (0 : Fin 5) ≠ 1; decide))
    have b : (full.glue fence id id).move ⟨(1, 1), rfl⟩ ⟨(4, 4), rfl⟩ :=
      .inr (.inr (by show Edge roads (1 : Fin 5) 4 ∧ ((1 : Fin 5) ≠ 4 ∧ _) ∧ (1 : Fin 5) ≠ 4; decide))
    obtain ⟨t, ⟨w, _, k⟩, e⟩ := (h 2 ⟨(4, 4), rfl⟩).mpr
      ⟨[⟨(1, 1), rfl⟩, ⟨(4, 4), rfl⟩], rfl, .move a (.move b .stay)⟩
    have i : t.1.1 ≠ 2 ∧ t.1.1 ≠ 4 := by
      refine k.within (I := fun t => t.1.1 ≠ 2 ∧ t.1.1 ≠ 4) ?_ (by decide)
      rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ i j
      cases (show a = b from c)
      cases (show a' = b' from c')
      have all : ∀ a a' : Fin 5, a ≠ 2 ∧ a ≠ 4 →
        (Edge fewer a a' ∧ a = a') ∨ (a = a' ∧ (a ≠ a' ∧ a ≠ 2 ∧ a' ≠ 2)) ∨
          (Edge fewer a a' ∧ (a ≠ a' ∧ a ≠ 2 ∧ a' ≠ 2) ∧ a ≠ a') → a' ≠ 2 ∧ a' ≠ 4 := by decide
      exact all a a' i j
    exact i.2 (congrArg (fun x => x.1.1) e)

/-! **A detour.** From the start the machine shows the same plays, but the hidden state can be
wrong. Position 1 has the states 1 and 3, and only state 3 leads on to position 2. -/

def detour : Machine (Fin 4) (Fin 3) where
  step := Edge [(0, 1), (0, 3), (3, 2)]
  read
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 1

/-- The state that is right for going on. -/
def good : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 2

theorem detour_start : detour.SamePlays line 0 ∧ ¬ detour.Implements line := by
  have sound : ∀ s t, detour.step s t → detour.read t ≠ detour.read s →
      line.move (detour.read s) (detour.read t) := by
    show ∀ s t, Edge [(0, 1), (0, 3), (3, 2)] s t → detour.read t ≠ detour.read s →
      Edge [(0, 1), (1, 2)] (detour.read s) (detour.read t)
    decide
  constructor
  · intro w
    constructor
    · rintro ⟨t, k⟩
      exact ⟨_, k.walk sound⟩
    · rintro ⟨q, k⟩
      have go : ∀ p w q, line.Walk p w q → detour.Play (good p) w (good q) := by
        intro p w q k
        induction k with
        | stay => exact .stay
        | @move p r w q a _ ih =>
          have h : ∀ p r : Fin 3, Edge [(0, 1), (1, 2)] p r →
              Edge [(0, 1), (0, 3), (3, 2)] (good p) (good r) ∧
              detour.read (good r) ≠ detour.read (good p) ∧ detour.read (good r) = r := by decide
          obtain ⟨b, c, d⟩ := h p r a
          have := Machine.Play.shown (M := detour) b c ih
          rw [d] at this
          exact this
      exact ⟨_, go _ _ _ k⟩
  · intro h
    obtain ⟨m, t, x, y, z⟩ := h.lift 1 2 (by show Edge [(0, 1), (1, 2)] _ _; decide)
    have i : m = 1 := by
      refine x.inside (I := fun s => s = 1) ?_ rfl
      show ∀ s t : Fin 4, s = 1 → Edge [(0, 1), (0, 3), (3, 2)] s t →
        detour.read t = detour.read s → t = 1
      decide
    have n : ∀ t : Fin 4, Edge [(0, 1), (0, 3), (3, 2)] 1 t → detour.read t ≠ 2 := by decide
    exact n t (i ▸ y) z

/-! **Two sheets.** Every move is possible from every hidden state, but the player can never
change the hidden state. -/

def toggle : Puzzle (Fin 2) := ⟨Edge [(0, 1)], by decide⟩

def sheets : Machine (Fin 4) (Fin 2) where
  step := Edge [(0, 1), (2, 3)]
  read
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 1

theorem two_sheets : sheets.Implements toggle ∧ ¬ sheets.Exact toggle := by
  constructor
  · apply short_lift
    · show ∀ s t, Edge [(0, 1), (2, 3)] s t → sheets.read t ≠ sheets.read s →
        Edge [(0, 1)] (sheets.read s) (sheets.read t)
      decide
    · show ∀ s (q : Fin 2), Edge [(0, 1)] (sheets.read s) q →
        ∃ m, (m = s ∨ Edge [(0, 1), (2, 3)] s m ∧ sheets.read m = sheets.read s) ∧
          ∃ t, Edge [(0, 1), (2, 3)] m t ∧ sheets.read t = q
      decide
  · intro h
    have := (h.settled 0 2 rfl).inside (I := fun s => s = 0) (by
      show ∀ s t : Fin 4, s = 0 → Edge [(0, 1), (2, 3)] s t → sheets.read t = sheets.read s → t = 0
      decide) rfl
    exact absurd this (by decide)

/-! **Swapped buttons.** The machine is exact. Buttons `a` and `b` lead from position 0 to
positions 1 and 2, but a hidden switch tells which one leads where. Button `c` flips the switch.
The player sees only the position. State `p + 3 h` has position `p` and switch `h`. -/

inductive Button | a | b | c

def press : Button → Fin 6 → Fin 6
  | .a, 0 => 1 | .a, 1 => 0 | .a, 3 => 5 | .a, 5 => 3
  | .b, 0 => 2 | .b, 2 => 0 | .b, 3 => 4 | .b, 4 => 3
  | .c, 0 => 3 | .c, 1 => 4 | .c, 2 => 5 | .c, 3 => 0 | .c, 4 => 1 | .c, 5 => 2
  | _, s => s

def place : Fin 6 → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2

def star : Puzzle (Fin 3) := ⟨Edge [(0, 1), (0, 2)], by decide⟩

/-- Some button leads from `s` to `t`. -/
def Presses (s t : Fin 6) : Prop := press .a s = t ∨ press .b s = t ∨ press .c s = t

instance (s t : Fin 6) : Decidable (Presses s t) := inferInstanceAs (Decidable (_ ∨ _))

def buttons : Machine (Fin 6) (Fin 3) := ⟨Presses, place⟩

/-- What the player sees while pressing the buttons of a list. -/
def sees : List Button → Fin 6 → List (Fin 3)
  | [], _ => []
  | x :: l, s => if place (press x s) = place s then sees l (press x s)
      else place (press x s) :: sees l (press x s)

theorem swapped_buttons : buttons.Exact star ∧
    ¬ ∃ l, ∀ s, place s = 0 → sees l s = [1] := by
  constructor
  · refine ⟨short_lift ?_ ?_, ?_, short_settled ?_⟩
    · show ∀ s t, Presses s t → place t ≠ place s → Edge [(0, 1), (0, 2)] (place s) (place t)
      decide
    · show ∀ s (q : Fin 3), Edge [(0, 1), (0, 2)] (place s) q →
        ∃ m, (m = s ∨ Presses s m ∧ place m = place s) ∧ ∃ t, Presses m t ∧ place t = q
      decide
    · show ∀ p, ∃ s, place s = p
      decide
    · show ∀ s t, place s = place t → s = t ∨ Presses s t
      decide
  · rintro ⟨l, h⟩
    have both : ∀ l, ¬ (sees l 0 = [1] ∧ sees l 3 = [1]) := by
      intro l
      induction l with
      | nil => rintro ⟨e, _⟩; cases e
      | cons x l ih =>
        cases x with
        | a =>
          rintro ⟨_, e⟩
          have e : 2 :: sees l 5 = [1] := e
          exact absurd (List.cons.inj e).1 (by decide)
        | b =>
          rintro ⟨e, _⟩
          have e : 2 :: sees l 2 = [1] := e
          exact absurd (List.cons.inj e).1 (by decide)
        | c => exact fun ⟨e, i⟩ => ih ⟨i, e⟩
    exact both l ⟨h 0 rfl, h 3 rfl⟩

/-! **An idle ring.** The machine is exact, but a hidden part can go around a pillar. The puzzle
has one position, no moves and no loops. -/

def ring : Machine (Fin 3) Unit := ⟨fun s t => s ≠ t, fun _ => ()⟩

/-- Two lists of states are the same way from `x` when moves and their immediate reversals may be
put in or taken out. -/
inductive Fold (A : S → S → Prop) : S → List S → List S → Prop
  | refl (x a) : Fold A x a a
  | symm {x a b} : Fold A x a b → Fold A x b a
  | trans {x a b c} : Fold A x a b → Fold A x b c → Fold A x a c
  | cons {x y a b} : A x y → Fold A y a b → Fold A x (y :: a) (y :: b)
  | back {x y} (a) : A x y → Fold A x (y :: x :: a) a

/-- One step around the ring counts 1 in one direction and -1 in the other. -/
def turn (x y : Fin 3) : Int := if y = x + 1 then 1 else if x = y + 1 then -1 else 0

def wind : Fin 3 → List (Fin 3) → Int
  | _, [] => 0
  | x, y :: a => turn x y + wind y a

theorem fold_wind {x a b} (h : Fold ring.step x a b) : wind x a = wind x b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cons _ _ ih => exact congrArg (_ + ·) ih
  | @back x y a _ =>
    have h : ∀ x y : Fin 3, turn x y + turn y x = 0 := by decide
    show turn x y + (turn y x + wind x a) = wind x a
    have := h x y
    omega

theorem idle_ring : ring.Exact (still Unit) ∧ ring.step 0 1 ∧ ring.step 1 2 ∧ ring.step 2 0 ∧
    ¬ Fold ring.step 0 [1, 2, 0] [] := by
  refine ⟨⟨short_lift (fun _ _ _ n => absurd rfl n) (fun _ _ h => h.elim), fun _ => ⟨0, rfl⟩,
    short_settled ?_⟩, by show (0 : Fin 3) ≠ 1; decide, by show (1 : Fin 3) ≠ 2; decide,
    by show (2 : Fin 3) ≠ 0; decide, fun h => ?_⟩
  · intro s t _
    show s = t ∨ s ≠ t
    exact Decidable.em _
  · exact absurd (fold_wind h) (by decide)

/-! **A hidden shared part.** Two exact machines share a pin that neither of them shows. The first
one needs the pin up for its move. The second one holds the pin down. Together they are stuck. -/

/-- Two machines that share parts which need not be visible. -/
def Machine.couple (M : Machine S P) (N : Machine T Q) (c : S → C) (d : T → C) :
    Machine (Fit c d) (Fit (fun _ : P => ()) (fun _ : Q => ())) where
  step := Joint M.step N.step c d
  read x := ⟨(M.read x.1.1, N.read x.1.2), rfl⟩

/-- State `x + 2 h` shows `x` and has the pin at height `h`. -/
def pinned : Machine (Fin 4) (Fin 2) where
  step := Edge [(0, 2), (1, 3), (2, 3)]
  read
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 1

def pin : Fin 4 → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true

theorem hidden_pin_jams : pinned.Exact toggle ∧ (still Unit).self.Exact (still Unit) ∧
    ¬ (pinned.couple (still Unit).self pin (fun _ => false)).Implements
      (toggle.glue (still Unit) (fun _ => ()) (fun _ => ())) := by
  refine ⟨⟨short_lift ?_ ?_, ?_, short_settled ?_⟩, Puzzle.self_exact _, ?_⟩
  · show ∀ s t, Edge [(0, 2), (1, 3), (2, 3)] s t → pinned.read t ≠ pinned.read s →
      Edge [(0, 1)] (pinned.read s) (pinned.read t)
    decide
  · show ∀ s (q : Fin 2), Edge [(0, 1)] (pinned.read s) q →
      ∃ m, (m = s ∨ Edge [(0, 2), (1, 3), (2, 3)] s m ∧ pinned.read m = pinned.read s) ∧
        ∃ t, Edge [(0, 2), (1, 3), (2, 3)] m t ∧ pinned.read t = q
    decide
  · show ∀ p, ∃ s, pinned.read s = p
    decide
  · show ∀ s t, pinned.read s = pinned.read t → s = t ∨ Edge [(0, 2), (1, 3), (2, 3)] s t
    decide
  · intro h
    obtain ⟨m, t, _, y, _⟩ := h.lift ⟨(0, ()), rfl⟩ ⟨(1, ()), rfl⟩
      (.inl ⟨by show Edge [(0, 1)] (0 : Fin 2) 1; decide, rfl⟩)
    have n : ∀ s t : Fin 4, pin s = false → pin t = false →
        ¬ Edge [(0, 2), (1, 3), (2, 3)] s t := by decide
    rcases y with ⟨y, _⟩ | ⟨_, y⟩ | ⟨y, _, _⟩
    · exact n _ _ m.2 t.2 y
    · exact y
    · exact n _ _ m.2 t.2 y

end Examples

end StatementCore
