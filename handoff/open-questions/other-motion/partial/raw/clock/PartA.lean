-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion

namespace SelfMovers
open Motion

variable {P : Type}

/-! ### Mechanisms in time -/

/-- A mechanism with a part that moves by itself. `act` is what the player may do. `tick` is what
happens at every beat of the clock, whether the player wants it or not. -/
structure Timed (P : Type) where
  State : Type
  act : State → State → Prop
  tick : State → State
  look : State → P

open Classical in
/-- One if the two states look different, and zero if they look the same. -/
noncomputable def Timed.change (T : Timed P) (a b : T.State) : Nat :=
  if T.look b = T.look a then 0 else 1

/-- A play from `a`. The first number counts the ticks that have passed. The second number counts
how often the look has changed. Between two ticks the player may act as often as he likes. -/
inductive Timed.Play (T : Timed P) (a : T.State) : Nat → Nat → T.State → Prop
  | stay : T.Play a 0 0 a
  | act {n k b c} : T.Play a n k b → T.act b c → T.Play a n (k + T.change b c) c
  | tick {n k b} : T.Play a n k b → T.Play a (n + 1) (k + T.change b (T.tick b)) (T.tick b)

section play

variable {T : Timed P} {a b c : T.State} {n m k l : Nat}

theorem Timed.change_zero (e : T.look b = T.look a) : T.change a b = 0 := if_pos e

theorem Timed.change_one (e : T.look b ≠ T.look a) : T.change a b = 1 := if_neg e

theorem Timed.change_self (a : T.State) : T.change a a = 0 := if_pos rfl

/-- The change only depends on what is seen. -/
theorem change_seen {U : Timed P} {s t : T.State} {u v : U.State} (h : U.look u = T.look s)
    (h' : U.look v = T.look t) : U.change u v = T.change s t := by
  unfold Timed.change
  rw [h, h']

theorem Timed.Play.trans (p : T.Play a n k b) (q : T.Play b m l c) :
    T.Play a (n + m) (k + l) c := by
  induction q with
  | stay => exact p
  | act _ h ih => rw [← Nat.add_assoc]; exact .act ih h
  | tick _ ih => rw [← Nat.add_assoc k]; exact .tick ih

theorem Timed.Play.one (h : T.act a b) : T.Play a 0 (T.change a b) b := by
  have p := Timed.Play.act .stay h
  rwa [Nat.zero_add] at p

theorem Timed.Play.beat (a : T.State) : T.Play a 1 (T.change a (T.tick a)) (T.tick a) := by
  have p := Timed.Play.tick (T := T) (a := a) .stay
  simpa only [Nat.zero_add] using p

end play

/-- The same mechanism when the player turns the clock by hand. Every tick is a step that he may
take or leave. -/
def Timed.free (T : Timed P) : Mech P := ⟨T.State, fun a b => T.act a b ∨ b = T.tick a, T.look⟩

/-- What the player alone can do, while the clock stands still. -/
def Timed.acts (T : Timed P) : Mech P := ⟨T.State, T.act, T.look⟩

/-- A box in which nothing moves by itself. Time passes, and the box stays as it is. -/
def atRest (M : Mech P) : Timed P := ⟨M.State, M.step, id, M.look⟩

theorem free_step {T : Timed P} {s a b : T.State} {k : Nat} (p : T.free.Play s k a)
    (h : T.free.step a b) : T.free.Play s (k + T.change a b) b := by
  by_cases e : T.look b = T.look a
  · rw [T.change_zero e]; exact .still p h e
  · rw [T.change_one e]; exact .turn p h e

/-- **Who turns the clock does not matter for what can be reached.** A state can be reached with
exactly `k` changes while the clock runs if and only if it can be reached with `k` changes when the
player turns the clock by hand. So a part that moves by itself adds no solution and takes none. -/
theorem solutions_same (T : Timed P) (s t : T.State) (k : Nat) :
    (∃ n, T.Play s n k t) ↔ T.free.Play s k t := by
  constructor
  · intro ⟨n, p⟩
    induction p with
    | stay => exact .stay
    | act _ h ih => exact free_step ih (.inl h)
    | tick _ ih => exact free_step ih (.inr rfl)
  · intro p
    induction p with
    | stay => exact ⟨0, .stay⟩
    | @still k b c _ h e ih =>
      obtain ⟨n, p⟩ := ih
      have z : T.change b c = 0 := T.change_zero e
      rcases h with h | h
      · have q := Timed.Play.act p h
        rw [z] at q
        exact ⟨n, q⟩
      · have q := Timed.Play.tick p
        rw [← h, z] at q
        exact ⟨n + 1, q⟩
    | @turn k b c _ h e ih =>
      obtain ⟨n, p⟩ := ih
      have z : T.change b c = 1 := T.change_one e
      rcases h with h | h
      · have q := Timed.Play.act p h
        rw [z] at q
        exact ⟨n, q⟩
      · have q := Timed.Play.tick p
        rw [← h, z] at q
        exact ⟨n + 1, q⟩

/-- A finite mechanism in time is, turned by hand, a small mechanism. So one box with one latch has
the same solutions. -/
theorem free_small (T : Timed P) [Listed T.State] : T.free.Small :=
  ⟨T.free, ⟨inferInstanceAs (Listed T.State)⟩, .refl _⟩

/-! ### Alike in time -/

/-- `rel s t` says that `s` and `t` look the same, and every play from one of them is answered by a
play from the other one with the same number of ticks and the same number of changes. -/
structure InStep (T U : Timed P) (rel : T.State → U.State → Prop) : Prop where
  look : ∀ {s t}, rel s t → U.look t = T.look s
  forth : ∀ {s t n k s'}, rel s t → T.Play s n k s' → ∃ t', U.Play t n k t' ∧ rel s' t'
  back : ∀ {s t n k t'}, rel s t → U.Play t n k t' → ∃ s', T.Play s n k s' ∧ rel s' t'

theorem InStep.symm {T U : Timed P} {rel : T.State → U.State → Prop} (h : InStep T U rel) :
    InStep U T fun t s => rel s t :=
  ⟨fun r => (h.look r).symm, fun r p => h.back r p, fun r p => h.forth r p⟩

theorem InStep.trans {S T U : Timed P} {r : S.State → T.State → Prop}
    {r' : T.State → U.State → Prop} (h : InStep S T r) (h' : InStep T U r') :
    InStep S U fun s u => ∃ t, r s t ∧ r' t u := by
  refine ⟨?_, ?_, ?_⟩
  · intro s u ⟨t, a, b⟩
    exact (h'.look b).trans (h.look a)
  · intro s u n k s' ⟨t, a, b⟩ p
    obtain ⟨t', q, a'⟩ := h.forth a p
    obtain ⟨u', q', b'⟩ := h'.forth b q
    exact ⟨u', q', t', a', b'⟩
  · intro s u n k u' ⟨t, a, b⟩ p
    obtain ⟨t', q, b'⟩ := h'.back b p
    obtain ⟨s', q', a'⟩ := h.back a q
    exact ⟨s', q', t', a', b'⟩

/-- It is enough to answer single acts and single ticks. -/
theorem InStep.of_steps {T U : Timed P} {rel : T.State → U.State → Prop}
    (look : ∀ {s t}, rel s t → U.look t = T.look s)
    (act : ∀ {s t s'}, rel s t → T.act s s' → ∃ t', U.Play t 0 (T.change s s') t' ∧ rel s' t')
    (tick : ∀ {s t}, rel s t → ∃ t', U.Play t 1 (T.change s (T.tick s)) t' ∧ rel (T.tick s) t')
    (act' : ∀ {s t t'}, rel s t → U.act t t' → ∃ s', T.Play s 0 (U.change t t') s' ∧ rel s' t')
    (tick' : ∀ {s t}, rel s t → ∃ s', T.Play s 1 (U.change t (U.tick t)) s' ∧ rel s' (U.tick t)) :
    InStep T U rel := by
  refine ⟨look, ?_, ?_⟩
  · intro s t n k s' r p
    induction p with
    | stay => exact ⟨t, .stay, r⟩
    | act _ h ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := act r h
      exact ⟨v, q.trans q', r'⟩
    | tick _ ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := tick r
      exact ⟨v, q.trans q', r'⟩
  · intro s t n k t' r p
    induction p with
    | stay => exact ⟨s, .stay, r⟩
    | act _ h ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := act' r h
      exact ⟨v, q.trans q', r'⟩
    | tick _ ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := tick' r
      exact ⟨v, q.trans q', r'⟩

/-- **Whatever is done with one can be done with the other in the same time.** The player sees the
look, and he sees how many ticks have passed. -/
def AlikeInTime (T U : Timed P) : Prop :=
  ∃ rel, InStep T U rel ∧ (∀ s, ∃ t, rel s t) ∧ ∀ t, ∃ s, rel s t

/-- Two states that no play can tell apart, also not with a watch in hand. -/
def TwinsInTime (T : Timed P) (s t : T.State) : Prop := ∃ rel, InStep T T rel ∧ rel s t

theorem TwinsInTime.refl {T : Timed P} (s : T.State) : TwinsInTime T s s :=
  ⟨fun a b => a = b, ⟨fun r => by rw [r], fun r p => ⟨_, r ▸ p, rfl⟩, fun r p => ⟨_, r ▸ p, rfl⟩⟩,
    rfl⟩

theorem TwinsInTime.symm {T : Timed P} {s t : T.State} : TwinsInTime T s t → TwinsInTime T t s
  | ⟨_, h, r⟩ => ⟨_, h.symm, r⟩

theorem TwinsInTime.trans {T : Timed P} {s t u : T.State} :
    TwinsInTime T s t → TwinsInTime T t u → TwinsInTime T s u
  | ⟨_, h, r⟩, ⟨_, h', r'⟩ => ⟨_, h.trans h', _, r, r'⟩

theorem TwinsInTime.look {T : Timed P} {s t : T.State} :
    TwinsInTime T s t → T.look t = T.look s
  | ⟨_, h, r⟩ => h.look r

theorem TwinsInTime.forth {T : Timed P} {s t s' : T.State} {n k : Nat} :
    TwinsInTime T s t → T.Play s n k s' → ∃ t', T.Play t n k t' ∧ TwinsInTime T s' t'
  | ⟨_, h, r⟩, p => let ⟨t', q, r'⟩ := h.forth r p; ⟨t', q, _, h, r'⟩

/-! ### When is a part that moves by itself the same as a box at rest? -/

/-- The player can let a tick pass, and afterwards everything is as it was. -/
def Timed.Hold (T : Timed P) (s : T.State) : Prop := ∃ s', T.Play s 1 0 s' ∧ TwinsInTime T s s'

/-- What the next tick does, the player can also do at once. -/
def Timed.Hurry (T : Timed P) (s : T.State) : Prop :=
  ∃ s', T.Play s 0 (T.change s (T.tick s)) s' ∧ TwinsInTime T (T.tick s) s'

/-- In a box at rest a play in time is a play of the box, and any number of ticks fits to it. -/
theorem rest_play {M : Mech P} {s t : M.State} {n k : Nat} (p : (atRest M).Play s n k t) :
    (atRest M).Play s 0 k t := by
  induction p with
  | stay => exact .stay
  | act _ h ih => exact .act ih h
  | @tick _ k b _ ih =>
    have z : (atRest M).change b ((atRest M).tick b) = 0 := Timed.change_self (T := atRest M) b
    rw [z]
    exact ih

theorem rest_wait {M : Mech P} {s t : M.State} {k : Nat} (p : (atRest M).Play s 0 k t) :
    ∀ n, (atRest M).Play s n k t
  | 0 => p
  | n + 1 => by
    have q := Timed.Play.tick (rest_wait p n)
    rw [show (atRest M).tick t = t from rfl, Timed.change_self] at q
    exact q

theorem acts_rest {T : Timed P} {a b : T.State} {n k : Nat} (p : T.Play a n k b) :
    n = 0 → (atRest T.acts).Play a 0 k b := by
  induction p with
  | stay => exact fun _ => .stay
  | act _ h ih => exact fun z => Timed.Play.act (T := atRest T.acts) (ih z) h
  | tick => exact fun z => absurd z (Nat.succ_ne_zero _)

theorem rest_acts {T : Timed P} {a b : (atRest T.acts).State} {n k : Nat}
    (p : (atRest T.acts).Play a n k b) : T.Play a 0 k b := by
  have q := rest_play p
  clear p
  generalize z : 0 = m at q
  induction q with
  | stay => exact Timed.Play.stay
  | act _ h ih => exact Timed.Play.act (T := T) (ih z) h
  | tick => exact absurd z.symm (Nat.succ_ne_zero _)

/-- **Exactly when a part that moves by itself adds nothing.** A mechanism in time is like some box
in which nothing moves by itself if and only if two things hold in every state. The player can let a
tick pass without losing anything, and the player can do at once what the tick would do. Then the
box is what the player can do while the clock stands still. -/
theorem box_iff (T : Timed P) :
    (∃ M : Mech P, AlikeInTime T (atRest M)) ↔ ∀ s, T.Hold s ∧ T.Hurry s := by
  constructor
  · intro ⟨M, rel, h, l, _⟩ s
    obtain ⟨m, r⟩ := l s
    have twin : ∀ {a b : T.State} {m}, rel a m → rel b m → TwinsInTime T a b :=
      fun x y => ⟨_, h.trans h.symm, _, x, y⟩
    constructor
    · obtain ⟨s', p, r'⟩ := h.back r (rest_wait (M := M) .stay 1)
      exact ⟨s', p, twin r r'⟩
    · obtain ⟨m', q, r'⟩ := h.forth r (Timed.Play.beat s)
      obtain ⟨s', p, r''⟩ := h.back r (rest_play q)
      exact ⟨s', p, twin r' r''⟩
  · intro all
    -- every play in time is answered without time
    have quick : ∀ {a b : T.State} {n k}, T.Play a n k b →
        ∃ b', T.Play a 0 k b' ∧ TwinsInTime T b b' := by
      intro a b n k p
      induction p with
      | stay => exact ⟨a, .stay, .refl a⟩
      | act _ h ih =>
        obtain ⟨b', q, w⟩ := ih
        obtain ⟨c', q', w'⟩ := w.forth (.one h)
        exact ⟨c', q.trans q', w'⟩
      | @tick _ k b _ ih =>
        obtain ⟨b', q, w⟩ := ih
        obtain ⟨c, q', w'⟩ := (all b).2
        obtain ⟨c', q'', w''⟩ := w.forth q'
        exact ⟨c', q.trans q'', w'.trans w''⟩
    have slow : ∀ n (a : T.State), ∃ b, T.Play a n 0 b ∧ TwinsInTime T a b := by
      intro n
      induction n with
      | zero => exact fun a => ⟨a, .stay, .refl a⟩
      | succ n ih =>
        intro a
        obtain ⟨b, p, w⟩ := ih a
        obtain ⟨c, q, w'⟩ := (all b).1
        exact ⟨c, p.trans q, w.trans w'⟩
    refine ⟨T.acts, TwinsInTime T, ⟨fun w => w.look, ?_, ?_⟩,
      fun s => ⟨s, TwinsInTime.refl (T := T) s⟩,
      fun s => ⟨s, TwinsInTime.refl (T := T) s⟩⟩
    · intro s t n k s' w p
      obtain ⟨t', q, w'⟩ := w.forth p
      obtain ⟨t'', q', w''⟩ := quick q
      exact ⟨t'', rest_wait (acts_rest q' rfl) n, w'.trans w''⟩
    · intro s t n k t' w p
      obtain ⟨s', q, w'⟩ := slow n s
      obtain ⟨s'', q', w''⟩ := (w.symm.trans w').forth (rest_acts p)
      refine ⟨s'', ?_, w''.symm⟩
      have := q.trans q'
      rwa [Nat.add_zero, Nat.zero_add] at this

/-- **A deadline.** If from some state no play of `n` ticks keeps the look, then no box at rest is
like this mechanism. In a box the player can always wait. -/
theorem deadline_no_box (T : Timed P) (s : T.State) (n : Nat) (late : ∀ t, ¬ T.Play s n 0 t) :
    ¬ ∃ M : Mech P, AlikeInTime T (atRest M) := by
  intro h
  have all := (box_iff T).1 h
  have : ∀ n, ∃ t, T.Play s n 0 t ∧ TwinsInTime T s t := by
    intro n
    induction n with
    | zero => exact ⟨s, .stay, .refl s⟩
    | succ n ih =>
      obtain ⟨b, p, w⟩ := ih
      obtain ⟨c, q, w'⟩ := (all b).1
      exact ⟨c, p.trans q, w.trans w'⟩
  obtain ⟨t, p, _⟩ := this n
  exact late t p

/-! ### At most one act for every tick -/

/-- The same mechanism for a player who is slow with his hands. He can act at most once between two
ticks. The state remembers whether he has acted. -/
def Timed.once (T : Timed P) : Timed P where
  State := T.State × Bool
  act := fun a b => T.act a.1 b.1 ∧ a.2 = false ∧ b.2 = true
  tick := fun a => (T.tick a.1, false)
  look := fun a => T.look a.1

/-- **Slow hands only matter when something else moves.** For a box at rest the rule of at most one
act for every tick changes nothing that can be done. It only takes longer. -/
theorem once_at_rest (M : Mech P) : Alike (atRest M).once.free M := by
  refine ⟨fun a m => m = a.1, Match.of_steps ?_ ?_ ?_, fun s => ⟨_, rfl⟩,
    fun t => ⟨(t, false), rfl⟩⟩
  · intro s t r
    rw [r]; rfl
  · intro s t s' r h
    have r : t = s.1 := r
    subst r
    rcases h with h | h
    · obtain ⟨k, p, z | z⟩ := Mech.Play.one (M := M) h.1
      · exact ⟨k, _, p, rfl, fun _ => z.1, fun e => absurd z.2 e⟩
      · exact ⟨k, _, p, rfl, fun e => absurd e z.2, fun _ => z.1⟩
    · subst h
      exact ⟨0, _, .stay, rfl, fun _ => rfl, fun e => absurd rfl e⟩
  · intro s t t' r h
    have r : t = s.1 := r
    subst r
    have wait : (atRest M).once.free.Play s 0 (s.1, false) := .still .stay (.inr rfl) rfl
    have go : (atRest M).once.free.step (s.1, false) (t', true) := .inl ⟨h, rfl, rfl⟩
    by_cases e : M.look t' = M.look s.1
    · exact ⟨0, (t', true), .still wait go e, rfl, fun _ => rfl, fun x => absurd e x⟩
    · exact ⟨1, (t', true), .turn wait go e, rfl, fun x => absurd x e, fun _ => rfl⟩

/-- Mechanisms that are alike in time have the same solutions. -/
theorem AlikeInTime.free {T U : Timed P} : AlikeInTime T U → Alike T.free U.free
  | ⟨rel, h, l, r⟩ => by
    refine ⟨rel, ⟨fun x => h.look x, ?_, ?_⟩, l, r⟩
    · intro s t k s' x p
      obtain ⟨n, p⟩ := (solutions_same T s s' k).2 p
      obtain ⟨t', q, y⟩ := h.forth x p
      exact ⟨t', (solutions_same U t t' k).1 ⟨n, q⟩, y⟩
    · intro s t k t' x p
      obtain ⟨n, p⟩ := (solutions_same U t t' k).2 p
      obtain ⟨s', q, y⟩ := h.back x p
      exact ⟨s', (solutions_same T s s' k).1 ⟨n, q⟩, y⟩

end SelfMovers
