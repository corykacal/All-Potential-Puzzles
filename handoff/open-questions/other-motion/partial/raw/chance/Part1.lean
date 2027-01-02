-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion

namespace NobodyChooses
open Motion

variable {P : Type}

/-! ### Mechanisms in which something is left to chance -/

/-- A mechanism in which nobody picks the outcome. `act s A` says that the player can do something
in the state `s` after which the state is one of `A`. Nobody chooses which one. An action has at
least one outcome. -/
structure Game (P : Type) where
  State : Type
  act : State → (State → Prop) → Prop
  look : State → P
  outcome : ∀ {s A}, act s A → ∃ t, A t

/-- An ordinary mechanism. The player chooses every step. -/
def ordinary (M : Mech P) : Game P where
  State := M.State
  act s A := ∃ t, M.step s t ∧ A = fun u => u = t
  look := M.look
  outcome := by
    rintro s A ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩

open Classical in
/-- One when the look changes, otherwise zero. -/
noncomputable def Game.turns (G : Game P) (s t : G.State) : Nat :=
  if G.look t = G.look s then 0 else 1

/-- The one end `t` after `k` changes. -/
def point {S : Type} (k : Nat) (t : S) : Nat → S → Prop := fun j u => j = k ∧ u = t

/-- The ends of a single action. -/
def Game.One (G : Game P) (s : G.State) (A : G.State → Prop) : Nat → G.State → Prop :=
  fun k t => A t ∧ k = G.turns s t

/-- `G.Plan s X` says that the player has a plan for the play from `s` which comes to a stop
whatever happens, and `X` is the collection of its possible ends. `X k t` means that the play may
stop in the state `t` after `k` changes of the look. What the player does next may depend on
everything that has happened. -/
inductive Game.Plan (G : Game P) : G.State → (Nat → G.State → Prop) → Prop
  | stop (s) : G.Plan s (point 0 s)
  | act {s A} {X : G.State → Nat → G.State → Prop} : G.act s A → (∀ t, A t → G.Plan t (X t)) →
      G.Plan s fun n u => ∃ t j, A t ∧ X t j u ∧ n = G.turns s t + j

section plan

variable {G : Game P} {s : G.State} {X : Nat → G.State → Prop}

theorem Game.Plan.some_end (p : G.Plan s X) : ∃ k t, X k t := by
  induction p with
  | stop s => exact ⟨0, s, rfl, rfl⟩
  | act h _ ih =>
    obtain ⟨t, a⟩ := G.outcome h
    obtain ⟨k, u, x⟩ := ih t a
    exact ⟨_, u, t, k, a, x, rfl⟩

theorem Game.Plan.single {A : G.State → Prop} (h : G.act s A) : G.Plan s (G.One s A) := by
  have p := Game.Plan.act (X := fun t => point 0 t) h fun t _ => .stop t
  have e : (fun n u => ∃ t j, A t ∧ point 0 t j u ∧ n = G.turns s t + j) = G.One s A := by
    funext n u
    apply propext
    constructor
    · rintro ⟨t, j, a, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨u, 0, a, ⟨rfl, rfl⟩, rfl⟩
  rw [← e]
  exact p

/-- First one plan and then, at each of its ends, a further one. -/
theorem Game.Plan.bind (p : G.Plan s X) : ∀ (Y : Nat → G.State → Nat → G.State → Prop),
    (∀ k t, X k t → G.Plan t (Y k t)) →
    G.Plan s fun n u => ∃ k t j, X k t ∧ Y k t j u ∧ n = k + j := by
  induction p with
  | stop s =>
    intro Y h
    have e : (fun n u => ∃ k t j, point 0 s k t ∧ Y k t j u ∧ n = k + j) = Y 0 s := by
      funext n u
      apply propext
      constructor
      · rintro ⟨k, t, j, ⟨rfl, rfl⟩, y, rfl⟩
        rwa [Nat.zero_add]
      · intro y
        exact ⟨0, s, n, ⟨rfl, rfl⟩, y, (Nat.zero_add n).symm⟩
    rw [e]
    exact h 0 s ⟨rfl, rfl⟩
  | @act s A X a _ ih =>
    intro Y h
    have p := Game.Plan.act a fun t b => ih t b (fun k u => Y (G.turns s t + k) u)
      fun k u x => h _ u ⟨t, k, b, x, rfl⟩
    have e : (fun n u => ∃ t j, A t ∧
        (∃ k v i, X t k v ∧ Y (G.turns s t + k) v i u ∧ j = k + i) ∧ n = G.turns s t + j) =
        fun n u => ∃ k t j, (∃ v i, A v ∧ X v i t ∧ k = G.turns s v + i) ∧ Y k t j u ∧
          n = k + j := by
      funext n u
      apply propext
      constructor
      · rintro ⟨t, j, b, ⟨k, v, i, x, y, rfl⟩, rfl⟩
        exact ⟨_, v, i, ⟨t, k, b, x, rfl⟩, y, (Nat.add_assoc _ _ _).symm⟩
      · rintro ⟨_, v, i, ⟨t, k, b, x, rfl⟩, y, rfl⟩
        exact ⟨t, _, b, ⟨k, v, i, x, y, rfl⟩, Nat.add_assoc _ _ _⟩
    rw [← e]
    exact p

open Classical in
/-- The same when the further plans are only known to exist. -/
theorem Game.Plan.then (p : G.Plan s X)
    {R : Nat → G.State → (Nat → G.State → Prop) → Prop}
    (h : ∀ k t, X k t → ∃ Y, G.Plan t Y ∧ R k t Y) :
    ∃ Z, G.Plan s Z ∧
      (∀ n u, Z n u → ∃ k t j Y, X k t ∧ R k t Y ∧ Y j u ∧ n = k + j) ∧
      ∀ k t, X k t → ∃ Y, R k t Y ∧ ∀ j u, Y j u → Z (k + j) u := by
  let Y : Nat → G.State → Nat → G.State → Prop := fun k t =>
    if x : X k t then (h k t x).choose else fun _ _ => False
  have good : ∀ k t, X k t → G.Plan t (Y k t) ∧ R k t (Y k t) := by
    intro k t x
    have e : Y k t = (h k t x).choose := dif_pos x
    rw [e]
    exact (h k t x).choose_spec
  refine ⟨_, p.bind Y fun k t x => (good k t x).1, ?_, ?_⟩
  · rintro n u ⟨k, t, j, x, y, e⟩
    exact ⟨k, t, j, _, x, (good k t x).2, y, e⟩
  · intro k t x
    exact ⟨_, (good k t x).2, fun j u y => ⟨k, t, j, x, y, rfl⟩⟩

end plan

/-! ### Two games that nobody can tell apart -/

/-- Every end in `Y` has a partner in `X`. -/
def Inside {S T : Type} (rel : S → T → Prop) (X : Nat → S → Prop) (Y : Nat → T → Prop) : Prop :=
  ∀ k t, Y k t → ∃ s, X k s ∧ rel s t

/-- Every plan in `G` is answered by a plan in `H`. The answer can't end anywhere new. If `luck`
counts, then for each end that the first plan may have there is an answer that may have it too. -/
def Answers (luck : Prop) (G H : Game P) (rel : G.State → H.State → Prop) : Prop :=
  ∀ ⦃s t X k s'⦄, rel s t → G.Plan s X → X k s' →
    ∃ Y, H.Plan t Y ∧ Inside rel X Y ∧ (luck → ∃ t', Y k t' ∧ rel s' t')

/-- Matching states look the same and each side answers the plans of the other one. -/
structure Fit (luck : Prop) (G H : Game P) (rel : G.State → H.State → Prop) : Prop where
  look : ∀ {s t}, rel s t → H.look t = G.look s
  forth : Answers luck G H rel
  back : Answers luck H G fun t s => rel s t

/-- It is enough to answer single actions. -/
theorem Answers.of_steps {luck : Prop} {G H : Game P} {rel : G.State → H.State → Prop}
    (h : ∀ {s t A s'}, rel s t → G.act s A → A s' → ∃ Y, H.Plan t Y ∧
      Inside rel (G.One s A) Y ∧ (luck → ∃ t', Y (G.turns s s') t' ∧ rel s' t')) :
    Answers luck G H rel := by
  intro s t X k s' r p
  induction p generalizing t k s' with
  | stop s =>
    rintro ⟨rfl, rfl⟩
    exact ⟨_, .stop t, fun k u ⟨a, b⟩ => ⟨_, ⟨a, rfl⟩, b ▸ r⟩, fun _ => ⟨t, ⟨rfl, rfl⟩, r⟩⟩
  | @act s A X a _ ih =>
    rintro ⟨v, j, b, x, rfl⟩
    obtain ⟨Y, q, inside, lucky⟩ := h r a b
    obtain ⟨Z, q', all, one⟩ := q.then
      (R := fun k t' Y' => (∀ i w, Y' i w → ∃ v' w', A v' ∧ k = G.turns s v' ∧ X v' i w' ∧
        rel w' w) ∧ (luck → k = G.turns s v → rel v t' → ∃ w, Y' j w ∧ rel s' w)) (by
      intro k t' y0
      by_cases c : k = G.turns s v ∧ rel v t'
      · obtain ⟨Y', q', i', l'⟩ := ih v b c.2 x
        refine ⟨Y', q', ?_, fun l _ _ => l' l⟩
        intro i w y'
        obtain ⟨w', x', r'⟩ := i' i w y'
        exact ⟨v, w', b, c.1, x', r'⟩
      · obtain ⟨v', ⟨b', e'⟩, r'⟩ := inside k t' y0
        obtain ⟨i0, w0, x0⟩ := (by assumption : ∀ t, A t → G.Plan t (X t)) v' b' |>.some_end
        obtain ⟨Y', q', i', _⟩ := ih v' b' r' x0
        refine ⟨Y', q', ?_, fun _ e r => absurd ⟨e, r⟩ c⟩
        intro i w y'
        obtain ⟨w', x', r'⟩ := i' i w y'
        exact ⟨v', w', b', e', x', r'⟩)
    refine ⟨Z, q', ?_, ?_⟩
    · intro n u z
      obtain ⟨k, t', i, Y', _, ⟨all', _⟩, y', e⟩ := all n u z
      obtain ⟨v', w', b', e', x', r'⟩ := all' i u y'
      exact ⟨w', ⟨v', i, b', x', by rw [e, e']⟩, r'⟩
    · intro l
      obtain ⟨t', y, r'⟩ := lucky l
      obtain ⟨Y', ⟨_, l'⟩, z⟩ := one _ t' y
      obtain ⟨w, y', r''⟩ := l' l rfl r'
      exact ⟨w, z j w y', r''⟩

theorem Answers.trans {luck : Prop} {G H K : Game P} {r : G.State → H.State → Prop}
    {r' : H.State → K.State → Prop} (h : Answers luck G H r) (h' : Answers luck H K r') :
    Answers luck G K fun s u => ∃ t, r s t ∧ r' t u := by
  rintro s u X k s' ⟨t, a, b⟩ p x
  obtain ⟨Y, q, i, l⟩ := h a p x
  by_cases c : luck
  · obtain ⟨t', y, a'⟩ := l c
    obtain ⟨Z, q', i', l'⟩ := h' b q y
    refine ⟨Z, q', ?_, fun c => ?_⟩
    · intro k u' z
      obtain ⟨t'', y', b'⟩ := i' k u' z
      obtain ⟨s'', x', a''⟩ := i k t'' y'
      exact ⟨s'', x', t'', a'', b'⟩
    · obtain ⟨u', z, b'⟩ := l' c
      exact ⟨u', z, t', a', b'⟩
  · obtain ⟨_, _, y⟩ := q.some_end
    obtain ⟨Z, q', i', _⟩ := h' b q y
    refine ⟨Z, q', ?_, fun c' => absurd c' c⟩
    intro k u' z
    obtain ⟨t'', y', b'⟩ := i' k u' z
    obtain ⟨s'', x', a''⟩ := i k t'' y'
    exact ⟨s'', x', t'', a'', b'⟩

theorem Answers.less {luck : Prop} {G H : Game P} {r : G.State → H.State → Prop}
    (h : Answers True G H r) : Answers luck G H r := fun _ _ _ _ _ a p x =>
  let ⟨Y, q, i, l⟩ := h a p x
  ⟨Y, q, i, fun _ => l trivial⟩

section fit

variable {luck : Prop} {G H K : Game P}

theorem Fit.symm {r : G.State → H.State → Prop} (h : Fit luck G H r) :
    Fit luck H G fun t s => r s t := ⟨fun a => (h.look a).symm, h.back, h.forth⟩

theorem Fit.trans {r : G.State → H.State → Prop} {r' : H.State → K.State → Prop}
    (h : Fit luck G H r) (h' : Fit luck H K r') :
    Fit luck G K fun s u => ∃ t, r s t ∧ r' t u := by
  refine ⟨fun ⟨t, a, b⟩ => (h'.look b).trans (h.look a), Answers.trans h.forth h'.forth, ?_⟩
  have b := Answers.trans h'.back h.back
  intro s t X k s' ⟨v, x, y⟩ p q
  obtain ⟨Y, q, i, l⟩ := b ⟨v, y, x⟩ p q
  refine ⟨Y, q, ?_, ?_⟩
  · intro k t z
    obtain ⟨s, x, v, y, z⟩ := i k t z
    exact ⟨s, x, v, z, y⟩
  · intro c
    obtain ⟨t, x, v, y, z⟩ := l c
    exact ⟨t, x, v, z, y⟩

theorem Fit.refl (G : Game P) : Fit luck G G fun s t => s = t := by
  refine ⟨fun e => by rw [e], ?_, ?_⟩
  · intro s t X k s' e p x
    exact ⟨X, e ▸ p, fun k t x => ⟨t, x, rfl⟩, fun _ => ⟨s', x, rfl⟩⟩
  · intro s t X k s' e p x
    exact ⟨X, e ▸ p, fun k t x => ⟨t, x, rfl⟩, fun _ => ⟨s', x, rfl⟩⟩

/-- Every state of each game has a matching state of the other one. With `luck` the two can't be
told apart at all. Without it they are the same for a player who never relies on luck. -/
def Like (luck : Prop) (G H : Game P) : Prop :=
  ∃ rel, Fit luck G H rel ∧ (∀ s, ∃ t, rel s t) ∧ ∀ t, ∃ s, rel s t

theorem Like.refl (G : Game P) : Like luck G G := ⟨_, .refl G, fun s => ⟨s, rfl⟩, fun s => ⟨s, rfl⟩⟩

theorem Like.symm : Like luck G H → Like luck H G
  | ⟨_, h, l, r⟩ => ⟨_, h.symm, r, l⟩

theorem Like.trans : Like luck G H → Like luck H K → Like luck G K
  | ⟨_, h, l, r⟩, ⟨_, h', l', r'⟩ =>
    ⟨_, h.trans h', fun s => let ⟨t, a⟩ := l s; let ⟨u, b⟩ := l' t; ⟨u, t, a, b⟩,
      fun u => let ⟨t, b⟩ := r' u; let ⟨s, a⟩ := r t; ⟨s, t, a, b⟩⟩

theorem Like.less : Like True G H → Like luck G H
  | ⟨_, h, l, r⟩ => ⟨_, ⟨h.look, Answers.less h.forth, Answers.less h.back⟩, l, r⟩

/-- Two states of one game that no plan can tell apart. -/
def Twin (luck : Prop) (G : Game P) (s t : G.State) : Prop := ∃ rel, Fit luck G G rel ∧ rel s t

theorem Twin.refl (s : G.State) : Twin luck G s s := ⟨_, .refl G, rfl⟩

theorem Twin.symm {s t : G.State} : Twin luck G s t → Twin luck G t s
  | ⟨_, h, r⟩ => ⟨_, h.symm, r⟩

theorem Twin.trans {s t u : G.State} : Twin luck G s t → Twin luck G t u → Twin luck G s u
  | ⟨_, h, r⟩, ⟨_, h', r'⟩ => ⟨_, h.trans h', t, r, r'⟩

theorem Twin.fit (G : Game P) : Fit luck G G (Twin luck G) := by
  refine ⟨fun ⟨_, h, r⟩ => h.look r, ?_, ?_⟩
  · intro s t X k s' ⟨rel, h, r⟩ p x
    obtain ⟨Y, q, i, l⟩ := h.forth r p x
    exact ⟨Y, q, fun k t y => let ⟨s, x, a⟩ := i k t y; ⟨s, x, _, h, a⟩,
      fun c => let ⟨t, y, a⟩ := l c; ⟨t, y, _, h, a⟩⟩
  · intro s t X k s' ⟨rel, h, r⟩ p x
    obtain ⟨Y, q, i, l⟩ := h.back r p x
    exact ⟨Y, q, fun k t y => let ⟨s, x, a⟩ := i k t y; ⟨s, x, _, h, a⟩,
      fun c => let ⟨t, y, a⟩ := l c; ⟨t, y, _, h, a⟩⟩

end fit

/-! ### What may happen and what must happen -/

/-- With luck the player reaches the goal with exactly `k` changes. -/
def Game.May (G : Game P) (goal : P → Prop) (k : Nat) (s : G.State) : Prop :=
  ∃ X t, G.Plan s X ∧ X k t ∧ goal (G.look t)

/-- The player has a plan that ends in the goal after at most `n` changes whatever happens. -/
def Game.Must (G : Game P) (goal : P → Prop) (n : Nat) (s : G.State) : Prop :=
  ∃ X, G.Plan s X ∧ ∀ k t, X k t → k ≤ n ∧ goal (G.look t)

theorem Fit.must {luck : Prop} {G H : Game P} {rel : G.State → H.State → Prop}
    (h : Fit luck G H rel) {goal : P → Prop} {n : Nat} {s : G.State} {t : H.State} (r : rel s t) :
    G.Must goal n s ↔ H.Must goal n t := by
  constructor
  · rintro ⟨X, p, good⟩
    obtain ⟨_, _, x⟩ := p.some_end
    obtain ⟨Y, q, i, _⟩ := h.forth r p x
    refine ⟨Y, q, fun k t y => ?_⟩
    obtain ⟨s, x, a⟩ := i k t y
    rw [h.look a]
    exact good k s x
  · rintro ⟨X, p, good⟩
    obtain ⟨_, _, x⟩ := p.some_end
    obtain ⟨Y, q, i, _⟩ := h.back r p x
    refine ⟨Y, q, fun k t y => ?_⟩
    obtain ⟨s, x, a⟩ := i k t y
    rw [← h.look a]
    exact good k s x

theorem Fit.may {G H : Game P} {rel : G.State → H.State → Prop}
    (h : Fit True G H rel) {goal : P → Prop} {n : Nat} {s : G.State} {t : H.State} (r : rel s t) :
    G.May goal n s ↔ H.May goal n t := by
  constructor
  · rintro ⟨X, u, p, x, good⟩
    obtain ⟨Y, q, _, l⟩ := h.forth r p x
    obtain ⟨v, y, a⟩ := l trivial
    exact ⟨Y, v, q, y, by rw [h.look a]; exact good⟩
  · rintro ⟨X, u, p, x, good⟩
    obtain ⟨Y, q, _, l⟩ := h.back r p x
    obtain ⟨v, y, a⟩ := l trivial
    exact ⟨Y, v, q, y, by rw [← h.look a]; exact good⟩

/-! ### Ordinary mechanisms -/

section ordinary

variable {M N : Mech P}

theorem turns_play {a b : M.State} (h : M.step a b) : M.Play a ((ordinary M).turns a b) b := by
  unfold Game.turns
  by_cases e : (ordinary M).look b = (ordinary M).look a
  · rw [if_pos e]
    exact .still .stay h e
  · rw [if_neg e]
    exact .turn .stay h e

/-- A plan in an ordinary mechanism is a play. It has a single end. -/
theorem plan_play {s : M.State} {X : Nat → M.State → Prop} (p : (ordinary M).Plan s X) :
    ∃ k t, M.Play s k t ∧ X = point k t := by
  induction p with
  | stop s => exact ⟨0, s, .stay, rfl⟩
  | @act s A X a _ ih =>
    obtain ⟨t, h, rfl⟩ := a
    obtain ⟨k, u, p, e⟩ := ih t rfl
    refine ⟨_, u, (turns_play h).trans p, ?_⟩
    funext n v
    apply propext
    constructor
    · rintro ⟨_, j, rfl, x, rfl⟩
      rw [e] at x
      exact ⟨by rw [x.1], x.2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨t, k, rfl, by rw [e]; exact ⟨rfl, rfl⟩, rfl⟩

theorem play_plan {s t : M.State} {k : Nat} (p : M.Play s k t) :
    (ordinary M).Plan s (point k t) := by
  have more : ∀ {k b c}, (ordinary M).Plan s (point k b) → M.step b c →
      (ordinary M).Plan s (point (k + (ordinary M).turns b c) c) := by
    intro k b c p h
    have q := p.bind (fun _ _ => point ((ordinary M).turns b c) c) (by
      rintro _ t' ⟨_, same⟩
      have same : t' = b := same
      rw [same]
      have q := Game.Plan.single (G := ordinary M) (s := b) ⟨c, h, rfl⟩
      have e : (ordinary M).One b (fun u => u = c) = point ((ordinary M).turns b c) c := by
        funext n u
        apply propext
        constructor
        · rintro ⟨x, y⟩
          have x : u = c := x
          exact ⟨by rw [y, x], x⟩
        · rintro ⟨x, y⟩
          exact ⟨y, by rw [x, y]⟩
      exact (congrArg ((ordinary M).Plan b) e).mp q)
    have e : (fun n u => ∃ k' t j, point k b k' t ∧ point ((ordinary M).turns b c) c j u ∧
        n = k' + j) = point (k + (ordinary M).turns b c) c := by
      funext n u
      apply propext
      constructor
      · rintro ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨k, b, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    rw [← e]
    exact q
  induction p with
  | stay => exact Game.Plan.stop (G := ordinary M) s
  | @still k b c _ h e ih =>
    have q := more ih h
    have z : (ordinary M).turns b c = 0 := if_pos e
    rwa [z] at q
  | @turn k b c _ h e ih =>
    have q := more ih h
    have z : (ordinary M).turns b c = 1 := if_neg e
    rwa [z] at q

/-- For ordinary mechanisms nothing changes. Being alike means what it means in `Motion.lean`,
whether luck counts or not. -/
theorem like_iff {luck : Prop} : Like luck (ordinary M) (ordinary N) ↔ Alike M N := by
  constructor
  · rintro ⟨rel, h, l, r⟩
    refine ⟨rel, ⟨h.look, ?_, ?_⟩, l, r⟩
    · intro s t k s' a p
      obtain ⟨Y, q, i, _⟩ := h.forth a (play_plan p) ⟨rfl, rfl⟩
      obtain ⟨j, t', q', rfl⟩ := plan_play q
      obtain ⟨_, ⟨rfl, rfl⟩, b⟩ := i j t' ⟨rfl, rfl⟩
      exact ⟨t', q', b⟩
    · intro s t k s' a p
      obtain ⟨Y, q, i, _⟩ := h.back a (play_plan p) ⟨rfl, rfl⟩
      obtain ⟨j, t', q', rfl⟩ := plan_play q
      obtain ⟨_, ⟨rfl, rfl⟩, b⟩ := i j t' ⟨rfl, rfl⟩
      exact ⟨t', q', b⟩
  · rintro ⟨rel, h, l, r⟩
    refine ⟨rel, ⟨h.look, ?_, ?_⟩, l, r⟩
    · intro s t X k s' a p x
      obtain ⟨j, u, q, rfl⟩ := plan_play p
      obtain ⟨rfl, rfl⟩ := x
      obtain ⟨t', q', b⟩ := h.forth a q
      exact ⟨_, play_plan q', fun _ _ ⟨e, f⟩ => ⟨_, ⟨e, rfl⟩, f ▸ b⟩, fun _ => ⟨t', ⟨rfl, rfl⟩, b⟩⟩
    · intro s t X k s' a p x
      obtain ⟨j, u, q, rfl⟩ := plan_play p
      obtain ⟨rfl, rfl⟩ := x
      obtain ⟨t', q', b⟩ := h.back a q
      exact ⟨_, play_plan q', fun _ _ ⟨e, f⟩ => ⟨_, ⟨e, rfl⟩, f ▸ b⟩, fun _ => ⟨t', ⟨rfl, rfl⟩, b⟩⟩

end ordinary

/-! ### When chance adds nothing -/

/-- The player can have `t` for sure, or a state that can't be told apart from it. -/
def Game.Can (luck : Prop) (G : Game P) (s t : G.State) : Prop :=
  ∃ Y, G.Plan s Y ∧ ∀ k u, Y k u → k = G.turns s t ∧ Twin luck G t u

theorem Twin.turns {luck : Prop} {G : Game P} {s s' t t' : G.State} (h : Twin luck G s s')
    (h' : Twin luck G t t') : G.turns s t = G.turns s' t' := by
  have a := (Twin.fit G).look h
  have b := (Twin.fit G).look h'
  unfold Game.turns
  rw [a, b]

/-- If the player can have outcomes for sure, then the game is like an ordinary mechanism with the
same states. -/
theorem ordinary_self {luck : Prop} {G : Game P}
    (h : ∀ s A t, G.act s A → A t → ∃ t', A t' ∧ G.Can luck s t' ∧ (luck → t' = t)) :
    ∃ step, Like luck G (ordinary ⟨G.State, step, G.look⟩) := by
  let M : Mech P := ⟨G.State, fun s t => ∃ A, G.act s A ∧ A t ∧ G.Can luck s t, G.look⟩
  have lead : ∀ {m Y k t}, G.Plan m Y → Y k t →
      ∃ k' t', M.Play m k' t' ∧ Y k' t' ∧ (luck → k' = k ∧ t' = t) := by
    intro m Y k t p
    induction p generalizing k t with
    | stop s =>
      rintro ⟨rfl, rfl⟩
      exact ⟨0, t, .stay, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
    | @act s A X a below ih =>
      rintro ⟨v, j, b, x, rfl⟩
      obtain ⟨v', b', can, e⟩ := h s A v a b
      obtain ⟨j', w, x'⟩ := (below v' b').some_end
      have first : M.Play s (G.turns s v') v' := turns_play (M := M) ⟨A, a, b', can⟩
      by_cases c : luck
      · have e := e c
        subst e
        obtain ⟨k', t', p', y, same⟩ := ih v' b' x
        refine ⟨_, t', first.trans p', ⟨v', k', b', y, rfl⟩, fun c => ?_⟩
        rw [(same c).1, (same c).2]
        exact ⟨rfl, rfl⟩
      · obtain ⟨k', t', p', y, _⟩ := ih v' b' x'
        exact ⟨_, t', first.trans p', ⟨v', k', b', y, rfl⟩, fun c' => absurd c' c⟩
  refine ⟨M.step, Twin luck G, ⟨fun r => (Twin.fit G).look r, ?_, ?_⟩,
    fun s => ⟨s, Twin.refl (G := G) s⟩, fun s => ⟨s, Twin.refl (G := G) s⟩⟩
  · intro s m X k s' r p x
    obtain ⟨Y, q, i, l⟩ := (Twin.fit G).forth r p x
    obtain ⟨k0, t0, y0, e0⟩ : ∃ k0 t0, Y k0 t0 ∧ (luck → k0 = k ∧ Twin luck G s' t0) := by
      by_cases c : luck
      · obtain ⟨t', y, a⟩ := l c
        exact ⟨k, t', y, fun _ => ⟨rfl, a⟩⟩
      · obtain ⟨k0, t0, y0⟩ := q.some_end
        exact ⟨k0, t0, y0, fun c' => absurd c' c⟩
    obtain ⟨k', t', p', y', same⟩ := lead q y0
    refine ⟨_, play_plan p', ?_, fun c => ?_⟩
    · rintro _ _ ⟨rfl, rfl⟩
      exact i _ _ y'
    · obtain ⟨rfl, rfl⟩ := same c
      exact ⟨t', ⟨(e0 c).1.symm, rfl⟩, (e0 c).2⟩
  · refine Answers.of_steps ?_
    rintro m s _ m' r ⟨m1, ⟨A, _, _, Y, q, all⟩, rfl⟩ rfl
    obtain ⟨_, _, y⟩ := q.some_end
    obtain ⟨Z, q', i, _⟩ := (Twin.fit G).back r q y
    have fine : ∀ j v, Z j v → j = G.turns m m' ∧ Twin luck G v m' := by
      intro j v z
      obtain ⟨u, y, a⟩ := i j v z
      obtain ⟨e, b⟩ := all j u y
      exact ⟨e, a.trans b.symm⟩
    refine ⟨Z, q', ?_, fun _ => ?_⟩
    · intro j v z
      exact ⟨m', ⟨rfl, (fine j v z).1⟩, (fine j v z).2⟩
    · obtain ⟨j, v, z⟩ := q'.some_end
      exact ⟨v, (fine j v z).1 ▸ z, (fine j v z).2⟩

/-- Both forms of the exact condition at once. -/
theorem ordinary_iff {luck : Prop} {G : Game P} : (∃ M : Mech P, Like luck G (ordinary M)) ↔
    ∀ s A t, G.act s A → A t → ∃ t', A t' ∧ G.Can luck s t' ∧ (luck → t' = t) := by
  constructor
  · rintro ⟨M, rel, h, l, _⟩ s A t a b
    obtain ⟨m, r⟩ := l s
    obtain ⟨Y, q, i, lucky⟩ := h.forth r (.single a) ⟨b, rfl⟩
    obtain ⟨k, m', q', rfl⟩ := plan_play q
    obtain ⟨t', b', e', r', same⟩ : ∃ t', A t' ∧ k = G.turns s t' ∧ rel t' m' ∧
        (luck → t' = t) := by
      by_cases c : luck
      · obtain ⟨_, ⟨rfl, rfl⟩, r'⟩ := lucky c
        exact ⟨t, b, rfl, r', fun _ => rfl⟩
      · obtain ⟨t', ⟨b', e'⟩, r'⟩ := i k m' ⟨rfl, rfl⟩
        exact ⟨t', b', e', r', fun c' => absurd c' c⟩
    obtain ⟨Z, p, i', _⟩ := h.back r q ⟨rfl, rfl⟩
    refine ⟨t', b', ⟨Z, p, fun j u z => ?_⟩, same⟩
    obtain ⟨_, ⟨rfl, rfl⟩, r''⟩ := i' j u z
    exact ⟨e', _, h.trans h.symm, _, r', r''⟩
  · exact fun h => let ⟨step, l⟩ := ordinary_self h; ⟨_, l⟩

end NobodyChooses
