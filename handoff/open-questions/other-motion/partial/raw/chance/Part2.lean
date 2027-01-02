-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Part1

namespace NobodyChooses
open Motion

variable {P : Type}

/-! ### The two exact conditions -/

/-- **When chance can be left out.** A game can't be told apart from an ordinary mechanism exactly
when the player can have every outcome of every action for sure. -/
theorem every_outcome {G : Game P} : (∃ M : Mech P, Like True G (ordinary M)) ↔
    ∀ s A t, G.act s A → A t → G.Can True s t := by
  rw [ordinary_iff]
  constructor
  · intro h s A t a b
    obtain ⟨t', _, c, e⟩ := h s A t a b
    exact e trivial ▸ c
  · intro h s A t a b
    exact ⟨t, b, h s A t a b, fun _ => rfl⟩

/-- **When chance can be left out by a player who never relies on luck.** This is so exactly when
the player can have some outcome of every action for sure. -/
theorem some_outcome {G : Game P} : (∃ M : Mech P, Like False G (ordinary M)) ↔
    ∀ s A, G.act s A → ∃ t, A t ∧ G.Can False s t := by
  rw [ordinary_iff]
  constructor
  · intro h s A a
    obtain ⟨t, b⟩ := G.outcome a
    obtain ⟨t', b', c, _⟩ := h s A t a b
    exact ⟨t', b', c⟩
  · intro h s A _ a _
    obtain ⟨t, b, c⟩ := h s A a
    exact ⟨t, b, c, False.elim⟩

/-! ### One throw -/

/-- One throw of a die with `n + 1` sides. It can't be repeated. -/
def throw (n : Nat) : Game (Option (Fin (n + 1))) where
  State := Option (Fin (n + 1))
  act s A := s = none ∧ A = fun t => t ≠ none
  look := id
  outcome := by
    rintro s A ⟨_, rfl⟩
    exact ⟨some 0, Option.some_ne_none _⟩

theorem throw_plan {n : Nat} {s : Option (Fin (n + 1))} {X : Nat → Option (Fin (n + 1)) → Prop}
    (p : (throw n).Plan s X) : X 0 s ∨ (s = none ∧ ∀ i, ∃ k, X k (some i)) := by
  cases p with
  | stop => exact .inl ⟨rfl, rfl⟩
  | act a below =>
    obtain ⟨rfl, rfl⟩ := a
    refine .inr ⟨rfl, fun i => ?_⟩
    have c : ∀ t X', (throw n).Plan t X' → t = some i → X' 0 (some i) := by
      intro t X' p e
      cases p with
      | stop => exact ⟨rfl, e.symm⟩
      | act a _ => exact absurd (a.1.symm.trans e) (Option.some_ne_none i).symm
    exact ⟨_, some i, 0, Option.some_ne_none i, c _ _ (below _ (Option.some_ne_none i)) rfl, rfl⟩

/-- **No ordinary mechanism is a die.** This holds for a box of solids with any number of latches
and for any other mechanism in which the player chooses every step. -/
theorem no_die {n : Nat} : ¬ ∃ M, Like False (throw (n + 1)) (ordinary M) := by
  rw [some_outcome]
  intro h
  obtain ⟨t, b, Y, p, all⟩ := h none _ ⟨rfl, rfl⟩
  rcases throw_plan p with y | ⟨_, y⟩
  · exact b ((Twin.fit _).look (all _ _ y).2).symm
  · obtain ⟨j, y0⟩ := y 0
    obtain ⟨k, y1⟩ := y 1
    have e0 : some 0 = t := (Twin.fit _).look (all _ _ y0).2
    have e1 : some 1 = t := (Twin.fit _).look (all _ _ y1).2
    have e := Option.some.inj (e0.trans e1.symm)
    exact absurd (congrArg Fin.val e) (by simp)

/-- **Throws with two sides don't make a throw with three.** This holds as long as the player may
put the game down between two throws and see where it stands. -/
theorem three_sides {n : Nat} {H : Game (Option (Fin (n + 3)))}
    (two : ∀ s A, H.act s A → ∃ a b, ∀ t, A t → t = a ∨ t = b) :
    ¬ Like False (throw (n + 2)) H := by
  rintro ⟨rel, h, l, _⟩
  have stay : ∀ {t Y}, H.Plan t Y → rel none t → ∃ k u, Y k u ∧ rel none u := by
    intro t Y p
    induction p with
    | stop t => exact fun r => ⟨0, t, ⟨rfl, rfl⟩, r⟩
    | @act t A X a _ ih =>
      intro r
      obtain ⟨_, _, x⟩ := (Game.Plan.single a).some_end
      obtain ⟨Z, q, i, _⟩ := h.back r (.single a) x
      rcases throw_plan q with z | ⟨_, z⟩
      · obtain ⟨u, ⟨b, _⟩, r'⟩ := i _ _ z
        obtain ⟨k, v, x, r''⟩ := ih u b r'
        exact ⟨_, v, ⟨u, k, b, x, rfl⟩, r''⟩
      · obtain ⟨a', b', only⟩ := two t A a
        have see : ∀ j : Fin (n + 3), H.look a' = some j ∨ H.look b' = some j := by
          intro j
          obtain ⟨k, z⟩ := z j
          obtain ⟨u, ⟨b, _⟩, r'⟩ := i _ _ z
          have e : H.look u = some j := h.look r'
          rcases only u b with c | c
          · exact .inl (c ▸ e)
          · exact .inr (c ▸ e)
        have v : ∀ {x : Option (Fin (n + 3))} {i j : Fin (n + 3)}, x = some i → x = some j →
            i.val = j.val := fun a b => congrArg Fin.val (Option.some.inj (a.symm.trans b))
        have h0 := see ⟨0, by omega⟩
        have h1 := see ⟨1, by omega⟩
        have h2 := see ⟨2, by omega⟩
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          first
          | exact absurd (v h0 h1) (by simp)
          | exact absurd (v h0 h2) (by simp)
          | exact absurd (v h1 h2) (by simp)
  obtain ⟨t, r⟩ := l none
  obtain ⟨Y, q, i, _⟩ := h.forth r (.single ⟨rfl, rfl⟩)
    (⟨Option.some_ne_none 0, rfl⟩ : (throw (n + 2)).One none (fun t => t ≠ none) _ (some 0))
  obtain ⟨k, u, y, r'⟩ := stay q r
  obtain ⟨s, ⟨c, _⟩, r''⟩ := i k u y
  exact c ((h.look r'').symm.trans (h.look r'))

/-! ### Between two positions -/

/-- A move that has begun and has to be finished. It goes on through states in which no position is
shown and ends as soon as one is shown. The collection holds the states in which it may end. -/
inductive Game.Through (G : Game (Option P)) : G.State → (G.State → Prop) → Prop
  | rest {t} : (G.look t).isSome = true → G.Through t fun u => u = t
  | act {t A} {X : G.State → G.State → Prop} : G.look t = none → G.act t A →
      (∀ u, A u → G.Through u (X u)) → G.Through t fun v => ∃ u, A u ∧ X u v

/-- One action and then on to the next shown position. -/
def Game.Turn (G : Game (Option P)) (s : G.State) (Z : G.State → Prop) : Prop :=
  ∃ (A : G.State → Prop) (X : G.State → G.State → Prop), G.act s A ∧
    (∀ u, A u → G.Through u (X u)) ∧ Z = fun v => ∃ u, A u ∧ X u v

theorem Game.Through.ends {G : Game (Option P)} {t : G.State} {Z : G.State → Prop}
    (h : G.Through t Z) : (∃ v, Z v) ∧ ∀ v, Z v → (G.look v).isSome = true := by
  induction h with
  | rest h => exact ⟨⟨_, rfl⟩, fun v e => e ▸ h⟩
  | act _ a _ ih =>
    obtain ⟨u, b⟩ := G.outcome a
    obtain ⟨v, z⟩ := (ih u b).1
    exact ⟨⟨v, u, b, z⟩, fun v ⟨u, b, z⟩ => (ih u b).2 v z⟩

/-- The game as the player sees it who finishes every move. Its states are those in which a
position is shown. -/
def Game.settled (G : Game (Option P)) : Game P where
  State := { s : G.State // (G.look s).isSome = true }
  act s A := ∃ Z, G.Turn s.1 Z ∧ A = fun t => Z t.1
  look s := (G.look s.1).get s.2
  outcome := by
    rintro s A ⟨Z, ⟨A', X, a, below, rfl⟩, rfl⟩
    obtain ⟨u, b⟩ := G.outcome a
    obtain ⟨⟨v, z⟩, all⟩ := (below u b).ends
    exact ⟨⟨v, all v z⟩, u, b, z⟩

/-! ### A coin that is shaken where it lies -/

/-- **Shaking is no die.** Suppose that an action with more than one outcome may also leave
everything as it was, like a shake after which the coin may lie as before. Then chance adds nothing
for a player who never relies on luck. Hands may be one-way here, so latches don't help. -/
theorem shaking {H : Game (Option P)}
    (again : ∀ s A, H.act s A → A s ∨ ∃ t, A = fun u => u = t) :
    ∃ M : Mech P, Like False H.settled (ordinary M) := by
  have one : ∀ {t Z}, H.Through t Z → ∃ v, Z v ∧ H.Through t fun u => u = v := by
    intro t Z h
    induction h with
    | @rest t h => exact ⟨t, rfl, .rest h⟩
    | @act t A X n a _ ih =>
      rcases again t A a with b | ⟨u, rfl⟩
      · obtain ⟨v, z, h⟩ := ih t b
        exact ⟨v, ⟨t, b, z⟩, h⟩
      · obtain ⟨v, z, h⟩ := ih u rfl
        refine ⟨v, ⟨u, rfl, z⟩, ?_⟩
        have q := Game.Through.act (X := fun _ w => w = v) n a fun _ e => e ▸ h
        have e : (fun w => ∃ u', u' = u ∧ w = v) = fun w : H.State => w = v := by
          funext w
          exact propext ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨u, rfl, e⟩⟩
        rwa [e] at q
  rw [some_outcome]
  rintro ⟨s, hs⟩ _ ⟨_, ⟨A, X, a, below, rfl⟩, rfl⟩
  rcases again s A a with b | ⟨u, rfl⟩
  · have z : X s s := by
      have h := below s b
      generalize hZ : X s = Z at h
      cases h with
      | rest _ => rfl
      | act n => rw [n] at hs; exact absurd hs (by simp)
    refine ⟨⟨s, hs⟩, ⟨s, b, z⟩, _, .stop _, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨(if_pos rfl).symm, .refl _⟩
  · obtain ⟨v, z, h⟩ := one (below u rfl)
    have hv := (below u rfl).ends.2 v z
    refine ⟨⟨v, hv⟩, ⟨u, rfl, z⟩, _, .single ⟨_, ⟨_, fun _ w => w = v, a, ?_, rfl⟩, rfl⟩, ?_⟩
    · rintro _ rfl
      exact h
    · rintro k ⟨w, hw⟩ ⟨⟨_, _, e⟩, rfl⟩
      have e : w = v := e
      subst e
      exact ⟨rfl, .refl _⟩

/-- So no machine whose coin is shaken where it lies is a die. -/
theorem shaking_no_die {n : Nat} {H : Game (Option (Option (Fin (n + 2))))}
    (again : ∀ s A, H.act s A → A s ∨ ∃ t, A = fun u => u = t) :
    ¬ Like False (throw (n + 1)) H.settled := fun h =>
  let ⟨M, l⟩ := shaking again
  no_die ⟨M, h.trans l⟩

end NobodyChooses
