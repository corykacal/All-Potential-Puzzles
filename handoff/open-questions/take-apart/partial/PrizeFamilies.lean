-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FreeThePrize

namespace PrizeFamilies

open PlatesOnRods FreeThePrize

variable {V P : Type}

/-! ### The order law -/

open Classical in
/-- The arrangement without the parts in `T`. -/
noncomputable def without {X : Type} (T : P → Prop) (a : P → Option X) : P → Option X :=
  fun p => if T p then none else a p

theorem without_in {X : Type} {T : P → Prop} {a : P → Option X} {p : P} (h : T p) :
    without T a p = none := if_pos h

theorem without_out {X : Type} {T : P → Prop} {a : P → Option X} {p : P} (h : ¬ T p) :
    without T a p = a p := if_neg h

theorem without_some {X : Type} {T : P → Prop} {a : P → Option X} {p : P} {d : X}
    (h : without T a p = some d) : ¬ T p ∧ a p = some d := by
  by_cases t : T p
  · rw [without_in t] at h
    cases h
  · exact ⟨t, by rwa [without_out t] at h⟩

section law

variable {B : Frame V} {a b : B.State} {k : Nat}

theorem play_trans {c : B.State} {m : Nat} {law : (V → Bool) → (V → Bool) → Prop}
    (p : B.Play law a k b) (q : B.Play law b m c) : B.Play law a (k + m) c := by
  induction q with
  | stay _ => exact p
  | step S _ push fits ok count clear ih =>
    rw [← Nat.add_assoc]
    exact .step S ih push fits ok count clear

/-- **Fewer parts.** What can be played with many parts can be played with some of them. -/
theorem play_without [Listed V] (T : B.Part → Prop) (p : B.Play Any a k b) :
    ∃ m, B.Play Any (without T a) m (without T b) := by
  have fit : ∀ {a : B.State}, B.Fits a → B.Fits (without T a) := fun f =>
    ⟨fun p d h => f.inside p d (without_some h).2,
      fun p q d e ne h h' => f.apart p q d e ne (without_some h).2 (without_some h').2⟩
  induction p with
  | stay f => exact ⟨0, .stay (fit f)⟩
  | @step k m b b' c S _ push fits _ _ clear ih =>
    obtain ⟨n, play⟩ := ih
    obtain ⟨v, near, go, rest⟩ := push
    obtain ⟨m', count⟩ := count_some fun v => (fun q => S q ∧ ¬ T q) (B.shown v)
    refine ⟨n + m', .step (fun q => S q ∧ ¬ T q) play ⟨v, near, ?_, ?_⟩ (fit fits) trivial count ?_⟩
    · rintro q ⟨sq, tq⟩
      rw [without_out tq, without_out tq]
      exact go q sq
    · intro q no
      by_cases tq : T q
      · rw [without_in tq, without_in tq]
      · rw [without_out tq, without_out tq]
        exact rest q fun sq => no ⟨sq, tq⟩
    · intro q
      by_cases tq : T q
      · exact .inl ⟨without_in tq, fun d h => absurd tq (without_some h).1⟩
      · rw [without_out tq, without_out tq]
        exact clear q

/-- All present parts are at least partly in the box. -/
def Inner (B : Frame V) (a : B.State) : Prop := ∀ p d, a p = some d → ¬ B.Away p d

theorem play_inner (start : Inner B a) {law : (V → Bool) → (V → Bool) → Prop}
    (p : B.Play law a k b) : Inner B b := by
  cases p with
  | stay _ => exact start
  | step _ _ _ _ _ _ clear =>
    intro q d h
    rcases clear q with ⟨e, _⟩ | ⟨e, no⟩
    · rw [e] at h
      cases h
    · exact no d (e ▸ h)

theorem play_gone {law : (V → Bool) → (V → Bool) → Prop} (p : B.Play law a k b) {q : B.Part}
    (h : a q = none) : b q = none := by
  induction p with
  | stay _ => exact h
  | step S _ push _ _ _ clear ih =>
    rcases clear q with ⟨e, _⟩ | ⟨e, _⟩
    · exact e
    · rw [e]
      exact shove_none push ih

theorem play_fits {law : (V → Bool) → (V → Bool) → Prop} (p : B.Play law a k b) : B.Fits b := by
  cases p with
  | stay f => exact f
  | step _ _ _ fits _ _ clear =>
    have sub : ∀ q d, b q = some d → _ = some d := fun q d h => by
      rcases clear q with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e] at h
        cases h
      · exact e ▸ h
    exact ⟨fun q d h => fits.inside q d (sub q d h),
      fun q r d e ne h h' => fits.apart q r d e ne (sub q d h) (sub r e h')⟩

/-- **A play in which no part leaves can be played backwards.** -/
theorem play_back [Listed V] (start : Inner B a) (p : B.Play Any a k b)
    (stay : ∀ q, b q = none → a q = none) : ∃ m, B.Play Any b m a := by
  induction p with
  | stay f => exact ⟨0, .stay f⟩
  | @step k m b b' c S before push fits _ count clear ih =>
    have here : ∀ q, c q = none → b q = none := fun q h => play_gone before (stay q h)
    have same : c = b' := funext fun q => by
      rcases clear q with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e, shove_none push (here q e)]
      · exact e
    subst same
    obtain ⟨n, back⟩ := ih fun q h => stay q (by exact shove_none push h)
    obtain ⟨v, near, go, rest⟩ := push
    have inner := play_inner start before
    have one : B.Play Any c (0 + m) b := by
      refine .step S (.stay fits) ⟨(-v.1, -v.2.1, -v.2.2), ?_, fun q sq => ?_, fun q sq =>
        (rest q sq).symm⟩ (play_fits before) trivial count fun q => .inr ⟨rfl, fun d h => inner q d h⟩
      · unfold Near at near ⊢
        simp only at near ⊢
        omega
      · obtain ⟨some', e⟩ := go q sq
        cases h : b q with
        | none => exact absurd h some'
        | some d =>
          rw [e, h]
          refine ⟨by simp, ?_⟩
          simp only [Option.map_some', shift, Option.some.injEq]
          exact Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) (by simp only; omega))
    exact ⟨_, play_trans one back⟩

/-- **The order law.** Take any box with openings and any loose parts, and start with every part at
least partly in the box. If one play takes out the parts in `S` and another one takes out the parts
in `T`, then some play takes out exactly the parts in `S` or `T`. So two parts that can each get out
can both get out. -/
theorem out_union [Listed V] (start : Inner B a) {b c : B.State} {k m : Nat}
    (p : B.Play Any a k b) (q : B.Play Any a m c) :
    ∃ n d, B.Play Any a n d ∧ ∀ r, d r = none ↔ b r = none ∨ c r = none := by
  let T : B.Part → Prop := fun r => b r = none
  have same : without T b = b := funext fun r => by
    by_cases t : T r
    · rw [without_in t]
      exact t.symm
    · exact without_out t
  obtain ⟨m₁, p₁⟩ := play_without T p
  rw [same] at p₁
  have start' : Inner B (without T a) := fun r d h => start r d (without_some h).2
  obtain ⟨m₂, back⟩ := play_back start' p₁ fun r h => without_in h
  obtain ⟨m₃, on⟩ := play_without T q
  refine ⟨_, _, play_trans p (play_trans back on), fun r => ?_⟩
  by_cases t : T r
  · rw [without_in t]
    exact ⟨fun _ => .inl t, fun _ => rfl⟩
  · rw [without_out t]
    exact ⟨.inr, fun h => h.resolve_left t⟩

end law

/-! ### The rules that survive -/

/-- The set of the parts in `S` or `T`. -/
def either {c : Nat} (S T : Fin c → Bool) : Fin c → Bool := fun p => S p || T p

/-- No part. -/
def nobody {c : Nat} : Fin c → Bool := fun _ => false

/-- The list of rules `Q` allows the set `S`. A rule `(p, A)` says that `p` is out only if some part
of `A` is out. -/
def Obeys {c : Nat} (Q : (Fin c × (Fin c → Bool)) → Prop) (S : Fin c → Bool) : Prop :=
  ∀ p A, Q (p, A) → S p = true → ∃ q, A q = true ∧ S q = true

/-- **The rules that survive.** A family of sets of parts contains the empty set and is closed under
union exactly when it is given by rules of the form "part `p` is out only if some part of `A` is
out". -/
theorem union_rules {c : Nat} (F : (Fin c → Bool) → Prop) :
    (F nobody ∧ ∀ S T, F S → F T → F (either S T)) ↔
      ∃ Q : (Fin c × (Fin c → Bool)) → Prop, ∀ S, F S ↔ Obeys Q S := by
  constructor
  · rintro ⟨empty, union⟩
    refine ⟨fun r => ∀ T, F T → T r.1 = true → ∃ q, r.2 q = true ∧ T q = true, fun S =>
      ⟨fun hS p A rule hp => rule S hS hp, fun obeys => ?_⟩⟩
    have inside : ∀ p, S p = true → ∃ T, F T ∧ T p = true ∧ ∀ q, T q = true → S q = true := by
      intro p hp
      refine Classical.byContradiction fun no => ?_
      obtain ⟨q, hq, hq'⟩ := obeys p (fun q => !(S q)) (fun T hT tp =>
        Classical.byContradiction fun none => no ⟨T, hT, tp, fun q tq => by
          cases e : S q with
          | true => rfl
          | false => exact absurd ⟨q, by simp [e], tq⟩ none⟩) hp
      simp [hq'] at hq
    have all : ∀ l : List (Fin c), ∃ T, F T ∧ (∀ p, p ∈ l → S p = true → T p = true) ∧
        ∀ q, T q = true → S q = true := by
      intro l
      induction l with
      | nil => exact ⟨nobody, empty, fun p h => absurd h (List.not_mem_nil p), fun q h => by cases h⟩
      | cons p l ih =>
        obtain ⟨T, hT, have_, sub⟩ := ih
        by_cases hp : S p = true
        · obtain ⟨U, hU, up, sub'⟩ := inside p hp
          refine ⟨either T U, union T U hT hU, fun q hq sq => ?_, fun q hq => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · simp [either, up]
            · simp [either, have_ q hq sq]
          · rcases (Bool.or_eq_true _ _).mp hq with h | h
            · exact sub q h
            · exact sub' q h
        · refine ⟨T, hT, fun q hq sq => ?_, sub⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact absurd sq hp
          · exact have_ q hq sq
    obtain ⟨T, hT, have_, sub⟩ := all (fins c)
    have : T = S := funext fun p => by
      cases e : S p with
      | true => exact have_ p (fins_complete c p) e
      | false =>
        cases e' : T p with
        | false => rfl
        | true => exact (sub p e').symm.trans e |>.symm ▸ rfl
    exact this ▸ hT
  · rintro ⟨Q, h⟩
    refine ⟨(h _).mpr fun p A _ e => by cases e, fun S T hS hT => (h _).mpr fun p A rule hp => ?_⟩
    rcases (Bool.or_eq_true _ _).mp hp with e | e
    · obtain ⟨q, a, b⟩ := (h S).mp hS p A rule e
      exact ⟨q, a, by simp [either, b]⟩
    · obtain ⟨q, a, b⟩ := (h T).mp hT p A rule e
      exact ⟨q, a, by simp [either, b]⟩

end PrizeFamilies
