-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Endless bars compute.

A counter program has states and counters. A machine has one dial, whose places are joined by a
graph, and one endless bar for each counter. Every rule concerns the dial and one bar. The bars
never touch each other. A step moves the dial or one bar by one place and can be undone.

* `meet`, `stop_iff`: in a program each configuration has at most one next one. So a configuration
  is joined to a stopped one by steps forward and backward exactly when its run reaches it.
* `machine_iff`: two configurations can be reached from each other in the machine exactly when they
  are joined by computation steps forward and backward.
* `reach_iff`: the stopped configuration can be reached from a pose exactly when the run stops there.

The number of counters is arbitrary. With two of them Minsky's theorem makes the question of
`reach_iff` undecidable for a fixed program. That theorem is not part of this file.
See research/bars/endless_bars.md.
-/

namespace EndlessBars

/-- Joined by steps of `r`, each forward or backward. -/
inductive Joined {α : Type _} (r : α → α → Prop) : α → α → Prop
  | refl (a) : Joined r a a
  | fwd {a b c} : r a b → Joined r b c → Joined r a c
  | bwd {a b c} : r b a → Joined r b c → Joined r a c

/-- Joined by steps forward only. -/
inductive Runs {α : Type _} (r : α → α → Prop) : α → α → Prop
  | refl (a) : Runs r a a
  | step {a b c} : r a b → Runs r b c → Runs r a c

section General
variable {α β : Type _} {r : α → α → Prop} {s : β → β → Prop}

theorem Joined.trans {a b c : α} (h : Joined r a b) (k : Joined r b c) : Joined r a c := by
  induction h with
  | refl => exact k
  | fwd h _ ih => exact .fwd h (ih k)
  | bwd h _ ih => exact .bwd h (ih k)

theorem Joined.symm {a b : α} (h : Joined r a b) : Joined r b a := by
  induction h with
  | refl => exact .refl _
  | fwd h _ ih => exact ih.trans (.bwd h (.refl _))
  | bwd h _ ih => exact ih.trans (.fwd h (.refl _))

theorem Runs.joined {a b : α} (h : Runs r a b) : Joined r a b := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .fwd h ih

theorem Runs.snoc {a b c : α} (h : Runs r a b) : r b c → Runs r a c := by
  induction h with
  | refl => exact fun k => .step k (.refl _)
  | step h _ ih => exact fun k => .step h (ih k)

/-- Runs of joined points meet, if every point has at most one next point. -/
theorem meet (one : ∀ {a b c}, r a b → r a c → b = c) {a b : α} (h : Joined r a b) :
    ∃ c, Runs r a c ∧ Runs r b c := by
  induction h with
  | refl a => exact ⟨a, .refl _, .refl _⟩
  | fwd h _ ih => obtain ⟨c, x, y⟩ := ih; exact ⟨c, .step h x, y⟩
  | bwd h _ ih =>
    obtain ⟨c, x, y⟩ := ih
    cases x with
    | refl => exact ⟨_, .refl _, y.snoc h⟩
    | step k x => cases one h k; exact ⟨c, x, y⟩

theorem stop_iff (one : ∀ {a b c}, r a b → r a c → b = c) {a b : α} (stop : ∀ c, ¬ r b c) :
    Joined r a b ↔ Runs r a b := by
  constructor
  · intro h
    obtain ⟨c, x, y⟩ := meet (r := r) one h
    cases y with
    | refl => exact x
    | step k _ => exact absurd k (stop _)
  · exact Runs.joined

/-- A map that sends every step to a step, forward or backward, or to nothing. -/
theorem Joined.map (f : α → β) (h : ∀ {a b}, r a b → f a = f b ∨ s (f a) (f b) ∨ s (f b) (f a))
    {a b : α} (k : Joined r a b) : Joined s (f a) (f b) := by
  induction k with
  | refl => exact .refl _
  | fwd k _ ih =>
    rcases h k with e | e | e
    · rw [e]; exact ih
    · exact .fwd e ih
    · exact .bwd e ih
  | bwd k _ ih =>
    rcases h k with e | e | e
    · rw [← e]; exact ih
    · exact .bwd e ih
    · exact .fwd e ih

end General

variable {S C : Type} [DecidableEq C]

/-- Change one value of a list of numbers. -/
def put (v : C → Nat) (c : C) (k : Nat) : C → Nat := fun d => if d = c then k else v d

@[simp] theorem put_same (v : C → Nat) (c : C) (k : Nat) : put v c k c = k := by simp [put]
theorem put_other (v : C → Nat) {c d : C} (k : Nat) (h : d ≠ c) : put v c k d = v d := by simp [put, h]

/-- An instruction. `take c z n` goes to `z` if counter `c` is 0, and else takes one and goes to `n`. -/
inductive Ins (S C : Type)
  | stop
  | add (c : C) (n : S)
  | take (c : C) (z n : S)

/-- A configuration: a state and the values of the counters. -/
structure Conf (S C : Type) where
  st : S
  val : C → Nat

/-- One step of the program `P`. -/
inductive Next (P : S → Ins S C) : Conf S C → Conf S C → Prop
  | add {p v c n} : P p = .add c n → Next P ⟨p, v⟩ ⟨n, put v c (v c + 1)⟩
  | zero {p v c z n} : P p = .take c z n → v c = 0 → Next P ⟨p, v⟩ ⟨z, v⟩
  | take {p v c z n k} : P p = .take c z n → v c = k + 1 → Next P ⟨p, v⟩ ⟨n, put v c k⟩

theorem Next.one {P : S → Ins S C} {a b c : Conf S C} (h : Next P a b) (k : Next P a c) : b = c := by
  cases h <;> cases k <;> simp_all

/-- The places of the dial: one for each state, and for each state a place for the test and three
places for the change of its counter. -/
inductive Place (S : Type)
  | rest (p : S)
  | test (p : S)
  | turn (p : S) (i : Fin 3)

/-- Where the moving bar may stand at the three places of a change. -/
def third : Fin 3 → Nat → Prop
  | 0, x => x % 3 = 0 ∨ x % 3 = 1
  | 1, x => x % 3 = 1 ∨ x % 3 = 2
  | 2, x => x % 3 = 2 ∨ (x % 3 = 0 ∧ 0 < x)

/-- The contact rule between the dial and the bar `d`. -/
def ok (P : S → Ins S C) (q : Place S) (d : C) (x : Nat) : Prop :=
  match q with
  | .rest _ => x % 3 = 0
  | .test p => match P p with
    | .take c _ _ => if d = c then x = 0 else x % 3 = 0
    | _ => False
  | .turn p i => match P p with
    | .stop => False
    | .add c _ => if d = c then third i x else x % 3 = 0
    | .take c _ _ => if d = c then third i x else x % 3 = 0

/-- The track of the dial. -/
inductive Link (P : S → Ins S C) : Place S → Place S → Prop
  | low {p c n} : P p = .add c n → Link P (.rest p) (.turn p 0)
  | high {p c n} : P p = .add c n → Link P (.turn p 2) (.rest n)
  | high' {p c z n} : P p = .take c z n → Link P (.rest p) (.turn p 2)
  | low' {p c z n} : P p = .take c z n → Link P (.turn p 0) (.rest n)
  | one (p) : Link P (.turn p 0) (.turn p 1)
  | two (p) : Link P (.turn p 1) (.turn p 2)
  | inn {p c z n} : P p = .take c z n → Link P (.rest p) (.test p)
  | out {p c z n} : P p = .take c z n → Link P (.test p) (.rest z)

/-- A pose: the place of the dial and the places of the bars. -/
structure Pose (S C : Type) where
  dial : Place S
  bar : C → Nat

def Legal (P : S → Ins S C) (a : Pose S C) : Prop := ∀ d, ok P a.dial d (a.bar d)

/-- One step of the machine, listed in one direction. `Joined` also allows the other. -/
inductive Step (P : S → Ins S C) : Pose S C → Pose S C → Prop
  | dial {q q' v} : Link P q q' → Legal P ⟨q, v⟩ → Legal P ⟨q', v⟩ → Step P ⟨q, v⟩ ⟨q', v⟩
  | bar {q v} (c : C) : Legal P ⟨q, v⟩ → Legal P ⟨q, put v c (v c + 1)⟩ →
      Step P ⟨q, v⟩ ⟨q, put v c (v c + 1)⟩

/-- The pose of a configuration. -/
def pose (a : Conf S C) : Pose S C := ⟨.rest a.st, fun d => 3 * a.val d⟩

/-- The configuration at which the instruction now in progress began. -/
def source (P : S → Ins S C) (a : Pose S C) : Conf S C :=
  match a.dial with
  | .rest p => ⟨p, fun d => a.bar d / 3⟩
  | .test p => ⟨p, fun d => a.bar d / 3⟩
  | .turn p i => match P p with
    | .stop => ⟨p, fun d => a.bar d / 3⟩
    | .add c _ => ⟨p, fun d => if d = c then (if i = 2 then (a.bar d - 1) / 3 else a.bar d / 3)
        else a.bar d / 3⟩
    | .take c _ _ => ⟨p, fun d => if d = c then (if i = 2 then (a.bar d + 2) / 3 else a.bar d / 3 + 1)
        else a.bar d / 3⟩

theorem source_pose (P : S → Ins S C) (a : Conf S C) : source P (pose a) = a := by
  cases a with
  | mk p v =>
    simp only [source, pose, Conf.mk.injEq, true_and]
    funext d; omega

theorem source_dial {P : S → Ins S C} {q q' : Place S} {v : C → Nat} (l : Link P q q')
    (h : Legal P ⟨q, v⟩) (k : Legal P ⟨q', v⟩) :
    source P ⟨q, v⟩ = source P ⟨q', v⟩ ∨ Next P (source P ⟨q, v⟩) (source P ⟨q', v⟩) := by
  cases l with
  | @low p c n e =>
    left; simp only [source, e, Conf.mk.injEq, true_and]; funext d
    by_cases g : d = c <;> simp [g]
  | @high p c n e =>
    right
    have hc := h c; have kc := k c
    simp only [ok, e, if_true, third] at hc kc
    have := Next.add (P := P) (v := fun d => if d = c then (v d - 1) / 3 else v d / 3) e
    simp only [source, e, if_true]
    refine (congrArg (Next P _) ?_).mp this
    simp only [Conf.mk.injEq, true_and]; funext d
    by_cases g : d = c
    · subst g; simp [put]; omega
    · simp [put, g]
  | @high' p c z n e =>
    left; simp only [source, e, Conf.mk.injEq, true_and]; funext d
    have kc := h d; simp only [ok] at kc
    by_cases g : d = c
    · simp [g]; rw [← g]; omega
    · simp [g]
  | @low' p c z n e =>
    right
    have hc := h c; have kc := k c
    simp only [ok, e, if_true, third] at hc kc
    have := Next.take (P := P) (v := fun d => if d = c then v d / 3 + 1 else v d / 3)
      (k := v c / 3) e (by simp)
    simp only [source, e]
    have z2 : ((0 : Fin 3) = 2) = False := by decide
    simp only [z2, if_false]
    refine (congrArg (Next P _) ?_).mp this
    simp only [Conf.mk.injEq, true_and]; funext d
    by_cases g : d = c
    · subst g; simp [put]
    · simp [put, g]
  | one p =>
    left
    cases e : P p with
    | stop => simp [source, e]
    | add c n => simp [source, e]
    | take c z n => simp [source, e]
  | two p =>
    left
    cases e : P p with
    | stop => simp [source, e]
    | add c n =>
      have hc := h c; have kc := k c
      simp only [ok, e, if_true, third] at hc kc
      simp only [source, e, Conf.mk.injEq, true_and]; funext d
      by_cases g : d = c
      · subst g; simp; omega
      · simp [g]
    | take c z n =>
      have hc := h c; have kc := k c
      simp only [ok, e, if_true, third] at hc kc
      simp only [source, e, Conf.mk.injEq, true_and]; funext d
      by_cases g : d = c
      · subst g; simp; omega
      · simp [g]
  | inn e => left; simp [source]
  | @out p c z n e =>
    right
    have hc := h c
    simp only [ok, e, if_true] at hc
    exact Next.zero (P := P) e (by simp [hc])

theorem source_bar {P : S → Ins S C} {q : Place S} {v : C → Nat} (c : C)
    (h : Legal P ⟨q, v⟩) (k : Legal P ⟨q, put v c (v c + 1)⟩) :
    source P ⟨q, v⟩ = source P ⟨q, put v c (v c + 1)⟩ := by
  have hc := h c; have kc := k c
  simp only [put_same] at kc
  cases q with
  | rest p => simp only [ok] at hc kc; omega
  | test p =>
    cases e : P p with
    | stop => simp [ok, e] at hc
    | add d n => simp [ok, e] at hc
    | take d z n =>
      simp only [ok, e] at hc kc
      by_cases g : c = d
      · simp [g] at kc
      · simp only [g, if_false] at hc kc; omega
  | turn p i =>
    have fin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    cases e : P p with
    | stop => simp [ok, e] at hc
    | add d n =>
      simp only [ok, e] at hc kc
      by_cases g : c = d
      · subst g
        simp only [if_true] at hc kc
        simp only [source, e, Conf.mk.injEq, true_and]; funext a
        by_cases j : a = c
        · subst j
          rcases fin i with i | i | i <;> subst i <;> simp [third, put] at hc kc ⊢ <;> omega
        · simp [put, j]
      · simp only [g, if_false] at hc kc; omega
    | take d z n =>
      simp only [ok, e] at hc kc
      by_cases g : c = d
      · subst g
        simp only [if_true] at hc kc
        simp only [source, e, Conf.mk.injEq, true_and]; funext a
        by_cases j : a = c
        · subst j
          rcases fin i with i | i | i <;> subst i <;> simp [third, put] at hc kc ⊢ <;> omega
        · simp [put, j]
      · simp only [g, if_false] at hc kc; omega

theorem put_put (v : C → Nat) (c : C) (i j : Nat) : put (put v c i) c j = put v c j := by
  funext d; by_cases g : d = c <;> simp [put, g]

theorem put_self (v : C → Nat) (c : C) : put v c (v c) = v := by
  funext d; by_cases g : d = c <;> simp [put, g]

/-- The bar of counter `c` moves up by one while the dial waits. -/
theorem slide {P : S → Ins S C} {q : Place S} {v : C → Nat} {c : C} (k : Nat)
    (h : Legal P ⟨q, put v c k⟩) (g : Legal P ⟨q, put v c (k + 1)⟩) :
    Step P ⟨q, put v c k⟩ ⟨q, put v c (k + 1)⟩ := by
  have := Step.bar (P := P) (q := q) (v := put v c k) c h (by simpa [put_put] using g)
  simpa [put_put] using this

/-- The way through the three places of a change, from count `k` to count `k+1`. -/
theorem climb {P : S → Ins S C} {p l u : S} {v : C → Nat} {c : C} (k : Nat)
    (hv : ∀ d, v d % 3 = 0)
    (rule : ∀ i d x, ok P (.turn p i) d x = if d = c then third i x else x % 3 = 0)
    (low : Link P (.rest l) (.turn p 0) ∨ Link P (.turn p 0) (.rest l))
    (high : Link P (.rest u) (.turn p 2) ∨ Link P (.turn p 2) (.rest u)) :
    Joined (Step P) ⟨.rest l, put v c (3 * k)⟩ ⟨.rest u, put v c (3 * k + 3)⟩ := by
  have rest : ∀ s i, i % 3 = 0 → Legal P ⟨.rest s, put v c i⟩ := by
    intro s i hi d; simp only [ok]
    by_cases g : d = c
    · simp [put, g, hi]
    · simp [put, g, hv d]
  have turn : ∀ j i, third j i → Legal P ⟨.turn p j, put v c i⟩ := by
    intro j i hi d; rw [rule]
    by_cases g : d = c
    · simp [put, g, hi]
    · simp [put, g, hv d]
  have a0 := turn 0 (3 * k) (by simp only [third]; omega)
  have a1 := turn 0 (3 * k + 1) (by simp only [third]; omega)
  have b1 := turn 1 (3 * k + 1) (by simp only [third]; omega)
  have b2 := turn 1 (3 * k + 2) (by simp only [third]; omega)
  have c2 := turn 2 (3 * k + 2) (by simp only [third]; omega)
  have c3 := turn 2 (3 * k + 3) (by simp only [third]; omega)
  have l0 := rest l (3 * k) (by omega)
  have u3 := rest u (3 * k + 3) (by omega)
  have way : Joined (Step P) ⟨.turn p 0, put v c (3 * k)⟩ ⟨.turn p 2, put v c (3 * k + 3)⟩ :=
    .fwd (slide _ a0 a1) (.fwd (.dial (.one p) a1 b1) (.fwd (slide _ b1 b2)
      (.fwd (.dial (.two p) b2 c2) (.fwd (slide _ c2 c3) (.refl _)))))
  have start : Joined (Step P) ⟨.rest l, put v c (3 * k)⟩ ⟨.turn p 0, put v c (3 * k)⟩ := by
    rcases low with h | h
    · exact .fwd (.dial h l0 a0) (.refl _)
    · exact .bwd (.dial h a0 l0) (.refl _)
  have stop : Joined (Step P) ⟨.turn p 2, put v c (3 * k + 3)⟩ ⟨.rest u, put v c (3 * k + 3)⟩ := by
    rcases high with h | h
    · exact .bwd (.dial h u3 c3) (.refl _)
    · exact .fwd (.dial h c3 u3) (.refl _)
  exact start.trans (way.trans stop)

theorem pose_put (p : S) (v : C → Nat) (c : C) (k : Nat) :
    pose ⟨p, put v c k⟩ = ⟨.rest p, put (fun d => 3 * v d) c (3 * k)⟩ := by
  simp only [pose, Pose.mk.injEq, true_and]; funext d
  by_cases g : d = c <;> simp [put, g]

/-- Every step of the program can be played. -/
theorem play_next {P : S → Ins S C} {a b : Conf S C} (h : Next P a b) :
    Joined (Step P) (pose a) (pose b) := by
  cases h with
  | @add p v c n e =>
    have w := climb (P := P) (p := p) (l := p) (u := n) (v := fun d => 3 * v d) (c := c) (v c)
      (fun d => Nat.mul_mod_right 3 (v d)) (fun i d x => by simp only [ok, e]) (.inl (.low e)) (.inr (.high e))
    rw [pose_put]
    have := put_self (fun d => 3 * v d) c
    simp only at this
    rw [this] at w
    exact w
  | @zero p v c z n e h0 =>
    have rest : ∀ s, Legal P ⟨.rest s, fun d => 3 * v d⟩ := by intro s d; simp only [ok]; omega
    have test : Legal P ⟨.test p, fun d => 3 * v d⟩ := by
      intro d; simp only [ok, e]
      by_cases g : d = c
      · simp [g, h0]
      · simp only [g, if_false]; omega
    exact .fwd (.dial (.inn e) (rest p) test) (.fwd (.dial (.out e) test (rest z)) (.refl _))
  | @take p v c z n k e h1 =>
    have w := climb (P := P) (p := p) (l := n) (u := p) (v := fun d => 3 * v d) (c := c) k
      (fun d => Nat.mul_mod_right 3 (v d)) (fun i d x => by simp only [ok, e]) (.inr (.low' e)) (.inl (.high' e))
    rw [pose_put]
    have := put_self (fun d => 3 * v d) c
    simp only [h1] at this
    have t : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [t] at this
    rw [this] at w
    exact w.symm

/-- Configurations reach each other on the bars exactly when computation steps join them. -/
theorem machine_iff (P : S → Ins S C) (a b : Conf S C) :
    Joined (Step P) (pose a) (pose b) ↔ Joined (Next P) a b := by
  constructor
  · intro h
    have := h.map (s := Next P) (source P) (by
      intro x y k
      cases k with
      | dial l h k =>
        rcases source_dial l h k with e | e
        · exact .inl e
        · exact .inr (.inl e)
      | bar c h k => exact .inl (source_bar c h k))
    rwa [source_pose, source_pose] at this
  · intro h
    induction h with
    | refl => exact .refl _
    | fwd h _ ih => exact (play_next h).trans ih
    | bwd h _ ih => exact (play_next h).symm.trans ih

/-- A stopped configuration can be reached on the bars exactly when the run stops there. -/
theorem reach_iff (P : S → Ins S C) (a b : Conf S C) (h : P b.st = .stop) :
    Joined (Step P) (pose a) (pose b) ↔ Runs (Next P) a b := by
  rw [machine_iff]
  refine stop_iff (fun h k => h.one k) ?_
  intro c k
  cases k <;> simp_all

end EndlessBars
