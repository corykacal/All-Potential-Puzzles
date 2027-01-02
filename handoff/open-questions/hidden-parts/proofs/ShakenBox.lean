-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `HiddenDefs.lean`.

Hidden parts that move on their own. After each push the loose parts of a box may shift, unseen.

* `sure_iff`. The general test for a sure win when the loose parts move as badly as possible.
* `careful_play`, `held_for_ever`, `loose_iff`. Suppose the loose parts can go to every place and only
  block pushes, blocked pushes are felt, and the goal is seen. Then the player surely wins from every
  start exactly when every class has a way to the goal whose pushes work from every place of the
  loose parts. A class is a state without the places of its loose parts.
* `two_exits`. One of two exits is always open, and still no plan is sure to get out.
* `feeling_needed`. With loose parts it matters that a blocked push is felt.
* `calm_spell`. Repeating one good list wins as soon as the parts keep still for 2 L - 1 pushes in a row.
* `settling`. One move that settles the loose parts before each push turns the box into an ordinary one.
* `fiddling`, `failures`. Pushing at random opens every box without traps. With d pushes and a goal at most
  D pushes away it takes at most d + d^2 + ... + d^D pushes on average.
* `paired_fiddling`. If every push has its own reversal, d n (n + 1) / 2 pushes are enough on average, for n
  states outside the goal.

Random walks on undirected graphs are classical (Aleliunas and others 1979). That the bounds of `fiddling`
and `paired_fiddling` are reached is only in the note and not in this file. Force, friction and the real
chances of a shaken box are not covered.
-/

namespace HiddenPlay

set_option linter.unusedVariables false

variable {S M O A C : Type}

/-! ### Worst case: somebody moves the loose parts after every push -/

/-- The plan reaches the goal from `s` in at most `n` pushes, whatever the loose parts do.
`drift s t` says that the loose parts may take the state `s` to the state `t`. They may do so after
every push. -/
def Plan.Beats (B : Hidden S M O) (answer : M → S → A) (drift : S → S → Prop) (goal : S → Prop) :
    Nat → Plan M A → S → Prop
  | _, .stop, s => goal s
  | 0, .push _ _, _ => False
  | n + 1, .push m next, s =>
    ∀ t, drift (B.step m s) t → (next (answer m s)).Beats B answer drift goal n t

theorem beats_stop {B : Hidden S M O} {answer : M → S → A} {drift : S → S → Prop} {goal : S → Prop}
    {n : Nat} {s : S} : (Plan.stop : Plan M A).Beats B answer drift goal n s ↔ goal s := by
  cases n <;> exact Iff.rfl

/-- The states that are possible after the push `m` and the answer `a`, if the states in `X` were
possible before. -/
def after (B : Hidden S M O) (answer : M → S → A) (drift : S → S → Prop) (X : S → Prop) (m : M)
    (a : A) : S → Prop :=
  fun t => ∃ s, X s ∧ answer m s = a ∧ drift (B.step m s) t

/-- The sets of states from which the player surely wins in `n` pushes: the whole set is at the
goal, or after some push every answer leaves a set that is won in one push less. -/
inductive Sure (B : Hidden S M O) (answer : M → S → A) (drift : S → S → Prop) (goal : S → Prop) :
    Nat → (S → Prop) → Prop
  | done {n X} : (∀ s, X s → goal s) → Sure B answer drift goal n X
  | push {n X} (m : M) : (∀ a, Sure B answer drift goal n (after B answer drift X m a)) →
      Sure B answer drift goal (n + 1) X

/-- **The general criterion.** One plan works for all states of `X` exactly when `X` is in the
smallest family of sets that contains the sets inside the goal and is closed under good pushes. -/
theorem sure_iff {B : Hidden S M O} {answer : M → S → A} {drift : S → S → Prop} {goal : S → Prop}
    {n : Nat} {X : S → Prop} :
    Sure B answer drift goal n X ↔
      ∃ p : Plan M A, ∀ s, X s → p.Beats B answer drift goal n s := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨.stop, fun s hs => beats_stop.2 (h s hs)⟩
    | push m _ ih =>
      refine ⟨.push m fun a => Classical.choose (ih a), fun s hs => ?_⟩
      intro t ht
      exact Classical.choose_spec (ih (answer m s)) t ⟨s, hs, rfl, ht⟩
  · intro ⟨p, h⟩
    induction n generalizing X p with
    | zero =>
      cases p with
      | stop => exact .done fun s hs => beats_stop.1 (h s hs)
      | push m next => exact .done fun s hs => (h s hs).elim
    | succ n ih =>
      cases p with
      | stop => exact .done fun s hs => beats_stop.1 (h s hs)
      | push m next =>
        refine .push m fun a => ih (next a) ?_
        intro t ⟨s, hs, e, ht⟩
        have := h s hs t ht
        rw [e] at this
        exact this

/-! ### Loose parts that only block -/

/-- A box with loose parts. Two states are in the same class if they differ only in the places of
the loose parts. The look depends on the class only. The loose parts can only block: if a push works
in some states of a class, then it leads to one and the same class. -/
structure Loose (B : Hidden S M O) (C : Type) where
  /-- The class of a state: everything except the places of the loose parts. -/
  cls : S → C
  /-- Where a push leads if it works. -/
  jump : M → C → C
  /-- What is seen. -/
  look : C → O
  onto : ∀ c, ∃ s, cls s = c
  jumps : ∀ m s t, B.go m s = some t → cls t = jump m (cls s)
  looks : ∀ s, B.see s = look (cls s)

/-- The push works from every place of the loose parts. -/
def Loose.Works {B : Hidden S M O} (L : Loose B C) (m : M) (c : C) : Prop :=
  ∀ s, L.cls s = c → B.go m s ≠ none

/-- There is a way to the goal with at most `n` pushes, and each of them works from every place of
the loose parts. -/
inductive Loose.Route {B : Hidden S M O} (L : Loose B C) (goal : C → Prop) : Nat → C → Prop
  | home {n c} : goal c → L.Route goal n c
  | push {n c} (m : M) : L.Works m c → L.Route goal n (L.jump m c) → L.Route goal (n + 1) c

section Blocking

variable {B : Hidden S M O} {L : Loose B C} {goal : C → Prop}

theorem Loose.Route.mono {n c} (h : L.Route goal n c) : ∀ {k}, n ≤ k → L.Route goal k c := by
  induction h with
  | home g => exact fun _ => .home g
  | push m w _ ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => exact .push m w (ih (by omega))

theorem Plan.Beats.mono {answer : M → S → A} {drift : S → S → Prop} {g : S → Prop} :
    ∀ {n k : Nat} {p : Plan M A} {s : S}, n ≤ k → p.Beats B answer drift g n s →
      p.Beats B answer drift g k s
  | n, k, .stop, s, _, h => beats_stop.2 (beats_stop.1 h)
  | 0, _, .push _ _, _, _, h => h.elim
  | n + 1, 0, .push _ _, _, l, _ => by omega
  | n + 1, k + 1, .push m next, s, l, h => fun t ht =>
      Plan.Beats.mono (Nat.le_of_succ_le_succ l) (h t ht)

/-- The main step. `X` lists the classes that are still possible. The player follows the sure way of
the first one. If a push is blocked, the first class is ruled out and nothing else has changed. If
it works, all possible classes move, and the first one is a push closer to the goal. -/
theorem careful (visible : ∀ c c', L.look c = L.look c' → goal c → goal c') {d : Nat}
    (route : ∀ c, L.Route goal d c) {drift : S → S → Prop}
    (keeps : ∀ s t, drift s t → L.cls s = L.cls t) :
    ∀ (k : Nat) (X : List C), X.length ≤ k → ∀ o, ∃ p : Plan M (Bool × O),
      ∀ s, L.cls s ∈ X → B.see s = o → p.Beats B B.feel drift (fun s => goal (L.cls s)) (k * d) s
  | 0, [], _, _ => ⟨.stop, fun _ h _ => by cases h⟩
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], _, _ => ⟨.stop, fun _ h _ => by cases h⟩
  | k + 1, c :: X, hX, o => by
    have hX : X.length ≤ k := by simpa using hX
    -- The same with a shorter way for the first class.
    have key : ∀ e c, L.Route goal e c → ∀ X : List C, X.length ≤ k → ∀ o,
        ∃ p : Plan M (Bool × O), ∀ s, L.cls s ∈ c :: X → B.see s = o →
          p.Beats B B.feel drift (fun s => goal (L.cls s)) (e + k * d) s := by
      intro e c r
      induction r with
      | @home e c g =>
        intro X hX o
        by_cases ho : L.look c = o
        · refine ⟨.stop, fun s _ hs => ?_⟩
          exact beats_stop.2 <| visible c _ (by rw [ho, ← hs, L.looks]) g
        · obtain ⟨p, hp⟩ := careful visible route keeps k X hX o
          refine ⟨p, fun s hs so => (hp s ?_ so).mono (by omega)⟩
          cases hs with
          | head => exact absurd (by rw [← L.looks]; exact so) ho
          | tail _ h => exact h
      | @push e c m w _ ih =>
        intro X hX o
        have bl := fun o => careful visible route keeps k X hX o
        have go := fun o => ih (X.map (L.jump m)) (by simpa using hX) o
        refine ⟨.push m fun a => if a.1 then Classical.choose (go a.2)
          else Classical.choose (bl a.2), fun s hs _ => ?_⟩
        have e1 : e + 1 + k * d = (e + k * d) + 1 := by omega
        rw [e1]
        intro t ht
        have lt : B.see t = B.see (B.step m s) := by rw [L.looks, L.looks, keeps _ _ ht]
        cases hg : B.go m s with
        | none =>
          have st : B.step m s = s := by simp [Hidden.step, hg]
          have fe : B.feel m s = (false, B.see (B.step m s)) := by simp [Hidden.feel, hg]
          rw [fe]
          refine (Classical.choose_spec (bl _) t ?_ lt).mono (by omega)
          rw [← keeps _ _ ht, st]
          cases hs with
          | head => exact absurd hg (w s rfl)
          | tail _ h => exact h
        | some u =>
          have st : B.step m s = u := by simp [Hidden.step, hg]
          have fe : B.feel m s = (true, B.see (B.step m s)) := by simp [Hidden.feel, hg]
          rw [fe]
          refine Classical.choose_spec (go _) t ?_ lt
          rw [← keeps _ _ ht, st, L.jumps m s u hg]
          cases hs with
          | head => exact .head _
          | tail _ h => exact .tail _ (List.mem_map_of_mem _ h)
    obtain ⟨p, hp⟩ := key d c (route c) X hX o
    exact ⟨p, fun s hs so => (hp s hs so).mono (by rw [Nat.succ_mul]; omega)⟩

/-- **Careful play beats loose parts.** The player feels blocked pushes and can see the goal. From
every class there is a way to the goal whose pushes work from every place of the loose parts. Then
one plan reaches the goal from every state, whatever the loose parts do after each push. The number
of pushes is at most the number of classes times the length of the longest such way. -/
theorem careful_play (visible : ∀ c c', L.look c = L.look c' → goal c → goal c') {d : Nat}
    (route : ∀ c, L.Route goal d c) {drift : S → S → Prop}
    (keeps : ∀ s t, drift s t → L.cls s = L.cls t) (all : List C) (every : ∀ c, c ∈ all) :
    ∃ f : O → Plan M (Bool × O), ∀ s,
      (f (B.see s)).Beats B B.feel drift (fun s => goal (L.cls s)) (all.length * d) s := by
  have h := fun o => careful visible route keeps all.length all (Nat.le_refl _) o
  exact ⟨fun o => Classical.choose (h o), fun s => Classical.choose_spec (h _) s (every _) rfl⟩

/-- **Loose parts can hold the box for ever.** The loose parts can go to every place. If a class has
no way to the goal whose pushes work from every place of the loose parts, then every plan of the
player fails from some state of this class, also if the player feels or sees everything that can be
noticed. -/
theorem held_for_ever {drift : S → S → Prop} (free : ∀ s t, L.cls s = L.cls t → drift s t)
    (answer : M → S → A) : ∀ (n : Nat) (p : Plan M A) (c : C), (∀ d, ¬ L.Route goal d c) →
      ∃ s, L.cls s = c ∧ ¬ p.Beats B answer drift (fun s => goal (L.cls s)) n s
  | n, .stop, c, h => by
    obtain ⟨s, hs⟩ := L.onto c
    refine ⟨s, hs, fun b => h 0 (.home ?_)⟩
    have := beats_stop.1 b
    rw [← hs]; exact this
  | 0, .push _ _, c, _ => by
    obtain ⟨s, hs⟩ := L.onto c
    exact ⟨s, hs, fun b => b⟩
  | n + 1, .push m next, c, h => by
    by_cases w : L.Works m c
    · obtain ⟨s, hs⟩ := L.onto c
      cases hg : B.go m s with
      | none => exact absurd hg (w s hs)
      | some u =>
        have st : B.step m s = u := by simp [Hidden.step, hg]
        have cu : L.cls u = L.jump m c := by rw [L.jumps m s u hg, hs]
        obtain ⟨t, ht, no⟩ := held_for_ever free answer n (next (answer m s)) (L.jump m c)
          fun d r => h (d + 1) (.push m w r)
        exact ⟨s, hs, fun b => no (b t (free _ _ (by rw [st, cu, ht])))⟩
    · have ⟨s, hs⟩ : ∃ s, L.cls s = c ∧ B.go m s = none := by
        apply Classical.byContradiction
        intro no
        exact w fun s hs e => no ⟨s, hs, e⟩
      have st : B.step m s = s := by simp [Hidden.step, hs.2]
      obtain ⟨t, ht, no⟩ := held_for_ever free answer n (next (answer m s)) c h
      exact ⟨s, hs.1, fun b => no (b t (free _ _ (by rw [st, hs.1, ht])))⟩

/-- **The exact criterion for loose parts that only block.** There are finitely many classes, the
loose parts can go to every place after every push, the player feels blocked pushes, and the goal can be seen. Then the
player can surely win from every start exactly when every class has a way to the goal whose pushes
work from every place of the loose parts. -/
theorem loose_iff (visible : ∀ c c', L.look c = L.look c' → goal c → goal c')
    (all : List C) (every : ∀ c, c ∈ all) :
    (∃ (n : Nat) (f : O → Plan M (Bool × O)), ∀ s,
      (f (B.see s)).Beats B B.feel (fun s t => L.cls s = L.cls t) (fun s => goal (L.cls s)) n s) ↔
    ∀ c, ∃ d, L.Route goal d c := by
  constructor
  · intro ⟨n, f, h⟩ c
    apply Classical.byContradiction
    intro no
    obtain ⟨s, hs, b⟩ := held_for_ever (L := L) (fun _ _ h => h) B.feel n (f (L.look c)) c
      fun d r => no ⟨d, r⟩
    exact b (by have := h s; rwa [L.looks, hs] at this)
  · intro h
    have bound : ∀ X : List C, ∃ d, ∀ c ∈ X, L.Route goal d c := by
      intro X
      induction X with
      | nil => exact ⟨0, fun _ h => by cases h⟩
      | cons c X ih =>
        obtain ⟨d, hd⟩ := ih
        obtain ⟨e, he⟩ := h c
        refine ⟨d + e, fun c' h' => ?_⟩
        cases h' with
        | head => exact he.mono (by omega)
        | tail _ h' => exact (hd c' h').mono (by omega)
    obtain ⟨d, hd⟩ := bound all
    obtain ⟨f, hf⟩ := careful_play (L := L) visible (fun c => hd c (every c))
      (fun _ _ h => h) all every
    exact ⟨_, f, hf⟩

end Blocking

/-! ### Two small boxes -/

/-- Two exits and one loose part. In state 0 the loose part lies before the second exit, in state 1
before the first one. State 2 is outside. Push `true` goes through the first exit and push `false`
through the second. Each of them also leads back in. -/
def twoExits : Hidden (Fin 3) Bool Bool where
  go m s := match m, s with
    | true, 0 => some 2
    | true, 2 => some 0
    | false, 1 => some 2
    | false, 2 => some 1
    | _, _ => none
  see s := s == 2

/-- The loose part moves as long as the player is inside. -/
def twoExitsLoose : Loose twoExits Bool where
  cls s := s == 2
  jump _ c := !c
  look c := c
  onto c := ⟨if c then 2 else 0, by revert c; decide⟩
  jumps := by decide
  looks := by decide

/-- **One of two exits is always open, and nobody gets out.** Every push can be taken back, and in
the calm box the two pushes `true`, `false` lead through the goal from both states. But no plan wins
if the loose part moves after every push, whatever the player can notice. -/
theorem two_exits :
    twoExits.Reversible ∧
    (∀ s, s = 2 ∨ twoExits.step true s = 2 ∨ twoExits.step false (twoExits.step true s) = 2) ∧
    ∀ (answer : Bool → Fin 3 → A) (n : Nat) (p : Plan Bool A), ∃ s, s ≠ 2 ∧
      ¬ p.Beats twoExits answer (fun s t => (s == 2) = (t == 2)) (fun s => (s == 2) = true) n s := by
  refine ⟨⟨id, by decide⟩, by decide, fun answer n p => ?_⟩
  have no : ∀ d, ¬ twoExitsLoose.Route (fun c => c = true) d false := by
    intro d r
    cases r with
    | home h => cases h
    | push m w _ =>
      cases m with
      | true => exact w 1 rfl rfl
      | false => exact w 0 rfl rfl
  obtain ⟨s, hs, b⟩ := held_for_ever (L := twoExitsLoose) (goal := fun c => c = true)
    (fun _ _ h => h) answer n p false no
  exact ⟨s, by intro e; subst e; exact absurd hs (by decide), b⟩

/-- Six states. In the states 0 and 1 the exit is push 0, in the states 2 and 3 it is push 2. States
4 and 5 are outside. At the wrong exit the push sometimes slips from one pair to the other. Pushes 1
and 3 take the pushes 0 and 2 back. -/
def slippery : Hidden (Fin 6) (Fin 4) Bool where
  go m s := match m, s with
    | 0, 0 => some 4
    | 0, 1 => some 5
    | 0, 2 => some 0
    | 1, 4 => some 0
    | 1, 5 => some 1
    | 1, 0 => some 2
    | 2, 2 => some 4
    | 2, 3 => some 5
    | 2, 0 => some 2
    | 3, 4 => some 2
    | 3, 5 => some 3
    | 3, 2 => some 0
    | _, _ => none
  see s := decide (4 ≤ s.val)

/-- The classes of `slippery` are the three pairs of states. -/
def slipperyLoose : Loose slippery (Fin 3) where
  cls s := ⟨s.val / 2, by have := s.isLt; omega⟩
  jump m c := match m, c with
    | 0, 0 => 2
    | 0, 1 => 0
    | 1, 2 => 0
    | 1, 0 => 1
    | 2, 1 => 2
    | 2, 0 => 1
    | 3, 2 => 1
    | 3, 1 => 0
    | _, c => c
  look c := decide (c = 2)
  onto c := ⟨⟨2 * c.val, by omega⟩, by revert c; decide⟩
  jumps := by decide
  looks := by decide

/-- **With loose parts it matters that a blocked push is felt.** In the box `slippery` every push
can be taken back and the loose parts only block. Every class has an exit that works from every
place of the loose parts, one push away. So a player who feels blocked pushes surely gets out. But
if blocked pushes are silent, no plan is sure. -/
theorem feeling_needed :
    slippery.Reversible ∧
    (∃ f : Bool → Plan (Fin 4) (Bool × Bool), ∀ s, (f (slippery.see s)).Beats slippery slippery.feel
      (fun s t => slipperyLoose.cls s = slipperyLoose.cls t)
      (fun s => slipperyLoose.cls s = 2) 3 s) ∧
    ∀ (n : Nat) (p : Plan (Fin 4) Bool), ∃ s : Fin 6, s.val < 4 ∧
      ¬ p.Beats slippery slippery.hush (fun s t => slipperyLoose.cls s = slipperyLoose.cls t)
        (fun s => slipperyLoose.cls s = 2) n s := by
  refine ⟨⟨fun m => match m with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2, by decide⟩, ?_, ?_⟩
  · refine careful_play (L := slipperyLoose) (goal := fun c => c = 2) (d := 1) (by decide) ?_
      (fun _ _ h => h) [0, 1, 2] (by decide)
    intro c
    match c with
    | 0 => exact .push 0 (by unfold Loose.Works; decide) (.home rfl)
    | 1 => exact .push 2 (by unfold Loose.Works; decide) (.home rfl)
    | 2 => exact .home rfl
  · intro n
    induction n with
    | zero =>
      intro p
      cases p with
      | stop => exact ⟨0, by decide, fun b => absurd (beats_stop.1 b) (by decide)⟩
      | push m next => exact ⟨0, by decide, fun b => b⟩
    | succ n ih =>
      intro p
      cases p with
      | stop => exact ⟨0, by decide, fun b => absurd (beats_stop.1 b) (by decide)⟩
      | push m next =>
        obtain ⟨t, ht, no⟩ := ih (next false)
        have slip : ∀ (m : Fin 4) (t : Fin 6), t.val < 4 → ∃ s : Fin 6, s.val < 4 ∧
            slippery.hush m s = false ∧
            slipperyLoose.cls (slippery.step m s) = slipperyLoose.cls t := fun m t ht =>
          ⟨if t.val < 2 then (if m = 0 then 2 else 1) else (if m = 2 then 0 else 3),
            by revert m t; decide⟩
        obtain ⟨s, hs, e, c⟩ := slip m t ht
        exact ⟨s, hs, fun b => no (by have := b t c; rwa [e] at this)⟩

/-! ### Calm spells and settling -/

/-- **A calm spell is enough.** The list `w` passes through the goal from every state of the calm
box. The player repeats `w` without end, and `x n` is the state before push number `n`. If the loose
parts keep still during any `2 L - 1` pushes in a row, where `L` is the length of `w`, then the goal
is reached during these pushes. -/
theorem calm_spell {B : Hidden S M O} {goal : S → Prop} {w : List M}
    (wins : ∀ s, ∃ i, i ≤ w.length ∧ goal (B.run (w.take i) s))
    {u : Nat → M} (repeats : ∀ n, w[n % w.length]? = some (u n))
    {x : Nat → S} {b : Nat}
    (calm : ∀ n, b ≤ n → n < b + (2 * w.length - 1) → x (n + 1) = B.step (u n) (x n)) :
    ∃ n, b ≤ n ∧ n ≤ b + (2 * w.length - 1) ∧ goal (x n) := by
  have run_append : ∀ (v w : List M) (s : S), B.run (v ++ w) s = B.run w (B.run v s) := by
    intro v
    induction v with
    | nil => exact fun _ _ => rfl
    | cons m v ih => intro w s; exact ih w _
  have pos : 0 < w.length := by
    cases w with
    | nil => have := repeats 0; simp at this
    | cons => simp
  -- The next time at which the list starts again.
  have ⟨a, h1, h2, h3⟩ : ∃ a, b ≤ a ∧ a ≤ b + (w.length - 1) ∧ a % w.length = 0 := by
    by_cases h : b % w.length = 0
    · exact ⟨b, by omega, by omega, h⟩
    · refine ⟨b + (w.length - b % w.length), by omega, by omega, ?_⟩
      have l := Nat.mod_lt b pos
      have e := Nat.div_add_mod b w.length
      have : b + (w.length - b % w.length) = w.length * (b / w.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this]; exact Nat.mul_mod_right _ _
  have along : ∀ i, i ≤ w.length → x (a + i) = B.run (w.take i) (x a) := by
    intro i
    induction i with
    | zero => intro _; simp [Hidden.run]
    | succ i ih =>
      intro hi
      have e : (a + i) % w.length = i := by
        rw [Nat.add_mod, h3, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have g := repeats (a + i)
      rw [e] at g
      rw [List.take_succ, g, run_append, ← ih (by omega)]
      exact calm (a + i) (by omega) (by omega)
  obtain ⟨i, hi, g⟩ := wins (x a)
  exact ⟨a + i, by omega, by omega, by rw [along i hi]; exact g⟩

/-- The box that is left when the player settles the loose parts before every push. -/
def Hidden.settled (B : Hidden S M O) (settle : S → S) : Hidden S M O where
  go m s := (B.go m s).map settle
  see := B.see

/-- **One settling move takes the luck out of the box.** `settle` moves the loose parts to a place
that does not depend on where they were. Before every push the player settles, and after every push
the loose parts move as they like. Then the settled states are the states of an ordinary box without
loose parts, and they follow the list of pushes. -/
theorem settling {B : Hidden S M O} {settle : S → S} {drift : S → S → Prop}
    (still : ∀ s, settle (settle s) = settle s) (forget : ∀ s t, drift s t → settle s = settle t)
    {x : Nat → S} {u : Nat → M}
    (play : ∀ n, drift (B.step (u n) (settle (x n))) (x (n + 1))) (n : Nat) :
    settle (x n) = (B.settled settle).run ((List.range n).map u) (settle (x 0)) := by
  have run_append : ∀ (v w : List M) s, (B.settled settle).run (v ++ w) s =
      (B.settled settle).run w ((B.settled settle).run v s) := by
    intro v
    induction v with
    | nil => exact fun _ _ => rfl
    | cons m v ih => intro w s; exact ih w _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, run_append, ← ih, ← forget _ _ (play n)]
    show _ = (B.settled settle).step (u n) (settle (x n))
    unfold Hidden.step Hidden.settled
    cases h : B.go (u n) (settle (x n)) with
    | none => simp [h, still]
    | some t => simp [h]

/-! ### Fiddling: pushes at random

There is no probability in this part. Instead of one random list of `T` pushes, all `d ^ T` lists of
`T` pushes are counted, where `d` is the number of different pushes. -/

/-- The sum of `f` over a list. -/
def sumOf {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: l => f x + sumOf f l

section Sums

variable {X Y : Type}

theorem sumOf_append (f : X → Nat) : ∀ l k : List X, sumOf f (l ++ k) = sumOf f l + sumOf f k
  | [], _ => by simp [sumOf]
  | x :: l, k => by simp [sumOf, sumOf_append f l k, Nat.add_assoc]

theorem sumOf_map (f : Y → Nat) (g : X → Y) : ∀ l, sumOf f (l.map g) = sumOf (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by simp [sumOf, sumOf_map f g l]

theorem sumOf_bind (f : Y → Nat) (g : X → List Y) :
    ∀ l : List X, sumOf f (l.bind g) = sumOf (fun x => sumOf f (g x)) l
  | [] => rfl
  | x :: l => by simp [sumOf, sumOf_append, sumOf_bind f g l]

theorem sumOf_le {f g : X → Nat} : ∀ {l : List X}, (∀ x ∈ l, f x ≤ g x) → sumOf f l ≤ sumOf g l
  | [], _ => Nat.le_refl _
  | x :: l, h => Nat.add_le_add (h x (.head _)) (sumOf_le fun y hy => h y (.tail _ hy))

theorem sumOf_const (c : Nat) : ∀ l : List X, sumOf (fun _ => c) l = l.length * c
  | [] => by simp [sumOf]
  | x :: l => by simp [sumOf, sumOf_const c l, Nat.succ_mul, Nat.add_comm]

theorem sumOf_add (f g : X → Nat) :
    ∀ l : List X, sumOf (fun x => f x + g x) l = sumOf f l + sumOf g l
  | [] => rfl
  | x :: l => by simp only [sumOf, sumOf_add f g l]; omega

theorem sumOf_mul (c : Nat) (f : X → Nat) :
    ∀ l : List X, sumOf (fun x => c * f x) l = c * sumOf f l
  | [] => by simp [sumOf]
  | x :: l => by simp only [sumOf, sumOf_mul c f l, Nat.mul_add]

/-- One term can be better than the others. -/
theorem sumOf_le_one {f : X → Nat} {H a : Nat} : ∀ {l : List X}, (∀ x ∈ l, f x ≤ H) →
    (∃ x ∈ l, f x ≤ a) → sumOf f l + H ≤ a + l.length * H
  | [], _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | x :: l, h, ⟨y, hy, hya⟩ => by
    have hx := h x (.head _)
    have hl : ∀ y ∈ l, f y ≤ H := fun y hy => h y (.tail _ hy)
    have e : (x :: l).length * H = l.length * H + H := by simp [Nat.succ_mul]
    rw [e]
    show f x + sumOf f l + H ≤ _
    cases hy with
    | head =>
      have := sumOf_le (g := fun _ => H) hl
      rw [sumOf_const] at this
      omega
    | tail _ hy =>
      have := sumOf_le_one hl ⟨y, hy, hya⟩
      omega

end Sums

/-- All lists of `T` pushes. -/
def lists (Ms : List M) : Nat → List (List M)
  | 0 => [[]]
  | T + 1 => Ms.bind fun m => (lists Ms T).map (m :: ·)

theorem lists_succ (Ms : List M) (T : Nat) :
    lists Ms (T + 1) = Ms.bind fun m => (lists Ms T).map (m :: ·) := rfl

theorem lists_length (Ms : List M) : ∀ T, (lists Ms T).length = Ms.length ^ T := by
  have key : ∀ T, sumOf (fun _ => 1) (lists Ms T) = Ms.length ^ T := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      unfold lists
      rw [sumOf_bind]
      simp only [sumOf_map, ih]
      rw [sumOf_const, Nat.pow_succ, Nat.mul_comm]
  intro T
  rw [← key T, sumOf_const, Nat.mul_one]

open Classical in
/-- The number of pushes of the list until the goal is reached. If the list never reaches the goal,
all its pushes count. -/
noncomputable def tries (B : Hidden S M O) (goal : S → Prop) : List M → S → Nat
  | [], _ => 0
  | m :: w, s => if goal s then 0 else tries B goal w (B.step m s) + 1

open Classical in
/-- 1 if the list never reaches the goal from `s`, and 0 if it does. -/
noncomputable def miss (B : Hidden S M O) (goal : S → Prop) : List M → S → Nat
  | [], s => if goal s then 0 else 1
  | m :: w, s => if goal s then 0 else miss B goal w (B.step m s)

/-- The number of pushes until the goal, added up over all lists of `T` pushes. -/
noncomputable def allTries (B : Hidden S M O) (goal : S → Prop) (Ms : List M) (T : Nat) (s : S) : Nat :=
  sumOf (fun w => tries B goal w s) (lists Ms T)

/-- The number of lists of `T` pushes that never reach the goal. -/
noncomputable def allMisses (B : Hidden S M O) (goal : S → Prop) (Ms : List M) (T : Nat) (s : S) :
    Nat :=
  sumOf (fun w => miss B goal w s) (lists Ms T)

/-- Some list of at most `j` pushes leads to the goal. -/
def Near (B : Hidden S M O) (goal : S → Prop) (Ms : List M) : Nat → S → Prop
  | 0, s => goal s
  | j + 1, s => goal s ∨ ∃ m ∈ Ms, Near B goal Ms j (B.step m s)

section Fiddle

variable {B : Hidden S M O} {goal : S → Prop} {Ms : List M}

theorem allTries_goal {s : S} (h : goal s) (T : Nat) : allTries B goal Ms T s = 0 := by
  have : ∀ w, tries B goal w s = 0 := by
    intro w; cases w <;> simp [tries, h]
  unfold allTries
  simp only [this]
  rw [sumOf_const, Nat.mul_zero]

theorem allTries_step {s : S} (h : ¬ goal s) (T : Nat) : allTries B goal Ms (T + 1) s =
    sumOf (fun m => allTries B goal Ms T (B.step m s)) Ms + Ms.length ^ (T + 1) := by
  have e : allTries B goal Ms (T + 1) s =
      sumOf (fun m => allTries B goal Ms T (B.step m s) + Ms.length ^ T) Ms := by
    unfold allTries
    rw [lists_succ, sumOf_bind]
    congr 1
    funext m
    rw [sumOf_map]
    simp only [tries, h, if_false]
    rw [sumOf_add, sumOf_const, lists_length, Nat.mul_one]
  rw [e, sumOf_add, sumOf_const, Nat.pow_succ, Nat.mul_comm]

/-- More time never lowers the average. -/
theorem allTries_mono : ∀ (T : Nat) (s : S),
    Ms.length * allTries B goal Ms T s ≤ allTries B goal Ms (T + 1) s
  | 0, s => by simp [allTries, lists, sumOf, tries]
  | T + 1, s => by
    by_cases h : goal s
    · rw [allTries_goal h, Nat.mul_zero]; exact Nat.zero_le _
    · rw [allTries_step h (T + 1), allTries_step h T, Nat.mul_add, ← sumOf_mul, Nat.pow_succ _ (T + 1),
        Nat.mul_comm _ Ms.length]
      exact Nat.add_le_add_right (sumOf_le fun m _ => allTries_mono T _) _

/-- `d ^ D + d ^ (D - 1) + ...`, with `j` terms. -/
def steps (d D : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => steps d D j + d ^ (D - j)

theorem steps_shift (d D : Nat) : ∀ {j}, j + 1 ≤ D →
    d * steps d D (j + 1) = steps d D j + d ^ (D + 1)
  | 0, _ => by simp [steps, Nat.pow_succ, Nat.mul_comm]
  | j + 1, h => by
    have ih := steps_shift d D (j := j) (by omega)
    have e : d * d ^ (D - (j + 1)) = d ^ (D - j) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    show d * (steps d D (j + 1) + d ^ (D - (j + 1))) = steps d D j + d ^ (D - j) + d ^ (D + 1)
    rw [Nat.mul_add, ih, e]; omega

theorem steps_mono (d D : Nat) : ∀ {i j}, i ≤ j → steps d D i ≤ steps d D j
  | i, 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | i, j + 1, h => by
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (steps_mono d D (j := j) (by omega)) (Nat.le_add_right _ _)

/-- The numbers of `steps` solve the equation of a staircase where a wrong push leads to the
bottom. -/
theorem steps_staircase (d D : Nat) {j : Nat} (h : j + 1 ≤ D) :
    steps d D j + d * steps d D D + d = d * steps d D (j + 1) + steps d D D := by
  have a := steps_shift d D h
  have b := steps_shift d D (j := D - 1) (by omega)
  have e : D - 1 + 1 = D := by omega
  rw [e] at b
  have c : steps d D D = steps d D (D - 1) + d := by
    have : steps d D (D - 1 + 1) = steps d D (D - 1) + d ^ (D - (D - 1)) := rfl
    rw [e] at this
    rw [this]; congr 1
    have : D - (D - 1) = 1 := by omega
    rw [this, Nat.pow_one]
  omega

/-- **Fiddling opens every box without traps.** From every state some list of at most `D` pushes
leads to the goal. Then a player who pushes at random needs on average at most
`d + d ^ 2 + ... + d ^ D` pushes, where `d` is the number of pushes. From a state that is `j` pushes
away it is at most the sum of the `j` largest of these numbers. The average is taken over all lists
of `T` pushes, and the bound does not depend on `T`. -/
theorem fiddling {D : Nat} (near : ∀ s, Near B goal Ms D s) : ∀ (T j : Nat) (s : S), j ≤ D →
    Near B goal Ms j s →
    allTries B goal Ms T s ≤ steps Ms.length D j * (lists Ms T).length := by
  intro T
  rw [lists_length]
  induction T with
  | zero => intro j s _ _; simp [allTries, lists, sumOf, tries]
  | succ T ih =>
    intro j s hj n
    by_cases h : goal s
    · rw [allTries_goal h]; exact Nat.zero_le _
    · cases j with
      | zero => exact absurd n h
      | succ j =>
        cases n with
        | inl g => exact absurd g h
        | inr n =>
          obtain ⟨m, hm, n⟩ := n
          rw [allTries_step h]
          have all : ∀ m ∈ Ms, allTries B goal Ms T (B.step m s) ≤
              steps Ms.length D D * Ms.length ^ T := fun m _ =>
            ih D _ (Nat.le_refl _) (near _)
          have one := sumOf_le_one all ⟨m, hm, ih j _ (by omega) n⟩
          have st := congrArg (· * Ms.length ^ T) (steps_staircase Ms.length D hj)
          simp only [Nat.add_mul] at st
          have p : Ms.length ^ (T + 1) = Ms.length * Ms.length ^ T := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have q : steps Ms.length D (j + 1) * Ms.length ^ (T + 1) =
              Ms.length * steps Ms.length D (j + 1) * Ms.length ^ T := by
            rw [p, ← Nat.mul_assoc, Nat.mul_comm (steps _ _ _)]
          rw [q, p]
          rw [← Nat.mul_assoc] at one
          omega

theorem allMisses_goal {s : S} (h : goal s) (T : Nat) : allMisses B goal Ms T s = 0 := by
  have : ∀ w, miss B goal w s = 0 := by intro w; cases w <;> simp [miss, h]
  unfold allMisses
  simp only [this]
  rw [sumOf_const, Nat.mul_zero]

theorem allMisses_step {s : S} (h : ¬ goal s) (T : Nat) : allMisses B goal Ms (T + 1) s =
    sumOf (fun m => allMisses B goal Ms T (B.step m s)) Ms := by
  unfold allMisses
  rw [lists_succ, sumOf_bind]
  congr 1
  funext m
  rw [sumOf_map]
  simp only [miss, h, if_false]

/-- **The chance to fail shrinks by a fixed factor in every round.** Among the `d ^ (D k)` lists of
`D k` pushes at most `(d ^ D - 1) ^ k` never reach the goal. -/
theorem failures {D : Nat} (near : ∀ s, Near B goal Ms D s) : ∀ (k : Nat) (s : S),
    allMisses B goal Ms (D * k) s ≤ (Ms.length ^ D - 1) ^ k
  | 0, s => by
    by_cases h : goal s
    · rw [Nat.mul_zero, allMisses_goal h]; exact Nat.zero_le _
    · simp [allMisses, lists, sumOf, miss, h]
  | k + 1, s => by
    have rest := failures near k
    have all : ∀ j (s : S), allMisses B goal Ms (D * k + j) s ≤
        Ms.length ^ j * (Ms.length ^ D - 1) ^ k := by
      intro j
      induction j with
      | zero => intro s; simpa using rest s
      | succ j ih =>
        intro s
        by_cases h : goal s
        · rw [allMisses_goal h]; exact Nat.zero_le _
        · rw [← Nat.add_assoc, allMisses_step h]
          have := sumOf_le (l := Ms) (f := fun m => allMisses B goal Ms (D * k + j) (B.step m s))
            (g := fun _ => Ms.length ^ j * (Ms.length ^ D - 1) ^ k) fun m _ => ih _
          rw [sumOf_const, ← Nat.mul_assoc, Nat.mul_comm Ms.length, ← Nat.pow_succ] at this
          exact this
    have key : ∀ j (s : S), Near B goal Ms j s → allMisses B goal Ms (D * k + j) s +
        (Ms.length ^ D - 1) ^ k ≤ Ms.length ^ j * (Ms.length ^ D - 1) ^ k ∨ 
        allMisses B goal Ms (D * k + j) s = 0 := by
      intro j
      induction j with
      | zero => intro s n; exact .inr (allMisses_goal n _)
      | succ j ih =>
        intro s n
        by_cases h : goal s
        · exact .inr (allMisses_goal h _)
        · cases n with
          | inl g => exact absurd g h
          | inr n =>
            obtain ⟨m, hm, n⟩ := n
            left
            rw [← Nat.add_assoc, allMisses_step h]
            have one := sumOf_le_one (l := Ms)
              (f := fun m => allMisses B goal Ms (D * k + j) (B.step m s))
              (fun m _ => all j _) ⟨m, hm, Nat.le_refl _⟩
            dsimp only at one
            have p : Ms.length ^ (j + 1) * (Ms.length ^ D - 1) ^ k =
                Ms.length * (Ms.length ^ j * (Ms.length ^ D - 1) ^ k) := by
              rw [Nat.pow_succ, Nat.mul_comm (_ ^ j), Nat.mul_assoc]
            rw [p]
            have pos : (Ms.length ^ D - 1) ^ k ≤ Ms.length ^ j * (Ms.length ^ D - 1) ^ k := by
              have : 0 < Ms.length := List.length_pos_of_mem hm
              have := Nat.pos_pow_of_pos j this
              exact Nat.le_mul_of_pos_left _ this
            cases ih _ n with
            | inl i => omega
            | inr i => omega
    rw [Nat.mul_succ, Nat.pow_succ, Nat.mul_comm (_ ^ k), Nat.mul_sub_right_distrib, Nat.one_mul]
    cases key D s (near s) with
    | inl h => omega
    | inr h => omega

/-! ### Pushes that come in pairs -/

/-- `1 + 2 + ... + n`. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem two_tri : ∀ n, 2 * tri n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    show 2 * (tri n + (n + 1)) = _
    have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.mul_add, Nat.add_mul n 1]
      have : (n + 1) * 1 = n + 1 := Nat.mul_one _
      have h : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := Nat.succ_mul n (n + 1)
      omega
    rw [Nat.mul_add, two_tri n, e]

theorem tri_mono : ∀ {i j : Nat}, i ≤ j → tri i ≤ tri j
  | i, 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | i, j + 1, h => by
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (tri_mono (j := j) (by omega)) (Nat.le_add_right _ _)

theorem countP_same {X : Type} {p q : X → Bool} (imp : ∀ x, p x = true → q x = true) :
    ∀ {l : List X}, l.countP q ≤ l.countP p → ∀ x ∈ l, q x = true → p x = true
  | [], _, _, h, _ => by cases h
  | y :: l, h, x, hx, hq => by
    have mono : l.countP p ≤ l.countP q := List.countP_mono_left fun x _ => imp x
    rw [List.countP_cons, List.countP_cons] at h
    have py : q y = true → p y = true := by
      intro qy
      cases py : p y with
      | true => rfl
      | false => simp [qy, py] at h; omega
    cases hx with
    | head => exact py hq
    | tail _ hx =>
      refine countP_same imp ?_ x hx hq
      cases hqy : q y with
      | true => simp [hqy, py hqy] at h; exact h
      | false =>
        have : p y = false := by
          cases e : p y with
          | true => have := imp y e; simp [hqy] at this
          | false => rfl
        simp [hqy, this] at h; exact h

theorem sumOf_split {X : Type} (f : X → Nat) (p : X → Bool) :
    ∀ l : List X, sumOf f l = sumOf f (l.filter p) + sumOf f (l.filter fun x => !p x)
  | [] => rfl
  | x :: l => by
    have ih := sumOf_split f p l
    cases h : p x <;> simp [List.filter, h, sumOf, ih] <;> omega

open Classical in
theorem sumOf_erase {X : Type} (f : X → Nat) {a : X} : ∀ {l : List X}, a ∈ l →
    sumOf f l = f a + sumOf f (l.erase a)
  | x :: l, h => by
    by_cases e : x = a
    · subst e; simp [sumOf]
    · have h : a ∈ l := by
        cases h with
        | head => exact absurd rfl e
        | tail _ h => exact h
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [sumOf, sumOf_erase f h]; omega

open Classical in
theorem sumOf_subset {X : Type} (f : X → Nat) : ∀ {k l : List X}, k.Nodup → (∀ x ∈ k, x ∈ l) →
    sumOf f k ≤ sumOf f l
  | [], _, _, _ => Nat.zero_le _
  | x :: k, l, nd, sub => by
    rw [List.nodup_cons] at nd
    rw [sumOf_erase f (sub x (.head _))]
    refine Nat.add_le_add_left (sumOf_subset f nd.2 fun y hy => ?_) _
    exact (List.mem_erase_of_ne fun e => nd.1 (by rw [← e]; exact hy)).2 (sub y (.tail _ hy))

/-- The heart of the bound. `h` is a height on the states, 0 at the goal. At every other state the
pushes lead down by at most `c` in total. Every push has its own reversal. If the heights of the
states outside the goal were far apart somewhere, then too much would flow down through the gap. -/
theorem heights {back : M → M} (inj : ∀ m k, back m = back k → m = k)
    (undo : ∀ m s t, B.go m s = some t → B.go (back m) t = some s)
    (nd : Ms.Nodup) (full : ∀ m, m ∈ Ms) (near : ∀ s, ∃ j, Near B goal Ms j s)
    {inside : List S} (ind : inside.Nodup) (covers : ∀ s, ¬ goal s → s ∈ inside)
    {h : S → Nat} {c : Nat} (zero : ∀ s, goal s → h s = 0)
    (flow : ∀ s, ¬ goal s → Ms.length * h s ≤ c + sumOf (fun m => h (B.step m s)) Ms) :
    ∀ k r, r + k = inside.length →
      inside.countP (fun s => decide (c * tri inside.length < h s + c * tri r)) ≤ r
  | 0, r, hr => by
    have : r = inside.length := hr
    rw [this]; exact List.countP_le_length _
  | k + 1, r, hr => by
    have ih := heights inj undo nd full near ind covers zero flow k (r + 1) (by omega)
    apply Classical.byContradiction
    intro no
    have le1 : c * tri (r + 1) ≤ c * tri inside.length := Nat.mul_le_mul_left _ (tri_mono (by omega))
    have ex : c * tri (r + 1) = c * tri r + c * (r + 1) := Nat.mul_add _ _ _
    generalize hN : c * tri inside.length = N at *
    generalize hR : c * tri r = R at *
    rw [ex] at ih le1
    -- No height lies in the gap.
    have gap : ∀ s, N < h s + (R + c * (r + 1)) → N < h s + R := by
      intro s hs
      have g : ¬ goal s := fun g => by rw [zero s g] at hs; omega
      have := countP_same (p := fun s => decide (N < h s + R))
        (q := fun s => decide (N < h s + (R + c * (r + 1))))
        (fun x hx => by simp at hx ⊢; omega) (l := inside) (by omega) s (covers s g) (by simpa using hs)
      simpa using this
    let high : S → Bool := fun s => decide (N < h s + R)
    have hhigh : ∀ s, high s = true ↔ N < h s + R := fun s => by simp [high]
    let U := inside.filter high
    have Umem : ∀ s, s ∈ U ↔ high s = true := by
      intro s
      constructor
      · intro hs; exact (List.mem_filter.1 hs).2
      · intro hs
        refine List.mem_filter.2 ⟨covers s fun g => ?_, hs⟩
        have := (hhigh s).1 hs
        rw [zero s g] at this; omega
    have Ulen : U.length = r + 1 := by
      have a : inside.countP high = U.length := List.countP_eq_length_filter _ _
      have b : inside.countP high ≤ inside.countP
          (fun s => decide (N < h s + (R + c * (r + 1)))) :=
        List.countP_mono_left fun x _ hx => by simp [high] at hx ⊢; omega
      have no' : ¬ inside.countP high ≤ r := no
      omega
    -- All pairs of a high state and a push.
    let P := U.bind fun s => Ms.map fun m => (s, m)
    have Pmem : ∀ s m, (s, m) ∈ P ↔ high s = true := by
      intro s m
      rw [← Umem s]
      simp [P, full m]
    have Pnd : P.Nodup := by
      refine List.pairwise_bind.2 ⟨fun s _ => List.pairwise_map.2
        (List.Pairwise.imp (fun hne e => hne (Prod.mk.inj e).2) nd), ?_⟩
      · refine List.Pairwise.imp ?_ (ind.sublist (List.filter_sublist _))
        intro a b hne x hx y hy e
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
        exact hne (Prod.mk.inj e).1
    let f : S × M → Nat := fun p => h p.1
    let g : S × M → Nat := fun p => h (B.step p.2 p.1)
    let stays : S × M → Bool := fun p => high (B.step p.2 p.1)
    have total : sumOf f P ≤ (r + 1) * c + sumOf g P := by
      have a : sumOf f P = sumOf (fun s => Ms.length * h s) U := by
        show sumOf f (U.bind _) = _
        rw [sumOf_bind]; congr 1; funext s; rw [sumOf_map]; exact sumOf_const (h s) Ms
      have b : sumOf g P = sumOf (fun s => sumOf (fun m => h (B.step m s)) Ms) U := by
        show sumOf g (U.bind _) = _
        rw [sumOf_bind]; congr 1; funext s; rw [sumOf_map]
      rw [a, b, ← Ulen, ← sumOf_const c U, ← sumOf_add]
      refine sumOf_le fun s hs => flow s fun gs => ?_
      have := (hhigh s).1 ((Umem s).1 hs)
      rw [zero s gs] at this; omega
    -- Pushes between high states cancel.
    let turn : S × M → S × M := fun p =>
      (B.step p.2 p.1, if (B.go p.2 p.1).isSome then back p.2 else p.2)
    have turn_step : ∀ p, B.step (turn p).2 (turn p).1 = p.1 := by
      intro ⟨s, m⟩
      cases e : B.go m s with
      | none => simp [turn, Hidden.step, e]
      | some t => simp [turn, Hidden.step, e, undo m s t e]
    have turn_inj : ∀ p q, turn p = turn q → p = q := by
      intro ⟨s, m⟩ ⟨t, k⟩ e
      have st : s = t := by
        have a := turn_step (s, m)
        have b := turn_step (t, k)
        rw [e] at a; exact a.symm.trans b
      subst st
      have e2 := (Prod.mk.inj e).2
      have e1 := (Prod.mk.inj e).1
      have mk : m = k := by
        cases hm : B.go m s with
        | none => cases hk : B.go k s with
          | none => simpa [hm, hk] using e2
          | some t =>
            simp [Hidden.step, hm, hk] at e1 e2
            have := undo k s t hk
            rw [← e2, ← e1, hm] at this; cases this
        | some t => cases hk : B.go k s with
          | none =>
            simp [Hidden.step, hm, hk] at e1 e2
            have := undo m s t hm
            rw [e2, e1, hk] at this; cases this
          | some u => exact inj _ _ (by simpa [hm, hk] using e2)
      rw [mk]
    have inner : sumOf g (P.filter stays) ≤ sumOf f (P.filter stays) := by
      have : sumOf g (P.filter stays) = sumOf f ((P.filter stays).map turn) := by rw [sumOf_map]
      rw [this]
      refine sumOf_subset f (List.pairwise_map.2
        (List.Pairwise.imp (fun hne e => hne (turn_inj _ _ e)) (Pnd.filter _))) ?_
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨p1, p2⟩ := List.mem_filter.1 hp
      refine List.mem_filter.2 ⟨(Pmem _ _).2 p2, ?_⟩
      show high (B.step (turn p).2 (turn p).1) = true
      rw [turn_step]; exact (Pmem p.1 p.2).1 p1
    -- Some push leads down through the gap.
    have cross : ∀ j s, high s = true → Near B goal Ms j s →
        ∃ p ∈ P, stays p = false := by
      intro j
      induction j with
      | zero => intro s hs g; have := (hhigh s).1 hs; rw [zero s g] at this; omega
      | succ j ihj =>
        intro s hs n
        cases n with
        | inl g => have := (hhigh s).1 hs; rw [zero s g] at this; omega
        | inr n =>
          obtain ⟨m, _, n⟩ := n
          cases e : high (B.step m s) with
          | true => exact ihj _ e n
          | false => exact ⟨(s, m), (Pmem s m).2 hs, e⟩
    have ⟨u, hu⟩ : ∃ u, u ∈ U := by
      cases e : U with
      | nil => rw [e] at Ulen; simp at Ulen
      | cons u _ => exact ⟨u, .head _⟩
    obtain ⟨j, hj⟩ := near u
    obtain ⟨p, hp, sp⟩ := cross j u ((Umem u).1 hu) hj
    have hp : p ∈ P.filter fun x => !stays x := List.mem_filter.2 ⟨hp, by simp [sp]⟩
    have outer : sumOf g (P.filter fun x => !stays x) + (c * (r + 1) + 1) ≤
        sumOf f (P.filter fun x => !stays x) := by
      have each : ∀ q ∈ P.filter (fun x => !stays x), g q + (c * (r + 1) + 1) ≤ f q := by
        intro q hq
        obtain ⟨q1, q2⟩ := List.mem_filter.1 hq
        have a := (hhigh q.1).1 ((Pmem q.1 q.2).1 q1)
        have b : ¬ N < h (B.step q.2 q.1) + R := by
          intro b
          have := (hhigh _).2 b
          have q2 : (!high (B.step q.2 q.1)) = true := q2
          simp [this] at q2
        have c' : ¬ N < h (B.step q.2 q.1) + (R + c * (r + 1)) := fun e => b (gap _ e)
        show h (B.step q.2 q.1) + _ ≤ h q.1
        omega
      generalize P.filter (fun x => !stays x) = Q at hp each
      have a := sumOf_le each
      rw [sumOf_add, sumOf_const] at a
      have : 1 ≤ Q.length := List.length_pos_of_mem hp
      have := Nat.mul_le_mul_right (c * (r + 1) + 1) this
      omega
    have sf := sumOf_split f stays P
    have sg := sumOf_split g stays P
    have cm : (r + 1) * c = c * (r + 1) := Nat.mul_comm _ _
    omega

/-- **Fiddling opens a reversible box quickly.** Every push has its own reversal, and the goal can
be reached from every state. Let `n` be the number of states outside the goal and `d` the number of
pushes. Then a player who pushes at random needs on average at most `d n (n + 1) / 2` pushes, the
blocked ones included. The average is taken over all lists of `T` pushes, and the bound does not
depend on `T`. -/
theorem paired_fiddling {back : M → M} (inj : ∀ m k, back m = back k → m = k)
    (undo : ∀ m s t, B.go m s = some t → B.go (back m) t = some s)
    (nd : Ms.Nodup) (full : ∀ m, m ∈ Ms) (near : ∀ s, ∃ j, Near B goal Ms j s)
    {inside : List S} (ind : inside.Nodup) (covers : ∀ s, ¬ goal s → s ∈ inside) (T : Nat) (s : S) :
    2 * allTries B goal Ms T s ≤
      Ms.length * (inside.length * (inside.length + 1)) * (lists Ms T).length := by
  have H := heights inj undo nd full near ind covers (h := allTries B goal Ms T)
    (c := Ms.length ^ (T + 1)) (fun s g => allTries_goal g T)
    (fun s g => by
      have a := allTries_mono (B := B) (goal := goal) (Ms := Ms) T s
      rw [allTries_step g] at a
      omega) inside.length 0 (by omega)
  have top : allTries B goal Ms T s ≤ Ms.length ^ (T + 1) * tri inside.length := by
    by_cases g : goal s
    · rw [allTries_goal g]; exact Nat.zero_le _
    · have z := (List.countP_eq_zero _).1 (Nat.le_zero.1 H) s (covers s g)
      simp [tri] at z
      omega
  calc 2 * allTries B goal Ms T s ≤ 2 * (Ms.length ^ (T + 1) * tri inside.length) :=
        Nat.mul_le_mul_left _ top
    _ = Ms.length * (2 * tri inside.length) * Ms.length ^ T := by
        rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = _ := by rw [two_tri, lists_length]

end Fiddle

end HiddenPlay

#print axioms HiddenPlay.sure_iff
#print axioms HiddenPlay.careful_play
#print axioms HiddenPlay.held_for_ever
#print axioms HiddenPlay.loose_iff
#print axioms HiddenPlay.two_exits
#print axioms HiddenPlay.feeling_needed
#print axioms HiddenPlay.calm_spell
#print axioms HiddenPlay.settling
#print axioms HiddenPlay.fiddling
#print axioms HiddenPlay.failures
#print axioms HiddenPlay.paired_fiddling
