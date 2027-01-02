-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `HiddenDefs.lean`, `PlatesOnRods.lean` and `OneLatch.lean`, in this order.

One closed box can hide every set of rules, and it tells the player nothing more than the puzzle does.

* `transfer`, `same_wins`, `cant_tell`. A machine with hidden parts plays a hidden puzzle. If nothing
  jams, every plan has the same answers, the same end and the same number of requests in both.
  `jams_spoil` says that without this assumption no plan can promise anything.
* `hidden_box`. Cover the switches of the box of `OneLatch.lean`. For N positions it has
  3 N^2 + 4 N - 8 solid parts, and it is the puzzle with hidden rules for all settings at once.
* `dial_box`. The same when the position is hidden as well: a covered dial shows only a look.
* `right_tells`, `left_tells`, `latch_silent`. What leaks when inner plates can be touched. A plate of
  either row feels a switch without making a move. Latch and button tell nothing.
* `no_leak`, `enacts`. Rules for the same plates that leak nothing although all plates but the switches may
  be touched. This is logic only. No solid box is proved for them here.
* `told_soon`, `told_sooner`, `long_alike`. Two settings with N visible positions show their difference
  within N asks or never, and this is sharp for settings of which one can't be solved (N - 1 asks).

What is not covered: turning, force, parts that jam, and a solid box for the rules of `no_leak`.
-/
namespace HiddenBox

open HiddenPlay

variable {S M O X A P N K T : Type}

/-! ### A machine with hidden parts -/

/-- A machine seen from outside. `ok` says which arrangements are allowed. `does m x y` says that
some motion of the parts grants the request `m` and ends in `y`. `idle x y` says that the hidden
parts may shift from `x` to `y` while nothing is granted. -/
structure Machine (X M : Type) where
  ok : X → Prop
  does : M → X → X → Prop
  idle : X → X → Prop

/-- The machine is the hidden puzzle `B`. Every state of `B` is shown by some arrangement. A request
can be granted by a motion exactly when the push works in `B`, and both lead to the same state. -/
structure Copies (K : Machine X M) (B : Hidden S M O) (φ : X → S) : Prop where
  shows : ∀ s, ∃ x, K.ok x ∧ φ x = s
  grants : ∀ m x y, K.ok x → K.does m x y → K.ok y ∧ B.go m (φ x) = some (φ y)
  able : ∀ m x t, K.ok x → B.go m (φ x) = some t → ∃ y, K.does m x y
  idles : ∀ x y, K.ok x → K.idle x y → K.ok y ∧ φ y = φ x
  rests : ∀ x, K.ok x → K.idle x x

/-- What the player is told after a request. `say` turns "granted or not" and the new look into the
answer. With `Prod.mk` the player feels a refusal, with `fun _ o => o` a refusal is silent. -/
def reply (B : Hidden S M O) (say : Bool → O → A) (m : M) (s : S) : A :=
  say (B.go m s).isSome (B.see (B.step m s))

theorem reply_feel (B : Hidden S M O) : reply B Prod.mk = B.feel := rfl

theorem reply_hush (B : Hidden S M O) : reply B (fun _ o => o) = B.hush := rfl

/-- `Ends K see say jam plan x n z`: the plan may end in the arrangement `z` after `n` requests. The
hidden parts choose the motion. A request may be refused when no motion grants it. If `jam` is true,
it may also be refused when a motion would grant it, because a hidden part lies in the way. -/
inductive Ends (K : Machine X M) (see : X → O) (say : Bool → O → A) (jam : Prop) :
    Plan M A → X → Nat → X → Prop
  | stop {x} : Ends K see say jam .stop x 0 x
  | granted {m next x y n z} : K.does m x y → Ends K see say jam (next (say true (see y))) y n z →
      Ends K see say jam (.push m next) x (n + 1) z
  | refused {m next x y n z} : (jam ∨ ∀ y, ¬ K.does m x y) → K.idle x y →
      Ends K see say jam (next (say false (see y))) y n z →
      Ends K see say jam (.push m next) x (n + 1) z

section transfer

variable {K : Machine X M} {B : Hidden S M O} {φ : X → S} {say : Bool → O → A} {x z : X} {n : Nat}

/-- **Nothing but the puzzle comes out.** If nothing jams, then a plan ends in the machine at the
state where it ends in the puzzle, after the same number of requests, whatever the hidden parts
do. -/
theorem transfer (c : Copies K B φ) {plan : Plan M A}
    (e : Ends K (fun x => B.see (φ x)) say False plan x n z) (hx : K.ok x) :
    K.ok z ∧ φ z = plan.last B (reply B say) (φ x) ∧ n = plan.cost B (reply B say) (φ x) := by
  induction e with
  | stop => exact ⟨hx, rfl, rfl⟩
  | @granted m next x y n z d _ ih =>
    obtain ⟨hy, g⟩ := c.grants _ _ _ hx d
    have st : B.step m (φ x) = φ y := by simp [Hidden.step, g]
    have an : reply B say m (φ x) = say true (B.see (φ y)) := by simp [reply, st, g]
    obtain ⟨a, b, e⟩ := ih hy
    refine ⟨a, ?_, ?_⟩
    · simp only [Plan.last]; rw [an, st]; exact b
    · simp only [Plan.cost]; rw [an, st, ← e]
  | @refused m next x y n z no i _ ih =>
    have g : B.go m (φ x) = none := by
      cases h : B.go m (φ x) with
      | none => rfl
      | some t =>
        obtain ⟨y, d⟩ := c.able _ _ _ hx h
        exact absurd d (no.resolve_left id y)
    obtain ⟨hy, eq⟩ := c.idles _ _ hx i
    have st : B.step m (φ x) = φ y := by simp [Hidden.step, g, eq]
    have an : reply B say m (φ x) = say false (B.see (φ y)) := by simp [reply, st, g]
    obtain ⟨a, b, e⟩ := ih hy
    refine ⟨a, ?_, ?_⟩
    · simp only [Plan.last]; rw [an, st]; exact b
    · simp only [Plan.cost]; rw [an, st, ← e]

/-- If nothing jams, every plan can be carried out to its end. -/
theorem carried_out (c : Copies K B φ) (say : Bool → O → A) : ∀ (plan : Plan M A) (x : X), K.ok x →
    ∃ n z, Ends K (fun x => B.see (φ x)) say False plan x n z
  | .stop, x, _ => ⟨0, x, .stop⟩
  | .push m next, x, hx => by
    by_cases h : ∃ y, K.does m x y
    · obtain ⟨y, d⟩ := h
      obtain ⟨n, z, e⟩ := carried_out c say (next (say true (B.see (φ y)))) y (c.grants _ _ _ hx d).1
      exact ⟨_, z, .granted d e⟩
    · obtain ⟨n, z, e⟩ := carried_out c say (next (say false (B.see (φ x)))) x hx
      exact ⟨_, z, .refused (.inr fun y d => h ⟨y, d⟩) (c.rests x hx) e⟩

/-- More can happen when parts may jam. -/
theorem Ends.jams {see : X → O} {plan : Plan M A} (e : Ends K see say False plan x n z) :
    Ends K see say True plan x n z := by
  induction e with
  | stop => exact .stop
  | granted d _ ih => exact .granted d ih
  | refused _ i _ ih => exact .refused (.inl trivial) i ih

/-- The plan `f` leads the machine to the goal from every start, whatever the hidden parts do. -/
def Sure (K : Machine X M) (B : Hidden S M O) (φ : X → S) (say : Bool → O → A) (jam : Prop)
    (start goal : S → Prop) (f : O → Plan M A) : Prop :=
  ∀ x, K.ok x → start (φ x) → ∀ n z,
    Ends K (fun x => B.see (φ x)) say jam (f (B.see (φ x))) x n z → goal (φ z)

/-- **The same plans win.** -/
theorem same_wins (c : Copies K B φ) (say : Bool → O → A) (start goal : S → Prop)
    (f : O → Plan M A) : Sure K B φ say False start goal f ↔ Wins B (reply B say) start goal f := by
  constructor
  · intro h s hs
    obtain ⟨x, hx, rfl⟩ := c.shows s
    obtain ⟨n, z, e⟩ := carried_out c say (f (B.see (φ x))) x hx
    rw [← (transfer c e hx).2.1]
    exact h x hx hs n z e
  · intro h x hx hs n z e
    rw [(transfer c e hx).2.1]
    exact h _ hs

/-- **Where "nothing jams" is used.** A plan that wins although parts may jam wins in the puzzle as
well. So the assumption serves only the other direction. -/
theorem wins_of_jams (c : Copies K B φ) {start goal : S → Prop} {f : O → Plan M A}
    (h : Sure K B φ say True start goal f) : Wins B (reply B say) start goal f :=
  (same_wins c say start goal f).1 fun x hx hs n z e => h x hx hs n z e.jams

/-- If parts may jam, nothing has to move at all. -/
theorem stuck (c : Copies K B φ) (say : Bool → O → A) (hx : K.ok x) : ∀ plan : Plan M A,
    ∃ n, Ends K (fun x => B.see (φ x)) say True plan x n x
  | .stop => ⟨0, .stop⟩
  | .push _ next =>
    let ⟨n, e⟩ := stuck c say hx (next (say false (B.see (φ x))))
    ⟨n + 1, .refused (.inl trivial) (c.rests x hx) e⟩

/-- **Without "nothing jams" no plan can promise anything.** Only what is solved already is sure. -/
theorem jams_spoil (c : Copies K B φ) (say : Bool → O → A) (start goal : S → Prop) :
    (∃ f, Sure K B φ say True start goal f) ↔ ∀ s, start s → goal s := by
  constructor
  · intro ⟨f, h⟩ s hs
    obtain ⟨x, hx, rfl⟩ := c.shows s
    obtain ⟨n, e⟩ := stuck c say hx (f (B.see (φ x)))
    exact h x hx hs n x e
  · intro h
    refine ⟨fun _ => .stop, fun x _ hs n z e => ?_⟩
    cases e
    exact h _ hs

end transfer

/-! ### One puzzle acted out in another -/

/-- The player of `B` can be replaced by a player of `A` who keeps notes. The state of `B` is put
together from the notes, which the player knows, and the state of `A`. Each push of `B` has a result
that the notes tell, or it is one push of `A`. -/
structure Notes (B : Hidden X M O) (A : Hidden S N P) (K : Type) where
  state : K → S → X
  ok : K → S → Prop
  looks : K → O
  ask : M → K → Option N
  quiet : M → K → Option K
  after : M → K → P → K
  sees : ∀ k s, ok k s → B.see (state k s) = looks k
  plain : ∀ m k s, ok k s → ask m k = none →
    B.go m (state k s) = (quiet m k).map (fun k => state k s) ∧ ∀ k', quiet m k = some k' → ok k' s
  asked : ∀ m k s n, ok k s → ask m k = some n →
    (A.go n s = none → B.go m (state k s) = none) ∧
    ∀ t, A.go n s = some t → B.go m (state k s) = some (state (after m k (A.see t)) t) ∧
      ok (after m k (A.see t)) t

/-- The plan for `A` that acts out a plan for `B`. -/
def Notes.act {B : Hidden X M O} {A : Hidden S N P} (T : Notes B A K) :
    Plan M (Bool × O) → K → Plan N (Bool × P)
  | .stop, _ => .stop
  | .push m next, k =>
    match T.ask m k with
    | none =>
      match T.quiet m k with
      | none => T.act (next (false, T.looks k)) k
      | some k' => T.act (next (true, T.looks k')) k'
    | some n => .push n fun a =>
      if a.1 then T.act (next (true, T.looks (T.after m k a.2))) (T.after m k a.2)
      else T.act (next (false, T.looks k)) k

/-- **Nothing leaks.** Whatever a player reaches in `B`, the player of `A` reaches with the acted
plan and with no more pushes. -/
theorem Notes.acts {B : Hidden X M O} {A : Hidden S N P} (T : Notes B A K) :
    ∀ (plan : Plan M (Bool × O)) (k : K) (s : S), T.ok k s →
      ∃ k', T.ok k' ((T.act plan k).last A A.feel s) ∧
        plan.last B B.feel (T.state k s) = T.state k' ((T.act plan k).last A A.feel s) ∧
        (T.act plan k).cost A A.feel s ≤ plan.cost B B.feel (T.state k s)
  | .stop, k, s, h => ⟨k, h, rfl, Nat.le_refl _⟩
  | .push m next, k, s, h => by
    cases ha : T.ask m k with
    | none =>
      obtain ⟨g, good⟩ := T.plain m k s h ha
      cases hq : T.quiet m k with
      | none =>
        rw [hq] at g
        have g : B.go m (T.state k s) = none := g
        have st : B.step m (T.state k s) = T.state k s := by simp [Hidden.step, g]
        have an : B.feel m (T.state k s) = (false, T.looks k) := by
          simp [Hidden.feel, g, st, T.sees k s h]
        obtain ⟨k', a, b, c⟩ := T.acts (next (false, T.looks k)) k s h
        refine ⟨k', ?_, ?_, ?_⟩
        · simp only [Notes.act, ha, hq]; exact a
        · simp only [Plan.last, Notes.act, ha, hq]; rw [an, st]; exact b
        · simp only [Plan.cost, Notes.act, ha, hq]; rw [an, st]; exact Nat.le_succ_of_le c
      | some k1 =>
        rw [hq] at g
        have g : B.go m (T.state k s) = some (T.state k1 s) := g
        have h1 := good k1 hq
        have st : B.step m (T.state k s) = T.state k1 s := by simp [Hidden.step, g]
        have an : B.feel m (T.state k s) = (true, T.looks k1) := by
          simp [Hidden.feel, g, st, T.sees k1 s h1]
        obtain ⟨k', a, b, c⟩ := T.acts (next (true, T.looks k1)) k1 s h1
        refine ⟨k', ?_, ?_, ?_⟩
        · simp only [Notes.act, ha, hq]; exact a
        · simp only [Plan.last, Notes.act, ha, hq]; rw [an, st]; exact b
        · simp only [Plan.cost, Notes.act, ha, hq]; rw [an, st]; exact Nat.le_succ_of_le c
    | some n =>
      obtain ⟨no, yes⟩ := T.asked m k s n h ha
      cases hg : A.go n s with
      | none =>
        have g := no hg
        have st : B.step m (T.state k s) = T.state k s := by simp [Hidden.step, g]
        have an : B.feel m (T.state k s) = (false, T.looks k) := by
          simp [Hidden.feel, g, st, T.sees k s h]
        have sA : A.step n s = s := by simp [Hidden.step, hg]
        have aA : A.feel n s = (false, A.see s) := by simp [Hidden.feel, hg, sA]
        obtain ⟨k', a, b, c⟩ := T.acts (next (false, T.looks k)) k s h
        refine ⟨k', ?_, ?_, ?_⟩
        · simp only [Notes.act, ha, Plan.last]; rw [aA, sA]; exact a
        · simp only [Plan.last, Notes.act, ha]; rw [an, st, aA, sA]; exact b
        · simp only [Plan.cost, Notes.act, ha]; rw [an, st, aA, sA]; exact Nat.succ_le_succ c
      | some t =>
        obtain ⟨g, h1⟩ := yes t hg
        have st : B.step m (T.state k s) = T.state (T.after m k (A.see t)) t := by
          simp [Hidden.step, g]
        have an : B.feel m (T.state k s) = (true, T.looks (T.after m k (A.see t))) := by
          simp [Hidden.feel, g, st, T.sees _ _ h1]
        have sA : A.step n s = t := by simp [Hidden.step, hg]
        have aA : A.feel n s = (true, A.see t) := by simp [Hidden.feel, hg, sA]
        obtain ⟨k', a, b, c⟩ := T.acts (next (true, T.looks (T.after m k (A.see t))))
          (T.after m k (A.see t)) t h1
        refine ⟨k', ?_, ?_, ?_⟩
        · simp only [Notes.act, ha, Plan.last]; rw [aA, sA]; exact a
        · simp only [Plan.last, Notes.act, ha]; rw [an, st, aA, sA]; exact b
        · simp only [Plan.cost, Notes.act, ha]; rw [an, st, aA, sA]; exact Nat.succ_le_succ c


/-! ### Hidden rules -/

open Classical in
/-- The puzzle with hidden rules. `T` are the settings, `P` the positions. In the setting `t` the step
from `p` to `q` is allowed when `rel t p q`. The player sees the position and may ask for any other
position. The state holds the setting, which never changes and is never shown. -/
noncomputable def asks (rel : T → P → P → Prop) : Hidden (T × P) P P where
  go q s := if s.2 ≠ q ∧ rel s.1 s.2 q then some (s.1, q) else none
  see s := s.2

section asks

variable {rel : T → P → P → Prop} {t : T} {p q : P}

open Classical in
theorem asks_some {s' : T × P} :
    (asks rel).go q (t, p) = some s' ↔ (p ≠ q ∧ rel t p q) ∧ s' = (t, q) := by
  show (if p ≠ q ∧ rel t p q then some (t, q) else none) = some s' ↔ _
  by_cases h : p ≠ q ∧ rel t p q
  · rw [if_pos h]
    exact ⟨fun e => ⟨h, (Option.some.inj e).symm⟩, fun e => by rw [e.2]⟩
  · rw [if_neg h]
    exact ⟨fun e => Option.noConfusion e, fun e => absurd e.1 h⟩

open Classical in
theorem asks_none : (asks rel).go q (t, p) = none ↔ ¬ (p ≠ q ∧ rel t p q) := by
  show (if p ≠ q ∧ rel t p q then some (t, q) else none) = none ↔ _
  by_cases h : p ≠ q ∧ rel t p q
  · rw [if_pos h]
    exact ⟨fun e => Option.noConfusion e, fun e => absurd h e⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- **From plays to hidden puzzles.** `reach k x y` says that some motion leads from `x` to `y` and
changes the reading exactly `k` times. The motion keeps the setting. If such motions match the puzzle
of each setting, then the machine is the puzzle with hidden rules. The request `q` means: change the
reading once, to `q`. Only the numbers 0 and 1 matter. -/
theorem copies_of_reach {ready : X → Prop} {tab : X → T} {place : X → P}
    {reach : Nat → X → X → Prop} (shows : ∀ t p, ∃ x, ready x ∧ tab x = t ∧ place x = p)
    (rests : ∀ x, ready x → reach 0 x x)
    (keeps : ∀ k x y, ready x → reach k x y → ready y ∧ tab y = tab x)
    (none : ∀ x y, ready x → ready y → tab y = tab x → reach 0 x y → place y = place x)
    (one : ∀ x y, ready x → ready y → tab y = tab x →
      (reach 1 x y ↔ place x ≠ place y ∧ rel (tab x) (place x) (place y))) :
    Copies ⟨ready, fun q x y => reach 1 x y ∧ place y = q, reach 0⟩ (asks rel)
      fun x => (tab x, place x) where
  shows := fun (t, p) => by
    obtain ⟨x, a, b, c⟩ := shows t p
    exact ⟨x, a, by rw [b, c]⟩
  grants q x y hx := fun ⟨r, e⟩ => by
    obtain ⟨hy, k⟩ := keeps _ _ _ hx r
    refine ⟨hy, asks_some.2 ⟨e ▸ (one x y hx hy k).1 r, by rw [k, e]⟩⟩
  able q x s' hx h := by
    obtain ⟨h, _⟩ := asks_some.1 h
    obtain ⟨y, hy, b, c⟩ := shows (tab x) q
    exact ⟨y, (one x y hx hy b).2 (c.symm ▸ h), c⟩
  idles x y hx r := by
    obtain ⟨hy, k⟩ := keeps _ _ _ hx r
    exact ⟨hy, by show (tab y, place y) = (tab x, place x); rw [k, none x y hx hy k r]⟩
  rests := rests

end asks

/-! ### Settings that look alike -/

/-- Everything the player is told while a list of pushes is made. -/
def told (B : Hidden S M O) : List M → S → List (Bool × O)
  | [], _ => []
  | m :: w, s => B.feel m s :: told B w (B.step m s)

/-- The two states look the same now and answer every list of pushes in the same way. -/
def Alike (B : Hidden S M O) (s t : S) : Prop := B.see s = B.see t ∧ ∀ w, told B w s = told B w t

theorem Alike.step {B : Hidden S M O} {s t : S} (h : Alike B s t) (m : M) :
    B.feel m s = B.feel m t ∧ Alike B (B.step m s) (B.step m t) := by
  have one : B.feel m s = B.feel m t := (List.cons.inj (h.2 [m])).1
  exact ⟨one, congrArg Prod.snd one, fun w => (List.cons.inj (h.2 (m :: w))).2⟩

theorem Alike.plan {B : Hidden S M O} : ∀ (plan : Plan M (Bool × O)) {s t : S}, Alike B s t →
    B.see (plan.last B B.feel s) = B.see (plan.last B B.feel t) ∧
      plan.cost B B.feel s = plan.cost B B.feel t
  | .stop, _, _, h => ⟨h.1, rfl⟩
  | .push m next, s, t, h => by
    obtain ⟨a, b⟩ := h.step m
    obtain ⟨c, d⟩ := Alike.plan (next (B.feel m t)) b
    simp only [Plan.last, Plan.cost]
    rw [a]
    exact ⟨c, by rw [d]⟩

/-- **The machine keeps the secret.** If two states of the puzzle look alike, then no plan tells the
arrangements of the machine apart. It ends with the same look after the same number of requests,
whatever the hidden parts do in the two machines. -/
theorem cant_tell {K : Machine X M} {B : Hidden S M O} {φ : X → S} (c : Copies K B φ)
    {x x' z z' : X} {n n' : Nat} (hx : K.ok x) (hx' : K.ok x') (h : Alike B (φ x) (φ x'))
    {plan : Plan M (Bool × O)}
    (e : Ends K (fun x => B.see (φ x)) Prod.mk False plan x n z)
    (e' : Ends K (fun x => B.see (φ x)) Prod.mk False plan x' n' z') :
    n = n' ∧ B.see (φ z) = B.see (φ z') := by
  obtain ⟨_, a, b⟩ := transfer c e hx
  obtain ⟨_, a', b'⟩ := transfer c e' hx'
  obtain ⟨i, j⟩ := h.plan plan
  rw [a, a', b, b', reply_feel]
  exact ⟨j, i⟩

/-! ### How long can two settings look alike? -/

/-- A walk whose later stops lie in the list `l`. The number counts its steps. -/
inductive Walk (R : P → P → Prop) (l : List P) : P → Nat → P → Prop
  | stay {p} : Walk R l p 0 p
  | step {p q r k} : R p q → q ∈ l → Walk R l q k r → Walk R l p (k + 1) r

section walks

variable {R : P → P → Prop}

theorem Walk.cut [DecidableEq P] {l : List P} {a d : P} {k : Nat} (r : P) (w : Walk R l a k d) :
    (∃ j, Walk R (l.filter (· ≠ r)) a j d) ∨ ∃ j, Walk R (l.filter (· ≠ r)) r j d := by
  induction w with
  | stay => exact .inl ⟨0, .stay⟩
  | @step _ q _ _ s hq _ ih =>
    rcases ih with ⟨j, v⟩ | h
    · by_cases e : q = r
      · exact .inr ⟨j, e ▸ v⟩
      · exact .inl ⟨_, .step s (List.mem_filter.2 ⟨hq, by simpa using e⟩) v⟩
    · exact .inr h

theorem filter_short [DecidableEq P] {r : P} : ∀ {l : List P}, r ∈ l →
    (l.filter (· ≠ r)).length < l.length
  | a :: l, h => by
    by_cases e : a = r
    · rw [List.filter_cons_of_neg (by simp [e])]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · rw [List.filter_cons_of_pos (by simp [e])]
      exact Nat.succ_lt_succ (filter_short ((List.mem_cons.1 h).resolve_left fun h => e h.symm))

theorem Walk.wide {l l' : List P} (sub : ∀ p, p ∈ l → p ∈ l') {a d : P} {k : Nat}
    (w : Walk R l a k d) : Walk R l' a k d := by
  induction w with
  | stay => exact .stay
  | step s h _ ih => exact .step s (sub _ h) ih

/-- A walk never needs more steps than there are places to go. -/
theorem Walk.short [DecidableEq P] : ∀ (n : Nat) {l : List P} {a d : P} {k : Nat}, l.length ≤ n →
    Walk R l a k d → ∃ j, j ≤ n ∧ Walk R l a j d
  | n, l, a, _, _, _, .stay => ⟨0, Nat.zero_le _, .stay⟩
  | 0, l, a, d, _, h, .step (q := q) _ hq _ => by
    have e : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)
    rw [e] at hq
    exact absurd hq (List.not_mem_nil _)
  | n + 1, l, a, d, _, h, .step (q := q) s hq w => by
    have again : ∃ j, Walk R (l.filter (· ≠ q)) q j d := (w.cut q).elim id id
    obtain ⟨j, v⟩ := again
    obtain ⟨i, hi, u⟩ := Walk.short n (by have := filter_short hq; omega) v
    exact ⟨i + 1, Nat.succ_le_succ hi, .step s hq (u.wide fun _ h => (List.mem_filter.1 h).1)⟩

end walks

section pairs

variable {rel : T → P → P → Prop} {s t : T}

/-- The two settings treat a step from `d` differently. -/
def Differ (rel : T → P → P → Prop) (s t : T) (d : P) : Prop :=
  ∃ q, d ≠ q ∧ ¬ (rel s d q ↔ rel t d q)

/-- The step is allowed in both settings. -/
def Shared (rel : T → P → P → Prop) (s t : T) (p q : P) : Prop := p ≠ q ∧ rel s p q ∧ rel t p q

theorem step_asks {p q : P} (h : p ≠ q ∧ rel t p q) : (asks rel).step q (t, p) = (t, q) := by
  unfold Hidden.step
  rw [asks_some.2 ⟨h, rfl⟩]; rfl

theorem step_refused {p q : P} (h : ¬ (p ≠ q ∧ rel t p q)) : (asks rel).step q (t, p) = (t, p) := by
  unfold Hidden.step
  rw [asks_none.2 h]; rfl

theorem told_walk {l : List P} {p d : P} {k : Nat} (w : Walk (Shared rel s t) l p k d)
    (h : Differ rel s t d) :
    ∃ v : List P, v.length = k + 1 ∧ told (asks rel) v (s, p) ≠ told (asks rel) v (t, p) := by
  induction w with
  | @stay p =>
    obtain ⟨q, ne, h⟩ := h
    refine ⟨[q], rfl, fun e => ?_⟩
    have e := congrArg Prod.fst (List.cons.inj e).1
    simp only [Hidden.feel] at e
    by_cases a : rel s p q <;> by_cases b : rel t p q
    · exact h ⟨fun _ => b, fun _ => a⟩
    · rw [asks_some.2 ⟨⟨ne, a⟩, rfl⟩, asks_none.2 fun c => b c.2] at e; exact Bool.noConfusion e
    · rw [asks_some.2 ⟨⟨ne, b⟩, rfl⟩, asks_none.2 fun c => a c.2] at e; exact Bool.noConfusion e
    · exact h ⟨fun c => absurd c a, fun c => absurd c b⟩
  | @step p q r k a _ _ ih =>
    obtain ⟨v, hv, ne⟩ := ih h
    refine ⟨q :: v, by rw [List.length_cons, hv], fun e => ne ?_⟩
    have e := (List.cons.inj e).2
    rw [step_asks ⟨a.1, a.2.1⟩, step_asks ⟨a.1, a.2.2⟩] at e
    exact e

/-- If a list of asks is answered differently, then the settings differ at a place that is reached
by steps allowed in both. -/
theorem walk_told {g : P → Prop} {l : List P} (all : ∀ p, ¬ g p → p ∈ l) : ∀ (w : List P) (p : P),
    ¬ g p →
    (∃ k d, ¬ g d ∧ Walk (Shared rel s t) l p k d ∧ Differ rel s t d) ∨
    (∃ u v, w = u ++ v ∧ told (asks rel) u (s, p) = told (asks rel) u (t, p) ∧
      (asks rel).run u (s, p) = (s, ((asks rel).run u (t, p)).2) ∧
      (asks rel).run u (t, p) = (t, ((asks rel).run u (t, p)).2) ∧
      (v = [] ∨ g ((asks rel).run u (t, p)).2))
  | [], p, _ => .inr ⟨[], [], rfl, rfl, rfl, rfl, .inl rfl⟩
  | q :: w, p, hp => by
    by_cases same : p ≠ q → (rel s p q ↔ rel t p q)
    · by_cases h : p ≠ q ∧ rel t p q
      · have h' : p ≠ q ∧ rel s p q := ⟨h.1, (same h.1).2 h.2⟩
        have f : (asks rel).feel q (s, p) = (asks rel).feel q (t, p) := by
          simp only [Hidden.feel]
          rw [step_asks h, step_asks h', asks_some.2 ⟨h, rfl⟩, asks_some.2 ⟨h', rfl⟩]; rfl
        by_cases hq : g q
        · refine .inr ⟨[q], w, rfl, by rw [told, told, f]; rfl, ?_, ?_, .inr ?_⟩ <;>
            simp only [Hidden.run]
          · rw [step_asks h, step_asks h']
          · rw [step_asks h]
          · rw [step_asks h]; exact hq
        · rcases walk_told all w q hq with ⟨k, d, hd, v, e⟩ | ⟨u, v, e, a, b, c, d⟩
          · exact .inl ⟨k + 1, d, hd, .step ⟨h.1, h'.2, h.2⟩ (all q hq) v, e⟩
          · refine .inr ⟨q :: u, v, by rw [e]; rfl, ?_, ?_, ?_, ?_⟩
            · rw [told, told, f, step_asks h, step_asks h', a]
            · simp only [Hidden.run]; rw [step_asks h, step_asks h']; exact b
            · simp only [Hidden.run]; rw [step_asks h]; exact c
            · simp only [Hidden.run]; rw [step_asks h]; exact d
      · have h' : ¬ (p ≠ q ∧ rel s p q) := fun a => h ⟨a.1, (same a.1).1 a.2⟩
        have f : (asks rel).feel q (s, p) = (asks rel).feel q (t, p) := by
          simp only [Hidden.feel]
          rw [step_refused h, step_refused h', asks_none.2 h, asks_none.2 h']; rfl
        rcases walk_told all w p hp with h1 | ⟨u, v, e, a, b, c, d⟩
        · exact .inl h1
        · refine .inr ⟨q :: u, v, by rw [e]; rfl, ?_, ?_, ?_, ?_⟩
          · rw [told, told, f, step_refused h, step_refused h', a]
          · simp only [Hidden.run]; rw [step_refused h, step_refused h']; exact b
          · simp only [Hidden.run]; rw [step_refused h]; exact c
          · simp only [Hidden.run]; rw [step_refused h]; exact d
    · refine .inl ⟨0, p, hp, .stay, q, ?_⟩
      by_cases e : p = q
      · exact absurd (fun h => absurd e h) same
      · exact ⟨e, fun h => same fun _ => h⟩

/-- A position of the goal comes up while the list of asks is made. -/
def Passes (rel : T → P → P → Prop) (g : P → Prop) (w : List P) (s : T × P) : Prop :=
  ∃ u v, w = u ++ v ∧ g ((asks rel).run u s).2

/-- **Two settings with visible positions show their difference within N asks, or never.** `l` lists
the other positions, so it has N - 1 entries. -/
theorem told_soon [DecidableEq P] {l : List P} {p : P} (all : ∀ q, q ≠ p → q ∈ l)
    (h : ¬ Alike (asks rel) (s, p) (t, p)) :
    ∃ v : List P, v.length ≤ l.length + 1 ∧ told (asks rel) v (s, p) ≠ told (asks rel) v (t, p) := by
  have h : ∃ w, told (asks rel) w (s, p) ≠ told (asks rel) w (t, p) :=
    Classical.byContradiction fun c => h ⟨rfl, fun w => Classical.byContradiction fun d => c ⟨w, d⟩⟩
  obtain ⟨w, ne⟩ := h
  have all' : ∀ q, ¬ False → q ∈ p :: l := fun q _ => by
    by_cases e : q = p
    · exact e ▸ List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (all q e)
  rcases walk_told (rel := rel) (s := s) (t := t) (g := fun _ => False) all' w p id with
    ⟨k, d, _, walk, diff⟩ | ⟨u, v, e, a, _, _, b⟩
  · have again : ∃ j, Walk (Shared rel s t) ((p :: l).filter (· ≠ p)) p j d :=
      (walk.cut p).elim id id
    obtain ⟨j, walk⟩ := again
    have len : ((p :: l).filter (· ≠ p)).length ≤ l.length :=
      Nat.le_of_lt_succ (filter_short (List.mem_cons_self p l))
    obtain ⟨i, hi, walk⟩ := walk.short _ len
    obtain ⟨v, hv, ne⟩ := told_walk walk diff
    exact ⟨v, by omega, ne⟩
  · rw [b.resolve_right id, List.append_nil] at e
    exact absurd (e ▸ a) ne

/-- **Different solutions show sooner.** If some list of asks passes through the goal in one setting
and not in the other one, then N - 1 asks are enough to tell the settings apart. Here `l` lists the
positions that are neither the start nor a goal. With one goal it has N - 2 entries. -/
theorem told_sooner [DecidableEq P] {g : P → Prop} {l : List P} {p : P} (hp : ¬ g p)
    (all : ∀ q, q ≠ p → ¬ g q → q ∈ l) {w : List P} (yes : Passes rel g w (s, p))
    (no : ¬ Passes rel g w (t, p)) :
    ∃ v : List P, v.length ≤ l.length + 1 ∧ told (asks rel) v (s, p) ≠ told (asks rel) v (t, p) := by
  have all' : ∀ q, ¬ g q → q ∈ p :: l := fun q h => by
    by_cases e : q = p
    · exact e ▸ List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (all q e h)
  obtain ⟨w1, w2, rfl, hg⟩ := yes
  rcases walk_told (rel := rel) (s := s) (t := t) all' w1 p hp with
    ⟨k, d, _, walk, diff⟩ | ⟨u, v, e, _, b, c, d⟩
  · have again : ∃ j, Walk (Shared rel s t) ((p :: l).filter (· ≠ p)) p j d :=
      (walk.cut p).elim id id
    obtain ⟨j, walk⟩ := again
    have len : ((p :: l).filter (· ≠ p)).length ≤ l.length :=
      Nat.le_of_lt_succ (filter_short (List.mem_cons_self p l))
    obtain ⟨i, hi, walk⟩ := walk.short _ len
    obtain ⟨v, hv, ne⟩ := told_walk walk diff
    exact ⟨v, by omega, ne⟩
  · refine absurd ⟨u, v ++ w2, by rw [e, List.append_assoc], ?_⟩ no
    rcases d with d | d
    · rw [d, List.append_nil] at e
      subst e
      rw [b] at hg
      exact hg
    · exact d

end pairs

/-- Two settings on the positions 0 to `m + 1` in a row. In the setting `true` every step to the next
position is allowed. In the setting `false` the last of these steps is missing. -/
def row (m : Nat) (b : Bool) (p q : Nat) : Prop := q = p + 1 ∧ (p < m ∨ (b = true ∧ p = m))

theorem row_same (m : Nat) : ∀ (w : List Nat) (p : Nat), p + w.length ≤ m →
    told (asks (row m)) w (true, p) = told (asks (row m)) w (false, p)
  | [], _, _ => rfl
  | q :: w, p, h => by
    have lt : p < m := by simp only [List.length_cons] at h; omega
    by_cases e : q = p + 1
    · have a : ∀ b, p ≠ q ∧ row m b p q := fun b => ⟨by omega, e, .inl lt⟩
      have ih := row_same m w q (by simp only [List.length_cons] at h; omega)
      simp only [told, Hidden.feel]
      rw [step_asks (a true), step_asks (a false), asks_some.2 ⟨a true, rfl⟩,
        asks_some.2 ⟨a false, rfl⟩, ih]; rfl
    · have a : ∀ b, ¬ (p ≠ q ∧ row m b p q) := fun b c => e c.2.1
      have ih := row_same m w p (by simp only [List.length_cons] at h; omega)
      simp only [told, Hidden.feel]
      rw [step_refused (a true), step_refused (a false), asks_none.2 (a true),
        asks_none.2 (a false), ih]; rfl

theorem row_run (m : Nat) : ∀ (k p : Nat), p + k ≤ m + 1 →
    (asks (row m)).run ((List.range' (p + 1) k)) (true, p) = (true, p + k)
  | 0, p, _ => rfl
  | k + 1, p, h => by
    rw [List.range'_succ, Hidden.run, step_asks ⟨by omega, rfl, by simp; omega⟩, row_run m k (p + 1) (by omega)]
    congr 1; omega

theorem row_never (m : Nat) : ∀ (w : List Nat) (p : Nat), p ≤ m →
    ((asks (row m)).run w (false, p)).2 ≤ m
  | [], _, h => h
  | q :: w, p, h => by
    rw [Hidden.run]
    by_cases a : p ≠ q ∧ row m false p q
    · rw [step_asks a]
      exact row_never m w q (by have := a.2.1; have := a.2.2; simp at this; omega)
    · rw [step_refused a]; exact row_never m w p h

/-- **The bound is sharp.** With N = m + 2 positions in a row, one setting can be solved and the other
one cannot, and no list of N - 2 asks tells them apart. -/
theorem long_alike (m : Nat) :
    (∃ w, Passes (row m) (· = m + 1) w (true, 0)) ∧
    (∀ w, ¬ Passes (row m) (· = m + 1) w (false, 0)) ∧
    ∀ w : List Nat, w.length ≤ m → told (asks (row m)) w (true, 0) = told (asks (row m)) w (false, 0) := by
  refine ⟨⟨List.range' 1 (m + 1), _, [], (List.append_nil _).symm, ?_⟩, ?_,
    fun w h => row_same m w 0 (by omega)⟩
  · have h := row_run m (m + 1) 0 (by omega)
    show ((asks (row m)).run (List.range' 1 (m + 1)) (true, 0)).2 = m + 1
    rw [h]; show 0 + (m + 1) = m + 1; omega
  · intro w ⟨u, _, _, h⟩
    have := row_never m u 0 (Nat.zero_le _)
    omega

/-! ### A machine that may be touched

The same plates as in `OneLatch.lean`, with other rules. Only the switches are covered. -/

/-- The plates that the player may touch: a left row and a right row with one plate for every
position, a latch and a button. -/
inductive Plate (P : Type)
  | left (u : P)
  | right (v : P)
  | latch
  | button

/-- Exactly one plate of the row is on. -/
def One (f : P → Bool) : Prop := ∃ u, ∀ v, f v = true ↔ v = u

/-- The legal states. `link u v` says that the switches allow the step from `u` to `v`. Latch and
button have four stands. Both out: one plate of the left row is on, and the right row is free. Latch
in and button out: one plate of each row is on, and the switches must allow the step. Both in: one
plate of the right row is on, and the left row is free. Latch out and button in: the same single
plate is on in both rows. The rows are never empty. -/
structure Tidy (link : P → P → Prop) (w : Plate P → Bool) : Prop where
  someLeft : ∃ u, w (.left u) = true
  someRight : ∃ v, w (.right v) = true
  oneLeft : ¬ (w .latch = true ∧ w .button = true) → One fun u => w (.left u)
  oneRight : ¬ (w .latch = false ∧ w .button = false) → One fun v => w (.right v)
  test : w .latch = true → w .button = false → ∀ u v, w (.left u) = true → w (.right v) = true →
    u ≠ v → link u v
  home : w .latch = false → w .button = true → ∀ u, w (.left u) = true → w (.right u) = true

open Classical in
/-- The state after the plate `x` has changed its place. -/
noncomputable def flip (w : Plate P → Bool) (x : Plate P) : Plate P → Bool :=
  fun y => if y = x then !w y else w y

/-- **The wheel.** Latch and button move in one fixed order: latch in, button in, latch out, button
out. So the latch moves only when both stand alike, and the button only when they differ. -/
def Turns (w : Plate P → Bool) : Plate P → Prop
  | .latch => w .latch = w .button
  | .button => w .latch ≠ w .button
  | _ => True

open Classical in
/-- The machine whose plates may all be touched and seen. Only the setting of the switches is
hidden. A push moves one plate to its other place. -/
noncomputable def touch (rel : T → P → P → Prop) :
    Hidden (T × (Plate P → Bool)) (Plate P) (Plate P → Bool) where
  go x s := if Tidy (rel s.1) (flip s.2 x) ∧ Turns s.2 x then some (s.1, flip s.2 x) else none
  see s := s.2

/-- The position `u` is shown: while the latch is out by the left row, and while it is in by the
right row. -/
def Shows (w : Plate P → Bool) (u : P) : Prop :=
  if w .latch = true then ∀ v, w (.right v) = true ↔ v = u else ∀ v, w (.left v) = true ↔ v = u

section touch

variable {link link' : P → P → Prop} {w : Plate P → Bool} {x : Plate P} {u v : P}

theorem flip_same : flip w x x = !w x := if_pos rfl

theorem flip_other {y : Plate P} (h : y ≠ x) : flip w x y = w y := if_neg h

theorem One.unique {f : P → Bool} (h : One f) {u v : P} (hu : f u = true) (hv : f v = true) :
    u = v := by
  obtain ⟨a, ha⟩ := h
  rw [(ha u).1 hu, (ha v).1 hv]

/-- A row with one plate on cannot change in one plate and still have one plate on. So it is held
fast, whatever the switches are. -/
theorem one_fast {f g : P → Bool} (hf : One f) (hg : One g) (u : P) (flip : g u = !f u)
    (rest : ∀ v, v ≠ u → g v = f v) : False := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  by_cases e : a = u
  · subst e
    have h1 : f a = true := (ha a).2 rfl
    have h2 : b ≠ a := by
      rintro rfl
      have := (hb b).2 rfl
      rw [flip, h1] at this
      exact Bool.noConfusion this
    have h3 := (hb b).2 rfl
    rw [rest b h2] at h3
    exact h2 ((ha b).1 h3)
  · have h1 : g a = true := by rw [rest a e]; exact (ha a).2 rfl
    have h2 : f u = false := by
      cases h : f u with
      | false => rfl
      | true => exact absurd ((ha u).1 h).symm e
    have h3 : g u = true := by rw [flip, h2]; rfl
    exact e (((hb a).1 h1).trans ((hb u).1 h3).symm)

theorem flip_left {u : P} : (fun v => flip w (.left u) (.left v)) u = !w (.left u) ∧
    ∀ v, v ≠ u → (fun v => flip w (.left u) (.left v)) v = w (.left v) :=
  ⟨flip_same, fun _ h => flip_other fun e => h (Plate.left.inj e)⟩

theorem flip_right {u : P} : (fun v => flip w (.right u) (.right v)) u = !w (.right u) ∧
    ∀ v, v ≠ u → (fun v => flip w (.right u) (.right v)) v = w (.right v) :=
  ⟨flip_same, fun _ h => flip_other fun e => h (Plate.right.inj e)⟩

/-- **Only one push feels a switch.** Every push but "latch in" has a result that does not depend on
the switches at all. -/
theorem blind_push (h : Tidy link w) (not : ¬ (x = .latch ∧ w .latch = false ∧ w .button = false))
    (turn : Turns w x) (t : Tidy link (flip w x)) : Tidy link' (flip w x) := by
  refine ⟨t.someLeft, t.someRight, t.oneLeft, t.oneRight, fun a b => ?_, t.home⟩
  exfalso
  cases x with
  | left u =>
    have b' : w .button = false := by rw [← b]; exact (flip_other (by simp)).symm
    exact one_fast (h.oneLeft (by simp [b'])) (t.oneLeft (by simp [b])) u flip_left.1 flip_left.2
  | right u =>
    have a' : w .latch = true := by rw [← a]; exact (flip_other (by simp)).symm
    exact one_fast (h.oneRight (by simp [a'])) (t.oneRight (by simp [a])) u flip_right.1 flip_right.2
  | latch =>
    have b' : w .button = false := by rw [← b]; exact (flip_other (by simp)).symm
    have a' : w .latch = false := by
      have e : flip w .latch .latch = !w .latch := flip_same
      rw [a] at e; revert e; cases w .latch <;> simp
    exact not ⟨rfl, a', b'⟩
  | button =>
    have a' : w .latch = true := by rw [← a]; exact (flip_other (by simp)).symm
    have b' : w .button = true := by
      have e : flip w .button .button = !w .button := flip_same
      rw [b] at e; revert e; cases w .button <;> simp
    exact turn (by rw [a', b'])

/-- The push "latch in" works exactly when one plate `v` of the right row is on and the switches
allow the step from the shown position to `v`, or `v` is the shown position. -/
theorem latch_in (h : Tidy link w) (a : w .latch = false) (b : w .button = false)
    (hu : ∀ x, w (.left x) = true ↔ x = u) :
    Tidy link (flip w .latch) ↔ ∃ v, (∀ x, w (.right x) = true ↔ x = v) ∧ (u ≠ v → link u v) := by
  have l : flip w .latch .latch = true := by rw [flip_same, a]; rfl
  have b' : flip w .latch .button = false := by rw [flip_other (by simp), b]
  have le : ∀ x, flip w .latch (.left x) = w (.left x) := fun x => flip_other (by simp)
  have ri : ∀ x, flip w .latch (.right x) = w (.right x) := fun x => flip_other (by simp)
  constructor
  · intro t
    obtain ⟨v, hv⟩ := t.oneRight (by simp [l])
    simp only [ri] at hv
    exact ⟨v, hv, t.test l b' u v (by rw [le]; exact (hu u).2 rfl) (by rw [ri]; exact (hv v).2 rfl)⟩
  · intro ⟨v, hv, ok⟩
    refine ⟨?_, ?_, fun _ => ⟨u, by simp only [le]; exact hu⟩, fun _ => ⟨v, by simp only [ri]; exact hv⟩,
      fun _ _ p q hp hq ne => ?_, fun c => ?_⟩
    · simp only [le]; exact h.someLeft
    · simp only [ri]; exact h.someRight
    · rw [le] at hp; rw [ri] at hq
      have := (hu p).1 hp
      have := (hv q).1 hq
      subst_vars
      exact ok ne
    · rw [l] at c; exact Bool.noConfusion c

/-- A push that is not an ask leaves the shown position. -/
theorem shows_stays (h : Tidy link w) (t : Tidy link (flip w x)) (turn : Turns w x)
    (hu : Shows w u) (not : ¬ (x = .latch ∧ w .latch = false ∧ w .button = false)) :
    Shows (flip w x) u := by
  cases x with
  | left y =>
    have e : flip w (.left y) .latch = w .latch := flip_other (by simp)
    have ri : ∀ x, flip w (.left y) (.right x) = w (.right x) := fun x => flip_other (by simp)
    unfold Shows at hu ⊢
    rw [e]
    by_cases a : w .latch = true
    · rw [if_pos a] at hu ⊢; simp only [ri]; exact hu
    · exact (one_fast (h.oneLeft fun c => a c.1) (t.oneLeft fun c => a (e ▸ c.1)) y flip_left.1
        flip_left.2).elim
  | right y =>
    have e : flip w (.right y) .latch = w .latch := flip_other (by simp)
    have le : ∀ x, flip w (.right y) (.left x) = w (.left x) := fun x => flip_other (by simp)
    unfold Shows at hu ⊢
    rw [e]
    by_cases a : w .latch = true
    · exact (one_fast (h.oneRight (by simp [a])) (t.oneRight (by simp [e, a])) y flip_right.1
        flip_right.2).elim
    · rw [if_neg a] at hu ⊢; simp only [le]; exact hu
  | button =>
    have e : flip w .button .latch = w .latch := flip_other (by simp)
    have le : ∀ x, flip w .button (.left x) = w (.left x) := fun x => flip_other (by simp)
    have ri : ∀ x, flip w .button (.right x) = w (.right x) := fun x => flip_other (by simp)
    unfold Shows at hu ⊢
    simp only [e, le, ri]; exact hu
  | latch =>
    have turn : w .latch = w .button := turn
    have a : w .latch = true := by
      cases a : w .latch with
      | true => rfl
      | false => exact absurd ⟨rfl, a, turn ▸ a⟩ not
    have l : flip w .latch .latch = false := by rw [flip_same, a]; rfl
    have b : flip w .latch .button = true := by rw [flip_other (by simp), ← turn, a]
    have ri : ∀ x, flip w .latch (.right x) = w (.right x) := fun x => flip_other (by simp)
    unfold Shows at hu ⊢
    rw [if_pos a] at hu
    rw [if_neg (by rw [l]; simp)]
    obtain ⟨v, hv⟩ := t.oneLeft (by rw [l]; simp)
    have hv : ∀ x, flip w .latch (.left x) = true ↔ x = v := hv
    have on := t.home l b v ((hv v).2 rfl)
    rw [ri] at on
    rw [(hu v).1 on] at hv
    exact hv

theorem shows_one {u v : P} (hu : Shows w u) (hv : Shows w v) : u = v := by
  unfold Shows at hu hv
  by_cases a : w .latch = true
  · rw [if_pos a] at hu hv; exact (hv u).1 ((hu u).2 rfl)
  · rw [if_neg a] at hu hv; exact (hv u).1 ((hu u).2 rfl)

theorem Tidy.shows (h : Tidy link w) : ∃ u, Shows w u := by
  unfold Shows
  by_cases a : w .latch = true
  · simp only [if_pos a]; exact h.oneRight (by simp [a])
  · simp only [if_neg a]; exact h.oneLeft fun c => a c.1

/-- The push `x` puts the question `v`: latch and button are out, the push is "latch in", exactly
the plate `v` of the right row is on, and another position is shown. -/
def Puts (w : Plate P → Bool) (x : Plate P) (v : P) : Prop :=
  x = .latch ∧ w .latch = false ∧ w .button = false ∧ (∀ y, w (.right y) = true ↔ y = v) ∧
    ¬ Shows w v

open Classical in
/-- **The player may touch everything but the switches and learns nothing more.** The notes are the
places of all plates. -/
noncomputable def openNotes (rel : T → P → P → Prop) :
    Notes (touch rel) (asks rel) (Plate P → Bool) where
  state w s := (s.1, w)
  ok w s := Tidy (rel s.1) w ∧ Shows w s.2
  looks w := w
  ask x w := if h : ∃ v, Puts w x v then some h.choose else none
  quiet x w := if Tidy (fun _ _ => True) (flip w x) ∧ Turns w x then some (flip w x) else none
  after x w _ := flip w x
  sees _ _ _ := rfl
  plain := by
    intro x w ⟨t, u⟩ ⟨h, hu⟩ no
    have no : ¬ ∃ v, Puts w x v := by
      intro c; simp only [dif_pos c] at no; exact Option.noConfusion no
    have h' : Tidy (fun _ _ => True) w :=
      ⟨h.someLeft, h.someRight, h.oneLeft, h.oneRight, fun _ _ _ _ _ _ _ => trivial, h.home⟩
    have key : (Tidy (rel t) (flip w x) ∧ Turns w x) ↔
        (Tidy (fun _ _ => True) (flip w x) ∧ Turns w x) := by
      by_cases c : x = .latch ∧ w .latch = false ∧ w .button = false
      · obtain ⟨rfl, a, b⟩ := c
        have hl : ∀ y, w (.left y) = true ↔ y = u := by
          have := hu; unfold Shows at this; rwa [if_neg (by rw [a]; simp)] at this
        refine and_congr_left fun _ => ?_
        rw [latch_in h a b hl, latch_in h' a b hl]
        constructor
        · intro ⟨v, hv, _⟩; exact ⟨v, hv, fun _ => trivial⟩
        · intro ⟨v, hv, _⟩
          exact ⟨v, hv, fun ne => absurd ⟨v, rfl, a, b, hv, fun c => ne (shows_one hu c)⟩ no⟩
      · exact ⟨fun ⟨t, turn⟩ => ⟨blind_push h c turn t, turn⟩,
          fun ⟨t, turn⟩ => ⟨blind_push h' c turn t, turn⟩⟩
    by_cases c : Tidy (rel t) (flip w x) ∧ Turns w x
    · have q : (if Tidy (fun _ _ => True) (flip w x) ∧ Turns w x then some (flip w x) else none) =
          some (flip w x) := if_pos (key.1 c)
      have g : (touch rel).go x (t, w) = some (t, flip w x) := if_pos c
      constructor
      · dsimp only; rw [q, g]; rfl
      · intro k' e
        dsimp only at e
        rw [q] at e
        cases e
        obtain ⟨t', turn⟩ := c
        refine ⟨t', ?_⟩
        by_cases d : x = .latch ∧ w .latch = false ∧ w .button = false
        · obtain ⟨rfl, a, b⟩ := d
          have hl : ∀ y, w (.left y) = true ↔ y = u := by
            have := hu; unfold Shows at this; rwa [if_neg (by rw [a]; simp)] at this
          obtain ⟨v, hv, _⟩ := (latch_in h a b hl).1 t'
          have uv : u = v := Classical.byContradiction fun ne =>
            no ⟨v, rfl, a, b, hv, fun c => ne (shows_one hu c)⟩
          unfold Shows
          rw [if_pos (by rw [flip_same, a]; rfl)]
          intro y
          show flip w .latch (.right y) = true ↔ y = u
          rw [flip_other (by simp), uv]; exact hv y
        · exact shows_stays h t' turn hu d
    · have q : (if Tidy (fun _ _ => True) (flip w x) ∧ Turns w x then some (flip w x) else none) =
          none := if_neg fun d => c (key.2 d)
      have g : (touch rel).go x (t, w) = none := if_neg c
      constructor
      · dsimp only; rw [q, g]; rfl
      · intro k' e
        dsimp only at e
        rw [q] at e; exact Option.noConfusion e
  asked := by
    intro x w ⟨t, u⟩ v ⟨h, hu⟩ yes
    have ex : ∃ v, Puts w x v := Classical.byContradiction fun c => by
      simp only [dif_neg c] at yes; exact Option.noConfusion yes
    simp only [dif_pos ex] at yes
    have sp := ex.choose_spec
    rw [Option.some.inj yes] at sp
    obtain ⟨rfl, a, b, hv, ne⟩ := sp
    have ne : u ≠ v := fun e => ne (e ▸ hu)
    have hl : ∀ y, w (.left y) = true ↔ y = u := by
      have := hu; unfold Shows at this; rwa [if_neg (by rw [a]; simp)] at this
    have turn : Turns w .latch := a.trans b.symm
    have key : Tidy (rel t) (flip w .latch) ↔ rel t u v := by
      rw [latch_in h a b hl]
      constructor
      · intro ⟨v', hv', ok⟩
        rw [(hv v').1 ((hv' v').2 rfl)] at ok
        exact ok ne
      · intro r; exact ⟨v, hv, fun _ => r⟩
    constructor
    · intro no
      have no := asks_none.1 no
      exact if_neg fun c => no ⟨ne, key.1 c.1⟩
    · intro s' e
      obtain ⟨⟨_, r⟩, rfl⟩ := asks_some.1 e
      refine ⟨if_pos ⟨key.2 r, turn⟩, key.2 r, ?_⟩
      show Shows (flip w .latch) v
      unfold Shows
      rw [if_pos (by rw [flip_same, a]; rfl)]
      intro y
      show flip w .latch (.right y) = true ↔ y = v
      rw [flip_other (by simp)]; exact hv y

/-- **No leak.** For every plan that touches the plates there is a plan that only asks for positions.
In every setting of the switches and from every legal state it ends at the same position, and it
needs no more asks than the other plan needs pushes. -/
theorem no_leak (rel : T → P → P → Prop) (plan : Plan (Plate P) (Bool × (Plate P → Bool)))
    (w : Plate P → Bool) : ∃ plan' : Plan P (Bool × P), ∀ t u, Tidy (rel t) w → Shows w u →
      ((plan.last (touch rel) (touch rel).feel (t, w)).1 =
        (plan'.last (asks rel) (asks rel).feel (t, u)).1 ∧
      Shows (plan.last (touch rel) (touch rel).feel (t, w)).2
        (plan'.last (asks rel) (asks rel).feel (t, u)).2) ∧
      plan'.cost (asks rel) (asks rel).feel (t, u) ≤ plan.cost (touch rel) (touch rel).feel (t, w) := by
  refine ⟨(openNotes rel).act plan w, fun t u h hu => ?_⟩
  have start : (openNotes rel).ok w (t, u) := ⟨h, hu⟩
  obtain ⟨w', a, b, c⟩ := (openNotes rel).acts plan w (t, u) start
  have b : plan.last (touch rel) (touch rel).feel (t, w) =
    ((((openNotes rel).act plan w).last (asks rel) (asks rel).feel (t, u)).1, w') := b
  rw [b]
  exact ⟨⟨rfl, a.2⟩, c⟩

end touch

/-! ### Every ask is at most eight pushes -/

/-- A state put together from its rows, its latch and its button. -/
def put (f g : P → Bool) (p q : Bool) : Plate P → Bool
  | .left u => f u
  | .right v => g v
  | .latch => p
  | .button => q

open Classical in
/-- The row in which only `u` is on. -/
noncomputable def sole (u : P) (v : P) : Bool := decide (v = u)

open Classical in
/-- The row in which `u` and `v` are on. -/
noncomputable def pair (u v : P) (x : P) : Bool := decide (x = u ∨ x = v)

/-- The state between two asks: `u` is on in the left row, `r` is on in the right row, latch and
button are out. -/
noncomputable def calm (u r : P) : Plate P → Bool := put (sole u) (sole r) false false

section enact

variable {rel : T → P → P → Prop} {t : T} {u v r : P} {f g : P → Bool} {p q : Bool}

open Classical in
theorem sole_iff {x : P} : sole u x = true ↔ x = u := decide_eq_true_iff _

open Classical in
theorem pair_iff {x : P} : pair u v x = true ↔ x = u ∨ x = v := decide_eq_true_iff _

theorem one_sole : One (sole u) := ⟨u, fun _ => sole_iff⟩

theorem bool_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

theorem flip_latch : flip (put f g p q) .latch = put f g (!p) q := by
  funext x; unfold flip; cases x <;> simp [put]

theorem flip_button : flip (put f g p q) .button = put f g p (!q) := by
  funext x; unfold flip; cases x <;> simp [put]

theorem flip_add_left (h : u ≠ v) : flip (put (sole u) g p q) (.left v) = put (pair u v) g p q := by
  funext x
  unfold flip
  cases x with
  | left x =>
    by_cases e : x = v
    · subst e
      have : sole u x = false := by
        cases c : sole u x with
        | false => rfl
        | true => exact absurd (sole_iff.1 c).symm h
      simp [put, this, pair]
    · simp only [Plate.left.injEq, e, if_false, put]
      exact bool_eq (by rw [sole_iff, pair_iff]; simp [e])
  | _ => simp [put]

theorem flip_take_left (h : u ≠ v) : flip (put (pair u v) g p q) (.left u) = put (sole v) g p q := by
  funext x
  unfold flip
  cases x with
  | left x =>
    by_cases e : x = u
    · subst e
      have : sole v x = false := by
        cases c : sole v x with
        | false => rfl
        | true => exact absurd (sole_iff.1 c) h
      simp [put, this, pair]
    · simp only [Plate.left.injEq, e, if_false, put]
      exact bool_eq (by rw [sole_iff, pair_iff]; simp [e])
  | _ => simp [put]

theorem flip_add_right (h : u ≠ v) :
    flip (put f (sole u) p q) (.right v) = put f (pair u v) p q := by
  funext x
  unfold flip
  cases x with
  | right x =>
    by_cases e : x = v
    · subst e
      have : sole u x = false := by
        cases c : sole u x with
        | false => rfl
        | true => exact absurd (sole_iff.1 c).symm h
      simp [put, this, pair]
    · simp only [Plate.right.injEq, e, if_false, put]
      exact bool_eq (by rw [sole_iff, pair_iff]; simp [e])
  | _ => simp [put]

theorem flip_take_right (h : u ≠ v) :
    flip (put f (pair u v) p q) (.right u) = put f (sole v) p q := by
  funext x
  unfold flip
  cases x with
  | right x =>
    by_cases e : x = u
    · subst e
      have : sole v x = false := by
        cases c : sole v x with
        | false => rfl
        | true => exact absurd (sole_iff.1 c) h
      simp [put, this, pair]
    · simp only [Plate.right.injEq, e, if_false, put]
      exact bool_eq (by rw [sole_iff, pair_iff]; simp [e])
  | _ => simp [put]

theorem calm_tidy {link : P → P → Prop} : Tidy link (calm u r) where
  someLeft := ⟨u, sole_iff.2 rfl⟩
  someRight := ⟨r, sole_iff.2 rfl⟩
  oneLeft _ := one_sole
  oneRight _ := one_sole
  test h := Bool.noConfusion h
  home _ h := Bool.noConfusion h

theorem calm_shows : Shows (calm u r) u := by
  unfold Shows
  rw [if_neg (by simp [calm, put])]
  exact fun _ => sole_iff

theorem touch_works {w w' : Plate P → Bool} {x : Plate P} (e : flip w x = w')
    (h : Tidy (rel t) w') (turn : Turns w x) :
    (touch rel).step x (t, w) = (t, w') ∧ (touch rel).feel x (t, w) = (true, w') := by
  have g : (touch rel).go x (t, w) = some (t, w') := by rw [← e]; exact if_pos ⟨e ▸ h, turn⟩
  have s : (touch rel).step x (t, w) = (t, w') := by unfold Hidden.step; rw [g]; rfl
  exact ⟨s, by unfold Hidden.feel; rw [g, s]; rfl⟩

open Classical in
/-- The plan for the plates that carries out a plan of asks. `u` is the shown position and `r` is
on in the right row. -/
noncomputable def enact : Plan P (Bool × P) → P → P → Plan (Plate P) (Bool × (Plate P → Bool))
  | .stop, _, _ => .stop
  | .push v next, u, r =>
    if u = v then enact (next (false, u)) u r
    else
      let ask : Plan (Plate P) (Bool × (Plate P → Bool)) := .push .latch fun a =>
        if a.1 then .push .button fun _ => .push (.left v) fun _ => .push (.left u) fun _ =>
          .push .latch fun _ => .push .button fun _ => enact (next (true, v)) v v
        else enact (next (false, u)) u v
      if r = v then ask else .push (.right v) fun _ => .push (.right r) fun _ => ask

/-- **Every plan of asks can be carried out with the plates.** It ends at the same position, and every
ask costs at most eight pushes. Nothing has to be seen, and no hidden plate can lie in the way,
because the player moves all plates but the switches. -/
theorem enacts (rel : T → P → P → Prop) (t : T) : ∀ (plan : Plan P (Bool × P)) (u r : P), ∃ r',
    (enact plan u r).last (touch rel) (touch rel).feel (t, calm u r) =
      (t, calm (plan.last (asks rel) (asks rel).feel (t, u)).2 r') ∧
    (enact plan u r).cost (touch rel) (touch rel).feel (t, calm u r) ≤
      8 * plan.cost (asks rel) (asks rel).feel (t, u)
  | .stop, u, r => ⟨r, rfl, Nat.le_refl _⟩
  | .push v next, u, r => by
    by_cases e : u = v
    · have no : ¬ (u ≠ v ∧ rel t u v) := fun c => c.1 e
      have f : (asks rel).feel v (t, u) = (false, u) := by
        unfold Hidden.feel; rw [step_refused no, asks_none.2 no]; rfl
      obtain ⟨r', a, b⟩ := enacts rel t (next (false, u)) u r
      refine ⟨r', ?_, ?_⟩
      · simp only [enact, if_pos e, Plan.last]; rw [f, step_refused no]; exact a
      · simp only [enact, if_pos e, Plan.cost]; rw [f, step_refused no]; omega
    · -- The part that asks.
      have main : ∃ r',
          (Plan.push Plate.latch fun a : Bool × (Plate P → Bool) =>
            if a.1 then .push .button fun _ => .push (.left v) fun _ => .push (.left u) fun _ =>
              .push .latch fun _ => .push .button fun _ => enact (next (true, v)) v v
            else enact (next (false, u)) u v).last (touch rel) (touch rel).feel (t, calm u v) =
            (t, calm ((Plan.push v next).last (asks rel) (asks rel).feel (t, u)).2 r') ∧
          (Plan.push Plate.latch fun a : Bool × (Plate P → Bool) =>
            if a.1 then .push .button fun _ => .push (.left v) fun _ => .push (.left u) fun _ =>
              .push .latch fun _ => .push .button fun _ => enact (next (true, v)) v v
            else enact (next (false, u)) u v).cost (touch rel) (touch rel).feel (t, calm u v) + 2 ≤
            8 * (Plan.push v next).cost (asks rel) (asks rel).feel (t, u) := by
        have key := latch_in (link := rel t) (calm_tidy (u := u) (r := v)) rfl rfl
          (fun x => sole_iff (u := u) (x := x))
        by_cases r : rel t u v
        · have yes : u ≠ v ∧ rel t u v := ⟨e, r⟩
          have f : (asks rel).feel v (t, u) = (true, v) := by
            unfold Hidden.feel; rw [step_asks yes, asks_some.2 ⟨yes, rfl⟩]; rfl
          have t1 : Tidy (rel t) (put (sole u) (sole v) true false) :=
            (flip_latch (f := sole u) (g := sole v) (p := false) (q := false)) ▸
              key.2 ⟨v, fun _ => sole_iff, fun _ => r⟩
          obtain ⟨a1, b1⟩ := touch_works (w := calm u v) (x := .latch) flip_latch t1 rfl
          have some2 : ∃ x, sole v x = true := ⟨v, sole_iff.2 rfl⟩
          have t2 : Tidy (rel t) (put (sole u) (sole v) true true) :=
            ⟨⟨u, sole_iff.2 rfl⟩, some2, fun c => absurd ⟨rfl, rfl⟩ c, fun _ => one_sole,
              fun _ c => Bool.noConfusion c, fun c => Bool.noConfusion c⟩
          obtain ⟨a2, _⟩ := touch_works (w := put (sole u) (sole v) true false) (x := .button)
            flip_button t2 (by show true ≠ false; simp)
          have t3 : Tidy (rel t) (put (pair u v) (sole v) true true) :=
            ⟨⟨u, pair_iff.2 (.inl rfl)⟩, some2, fun c => absurd ⟨rfl, rfl⟩ c, fun _ => one_sole,
              fun _ c => Bool.noConfusion c, fun c => Bool.noConfusion c⟩
          obtain ⟨a3, _⟩ := touch_works (w := put (sole u) (sole v) true true) (x := .left v)
            (flip_add_left e) t3 trivial
          have t4 : Tidy (rel t) (put (sole v) (sole v) true true) :=
            ⟨some2, some2, fun _ => one_sole, fun _ => one_sole,
              fun _ c => Bool.noConfusion c, fun c => Bool.noConfusion c⟩
          obtain ⟨a4, _⟩ := touch_works (w := put (pair u v) (sole v) true true) (x := .left u)
            (flip_take_left e) t4 trivial
          have t5 : Tidy (rel t) (put (sole v) (sole v) false true) :=
            ⟨some2, some2, fun _ => one_sole, fun _ => one_sole,
              fun c => Bool.noConfusion c, fun _ _ _ h => h⟩
          obtain ⟨a5, _⟩ := touch_works (w := put (sole v) (sole v) true true) (x := .latch)
            flip_latch t5 rfl
          obtain ⟨a6, _⟩ := touch_works (w := put (sole v) (sole v) false true) (x := .button)
            (flip_button (p := false) (q := true)) (calm_tidy (u := v) (r := v) (link := rel t))
            (by show false ≠ true; simp)
          simp only [Bool.not_true, Bool.not_false] at a1 b1 a2 a5 a6
          obtain ⟨r', a, b⟩ := enacts rel t (next (true, v)) v v
          refine ⟨r', ?_, ?_⟩
          · simp only [Plan.last]
            rw [f, step_asks yes, a1, b1]
            simp only [if_true, Plan.last]
            rw [a2, a3, a4, a5, a6]; exact a
          · simp only [Plan.cost]
            rw [f, step_asks yes, a1, b1]
            simp only [if_true, Plan.cost]
            rw [a2, a3, a4, a5, a6]
            simp only [calm] at b ⊢; omega
        · have no : ¬ (u ≠ v ∧ rel t u v) := fun c => r c.2
          have f : (asks rel).feel v (t, u) = (false, u) := by
            unfold Hidden.feel; rw [step_refused no, asks_none.2 no]; rfl
          have g : (touch rel).go .latch (t, calm u v) = none := by
            refine if_neg fun c => r ?_
            obtain ⟨v', hv, ok⟩ := key.1 c.1
            have := (hv v).1 (sole_iff.2 rfl)
            exact this ▸ ok (this ▸ e)
          have s : (touch rel).step .latch (t, calm u v) = (t, calm u v) := by
            unfold Hidden.step; rw [g]; rfl
          have h : (touch rel).feel .latch (t, calm u v) = (false, calm u v) := by
            unfold Hidden.feel; rw [g, s]; rfl
          obtain ⟨r', a, b⟩ := enacts rel t (next (false, u)) u v
          refine ⟨r', ?_, ?_⟩
          · simp only [Plan.last]; rw [f, step_refused no, h, s]; exact a
          · simp only [Plan.cost]; rw [f, step_refused no, h, s]
            simp only [Bool.false_eq_true, if_false]; omega
      obtain ⟨r', a, b⟩ := main
      by_cases d : r = v
      · subst d
        refine ⟨r', ?_, ?_⟩
        · simp only [enact, if_neg e, if_true]; exact a
        · simp only [enact, if_neg e, if_true]; omega
      · have t1 : Tidy (rel t) (put (sole u) (pair r v) false false) :=
          ⟨⟨u, sole_iff.2 rfl⟩, ⟨r, pair_iff.2 (.inl rfl)⟩, fun _ => one_sole,
            fun c => absurd ⟨rfl, rfl⟩ c, fun c => Bool.noConfusion c, fun _ c => Bool.noConfusion c⟩
        obtain ⟨a1, _⟩ := touch_works (w := calm u r) (x := .right v) (flip_add_right d) t1 trivial
        obtain ⟨a2, _⟩ := touch_works (w := put (sole u) (pair r v) false false) (x := .right r)
          (flip_take_right d) (calm_tidy (u := u) (r := v) (link := rel t)) trivial
        have a2 : (touch rel).step (.right r) (t, put (sole u) (pair r v) false false) =
          (t, calm u v) := a2
        refine ⟨r', ?_, ?_⟩
        · simp only [enact, if_neg e, if_neg d, Plan.last]; rw [a1, a2]; exact a
        · simp only [enact, if_neg e, if_neg d, Plan.cost]; rw [a1, a2]; exact b

end enact

/-! ### Hidden positions: a covered dial -/

/-- The handle of a covered dial. The player sees the handle and the look `H.see s`. The dial itself
shows `s` and is covered. The handle rests, or it stands at one of the pushes `c` of the puzzle. To
push `c`, move the handle from rest to `c`. It goes there only if the push works. Then bring it back
to rest. -/
def dial (H : Hidden S N O) : Hidden (S × Option N) (Option N) (O × Option N) where
  go h s := match s.2, h with
    | none, some c => (H.go c s.1).map fun t => (t, some c)
    | some _, none => some (s.1, none)
    | _, _ => none
  see s := (H.see s.1, s.2)

/-- The same puzzle where a push that is blocked does not stop the hand. -/
def smooth (H : Hidden S N O) : Hidden S N O where
  go c s := some (H.step c s)
  see := H.see

/-- The plan for the handle that carries out a plan for the puzzle. -/
def turnBy : Plan N (Bool × O) → Plan (Option N) (Bool × (O × Option N))
  | .stop => .stop
  | .push c next => .push (some c) fun a =>
    if a.1 then .push none fun _ => turnBy (next (true, a.2.1)) else turnBy (next (false, a.2.1))

/-- **Every plan for the puzzle can be carried out with the handle,** with at most two turns for
every push. -/
theorem turnBy_last (H : Hidden S N O) : ∀ (plan : Plan N (Bool × O)) (s : S),
    (turnBy plan).last (dial H) (dial H).feel (s, none) = (plan.last H H.feel s, none) ∧
      (turnBy plan).cost (dial H) (dial H).feel (s, none) ≤ 2 * plan.cost H H.feel s
  | .stop, s => ⟨rfl, Nat.le_refl _⟩
  | .push c next, s => by
    cases h : H.go c s with
    | none =>
      have g : (dial H).go (some c) (s, none) = none := by
        show (H.go c s).map _ = none
        rw [h]; rfl
      have s1 : (dial H).step (some c) (s, none) = (s, none) := by simp [Hidden.step, g]
      have a1 : (dial H).feel (some c) (s, none) = (false, (H.see s, none)) := by
        simp [Hidden.feel, g, s1]; rfl
      have s2 : H.step c s = s := by simp [Hidden.step, h]
      have a2 : H.feel c s = (false, H.see s) := by simp [Hidden.feel, h, s2]
      obtain ⟨a, b⟩ := turnBy_last H (next (false, H.see s)) s
      simp only [turnBy, Plan.last, Plan.cost]
      rw [a1, s1, a2, s2]
      simp only [Bool.false_eq_true, if_false]
      exact ⟨a, by omega⟩
    | some t =>
      have g : (dial H).go (some c) (s, none) = some (t, some c) := by
        show (H.go c s).map _ = _
        rw [h]; rfl
      have s1 : (dial H).step (some c) (s, none) = (t, some c) := by simp [Hidden.step, g]
      have a1 : (dial H).feel (some c) (s, none) = (true, (H.see t, some c)) := by
        simp [Hidden.feel, g, s1]; rfl
      have s3 : (dial H).step none (t, some c) = (t, none) := rfl
      have s2 : H.step c s = t := by simp [Hidden.step, h]
      have a2 : H.feel c s = (true, H.see t) := by simp [Hidden.feel, h, s2]
      obtain ⟨a, b⟩ := turnBy_last H (next (true, H.see t)) t
      simp only [turnBy, Plan.last, Plan.cost]
      rw [a1, s1, a2, s2]
      simp only [if_true, Plan.last, Plan.cost]
      rw [s3]
      exact ⟨a, by omega⟩

/-- The player of the handle learns no more than the player of the puzzle. The notes are the look and
the place of the handle. -/
def dialNotes (H : Hidden S N O) : Notes (dial H) H (O × Option N) where
  state k s := (s, k.2)
  ok k s := H.see s = k.1
  looks k := k
  ask h k := match k.2, h with
    | none, some c => some c
    | _, _ => none
  quiet h k := match k.2, h with
    | some _, none => some (k.1, none)
    | _, _ => none
  after h _ o := (o, h)
  sees k s e := by show (H.see s, k.2) = k; rw [e]
  plain := by
    intro h ⟨o, g⟩ s e no
    cases g <;> cases h
    · exact ⟨rfl, fun _ c => Option.noConfusion c⟩
    · exact Option.noConfusion no
    · exact ⟨rfl, fun k c => by cases c; exact e⟩
    · exact ⟨rfl, fun _ c => Option.noConfusion c⟩
  asked := by
    intro h ⟨o, g⟩ s n e yes
    cases g <;> cases h
    · exact Option.noConfusion yes
    · cases yes
      refine ⟨fun c => ?_, fun t c => ⟨?_, rfl⟩⟩
      · show (H.go n s).map _ = none
        rw [c]; rfl
      · show (H.go n s).map _ = _
        rw [c]; rfl
    · exact Option.noConfusion yes
    · exact Option.noConfusion yes

/-- **The covered dial is the hidden puzzle.** Some plan wins with the handle exactly when some plan
wins the puzzle. The play starts with the handle at rest. -/
theorem dial_wins (H : Hidden S N O) (start goal : S → Prop) :
    (∃ f, Wins (dial H) (dial H).feel (fun x => start x.1 ∧ x.2 = none) (fun x => goal x.1) f) ↔
      ∃ f, Wins H H.feel start goal f := by
  constructor
  · intro ⟨f, h⟩
    refine ⟨fun o => (dialNotes H).act (f (o, none)) (o, none), fun s hs => ?_⟩
    have ok : (dialNotes H).ok (H.see s, none) s := rfl
    obtain ⟨k, _, e, _⟩ := (dialNotes H).acts (f (H.see s, none)) (H.see s, none) s ok
    have g := h (s, none) ⟨hs, rfl⟩
    have e : (f (H.see s, none)).last (dial H) (dial H).feel (s, none) = (_, k.2) := e
    have g : goal ((f (H.see s, none)).last (dial H) (dial H).feel (s, none)).1 := g
    rw [e] at g
    exact g
  · intro ⟨f, h⟩
    refine ⟨fun o => turnBy (f o.1), fun (s, r) ⟨hs, e⟩ => ?_⟩
    have e : r = none := e
    subst e
    have g := h s hs
    have a := (turnBy_last H (f (H.see s)) s).1
    show goal ((turnBy (f (H.see s))).last (dial H) (dial H).feel (s, none)).1
    rw [a]; exact g

/-- Plans for silent blocks as plans for the smooth puzzle, and back. -/
def loud : Plan N O → Plan N (Bool × O)
  | .stop => .stop
  | .push c next => .push c fun a => loud (next a.2)

def quietly : Plan N (Bool × O) → Plan N O
  | .stop => .stop
  | .push c next => .push c fun o => quietly (next (true, o))

theorem smooth_feel (H : Hidden S N O) (c : N) (s : S) :
    (smooth H).feel c s = (true, H.hush c s) ∧ (smooth H).step c s = H.step c s := ⟨rfl, rfl⟩

theorem loud_last (H : Hidden S N O) : ∀ (plan : Plan N O) (s : S),
    (loud plan).last (smooth H) (smooth H).feel s = plan.last H H.hush s
  | .stop, _ => rfl
  | .push c next, s => loud_last H (next (H.hush c s)) (H.step c s)

theorem quietly_last (H : Hidden S N O) : ∀ (plan : Plan N (Bool × O)) (s : S),
    (quietly plan).last H H.hush s = plan.last (smooth H) (smooth H).feel s
  | .stop, _ => rfl
  | .push c next, s => quietly_last H (next (true, H.hush c s)) (H.step c s)

/-- **Silent blocks can be built.** With the smooth puzzle under the cover the handle is never
stopped, and a plan wins exactly when a plan wins the puzzle with silent blocks. -/
theorem silent_dial_wins (H : Hidden S N O) (start goal : S → Prop) :
    (∃ f, Wins (dial (smooth H)) (dial (smooth H)).feel (fun x => start x.1 ∧ x.2 = none)
      (fun x => goal x.1) f) ↔ ∃ f, Wins H H.hush start goal f := by
  rw [dial_wins]
  constructor
  · intro ⟨f, h⟩
    exact ⟨fun o => quietly (f o), fun s hs => by
      show goal ((quietly (f (H.see s))).last H H.hush s)
      rw [quietly_last]; exact h s hs⟩
  · intro ⟨f, h⟩
    exact ⟨fun o => loud (f o), fun s hs => by
      show goal ((loud (f (H.see s))).last (smooth H) (smooth H).feel s)
      rw [loud_last]; exact h s hs⟩

theorem smooth_dial_free (H : Hidden S N O) (c : N) (s : S) :
    ((dial (smooth H)).go (some c) (s, none)).isSome = true ∧
      ((dial (smooth H)).go none (s, some c)).isSome = true := ⟨rfl, rfl⟩

/-! ### The solid box with one latch -/

section solid

open PlatesOnRods (Box Place)
open OneLatch (Shown Linked Legal Latch Wheel Run Becomes latchBox Ready Kept other other_ne other_inj)

variable {n : Nat}

/-- One puzzle for every setting `t`. The setting is part of the hidden state. -/
def family (B : T → Hidden P M O) : Hidden (T × P) M O where
  go m s := ((B s.1).go m s.2).map fun q => (s.1, q)
  see s := (B s.1).see s.2

/-- The box of `OneLatch.lean` with covered switches. Its switches stand as `σ t` says. The player
makes a request: change the reading once so that it matches `m`. Every motion of the parts that the
house rule `law` allows may serve. -/
noncomputable def covered (law : (Shown n → Bool) → (Shown n → Bool) → Prop)
    (σ : T → Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) (aim : P → M) :
    Machine (((latchBox n).Part → Place) × T) M where
  ok x := Ready (σ x.2) x.1
  does m x y := Run (OneLatch.Box.Slides (latchBox n) law) (OneLatch.place name) x.1 1 y.1 ∧
    y.2 = x.2 ∧ aim (OneLatch.place name y.1) = m
  idle x y := Run (OneLatch.Box.Slides (latchBox n) law) (OneLatch.place name) x.1 0 y.1 ∧ y.2 = x.2

theorem run_ready {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (kept : ∀ s t, law s t → Kept s t) {τ : Fin (n + 3) → Fin (n + 2) → Bool}
    {read : ((latchBox n).Part → Place) → P} {a b : (latchBox n).Part → Place} {k : Nat}
    (r : Run (OneLatch.Box.Slides (latchBox n) law) read a k b) (h : Ready τ a) : Ready τ b := by
  induction r with
  | stay => exact h
  | still _ s _ ih => exact ⟨s.2.1, fun u i => (kept _ _ s.2.2.2 u i).trans (ih.2 u i)⟩
  | turn _ s _ ih => exact ⟨s.2.1, fun u i => (kept _ _ s.2.2.2 u i).trans (ih.2 u i)⟩

/-- **One covered box is a whole family of hidden puzzles.** `Z t` has a move from `p` to `q` when
some push of `B t` leads there, and the request names that push. -/
theorem covered_copies {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (kept : ∀ s t, law s t → Kept s t) {σ : T → Fin (n + 3) → Fin (n + 2) → Bool}
    {name : Fin (n + 3) → P} {aim : P → M} {Z : T → PlatesOnRods.Puzzle P} {B : T → Hidden P M O}
    (box : ∀ t, Becomes law (σ t) name (Z t))
    (fit : ∀ t m p q, (B t).go m p = some q ↔ (Z t).move p q ∧ aim q = m) :
    Copies (covered law σ name aim) (family B) fun x => (x.2, OneLatch.place name x.1) where
  shows := fun (t, p) => by
    obtain ⟨a, ha, e⟩ := (box t).shows p
    exact ⟨(a, t), ha, by rw [e]⟩
  grants m x y hx := fun ⟨r, e, g⟩ => by
    have hy : Ready (σ x.2) y.1 := run_ready kept r hx
    have route := ((box x.2).same 1 _ _ hx hy).1 r
    have step : (Z x.2).move (OneLatch.place name x.1) (OneLatch.place name y.1) := by
      cases route with
      | move r s => cases r; exact s
    refine ⟨by show Ready (σ y.2) y.1; rw [e]; exact hy, ?_⟩
    show ((B x.2).go m _).map _ = _
    rw [(fit _ _ _ _).2 ⟨step, g⟩, e]; rfl
  able m x s hx h := by
    have h : ((B x.2).go m (OneLatch.place name x.1)).map (fun q => (x.2, q)) = some s := h
    cases e : (B x.2).go m (OneLatch.place name x.1) with
    | none => rw [e] at h; exact Option.noConfusion h
    | some q =>
      obtain ⟨step, g⟩ := (fit _ _ _ _).1 e
      obtain ⟨b, hb, eb⟩ := (box x.2).shows q
      refine ⟨(b, x.2), ((box x.2).same 1 _ _ hx hb).2 ?_, rfl, by show aim _ = m; rw [eb, g]⟩
      rw [eb]
      exact .move .stay step
  idles x y hx := fun ⟨r, e⟩ => by
    have hy : Ready (σ x.2) y.1 := run_ready kept r hx
    have route := ((box x.2).same 0 _ _ hx hy).1 r
    have same : OneLatch.place name y.1 = OneLatch.place name x.1 := by
      generalize OneLatch.place name y.1 = q at route
      cases route; rfl
    exact ⟨by show Ready (σ y.2) y.1; rw [e]; exact hy, by rw [e, same]⟩
  rests x _ := ⟨.stay, rfl⟩

/-- The setting of the switches: for every position `u` and every other position one switch. -/
abbrev Table (n : Nat) := Fin (n + 3) → Fin (n + 2) → Bool

/-- The puzzle that a setting stands for. -/
def puzzleOf (σ : Table n) : PlatesOnRods.Puzzle (Fin (n + 3)) where
  move u v := u ≠ v ∧ Linked σ u v
  changes _ h := h.1 rfl

theorem code_table (σ : Table n) : OneLatch.code id (puzzleOf σ) = σ := by
  funext u i
  have link : Linked σ u (other u i) ↔ σ u i = true :=
    ⟨fun h => h i rfl, fun h j e => by rw [other_inj e]; exact h⟩
  have ne : u ≠ other u i := fun e => other_ne u i e.symm
  refine bool_eq ?_
  unfold OneLatch.code
  rw [decide_eq_true_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact absurd h ne
    · exact link.1 h.2
  · intro h; exact .inr ⟨ne, link.2 h⟩

theorem asks_family (rel : T → P → P → Prop) :
    asks rel = family fun t => ⟨fun q p => ((asks rel).go q (t, p)).map Prod.snd, id⟩ := by
  unfold family
  have g : (asks rel).go = fun m s =>
      (((asks rel).go m (s.1, s.2)).map Prod.snd).map fun q => (s.1, q) := by
    funext m s
    cases h : (asks rel).go m s with
    | none => rfl
    | some s' => rw [(asks_some (t := s.1) (p := s.2)).1 h |>.2]; rfl
  exact congrArg (fun g => Hidden.mk g (asks rel).see) g

/-- **One box hides every set of rules.** Cover the switches of the box of `OneLatch.lean` for
N = n + 3 positions. Ask for a position, and the box goes there exactly when the switches allow the
step. So the box is the puzzle with hidden rules, for all settings at once. -/
theorem hidden_box (n : Nat) {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) (latch : ∀ s t, law s t → Latch s t) :
    Copies (covered law (fun σ : Table n => σ) id id) (asks fun σ : Table n => Linked σ)
      fun x => (x.2, OneLatch.place id x.1) := by
  rw [asks_family]
  refine covered_copies (Z := puzzleOf) (fun s t h => (latch s t h).1) (fun σ => ?_) ?_
  · have h := OneLatch.latch_box wheel latch (name := id) (fun p => ⟨p, rfl⟩) (puzzleOf σ)
    rwa [code_table] at h
  · intro σ q p r
    show ((asks _).go q (σ, p)).map Prod.snd = some r ↔ _
    constructor
    · intro h
      cases e : (asks fun σ : Table n => Linked σ).go q (σ, p) with
      | none => rw [e] at h; exact Option.noConfusion h
      | some s =>
        rw [e] at h
        obtain ⟨a, rfl⟩ := asks_some.1 e
        cases h
        exact ⟨a, rfl⟩
    · intro ⟨a, e⟩
      have e : r = q := e
      subst e
      rw [asks_some.2 ⟨a, rfl⟩]; rfl

/-- **A covered dial in a solid box.** `H t` is any family of puzzles with hidden states `S` and
pushes `N`. The box of `OneLatch.lean` for as many positions as there are pairs of a state and a
place of the handle is the dial of `H t`, for all `t` at once. -/
theorem dial_box {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) (latch : ∀ s t, law s t → Latch s t)
    {name : Fin (n + 3) → S × Option N} (onto : ∀ p, ∃ u, name u = p) (H : T → Hidden S N O) :
    ∃ σ : T → Table n, Copies (covered law σ name Prod.snd) (family fun t => dial (H t))
      fun x => (x.2, OneLatch.place name x.1) := by
  let Z : T → PlatesOnRods.Puzzle (S × Option N) := fun t =>
    ⟨fun p q => (dial (H t)).go q.2 p = some q, fun p h => by
      obtain ⟨s, h'⟩ := p
      cases h' with
      | none => exact Option.noConfusion h
      | some c => exact Option.noConfusion h⟩
  refine ⟨fun t => OneLatch.code name (Z t), covered_copies (Z := Z)
    (fun s t h => (latch s t h).1) (fun t => OneLatch.latch_box wheel latch onto (Z t)) ?_⟩
  intro t m p q
  show _ ↔ (dial (H t)).go q.2 p = some q ∧ q.2 = m
  constructor
  · intro h
    have e : q.2 = m := by
      obtain ⟨s, r⟩ := p
      cases r <;> cases m
      · exact Option.noConfusion h
      · have h : ((H t).go _ s).map _ = some q := h
        cases e : (H t).go _ s with
        | none => rw [e] at h; exact Option.noConfusion h
        | some _ => rw [e] at h; cases h; rfl
      · cases h; rfl
      · exact Option.noConfusion h
    exact ⟨by rw [e]; exact h, e⟩
  · intro ⟨h, e⟩
    rw [← e]; exact h

/-! ### Which plates of this box tell something -/

/-- **A plate of the right row feels the steps out of the shown position.** While `u` is shown, the
plate `v` can be brought in exactly when the switches allow the step from `u` to `v`. No step has to
be made for this. -/
theorem right_tells {σ : Table n} {u v : Fin (n + 3)} :
    (∃ s, Legal s ∧ OneLatch.Set σ s ∧ OneLatch.seen s = u ∧ s .latch = false ∧
      s (.right v) = true) ↔ Linked σ u v := by
  constructor
  · rintro ⟨s, h, hσ, rfl, out, on⟩ i hi
    rw [← hσ]
    exact h.linked _ i (h.left out) (by rw [hi]; exact on)
  · intro link
    have l := OneLatch.legal_out (q := false) (B := OneLatch.only v) (σ := σ) (u := u)
      (OneLatch.some_only v) (fun x h => by rw [OneLatch.only_iff.1 h]; exact link) (fun h => Bool.noConfusion h)
    exact ⟨_, l, fun _ _ => rfl, OneLatch.seen_out l, rfl, OneLatch.only_iff.2 rfl⟩

/-- **A plate of the left row feels the steps into the shown position.** While `v` is shown, the
plate `u` can be brought in exactly when the switches allow the step from `u` to `v`. The puzzle
itself never shows this. -/
theorem left_tells {σ : Table n} {u v : Fin (n + 3)} (ne : u ≠ v) :
    (∃ s, Legal s ∧ OneLatch.Set σ s ∧ OneLatch.seen s = v ∧ s (.left u) = true) ↔ Linked σ u v := by
  constructor
  · rintro ⟨s, h, hσ, rfl, on⟩ i hi
    rw [← hσ]
    cases c : s .latch with
    | false => exact absurd ((h.left_iff c u).1 on) ne
    | true => exact h.linked _ i on (by rw [hi]; exact h.right c)
  · intro link
    have l := OneLatch.legal_in (q := false) (A := OneLatch.only u) (σ := σ) (v := v)
      (OneLatch.some_only u) (fun x h => by rw [OneLatch.only_iff.1 h]; exact link)
      (fun h => Bool.noConfusion h)
    exact ⟨_, l, fun _ _ => rfl, OneLatch.seen_in l, OneLatch.only_iff.2 rfl⟩

/-- **Latch and button tell nothing.** In every setting and at every position both can stand in and
out in all four ways. -/
theorem latch_silent (σ : Table n) (u : Fin (n + 3)) (p q : Bool) :
    ∃ s, Legal s ∧ OneLatch.Set σ s ∧ OneLatch.seen s = u ∧ s .latch = p ∧ s .button = q := by
  cases p with
  | false =>
    have l := OneLatch.legal_out (q := q) (B := OneLatch.only u) (σ := σ) (u := u)
      (OneLatch.some_only u) (fun x h => by rw [OneLatch.only_iff.1 h]; exact OneLatch.linked_self σ u)
      (fun _ x h => OneLatch.only_iff.1 h)
    exact ⟨_, l, fun _ _ => rfl, OneLatch.seen_out l, rfl, rfl⟩
  | true =>
    have l := OneLatch.legal_in (q := q) (A := OneLatch.only u) (σ := σ) (v := u)
      (OneLatch.some_only u) (fun x h => by rw [OneLatch.only_iff.1 h]; exact OneLatch.linked_self σ u)
      (fun _ => OneLatch.only_iff.2 rfl)
    exact ⟨_, l, fun _ _ => rfl, OneLatch.seen_in l, rfl, rfl⟩

/-- All states with the same setting and the same shown position are joined by motions that change
nothing that is shown. So the plates in the last three theorems really get there, if nothing jams. -/
theorem quiet_motion {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) (latch : ∀ s t, law s t → Latch s t) {σ : Table n}
    {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t) (sσ : OneLatch.Set σ s)
    (tσ : OneLatch.Set σ t) (e : OneLatch.seen t = OneLatch.seen s) :
    Run (OneLatch.Moves law Legal) (OneLatch.reading id) s 0 t := by
  rw [← code_table σ] at sσ tσ
  refine (OneLatch.latch_plays wheel latch (name := id) (fun p => ⟨p, rfl⟩) (puzzleOf σ) hs ht sσ tσ
    0).2 ?_
  show PlatesOnRods.Puzzle.Route _ (OneLatch.seen s) 0 (OneLatch.seen t)
  rw [e]; exact .stay

end solid
end HiddenBox
