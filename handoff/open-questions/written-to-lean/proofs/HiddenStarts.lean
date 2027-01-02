-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A player who sees only a reading of a machine with hidden states.

A machine is in a state that the player cannot see. The player sees a reading of it. In every round
a keeper makes a request, and the player answers with one command. The command must work in the
state in which the machine is, and the next reading must be one that the request allows. Then the
next round begins. A command that is blocked, or that may give a wrong reading, loses. The player
knows the rules, but of the start only that it lies in a given set of states.

What the definitions mean:

* `Game` holds the rules. A command may have several possible results, and a request may allow
  several readings.
* `Strategy` is a prescription: it gives a command for the whole visible history (readings, requests
  and own commands) and the new request. It never sees the state.
* `Wins s B`: from every state of `B`, after every play that can occur, the next command of `s`
  answers every request that may come.
* `Fiber o` is the set of all states with the reading `o`. `known B h` is the set of states in which
  the machine can be after the history `h`, if it started in `B` (`known_iff` proves this).
* `Winning` is the greatest family of nonempty sets of states with these properties: each set has one
  reading, and for every request there one command works in the whole set and leads to sets of the
  family, whatever reading comes next.
* `Star` is the condition (★) of the note: for every reading and every request at it, one command
  works in all states with this reading.
* `NoMerge`: no command takes two states with the same reading to the same result. All partial
  injections are of this kind (`Game.Injections.noMerge`).

Main theorems for all machines, also infinite ones:

* `greatest`: `Winning` has the properties of the family and contains every such family.
* `wins_iff`: some prescription wins from a nonempty set with one reading exactly if the set belongs
  to `Winning`.
* `subset`: every nonempty part of a winning set is a winning set.
* `memory`: one rule that looks only at the set of possible states and the request wins from every
  winning set.
* `every_keeper`, `endless`: a prescription wins exactly if no keeper, by whatever rule he chooses
  the requests, can make it fail. Then play goes on forever.
* `resume_iff`, `reading_rule`: one prescription wins from every reading exactly if (★) holds, and
  then a rule that looks only at the present reading and request is enough.
* `foresight`: if every request fixes the next reading, it does not help to know all requests in
  advance.

Main theorems for finitely many states and commands that never merge two states with the same
reading. In all but the last, every request fixes the next reading.

* `cycle_sizes`, `equal_sizes`: under (★), readings that can be reached from each other have equally
  many states.
* `onto`, `whole_fibers`: then every command that works on a whole fiber maps it one-to-one onto the
  next fiber, and in every winning play from a whole fiber the possible states are always a whole
  fiber.
* `home_smallest`: if the player wins from the whole fiber of a home reading, every reading that can
  be reached from home has at least as many states as home.
* `home_iff`: if all readings have equally many states, winning from home is the same as (★).
* `silent_star`, `silent_resume`: (★) does not change if a request may be met by a finite word of
  commands that keep the reading until the last one.

Known and unknown starts:

* `second_press`: a machine with four states and two commands. Every known start wins, and one first
  command is safe for both home states, but the unknown start loses.
* `three_states`: this cannot happen with at most three states if every request fixes the next
  reading. `single_elsewhere` is a more general form. `free_reading` shows that the condition on the
  requests is needed.
* `cups_iff`: a machine with `k` states in which every set of fewer than `k` states wins and the set
  of all `k` does not. `one_command`: with one command there is no such gap.
* `remembering`, `silent_merging`: the equal sizes in `home_iff` and the condition on merging in
  `silent_star` are needed.

Not covered: how hard it is to decide who wins, and the game in which every hidden state has to be
back at itself when the reading is home. The note treats both on paper only. Nothing is said about
solid parts. Some theorems ask for at least one command, and `every_keeper` and `foresight` also for
at least one request at every reading, as the note does.

See research/universal/hidden_start_games.md.
-/

namespace HiddenStarts

universe u v w x

/-! ## The game -/

/-- A machine with hidden states `Q`, readings `O`, commands `C` and requests `M`.
`read q` is all that the player sees of the state `q`. `goes c q p` says that `p` is a possible
result of the command `c` in the state `q`. If there is none, `c` is blocked at `q`. At the
reading `o` the keeper may make the requests `m` with `asks o m`. The next reading must then be
one of the `p` with `allows o m p`. -/
structure Game (Q : Type u) (O : Type v) (C : Type w) (M : Type x) where
  read : Q → O
  goes : C → Q → Q → Prop
  asks : O → M → Prop
  allows : O → M → O → Prop

/-- What the player has seen and done: the first reading, and then for every round the request,
the own command and the new reading. -/
inductive History (O : Type v) (C : Type w) (M : Type x) where
  | start (o : O)
  | round (h : History O C M) (m : M) (c : C) (o : O)

/-- The last reading. -/
def History.now {O : Type v} {C : Type w} {M : Type x} : History O C M → O
  | .start o => o
  | .round _ _ _ o => o

/-- The number of finished rounds. -/
def History.rounds {O : Type v} {C : Type w} {M : Type x} : History O C M → Nat
  | .start _ => 0
  | .round h _ _ _ => h.rounds + 1

/-- A prescription: a command for every history and every new request. -/
abbrev Strategy (O : Type v) (C : Type w) (M : Type x) := History O C M → M → C

variable {Q : Type u} {O : Type v} {C : Type w} {M : Type x} (G : Game Q O C M)

namespace Game

/-- The command `c` answers the request `m` in the state `q`: it is not blocked, and every possible
result has an allowed reading. -/
def Answers (c : C) (m : M) (q : Q) : Prop :=
  (∃ p, G.goes c q p) ∧ ∀ p, G.goes c q p → G.allows (G.read q) m (G.read p)

/-- The command `c` answers the request `m` in every state of `B`. -/
def Legal (c : C) (m : M) (B : Q → Prop) : Prop := ∀ q, B q → G.Answers c m q

/-- All states with the reading `o`. -/
def Fiber (o : O) : Q → Prop := fun q => G.read q = o

/-- All results with the reading `o` of the command `c` in the states of `B`. -/
def after (c : C) (B : Q → Prop) (o : O) : Q → Prop :=
  fun p => G.read p = o ∧ ∃ q, B q ∧ G.goes c q p

/-- `G.Run s a h q`: the machine started in the state `a`, the player follows `s`, the history so
far is `h`, and the machine is now in the state `q`. -/
inductive Run (s : Strategy O C M) (a : Q) : History O C M → Q → Prop
  | start : Run s a (.start (G.read a)) a
  | round {h q m p} : Run s a h q → G.asks (G.read q) m → G.goes (s h m) q p →
      Run s a (.round h m (s h m) (G.read p)) p

/-- The prescription `s` wins from `B`: whatever state of `B` the machine starts in, whatever is
asked and whatever the commands result in, the next command of `s` always answers the request. -/
def Wins (s : Strategy O C M) (B : Q → Prop) : Prop :=
  ∀ a, B a → ∀ h q, G.Run s a h q → ∀ m, G.asks (G.read q) m → G.Answers (s h m) m q

/-- What the greatest family asks of a family `F` of sets of states. Every member is nonempty and
has one reading, and for every request at this reading one command is legal on the whole member
and leads to members again, whatever reading comes next. -/
def Closed (F : (Q → Prop) → Prop) : Prop :=
  ∀ B, F B → (∃ q, B q) ∧ ∃ o, (∀ q, B q → G.read q = o) ∧ ∀ m, G.asks o m →
    ∃ c, G.Legal c m B ∧ ∀ p, (∃ q, G.after c B p q) → F (G.after c B p)

/-- The greatest such family. -/
def Winning (B : Q → Prop) : Prop := ∃ F, G.Closed F ∧ F B

/-- The states in which the machine can be after the history `h`, if it started in `B`. -/
def known (B : Q → Prop) : History O C M → Q → Prop
  | .start _ => B
  | .round h _ c o => G.after c (known B h) o

end Game

variable {G}

/-! ## The greatest family -/

/-- `Winning` is such a family, and it contains every such family. -/
theorem greatest : G.Closed G.Winning ∧ ∀ F, G.Closed F → ∀ B, F B → G.Winning B := by
  refine ⟨?_, fun F h B b => ⟨F,h,b⟩⟩
  rintro B ⟨F,h,b⟩
  obtain ⟨ne,o,one,ans⟩ := h B b
  refine ⟨ne,o,one,fun m hm => ?_⟩
  obtain ⟨c,l,next⟩ := ans m hm
  exact ⟨c,l,fun p hp => ⟨F,h,next p hp⟩⟩

theorem Game.Legal.sub {c : C} {m : M} {A B : Q → Prop} (l : G.Legal c m B)
    (sub : ∀ q, A q → B q) : G.Legal c m A := fun q a => l q (sub q a)

theorem after_sub {c : C} {A B : Q → Prop} (sub : ∀ q, A q → B q) (o : O) :
    ∀ q, G.after c A o q → G.after c B o q :=
  fun _ ⟨r,q,a,g⟩ => ⟨r,q,sub q a,g⟩

/-- Every nonempty part of a winning set is a winning set. -/
theorem subset {A B : Q → Prop} (win : G.Winning B) (sub : ∀ q, A q → B q) (ne : ∃ q, A q) :
    G.Winning A := by
  refine ⟨fun A => (∃ q, A q) ∧ ∃ B, G.Winning B ∧ ∀ q, A q → B q, ?_, ne, B, win, sub⟩
  rintro A ⟨ne,B,win,sub⟩
  obtain ⟨_,o,one,ans⟩ := greatest.1 B win
  refine ⟨ne,o,fun q a => one q (sub q a),fun m hm => ?_⟩
  obtain ⟨c,l,next⟩ := ans m hm
  refine ⟨c,l.sub sub,fun p hp => ⟨hp,_,next p ?_,after_sub sub p⟩⟩
  obtain ⟨q,hq⟩ := hp
  exact ⟨q,after_sub sub p q hq⟩

/-! ## Possible states -/

theorem run_now {s : Strategy O C M} {a : Q} {h : History O C M} {q : Q} (r : G.Run s a h q) :
    G.read q = h.now := by cases r <;> rfl

theorem known_now {B : Q → Prop} {o : O} (one : ∀ q, B q → G.read q = o) {s : Strategy O C M}
    {a : Q} (ha : B a) {h : History O C M} {q : Q} (r : G.Run s a h q) :
    ∀ p, G.known B h p → G.read p = h.now := by
  cases r with
  | start => exact fun p hp => (one p hp).trans (one a ha).symm
  | round => exact fun p hp => hp.1

/-- `known` is what its description says. After a history that can occur, a state belongs to it
exactly if the machine can be in this state after the same history. So the player, who sees only the
history, cannot tell these states apart. -/
theorem known_iff {B : Q → Prop} {o : O} (one : ∀ q, B q → G.read q = o) {s : Strategy O C M}
    {a : Q} (ha : B a) {h : History O C M} {q : Q} (r : G.Run s a h q) (p : Q) :
    G.known B h p ↔ ∃ b, B b ∧ G.Run s b h p := by
  induction r generalizing p with
  | start =>
    constructor
    · intro hp
      refine ⟨p,hp,?_⟩
      rw [(one a ha).trans (one p hp).symm]
      exact .start
    · rintro ⟨b,hb,r⟩
      generalize e : History.start (G.read a) = k at r
      cases r with
      | start => exact hb
      | round => cases e
  | @round h q m t r asked _ ih =>
    constructor
    · rintro ⟨e,z,hz,g⟩
      obtain ⟨b,hb,rb⟩ := (ih z).1 hz
      refine ⟨b,hb,?_⟩
      rw [← e]
      refine .round rb ?_ g
      rw [run_now rb, ← run_now r]
      exact asked
    · rintro ⟨b,hb,rb⟩
      generalize e : History.round h m (s h m) (G.read t) = k at rb
      cases rb with
      | start => cases e
      | round rb _ g =>
        injection e with e1 e2 _ e4
        subst e1 e2
        exact ⟨e4.symm ▸ rfl,_,(ih _).2 ⟨b,hb,rb⟩,g⟩

/-- A prescription that wins from `B` keeps the set of possible states in the greatest family. -/
theorem stays {B : Q → Prop} {o : O} (one : ∀ q, B q → G.read q = o) {s : Strategy O C M}
    (win : G.Wins s B) {a : Q} (ha : B a) {h : History O C M} {q : Q} (r : G.Run s a h q) :
    G.Winning (G.known B h) := by
  refine ⟨fun A => ∃ a h q, B a ∧ G.Run s a h q ∧ A = G.known B h, ?_, a, h, q, ha, r, rfl⟩
  rintro _ ⟨a,h,q,ha,r,rfl⟩
  have info := known_iff one ha r
  refine ⟨⟨q,(info q).2 ⟨a,ha,r⟩⟩,h.now,known_now one ha r,fun m hm => ⟨s h m,?_,?_⟩⟩
  · intro p hp
    obtain ⟨b,hb,rb⟩ := (info p).1 hp
    exact win b hb h p rb m (by rw [run_now rb]; exact hm)
  · rintro o' ⟨p,e,z,hz,g⟩
    obtain ⟨b,hb,rb⟩ := (info z).1 hz
    refine ⟨b,.round h m (s h m) o',p,hb,?_,rfl⟩
    rw [← e]
    exact .round rb (by rw [run_now rb]; exact hm) g

/-- **Only the set of possible states has to be remembered.** One rule `f` chooses a command from
the current set of possible states and the request. It wins from every winning set. -/
theorem memory [Nonempty C] : ∃ f : (Q → Prop) → M → C, ∀ B, G.Winning B →
    G.Wins (fun h m => f (G.known B h) m) B := by
  have pick (B : Q → Prop) (m : M) : ∃ c, ∀ o, G.Winning B → (∀ q, B q → G.read q = o) →
      G.asks o m → G.Legal c m B ∧ ∀ p, (∃ q, G.after c B p q) → G.Winning (G.after c B p) := by
    by_cases h : ∃ o, G.Winning B ∧ (∀ q, B q → G.read q = o) ∧ G.asks o m
    · obtain ⟨o,win,one,ask⟩ := h
      obtain ⟨⟨q,hq⟩,o',one',ans⟩ := greatest.1 B win
      obtain ⟨c,hc⟩ := ans m (by rw [← one' q hq, one q hq]; exact ask)
      exact ⟨c,fun _ _ _ _ => hc⟩
    · exact ⟨Classical.choice inferInstance,fun o a b c => absurd ⟨o,a,b,c⟩ h⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice fun B => Classical.axiomOfChoice (pick B)
  refine ⟨f,fun B win a ha h q r => ?_⟩
  have main : G.Winning (G.known B h) ∧ G.known B h q := by
    induction r with
    | start => exact ⟨win,ha⟩
    | @round h q m p _ ask go ih =>
      obtain ⟨_,o,one,_⟩ := greatest.1 _ ih.1
      have k : G.known B (.round h m (f (G.known B h) m) (G.read p)) p := ⟨rfl,q,ih.2,go⟩
      exact ⟨(hf _ m o ih.1 one (by rw [← one q ih.2]; exact ask)).2 _ ⟨p,k⟩,k⟩
  intro m ask
  obtain ⟨_,o,one,_⟩ := greatest.1 _ main.1
  exact (hf _ m o main.1 one (by rw [← one q main.2]; exact ask)).1 q main.2

/-- **The winning sets.** Take a nonempty set `B` of states with one common reading. Some
prescription wins from `B` exactly if `B` belongs to the greatest family. -/
theorem wins_iff [Nonempty C] {B : Q → Prop} {o : O} (ne : ∃ q, B q)
    (one : ∀ q, B q → G.read q = o) : (∃ s, G.Wins s B) ↔ G.Winning B := by
  constructor
  · rintro ⟨s,win⟩
    obtain ⟨q,hq⟩ := ne
    exact stays one win hq .start
  · intro win
    obtain ⟨f,hf⟩ := memory (G := G)
    exact ⟨_,hf B win⟩

/-- If a request fixes the next reading, the player learns nothing from it: the results of a legal
command have one reading, and the new set of possible states is the set of all results. -/
theorem nothing_learned {B : Q → Prop} {o p : O} {m : M} {c : C}
    (one : ∀ q, B q → G.read q = o) (fixed : ∀ r, G.allows o m r → r = p) (l : G.Legal c m B) (t : Q) :
    G.after c B p t ↔ ∃ q, B q ∧ G.goes c q t :=
  ⟨fun h => h.2, fun ⟨q,hq,g⟩ => ⟨fixed _ (one q hq ▸ (l q hq).2 t g),q,hq,g⟩⟩

/-! ## Endless play -/

/-- The requests in the history are those of the keeper `k`, who may look at the history. -/
def History.By (k : History O C M → M) : History O C M → Prop
  | .start _ => True
  | .round h m _ _ => h.By k ∧ m = k h

/-- The keeper `k` only makes requests that are allowed. -/
def Game.Honest (G : Game Q O C M) (k : History O C M → M) : Prop := ∀ h, G.asks h.now (k h)

/-- A keeper who makes the requests of `h`, then asks `m`, and else does what `k` does. -/
noncomputable def History.lead (k : History O C M → M) : History O C M → M → History O C M → M
  | .start o, m => fun g => open Classical in if g = .start o then m else k g
  | .round h n c o, m => fun g => open Classical in
      if g = .round h n c o then m else History.lead k h n g

theorem lead_here (k : History O C M → M) (h : History O C M) (m : M) : h.lead k m h = m := by
  cases h <;> exact if_pos rfl

theorem lead_old (k : History O C M → M) {h g : History O C M} (le : g.rounds ≤ h.rounds)
    {n : M} (c : C) (o : O) (m : M) : (History.round h n c o).lead k m g = h.lead k n g := by
  refine if_neg fun e => ?_
  rw [e] at le
  exact absurd le (Nat.not_succ_le_self _)

theorem by_same {k j : History O C M → M} : ∀ h : History O C M,
    (∀ g, g.rounds < h.rounds → k g = j g) → h.By j → h.By k
  | .start _, _, _ => trivial
  | .round h _ _ _, e, b =>
    ⟨by_same h (fun g l => e g (Nat.lt_succ_of_lt l)) b.1,b.2.trans (e h (Nat.lt_succ_self _)).symm⟩

theorem lead_by (k : History O C M → M) : ∀ (h : History O C M) (m : M), h.By (h.lead k m)
  | .start _, _ => trivial
  | .round h n c o, m => by
    refine ⟨by_same h (fun g l => lead_old k (Nat.le_of_lt l) c o m) (lead_by k h n),?_⟩
    rw [lead_old k (Nat.le_refl _) c o m, lead_here]

theorem lead_honest {k : History O C M → M} (honest : G.Honest k) {s : Strategy O C M} {a q : Q}
    {h : History O C M} (r : G.Run s a h q) (m : M) (ask : G.asks h.now m) :
    G.Honest (h.lead k m) := by
  induction r generalizing m with
  | start =>
    intro g
    unfold History.lead
    split
    · next e => rw [e]; exact ask
    · exact honest g
  | round r old _ ih =>
    intro g
    unfold History.lead
    split
    · next e => rw [e]; exact ask
    · exact ih _ (run_now r ▸ old) g

/-- A prescription wins exactly if it is never stuck against any keeper, who may choose the
requests by any rule. Every reading needs at least one request. -/
theorem every_keeper (live : ∀ o, ∃ m, G.asks o m) (s : Strategy O C M) (B : Q → Prop) :
    G.Wins s B ↔ ∀ k, G.Honest k → ∀ a, B a → ∀ h q, G.Run s a h q → h.By k →
      G.Answers (s h (k h)) (k h) q := by
  constructor
  · exact fun win k honest a ha h q r _ => win a ha h q r _ (run_now r ▸ honest h)
  · intro all a ha h q r m ask
    obtain ⟨d,hd⟩ := Classical.axiomOfChoice live
    have := all (h.lead (fun g => d g.now) m)
      (lead_honest (fun g => hd g.now) r m (run_now r ▸ ask)) a ha h q r (lead_by _ h m)
    rwa [lead_here] at this

/-- Play goes on forever. If `s` wins from `B`, then from every state of `B` and against every
keeper there is an endless play in which every command answers the request. -/
theorem endless {s : Strategy O C M} {B : Q → Prop} (win : G.Wins s B) {k : History O C M → M}
    (honest : G.Honest k) {a : Q} (ha : B a) :
    ∃ (q : Nat → Q) (h : Nat → History O C M), q 0 = a ∧ h 0 = .start (G.read a) ∧ ∀ i,
      G.Run s a (h i) (q i) ∧ G.Answers (s (h i) (k (h i))) (k (h i)) (q i) ∧
      G.goes (s (h i) (k (h i))) (q i) (q (i+1)) ∧
      h (i+1) = .round (h i) (k (h i)) (s (h i) (k (h i))) (G.read (q (i+1))) := by
  have step (x : {x : History O C M × Q // G.Run s a x.1 x.2}) :
      ∃ p, G.goes (s x.1.1 (k x.1.1)) x.1.2 p :=
    (win a ha _ _ x.2 _ (run_now x.2 ▸ honest x.1.1)).1
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice step
  let play : Nat → {x : History O C M × Q // G.Run s a x.1 x.2} := fun i =>
    Nat.rec ⟨(.start (G.read a),a),.start⟩
      (fun _ x => ⟨(.round x.1.1 (k x.1.1) (s x.1.1 (k x.1.1)) (G.read (f x)),f x),
        .round x.2 (run_now x.2 ▸ honest x.1.1) (hf x)⟩) i
  exact ⟨fun i => (play i).1.2,fun i => (play i).1.1,rfl,rfl,fun i =>
    ⟨(play i).2,win a ha _ _ (play i).2 _ (run_now (play i).2 ▸ honest _),hf (play i),rfl⟩⟩

/-! ## Start at any reading -/

/-- The condition (★): for every reading and every request at it, one command answers the request in
every state with this reading. -/
def Game.Star (G : Game Q O C M) : Prop := ∀ o m, G.asks o m → ∃ c, G.Legal c m (G.Fiber o)

/-- Under (★) one rule that looks only at the present reading and request wins from every reading. -/
theorem reading_rule [Nonempty C] (star : G.Star) :
    ∃ f : O → M → C, ∀ o, G.Wins (fun h m => f h.now m) (G.Fiber o) := by
  have pick (o : O) (m : M) : ∃ c, G.asks o m → G.Legal c m (G.Fiber o) := by
    by_cases ask : G.asks o m
    · obtain ⟨c,l⟩ := star o m ask
      exact ⟨c,fun _ => l⟩
    · exact ⟨Classical.choice inferInstance,fun k => absurd k ask⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice fun o => Classical.axiomOfChoice (pick o)
  exact ⟨f,fun o a _ h q r m ask => hf _ m (run_now r ▸ ask) q (run_now r)⟩

/-- **Start at any reading.** One prescription wins from every reading, whatever state with this
reading the machine is in, exactly if (★) holds. -/
theorem resume_iff [Nonempty C] : (∃ s, ∀ o, G.Wins s (G.Fiber o)) ↔ G.Star := by
  constructor
  · rintro ⟨s,win⟩ o m ask
    refine ⟨s (.start o) m,fun q hq => ?_⟩
    have := win o q hq (.start (G.read q)) q .start m (by rw [show G.read q = o from hq]; exact ask)
    rwa [show G.read q = o from hq] at this
  · intro star
    obtain ⟨f,hf⟩ := reading_rule star
    exact ⟨_,hf⟩

/-- A request fixes the next reading. -/
def Game.Fixed (G : Game Q O C M) : Prop :=
  ∀ o m p r, G.asks o m → G.allows o m p → G.allows o m r → p = r

/-- From the reading `o` the endless list of requests `ms` may be made, and it leads through the
readings `os`. -/
def Game.Schedule (G : Game Q O C M) (o : O) (os : Nat → O) (ms : Nat → M) : Prop :=
  os 0 = o ∧ ∀ i, G.asks (os i) (ms i) ∧ G.allows (os i) (ms i) (os (i+1))

/-- The requests so far are the first ones of the list `ms`. -/
def History.On (ms : Nat → M) : History O C M → Prop
  | .start _ => True
  | .round h m _ _ => h.On ms ∧ m = ms h.rounds

/-- The prescription `s` wins from `B` if the keeper makes the requests of the list `ms`. -/
def Game.WinsOn (G : Game Q O C M) (ms : Nat → M) (s : Strategy O C M) (B : Q → Prop) : Prop :=
  ∀ a, B a → ∀ h q, G.Run s a h q → h.On ms → G.Answers (s h (ms h.rounds)) (ms h.rounds) q

/-- **Advance knowledge does not help.** Let every request fix the next reading, and let there be a
request at every reading and a reading allowed after every request. Suppose the player is told the
whole endless list of requests before the start and may choose the prescription for this list. Even
this is possible from all readings only if (★) holds. -/
theorem foresight [Nonempty C] (fixed : G.Fixed) (live : ∀ o, ∃ m, G.asks o m)
    (next : ∀ o m, G.asks o m → ∃ p, G.allows o m p) :
    (∀ o os ms, G.Schedule o os ms → ∃ s, G.WinsOn ms s (G.Fiber o)) ↔ G.Star := by
  constructor
  · intro all o m ask
    obtain ⟨d,hd⟩ := Classical.axiomOfChoice live
    have next' (x : {x : O × M // G.asks x.1 x.2}) : ∃ p, G.allows x.1.1 x.1.2 p := next _ _ x.2
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice next'
    let path : Nat → {x : O × M // G.asks x.1 x.2} := fun i =>
      Nat.rec ⟨(o,m),ask⟩ (fun _ x => ⟨(f x,d (f x)),hd (f x)⟩) i
    obtain ⟨s,win⟩ := all o (fun i => (path i).1.1) (fun i => (path i).1.2)
      ⟨rfl,fun i => ⟨(path i).2,hf (path i)⟩⟩
    refine ⟨s (.start o) m,fun q hq => ?_⟩
    have := win q hq (.start (G.read q)) q .start trivial
    rwa [show G.read q = o from hq] at this
  · intro star o os ms sch
    obtain ⟨f,hf⟩ := reading_rule star
    refine ⟨fun h m => f h.now m,fun a ha h q r on => ?_⟩
    have at_ : G.read q = os h.rounds := by
      induction r with
      | start => exact (show G.read a = o from ha).trans sch.1.symm
      | @round h q m p r ask go ih =>
        have e := ih on.1
        have ans := (hf o a ha h q r m ask).2 p go
        rw [e, on.2] at ans
        rw [e, on.2] at ask
        exact fixed _ _ _ _ ask ans (sch.2 h.rounds).2
    exact hf o a ha h q r _ (by rw [at_]; exact (sch.2 h.rounds).1)

/-! ## Sizes -/

/-- `Q` has finitely many elements: some list contains them all. -/
def Listed (Q : Type u) : Prop := ∃ l : List Q, ∀ q, q ∈ l

/-- The set `B` has exactly `n` elements. -/
def Size (B : Q → Prop) (n : Nat) : Prop := ∃ l : List Q, l.Nodup ∧ l.length = n ∧ ∀ q, q ∈ l ↔ B q

theorem shorter : ∀ {l k : List Q}, l.Nodup → (∀ q, q ∈ l → q ∈ k) → l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a::l, k, nd, sub => by
    letI : DecidableEq Q := fun a b => Classical.propDecidable _
    obtain ⟨na,nd⟩ := List.nodup_cons.1 nd
    have := shorter (k := k.erase a) nd fun q hq =>
      (List.mem_erase_of_ne fun e : q = a => na (e ▸ hq)).2 (sub q (List.mem_cons_of_mem _ hq))
    have ha := sub a (List.mem_cons_self _ _)
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem fills {l k : List Q} (nd : l.Nodup) (sub : ∀ q, q ∈ l → q ∈ k) (le : k.length ≤ l.length)
    (q : Q) (hq : q ∈ k) : q ∈ l := by
  apply Classical.byContradiction
  intro no
  have := shorter (l := q::l) (k := k) (List.nodup_cons.2 ⟨no,nd⟩) fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hq
    · exact sub p hp
  simp only [List.length_cons] at this
  omega

theorem has_size (fin : Listed Q) (B : Q → Prop) : ∃ n, Size B n := by
  obtain ⟨l,all⟩ := fin
  have main : ∀ l : List Q, ∃ k : List Q, k.Nodup ∧ ∀ q, q ∈ k ↔ q ∈ l ∧ B q := by
    intro l
    induction l with
    | nil => exact ⟨[],List.nodup_nil,fun q => by simp⟩
    | cons a l ih =>
      obtain ⟨k,nd,hk⟩ := ih
      by_cases h : B a ∧ a ∉ k
      · refine ⟨a::k,List.nodup_cons.2 ⟨h.2,nd⟩,fun q => ?_⟩
        rw [List.mem_cons, List.mem_cons, hk]
        constructor
        · rintro (rfl | ⟨a,b⟩)
          · exact ⟨.inl rfl,h.1⟩
          · exact ⟨.inr a,b⟩
        · rintro ⟨rfl | a,b⟩
          · exact .inl rfl
          · exact .inr ⟨a,b⟩
      · refine ⟨k,nd,fun q => ?_⟩
        rw [List.mem_cons, hk]
        constructor
        · rintro ⟨a,b⟩
          exact ⟨.inr a,b⟩
        · rintro ⟨rfl | a,b⟩
          · exact (hk _).1 (Classical.byContradiction fun no => h ⟨b,no⟩)
          · exact ⟨a,b⟩
  obtain ⟨k,nd,hk⟩ := main l
  exact ⟨_,k,nd,rfl,fun q => (hk q).trans ⟨fun h => h.2,fun h => ⟨all q,h⟩⟩⟩

theorem Size.le {A B : Q → Prop} {a b : Nat} (sa : Size A a) (sb : Size B b)
    (sub : ∀ q, A q → B q) : a ≤ b := by
  obtain ⟨l,nd,rfl,hl⟩ := sa
  obtain ⟨k,_,rfl,hk⟩ := sb
  exact shorter nd fun q hq => (hk q).2 (sub q ((hl q).1 hq))

/-- The size of a set is well defined. -/
theorem Size.unique {A : Q → Prop} {a b : Nat} (sa : Size A a) (sb : Size A b) : a = b :=
  Nat.le_antisymm (sa.le sb fun _ h => h) (sb.le sa fun _ h => h)

theorem Size.full {A B : Q → Prop} {a b : Nat} (sa : Size A a) (sb : Size B b)
    (sub : ∀ q, A q → B q) (le : b ≤ a) (q : Q) (hq : B q) : A q := by
  obtain ⟨l,nd,rfl,hl⟩ := sa
  obtain ⟨k,_,rfl,hk⟩ := sb
  exact (hl q).1 (fills nd (fun q h => (hk q).2 (sub q ((hl q).1 h))) le q ((hk q).2 hq))

theorem carry {R : Q → Q → Prop} : ∀ l : List Q, l.Nodup → (∀ q, q ∈ l → ∃ p, R q p) →
    (∀ p q r, p ∈ l → q ∈ l → R p r → R q r → p = q) →
    ∃ k : List Q, k.Nodup ∧ k.length = l.length ∧ ∀ p, p ∈ k → ∃ q, q ∈ l ∧ R q p
  | [], _, _, _ => ⟨[],List.nodup_nil,rfl,fun p hp => absurd hp (List.not_mem_nil p)⟩
  | a::l, nd, tot, one => by
    obtain ⟨na,nd⟩ := List.nodup_cons.1 nd
    obtain ⟨k,nk,len,hk⟩ := carry (R := R) l nd (fun q hq => tot q (List.mem_cons_of_mem _ hq))
      fun p q r hp hq => one p q r (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq)
    obtain ⟨b,hb⟩ := tot a (List.mem_cons_self _ _)
    refine ⟨b::k,List.nodup_cons.2 ⟨fun no => ?_,nk⟩,by simp [len],fun p hp => ?_⟩
    · obtain ⟨q,hq,r⟩ := hk b no
      exact na (one a q b (List.mem_cons_self _ _) (List.mem_cons_of_mem _ hq) hb r ▸ hq)
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨a,List.mem_cons_self _ _,hb⟩
      · obtain ⟨q,hq,r⟩ := hk p hp
        exact ⟨q,List.mem_cons_of_mem _ hq,r⟩

/-- A relation that gives every element of `A` something in `B`, and never the same thing to two
elements, shows that `A` is not larger than `B`. -/
theorem Size.carry {A B : Q → Prop} {a b : Nat} (sa : Size A a) (sb : Size B b) {R : Q → Q → Prop}
    (tot : ∀ q, A q → ∃ p, B p ∧ R q p) (one : ∀ p q r, A p → A q → R p r → R q r → p = q) :
    a ≤ b ∧ (b ≤ a → ∀ p, B p → ∃ q, A q ∧ R q p) := by
  obtain ⟨l,nd,rfl,hl⟩ := sa
  obtain ⟨k,_,rfl,hk⟩ := sb
  obtain ⟨j,nj,len,hj⟩ := HiddenStarts.carry (R := fun q p => B p ∧ R q p) l nd
    (fun q hq => tot q ((hl q).1 hq))
    fun p q r hp hq x y => one p q r ((hl p).1 hp) ((hl q).1 hq) x.2 y.2
  have sub (p : Q) (hp : p ∈ j) : p ∈ k := by
    obtain ⟨_,_,b,_⟩ := hj p hp
    exact (hk p).2 b
  refine ⟨len ▸ shorter nj sub,fun le p hp => ?_⟩
  obtain ⟨q,hq,_,r⟩ := hj p (fills nj sub (by rw [len]; exact le) p ((hk p).2 hp))
  exact ⟨q,(hl q).1 hq,r⟩

/-- If in addition `B` is not larger than `A`, then the relation is one-to-one and onto. -/
theorem Size.exact {A B : Q → Prop} {n : Nat} (sa : Size A n) (sb : Size B n) {R : Q → Q → Prop}
    (tot : ∀ q, A q → ∃ p, B p ∧ R q p) (one : ∀ p q r, A p → A q → R p r → R q r → p = q) :
    (∀ p, B p → ∃ q, A q ∧ R q p) ∧ ∀ q p r, A q → B p → B r → R q p → R q r → p = r := by
  refine ⟨(sa.carry sb tot one).2 (Nat.le_refl _),fun q p r hq hp hr x y => ?_⟩
  obtain ⟨z,hz,t,e⟩ := (sa.carry sb (R := fun a b => R a b ∧ (a = q → b = p)) (fun a ha => by
    by_cases e : a = q
    · exact ⟨p,hp,e ▸ x,fun _ => rfl⟩
    · obtain ⟨b,hb,r⟩ := tot a ha
      exact ⟨b,hb,r,fun k => absurd k e⟩)
    fun a b c ha hb x y => one a b c ha hb x.1 y.1).2 (Nat.le_refl _) r hr
  exact (e (one z q r hz hq t y)).symm

/-! ## Commands that never merge two states -/

/-- No command takes two states with the same reading to the same result. -/
def Game.NoMerge (G : Game Q O C M) : Prop :=
  ∀ c p q r, G.read p = G.read q → G.goes c p r → G.goes c q r → p = q

/-- Every command is a partial injection: at most one result in every state, and never the same
result in two states. -/
def Game.Injections (G : Game Q O C M) : Prop :=
  (∀ c q p r, G.goes c q p → G.goes c q r → p = r) ∧ ∀ c p q r, G.goes c p r → G.goes c q r → p = q

theorem Game.Injections.noMerge (inj : G.Injections) : G.NoMerge :=
  fun c p q r _ a b => inj.2 c p q r a b

/-- The keeper can lead the play from the first reading to the second one. -/
inductive Game.Path (G : Game Q O C M) : O → O → Prop
  | stop (o) : Game.Path G o o
  | move {o m p r} : G.asks o m → G.allows o m p → Game.Path G p r → Game.Path G o r

/-- Every reading can be reached from every reading. -/
def Game.Strong (G : Game Q O C M) : Prop := ∀ o p, G.Path o p

theorem legal_total (fixed : G.Fixed) {o p : O} {m : M} (ask : G.asks o m) (al : G.allows o m p)
    {c : C} (l : G.Legal c m (G.Fiber o)) (q : Q) (hq : G.Fiber o q) :
    (∃ r, G.Fiber p r ∧ G.goes c q r) ∧ ∀ r, G.goes c q r → G.Fiber p r := by
  have e : G.read q = o := hq
  have ans := l q hq
  rw [Game.Answers, e] at ans
  have all (r : Q) (g : G.goes c q r) : G.Fiber p r := fixed _ _ _ _ ask (ans.2 r g) al
  obtain ⟨r,g⟩ := ans.1
  exact ⟨⟨r,all r g,g⟩,all⟩

theorem path_size (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) (star : G.Star) {o p : O}
    (path : G.Path o p) {a b : Nat} (sa : Size (G.Fiber o) a) (sb : Size (G.Fiber p) b) : a ≤ b := by
  induction path generalizing a with
  | stop => exact Nat.le_of_eq (sa.unique sb)
  | @move o m p r ask al _ ih =>
    obtain ⟨c,l⟩ := star o m ask
    obtain ⟨k,sk⟩ := has_size fin (G.Fiber p)
    refine Nat.le_trans (sa.carry sk (R := G.goes c) ?_ ?_).1 (ih sk sb)
    · exact fun q hq => (legal_total fixed ask al l q hq).1
    · exact fun p q r hp hq => nm c p q r (Eq.trans hp (Eq.symm hq))

/-- **Around a cycle.** Under (★) two readings that can be reached from each other have equally
many states. -/
theorem cycle_sizes (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) (star : G.Star) {o p : O}
    (go : G.Path o p) (back : G.Path p o) {a b : Nat} (sa : Size (G.Fiber o) a)
    (sb : Size (G.Fiber p) b) : a = b :=
  Nat.le_antisymm (path_size fin fixed nm star go sa sb) (path_size fin fixed nm star back sb sa)

/-- **Equal sizes.** If (★) holds and every reading can be reached from every reading, then all
readings have equally many states. -/
theorem equal_sizes (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) (star : G.Star)
    (strong : G.Strong) : ∃ n, ∀ o, Size (G.Fiber o) n := by
  by_cases h : Nonempty O
  · obtain ⟨o⟩ := h
    obtain ⟨n,hn⟩ := has_size fin (G.Fiber o)
    refine ⟨n,fun p => ?_⟩
    obtain ⟨k,hk⟩ := has_size fin (G.Fiber p)
    rwa [cycle_sizes fin fixed nm star (strong o p) (strong p o) hn hk]
  · exact ⟨0,fun o => absurd ⟨o⟩ h⟩

/-- **Whole fibers go onto whole fibers.** Let (★) hold, and let the request `m` lead from the
reading `o` to the reading `p`, from which `o` can be reached again. Every command that answers `m`
in all states with reading `o` is a one-to-one map from the states with reading `o` onto the states
with reading `p`. -/
theorem onto (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) (star : G.Star) {o p : O} {m : M}
    (ask : G.asks o m) (al : G.allows o m p) (back : G.Path p o) {c : C}
    (l : G.Legal c m (G.Fiber o)) :
    (∀ q, G.read q = o → ∃ r, (G.read r = p ∧ G.goes c q r) ∧ ∀ z, G.goes c q z → z = r) ∧
    ∀ r, G.read r = p → ∃ q, (G.read q = o ∧ G.goes c q r) ∧
      ∀ z, G.read z = o → G.goes c z r → z = q := by
  obtain ⟨n,sn⟩ := has_size fin (G.Fiber o)
  obtain ⟨k,sk⟩ := has_size fin (G.Fiber p)
  cases cycle_sizes fin fixed nm star (.move ask al (.stop p)) back sn sk
  have tot := legal_total fixed ask al l
  have one (p q r) (hp : G.Fiber o p) (hq : G.Fiber o q) := nm c p q r (Eq.trans hp (Eq.symm hq))
  have ex := sn.exact sk (fun q hq => (tot q hq).1) one
  constructor
  · intro q hq
    obtain ⟨r,hr,g⟩ := (tot q hq).1
    exact ⟨r,⟨hr,g⟩,fun z k => ex.2 q z r hq ((tot q hq).2 z k) hr k g⟩
  · intro r hr
    obtain ⟨q,hq,g⟩ := ex.1 r hr
    exact ⟨q,⟨hq,g⟩,fun z hz k => one z q r hz hq k g⟩

/-- Under (★), in every play of every prescription that wins from a whole fiber, the set of
possible states is always a whole fiber. -/
theorem whole_fibers (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) (star : G.Star)
    (strong : G.Strong) {o : O} {s : Strategy O C M} (win : G.Wins s (G.Fiber o)) {a : Q}
    (ha : G.read a = o) {h : History O C M} {q : Q} (r : G.Run s a h q) (p : Q) :
    G.known (G.Fiber o) h p ↔ G.read p = h.now := by
  have one : ∀ q, G.Fiber o q → G.read q = o := fun _ h => h
  refine ⟨known_now one ha r p,fun hp => ?_⟩
  induction r generalizing p with
  | start => exact hp.trans ha
  | @round h q m t r ask go ih =>
    have now := run_now r
    have l : G.Legal (s h m) m (G.Fiber h.now) := fun z hz => by
      obtain ⟨b,hb,rb⟩ := (known_iff one ha r z).1 (ih z hz)
      exact win b hb h z rb m (by rw [show G.read z = h.now from hz, ← now]; exact ask)
    have al := (l q now).2 t go
    rw [now] at al ask
    obtain ⟨z,⟨hz,g⟩,_⟩ := (onto fin fixed nm star ask al (strong _ _) l).2 p hp
    exact ⟨hp,z,ih z hz,g⟩

/-! ## Start at home -/

theorem path_winning (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) {o p : O}
    (path : G.Path o p) {B : Q → Prop} (win : G.Winning B) (sub : ∀ q, B q → G.read q = o) {n : Nat}
    (sn : Size B n) : ∃ A k, G.Winning A ∧ (∀ q, A q → G.read q = p) ∧ Size A k ∧ n ≤ k := by
  induction path generalizing B n with
  | stop => exact ⟨B,n,win,sub,sn,Nat.le_refl _⟩
  | @move o m p r ask al _ ih =>
    obtain ⟨⟨q,hq⟩,o',one,ans⟩ := greatest.1 B win
    cases (one q hq).symm.trans (sub q hq)
    obtain ⟨c,l,next⟩ := ans m ask
    have tot (q : Q) (hq : B q) : ∃ r, G.after c B p r ∧ G.goes c q r := by
      have hl := l q hq
      rw [Game.Answers, one q hq] at hl
      obtain ⟨r,g⟩ := hl.1
      exact ⟨r,⟨fixed _ _ _ _ ask (hl.2 r g) al,q,hq,g⟩,g⟩
    obtain ⟨k,sk⟩ := has_size fin (G.after c B p)
    have le := (sn.carry sk (R := G.goes c) tot fun x y z hx hy =>
      nm c x y z ((one x hx).trans (one y hy).symm)).1
    obtain ⟨r,hr,_⟩ := tot q hq
    obtain ⟨A,j,wA,hA,sA,le'⟩ := ih (next p ⟨r,hr⟩) (fun q h => h.1) sk
    exact ⟨A,j,wA,hA,sA,Nat.le_trans le le'⟩

/-- **Home is a smallest fiber.** If some prescription wins from all states with the reading `h`,
then every reading that can be reached from `h` has at least as many states as `h`. -/
theorem home_smallest [Nonempty C] (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) {h o : O}
    (path : G.Path h o) (win : ∃ s, G.Wins s (G.Fiber h)) {a b : Nat} (sa : Size (G.Fiber h) a)
    (sb : Size (G.Fiber o) b) : a ≤ b := by
  by_cases ne : ∃ q, G.Fiber h q
  · obtain ⟨A,k,_,sub,sk,le⟩ := path_winning fin fixed nm path ((wins_iff ne fun _ h => h).1 win)
      (fun _ h => h) sa
    exact Nat.le_trans le (sk.le sb sub)
  · obtain ⟨l,_,rfl,hl⟩ := sa
    cases l with
    | nil => exact Nat.zero_le _
    | cons q l => exact absurd ⟨q,(hl q).1 (List.mem_cons_self _ _)⟩ ne

/-- **Start at home.** Let all readings have equally many states, at least one, and let every
reading be reachable from the home reading `h`. Then some prescription wins from all states with
the reading `h` exactly if (★) holds. -/
theorem home_iff [Nonempty C] (fin : Listed Q) (fixed : G.Fixed) (nm : G.NoMerge) {h : O}
    (reach : ∀ o, G.Path h o) {n : Nat} (same : ∀ o, Size (G.Fiber o) n) (ne : ∃ q, G.read q = h) :
    (∃ s, G.Wins s (G.Fiber h)) ↔ G.Star := by
  constructor
  · intro win o m ask
    obtain ⟨A,k,wA,sub,sk,le⟩ := path_winning fin fixed nm (reach o)
      ((wins_iff ne fun _ h => h).1 win) (fun _ h => h) (same h)
    obtain ⟨⟨q,hq⟩,o',one,ans⟩ := greatest.1 A wA
    cases (one q hq).symm.trans (sub q hq)
    obtain ⟨c,l,_⟩ := ans m ask
    exact ⟨c,l.sub (sk.full (same o) sub le)⟩
  · intro star
    obtain ⟨s,win⟩ := resume_iff.2 star
    exact ⟨s,win h⟩

/-! ## Silent moves -/

/-- The word `w` of commands and then `c` can be carried out in the state `q`: no command is ever
blocked, and the reading does not change before the last command, whatever the results are. -/
def Game.Quiet (G : Game Q O C M) : List C → C → Q → Prop
  | [], c, q => ∃ p, G.goes c q p
  | a::w, c, q => (∃ p, G.goes a q p) ∧ ∀ p, G.goes a q p → G.read p = G.read q ∧ G.Quiet w c p

/-- `p` is a possible result of the word `w` and then `c` in the state `q`. -/
def Game.Through (G : Game Q O C M) : List C → C → Q → Q → Prop
  | [], c, q, p => G.goes c q p
  | a::w, c, q, p => ∃ r, G.goes a q r ∧ G.Through w c r p

/-- The game in which one request may be met by several commands. A command of this game is a finite
word and a last command. It is blocked unless all its steps can be carried out and the reading stays
until the last one. The player sees nothing new during the silent steps, so the whole word can be
chosen at once. -/
def Game.silent (G : Game Q O C M) : Game Q O (List C × C) M where
  read := G.read
  goes c q p := G.Quiet c.1 c.2 q ∧ G.Through c.1 c.2 q p
  asks := G.asks
  allows := G.allows

theorem quiet_through {c : C} : ∀ (w : List C) (q : Q), G.Quiet w c q → ∃ p, G.Through w c q p
  | [], _, h => h
  | _::w, _, ⟨⟨r,g⟩,all⟩ => (quiet_through w r (all r g).2).imp fun _ t => ⟨r,g,t⟩

theorem silent_last (fin : Listed Q) (nm : G.NoMerge) {o : O} {m : M} {c : C} : ∀ w : List C,
    G.silent.Legal (w,c) m (G.Fiber o) → G.Legal c m (G.Fiber o)
  | [], l => fun q hq => by
    obtain ⟨⟨p,_,g⟩,all⟩ := l q hq
    exact ⟨⟨p,g⟩,fun r g => all r ⟨⟨r,g⟩,g⟩⟩
  | a::w, l => by
    obtain ⟨n,sn⟩ := has_size fin (G.Fiber o)
    have quiet (q : Q) (hq : G.Fiber o q) : G.Quiet (a::w) c q := by
      obtain ⟨⟨p,g,_⟩,_⟩ := l q hq
      exact g
    have stay (q p : Q) (hq : G.Fiber o q) (g : G.goes a q p) : G.Fiber o p :=
      ((quiet q hq).2 p g).1.trans hq
    have on := (sn.exact sn (R := G.goes a)
      (fun q hq => by
        obtain ⟨p,g⟩ := (quiet q hq).1
        exact ⟨p,stay q p hq g,g⟩)
      fun p q r hp hq => nm a p q r (Eq.trans hp (Eq.symm hq))).1
    refine silent_last fin nm w fun p hp => ?_
    obtain ⟨q,hq,g⟩ := on p hp
    have qp := ((quiet q hq).2 p g).2
    have go (r : Q) (t : G.Through w c p r) : G.allows o m (G.read r) := by
      have := (l q hq).2 r ⟨quiet q hq,p,g,t⟩
      rwa [show G.silent.read q = o from hq] at this
    obtain ⟨r,t⟩ := quiet_through w p qp
    refine ⟨⟨r,qp,t⟩,fun r t => ?_⟩
    rw [show G.silent.read p = o from hp]
    exact go r t.2

/-- **Silent moves do not help.** If no command merges two states with the same reading, then a word
with silent steps can answer a request in all states with one reading only if its last command
already does. So (★) is the same with and without silent steps. -/
theorem silent_star (fin : Listed Q) (nm : G.NoMerge) : G.silent.Star ↔ G.Star := by
  constructor
  · intro star o m ask
    obtain ⟨⟨w,c⟩,l⟩ := star o m ask
    exact ⟨c,silent_last fin nm w l⟩
  · intro star o m ask
    obtain ⟨c,l⟩ := star o m ask
    exact ⟨([],c),fun q hq => ⟨(l q hq).1.imp fun p g => ⟨⟨p,g⟩,g⟩,fun p g => (l q hq).2 p g.2⟩⟩

/-- With silent steps one prescription wins from every reading exactly if (★) holds for single
commands. -/
theorem silent_resume [Nonempty C] (fin : Listed Q) (nm : G.NoMerge) :
    (∃ s, ∀ o, G.silent.Wins s (G.Fiber o)) ↔ G.Star := by
  have : Nonempty (List C × C) := ⟨([],Classical.choice inferInstance)⟩
  exact (resume_iff (G := G.silent)).trans (silent_star fin nm)

/-! ## Known starts and unknown starts -/

/-- The set that contains only the state `q`: the start is known. -/
def Only (q : Q) : Q → Prop := fun p => p = q

/-- Let every request fix the next reading, and let every reading except `h` have at most one state.
If each state with reading `h` wins when it is known, and every request at `h` has a command that
answers it in all these states, then one prescription wins from all of them. -/
theorem single_elsewhere [Nonempty C] (fixed : G.Fixed) {h : O}
    (alone : ∀ q, G.read q = h → ∃ s, G.Wins s (Only q))
    (first : ∀ m, G.asks h m → ∃ c, G.Legal c m (G.Fiber h))
    (few : ∀ p q, G.read p = G.read q → G.read p ≠ h → p = q) :
    ∃ s, G.Wins s (G.Fiber h) := by
  by_cases ne : ∃ q, G.Fiber h q
  · refine (wins_iff ne fun _ h => h).2
      ⟨fun A => G.Winning A ∨ (∃ q, A q) ∧ ∀ q, A q → G.read q = h,?_,.inr ⟨ne,fun _ h => h⟩⟩
    rintro A (win | ⟨⟨q,hq⟩,sub⟩)
    · obtain ⟨ne,o,one,ans⟩ := greatest.1 A win
      refine ⟨ne,o,one,fun m ask => ?_⟩
      obtain ⟨c,l,next⟩ := ans m ask
      exact ⟨c,l,fun p hp => .inl (next p hp)⟩
    · refine ⟨⟨q,hq⟩,h,sub,fun m ask => ?_⟩
      obtain ⟨c,l⟩ := first m ask
      refine ⟨c,l.sub sub,?_⟩
      rintro p ⟨r,hr⟩
      by_cases e : p = h
      · exact .inr ⟨⟨r,hr⟩,fun q h => h.1.trans e⟩
      · left
        have win := (wins_iff (B := Only q) ⟨q,rfl⟩ fun z (e : z = q) => e ▸ sub q hq).1 (alone q (sub q hq))
        obtain ⟨_,o,one,ans⟩ := greatest.1 _ win
        cases (one q rfl).symm.trans (sub q hq)
        obtain ⟨d,ld,next⟩ := ans m ask
        obtain ⟨⟨t,g⟩,all⟩ := ld q rfl
        have al := all t g
        obtain ⟨z,hz,gz⟩ := hr.2
        have bl := (l z (sub z hz)).2 r gz
        rw [sub z hz, hr.1] at bl
        rw [one q rfl] at al
        have tp : G.read t = p := fixed _ _ _ _ ask al bl
        refine subset (next p ⟨t,tp,q,rfl,g⟩) (fun y hy => ?_) ⟨r,hr⟩
        rw [few y t (hy.1.trans tp.symm) (by rw [hy.1]; exact e)]
        exact ⟨tp,q,rfl,g⟩
  · exact ⟨fun _ _ => Classical.choice inferInstance,fun a ha => absurd ⟨a,ha⟩ ne⟩

/-- **Three states.** In a machine with at most three states, in which every request fixes the next
reading, a delayed failure is impossible. If each state with reading `h` wins when it is known, and
every request at `h` has a command that answers it in all these states, then one prescription wins
from all of them. The number of commands and requests does not matter. -/
theorem three_states [Nonempty C] (three : ∃ l : List Q, l.length ≤ 3 ∧ ∀ q, q ∈ l)
    (fixed : G.Fixed) {h : O} (alone : ∀ q, G.read q = h → ∃ s, G.Wins s (Only q))
    (first : ∀ m, G.asks h m → ∃ c, G.Legal c m (G.Fiber h)) : ∃ s, G.Wins s (G.Fiber h) := by
  by_cases two : ∃ a b, G.read a = h ∧ G.read b = h ∧ a ≠ b
  · obtain ⟨a,b,ha,hb,ab⟩ := two
    refine single_elsewhere fixed alone first fun p q e no => Classical.byContradiction fun pq => ?_
    obtain ⟨l,len,all⟩ := three
    have no' : G.read q ≠ h := e ▸ no
    have nd : [a,b,p,q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨ab,?_,?_⟩,⟨?_,?_⟩,pq⟩ <;> rintro rfl <;> contradiction
    have : 4 ≤ l.length := shorter nd fun q _ => all q
    omega
  · by_cases ne : ∃ q, G.read q = h
    · obtain ⟨q,hq⟩ := ne
      obtain ⟨s,win⟩ := alone q hq
      exact ⟨s,fun a ha => win a (Classical.byContradiction fun no => two ⟨a,q,ha,hq,no⟩)⟩
    · exact ⟨fun _ _ => Classical.choice inferInstance,fun a ha => absurd ⟨a,ha⟩ ne⟩

/-- With a single command nothing can be lost by not knowing the start. -/
theorem one_command (one : ∀ c d : C, c = d) {B : Q → Prop} (ne : ∃ q, B q)
    (alone : ∀ q, B q → ∃ s, G.Wins s (Only q)) : ∃ s, G.Wins s B := by
  obtain ⟨q,hq⟩ := ne
  obtain ⟨s,_⟩ := alone q hq
  refine ⟨s,fun a ha => ?_⟩
  obtain ⟨t,win⟩ := alone a ha
  cases show s = t from funext fun h => funext fun m => one _ _
  exact win a rfl

/-! ## Examples -/

section
variable (read : Q → O) (f : C → Q → Option Q) (ok : O → O → Bool)

/-- A machine given by tables. The command `c` takes `q` to `f c q`, or is blocked. There is one
request at every reading, and it allows the change from reading `o` to `p` if `ok o p`. -/
def table : Game Q O C Unit where
  read := read
  goes c q p := f c q = some p
  asks _ _ := True
  allows o _ p := ok o p = true

/-- The command `c` in the state `q` leads to a state in `S` with an allowed reading. -/
def fits (S : Q → Bool) (c : C) (q : Q) : Bool :=
  match f c q with
  | none => false
  | some p => ok (read q) (read p) && S p

variable {read f ok}

theorem fits_iff {S : Q → Bool} {c : C} {q : Q} : fits read f ok S c q = true ↔
    ∃ p, f c q = some p ∧ ok (read q) (read p) = true ∧ S p = true := by
  unfold fits
  cases f c q with
  | none => simp
  | some p => simp

theorem table_answers {c : C} {m : Unit} {q : Q} :
    (table read f ok).Answers c m q ↔ fits read f ok (fun _ => true) c q = true := by
  rw [fits_iff]
  constructor
  · rintro ⟨⟨p,g⟩,all⟩
    exact ⟨p,g,all p g,rfl⟩
  · rintro ⟨p,g,a,_⟩
    refine ⟨⟨p,g⟩,fun r k => ?_⟩
    cases (show f c q = some p from g).symm.trans k
    exact a

/-- A known start wins if some command always leads to a state of the same set `S`. -/
theorem table_known {Q : Type u} {O : Type v} {C : Type w} {read : Q → O} {f : C → Q → Option Q}
    {ok : O → O → Bool} [Nonempty C] (S : Q → Bool)
    (h : ∀ q, S q = true → ∃ c, fits read f ok S c q = true) (q : Q) (hq : S q = true) :
    ∃ s, (table read f ok).Wins s (Only q) := by
  refine (wins_iff (G := table read f ok) (B := Only q) (o := read q) ⟨q,rfl⟩ fun p (e : p = q) => e ▸ rfl).2
    ⟨fun A => ∃ q : Q, S q = true ∧ A = Only q,?_,q,hq,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  refine ⟨⟨q,rfl⟩,read q,fun p (e : p = q) => e ▸ rfl,fun _ _ => ?_⟩
  obtain ⟨c,hc⟩ := h q hq
  obtain ⟨p,g,a,sp⟩ := fits_iff.1 hc
  refine ⟨c,fun r e => ?_,?_⟩
  · cases e
    exact table_answers.2 (fits_iff.2 ⟨p,g,a,rfl⟩)
  · rintro o ⟨r,hr,z,rfl,k⟩
    have same (t : Q) (k : f c z = some t) : t = p := Option.some.inj (k.symm.trans g)
    refine ⟨p,sp,funext fun t => propext ⟨fun ⟨_,y,ey,k⟩ => ?_,fun e => ?_⟩⟩
    · cases ey
      exact same t k
    · cases same r k
      cases e
      exact ⟨hr,z,rfl,g⟩

/-- Can the player answer `n` requests, if the state is one of the list? The commands tried are those
of `cs`, and only the readings of `os` are followed. This is a finite computation. -/
def lasts [DecidableEq O] (read : Q → O) (f : C → Q → Option Q) (ok : O → O → Bool) (cs : List C)
    (os : List O) : Nat → List Q → Bool
  | 0, _ => true
  | n+1, l => cs.any fun c => l.all (fits read f ok (fun _ => true) c) && os.all fun o =>
      let k := (l.filterMap (f c)).filter fun p => read p = o
      k.isEmpty || lasts read f ok cs os n k

/-- From a winning set the player can answer any number of requests. So `lasts` can show that an
unknown start loses. -/
theorem winning_lasts [DecidableEq O] {cs : List C} (all : ∀ c, c ∈ cs) (os : List O) :
    ∀ (n : Nat) (l : List Q), (table read f ok).Winning (fun q => q ∈ l) →
      lasts read f ok cs os n l = true
  | 0, _, _ => rfl
  | n+1, l, win => by
    obtain ⟨_,o,_,ans⟩ := greatest.1 _ win
    obtain ⟨c,leg,next⟩ := ans () trivial
    unfold lasts
    refine List.any_eq_true.2 ⟨c,all c,?_⟩
    rw [Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun q hq => table_answers.1 (leg q hq),List.all_eq_true.2 fun p _ => ?_⟩
    have same : (table read f ok).after c (fun q => q ∈ l) p =
        fun q => q ∈ (l.filterMap (f c)).filter fun r => read r = p := by
      funext r
      rw [List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
      exact propext And.comm
    show (_ || _) = true
    rw [Bool.or_eq_true]
    by_cases e : (l.filterMap (f c)).filter (fun r => read r = p) = []
    · left
      rw [e]
      rfl
    · right
      refine winning_lasts all os n _ (same ▸ next p ?_)
      rw [same]
      exact List.exists_mem_of_ne_nil _ e

theorem table_loses [Nonempty C] [DecidableEq O] {cs : List C} (all : ∀ c, c ∈ cs) (os : List O)
    (n : Nat) {l : List Q} {o : O} (ne : l ≠ []) (mem : ∀ q, q ∈ l ↔ read q = o)
    (no : lasts read f ok cs os n l = false) : ¬ ∃ s, (table read f ok).Wins s
      ((table read f ok).Fiber o) := by
  intro win
  have same : (table read f ok).Fiber o = fun q => q ∈ l := funext fun q => propext (mem q).symm
  have w : (table read f ok).Winning ((table read f ok).Fiber o) := (wins_iff ((List.exists_mem_of_ne_nil _ ne).imp fun q h => (mem q).1 h)
    fun _ h => h).1 win
  rw [same] at w
  rw [winning_lasts all os n l w] at no
  cases no

theorem table_fixed (h : ∀ o p r, ok o p = true → ok o r = true → p = r) :
    (table read f ok).Fixed := fun o _ p r _ a b => h o p r a b

end

/-- **Cups.** A bead is under one of `k` cups and never moves. Knob `i` jams if the bead is under cup
`i`, and otherwise nothing happens. -/
def cups (k : Nat) : Game (Fin k) Unit (Fin k) Unit :=
  table (fun _ => ()) (fun i q => if q = i then none else some q) fun _ _ => true

/-- The player can turn knobs forever exactly if some cup is known to be empty. So every set of
fewer than `k` cups can be played, and the set of all `k` cups cannot. No test on a bounded number
of hidden states can replace the whole fiber. -/
theorem cups_iff {k : Nat} {B : Fin k → Prop} :
    (∃ s, (cups k).Wins s B) ↔ ∃ i, ¬ B i := by
  constructor
  · rintro ⟨s,win⟩
    refine ⟨s (.start ()) (),fun h => ?_⟩
    obtain ⟨⟨p,g⟩,_⟩ := win _ h (.start ()) _ .start () trivial
    exact absurd g (by simp [cups, table])
  · rintro ⟨i,hi⟩
    refine ⟨fun _ _ => i,fun a ha h q r => ?_⟩
    have same : q = a := by
      induction r with
      | start => rfl
      | round _ _ g ih =>
        simp only [cups, table] at g
        split at g
        · cases g
        · exact (Option.some.inj g).symm.trans ih
    subst same
    have no : q ≠ i := fun e => hi (e ▸ ha)
    exact fun _ _ => ⟨⟨q,if_neg no⟩,fun _ _ => rfl⟩

/-- **Second Press.** The pockets 0 and 1 show green (`true`), the pockets 2 and 3 show blue. Knob
Y (`true`) moves 0 to 2, 1 to 3 and 2 to 0, and jams at 3. Knob X (`false`) moves 3 to 0 and jams
elsewhere. Green and blue must alternate. -/
def press : Game (Fin 4) Bool Bool Unit :=
  table (fun q => q.val < 2)
    (fun c q => match c, q with
      | true, 0 => some 2
      | true, 1 => some 3
      | true, 2 => some 0
      | false, 3 => some 0
      | _, _ => none)
    fun o p => o != p

/-- **Knowing every state singly is not enough.** In Second Press both knobs are partial injections
and every request fixes the next reading. Every known start wins, also every known start at blue.
One knob is safe at both green pockets. But no prescription wins from an unknown green pocket. -/
theorem second_press : press.Injections ∧ press.Fixed ∧ (∀ q, ∃ s, press.Wins s (Only q)) ∧
    (∃ c, press.Legal c () (press.Fiber true)) ∧ ¬ ∃ s, press.Wins s (press.Fiber true) := by
  refine ⟨⟨fun c q p r a b => Option.some.inj (Eq.trans (Eq.symm a) b),?_⟩,table_fixed (by decide),
    fun q => table_known (fun _ => true) (by decide) q rfl,⟨true,fun q hq => table_answers.2 ?_⟩,
    table_loses (cs := [true,false]) (by decide) [false] 2 (l := [0,1]) (by decide) (by decide)
      (by decide)⟩
  · unfold press table
    decide
  · revert q
    unfold press table Game.Fiber
    decide

/-- A machine with three states. The states 0 and 1 show `true`, the state 2 shows `false`. The
command `true` moves 0 to 2 and 1 to 0, the command `false` moves 0 to 1. At `true` the next reading
is free. -/
def loose : Game (Fin 3) Bool Bool Unit :=
  table (fun q => q.val < 2)
    (fun c q => match c, q with
      | true, 0 => some 2
      | true, 1 => some 0
      | false, 0 => some 1
      | _, _ => none)
    fun _ _ => true

/-- In `three_states` it matters that a request fixes the next reading. In the machine `loose` with
three states both commands are partial injections, each state with reading `true` wins when it is
known, and one command is safe in both. But no prescription wins from both. -/
theorem free_reading : loose.Injections ∧
    (∀ q, loose.read q = true → ∃ s, loose.Wins s (Only q)) ∧
    (∃ c, loose.Legal c () (loose.Fiber true)) ∧ ¬ ∃ s, loose.Wins s (loose.Fiber true) := by
  refine ⟨⟨fun c q p r a b => Option.some.inj (Eq.trans (Eq.symm a) b),?_⟩,
    fun q hq => table_known (fun q => q.val < 2) (by decide) q hq,
    ⟨true,fun q hq => table_answers.2 ?_⟩,
    table_loses (cs := [true,false]) (by decide) [false] 2 (l := [0,1]) (by decide) (by decide)
      (by decide)⟩
  · unfold loose table
    decide
  · revert q
    unfold loose table Game.Fiber
    decide

/-- A machine with home state 0 and two more states 1 and 2 with the other reading, which is always
requested. The command `true` moves 0 to 1 and 1 to 2, the command `false` moves 2 to 1. -/
def recall : Game (Fin 3) Bool Bool Unit :=
  table (fun q => q.val < 1)
    (fun c q => match c, q with
      | true, 0 => some 1
      | true, 1 => some 2
      | false, 2 => some 1
      | _, _ => none)
    fun _ p => !p

/-- In `home_iff` the equal sizes matter. In the machine `recall` both commands are partial
injections, every request fixes the next reading, and both readings can be reached from home. Home
wins by remembering, but (★) fails. -/
theorem remembering : recall.Injections ∧ recall.Fixed ∧ (∀ o, recall.Path true o) ∧
    (∃ s, recall.Wins s (recall.Fiber true)) ∧ ¬ recall.Star := by
  refine ⟨⟨fun c q p r a b => Option.some.inj (Eq.trans (Eq.symm a) b),?_⟩,table_fixed (by decide),
    ?_,?_,?_⟩
  · unfold recall table
    decide
  · intro o
    cases o with
    | true => exact .stop _
    | false => exact .move (m := ()) (p := false) trivial rfl (.stop _)
  · obtain ⟨s,win⟩ : ∃ s, recall.Wins s (Only 0) :=
      table_known (fun _ => true) (by decide) 0 rfl
    refine ⟨s,fun a ha => win a ?_⟩
    have all : ∀ a : Fin 3, decide (a.val < 1) = true → a = 0 := by decide
    exact all a ha
  · intro star
    obtain ⟨c,l⟩ := star false () trivial
    have a := table_answers.1 (l 1 rfl)
    have b := table_answers.1 (l 2 rfl)
    clear l
    revert c
    decide

/-- A machine in which a command merges two states. The states 0 and 1 show `true`, the state 2 shows
`false`, and the readings must alternate. The command `true` moves every state to 0, the command
`false` moves 0 to 2 and jams elsewhere. -/
def merging : Game (Fin 3) Bool Bool Unit :=
  table (fun q => q.val < 2)
    (fun c q => match c, q with
      | true, _ => some 0
      | false, 0 => some 2
      | _, _ => none)
    fun o p => o != p

/-- In `silent_star` it matters that no command merges two states. In the machine `merging` the
condition (★) fails for single commands and holds for words with silent steps. -/
theorem silent_merging : ¬ merging.Star ∧ merging.silent.Star := by
  constructor
  · intro star
    obtain ⟨c,l⟩ := star true () trivial
    have a := table_answers.1 (l 0 rfl)
    have b := table_answers.1 (l 1 rfl)
    clear l
    revert c
    decide
  · intro o _ _
    cases o with
    | true =>
      refine ⟨([true],false),fun q hq => ?_⟩
      have quiet : merging.Quiet [true] false q := by
        refine ⟨⟨0,rfl⟩,fun p (g : some 0 = some p) => ?_⟩
        cases g
        exact ⟨(show merging.read q = true from hq).symm,2,rfl⟩
      refine ⟨⟨2,quiet,0,rfl,rfl⟩,?_⟩
      rintro p ⟨_,r,g,k⟩
      cases (show some 0 = some r from g)
      cases (show some 2 = some p from k)
      show (merging.read q != false) = true
      rw [show merging.read q = true from hq]
      rfl
    | false =>
      refine ⟨([],true),fun q hq => ⟨⟨0,⟨0,rfl⟩,rfl⟩,?_⟩⟩
      rintro p ⟨_,k⟩
      cases (show some 0 = some p from k)
      show (merging.read q != true) = true
      rw [show merging.read q = false from hq]
      rfl

end HiddenStarts
