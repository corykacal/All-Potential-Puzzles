-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace HiddenStarts

structure Game (Q O M C : Type) where
  read : Q → O
  step : C → Q → Q → Prop
  asks : O → M → Prop
  allow : O → M → O → Prop
  busy : ∀ o, ∃ m, asks o m

abbrev Past (O M C : Type) := List (M × C × O)

abbrev Strategy (O M C : Type) := O → Past O M C → M → C

variable {Q O M C : Type}

def Safe (G : Game Q O M C) (m : M) (c : C) (q : Q) : Prop :=
  (∃ p, G.step c q p) ∧ ∀ p, G.step c q p → G.allow (G.read q) m (G.read p)

inductive Play (G : Game Q O M C) (σ : Strategy O M C) (q₀ : Q) : Past O M C → Q → Prop
  | start : Play G σ q₀ [] q₀
  | move {h q m p} : Play G σ q₀ h q → G.asks (G.read q) m →
      G.step (σ (G.read q₀) h m) q p →
      Play G σ q₀ ((m, σ (G.read q₀) h m, G.read p) :: h) p

def Wins (G : Game Q O M C) (σ : Strategy O M C) (B : Q → Prop) : Prop :=
  ∀ q₀, B q₀ → ∀ h q, Play G σ q₀ h q → ∀ m, G.asks (G.read q) m →
    Safe G m (σ (G.read q₀) h m) q

def Fiber (G : Game Q O M C) (o : O) : Q → Prop := fun q => G.read q = o

def now (o₀ : O) : Past O M C → O
  | [] => o₀
  | (_, _, o) :: _ => o

def asked (h : Past O M C) : List M := h.map (·.1)

section Basics

variable {G : Game Q O M C} {σ : Strategy O M C} {B B' : Q → Prop} {q q₀ p : Q}
  {h : Past O M C}

theorem Play.now_eq (w : Play G σ q₀ h q) : now (G.read q₀) h = G.read q := by
  cases w <;> rfl

theorem Wins.mono (w : Wins G σ B) (sub : ∀ q, B' q → B q) : Wins G σ B' :=
  fun q₀ b => w q₀ (sub q₀ b)

/-! ### Requests announced in advance -/

def Follows (ms : Nat → M) : Past O M C → Prop
  | [] => True
  | e :: h => e.1 = ms h.length ∧ Follows ms h

def WinsOn (G : Game Q O M C) (ms : Nat → M) (σ : Strategy O M C) (B : Q → Prop) : Prop :=
  ∀ q₀, B q₀ → ∀ h q, Play G σ q₀ h q → Follows ms h → G.asks (G.read q) (ms h.length) →
    Safe G (ms h.length) (σ (G.read q₀) h (ms h.length)) q

theorem Follows.congr {ms ns : Nat → M} : ∀ {h : Past O M C}, (∀ i, i < h.length → ms i = ns i) →
    Follows ms h → Follows ns h
  | [], _, _ => trivial
  | _ :: h, e, f => ⟨f.1.trans (e _ (Nat.lt_succ_self _)),
      f.2.congr fun i l => e i (Nat.lt_succ_of_lt l)⟩

theorem stream (m : M) : ∀ h : Past O M C, ∃ ms : Nat → M, Follows ms h ∧ ms h.length = m
  | [] => ⟨fun _ => m, trivial, rfl⟩
  | e :: h => by
    obtain ⟨ms, f, l⟩ := stream e.1 h
    refine ⟨fun i => if i = h.length + 1 then m else ms i, ⟨?_, ?_⟩, ?_⟩
    · show e.1 = if h.length = h.length + 1 then m else ms h.length
      rw [if_neg (by omega), l]
    · refine f.congr fun i l => ?_
      show ms i = if i = h.length + 1 then m else ms i
      rw [if_neg (by omega)]
    · show (if h.length + 1 = h.length + 1 then m else _) = m
      rw [if_pos rfl]

theorem wins_iff_streams : Wins G σ B ↔ ∀ ms, WinsOn G ms σ B := by
  constructor
  · intro w ms q₀ b h q p _ a
    exact w q₀ b h q p _ a
  · intro w q₀ b h q p m a
    obtain ⟨ms, f, l⟩ := stream m h
    have := w ms q₀ b h q p f
    rw [l] at this
    exact this a

end Basics

/-! ### What the player can know -/

def After (G : Game Q O M C) (c : C) (B : Q → Prop) (o : O) : Q → Prop :=
  fun p => ∃ q, B q ∧ G.step c q p ∧ G.read p = o

def Know (G : Game Q O M C) (B : Q → Prop) : Past O M C → Q → Prop
  | [] => B
  | (_, c, o) :: h => After G c (Know G B h) o

section Knowledge

variable {G : Game Q O M C} {σ : Strategy O M C} {B : Q → Prop} {o₀ : O}

theorem know_of_play {q₀ p : Q} {h : Past O M C} (b : B q₀) (w : Play G σ q₀ h p) :
    Know G B h p := by
  induction w with
  | start => exact b
  | move _ _ s ih => exact ⟨_, ih, s, rfl⟩

theorem know_exact (one : ∀ q, B q → G.read q = o₀) {h : Past O M C}
    (seen : ∃ q₀ q, B q₀ ∧ Play G σ q₀ h q) (p : Q) :
    Know G B h p ↔ ∃ q₀, B q₀ ∧ Play G σ q₀ h p := by
  constructor
  · intro k
    obtain ⟨q₁, q, b, w⟩ := seen
    induction w generalizing p with
    | start => exact ⟨p, k, .start⟩
    | @move h q m p₁ w a s ih =>
      obtain ⟨q', k', s', r⟩ := k
      obtain ⟨q₀, b₀, w₀⟩ := ih q' k'
      have e : G.read q₀ = G.read q₁ := (one _ b₀).trans (one _ b).symm
      have a' : G.asks (G.read q') m := by
        rw [← w₀.now_eq, e, w.now_eq]; exact a
      refine ⟨q₀, b₀, ?_⟩
      rw [← e] at s' ⊢
      rw [← r]
      exact w₀.move a' s'
  · rintro ⟨q₀, b, w⟩
    exact know_of_play b w

end Knowledge

/-! ### The greatest family -/

def Answer (G : Game Q O M C) (W : (Q → Prop) → Prop) (B : Q → Prop) (m : M) (c : C) : Prop :=
  (∀ q, B q → Safe G m c q) ∧ ∀ o, (∃ p, After G c B o p) → W (After G c B o)

def Closed (G : Game Q O M C) (W : (Q → Prop) → Prop) : Prop :=
  ∀ B, W B → (∃ q, B q) ∧ ∃ o, (∀ q, B q → G.read q = o) ∧
    ∀ m, G.asks o m → ∃ c, Answer G W B m c

def Good (G : Game Q O M C) (B : Q → Prop) : Prop := ∃ W, Closed G W ∧ W B

open Classical in
noncomputable def pick (G : Game Q O M C) [Nonempty C] (B : Q → Prop) (m : M) : C :=
  if h : ∃ c, Answer G (Good G) B m c then h.choose else Classical.choice inferInstance

noncomputable def recallSet (G : Game Q O M C) [Nonempty C] (B : Q → Prop) : Strategy O M C :=
  fun _ h m => pick G (Know G B h) m

section Family

variable {G : Game Q O M C} {σ : Strategy O M C} {B : Q → Prop} {o₀ : O}

theorem good_closed : Closed G (Good G) := by
  rintro B ⟨W, cl, b⟩
  obtain ⟨n, o, one, f⟩ := cl B b
  refine ⟨n, o, one, fun m a => ?_⟩
  obtain ⟨c, s, k⟩ := f m a
  exact ⟨c, s, fun o' x => ⟨W, cl, k o' x⟩⟩

theorem good_greatest {W : (Q → Prop) → Prop} (cl : Closed G W) (B) (b : W B) : Good G B :=
  ⟨W, cl, b⟩

theorem good_play [Nonempty C] (g : Good G B) {q₀ q : Q} (b : B q₀) {h : Past O M C}
    (w : Play G (recallSet G B) q₀ h q) : Good G (Know G B h) ∧ Know G B h q := by
  induction w with
  | start => exact ⟨g, b⟩
  | @move h q m p w a s ih =>
    obtain ⟨g', k⟩ := ih
    obtain ⟨_, o, one, f⟩ := good_closed _ g'
    have ex : ∃ c, Answer G (Good G) (Know G B h) m c := f m (by rw [← one q k]; exact a)
    have e : recallSet G B (G.read q₀) h m = ex.choose := by
      unfold recallSet pick
      rw [dif_pos ex]
    have sp := ex.choose_spec
    rw [e] at s ⊢
    have k' : Know G B ((m, ex.choose, G.read p) :: h) p := ⟨q, k, s, rfl⟩
    exact ⟨sp.2 _ ⟨p, k'⟩, k'⟩

theorem good_wins [Nonempty C] (g : Good G B) : Wins G (recallSet G B) B := by
  intro q₀ b h q w m a
  obtain ⟨g', k⟩ := good_play g b w
  obtain ⟨_, o, one, f⟩ := good_closed _ g'
  have ex : ∃ c, Answer G (Good G) (Know G B h) m c := f m (by rw [← one q k]; exact a)
  have e : recallSet G B (G.read q₀) h m = ex.choose := by
    unfold recallSet pick
    rw [dif_pos ex]
  rw [e]
  exact ex.choose_spec.1 q k

/-- After the first round the rest of a strategy is a strategy. -/
theorem Play.later {q₀ p₀ q : Q} {m : M} {h : Past O M C} {o : O} (e : G.read q₀ = o)
    (a : G.asks o m) (s : G.step (σ o [] m) q₀ p₀)
    (w : Play G (fun _ h => σ o (h ++ [(m, σ o [] m, G.read p₀)])) p₀ h q) :
    Play G σ q₀ (h ++ [(m, σ o [] m, G.read p₀)]) q := by
  subst e
  induction w with
  | start => exact .move .start a s
  | move _ a' s' ih => exact .move ih a' s'

theorem wins_good (w : Wins G σ B) (n : ∃ q, B q) (one : ∀ q, B q → G.read q = o₀) :
    Good G B := by
  refine ⟨fun B => (∃ σ, Wins G σ B) ∧ (∃ q, B q) ∧ ∃ o, ∀ q, B q → G.read q = o, ?_,
    ⟨σ, w⟩, n, o₀, one⟩
  rintro B ⟨⟨σ, w⟩, n, o, one⟩
  refine ⟨n, o, one, fun m a => ⟨σ o [] m, ?_, ?_⟩⟩
  · intro q b
    have := w q b [] q .start m (by rw [one q b]; exact a)
    rw [one q b] at this
    exact this
  · intro o' x
    refine ⟨⟨fun _ h => σ o (h ++ [(m, σ o [] m, o')]), ?_⟩, x, o', fun p y => y.choose_spec.2.2⟩
    rintro p₀ ⟨q₀, b, s, r⟩ h q v m' a'
    subst r
    have := w q₀ b _ q (Play.later (one q₀ b) a s v) m' a'
    rw [one q₀ b] at this
    exact this

theorem some_command (g : Good G B) : Nonempty C := by
  obtain ⟨_, o, _, f⟩ := good_closed _ g
  obtain ⟨m, a⟩ := G.busy o
  exact ⟨(f m a).choose⟩

theorem solve (n : ∃ q, B q) (one : ∀ q, B q → G.read q = o₀) :
    (∃ σ, Wins G σ B) ↔ Good G B := by
  constructor
  · rintro ⟨σ, w⟩
    exact wins_good w n one
  · intro g
    have := some_command g
    exact ⟨_, good_wins g⟩

theorem memory [Nonempty C] : ∃ choice : (Q → Prop) → M → C, ∀ B, Good G B →
    Wins G (fun _ h m => choice (Know G B h) m) B :=
  ⟨pick G, fun _ g => good_wins g⟩

theorem good_mono (g : Good G B) {B' : Q → Prop} (n : ∃ q, B' q) (sub : ∀ q, B' q → B q) :
    Good G B' := by
  have := some_command g
  obtain ⟨_, o, one, _⟩ := good_closed _ g
  exact wins_good ((good_wins g).mono sub) n fun q b => one q (sub q b)

end Family
