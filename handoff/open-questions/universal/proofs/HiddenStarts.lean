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

/-! ### When the next reading is prescribed -/

def Fixed (G : Game Q O M C) : Prop := ∀ o m a b, G.allow o m a → G.allow o m b → a = b

section Prescribed

variable {G : Game Q O M C} {σ : Strategy O M C} {B : Q → Prop} {o₀ : O}

theorem nothing_learned (fixed : Fixed G) (w : Wins G σ B) (one : ∀ q, B q → G.read q = o₀)
    {q₁ q₂ p₁ p₂ : Q} {h₁ h₂ : Past O M C} (b₁ : B q₁) (b₂ : B q₂)
    (w₁ : Play G σ q₁ h₁ p₁) (w₂ : Play G σ q₂ h₂ p₂) (same : asked h₁ = asked h₂) : h₁ = h₂ := by
  have start : G.read q₁ = G.read q₂ := (one _ b₁).trans (one _ b₂).symm
  induction w₁ generalizing h₂ p₂ with
  | start =>
    cases w₂ with
    | start => rfl
    | move _ _ _ => simp [asked] at same
  | @move h q m p v a s ih =>
    cases w₂ with
    | start => simp [asked] at same
    | @move h' q' m' _ w' a' s' =>
      simp only [asked, List.map_cons, List.cons.injEq] at same
      obtain ⟨rfl, same⟩ := same
      have e := ih w' same
      subst e
      have r : G.read q = G.read q' := by rw [← v.now_eq, ← w'.now_eq, start]
      have t := (w _ b₁ _ _ v _ a).2 _ s
      have t' := (w _ b₂ _ _ w' _ a').2 _ s'
      rw [← r] at t'
      rw [fixed _ _ _ _ t t', start]

open Classical in
noncomputable def goal (G : Game Q O M C) (o : O) (m : M) : O :=
  if h : ∃ o', G.allow o m o' then h.choose else o

/-- The past that belongs to a list of requests, written down without looking. -/
noncomputable def guess (G : Game Q O M C) (σ : Strategy O M C) (o₀ : O) : List M → Past O M C
  | [] => []
  | m :: ms =>
    (m, σ o₀ (guess G σ o₀ ms) m, goal G (now o₀ (guess G σ o₀ ms)) m) :: guess G σ o₀ ms

theorem eyes_closed (fixed : Fixed G) (one : ∀ q, B q → G.read q = o₀) :
    (∃ σ, Wins G σ B) ↔ ∃ tune : List M → M → C, Wins G (fun _ h m => tune (asked h) m) B := by
  constructor
  · rintro ⟨σ, w⟩
    refine ⟨fun ms m => σ o₀ (guess G σ o₀ ms) m, ?_⟩
    have key : ∀ q₀, B q₀ → ∀ h q,
        Play G (fun _ h m => σ o₀ (guess G σ o₀ (asked h)) m) q₀ h q →
        guess G σ o₀ (asked h) = h ∧ Play G σ q₀ h q := by
      intro q₀ b h q v
      induction v with
      | start => exact ⟨rfl, .start⟩
      | @move h q m p v a s ih =>
        obtain ⟨e, v'⟩ := ih
        have r := one q₀ b
        have sf := w q₀ b h q v' m a
        have n : now o₀ h = G.read q := by rw [← r]; exact v'.now_eq
        rw [e] at s
        have t : G.allow (G.read q) m (G.read p) := by rw [r] at sf; exact sf.2 p s
        have g : goal G (now o₀ h) m = G.read p := by
          rw [n]
          have ex : ∃ o', G.allow (G.read q) m o' := ⟨_, t⟩
          unfold goal
          rw [dif_pos ex]
          exact fixed _ _ _ _ ex.choose_spec t
        constructor
        · show (m, σ o₀ (guess G σ o₀ (asked h)) m, goal G (now o₀ (guess G σ o₀ (asked h))) m)
            :: guess G σ o₀ (asked h) = _
          rw [e, g]
        · show Play G σ q₀ ((m, σ o₀ (guess G σ o₀ (asked h)) m, G.read p) :: h) p
          rw [e, ← r]
          rw [← r] at s
          exact v'.move a s
    intro q₀ b h q v m a
    obtain ⟨e, v'⟩ := key q₀ b h q v
    have := w q₀ b h q v' m a
    show Safe G m (σ o₀ (guess G σ o₀ (asked h)) m) q
    rw [e, ← one q₀ b]
    exact this
  · rintro ⟨tune, w⟩
    exact ⟨_, w⟩

/-! ### Play that may start at any reading -/

def Star (G : Game Q O M C) : Prop :=
  ∀ o m, G.asks o m → ∃ c, ∀ q, G.read q = o → Safe G m c q

open Classical in
theorem star_rule (s : Star G) : ∃ rule : O → M → C,
    Wins G (fun o₀ h m => rule (now o₀ h) m) (fun _ => True) := by
  by_cases e : Nonempty C
  · refine ⟨fun o m => if h : G.asks o m then (s o m h).choose else Classical.choice e, ?_⟩
    intro q₀ _ h q w m a
    show Safe G m (dite (G.asks (now (G.read q₀) h) m) _ _) q
    rw [w.now_eq, dif_pos a]
    exact (s _ m a).choose_spec q rfl
  · exact ⟨fun o _ => absurd ⟨(s o _ (G.busy o).choose_spec).choose⟩ e,
      fun q₀ _ _ _ _ _ _ => absurd ⟨(s _ _ (G.busy (G.read q₀)).choose_spec).choose⟩ e⟩

/-- Even a player who knows all requests in advance needs the local condition. -/
theorem foresight (full : ∀ o, ∃ q, G.read q = o)
    (w : ∀ ms : Nat → M, ∃ σ, WinsOn G ms σ (fun _ => True)) : Star G := by
  intro o m a
  obtain ⟨σ, w⟩ := w fun _ => m
  obtain ⟨q, r⟩ := full o
  refine ⟨σ o [] m, fun q r => ?_⟩
  subst r
  exact w q trivial [] q .start trivial a

theorem resume (full : ∀ o, ∃ q, G.read q = o) :
    (∃ σ, Wins G σ (fun _ => True)) ↔ Star G := by
  constructor
  · rintro ⟨σ, w⟩
    exact foresight full fun ms => ⟨σ, wins_iff_streams.1 w ms⟩
  · intro s
    obtain ⟨rule, w⟩ := star_rule s
    exact ⟨_, w⟩

end Prescribed

/-! ### Counting hidden states -/

section Size

open Classical in
/-- The states of `B` in the order of the list `all`. -/
noncomputable def members (all : List Q) (B : Q → Prop) : List Q :=
  all.filter fun q => decide (B q)

/-- The number of states in `B`. The list `all` names every state once. -/
noncomputable def size (all : List Q) (B : Q → Prop) : Nat := (members all B).length

open Classical in
theorem short {α : Type} : ∀ {l l' : List α}, l.Nodup → (∀ x, x ∈ l → x ∈ l') →
    l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, l', nd, sub => by
    obtain ⟨nx, nd⟩ := List.nodup_cons.1 nd
    have m := sub x (List.mem_cons_self ..)
    have := short (l' := l'.erase x) nd fun y hy => by
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).2 (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem m] at this
    have : 0 < l'.length := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, nd, inj => by
    obtain ⟨nx, nd⟩ := List.nodup_cons.1 nd
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodup_map nd fun a ha b hb =>
      inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
    exact nx (inj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) e ▸ hy)

variable {all : List Q} (once : all.Nodup) (every : ∀ q, q ∈ all) {A B : Q → Prop}

/-- A relation that never joins two states of `A` and leads each of them into `B`. -/
structure Into (r : Q → Q → Prop) (A B : Q → Prop) : Prop where
  some : ∀ q, A q → ∃ p, r q p ∧ B p
  apart : ∀ q q' p, A q → A q' → r q p → r q' p → q = q'

include every in
theorem mem_members {q : Q} : q ∈ members all B ↔ B q := by
  simp [members, every]

include once in
theorem members_nodup : (members all B).Nodup := List.Pairwise.filter _ once

include once every

open Classical in
theorem size_le {r : Q → Q → Prop} (i : Into r A B) : size all A ≤ size all B := by
  let f : Q → Q := fun q => if h : A q then (i.some q h).choose else q
  have ff : ∀ q, A q → r q (f q) ∧ B (f q) := by
    intro q h
    show r q (dite _ _ _) ∧ B (dite _ _ _)
    rw [dif_pos h]
    exact (i.some q h).choose_spec
  have nd : ((members all A).map f).Nodup := by
    refine nodup_map (members_nodup once) fun a ha b hb e => ?_
    have ha := (mem_members every).1 ha
    have hb := (mem_members every).1 hb
    have fa := ff a ha
    have fb := ff b hb
    rw [← e] at fb
    exact i.apart a b _ ha hb fa.1 fb.1
  have := short (l' := members all B) nd fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (mem_members every).2 (ff y ((mem_members every).1 hy)).2
  rw [List.length_map] at this
  exact this

/-- If in addition `B` is not larger, every state of `B` is hit. -/
theorem size_onto {r : Q → Q → Prop} (i : Into r A B) (le : size all B ≤ size all A) :
    ∀ p, B p → ∃ q, A q ∧ r q p := by
  intro p b
  refine Classical.byContradiction fun no => ?_
  have j : Into r A (fun x => B x ∧ x ≠ p) :=
    ⟨fun q a => by
      obtain ⟨x, hx, bx⟩ := i.some q a
      exact ⟨x, hx, bx, fun e => no ⟨q, a, e ▸ hx⟩⟩, i.apart⟩
  have nd : (p :: members all fun q => B q ∧ q ≠ p).Nodup :=
    List.nodup_cons.2 ⟨fun h => ((mem_members every).1 h).2 rfl, members_nodup once⟩
  have lt := short (l' := members all B) nd fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (mem_members every).2 b
    · exact (mem_members every).2 ((mem_members every).1 hx).1
  have := size_le once every j
  simp only [List.length_cons] at lt
  simp only [size] at this le
  omega

theorem size_all (sub : ∀ q, A q → B q) (le : size all B ≤ size all A) : ∀ q, B q → A q := by
  intro p b
  obtain ⟨q, a, e⟩ := size_onto once every (r := fun q p => q = p)
    ⟨fun q a => ⟨q, rfl, sub q a⟩, fun _ _ _ _ _ e e' => e.trans e'.symm⟩ le p b
  exact e ▸ a

theorem size_mono (sub : ∀ q, A q → B q) : size all A ≤ size all B :=
  size_le once every (r := fun q p => q = p)
    ⟨fun q a => ⟨q, rfl, sub q a⟩, fun _ _ _ _ _ e e' => e.trans e'.symm⟩

end Size

/-! ### Commands that never join two states -/

def OneToOne (G : Game Q O M C) : Prop :=
  ∀ c q q' p, G.read q = G.read q' → G.step c q p → G.step c q' p → q = q'

/-- `Leads G a b`: requests can take the reading from `a` to `b`. -/
inductive Leads (G : Game Q O M C) : O → O → Prop
  | here (o) : Leads G o o
  | go {a b c m} : G.asks a m → G.allow a m b → Leads G b c → Leads G a c

section Later

variable {G : Game Q O M C} {σ : Strategy O M C} {B : Q → Prop} {o₀ : O}

theorem know_reading (inB : ∀ q, B q → G.read q = o₀) {q₀ q p : Q} {past : Past O M C} (b : B q₀)
    (v : Play G σ q₀ past q) (k : Know G B past p) : G.read p = G.read q := by
  obtain ⟨q₁, b₁, v₁⟩ := (know_exact inB ⟨q₀, q, b, v⟩ p).1 k
  rw [← v₁.now_eq, ← v.now_eq, inB _ b, inB _ b₁]

/-- The command of a winning strategy is safe for every state that is still possible. -/
theorem know_safe (inB : ∀ q, B q → G.read q = o₀) (w : Wins G σ B) {q₀ q p : Q}
    {past : Past O M C} (b : B q₀) (v : Play G σ q₀ past q) {m : M} (a : G.asks (G.read q) m)
    (k : Know G B past p) : Safe G m (σ (G.read q₀) past m) p := by
  obtain ⟨q₁, b₁, v₁⟩ := (know_exact inB ⟨q₀, q, b, v⟩ p).1 k
  have := w q₁ b₁ past p v₁ m (by rw [know_reading inB b v k]; exact a)
  rw [show G.read q₁ = G.read q₀ from (inB _ b₁).trans (inB _ b).symm] at this
  exact this

/-- In winning play the set of possible states is always a winning set. -/
theorem know_good (inB : ∀ q, B q → G.read q = o₀) (w : Wins G σ B) {q₀ q : Q}
    {past : Past O M C} (b : B q₀) (v : Play G σ q₀ past q) : Good G (Know G B past) := by
  refine ⟨fun K => ∃ q₀ past q, B q₀ ∧ Play G σ q₀ past q ∧ K = Know G B past, ?_,
    q₀, past, q, b, v, rfl⟩
  rintro _ ⟨q₀, past, q, b, v, rfl⟩
  refine ⟨⟨q, know_of_play b v⟩, G.read q, fun p k => know_reading inB b v k, fun m a =>
    ⟨σ (G.read q₀) past m, fun p k => know_safe inB w b v a k, ?_⟩⟩
  rintro o ⟨p, q', k, s, rfl⟩
  obtain ⟨q₁, b₁, v₁⟩ := (know_exact inB ⟨q₀, q, b, v⟩ q').1 k
  have e : G.read q₁ = G.read q₀ := (inB _ b₁).trans (inB _ b).symm
  rw [← e] at s ⊢
  exact ⟨q₁, _, p, b₁, v₁.move (by rw [know_reading inB b v k]; exact a) s, rfl⟩

end Later

section Counting

variable {G : Game Q O M C} {σ : Strategy O M C} {B : Q → Prop} {o₀ : O}
  {all : List Q} (once : all.Nodup) (every : ∀ q, q ∈ all)

theorem after_all (fixed : Fixed G) {a b : O} {m : M} {c : C} (inB : ∀ q, B q → G.read q = a)
    (t : G.allow a m b) (s : ∀ q, B q → Safe G m c q) {q p : Q} (k : B q) (st : G.step c q p) :
    G.read p = b :=
  fixed _ _ _ _ (inB q k ▸ (s q k).2 p st) t

theorem into_after (fixed : Fixed G) (inj : OneToOne G) {a b : O} {m : M} {c : C}
    (inB : ∀ q, B q → G.read q = a) (t : G.allow a m b) (s : ∀ q, B q → Safe G m c q) :
    Into (G.step c) B (After G c B b) :=
  ⟨fun q k => by
    obtain ⟨p, st⟩ := (s q k).1
    exact ⟨p, st, q, k, st, after_all fixed inB t s k st⟩,
   fun q q' p k k' st st' => inj c q q' p ((inB q k).trans (inB q' k').symm) st st'⟩

include once every

/-- A winning set can be carried to every reading that the keeper can ask for, and it never gets
smaller on the way. -/
theorem good_carried (fixed : Fixed G) (inj : OneToOne G) {a b : O} (l : Leads G a b) :
    ∀ {B : Q → Prop}, Good G B → (∀ q, B q → G.read q = a) →
      ∃ B', Good G B' ∧ (∀ q, B' q → G.read q = b) ∧ size all B ≤ size all B' := by
  induction l with
  | here o => exact fun {B} g inB => ⟨B, g, inB, Nat.le_refl _⟩
  | @go a b c m as t _ ih =>
    intro B g inB
    obtain ⟨⟨q, k⟩, o, one, f⟩ := good_closed _ g
    obtain rfl : o = a := (one q k).symm.trans (inB q k)
    obtain ⟨d, s, w⟩ := f m as
    have i := into_after fixed inj inB t s
    obtain ⟨p, st, k'⟩ := i.some q k
    obtain ⟨B', g', in', le⟩ := ih (w b ⟨p, k'⟩) fun p k => k.choose_spec.2.2
    exact ⟨B', g', in', Nat.le_trans (size_le once every i) le⟩

theorem star_carried (fixed : Fixed G) (inj : OneToOne G) (star : Star G)
    {a b : O} (l : Leads G a b) : size all (Fiber G a) ≤ size all (Fiber G b) := by
  induction l with
  | here o => exact Nat.le_refl _
  | @go a b c m as t _ ih =>
    obtain ⟨d, s⟩ := star a m as
    have i := into_after (B := Fiber G a) fixed inj (fun _ h => h) t s
    exact Nat.le_trans (Nat.le_trans (size_le once every i)
      (size_mono once every fun p k => k.choose_spec.2.2)) ih

theorem equal_fibers (fixed : Fixed G) (inj : OneToOne G) (joined : ∀ a b, Leads G a b)
    (star : Star G) (a b : O) : size all (Fiber G a) = size all (Fiber G b) :=
  Nat.le_antisymm (star_carried once every fixed inj star (joined a b))
    (star_carried once every fixed inj star (joined b a))

/-- A command that is safe on a whole fiber maps it onto the whole next fiber. -/
theorem onto_fiber (fixed : Fixed G) (inj : OneToOne G) {a b : O} {m : M} {c : C}
    (le : size all (Fiber G b) ≤ size all (Fiber G a)) (t : G.allow a m b)
    (s : ∀ q, G.read q = a → Safe G m c q) :
    ∀ p, After G c (Fiber G a) b p ↔ G.read p = b := by
  have i := into_after (B := Fiber G a) fixed inj (fun _ h => h) t s
  intro p
  refine ⟨fun k => k.choose_spec.2.2, fun r => ?_⟩
  exact size_all once every (A := After G c (Fiber G a) b) (B := Fiber G b)
    (fun p k => k.choose_spec.2.2) (Nat.le_trans le (size_le once every i)) p r

/-- With a winning strategy from the home reading, no reading has fewer hidden states. -/
theorem home_smallest (fixed : Fixed G) (inj : OneToOne G) {h : O} (n : ∃ q, G.read q = h)
    (w : ∃ σ, Wins G σ (Fiber G h)) {o : O} (l : Leads G h o) :
    size all (Fiber G h) ≤ size all (Fiber G o) := by
  have g := (solve (o₀ := h) n fun _ r => r).1 w
  obtain ⟨B', _, in', le⟩ := good_carried once every fixed inj l g fun _ r => r
  exact Nat.le_trans le (size_mono once every in')

theorem home_star (fixed : Fixed G) (inj : OneToOne G) {h : O} (n : ∃ q, G.read q = h)
    (reach : ∀ o, Leads G h o) (equal : ∀ o, size all (Fiber G o) ≤ size all (Fiber G h)) :
    (∃ σ, Wins G σ (Fiber G h)) ↔ Star G := by
  constructor
  · intro w o m a
    have g := (solve (o₀ := h) n fun _ r => r).1 w
    obtain ⟨B', g', in', le⟩ := good_carried once every fixed inj (reach o) g fun _ r => r
    have whole := size_all once every (A := B') (B := Fiber G o) in' (Nat.le_trans (equal o) le)
    obtain ⟨⟨q, k⟩, o', one, f⟩ := good_closed _ g'
    obtain rfl : o' = o := (one q k).symm.trans (in' q k)
    obtain ⟨c, s, _⟩ := f m a
    exact ⟨c, fun q r => s q (whole q r)⟩
  · intro s
    obtain ⟨rule, w⟩ := star_rule s
    exact ⟨_, w.mono fun _ _ => trivial⟩

theorem know_size (fixed : Fixed G) (inj : OneToOne G) (inB : ∀ q, B q → G.read q = o₀)
    (w : Wins G σ B) {q₀ q : Q} {past : Past O M C} (b : B q₀) (v : Play G σ q₀ past q) :
    (∀ p, Know G B past p → G.read p = G.read q) ∧ size all B ≤ size all (Know G B past) := by
  refine ⟨fun p k => know_reading inB b v k, ?_⟩
  induction v with
  | start => exact Nat.le_refl _
  | @move past q m p v a s ih =>
    exact Nat.le_trans ih (size_le once every (into_after fixed inj
      (fun q' k => know_reading inB b v k) ((w q₀ b past q v m a).2 p s)
      fun q' k => know_safe inB w b v a k))

/-- Winning play from a whole fiber always leaves a whole fiber possible. -/
theorem stays_whole (fixed : Fixed G) (inj : OneToOne G) {h : O}
    (equal : ∀ o, size all (Fiber G o) ≤ size all (Fiber G h))
    (w : Wins G σ (Fiber G h)) {q₀ q : Q} {past : Past O M C} (b : G.read q₀ = h)
    (v : Play G σ q₀ past q) :
    ∀ p, Know G (Fiber G h) past p ↔ G.read p = G.read q := by
  obtain ⟨one, le⟩ := know_size once every fixed inj (fun _ r => r) w b v
  exact fun p => ⟨one p, size_all once every (B := Fiber G (G.read q)) one
    (Nat.le_trans (equal _) le) p⟩

/-! ### Silent commands and the way home -/

omit once every in
/-- The states after command `c`. -/
def Push (G : Game Q O M C) (c : C) (B : Q → Prop) : Q → Prop := fun p => ∃ q, B q ∧ G.step c q p

def Pushes (G : Game Q O M C) : List C → (Q → Prop) → Q → Prop
  | [], B => B
  | c :: w, B => Pushes G w (Push G c B)

/-- Every command of the word works from all possible states and keeps the reading `o`. -/
def Quiet (G : Game Q O M C) (o : O) : List C → (Q → Prop) → Prop
  | [], _ => True
  | c :: w, B => (∀ q, B q → (∃ p, G.step c q p) ∧ ∀ p, G.step c q p → G.read p = o) ∧
      Quiet G o w (Push G c B)

/-- Silent commands cannot help a player who knows only the reading. -/
theorem silent_useless (inj : OneToOne G) {o : O} (w : List C) (quiet : Quiet G o w (Fiber G o)) :
    Pushes G w (Fiber G o) = Fiber G o := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨one, rest⟩ := quiet
    have e : Push G c (Fiber G o) = Fiber G o := by
      funext p
      refine propext ⟨fun ⟨q, k, s⟩ => (one q k).2 p s, fun r => ?_⟩
      have i : Into (G.step c) (Fiber G o) (Fiber G o) :=
        ⟨fun q k => (one q k).1.imp fun p s => ⟨s, (one q k).2 p s⟩,
         fun q q' p k k' s s' => inj c q q' p (Eq.trans k (Eq.symm k')) s s'⟩
      exact size_onto once every i (Nat.le_refl _) p r
    show Pushes G w (Push G c (Fiber G o)) = _
    rw [e] at rest ⊢
    exact ih rest

/-- The states with reading `o` at the start of the way home, where `ws` lists the commands and the
readings before them, and `H` is the set at the end. -/
def Back (G : Game Q O M C) (H : Q → Prop) : List (C × O) → Q → Prop
  | [] => H
  | (c, o) :: ws => fun q => G.read q = o ∧ ∃ p, G.step c q p ∧ Back G H ws p

omit once every in
/-- A route of requests. The list `r` holds the readings before the requests. -/
inductive Route (G : Game Q O M C) : O → List O → O → Prop
  | here (o) : Route G o [] o
  | go {a b c m r} : G.asks a m → G.allow a m b → Route G b r c → Route G a (a :: r) c

theorem back_size (inj : OneToOne G) (H : Q → Prop) :
    ∀ ws : List (C × O), size all (Back G H ws) ≤ size all H
  | [] => Nat.le_refl _
  | (c, o) :: ws =>
    Nat.le_trans (size_le once every (r := G.step c) (A := Back G H ((c, o) :: ws))
      ⟨fun _ k => k.2, fun q q' p k k' => inj c q q' p (k.1.trans k'.1.symm)⟩)
      (back_size inj H ws)

theorem way_home (fixed : Fixed G) (inj : OneToOne G) {a h : O} {r : List O} (l : Route G a r h) :
    ∀ {K : Q → Prop}, Good G K → (∀ q, K q → G.read q = a) →
      size all (Fiber G h) ≤ size all K →
      ∃ ws : List (C × O), ws.map (·.2) = r ∧ ∀ q, K q ↔ Back G (Fiber G h) ws q := by
  induction l with
  | here o =>
    intro K _ inK le
    exact ⟨[], rfl, fun q => ⟨inK q, size_all once every (B := Fiber G o) inK le q⟩⟩
  | @go a b h m r as t _ ih =>
    intro K g inK le
    obtain ⟨⟨q, k⟩, o, one, f⟩ := good_closed _ g
    obtain rfl : o = a := (one q k).symm.trans (inK q k)
    obtain ⟨c, s, w⟩ := f m as
    have i := into_after fixed inj inK t s
    obtain ⟨p, st, k'⟩ := i.some q k
    obtain ⟨ws, e, same⟩ := ih (w b ⟨p, k'⟩) (fun p k => k.choose_spec.2.2)
      (Nat.le_trans le (size_le once every i))
    have sub : ∀ q, K q → Back G (Fiber G h) ((c, o) :: ws) q := fun q k => by
      obtain ⟨p, st, k'⟩ := i.some q k
      exact ⟨inK q k, p, st, (same p).1 k'⟩
    refine ⟨(c, o) :: ws, by simp [e], fun q => ⟨sub q, ?_⟩⟩
    exact size_all once every sub (Nat.le_trans (back_size once every inj _ _) le) q

/-- In winning play the possible states are determined by one command for each step of a route
home. So at most `|C| ^ k` sets have to be compared at a reading that is `k` requests from home. -/
theorem few_sets (fixed : Fixed G) (inj : OneToOne G) {h : O} (w : Wins G σ (Fiber G h))
    {q₀ q : Q} {past : Past O M C} (b : G.read q₀ = h) (v : Play G σ q₀ past q) {r : List O}
    (l : Route G (G.read q) r h) :
    ∃ ws : List (C × O), ws.map (·.2) = r ∧
      ∀ p, Know G (Fiber G h) past p ↔ Back G (Fiber G h) ws p := by
  obtain ⟨one, le⟩ := know_size once every fixed inj (fun _ r => r) w b v
  exact way_home once every fixed inj l (know_good (fun _ r => r) w b v) one le

end Counting

/-! ### Machines that show a puzzle with a hidden start -/

section Machines

variable {P : Type} {H : Game P O M C} {G : Game Q O M C} {see : P → Q} {σ : Strategy O M C}

/-- The machine `H` shows the puzzle `G` through `see`. Every motion of the machine is a move of
the puzzle, and every move of the puzzle can be made from **every** pose of the machine that shows
its start. -/
structure Shows (H : Game P O M C) (G : Game Q O M C) (see : P → Q) : Prop where
  read : ∀ s, H.read s = G.read (see s)
  asks : ∀ o m, H.asks o m ↔ G.asks o m
  allow : ∀ o m o', H.allow o m o' ↔ G.allow o m o'
  down : ∀ {c s t}, H.step c s t → G.step c (see s) (see t)
  up : ∀ {c s p}, G.step c (see s) p → ∃ t, H.step c s t ∧ see t = p

/-- The states of the puzzle that are shown by a pose in `B`. -/
def Shown (see : P → Q) (B : P → Prop) : Q → Prop := fun q => ∃ s, B s ∧ see s = q

theorem Shows.play_down (sh : Shows H G see) {s₀ s : P} {h : Past O M C} (w : Play H σ s₀ h s) :
    Play G σ (see s₀) h (see s) := by
  induction w with
  | start => exact .start
  | move _ a s ih =>
    rw [sh.read] at a s ⊢
    rw [sh.read]
    exact ih.move ((sh.asks _ _).1 a) (sh.down s)

theorem Shows.play_up (sh : Shows H G see) {s₀ : P} {q₀ q : Q} {h : Past O M C}
    (e : see s₀ = q₀) (w : Play G σ q₀ h q) : ∃ s, see s = q ∧ Play H σ s₀ h s := by
  subst e
  induction w with
  | start => exact ⟨s₀, rfl, .start⟩
  | move _ a s ih =>
    obtain ⟨s₁, rfl, w₁⟩ := ih
    obtain ⟨t, st, rfl⟩ := sh.up s
    refine ⟨t, rfl, ?_⟩
    rw [← sh.read] at a st ⊢
    rw [← sh.read]
    exact w₁.move ((sh.asks _ _).2 a) st

theorem Shows.safe (sh : Shows H G see) {m : M} {c : C} {s : P} :
    Safe H m c s ↔ Safe G m c (see s) := by
  constructor
  · rintro ⟨⟨t, st⟩, f⟩
    refine ⟨⟨_, sh.down st⟩, fun p k => ?_⟩
    obtain ⟨t, st, rfl⟩ := sh.up k
    have := (sh.allow _ _ _).1 (f t st)
    rw [sh.read, sh.read] at this
    exact this
  · rintro ⟨⟨p, k⟩, f⟩
    obtain ⟨t, st, rfl⟩ := sh.up k
    refine ⟨⟨t, st⟩, fun t' st' => ?_⟩
    rw [sh.read, sh.read]
    exact (sh.allow _ _ _).2 (f _ (sh.down st'))

/-- The machine and the puzzle have the same winning strategies. -/
theorem same_strategies (sh : Shows H G see) (B : P → Prop) :
    Wins H σ B ↔ Wins G σ (Shown see B) := by
  constructor
  · rintro w _ ⟨s₀, b, rfl⟩ h q v m a
    obtain ⟨s, rfl, v'⟩ := sh.play_up rfl v
    have := w s₀ b h s v' m ((sh.asks _ _).2 (by rw [sh.read]; exact a))
    rw [sh.safe, sh.read] at this
    exact this
  · intro w s₀ b h s v m a
    have := w _ ⟨s₀, b, rfl⟩ h _ (sh.play_down v) m ((sh.asks _ _).1 (by rw [← sh.read]; exact a))
    rw [sh.safe, sh.read]
    exact this

/-- After every past the player knows the same about the puzzle. -/
theorem same_knowledge (sh : Shows H G see) (B : P → Prop) :
    ∀ (h : Past O M C) (q : Q), Shown see (Know H B h) q ↔ Know G (Shown see B) h q
  | [], _ => Iff.rfl
  | (_, c, o) :: h, q => by
    constructor
    · rintro ⟨t, ⟨s, k, st, r⟩, rfl⟩
      exact ⟨see s, (same_knowledge sh B h _).1 ⟨s, k, rfl⟩, sh.down st, by rw [← sh.read]; exact r⟩
    · rintro ⟨p, k, st, r⟩
      obtain ⟨s, k', rfl⟩ := (same_knowledge sh B h _).2 k
      obtain ⟨t, st', rfl⟩ := sh.up st
      exact ⟨t, ⟨s, k', st', by rw [sh.read]; exact r⟩, rfl⟩

end Machines

/-! ### Examples -/

theorem wins_by {G : Game Q O M C} {σ : Strategy O M C} {B : Q → Prop} {o₀ : O}
    (I : Past O M C → Q → Prop) (one : ∀ q, B q → G.read q = o₀) (start : ∀ q, B q → I [] q)
    (next : ∀ h q m, I h q → G.asks (G.read q) m → Safe G m (σ o₀ h m) q ∧
      ∀ p, G.step (σ o₀ h m) q p → I ((m, σ o₀ h m, G.read p) :: h) p) : Wins G σ B := by
  have key : ∀ q₀, B q₀ → ∀ h q, Play G σ q₀ h q → I h q := by
    intro q₀ b h q w
    have r := one q₀ b
    subst r
    induction w with
    | start => exact start _ b
    | move _ a s ih => exact (next _ _ _ ih a).2 _ s
  intro q₀ b h q w m a
  rw [one q₀ b]
  exact (next h q m (key q₀ b h q w) a).1

/-- A bead is under one of `k` cups. Knob `i` jams when the bead is under cup `i`. Otherwise it
blinks a lamp and nothing moves. The lamp has to blink forever. -/
def cups (k : Nat) : Game (Fin k) Unit Unit (Fin k) where
  read _ := ()
  step c q p := q ≠ c ∧ p = q
  asks _ _ := True
  allow _ _ _ := True
  busy _ := ⟨(), trivial⟩

theorem cups_part {k : Nat} {B : Fin k → Prop} {i : Fin k} (no : ¬ B i) :
    Wins (cups k) (fun _ _ _ => i) B := by
  refine wins_by (o₀ := ()) (fun _ q => B q) (fun _ _ => rfl) (fun _ b => b) fun h q m b _ => ?_
  have ne : q ≠ i := fun e => no (e ▸ b)
  exact ⟨⟨⟨q, ne, rfl⟩, fun _ _ => trivial⟩, fun p s => s.2 ▸ b⟩

theorem cups_all {k : Nat} (pos : 0 < k) : ¬ ∃ σ, Wins (cups k) σ (fun _ => True) := by
  rintro ⟨σ, w⟩
  obtain ⟨p, s, _⟩ := (w ⟨0, pos⟩ trivial [] _ .start () trivial).1
  obtain ⟨p, s, _⟩ := (w (σ () [] ()) trivial [] _ .start () trivial).1
  exact s rfl

/-- The same lamp without cups. Every knob works. -/
def lamp (k : Nat) : Game Unit Unit Unit (Fin k) where
  read _ := ()
  step _ _ _ := True
  asks _ _ := True
  allow _ _ _ := True
  busy _ := ⟨(), trivial⟩

/-- It is not enough that every move works from some pose. The cups show the lamp in this weaker
sense, and every pose can be played when it is known. Still no strategy works for all poses. -/
theorem some_pose_is_not_enough :
    (∀ c s t, (cups 2).step c s t → (lamp 2).step c () ()) ∧
    (∀ c, ∃ s t, (cups 2).step c s t) ∧
    (∀ s, ∃ σ, Wins (cups 2) σ (fun q => q = s)) ∧
    (∃ σ, Wins (lamp 2) σ (fun _ => True)) ∧
    ¬ ∃ σ, Wins (cups 2) σ (fun _ => True) := by
  refine ⟨fun _ _ _ _ => trivial, ?_, ?_, ⟨fun _ _ _ => 0, ?_⟩, cups_all (by decide)⟩
  · intro c
    refine ⟨1 - c, 1 - c, ?_, rfl⟩
    revert c; decide
  · intro s
    refine ⟨_, cups_part (i := 1 - s) ?_⟩
    revert s; decide
  · intro _ _ _ _ _ _ _
    exact ⟨⟨(), trivial⟩, fun _ _ => trivial⟩

/-- Second Press. A pocket is `(blue, second)`. Knob `true` moves between the pockets of the same
number and jams at the second blue pocket. Knob `false` moves from there to the first green pocket
and jams elsewhere. -/
def pressed : Bool → Bool × Bool → Option (Bool × Bool)
  | true, (false, n) => some (true, n)
  | true, (true, false) => some (false, false)
  | true, (true, true) => none
  | false, (true, true) => some (false, false)
  | false, _ => none

def press : Game (Bool × Bool) Bool Unit Bool where
  read q := q.1
  step c q p := pressed c q = some p
  asks _ _ := True
  allow o _ o' := o' = !o
  busy _ := ⟨(), trivial⟩

theorem press_first : Wins press (fun _ _ _ => true) (fun q => q = (false, false)) := by
  refine wins_by (o₀ := false) (fun _ q => q.2 = false) (fun q e => e ▸ rfl) (fun q e => e ▸ rfl) ?_
  rintro h ⟨b, n⟩ m rfl _
  cases b
  · exact ⟨⟨⟨_, rfl⟩, fun p s => by cases s; rfl⟩, fun p s => by cases s; rfl⟩
  · exact ⟨⟨⟨_, rfl⟩, fun p s => by cases s; rfl⟩, fun p s => by cases s; rfl⟩

theorem press_second :
    Wins press (fun _ h _ => h.length != 1) (fun q => q = (false, true)) := by
  refine wins_by (o₀ := false)
    (fun h q => (h.length = 0 ∧ q = (false, true)) ∨ (h.length = 1 ∧ q = (true, true)) ∨
      (2 ≤ h.length ∧ q.2 = false)) (fun q e => e ▸ rfl) (fun q e => .inl ⟨rfl, e⟩) ?_
  rintro h q m (⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, e⟩) _
  · simp only [l]
    exact ⟨⟨⟨(true, true), rfl⟩, fun p s => by cases s; rfl⟩,
      fun p s => by cases s; exact .inr (.inl ⟨by simp [l], rfl⟩)⟩
  · simp only [l]
    exact ⟨⟨⟨(false, false), rfl⟩, fun p s => by cases s; rfl⟩,
      fun p s => by cases s; exact .inr (.inr ⟨by simp [l], rfl⟩)⟩
  · have ne : (h.length != 1) = true := by simp; omega
    simp only [ne]
    obtain ⟨b, n⟩ := q
    cases e
    cases b
    · exact ⟨⟨⟨_, rfl⟩, fun p s => by cases s; rfl⟩,
        fun p s => by cases s; exact .inr (.inr ⟨by simp; omega, rfl⟩)⟩
    · exact ⟨⟨⟨_, rfl⟩, fun p s => by cases s; rfl⟩,
        fun p s => by cases s; exact .inr (.inr ⟨by simp; omega, rfl⟩)⟩

/-- Each green pocket wins when it is known, and one first press is safe for both. Still no
strategy works for an unknown green pocket. -/
theorem second_press :
    (∀ q, press.read q = false → ∃ σ, Wins press σ (fun p => p = q)) ∧
    (∃ c, ∀ q, press.read q = false → Safe press () c q) ∧
    ¬ ∃ σ, Wins press σ (Fiber press false) := by
  refine ⟨?_, ⟨true, ?_⟩, ?_⟩
  · rintro ⟨_, n⟩ rfl
    cases n
    · exact ⟨_, press_first⟩
    · exact ⟨_, press_second⟩
  · rintro ⟨_, n⟩ rfl
    exact ⟨⟨_, rfl⟩, fun p s => by cases s; rfl⟩
  · rintro ⟨σ, w⟩
    have first := w (false, false) rfl [] _ .start () trivial
    have e : σ false [] () = true := by
      obtain ⟨⟨p, s⟩, _⟩ := first
      change pressed (σ false [] ()) (false, false) = some p at s
      cases c : σ false [] ()
      · rw [c] at s; cases s
      · rfl
    have a := w (false, false) rfl _ (true, false) (.move .start (m := ()) trivial
      (show pressed (σ false [] ()) _ = _ by rw [e]; rfl)) () trivial
    have b := w (false, true) rfl _ (true, true) (.move .start (m := ()) trivial
      (show pressed (σ false [] ()) _ = _ by rw [e]; rfl)) () trivial
    obtain ⟨⟨p, s⟩, _⟩ := a
    obtain ⟨⟨p', s'⟩, _⟩ := b
    change pressed (σ false [((), σ false [] (), true)] ()) (true, false) = some p at s
    change pressed (σ false [((), σ false [] (), true)] ()) (true, true) = some p' at s'
    cases c : σ false [((), σ false [] (), true)] ()
    · rw [c] at s; cases s
    · rw [c] at s'; cases s'

/-! ### Four states are needed -/

section Four

variable {G : Game Q O M C} {all : List Q} (once : all.Nodup) (every : ∀ q, q ∈ all)

include every in
theorem few {l : List Q} (nd : l.Nodup) : l.length ≤ all.length := short nd fun x _ => every x

include once every in
/-- With at most three states and prescribed readings there is no delayed failure. If every home
state can be won when it is known and every first request has a command that is safe for all home
states, then one strategy wins for an unknown home state. -/
theorem four_needed (le : all.length ≤ 3) (fixed : Fixed G) {h : O} (n : ∃ q, G.read q = h)
    (known : ∀ q, G.read q = h → ∃ σ, Wins G σ (fun p => p = q))
    (first : ∀ m, G.asks h m → ∃ c, ∀ q, G.read q = h → Safe G m c q) :
    ∃ σ, Wins G σ (Fiber G h) := by
  have known' : ∀ q, G.read q = h → Good G (fun p => p = q) := fun q r =>
    (solve (B := fun p => p = q) (o₀ := h) ⟨q, rfl⟩ fun _ e => e ▸ r).1 (known q r)
  by_cases pair : ∀ q q', G.read q = h → G.read q' = h → q' = q
  · obtain ⟨q, r⟩ := n
    exact (known q r).imp fun σ w => w.mono fun q' r' => pair q q' r r'
  by_cases other : ∃ z, G.read z ≠ h
  · obtain ⟨z, rz⟩ := other
    -- besides `z` there are at most two states
    refine (solve (o₀ := h) n fun _ r => r).2 ?_
    refine ⟨fun B => Good G B ∨ B = Fiber G h, ?_, .inr rfl⟩
    rintro B (g | rfl)
    · obtain ⟨n, o, one, f⟩ := good_closed _ g
      exact ⟨n, o, one, fun m a => (f m a).imp fun c k => ⟨k.1, fun o' x => .inl (k.2 o' x)⟩⟩
    · refine ⟨n, h, fun _ r => r, fun m a => ?_⟩
      obtain ⟨c, s⟩ := first m a
      refine ⟨c, s, ?_⟩
      rintro o ⟨p, q, r, st, e⟩
      have t : G.allow h m o := by
        have := (s q r).2 p st
        rw [show G.read q = h from r, e] at this
        exact this
      by_cases oh : o = h
      · subst oh
        by_cases whole : ∀ p', G.read p' = o → After G c (Fiber G o) o p'
        · exact .inr (funext fun p' => propext ⟨fun k => k.choose_spec.2.2, whole p'⟩)
        · obtain ⟨y, ry, no⟩ : ∃ y, G.read y = o ∧ ¬ After G c (Fiber G o) o y :=
            Classical.byContradiction fun none => whole fun y ry =>
              Classical.byContradiction fun no => none ⟨y, ry, no⟩
          -- then `p` is the only result
          refine .inl ?_
          have : After G c (Fiber G o) o = fun p' => p' = p := by
            funext p'
            refine propext ⟨fun k => ?_, fun e' => e' ▸ ⟨q, r, st, e⟩⟩
            refine Classical.byContradiction fun ne => ?_
            have yp' : y ≠ p' := fun e => no (e ▸ k)
            have yp : y ≠ p := fun e' => no (e' ▸ ⟨q, r, st, e⟩)
            have rp' : G.read p' = o := k.choose_spec.2.2
            have := few every (l := [z, y, p', p]) (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨fun e' => rz (e' ▸ ry), fun e' => rz (e' ▸ rp'), fun e' => rz (e' ▸ e)⟩,
                ⟨yp', yp⟩, ne⟩)
            simp only [List.length_cons, List.length_nil] at this
            omega
          rw [this]
          exact known' p e
      · -- all results are the same state, and a known start passes through it
        refine .inl ?_
        have two : ∃ q', G.read q' = h ∧ q' ≠ q := Classical.byContradiction fun no => by
          refine pair fun a b ra rb => ?_
          have eq : ∀ x, G.read x = h → x = q := fun x rx =>
            Classical.byContradiction fun ne => no ⟨x, rx, ne⟩
          rw [eq a ra, eq b rb]
        obtain ⟨q', r', ne⟩ := two
        have only : ∀ y, G.read y = o → y = p := by
          intro y ry
          refine Classical.byContradiction fun yp => ?_
          have := few every (l := [q, q', y, p]) (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            have r : G.read q = h := r
            exact ⟨⟨fun e => ne e.symm, fun e' => oh (by rw [← ry, ← e', r]),
              fun e' => oh (by rw [← e, ← e', r])⟩,
              ⟨fun e' => oh (by rw [← ry, ← e', r']), fun e' => oh (by rw [← e, ← e', r'])⟩, yp⟩)
          simp only [List.length_cons, List.length_nil] at this
          omega
        obtain ⟨_, o', one, f⟩ := good_closed _ (known' q r)
        obtain rfl : o' = h := (one q rfl).symm.trans r
        obtain ⟨d, sd, w⟩ := f m a
        obtain ⟨y, sy⟩ := (sd q rfl).1
        have ry : G.read y = o := fixed _ _ _ _ (by
          have := (sd q rfl).2 y sy
          rw [show G.read q = o' from r] at this
          exact this) t
        have g := w o ⟨y, q, rfl, sy, ry⟩
        refine good_mono g ⟨p, q, r, st, e⟩ fun p' k => ?_
        rw [only p' k.choose_spec.2.2, ← only y ry]
        exact ⟨q, rfl, sy, ry⟩
  · have home : ∀ q, G.read q = h := fun q => Classical.byContradiction fun ne => other ⟨q, ne⟩
    refine (solve (o₀ := h) n fun _ r => r).2 ⟨fun B => ∃ q, B q, ?_, n⟩
    intro B n
    refine ⟨n, h, fun q _ => home q, fun m a => ?_⟩
    obtain ⟨c, s⟩ := first m a
    exact ⟨c, fun q _ => s q (home q), fun _ x => x⟩

end Four

/-- Four states are needed only because the next reading is prescribed. Here the keeper allows two
readings. State `0` and `1` are home and `2` is a dead end with the other reading. Each home state
can be won when it is known, one first command is safe for both, and no strategy works for an
unknown home state. No command joins two states. -/
def forked : Fin 3 → Fin 3 → Option (Fin 3)
  | 0, 0 => some 0
  | 1, 1 => some 1
  | 2, 0 => some 2
  | 2, 1 => some 1
  | _, _ => none

def fork : Game (Fin 3) Bool Unit (Fin 3) where
  read q := q == 2
  step c q p := forked c q = some p
  asks _ _ := True
  allow _ _ _ := True
  busy _ := ⟨(), trivial⟩

theorem fork_safe {c q : Fin 3} : Safe fork () c q ↔ (forked c q).isSome = true :=
  ⟨fun k => Option.isSome_iff_exists.2 k.1,
    fun k => ⟨Option.isSome_iff_exists.1 k, fun _ _ => trivial⟩⟩

theorem three_with_choice :
    (∀ c q q' p, fork.step c q p → fork.step c q' p → q = q') ∧
    (∀ q, fork.read q = false → ∃ σ, Wins fork σ (fun p => p = q)) ∧
    (∃ c, ∀ q, fork.read q = false → Safe fork () c q) ∧
    ¬ ∃ σ, Wins fork σ (Fiber fork false) := by
  have inj : ∀ c q q' p, forked c q = some p → forked c q' = some p → q = q' := by decide
  have stay : ∀ q : Fin 3, (q == 2) = false → forked q q = some q := by decide
  have both : ∀ q : Fin 3, (q == 2) = false → (forked 2 q).isSome = true := by decide
  have only : ∀ c, (forked c 0).isSome = true → (forked c 1).isSome = true → c = 2 := by decide
  have dead : ∀ c, (forked c 2).isSome = false := by decide
  refine ⟨inj, ?_, ⟨2, fun q r => fork_safe.2 (both q r)⟩, ?_⟩
  · intro q r
    refine ⟨fun _ _ _ => q, wins_by (o₀ := false) (fun _ p => p = q) (fun _ e => e ▸ r)
      (fun _ e => e) ?_⟩
    rintro h p m e _
    subst e
    refine ⟨⟨⟨p, stay p r⟩, fun _ _ => trivial⟩, fun p' s => ?_⟩
    have s : forked p p = some p' := s
    rw [stay p r] at s
    exact (Option.some.inj s).symm
  · rintro ⟨σ, w⟩
    have e : σ false [] () = 2 := only _ (fork_safe.1 (w 0 rfl [] _ .start () trivial))
      (fork_safe.1 (w 1 rfl [] _ .start () trivial))
    have s : fork.step (σ (fork.read 0) [] ()) 0 2 := by
      show forked (σ false [] ()) 0 = some 2
      rw [e]; rfl
    have t := fork_safe.1 (w 0 rfl _ 2 (.move .start (m := ()) trivial s) () trivial)
    rw [dead] at t
    cases t
end HiddenStarts
